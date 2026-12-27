import OMAStatements.S_mo_509991
import Mathlib.Computability.PartrecCode
import Mathlib.SetTheory.Ordinal.Family
namespace Z
abbrev zb:=Type 1
abbrev zU:=Primrec.unpair
abbrev zK:=Primrec₂.natPair
abbrev zO:=List.range
abbrev zR:=@Sigma.fst
abbrev zS:=@Prod.fst
abbrev zT:=@Prod.snd
abbrev zV:=@Sigma.snd
abbrev zQ:=Nat.Partrec.Code.evaln
lemma zL{a b:Nat}(h:a+1-b=0):a<b:=by omega
def zN:List Nat->Bool|[]=>true|a::l=>l.all (!Nat.beq a ·)&&zN l
lemma zM{l}(h:zN l=true):l.Nodup:=by induction l with|nil=>exact List.nodup_nil|cons a l i=>rw[zN,Bool.and_eq_true,List.all_eq_true]at h;exact List.nodup_cons.mpr ⟨λ m=>(by cases Nat.beq_refl a▸h.1 a m),i h.2⟩
lemma zP{l:List Nat}(h:l.all (!Nat.beq 0 ·)=true):∀k∈l,0<k:=λ k m=>Nat.pos_of_ne_zero λ e=>by have:=List.all_eq_true.mp h k m;rw[e]at this;cases this
abbrev zJ:=Nat.lt_irrefl
abbrev zI:=@lt_trichotomy
abbrev zH:=@Part.mem_unique
abbrev zG:=Bool.false_eq_true
abbrev zF:=@Nat.cast_zero
abbrev zE:=@Nat.cast_one
abbrev zD:=@Nat.cast_ofNat
abbrev zC:=@List.getElem?_cons_zero
abbrev zB:=@Option.getD_some
abbrev zz:=@List.getD_eq_getElem?_getD
abbrev zc:=@List.getElem?_eq_getElem
abbrev zd:=@List.getElem?_append_left
abbrev ze:=@List.getElem?_append_right
abbrev zf:=@List.getElem?_range
abbrev zg:=@List.getElem?_map
abbrev zh:=@List.foldl_append
abbrev zi:=@List.foldl_cons
abbrev zj:=@List.foldl_nil
abbrev zk:=@List.range_succ
abbrev zl:=@List.length_map
abbrev zn:=Nat.unpair_pair
abbrev zp:=@Nat.lt_or_eq_of_le
abbrev zq:=@isEmpty_or_nonempty
abbrev zr:=@le_of_max_le_left
abbrev zt:=@le_of_max_le_right
abbrev zu:=Nat.pair_unpair
abbrev zx:=Nat.succ_sub_succ
abbrev zy:=Nat.add_sub_cancel
abbrev zA:=@Ordinal.bddAbove_of_small
open OMA.S_mo_509991
open Nat.Partrec (Code)
open Nat (unpair)
open Classical (byContradiction choose_spec choose)
open Formula (relativize substVar disjList HasFree maxVar bAll bEx neg iff mem bot imp all ex)
open Primrec (option_casesOn option_isSome option_some option_getD list_getElem? list_length list_append list_range list_foldl list_cons list_map nat_add nat_sub nat_mul nat_div nat_mod nat_iff nat_lt const pair succ pred fst snd)
abbrev aa{X1 Y1}[Primcodable X1][Primcodable Y1]:=@Primrec X1 Y1 _ _
abbrev ad{X1 Y1}[Primcodable X1][Primcodable Y1]:=@Computable X1 Y1 _ _
abbrev af:=Option
abbrev ak:=@List.getElem?_eq_none
abbrev al{X1:Type _}{a b:X1}{l:List X1}:a∈b::l->a=b∨a∈l:=List.mem_cons.mp
abbrev aB{b:Bool}:b≠true->b=false:=Bool.eq_false_iff.mpr
abbrev aE:=@Code.evaln_mono
abbrev aF:=isEmptyF
abbrev aG:=@Nat.lt_of_lt_of_le
abbrev aT{X1 Y1}[Primcodable X1][Primcodable Y1]:=@Primrec.nat_casesOn X1 Y1 _ _
abbrev aW{X1 Y1}[Primcodable X1][Primcodable Y1]:=@Primrec.to_comp X1 Y1 _ _
abbrev aY:=@WellFounded
abbrev aZ:=Formula.and
abbrev be:=Formula.eq
abbrev bF:=Formula.or
abbrev bG:=@choose_spec
abbrev bS:=@Nat.lt_of_le_of_lt
abbrev cD:=zu
abbrev cE:=zn
abbrev cG:=@Nat.le_of_succ_le
abbrev cI{x y}:x<y+1->x<y∨x=y:=Nat.lt_succ_iff_lt_or_eq.mp
abbrev cL{X1 Y1}[Primcodable X1][Primcodable Y1]:=@Primrec.ite X1 Y1 _ _
abbrev cM{X1 Y1 Z1}[Primcodable X1][Primcodable Y1][Primcodable Z1]:=@Primrec.list_casesOn X1 Y1 Z1 _ _ _
abbrev cP{X1 Y1 Z1}[Primcodable X1][Primcodable Y1][Primcodable Z1]:=@Primrec.option_casesOn X1 Y1 Z1 _ _ _
abbrev cS{X1 Y1}[Primcodable X1][Primcodable Y1]:=@Primrec.const X1 Y1 _ _
abbrev cY:=@IsSigma0.bAll
abbrev dg:=@IsSigma0.bEx
abbrev dw:=@IsSigma0.and
abbrev dD:=IsSigma0.mem
abbrev eT:=isKPairF
abbrev fH:=@absurd
abbrev fM:=@if_neg
abbrev f0:=@if_pos
abbrev ge:=@Part.mem_some
abbrev gh{f:Nat→.Nat}:Nat.Partrec f->∃c:Code,c.eval=f:=Code.exists_code.mp
abbrev f_:=@Nat.lt_of_succ_lt_succ
abbrev iA:=@Nat.eq_zero_of_le_zero
abbrev b9:=@List.mem_cons_of_mem
abbrev g_:=Nat.unpair_right_le
abbrev rP:=@Order.succ_le_of_lt
abbrev cu:=@List.mem_cons_self
abbrev ii:=Nat.unpair_left_le
abbrev mY:=@Nat.lt_of_le_of_ne
abbrev bI:=@Nat.lt_succ_of_le
abbrev eQ:=@Nat.lt_succ_of_lt
abbrev gX:=@Nat.le_of_lt_succ
abbrev aU:=@Computable.const
abbrev bN:=Nat.lt_succ_self
abbrev cj:=Nat.le_max_right
abbrev dQ:=Nat.succ_ne_zero
abbrev eF:=@Subtype.property
abbrev gy:=Nat.zero_lt_succ
abbrev gz:=@Part.mem_map_iff
abbrev hV:=@Code.evaln_sound
abbrev oZ:=@Nat.succ_lt_succ
abbrev bY:=Nat.not_lt_zero
abbrev cc:=Nat.le_max_left
abbrev ck:=Nat.zero_lt_one
abbrev dN:=@Computable.cond
abbrev aR:=@lt_of_le_of_lt
abbrev cT:=@lt_of_lt_of_le
abbrev eM:=Ordinal.omega0
abbrev jk:=@Computable.snd
abbrev jl:=@Subrelation.wf
abbrev kR:=@Computable.fst
abbrev fB:=Ordinal.lt_wf
abbrev iV:=@Order.lt_succ
abbrev lP:=@Nat.find_spec
abbrev oi:=@Computable.id
abbrev cq:=@le_max_right
abbrev cz:=@le_max_left
abbrev dJ:=@InvImage.wf
abbrev aJ:=PUnit.unit
abbrev gA:=@Order.succ
abbrev iB:=@False.elim
abbrev ah:=ULift.{1}
abbrev aA:=PUnit.{2}
abbrev de:=@Part.some
abbrev oL:=Nat.rfind
abbrev rO:=@lt_irrefl
abbrev ay:=@congrArg
abbrev bp:=@ULift.up.{1}
abbrev b6:=@le_trans
abbrev eG:=@lt_trans
abbrev lV:=@le_of_lt
abbrev a4:=@Or.inr
abbrev bh:=@Or.inl
abbrev vR:=List
abbrev vS:=Formula
abbrev vT:=IsSigma0
abbrev vU:=Bool
abbrev bk:Type:=Nat->Nat
def fC(n:Nat):bk:=λ _=>n
def gS(f g:bk):bk:=λ k=>if k%2=0 then f (k/2)else g (k/2)
def nF(h:bk):bk:=λ n=>h (2*n)
def oM(h:bk):bk:=λ n=>h (2*n+1)
def b_:vR Nat->Nat
 |[]=>0
 |a::l=>Nat.pair a (b_ l)+1
def bP:Nat->vR Nat
 |0=>[]
 |n+1=>
  have:(unpair n).2<n+1:=bI (g_ n)
  (unpair n).1::bP (unpair n).2
def az(f:bk)(m:Nat):vR Nat:=(zO m).map f
def bT(f g:bk)(x m:Nat):Nat:=f (b_ (x::az g m))
def fN(f g:bk)(x y:Nat):Prop:=∃m:Nat,bT f g x m=y+1/\∀k<m,bT f g x k=0
def dK(f g h:bk):Prop:=∀x:Nat,fN f g x (h x)
def bu(f:bk):Prop:=ad f
def jD(A:Set bk):Prop:=(∀f:bk,bu f->f∈A)/\(∀f g h:bk,f∈A->g∈A->dK f g h->h∈A)
def mZ:Set bk:={f|bu f}
def sO:Set bk:=Set.univ
def eR(f g:bk):Prop:=∃e:bk,bu e/\dK e g f
noncomputable def dU(qZ:Set Nat):bk:=λ n=>@ite Nat (n∈qZ) (Classical.propDecidable (n∈qZ)) 1 0
def qo(qZ T:Set Nat):Prop:=eR (dU qZ) (dU T)
lemma rQ(f g:bk):nF (gS f g)=f:=by funext n;simp[nF,gS]
lemma rR(f g:bk):oM (gS f g)=g:=by
 funext n
 change(if(2*n+1)%2=0 then f ((2*n+1)/2)else g ((2*n+1)/2))=g n;have l:(2*n+1)%2=1:=by omega
 have h:(2*n+1)/2=n:=by omega
 rw[l,h];simp
lemma sP(h:bk):gS (nF h) (oM h)=h:=by
 funext k;simp only[gS,nF,oM]
 split_ifs with hk
 ·exact ay h (by omega)
 ·exact ay h (by omega)
lemma cV:Primrec₂ Nat.beq:=(cL (Primrec.eq.comp fst snd)
  (cS true) (cS false)).to₂.of_eq λ a b=>by
  by_cases h:a=b
  ·subst h;simp
  ·simp only[h,↓reduceIte];exact(aB λ l=>h (Nat.beq_eq.mp l)).symm
lemma eH{X β:Type*}[Primcodable X][Primcodable β]{l:X->vR β}{i:X->Nat}{d:X->β}(E:aa l)(o:aa i)(D:aa d):aa (λ a=>(l a).getD (i a) (d a)):=by
 have h:aa (λ a=>Option.casesOn (motive:=λ _=>β) (l a)[i a]? (d a) id):=cP (list_getElem?.comp E o) D snd.to₂
 exact h.of_eq λ a=>by
  rw[zz]
  cases(l a)[i a]?<;>rfl
lemma ct:∀l:vR Nat,bP (b_ l)=l
 |[]=>by simp[b_,bP]
 |a::l=>by simp[b_,bP,ct l]
lemma ga:aa b_:=by
 have h:aa (λ q:vR Nat×(Nat×vR Nat×Nat)=>Nat.pair q.2.1 q.2.2.2+1):=succ.comp (zK.comp (fst.comp snd) (snd.comp (snd.comp snd)))
 exact(Primrec.list_rec (Primrec.id (α:=vR Nat)) (cS 0) h.to₂).of_eq λ l=>by
  induction l with
  |nil=>rfl
  |cons a l ih=>exact ay (λ k=>Nat.pair a k+1) ih
def iW(h:vR (vR Nat))(j:Nat):vR (vR Nat):=h++[Nat.casesOn j [] λ m=>(unpair m).1::h.getD (unpair m).2 []]
def gP(n:Nat):vR (vR Nat):=(zO n).foldl iW []
lemma j8(n:Nat):gP (n+1)=iW (gP n) n:=by simp[gP,zk]
lemma fQ:∀n:Nat,(gP n).length=n
 |0=>rfl
 |n+1=>by simp[j8,iW,fQ n]
lemma iC:∀n k:Nat,k<n->(gP n).getD k []=bP k
 |0,k,hk=>absurd hk (bY k)
 |n+1,k,hk=>by
  rw[j8];simp only[iW];rcases cI hk with hlt|rfl
  ·rw[zz,zd (by
    rw[fQ];exact hlt),←List.getD_eq_getElem?_getD]
   exact iC n k hlt
  ·rw[zz,ze (by
    rw[fQ]),fQ,Nat.sub_self]
   cases k with
   |zero=>simp[bP]
   |succ m=>
    simp only[zC,zB,bP]
    exact ay ((unpair m).1::·) (iC (m+1) (unpair m).2 (bI (g_ m)))
lemma du:aa bP:=by
 have h:aa (λ p:Nat×(vR (vR Nat)×Nat)=>iW p.2.1 p.2.2):=by
  have l:aa (λ q:vR (vR Nat)×Nat=>Nat.casesOn (motive:=λ _=>vR Nat) q.2 [] λ m=>
    (unpair m).1::q.1.getD (unpair m).2 []):=by
   have D:aa (λ w:(vR (vR Nat)×Nat)×Nat=>
    (unpair w.2).1::w.1.1.getD (unpair w.2).2 []):=by
    have E:=zU.comp (snd (α:=vR (vR Nat)×Nat) (β:=Nat));exact list_cons.comp (fst.comp E) (eH (fst.comp fst) (snd.comp E) (cS ([]:vR Nat)))
   exact aT snd (cS ([]:vR Nat)) D.to₂
  exact list_append.comp (fst.comp snd) (list_cons.comp (l.comp snd) (cS ([]:vR (vR Nat))))
 have o:aa gP:=list_foldl list_range (cS ([]:vR (vR Nat))) h.to₂;exact(eH (o.comp succ) Primrec.id (cS ([]:vR Nat))).of_eq λ n=>iC (n+1) n (bN n)
lemma eB{f g:bk}{x y₁ y₂:Nat}(o:fN f g x y₁)(l:fN f g x y₂):y₁=y₂:=by
 obtain⟨m₁,hm₁,hlt₁⟩:=o;obtain⟨m₂,hm₂,hlt₂⟩:=l;rcases zI m₁ m₂ with h|rfl|h
 ·exact fH (hlt₂ m₁ h) (by rw[hm₁];exact dQ _)
 ·exact Nat.succ.inj (hm₁.symm.trans hm₂)
 ·exact fH (hlt₁ m₂ h) (by rw[hm₂];exact dQ _)
lemma mP{f g h₁ h₂:bk}(l:dK f g h₁)(h:dK f g h₂):h₁=h₂:=funext λ x=>eB (l x) (h x)
lemma kX{f g:bk}{x y:Nat}(l:∀ m,bT f g x m=0\/bT f g x m=y+1)(o:∃m,bT f g x m=y+1):fN f g x y:=by
 have h:∃m,bT f g x m≠0:=by obtain⟨m,D⟩:=o;exact⟨m,by rw[D];exact dQ _⟩
 refine⟨Nat.find h,?_,λ k E=>Classical.not_not.mp (Nat.find_min h E)⟩
 rcases l (Nat.find h)with h0|hy
 ·exact fH h0 (lP h)
 ·exact hy
lemma iX{f g h:bk}(qY:dK f g h)(x:Nat):∃m:Nat,∀D J:bk,(∀k<m,D k=g k)->dK f D J->J x=h x:=by
 obtain⟨m,qZ,G⟩:=qY x;refine⟨m,λ D J jx E=>?_⟩
 have l:∀k≤m,az D k=az g k:=by intro k o;simp only[az,List.map_inj_left,List.mem_range];exact λ i qS=>jx i (aG qS o)
 refine eB (E x) ⟨m,?_,λ k o=>?_⟩
 ·simp only[bT,l m (le_refl m)];exact qZ
 ·simp only[bT,l k (Nat.le_of_lt o)];exact G k o
lemma eY{f g h:bk}(qZ:bu f)(U:bu g)(qY:dK f g h):bu h:=by
 have D:ad (λ m:Nat=>az g m):=by
  have l:ad (λ q:Nat×(Nat×vR Nat)=>q.2.2++[g q.2.1]):=list_append.to_comp.comp (Computable.snd.comp jk) (list_cons.to_comp.comp (U.comp (Computable.fst.comp jk)) (aU ([]:vR Nat)));refine(Computable.nat_rec oi (aU ([]:vR Nat)) l.to₂).of_eq λ m=>?_
  induction m with
  |zero=>rfl
  |succ m ih=>exact(ay (·++[g m]) ih).trans (by simp[az,zk])
 have qS:Computable₂ (λ x m:Nat=>bT f g x m):=qZ.comp (ga.to_comp.comp (list_cons.to_comp.comp kR (D.comp jk)));have E:ad (λ p:Nat×Nat=>!(Nat.beq 0 (bT f g p.1 p.2))):=Primrec.not.to_comp.comp (cV.to_comp.comp (aU 0) qS);have o:Partrec (λ x:Nat=>oL λ m=>de (!(Nat.beq 0 (bT f g x m)))):=Partrec.rfind E;have qn:Partrec (λ x:Nat=>(oL λ m=>de (!(Nat.beq 0 (bT f g x m)))).map λ m=>bT f g x m-1):=Partrec.map o (nat_sub.to_comp.comp qS (aU 1)).to₂;refine qn.of_eq λ x=>?_
 obtain⟨m,jx,J⟩:=qY x
 have qk:(oL λ k=>de (!(Nat.beq 0 (bT f g x k))))=de m:=by
  refine Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_,λ hk=>?_⟩)
  ·have G:Nat.beq 0 (bT f g x m)=false :=
    aB λ h=>by have:=Nat.beq_eq.mp h;omega
   simp[G]
  ·rw[J _ hk];simp
 rw[qk,Part.map_some,jx];rfl
def hO(l:Nat->vR Nat->Nat):bk:=λ h=>
  match bP h with
  |x::pref=>l x pref
  |[]=>1
lemma dS{l:Nat->vR Nat->Nat}(E:aa λ p:Nat×vR Nat=>l p.1 p.2):aa (hO l):=by
 have h:aa (λ o:Nat=>List.casesOn (motive:=λ _=>Nat) (bP o) 1 λ x D=>l x D):=cM du (cS 1) (E.comp snd).to₂;exact h.of_eq λ o=>by simp only[hO];cases bP o<;>rfl
lemma bj(h:Nat->vR Nat->Nat)(g:bk)(x m:Nat):bT (hO h) g x m=h x (az g m):=by simp[bT,hO,ct]
def qq:bk:=hO λ s h=>
  match bP s with
  |[x]=>
   match h[x]? with
   |some v=>v+2
   |none=>0
  |_=>1
lemma nG:aa qq:=by
 refine dS ?_;have l:aa (λ q:(Nat×vR Nat)×Nat×vR Nat=>q.1.2[q.2.1]?):=list_getElem?.comp (snd.comp fst) (fst.comp snd);have o:=cP l (cS 0) (succ.comp (succ.comp snd)).to₂;have D:=cM (snd.comp snd) o (cS 1).to₂;have h:=cM (du.comp (fst (α:=Nat) (β:=vR Nat))) (cS 1) D.to₂
 exact h.of_eq λ⟨s,pref⟩=>by
  cases bP s with
  |nil=>rfl
  |cons x tl=>
   cases tl with
   |nil=>dsimp only;cases pref[x]?<;>rfl
   |cons _ _=>rfl
lemma qI:bu qq:=nG.to_comp
lemma ok(f:bk):∃o:bk,dK qq f o/\∀g:bk,dK o g f:=by
 let o:bk:=λ s=>
  match bP s with
  |[x]=>f x+1
  |_=>0
 refine⟨o,λ s=>?_,λ g x=>?_⟩
 ·simp only[o]
  cases hs:bP s with
  |nil=>exact⟨0,by simp[qq,bj,hs],λ k h=>absurd h (bY k)⟩
  |cons x tl=>
   cases tl with
   |nil=>
    refine⟨x+1,?_,λ k h=>?_⟩
    ·simp[qq,bj,hs,az]
    ·have D:(az f k).length=k:=by simp[az]
     have l:(az f k)[x]?=none:=ak (by rw[D];exact gX h);simp[qq,bj,hs,l]
   |cons _ _=>
    exact⟨0,by simp[qq,bj,hs],λ k h=>fH h (bY k)⟩
 ·refine⟨0,?_,λ k h=>fH h (bY k)⟩
  simp[bT,o,az,ct]
def dT(l h:vR Nat)(x:Nat):Nat->Nat->af Nat
 |0,_=>none
 |fuel+1,m=>
  if m<=h.length then
   match l[b_ (x::h.take m)]? with
   |none=>none
   |some 0=>dT l h x fuel (m+1)
   |some (y+1)=>some y
  else none
def c8(l h:vR Nat)(x:Nat):af Nat:=dT l h x (h.length+1) 0
def dq(h l:vR Nat):Nat->af (vR Nat)
 |0=>some []
 |k+1=>
  match dq h l k,c8 h l k with
  |some acc,some v=>some (acc++[v])
  |_,_=>none
def dH(l o h:vR Nat)(x:Nat):Nat->Nat->af Nat
 |0,_=>none
 |fuel+1,k=>
  match dq o h k with
  |none=>none
  |some prefGH=>
   match c8 l h (b_ (x::prefGH))with
   |none=>none
   |some 0=>dH l o h x fuel (k+1)
   |some (y+1)=>some y
def iK(l o h:vR Nat)(x:Nat):Nat :=
 match dH l o h x (h.length+1) 0 with
 |none=>0
 |some y=>y+1
def sQ:bk:=hO λ l h=>
  match bP l with
  |code2::prefG=>
   match bP code2 with
   |x::prefH=>
    if h.length<prefH.length then 0
    else if prefG.length<prefH.length then 1
    else iK (h.take prefH.length) (prefG.take prefH.length) prefH x+2
   |[]=>2
  |[]=>2
lemma j9:aa λ p:(vR Nat×vR Nat)×Nat=>c8 p.1.1 p.1.2 p.2:=by
 let a (p:(vR Nat×vR Nat)×Nat) (b:af Nat) (f:Nat):af Nat :=
  match p.1.1[b_ (p.2::p.1.2.take (p.1.2.length-f))]? with
  |none=>none|some 0=>b|some (y+1)=>some y
 have o:aa λ q:((vR Nat×vR Nat)×Nat)×af Nat×Nat=>a q.1 q.2.1 q.2.2:=by
  have l:=snd.comp (fst.comp (fst (α:=(vR Nat×vR Nat)×Nat) (β:=af Nat×Nat)));have g:=list_getElem?.comp (fst.comp (fst.comp .fst)) (ga.comp (list_cons.comp (snd.comp .fst) (Primrec.list_take.comp (nat_sub.comp (list_length.comp l) (snd.comp .snd)) l)))
  exact(cP g (.const none) (aT .snd (fst.comp (snd.comp .fst)) (option_some.comp (snd (α:=(((vR Nat×vR Nat)×Nat)×af Nat×Nat)×Nat) (β:=Nat))).to₂).to₂).of_eq
   λ q=>by dsimp only[a];rcases q.1.1.1[_]? with _|(_|_)<;>rfl
 refine(list_foldl (list_range.comp (succ.comp (list_length.comp (snd.comp .fst)))) (.const none) o.to₂).of_eq λ⟨⟨pf,l⟩,x⟩=>?_
 suffices ∀n≤l.length+1,(zO n).foldl (a ((pf,l),x)) none=dT pf l x n (l.length+1-n)by
  have h:=this (l.length+1) le_rfl;rw[Nat.sub_self]at h;exact h
 intro n;induction n with
 |zero=>exact λ _=>rfl
 |succ f b=>
  intro D;simp only[zk,zh,zi,zj,dT,zx,a,Nat.sub_le,↓reduceIte]
  rcases pf[_]? with _|(_|_)
  ·rfl
  ·rw[show l.length-f+1=l.length+1-f by omega];exact b (cG D)
  ·rfl
lemma mM:aa (λ p:(vR Nat×vR Nat)×Nat=>dq p.1.1 p.1.2 p.2):=by
 let h:(vR Nat×vR Nat)->af (vR Nat)->Nat->af (vR Nat):=λ p E k=>
  match E,c8 p.1 p.2 k with
  |some acc,some v=>some (acc++[v])
  |_,_=>none
 have l:aa (λ q:((vR Nat×vR Nat)×Nat)×(af (vR Nat)×Nat)=>
  h q.1.1 q.2.1 q.2.2):=by
  have G:aa (λ q:((vR Nat×vR Nat)×Nat)×(af (vR Nat)×Nat)=>c8 q.1.1.1 q.1.1.2 q.2.2):=j9.comp (pair (fst.comp fst) (snd.comp snd));have o:aa (λ u:((((vR Nat×vR Nat)×Nat)×(af (vR Nat)×Nat))×vR Nat)×Nat=>some (u.1.2++[u.2])):=option_some.comp (list_append.comp (snd.comp fst) (list_cons.comp snd (cS ([]:vR Nat))));have D:aa (λ w:(((vR Nat×vR Nat)×Nat)×(af (vR Nat)×Nat))×vR Nat=>Option.casesOn (motive:=λ _=>af (vR Nat)) (c8 w.1.1.1.1 w.1.1.1.2 w.1.2.2) none λ v=>some (w.2++[v])):=cP (G.comp fst) (cS (none:af (vR Nat))) o.to₂;refine(cP (fst.comp snd) (cS (none:af (vR Nat))) D.to₂).of_eq λ q=>?_
  dsimp only[h]
  cases q.2.1 with
  |none=>rfl
  |some _=>cases c8 q.1.1.1 q.1.1.2 q.2.2<;>rfl
 refine(list_foldl (list_range.comp snd) (cS (some ([]:vR Nat))) l.to₂).of_eq λ⟨⟨pf,pg⟩,k⟩=>?_
 induction k with
 |zero=>rfl
 |succ k E=>
  simp only[zk,zh,zi,zj,dq];rw[E]
def kY(D o h:vR Nat)(x:Nat)(l:af Nat)(f:Nat):af Nat :=
 match dq o h (h.length-f)with
 |none=>none
 |some prefGH=>
  match c8 D h (b_ (x::prefGH))with
  |none=>none
  |some 0=>l
  |some (y+1)=>some y
lemma lZ:aa (λ p:((vR Nat×vR Nat)×(Nat×af Nat))×vR Nat=>match c8 p.1.1.1 p.1.1.2 (b_ (p.1.2.1::p.2))with
 |none=>none
 |some 0=>p.1.2.2
 |some (y+1)=>some y):=by
 have o:=fst (α:=(vR Nat×vR Nat)×(Nat×af Nat)) (β:=vR Nat);have l:aa (λ p:((vR Nat×vR Nat)×(Nat×af Nat))×vR Nat=>c8 p.1.1.1 p.1.1.2 (b_ (p.1.2.1::p.2))):=j9.comp (pair (fst.comp o) (ga.comp (list_cons.comp (fst.comp (snd.comp o)) snd)));have h:aa (λ u:(((vR Nat×vR Nat)×(Nat×af Nat))×vR Nat)×Nat=>Nat.casesOn (motive:=λ _=>af Nat) u.2 u.1.1.2.2 some):=aT snd (snd.comp (snd.comp (fst.comp fst))) (option_some.comp (snd (α:=(((vR Nat×vR Nat)×(Nat×af Nat))×vR Nat)×Nat) (β:=Nat))).to₂;refine(cP l (cS (none:af Nat)) h.to₂).of_eq λ p=>?_
 cases c8 p.1.1.1 p.1.1.2 (b_ (p.1.2.1::p.2))with
 |none=>rfl
 |some v=>cases v<;>rfl
lemma nH:aa (λ q:(((vR Nat×vR Nat)×vR Nat)×Nat)×(af Nat×Nat)=>kY q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2):=by
 have J:=fst (α:=((vR Nat×vR Nat)×vR Nat)×Nat) (β:=af Nat×Nat);have G:=snd (α:=((vR Nat×vR Nat)×vR Nat)×Nat) (β:=af Nat×Nat);have E:=fst.comp J;have h:=fst.comp E;have l:=snd.comp E;have o:aa (λ q:(((vR Nat×vR Nat)×vR Nat)×Nat)×(af Nat×Nat)=>dq q.1.1.1.2 q.1.1.2 (q.1.1.2.length-q.2.2)):=mM.comp (pair (pair (snd.comp h) l) (nat_sub.comp (list_length.comp l) (snd.comp G)));have D:aa (λ q:(((vR Nat×vR Nat)×vR Nat)×Nat)×(af Nat×Nat)=>((q.1.1.1.1,q.1.1.2),(q.1.2,q.2.1))):=pair (pair (fst.comp h) l) (pair (snd.comp J) (fst.comp G))
 exact(cP o (cS (none:af Nat)) (lZ.comp (pair (D.comp fst) snd)).to₂).of_eq
  λ q=>by dsimp only[kY];cases dq q.1.1.1.2 q.1.1.2 _<;>rfl
lemma nI:aa (λ p:((vR Nat×vR Nat)×vR Nat)×Nat=>iK p.1.1.1 p.1.1.2 p.1.2 p.2):=by
 have h:aa (λ p:((vR Nat×vR Nat)×vR Nat)×Nat=>(zO (p.1.2.length+1)).foldl (kY p.1.1.1 p.1.1.2 p.1.2 p.2) none):=list_foldl (list_range.comp (succ.comp (list_length.comp (snd.comp fst)))) (cS (none:af Nat)) nH.to₂;refine(cP h (cS 0) (succ.comp snd).to₂).of_eq λ⟨⟨⟨pf,pg⟩,ph⟩,x⟩=>?_
 have o:∀ n,n<=ph.length+1->(zO n).foldl (kY pf pg ph x) none =
   dH pf pg ph x n (ph.length+1-n):=by
  intro n;induction n with
  |zero=>intro _;rfl
  |succ f ih=>
   intro E;have G:ph.length+1-(f+1)=ph.length-f:=zx ph.length f;have l:ph.length-f+1=ph.length+1-f:=by omega
   simp only[zk,zh,zi,zj,dH,G,kY]
   cases dq pg ph (ph.length-f)with
   |none=>rfl
   |some prefGH=>
    dsimp only
    cases c8 pf ph (b_ (x::prefGH))with
    |none=>rfl
    |some v=>cases v with
     |zero=>dsimp only;rw[l];exact ih (Nat.le_of_succ_le E)
     |succ _=>rfl
 have D:=o (ph.length+1) (le_refl _);rw[Nat.sub_self]at D;dsimp only[iK];rw[D];cases dH pf pg ph x (ph.length+1) 0<;>rfl
lemma qJ:bu sQ:=by
 refine aW (dS ?_)
 have E:aa (λ w:((Nat×vR Nat)×(Nat×vR Nat))×(Nat×vR Nat)=>if w.1.1.2.length<w.2.2.length then 0 else if w.1.2.2.length<w.2.2.length then 1 else iK (w.1.1.2.take w.2.2.length) (w.1.2.2.take w.2.2.length)
   w.2.2 w.2.1+2):=by
  have J:=fst (α:=(Nat×vR Nat)×(Nat×vR Nat)) (β:=Nat×vR Nat);have o:=snd (α:=(Nat×vR Nat)×(Nat×vR Nat)) (β:=Nat×vR Nat);have qY:=snd.comp (fst.comp J);have D:=snd.comp (snd.comp J);have qS:=fst.comp o;have jx:=snd.comp o;have h:=list_length.comp jx;have l:=nI.comp (pair (pair (pair (Primrec.list_take.comp h qY) (Primrec.list_take.comp h D)) jx) qS);exact cL (nat_lt.comp (list_length.comp qY) h) (cS 0) (cL (nat_lt.comp (list_length.comp D) h) (cS 1) (succ.comp (succ.comp l)))
 have G:=cM (du.comp (fst.comp (snd (α:=Nat×vR Nat) (β:=Nat×vR Nat)))) (cS 2) E.to₂;refine(cM (du.comp (fst (α:=Nat) (β:=vR Nat))) (cS 2) G.to₂).of_eq λ⟨c1,pf⟩=>?_
 cases bP c1 with
 |nil=>rfl
 |cons c2 pg=>
  dsimp only
  cases h2:bP c2 with
  |nil=>rfl
  |cons x ph=>rfl
lemma jy(g:bk){m n:Nat}(h:m<=n):(az g n).take m=az g m:=by simp[az,←List.map_take,List.take_range,Nat.min_eq_left h]
lemma jm(f g:bk)(M x y:Nat)(qS:c8 (az f M) (az g M) x=some y):fN f g x y:=by
 have J:∀ l m,(∀k<m,bT f g x k=0)->
  dT (az f M) (az g M) x l m=some y->fN f g x y:=by
  intro l
  induction l with
  |zero=>intro _ _ h;simp[dT]at h
  |succ l ih=>
   intro m o h;simp only[dT]at h;have G:(az g M).length=M:=by simp[az]
   split_ifs at h with hm
   ·rw[G]at hm
    rw[jy g hm]at h
    cases hget:(az f M)[b_ (x::az g m)]? with
    |none=>rw[hget]at h;simp at h
    |some v=>
     rw[hget]at h
     have qY:f (b_ (x::az g m))=v:=by
      obtain⟨D,E⟩:=List.getElem?_eq_some_iff.mp hget
      simpa[az]using E
     cases v with
     |zero=>
      refine ih (m+1) (λ k jx=>?_) h
      rcases cI jx with D|rfl
      ·exact o k D
      ·exact qY
     |succ y'=>
      cases Option.some.inj h
      exact⟨m,qY,o⟩
 exact J (M+1) 0 (λ k jx=>fH jx (bY k)) (by
  simpa[c8,az]using qS)
lemma hX{f g:bk}{x y:Nat}(G:fN f g x y):∃M₀,∀qS≥M₀,c8 (az f qS) (az g qS) x=some y:=by
 obtain⟨m,qY,E⟩:=G;let D:Nat->Nat:=λ k=>b_ (x::az g k);let M:=max m (((zO (m+1)).map D).foldr max 0)+1;refine⟨M,λ qS hN=>?_⟩;have U:m<qS:=aG (bI (cc _ _)) hN
 have qk:∀k≤m,D k<qS:=by
  have hS:∀(l:vR Nat) a,a∈l->a<=l.foldr max 0:=by
   intro l;induction l with
   |nil=>intro _ h;cases h
   |cons b l ih=>
    intro a h;rcases al h with rfl|h
    exacts[cc _ _,(ih _ h).trans (cj _ _)]
  exact λ k qZ=>aG (bI ((hS _ (D k) (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩)).trans (cj m _))) hN
 have gf {k}(qZ:k<=m):(az f qS)[b_ (x::(az g qS).take k)]?=some (f (D k)):=by
  rw[jy g (by omega:k<=qS)];dsimp only[az];rw[zg,zf];· rfl
  exact qk k qZ
 have o:(az g qS).length=qS:=by simp[az]
 have qn:∀d≤m,dT (az f qS) (az g qS) x (qS+1-(m-d)) (m-d)=some y:=by
  intro d;induction d with
  |zero=>
   intro _;obtain⟨u,J⟩:∃u,qS+1-m=u+1:=⟨qS-m,by omega⟩;rw[Nat.sub_zero,J,dT,if_pos (by omega),gf le_rfl];dsimp only[bT]at qY;rw[qY]
  |succ d ih=>
   intro hd;obtain⟨u,J⟩:∃u,qS+1-(m-(d+1))=u+1:=⟨qS-(m-(d+1)),by omega⟩;have jx:=E (m-(d+1)) (by omega);simp only[bT]at jx
   rw[J,dT,if_pos (by omega),gf (k:=m-(d+1)) (by omega),jx,
    show m-(d+1)+1=m-d by omega,show u=qS+1-(m-d)by omega];exact ih (by omega)
 simpa[c8,o]using qn m le_rfl
lemma kB{g h D:bk}(o:dK g h D):∀ k M l,dq (az g M) (az h M) k=some l->l=az D k
 |0,_,_,hs=>by cases Option.some.inj hs;rfl
 |k+1,M,l,hs=>by
  simp only[dq]at hs
  cases hc:dq (az g M) (az h M) k with
  |none=>rw[hc]at hs;simp at hs
  |some acc=>
   cases hp:c8 (az g M) (az h M) k with
   |none=>rw[hc,hp]at hs;simp at hs
   |some v=>
    rw[hc,hp]at hs;cases Option.some.inj hs
    rw[kB o k M acc hc,eB (jm g h M k v hp) (o k)];simp[az,zk]
lemma gY{g h o:bk}(l:dK g h o):∀ k,∃M₀,∀M≥M₀,dq (az g M) (az h M) k=some (az o k)
 |0=>⟨0,λ _ _=>rfl⟩
 |k+1=>by
  obtain⟨M₁,hM₁⟩:=gY l k;rcases hX (l k)with⟨M₂,hM₂⟩;refine⟨max M₁ M₂,λ M hM=>?_⟩;have D:=hM₁ M (b6 (cz _ _) hM);have E:=hM₂ M (b6 (cq _ _) hM);simp only[dq,D,E];exact ay some (by simp[az,zk])
lemma ol(f g:bk):∃E J,dK sQ f E/\dK E g J/\∀ h qZ o r,dK f h qZ->dK g h o->dK qZ o r->dK J h r:=by
 let E:bk:=λ i=>match bP i with
  |jx::pg=>match bP jx with
   |x::ph=>if pg.length<ph.length then 0 else iK (az f ph.length) (pg.take ph.length) ph x+1
   |[]=>1
  |[]=>1
 let J:bk:=λ jx=>match bP jx with
  |x::ph=>iK (az f ph.length) (az g ph.length) ph x|[]=>0
 refine⟨E,J,λ i=>?_,λ jx=>?_,λ h qZ o r G qY hr x=>?_⟩
 ·cases e1:bP i with
  |nil=>exact⟨0,by simp[E,sQ,bj,e1],λ _ h=>nomatch h⟩
  |cons jx pg=>cases e2:bP jx with
   |nil=>exact⟨0,by simp[E,sQ,bj,e1,e2],λ _ h=>nomatch h⟩
   |cons x ph=>
    refine⟨ph.length,?_,λ k qn=>by simp[sQ,bj,e1,e2,az,qn]⟩
    simp only[E,sQ,bj,e1,e2,show(az f ph.length).length=ph.length by simp[az],rO,↓reduceIte,jy f le_rfl];split_ifs<;>rfl
 ·cases e2:bP jx with
  |nil=>exact⟨0,by simp[J,bT,E,ct,e2],λ _ h=>nomatch h⟩
  |cons x ph=>exact⟨ph.length,by simp[J,bT,E,ct,e2,show(az g ph.length).length=ph.length by simp[az],jy g le_rfl],
   λ k qn=>by simp[bT,E,ct,e2,az,qn]⟩
 ·refine kX (λ M=>?_) ?_
  ·simp only[bT,J,ct,show(az h M).length=M by simp[az],iK]
   cases hs:dH (az f M) (az g M) (az h M) x (M+1) 0 with
   |none=>exact bh rfl
   |some y=>
    suffices ∀ n k,(∀j<k,bT qZ o x j=0)->dH (az f M) (az g M) (az h M) x n k=some y->fN qZ o x y from
     a4 (ay Nat.succ (eB (this _ 0 (λ _ h=>nomatch h) hs) (hr x)))
    intro n;induction n with
    |zero=>simp[dH]
    |succ n ih=>
     intro k hp D;simp only[dH]at D;rcases hc:dq (az g M) (az h M) k with _|pg<;>rw[hc]at D;· cases D
     dsimp only at D;rw[kB qY k M _ hc]at D;rcases h0:c8 (az f M) (az h M) (b_ (x::az o k))with _|(_|y')
     ·rw[h0]at D;cases D
     ·rw[h0]at D;exact ih (k+1) (λ j U=>(cI U).elim (hp j) λ e=>e▸eB (G _) (jm f h M _ 0 h0)) D
     ·rw[h0]at D;exact Option.some.inj D▸⟨k,eB (G _) (jm f h M _ _ h0),hp⟩
  ·obtain⟨k,qn,a0⟩:=hr x
   have qk:∀ t,∃qS,∀M≥qS,∀j≤t,dq (az g M) (az h M) j=some (az o j)/\
    c8 (az f M) (az h M) (b_ (x::az o j))=some (bT qZ o x j):=λ t=>by
    induction t with
    |zero=>
     rcases gY qY 0 with⟨a,qk⟩;rcases hX (G (b_ (x::az o 0)))with⟨b,hb⟩
     exact⟨max a b,λ M hM j U=>by cases iA U;exact⟨qk M (zr hM),hb M (zt hM)⟩⟩
    |succ t ih=>
     obtain⟨c,hc⟩:=ih;rcases gY qY (t+1)with⟨a,qk⟩;rcases hX (G (b_ (x::az o (t+1))))with⟨b,hb⟩;exact⟨max c (max a b),λ M hM j U=>(zp U).elim (λ l=>hc M (zr hM) j (Nat.lt_succ_iff.mp l)) λ e=>e▸⟨qk M (zr (zt hM)),hb M (zt (zt hM))⟩⟩
   obtain⟨qS,hN⟩:=qk k;let M:=max qS k;refine⟨M,?_⟩
   suffices ∀d≤k,dH (az f M) (az g M) (az h M) x (M+1-(k-d)) (k-d)=some (r x)by
    have:=this k le_rfl;rw[Nat.sub_self,Nat.sub_zero]at this;simp[bT,J,ct,iK,show(az h M).length=M by simp[az],this]
   intro d;induction d with
   |zero=>
    intro _;obtain⟨c,p⟩:=hN M (cz _ _) k le_rfl
    rw[Nat.sub_zero,show M+1-k=M-k+1 by omega];simp[dH,c,p,qn]
   |succ d ih=>
    intro hd;let j:=k-(d+1);rcases hN M (cz _ _) j (by omega)with⟨c,p⟩;rw[show k-(d+1)=j from rfl,show M+1-j=(M+1-(k-d))+1 by omega];simp[dH,c,p,a0 j (by omega),show j+1=k-d by omega,ih (by omega)]
def qr:bk:=hO λ x h=>match h[x]? with|some y=>y+1|none=>0
lemma nJ:aa qr:=dS ((cP (list_getElem?.comp snd fst)
  (cS 0) (succ.comp snd).to₂).of_eq λ p=>by
   cases p.2[p.1]?<;>rfl)
lemma t3:bu qr:=nJ.to_comp
lemma rT(a:bk):dK qr a a:=λ x=>
 ⟨x+1,by simp[bT,qr,hO,ct,az],
  λ k hk=>by simp[bT,qr,hO,ct,az,show ¬x<k by omega]⟩
def S{X:Type*}(env:Nat->X)(x:Nat)(v:X):Nat->X:=λ y=>if y=x then v else env y
def nK:bk:=hO λ x h=>
  match h[2*x]? with
  |some v=>v+1
  |none=>0
def nL:bk:=hO λ x h=>
  match h[2*x+1]? with
  |some v=>v+1
  |none=>0
def j_:bk:=hO λ l h=>
  match bP l with
  |k::prefG=>
   if k%2=0 then
    match h[k/2]? with
    |some v=>v+2
    |none=>0
   else
    match prefG[k/2]? with
    |some v=>v+2
    |none=>1
  |[]=>2
lemma q_:bu nK:=by
 refine aW (dS ?_);have h:aa (λ p:Nat×vR Nat=>p.2[2*p.1]?):=list_getElem?.comp snd (nat_mul.comp (cS 2) fst)
 exact(cP h (cS 0) (succ.comp snd).to₂).of_eq
  λ⟨x,p⟩=>by cases p[2*x]?<;>rfl
lemma rU(h:bk):dK nK h (nF h):=λ x=>by
 refine⟨2*x+1,?_,λ k hk=>?_⟩
 ·simp[nK,bj,az,nF]
 ·have l:(az h k)[2*x]?=none:=ak (by simp[az];omega)
  simp[nK,bj,l]
lemma ra:bu nL:=by
 refine aW (dS ?_);have h:aa (λ p:Nat×vR Nat=>p.2[2*p.1+1]?):=list_getElem?.comp snd (succ.comp (nat_mul.comp (cS 2) fst))
 exact(cP h (cS 0) (succ.comp snd).to₂).of_eq
  λ⟨x,p⟩=>by cases p[2*x+1]?<;>rfl
lemma rV(h:bk):dK nL h (oM h):=λ x=>by
 refine⟨2*x+2,?_,λ k hk=>?_⟩
 ·simp[nL,bj,az,oM]
 ·have l:(az h k)[2*x+1]?=none:=ak (by simp[az];omega)
  simp[nL,bj,l]
lemma qs:bu j_:=by
 refine aW (dS ?_)
 have E:aa (λ q:(Nat×vR Nat)×(Nat×vR Nat)=>if q.2.1%2=0 then Option.casesOn (motive:=λ _=>Nat) q.1.2[q.2.1/2]? 0 (· + 2)
  else Option.casesOn (motive:=λ _=>Nat) q.2.2[q.2.1/2]? 1 (· + 2)):=by
  have D:aa (λ q:(Nat×vR Nat)×Nat×vR Nat=>q.1.2):=snd.comp fst;have l:aa (λ q:(Nat×vR Nat)×Nat×vR Nat=>q.2.1):=fst.comp snd;have o:aa (λ q:(Nat×vR Nat)×Nat×vR Nat=>q.2.2):=snd.comp snd;have G:=nat_div.comp l (cS 2);have h:Primrec₂ (λ(_:(Nat×vR Nat)×Nat×vR Nat)(v:Nat)=>v+2):=(succ.comp (succ.comp snd)).to₂;exact cL (Primrec.eq.comp (nat_mod.comp l (cS 2)) (cS 0)) (cP (list_getElem?.comp D G) (cS 0) h) (cP (list_getElem?.comp o G) (cS 1) h)
 refine(cM (du.comp (fst (α:=Nat) (β:=vR Nat))) (cS 2) E.to₂).of_eq λ⟨c1,pf⟩=>?_
 cases bP c1 with
 |nil=>rfl
 |cons k pg=>
  by_cases l:k%2=0
  ·simp only[l,↓reduceIte];cases pf[k/2]?<;>rfl
  ·simp only[l,↓reduceIte];cases pg[k/2]?<;>rfl
lemma qt(f g:bk):∃l:bk,dK j_ f l/\dK l g (gS f g):=by
 let l:bk:=λ h=>
  match bP h with
  |k::prefG=>
   if k%2=0 then f (k/2)+1
   else
    match prefG[k/2]? with
    |some v=>v+1
    |none=>0
  |[]=>1
 refine⟨l,λ h=>?_,λ k=>?_⟩
 ·simp only[l]
  cases hc:bP h with
  |nil=>
   exact⟨0,by simp[j_,bj,hc],λ j D=>fH D (bY j)⟩
  |cons k prefG=>
   by_cases o:k%2=0
   ·refine⟨k/2+1,?_,λ j D=>?_⟩
    ·simp[j_,bj,hc,o,az]
    ·have E:(az f j)[k/2]?=none:=ak (by simp[az];omega)
     simp[j_,bj,hc,o,E]
   ·refine⟨0,?_,λ j D=>fH D (bY j)⟩
    simp only[j_,bj,hc,o,↓reduceIte];cases prefG[k/2]?<;>rfl
 ·by_cases o:k%2=0
  ·exact⟨0,by simp[bT,l,ct,o,gS],
    λ j D=>fH D (bY j)⟩
  ·refine⟨k/2+1,?_,λ j D=>?_⟩
   ·simp[bT,l,ct,o,az,gS]
   ·have E:(az g j)[k/2]?=none:=ak (by simp[az];omega)
    simp[bT,l,ct,o,E]
def jn:bk:=hO λ s h=>
  match h[0]? with
  |none=>0
  |some 0=>qq s+1
  |some (_+1)=>
   match bP s with
   |[x]=>qr x+2
   |_=>1
lemma pA:bu jn:=by
 refine aW (dS ?_)
 have l:aa (λ s:Nat=>
  match bP s with
  |[x]=>qr x+2
  |_=>1):=by
  have o:=cM (snd.comp (snd (α:=Nat) (β:=Nat×vR Nat))) (succ.comp (succ.comp (nJ.comp (fst.comp snd)))) (cS 1).to₂;refine(cM du (cS 1) o.to₂).of_eq λ s=>?_
  cases bP s with
  |nil=>rfl
  |cons x tl=>cases tl<;>rfl
 have D:aa (λ p:Nat×vR Nat=>p.2[0]?):=list_getElem?.comp snd (cS 0);have h:=aT (snd (α:=Nat×vR Nat) (β:=Nat)) (succ.comp (nG.comp (fst.comp fst))) (l.comp (fst.comp (fst.comp fst))).to₂;refine(cP D (cS 0) h.to₂).of_eq λ⟨s,pref⟩=>?_
 cases pref[0]? with
 |none=>rfl
 |some v=>cases v<;>rfl
lemma pB(h a b:bk):∃r1 r2:bk,dK jn h r1/\dK r1 a r2/\dK r2 b (if h 0=0 then a else b):=by
 cases ht:h 0 with
 |zero=>
  obtain⟨G,l,o⟩:=ok a;refine⟨qq,G,λ s=>⟨1,?_,λ k D=>?_⟩,l,by simpa[ht]using o b⟩
  ·simp[jn,bj,az,ht]
  ·obtain rfl:k=0:=Nat.lt_one_iff.mp D;simp[jn,bj,az]
 |succ v=>
  let E:bk:=λ s=>
   match bP s with
   |[x]=>qr x+1
   |_=>0
  refine⟨E,qr,λ s=>⟨1,?_,λ k D=>?_⟩,λ x=>⟨0,?_,λ k D=>
   fH D (bY k)⟩,by simpa[ht]using rT b⟩
  ·simp only[jn,bj,az,List.range_one,List.map_cons,List.map_nil,zC,ht,E]
   cases bP s with
   |nil=>rfl
   |cons x tl=>cases tl<;>rfl
  ·obtain rfl:k=0:=Nat.lt_one_iff.mp D;simp[jn,bj,az]
  ·simp[bT,E,az,ct]
def jo(F:Nat->Nat):bk:=hO λ _ pref=>
  match pref[0]? with
  |none=>0
  |some n=>F n+1
lemma o4{F:Nat->Nat}(E:ad F):bu (jo F):=by
 have o:aa (λ h:Nat=>
  match bP h with
  |_::pref=>pref[0]?
  |[]=>none):=
  (cM du (cS (none:af Nat)) (list_getElem?.comp (snd.comp snd) (cS 0)).to₂).of_eq
   λ h=>by cases bP h<;>rfl
 have l:aa (λ h:Nat=>(bP h).isEmpty):=(cM du (cS true)
   (cS false).to₂).of_eq λ h=>by cases bP h<;>rfl
 have D:ad (λ h:Nat=>Option.casesOn (motive:=λ _=>Nat) (match bP h with|_::pref=>pref[0]?|[]=>none) 0 λ n=>F n+1):=Computable.option_casesOn o.to_comp (aU 0) (succ.to_comp.comp (E.comp jk)).to₂
 refine(dN l.to_comp (aU 1) D).of_eq λ h=>?_;simp only[jo,hO]
 cases bP h with
 |nil=>rfl
 |cons _ pref=>dsimp only[List.isEmpty,cond];cases pref[0]?<;>rfl
lemma pC(F:Nat->Nat)(g:bk):dK (jo F) g (fC (F (g 0))):=λ _=>
 ⟨1,by simp[jo,bj,az,fC],
  λ k h=>by obtain rfl:k=0:=Nat.lt_one_iff.mp h;simp[jo,bj,az]⟩
noncomputable def iL{F:Nat →. Nat}(h:Nat.Partrec F):bk :=
 let c:=choose (gh h)
 hO λ _ pref=>
  match pref[0]? with
  |none=>0
  |some n=>
   match zQ pref.length c n with
   |none=>0
   |some y=>y+1
lemma oo{F:Nat →. Nat}(D:Nat.Partrec F):bu (iL D):=by
 let c:=choose (gh D);refine aW (dS ?_);have l:aa (λ p:Nat×vR Nat=>p.2[0]?):=list_getElem?.comp snd (cS 0);have h:aa (λ q:(Nat×vR Nat)×Nat=>zQ q.1.2.length c q.2):=Code.primrec_evaln.comp (pair (pair (list_length.comp (snd.comp fst)) (cS c)) snd);have o:=cP h (cS 0) (succ.comp snd).to₂;refine(cP l (cS 0) o.to₂).of_eq λ⟨_,pref⟩=>?_
 cases pref[0]? with
 |none=>rfl
 |some n=>dsimp only;cases zQ pref.length c n<;>rfl
lemma o5{F:Nat →. Nat}(G:Nat.Partrec F)(g:bk){y:Nat}(qS:y∈F (g 0)):dK (iL G) g (fC y):=by
 let c:=choose (gh G);have qZ:c.eval=F:=bG (gh G);have l:y∈c.eval (g 0):=qZ.symm▸qS;obtain⟨k,qk⟩:=Code.evaln_complete.mp l;intro x;refine kX (λ m=>?_) ⟨max k 1,?_⟩
 ·cases m with
  |zero=>exact bh (by simp[iL,bj,az])
  |succ m=>
   simp only[iL,bj,az,List.range_succ_eq_map,List.map_cons,zC,List.length_cons,zl,List.length_range]
   cases h:zQ (m+1) c (g 0)with
   |none=>exact bh rfl
   |some y'=>
    have o:y'∈c.eval (g 0):=hV h;cases zH o l
    exact a4 rfl
 ·have U:1<=max k 1:=cq k 1
  have J:k<=max k 1:=cz k 1;have h:zQ (max k 1) c (g 0)=some y:=aE J qk;obtain⟨D,jx⟩:∃D,max k 1=D+1:=⟨max k 1-1,by omega⟩;have E:(az g (D+1)).length=D+1:=by simp[az]
  have qY:(az g (D+1))[0]?=some (g 0):=by simp[az]
  rw[jx]at h ⊢;simp only[iL,c,bj,qY,E,h,fC]
def cO:Nat->Nat->Code
 |0,_=>Code.zero
 |_+1,0=>Code.zero
 |_+1,1=>Code.succ
 |_+1,2=>Code.left
 |_+1,3=>Code.right
 |fuel+1,n+4=>
  let u:=unpair (n/4)
  if n%4=0 then Code.pair (cO fuel u.1) (cO fuel u.2)
  else if n%4=1 then Code.comp (cO fuel u.1) (cO fuel u.2)
  else if n%4=2 then Code.prec (cO fuel u.1) (cO fuel u.2)
  else Code.rfind' (cO fuel (n/4))
def ap(n:Nat):Code:=cO (n+1) n
lemma dE:∀{f₁ f₂ n:Nat},n<f₁->n<f₂->cO f₁ n=cO f₂ n
 |0,_,_,h1,_=>absurd h1 (bY _)
 |_+1,0,_,_,h2=>absurd h2 (bY _)
 |_+1,_+1,0,_,_=>rfl
 |_+1,_+1,1,_,_=>rfl
 |_+1,_+1,2,_,_=>rfl
 |_+1,_+1,3,_,_=>rfl
 |f₁+1,f₂+1,n+4,h1,h2=>by
  have h:n/4<n+3:=by omega
  have hl:(unpair (n/4)).1<n+3:=bS (ii _) h;have hr:(unpair (n/4)).2<n+3:=bS (g_ _) h;have o:=dE (f₁:=f₁) (f₂:=f₂) (n:=(unpair (n/4)).1) (by omega) (by omega);have D:=dE (f₁:=f₁) (f₂:=f₂) (n:=(unpair (n/4)).2) (by omega) (by omega);have l:=dE (f₁:=f₁) (f₂:=f₂) (n:=n/4) (by omega) (by omega);simp only[cO,o,D,l]
@[simp] theorem oq:ap 0=Code.zero:=rfl
@[simp] theorem lQ:ap 1=Code.succ:=rfl
@[simp] theorem lR:ap 2=Code.left:=rfl
@[simp] theorem kC:ap 3=Code.right:=rfl
lemma dO(n:Nat):ap (n+4)=if n%4=0 then Code.pair (ap (unpair (n/4)).1) (ap (unpair (n/4)).2) else if n%4=1 then Code.comp (ap (unpair (n/4)).1) (ap (unpair (n/4)).2) else if n%4=2 then Code.prec (ap (unpair (n/4)).1) (ap (unpair (n/4)).2) else Code.rfind' (ap (n/4)):=by
 have h:n/4<n+4:=by omega
 have D:=dE (n:=(unpair (n/4)).1) (bS (ii _) h) (bN _);have o:=dE (n:=(unpair (n/4)).2) (bS (g_ _) h) (bN _);have l:=dE (n:=n/4) h (bN _);simp only[ap,cO,D,o,l]
def a7:Code->Nat
 |Code.zero=>0
 |Code.succ=>1
 |Code.left=>2
 |Code.right=>3
 |Code.pair cf cg=>4*Nat.pair (a7 cf) (a7 cg)+4
 |Code.comp cf cg=>4*Nat.pair (a7 cf) (a7 cg)+5
 |Code.prec cf cg=>4*Nat.pair (a7 cf) (a7 cg)+6
 |Code.rfind' cf=>4*a7 cf+7
lemma bV:∀c:Code,ap (a7 c)=c
 |Code.zero=>by rfl
 |Code.succ=>by rfl
 |Code.left=>by rfl
 |Code.right=>by rfl
 |Code.pair cf cg=>by have h:a7 (Code.pair cf cg)=(4*Nat.pair (a7 cf) (a7 cg))+4:=rfl;rw[h,dO];simp[bV cf,bV cg]
 |Code.comp cf cg=>by
  have h:a7 (Code.comp cf cg)=
   (4*Nat.pair (a7 cf) (a7 cg)+1)+4:=by rfl
  rw[h,dO];have l:(4*Nat.pair (a7 cf) (a7 cg)+1)%4=1:=by omega
  have o:(4*Nat.pair (a7 cf) (a7 cg)+1)/4 =
   Nat.pair (a7 cf) (a7 cg):=by omega
  simp[l,o,bV cf,bV cg]
 |Code.prec cf cg=>by
  have h:a7 (Code.prec cf cg)=
   (4*Nat.pair (a7 cf) (a7 cg)+2)+4:=by rfl
  rw[h,dO];have l:(4*Nat.pair (a7 cf) (a7 cg)+2)%4=2:=by omega
  have o:(4*Nat.pair (a7 cf) (a7 cg)+2)/4 =
   Nat.pair (a7 cf) (a7 cg):=by omega
  simp[l,o,bV cf,bV cg]
 |Code.rfind' cf=>by
  have h:a7 (Code.rfind' cf)=(4*a7 cf+3)+4:=by rfl
  rw[h,dO];have l:(4*a7 cf+3)%4=3:=by omega
  have o:(4*a7 cf+3)/4=a7 cf:=by omega
  simp[l,o,bV cf]
lemma f7:aa ap:=by
 open Nat.Partrec.Code in
 let b (a:vR Code) (j:Nat):vR Code:=a++[if j=0 then zero else if j=1 then succ else if j=2 then left else if j=3 then right else
  let m:=j-4;let q:=m/4;let o:=a.getD q.unpair.1 zero;let D:=a.getD q.unpair.2 zero
  if m%4=0 then o.pair D else if m%4=1 then o.comp D
  else if m%4=2 then o.prec D else(a.getD q zero).rfind']
 let tb (n:Nat):=(zO n).foldl b []
 have d (n):tb (n+1)=b (tb n) n:=by simp[tb,zk]
 have c (n):(tb n).length=n:=by induction n with|zero=>rfl|succ n ih=>simp[d,b,ih]
 have hg (n):∀k<n,(tb n).getD k .zero=ap k:=by
  induction n with
  |zero=>intro _ h;nomatch h
  |succ n ih=>
   intro k hk;rw[d];simp only[b,zz]
   rcases cI hk with l|rfl
   ·rw[zd (by rw[c];exact l),←List.getD_eq_getElem?_getD];exact ih k l
   ·rw[ze (by rw[c]),c,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
    match k with
    |0|1|2|3=>rfl
    |m+4=>
     have G:m/4<m+4:=by omega
     have jx:=ih _ (aR (ii _) G);have J:=ih _ (aR (g_ _) G);have qS:=ih _ G;simp only[zz]at jx J qS
     rw[dO];simp[jx,J,qS]
 have qk:aa λ p:vR Code×Nat=>b p.1 p.2:=by
  open Nat.Partrec.Code in
  have qZ:=nat_sub.comp (snd (α:=vR Code) (β:=Nat)) (.const 4);have qY:=nat_div.comp qZ (.const 4);have E:=nat_mod.comp qZ (.const 4);have U:=zU.comp qY;have o:=eH .fst (fst.comp U) (.const zero);have D:=eH .fst (snd.comp U) (.const zero);have qn:=cL (Primrec.eq.comp .snd (.const 0)) (.const zero) (cL (Primrec.eq.comp .snd (.const 1)) (.const succ) (cL (Primrec.eq.comp .snd (.const 2)) (.const left) (cL (Primrec.eq.comp .snd (.const 3)) (.const right) (cL (Primrec.eq.comp E (.const 0)) (primrec₂_pair.comp o D) (cL (Primrec.eq.comp E (.const 1)) (primrec₂_comp.comp o D) (cL (Primrec.eq.comp E (.const 2)) (primrec₂_prec.comp o D) (primrec_rfind'.comp (eH .fst qY (.const zero)))))))));exact list_append.comp .fst (list_cons.comp qn (.const []))
 exact(eH ((list_foldl .list_range (.const []) (qk.comp .snd).to₂).comp .succ) .id (.const .zero)).of_eq λ n=>hg (n+1) n (bN n)
lemma kZ:jD sO:=⟨λ _ _=>trivial,λ _ _ _ _ _ _=>trivial⟩
lemma gb{f:bk}(o:bu f)(g:bk):eR f g:=by
 obtain⟨D,h,l⟩:=ok f;exact⟨D,eY qI o h,l g⟩
lemma eX{f₁ f₂ g h:bk}(G:eR f₁ g)(jx:eR f₂ g)(l:dK f₁ f₂ h):eR h g:=by
 obtain⟨e₁,he₁,ha₁⟩:=G;obtain⟨e₂,he₂,ha₂⟩:=jx;obtain⟨s1,J,o,E,D⟩:=ol e₁ e₂;exact⟨J,eY (eY qJ he₁ o) he₂ E,D g f₁ f₂ h ha₁ ha₂ l⟩
def fV(e x s:Nat)(h:Nat->vU):Nat->Nat->af (Nat×Nat)
 |0,_=>none
 |fuel+1,m=>
  let q:=b_ (x::(zO m).map λ k=>if h k then 1 else 0)
  match zQ s (ap e) q with
  |none=>none
  |some 0=>fV e x s h fuel (m+1)
  |some (y+1)=>some (y,m)
def iY(e x s:Nat)(h:Nat->vU):af (Nat×Nat):=fV e x s h (s+1) 0
abbrev i3:Type:=vR (Nat×Nat)×vR (Nat×vU×Nat)
def dv(h:vR (Nat×Nat))(n q:Nat):vU :=
 let u:=unpair q
 (!Nat.beq u.1 n)&&h.any λ p=>Nat.beq p.1 u.1&&Nat.beq p.2 u.2
def eN(h:vR (Nat×vU×Nat))(p:Nat):Nat:=(h.take p).foldl (λ l r=>max l r.2.2) 0
def eU(s:Nat)(l:vR (Nat×Nat))(h:vR (Nat×vU×Nat)):af (Nat×Nat):=(zO s).findSome? λ p=>
  let r:=h.getD p (0,true,0)
  if r.2.1 then none
  else
   let u:=unpair p;let x:=Nat.pair p r.1
   match iY u.2 x s (dv l u.1)with
   |some (0,use)=>some (p,use)
   |_=>none
def il(s:Nat)(h:i3):i3 :=
 let reqs1:=h.2++[(eN h.2 s+1,false,0)]
 match eU s h.1 reqs1 with
 |none=>(h.1,reqs1)
 |some (p,use)=>
  let rp:=reqs1.getD p (0,false,0);let x:=Nat.pair p rp.1;let en':=((unpair p).1,x)::h.1;let bnd:=max (eN reqs1 p) use
  let reqs':=(zO (s+1)).map λ q=>
   let rq:=reqs1.getD q (0,false,0)
   if q<p then rq
   else if q=p then(rq.1,true,use)
   else(max rq.1 bnd+1,false,0)
  (en',reqs')
def bx:Nat->i3
 |0=>([],[])
 |s+1=>il s (bx s)
def f8(n j s:Nat):vU:=(bx s).1.any λ p=>Nat.beq p.1 n&&Nat.beq p.2 j
def fI(n:Nat):Set Nat:={j|∃s:Nat,f8 n j s=true}
def gL(n:Nat):Set Nat:={q|(unpair q).1≠n/\(unpair q).2∈fI (unpair q).1}
lemma nM:aa (λ z:(vR (Nat×Nat)×Nat)×Nat=>dv z.1.1 z.1.2 z.2):=by
 have qY:=zU.comp (snd (α:=vR (Nat×Nat)×Nat) (β:=Nat));have jx:=Primrec.not.comp (cV.comp (fst.comp qY) (snd.comp fst))
 have h:aa (λ w:((vR (Nat×Nat)×Nat)×Nat)×(vU×(Nat×Nat))=>
  w.2.1||(Nat.beq w.2.2.1 (unpair w.1.2).1 &&
   Nat.beq w.2.2.2 (unpair w.1.2).2)):=by
  have E:=zU.comp (snd.comp (fst (α:=(vR (Nat×Nat)×Nat)×Nat) (β:=vU×(Nat×Nat))));have D:=snd.comp (snd (α:=(vR (Nat×Nat)×Nat)×Nat) (β:=vU×(Nat×Nat)));exact Primrec.or.comp (fst.comp snd) (Primrec.and.comp (cV.comp (fst.comp D) (fst.comp E)) (cV.comp (snd.comp D) (snd.comp E)))
 have l:aa (λ z:(vR (Nat×Nat)×Nat)×Nat=>z.1.1.foldl (λ o p=>o||(Nat.beq p.1 (unpair z.2).1 && Nat.beq p.2 (unpair z.2).2)) false):=list_foldl (fst.comp fst) (cS false) h.to₂
 have G:aa (λ z:(vR (Nat×Nat)×Nat)×Nat=>z.1.1.any λ p=>Nat.beq p.1 (unpair z.2).1 &&
   Nat.beq p.2 (unpair z.2).2):=l.of_eq λ z=>by
  generalize z.1.1=ls
  have J:∀b:vU,ls.foldl (λ o p=>o||(Nat.beq p.1 (unpair z.2).1 &&
   Nat.beq p.2 (unpair z.2).2)) b=(b||ls.any λ p=>
   Nat.beq p.1 (unpair z.2).1&&Nat.beq p.2 (unpair z.2).2):=by
   induction ls with
   |nil=>intro b;simp
   |cons _ _ ih=>intro b;simp[ih,Bool.or_assoc]
  simp[J]
 exact Primrec.and.comp jx G
def kD(e x s:Nat)(l:vR (Nat×Nat))(n:Nat)(h:af (Nat×Nat))(f:Nat):af (Nat×Nat):=
 let m:=s-f;let q:=b_ (x::(zO m).map λ k=>if dv l n k then 1 else 0)
 match Code.evaln s (ap e) q with
 |none=>none
 |some 0=>h
 |some (y+1)=>some (y,m)
lemma o6:aa (λ p:((Nat×Nat)×Nat)×(vR (Nat×Nat)×Nat)=>iY p.1.1.1 p.1.1.2 p.1.2 (dv p.2.1 p.2.2)):=by
 open Primrec in
 have J:aa (λ w:(vR (Nat×Nat)×Nat)×Nat=>(zO w.2).map λ k=>if dv w.1.1 w.1.2 k then 1 else 0):=list_map (list_range.comp snd) (cL (Primrec.eq.comp (nM.comp (pair (fst.comp fst) snd)) (cS true)) (cS 1) (cS 0)).to₂
 have l:aa (λ w:(((Nat×Nat)×Nat)×(vR (Nat×Nat)×Nat))×(af (Nat×Nat)×Nat)=>
  kD w.1.1.1.1 w.1.1.1.2 w.1.1.2 w.1.2.1 w.1.2.2 w.2.1 w.2.2):=by
  have h:=fst (α:=((Nat×Nat)×Nat)×(vR (Nat×Nat)×Nat)) (β:=af (Nat×Nat)×Nat);have o:=snd (α:=((Nat×Nat)×Nat)×(vR (Nat×Nat)×Nat)) (β:=af (Nat×Nat)×Nat);have G:=snd.comp (fst.comp h);have D:=nat_sub.comp G (snd.comp o);refine(cP (Code.primrec_evaln.comp (pair (pair G (f7.comp (fst.comp (fst.comp (fst.comp h))))) (ga.comp (list_cons.comp (snd.comp (fst.comp (fst.comp h))) (J.comp (pair (snd.comp h) D)))))) (cS none) (aT snd ((fst.comp o).comp fst) (option_some.comp (pair snd (D.comp (fst.comp fst)))).to₂).to₂).of_eq λ w=>?_
  dsimp only[kD];rcases Code.evaln w.1.1.2 (ap w.1.1.1.1) _ with _|_|_<;>rfl
 refine(list_foldl (list_range.comp (succ.comp (snd.comp fst))) (cS none) l.to₂).of_eq λ⟨⟨⟨e,x⟩,s⟩,en,n⟩=>?_
 have E:∀k≤s+1,(zO k).foldl (kD e x s en n) none =
  fV e x s (dv en n) k (s+1-k):=by
  intro k;induction k with
  |zero=>exact λ _=>rfl
  |succ f ih=>
   intro hf;simp only[zk,zh,zi,zj,fV,zx,kD,zQ];rcases Code.evaln s (ap e) _ with _|_|_
   exacts[rfl,by rw[show s-f+1=s+1-f by omega];exact ih (by omega),rfl]
 simpa[iY]using E (s+1) le_rfl
def l3(s:Nat)(l:vR (Nat×Nat))(h:vR (Nat×vU×Nat))(p:Nat):af (Nat×Nat):=
 let r:=h.getD p (0,true,0)
 if r.2.1 then none
 else
  match iY (unpair p).2 (Nat.pair p r.1) s (dv l (unpair p).1)with
  |some (0,use)=>some (p,use)
  |_=>none
lemma m_:aa (λ u:Nat×af (Nat×Nat)=>match u.2 with
 |some (0,use)=>some (u.1,use)
 |_=>none):=by
 have h:aa (λ v:(Nat×af (Nat×Nat))×(Nat×Nat)=>Nat.casesOn (motive:=λ _=>af (Nat×Nat)) v.2.1 (some (v.1.1,v.2.2)) λ _=>none):=aT (fst.comp snd) (option_some.comp (pair (fst.comp fst) (snd.comp snd))) (cS (none:af (Nat×Nat))).to₂;refine(cP snd (cS (none:af (Nat×Nat))) h.to₂).of_eq λ⟨p,o⟩=>?_
 cases o with
 |none=>rfl
 |some vu=>dsimp only;obtain⟨v,u⟩:=vu;cases v<;>rfl
lemma os:aa (λ z:((Nat×vR (Nat×Nat))×vR (Nat×vU×Nat))×Nat=>l3 z.1.1.1 z.1.1.2 z.1.2 z.2):=by have D:=fst (α:=(Nat×vR (Nat×Nat))×vR (Nat×vU×Nat)) (β:=Nat);have l:=snd (α:=(Nat×vR (Nat×Nat))×vR (Nat×vU×Nat)) (β:=Nat);have jx:=fst.comp (fst.comp D);have o:=snd.comp (fst.comp D);have h:=snd.comp D;have G:=eH h l (cS ((0,true,0):Nat×vU×Nat));have J:=zU.comp l;have E:=o6.comp (pair (pair (pair (snd.comp J) (zK.comp l (fst.comp G))) jx) (pair o (fst.comp J)));exact cL (Primrec.eq.comp (fst.comp (snd.comp G)) (cS true)) (cS (none:af (Nat×Nat))) (m_.comp (pair l E))
lemma nN:aa (λ q:af (Nat×Nat)×af (Nat×Nat)=>Option.or q.1 q.2):=(cP fst snd (option_some.comp (snd (α:=af (Nat×Nat)×af (Nat×Nat)) (β:=Nat×Nat))).to₂).of_eq
  λ⟨a,_⟩=>by cases a<;>rfl
lemma nd:aa (λ w:(Nat×vR (Nat×Nat))×vR (Nat×vU×Nat)=>eU w.1.1 w.1.2 w.2):=by
 have h:aa (λ z:((Nat×vR (Nat×Nat))×vR (Nat×vU×Nat))× (af (Nat×Nat)×Nat)=>Option.or z.2.1 (l3 z.1.1.1 z.1.1.2 z.1.2 z.2.2)):=nN.comp (pair (fst.comp (snd (α:=(Nat×vR (Nat×Nat))×vR (Nat×vU×Nat)) (β:=af (Nat×Nat)×Nat))) (os.comp (pair (fst (α:=(Nat×vR (Nat×Nat))×vR (Nat×vU×Nat)) (β:=af (Nat×Nat)×Nat)) (snd.comp snd))));refine(list_foldl (list_range.comp (fst.comp fst)) (cS (none:af (Nat×Nat))) h.to₂).of_eq λ w=>?_;dsimp only[eU]
 have l:∀(o:vR Nat)(a:af (Nat×Nat)),o.foldl (λ D p=>Option.or D (l3 w.1.1 w.1.2 w.2 p)) a =
   Option.or a (o.findSome? (l3 w.1.1 w.1.2 w.2)):=by
  intro o;induction o with
  |nil=>intro a;cases a<;>rfl
  |cons p _ ih=>
   intro a;cases a with
   |some _=>simp[ih]
   |none=>
    simp only[zi,Option.none_or,ih,List.findSome?_cons]
    cases l3 w.1.1 w.1.2 w.2 p<;>rfl
 exact l (zO w.1.1) none
lemma pD:aa bx:=by
 have J:aa λ p:vR (Nat×vU×Nat)×Nat=>eN p.1 p.2:=list_foldl (Primrec.list_take.comp .snd .fst) (.const 0) (Primrec.nat_max.comp (fst.comp .snd) (snd.comp (snd.comp (snd.comp .snd)))).to₂
 have jx:aa λ v:((vR (Nat×vU×Nat)×(Nat×Nat))×Nat)×Nat=>
  let r:=v.1.1.1.getD v.2 (0,false,0)
  if v.2<v.1.1.2.1 then r else if v.2=v.1.1.2.1 then(r.1,true,v.1.1.2.2)else(max r.1 v.1.2+1,false,0):=by
  have E:=fst (α:=(vR (Nat×vU×Nat)×(Nat×Nat))×Nat) (β:=Nat);have p:=fst.comp (snd.comp (fst.comp E));have r:=eH (fst.comp (fst.comp E)) .snd (.const (0,false,0));exact cL (nat_lt.comp .snd p) r (cL (Primrec.eq.comp .snd p) (pair (fst.comp r) (pair (.const true) (snd.comp (snd.comp (fst.comp .fst))))) (pair (succ.comp (Primrec.nat_max.comp (fst.comp r) (snd.comp .fst))) (.const (false,0))))
 have qS:aa λ z:i3×Nat=>il z.2 z.1:=by
  have o:=fst.comp (fst (α:=i3) (β:=Nat));have G:=snd.comp (fst (α:=i3) (β:=Nat));have D:=list_append.comp G (list_cons.comp (pair (succ.comp (J.comp (pair G .snd))) (.const (false,0))) (.const []));have h:=D.comp (fst (α:=i3×Nat) (β:=Nat×Nat));have l:=fst.comp (snd (α:=i3×Nat) (β:=Nat×Nat));have qY:=eH h l (.const (0,false,0));have qZ:=pair (pair h .snd) (Primrec.nat_max.comp (J.comp (pair h l)) (snd.comp (snd (α:=i3×Nat) (β:=Nat×Nat))))
  exact(cP (nd.comp (pair (pair .snd o) D)) (pair o D) (pair (list_cons.comp (pair (fst.comp (zU.comp l)) (zK.comp l (fst.comp qY))) (o.comp .fst)) (list_map (list_range.comp (succ.comp (snd.comp .fst)))
   (jx.comp (pair (qZ.comp .fst) .snd)).to₂)).to₂).of_eq λ⟨st,s⟩=>by dsimp only[il];cases eU s st.1 _<;>rfl
 exact(list_foldl .list_range (.const ([],[])) (qS.comp .snd).to₂).of_eq
  λ s=>by induction s with|zero=>rfl|succ s ih=>simp[zk,bx,ih]
lemma lS:aa (λ p:(Nat×Nat)×Nat=>f8 p.1.1 p.1.2 p.2):=by
 have h:aa (λ p:(Nat×Nat)×Nat=>(bx p.2).1.foldl (λ l q=>l||(Nat.beq q.1 p.1.1&&Nat.beq q.2 p.1.2))
   false):=by
  have o:aa (λ w:((Nat×Nat)×Nat)×(vU×(Nat×Nat))=>
   w.2.1||(Nat.beq w.2.2.1 w.1.1.1&&Nat.beq w.2.2.2 w.1.1.2)):=by
   have E:=snd.comp (snd (α:=(Nat×Nat)×Nat) (β:=vU×(Nat×Nat)));have D:=fst.comp (fst (α:=(Nat×Nat)×Nat) (β:=vU×(Nat×Nat)));exact Primrec.or.comp (fst.comp snd) (Primrec.and.comp (cV.comp (fst.comp E) (fst.comp D)) (cV.comp (snd.comp E) (snd.comp D)))
  exact list_foldl (fst.comp (pD.comp snd)) (cS false) o.to₂
 refine h.of_eq λ⟨⟨n,j⟩,s⟩=>?_;dsimp only[f8]
 generalize (bx s).1=ls
 have:∀b:vU,ls.foldl (λ l q=>l||(Nat.beq q.1 n&&Nat.beq q.2 j)) b =
  (b||ls.any λ q=>Nat.beq q.1 n&&Nat.beq q.2 j):=by
  induction ls with
  |nil=>intro b;simp
  |cons a ls ih=>intro b;simp[ih,Bool.or_assoc]
 simp[this]
lemma qw{e x s y m:Nat}{D:Nat->vU}{f g:bk}(U:iY e x s D=some (y,m))(qn:∀ z,(ap e).eval z=de (f z))(qk:∀k<m,g k=if D k then 1 else 0):fN f g x y:=by
 have qY:∀ o j,(∀k<j,j<=m->bT f g x k=0)->
  fV e x s D o j=some (y,m)->j<=m/\fN f g x y:=by
  intro o;induction o with
  |zero=>intro _ _ h;simp[fV]at h
  |succ o ih=>
   intro j E h;simp only[fV]at h
   cases hq:zQ s (ap e)
    (b_ (x::(zO j).map λ k=>if D k then 1 else 0))with
   |none=>rw[hq]at h;simp at h
   |some v=>
    rw[hq]at h;have qS:f (b_ (x::(zO j).map λ k=>if D k then 1 else 0))=v:=by have qZ:=hV hq;rw[qn]at qZ;exact(Part.mem_some_iff.mp qZ).symm
    have l:j<=m->az g j =
     (zO j).map λ k=>if D k then 1 else 0:=λ J=>by
     simp only[az,List.map_inj_left,List.mem_range];exact λ k jx=>qk k (aG jx J)
    cases v with
    |zero=>
     have G:∀k<j+1,j+1<=m->bT f g x k=0:=by
      intro k jx J;rcases cI jx with hlt|rfl
      ·exact E k hlt (cG J)
      ·simp only[bT,l (Nat.le_of_succ_le J)];exact qS
     exact⟨cG (ih (j+1) G h).1,(ih (j+1) G h).2⟩
    |succ y'=>
     rcases Prod.mk.inj (Option.some.inj h)with⟨rfl,rfl⟩;exact⟨le_refl j,j,by simp only[bT,l (le_refl j)];exact qS,λ k jx=>E k jx (le_refl j)⟩
 exact(qY (s+1) 0 (λ k jx _=>fH jx (bY k)) U).2
lemma ot{e x y:Nat}{f g:bk}(qk:∀ z,(ap e).eval z=de (f z))(E:fN f g x y):∃m s₀:Nat,∀s≥s₀,∀l:Nat->vU,(∀k<m,(if l k then 1 else 0)=g k)->iY e x s l=some (y,m):=by
 obtain⟨m,hm,D⟩:=E;have sk (k:Nat):∃t,f (b_ (x::az g k))∈ zQ t (ap e) (b_ (x::az g k)):=Code.evaln_complete.mp (by simp[qk])
 have qS:∀ n,∃qZ,∀k≤n,f (b_ (x::az g k))∈
  zQ qZ (ap e) (b_ (x::az g k)):=by
  intro n;induction n with
  |zero=>rcases sk 0 with⟨t,U⟩;exact⟨t,λ k o=>by cases iA o;exact U⟩
  |succ n ih=>
   obtain⟨a,ha⟩:=ih;rcases sk (n+1)with⟨b,qY⟩;exact⟨max a b,λ k o=>(zp o).elim (λ h=>aE (cc _ _) (ha k (by omega))) λ e=>e▸aE (cj _ _) qY⟩
 obtain⟨qZ,J⟩:=qS m;refine⟨m,max qZ m,λ s qn l ho=>?_⟩
 have eqP {k}(o:k<=m):((zO k).map λ i=>if l i then 1 else 0)=az g k :=
  List.ext_getElem (by simp[az]) λ i jx h2=>by simp[az];exact ho i (by simp at jx;omega)
 have c {k}(o:k<=m):zQ s (ap e)
  (b_ (x::(zO k).map λ i=>if l i then 1 else 0))=some (bT f g x k):=by
  simpa[eqP o,bT]using aE ((cc qZ m).trans qn) (J k o)
 have st:∀d≤m,fV e x s l (s+1-(m-d)) (m-d)=some (y,m):=by
  intro d;induction d with
  |zero=>
   intro _;obtain⟨u,G⟩:∃u,s+1-m=u+1:=⟨s-m,by omega⟩;simp[G,fV,c le_rfl,hm]
  |succ d ih=>
   intro hd;obtain⟨u,G⟩:∃u,s+1-(m-(d+1))=u+1:=⟨s-(m-(d+1)),by omega⟩
   rw[G];simp[fV,c (k:=m-(d+1)) (by omega),D (m-(d+1)) (by omega),
    show m-(d+1)+1=m-d by omega,show u=s+1-(m-d)by omega,ih (by omega)]
 simpa[iY]using st m le_rfl
lemma nO(h:vR (Nat×vU×Nat)){q p:Nat}(qY:q<p)(G:q<h.length):(h.getD q (0,false,0)).2.2<=eN h p:=by
 have o:h.getD q (0,false,0)∈h.take p:=by have jx:h[q]?=some (h[q]'G):=zc G;rw[zz,jx,zB,List.mem_take_iff_getElem];exact⟨q,by simp[qY,G],rfl⟩
 dsimp only[eN]
 generalize h.take p=ls at o
 have:∀(D:Nat),(h.getD q (0,false,0)).2.2 <=
  ls.foldl (λ E r=>max E r.2.2) D:=by
  induction ls with
  |nil=>cases o
  |cons a ls ih=>
   intro D;rcases al o with rfl|hm
   ·simp only[zi]
    have J:∀(l:vR (Nat×vU×Nat))(b:Nat),
     b<=l.foldl (λ E r=>max E r.2.2) b:=by
     intro l;induction l with
     |nil=>intro b;exact le_refl b
     |cons c l ihl=>
      intro b;exact b6 (cz _ _) (ihl _)
    exact b6 (cq _ _) (J ls _)
   ·exact ih hm _
 exact this 0
lemma fO{s p E:Nat}{J:vR (Nat×Nat)}{o:vR (Nat×vU×Nat)}(h:eU s J o=some (p,E)):p<s/\(o.getD p (0,true,0)).2.1=false/\iY (unpair p).2 (Nat.pair p (o.getD p (0,true,0)).1) s (dv J (unpair p).1)=some (0,E):=by
 obtain⟨D,G,l⟩:=List.exists_of_findSome?_eq_some h
 have jx:D<s:=List.mem_range.mp G;dsimp only at l;cases hsat:(o.getD D (0,true,0)).2.1
 ·simp only[hsat,zG,↓reduceIte]at l
  cases hev:iY (unpair D).2 (Nat.pair D (o.getD D (0,true,0)).1) s
   (dv J (unpair D).1)with
  |none=>rw[hev]at l;simp at l
  |some vu=>
   rw[hev]at l;obtain⟨v,u⟩:=vu
   cases v with
   |zero=>
    rcases Prod.mk.inj (Option.some.inj l)with⟨rfl,rfl⟩;exact⟨jx,hsat,hev⟩
   |succ _=>simp at l
 ·rw[if_pos hsat]at l;cases l
lemma dz(s:Nat):(bx s).2.length=s/\(∀ q p,q<p->p<s->((bx s).2.getD q (0,false,0)).2.2<((bx s).2.getD p (0,false,0)).1)/\(∀ m j,(m,j)∈(bx s).1->j.unpair.1<s/\m=j.unpair.1.unpair.1/\j.unpair.2<=((bx s).2.getD j.unpair.1 (0,false,0)).1/\(((bx s).2.getD j.unpair.1 (0,false,0)).2.1=false->j.unpair.2<((bx s).2.getD j.unpair.1 (0,false,0)).1)):=by
 induction s with
 |zero=>simp[bx]
 |succ s ih=>
  obtain⟨qY,hr,he⟩:=ih;let o:=(bx s).2++[(eN (bx s).2 s+1,false,0)]
  have U:o.length=s+1:=by simp[o,qY]
  have jx:∀q<s,∀ d,o.getD q d=(bx s).2.getD q d:=λ q h d=>by simp[o,List.getD_eq_getElem?_getD,zd (qY▸h)]
  have G:∀ q p,q<p->p<s+1->(o.getD q (0,false,0)).2.2<(o.getD p (0,false,0)).1:=λ q p E D=>by
   rcases cI D with l|rfl
   ·rw[jx q (eG E l),jx p l];exact hr q p E l
   ·rw[jx q E];simp only[o,zz,ze (by rw[qY]),qY,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some];exact bI (nO _ E (by rw[qY];exact E))
  have J:∀ m j,(m,j)∈(bx s).1->j.unpair.1<s+1/\m=j.unpair.1.unpair.1/\j.unpair.2<=(o.getD j.unpair.1 (0,false,0)).1/\((o.getD j.unpair.1 (0,false,0)).2.1=false->j.unpair.2<(o.getD j.unpair.1 (0,false,0)).1):=
   λ m j h=>let⟨D,qk,qS,qn⟩:=he m j h;⟨by omega,qk,jx _ D _▸qS,by rw[jx _ D];exact qn⟩
  simp only[bx,il];rcases ha:eU s (bx s).1 o with _|⟨p₀,u⟩;· exact⟨U,G,J⟩
  obtain⟨hp₀,_,_⟩:=fO ha;refine⟨by simp,λ q p E D=>?_,λ m j h=>?_⟩
  ·let g (k:Nat):=let r:=o.getD k (0,false,0);if k<p₀ then r else if k=p₀ then(r.1,true,u)else(max r.1 (max (eN o p₀) u)+1,false,0)
   have qZ:∀i<s+1,((zO (s+1)).map g).getD i (0,false,0)=g i:=λ i hi=>by simp[List.getD_eq_getElem?_getD,hi]
   rw[qZ q (eG E D),qZ p D];dsimp only[g];by_cases a:p<p₀;· simp only[if_pos a,if_pos (eG E a)];exact G q p E D
   by_cases b:p=p₀;· subst b;simp only[if_pos E,rO,↓reduceIte];exact G q p E D
   simp only[if_neg a,if_neg b];split_ifs with c d
   ·exact bI (b6 (b6 (nO o c (by omega)) (cz _ _)) (cq _ _))
   ·exact bI (b6 (cq _ u) (cq _ _))
   ·exact gy _
  ·rcases al h with e|h
   ·obtain⟨rfl,rfl⟩:=Prod.mk.inj e;dsimp only;rw[zn];simp[List.getD_eq_getElem?_getD,eQ hp₀]
   ·obtain⟨D,qk,qS,qn⟩:=J m j h
    have qZ:(((zO (s+1)).map λ k=>let r:=o.getD k (0,false,0);if k<p₀ then r else if k=p₀ then(r.1,true,u)else(max r.1 (max (eN o p₀) u)+1,false,0)).getD j.unpair.1 (0,false,0))=(let r:=o.getD j.unpair.1 (0,false,0);if j.unpair.1<p₀ then r else if j.unpair.1=p₀ then(r.1,true,u)else(max r.1 (max (eN o p₀) u)+1,false,0)):=by simp[List.getD_eq_getElem?_getD,D]
    rw[qZ];dsimp only;refine⟨D,qk,?_,?_⟩<;>(split_ifs<;>first|exact qS|exact qn|exact Nat.le_succ_of_le (b6 qS (cz _ _))|exact λ _=>bI (b6 qS (cz _ _))|(intro x;cases x))
lemma gc{s t:Nat}(o:s<=t):∀p∈(bx s).1,p∈(bx t).1:=by
 induction o with
 |refl=>exact λ _ h=>h
 |@step t _ ih=>
  intro p D;have l:=ih p D;simp only[bx,il]
  cases eU t (bx t).1 _ with
  |none=>exact l
  |some pu=>exact b9 _ l
lemma fX(s n q:Nat):dv (bx s).1 n q=true↔(unpair q).1≠n/\((unpair q).1,(unpair q).2)∈(bx s).1:=by
 simp only[dv,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,Nat.beq_eq,Prod.exists];exact⟨λ⟨hne,a,b,hm,ha,hb⟩=>⟨(λ h=>by rw[Nat.beq_eq.mpr h]at hne;cases hne),ha▸hb▸hm⟩,λ⟨hne,hm⟩=>⟨aB λ l=>hne (Nat.beq_eq.mp l),_,_,hm,rfl,rfl⟩⟩
lemma gd(n j:Nat):j∈fI n↔∃s,(n,j)∈(bx s).1:=by
 change(∃s,f8 n j s=true)↔_;simp only[f8,List.any_eq_true,Bool.and_eq_true,Nat.beq_eq,Prod.exists];exact⟨λ⟨s,a,b,hm,ha,hb⟩=>⟨s,ha▸hb▸hm⟩,λ⟨s,hm⟩=>⟨s,_,_,hm,rfl,rfl⟩⟩
def fr(p s:Nat):Prop:=∃use,eU s (bx s).1 ((bx s).2++[(eN (bx s).2 s+1,false,0)])=some (p,use)
lemma jp{p s:Nat}(E:p<s)(qS:∀q<p,¬fr q s)(jx:¬fr p s):(bx (s+1)).2.getD p (0,false,0)=(bx s).2.getD p (0,false,0):=by
 have J:=(dz s).1;let h:=(bx s).2++[(eN (bx s).2 s+1,false,0)]
 have G:h.getD p (0,false,0)=(bx s).2.getD p (0,false,0):=by simp only[h,zz];rw[zd (by rw[J];exact E)]
 simp only[bx,il]
 cases hact:eU s (bx s).1 h with
 |none=>exact G
 |some qu=>
  obtain⟨q,l⟩:=qu
  have qY:p<q:=by
   rcases zI q p with hlt|rfl|hgt
   ·exact fH ⟨l,hact⟩ (qS q hlt)
   ·exact fH ⟨l,hact⟩ jx
   ·exact hgt
  have o:p<s+1:=eQ E;have D:p<q:=qY;simp only[zz,zg,zf,o,↓reduceIte,Option.map_some,zB,D];exact G
lemma kE{k p:Nat}(l:p<k):(((bx k).2++[(eN (bx k).2 k+1,false,0)]).getD p (0,true,0))=(bx k).2.getD p (0,false,0):=by
 have h:p<(bx k).2.length:=by rw[(dz k).1];exact l
 simp only[zz,zd h,zc h,zB]
lemma rb{p s:Nat}(D:p<s)(o:∀t≥s,∀q<p,¬fr q t)(E:((bx s).2.getD p (0,false,0)).2.1=true):
 let J:=(bx s).2.getD p (0,false,0)
 (∀q<J.2.2,(q∈gL (unpair p).1 ↔
  dv (bx s).1 (unpair p).1 q=true)):=by
 have nop {k}(a:s<=k) (e:(bx k).2.getD p (0,false,0)=(bx s).2.getD p (0,false,0)):
  ¬fr p k:=λ⟨_,ha⟩=>by
  have⟨_,hf,_⟩:=fO ha;rw[kE (Nat.lt_of_lt_of_le D a),e,E]at hf;cases hf
 have eqR {t}(l:s<=t):(bx t).2.getD p (0,false,0)=(bx s).2.getD p (0,false,0):=by
  induction l with
  |refl=>rfl
  |@step k a ih=>exact(jp (Nat.lt_of_lt_of_le D a) (o k a) (nop a ih)).trans ih
 intro J q jx;rw[fX];refine⟨λ⟨ne,l⟩=>⟨ne,?_⟩,λ⟨ne,hm⟩=>⟨ne,(gd _ _).mpr ⟨s,hm⟩⟩⟩
 rcases(gd _ _).mp l with⟨t,l⟩;rcases le_total t s with h|h;· exact gc h _ l
 induction h with
 |refl=>exact l
 |@step k a ih=>
  simp only[bx,il]at l;rcases ha:eU k (bx k).1 _ with _|⟨r,u⟩<;>rw[ha]at l
  ·exact ih l
  rcases al l with e|h;swap;· exact ih h
  have⟨hrk,_,_⟩:=fO ha;have G:p<r:=(zI r p).resolve_left (λ h=>o k a r h ⟨u,ha⟩) |>.elim (λ e=>(nop a (eqR a) (e▸⟨u,ha⟩)).elim) id;have hi:=eqR a▸(dz k).2.1 p r G hrk
  have h1:((bx k).2.getD r (0,false,0)).1<=(unpair q).2:=by simpa[(Prod.mk.inj e).2,List.getD_eq_getElem?_getD,zd (by rw[(dz k).1];exact hrk)]using Nat.right_le_pair _ _
  have h2:(unpair q).2<=q:=by simpa[zu]using Nat.right_le_pair q.unpair.1 q.unpair.2
  dsimp only[J]at jx;omega
lemma l4(p:Nat):∃s₀ > p,∀s≥s₀,¬fr p s:=by
 induction p using Nat.strong_induction_on with|h p ih=>
 have J:∀r≤p,∃s₀,∀q<r,∀s≥s₀,¬fr q s:=λ r=>by
  induction r with
  |zero=>exact λ _=>⟨0,λ _ h=>nomatch h⟩
  |succ r ir=>
   intro hr;rcases ir (by omega)with⟨a,D⟩;rcases ih r (by omega)with⟨b,_,G⟩
   exact⟨max a b,λ q jx s o=>(cI jx).elim (λ l=>D q l s (b6 (cz _ _) o)) λ e=>e▸G s (b6 (cq _ _) o)⟩
 obtain⟨s₁,hno⟩:=J p le_rfl;by_cases E:∃s≥s₁+p+1,fr p s
 ·obtain⟨s₃,hs₃,u,D⟩:=E;refine⟨s₃+1,by omega,λ s o=>?_⟩
  suffices((bx s).2.getD p (0,false,0)).2.1=true/\¬fr p s from this.2
  have na {t}(h:((bx t).2.getD p (0,false,0)).2.1=true):¬fr p t:=λ⟨_,a⟩=>by obtain⟨l,f,_⟩:=fO a;rw[kE l,h]at f;cases f
  induction o with
  |refl=>
   have h:((bx (s₃+1)).2.getD p (0,false,0)).2.1=true:=by
    simp[bx,il,D,List.getD_eq_getElem?_getD,show p<s₃+1 by omega]
   exact⟨h,na h⟩
  |@step k hk ik=>
   have:s₃+1<=k:=hk;have h:((bx (k+1)).2.getD p (0,false,0)).2.1=true:=(ay (·.2.1) (jp (by omega) (λ q l=>hno q l k (by omega)) ik.2)).trans ik.1;exact⟨h,na h⟩
 ·exact⟨s₁+1+p,by omega,λ s o a=>E ⟨s,by omega,a⟩⟩
lemma nf{p s₀:Nat}(D:p<s₀)(o:((bx s₀).2.getD p (0,false,0)).2.1=true):∃s₁ < s₀,fr p s₁/\∀ t,s₁ < t->t<s₀->∀q<p,¬fr q t:=by
 induction s₀ with
 |zero=>nomatch D
 |succ s ih=>
  have jx:=(dz s).1;simp only[bx,il]at o;rcases ha:eU s (bx s).1 _ with _|⟨q,u⟩<;>rw[ha]at o
  ·rcases cI D with l|rfl
   ·rw[zz,zd (by rw[jx];exact l),←List.getD_eq_getElem?_getD]at o
    obtain⟨s₁,l1,a1,n1⟩:=ih l o;exact⟨s₁,by omega,a1,λ t J E r G=>(cI E).elim (n1 t J · r G) λ e⟨_,h⟩=>by simp[e,ha]at h⟩
   ·simp[List.getD_eq_getElem?_getD,jx]at o
  ·rw[zz,zg,zc (by simp[D]),List.getElem_range,Option.map_some,Option.getD_some]at o
   split_ifs at o with pq pe
   ·have l:=eG pq (fO ha).1
    rw[zz,zd (by rw[jx];exact l),←List.getD_eq_getElem?_getD]at o
    obtain⟨s₁,l1,a1,n1⟩:=ih l o
    exact⟨s₁,by omega,a1,λ t J E r G=>(cI E).elim (n1 t J · r G)
     λ e⟨_,h⟩=>by subst e;rw[ha]at h;cases h;omega⟩
   ·exact⟨s,bN s,⟨u,pe▸ha⟩,λ _ _ _ _ _=>by omega⟩
lemma jq(n:Nat):¬qo (fI n) (gL n):=by
 rintro⟨f,hf,qS⟩;rcases gh (Partrec.nat_iff.mp hf.partrec)with⟨cd,a0⟩;let e:=a7 cd;let p:=Nat.pair n e
 have g (z):(ap e).eval z=de (f z):=bV cd▸congrFun a0 z;have o:p.unpair.1=n:=(cE n e).symm▸rfl;have qk:p.unpair.2=e:=(cE n e).symm▸rfl
 have⟨s₀,hps₀,hno⟩:∃s₀ > p,∀q≤p,∀s≥s₀,¬fr q s:=by
  suffices ∀ r,∃s₀ > r,∀q≤r,∀s≥s₀,¬fr q s from this p
  intro r;induction r with
  |zero=>rcases l4 0 with⟨s,J,h⟩;exact⟨s,J,λ q U=>iA U▸h⟩
  |succ r ir=>
   rcases ir with⟨a,_,G⟩;rcases l4 (r+1)with⟨b,_,hb⟩
   exact⟨max a b,by omega,λ q U s J=>(zp U).elim
    (λ l=>G q (by omega) s (b6 (cz _ _) J)) λ e=>e▸hb s (b6 (cq _ _) J)⟩
 cases hsat:((bx s₀).2.getD p (0,false,0)).2.1 with
 |true=>
  obtain⟨s₁,hs₁,⟨u,G⟩,hm⟩:=nf hps₀ hsat;obtain⟨E,_,hv⟩:=fO G;have qY:=(dz s₁).1;let c:=((bx s₁).2.getD p (0,false,0)).1;let x:=Nat.pair p c
  have ce (d):((bx s₁).2++[(eN (bx s₁).2 s₁+1,false,0)]).getD p d=(bx s₁).2.getD p (0,false,0):=by simp[List.getD_eq_getElem?_getD,zd (qY▸E),zc (qY▸E)]
  rw[ay Prod.fst (ce _),o,qk]at hv;have xm:x∈fI n:=(gd _ _).mpr ⟨s₁+1,by dsimp only[bx,il];rw[G];dsimp only;rw[ay Prod.fst (ce (0,false,0)),o];exact cu⟩
  have rp:(bx (s₁+1)).2.getD p (0,false,0)=(c,true,u):=by dsimp only[bx,il];rw[G];simp only[zz,zg,zf,eQ E,↓reduceIte,rO,Option.map_some,zB];exact ay (·,true,u) (ay zS (ce (0,false,0)))
  have ag:=rb (eQ E) (λ t ht q U=>if l:t<s₀ then hm t ht l q U else hno q (by omega) t (by omega)) (by rw[rp]);dsimp only at ag;rw[show((bx (s₁+1)).2.getD p (0,false,0)).2.2=u by rw[rp],o]at ag
  have gq (k) (D:k<u):dU (gL n) k=if dv (bx s₁).1 n k then 1 else 0:=by
   have oe:dv (bx (s₁+1)).1 n k=dv (bx s₁).1 n k:=Bool.eq_iff_iff.mpr<|by
    simp only[fX];refine⟨λ⟨ne,m⟩=>⟨ne,?_⟩,λ⟨ne,m⟩=>⟨ne,gc (Nat.le_succ _) _ m⟩⟩
    simp only[bx,il,G,o,List.mem_cons]at m;exact m.resolve_left λ e=>ne (ay zS e)
   have i:=(ag k D).trans (by rw[oe]);by_cases h:k∈gL n;exacts[by simp[dU,h,i.mp h],by simp[dU,h,Bool.eq_false_iff.mpr (mt i.mpr h)]]
  have:=eB (qS x) (qw hv g gq);simp[dU,xm]at this
 |false=>
  have j:∀s≥s₀,(bx s).2.getD p (0,false,0)=(bx s₀).2.getD p (0,false,0):=λ s J=>by
   induction J with
   |refl=>rfl
   |@step k D ih=>have:s₀<=k:=D;exact(jp (by omega) (λ q l=>hno q (by omega) k D) (hno p le_rfl k D)).trans ih
  let c:=((bx s₀).2.getD p (0,false,0)).1;let x:=Nat.pair p c
  have nm:x∉fI n:=λ h=>by
   rcases(gd _ _).mp h with⟨s,J⟩;rcases(dz (max s s₀)).2.2 n x (gc (cz _ _) _ J)with⟨_,_,_,lt⟩;simp only[x,zn,j _ (cq _ _)]at lt;exact rO c (lt hsat)
  rcases ot g (show fN f (dU (gL n)) x 0 by simpa[dU,nm]using qS x)with⟨m,s₁,hc⟩
  have⟨s₂,hs₂⟩:∃s₂,∀k<m,k∈gL n->dv (bx s₂).1 n k=true:=by
   clear hc;induction m with
   |zero=>exact⟨0,λ _ h=>nomatch h⟩
   |succ m im=>
    obtain⟨a,G⟩:=im;by_cases h:m∈gL n
    ·obtain⟨ne,hj⟩:=h;rcases(gd _ _).mp hj with⟨b,hb⟩
     exact⟨max a b,λ k D ho=>(fX _ _ _).mpr<|(cI D).elim
      (λ l=>let w:=(fX a n k).mp (G k l ho);⟨w.1,gc (cz _ _) _ w.2⟩)
      λ e=>e▸⟨ne,gc (cq _ _) _ hb⟩⟩
    ·exact⟨a,λ k D ho=>G k (mY (Nat.lt_succ_iff.mp D) λ e=>h (e▸ho)) ho⟩
  let s:=max s₀ (max s₁ s₂);have jx:s>=s₀:=cz _ _;have qn:p<s:=cT hps₀ jx
  have hu:=hc s (b6 (cz _ _) (cq _ _)) (dv (bx s).1 n) λ k D=>by
   have i:dv (bx s).1 n k=true↔k∈gL n :=
    ⟨λ h=>let w:=(fX s n k).mp h;⟨w.1,(gd _ _).mpr ⟨s,w.2⟩⟩,
     λ h=>let w:=(fX s₂ n k).mp (hs₂ k D h);(fX s n k).mpr ⟨w.1,gc (b6 (cq _ _) (cq _ _)) _ w.2⟩⟩
   by_cases h:k∈gL n;exacts[by simp[dU,h,i.mpr h],by simp[dU,h,Bool.eq_false_iff.mpr (mt i.mp h)]]
  let qZ:=(bx s).2++[(eN (bx s).2 s+1,false,0)]
  have gp:qZ.getD p (0,true,0)=(bx s₀).2.getD p (0,false,0):=by have v:=(dz s).1;rw[←j s jx];simp[qZ,List.getD_eq_getElem?_getD,zd (v▸qn),zc (v▸qn)]
  have nn:(if(qZ.getD p (0,true,0)).2.1=true then none else match iY p.unpair.2 (Nat.pair p (qZ.getD p (0,true,0)).1) s (dv (bx s).1 p.unpair.1)with|some (0,u)=>some (p,u)|_=>none)≠none:=by rw[if_neg (by rw[gp,hsat];simp),ay Prod.fst gp,o,qk,show Nat.pair p c=x from rfl,hu];simp
  rcases hf':eU s (bx s).1 qZ with _|⟨q,u'⟩
  ·exact nn (List.findSome?_eq_none_iff.mp hf' p (List.mem_range.mpr qn))
  ·by_cases qp:q<=p;· exact hno q qp s jx ⟨u',hf'⟩
   obtain⟨l₁,b,l₂,rg,qb,hn⟩:=List.findSome?_eq_some_iff.mp hf'
   have:b=q:=by
    dsimp only at qb;split_ifs at qb
    rcases hv:iY b.unpair.2 _ s _ with _|⟨_|_,_⟩<;>rw[hv]at qb<;>cases qb;rfl
   subst this;refine nn (hn p ?_)
   have pm:p∈l₁++b::l₂:=rg▸List.mem_range.mpr qn;rcases List.mem_append.mp pm with h|h;· exact h
   rcases al h with rfl|h;· omega
   have pw:=List.pairwise_lt_range (n:=s);rw[show List.range s=_ from rg]at pw;exact fH (eG (by omega) ((List.pairwise_cons.mp (List.pairwise_append.mp pw).2.1).1 p h)) (rO p)
structure bZ(R:Type) where
 app:R->R->R->Prop
 L:∀{f g h₁ h₂},app f g h₁->app f g h₂->h₁=h₂
 bJ:Set R
 sub:Set R
 p:∀{x},x∈bJ->x∈sub
 q:∀{f g h},f∈bJ->g∈bJ->app f g h->h∈bJ
 o:∀{f g h},f∈sub->g∈sub->app f g h->h∈sub
 pair:R->R->R
 fst:R->R
 snd:R->R
 d:∀ a b,fst (pair a b)=a
 e:∀ a b,snd (pair a b)=b
 u:∀ a,pair (fst a) (snd a)=a
 c:Nat->R
 m:R->Nat
 j:∀ n,m (c n)=n
 l:∀ n,c n∈bJ
 k:R
 s:R
 i:R
 M:R
 E:R
 G:R
 N:R
 O:k∈bJ
 Q:s∈bJ
 v:i∈bJ
 H:M∈bJ
 w:E∈bJ
 A:G∈bJ
 S:N∈bJ
 P:∀ a,∃ka,app k a ka/\∀ b,app ka b a
 T:∀ x,∃sx,app s x sx/\∀ y,∃sxy,app sx y sxy /\
  ∀ z xz yz r,app x z xz->app y z yz->app xz yz r->app sxy z r
 B:∀ a,app i a a
 I:∀ a b,∃pa,app M a pa/\app pa b (pair a b)
 C:∀ a,app E a (fst a)
 D:∀ a,app G a (snd a)
 U:∀ t a b,∃f₁ f₂,app N t f₁/\app f₁ a f₂ /\
  app f₂ b (if m t=0 then a else b)
 J:∀F:Nat->Nat,ad F->∃r∈bJ,∀ a,app r a (c (F (m a)))
 K:∀F:Nat →. Nat,Nat.Partrec F ->
  ∃r∈bJ,∀ a y,y∈F (m a)->app r a (c y)
def eD{R:Type}(P:bZ R)(qZ:Set R):Prop:=(∀{x},x∈P.bJ->x∈qZ)/\∀{f g h},f∈qZ->g∈qZ->P.app f g h->h∈qZ
lemma gM{R:Type}(P:bZ R):eD P P.bJ:=⟨λ h=>h,P.q⟩
lemma pE{R:Type}(P:bZ R):eD P P.sub:=⟨P.p,P.o⟩
lemma pF{R:Type}{P:bZ R}{qZ:Set R}(h:eD P qZ)(n:Nat):P.c n∈qZ:=h.1 (P.l n)
lemma rW{R:Type}{P:bZ R}{qZ:Set R}(h:eD P qZ){a:R}(l:a∈qZ):P.fst a∈qZ:=h.2 (h.1 P.w) l (P.C a)
lemma l5{R:Type}{P:bZ R}{qZ:Set R}(h:eD P qZ){a:R}(l:a∈qZ):P.snd a∈qZ:=h.2 (h.1 P.A) l (P.D a)
lemma fP{R:Type}{P:bZ R}{qZ:Set R}(h:eD P qZ){a b:R}(E:a∈qZ)(o:b∈qZ):P.pair a b∈qZ:=by
 obtain⟨pa,l,D⟩:=P.I a b;exact h.2 (h.2 (h.1 P.H) E l) o D
noncomputable def gQ{A:Set bk}(E:jD A):bZ bk where
 app:=dK
 L:=mP
 bJ:=mZ
 sub:=A
 p:=E.1 _
 q:=eY
 o:=E.2 _ _ _
 pair:=gS
 fst:=nF
 snd:=oM
 d:=rQ
 e:=rR
 u:=sP
 c:=fC
 m:=λ a=>a 0
 j:=λ _=>rfl
 l:=λ n=>aU n
 k:=qq
 s:=sQ
 i:=qr
 M:=j_
 E:=nK
 G:=nL
 N:=jn
 O:=qI
 Q:=qJ
 v:=t3
 H:=qs
 w:=q_
 A:=ra
 S:=pA
 P:=λ a=>by obtain⟨jx,h,D⟩:=ok a;exact⟨jx,h,D⟩
 T:=λ x=>by
  rcases ol x (fC 0)with⟨J,_,h,_,_⟩
  exact⟨J,h,λ y=>by
   obtain⟨qY,o,l,D,qS⟩:=ol x y;cases mP h l
   exact⟨o,D,qS⟩⟩
 B:=rT
 I:=qt
 C:=rU
 D:=rV
 U:=pB
 J:=λ F hF=>⟨jo F,o4 hF,pC F⟩
 K:=λ F hF=>⟨iL hF,oo hF,λ a _ G=>o5 hF a G⟩
def dx{X:Type}(x:X)(env:Nat->X):Nat->X
 |0=>x
 |n+1=>env n
@[simp] theorem kF {X:Type}(x:X) (env:Nat->X):dx x env 0=x:=rfl
@[simp] theorem oN {X:Type}(x:X) (env:Nat->X) (n:Nat): dx x env (n+1)=env n:=rfl
lemma pG{R:Type}{qZ:Set R}{x:R}{env:Nat->R}(h:x∈qZ)(l:∀ i,env i∈qZ):∀ i,dx x env i∈qZ
 |0=>h
 |i+1=>l i
inductive bf(R:Type):Type
 |var (i:Nat):bf R
 |cst (c:R):bf R
 |app (f g:bf R):bf R
def oO{R:Type}(qZ:Set R):bf R->Prop
 |bf.var _=>True
 |bf.cst c=>c∈qZ
 |bf.app f g=>oO qZ f/\oO qZ g
def io{R:Type}(P:bZ R)(env:Nat->R):bf R->R->Prop
 |bf.var i,r=>r=env i
 |bf.cst c,r=>r=c
 |bf.app f g,r=>∃vf vg,io P env f vf/\io P env g vg/\P.app vf vg r
lemma kb{R:Type}{P:bZ R}{env:Nat->R}:∀{e:bf R}{r₁ r₂:R},io P env e r₁->io P env e r₂->r₁=r₂
 |bf.var _,_,_,h1,h2=>h1.trans h2.symm
 |bf.cst _,_,_,h1,h2=>h1.trans h2.symm
 |bf.app _ _,_,_,⟨_,_,hf1,hg1,ha1⟩,⟨_,_,hf2,hg2,ha2⟩=>by cases kb hf1 hf2;cases kb hg1 hg2;exact P.L ha1 ha2
lemma l6{R:Type}{P:bZ R}{qZ:Set R}(l:eD P qZ){env:Nat->R}(h:∀ i,env i∈qZ):∀{e:bf R}{r:R},oO qZ e->io P env e r->r∈qZ
 |bf.var i,_,_,hr=>hr▸h i
 |bf.cst _,_,hc,hr=>hr▸hc
 |bf.app _ _,_,⟨hf,hg⟩,⟨_,_,hvf,hvg,ha⟩=>
  l.2 (l6 l h hf hvf) (l6 l h hg hvg) ha
def jE{R:Type}:bf R->bf R
 |bf.var i=>bf.var (i+1)
 |bf.cst c=>bf.cst c
 |bf.app f g=>bf.app (jE f) (jE g)
lemma kG{R:Type}{qZ:Set R}:∀e:bf R,oO qZ (jE e)↔oO qZ e
 |bf.var _=>Iff.rfl
 |bf.cst _=>Iff.rfl
 |bf.app f g=>and_congr (kG f) (kG g)
lemma gR{R:Type}{P:bZ R}(x:R)(env:Nat->R):∀{e:bf R}{r:R},io P (dx x env) (jE e) r↔io P env e r
 |bf.var _,_=>Iff.rfl
 |bf.cst _,_=>Iff.rfl
 |bf.app _ _,_=>
  ⟨λ⟨vf,vg,hf,hg,ha⟩=>⟨vf,vg,(gR x env).mp hf,(gR x env).mp hg,ha⟩,λ⟨vf,vg,hf,hg,ha⟩=>⟨vf,vg,(gR x env).mpr hf,(gR x env).mpr hg,ha⟩⟩
def lA{R:Type}(P:bZ R):bf R->bf R
 |bf.var 0=>bf.cst P.i
 |bf.var (i+1)=>bf.app (bf.cst P.k) (bf.var i)
 |bf.cst c=>bf.app (bf.cst P.k) (bf.cst c)
 |bf.app f g=>bf.app (bf.app (bf.cst P.s) (lA P f)) (lA P g)
lemma k_{R:Type}{P:bZ R}{qZ:Set R}(h:eD P qZ):∀{e:bf R},oO qZ e->oO qZ (lA P e)
 |bf.var 0,_=>h.1 P.v
 |bf.var (_+1),_=>⟨h.1 P.O,trivial⟩
 |bf.cst _,hc=>⟨h.1 P.O,hc⟩
 |bf.app _ _,⟨hf,hg⟩=>⟨⟨h.1 P.Q,k_ h hf⟩,k_ h hg⟩
lemma gZ{R:Type}(P:bZ R)(env:Nat->R):∀e:bf R,∃h:R,io P env (lA P e) h/\∀ x r,io P (dx x env) e r->P.app h x r
 |bf.var 0=>⟨P.i,rfl,λ x _ l=>l▸P.B x⟩
 |bf.var (i+1)=>by
  rcases P.P (env i)with⟨h,E,qY⟩;exact⟨h,⟨P.k,env i,rfl,rfl,E⟩,λ x _ l=>l▸qY x⟩
 |bf.cst c=>by
  obtain⟨h,E,qY⟩:=P.P c;exact⟨h,⟨P.k,c,rfl,rfl,E⟩,λ x _ l=>l▸qY x⟩
 |bf.app f g=>by
  obtain⟨ff,qk,D⟩:=gZ P env f;obtain⟨qn,U,jx⟩:=gZ P env g;obtain⟨qZ,J,qS⟩:=P.T ff;obtain⟨h,o,G⟩:=qS qn;exact⟨h,⟨qZ,qn,⟨P.s,ff,rfl,qk,J⟩,U,o⟩,λ x r⟨vf,vg,hvf,hvg,ha⟩=>G x vf vg r (D x vf hvf) (jx x vg hvg) ha⟩
inductive aO(R:Type):Type
 |var (i:Nat):aO R
 |cst (c:R):aO R
 |app (f g:aO R):aO R
 |pair (f g:aO R):aO R
 |fst (f:aO R):aO R
 |snd (f:aO R):aO R
 |br (t a b:aO R):aO R
 |lam (body:aO R):aO R
@[simp] def ng {R:Type}(qZ:Set R):aO R->Prop
 |aO.var _=>True
 |aO.cst c=>c∈qZ
 |aO.app f g=>ng qZ f/\ng qZ g
 |aO.pair f g=>ng qZ f/\ng qZ g
 |aO.fst f=>ng qZ f
 |aO.snd f=>ng qZ f
 |aO.br t a b=>ng qZ t/\ng qZ a/\ng qZ b
 |aO.lam body=>ng qZ body
def i4{R:Type}(P:bZ R):aO R->bf R
 |aO.var i=>bf.var i
 |aO.cst c=>bf.cst c
 |aO.app f g=>bf.app (i4 P f) (i4 P g)
 |aO.pair f g=>bf.app (bf.app (bf.cst P.M) (i4 P f)) (i4 P g)
 |aO.fst f=>bf.app (bf.cst P.E) (i4 P f)
 |aO.snd f=>bf.app (bf.cst P.G) (i4 P f)
 |aO.br t a b=>
  bf.app (bf.app (bf.app (bf.app (bf.cst P.N) (i4 P t)) (lA P (jE (i4 P a)))) (lA P (jE (i4 P b)))) (bf.cst (P.c 0))
 |aO.lam body=>lA P (i4 P body)
lemma fw{R:Type}{P:bZ R}{qZ:Set R}(h:eD P qZ):∀{e:aO R},ng qZ e->oO qZ (i4 P e)
 |aO.var _,_=>trivial
 |aO.cst _,hc=>hc
 |aO.app _ _,⟨hf,hg⟩=>⟨fw h hf,fw h hg⟩
 |aO.pair _ _,⟨hf,hg⟩=>⟨⟨h.1 P.H,fw h hf⟩,fw h hg⟩
 |aO.fst _,hf=>⟨h.1 P.w,fw h hf⟩
 |aO.snd _,hf=>⟨h.1 P.A,fw h hf⟩
 |aO.br _ _ _,⟨ht,ha,hb⟩=>
  ⟨⟨⟨⟨h.1 P.S,fw h ht⟩,k_ h ((kG _).mpr (fw h ha))⟩,k_ h ((kG _).mpr (fw h hb))⟩,pF h 0⟩
 |aO.lam _,hb=>k_ h (fw h hb)
def dL{R:Type}(P:bZ R)(env:Nat->R)(e:aO R)(r:R):Prop:=io P env (i4 P e) r
lemma sT{R:Type}{P:bZ R}{qZ:Set R}(l:eD P qZ){env:Nat->R}(h:∀ i,env i∈qZ){e:aO R}{r:R}(o:ng qZ e)(D:dL P env e r):r∈qZ:=l6 l h (fw l o) D
lemma bi{R:Type}{P:bZ R}{env:Nat->R}(i:Nat):dL P env (aO.var i) (env i):=rfl
lemma bD{R:Type}{P:bZ R}{env:Nat->R}(c:R):dL P env (aO.cst c) c:=rfl
lemma bA{R:Type}{P:bZ R}{env:Nat->R}{f g:aO R}{h l r:R}(o:dL P env f h)(E:dL P env g l)(D:P.app h l r):dL P env (aO.app f g) r:=⟨h,l,o,E,D⟩
lemma dt{R:Type}{P:bZ R}{env:Nat->R}{f g:aO R}{h l:R}(D:dL P env f h)(J:dL P env g l):dL P env (aO.pair f g) (P.pair h l):=by
 obtain⟨E,o,G⟩:=P.I h l;exact⟨E,l,⟨P.M,h,rfl,D,o⟩,J,G⟩
lemma gB{R:Type}{P:bZ R}{env:Nat->R}{f:aO R}{h:R}(l:dL P env f h):dL P env (aO.fst f) (P.fst h):=⟨P.E,h,rfl,l,P.C h⟩
lemma iD{R:Type}{P:bZ R}{env:Nat->R}{f:aO R}{h:R}(l:dL P env f h):dL P env (aO.snd f) (P.snd h):=⟨P.G,h,rfl,l,P.D h⟩
lemma qK{R:Type}{P:bZ R}{env:Nat->R}{t a b:aO R}{l r:R}(qS:dL P env t l)(h:if P.m l=0 then dL P env a r else dL P env b r):dL P env (aO.br t a b) r:=by
 rcases gZ P env (jE (i4 P a))with⟨E,J,jx⟩;rcases gZ P env (jE (i4 P b))with⟨o,G,D⟩;obtain⟨p₁,p₂,h1,h2,h3⟩:=P.U l E o;refine⟨if P.m l=0 then E else o,P.c 0,⟨p₂,o,⟨p₁,E,⟨P.N,l,rfl,qS,h1⟩,J,h2⟩,G,h3⟩,rfl,?_⟩
 by_cases qY:P.m l=0
 ·simp only[qY,↓reduceIte]at h ⊢;exact jx _ r ((gR _ env).mpr h)
 ·simp only[qY,↓reduceIte]at h ⊢;exact D _ r ((gR _ env).mpr h)
lemma lC{R:Type}{P:bZ R}{env:Nat->R}{t a b:aO R}{h r:R}(l:dL P env t h)(o:P.m h=0)(D:dL P env a r):dL P env (aO.br t a b) r:=qK l (by simp[o,D])
lemma lD{R:Type}{P:bZ R}{env:Nat->R}{t a b:aO R}{h r:R}(o:dL P env t h)(D:P.m h≠0)(l:dL P env b r):dL P env (aO.br t a b) r:=qK o (by simp[D,l])
noncomputable def eh{R:Type}(P:bZ R)(env:Nat->R)(h:aO R):R:=choose (gZ P env (i4 P h))
lemma dV{R:Type}(P:bZ R)(env:Nat->R)(h:aO R):dL P env (aO.lam h) (eh P env h):=(bG (gZ P env (i4 P h))).1
lemma c9{R:Type}{P:bZ R}{env:Nat->R}{h:aO R}{x r:R}(l:dL P (dx x env) h r):P.app (eh P env h) x r:=(bG (gZ P env (i4 P h))).2 x r l
lemma jU{R:Type}{P:bZ R}{qZ:Set R}(D:eD P qZ){env:Nat->R}(l:∀ i,env i∈qZ){h:aO R}(o:ng qZ h):eh P env h∈qZ:=sT D l (e:=aO.lam h) o (dV P env h)
def jr{R:Type}(P:bZ R):Nat->R:=λ _=>P.c 0
lemma lF{R:Type}{P:bZ R}{qZ:Set R}(h:eD P qZ):∀ i,jr P i∈qZ:=λ _=>pF h 0
noncomputable def kc{R:Type}(P:bZ R)(h:aO R):R:=eh P (jr P) h
lemma dW{R:Type}{P:bZ R}{h:aO R}(l:ng P.bJ h):kc P h∈P.bJ:=jU (gM P) (lF (gM P)) l
lemma dF{R:Type}{P:bZ R}{h:aO R}{x r:R}(l:dL P (dx x (jr P)) h r):P.app (kc P h) x r:=c9 l
noncomputable def oP{R:Type}(P:bZ R)(env:Nat->R)(l:aO R):R :=
 let step:=eh P env (aO.lam l);let h:=eh P (dx step env) (aO.app (aO.var 1) (aO.lam (aO.app (aO.app (aO.var 1) (aO.var 1)) (aO.var 0))))
 eh P (dx h env) (aO.app (aO.app (aO.var 1) (aO.var 1)) (aO.var 0))
lemma ou{R:Type}{P:bZ R}{qZ:Set R}(o:eD P qZ){env:Nat->R}(l:∀ i,env i∈qZ){h:aO R}(E:ng qZ h):oP P env h∈qZ:=by have D:eh P env (aO.lam h)∈qZ:=jU o l E;have G:eh P (dx (eh P env (aO.lam h)) env) (aO.app (aO.var 1) (aO.lam (aO.app (aO.app (aO.var 1) (aO.var 1)) (aO.var 0))))∈qZ:=jU o (pG D l) ⟨trivial,⟨trivial,trivial⟩,trivial⟩;exact jU o (pG G l) ⟨⟨trivial,trivial⟩,trivial⟩
lemma la{R:Type}{P:bZ R}{env:Nat->R}{o:aO R}{x r:R}(hr:dL P (dx x (dx (oP P env o) env)) o r):P.app (oP P env o) x r:=by
 let D:=eh P env (aO.lam o);let l:aO R:=aO.app (aO.app (aO.var 1) (aO.var 1)) (aO.var 0);let h:=eh P (dx D env) (aO.app (aO.var 1) (aO.lam l));let G:R:=oP P env o;let g:=eh P (dx G env) o;have qk:P.app D G g:=c9 (dV P (dx G env) o)
 have jx:dL P (dx h (dx D env)) (aO.lam l) G:=by
  have U:∀J E:Nat->R,J 0=E 0->eh P J l=eh P E l:=λ J E qn=>
   kb (dV P J l) (by
    have qY:io P E (lA P (i4 P l)) (eh P E l):=dV P E l
    simpa only[i4,l,lA,io,kF,oN,qn]using qY)
  rw[show G=eh P (dx h (dx D env)) l from U (dx h env) (dx h (dx D env)) rfl];exact dV P (dx h (dx D env)) l
 have qS:P.app h h g:=c9 (bA (bi 1) jx qk);have qZ:P.app g x r:=c9 hr;exact c9 (bA (bA (bi 1) (bi 1) qS) (bi 0) qZ)
noncomputable def kd{R:Type}(P:bZ R)(F:Nat->Nat)(h:ad F):R:=choose (P.J F h)
lemma jF{R:Type}(P:bZ R)(F:Nat->Nat)(h:ad F):kd P F h∈P.bJ:=(bG (P.J F h)).1
lemma nt{R:Type}(P:bZ R)(F:Nat->Nat)(h:ad F)(a:R):P.app (kd P F h) a (P.c (F (P.m a))):=(bG (P.J F h)).2 a
lemma kH{R:Type}{P:bZ R}{env:Nat->R}(F:Nat->Nat)(h:ad F){e:aO R}{a:R}(l:dL P env e a):dL P env (aO.app (aO.cst (kd P F h)) e) (P.c (F (P.m a))):=bA (bD _) l (nt P F h a)
noncomputable def sV{R:Type}(P:bZ R)(F:Nat->Nat->Nat)(h:Computable₂ F):R :=
 let pack:=oP P (jr P) (aO.br (aO.fst (aO.var 0)) (aO.app (aO.cst (kd P (Nat.pair 0) (zK.comp (cS 0) Primrec.id).to_comp)) (aO.snd (aO.var 0))) (aO.app (aO.cst (kd P (λ q=>Nat.pair ((unpair q).1+1) (unpair q).2) (zK.comp (succ.comp (fst.comp zU)) (snd.comp zU)).to_comp)) (aO.app (aO.var 1) (aO.pair (aO.app (aO.cst (kd P Nat.pred pred.to_comp)) (aO.fst (aO.var 0))) (aO.snd (aO.var 0))))));let evalF:=kd P (λ q=>F (unpair q).1 (unpair q).2) (h.comp (fst.comp zU).to_comp (snd.comp zU).to_comp)
 kc P (aO.app (aO.cst evalF) (aO.app (aO.cst pack) (aO.var 0)))
lemma kI{R:Type}(P:bZ R)(F:Nat->Nat->Nat)(D:Computable₂ F):sV P F D∈P.bJ/\∀ a b,P.app (sV P F D) (P.pair a b) (P.c (F (P.m a) (P.m b))):=by
 have G:ad (Nat.pair 0):=(zK.comp (.const 0) .id).to_comp;have J:ad λ q:Nat=>Nat.pair (q.unpair.1+1) q.unpair.2:=(zK.comp (succ.comp (fst.comp .unpair)) (snd.comp .unpair)).to_comp;have jx:ad Nat.pred:=pred.to_comp;have E:ad λ q:Nat=>F q.unpair.1 q.unpair.2:=D.comp (aW (fst.comp .unpair)) (aW (snd.comp .unpair));let l:=oP P (jr P) (.br (.fst (.var 0)) (.app (.cst (kd P _ G)) (.snd (.var 0))) (.app (.cst (kd P _ J)) (.app (.var 1) (.pair (.app (.cst (kd P _ jx)) (.fst (.var 0))) (.snd (.var 0))))));have qY:l∈P.bJ:=ou (gM P) (lF (gM P)) (by simp[jF])
 have hp (n):∀ a b,P.m a=n->P.app l (P.pair a b) (P.c (Nat.pair n (P.m b))):=by
  induction n with
  |zero=>intro a b o;exact la (lC (gB (bi 0)) (by simp[P.d,o])
   (by simpa only[kF,P.e]using kH (P:=P) (env:=dx (P.pair a b) (dx l (jr P))) _ G (iD (bi 0))))
  |succ n ih=>
   intro a b o;let e0:=dx (P.pair a b) (dx l (jr P))
   exact la (lD (gB (bi 0)) (by simp[P.d,o])
    (by have h:=kH (P:=P) (env:=e0) _ J (bA (bi 1) (dt (by simpa only[e0,kF,P.d,o,Nat.pred_eq_sub_one,zy]using kH (P:=P) (env:=e0) _ jx (gB (bi 0))) (iD (bi 0)))
     (by simpa only[e0,kF,oN,P.e]using ih _ b (P.j n)));simpa only[P.j,zn]using h))
 exact⟨dW ⟨jF P _ E,qY,trivial⟩,λ a b=>dF (by simpa only[P.j,zn]using kH (P:=P) (env:=dx (P.pair a b) (jr P)) _ E (bA (bD l) (bi 0) (hp _ a b rfl)))⟩
noncomputable def uI{R:Type}(P:bZ R){F:Nat →. Nat}(h:Nat.Partrec F):R:=choose (P.K F h)
lemma rc{R:Type}(P:bZ R){F:Nat →. Nat}(h:Nat.Partrec F):uI P h∈P.bJ:=(bG (P.K F h)).1
section s1
open Z
structure TV:Type 2 where
 c:Type
 e:c
 q:c
 v:Prop->c
 O:Nat->c
 D:c->c->c
 P:c->c->c
 R:c->c->c
 S:{ι:zb}->(ι->c)->c
 T:{ι:zb}->(ι->c)->c
 ae:{X:zb}->(X->c)->(X->c)->Prop
 g:Type
 d:g->c->Prop
 L:∀{X:zb}{Y A:X->c},ae Y A->∀ a p,d p (Y a)->d p (A a)
 o:∀ p,d p e
 G:∀ p,¬d p q
 U:∀ p Q,d p (v Q)↔Q
 V:∀ p n,d p (O n)
 w:∀ p x y,d p (D x y)↔d p x/\d p y
 z:∀ p x y,d p (P x y)↔d p x\/d p y
 W:∀ p x y,d p (R x y)->d p x->d p y
 X:∀{ι:zb} p(f:ι->c),d p (S f)->∀ i,d p (f i)
 Y:∀{ι:zb} p(f:ι->c),d p (T f)↔∃i,d p (f i)
 h:∀{X:zb}(A:X->c),ae A A
 a5:∀{X:zb}{A B C:X->c},ae A B->ae B C->ae A C
 H:∀{X β:zb}(f:X->β){A B:β->c},
  ae A B->ae (λ a=>A (f a)) (λ a=>B (f a))
 k:∀{X:zb}(A:X->c),ae A (λ _=>e)
 botE:∀{X:zb}(A:X->c),ae (λ _=>q) A
 K:∀{X:zb}(A B:X->c),ae (λ a=>D (A a) (B a)) A
 E:∀{X:zb}(A B:X->c),ae (λ a=>D (A a) (B a)) B
 andI:∀{X:zb}{Y A B:X->c},
  ae Y A->ae Y B->ae Y (λ a=>D (A a) (B a))
 orIL:∀{X:zb}(A B:X->c),ae A (λ a=>P (A a) (B a))
 orIR:∀{X:zb}(A B:X->c),ae B (λ a=>P (A a) (B a))
 orE:∀{X:zb}{Y A B C:X->c},
  ae Y (λ a=>P (A a) (B a))->
  ae (λ a=>D (Y a) (A a)) C ->
  ae (λ a=>D (Y a) (B a)) C->ae Y C
 impI:∀{X:zb}{Y A B:X->c},
  ae (λ a=>D (Y a) (A a)) B->ae Y (λ a=>R (A a) (B a))
 impE:∀{X:zb}{Y A B:X->c},
  ae Y (λ a=>R (A a) (B a))->ae Y A->ae Y B
 allI:∀{X ι:zb}{Y:X->c}{B:X->ι->c},
  ae (λ p:X×ι=>Y p.1) (λ p=>B p.1 p.2)->ae Y (λ a=>S (B a))
 vi:∀{X:zb}{ι:X->zb}{Y:X->c}{M B:(a:X)->ι a->c},
  ae (λ s:Σ a:X,ι a=>D (Y s.1) (M s.1 s.2)) (λ s=>B s.1 s.2)->
  ae Y (λ a=>S λ i:ι a=>R (M a i) (B a i))
 allE:∀{X:zb}{ι:X->zb}(B:(a:X)->ι a->c)(i:(a:X)->ι a),
  ae (λ a=>S (B a)) (λ a=>B a (i a))
 exI:∀{X:zb}{ι:X->zb}(B:(a:X)->ι a->c)(i:(a:X)->ι a),
  ae (λ a=>B a (i a)) (λ a=>T (B a))
 exE:∀{X:zb}{ι:X->zb}{Y B:X->c}{A:(a:X)->ι a->c},
  ae Y (λ a=>T (A a))->
  ae (λ s:Σ a:X,ι a=>D (Y s.1) (A s.1 s.2)) (λ s=>B s.1)->ae Y B
 l:∀{X:zb}{Y:X->c}{Q:X->Prop},
  (∀ a p,d p (Y a)->Q a)->ae Y (λ a=>v (Q a))
 qj:∀{X:zb}{Y B:X->c}{Q:X->Prop},
  ae Y (λ a=>v (Q a))->
  ae (λ s:{a:X // Q a}=>Y s.1) (λ s=>B s.1)->ae Y B
 ve:∀n:Nat,ae (λ _:aA=>e) (λ _=>O n)
 vd:∀F:Nat->Nat,ad F ->
  ae (λ n:ah Nat=>O n.1) (λ n=>O (F n.1))
 vj:∀F:Nat->Nat->Nat,Computable₂ F ->
  ae (λ p:ah (Nat×Nat)=>D (O p.1.1) (O p.1.2))
   (λ p=>O (F p.1.1 p.1.2))
 sN:∀{F:Nat →. Nat},Nat.Partrec F ->
  ae (λ s:ah (Σ n:Nat,{y:Nat // y∈F n})=>O s.1.1)
   (λ s=>O s.1.2.1)
 N:ae (λ p:ah (Nat×Nat)=>D (O p.1.1) (O p.1.2))
  (λ p=>P (v (p.1.1=p.1.2)) (v (p.1.1≠p.1.2)))
 t:∀{X:zb}{Y:X->c}{B:X->Nat->c},
  ae Y (λ a=>B a 0)->
  ae (λ p:X×ah Nat=>D (Y p.1) (D (O p.2.1) (B p.1 p.2.1)))
   (λ p=>B p.1 (p.2.1+1))->
  ae (λ p:X×ah Nat=>D (Y p.1) (O p.2.1)) (λ p=>B p.1 p.2.1)
 u:∀{X:zb}{r:X->X->Prop},aY r ->
  ∀{A B:X->c},
   ae (λ a=>D (A a) (S λ b:{y:X // r y a}=>R (A b.1) (B b.1))) B ->
   ae A B
 vk:∀{X β:zb}{Y:X->c}{I:X->Type}{m:∀a,I a->c}{φ:∀a,I a->β->c},
  ae Y (λ a=>S λ i:ah (I a)=>R (m a i.1) (T λ y:β=>φ a i.1 y))->
  ae Y (λ a=>T λ s:Σ J:Type,(J->c)×(J->β)=>S λ i:ah (I a)=>R (m a i.1) (T λ j:ah s.1=>D (s.2.1 j.1) (φ a i.1 (s.2.2 j.1))))
abbrev N{T:TV}{a:zb}:=TV.ae T (X:=a)
abbrev vW{T:TV}:=T.D
abbrev vX{T:TV}{a:zb}{x y z}:=@TV.andI T a x y z
abbrev vY{T:TV}:=T.O
abbrev vZ{T:TV}{a:zb}{b:zb}:=@TV.H T a b
abbrev v5{T:TV}{a:zb}{x y z}:=@TV.a5 T a x y z
abbrev v6{T:TV}{a:zb}{x y z}:=@TV.impE T a x y z
abbrev v7{T:TV}:=T.w
abbrev v8{T:TV}{a:zb}:=@TV.T T a
abbrev v9{T:TV}:=T.R
abbrev v_{T:TV}{a:zb}{x y}:=@TV.L T a x y
abbrev wa{T:TV}{a:zb}:=@TV.S T a
abbrev wb{T:TV}{a:zb}{i x y z}:=@TV.exE T a i x y z
abbrev wc{T:TV}{a:zb}:=@TV.Y T a
abbrev wd{T:TV}{a:zb}{i x y}:=@TV.allI T a i x y
abbrev wg{T:TV}{a:zb}{x y z w}:=@TV.orE T a x y z w
abbrev wh{T:TV}:=T.W
abbrev wi{T:TV}{a:zb}{x y z}:=@TV.impI T a x y z
abbrev wj{T:TV}{a:zb}:=@TV.X T a
abbrev wk{T:TV}:=T.P
abbrev wl{T:TV}:=T.V
lemma wm{T:TV}{a:zb}{x y:a->T.c}:N (λ i=>T.D (x i) (y i)) y:=T.E x y
lemma wn{T:TV}{a:zb}{x y:a->T.c}:N (λ i=>T.D (x i) (y i)) x:=T.K x y
lemma wo{T:TV}{a:zb}{x:a->T.c}:N x x:=T.h x
lemma wp{T:TV}{p}{x y:T.c}:T.d p (T.D x y)->T.d p x/\T.d p y:=Iff.mp (v7 p x y)
lemma wq{T:TV}{p}{x y:T.c}:T.d p x/\T.d p y->T.d p (T.D x y):=Iff.mpr (v7 p x y)
end s1
section s2
open Z
variable {T:TV}
def eA(T:TV)(x y:T.c):T.c:=vW (v9 x y) (v9 y x)
def lG(T:TV){ι:Type}(f:ι->T.c):T.c:=wa λ i:ah ι=>f i.1
def lb(T:TV){ι:Type}(f:ι->T.c):T.c:=v8 λ i:ah ι=>f i.1
class tp (P Q:zb)where p:P->Q
instance {X β:zb}:tp (X×β) X:=⟨Prod.fst⟩
instance {X:zb} {β:X->zb}:tp (Σ a:X,β a) X:=⟨Sigma.fst⟩
instance (priority:=low){X:zb}:tp X X:=⟨id⟩
lemma tL{P Q:zb}[F:tp P Q]{A C:Q->T.c}{B:P->T.c}(h:N A C):N (λ x:P=>vW (A (F.p x)) (B x)) (λ x=>C (F.p x)):=v5 wn (vZ F.p h)
lemma tR{X:zb}{A B C:X->T.c}(h:N B C):N (λ a=>vW (A a) (B a)) C:=v5 (T.E A B) h
lemma V{X:zb}{Y A B:X->T.c}(h:N Y λ a=>vW (A a) (B a)):N Y A:=v5 h (T.K A B)
lemma O{X:zb}{Y A B:X->T.c}(h:N Y λ a=>vW (A a) (B a)):N Y B:=v5 h (T.E A B)
lemma qL{X:zb}{Y A:X->T.c}(h:N Y λ _=>T.q):N Y A:=v5 h (T.botE A)
lemma fi{X:zb}{Y A B:X->T.c}(h:N Y A):N Y (λ a=>wk (A a) (B a)):=v5 h (T.orIL A B)
lemma eI{X:zb}{Y A B:X->T.c}(h:N Y B):N Y (λ a=>wk (A a) (B a)):=v5 h (T.orIR A B)
lemma cZ{X:zb}{Y A B:X->T.c}(l:N (λ a=>vW (Y a) (A a)) B)(h:N (λ a=>vW (Y a) (B a)) A):N Y (λ a=>eA T (A a) (B a)):=vX (wi l) (wi h)
lemma bK{X:zb}{ι:X->zb}{Y:X->T.c}{B:(a:X)->ι a->T.c}(i:(a:X)->ι a)(h:N Y λ a=>wa (B a)):N Y (λ a=>B a (i a)):=v5 h (T.allE B i)
lemma bU{X:zb}{ι:X->zb}{Y:X->T.c}{B:(a:X)->ι a->T.c}(i:(a:X)->ι a)(h:N Y λ a=>B a (i a)):N Y (λ a=>v8 (B a)):=v5 h (T.exI B i)
lemma lH{X:zb}{ι:X->Type}{Y:X->T.c}{M B:(a:X)->ι a->T.c}(h:N (λ s:Σ a:X,ah (ι a)=>vW (Y s.1) (M s.1 s.2.1)) λ s=>B s.1 s.2.1):N Y (λ a=>lG T λ i:ι a=>v9 (M a i) (B a i)):=T.vi h
lemma mC{X:zb}{ι:X->Type}{Y:X->T.c}{B:(a:X)->ι a->T.c}(i:(a:X)->ι a)(h:N Y λ a=>lG T (B a)):N Y (λ a=>B a (i a)):=bK (λ a=>bp (i a)) h
lemma kS{X:zb}{ι:X->Type}{Y:X->T.c}{B:(a:X)->ι a->T.c}(i:(a:X)->ι a)(h:N Y λ a=>B a (i a)):N Y (λ a=>lb T (B a)):=bU (λ a=>bp (i a)) h
lemma ke{X:zb}{ι:X->Type}{Y B:X->T.c}{A:(a:X)->ι a->T.c}(h:N Y λ a=>lb T (A a))(l:N (λ s:Σ a:X,ah (ι a)=>vW (Y s.1) (A s.1 s.2.1)) λ s=>B s.1):N Y B:=wb h l
lemma fz{X:zb}{Y B:X->T.c}{Q:X->Prop}(h:∀ a p,T.d p (Y a)->Q a)(l:N (λ s:{a:X // Q a}=>Y s.1) λ s=>B s.1):N Y B:=T.qj (T.l h) l
lemma iv{X:zb}{Y B:X->T.c}(h:∀ a p,¬T.d p (Y a)):N Y B:=fz (Q:=λ _=>False) h ((show(λ _:{_a:X // False}=>T.q)=λ s=>Y s.1 from funext λ s=>iB s.2)▸T.botE _)
lemma aS{X:zb}{Y:X->T.c}(n:Nat):N Y (λ _=>vY n):=v5 (T.k Y) (vZ (λ _=>aJ) (T.ve n))
lemma bB{X:zb}{Y:X->T.c}{x:X->Nat}(F:Nat->Nat)(h:ad F)(l:N Y λ a=>vY (x a)):N Y (λ a=>vY (F (x a))):=v5 l (vZ (λ a=>bp (x a)) (T.vd F h))
lemma dy{X:zb}{Y:X->T.c}{x y:X->Nat}(F:Nat->Nat->Nat)(h:Computable₂ F)(o:N Y λ a=>vY (x a))(l:N Y λ a=>vY (y a)):N Y (λ a=>vY (F (x a) (y a))):=v5 (vX o l) (vZ (λ a=>bp (x a,y a)) (T.vj F h))
lemma ov{X:zb}{Y:X->T.c}{F:Nat →. Nat}(h:Nat.Partrec F){x y:X->Nat}(l:∀ a,y a∈F (x a))(o:N Y λ a=>vY (x a)):N Y (λ a=>vY (y a)):=v5 o (vZ (λ a=>bp ⟨x a,⟨y a,l a⟩⟩) (T.sN h))
lemma hE{X:zb}{Y B:X->T.c}{x y:X->Nat}(D:N Y λ a=>vY (x a))(o:N Y λ a=>vY (y a))(l:N (λ s:{a:X // x a=y a}=>Y s.1) λ s=>B s.1)(h:N (λ s:{a:X // x a≠y a}=>Y s.1) λ s=>B s.1):N Y B:=wg (v5 (vX D o) (vZ (λ a=>bp (x a,y a)) T.N)) (T.qj wm (v5 wn l)) (T.qj wm (v5 wn h))
lemma nP{X:zb}{Y:X->T.c}{B:X->Nat->T.c}{n:X->Nat}(l:N Y λ a=>vY (n a))(h:N Y λ a=>B a 0)(o:N (λ p:X×ah Nat=>vW (Y p.1) (vW (vY p.2.1) (B p.1 p.2.1))) λ p=>B p.1 (p.2.1+1)):N Y (λ a=>B a (n a)):=v5 (vX (T.h Y) l) (vZ (λ a=>(a,bp (n a))) (T.t h o))
end s2
section s3
open Z
noncomputable def ow{R:Type}(P:bZ R):TV :=
 let D:=pE P;let cB:=gM P
 let qS:=@P.p;let oS (n:Nat):=qS (P.l n)
 let cK (n:Nat):=kc P (.cst (P.c n));let hK (n:Nat):cK n∈P.bJ:=dW (P.l n);let orI (n:Nat):=kc P (.pair (.cst (P.c n)) (.var 0))
 {c:=R->Prop,e:=λ _=>True,q:=λ _=>False,v:=λ Q _=>Q,O:=λ n r=>r=P.c n,D:=λ x y r=>x (P.fst r)/\y (P.snd r),P:=λ x y r=>(P.m (P.fst r)=0/\x (P.snd r))\/(P.m (P.fst r)≠0/\y (P.snd r)),R:=λ x y r=>∀a∈P.sub,x a->∃b,P.app r a b/\y b,S:=λ f r=>∀ i,f i r,T:=λ f r=>∃i,f i r,ae:=λ Y A=>∃c∈P.bJ,∀ a,∀g∈P.sub,Y a g->∃r,P.app c g r/\A a r,g:=PUnit,d:=λ _ x=>∃r∈P.sub,x r,
  L:=λ⟨_,G,h⟩ a _⟨g,l,hΓ⟩=>let⟨r,o,qn⟩:=h a g l hΓ;⟨r,P.o (qS G) l o,qn⟩,
  o:=λ _=>⟨_,oS 0,trivial⟩,G:=λ _⟨_,_,h⟩=>h,
  U:=λ _ _=>⟨λ⟨_,_,h⟩=>h,λ h=>⟨_,oS 0,h⟩⟩,
  V:=λ _ n=>⟨_,oS n,rfl⟩,
  w:=λ _ _ _=>⟨λ⟨_,o,a,b⟩=>⟨⟨_,rW D o,a⟩,⟨_,l5 D o,b⟩⟩,λ⟨⟨_,h1,a⟩,⟨_,h2,b⟩⟩=>⟨_,fP D h1 h2,by rwa[P.d],by rwa[P.e]⟩⟩,
  z:=λ _ _ _=>⟨λ⟨_,o,h⟩=>h.imp (λ⟨_,a⟩=>⟨_,l5 D o,a⟩) λ⟨_,b⟩=>⟨_,l5 D o,b⟩,λ h=>h.elim (λ⟨_,o,a⟩=>⟨_,fP D (oS 0) o,bh ⟨by simp[P.d,P.j],by rwa[P.e]⟩⟩)
    λ⟨_,o,b⟩=>⟨_,fP D (oS 1) o,a4 ⟨by simp[P.d,P.j],by rwa[P.e]⟩⟩⟩,
  W:=λ _ _ _⟨_,o,h⟩⟨a,ha,qY⟩=>let⟨b,hb,hy⟩:=h a ha qY;⟨b,P.o o ha hb,hy⟩,
  X:=λ _ _⟨r,o,h⟩ i=>⟨r,o,h i⟩,
  Y:=λ _ _=>⟨λ⟨r,o,i,h⟩=>⟨i,r,o,h⟩,λ⟨i,r,o,h⟩=>⟨r,o,i,h⟩⟩,
  h:=λ _=>⟨P.i,P.v,λ _ g _ h=>⟨g,P.B g,h⟩⟩,
  a5:=λ⟨_,h1,s1⟩⟨_,h2,s2⟩=>⟨kc P (.app (.cst _) (.app (.cst _) (.var 0))),dW ⟨h2,h1,trivial⟩,
   λ a g l h=>let⟨_,r1,E⟩:=s1 a g l h;let⟨_,r2,hC⟩:=s2 a _ (P.o (qS h1) l r1) E
    ⟨_,dF (bA (bD _) (bA (bD _) (bi 0) r1) r2),hC⟩⟩,
  H:=@λ _ _ f _ _⟨c,G,s⟩=>⟨c,G,λ a=>s (f a)⟩,
  k:=λ _=>⟨cK 0,hK 0,λ _ _ _ _=>⟨_,dF (bD _),trivial⟩⟩,
  botE:=λ _=>⟨P.i,P.v,λ _ _ _=>iB⟩,
  K:=λ _ _=>⟨P.E,P.w,λ _ g _ h=>⟨_,P.C g,h.1⟩⟩,
  E:=λ _ _=>⟨P.G,P.A,λ _ g _ h=>⟨_,P.D g,h.2⟩⟩,
  andI:=λ⟨_,h1,s1⟩⟨_,h2,s2⟩=>⟨kc P (.pair (.app (.cst _) (.var 0)) (.app (.cst _) (.var 0))),
   dW ⟨⟨h1,trivial⟩,h2,trivial⟩,λ a g l h=>let⟨_,r1,qn⟩:=s1 a g l h;let⟨_,r2,E⟩:=s2 a g l h
    ⟨_,dF (dt (bA (bD _) (bi 0) r1) (bA (bD _) (bi 0) r2)),
     by rwa[P.d],by rwa[P.e]⟩⟩,
  orIL:=λ _ _=>⟨orI 0,dW ⟨P.l 0,trivial⟩,λ _ _ _ h=>⟨_,dF (dt (bD _) (bi 0)),bh ⟨by simp[P.d,P.j],by rwa[P.e]⟩⟩⟩,
  orIR:=λ _ _=>⟨orI 1,dW ⟨P.l 1,trivial⟩,λ _ _ _ h=>⟨_,dF (dt (bD _) (bi 0)),a4 ⟨by simp[P.d,P.j],by rwa[P.e]⟩⟩⟩,
  orE:=λ⟨c₀,h0,s0⟩⟨c₁,h1,s1⟩⟨c₂,h2,s2⟩=>
   let ag:=aO.pair (.var 1) (.snd (.app (.cst c₀) (.var 1)))
   ⟨kc P (.app (.br (.fst (.app (.cst c₀) (.var 0))) (.lam (.app (.cst c₁) ag)) (.lam (.app (.cst c₂) ag))) (.cst (P.c 0))),
    dW ⟨⟨⟨h0,trivial⟩,⟨h1,trivial,h0,trivial⟩,⟨h2,trivial,h0,trivial⟩⟩,P.l 0⟩,λ a g l h=>by
     obtain⟨u,jx,⟨hz,qY⟩|⟨hz,qY⟩⟩:=s0 a g l h
     ·rcases s1 a _ (fP D l (l5 D (P.o (qS h0) l jx))) ⟨by rwa[P.d],by rwa[P.e]⟩with⟨r,o,hC⟩;exact⟨r,dF (bA (lC (gB (bA (bD c₀) (bi 0) jx)) hz (dV P _ _)) (bD _) (c9 (bA (bD c₁) (dt (bi 1) (iD (bA (bD c₀) (bi 1) jx))) o))),hC⟩
     ·rcases s2 a _ (fP D l (l5 D (P.o (qS h0) l jx))) ⟨by rwa[P.d],by rwa[P.e]⟩with⟨r,o,hC⟩
      exact⟨r,dF (bA (lD (gB (bA (bD c₀) (bi 0) jx)) hz (dV P _ _)) (bD _) (c9 (bA (bD c₂) (dt (bi 1) (iD (bA (bD c₀) (bi 1) jx))) o))),hC⟩⟩,
  impI:=λ⟨c,G,s⟩=>⟨kc P (.lam (.app (.cst c) (.pair (.var 1) (.var 0)))),dW ⟨G,trivial,trivial⟩,λ a g l _=>⟨_,dF (dV P _ _),λ _ qY qn=>
   let⟨r,o,E⟩:=s a _ (fP D l qY) ⟨by rwa[P.d],by rwa[P.e]⟩
   ⟨r,c9 (bA (bD c) (dt (bi 1) (bi 0)) o),E⟩⟩⟩,
  impE:=λ⟨_,h1,s1⟩⟨_,h2,s2⟩=>⟨kc P (.app (.app (.cst _) (.var 0)) (.app (.cst _) (.var 0))),
   dW ⟨⟨h1,trivial⟩,h2,trivial⟩,λ a g l h=>let⟨_,qZ,hi⟩:=s1 a g l h;let⟨_,qY,qn⟩:=s2 a g l h
    let⟨_,o,E⟩:=hi _ (P.o (qS h2) l qY) qn
    ⟨_,dF (bA (bA (bD _) (bi 0) qZ) (bA (bD _) (bi 0) qY) o),E⟩⟩,
  allI:=λ{X ι _ _}⟨c,G,s⟩=>by
   by_cases h:Nonempty ι
   ·exact⟨c,G,λ a g l hΓ=>let⟨r,o,_⟩:=s (a,Classical.choice h) g l hΓ;
     ⟨r,o,λ i=>let⟨_,hr',E⟩:=s (a,i) g l hΓ;P.L o hr'▸E⟩⟩
   ·exact⟨cK 0,hK 0,λ _ _ _ _=>⟨_,dF (bD _),λ i=>(h ⟨i⟩).elim⟩⟩,
  vi:=λ⟨c,G,s⟩=>⟨kc P (.lam (.app (.cst c) (.pair (.var 1) (.var 0)))),dW ⟨G,trivial,trivial⟩,λ a g l _=>⟨_,dF (dV P _ _),λ i _ qY hM=>
   let⟨r,o,E⟩:=s ⟨a,i⟩ _ (fP D l qY) ⟨by rwa[P.d],by rwa[P.e]⟩
   ⟨r,c9 (bA (bD c) (dt (bi 1) (bi 0)) o),E⟩⟩⟩,
  allE:=λ _ i=>⟨P.i,P.v,λ a g _ h=>⟨g,P.B g,h (i a)⟩⟩,
  exI:=λ _ i=>⟨P.i,P.v,λ a g _ h=>⟨g,P.B g,i a,h⟩⟩,
  exE:=λ⟨_,h1,s1⟩⟨_,h2,s2⟩=>⟨kc P (.app (.cst _) (.pair (.var 0) (.app (.cst _) (.var 0)))),
   dW ⟨h2,trivial,h1,trivial⟩,λ a g l h=>let⟨_,jx,i,qn⟩:=s1 a g l h
    let⟨_,o,E⟩:=s2 ⟨a,i⟩ _ (fP D l (P.o (qS h1) l jx)) ⟨by rwa[P.d],by rwa[P.e]⟩
    ⟨_,dF (bA (bD _) (dt (bi 0) (bA (bD _) (bi 0) jx)) o),E⟩⟩,
  l:=λ h=>⟨cK 0,hK 0,λ a g l hΓ=>⟨_,dF (bD _),h a aJ ⟨g,l,hΓ⟩⟩⟩,
  qj:=λ⟨_,_,s1⟩⟨c,h2,s2⟩=>⟨c,h2,λ a g l h=>let⟨_,_,q⟩:=s1 a g l h;s2 ⟨a,q⟩ g l h⟩,
  ve:=λ n=>⟨cK n,hK n,λ _ _ _ _=>⟨_,dF (bD _),rfl⟩⟩,
  vd:=λ F U=>⟨_,jF P F U,λ n _ _ h=>⟨_,h▸by simpa[P.j]using nt P F U (P.c n.1),rfl⟩⟩,
  vj:=λ F U=>⟨_,(kI P F U).1,λ _ g _⟨h1,h2⟩=>by
   have q:=(kI P F U).2 (P.fst g) (P.snd g);rw[P.u,h1,h2,P.j,P.j]at q;exact⟨_,q,rfl⟩⟩,
  sN:=λ U=>⟨_,rc P U,λ s _ _ h=>⟨_,h▸(bG (P.K _ U)).2 _ s.1.2.1 (by simpa[P.j]using s.1.2.2),rfl⟩⟩,
  N:=by
   have G:Computable₂ λ a b:Nat=>if a=b then 0 else 1:=(cL (Primrec.eq.comp .fst .snd) (.const 0) (.const 1)).to_comp.to₂;refine⟨kc P (.pair (.app (.cst (sV P _ G)) (.var 0)) (.cst (P.c 0))),dW ⟨⟨(kI P _ G).1,trivial⟩,P.l 0⟩,λ p g _⟨h1,h2⟩=>?_⟩;have q:=(kI P _ G).2 (P.fst g) (P.snd g);rw[P.u,h1,h2,P.j,P.j]at q
   refine⟨_,dF (dt (bA (bD _) (bi 0) q) (bD _)),?_⟩
   by_cases e:p.1.1=p.1.2;exacts[Or.inl ⟨by simp[P.d,P.j,e],e⟩,Or.inr ⟨by simp[P.d,P.j,e],e⟩],
  t:=λ{X Y B}⟨c₀,h0,s0⟩⟨c₁,hS,sS⟩=>by
   have hP:ad Nat.pred:=pred.to_comp;let pr:aO R:=.app (.cst (kd P _ hP)) (.snd (.var 1));let qk:=oP P (jr P) (.app (.br (.snd (.var 0)) (.lam (.app (.cst c₀) (.fst (.var 1)))) (.lam (.app (.cst c₁) (.pair (.fst (.var 1)) (.pair pr (.app (.var 2) (.pair (.fst (.var 1)) pr))))))) (.cst (P.c 0)));have qZ:qk∈P.bJ:=ou cB (lF cB) ⟨⟨trivial,⟨h0,trivial⟩,⟨hS,trivial,⟨jF P _ hP,trivial⟩,trivial,trivial,jF P _ hP,trivial⟩⟩,P.l 0⟩;refine⟨qk,qZ,λ⟨a,⟨n⟩⟩ u jx⟨hΓ,hn⟩=>?_⟩;have l:=rW D jx
   suffices ∀ k,∃r,P.app qk (P.pair (P.fst u) (P.c k)) r/\B a k r by simpa only[←hn,P.u]using this n
   intro k;induction k with
   |zero=>
    obtain⟨r,o,E⟩:=s0 a _ l hΓ;exact⟨r,la (bA (lC (iD (bi 0)) (by simp[P.e,P.j]) (dV P _ _)) (bD _) (c9 (bA (bD c₀) (gB (bi 1)) (by simpa[P.d]using o)))),E⟩
   |succ k ih=>
    obtain⟨rk,hk,a0⟩:=ih
    rcases sS (a,⟨k⟩) _ (fP D l (fP D (oS k) (P.o (qS qZ) (fP D l (oS k)) hk)))
     ⟨by simpa[P.d]using hΓ,by simp[P.d,P.e],by simpa[P.e]using a0⟩with⟨r,o,E⟩
    have ep:∀e:Nat->R,e 1=P.pair (P.fst u) (P.c (k+1))->dL P e pr (P.c k):=λ _ h=>bA (bD _) (iD (bi 1)) (by simpa[h,P.e,P.j]using nt P _ hP (P.c (k+1)));exact⟨r,la (bA (lD (iD (bi 0)) (by simp[P.e,P.j]) (dV P _ _)) (bD _) (c9 (bA (bD c₁) (dt (gB (bi 1)) (dt (ep _ rfl) (bA (bi 2) (dt (gB (bi 1)) (ep _ rfl)) (by simpa[P.d]using hk)))) (by simpa[P.d]using o)))),E⟩,
  u:=λ{X _} o{A B}⟨c,G,s⟩=>
   let qk:=oP P (jr P) (.app (.cst c) (.pair (.var 0) (.var 1)));have qZ:qk∈P.bJ:=ou cB (lF cB) ⟨G,trivial,trivial⟩
   ⟨qk,qZ,λ a=>o.induction (C:=λ a=>∀g∈P.sub,A a g->∃r,P.app qk g r/\B a r) a λ a ih g l qn=>
    let⟨r,hr',E⟩:=s a _ (fP D l (qS qZ)) ⟨by rwa[P.d],by rw[P.e];exact λ b=>ih b.1 b.2⟩
    ⟨r,la (bA (bD c) (dt (bi 0) (bi 1)) hr'),E⟩⟩,
  vk:=λ{X β _ I m φ}⟨c,G,s⟩=>
   let bd:aO R:=.pair (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0))
   ⟨kc P (.app (.lam (.lam bd)) (.app (.cst c) (.var 0))),dW ⟨⟨⟨trivial,trivial⟩,trivial,trivial⟩,G,trivial⟩,λ a g l h=>by
    obtain⟨f,qZ,ha⟩:=s a g l h;let J:={q:I a×R // q.2∈P.sub/\m a q.1 q.2};have M (q:J):=ha ⟨q.1.1⟩ q.1.2 q.2.1 q.2.2;refine⟨_,dF (bA (dV P _ _) (bA (bD c) (bi 0) qZ) (c9 (dV P _ _))),⟨J,λ q t=>t=(M q).choose,λ q=>(M q).choose_spec.2.choose⟩,λ⟨i⟩ u jx hm=>?_⟩;let q:J:=⟨(i,u),jx,hm⟩;have ho:=(M q).choose_spec.1
    exact⟨_,c9 (dt (bA (bi 1) (bi 0) ho) (bA (bi 1) (bi 0) ho)),
     ⟨q⟩,P.d _ _,by simpa[P.e]using(M q).choose_spec.2.choose_spec⟩⟩}
inductive H(T:TV):zb
 |mk (I:Type) (m:I->T.c) (f:I->H T):H T
def aC{T:TV}:H T->H T->T.c
 |H.mk _ mx fx,H.mk _ my fy=>
  vW (lG T λ i=>v9 (mx i) (lb T λ j=>vW (my j) (aC (fx i) (fy j))))
   (lG T λ j=>v9 (my j) (lb T λ i=>vW (mx i) (aC (fx i) (fy j))))
def L{T:TV}(x:H T):H T->T.c
 |H.mk _ my fy=>lb T λ j=>vW (my j) (aC x (fy j))
def an{T:TV}:(Nat->H T)->vS->T.c
 |e,Formula.eq x y=>aC (e x) (e y)
 |e,mem x y=>L (e x) (e y)
 |_,bot=>T.q
 |e,Formula.and p q=>vW (an e p) (an e q)
 |e,Formula.or p q=>wk (an e p) (an e q)
 |e,imp p q=>v9 (an e p) (an e q)
 |e,all x p=>wa λ u=>an (S e x u) p
 |e,ex x p=>v8 λ u=>an (S e x u) p
def gC(T:TV)(p:vS):Prop:=∀e:Nat->H T,N (λ _:aA=>T.e) (λ _=>an e p)
end s3
section s4
open Z
variable {T:TV}
@[simp] theorem bl {X:Type*}(e:Nat->X) (x:Nat) (v:X): S e x v x=v:=f0 rfl
lemma aV{X:Type*}(e:Nat->X)(x:Nat)(v:X)(y:Nat)(h:y≠x:=by omega): S e x v y=e y:=fM h
abbrev vI{T:TV}:H T->Type|H.mk I _ _=>I
abbrev vM{T:TV}:(x:H T)->vI x->T.c|H.mk _ m _=>m
abbrev vF{T:TV}:(x:H T)->vI x->H T|H.mk _ _ f=>f
lemma pH(x y:H T):aC x y=vW (lG T λ i:vI x=>v9 (vM x i) (lb T λ j:vI y=>vW (vM y j) (aC (vF x i) (vF y j)))) (lG T λ j:vI y=>v9 (vM y j) (lb T λ i:vI x=>vW (vM x i) (aC (vF x i) (vF y j)))):=by cases x;cases y;rfl
lemma ld(x y:H T):L x y=lb T λ j:vI y=>vW (vM y j) (aC x (vF y j)):=by cases y;rfl
lemma bW{X:zb}{A A' B B':X->T.c}(o:∀ a,A a=A' a)(l:∀ a,B a=B' a)(h:N A B):N A' B':=by rwa[←funext o,←funext l]
noncomputable def hY{T:TV}:H T->Ordinal.{0}
 |H.mk I _ f=>⨆ i:I,gA (hY (f i))
lemma i5(x:H T)(i:vI x):hY (vF x i)<hY x:=by
 cases x with|mk I _ f=>
 exact cT (iV _) (le_ciSup (@Ordinal.bddAbove_of_small _ (small_range _)) i)
noncomputable def cQ(T:TV)(p:T.g):H T->Ordinal.{0}
 |H.mk I m f=>⨆ s:{i:I // T.d p (m i)},gA (cQ T p (f s.1))
lemma l7(p:T.g):∀{x y:H T},T.d p (aC x y)->cQ T p x=cQ T p y
 |H.mk Ix mx fx,H.mk Iy my fy,h=>by
  rw[aC,T.w]at h
  have D:cQ T p (H.mk Ix mx fx)<=cQ T p (H.mk Iy my fy):=by
   rcases zq {i:Ix // T.d p (mx i)}with _|_
   ·simp[cQ]
   ·refine ciSup_le λ s=>?_
    rcases(wc p _).mp (wh p _ _ (wj p _ h.1 (bp s.1)) s.2)with⟨⟨j⟩,l⟩;rw[T.w]at l;rw[l7 p l.2];exact le_ciSup (f:=λ t:{j:Iy // T.d p (my j)}=>gA (cQ T p (fy t.1))) (@Ordinal.bddAbove_of_small _ (small_range _)) ⟨j,l.1⟩
  have o:cQ T p (H.mk Iy my fy)<=cQ T p (H.mk Ix mx fx):=by
   rcases zq {j:Iy // T.d p (my j)}with _|_
   ·simp[cQ]
   ·refine ciSup_le λ s=>?_
    rcases(wc p _).mp (wh p _ _ (wj p _ h.2 (bp s.1)) s.2)with⟨⟨i⟩,l⟩;rw[T.w]at l;rw[←l7 p l.2];exact le_ciSup (f:=λ t:{i:Ix // T.d p (mx i)}=>gA (cQ T p (fx t.1))) (@Ordinal.bddAbove_of_small _ (small_range _)) ⟨i,l.1⟩
  exact le_antisymm D o
lemma tq(p:T.g):aY (λ x y:H T=>T.d p (L x y)):=jl (r:=InvImage (· < ·) (cQ T p))
  (λ{x y} h=>by
   cases y with|mk Iy my fy=>
   rcases(wc p _).mp h with⟨⟨j⟩,l⟩;rw[T.w]at l;change cQ T p x<cQ T p (H.mk Iy my fy)
   rw[l7 p l.2];exact cT (iV _) (le_ciSup (f:=λ s:{j:Iy // T.d p (my j)}=>gA (cQ T p (fy s.1)))
    (@Ordinal.bddAbove_of_small _ (small_range _)) ⟨j,l.1⟩))
  (dJ _ fB)
lemma tt{X:zb}{Y:X->T.c}{x y:X->H T}(l:N (λ s:Σ a:X,ah (vI (x a))=>vW (Y s.1) (vM (x s.1) s.2.1)) λ s=>lb T λ j:vI (y s.1)=>vW (vM (y s.1) j) (aC (vF (x s.1) s.2.1) (vF (y s.1) j)))(h:N (λ s:Σ a:X,ah (vI (y a))=>vW (Y s.1) (vM (y s.1) s.2.1)) λ s=>lb T λ i:vI (x s.1)=>vW (vM (x s.1) i) (aC (vF (x s.1) i) (vF (y s.1) s.2.1))):N Y (λ a=>aC (x a) (y a)):=bW (λ _=>rfl) (λ a=>(pH (x a) (y a)).symm) (vX (lH l) (lH h))
lemma rX{X:zb}{Y:X->T.c}{x y:X->H T}(i:(a:X)->vI (x a))(h:N Y λ a=>aC (x a) (y a))(l:N Y λ a=>vM (x a) (i a)):N Y (λ a=>lb T λ j:vI (y a)=>vW (vM (y a) j) (aC (vF (x a) (i a)) (vF (y a) j))):=v6 (mC i (V (bW (λ _=>rfl) (λ a=>pH (x a) (y a)) h))) l
lemma rY{X:zb}{Y:X->T.c}{x y:X->H T}(j:(a:X)->vI (y a))(h:N Y λ a=>aC (x a) (y a))(l:N Y λ a=>vM (y a) (j a)):N Y (λ a=>lb T λ i:vI (x a)=>vW (vM (x a) i) (aC (vF (x a) i) (vF (y a) (j a)))):=v6 (mC j (O (bW (λ _=>rfl) (λ a=>pH (x a) (y a)) h))) l
lemma bo{X:zb}{Y:X->T.c}{x y:X->H T}(j:(a:X)->vI (y a))(h:N Y λ a=>vM (y a) (j a))(l:N Y λ a=>aC (x a) (vF (y a) (j a))):N Y (λ a=>L (x a) (y a)):=bW (λ _=>rfl) (λ a=>(ld (x a) (y a)).symm) (kS j (vX h l))
lemma a9{X:zb}{Y B:X->T.c}{x y:X->H T}(h:N Y λ a=>L (x a) (y a))(l:N (λ s:Σ a:X,ah (vI (y a))=>vW (Y s.1) (vW (vM (y s.1) s.2.1) (aC (x s.1) (vF (y s.1) s.2.1)))) λ s=>B s.1):N Y B:=ke (bW (λ _=>rfl) (λ a=>ld (x a) (y a)) h) l
lemma oQ:N (λ _:H T=>T.e) (λ x=>aC x x):=by
 refine T.u (dJ hY fB) ?_
 have h:N (λ s:Σ x:H T,ah (vI x)=>vW (vW T.e (wa λ b:{y // hY y<hY s.1}=>v9 T.e (aC b.1 b.1))) (vM s.1 s.2.1)) (λ s=>lb T λ j:vI s.1=>vW (vM s.1 j) (aC (vF s.1 s.2.1) (vF s.1 j))):=kS (·.2.1) (vX wm (v6 (bK (λ s:Σ x:H T,ah (vI x)=>(⟨vF s.1 s.2.1,i5 s.1 s.2.1⟩:{y // hY y<hY s.1})) (O wn)) (T.k _)));exact tt (x:=λ x:H T=>x) (y:=λ x:H T=>x) h (kS (·.2.1) (vX wm (v6 (bK (λ s:Σ x:H T,ah (vI x)=>(⟨vF s.1 s.2.1,i5 s.1 s.2.1⟩:{y // hY y<hY s.1})) (O wn)) (T.k _))))
lemma aq{X:zb}{Y:X->T.c}(x:X->H T):N Y (λ a=>aC (x a) (x a)):=v5 (T.k Y) (vZ x oQ)
lemma oR:N (λ p:H T×H T=>aC p.1 p.2) (λ p=>aC p.2 p.1):=by
 refine T.u (dJ (λ p:H T×H T=>hY p.1) fB) ?_;refine tt ?_ ?_
 ·refine ke (rY (x:=λ s=>s.1.1) (y:=λ s=>s.1.2) (·.2.1) (V wn) wm) ?_
  exact kS (·.2.1) (vX (tR wn) (v6 (bK (λ s:Σ s1:Σ p:H T×H T,ah (vI p.2),ah (vI s1.1.1)=>(⟨(vF s.1.1.1 s.2.1,vF s.1.1.2 s.1.2.1),i5 s.1.1.1 s.2.1⟩:{q:H T×H T // hY q.1<hY s.1.1.1})) (O (V (V wo)))) (tR wm)))
 ·refine ke (rX (x:=λ s=>s.1.1) (y:=λ s=>s.1.2) (·.2.1) (V wn) wm) ?_
  exact kS (·.2.1) (vX (tR wn) (v6 (bK (λ s:Σ s1:Σ p:H T×H T,ah (vI p.1),ah (vI s1.1.2)=>(⟨(vF s.1.1.1 s.1.2.1,vF s.1.1.2 s.2.1),i5 s.1.1.1 s.1.2.1⟩:{q:H T×H T // hY q.1<hY s.1.1.1})) (O (V (V wo)))) (tR wm)))
lemma au{X:zb}{Y:X->T.c}{x y:X->H T}(h:N Y λ a=>aC (x a) (y a)):N Y (λ a=>aC (y a) (x a)):=v5 h (vZ (λ a=>(x a,y a)) oR)
lemma nQ:N (λ p:(H T×H T)×H T=>vW (aC p.1.1 p.1.2) (aC p.1.2 p.2)) (λ p=>aC p.1.1 p.2):=by
 refine T.u (dJ (λ p:(H T×H T)×H T=>hY p.1.1) fB) ?_;refine tt ?_ ?_
 ·refine ke (rX (x:=λ s=>s.1.1.1) (y:=λ s=>s.1.1.2) (·.2.1) (V (V wn)) wm) ?_
  refine ke (rX (x:=λ s=>s.1.1.1.2) (y:=λ s=>s.1.1.2) (·.2.1) (O (V (V (V wo)))) (tR wn)) ?_
  exact kS (·.2.1) (vX (tR wn) (v6 (bK (λ s:Σ s2:Σ s1:Σ p:(H T×H T)×H T,ah (vI p.1.1),ah (vI s1.1.1.2),ah (vI s2.1.1.2)=>(⟨((vF s.1.1.1.1.1 s.1.1.2.1,vF s.1.1.1.1.2 s.1.2.1),vF s.1.1.1.2 s.2.1),i5 s.1.1.1.1.1 s.1.1.2.1⟩:{q:(H T×H T)×H T // hY q.1.1<hY s.1.1.1.1.1})) (O (V (V (V wo))))) (vX (O (O (V wo))) (tR wm))))
 ·refine ke (rY (x:=λ s=>s.1.1.2) (y:=λ s=>s.1.2) (·.2.1) (O (V wn)) wm) ?_
  refine ke (rY (x:=λ s=>s.1.1.1.1) (y:=λ s=>s.1.1.1.2) (·.2.1) (V (V (V (V wo)))) (tR wn)) ?_
  exact kS (·.2.1) (vX (tR wn) (v6 (bK (λ s:Σ s2:Σ s1:Σ p:(H T×H T)×H T,ah (vI p.2),ah (vI s1.1.1.2),ah (vI s2.1.1.1.1)=>(⟨((vF s.1.1.1.1.1 s.2.1,vF s.1.1.1.1.2 s.1.2.1),vF s.1.1.1.2 s.1.1.2.1),i5 s.1.1.1.1.1 s.2.1⟩:{q:(H T×H T)×H T // hY q.1.1<hY s.1.1.1.1.1})) (O (V (V (V wo))))) (vX (tR wm) (O (O (V wo))))))
lemma aK{X:zb}{Y:X->T.c}{x y z:X->H T}(l:N Y λ a=>aC (x a) (y a))(h:N Y λ a=>aC (y a) (z a)):N Y (λ a=>aC (x a) (z a)):=v5 (vX l h) (vZ (λ a=>((x a,y a),z a)) nQ)
lemma a6{X:zb}{Y:X->T.c}{x x' y:X->H T}(l:N Y λ a=>aC (x a) (x' a))(h:N Y λ a=>L (x a) (y a)):N Y (λ a=>L (x' a) (y a)):=a9 h (bo (y:=λ s:Σ a:X,ah (vI (y a))=>y s.1) (·.2.1) (tR wn) (aK (au (tL l)) (tR wm)))
lemma aQ{X:zb}{Y:X->T.c}{x y y':X->H T}(h:N Y λ a=>aC (y a) (y' a))(l:N Y λ a=>L (x a) (y a)):N Y (λ a=>L (x a) (y' a)):=a9 l (ke (rX (·.2.1) (tL h) (tR wn)) (bo (y:=λ s:Σ s1:Σ a:X,ah (vI (y a)),ah (vI (y' s1.1))=>y' s.1.1) (·.2.1) (tR wn) (aK (O (O wn)) (tR wm))))
lemma jV{X:zb}{Y:X->T.c}{x x' y y':X->H T}(o:N Y λ a=>aC (x a) (x' a))(h:N Y λ a=>aC (y a) (y' a))(l:N Y λ a=>L (x a) (y a)):N Y (λ a=>L (x' a) (y' a)):=aQ h (a6 o l)
lemma e9{X:zb}{Y:X->T.c}{y:X->H T}(j:(a:X)->vI (y a))(h:N Y λ a=>vM (y a) (j a)):N Y (λ a=>L (vF (y a) (j a)) (y a)):=bo j h (aq _)
lemma fF{X:zb}{Y:X->T.c}{x y:X->H T}(l:N (λ p:X×H T=>vW (Y p.1) (L p.2 (x p.1))) λ p=>L p.2 (y p.1))(h:N (λ p:X×H T=>vW (Y p.1) (L p.2 (y p.1))) λ p=>L p.2 (x p.1)):N Y (λ a=>aC (x a) (y a)):=tt (bW (λ _=>rfl) (λ s=>ld (vF (x s.1) s.2.1) (y s.1)) (v5 (vX wn (e9 (·.2.1) wm)) (vZ (λ s:Σ a:X,ah (vI (x a))=>(s.1,vF (x s.1) s.2.1)) l))) (a9 (x:=λ s:Σ a:X,ah (vI (y a))=>vF (y s.1) s.2.1) (y:=λ s=>x s.1) (v5 (vX wn (e9 (·.2.1) wm)) (vZ (λ s:Σ a:X,ah (vI (y a))=>(s.1,vF (y s.1) s.2.1)) h)) (kS (·.2.1) (vX (tR wn) (au (tR wm)))))
lemma b7{X:zb}{Y:X->T.c}{d:X->H T}{B:X->H T->T.c}(h:N (λ p:X×H T=>vW (Y p.1) (L p.2 (d p.1))) λ p=>B p.1 p.2):N Y (λ a=>wa λ u=>v9 (L u (d a)) (B a u)):=wd (wi h)
lemma bX{X:zb}{Y:X->T.c}{d:X->H T}{B:X->H T->T.c}(u:X->H T)(h:N Y λ a=>wa λ z=>v9 (L z (d a)) (B a z))(l:N Y λ a=>L (u a) (d a)):N Y (λ a=>B a (u a)):=v6 (bK u h) l
lemma a3{X:zb}{Y:X->T.c}{d:X->H T}{B:X->H T->T.c}(u:X->H T)(h:N Y λ a=>L (u a) (d a))(l:N Y λ a=>B a (u a)):N Y (λ a=>v8 λ z=>vW (L z (d a)) (B a z)):=bU u (vX h l)
lemma e_{X:zb}{Y C:X->T.c}{d:X->H T}{B:X->H T->T.c}(h:N Y λ a=>v8 λ z=>vW (L z (d a)) (B a z))(l:N (λ s:Σ _:X,H T=>vW (Y s.1) (vW (L s.2 (d s.1)) (B s.1 s.2))) λ s=>C s.1):N Y C:=wb h l
lemma bz:∀{p:vS}{v:Nat},p.HasFree v->v<=p.maxVar
 |mem _ _,_,Or.inl rfl=>cc _ _
 |mem _ _,_,Or.inr rfl=>cj _ _
 |Formula.eq _ _,_,Or.inl rfl=>cc _ _
 |Formula.eq _ _,_,Or.inr rfl=>cj _ _
 |bot,_,h=>iB h
 |Formula.and _ _,_,Or.inl h=>b6 (bz h) (cc _ _)
 |Formula.and _ _,_,Or.inr h=>b6 (bz h) (cj _ _)
 |Formula.or _ _,_,Or.inl h=>b6 (bz h) (cc _ _)
 |Formula.or _ _,_,Or.inr h=>b6 (bz h) (cj _ _)
 |imp _ _,_,Or.inl h=>b6 (bz h) (cc _ _)
 |imp _ _,_,Or.inr h=>b6 (bz h) (cj _ _)
 |all _ _,_,⟨_,h⟩=>b6 (bz h) (cj _ _)
 |ex _ _,_,⟨_,h⟩=>b6 (bz h) (cj _ _)
lemma bq:∀{p:vS}{e₁ e₂:Nat->H T},(∀ v,p.HasFree v->e₁ v=e₂ v)->an e₁ p=an e₂ p
 |Formula.eq x y,_,_,h=>by rw[an,an,h x (Or.inl rfl),h y (Or.inr rfl)]
 |mem x y,_,_,h=>by rw[an,an,h x (Or.inl rfl),h y (Or.inr rfl)]
 |bot,_,_,_=>rfl
 |Formula.and _ _,_,_,h=>
  congrArg₂ vW (bq λ v l=>h v (bh l))
   (bq λ v l=>h v (a4 l))
 |Formula.or _ _,_,_,h=>
  congrArg₂ wk (bq λ v l=>h v (bh l))
   (bq λ v l=>h v (a4 l))
 |imp _ _,_,_,h=>
  congrArg₂ v9 (bq λ v l=>h v (bh l))
   (bq λ v l=>h v (a4 l))
 |all x _,_,_,h=>ay wa (funext λ u=>bq λ v l=>by
  by_cases o:v=x
  ·subst o;simp
  ·simp[S,o,h v ⟨o,l⟩])
 |ex x _,_,_,h=>ay v8 (funext λ u=>bq λ v l=>by
  by_cases o:v=x
  ·subst o;simp
  ·simp[S,o,h v ⟨o,l⟩])
lemma iE{p:vS}{e:Nat->H T}{x:Nat}(l:¬p.HasFree x)(u:H T):an (S e x u) p=an e p:=bq λ _ hv=>fM λ h=>l (by subst h;exact hv)
lemma rd{p:vS}{e:Nat->H T}{x:Nat}(u:H T)(l:p.maxVar<x:=by omega):an (S e x u) p=an e p:=iE (λ h=>Nat.not_le_of_lt l (bz h)) u
lemma aM{e:Nat->H T}{x b:Nat}{p:vS}(h:b≠x:=by omega):
 an e (bAll x b p)=wa λ u=>v9 (L u (e b)) (an (S e x u) p):=by
 simp only[bAll,an,S,if_neg h,↓reduceIte]
lemma aX{e:Nat->H T}{x b:Nat}{p:vS}(h:b≠x:=by omega):
 an e (bEx x b p)=v8 λ u=>vW (L u (e b)) (an (S e x u) p):=by
 simp only[bEx,an,S,if_neg h,↓reduceIte]
lemma dP:∀{p:vS}{x t:Nat},p.FreeFor t x->∀e:Nat->H T,an e (p.substVar x t)=an (S e x (e t)) p
 |mem a b,x,t,_,e=>by dsimp only[substVar,an,S];by_cases o:a=x<;>by_cases D:b=x <;> simp[o,D]
 |Formula.eq a b,x,t,_,e=>by dsimp only[substVar,an,S];by_cases o:a=x<;>by_cases D:b=x <;> simp[o,D]
 |bot,_,_,_,_=>rfl
 |Formula.and _ _,_,_,⟨l,h⟩,e=>
  congrArg₂ vW (dP l e) (dP h e)
 |Formula.or _ _,_,_,⟨l,h⟩,e=>
  congrArg₂ wk (dP l e) (dP h e)
 |imp _ _,_,_,⟨l,h⟩,e=>
  congrArg₂ v9 (dP l e) (dP h e)
 |all y q,x,t,hf,e=>by
  simp only[substVar]
  split_ifs with hxy
  ·subst hxy;exact ay wa (funext λ u=>bq λ v _=>by
    simp only[S];split_ifs<;>rfl)
  ·rcases hf with hnf|⟨hyt,hq⟩
   ·exact fH hnf hxy
   ·simp only[an];exact ay wa (funext λ u=>
     (dP hq (S e y u)).trans (bq λ v _=>by
      dsimp only[S];by_cases h:v=y
      ·subst h;simp[show v≠x from hxy]
      ·by_cases l:v=x
       ·subst l;simp[h,Ne.symm hyt]
       ·simp[l,h]))
 |ex y q,x,t,hf,e=>by
  simp only[substVar]
  split_ifs with hxy
  ·subst hxy;exact ay v8 (funext λ u=>bq λ v _=>by
    simp only[S];split_ifs<;>rfl)
  ·rcases hf with hnf|⟨hyt,hq⟩
   ·exact fH hnf hxy
   ·simp only[an];exact ay v8 (funext λ u=>
     (dP hq (S e y u)).trans (bq λ v _=>by
      dsimp only[S];by_cases h:v=y
      ·subst h;simp[show v≠x from hxy]
      ·by_cases l:v=x
       ·subst l;simp[h,Ne.symm hyt]
       ·simp[l,h]))
lemma dX:∀(p:vS)(x y:Nat),p.maxVar<y->p.FreeFor y x
 |mem _ _,_,_,_=>trivial
 |Formula.eq _ _,_,_,_=>trivial
 |bot,_,_,_=>trivial
 |Formula.and p q,x,y,h=>
  ⟨dX p x y (aR (cc _ _) h),dX q x y (aR (cj _ _) h)⟩
 |Formula.or p q,x,y,h=>
  ⟨dX p x y (aR (cc _ _) h),dX q x y (aR (cj _ _) h)⟩
 |imp p q,x,y,h=>
  ⟨dX p x y (aR (cc _ _) h),dX q x y (aR (cj _ _) h)⟩
 |all _ p,x,y,h=>a4 ⟨ne_of_lt (aR (cc _ _) h),dX p x y (aR (cj _ _) h)⟩
 |ex _ p,x,y,h=>a4 ⟨ne_of_lt (aR (cc _ _) h),dX p x y (aR (cj _ _) h)⟩
lemma gF:∀(p:vS)(x:Nat),N (λ q:((Nat->H T)×H T)×H T=>vW (aC q.1.2 q.2) (an (S q.1.1 x q.1.2) p)) (λ q=>an (S q.1.1 x q.2) p)
 |Formula.eq a b,x=>by
  have D:∀v:Nat,N (λ q:((Nat->H T)×H T)×H T=>aC q.1.2 q.2)
   (λ q=>aC (S q.1.1 x q.1.2 v) (S q.1.1 x q.2 v)):=λ v=>by
   by_cases h:v=x
   ·subst h;simp only[bl];exact wo
   ·simp only[S,if_neg h];exact aq _
  exact aK (au (tL (D a))) (aK wm (tL (D b)))
 |mem a b,x=>by
  have D:∀v:Nat,N (λ q:((Nat->H T)×H T)×H T=>aC q.1.2 q.2)
   (λ q=>aC (S q.1.1 x q.1.2 v) (S q.1.1 x q.2 v)):=λ v=>by
   by_cases h:v=x
   ·subst h;simp only[bl];exact wo
   ·simp only[S,if_neg h];exact aq _
  exact jV (tL (D a)) (tL (D b)) wm
 |bot,_=>wm
 |Formula.and p r,x=>vX
  (v5 (vX wn (tR wn)) (gF p x))
  (v5 (vX wn (tR wm)) (gF r x))
 |Formula.or p r,x=>wg wm
  (fi (v5 (vX (V wn) wm) (gF p x)))
  (eI (v5 (vX (V wn) wm) (gF r x)))
 |imp p r,x=>wi (v5 (vX (V wn) (v6 (O wn) (v5 (vX (au (V wn)) wm) (vZ (λ q:((Nat->H T)×H T)×H T=>((q.1.1,q.2),q.1.2)) (gF p x))))) (gF r x))
 |all y p,x=>by
  by_cases o:y=x
  ·subst o
   have l:∀(e:Nat->H T)(a u:H T),S (S e y a) y u=S e y u :=
    λ e a u=>funext λ v=>by simp only[S];split_ifs<;>rfl
   exact bW (λ _=>rfl) (λ q=>ay wa (funext λ u=>by rw[l,l])) wm
  ·have l:∀(e:Nat->H T)(a u:H T),S (S e x a) y u=S (S e y u) x a:=λ e a u=>
    funext λ v=>by
     simp only[S];split_ifs with h1 h2
     ·exfalso;exact o (h1.symm.trans h2)
     ·rfl
     ·rfl
     ·rfl
   refine wd (bW (λ _=>rfl) (λ s=>(ay (an · p) (l _ _ _)).symm) (v5 (vX wn (bW (λ _=>rfl) (λ s=>ay (an · p) (l _ _ _)) (bK (·.2) wm))) (vZ (λ s:(((Nat->H T)×H T)×H T)×H T=>((S s.1.1.1 y s.2,s.1.1.2),s.1.2)) (gF p x))))
 |ex y p,x=>by
  by_cases o:y=x
  ·subst o
   have l:∀(e:Nat->H T)(a u:H T),S (S e y a) y u=S e y u :=
    λ e a u=>funext λ v=>by simp only[S];split_ifs<;>rfl
   exact bW (λ _=>rfl) (λ q=>ay v8 (funext λ u=>by rw[l,l])) wm
  ·have l:∀(e:Nat->H T)(a u:H T),S (S e x a) y u=S (S e y u) x a:=λ e a u=>
    funext λ v=>by
     simp only[S];split_ifs with h1 h2
     ·exfalso;exact o (h1.symm.trans h2)
     ·rfl
     ·rfl
     ·rfl
   refine wb wm (bU (·.2) (bW (λ _=>rfl) (λ s=>(ay (an · p) (l _ _ _)).symm) (v5 (vX (V wn) (bW (λ _=>rfl) (λ s=>ay (an · p) (l _ _ _)) wm)) (vZ (λ s:Σ _:((Nat->H T)×H T)×H T,H T=>((S s.1.1.1 y s.2,s.1.1.2),s.1.2)) (gF p x)))))
lemma dB{X:zb}{Y:X->T.c}(p:vS)(x:Nat){e:X->Nat->H T}{u v:X->H T}(h:N Y λ a=>aC (u a) (v a))(l:N Y λ a=>an (S (e a) x (u a)) p):N Y (λ a=>an (S (e a) x (v a)) p):=v5 (vX h l) (vZ (λ a=>((e a,u a),v a)) (gF p x))
def rZ(T:TV)(e:Nat->H T):vR vS->T.c
 |[]=>T.e
 |p::ps=>vW (an e p) (rZ T e ps)
lemma kg{e:Nat->H T}{x:Nat}(u:H T):∀{l:vR vS},(∀q∈l,¬q.HasFree x)-> rZ T (S e x u) l=rZ T e l
 |[],_=>rfl
 |q::_,h=>congrArg₂ vW (iE (h q cu) u)
  (kg u λ r o=>h r (b9 q o))
lemma uJ{Ax:Set vS}(l:∀q∈Ax,q.IsSentence->gC T q){h:vR vS}{p:vS}(D:Derivable Ax h p):N (λ e:Nat->H T=>rZ T e h) (λ e=>an e p):=by
 induction D with
 |@ax h q hq hs=>
  exact v5 (T.k _) (bW (λ _=>rfl) (λ e=>bq λ v o=>iB (hs v o)) (vZ (λ _=>aJ) (l q hq hs λ _=>H.mk PEmpty PEmpty.elim PEmpty.elim)))
 |@hyp h q hq=>
  induction h with
  |nil=>cases hq
  |cons r rs ih=>
   rcases al hq with rfl|hm
   ·exact wn
   ·exact v5 wm (ih hm)
 |botE _ ih=>exact qL ih
 |andI _ _ i1 i2=>exact vX i1 i2
 |andEL _ ih=>exact V ih
 |andER _ ih=>exact O ih
 |orIL _ ih=>exact fi ih
 |orIR _ ih=>exact eI ih
 |orE _ _ _ i0 i1 i2=>
  exact wg i0 (v5 (vX wm wn) i1) (v5 (vX wm wn) i2)
 |impI _ ih=>exact wi (v5 (vX wm wn) ih)
 |impE _ _ i1 i2=>exact v6 i1 i2
 |@allI h x q hnf _ ih=>
  exact wd (bW (λ s:(Nat->H T)×H T=>kg s.2 hnf) (λ _:(Nat->H T)×H T=>rfl) (T.H (A:=λ e=>rZ T e h) (B:=λ e=>an e q) (λ s:(Nat->H T)×H T=>S s.1 x s.2) ih))
 |@allE _ x t q hf _ ih=>
  exact bW (λ _=>rfl) (λ e:Nat->H T=>(dP hf e).symm) (bK (B:=λ(e:Nat->H T) u=>an (S e x u) q) (λ e=>e t) ih)
 |@exI _ x t q hf _ ih=>
  exact bU (B:=λ(e:Nat->H T) u=>an (S e x u) q) (λ e=>e t) (bW (λ _=>rfl) (λ e:Nat->H T=>dP hf e) ih)
 |@exE h x q r hnf hnr _ _ i1 i2=>
  exact wb i1 (bW (λ _=>rfl) (λ s=>iE hnr s.2) (v5 (vX wm (bW (λ _=>rfl) (λ s=>(kg s.2 hnf).symm) wn)) (vZ (λ s:Σ _:Nat->H T,H T=>S s.1 x s.2) i2)))
 |eqRefl x=>exact aq (λ e:Nat->H T=>e x)
 |@eqSubst h x a b q hfa hfb _ _ i1 i2=>
  exact bW (λ _=>rfl) (λ e=>(dP hfb e).symm) (dB q x i1 (bW (λ _=>rfl) (λ e=>dP hfa e) i2))
lemma re{Ax:Set vS}(h:∀q∈Ax,gC T q){p:vS}(o:Provable Ax p):gC T p:=λ e=>vZ (λ _=>e) (uJ (λ q l _=>h q l) o)
lemma lI{p:vS}(h:N (λ _:Nat->H T=>T.e) λ e=>an e p):gC T p.univClose:=by
 suffices ∀l:vR Nat,N (λ _:Nat->H T=>T.e)
  (λ e=>an e (l.foldr all p))from
  λ e=>vZ (λ _=>e) (this _)
 intro l;induction l with
 |nil=>exact h
 |cons x xs ih=>exact wd (vZ (λ s:(Nat->H T)×H T=>S s.1 x s.2) ih)
def ci(T:TV):H T:=H.mk PEmpty (λ _=>T.q) PEmpty.elim
def eJ{T:TV}(a:H T):H T:=H.mk PUnit (λ _=>T.e) (λ _=>a)
def ji{T:TV}(x y:H T):H T:=H.mk (vI x ⊕ vI y) (λ s=>Sum.casesOn s (λ i=>vW (vY 0) (vM x i)) λ j=>vW (vY 1) (vM y j)) (λ s=>Sum.casesOn s (vF x) (vF y))
def hH{T:TV}(a b:H T):H T:=ji (eJ a) (eJ b)
abbrev kT{T:TV}(x:H T):H T:=H.mk (Σ i:vI x,vI (vF x i)) (λ s=>vW (vM x s.1) (vM (vF x s.1) s.2)) (λ s=>vF (vF x s.1) s.2)
abbrev r8{T:TV}(x:H T):H T:=H.mk (vI x->T.c) (λ _=>T.e) (λ q=>H.mk (vI x) (λ i=>vW (vM x i) (q i)) (vF x))
abbrev hT{T:TV}(x:H T)(q:H T->T.c):H T:=H.mk (vI x) (λ i=>vW (vM x i) (q (vF x i))) (vF x)
def ee{T:TV}(x:H T):H T:=ji x (eJ x)
def ai(T:TV):Nat->H T
 |0=>ci T
 |n+1=>ee (ai T n)
abbrev bR(T:TV):H T:=H.mk Nat vY (ai T)
lemma kh{X:zb}{Y B:X->T.c}{z:X->H T}(h:N Y λ a=>L (z a) (ci T)):N Y B:=a9 h (v5 (tR wn) (T.botE _))
lemma eE{X:zb}{Y:X->T.c}{z x:X->H T}(h:N Y λ a=>aC (z a) (x a)):N Y (λ a=>L (z a) (eJ (x a))):=bo (y:=λ a=>eJ (x a)) (λ _=>aJ) (T.k _) h
lemma fS{X:zb}{Y:X->T.c}{z x:X->H T}(h:N Y λ a=>L (z a) (eJ (x a))):N Y (λ a=>aC (z a) (x a)):=a9 h (tR wm)
lemma fD{X:zb}{Y:X->T.c}{z x y:X->H T}(h:N Y λ a=>L (z a) (x a)):N Y (λ a=>L (z a) (ji (x a) (y a))):=a9 h (bo (y:=λ s:Σ a:X,ah (vI (x a))=>ji (x s.1) (y s.1)) (λ s=>Sum.inl s.2.1) (vX (aS 0) (tR wn)) (tR wm))
lemma f9{X:zb}{Y:X->T.c}{z x y:X->H T}(h:N Y λ a=>L (z a) (y a)):N Y (λ a=>L (z a) (ji (x a) (y a))):=a9 h (bo (y:=λ s:Σ a:X,ah (vI (y a))=>ji (x s.1) (y s.1)) (λ s=>Sum.inr s.2.1) (vX (aS 1) (tR wn)) (tR wm))
lemma kU{X:zb}{Y:X->T.c}{z x y:X->H T}(h:N Y λ a=>L (z a) (ji (x a) (y a))):N Y (λ a=>wk (L (z a) (x a)) (L (z a) (y a))):=by
 refine a9 h ?_;let l:(Σ a:X,ah (vI (x a) ⊕ vI (y a)))->Nat:=λ s=>Sum.casesOn s.2.1 (λ _=>0) (λ _=>1)
 have o:N (λ s:Σ a:X,ah (vI (x a) ⊕ vI (y a))=>vW (Y s.1) (vW (vM (ji (x s.1) (y s.1)) s.2.1) (aC (z s.1) (vF (ji (x s.1) (y s.1)) s.2.1)))) (λ s=>vY (l s)):=V (B:=λ s=>Sum.casesOn s.2.1 (vM (x s.1)) (vM (y s.1))) (bW (λ _=>rfl) (λ s=>by dsimp only[vM,ji,l];cases s.2.1<;>rfl) (tR wn))
 refine hE (x:=l) (y:=λ _=>0) o (aS 0) ?_ ?_
 ·refine fi (bW (λ _=>rfl) (λ u=>(ld (z u.1.1) (x u.1.1)).symm)
   (by
    let U0:={s:Σ a:X,ah (vI (x a) ⊕ vI (y a)) // l s=0}
    let D:(u:U0)->vI (x u.1.1):=λ u=>match hs:u.1.2.1 with
     |Sum.inl i=>i
     |Sum.inr _=>absurd (show l u.1=1 by simp[l,hs]) (by rw[u.2];omega)
    exact kS D (vX (O (A:=λ u:U0=>vY 0) (bW (λ _=>rfl) (λ u:U0=>by cases u with|mk s hu=>cases s with|mk a w=>cases w with|up c=>cases c with|inl _=>rfl|inr _=>exact fH hu (by simp[l])) (V wm))) (bW (λ _=>rfl) (λ u:U0=>by cases u with|mk s hu=>cases s with|mk a w=>cases w with|up c=>cases c with|inl _=>rfl|inr _=>exact fH hu (by simp[l])) (O wm)))))
 ·refine eI (bW (λ _=>rfl) (λ u=>(ld (z u.1.1) (y u.1.1)).symm)
   (by
    let U1:={s:Σ a:X,ah (vI (x a) ⊕ vI (y a)) // l s≠0}
    let E:(u:U1)->vI (y u.1.1):=λ u=>match hs:u.1.2.1 with
     |Sum.inr j=>j
     |Sum.inl _=>absurd (show l u.1=0 by simp[l,hs]) u.2
    exact kS E (vX (O (A:=λ u:U1=>vY 1) (bW (λ _=>rfl) (λ u:U1=>by cases u with|mk s hu=>cases s with|mk a w=>cases w with|up c=>cases c with|inl _=>exact fH rfl hu|inr _=>rfl) (V wm))) (bW (λ _=>rfl) (λ u:U1=>by cases u with|mk s hu=>cases s with|mk a w=>cases w with|up c=>cases c with|inl _=>exact fH rfl hu|inr _=>rfl) (O wm)))))
lemma fj{X:zb}{Y:X->T.c}{z x y:X->H T}(h:N Y λ a=>L (z a) (hH (x a) (y a))):N Y (λ a=>wk (aC (z a) (x a)) (aC (z a) (y a))):=wg (kU h) (fi (fS wm)) (eI (fS wm))
lemma di{X:zb}{Y:X->T.c}{z x y:X->H T}(h:N Y λ a=>aC (z a) (x a)):N Y (λ a=>L (z a) (hH (x a) (y a))):=fD (eE h)
lemma cy{X:zb}{Y:X->T.c}{z x y:X->H T}(h:N Y λ a=>aC (z a) (y a)):N Y (λ a=>L (z a) (hH (x a) (y a))):=f9 (eE h)
lemma jG{X:zb}{Y:X->T.c}{z x:X->H T}(h:N Y λ a=>L (z a) (ee (x a))):N Y (λ a=>wk (L (z a) (x a)) (aC (z a) (x a))):=wg (kU h) (fi wm) (eI (fS wm))
lemma jH{X:zb}{Y:X->T.c}{z x:X->H T}(h:N Y λ a=>wk (L (z a) (x a)) (aC (z a) (x a))):N Y (λ a=>L (z a) (ee (x a))):=wg h (fD wm) (f9 (eE wm))
lemma gT{X:zb}{Y:X->T.c}{z x:X->H T}{q:X->H T->T.c}(o:N (λ p:(X×H T)×H T=>vW (Y p.1.1) (vW (aC p.1.2 p.2) (q p.1.1 p.1.2))) λ p=>q p.1.1 p.2)(l:N Y λ a=>L (z a) (x a))(h:N Y λ a=>q a (z a)):N Y (λ a=>L (z a) (hT (x a) (q a))):=a9 l (bo (y:=λ s:Σ a:X,ah (vI (x a))=>hT (x s.1) (q s.1)) (·.2.1) (vX (tR wn) (v5 (vX wn (vX (O wm) (tL h))) (vZ (λ s:Σ a:X,ah (vI (x a))=>((s.1,z s.1),vF (x s.1) s.2.1)) o))) (tR wm))
lemma iG{X:zb}{Y:X->T.c}{z x:X->H T}{q:X->H T->T.c}(l:N (λ p:(X×H T)×H T=>vW (Y p.1.1) (vW (aC p.1.2 p.2) (q p.1.1 p.1.2))) λ p=>q p.1.1 p.2)(h:N Y λ a=>L (z a) (hT (x a) (q a))):N Y (λ a=>vW (L (z a) (x a)) (q a (z a))):=a9 h (vX (bo (y:=λ s:Σ a:X,ah (vI (x a))=>x s.1) (·.2.1) (V (V wm)) (O wm)) (v5 (vX wn (vX (au (O wm)) (O (V wm)))) (vZ (λ s:Σ a:X,ah (vI (x a))=>((s.1,vF (x s.1) s.2.1),z s.1)) l)))
lemma ia{X:zb}{Y:X->T.c}{e:X->Nat->H T}(x:Nat)(h:N Y λ a=>aC (e a x) (ci T)):N Y (λ a=>an (e a) (aF x)):=bW (λ _=>rfl) (λ _=>(aM).symm) (b7 (kh (aQ (tL h) wm)))
lemma nR{X:zb}{Y:X->T.c}{e:X->Nat->H T}(x:Nat)(h:N Y λ a=>an (e a) (aF x)):N Y (λ a=>aC (e a x) (ci T)):=fF (qL (bX (·.2) (bW (λ _=>rfl) (λ _=>aM) (tL h)) wm)) (kh wm)
lemma iM{X:zb}{Y:X->T.c}{e:X->Nat->H T}(s x:Nat)(h:N Y λ a=>aC (e a s) (ee (e a x))):N Y (λ a=>an (e a) (isSuccF s x)):=wd (bW (λ _=>rfl) (λ p=>by simp only[iff,an,S,show s≠max s x+1 by omega,show x≠max s x+1 by omega,↓reduceIte];rfl) (cZ (jG (aQ (tL h) wm)) (aQ (au (tL h)) (jH wm))))
lemma mD{X:zb}{Y:X->T.c}{e:X->Nat->H T}(s x:Nat)(h:N Y λ a=>an (e a) (isSuccF s x)):N Y (λ a=>aC (e a s) (ee (e a x))):=by
 have o:∀p:X×H T,an (S (e p.1) (max s x+1) p.2) (iff (mem (max s x+1) s) (bF (mem (max s x+1) x) (be (max s x+1) x)))=
  eA T (L p.2 (e p.1 s)) (wk (L p.2 (e p.1 x)) (aC p.2 (e p.1 x))):=λ p=>by
  simp only[iff,an,bl,aV (e p.1) (max s x+1) p.2 s,aV (e p.1) (max s x+1) p.2 x];rfl
 have l:N (λ p:X×H T=>Y p.1) (λ p=>eA T (L p.2 (e p.1 s)) (wk (L p.2 (e p.1 x)) (aC p.2 (e p.1 x)))):=bW (λ _=>rfl) o (bK (B:=λ(p:X×H T) z=>an (S (e p.1) (max s x+1) z) _) (·.2) (vZ (zS:X×H T->X) h));exact fF (jH (v6 (V (v5 wn l)) wm)) (v6 (O (v5 wn l)) (jG wm))
lemma rf{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w:Nat)(h:N Y λ a=>aC (e a w) (bR T)):N Y (λ a=>an (e a) (isInductiveF w)):=by
 refine vX (bW (λ _=>rfl) (λ _=>(aX).symm) (a3 (λ _=>ci T) (aQ (au h) (bo (x:=λ _=>ci T) (y:=λ _=>bR T) (λ _=>(0:Nat)) (aS 0) (aq _))) (ia (w+1) (bW (λ _=>rfl) (λ _=>by rw[bl]) (aq λ _=>ci T))))) (bW (λ _=>rfl) (λ _=>(aM).symm) (b7 ?_))
 refine a9 (aQ (tL h) wm) ?_
 refine bW (λ _=>rfl) (λ _=>by rw[aX,aV _ _ _ w]) (a3 (λ s:Σ _:X×H T,ah Nat=>ai T (s.2.1+1)) (aQ (au (v5 (V wn) (vZ (λ s:Σ _:X×H T,ah Nat=>s.1.1) h))) (bo (y:=λ _=>bR T) (λ s=>s.2.1+1) (bB Nat.succ succ.to_comp (V wm)) (aq _))) (iM (e:=λ s:Σ _:X×H T,ah Nat=>S (S (e s.1.1) (w+1) s.1.2) (w+2) (ai T (s.2.1+1))) (w+2) (w+1) (bW (λ _=>rfl) (λ _=>by rw[bl,aV _ _ _ _ (by omega),bl]) ?_)))
 exact fF (wg (jG wm) (fD (aQ (au (O (O (V wn)))) wm)) (f9 (eE (aK wm (au (O (O (V wn)))))))) (wg (jG wm) (fD (aQ (O (O (V wn))) wm)) (f9 (eE (aK wm (O (O (V wn)))))))
lemma r9{X:zb}{Y:X->T.c}{e:X->Nat->H T}(b:Nat){n:X->Nat}(l:N Y λ a=>an (e a) (isInductiveF b))(o:N Y λ a=>vY (n a)):N Y (λ a=>L (ai T (n a)) (e a b)):=by
 refine nP (B:=λ a k=>L (ai T k) (e a b)) o ?_ ?_
 ·exact e_ (bW (λ _=>rfl) (λ _=>aX) (V l))
   (a6 (bW (λ _=>rfl) (λ s:Σ a:X,H T=>ay (λ z=>aC z (ci T)) (bl (e s.1) (b+1) s.2)) (nR (e:=λ s:Σ a:X,H T=>S (e s.1) (b+1) s.2) (b+1) (O wm))) (V wm))
 ·have h:N (λ p:X×ah Nat=>vW (Y p.1) (vW (vY p.2.1) (L (ai T p.2.1) (e p.1 b)))) (λ p=>an (S (e p.1) (b+1) (ai T p.2.1)) (bEx (b+2) b (isSuccF (b+2) (b+1)))):=bX (λ p:X×ah Nat=>ai T p.2.1) (bW (λ _=>rfl) (λ _=>aM) (O (tL l))) (O wm)
  refine e_ (bW (λ _=>rfl) (λ p=>by rw[aX,aV _ _ _ b]) h) ?_
  exact a6 (x:=λ s:Σ p:X×ah Nat,H T=>s.2) (x':=λ s=>ai T (s.1.2.1+1)) (bW (λ _=>rfl) (λ _=>by rw[bl,aV _ _ _ _ (by omega),bl];rfl) (mD (e:=λ s:Σ p:X×ah Nat,H T=>S (S (e s.1.1) (b+1) (ai T s.1.2.1)) (b+2) s.2) (b+2) (b+1) (O wm))) (V wm)
lemma tu{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w:Nat)(h:N Y λ a=>aC (e a w) (bR T)):N Y (λ a=>an (e a) (isOmegaF w)):=by
 refine vX (rf w h) (wd (wi (bW (λ _=>rfl) (λ p=>(aM).symm) (b7 ?_))));refine a9 (aQ (bW (λ _=>rfl) (λ _=>by rw[aV _ (w+1) _ w (by omega)]) (v5 (V wn) (vZ (λ p:(X×H T)×H T=>p.1.1) h))) wm) ?_
 refine a6 (au (bW (λ _=>rfl) (λ s:Σ _:(X×H T)×H T,ah Nat=>ay (λ z=>aC z (ai T s.2.1)) (bl _ (w+2) s.1.2).symm) (O wm))) (bW (λ _=>rfl) (λ s:Σ _:(X×H T)×H T,ah Nat=>ay (L (ai T s.2.1)) (aV _ (w+2) s.1.2 (w+1) (by omega)).symm) (r9 (e:=λ s:Σ _:(X×H T)×H T,ah Nat=>S (e s.1.1.1) (w+1) s.1.1.2) (w+1) (O (V wn)) (V wm)))
lemma tw{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w:Nat)(h:N Y λ a=>an (e a) (isOmegaF w)):N Y (λ a=>aC (e a w) (bR T)):=by
 refine fF ?_ ?_
 ·have l:N (λ p:X×H T=>vW (Y p.1) (L p.2 (e p.1 w))) (λ p=>an (S (e p.1) (w+1) (bR T)) (bAll (w+2) w (mem (w+2) (w+1)))):=v6 (bK (λ _=>bR T) (O (tL h))) (rf (e:=λ p:X×H T=>S (e p.1) (w+1) (bR T)) (w+1) (bW (λ _=>rfl) (λ _=>by rw[bl]) (aq λ _=>bR T)));exact bX (d:=λ p:X×H T=>e p.1 w) (B:=λ _ z=>L z (bR T)) (·.2) (bW (λ _=>rfl) (λ p=>by rw[aM,aV _ _ _ _ (by omega)];exact ay wa (funext λ z=>ay (v9 _) (by change L (S _ (w+2) z (w+2)) (S _ (w+2) z (w+1))=_;rw[bl,aV _ _ _ _ (by omega),bl]))) l) wm
 ·refine a9 wm (a6 (au (tR wm)) (r9 w (V (v5 (V wn) (vZ (λ s:Σ _:X×H T,ah Nat=>s.1.1) h))) (V wm)))
lemma qx:gC T axExt:=λ e=>wd (wd (wi (fF (v6 (V (bK (B:=λ(p:((PUnit×H T)×H T)×H T) z=>an (S (S (S e 0 p.1.1.2) 1 p.1.2) 2 z) (iff (mem 2 0) (mem 2 1))) (·.2) (O wn))) wm) (v6 (O (bK (B:=λ(p:((PUnit×H T)×H T)×H T) z=>an (S (S (S e 0 p.1.1.2) 1 p.1.2) 2 z) (iff (mem 2 0) (mem 2 1))) (·.2) (O wn))) wm))))
lemma o7:gC T axEmpty:=λ _=>bU (λ _=>ci T) (ia 0 (aq _))
lemma pI:gC T axPair:=λ _=>wd (wd (bU (λ p=>hH p.1.2 p.2) (wd (cZ (fj wm) (wg wm (di wm) (cy wm))))))
lemma o8:gC T axUnion:=λ _=>by
 refine wd (bU (λ p=>kT p.2) (wd (cZ ?_ ?_)))
 ·refine a9 (x:=λ p:(aA×H T)×H T=>p.2) (y:=λ p=>kT p.1.2) wm (bW (λ _=>rfl) (λ _=>(aX).symm) (a3 (λ s:Σ p:(aA×H T)×H T,ah (vI (kT p.1.2))=>vF s.1.1.2 s.2.1.1) (e9 (y:=λ s:Σ p:(aA×H T)×H T,ah (vI (kT p.1.2))=>s.1.1.2) (·.2.1.1) (V (V wm))) ?_))
  exact bo (y:=λ s:Σ p:(aA×H T)×H T,ah (vI (kT p.1.2))=>vF s.1.1.2 s.2.1.1) (·.2.1.2) (O (V wm)) (O wm)
 ·refine e_ (d:=λ p:(aA×H T)×H T=>p.1.2) (B:=λ p u=>L p.2 u) (bW (λ _=>rfl) (λ _=>aX) wm) (a9 (x:=λ s=>s.2) (y:=λ s=>s.1.1.2) (V wm) ?_)
  refine a9 (x:=λ s=>s.1.1.2) (y:=λ s=>vF s.1.1.1.2 s.2.1) (aQ (O wm) (O (O wn))) ?_;exact bo (y:=λ s:Σ s1:Σ s0:Σ p:(aA×H T)×H T,H T,ah (vI s0.1.1.2),ah (vI (vF s1.1.1.1.2 s1.2.1))=>kT s.1.1.1.1.2) (λ s=>⟨s.1.2.1,s.2.1⟩) (vX (V (O wn)) (V wm)) (O wm)
lemma qy:gC T axPow:=λ _=>by
 refine wd (bU (λ p=>r8 p.2) (wd (bW (λ _=>rfl) (λ q=>by simp only[iff,an];rw[aM];rfl) (cZ ?_ ?_))))
 ·refine b7 (a9 (x:=λ p:((aA×H T)×H T)×H T=>p.1.2) (y:=λ p=>r8 p.1.1.2) (O wn) ?_)
  refine a9 (x:=λ s=>s.1.2) (y:=λ s=>vF (r8 s.1.1.1.2) s.2.1) (aQ (O wm) (O wn)) ?_
  exact bo (y:=λ s:Σ s0:Σ p:((aA×H T)×H T)×H T,ah (vI (r8 p.1.1.2)),ah (vI s0.1.1.1.2)=>s.1.1.1.1.2) (·.2.1) (V (V wm)) (O wm)
 ·refine bo (y:=λ p:(aA×H T)×H T=>r8 p.1.2)
   (λ p i=>L (vF p.1.2 i) p.2) (T.k _) (fF ?_ ?_)
  ·refine a9 (x:=λ p:((aA×H T)×H T)×H T=>p.2) (y:=λ p=>p.1.1.2) (bX (d:=λ p:((aA×H T)×H T)×H T=>p.1.2) (B:=λ p z=>L z p.1.1.2) (·.2) (O wn) wm) ?_
   exact bo (y:=λ s:Σ p:((aA×H T)×H T)×H T,ah (vI p.1.1.2)=>H.mk (vI s.1.1.1.2) (λ i=>vW (vM s.1.1.1.2 i) (L (vF s.1.1.1.2 i) s.1.1.2)) (vF s.1.1.1.2)) (·.2.1) (vX (V wm) (a6 (O wm) (O wn))) (O wm)
  ·exact a9 wm (a6 (au (O wm)) (O (V wm)))
lemma qz:gC T axInf:=λ _=>bU (λ _=>bR T) (rf 0 (aq _))
lemma ox(x:Nat)(p:vS):gC T (axSetInd x p):=by
 let y:=max x p.maxVar+1
 refine lI (wi (wd (T.u (r:=λ p q:(Nat->H T)×H T=>p.1=q.1/\hY p.2<hY q.2) (jl (·.2) (dJ (λ q:(Nat->H T)×H T=>hY q.2) fB)) ?_)))
 refine v6 (bK (B:=λ(q:(Nat->H T)×H T) z=>an (S q.1 x z) (imp (bAll y x (p.substVar x y)) p)) (·.2) (O wn)) (bW (λ _=>rfl) (λ _=>(aM (by omega)).symm) (b7 ?_))
 refine bW (λ _=>rfl) (λ q=>(dP (dX p x y (by omega)) _).symm)
  (bW (B:=λ q:((Nat->H T)×H T)×H T=>an (S q.1.1 x q.2) p) (λ _=>rfl) (λ q=>by
   refine bq λ v D=>?_;have o:v<=p.maxVar:=bz D
   by_cases l:v=x
   ·subst l;simp[bl]
   ·simp[S,l,show v≠y by omega])
   (a9 (x:=λ r:((Nat->H T)×H T)×H T=>r.2) (y:=λ r=>r.1.2) (bW (λ _=>rfl) (λ r=>ay (L r.2) (bl r.1.1 x r.1.2)) wm) (dB (e:=λ s:Σ r:((Nat->H T)×H T)×H T,ah (vI r.1.2)=>s.1.1.1) (u:=λ s=>vF s.1.1.2 s.2.1) (v:=λ s=>s.1.2) p x (au (O wm))
    (v6 (bK (λ s:Σ r:((Nat->H T)×H T)×H T,ah (vI r.1.2)=>(⟨(s.1.1.1,vF s.1.1.2 s.2.1),rfl,i5 s.1.1.2 s.2.1⟩:{q:(Nat->H T)×H T // q.1=s.1.1.1/\hY q.2<hY s.1.1.2})) (O (V wn))) (V (V wn))))))
lemma qA(z:Nat)(p:vS):gC T (axSep z p):=by
 refine lI (wd (bU (λ q=>hT q.2 λ u=>an (S q.1 z u) p)
  (wd (bW (λ _=>rfl) (λ q=>by
   simp only[iff,an,bl,aV _ z _ (max z p.maxVar+1),aV _ z _ (max z p.maxVar+2),aV _ (max z p.maxVar+2) _ (max z p.maxVar+1)]
   have l:an (S (S (S q.1.1 (max z p.maxVar+1) q.1.2) (max z p.maxVar+2) (hT q.1.2 λ u=>an (S q.1.1 z u) p)) z q.2) p=an (S q.1.1 z q.2) p :=
    bq λ v o=>by
     have:=bz o;by_cases h:v=z
     ·subst h;simp
     ·simp[S,h,show v≠max z p.maxVar+2 by omega,
       show v≠max z p.maxVar+1 by omega]
   rw[l];rfl) (cZ ?_ ?_)))))
 ·exact iG (x:=λ q:((Nat->H T)×H T)×H T=>q.1.2) (z:=λ q=>q.2) (q:=λ q w=>an (S q.1.1 z w) p) (dB (e:=λ r:((((Nat->H T)×H T)×H T)×H T)×H T=>r.1.1.1.1) p z (V wm) (O wm)) wm
 ·exact gT (x:=λ q:((Nat->H T)×H T)×H T=>q.1.2) (z:=λ q=>q.2) (q:=λ q w=>an (S q.1.1 z w) p)
   (dB (e:=λ r:((((Nat->H T)×H T)×H T)×H T)×H T=>r.1.1.1.1) p z (V wm) (O wm))
   (V wm) (O wm)
lemma qB(x y:Nat)(p:vS)(l:x≠y):gC T (axRep x y p):=by
 let b:=max (max x y) p.maxVar
 have h2 (e:Nat->H T) (av bv u w:H T): an (S (S (S (S e (b+1) av) (b+2) bv) x u) y w) p=an (S (S e x u) y w) p :=
  bq λ v h=>by have:=bz h;simp only[S];split_ifs<;>first|rfl|omega
 have h1 (e:Nat->H T) (av u w:H T):an (S (S (S e (b+1) av) x u) y w) p=an (S (S e x u) y w) p :=
  bq λ v h=>by have:=bz h;simp only[S];split_ifs<;>first|rfl|omega
 have a (e:Nat->H T) (u w:H T):S (S e x u) y w=S (S e y w) x u :=
  funext λ v=>by simp only[S];split_ifs<;>first|rfl|omega
 let r:=aZ p (all (b+3) (imp (p.substVar y (b+3)) (be (b+3) y)));refine lI (wd (wi ?_))
 refine wb (T.vk (Y:=λ q:(Nat->H T)×H T=>vW T.e (an (S q.1 (b+1) q.2) (bAll x (b+1) (ex y r)))) (I:=λ q=>vI q.2) (m:=λ q=>vM q.2) (φ:=λ q i w=>an (S (S q.1 x (vF q.2 i)) y w) p) (lH (M:=λ q i=>vM q.2 i) (B:=λ q i=>v8 λ w=>an (S (S q.1 x (vF q.2 i)) y w) p) (wb (bX (d:=λ s:Σ q:(Nat->H T)×H T,ah (vI q.2)=>s.1.2) (B:=λ s u=>an (S (S s.1.1 (b+1) s.1.2) x u) (ex y r)) (λ s=>vF s.1.2 s.2.1) (bW (λ _=>rfl) (λ _=>by rw[aM (by omega),bl]) (O wn)) (e9 (y:=λ s:Σ q:(Nat->H T)×H T,ah (vI q.2)=>s.1.2) (·.2.1) wm)) (bU zV (bW (λ _=>rfl) (λ _=>h1 _ _ _ _) (V (O wo))))))) (bU (λ s=>H.mk s.2.1 s.2.2.1 s.2.2.2) (bW (λ _=>rfl) (λ _=>(aM (by omega)).symm) (b7 (a9 (y:=λ q:(Σ _:(Nat->H T)×H T,Σ J:Type,(J->T.c)×(J->H T))×H T=>q.1.1.2) (bW (λ _=>rfl) (λ _=>by rw[aV _ _ _ _ (by omega),bl]) wm) (wb (v6 (bK (B:=λ(q:Σ r:(Σ _:(Nat->H T)×H T,Σ J:Type,(J->T.c)×(J->H T))×H T,ah (vI r.1.1.2))(i:ah (vI q.1.1.1.2))=>v9 (vM q.1.1.1.2 i.1) (v8 λ j:ah q.1.1.2.1=>vW (q.1.1.2.2.1 j.1) (an (S (S q.1.1.1.1 x (vF q.1.1.1.2 i.1)) y (q.1.1.2.2.2 j.1)) p))) zV (O (V wn))) (V wm)) (bW (λ _=>rfl) (λ _=>(aX (by omega)).symm) (a3 (λ q=>q.1.1.1.2.2.2 q.2.1) (bW (λ _=>rfl) (λ _=>by rw[aV _ _ _ _ (by omega),bl]) (e9 (y:=λ q=>H.mk q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2) (·.2.1) (V wm))) (bW (λ _=>rfl) (λ _=>((h2 _ _ _ _ _).trans (ay (an · p) (a _ _ _))).symm) (dB p x (au (O (O (V wo)))) (bW (λ _=>rfl) (λ _=>ay (an · p) (a _ _ _)) (O wm)))))))))))
lemma pJ{q:vS}(h:q∈IZFRep):gC T q:=by
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|⟨x,r,rfl⟩|⟨z,r,rfl⟩|⟨x,y,r,hn,rfl⟩
 exacts[qx,o7,pI,o8,qy,qz,ox x r,qA z r,qB x y r hn]
end s4
section s5
variable {T:TV}
def a_{T:TV}(a b:H T):H T:=hH (eJ a) (hH a b)
def eV{T:TV}(a b c:H T):H T:=a_ a (a_ b c)
def t8(T:TV):H T:=ai T 1
@[simp] theorem aN {X:Type*}(e:Nat->X) (x:Nat) (v:X): S e x v x=v:=f0 rfl
@[simp] theorem aI {X:Type*}(e:Nat->X) (x:Nat) (v:X) (y:Nat) (h:y≠x): S e x v y=e y:=fM h
lemma tW{X:zb}{A B C:X->T.c}(h:N A C):N (λ a=>vW (A a) (B a)) C:=v5 (T.K A B) h
lemma K{X:zb}{A B B':X->T.c}(l:∀ a,B a=B' a)(h:N A B):N A B':=bW (λ _=>rfl) l h
lemma cJ(p:T.g)(x:H T):T.d p (aC x x):=v_ oQ x p (T.o p)
lemma i6{p:T.g}{x y:H T}(h:T.d p (aC x y)):T.d p (aC y x):=v_ oR (x,y) p h
lemma nS{p:T.g}{x y z:H T}(l:T.d p (aC x y))(h:T.d p (aC y z)):T.d p (aC x z):=v_ nQ ((x,y),z) p (wq ⟨l,h⟩)
lemma fE{p:T.g}{x x' y y':H T}(o:T.d p (aC x x'))(h:T.d p (aC y y'))(l:T.d p (L x y)):T.d p (L x' y'):=v_ (jV (x:=λ _:aA=>x) (x':=λ _=>x') (y:=λ _=>y) (y':=λ _=>y') (V wn) (O wn) wm) (aJ:aA) p (wq ⟨wq ⟨o,h⟩,l⟩)
lemma lJ{p:T.g}{e:Nat->H T}{x:Nat}{u v:H T}{q:vS}(h:T.d p (aC u v))(l:T.d p (an (S e x u) q)):T.d p (an (S e x v) q):=v_ (dB (e:=λ _:aA=>e) (u:=λ _=>u) (v:=λ _=>v) q x wn wm) aJ p (wq ⟨h,l⟩)
lemma nT(p:T.g)(x:H T):¬T.d p (L x x):=λ h=>Acc.recOn ((tq p).apply x) (λ _ _ ih l=>ih _ l l) h
lemma j4(p:T.g)(z:H T):¬T.d p (L z (ci T)):=λ h=>T.G p (v_ (kh (B:=λ _:aA=>T.q) (z:=λ _=>z) wo) aJ p h)
lemma nU{p:T.g}{z x:H T}:T.d p (L z (ee x))↔T.d p (L z x)\/T.d p (aC z x):=⟨λ h=>(T.z p _ _).mp (v_ (jG (z:=λ _:aA=>z) (x:=λ _=>x) wo) (aJ:aA) p h),λ h=>v_ (jH (z:=λ _:aA=>z) (x:=λ _=>x) wo) (aJ:aA) p ((T.z p _ _).mpr h)⟩
lemma lf{p:T.g}{z:H T}(h:T.d p (L z (bR T))):∃n:Nat,T.d p (aC z (ai T n)):=by rcases(wc p _).mp h with⟨⟨n⟩,l⟩;exact⟨n,(wp l).2⟩
lemma lg(p:T.g):∀{m n:Nat},m<n->T.d p (L (ai T m) (ai T n))
 |_,0,h=>absurd h (bY _)
 |_,_+1,h=>nU.mpr ((Nat.lt_succ_iff_lt_or_eq.mp h).elim (λ o=>bh (lg p o)) λ l=>a4 (l▸cJ p _))
lemma bL{p:T.g}{m n:Nat}(h:T.d p (aC (ai T m) (ai T n))):m=n:=by
 rcases zI m n with hl|rfl|hg
 ·exact fH (fE (cJ p _) (i6 h) (lg p hl)) (nT p _)
 ·rfl
 ·exact fH (fE (cJ p _) h (lg p hg)) (nT p _)
lemma oy{p:T.g}{m n:Nat}:T.d p (L (ai T m) (ai T n))↔m<n:=by
 refine⟨?_,lg p⟩
 induction n with
 |zero=>intro h;exact absurd h (j4 p _)
 |succ n ih=>
  intro h;rcases nU.mp h with hl|he
  ·exact eQ (ih hl)
  ·exact(bL he)▸bN n
lemma a8{X:zb}{Y:X->T.c}{n:X->Nat}(h:N Y λ a=>vY (n a)):N Y (λ a=>L (ai T (n a)) (bR T)):=bo (y:=λ _=>bR T) n h (aq _)
lemma mE{X:zb}{Y:X->T.c}{m n:X->Nat}(h:∀ a,m a<n a)(D:N Y λ a=>vY (m a))(o:N Y λ a=>vY (n a)):N Y (λ a=>L (ai T (m a)) (ai T (n a))):=by have E:N Y (λ a=>vY (n a-m a-1)):=dy (λ a b=>a-b-1) (nat_sub.comp (nat_sub.comp fst snd) (cS 1)).to_comp.to₂ o D;have l:=nP (B:=λ a k=>L (ai T (m a)) (ai T (m a+1+k))) E (jH (eI (aq _))) (jH (fi (tR wm)));exact K (λ a=>by rw[show m a+1+(n a-m a-1)=n a from by have:=h a;omega]) l
lemma t9{X:zb}{Y:X->T.c}{e:X->Nat->H T}(x:Nat)(h:N Y λ a=>aC (e a x) (t8 T)):N Y (λ a=>an (e a) (isOneF x)):=vX (K (λ _=>(aX (by omega)).symm) (a3 (λ _=>ci T) (aQ (au h) (jH (eI (aq _)))) (ia (x+1) (K (λ _=>by rw[bl]) (aq λ _=>ci T))))) (K (λ _=>(aM (by omega)).symm) (b7 (wg (jG (aQ (tL h) wm)) (kh wm) (ia (x+1) (K (λ _=>by rw[bl];rfl) wm)))))
lemma mF{p:T.g}{e:Nat->H T}{x:Nat}(h:T.d p (an e (aF x))):T.d p (aC (e x) (ci T)):=v_ (nR (e:=λ _:aA=>e) x wo) (aJ:aA) p h
lemma uK{p:T.g}{e:Nat->H T}{x:Nat}(h:T.d p (an e (isOneF x))):T.d p (aC (e x) (t8 T)):=by
 have l:N (λ _:aA=>an e (isOneF x)) (λ _=>aC (e x) (t8 T)):=fF (jH (eI (K (λ _:aA×H T=>by rw[bl];rfl) (nR (e:=λ q:aA×H T=>S e (x+1) q.2) (x+1) (bX (d:=λ _:aA×H T=>e x) (B:=λ _ u=>an (S e (x+1) u) (aF (x+1))) (·.2) (K (λ _=>aM) (O wn)) wm))))) (wg (jG wm) (kh wm) (e_ (d:=λ _=>e x) (B:=λ _ u=>an (S e (x+1) u) (aF (x+1))) (K (λ _=>aX) (V (V wn))) (a6 (aK (K (λ _=>by rw[bl];rfl) (nR (e:=λ s:Σ _:aA×H T,H T=>S e (x+1) s.2) (x+1) (O wm))) (au (O wn))) (V wm))));exact v_ l aJ p h
lemma lh{p:T.g}{e:Nat->H T}{s x:Nat}(h:T.d p (an e (isSuccF s x))):T.d p (aC (e s) (ee (e x))):=v_ (mD (e:=λ _:aA=>e) s x wo) (aJ:aA) p h
lemma tx{X:zb}{Y:X->T.c}{e:X->Nat->H T}(s a:Nat)(h:N Y λ i=>aC (e i s) (eJ (e i a))):N Y (λ i=>an (e i) (isSingletonF s a)):=wd (K (λ q=>by simp+zetaDelta(discharger:=omega)only[iff,an,aN,aI];rfl) (cZ (fS (aQ (tL h) wm)) (aQ (au (tL h)) (eE wm))))
lemma ty{X:zb}{Y:X->T.c}{e:X->Nat->H T}(s a:Nat)(h:N Y λ i=>an (e i) (isSingletonF s a)):N Y (λ i=>aC (e i s) (eJ (e i a))):=by
 have l:N (λ q:X×H T=>Y q.1) (λ q=>eA T (L q.2 (e q.1 s)) (aC q.2 (e q.1 a))):=K (λ _=>by simp+zetaDelta(discharger:=omega)only[iff,an,aN,aI];rfl) (bK (·.2) (vZ zS h));exact fF (eE (v6 (V (tL l)) wm)) (v6 (O (tL l)) (fS wm))
lemma tz{X:zb}{Y:X->T.c}{e:X->Nat->H T}(s a b:Nat)(h:N Y λ i=>aC (e i s) (hH (e i a) (e i b))):N Y (λ i=>an (e i) (isUPairF s a b)):=wd (K (λ _=>by simp+zetaDelta(discharger:=omega)only[iff,an,aN,aI];rfl) (cZ (fj (aQ (tL h) wm)) (aQ (au (tL h)) (wg wm (di wm) (cy wm)))))
lemma tA{X:zb}{Y:X->T.c}{e:X->Nat->H T}(s a b:Nat)(h:N Y λ i=>an (e i) (isUPairF s a b)):N Y (λ i=>aC (e i s) (hH (e i a) (e i b))):=by
 have l:N (λ q:X×H T=>Y q.1) (λ q=>eA T (L q.2 (e q.1 s)) (wk (aC q.2 (e q.1 a)) (aC q.2 (e q.1 b)))):=K (λ _=>by simp+zetaDelta(discharger:=omega)only[iff,an,aN,aI];rfl) (bK (·.2) (vZ zS h));exact fF (wg (v6 (V (tL l)) wm) (di wm) (cy wm)) (v6 (O (tL l)) (fj wm))
lemma r_{X:zb}{Y:X->T.c}{a a' b l:X->H T}(o:N Y λ i=>aC (a i) (a' i))(h:N Y λ i=>aC (b i) (l i)):N Y (λ i=>aC (hH (a i) (b i)) (hH (a' i) (l i))):=fF (wg (fj wm) (di (aK wm (tW (tL o)))) (cy (aK wm (tW (tL h))))) (wg (fj wm) (di (aK wm (au (tW (tL o))))) (cy (aK wm (au (tW (tL h))))))
lemma t_{X:zb}{Y:X->T.c}{a a':X->H T}(h:N Y λ i=>aC (a i) (a' i)):N Y (λ i=>aC (eJ (a i)) (eJ (a' i))):=fF (eE (aK (fS wm) (tL h))) (eE (aK (fS wm) (au (tL h))))
lemma bE{X:zb}{Y:X->T.c}{a a' b h:X->H T}(l:N Y λ i=>aC (a i) (a' i))(o:N Y λ i=>aC (b i) (h i)):N Y (λ i=>aC (a_ (a i) (b i)) (a_ (a' i) (h i))):=r_ (t_ l) (r_ l o)
lemma bM{X:zb}{Y:X->T.c}{a₁ b₁ a₂ b₂:X->H T}(h:N Y λ i=>aC (a_ (a₁ i) (b₁ i)) (a_ (a₂ i) (b₂ i))):N Y (λ i=>vW (aC (a₁ i) (a₂ i)) (aC (b₁ i) (b₂ i))):=by
 have l:N Y (λ i=>aC (a₁ i) (a₂ i)):=wg (fj (aQ h (di (aq _)))) (fS (aQ wm (eE (aq _)))) (au (fS (aQ (au wm) (di (aq _)))))
 have D:N (λ i:X=>vW (Y i) (aC (hH (a₁ i) (b₁ i)) (eJ (a₂ i))))
  (λ i=>aC (b₁ i) (b₂ i)):=by
  have o:N (λ i:X=>vW (Y i) (aC (hH (a₁ i) (b₁ i)) (eJ (a₂ i)))) (λ i=>aC (b₁ i) (a₂ i)):=fS (aQ wm (cy (aq _)));exact wg (fj (aQ (au (tW h)) (cy (aq _)))) (aK (tW o) (aK (au (tW (tW l))) (au (fS (aQ wm (cy (aq _))))))) (wg (fj (aQ wm (cy (aq _)))) (aK (tW (tW o)) (aK (au (tW (tW (tW l)))) (au wm))) (au wm))
 have E:N (λ i:X=>vW (Y i) (aC (hH (a₁ i) (b₁ i)) (hH (a₂ i) (b₂ i)))) (λ i=>aC (b₁ i) (b₂ i)):=wg (fj (aQ wm (cy (aq _)))) (wg (fj (aQ (au (tW (tW h))) (cy (aq _)))) (aK (O wn) (aK (au (tW (tW (tW l)))) (au (fS (aQ wm (cy (aq _))))))) (wg (fj (aQ wm (cy (aq _)))) (aK (O (V wn)) (aK (au (tW (tW (tW (tW l))))) (au wm))) (au wm))) wm;exact vX l (wg (fj (aQ h (cy (aq _)))) D E)
lemma i7{p:T.g}{a₁ b₁ a₂ b₂:H T}(h:T.d p (aC (a_ a₁ b₁) (a_ a₂ b₂))):T.d p (aC a₁ a₂)/\T.d p (aC b₁ b₂):=wp (v_ (bM (a₁:=λ _:aA=>a₁) (b₁:=λ _=>b₁) (a₂:=λ _=>a₂) (b₂:=λ _=>b₂) wo) (aJ:aA) p h)
lemma jz{X:zb}{Y:X->T.c}{e:X->Nat->H T}(q a b:Nat)(h:N Y λ i=>aC (e i q) (a_ (e i a) (e i b))):N Y (λ i=>an (e i) (eT q a b)):=wd (K (λ _=>by simp+zetaDelta(discharger:=omega)only[iff,an,aN,aI];rfl) (cZ (wg (fj (aQ (tL h) wm)) (fi (tx (e:=λ r:X×H T=>S (e r.1) (max (max q a) b+1) r.2) _ a (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) wm))) (eI (tz (e:=λ r:X×H T=>S (e r.1) (max (max q a) b+1) r.2) _ a b (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) wm)))) (aQ (au (tL h)) (wg wm (di (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (ty (e:=λ r:X×H T=>S (e r.1) (max (max q a) b+1) r.2) _ a wm))) (cy (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (tA (e:=λ r:X×H T=>S (e r.1) (max (max q a) b+1) r.2) _ a b wm)))))))
lemma jW{X:zb}{Y:X->T.c}{e:X->Nat->H T}(q a b:Nat)(h:N Y λ i=>an (e i) (eT q a b)):N Y (λ i=>aC (e i q) (a_ (e i a) (e i b))):=by
 let s:=max (max q a) b+1
 have l:N (λ r:X×H T=>Y r.1) (λ r=>eA T (L r.2 (e r.1 q)) (wk (an (S (e r.1) s r.2) (isSingletonF s a)) (an (S (e r.1) s r.2) (isUPairF s a b)))):=K (λ _=>by simp+zetaDelta(discharger:=omega)only[iff,an,aN,aI];rfl) (bK (·.2) (vZ zS h));exact fF (wg (v6 (V (tL l)) wm) (di (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (ty (e:=λ r:X×H T=>S (e r.1) s r.2) s a wm))) (cy (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (tA (e:=λ r:X×H T=>S (e r.1) s r.2) s a b wm)))) (v6 (O (tL l)) (wg (fj wm) (fi (tx (e:=λ r:X×H T=>S (e r.1) s r.2) s a (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) wm))) (eI (tz (e:=λ r:X×H T=>S (e r.1) s r.2) s a b (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) wm)))))
lemma cm{X:zb}{Y:X->T.c}{e:X->Nat->H T}(f a b:Nat)(h:N Y λ i=>L (a_ (e i a) (e i b)) (e i f)):N Y (λ i=>an (e i) (hasPairF f a b)):=K (λ _=>(aX (by omega)).symm) (a3 (λ i=>a_ (e i a) (e i b)) h (jz _ a b (K (λ i=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (aq λ i=>a_ (e i a) (e i b)))))
lemma cW{X:zb}{Y:X->T.c}{e:X->Nat->H T}(f a b:Nat)(h:N Y λ i=>an (e i) (hasPairF f a b)):N Y (λ i=>L (a_ (e i a) (e i b)) (e i f)):=e_ (K (λ _=>aX) h) (a6 (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (jW _ a b (tR wm))) (tR wn))
lemma rh{X:zb}{Y:X->T.c}{e:X->Nat->H T}(t u v w:Nat)(h:N Y λ i=>aC (e i t) (eV (e i u) (e i v) (e i w))):N Y (λ i=>an (e i) (isKTripleF t u v w)):=bU (λ i=>a_ (e i v) (e i w)) (vX (jz (max (max t u) (max v w)+1) v w (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (aq λ i=>a_ (e i v) (e i w)))) (jz t u (max (max t u) (max v w)+1) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) h)))
lemma tB{X:zb}{Y:X->T.c}{e:X->Nat->H T}(t u v w:Nat)(h:N Y λ i=>an (e i) (isKTripleF t u v w)):N Y (λ i=>aC (e i t) (eV (e i u) (e i v) (e i w))):=wb h (aK (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (jW (e:=λ s:Σ _:X,H T=>S (e s.1) (max (max t u) (max v w)+1) s.2) t u (max (max t u) (max v w)+1) (O wm))) (bE (a:=λ s:Σ _:X,H T=>e s.1 u) (a':=λ s:Σ _:X,H T=>e s.1 u) (b:=λ s:Σ _:X,H T=>s.2) (aq _) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (jW (e:=λ s:Σ _:X,H T=>S (e s.1) (max (max t u) (max v w)+1) s.2) (max (max t u) (max v w)+1) v w (V wm)))))
lemma pK{X:zb}{Y:X->T.c}{e:X->Nat->H T}(l a b c:Nat)(h:N Y λ i=>L (eV (e i a) (e i b) (e i c)) (e i l)):N Y (λ i=>an (e i) (hasTripleF l a b c)):=K (λ _=>(aX (by omega)).symm) (a3 (λ i=>eV (e i a) (e i b) (e i c)) h (rh _ a b c (K (λ i=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (aq λ i=>eV (e i a) (e i b) (e i c)))))
lemma sd{X:zb}{Y:X->T.c}{e:X->Nat->H T}(l a b c:Nat)(h:N Y λ i=>an (e i) (hasTripleF l a b c)):N Y (λ i=>L (eV (e i a) (e i b) (e i c)) (e i l)):=e_ (K (λ _=>aX) h) (a6 (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (tB _ a b c (tR wm))) (tR wn))
lemma hI{p:T.g}{e:Nat->H T}{f a b:Nat}(h:T.d p (an e (hasPairF f a b))):T.d p (L (a_ (e a) (e b)) (e f)):=v_ (cW (e:=λ _:aA=>e) f a b wo) (aJ:aA) p h
lemma tD{p:T.g}{e:Nat->H T}{l a b c:Nat}(h:T.d p (an e (hasTripleF l a b c))):T.d p (L (eV (e a) (e b) (e c)) (e l)):=v_ (sd (e:=λ _:aA=>e) l a b c wo) (aJ:aA) p h
def dM(T:TV)(g:Nat->H T):H T:=H.mk Nat vY (λ n=>a_ (ai T n) (g n))
lemma nz{X:zb}{Y:X->T.c}{e:X->Nat->H T}{g:X->Nat->H T}(f d:Nat)(D:N Y λ i=>aC (e i f) (dM T (g i)))(J:N Y λ i=>aC (e i d) (bR T)):N Y (λ i=>an (e i) (isFuncOnF f d)):=by
 refine vX ?_ (vX ?_ ?_)
 ·refine K (λ _=>(aM (by omega)).symm) (b7 ?_)
  refine a9 (x:=λ r:X×H T=>r.2) (y:=λ r=>dM T (g r.1)) (aQ (tL D) wm) ?_
  exact K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega)]) (a3 (λ s:Σ _:X×H T,ah Nat=>ai T s.2.1) (aQ (au (v5 (V wn) (vZ (λ s:Σ _:X×H T,ah Nat=>s.1.1) J))) (a8 (V wm))) (bU (λ s:Σ _:X×H T,ah Nat=>g s.1.1 s.2.1) (jz (e:=λ s:Σ _:X×H T,ah Nat=>S (S (S (e s.1.1) (max f d+1) s.1.2) (max f d+2) (ai T s.2.1)) (max f d+3) (g s.1.1 s.2.1)) (max f d+1) (max f d+2) (max f d+3) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (O wm)))))
 ·refine K (λ _=>(aM (by omega)).symm) (b7 ?_)
  refine a9 (x:=λ r:X×H T=>r.2) (y:=λ r=>bR T) (aQ (tL J) wm) ?_
  exact bU (λ s:Σ _:X×H T,ah Nat=>g s.1.1 s.2.1) (cm (e:=λ s:Σ _:X×H T,ah Nat=>S (S (e s.1.1) (max f d+2) s.1.2) (max f d+3) (g s.1.1 s.2.1)) f (max f d+2) (max f d+3) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (aQ (au (v5 (V wn) (vZ (λ s:Σ _:X×H T,ah Nat=>s.1.1) D))) (bo (x:=λ s:Σ _:X×H T,ah Nat=>a_ s.1.2 (g s.1.1 s.2.1)) (y:=λ s=>dM T (g s.1.1)) (·.2.1) (V wm) (bE (O wm) (aq _))))))
 ·refine K (λ _=>(aM (by omega)).symm) (b7 (wd (wd (wi ?_))))
  have l:∀{C:((X×H T)×H T)×H T->T.c},N (λ r=>vW (vW (Y r.1.1.1) (L r.1.1.2 (e r.1.1.1 d))) (C r)) (λ r=>aC (e r.1.1.1 f) (dM T (g r.1.1.1))):=v5 (V wn) (vZ (λ r:((X×H T)×H T)×H T=>r.1.1.1) D);let h:((X×H T)×H T)×H T->Nat->H T:=λ r=>S (S (S (e r.1.1.1) (max f d+2) r.1.1.2) (max f d+3) r.1.2) (max f d+4) r.2
  have qS:N (λ r:((X×H T)×H T)×H T=>vW (vW (Y r.1.1.1) (L r.1.1.2 (e r.1.1.1 d))) (vW (an (h r) (hasPairF f (max f d+2) (max f d+3))) (an (h r) (hasPairF f (max f d+2) (max f d+4))))) (λ r=>L (a_ r.1.1.2 r.1.2) (dM T (g r.1.1.1))):=aQ l (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (cW (e:=h) f (max f d+2) (max f d+3) (V wm)));have U:N (λ r:((X×H T)×H T)×H T=>vW (vW (Y r.1.1.1) (L r.1.1.2 (e r.1.1.1 d))) (vW (an (h r) (hasPairF f (max f d+2) (max f d+3))) (an (h r) (hasPairF f (max f d+2) (max f d+4))))) (λ r=>L (a_ r.1.1.2 r.2) (dM T (g r.1.1.1))):=aQ l (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (cW (e:=h) f (max f d+2) (max f d+4) (O wm)));refine K (λ r=>by change aC r.1.2 r.2=aC (h r (max f d+3)) (h r (max f d+4));dsimp only[h];rw[aV _ _ _ _ (by omega),bl,bl]) (a9 qS (a9 (tW (vZ zR U)) ?_))
  let Γr:((X×H T)×H T)×H T->T.c:=λ r=>vW (vW (Y r.1.1.1) (L r.1.1.2 (e r.1.1.1 d))) (vW (an (h r) (hasPairF f (max f d+2) (max f d+3))) (an (h r) (hasPairF f (max f d+2) (max f d+4))));let Γ2:(Σ _:Σ _:((X×H T)×H T)×H T,ah Nat,ah Nat)->T.c:=λ s=>vW (vW (Γr s.1.1) (vW (vY s.1.2.1) (aC (a_ s.1.1.1.1.2 s.1.1.1.2) (a_ (ai T s.1.2.1) (g s.1.1.1.1.1 s.1.2.1))))) (vW (vY s.2.1) (aC (a_ s.1.1.1.1.2 s.1.1.2) (a_ (ai T s.2.1) (g s.1.1.1.1.1 s.2.1))));have jx:N Γ2 (λ s=>aC s.1.1.1.2 (g s.1.1.1.1.1 s.1.2.1)):=O (bM (O (O wn)));have qY:N Γ2 (λ s=>aC s.1.1.2 (g s.1.1.1.1.1 s.2.1)):=O (bM (O wm))
  refine fz (Q:=λ s=>s.1.2.1=s.2.1)
   (λ s p qZ=>by
    obtain⟨E,o⟩:=wp qZ;obtain⟨_,G⟩:=wp E
    exact bL (nS (i6 (i7 (wp G).2).1) (i7 (wp o).2).1))
   (aK (vZ Subtype.val jx) (au (K (λ s=>ay (λ k=>aC s.1.1.1.2 (g s.1.1.1.1.1.1 k)) s.2.symm) (vZ Subtype.val qY))))
lemma cX{X:zb}{Y:X->T.c}{g:X->Nat->H T}{n:X->Nat}(h:N Y λ i=>vY (n i)):N Y (λ i=>L (a_ (ai T (n i)) (g i (n i))) (dM T (g i))):=bo (y:=λ i=>dM T (g i)) n h (aq _)
lemma se{p:T.g}{e:Nat->H T}{f d:Nat}(qZ:T.d p (an e (isFuncOnF f d))):(∀ u,T.d p (L u (e d))->∃v,T.d p (L (a_ u v) (e f)))/\(∀ u h l,T.d p (L u (e d))->T.d p (L (a_ u h) (e f))-> T.d p (L (a_ u l) (e f))->T.d p (aC h l)):=by
 obtain⟨_,jx⟩:=wp qZ;obtain⟨D,o⟩:=wp jx;refine⟨λ u G=>?_,λ u h l G qY qk=>?_⟩
 ·rw[aM (by omega)]at D
  rcases(wc p _).mp (wh p _ _ (wj p _ D u) G)with⟨v,qS⟩;exact⟨v,by simpa +zetaDelta(discharger:=omega)using hI qS⟩
 ·rw[aM (by omega)]at o
  have U:=wj p _ (wj p _ (wh p _ _ (wj p _ o u) G) h) l;have J:=v_ (cm (e:=λ _:aA=>S (S (S e (max f d+2) u) (max f d+3) h) (max f d+4) l) f (max f d+2) (max f d+3) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (T.h λ _=>L (a_ u h) (e f)))) aJ p qY;have E:=v_ (cm (e:=λ _:aA=>S (S (S e (max f d+2) u) (max f d+3) h) (max f d+4) l) f (max f d+2) (max f d+4) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (T.h λ _=>L (a_ u l) (e f)))) aJ p qk;simpa +zetaDelta(discharger:=omega) [an]using wh p _ _ U (wq ⟨J,E⟩)
def lK(w:Nat):vR Nat->vS->vS
 |[],q=>q
 |x::xs,q=>bAll x w (lK w xs q)
@[simp] def df {T:TV}(e:Nat->H T):vR Nat->vR Nat->Nat->H T
 |x::xs,n::ns=>df (S e x (ai T n)) xs ns
 |_,_=>e
def ri(T:TV):vR Nat->T.c
 |[]=>T.e
 |n::ns=>vW (vY n) (ri T ns)
lemma jI{X:zb}{Y:X->T.c}{e:X->Nat->H T}{w:Nat}:∀(xs:vR Nat){q:vS},(∀x∈xs,x≠w)->(∀ a,e a w=bR T)-> N (λ s:Σ _:X,ah {ns:vR Nat // ns.length=xs.length}=>vW (Y s.1) (ri T s.2.1.1)) (λ s=>an (df (e s.1) xs s.2.1.1) q)-> N Y (λ a=>an (e a) (lK w xs q))
 |[],_,_,_,h=>v5 (vX (T.h Y) (T.k Y))
  (vZ (λ a=>⟨a,bp ⟨[],rfl⟩⟩) h)
 |x::xs,q,hxw,hw,h=>by
  have l:w≠x:=Ne.symm (hxw x cu);refine K (λ _=>(aM l).symm) (b7 ?_);refine a9 (K (λ p=>by rw[hw p.1]) wm) ?_;refine dB (lK w xs q) x (au (tR wm)) ?_
  refine jI xs (λ y o=>hxw y (b9 x o)) (λ s=>by rw[aV _ _ _ _ l,hw s.1.1]) ?_
  exact v5 (vX (V (V wn)) (vX (V (O wn)) wm)) (vZ (λ r:Σ s:Σ _:X×H T,ah Nat,ah {ns:vR Nat // ns.length=xs.length}=>⟨r.1.1.1,bp ⟨r.1.2.1::r.2.1.1,ay Nat.succ r.2.1.2⟩⟩) h)
lemma sf{X:zb}{Y:X->T.c}{e:X->Nat->H T}{w:Nat}:∀(xs:vR Nat)(l:vR (X->Nat)){q:vS},l.length=xs.length->(∀x∈xs,x≠w)->(∀ a,e a w=bR T)->(∀f∈l,N Y λ a=>vY (f a))-> N Y (λ a=>an (e a) (lK w xs q))-> N Y (λ a=>an (df (e a) xs (l.map λ f=>f a)) q)
 |[],[],_,_,_,_,_,h=>h
 |x::xs,f::l,_,hl,hxw,hw,hfn,h=>by
  have o:w≠x:=Ne.symm (hxw x cu);exact sf xs l (Nat.succ.inj hl) (λ y D=>hxw y (b9 x D)) (λ a=>by rw[aV _ _ _ _ o,hw a]) (λ g E=>hfn g (b9 f E)) (bX (λ a=>ai T (f a)) (K (λ _=>aM o) h) (K (λ a=>ay (L _) (hw a).symm) (a8 (hfn f cu))))
lemma ll{X:zb}{Y:X->T.c}{ns:X->vR Nat}:∀(k:Nat),(∀ a,k<(ns a).length)->N Y (λ a=>ri T (ns a))-> N Y (λ a=>vY ((ns a).getD k 0))
 |0,hk,h=>
  V (B:=λ a=>ri T (ns a).tail) (K (λ a=>by
   have l:=hk a;revert l;cases ns a with
   |nil=>intro l;cases l
   |cons _ _=>intro _;rfl) h)
 |k+1,hk,h=>
  K (B:=λ a=>vY ((ns a).tail.getD k 0)) (λ a=>by
   have l:=hk a;revert l;cases ns a with
   |nil=>intro l;cases l
   |cons _ _=>intro _;rfl)
   (ll (ns:=λ a=>(ns a).tail) k
    (λ a=>by
     have l:=hk a;revert l;cases ns a with
     |nil=>intro l;cases l
     |cons _ _=>intro l;exact f_ l)
    (O (A:=λ a=>vY ((ns a).getD 0 0)) (K (λ a=>by
     have l:=hk a;revert l;cases ns a with
     |nil=>intro l;cases l
     |cons _ _=>intro _;rfl) h)))
lemma sh{p:T.g}{e:Nat->H T}{w a b c na nb nc:Nat}(o:e w=bR T)(ha:e a=ai T na)(hb:e b=ai T nb)(hc:e c=ai T nc)(h:T.d p (an e (isNatAddF w a b c))):na+nb=nc:=by
 rcases(wc p _).mp h with⟨D,hf⟩;obtain⟨G,J⟩:=wp hf;obtain⟨qS,J⟩:=wp J;obtain⟨U,qY⟩:=wp J;have⟨_,huni⟩:=se G;let bJ:=max (max w a) (max b c)
 have l:∀k:Nat,T.d p (L (a_ (ai T k) (ai T (na+k))) D):=by
  intro k;induction k with
  |zero=>
   rw[aM (by omega)]at qS;have m0:T.d p (L (ai T 0) (bR T)):=(wc p _).mpr ⟨bp 0,wq ⟨wl p 0,cJ p _⟩⟩;have:=hI (wh p _ _ (wh p _ _ (wj p _ qS (ai T 0)) (by simpa +zetaDelta(discharger:=omega) [o]using m0)) (v_ (ia (e:=λ _:aA=>S (S e (bJ+1) D) (bJ+2) (ai T 0)) (bJ+2) (K (λ _=>by rw[bl];rfl) (aq (Y:=λ _:aA=>T.e) λ _=>ci T))) aJ p (T.o p)));simpa +zetaDelta(discharger:=omega) [ha]using this
  |succ k ih=>
   have mem:∀ m,T.d p (L (ai T m) (bR T)):=λ m=>(wc p _).mpr ⟨bp m,wq ⟨wl p m,cJ p _⟩⟩;rw[aM (by omega)]at U;have qk:=wh p _ _ (wj p _ U (ai T k)) (by simpa +zetaDelta(discharger:=omega) [o]using mem k);rw[aM (by omega)]at qk;have qn:=wh p _ _ (wj p _ qk (ai T (k+1))) (by simpa +zetaDelta(discharger:=omega) [o]using mem (k+1));rw[aM (by omega)]at qn;have qZ:=wh p _ _ (wj p _ qn (ai T (na+k))) (by simpa +zetaDelta(discharger:=omega) [o]using mem (na+k));rw[aM (by omega)]at qZ;have h4:=wh p _ _ (wj p _ qZ (ai T (na+k+1))) (by simpa +zetaDelta(discharger:=omega) [o]using mem (na+k+1));let jx:=S (S (S (S (S e (bJ+1) D) (bJ+2) (ai T k)) (bJ+3) (ai T (k+1))) (bJ+4) (ai T (na+k))) (bJ+5) (ai T (na+k+1));have s1:=v_ (iM (e:=λ _:aA=>jx) (bJ+3) (bJ+2) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (aq (Y:=λ _:aA=>T.e) _))) aJ p (T.o p);have s2:=v_ (cm (Y:=λ _:aA=>L (a_ (ai T k) (ai T _)) D) (e:=λ _:aA=>jx) (bJ+1) (bJ+2) (bJ+4) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) wo)) aJ p ih;have s3:=v_ (iM (e:=λ _:aA=>jx) (bJ+5) (bJ+4) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (aq (Y:=λ _:aA=>T.e) _))) aJ p (T.o p);simpa +zetaDelta(discharger:=omega) [Nat.add_assoc]using hI (wh p _ _ h4 (wq ⟨s1,wq ⟨s2,s3⟩⟩))
 have mb:T.d p (L (ai T nb) (S e (bJ+1) D w)):=by rw[aV _ _ _ _ (by omega),o];exact(wc p _).mpr ⟨bp nb,wq ⟨wl p nb,cJ p _⟩⟩
 have E:T.d p (L (a_ (ai T nb) (ai T nc)) D):=by simpa +zetaDelta(discharger:=omega) [hb,hc]using hI qY
 exact bL (huni (ai T nb) (ai T (na+nb)) (ai T nc) mb (by rw[bl];exact l nb) (by rw[bl];exact E))
lemma pM{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w a b c:Nat){na nb:X->Nat}(o:∀ i,e i w=bR T)(qn:∀ i,e i a=ai T (na i))(U:∀ i,e i b=ai T (nb i))(jx:∀ i,e i c=ai T (na i+nb i))(D:N Y λ i=>vY (nb i)):N Y (λ i=>an (e i) (isNatAddF w a b c)):=by
 let bJ:=max (max w a) (max b c);let g:X->Nat->H T:=λ i k=>ai T (na i+k)
 refine bU (λ i=>dM T (g i)) (vX (nz (bJ+1) w (K (λ _=>by rw[bl]) (aq λ i=>dM T (g i))) (K (λ i=>by simp+zetaDelta(discharger:=omega)only[aI,o i]) (aq λ _=>bR T))) (vX ?_ (vX ?_ ?_)))
 ·refine jI [bJ+2] (by simp;omega) (λ i=>by simp+zetaDelta(discharger:=omega)only[aI,o i]) (wi ?_)
  refine fz (Q:=λ s=>s.2.1.1.headD 0=0)
   (λ s p l=>by
    rcases hs2:s.2.1 with⟨_|⟨n,_|_⟩,hl⟩<;>simp[hs2]at hl l ⊢
    exact bL (m:=n) (n:=0) (by simpa +zetaDelta(discharger:=omega) [ai]using mF (wp l).2)) ?_
  exact cm (bJ+1) (bJ+2) a (K (λ s=>by
   have G:=s.2;rcases hs2:s.1.2.1 with⟨_|⟨n,_|_⟩,hl⟩<;>simp[hs2]at hl G ⊢;subst G;dsimp[g];simp+zetaDelta(discharger:=omega) [qn s.1.1])
   (cX (g:=λ s=>g s.1.1) (n:=λ _=>0) (aS 0)))
 ·refine jI [bJ+2,bJ+3,bJ+4,bJ+5] (by dsimp[bJ];simp;omega)
   (λ i=>by simp+zetaDelta(discharger:=omega)only[aI,o i]) (wi ?_)
  refine fz (Q:=λ s=>match s.2.1.1 with
   |[n,sv,u,v]=>sv=n+1/\v=na s.1+sv
   |_=>False)
   (λ s p l=>by
    rcases hs2:s.2.1 with⟨_|⟨n,_|⟨sv,_|⟨u,_|⟨v,_|_⟩⟩⟩⟩,hl⟩<;>simp[hs2]at hl l ⊢
    obtain⟨qZ,E⟩:=wp (wp l).2;obtain⟨qk,qS⟩:=wp E;have J:sv=n+1:=bL (m:=sv) (n:=n+1) (by simpa +zetaDelta(discharger:=omega) [ai]using lh qZ);have hv:v=u+1:=bL (m:=v) (n:=u+1) (by simpa +zetaDelta(discharger:=omega) [ai]using lh qS);rcases(wc p _).mp (show T.d p (L (a_ (ai T n) (ai T u)) (dM T (g s.1)))by simpa +zetaDelta(discharger:=omega)using hI (p:=p) qk)with⟨⟨k⟩,hk⟩;have⟨hk1,hk2⟩:=i7 (wp hk).2
    have:=bL hk1;have:=bL hk2;dsimp[g]at *;omega) ?_
  exact cm (bJ+1) (bJ+3) (bJ+5) (K (λ s=>by
   have h:=s.2;rcases hs2:s.1.2.1 with⟨_|⟨n,_|⟨sv,_|⟨u,_|⟨v,_|_⟩⟩⟩⟩,hl⟩<;>simp[hs2]at hl h ⊢
   obtain⟨rfl,rfl⟩:=h;dsimp[g];simp+zetaDelta(discharger:=omega))
   (cX (g:=λ s=>g s.1.1) (n:=λ s=>s.1.2.1.1.getD 1 0) (ll 1 (λ s=>by have qY:=s.1.2.1.2;simp only[List.length_cons,List.length_nil]at qY;omega) (O wn))))
 ·exact cm (bJ+1) b c (K (λ i=>by dsimp[g];simp+zetaDelta(discharger:=omega) [U i,jx i]) (cX (g:=g) D))
lemma uf{p:T.g}{e:Nat->H T}{w a b c na nb nc:Nat}(l:e w=bR T)(ha:e a=ai T na)(hb:e b=ai T nb)(hc:e c=ai T nc)(h:T.d p (an e (isNatMulF w a b c))):na*nb=nc:=by
 rcases(wc p _).mp h with⟨D,hf⟩;obtain⟨E,G⟩:=wp hf;obtain⟨qY,G⟩:=wp G;obtain⟨qZ,jx⟩:=wp G;have⟨_,huni⟩:=se E;let bJ:=max (max w a) (max b c);have mem:∀ m,T.d p (L (ai T m) (bR T)):=λ m=>(wc p _).mpr ⟨bp m,wq ⟨wl p m,cJ p _⟩⟩
 have o:∀k:Nat,T.d p (L (a_ (ai T k) (ai T (na*k))) D):=by
  intro k;induction k with
  |zero=>
   rw[aM (by omega)]at qY;have:=hI (wh p _ _ (wh p _ _ (wj p _ qY (ai T 0)) (by simpa +zetaDelta(discharger:=omega) [l]using mem 0)) (v_ (ia (e:=λ _:aA=>S (S e (bJ+1) D) (bJ+2) (ai T 0)) (bJ+2) (K (λ _=>by rw[bl];rfl) (aq (Y:=λ _:aA=>T.e) λ _=>ci T))) aJ p (T.o p)));simpa +zetaDelta(discharger:=omega)using this
  |succ k ih=>
   rw[aM (by omega)]at qZ;have U:=wh p _ _ (wj p _ qZ (ai T k)) (by simpa +zetaDelta(discharger:=omega) [l]using mem k);rw[aM (by omega)]at U;have qk:=wh p _ _ (wj p _ U (ai T (k+1))) (by simpa +zetaDelta(discharger:=omega) [l]using mem (k+1));rw[aM (by omega)]at qk;have qS:=wh p _ _ (wj p _ qk (ai T (na*k))) (by simpa +zetaDelta(discharger:=omega) [l]using mem (na*k));rw[aM (by omega)]at qS;have qn:=wh p _ _ (wj p _ qS (ai T (na*k+na))) (by simpa +zetaDelta(discharger:=omega) [l]using mem (na*k+na));let J:=S (S (S (S (S e (bJ+1) D) (bJ+2) (ai T k)) (bJ+3) (ai T (k+1))) (bJ+4) (ai T (na*k))) (bJ+5) (ai T (na*k+na));have s1:=v_ (iM (e:=λ _:aA=>J) (bJ+3) (bJ+2) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (aq (Y:=λ _:aA=>T.e) _))) aJ p (T.o p);have s2:=v_ (cm (Y:=λ _:aA=>L (a_ (ai T k) (ai T _)) D) (e:=λ _:aA=>J) (bJ+1) (bJ+2) (bJ+4) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) wo)) aJ p ih;have s3:=v_ (pM (Y:=λ _:aA=>T.e) (e:=λ _:aA=>J) (na:=λ _=>na*k) (nb:=λ _=>na) w (bJ+4) a (bJ+5) (λ _=>by simp+zetaDelta(discharger:=omega)only[aI,l]) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (λ _=>by simp+zetaDelta(discharger:=omega)only[aI,ha]) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN]) (aS na)) aJ p (T.o p);simpa +zetaDelta(discharger:=omega) [Nat.mul_succ]using hI (wh p _ _ qn (wq ⟨s1,wq ⟨s2,s3⟩⟩))
 have mb:T.d p (L (ai T nb) (S e (bJ+1) D w)):=by rw[aV _ _ _ _ (by omega),l];exact mem nb
 exact bL (huni (ai T nb) (ai T (na*nb)) (ai T nc) mb (by rw[bl];exact o nb) (by simpa +zetaDelta(discharger:=omega) [hb,hc]using hI jx))
lemma sW{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w a b c:Nat){na nb:X->Nat}(D:∀ i,e i w=bR T)(U:∀ i,e i a=ai T (na i))(hb:∀ i,e i b=ai T (nb i))(qn:∀ i,e i c=ai T (na i*nb i))(E:N Y λ i=>vY (nb i)):N Y (λ i=>an (e i) (isNatMulF w a b c)):=by
 let bJ:=max (max w a) (max b c);let g:X->Nat->H T:=λ i k=>ai T (na i*k)
 refine bU (λ i=>dM T (g i)) (vX (nz (bJ+1) w (K (λ _=>by rw[bl]) (aq λ i=>dM T (g i))) (K (λ i=>by simp+zetaDelta(discharger:=omega)only[aI,D i]) (aq λ _=>bR T))) (vX ?_ (vX ?_ ?_)))
 ·refine jI [bJ+2] (by simp;omega) (λ i=>by simp+zetaDelta(discharger:=omega)only[aI,D i]) (wi ?_)
  refine fz (Q:=λ s=>s.2.1.1.headD 0=0)
   (λ s p o=>by
    rcases hs2:s.2.1 with⟨_|⟨n,_|_⟩,hl⟩<;>simp[hs2]at hl o ⊢
    exact bL (m:=n) (n:=0) (by simpa +zetaDelta(discharger:=omega) [ai]using mF (wp o).2)) ?_
  exact cm (bJ+1) (bJ+2) (bJ+2) (K (λ s=>by
   have qY:=s.2;rcases hs2:s.1.2.1 with⟨_|⟨n,_|_⟩,hl⟩<;>simp[hs2]at hl qY ⊢;subst qY;dsimp[g];simp+zetaDelta(discharger:=omega))
   (cX (g:=λ s=>g s.1.1) (n:=λ _=>0) (aS 0)))
 ·refine jI [bJ+2,bJ+3,bJ+4,bJ+5] (by dsimp[bJ];simp;omega)
   (λ i=>by simp+zetaDelta(discharger:=omega)only[aI,D i]) (wi ?_)
  refine fz (Q:=λ s=>match s.2.1.1 with
   |[n,sv,u,v]=>sv=n+1/\v=na s.1*sv
   |_=>False)
   (λ s p o=>by
    rcases hs2:s.2.1 with⟨_|⟨n,_|⟨sv,_|⟨u,_|⟨v,_|_⟩⟩⟩⟩,hl⟩<;>simp[hs2]at hl o ⊢
    obtain⟨h1,G⟩:=wp (wp o).2;obtain⟨h2,qZ⟩:=wp G;have h:sv=n+1:=bL (m:=sv) (n:=n+1) (by simpa +zetaDelta(discharger:=omega) [ai]using lh h1);have J:u+na s.1=v:=sh (by simp+zetaDelta(discharger:=omega) [D s.1]) (by simp+zetaDelta(discharger:=omega)) (by simp+zetaDelta(discharger:=omega) [U s.1]) (by simp+zetaDelta(discharger:=omega)) qZ;rcases(wc p _).mp (show T.d p (L (a_ (ai T n) (ai T u)) (dM T (g s.1)))by simpa +zetaDelta(discharger:=omega)using hI (p:=p) h2)with⟨⟨k⟩,qk⟩;have⟨hk1,hk2⟩:=i7 (wp qk).2;have:=bL hk1;have jx:=bL hk2;dsimp[g]at jx
    exact⟨h,by rw[h,Nat.mul_succ,←J,jx,this]⟩) ?_
  exact cm (bJ+1) (bJ+3) (bJ+5) (K (λ s=>by
   have l:=s.2;rcases hs2:s.1.2.1 with⟨_|⟨n,_|⟨sv,_|⟨u,_|⟨v,_|_⟩⟩⟩⟩,hl⟩<;>simp[hs2]at hl l ⊢
   obtain⟨rfl,rfl⟩:=l;dsimp[g];simp+zetaDelta(discharger:=omega))
   (cX (g:=λ s=>g s.1.1) (n:=λ s=>s.1.2.1.1.getD 1 0) (ll 1 (λ s=>by have qS:=s.1.2.1.2;simp only[List.length_cons,List.length_nil]at qS;omega) (O wn))))
 ·exact cm (bJ+1) b c (K (λ i=>by dsimp[g];simp+zetaDelta(discharger:=omega) [hb i,qn i]) (cX (g:=g) E))
lemma hZ{p:T.g}{e:Nat->H T}{w a b q na nb nq:Nat}(E:e w=bR T)(qZ:e a=ai T na)(U:e b=ai T nb)(i:e q=ai T nq)(h:T.d p (an e (isNatPairF w a b q))):Nat.pair na nb=nq:=by
 rcases(T.z p _ _).mp h with h1|h2
 ·obtain⟨a2,D⟩:=wp h1
  have J:na<nb:=oy.mp (by simpa[an,qZ,U]using a2);rw[aX (by omega)]at D;rcases(wc p _).mp D with⟨a0,qY⟩;obtain⟨qS,jx⟩:=wp qY;rcases lf (by simpa[E]using qS)with⟨sq,G⟩;have o:=lJ G jx;obtain⟨hm,ag⟩:=wp o;have f:=uf (na:=nb) (nb:=nb) (nc:=sq) (by simp+zetaDelta(discharger:=omega)only[aI,E]) (by simp+zetaDelta(discharger:=omega)only[aI,U]) (by simp+zetaDelta(discharger:=omega)only[aI,U]) (bl _ _ _) hm;have c:=sh (na:=sq) (nb:=na) (nc:=nq) (by simp+zetaDelta(discharger:=omega)only[aI,E]) (bl _ _ _) (by simp+zetaDelta(discharger:=omega)only[aI,qZ]) (by simp+zetaDelta(discharger:=omega)only[aI,i]) ag;simp only[Nat.pair,if_pos J,f,c]
 ·obtain⟨a1,D⟩:=wp h2
  have J:¬na<nb:=by
   rcases(T.z p _ _).mp a1 with hl|he
   ·have:=oy.mp (by simpa[an,qZ,U]using hl);omega
   ·have:=bL (by simpa[an,qZ,U]using he);omega
  rw[aX (by omega)]at D;rcases(wc p _).mp D with⟨a0,qY⟩;obtain⟨qS,qn⟩:=wp qY;rcases lf (by simpa[E]using qS)with⟨sq,G⟩;have l:=lJ G qn;rw[aX (by omega)]at l;rcases(wc p _).mp l with⟨tv,ht⟩;obtain⟨mt,jx⟩:=wp ht;rcases lf (by simpa +zetaDelta(discharger:=omega) [E]using mt)with⟨tn,ab⟩;have o:=lJ ab jx;obtain⟨hm,qk⟩:=wp o;obtain⟨ac,aj⟩:=wp qk;have f:=uf (na:=na) (nb:=na) (nc:=sq) (by simp+zetaDelta(discharger:=omega)only[aI,E]) (by simp+zetaDelta(discharger:=omega)only[aI,qZ]) (by simp+zetaDelta(discharger:=omega)only[aI,qZ]) (by simp+zetaDelta(discharger:=omega)only[aN,aI]) hm;have c:=sh (na:=sq) (nb:=na) (nc:=tn) (by simp+zetaDelta(discharger:=omega)only[aI,E]) (by simp+zetaDelta(discharger:=omega)only[aN,aI]) (by simp+zetaDelta(discharger:=omega)only[aI,qZ]) (bl _ _ _) ac;have e3:=sh (na:=tn) (nb:=nb) (nc:=nq) (by simp+zetaDelta(discharger:=omega)only[aI,E]) (bl _ _ _) (by simp+zetaDelta(discharger:=omega)only[aI,U]) (by simp+zetaDelta(discharger:=omega)only[aI,i]) aj;simp only[Nat.pair,if_neg J,f,c,e3]
lemma tF{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w a b q:Nat){na nb:X->Nat}(D:∀ i,e i w=bR T)(G:∀ i,e i a=ai T (na i))(jx:∀ i,e i b=ai T (nb i))(d:∀ i,e i q=ai T (Nat.pair (na i) (nb i)))(J:N Y λ i=>vY (na i))(E:N Y λ i=>vY (nb i)):N Y (λ i=>an (e i) (isNatPairF w a b q)):=by
 have U:N Y (λ i=>vY (if na i<nb i then 0 else 1)):=dy (λ x y=>if x<y then 0 else 1) (cL (nat_lt.comp fst snd) (cS 0) (cS 1)).to_comp.to₂ J E;refine hE U (aS 0) ?_ ?_
 ·have f:∀s:{i:X // (if na i<nb i then 0 else 1)=0},na s.1<nb s.1 :=
   λ s=>by have:=s.2;split_ifs at this;assumption
  have l:=vZ (Subtype.val:{i:X // (if na i<nb i then 0 else 1)=0}->X) J;have o:=vZ (Subtype.val:{i:X // (if na i<nb i then 0 else 1)=0}->X) E;refine fi (vX (K (λ s=>by simp[an,G s.1,jx s.1]) (mE f l o)) (K (λ _=>(aX (by omega)).symm) (a3 (λ s=>ai T (nb s.1*nb s.1)) (K (λ s=>ay (L _) (D s.1).symm) (a8 (dy (· * ·) nat_mul.to_comp.to₂ o o))) (vX (sW w b b _ (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,D s.1]) (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,jx s.1]) (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,jx s.1]) (λ _=>bl _ _ _) o) (pM w _ a q (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,D s.1]) (λ _=>bl _ _ _) (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,G s.1]) (λ s=>by simp+zetaDelta(discharger:=omega) [d s.1,Nat.pair,if_pos (f s)]) l)))))
 ·have qY:∀s:{i:X // (if na i<nb i then 0 else 1)≠0},¬na s.1<nb s.1:=λ s h=>s.2 (f0 h)
  have l:=vZ (Subtype.val:{i:X // (if na i<nb i then 0 else 1)≠0}->X) J;have o:=vZ (Subtype.val:{i:X // (if na i<nb i then 0 else 1)≠0}->X) E;have qS:=dy (· * ·) nat_mul.to_comp.to₂ l l;have qZ:=dy (· + ·) nat_add.to_comp.to₂ qS l;have qn:N (λ s:{i:X // _}=>Y s.1) (λ s=>an (e s.1) (bF (mem b a) (be a b))):=hE l o (eI (K (λ u=>by simp[an,G u.1.1,jx u.1.1,u.2]) (aq λ u=>ai T (nb u.1.1)))) (fi (K (λ u=>by simp[an,G u.1.1,jx u.1.1]) (mE (λ u=>by have:=qY u.1;have:=u.2;omega) (vZ Subtype.val o) (vZ Subtype.val l))))
  exact eI (vX qn (K (λ _=>(aX (by omega)).symm) (a3 (λ s=>ai T (na s.1*na s.1)) (K (λ s=>ay (L _) (D s.1).symm) (a8 qS)) (K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega)]) (a3 (λ s=>ai T (na s.1*na s.1+na s.1)) (K (λ s=>ay (L _) (D s.1).symm) (a8 qZ))
      (let qk:{i:X // (if na i<nb i then 0 else 1)≠0}->Nat->H T:=λ s=>S (S (e s.1) (max (max w a) (max b q)+1) (ai T (na s.1*na s.1))) (max (max w a) (max b q)+2) (ai T (na s.1*na s.1+na s.1))
      vX
       (sW (e:=qk) (na:=λ s=>na s.1) (nb:=λ s=>na s.1) w a a (max (max w a) (max b q)+1) (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,D s.1]) (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,G s.1])
        (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,G s.1]) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) l)
       (vX (pM (e:=qk) (na:=λ s=>na s.1*na s.1) (nb:=λ s=>na s.1) w (max (max w a) (max b q)+1) a (max (max w a) (max b q)+2) (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,D s.1]) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI])
         (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,G s.1]) (λ _=>bl _ _ _) l)
        (pM (e:=qk) (na:=λ s=>na s.1*na s.1+na s.1) (nb:=λ s=>nb s.1) w (max (max w a) (max b q)+2) b q (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,D s.1]) (λ _=>bl _ _ _)
         (λ s=>by simp+zetaDelta(discharger:=omega)only[aI,jx s.1])
         (λ s=>by change S (S (e s.1) _ _) _ _ q=_;rw[aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),d s.1,Nat.pair,if_neg (qY s)]) o))))))))
lemma pj:∀{r:Nat}{p:T.g}{e:Nat->H T}{x:Nat},T.d p (an e (isConstNatF r x))->T.d p (aC (e x) (ai T r))
 |0,_,_,_,h=>mF h
 |r+1,p,e,x,h=>by
  rcases(wc p _).mp h with⟨u,J⟩;obtain⟨o,G⟩:=wp J;have E:T.d p (aC u (ai T r)):=by simpa using pj o
  have D:T.d p (aC (e x) (ee u)):=by simpa +zetaDelta(discharger:=omega)using lh G
  have l:T.d p (aC (ee u) (ai T (r+1))):=v_ (fF (Y:=λ _:aA=>aC u (ai T r)) (x:=λ _=>ee u) (y:=λ _=>ee (ai T r)) (wg (jG wm) (jH (fi (aQ (tW wn) wm))) (jH (eI (aK wm (tW wn))))) (wg (jG wm) (jH (fi (aQ (au (tW wn)) wm))) (jH (eI (aK wm (au (tW wn))))))) (aJ:aA) p E;exact nS D l
lemma kj{X:zb}{Y:X->T.c}:∀(r x:Nat){e:X->Nat->H T},(∀ i,e i x=ai T r)-> N Y (λ i=>an (e i) (isConstNatF r x))
 |0,x,_,hx=>ia x (K (λ i=>by rw[hx i];rfl) (aq λ _=>ci T))
 |r+1,x,_,hx=>bU (λ _=>ai T r) (vX (kj r (x+1) λ _=>bl _ _ _) (iM x (x+1) (K (λ i=>by rw[aV _ _ _ _ (by omega),bl,hx i];rfl) (aq λ _=>ai T (r+1)))))
lemma oz{p:T.g}{e:Nat->H T}{w k r c qk nc:Nat}(J:e w=bR T)(hk:e k=ai T qk)(hc:e c=ai T nc)(h:T.d p (an e (isFourPlusF w k r c))):4*qk+r=nc:=by
 rw[isFourPlusF,aX]at h;rcases(wc p _).mp h with⟨G,h⟩;obtain⟨_,h⟩:=wp h;rw[aX (by omega)]at h;rcases(wc p _).mp h with⟨fk,h⟩;obtain⟨jx,h⟩:=wp h;rcases lf (by simpa +zetaDelta(discharger:=omega) [J]using jx)with⟨D,qY⟩;have h:=lJ qY h;rw[aX (by omega)]at h;rcases(wc p _).mp h with⟨E,h⟩;obtain⟨_,h⟩:=wp h;obtain⟨a0,h⟩:=wp h;obtain⟨qZ,h⟩:=wp h;have U:T.d p (aC G (ai T 4)):=by simpa +zetaDelta(discharger:=omega)using pj a0
 have qS:T.d p (aC E (ai T r)):=by simpa +zetaDelta(discharger:=omega)using pj qZ
 let l:=max (max w k) c+1;let o:=max (max w k) c+3
 have h:=lJ (e:=S (S (S e l G) (l+1) (ai T D)) o E) (x:=l) U (by
  rwa[show ∀e0:Nat->H T,S (S (S (S e0 l G) (l+1) (ai T D)) o E) l G=S (S (S e0 l G) (l+1) (ai T D)) o E from λ e0=>
   funext λ v=>by simp only[S];split_ifs<;>first|rfl|omega])
 have h:=lJ (e:=S (S (S (S e l G) (l+1) (ai T D)) o E) l (ai T 4)) (x:=o) qS (by
  rwa[show ∀e0:Nat->H T,S (S (S (S (S e0 l G) (l+1) (ai T D)) o E) l (ai T 4)) o E=S (S (S (S e0 l G) (l+1) (ai T D)) o E) l (ai T 4)from λ e0=>
   funext λ v=>by simp only[S];split_ifs<;>first|rfl|omega])
 obtain⟨hm,qn⟩:=wp h;have e1:=uf (na:=4) (nb:=qk) (nc:=D) (by dsimp only[l,o];simp(discharger:=omega)only[aI,J]) (by dsimp only[l,o];simp(discharger:=omega)only[aN,aI]) (by dsimp only[l,o];simp(discharger:=omega)only[aI,hk]) (by dsimp only[l,o];simp(discharger:=omega)only[aN,aI]) hm;have e2:=sh (na:=D) (nb:=r) (nc:=nc) (by dsimp only[l,o];simp(discharger:=omega)only[aI,J]) (by dsimp only[l,o];simp(discharger:=omega)only[aN,aI]) (by dsimp only[l,o];simp(discharger:=omega)only[aN]) (by dsimp only[l,o];simp(discharger:=omega)only[aI,hc]) qn;omega
lemma uL{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w k r c:Nat){h:X->Nat}(l:∀ i,e i w=bR T)(G:∀ i,e i k=ai T (h i))(E:∀ i,e i c=ai T (4*h i+r))(o:N Y λ i=>vY (h i)):N Y (λ i=>an (e i) (isFourPlusF w k r c)):=K (λ _=>(aX (by omega)).symm) (a3 (λ _=>ai T 4) (K (λ i=>ay (L _) (l i).symm) (a8 (aS 4))) (K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega)]) (a3 (λ i=>ai T (4*h i)) (K (λ i=>ay (L _) (l i).symm) (a8 (bB (4 * ·) (nat_mul.comp (cS 4) Primrec.id).to_comp o))) (K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega)]) (a3 (λ _=>ai T r) (K (λ i=>ay (L _) (l i).symm) (a8 (aS r)))
    (let D:X->Nat->H T:=λ i=>S (S (S (e i) (max (max w k) c+1) (ai T 4)) (max (max w k) c+2) (ai T (4*h i))) (max (max w k) c+3) (ai T r)
    vX (kj (e:=D) 4 (max (max w k) c+1) λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI])
     (vX (kj (e:=D) r (max (max w k) c+3) λ _=>bl _ _ _) (vX (sW (e:=D) (na:=λ _=>4) (nb:=h) w (max (max w k) c+1) k (max (max w k) c+2) (λ i=>by simp+zetaDelta(discharger:=omega)only[aI,l i])
      (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI])
      (λ i=>by simp+zetaDelta(discharger:=omega)only[aI,G i])
      (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) o)
      (pM (e:=D) (na:=λ i=>4*h i) (nb:=λ _=>r) w (max (max w k) c+2) (max (max w k) c+3) c (λ i=>by simp+zetaDelta(discharger:=omega)only[aI,l i])
       (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI])
       (λ _=>bl _ _ _)
       (λ i=>by simp+zetaDelta(discharger:=omega)only[aI,E i]) (aS r))))))))))
def sX:Type:={t:(Nat×Nat)×Nat // t.2∈(ap t.1.1).eval t.1.2}
def jN(T:TV):H T:=H.mk sX (λ s=>vW (vY s.1.1.1) (vW (vY s.1.1.2) (vY s.1.2))) (λ s=>eV (ai T s.1.1.1) (ai T s.1.1.2) (ai T s.1.2))
lemma tG{p:T.g}{nc nx ny:Nat}(h:T.d p (L (eV (ai T nc) (ai T nx) (ai T ny)) (jN T))):ny∈(ap nc).eval nx:=by
 rcases(wc p _).mp h with⟨⟨⟨⟨c',x'⟩,y'⟩,l⟩,o⟩;have⟨h1,h23⟩:=i7 (wp o).2;have⟨h2,h3⟩:=i7 h23;cases bL h1;cases bL h2;cases bL h3;exact l
lemma uM{X:zb}{Y:X->T.c}{e:X->Nat->H T}(D c x y:Nat){nc nx ny:X->Nat}(o:∀ i,e i D=jN T)(jx:∀ i,e i c=ai T (nc i))(G:∀ i,e i x=ai T (nx i))(J:∀ i,e i y=ai T (ny i))(qY:∀ i,ny i∈(ap (nc i)).eval (nx i))(E:N Y λ i=>vY (nc i))(h:N Y λ i=>vY (nx i))(l:N Y λ i=>vY (ny i)):N Y (λ i=>an (e i) (hasTripleF D c x y)):=pK D c x y (K (λ i=>by rw[o i,jx i,G i,J i]) (bo (x:=λ i=>eV (ai T (nc i)) (ai T (nx i)) (ai T (ny i))) (y:=λ _=>jN T) (λ i=>⟨((nc i,nx i),ny i),qY i⟩) (vX E (vX h l)) (aq _)))
lemma sY{X:zb}{Y:X->T.c}{e:X->Nat->H T}{w o:Nat}(xs:vR Nat)(E D G:Nat){J:vS}(qk vx vy:Nat)(qS:∀v∈xs,v≠w)(jx:∀v∈xs,v≠o)(qZ:E<xs.length)(qn:D<xs.length)(U:G<xs.length)(hw:∀ a,e a w=bR T)(ab:∀ a,e a o=jN T)(a2:∀(e0:Nat->H T)(ns:vR Nat),ns.length=xs.length->df e0 xs ns qk=ai T (ns.getD E 0))(a1:∀(e0:Nat->H T)(ns:vR Nat),ns.length=xs.length->df e0 xs ns vx=ai T (ns.getD D 0))(a0:∀(e0:Nat->H T)(ns:vR Nat),ns.length=xs.length->df e0 xs ns vy=ai T (ns.getD G 0))(l:∀(a:X)(ns:vR Nat)(p:T.g),ns.length=xs.length->T.d p (an (df (e a) xs ns) J)-> ns.getD G 0∈(ap (ns.getD E 0)).eval (ns.getD D 0)):N Y (λ a=>an (e a) (lK w xs (imp J (hasTripleF o qk vx vy)))):=by
 have qY:∀(h:vR Nat)(ns:vR Nat)(e0:Nat->H T),
  (∀v∈h,v≠o)->df e0 h ns o=e0 o:=by
  intro h;induction h with
  |nil=>intro ns _ _;cases ns<;>rfl
  |cons z zs ih=>
   intro ns e0 hz;cases ns with
   |nil=>rfl
   |cons n ns=>
    exact(ih ns _ λ v hv=>hz v (b9 z hv)).trans (fM (Ne.symm (hz z cu)))
 refine jI xs qS hw (wi (fz (λ s p hs=>l s.1 s.2.1.1 p s.2.1.2 (wp hs).2) ?_))
 exact uM o qk vx vy (λ s=>(qY xs s.1.2.1.1 (e s.1.1) jx).trans (ab s.1.1)) (λ s=>a2 _ _ s.1.2.1.2) (λ s=>a1 _ _ s.1.2.1.2) (λ s=>a0 _ _ s.1.2.1.2) (·.2) (ll (ns:=λ s:{r:Σ _:X,ah {ns:vR Nat // ns.length=xs.length} // r.2.1.1.getD G 0∈(ap (r.2.1.1.getD E 0)).eval (r.2.1.1.getD D 0)}=>s.1.2.1.1) E (λ s=>by rw[s.1.2.1.2];exact qZ) (O wn)) (ll (ns:=λ s:{r:Σ _:X,ah {ns:vR Nat // ns.length=xs.length} // r.2.1.1.getD G 0∈(ap (r.2.1.1.getD E 0)).eval (r.2.1.1.getD D 0)}=>s.1.2.1.1) D (λ s=>by rw[s.1.2.1.2];exact qn) (O wn)) (ll (ns:=λ s:{r:Σ _:X,ah {ns:vR Nat // ns.length=xs.length} // r.2.1.1.getD G 0∈(ap (r.2.1.1.getD E 0)).eval (r.2.1.1.getD D 0)}=>s.1.2.1.1) G (λ s=>by rw[s.1.2.1.2];exact U) (O wn))
lemma ed(k r:Nat)(l:4<=r/\r<=7):ap (4*k+r)=if r=4 then Code.pair (ap (unpair k).1) (ap (unpair k).2) else if r=5 then Code.comp (ap (unpair k).1) (ap (unpair k).2) else if r=6 then Code.prec (ap (unpair k).1) (ap (unpair k).2) else Code.rfind' (ap k):=by
 have h:4*k+r=(4*k+(r-4))+4:=by omega
 rw[h,dO,show(4*k+(r-4))/4=k by omega];obtain⟨h1,h2⟩:=l;have:r=4\/r=5\/r=6\/r=7:=by omega
 rcases this with rfl|rfl|rfl|rfl<;>simp
lemma gj{e:Nat->H T}{v:Nat}:∀(xs ns:vR Nat),(∀z∈xs,z≠v)->df e xs ns v=e v
 |[],ns,_=>by cases ns<;>rfl
 |z::zs,[],_=>rfl
 |z::zs,n::ns,h=>(gj zs ns λ u l=>h u (b9 z l)).trans
  (fM (Ne.symm (h z cu)))
lemma pN{e:Nat->H T}:∀(xs ns:vR Nat)(i:Nat),xs.Nodup->ns.length=xs.length->i<xs.length->df e xs ns (xs.getD i 0)=ai T (ns.getD i 0)
 |[],_,_,_,_,hi=>absurd hi (bY _)
 |_::_,[],_,_,hl,_=>by simp at hl
 |x::xs,_::ns,0,hd,_,_=>
  (gj (v:=x) xs ns λ _ hz h=>(List.nodup_cons.mp hd).1 (h▸hz)).trans (f0 rfl)
 |_::xs,_::ns,i+1,hd,hl,hi=>
  pN xs ns i (List.nodup_cons.mp hd).2 (Nat.succ.inj hl) (f_ hi)
lemma l8(e:Nat->H T)(b:Nat)(l ns:vR Nat)(i:Nat)(D:l.Nodup)(E:ns.length=l.length)(o:i<l.length):df e (l.map (b + ·)) ns (b+l.getD i 0)=ai T (ns.getD i 0):=by
 have h:=pN (e:=e) (l.map (b + ·)) ns i (D.map λ _ _ h=>Nat.add_left_cancel h) (by simp[E]) (by simp[o]);simpa[List.getD_eq_getElem?_getD,o]using h
lemma pO{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w qk:Nat)(hw:∀ a,e a w=bR T)(a1:∀ a,e a qk=jN T):N Y (λ a=>an (e a) (isEvalClosedF w qk)):=by
 let b:=max w qk
 have lW:∀(a:X)(D ns:vR Nat),(∀k∈D,0<k)-> df (e a) (D.map (b + ·)) ns w=bR T:=λ a D ns hk=>
  (gj _ ns λ _ hz=>by
   obtain⟨k,m,rfl⟩:=List.mem_map.mp hz;have:=hk k m;omega).trans (hw a)
 have lE:∀(a:X)(D ns:vR Nat),(∀k∈D,0<k)-> df (e a) (D.map (b + ·)) ns qk=jN T:=λ a D ns hk=>
  (gj _ ns λ _ hz=>by
   obtain⟨k,m,rfl⟩:=List.mem_map.mp hz;have:=hk k m;omega).trans (a1 a)
 have U:∀(D:vR Nat)(ic ix iy:Nat){s:vS}(z:D.Nodup)(t:∀k∈D,0<k)(Q:ic<D.length)(M:ix<D.length)(I:iy<D.length),(∀(a:X)(ns:vR Nat)(p:T.g),(f:ns.length=D.length)-> df (e a) (D.map (b + ·)) ns w=bR T->df (e a) (D.map (b + ·)) ns qk=jN T->(∀i<D.length,df (e a) (D.map (b + ·)) ns (b+D.getD i 0)=ai T (ns.getD i 0))-> T.d p (an (df (e a) (D.map (b + ·)) ns) s)-> ns.getD iy 0∈(ap (ns.getD ic 0)).eval (ns.getD ix 0))-> N Y (λ a=>an (e a) (lK w (D.map (b + ·)) (imp s (hasTripleF qk (b+D.getD ic 0) (b+D.getD ix 0) (b+D.getD iy 0))))):=λ D ic ix iy{_} z t Q M I hk=>sY (D.map (b + ·)) ic ix iy (b+D.getD ic 0) (b+D.getD ix 0) (b+D.getD iy 0) (λ _ hz=>by obtain⟨k,m,rfl⟩:=List.mem_map.mp hz;have:=t k m;omega) (λ _ hz=>by obtain⟨k,m,rfl⟩:=List.mem_map.mp hz;have:=t k m;omega) (by simp only[zl];exact Q) (by simp only[zl];exact M) (by simp only[zl];exact I) hw a1 (λ C ns f=>l8 C b D ns ic z (by simpa using f) Q) (λ C ns f=>l8 C b D ns ix z (by simpa using f) M) (λ C ns f=>l8 C b D ns iy z (by simpa using f) I)
   λ a ns p f h=>by
    have a0:ns.length=D.length:=by simpa using f
    exact hk a ns p a0 (lW a D ns t) (lE a D ns t) (λ i hi=>l8 (e a) b D ns i z a0 hi) h
 have eC:∀{en:Nat->H T}{p m v n},en v=ai T n->T.d p (an en (isConstNatF m v))->n=m:=λ lv h=>bL (lv▸pj h);have eZ:∀{en:Nat->H T}{p v n},en v=ai T n->T.d p (an en (aF v))->n=0:=λ lv h=>bL (lv▸mF h);have eS:∀{en:Nat->H T}{p u v m n},en u=ai T m->en v=ai T n->T.d p (an en (isSuccF u v))->m=n+1:=λ l lv h=>bL (m:=_) (n:=_+1) (by have q:=lh h;rwa[l,lv]at q)
 have qZ:∀{en:Nat->H T}{p vc vx vy c x y},en qk=jN T->en vc=ai T c->en vx=ai T x->en vy=ai T y->T.d p (an en (hasTripleF qk vc vx vy))->
  y∈(ap c).eval x:=λ le lc lx ly h=>by
  have q:=tD h;rw[le,lc,lx,ly]at q;exact tG q
 have E:∀{p A B},T.d p (vW A B)->T.d p A/\T.d p B:=λ h=>wp h
 have qn:∀ q r,r<4->ap (4*q+(r+4))=if r=0 then(ap (unpair q).1).pair (ap (unpair q).2) else if r=1 then(ap (unpair q).1).comp (ap (unpair q).2) else if r=2 then(ap (unpair q).1).prec (ap (unpair q).2)
  else(ap q).rfind':=λ q r hr=>by
  have h:=ed q (r+4) (by omega);rcases r with _|_|_|_|r<;>[skip;skip;skip;skip;omega]<;>simpa using h
 refine vX ?_ (vX ?_ (vX ?_ (vX ?_ (vX ?_ (vX ?_ (vX ?_ (vX ?_ (vX ?_ ?_))))))))
 ·exact U [1,5] 0 1 0 (zM rfl) (zP rfl) (zL rfl) (zL rfl) (zL rfl) λ a ns p _ o _ l h=>by rw[eC (l 0 (zL rfl)) h];exact ge 0
 ·exact U [1,5,11] 0 1 2 (zM rfl) (zP rfl) (zL rfl) (zL rfl) (zL rfl) λ a ns p _ o _ l h=>by
   obtain⟨J,jx⟩:=E h;rw[eC (l 0 (zL rfl)) J,eS (l 2 (zL rfl)) (l 1 (zL rfl)) jx,lQ];exact ge _
 ·exact U [1,6,7,5] 0 3 1 (zM rfl) (zP rfl) (zL rfl) (zL rfl) (zL rfl) λ a ns p _ o _ l h=>by
   obtain⟨J,jx⟩:=E h;rw[eC (l 0 (zL rfl)) J,←hZ (o) (l 1 (zL rfl)) (l 2 (zL rfl)) (l 3 (zL rfl)) jx,lR];simp[Code.eval]
 ·exact U [1,6,7,5] 0 3 2 (zM rfl) (zP rfl) (zL rfl) (zL rfl) (zL rfl) λ a ns p _ o _ l h=>by
   obtain⟨J,jx⟩:=E h;rw[eC (l 0 (zL rfl)) J,←hZ (o) (l 1 (zL rfl)) (l 2 (zL rfl)) (l 3 (zL rfl)) jx,kC];simp[Code.eval]
 ·exact U [2,3,4,1,5,6,7,8] 3 4 7 (zM rfl) (zP rfl) (zL rfl) (zL rfl) (zL rfl) λ a ns p _ o G l h=>by
   obtain⟨J,h⟩:=E h;obtain⟨jx,h⟩:=E h;obtain⟨qS,h⟩:=E h;obtain⟨qY,h5⟩:=E h
   rw[←oz o (l 2 (zL rfl)) (l 3 (zL rfl)) jx,←hZ o (l 0 (zL rfl)) (l 1 (zL rfl)) (l 2 (zL rfl)) J,
    ←hZ o (l 5 (zL rfl)) (l 6 (zL rfl)) (l 7 (zL rfl)) h5,qn _ 0 (by omega)]
   simp only[↓reduceIte,Code.eval,zn,Seq.seq];exact Part.mem_bind_iff.mpr ⟨_,(gz _).mpr ⟨_,qZ G (l 0 (zL rfl)) (l 4 (zL rfl)) (l 5 (zL rfl)) qS,rfl⟩,(gz _).mpr ⟨_,qZ G (l 1 (zL rfl)) (l 4 (zL rfl)) (l 6 (zL rfl)) qY,rfl⟩⟩
 ·exact U [2,3,4,1,5,6,7] 3 4 6 (zM rfl) (zP rfl) (zL rfl) (zL rfl) (zL rfl) λ a ns p _ o G l h=>by
   obtain⟨J,h⟩:=E h;obtain⟨jx,h⟩:=E h;obtain⟨qS,qY⟩:=E h;rw[←oz o (l 2 (zL rfl)) (l 3 (zL rfl)) jx,←hZ o (l 0 (zL rfl)) (l 1 (zL rfl)) (l 2 (zL rfl)) J,qn _ 1 (by omega)];simp only[Nat.reduceEqDiff,↓reduceIte,Code.eval,zn];exact Part.mem_bind_iff.mpr ⟨_,qZ G (l 1 (zL rfl)) (l 4 (zL rfl)) (l 5 (zL rfl)) qS,qZ G (l 0 (zL rfl)) (l 5 (zL rfl)) (l 6 (zL rfl)) qY⟩
 ·exact U [2,3,4,1,6,9,5,11] 3 6 7 (zM rfl) (zP rfl) (zL rfl) (zL rfl) (zL rfl) λ a ns p _ o G l h=>by
   obtain⟨J,h⟩:=E h;obtain⟨jx,h⟩:=E h;obtain⟨qS,h⟩:=E h;obtain⟨qY,h5⟩:=E h
   rw[←oz o (l 2 (zL rfl)) (l 3 (zL rfl)) jx,←hZ o (l 0 (zL rfl)) (l 1 (zL rfl)) (l 2 (zL rfl)) J,
    ←hZ o (l 4 (zL rfl)) (l 5 (zL rfl)) (l 6 (zL rfl)) qY,eZ (l 5 (zL rfl)) qS,qn _ 2 (by omega)]
   simpa[Code.eval,Nat.unpaired]using qZ G (l 0 (zL rfl)) (l 4 (zL rfl)) (l 7 (zL rfl)) h5
 ·exact U [2,3,4,1,6,9,10,5,13,11,12,8,7] 3 8 10 (zM rfl) (zP rfl) (zL rfl) (zL rfl) (zL rfl) λ a ns p _ o G l h=>by
   obtain⟨J,h⟩:=E h;obtain⟨jx,h⟩:=E h;obtain⟨qS,h⟩:=E h;obtain⟨qY,h⟩:=E h;obtain⟨h5,h⟩:=E h;obtain⟨h6,h⟩:=E h;obtain⟨h7,h⟩:=E h;obtain⟨h8,h9⟩:=E h;have ec:=(hZ o (l 0 (zL rfl)) (l 1 (zL rfl)) (l 2 (zL rfl)) J)▸oz o (l 2 (zL rfl)) (l 3 (zL rfl)) jx;have j:=qZ G (l 3 (zL rfl)) (l 7 (zL rfl)) (l 9 (zL rfl)) h6;have R:=qZ G (l 1 (zL rfl)) (l 12 (zL rfl)) (l 10 (zL rfl)) h9;rw[←ec,←hZ o (l 4 (zL rfl)) (l 5 (zL rfl)) (l 7 (zL rfl)) qY,qn _ 2 (by omega)]at j;rw[←hZ o (l 4 (zL rfl)) (l 11 (zL rfl)) (l 12 (zL rfl)) h8,←hZ o (l 5 (zL rfl)) (l 9 (zL rfl)) (l 11 (zL rfl)) h7]at R;rw[←ec,←hZ o (l 4 (zL rfl)) (l 6 (zL rfl)) (l 8 (zL rfl)) h5,eS (l 6 (zL rfl)) (l 5 (zL rfl)) qS,qn _ 2 (by omega)];simp only[Nat.reduceEqDiff,↓reduceIte,Code.eval,Nat.unpaired,zn]at j ⊢;exact Part.mem_bind_iff.mpr ⟨_,j,R⟩
 ·exact U [2,1,6,9,5,11] 1 4 3 (zM rfl) (zP rfl) (zL rfl) (zL rfl) (zL rfl) λ a ns p _ o G l h=>by
   obtain⟨J,h⟩:=E h;obtain⟨jx,h⟩:=E h;obtain⟨qS,qY⟩:=E h;have ep:=hZ o (l 2 (zL rfl)) (l 3 (zL rfl)) (l 4 (zL rfl)) jx;have W:=qZ G (l 0 (zL rfl)) (l 4 (zL rfl)) (l 5 (zL rfl)) qY;rw[←ep,eZ (l 5 (zL rfl)) qS]at W;rw[←oz o (l 0 (zL rfl)) (l 1 (zL rfl)) J,←ep,qn _ 3 (by omega)];simp only[Nat.reduceEqDiff,↓reduceIte,Code.eval,Nat.unpaired,zn];exact(gz _).mpr ⟨0,Nat.mem_rfind.mpr ⟨(gz _).mpr ⟨0,by simpa using W,rfl⟩,λ P=>fH P (bY _)⟩,zero_add _⟩
 ·exact U [2,1,6,9,10,5,13,7,11,12] 1 5 9 (zM rfl) (zP rfl) (zL rfl) (zL rfl) (zL rfl) λ a ns p _ o G l h=>by
   obtain⟨J,h⟩:=E h;obtain⟨jx,h⟩:=E h;obtain⟨qS,h⟩:=E h;obtain⟨qY,h⟩:=E h;obtain⟨h5,h⟩:=E h;obtain⟨h6,h7⟩:=E h;have ec:=oz o (l 0 (zL rfl)) (l 1 (zL rfl)) J;have ep:=hZ o (l 2 (zL rfl)) (l 3 (zL rfl)) (l 5 (zL rfl)) qS;have j:=qZ G (l 0 (zL rfl)) (l 5 (zL rfl)) (l 8 (zL rfl)) h6;have F:=qZ G (l 1 (zL rfl)) (l 6 (zL rfl)) (l 9 (zL rfl)) h7;rw[←ep,eS (l 8 (zL rfl)) (l 7 (zL rfl)) h5]at j;rw[←ec,←hZ o (l 2 (zL rfl)) (l 4 (zL rfl)) (l 6 (zL rfl)) qY,eS (l 4 (zL rfl)) (l 3 (zL rfl)) jx,qn _ 3 (by omega)]at F;rw[←ec,←ep,qn _ 3 (by omega)];simp only[Nat.reduceEqDiff,↓reduceIte,Code.eval,Nat.unpaired,zn]at F ⊢;rcases(gz _).mp F with⟨k,hk,ek⟩;obtain⟨a2,ab⟩:=Nat.mem_rfind.mp hk;refine(gz _).mpr ⟨k+1,Nat.mem_rfind.mpr ⟨by simpa[Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1]using a2,λ{m} P=>?_⟩,by omega⟩
   cases m with
   |zero=>exact(gz _).mpr ⟨_+1,by simpa using j,rfl⟩
   |succ m=>simpa[Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1]using ab (f_ P)
lemma rm{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w ev:Nat){nc nx ny:X->Nat}(hw:∀ a,e a w=bR T)(cx:N Y λ a=>an (e a) (isEvalClosedF w ev))(hm:∀ a,ny a∈(ap (nc a)).eval (nx a))(c4:N Y λ a=>vY (nc a))(c6:N Y λ a=>vY (nx a))(d3:N Y λ a=>vY (ny a)):N Y (λ a=>L (eV (ai T (nc a)) (ai T (nx a)) (ai T (ny a))) (e a ev)):=by
 let b:=max w ev;have bw:=fst.comp zU;have bm:=snd.comp zU;have p2:=zK.to_comp;have u1:=bw.to_comp;have u2:=bm.to_comp;have br:aa (λ q:Nat=>zQ (unpair q).1 (ap (unpair (unpair q).2).1) (unpair (unpair q).2).2):=Code.primrec_evaln.comp (pair (pair bw (f7.comp (bw.comp bm))) (bm.comp bm));have c3:=(option_getD.comp br (cS 0)).to_comp
 have bc:∀ a,∃k,k∈(oL λ k=>de (zQ k (ap (nc a)) (nx a)).isSome)/\
  zQ k (ap (nc a)) (nx a)=some (ny a):=λ a=>by
  have ex:∃k,(zQ k (ap (nc a)) (nx a)).isSome=true :=
   let⟨k,z⟩:=Code.evaln_complete.mp (hm a);⟨k,Option.isSome_iff_exists.mpr ⟨_,z⟩⟩
  have z:Nat.find ex∈oL λ k=>de (zQ k (ap (nc a)) (nx a)).isSome:=Nat.mem_rfind.mpr ⟨by simpa using lP ex,λ hm=>by simpa using Nat.find_min ex hm⟩;rcases Option.isSome_iff_exists.mp (lP ex)with⟨y',aw⟩;exact⟨Nat.find ex,z,zH (hV aw) (hm a)▸aw⟩
 have cr:Nat.Partrec (λ q=>oL λ k=>de (zQ k (ap (unpair q).1) (unpair q).2).isSome):=Partrec.nat_iff.mp (Partrec.rfind ((aW (option_isSome.comp (br.comp (zK.comp snd fst)))).partrec.of_eq λ⟨_,_⟩=>ay de (by simp only[zn])));have bt:N Y (λ a=>vY (bc a).choose):=ov cr (λ a=>by simp only[zn];exact(bc a).choose_spec.1) (dy _ zK.to_comp c4 c6);let B:X->Nat->T.c:=λ a m=>lG T λ t:((Nat×Nat)×Nat)×Nat=>v9 (vW (T.v (t.1.1.1+t.1.1.2<=m/\zQ t.1.1.1 (ap t.1.1.2) t.1.2=some t.2)) (vW (vY t.1.1.1) (vW (vY t.1.1.2) (vW (vY t.1.2) (vY t.2))))) (L (eV (ai T t.1.1.2) (ai T t.1.2) (ai T t.2)) (e a ev))
 have lW:∀(a:X)(D ns:vR Nat),(∀k∈D,0<k)->df (e a) (D.map (b + ·)) ns w=bR T:=λ a D ns z=>(gj _ ns λ _ hz=>by obtain⟨k,m,rfl⟩:=List.mem_map.mp hz;have:=z k m;omega).trans (hw a)
 have lE:∀(a:X)(D ns:vR Nat),(∀k∈D,0<k)->df (e a) (D.map (b + ·)) ns ev=e a ev :=
  λ _ D ns z=>gj _ ns λ _ hz=>by obtain⟨k,m,rfl⟩:=List.mem_map.mp hz;have:=z k m;omega
 have lB:∀{β:zb}(A:β->X)(D:vR Nat)(qS:vR (β->Nat))(i:Nat),D.Nodup->qS.length=D.length->i<D.length->∀ u,df (e (A u)) (D.map (b + ·)) (qS.map λ f=>f u) (b+D.getD i 0)=ai T (qS.getD i (λ _=>0) u):=
  λ A D qS i hd hl M u=>by simpa[List.getD_eq_getElem?_getD,hl.symm▸M]using l8 (e (A u)) b D (qS.map λ f=>f u) i hd (by simp[hl]) M
 have co:N Y (λ a=>B a ((bc a).choose+nc a)):=by
  refine nP (B:=B) (dy _ nat_add.to_comp bt c4)
   (lH (T.qj (V wm) (iv λ s _ _=>by
    have h0:=s.2.2;rw[show s.1.2.1.1.1.1=0 by have:=s.2.1;omega]at h0;simp[Code.evaln]at h0)))
   (lH (T.qj (V wm) ((λ{G B}(f:N G G->N G B)=>f (T.h G)) λ b0=>?_)))
  let Ty:={s:Σ _:X×ah Nat,ah (((Nat×Nat)×Nat)×Nat) //s.2.1.1.1.1+s.2.1.1.1.2<=s.1.2.1+1/\zQ s.2.1.1.1.1 (ap s.2.1.1.1.2) s.2.1.1.2=some s.2.1.2};let kv:Ty->Nat:=λ s=>s.1.2.1.1.1.1;let qY:Ty->Nat:=λ s=>s.1.2.1.1.1.2
  let J:Ty->Nat:=λ s=>s.1.2.1.1.2;let yv:Ty->Nat:=λ s=>s.1.2.1.2
  let A:Ty->X:=λ s=>s.1.1.1;have bd:=O (O b0);have z:N _ (λ s:Ty=>vY (kv s)):=V bd;have hc:N _ (λ s:Ty=>vY (qY s)):=V (O bd);have d:N _ (λ s:Ty=>vY (J s)):=V (O (O bd));have hy:N _ (λ s:Ty=>vY (yv s)):=O (O (O bd));have hB:N _ (λ s:Ty=>B (A s) s.1.1.2.1):=O (O (V b0));have qk:N _ (λ s:Ty=>an (e (A s)) (isEvalClosedF w ev)):=v5 (V (V b0)) (vZ A cx)
  have a0:∀s:Ty,kv s=(kv s-1)+1:=λ s=>by
   rcases Nat.eq_zero_or_pos (kv s)with h0|_
   ·have h:=s.2.2;change zQ (kv s) _ _=_ at h;rw[h0]at h;simp[Code.evaln]at h
   ·omega
  have ba:∀{P:Prop}[Decidable P]{o:af Nat}{y:Nat},(guard P >>= λ _=>o)=some y->o=some y :=
   λ{P _ _ _} h=>by by_cases hp:P<;>simp[guard,hp]at h;exact h
  have b4:∀{β:zb}{Δ:β->T.c}{fk fc fx:β->Nat},N Δ (λ i=>vY (fk i))->N Δ (λ i=>vY (fc i))->N Δ (λ i=>vY (fx i))-> N Δ (λ i=>vY ((zQ (fk i) (ap (fc i)) (fx i)).getD 0)):=λ h1 h2 h3=>K (λ _=>by simp) (bB _ c3 (dy _ zK.to_comp h1 (dy _ zK.to_comp h2 h3)));have cN:∀{β:zb}{Δ:β->T.c}{f:β->Nat}{C:β->T.c},N Δ (λ i=>vY (f i))->(n:Nat)->(∀{γ:zb}{E:γ->T.c}(π:γ->β),(∀u:β->Nat,N Δ (λ i=>vY (u i))->N E λ i=>vY (u (π i)))->(∀{Q:β->T.c},N Δ Q->N E λ i=>Q (π i))->(∀ i,f (π i)=n)->N E λ i=>C (π i))->(∀{γ:zb}{E:γ->T.c}(π:γ->β),(∀{Q:β->T.c},N Δ Q->N E λ i=>Q (π i))->(∀ i,f (π i)≠n)->N E λ i=>C (π i))->N Δ C:=λ hf n k1 k2=>hE hf (aS n) (k1 Subtype.val (λ _=>vZ _) (vZ _) Subtype.prop) (k2 Subtype.val (vZ _) Subtype.prop);let cd:=λ{α0:zb}{G B:α0->T.c}(_:N G B)=>G;let G0:=cd b0
  have ac:∀{β:zb}{Δ:β->T.c}(π:β->Ty)(pl:∀{Q},N G0 Q->N Δ λ u=>Q (π u))(D:vR Nat)(qS:vR (β->Nat))(ic ix iy:Nat){hyp:vS}(hd:D.Nodup)(hp:∀k∈D,0<k)(hl:qS.length=D.length)(hic:ic<D.length)(hix:ix<D.length)(hiy:iy<D.length),List.Forall (λ f=>N Δ λ u=>vY (f u)) qS->N Δ (λ u=>an (e (A (π u))) (lK w (D.map (b + ·)) (imp hyp (hasTripleF ev (b+D.getD ic 0) (b+D.getD ix 0) (b+D.getD iy 0)))))->(∀ u,qS.getD ic (λ _=>0) u=qY (π u))->(∀ u,qS.getD ix (λ _=>0) u=J (π u))->(∀ u,qS.getD iy (λ _=>0) u=yv (π u))->((∀ i(M:i<D.length)(u:β),df (e (A (π u))) (D.map (b + ·)) (qS.map λ f=>f u) (b+D.getD i 0)=ai T (qS.getD i (λ _=>0) u))->(∀ i j k,i<D.length->j<D.length->k<D.length->(∀ u,Nat.pair (qS.getD i (λ _=>0) u) (qS.getD j (λ _=>0) u)=qS.getD k (λ _=>0) u)-> N Δ λ u=>an (df (e (A (π u))) (D.map (b + ·)) (qS.map λ f=>f u)) (isNatPairF w (b+D.getD i 0) (b+D.getD j 0) (b+D.getD k 0)))->(∀ i r k,i<D.length->k<D.length->(∀ u,4*qS.getD i (λ _=>0) u+r=qS.getD k (λ _=>0) u)-> N Δ λ u=>an (df (e (A (π u))) (D.map (b + ·)) (qS.map λ f=>f u)) (isFourPlusF w (b+D.getD i 0) r (b+D.getD k 0)))->(∀ i j,i<D.length->j<D.length->(∀ u,qS.getD i (λ _=>0) u=qS.getD j (λ _=>0) u+1)-> N Δ λ u=>an (df (e (A (π u))) (D.map (b + ·)) (qS.map λ f=>f u)) (isSuccF (b+D.getD i 0) (b+D.getD j 0)))->(∀ i,i<D.length->(∀ u,qS.getD i (λ _=>0) u=0)-> N Δ λ u=>an (df (e (A (π u))) (D.map (b + ·)) (qS.map λ f=>f u)) (aF (b+D.getD i 0)))->(∀ j c x y,j<D.length->x<D.length->y<D.length->(fk:β->Nat)->N Δ (λ u=>vY (fk u))->(∀ u,fk u+qS.getD j (λ _=>0) u<=(π u).1.1.2.1)->(∀ u,zQ (fk u) (ap (qS.getD j (λ _=>0) u)) (qS.getD x (λ _=>0) u)=some (qS.getD y (λ _=>0) u))->c=j->N Δ λ u=>an (df (e (A (π u))) (D.map (b + ·)) (qS.map λ f=>f u)) (hasTripleF ev (b+D.getD j 0) (b+D.getD x 0) (b+D.getD y 0)))-> N Δ λ u=>an (df (e (A (π u))) (D.map (b + ·)) (qS.map λ f=>f u)) hyp)-> N Δ (λ u=>L (eV (ai T (qY (π u))) (ai T (J (π u))) (ai T (yv (π u)))) (e (A (π u)) ev)):=
   by
    intro β Δ π pl D qS ic ix iy hyp hd hp hl hic hix hiy hfs hcl' ec ex ey mk;have fn:=List.forall_iff_forall_mem.mp hfs;have b1:∀ i(M:i<D.length),N Δ (λ u=>vY (qS.getD i (λ _=>0) u)):=λ i M=>by have cp:i<qS.length:=hl.symm▸M;simpa[List.getD_eq_getElem?_getD,cp]using fn qS[i] (List.getElem_mem cp)
    have jx:=λ i M=>lB (λ u=>A (π u)) D qS i hd hl M;have wO:=λ u=>lW (A (π u)) D (qS.map λ f=>f u) hp;have eO:=λ u=>lE (A (π u)) D (qS.map λ f=>f u) hp;have c7:=mk jx (λ i j k M hj c0 ep=>tF w _ _ _ wO (jx i M) (jx j hj) (λ u=>(jx k c0 u).trans (ay (ai T) (ep u).symm)) (b1 i M) (b1 j hj)) (λ i r k M c0 ef=>uL w _ r _ wO (jx i M) (λ u=>(jx k c0 u).trans (ay (ai T) (ef u).symm)) (b1 i M)) (λ i j M hj es=>iM _ _ (K (λ u=>congrArg₂ aC (jx i M u).symm (by rw[jx j hj u,es u];rfl)) (aq _))) (λ i M ez=>ia _ (K (λ u=>ay (aC · (ci T)) (by rw[jx i M u,ez u];rfl)) (aq _))) (λ j _ x y hj ce aw fk d1 d2 cw _=>pK ev _ _ _ (K (λ u=>by rw[eO u,jx j hj u,jx x ce u,jx y aw u]) (v6 (mC (λ u=>(((fk u,qS.getD j (λ _=>0) u),qS.getD x (λ _=>0) u),qS.getD y (λ _=>0) u)) (pl hB)) (vX (T.l λ u _ _=>⟨d2 u,cw u⟩) (vX d1 (vX (b1 j hj) (vX (b1 x ce) (b1 y aw))))))));exact K (λ u=>by rw[eO u,jx ic hic u,jx ix hix u,jx iy hiy u,ec u,ex u,ey u]) (sd (e:=λ u=>df (e (A (π u))) (D.map (b + ·)) (qS.map λ f=>f u)) ev _ _ _ (v6 (sf (e:=λ u=>e (A (π u))) (D.map (b + ·)) qS (by simp[hl]) (λ _ hz=>by obtain⟨k,m,rfl⟩:=List.mem_map.mp hz;have:=hp k m;omega) (λ u=>hw (A (π u))) fn hcl') c7))
  let ao:Nat->Nat:=λ c=>if c<4 then c else 4+(c-4)%4;have a2:N _ (λ s:Ty=>vY (ao (qY s))):=bB ao (cL (nat_lt.comp .id (cS 4)) .id (nat_add.comp (cS 4) (nat_mod.comp (nat_sub.comp .id (cS 4)) (cS 4)))).to_comp hc;have ax:N _ (λ s:Ty=>vY ((qY s-4)/4)):=bB _ (nat_div.comp (nat_sub.comp .id (cS 4)) (cS 4)).to_comp hc;have tE:∀{c r},r<4->ao c=r->c=r:=λ{c _} _ h=>by dsimp[ao]at h;split_ifs at h<;>omega
  have t4:∀{c r},r<4->ao c=4+r->4*((c-4)/4)+(r+4)=c:=λ{c _} _ h=>by dsimp[ao]at h;split_ifs at h<;>omega
  have am:∀ p r,(unpair p).1<4*p+(r+4)/\(unpair p).2<4*p+(r+4):=
   λ p _=>by have:=ii p;have:=g_ p;omega
  refine cN a2 0 (λ π _ pl ht=>?_) λ p1 q1 n0=>cN (q1 a2) 1 (λ π _ pl ht=>?_) λ p2 q2 n1=>cN (q2 (q1 a2)) 2 (λ π _ pl ht=>?_) λ p3 q3 n2=>cN (q3 (q2 (q1 a2))) 3 (λ π _ pl ht=>?_) λ p4 q4 n3=>cN (q4 (q3 (q2 (q1 a2)))) 4 (λ π _ pl ht=>?_) λ p5 q5 n4=>cN (q5 (q4 (q3 (q2 (q1 a2))))) 5 (λ π _ pl ht=>?_) λ p6 q6 n5=>cN (q6 (q5 (q4 (q3 (q2 (q1 a2)))))) 6 (λ π _ pl ht=>?_) λ p7 q7 n6=>?_
  ·exact ac π pl [1,5] [λ _=>0,J∘π] 0 1 0 (zM rfl) (zP rfl) rfl (zL rfl) (zL rfl) (zL rfl)
    ⟨aS 0,pl d⟩ (V (pl qk)) (λ u=>(tE (by omega) (ht u)).symm) (λ _=>rfl)
    (λ u=>by have h:yv (π u)∈(ap (qY (π u))).eval (J (π u)):=hV (π u).2.2;rw[tE (by omega) (ht u),oq]at h;exact(Part.mem_some_iff.mp h).symm)
    λ jx _ _ _ _ _=>kj 0 _ (jx 0 (zL rfl))
  ·let l:=p1∘π;let g:=λ{Q} x=>pl (q1 (Q:=Q) x)
   exact ac l g [1,5,11] [λ _=>1,J∘l,yv∘l] 0 1 2 (zM rfl) (zP rfl) rfl (zL rfl) (zL rfl) (zL rfl) ⟨aS 1,g d,g hy⟩ (V (O (g qk))) (λ u=>(tE (by omega) (ht u)).symm) (λ _=>rfl) (λ _=>rfl)
    λ jx _ _ iS _ _=>vX (kj 1 _ (jx 0 (zL rfl))) (iS 2 1 (zL rfl) (zL rfl) λ u=>by
     have h:yv (l u)∈(ap (qY (l u))).eval (J (l u)):=hV (l u).2.2;dsimp only[l,Function.comp]at h;rw[tE (by omega) (ht u),lQ]at h;exact Part.mem_some_iff.mp h)
  ·let l:=p1∘p2∘π;let g:=λ{Q} x=>pl (q2 (q1 (Q:=Q) x))
   exact ac l g [1,6,7,5] [λ _=>2,λ u=>(unpair (J (l u))).1,λ u=>(unpair (J (l u))).2,J∘l] 0 3 1 (zM rfl) (zP rfl) rfl (zL rfl) (zL rfl) (zL rfl) ⟨aS 2,bB _ u1 (g d),bB _ u2 (g d),g d⟩ (V (O (O (g qk)))) (λ u=>(tE (by omega) (ht u)).symm) (λ _=>rfl) (λ u=>by have h:yv (l u)∈(ap (qY (l u))).eval (J (l u)):=hV (l u).2.2;dsimp only[l,Function.comp]at h;rw[tE (by omega) (ht u),lR]at h;exact(Part.mem_some_iff.mp h).symm) λ jx iP _ _ _ _=>vX (kj 2 _ (jx 0 (zL rfl))) (iP 1 2 3 (zL rfl) (zL rfl) (zL rfl) λ _=>cD _)
  ·let l:=p1∘p2∘p3∘π;let g:=λ{Q} x=>pl (q3 (q2 (q1 (Q:=Q) x)))
   exact ac l g [1,6,7,5] [λ _=>3,λ u=>(unpair (J (l u))).1,λ u=>(unpair (J (l u))).2,J∘l] 0 3 2 (zM rfl) (zP rfl) rfl (zL rfl) (zL rfl) (zL rfl) ⟨aS 3,bB _ u1 (g d),bB _ u2 (g d),g d⟩ (V (O (O (O (g qk))))) (λ u=>(tE (by omega) (ht u)).symm) (λ _=>rfl) (λ u=>by have h:yv (l u)∈(ap (qY (l u))).eval (J (l u)):=hV (l u).2.2;dsimp only[l,Function.comp]at h;rw[tE (by omega) (ht u),kC]at h;exact(Part.mem_some_iff.mp h).symm) λ jx iP _ _ _ _=>vX (kj 3 _ (jx 0 (zL rfl))) (iP 1 2 3 (zL rfl) (zL rfl) (zL rfl) λ _=>cD _)
  ·let l:=p1∘p2∘p3∘p4∘π;let g:=λ{Q} x=>pl (q4 (q3 (q2 (q1 (Q:=Q) x))))
   let pv:=λ u=>(qY (l u)-4)/4;let R:=λ u=>(unpair (pv u)).1;let cg:=λ u=>(unpair (pv u)).2
   let I:=λ u=>(zQ (kv (l u)) (ap (R u)) (J (l u))).getD 0;let bv:=λ u=>(zQ (kv (l u)) (ap (cg u)) (J (l u))).getD 0;have ec:∀ u,4*pv u+4=qY (l u):=λ u=>t4 (by omega) (ht u)
   have sp:∀ u,zQ (kv (l u)) (ap (R u)) (J (l u))=some (I u)/\
    zQ (kv (l u)) (ap (cg u)) (J (l u))=some (bv u)/\Nat.pair (I u) (bv u)=yv (l u):=λ u=>by
    have h:zQ ((kv (l u)-1)+1) (ap (qY (l u))) (J (l u))=some (yv (l u)):=by rw[←a0 (l u)];exact(l u).2.2
    rw[←ec u,ed _ 4 (by omega)]at h;simp only[↓reduceIte,Code.evaln]at h;have F:=ba h;dsimp only[Seq.seq]at F;rw[←a0 (l u)]at F
    cases ha:zQ (kv (l u)) (ap (R u)) (J (l u)) <;>
     cases bn:zQ (kv (l u)) (ap (cg u)) (J (l u))<;>simp[R,cg,ha,bn]at F
    simp[I,bv,ha,bn,F]
   have qn:=g ax;have aj:=bB _ u1 qn;have ag:=bB _ u2 qn;exact ac l g [2,3,4,1,5,6,7,8] [R,cg,pv,qY∘l,J∘l,I,bv,yv∘l] 3 4 7 (zM rfl) (zP rfl) rfl (zL rfl) (zL rfl) (zL rfl) ⟨aj,ag,qn,g hc,g d,b4 (g z) aj (g d),b4 (g z) ag (g d),g hy⟩ (V (O (O (O (O (g qk)))))) (λ _=>rfl) (λ _=>rfl) (λ _=>rfl) λ _ iP iF _ _ iT=>vX (iP 0 1 2 (zL rfl) (zL rfl) (zL rfl) λ _=>cD _) (vX (iF 2 4 3 (zL rfl) (zL rfl) ec) (vX (iT 0 0 4 5 (zL rfl) (zL rfl) (zL rfl) (kv∘l) (g z) (λ u=>by have:=(l u).2.1;have:=(am (pv u) 0).1;have:=ec u;simp+zetaDelta only[List.getD_cons_zero,Function.comp]at *;omega) (λ u=>(sp u).1) rfl) (vX (iT 1 1 4 6 (zL rfl) (zL rfl) (zL rfl) (kv∘l) (g z) (λ u=>by have:=(l u).2.1;have:=(am (pv u) 0).2;have:=ec u;simp+zetaDelta only[List.getD_cons_zero,List.getD_cons_succ,Function.comp]at *;omega) (λ u=>(sp u).2.1) rfl) (iP 5 6 7 (zL rfl) (zL rfl) (zL rfl) λ u=>(sp u).2.2))))
  ·let l:=p1∘p2∘p3∘p4∘p5∘π;let g:=λ{Q} x=>pl (q5 (q4 (q3 (q2 (q1 (Q:=Q) x)))))
   let pv:=λ u=>(qY (l u)-4)/4;let R:=λ u=>(unpair (pv u)).1;let cg:=λ u=>(unpair (pv u)).2
   let I:=λ u=>(zQ (kv (l u)) (ap (cg u)) (J (l u))).getD 0;have ec:∀ u,4*pv u+5=qY (l u):=λ u=>t4 (by omega) (ht u)
   have sp:∀ u,zQ (kv (l u)) (ap (cg u)) (J (l u))=some (I u)/\
    zQ (kv (l u)) (ap (R u)) (I u)=some (yv (l u)):=λ u=>by
    have h:zQ ((kv (l u)-1)+1) (ap (qY (l u))) (J (l u))=some (yv (l u)):=by rw[←a0 (l u)];exact(l u).2.2
    rw[←ec u,ed _ 5 (by omega)]at h;simp only[Nat.reduceEqDiff,↓reduceIte,Code.evaln]at h;have F:=ba h;rw[←a0 (l u)]at F;obtain⟨a,ha,bn⟩:=Option.bind_eq_some_iff.mp F;simp[I,R,cg,ha,bn]
   have qn:=g ax;have aj:=bB _ u1 qn;have ag:=bB _ u2 qn;exact ac l g [2,3,4,1,5,6,7] [R,cg,pv,qY∘l,J∘l,I,yv∘l] 3 4 6 (zM rfl) (zP rfl) rfl (zL rfl) (zL rfl) (zL rfl) ⟨aj,ag,qn,g hc,g d,b4 (g z) ag (g d),g hy⟩ (V (O (O (O (O (O (g qk))))))) (λ _=>rfl) (λ _=>rfl) (λ _=>rfl) λ _ iP iF _ _ iT=>vX (iP 0 1 2 (zL rfl) (zL rfl) (zL rfl) λ _=>cD _) (vX (iF 2 5 3 (zL rfl) (zL rfl) ec) (vX (iT 1 1 4 5 (zL rfl) (zL rfl) (zL rfl) (kv∘l) (g z) (λ u=>by have:=(l u).2.1;have:=(am (pv u) 1).2;have:=ec u;simp+zetaDelta only[List.getD_cons_zero,List.getD_cons_succ,Function.comp]at *;omega) (λ u=>(sp u).1) rfl) (iT 0 0 5 6 (zL rfl) (zL rfl) (zL rfl) (kv∘l) (g z) (λ u=>by have:=(l u).2.1;have:=(am (pv u) 1).1;have:=ec u;simp+zetaDelta only[List.getD_cons_zero,Function.comp]at *;omega) (λ u=>(sp u).2) rfl)))
  ·let qZ:=p1∘p2∘p3∘p4∘p5∘p6∘π;let g0:=λ{Q} x=>pl (q6 (q5 (q4 (q3 (q2 (q1 (Q:=Q) x))))))
   have W:∀ u,4*((qY (qZ u)-4)/4)+6=qY (qZ u):=λ u=>t4 (by omega) (ht u);refine cN (bB _ u2 (g0 d)) 0 (λ U _ ql hn0=>?_) λ U ql hn1=>?_
   ·let l:=qZ∘U;let g:=λ{Q} x=>ql (g0 (Q:=Q) x)
    let pv:=λ u=>(qY (l u)-4)/4;let R:=λ u=>(unpair (pv u)).1;let cg:=λ u=>(unpair (pv u)).2
    let I:=λ u=>(unpair (J (l u))).1;have qn:=g ax;have aj:=bB _ u1 qn;have ag:=bB _ u2 qn
    exact ac l g [2,3,4,1,6,9,5,11] [R,cg,pv,qY∘l,I,λ _=>0,J∘l,yv∘l] 3 6 7 (zM rfl) (zP rfl) rfl (zL rfl) (zL rfl) (zL rfl) ⟨aj,ag,qn,g hc,bB _ u1 (g d),aS 0,g d,g hy⟩ (V (O (O (O (O (O (O (g qk)))))))) (λ _=>rfl) (λ _=>rfl) (λ _=>rfl) λ _ iP iF _ iZ iT=>vX (iP 0 1 2 (zL rfl) (zL rfl) (zL rfl) λ _=>cD _) (vX (iF 2 6 3 (zL rfl) (zL rfl) λ u=>W (U u)) (vX (iZ 5 (zL rfl) λ _=>rfl) (vX (iP 4 5 6 (zL rfl) (zL rfl) (zL rfl) λ u=>by rw[←hn0 u];exact cD _) (iT 0 0 4 7 (zL rfl) (zL rfl) (zL rfl) (kv∘l) (g z) (λ u=>by have:=(l u).2.1;have:=(am (pv u) 2).1;have:=W (U u);simp+zetaDelta only[List.getD_cons_zero,Function.comp]at *;omega)
          (λ u=>by
           have h:zQ ((kv (l u)-1)+1) (ap (qY (l u))) (J (l u))=some (yv (l u)):=by rw[←a0 (l u)];exact(l u).2.2
           change zQ _ (ap (qY (qZ (U u)))) _=_ at h;rw[←W (U u),ed _ 6 (by omega)]at h;simp only[Nat.reduceEqDiff,↓reduceIte,Code.evaln]at h
           have F:=ba h;dsimp only[Nat.unpaired]at F;have h0:(unpair (J (l u))).2=0:=hn0 u;rw[h0,Nat.rec_zero,←a0 (l u)]at F;exact F) rfl))))
   ·let l:=qZ∘U;let g:=λ{Q} x=>ql (g0 (Q:=Q) x)
    let pv:=λ u=>(qY (l u)-4)/4;let R:=λ u=>(unpair (pv u)).1;let cg:=λ u=>(unpair (pv u)).2
    let I:=λ u=>(unpair (J (l u))).1;let sv:=λ u=>(unpair (J (l u))).2;let nv:=λ u=>sv u-1
    let x0:=λ u=>Nat.pair (I u) (nv u);let k0:=λ u=>kv (l u)-1
    let y0:=λ u=>(zQ (k0 u) (ap (qY (l u))) (x0 u)).getD 0;let qv:=λ u=>Nat.pair (nv u) (y0 u);let bv:=λ u=>Nat.pair (I u) (qv u)
    have es:∀ u,sv u=nv u+1:=λ u=>by have:=hn1 u;have:sv u≠0:=hn1 u;dsimp only[nv];omega
    have sp:∀ u,zQ (k0 u) (ap (qY (l u))) (x0 u)=some (y0 u)/\
     zQ (kv (l u)) (ap (cg u)) (bv u)=some (yv (l u)):=λ u=>by
     have h:Code.evaln (k0 u+1) (ap (qY (l u))) (J (l u))=some (yv (l u)):=by rw[←a0 (l u)];exact(l u).2.2
     have ab:=ed ((qY (qZ (U u))-4)/4) 6 (by omega);simp only[Nat.reduceEqDiff,↓reduceIte]at ab;rw[W (U u)]at ab;change ap (qY (l u))=_ at ab;rw[ab,Code.evaln]at h;have F:=ba h;dsimp only[Nat.unpaired]at F;rw[show(unpair (J (l u))).2=nv u+1 from es u,←ab]at F;obtain⟨y,aw,hz⟩:=Option.bind_eq_some_iff.mp F;rw[←a0 (l u)]at hz;dsimp only[y0,bv,qv,x0,cg,I,pv,l,Function.comp]at *;simp[aw,hz]
    have qn:=g ax;have aj:=bB _ u1 qn;have ag:=bB _ u2 qn;have b3:=bB _ u1 (g d);have b5:=bB _ u2 (g d);have b2:=bB (· - 1) pred.to_comp b5;have cb:=dy _ zK.to_comp b3 b2;have ca:=bB (· - 1) pred.to_comp (g z);have c5:=b4 ca (g hc) cb;have cl:=dy _ zK.to_comp b2 c5;have cs:=dy _ zK.to_comp b3 cl;exact ac l g [2,3,4,1,6,9,10,5,13,11,12,8,7] [R,cg,pv,qY∘l,I,nv,sv,x0,J∘l,y0,yv∘l,qv,bv] 3 8 10 (zM rfl) (zP rfl) rfl (zL rfl) (zL rfl) (zL rfl) ⟨aj,ag,qn,g hc,b3,b2,b5,cb,g d,c5,g hy,cl,cs⟩ (V (O (O (O (O (O (O (O (g qk))))))))) (λ _=>rfl) (λ _=>rfl) (λ _=>rfl) λ _ iP iF iS _ iT=>vX (iP 0 1 2 (zL rfl) (zL rfl) (zL rfl) λ _=>cD _) (vX (iF 2 6 3 (zL rfl) (zL rfl) λ u=>W (U u)) (vX (iS 6 5 (zL rfl) (zL rfl) es) (vX (iP 4 5 7 (zL rfl) (zL rfl) (zL rfl) λ _=>rfl) (vX (iP 4 6 8 (zL rfl) (zL rfl) (zL rfl) λ _=>cD _) (vX (iT 3 3 7 9 (zL rfl) (zL rfl) (zL rfl) k0 ca (λ u=>by have h1:=(l u).2.1;have h2:=a0 (l u);change kv (l u)+qY (l u)<=(l u).1.1.2.1+1 at h1;have h2':kv (l u)=kv (l u)-1+1:=h2;change kv (l u)-1+qY (l u)<=(l u).1.1.2.1;omega) (λ u=>(sp u).1) rfl) (vX (iP 5 9 11 (zL rfl) (zL rfl) (zL rfl) λ _=>rfl) (vX (iP 4 11 12 (zL rfl) (zL rfl) (zL rfl) λ _=>rfl) (iT 1 1 12 10 (zL rfl) (zL rfl) (zL rfl) (kv∘l) (g z) (λ u=>by have:=(l u).2.1;have:=(am (pv u) 2).2;have:=W (U u);simp+zetaDelta only[List.getD_cons_zero,List.getD_cons_succ,Function.comp]at *;omega) (λ u=>(sp u).2) rfl))))))))
  ·let qZ:=p1∘p2∘p3∘p4∘p5∘p6∘p7;let g0:=λ{Q} x=>q7 (q6 (q5 (q4 (q3 (q2 (q1 (Q:=Q) x))))))
   have W:∀ u,4*((qY (qZ u)-4)/4)+7=qY (qZ u):=λ u=>t4 (by omega) (by
    have:=n0 (p2 (p3 (p4 (p5 (p6 (p7 u))))));have:=n1 (p3 (p4 (p5 (p6 (p7 u)))));have:=n2 (p4 (p5 (p6 (p7 u))));have:=n3 (p5 (p6 (p7 u)));have:=n4 (p6 (p7 u));have:=n5 (p7 u);have:=n6 u
    change ao (qY (qZ u))≠_ at *;dsimp[ao]at *;split_ifs at *<;>omega)
   let ar:=λ u=>(qY (qZ u)-4)/4;let mv:=λ u=>(zQ (kv (qZ u)) (ap (ar u)) (J (qZ u))).getD 0
   have bg:∀ u,zQ (kv (qZ u)) (ap (ar u)) (J (qZ u))=some (mv u)/\(if mv u=0 then some (unpair (J (qZ u))).2 else zQ (kv (qZ u)-1) (ap (qY (qZ u)))
     (Nat.pair (unpair (J (qZ u))).1 ((unpair (J (qZ u))).2+1)))=some (yv (qZ u)):=λ u=>by
    have h:Code.evaln ((kv (qZ u)-1)+1) (ap (qY (qZ u))) (J (qZ u))=some (yv (qZ u)):=by rw[←a0 (qZ u)];exact(qZ u).2.2
    have ab:=ed (ar u) 7 (by omega);simp only[Nat.reduceEqDiff,↓reduceIte]at ab;rw[W u]at ab;rw[ab,Code.evaln]at h;have F:=ba h;dsimp only[Nat.unpaired]at F;rw[←ab]at F;obtain⟨m,c2,hr⟩:=Option.bind_eq_some_iff.mp F;rw[←a0 (qZ u),zu]at c2;refine⟨by simp[mv,c2],?_⟩;simp only[mv,c2,zB];cases m<;>simpa using hr
   have c1:=b4 (g0 z) (g0 ax) (g0 d);refine cN c1 0 (λ U _ ql hm0=>?_) λ U ql hm1=>?_
   ·let l:=qZ∘U;let g:=λ{Q} x=>ql (g0 (Q:=Q) x)
    exact ac l g [2,1,6,9,5,11] [ar∘U,qY∘l,λ u=>(unpair (J (l u))).1,λ u=>(unpair (J (l u))).2,J∘l,λ _=>0] 1 4 3 (zM rfl) (zP rfl) rfl (zL rfl) (zL rfl) (zL rfl) ⟨g ax,g hc,bB _ u1 (g d),bB _ u2 (g d),g d,aS 0⟩ (V (O (O (O (O (O (O (O (O (g qk)))))))))) (λ _=>rfl) (λ _=>rfl) (λ u=>by have h:=(bg (U u)).2;have h0:mv (U u)=0:=hm0 u;rw[if_pos h0]at h;exact Option.some.inj h) λ _ iP iF _ iZ iT=>vX (iF 0 7 1 (zL rfl) (zL rfl) λ u=>W (U u)) (vX (iP 2 3 4 (zL rfl) (zL rfl) (zL rfl) λ _=>cD _) (vX (iZ 5 (zL rfl) λ _=>rfl) (iT 0 0 4 5 (zL rfl) (zL rfl) (zL rfl) (kv∘l) (g z) (λ u=>by have:=(l u).2.1;have:=(am ((qY (qZ (U u))-4)/4) 3).1;have:=W (U u);dsimp[kv,qY,J,yv,ar,l,qZ,Function.comp]at *;simp only[zz,zC,zB,Function.comp_apply]at *;omega) (λ u=>by have h0:=(bg (U u)).1;have e0:mv (U u)=0:=hm0 u;rwa[e0]at h0) rfl)))
   ·let l:=qZ∘U;let g:=λ{Q} x=>ql (g0 (Q:=Q) x)
    let I:=λ u=>(unpair (J (l u))).1;let nv:=λ u=>(unpair (J (l u))).2
    let sv:=λ u=>nv u+1;let x':=λ u=>Nat.pair (I u) (sv u)
    let b3:=bB _ u1 (g d);let b2:=bB _ u2 (g d);let b5:=bB (· + 1) succ.to_comp b2
    exact ac l g [2,1,6,9,10,5,13,7,11,12] [ar∘U,qY∘l,I,nv,sv,J∘l,x',λ u=>mv (U u)-1,mv∘U,yv∘l] 1 5 9 (zM rfl) (zP rfl) rfl (zL rfl) (zL rfl) (zL rfl) ⟨g ax,g hc,b3,b2,b5,g d,dy _ zK.to_comp b3 b5,bB (· - 1) pred.to_comp (ql c1),ql c1,g hy⟩ (O (O (O (O (O (O (O (O (O (g qk)))))))))) (λ _=>rfl) (λ _=>rfl) (λ _=>rfl) λ _ iP iF iS _ iT=>vX (iF 0 7 1 (zL rfl) (zL rfl) λ u=>W (U u)) (vX (iS 4 3 (zL rfl) (zL rfl) λ _=>rfl) (vX (iP 2 3 5 (zL rfl) (zL rfl) (zL rfl) λ _=>cD _) (vX (iP 2 4 6 (zL rfl) (zL rfl) (zL rfl) λ _=>rfl) (vX (iS 8 7 (zL rfl) (zL rfl) λ u=>by have:mv (U u)≠0:=hm1 u;simp+zetaDelta only[List.getD_cons_zero,List.getD_cons_succ,Function.comp]at *;omega) (vX (iT 0 0 5 8 (zL rfl) (zL rfl) (zL rfl) (kv∘l) (g z) (λ u=>by have:=(l u).2.1;have:=(am ((qY (qZ (U u))-4)/4) 3).1;have:=W (U u);dsimp[kv,qY,J,yv,ar,l,qZ,Function.comp]at *;simp only[zz,zC,zB,Function.comp_apply]at *;omega) (λ u=>(bg (U u)).1) rfl) (iT 1 1 6 9 (zL rfl) (zL rfl) (zL rfl) (λ u=>kv (l u)-1) (bB (· - 1) pred.to_comp (g z)) (λ u=>by have:=(l u).2.1;have:=a0 (l u);simp+zetaDelta only[List.getD_cons_zero,List.getD_cons_succ,Function.comp]at *;omega) (λ u=>by have h:=(bg (U u)).2;have h1:mv (U u)≠0:=hm1 u;rwa[if_neg h1]at h) rfl))))))
 exact v6 (mC (λ a=>((((bc a).choose,nc a),nx a),ny a)) co) (vX (T.l λ a _ _=>⟨le_rfl,(bc a).choose_spec.2⟩) (vX bt (vX c4 (vX c6 d3))))
lemma tH{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w h:Nat)(b:N Y λ a=>aC (e a w) (bR T))(J:N Y λ a=>aC (e a h) (jN T)):N Y (λ a=>an (e a) (isLeastEvalF w h)):=by
 have qk:w≠h->True:=λ _=>trivial;let _:=qk
 suffices ∀(l:w≠h),N Y (λ a=>an (S (S (e a) w (bR T)) h (jN T))
  (isLeastEvalF w h))by
  by_cases l:w=h
  ·subst l;exact iv λ a p hg=>by
    have G:=nS (i6 (v_ b a p hg)) (v_ J a p hg);have hm:=fE (cJ p _) (i6 G) ((wc p _).mpr ⟨bp ⟨((0,0),0),ge 0⟩,wq ⟨wq ⟨wl p 0,wq ⟨wl p 0,wl p 0⟩⟩,cJ p _⟩⟩);let _:=hm
    rcases lf (fE (cJ p _) (i6 G) ((wc p _).mpr ⟨bp ⟨((1,1),2),by simp[ap,cO,Code.eval]⟩,
      wq ⟨wq ⟨wl p 1,
       wq ⟨wl p 1,wl p 2⟩⟩,cJ p _⟩⟩))with⟨m,hm2⟩
    have qn:T.d p (L (eJ (ai T 1)) (ai T m)):=fE (cJ p _) hm2 (v_ (di (Y:=λ _:aA=>T.e) (x:=λ _=>eJ (ai T 1)) (y:=λ _=>hH (ai T 1) (a_ (ai T 1) (ai T 2))) (aq _)) aJ p (T.o p))
    have qS:∀ k,T.d p (L (eJ (ai T 1)) (ai T k))->False:=by
     intro k;induction k with
     |zero=>exact j4 p _
     |succ k ih=>
      intro hk;rcases nU.mp hk with hl|he
      ·exact ih hl
      ·cases k with
       |zero=>
        exact j4 p _ (fE (cJ p _) he (v_ (eE (Y:=λ _:aA=>T.e) (x:=λ _=>ai T 1) (aq _)) aJ p (T.o p)))
       |succ k=>
        have qZ:T.d p (L (ai T 0) (eJ (ai T 1))):=fE (cJ p _) (i6 he) (lg p (gy _));rcases(wc p _).mp qZ with⟨⟨_⟩,hq⟩;exact fH (bL (wp hq).2) (by omega)
    exact qS m qn
  ·exact K (λ a=>bq λ v _=>by
    dsimp only[S];split;exact ay (e a) ‹_=_›.symm;rfl)
    (dB _ w (au b) (K (λ a=>bq λ v _=>by
     simp only[S];split_ifs with h1 h2
     ·exfalso;exact l (h2.symm.trans h1)
     ·exact ay (e a) h1.symm
     ·rfl
     ·rfl) (dB _ h (au J) (this l))))
 intro l;let D:X->Nat->H T:=λ a=>S (S (e a) w (bR T)) h (jN T)
 refine vX ?_ (vX (pO w h (λ _=>by rw[aV _ _ _ _ l,bl]) (λ _=>bl _ _ _)) (wd (wi (K (λ _=>(aM (by omega)).symm) (b7 ?_)))))
 ·refine K (λ _=>(aM (by omega)).symm) (b7 ?_)
  refine a9 (x:=λ p=>p.2) (y:=λ _=>jN T) (K (λ p:X×H T=>ay (L p.2) (bl _ _ _)) wm) ?_;let o:=max w h
  refine bU (λ s=>ai T s.2.1.1.1.1) (vX (K (λ _=>by dsimp only[an];rw[bl,aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ l,bl]) (a8 (V (V wm)))) (bU (λ s=>ai T s.2.1.1.1.2) (vX (K (λ _=>by dsimp only[an];rw[bl,aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ l,bl]) (a8 (V (O (V wm))))) (bU (λ s=>ai T s.2.1.1.2) (vX (K (λ _=>by dsimp only[an];rw[bl,aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ l,bl]) (a8 (O (O (V wm)))))
     (by
      have a0:∀(e0:Nat->H T)(z qY U v3:H T),aC z (eV qY U v3)=
       (let jx:=S (S (S (S e0 (o+2) z) (o+3) qY) (o+4) U) (o+5) v3
        aC (jx (o+2)) (eV (jx (o+3)) (jx (o+4)) (jx (o+5)))):=λ e0 z qY U v3=>by
       simp(discharger:=omega)only[aN,aI]
      exact rh (o+2) (o+3) (o+4) (o+5) (K (λ s=>a0 (D s.1.1) s.1.2 (ai T s.2.1.1.1.1) (ai T s.2.1.1.1.2) (ai T s.2.1.1.2)) (O wm))))))))
 ·let Ts1:=Σ _:(X×H T)×H T,ah sX
  let Γs1:Ts1->T.c:=λ s=>vW (vW (vW (Y s.1.1.1) (an (S (D s.1.1.1) (max w h+1) s.1.1.2) (isEvalClosedF w (max w h+1)))) (L s.1.2 (S (D s.1.1.1) (max w h+1) s.1.1.2 h))) (vW (vW (vY s.2.1.1.1.1) (vW (vY s.2.1.1.1.2) (vY s.2.1.1.2))) (aC s.1.2 (eV (ai T s.2.1.1.1.1) (ai T s.2.1.1.1.2) (ai T s.2.1.1.2))))
  have E:N Γs1 (λ s=>L (eV (ai T s.2.1.1.1.1) (ai T s.2.1.1.1.2) (ai T s.2.1.1.2)) (S (D s.1.1.1) (max w h+1) s.1.1.2 (max w h+1))):=rm (X:=Ts1) (Y:=Γs1) (e:=λ s=>S (D s.1.1.1) (max w h+1) s.1.1.2) w (max w h+1) (nc:=λ s=>s.2.1.1.1.1) (nx:=λ s=>s.2.1.1.1.2) (ny:=λ s=>s.2.1.1.2) (λ s=>by dsimp only[D];rw[aV _ _ _ _ (by omega),aV _ _ _ _ l,bl]) (O (V wn)) (·.2.1.2) (V (V wm)) (V (O (V wm))) (O (O (V wm)));exact K (B:=λ s:(X×H T)×H T=>L s.2 (S (D s.1.1) (max w h+1) s.1.2 (max w h+1))) (λ _=>by dsimp only[an];rw[bl,bl,aV _ _ _ _ (by omega),bl]) (a9 (x:=λ p=>p.2) (y:=λ _=>jN T) (K (λ _=>by rw[aV _ _ _ _ (by omega),bl]) wm) (a6 (Y:=Γs1) (au (O wm)) E))
lemma tI{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w h:Nat)(jx:N Y λ a=>aC (e a w) (bR T))(E:N Y λ a=>an (e a) (isLeastEvalF w h)):N Y (λ a=>aC (e a h) (jN T)):=by
 have l:N Y (λ a=>an (S (e a) w (bR T)) (isLeastEvalF w h)):=dB _ w jx (K (λ a=>bq λ _ _=>by dsimp only[S];split;exact ay (e a) ‹_=_›;rfl) E)
 have J:∀ a p,T.d p (Y a)->w≠h:=λ a p qS G=>by
  subst G;have U:=(wp (wp (v_ E a p qS)).2).1
  have qZ:=v_ (rm (e:=λ _:aA=>S (e a) w (bR T)) w w (λ _=>bl _ _ _) wo (nc:=λ _=>1) (nx:=λ _=>1) (ny:=λ _=>2) (λ _=>by simp[ap,cO,Code.eval]) (aS 1) (aS 1) (aS 2)) aJ p (lJ (e:=e a) (x:=w) (v_ jx a p qS) (
    by rwa[show S (e a) w (e a w)=e a from
     funext λ v=>by dsimp only[S];split;exact ay (e a) ‹_=_›.symm;rfl]))
  rcases lf (by simpa using qZ)with⟨m,qY⟩;have D:T.d p (L (eJ (ai T 1)) (ai T m)):=fE (cJ p _) qY (v_ (di (Y:=λ _:aA=>T.e) (x:=λ _=>eJ (ai T 1)) (y:=λ _=>hH (ai T 1) (a_ (ai T 1) (ai T 2))) (aq _)) aJ p (T.o p))
  clear qY;induction m with
  |zero=>exact j4 p _ D
  |succ m ih=>
   rcases nU.mp D with hl|he
   ·exact ih hl
   ·cases m with
    |zero=>exact j4 p _ (fE (cJ p _) he (v_ (eE (Y:=λ _:aA=>T.e) (x:=λ _=>ai T 1) (aq _)) aJ p (T.o p)))
    |succ m=>
     rcases(wc p _).mp (fE (cJ p _) (i6 he)
      (lg p (gy _)))with⟨⟨_⟩,hq⟩
     exact fH (bL (wp hq).2) (by omega)
 refine fz J (fF ?_ ?_)
 ·refine K (B:=λ q:{a:X // w≠h}×H T=>an (S (S (S (e q.1.1) w (bR T)) (max w h+1) (jN T)) (max w h+2) q.2) (mem (max w h+2) (max w h+1)))
   (λ _=>by dsimp only[an];rw[bl,aV _ _ _ _ (by omega),bl])
   (v6 (bK (·.2) (v6 (bK (λ _=>jN T) (O (O (tW (vZ (λ q:{a:X // w≠h}×H T=>q.1.1) l)))))
    (pO w (max w h+1) (λ _=>by rw[aV _ _ _ _ (by omega),bl]) λ _=>bl _ _ _)))
    (K (λ q=>by change L q.2 (e q.1.1 h)=L (S _ _ _ _) (S _ _ _ _);rw[bl,aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (Ne.symm q.1.2)]) wm))
 ·refine a9 wm ?_
  let Ts:=Σ _:{a:X // w≠h}×H T,ah sX;let Γs:Ts->T.c:=λ s=>vW (vW (Y s.1.1.1) (L s.1.2 (jN T))) (vW (vW (vY s.2.1.1.1.1) (vW (vY s.2.1.1.1.2) (vY s.2.1.1.2))) (aC s.1.2 (eV (ai T s.2.1.1.1.1) (ai T s.2.1.1.1.2) (ai T s.2.1.1.2))))
  have o:N Γs (λ s=>L (eV (ai T s.2.1.1.1.1) (ai T s.2.1.1.1.2) (ai T s.2.1.1.2)) (e s.1.1.1 h)):=K (λ s=>ay (L _) (aV _ _ _ _ (Ne.symm s.1.1.2))) (rm (X:=Ts) (Y:=Γs) (e:=λ s=>S (e s.1.1.1) w (bR T)) w h (nc:=λ s=>s.2.1.1.1.1) (nx:=λ s=>s.2.1.1.1.2) (ny:=λ s=>s.2.1.1.2) (λ _=>bl _ _ _) (v5 (V wn) (vZ (λ s:Ts=>s.1.1.1) (V (O l)))) (·.2.1.2) (V (V wm)) (V (O (V wm))) (O (O (V wm))));exact a6 (Y:=Γs) (au (O wm)) o
end s5
lemma aD{T:TV}{X:zb}{Y B:X->T.c}(f:N Y Y->N Y B):N Y B:=f (T.h Y)
def iN{T:TV}{X:zb}{Y:X->T.c}(_:N Y Y):X->T.c:=Y
lemma nV{T:TV}{p:T.g}{a a' b h:H T}(o:T.d p (aC a a'))(l:T.d p (aC b h)):T.d p (aC (a_ a b) (a_ a' h)):=v_ (bE (X:=aA) (Y:=λ _=>vW (aC a a') (aC b h)) wn wm) aJ p (wq ⟨o,l⟩)
lemma qM{T:TV}(e:Nat->H T):∀(xs:vR Nat)(ns:vR Nat){v:Nat},v∉xs->df e xs ns v=e v
 |[],_,_,_=>rfl
 |_::_,[],_,_=>rfl
 |x::xs,n::ns,v,h=>by have⟨h1,h2⟩:=List.ne_and_not_mem_of_not_mem_cons h;dsimp only[df];rw[qM _ xs ns h2,aV _ _ _ _ h1]
lemma rn{X:zb}(e:Nat->X){x y:Nat}(h:x≠y)(a b:X):S (S e x a) y b=S (S e y b) x a:=by
 funext v;dsimp only[S];by_cases l:v=x
 ·subst l;rw[if_neg h,if_pos rfl,if_pos rfl]
 ·by_cases o:v=y
  ·subst o;rw[if_pos rfl,if_neg l,if_pos rfl]
  ·rw[if_neg o,if_neg l,if_neg l,if_neg o]
def aH(c n:Nat):Prop:=1∈(ap c).eval n
def j5(c:Nat):Prop:=∀ n,aH c n\/0∈(ap c).eval n
def aP(c m n:Nat):Prop:=1∈(ap c).eval (Nat.pair m n)
def lm(c:Nat):Prop:=∀ m n,aP c m n\/0∈(ap c).eval (Nat.pair m n)
structure cn:Type where
 ca:Nat
 cr:Nat
 da:j5 ca
 dr:lm cr
 tr:∀{a b c},aH ca a->aH ca b->aH ca c ->
  aP cr a b->aP cr b c->aP cr a c
 ext:∀{a b},aH ca a->aH ca b ->
  (∀ c,aH ca c->(aP cr c a↔aP cr c b))->a=b
 wf:aY (λ a b:{n:Nat // aH ca n}=>aP cr a.1 b.1)
section s6
variable {T:TV}
def h_(T:TV)(c:Nat):H T:=H.mk {n:Nat // aH c n} (λ s=>vY s.1) (λ s=>ai T s.1)
def gk(T:TV)(c:Nat):H T:=H.mk {p:Nat×Nat // aP c p.1 p.2} (λ s=>vW (vY s.1.1) (vY s.1.2)) (λ s=>a_ (ai T s.1.1) (ai T s.1.2))
def bC(T:TV)(W:cn):{n:Nat // aH W.ca n}->H T:=W.wf.fix λ a h=>H.mk {b:{n:Nat // aH W.ca n} // aP W.cr b.1 a.1} (λ b=>vY b.1.1) (λ b=>h b.1 b.2)
lemma c_(W:cn)(a:{n:Nat // aH W.ca n}):bC T W a=H.mk {b:{n:Nat // aH W.ca n} // aP W.cr b.1 a.1} (λ b=>vY b.1.1) (λ b=>bC T W b.1):=W.wf.fix_eq _ a
def pP(T:TV)(W:cn):H T:=H.mk {n:Nat // aH W.ca n} (λ a=>vY a.1) (bC T W)
def qC(T:TV):H T:=H.mk (Σ W:cn,{n:Nat // aH W.ca n}) (λ s=>vW (vW (vY s.1.ca) (vY s.1.cr)) (vY s.2.1)) (λ s=>bC T s.1 s.2)
def tJ(T:TV)(W:cn):H T:=H.mk {n:Nat // aH W.ca n} (λ a=>vY a.1) (λ a=>a_ (ai T a.1) (bC T W a))
structure jX{X β:zb}(Y:X->T.c)(Δ:β->T.c)(π:β->X):Prop where
 a:∀{P:X->T.c},N Y P->N Δ (λ b=>P (π b))
lemma kA{X β l:zb}{Y:X->T.c}{Δ:β->T.c}{E:l->T.c}{π:β->X}{o:l->β}(D:jX Y Δ π)(G:jX Δ E o):jX Y E (λ x=>π (o x)):=⟨λ h=>G.a (D.a h)⟩
lemma vQ{X:zb}{Y:X->T.c}:jX Y Y id:=⟨λ h=>h⟩
lemma i8{X:zb}{Y:X->T.c}{B:X->H T->T.c}(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->∀x:β->H T,N Δ λ b=>B (π b) (x b)):N Y (λ a=>wa (B a)):=wd (k ⟨λ h=>vZ zS h⟩ zT)
lemma gN{X:zb}{Y A B:X->T.c}(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->N Δ (λ b=>A (π b))->N Δ λ b=>B (π b)):N Y (λ a=>v9 (A a) (B a)):=wi (k (π:=id) ⟨λ h=>v5 wn h⟩ wm)
lemma gn{X:zb}{Y:X->T.c}{d:X->H T}{B:X->H T->T.c}(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->∀x:β->H T,N Δ (λ b=>L (x b) (d (π b)))->N Δ λ b=>B (π b) (x b)):N Y (λ a=>wa λ x=>v9 (L x (d a)) (B a x)):=b7 (k ⟨λ h=>v5 wn (vZ zS h)⟩ zT wm)
lemma ie{X:zb}{Y:X->T.c}{d x:X->H T}{B:X->H T->T.c}(h:N Y λ a=>wa λ z=>v9 (L z (d a)) (B a z))(l:N Y λ a=>L (x a) (d a)):N Y (λ a=>B a (x a)):=bX x h l
lemma tK{X:zb}{Y:X->T.c}{x y:X->H T}(l:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->∀z:β->H T,N Δ (λ b=>L (z b) (x (π b)))->N Δ λ b=>L (z b) (y (π b)))(o:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->∀z:β->H T,N Δ (λ b=>L (z b) (y (π b)))->N Δ λ b=>L (z b) (x (π b))):N Y (λ a=>aC (x a) (y a)):=fF (l ⟨λ h=>v5 wn (vZ zS h)⟩ zT wm) (o ⟨λ h=>v5 wn (vZ zS h)⟩ zT wm)
lemma jJ{X:zb}{Y C:X->T.c}{ι:zb}{B:X->ι->T.c}(h:N Y λ a=>v8 (B a))(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->∀x:β->ι,N Δ (λ b=>B (π b) (x b))->N Δ λ b=>C (π b)):N Y C:=wb h (k ⟨λ q=>v5 wn (vZ zR q)⟩ zV wm)
lemma si{X:zb}{Y C:X->T.c}{d:X->H T}{B:X->H T->T.c}(h:N Y λ a=>v8 λ x=>vW (L x (d a)) (B a x))(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->∀x:β->H T,N Δ (λ b=>L (x b) (d (π b)))->N Δ (λ b=>B (π b) (x b))->N Δ λ b=>C (π b)):N Y C:=jJ h λ g x l=>k g x (V l) (O l)
lemma fY{X:zb}{Y C:X->T.c}{x y:X->H T}(h:N Y λ a=>L (x a) (y a))(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->∀i:(b:β)->vI (y (π b)),N Δ (λ b=>vM (y (π b)) (i b))-> N Δ (λ b=>aC (x (π b)) (vF (y (π b)) (i b)))->N Δ λ b=>C (π b)):N Y C:=a9 h (k ⟨λ q=>v5 wn (vZ zR q)⟩ (·.2.1) (V wm) (O wm))
lemma l9{X:zb}{Y C:X->T.c}{Q:X->Prop}(l:∀ a p,T.d p (Y a)->Q a)(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->(∀ b,Q (π b))->N Δ λ b=>C (π b)):N Y C:=fz l (k ⟨λ h=>vZ Subtype.val h⟩ eF)
lemma dd{X:zb}{Y:X->T.c}{e:X->Nat->H T}{x:Nat}{v:X->H T}(h:∀ a,e a x=v a):N Y (λ a=>aC (e a x) (v a)):=K (λ a=>ay (aC · (v a)) (h a).symm) (aq v)
lemma mQ{X:zb}{Y:X->T.c}{c n:X->Nat}(l:∀ a,aH (c a) (n a))(h:N Y λ a=>vY (n a)):N Y (λ a=>L (ai T (n a)) (h_ T (c a))):=bo (λ a=>⟨n a,l a⟩) h (aq _)
lemma sj{X:zb}{Y:X->T.c}{c m n:X->Nat}(o:∀ a,aP (c a) (m a) (n a))(l:N Y λ a=>vY (m a))(h:N Y λ a=>vY (n a)):N Y (λ a=>L (a_ (ai T (m a)) (ai T (n a))) (gk T (c a))):=bo (λ a=>⟨(m a,n a),o a⟩) (vX l h) (aq _)
lemma sl{p:T.g}{c m n:Nat}(h:T.d p (L (a_ (ai T m) (ai T n)) (gk T c))):aP c m n:=by
 rcases(wc p _).mp h with⟨⟨⟨m',n'⟩,D⟩,E⟩;obtain⟨o,l⟩:=i7 (wp E).2;cases bL o;cases bL l;exact D
lemma vK{p:T.g}{c n:Nat}(h:T.d p (L (ai T n) (h_ T c))):aH c n:=by rcases(wc p _).mp h with⟨⟨k,l⟩,o⟩;cases bL (wp o).2;exact l
lemma js{X:zb}{Y:X->T.c}{e:X->Nat->H T}(f a b:Nat){F A B:X->H T}(l:N Y λ i=>aC (e i f) (F i))(o:N Y λ i=>aC (e i a) (A i))(h:N Y λ i=>aC (e i b) (B i))(D:N Y λ i=>L (a_ (A i) (B i)) (F i)):N Y (λ i=>an (e i) (hasPairF f a b)):=cm f a b (jV (au (bE o h)) (au l) D)
lemma jt{X:zb}{Y:X->T.c}{e:X->Nat->H T}(f a b:Nat){F A B:X->H T}(l:N Y λ i=>aC (e i f) (F i))(D:N Y λ i=>aC (e i a) (A i))(h:N Y λ i=>aC (e i b) (B i))(o:N Y λ i=>an (e i) (hasPairF f a b)):N Y (λ i=>L (a_ (A i) (B i)) (F i)):=jV (bE D h) l (cW f a b o)
lemma iH{X:zb}{Y:X->T.c}{e:X->Nat->H T}{x b:Nat}{q:vS}{D:X->H T}(h:b≠x)(o:N Y λ i=>aC (e i b) (D i))(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->∀u:β->H T,N Δ (λ j=>L (u j) (D (π j)))-> N Δ λ j=>an (S (e (π j)) x (u j)) q):N Y (λ i=>an (e i) (bAll x b q)):=K (λ _=>(aM h).symm) (gn λ g u l=>k g u (aQ (g.a o) l))
lemma gr{X:zb}{Y:X->T.c}{e:X->Nat->H T}{x b:Nat}{q:vS}{D:X->H T}(h:b≠x)(E:N Y λ i=>aC (e i b) (D i))(u:X->H T)(l:N Y λ i=>an (e i) (bAll x b q))(o:N Y λ i=>L (u i) (D i)):N Y (λ i=>an (S (e i) x (u i)) q):=ie (K (λ _=>aM h) l) (aQ (au E) o)
lemma nA{X:zb}{Y:X->T.c}{e:X->Nat->H T}{x b:Nat}{q:vS}{D:X->H T}(h:b≠x)(E:N Y λ i=>aC (e i b) (D i))(u:X->H T)(o:N Y λ i=>L (u i) (D i))(l:N Y λ i=>an (S (e i) x (u i)) q):N Y (λ i=>an (e i) (bEx x b q)):=K (λ _=>(aX h).symm) (a3 u (aQ (au E) o) l)
lemma oA{X:zb}{Y C:X->T.c}{e:X->Nat->H T}{x b:Nat}{q:vS}{D:X->H T}(h:b≠x)(o:N Y λ i=>aC (e i b) (D i))(l:N Y λ i=>an (e i) (bEx x b q))(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->∀u:β->H T,N Δ (λ j=>L (u j) (D (π j)))-> N Δ (λ j=>an (S (e (π j)) x (u j)) q)->N Δ λ b=>C (π b)):N Y C:=si (K (λ _=>aX h) l) λ g u E G=>k g u (aQ (g.a o) E) G
lemma pS{X:zb}{Y:X->T.c}{e:X->Nat->H T}{x w:Nat}{q:vS}(h:w≠x)(l:N Y λ i=>aC (e i w) (bR T))(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π->∀n:β->Nat,N Δ (λ j=>vY (n j))-> N Δ λ j=>an (S (e (π j)) x (ai T (n j))) q):N Y (λ i=>an (e i) (bAll x w q)):=iH h l λ g _ E=>fY E λ G n D o=>dB q x (au o) (k (kA g G) n D)
lemma oB{X:zb}{Y:X->T.c}{e:X->Nat->H T}(o:vU)(w l c x y:Nat){nc nx:X->Nat}(h:w≠y/\l≠y/\c≠y/\x≠y)(J:N Y λ i=>aC (e i w) (bR T))(G:N Y λ i=>aC (e i l) (jN T))(qY:N Y λ i=>aC (e i c) (ai T (nc i)))(jx:N Y λ i=>aC (e i x) (ai T (nx i)))(qS:∀ i,(if o then 1 else 0)∈(ap (nc i)).eval (nx i))(E:N Y λ i=>vY (nc i))(D:N Y λ i=>vY (nx i)):N Y (λ i=>an (e i) (bEx y w (aZ (if o then isOneF y else aF y) (hasTripleF l c x y)))):=by
 let k:=if o then 1 else 0
 refine nA h.1 J (λ _=>ai T k) (a8 (aS k)) (vX ?_ (pK l c x y (K (λ _=>by rw[aV _ _ _ _ h.2.2.1,aV _ _ _ _ h.2.2.2,bl,aV _ _ _ _ h.2.1];rfl) (jV (bE (au qY) (bE (au jx) (aq _))) (au G) (bo (y:=λ _=>jN T) (λ i=>⟨((nc i,nx i),k),qS i⟩) (vX E (vX D (aS k))) (aq _))))))
 dsimp only[k];cases o
 ·exact ia y (dd λ _=>bl _ _ _)
 ·exact t9 y (dd λ _=>bl _ _ _)
lemma l_(o:vU){p:T.g}{e:Nat->H T}{w E c x y nc nx:Nat}(l:w≠y/\E≠y/\c≠y/\x≠y)(D:T.d p (aC (e E) (jN T)))(U:T.d p (aC (e c) (ai T nc)))(qk:T.d p (aC (e x) (ai T nx)))(G:T.d p (an e (bEx y w (aZ (if o then isOneF y else aF y) (hasTripleF E c x y))))):(if o then 1 else 0)∈(ap nc).eval nx:=by
 rw[aX l.1]at G;rcases(wc p _).mp G with⟨J,qS⟩;obtain⟨jx,qZ⟩:=wp (wp qS).2;have h:=tD qZ;rw[aV _ _ _ _ l.2.2.1,aV _ _ _ _ l.2.2.2,bl,aV _ _ _ _ l.2.1]at h;have qY:T.d p (aC J (ai T (if o then 1 else 0))):=by rw[←bl e y J];cases o;exacts[mF jx,uK jx]
 exact tG (fE (nV U (nV qk qY)) D h)
lemma ug{X:zb}{Y B:X->T.c}{c x:X->Nat}(D:∀ a,1∈(ap (c a)).eval (x a)\/0∈(ap (c a)).eval (x a))(jx:N Y λ a=>vY (c a))(E:N Y λ a=>vY (x a))(G:N (λ s:{a:X // 1∈(ap (c a)).eval (x a)}=>Y s.1) λ s=>B s.1)(qY:N (λ s:{a:X // 0∈(ap (c a)).eval (x a)}=>Y s.1) λ s=>B s.1):N Y B:=by
 have J:Nat.Partrec (λ q:Nat=>(ap (unpair q).1).eval (unpair q).2):=Partrec.nat_iff.mp (Code.eval_part.comp (f7.to_comp.comp (fst.comp zU).to_comp) (snd.comp zU).to_comp);let l:X->Nat:=λ a=>@ite Nat (1∈(ap (c a)).eval (x a)) (Classical.propDecidable _) 1 0
 have o:N Y (λ a=>vY (l a)):=ov J (λ a=>by simp only[zn,l];split_ifs with h;exacts[h,(D a).resolve_left h]) (dy Nat.pair zK.to_comp jx E);exact hE o (aS 1) (vZ (λ u:{a:X // l a=1}=>⟨u.1,by have q:=u.2;dsimp only[l]at q;split_ifs at q with h;exact h⟩) G) (vZ (λ u:{a:X // l a≠1}=>⟨u.1,(D u.1).resolve_left λ h=>u.2 (f0 h)⟩) qY)
lemma uh{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w o c x y:Nat){nc nx:X->Nat}(J:w≠y/\o≠y/\c≠y/\x≠y)(qY:∀ a,1∈(ap (nc a)).eval (nx a)\/0∈(ap (nc a)).eval (nx a))(E:N Y λ i=>aC (e i w) (bR T))(D:N Y λ i=>aC (e i o) (jN T))(jx:N Y λ i=>aC (e i c) (ai T (nc i)))(G:N Y λ i=>aC (e i x) (ai T (nx i)))(l:N Y λ a=>vY (nc a))(h:N Y λ a=>vY (nx a)):N Y (λ a=>an (e a) (bF (bEx y w (aZ (isOneF y) (hasTripleF o c x y))) (bEx y w (aZ (aF y) (hasTripleF o c x y))))):=ug qY l h (fi (oB true w o c x y J (vZ Subtype.val E) (vZ Subtype.val D) (vZ Subtype.val jx) (vZ Subtype.val G) eF (vZ Subtype.val l) (vZ Subtype.val h))) (eI (oB false w o c x y J (vZ Subtype.val E) (vZ Subtype.val D) (vZ Subtype.val jx) (vZ Subtype.val G) eF (vZ Subtype.val l) (vZ Subtype.val h)))
lemma uN{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w x:Nat){c:X->Nat}(qk:∀ a,j5 (c a))(l:∀ a,e a w=bR T)(E:∀ a,e a x=h_ T (c a))(jx:N Y λ a=>vY (c a)):N Y (λ a=>an (e a) (isDecidableSetF w x)):=by
 let b:=max w x
 have G:w≠b+4/\b+1≠b+4/\b+2≠b+4/\b+3≠b+4:=by omega
 have qS:∀{i}{v1 v2 v3},S (S (S (e i) (b+1) v1) (b+2) v2) (b+3) v3 w=bR T :=
  λ{i _ _ _}=>by simp+zetaDelta(discharger:=omega)only[aI,l i]
 exact vX (iH (by omega) (dd E) λ _ _ hu=>fY hu λ _ _ o he=>K (λ s=>by dsimp only[an];rw[bl,aV _ _ _ _ (by omega),l _]) (a6 (au he) (a8 o))) (bU (λ _=>jN T) (vX (tH w (b+1) (dd λ i=>by rw[aV _ _ _ _ (by omega),l i]) (dd λ _=>bl _ _ _)) (nA (by omega) (dd λ i=>by rw[aV _ _ _ _ (by omega),l i]) (λ i=>ai T (c i)) (a8 jx) (vX (pS (by omega) (dd λ i=>by simp+zetaDelta(discharger:=omega)only[aI,l i]) λ g n o=>uh w (b+1) (b+2) (b+3) (b+4) G (λ _=>qk _ _) (dd λ _=>qS) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (dd λ _=>bl _ _ _) (g.a jx) o) (pS (by omega) (dd λ i=>by simp+zetaDelta(discharger:=omega)only[aI,l i]) λ g n o=>vX
       (gN λ D U=>l9 (λ j p J=>vK (c:=c _) (n:=n _) (by
        have m:=v_ U j p J;dsimp only[an,Function.comp]at m
        simpa +zetaDelta(discharger:=omega)only[aN,aI,E _]using m))
        λ h qY=>oB true w (b+1) (b+2) (b+3) (b+4) G (dd λ _=>qS)
         (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl)
         (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl)
         (dd λ _=>bl _ _ _) qY (h.a (D.a (g.a jx))) (h.a (D.a o)))
       (gN λ D qZ=>l9 (λ j p J=>l_ true G (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact cJ p _)
        (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact cJ p _)
        (by rw[bl];exact cJ p _) (v_ qZ j p J))
        λ h qY=>K (λ _=>by dsimp only[an,Function.comp];simp+zetaDelta(discharger:=omega)only[aN,aI,E _])
         (mQ qY (h.a (D.a o)))))))))
lemma uO{X:zb}{Y:X->T.c}{e:X->Nat->H T}(w r:Nat){c:X->Nat}(hd:∀ a,lm (c a))(l:∀ a,e a w=bR T)(qn:∀ a,e a r=gk T (c a))(f:N Y λ a=>vY (c a)):N Y (λ a=>an (e a) (isDecidableRelF w r)):=by
 let b:=max w r
 have U:w≠b+7/\b+1≠b+7/\b+2≠b+7/\b+6≠b+7:=by omega
 refine vX (iH (by omega) (dd qn) λ _ _ hu=>fY hu λ _ s hn he=>nA (by omega) (dd λ _=>by rw[aV _ _ _ _ (by omega),l _]) (λ j=>ai T (s j).1.1) (a8 (V hn)) (nA (by omega) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aI,l _]) (λ j=>ai T (s j).1.2) (a8 (O hn)) (jz (b+3) (b+4) (b+5) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) he)))) (bU (λ _=>jN T) (vX (tH w (b+1) (dd λ i=>by rw[aV _ _ _ _ (by omega),l i]) (dd λ _=>bl _ _ _)) (nA (by omega) (dd λ i=>by rw[aV _ _ _ _ (by omega),l i]) (λ i=>ai T (c i)) (a8 f) (pS (by omega) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aI,l _]) λ g1 m nm=>pS (by omega) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aI,l _]) λ g n nn=>pS (by omega) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aI,l _]) λ d q nq=>gN λ jx hp=>l9 (λ j p G=>hZ (by simp+zetaDelta(discharger:=omega)only[aI,l _]) (by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (bl _ _ _) (v_ hp j p G)) λ qY o=>?_))))
 have D:=qY.a (jx.a (d.a (g.a (g1.a f))));have a0:=qY.a (jx.a (d.a (g.a nm)));have qZ:=qY.a (jx.a (d.a nn));have E:=qY.a (jx.a nq)
 refine vX (uh w (b+1) (b+2) (b+6) (b+7) U (λ j=>o j▸hd _ _ _) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aI];exact l _) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (dd λ _=>bl _ _ _) D E) (vX (gN λ J qS=>
   have mr:=jt r (b+4) (b+5) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aI];exact qn _) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) qS
   l9 (Q:=λ j=>(if true=true then 1 else 0)∈(ap (c _)).eval (q _)) (λ j p G=>by have:=sl (v_ mr j p G);dsimp only[aP]at this;rw[o _]at this;exact this) λ h qk=>
    oB true w (b+1) (b+2) (b+6) (b+7) U
     (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aI];exact l _)
     (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl)
     (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl)
     (dd λ _=>bl _ _ _) qk (h.a (J.a D)) (h.a (J.a E)))
   (gN λ J h1=>l9 (Q:=λ j=>aP (c _) (m _) (n _)) (λ j p G=>by
    have hb:=l_ true U (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact cJ p _) (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact cJ p _) (by rw[bl];exact cJ p _) (v_ h1 j p G)
    dsimp only[aP];rwa[o _]) λ h qk=>js r (b+4) (b+5)
    (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aI];exact qn _)
    (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl)
    (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl)
    (sj qk (h.a (J.a a0)) (h.a (J.a qZ)))))
lemma uP{X:zb}{Y B:X->T.c}{e:X->Nat->H T}(w x:Nat)(qn:N Y λ a=>aC (e a w) (bR T))(d:N Y λ a=>an (e a) (isDecidableSetF w x))(hB:N (λ s:Σ _:X,ah {c:Nat // j5 c}=>vW (Y s.1) (vW (vY s.2.1.1) (aC (e s.1 x) (h_ T s.2.1.1)))) (λ s=>B s.1)):N Y B:=by
 let b:=max w x
 have U:w≠b+4/\b+1≠b+4/\b+2≠b+4/\b+3≠b+4:=by omega
 refine jJ (O d) λ{_ _ π1} g1 ev h1=>?_
 have ac:N _ (λ j=>aC (ev j) (jN T)):=K (λ _=>ay (aC · _) (bl _ _ _)) (tI w (b+1) (K (λ _=>ay (aC · _) (aV _ _ _ _ (by omega)).symm) (g1.a qn)) (V h1));refine oA (by omega) (K (λ _=>ay (aC · _) (aV _ _ _ _ (by omega)).symm) (g1.a qn)) (O h1) λ{_ _ π2} g2 cv hcm h2=>fY (y:=λ _=>bR T) hcm λ{_ _ π3} g3 c hc hce=>?_
 have jx:=g3.a (g2.a (g1.a qn));have E:=g3.a (g2.a ac);have G:N _ (λ j=>aC (S (S (e (π1 (π2 (π3 j)))) (b+1) (ev (π2 (π3 j)))) (b+2) (cv (π3 j)) w) (bR T)):=K (λ _=>by rw[aV _ _ _ _ (by omega),aV _ _ _ _ (by omega)]) jx
 refine l9 (Q:=λ j=>j5 (c j)) (λ j p J n=>by
  have a1:=v_ (gr (by omega) G (λ _=>ai T n) (g3.a (V h2)) (a8 (aS n))) j p J;have qZ:=v_ E j p J;have cp:=v_ hce j p J;rcases(T.z p _ _).mp a1 with l|r
  ·exact bh (l_ true U (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact qZ)
    (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact cp) (by rw[bl];exact cJ p _) l)
  ·exact a4 (l_ false U (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact qZ)
    (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact cp) (by rw[bl];exact cJ p _) r))
  λ{_ _ π4} g4 hdc=>?_
 have ab:N _ (λ j=>aC (e (π1 (π2 (π3 (π4 j)))) x) (h_ T (c (π4 j)))):=tK (λ h z qk=>
   have zm:=K (λ _=>by dsimp only[an];rw[bl,aV _ _ _ _ (by omega)]) (gr (by omega) (dd λ _=>rfl) z (h.a (g4.a (g3.a (g2.a (g1.a (V d)))))) qk)
   fY (y:=λ _=>bR T) (aQ (h.a (g4.a jx)) zm) λ o n qY qS=>
    have D:=gr (by omega) (o.a (h.a (g4.a G))) (λ j=>ai T (n j)) (o.a (h.a (g4.a (g3.a (O h2))))) (a8 qY);have a0:=v6 (V D) (K (λ _=>by dsimp only[an];simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (a6 qS (o.a qk)))
    l9 (Q:=λ j=>aH (c _) (n j)) (λ j p J=>l_ true U (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact v_ (o.a (h.a (g4.a E))) j p J)
     (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact v_ (o.a (h.a (g4.a hce))) j p J)
     (by rw[bl];exact cJ p _) (v_ a0 j p J))
     λ f hs=>a6 (au (f.a qS)) (mQ hs (f.a qY)))
  (λ h _ qk=>fY (y:=λ j=>h_ T (c _)) qk λ o s qY a2=>
   have D:=gr (by omega) (o.a (h.a (g4.a G))) (λ j=>ai T (s j).1) (o.a (h.a (g4.a (g3.a (O h2))))) (a8 qY)
   a6 (au a2) (K (λ _=>by dsimp only[an];simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl)
    (v6 (O D) (oB true w (b+1) (b+2) (b+3) (b+4) U (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aI];try rfl) (o.a (h.a (g4.a jx))))
     (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (o.a (h.a (g4.a E))))
     (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (o.a (h.a (g4.a hce))))
     (dd λ _=>bl _ _ _) (λ j=>(s j).2) (o.a (h.a (g4.a hc))) qY))))
 exact v5 (vX (g4.a (g3.a (g2.a (g1.a (T.h Y))))) (vX (g4.a hc) ab)) (vZ (λ j=>(⟨π1 (π2 (π3 (π4 j))),bp ⟨c (π4 j),hdc j⟩⟩:Σ _:X,ah {c:Nat // j5 c})) hB)
lemma uQ{X:zb}{Y B:X->T.c}{e:X->Nat->H T}(w r:Nat)(k:N Y λ a=>aC (e a w) (bR T))(F:N Y λ a=>an (e a) (isDecidableRelF w r))(hB:N (λ s:Σ _:X,ah {c:Nat // lm c}=>vW (Y s.1) (vW (vY s.2.1.1) (aC (e s.1 r) (gk T s.2.1.1)))) (λ s=>B s.1)):N Y B:=by
 let b:=max w r
 have i:w≠b+7/\b+1≠b+7/\b+2≠b+7/\b+6≠b+7:=by omega
 refine l9 (Q:=λ _=>w≠r) (λ a p hg(d:w=r)=>by
  subst d;have a2:=v_ k a p hg;have sub:=(wp (v_ F a p hg)).1;rw[aM (by omega)]at sub;have qn:=wh p _ _ (wj p _ sub (ci T)) (fE (cJ p _) (i6 a2) ((wc p _).mpr ⟨bp 0,wq ⟨wl p 0,cJ p _⟩⟩));rw[aX (by omega)]at qn;rcases(wc p _).mp qn with⟨mv,G⟩;have qk:=(wp G).2;rw[aX (by omega)]at qk;rcases(wc p _).mp qk with⟨nv,o⟩;have E:=v_ (jW (e:=λ _:aA=>_) (b+3) (b+4) (b+5) wo) aJ p (wp o).2;simp+zetaDelta(discharger:=omega)only[aN,aI]at E
  exact j4 p _ (fE (cJ p _) (i6 E) (v_ (di (Y:=λ _:aA=>T.e) (y:=λ _=>_) (aq λ _=>_)) aJ p (T.o p))))
  λ{_ _ r0} g0 d=>jJ (g0.a (O F)) λ{_ Δ1 r1} g1 ev h1=>?_
 have R:=dd (Y:=Δ1) (x:=r) λ j=>aV (e (r0 (r1 j))) w (bR T) r (d (r1 j)).symm;have ao:N _ (λ j=>aC (ev j) (jN T)):=K (λ _=>ay (aC · _) (bl _ _ _)) (tI w (b+1) (K (λ _=>ay (aC · _) (aV _ _ _ _ (by omega)).symm) (g1.a (g0.a k))) (V h1));refine oA (by omega) (K (λ _=>ay (aC · _) (aV _ _ _ _ (by omega)).symm) (g1.a (g0.a k))) (O h1) λ{_ _ r2} g2 cv hcm h2=>fY hcm λ{γ3 Δ3 r3} g3 c hc hce=>?_
 have qY:=g3.a (g2.a (g1.a (g0.a k)));have D:=g3.a (g2.a ao)
 have app:∀{β:zb}{Δ:β->T.c}{π:β->γ3},jX Δ3 Δ π->∀(m n:β->Nat),N Δ (λ j=>vY (m j))->N Δ (λ j=>vY (n j))-> N Δ (λ j=>an (S (S (S (S (S (S (e (r0 (r1 (r2 (r3 (π j)))))) w (bR T)) (b+1) (ev (r2 (r3 (π j))))) (b+2) (cv (r3 (π j)))) (b+4) (ai T (m j))) (b+5) (ai T (n j))) (b+6) (ai T (Nat.pair (m j) (n j)))) (aZ (bF (bEx (b+7) w (aZ (isOneF (b+7)) (hasTripleF (b+1) (b+2) (b+6) (b+7)))) (bEx (b+7) w (aZ (aF (b+7)) (hasTripleF (b+1) (b+2) (b+6) (b+7))))) (iff (hasPairF r (b+4) (b+5))
   (bEx (b+7) w (aZ (isOneF (b+7)) (hasTripleF (b+1) (b+2) (b+6) (b+7))))))):=by
  intro β Δ π g m n G o
  have ec:∀(f:Nat->H T) v1 v2 u,S (S (S f (b+1) v1) (b+2) v2) w u =
   S (S (S f w u) (b+1) v1) (b+2) v2:=λ f _ _ _=>by
   funext v;dsimp only[S];split_ifs<;>first|rfl|omega
  have am:=K (λ _=>ay (an · _) (ec _ _ _ _)) (dB _ w (g.a qY)
   (K (λ _=>ay (an · _) (by
    rw[ec];exact ay (λ f=>S (S f (b+1) _) (b+2) _)
     (funext λ v=>by dsimp only[S];split_ifs with h<;>[exact h▸rfl;rfl]))) (g.a (g3.a h2))))
  have I:=dy Nat.pair zK.to_comp G o;have C:=gr (by omega) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) _ am (a8 G);have A:=gr (by omega) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) _ C (a8 o);have s3:=gr (by omega) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) _ A (a8 I);exact v6 s3 (tF w (b+4) (b+5) (b+6) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (λ _=>bl _ _ _) G o)
 refine l9 (Q:=λ j=>lm (c j)) (λ j p jx m n=>by
  have ha:=v_ (app vQ (λ _=>m) (λ _=>n) (aS m) (aS n)) j p jx;have P:=v_ D j p jx;have cp:=v_ hce j p jx;rcases(T.z p _ _).mp (wp ha).1 with l|r
  ·exact bh (l_ true i (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact P)
    (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact cp) (by rw[bl];exact cJ p _) l)
  ·exact a4 (l_ false i (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact P)
    (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact cp) (by rw[bl];exact cJ p _) r))
  λ{_ _ r4} g4 hdc=>?_
 have E:N _ (λ j=>aC (e (r0 (r1 (r2 (r3 (r4 j))))) r) (gk T (c (r4 j)))):=tK (λ qZ z hz=>
   have sub:=gr (by omega) (dd λ _=>rfl) z (qZ.a (g4.a (g3.a (g2.a (g1.a (g0.a (V F))))))) hz
   oA (by omega) (K (λ _=>by rw[aV _ _ _ _ (by omega)]) (qZ.a (g4.a qY))) sub λ U u hu C=>
    oA (by omega) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aI];rfl) (U.a (qZ.a (g4.a qY)))) C λ M v hv A=>
     fY (y:=λ _=>bR T) (M.a hu) λ t m G ab=>fY (y:=λ _=>bR T) (t.a hv) λ qS n o ag=>by
      have qn:N _ (λ j=>aC (z _) (a_ (ai T (m _)) (ai T (n j)))):=aK (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (jW (b+3) (b+4) (b+5) (qS.a (t.a A)))) (bE (qS.a ab) ag);let q:=kA g4 (kA qZ (kA U (kA M (kA t qS))))
      have ac:=v6 (V (O (app q (λ _=>m _) n (qS.a G) o))) (js r (b+4) (b+5) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aI]) (q.a (g3.a (g2.a R)))) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (a6 qn (qS.a (t.a (M.a (U.a hz))))))
      exact l9 (Q:=λ j=>aP (c _) (m _) (n j)) (λ j p jx=>l_ true i (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact v_ (q.a D) j p jx) (by simp+zetaDelta(discharger:=omega)only[aN,aI];exact v_ (q.a hce) j p jx) (by rw[bl];exact cJ p _) (v_ ac j p jx)) λ J hs=>a6 (au (J.a qn)) (sj hs (J.a (qS.a G)) (J.a o)))
  (λ qZ _ hz=>fY (y:=λ j=>gk T (c _)) hz λ U s o aj=>by
   let q:=kA g4 (kA qZ U);have I:=dy Nat.pair zK.to_comp (V o) (O o);have pr:=v6 (O (O (app q (λ j=>(s j).1.1) (λ j=>(s j).1.2) (V o) (O o)))) (oB true w (b+1) (b+2) (b+6) (b+7) i (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (q.a D)) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (q.a hce)) (dd λ _=>bl _ _ _) (λ j=>(s j).2) (q.a hc) I)
   exact a6 (au aj) (jt r (b+4) (b+5) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aI]) (q.a (g3.a (g2.a R)))) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) pr))
 exact v5 (vX (g4.a (g3.a (g2.a (g1.a (g0.a (T.h Y)))))) (vX (g4.a hc) E)) (vZ (λ j=>(⟨r0 (r1 (r2 (r3 (r4 j)))),bp ⟨c (r4 j),hdc j⟩⟩:Σ _:X,ah {c:Nat // lm c})) hB)
lemma pV{X:zb}{Y:X->T.c}{W:X->cn}{a b:(i:X)->{n:Nat // aH (W i).ca n}}(h:∀ i,aP (W i).cr (a i).1 (b i).1)(l:N Y λ i=>vY (a i).1):N Y (λ i=>L (bC T (W i) (a i)) (bC T (W i) (b i))):=K (λ i=>ay (L _) (c_ (W i) (b i)).symm) (bo (y:=λ i=>H.mk {c:{n // aH (W i).ca n} // aP (W i).cr c.1 (b i).1} (λ c=>vY c.1.1) λ c=>bC T (W i) c.1) (λ i=>⟨a i,h i⟩) l (aq _))
lemma pn{X:zb}{Y C:X->T.c}{W:X->cn}{a:(i:X)->{n:Nat // aH (W i).ca n}}{z:X->H T}(h:N Y λ i=>L (z i) (bC T (W i) (a i)))(k:∀{β:zb}{Δ:β->T.c}{π:β->X},jX Y Δ π ->∀b:(j:β)->{c:{n // aH (W (π j)).ca n} // aP (W (π j)).cr c.1 (a (π j)).1},N Δ (λ j=>vY (b j).1.1)-> N Δ (λ j=>aC (z (π j)) (bC T (W (π j)) (b j).1))->N Δ λ b=>C (π b)):N Y C:=fY (y:=λ i=>H.mk {c:{n // aH (W i).ca n} // aP (W i).cr c.1 (a i).1} (λ c=>vY c.1.1) λ c=>bC T (W i) c.1) (K (λ i=>ay (L (z i)) (c_ (W i) (a i))) h) k
abbrev sZ(A:H T):T.c:=wa λ y=>v9 (L y A) (wa λ z=>v9 (L z y) (L z A))
lemma nW{X:zb}{Y:X->T.c}(W:X->cn)(a:(i:X)->{n:Nat // aH (W i).ca n}):N Y (λ i=>sZ (bC T (W i) (a i))):=gn λ _ _ hy=>pn hy λ _ b _ ey=>gn λ g _ h=>pn (aQ (g.a ey) h) λ _ c nc ec=>a6 (au ec) (pV (λ j=>(W _).tr (c j).1.2 (b _).1.2 (a _).2 (c j).2 (b _).2) nc)
lemma oT{p:T.g}{W:cn}{a b:{n:Nat // aH W.ca n}}(l:T.d p (aC (bC T W a) (bC T W b))):a=b:=by
 induction a using W.wf.induction generalizing b with|h a ih=>
 have mk:∀u v:{n // aH W.ca n},aP W.cr u.1 v.1->T.d p (L (bC T W u) (bC T W v)):=
  λ u v h=>by rw[c_ W v];exact(wc p _).mpr ⟨bp ⟨u,h⟩,wq ⟨wl p u.1,cJ p _⟩⟩
 refine Subtype.ext (W.ext a.2 b.2 λ c D=>⟨λ h=>?_,λ h=>?_⟩)
 ·have m:=fE (cJ p _) l (mk ⟨c,D⟩ a h);rw[c_ W b]at m
  rcases(wc p _).mp m with⟨⟨d,o⟩,q⟩;cases ih ⟨c,D⟩ h (wp q).2;exact o
 ·have m:=fE (cJ p _) (i6 l) (mk ⟨c,D⟩ b h);rw[c_ W a]at m
  rcases(wc p _).mp m with⟨⟨d,o⟩,q⟩;cases ih d o (i6 (wp q).2);exact o
lemma u6{X:zb}{Y:X->T.c}{e:X->Nat->H T}(a:Nat){A:X->H T}(l:N Y λ i=>aC (e i a) (A i))(E:N Y λ i=>sZ (A i)):N Y (λ i=>an (e i) (isTransF a)):=iH (by omega) l λ o y D=>iH (by omega) (dd λ _=>bl _ _ _) λ h z G=>K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI]) (aQ (au (h.a (o.a l))) (v6 (bK z (ie (h.a (o.a E)) (h.a D))) G))
lemma u7{X:zb}{Y:X->T.c}{e:X->Nat->H T}(a:Nat){A:X->H T}(o:N Y λ i=>aC (e i a) (A i))(E:N Y λ i=>an (e i) (isTransF a)):N Y (λ i=>sZ (A i)):=gn λ l y D=>gn λ h z G=>aQ (h.a (l.a o)) (K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI]) (gr (by omega) (dd λ _=>bl _ _ _) z (gr (by omega) (h.a (l.a o)) (λ _=>y _) (h.a (l.a E)) (h.a D)) G))
def nX(qk R A F:H T):T.c:=vW (wa λ p=>v9 (L p F) (v8 λ u=>vW (L u qk) (v8 λ v=>aC p (a_ u v)))) (vW (wa λ u=>v9 (L u qk) (v8 λ v=>L (a_ u v) F)) (vW (wa λ u=>v9 (L u qk) (wa λ v=>wa λ w=>v9 (vW (L (a_ u v) F) (L (a_ u w) F)) (aC v w))) (vW (wa λ u=>v9 (L u qk) (wa λ v=>v9 (L (a_ u v) F) (L v A))) (vW (wa λ u=>v9 (L u qk) (wa λ h=>v9 (L h qk) (wa λ v=>v9 (vW (L (a_ u v) F) (L (a_ h v) F)) (aC u h)))) (vW (wa λ v=>v9 (L v A) (v8 λ u=>vW (L u qk) (L (a_ u v) F))) (wa λ u=>v9 (L u qk) (wa λ h=>v9 (L h qk) (wa λ v=>wa λ w=>v9 (vW (L (a_ u v) F) (L (a_ h w) F)) (eA T (L (a_ u h) R) (L v w))))))))))
lemma vl{X:zb}{Y:X->T.c}{e:X->Nat->H T}(x r a f:Nat){qk R A F:X->H T}(qn:N Y λ i=>aC (e i x) (qk i))(s:N Y λ i=>aC (e i r) (R i))(Q:N Y λ i=>aC (e i a) (A i))(m:N Y λ i=>aC (e i f) (F i))(P:N Y λ i=>nX (qk i) (R i) (A i) (F i)):N Y (λ i=>an (e i) (isOrderIsoF x r a f)):=by
 let b:=max (max x r) (max a f);let d:=max f x
 have hxb:x<b+1:=bI (b6 (cz _ _) (cz _ _));have hrb:r<b+1:=bI (b6 (cq _ _) (cz _ _));have hab:a<b+1:=bI (b6 (cz _ _) (cq _ _));have hfb:f<b+1:=bI (b6 (cq _ _) (cq _ _));have hfd:f<d+1:=bI (cz _ _);have hxd:x<d+1:=bI (cq _ _);have o:f≠b+1/\f≠b+2/\f≠b+3/\f≠b+4:=by omega
 have u4:∀{β:zb}{Δ:β->T.c}{g:β->Nat->H T}{k:Nat}{Z:β->H T}(v1 v2 v3 v4:β->H T),k≠b+1/\k≠b+2/\k≠b+3/\k≠b+4->N Δ (λ i=>aC (g i k) (Z i))-> N Δ (λ i=>aC (S (S (S (S (g i) (b+1) (v1 i)) (b+2) (v2 i)) (b+3) (v3 i)) (b+4) (v4 i) k) (Z i)):=λ _ _ _ _⟨h1,h2,h3,h4⟩ h=>K (λ _=>by rw[aV _ _ _ _ h4,aV _ _ _ _ h3,aV _ _ _ _ h2,aV _ _ _ _ h1]) h;have jx:r≠b+1/\r≠b+2/\r≠b+3/\r≠b+4:=by omega
 have l:b+1≠b+2/\b+1≠b+3/\b+1≠b+4/\b+2≠b+3/\b+2≠b+4:=by omega
 have c1:=V P;have M:=O P;have c2:=V M;have I:=O M;have c3:=V I;have C:=O I;have c4:=V C;have B:=O C;have c5:=V B;have y:=O B;have c6:=V y;have c7:=O y;have J:∀{β:zb}{Δ:β->T.c}{g:β->Nat->H T}{k z:Nat}{u Z:β->H T},k≠z->N Δ (λ i=>aC (g i k) (Z i))->N Δ (λ i=>aC (S (g i) z (u i) k) (Z i)):=λ h q=>K (λ _=>ay (aC · _) (aV _ _ _ _ h).symm) q;have qS:∀{β:zb}{Δ:β->T.c}{g:β->Nat->H T}{z:Nat}{u:β->H T},N Δ (λ i=>aC (S (g i) z (u i) z) (u i)):=dd λ _=>bl _ _ _;refine vX (vX ?_ (vX ?_ ?_)) (vX ?_ (vX ?_ (vX ?_ ?_)))
 ·exact iH (by omega) m λ D p qZ=>si (ie (D.a c1) qZ) λ E u U hv=>
   jJ hv λ G v he=>nA (by omega) (J (k:=x) (by omega) (G.a (E.a (D.a qn)))) (λ _=>u _) (G.a U)
    (bU v (jz (d+1) (d+2) (d+3) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) he)))
 ·exact iH (by omega) qn λ D u U=>jJ (ie (D.a c2) U) λ E v hv=>
   bU v (js f (d+2) (d+3) (J (k:=f) (by omega) (J (by omega) (E.a (D.a m)))) (J (by omega) qS) qS hv)
 ·exact iH (by omega) qn λ D u U=>i8 λ E v=>i8 λ G w=>gN λ qY qZ=>
   let ff:=J (k:=f) (by omega) (J (by omega) (J (by omega) (qY.a (G.a (E.a (D.a m))))));let uu:=J (k:=d+2) (by omega) (J (by omega) (qS (z:=d+2)))
   K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI])
    (v6 (bK (λ _=>w _) (bK (λ _=>v _) (ie (qY.a (G.a (E.a (D.a c3)))) (qY.a (G.a (E.a U)))))) (vX (jt f (d+2) (d+3) ff uu (J (by omega) qS) (V qZ)) (jt f (d+2) (d+4) ff uu qS (O qZ))))
 ·exact iH (by omega) qn λ D u U=>i8 λ E v=>gN λ G qZ=>
   K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI])
    (aQ (au (G.a (E.a (D.a Q)))) (v6 (bK (λ _=>v _) (ie (G.a (E.a (D.a c4))) (G.a (E.a U)))) (jt f (b+2) (b+3) (J (k:=f) (by omega) (J (by omega) (G.a (E.a (D.a m))))) (J (by omega) qS) qS qZ)))
 ·exact iH (by omega) qn λ D u U=>iH (by omega) (J (k:=x) (by omega) (D.a qn)) λ E u' a0=>
   i8 λ G v=>gN λ qY qZ=>
    let ff:=λ{e4:_->Nat->H T}(h:∀ j,e4 j f=e _ f)=>K (λ j=>ay (aC · _) (h j).symm) (qY.a (G.a (E.a (D.a m))))
    K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI])
     (v6 (bK (λ _=>v _) (ie (ie (qY.a (G.a (E.a (D.a c5)))) (qY.a (G.a (E.a U)))) (qY.a (G.a a0)))) (vX (jt f (b+1) (b+3) (ff λ _=>by rw[aV _ _ _ _ o.2.2.1,aV _ _ _ _ o.2.1,aV _ _ _ _ o.1]) (J l.2.1 (J l.1 qS)) qS (V qZ))
       (jt f (b+2) (b+3) (ff λ _=>by rw[aV _ _ _ _ o.2.2.1,aV _ _ _ _ o.2.1,aV _ _ _ _ o.1]) (J l.2.2.2.1 qS) qS (O qZ))))
 ·exact iH (by omega) Q λ D v hv=>si (ie (D.a c6) hv) λ E u U qZ=>
   nA (by omega) (J (k:=x) (by omega) (E.a (D.a qn))) u U
    (js f (b+2) (b+3) (J (k:=f) (by omega) (J (by omega) (E.a (D.a m)))) qS (J (by omega) qS) qZ)
 ·exact iH (by omega) qn λ D u U=>iH (by omega) (J (k:=x) (by omega) (D.a qn)) λ E u' a0=>
   i8 λ G v=>i8 λ qY w=>gN λ n qZ=>by
    let ff:=λ{t:_->Nat->H T}(h:∀ j,t j f=e _ f)=>K (λ j=>ay (aC · _) (h j).symm) (n.a (qY.a (G.a (E.a (D.a m)))))
    let rr:=λ{t:_->Nat->H T}(h:∀ j,t j r=e _ r)=>K (λ j=>ay (aC · _) (h j).symm) (n.a (qY.a (G.a (E.a (D.a s)))))
    have q:=v6 (bK (λ _=>w _) (bK (λ _=>v _) (ie (ie (n.a (qY.a (G.a (E.a (D.a c7))))) (n.a (qY.a (G.a (E.a U))))) (n.a (qY.a (G.a a0)))))) (vX (jt f (b+1) (b+3) (ff λ _=>by rw[aV _ _ _ _ o.2.2.2,aV _ _ _ _ o.2.2.1,aV _ _ _ _ o.2.1,aV _ _ _ _ o.1]) (dd λ _=>by rw[aV _ _ _ _ l.2.2.1,aV _ _ _ _ l.2.1,aV _ _ _ _ l.1,bl]) (J (show b+3≠b+4 by omega) qS) (V qZ)) (jt f (b+2) (b+4) (ff λ _=>by rw[aV _ _ _ _ o.2.2.2,aV _ _ _ _ o.2.2.1,aV _ _ _ _ o.2.1,aV _ _ _ _ o.1]) (dd λ _=>by rw[aV _ _ _ _ l.2.2.2.2,aV _ _ _ _ l.2.2.2.1,bl]) qS (O qZ)));exact vX (gN λ g' h=>K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI]) (v6 (g'.a (V q)) (jt r (b+1) (b+2) (K (λ _=>by rw[aV _ _ _ _ jx.2.2.2,aV _ _ _ _ jx.2.2.1,aV _ _ _ _ jx.2.1,aV _ _ _ _ jx.1]) (g'.a (n.a (qY.a (G.a (E.a (D.a s))))))) (dd λ _=>by rw[aV _ _ _ _ l.2.2.1,aV _ _ _ _ l.2.1,aV _ _ _ _ l.1,bl]) (dd λ _=>by rw[aV _ _ _ _ l.2.2.2.2,aV _ _ _ _ l.2.2.2.1,bl]) h))) (gN λ g' h=>js r (b+1) (b+2) (K (λ _=>by rw[aV _ _ _ _ jx.2.2.2,aV _ _ _ _ jx.2.2.1,aV _ _ _ _ jx.2.1,aV _ _ _ _ jx.1]) (g'.a (n.a (qY.a (G.a (E.a (D.a s))))))) (dd λ _=>by rw[aV _ _ _ _ l.2.2.1,aV _ _ _ _ l.2.1,aV _ _ _ _ l.1,bl]) (dd λ _=>by rw[aV _ _ _ _ l.2.2.2.2,aV _ _ _ _ l.2.2.2.1,bl]) (v6 (g'.a (O q)) (K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI]) h)))
lemma vm{X:zb}{Y:X->T.c}{e:X->Nat->H T}(x r a f:Nat){qk R A F:X->H T}(m:N Y λ i=>aC (e i x) (qk i))(B:N Y λ i=>aC (e i r) (R i))(P:N Y λ i=>aC (e i a) (A i))(t:N Y λ i=>aC (e i f) (F i))(M:N Y λ i=>an (e i) (isOrderIsoF x r a f)):N Y (λ i=>nX (qk i) (R i) (A i) (F i)):=by
 let b:=max (max x r) (max a f);let d:=max f x
 have hxb:x<b+1:=bI (b6 (cz _ _) (cz _ _));have hrb:r<b+1:=bI (b6 (cq _ _) (cz _ _));have hab:a<b+1:=bI (b6 (cz _ _) (cq _ _));have hfb:f<b+1:=bI (b6 (cq _ _) (cq _ _));have hfd:f<d+1:=bI (cz _ _);have hxd:x<d+1:=bI (cq _ _);have D:f≠b+1/\f≠b+2/\f≠b+3/\f≠b+4:=by omega
 have u4:∀{β:zb}{Δ:β->T.c}{g:β->Nat->H T}{k:Nat}{Z:β->H T}(v1 v2 v3 v4:β->H T),k≠b+1/\k≠b+2/\k≠b+3/\k≠b+4->N Δ (λ i=>aC (g i k) (Z i))-> N Δ (λ i=>aC (S (S (S (S (g i) (b+1) (v1 i)) (b+2) (v2 i)) (b+3) (v3 i)) (b+4) (v4 i) k) (Z i)):=λ _ _ _ _⟨h1,h2,h3,h4⟩ h=>K (λ _=>by rw[aV _ _ _ _ h4,aV _ _ _ _ h3,aV _ _ _ _ h2,aV _ _ _ _ h1]) h;have qY:r≠b+1/\r≠b+2/\r≠b+3/\r≠b+4:=by omega
 have l:b+1≠b+2/\b+1≠b+3/\b+1≠b+4/\b+2≠b+3/\b+2≠b+4:=by omega
 have fn:=V M;have I:=O M;have c1:=V fn;have c2:=V (O fn);have c3:=O (O fn);have c4:=V I;have y:=O I;have c5:=V y;have c6:=V (O y);have c7:=O (O y);have J:∀{β:zb}{Δ:β->T.c}{g:β->Nat->H T}{k z:Nat}{u Z:β->H T},k≠z->N Δ (λ i=>aC (g i k) (Z i))->N Δ (λ i=>aC (S (g i) z (u i) k) (Z i)):=λ h q=>K (λ _=>ay (aC · _) (aV _ _ _ _ h).symm) q;have qS:∀{β:zb}{Δ:β->T.c}{g:β->Nat->H T}{z:Nat}{u:β->H T},N Δ (λ i=>aC (S (g i) z (u i) z) (u i)):=dd λ _=>bl _ _ _;refine vX ?_ (vX ?_ (vX ?_ (vX ?_ (vX ?_ (vX ?_ ?_)))))
 ·exact gn λ o p qZ=>oA (by omega) (J (k:=x) (by omega) (o.a m))
   (gr (by omega) (o.a t) p (o.a c1) qZ) λ E u U s=>
    jJ s λ G v sk=>a3 (λ _=>u _) (G.a U) (bU v (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (jW (d+1) (d+2) (d+3) sk)))
 ·exact gn λ o u U=>jJ (gr (by omega) (o.a m) u (o.a c2) U) λ E v hv=>
   bU v (jt f (d+2) (d+3) (J (k:=f) (by omega) (J (by omega) (E.a (o.a t)))) (J (by omega) qS) qS hv)
 ·exact gn λ o u U=>i8 λ E v=>i8 λ G w=>gN λ jx qZ=>
   let qn:=J (k:=f) (by omega) (J (by omega) (J (by omega) (jx.a (G.a (E.a (o.a t))))));let uu:=J (k:=d+2) (by omega) (J (by omega) (qS (z:=d+2)))
   K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI])
    (v6 (bK (λ _=>w _) (bK (λ _=>v _) (gr (by omega) (jx.a (G.a (E.a (o.a m)))) (λ j=>u _) (jx.a (G.a (E.a (o.a c3)))) (jx.a (G.a (E.a U))))))
     (vX (js f (d+2) (d+3) qn uu (J (by omega) qS) (V qZ)) (js f (d+2) (d+4) qn uu qS (O qZ))))
 ·exact gn λ o u U=>i8 λ E v=>gN λ G qZ=>aQ (G.a (E.a (o.a P)))
   (K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI])
    (v6 (bK (λ _=>v _) (gr (by omega) (G.a (E.a (o.a m))) (λ j=>u _) (G.a (E.a (o.a c4))) (G.a (E.a U))))
     (js f (b+2) (b+3) (J (k:=f) (by omega) (J (by omega) (G.a (E.a (o.a t))))) (J (by omega) qS) qS qZ)))
 ·exact gn λ o u U=>gn λ E u' a0=>i8 λ G v=>gN λ jx qZ=>
   let qn:=λ{e4:_->Nat->H T}(h:∀ j,e4 j f=e _ f)=>K (λ j=>ay (aC · _) (h j).symm) (jx.a (G.a (E.a (o.a t))))
   K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI])
    (v6 (bK (λ _=>v _) (gr (by omega) (J (k:=x) (by omega) (jx.a (G.a (E.a (o.a m))))) (λ j=>u' _)
     (gr (by omega) (jx.a (G.a (E.a (o.a m)))) (λ j=>u _) (jx.a (G.a (E.a (o.a c5)))) (jx.a (G.a (E.a U)))) (jx.a (G.a a0))))
     (vX (js f (b+1) (b+3) (qn λ _=>by rw[aV _ _ _ _ D.2.2.1,aV _ _ _ _ D.2.1,aV _ _ _ _ D.1]) (J l.2.1 (J l.1 qS)) qS (V qZ))
      (js f (b+2) (b+3) (qn λ _=>by rw[aV _ _ _ _ D.2.2.1,aV _ _ _ _ D.2.1,aV _ _ _ _ D.1]) (J l.2.2.2.1 qS) qS (O qZ))))
 ·exact gn λ o v hv=>oA (by omega) (J (k:=x) (by omega) (o.a m))
   (gr (by omega) (o.a P) v (o.a c6) hv) λ E u U qZ=>
    a3 u U (jt f (b+2) (b+3) (J (k:=f) (by omega) (J (by omega) (E.a (o.a t)))) qS (J (by omega) qS) qZ)
 ·exact gn λ o u U=>gn λ E u' a0=>i8 λ G v=>i8 λ jx w=>gN λ n qZ=>by
   have Q:=n.a (jx.a (G.a (E.a (o.a m))));let qn:=λ{C:_->Nat->H T}(h:∀ j,C j f=e _ f)=>K (λ j=>ay (aC · _) (h j).symm) (n.a (jx.a (G.a (E.a (o.a t)))))
   let rr:=λ{C:_->Nat->H T}(h:∀ j,C j r=e _ r)=>K (λ j=>ay (aC · _) (h j).symm) (n.a (jx.a (G.a (E.a (o.a B)))))
   have q:=v6 (bK (λ _=>w _) (bK (λ _=>v _) (gr (by omega) (J (k:=x) (show x≠b+1 by omega) Q) (λ _=>u' _) (gr (by omega) Q (λ _=>u _) (n.a (jx.a (G.a (E.a (o.a c7))))) (n.a (jx.a (G.a (E.a U))))) (n.a (jx.a (G.a a0)))))) (vX (js f (b+1) (b+3) (qn λ _=>by rw[aV _ _ _ _ D.2.2.2,aV _ _ _ _ D.2.2.1,aV _ _ _ _ D.2.1,aV _ _ _ _ D.1]) (dd λ _=>by rw[aV _ _ _ _ l.2.2.1,aV _ _ _ _ l.2.1,aV _ _ _ _ l.1,bl]) (J (show b+3≠b+4 by omega) qS) (V qZ)) (js f (b+2) (b+4) (qn λ _=>by rw[aV _ _ _ _ D.2.2.2,aV _ _ _ _ D.2.2.1,aV _ _ _ _ D.2.1,aV _ _ _ _ D.1]) (dd λ _=>by rw[aV _ _ _ _ l.2.2.2.2,aV _ _ _ _ l.2.2.2.1,bl]) qS (O qZ)));exact vX (gN λ g' h=>K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI]) (v6 (g'.a (V q)) (js r (b+1) (b+2) (K (λ _=>by rw[aV _ _ _ _ qY.2.2.2,aV _ _ _ _ qY.2.2.1,aV _ _ _ _ qY.2.1,aV _ _ _ _ qY.1]) (g'.a (n.a (jx.a (G.a (E.a (o.a B))))))) (dd λ _=>by rw[aV _ _ _ _ l.2.2.1,aV _ _ _ _ l.2.1,aV _ _ _ _ l.1,bl]) (dd λ _=>by rw[aV _ _ _ _ l.2.2.2.2,aV _ _ _ _ l.2.2.2.1,bl]) h))) (gN λ g' h=>jt r (b+1) (b+2) (K (λ _=>by rw[aV _ _ _ _ qY.2.2.2,aV _ _ _ _ qY.2.2.1,aV _ _ _ _ qY.2.1,aV _ _ _ _ qY.1]) (g'.a (n.a (jx.a (G.a (E.a (o.a B))))))) (dd λ _=>by rw[aV _ _ _ _ l.2.2.1,aV _ _ _ _ l.2.1,aV _ _ _ _ l.1,bl]) (dd λ _=>by rw[aV _ _ _ _ l.2.2.2.2,aV _ _ _ _ l.2.2.2.1,bl]) (v6 (g'.a (O q)) (K (λ _=>by dsimp only[an];try simp+zetaDelta(discharger:=omega)only[aN,aI]) h)))
lemma s9{X:zb}{Y:X->T.c}{e:X->Nat->H T}(G:Nat)(W:X->cn)(qk:N Y λ i=>aC (e i G) (pP T (W i)))(qZ:N Y λ i=>vY (W i).ca)(U:N Y λ i=>vY (W i).cr):N Y (λ i=>an (e i) (isComputableOrdF G)):=by
 have qY:N Y (λ i=>an (e i) (isOrdinalF G)):=vX (u6 G qk (gn λ _ _ hy=>fY hy λ _ a _ ey=>gn λ g _ hz=>pn (aQ (g.a ey) hz) λ _ b nb eb=>bo (λ j=>(b j).1) nb eb)) (iH (by omega) qk λ _ y hy=>fY hy λ _ a _ ey=>u6 (G+1) (aK (dd λ _=>bl _ _ _) ey) (nW _ a))
 have jx:N Y (λ i=>nX (h_ T (W i).ca) (gk T (W i).cr) (pP T (W i)) (tJ T (W i))):=vX (gn λ _ _ hp=>fY hp λ _ a na ep=>a3 _ (mQ (λ j=>(a j).2) na) (bU _ ep)) (vX (gn λ _ _ hu=>fY hu λ _ a na eu=>bU _ (bo a na (bE eu (aq _)))) (vX (gn λ _ _ _=>i8 λ _ _=>i8 λ _ _=>gN λ _ hp=>
   fY (V hp) λ g a _ J=>fY (g.a (O hp)) λ E b _ qS=>by
    have i1:=bM (E.a J);have i2:=bM qS
    exact l9 (λ j p h=>Subtype.ext (bL (nS (i6 (v_ (V i1) j p h)) (v_ (V i2) j p h)))) λ o qn=>aK (o.a (O i1)) (K (λ j=>by rw[qn j]) (au (o.a (O i2)))))
  (vX (gn λ _ _ _=>i8 λ _ _=>gN λ _ hp=>fY hp λ _ a na ep=>bo a na (O (bM ep)))
  (vX (gn λ _ _ _=>gn λ _ _ _=>i8 λ _ _=>gN λ _ hp=>fY (V hp) λ g a _ J=>fY (g.a (O hp)) λ E b _ qS=>
   have i1:=bM (E.a J);have i2:=bM qS
   l9 (λ j p h=>oT (nS (i6 (v_ (O i1) j p h)) (v_ (O i2) j p h)))
    λ o qn=>aK (o.a (V i1)) (K (λ j=>by rw[qn j]) (au (o.a (V i2)))))
  (vX (gn λ _ _ hv=>fY hv λ _ a na ev=>a3 _ (mQ (λ j=>(a j).2) na) (bo a na (bE (aq _) ev))) (gn λ _ _ _=>gn λ _ _ _=>i8 λ _ _=>i8 λ _ _=>gN λ _ hp=>fY (V hp) λ g a na J=>fY (g.a (O hp)) λ E b nb qS=>
   have i1:=bM (E.a J);have i2:=bM qS
   vX
    (gN λ l hr=>l9 (λ j p h=>sl (fE (nV (v_ (l.a (V i1)) j p h) (v_ (l.a (V i2)) j p h)) (cJ p _) (v_ hr j p h))) λ D hd=>jV (au (D.a (l.a (O i1)))) (au (D.a (l.a (O i2)))) (pV hd (D.a (l.a (E.a na)))))
    (gN λ l hm=>l9 (λ j p h=>by
     have m:=fE (v_ (l.a (O i1)) j p h) (v_ (l.a (O i2)) j p h) (v_ hm j p h);rw[c_ (W _) (b _)]at m;rcases(wc p _).mp m with⟨⟨c,hc⟩,q⟩
     cases oT (wp q).2;exact hc)
     λ D hd=>a6 (bE (au (D.a (l.a (V i1)))) (au (D.a (l.a (V i2)))))
      (sj hd (D.a (l.a (E.a na))) (D.a (l.a nb))))))))))
 exact vX qY (bU (λ _=>bR T) (vX (tu (G+1) (dd λ _=>bl _ _ _)) (bU (λ i=>h_ T (W i).ca) (bU (λ i=>gk T (W i).cr) (bU (λ i=>tJ T (W i)) (vX (uN _ _ (λ i=>(W i).da) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) qZ) (vX (uO _ _ (λ i=>(W i).dr) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) U) (vl _ _ _ _ (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aI]) qk) (dd λ _=>bl _ _ _) jx))))))))
lemma me{X:zb}{Y:X->T.c}{ca cr m n:X->Nat}{A F u v:X->H T}(l:∀ i,aH (ca i) (m i))(J:∀ i,aH (ca i) (n i))(h:N Y λ i=>nX (h_ T (ca i)) (gk T (cr i)) (A i) (F i))(D:N Y λ i=>vY (m i))(o:N Y λ i=>vY (n i))(E:N Y λ i=>L (a_ (ai T (m i)) (u i)) (F i))(G:N Y λ i=>L (a_ (ai T (n i)) (v i)) (F i)):N Y (λ i=>eA T (L (a_ (ai T (m i)) (ai T (n i))) (gk T (cr i))) (L (u i) (v i))):=v6 (bK v (bK u (ie (ie (O (O (O (O (O (O h)))))) (mQ l D)) (mQ J o)))) (vX E G)
lemma ui{ca cr J o:Nat}{A F u1 u2:H T}(qn:aH ca J)(d2:aH ca o)(qS:∀ c,aH ca c->aP cr c J->aP cr c o):
 let G:aA->T.c:=λ _=>vW (nX (h_ T ca) (gk T cr) A F) (vW (sZ A) (vW (L (a_ (ai T J) u1) F) (L (a_ (ai T o) u2) F)))
 N G (λ _=>wa λ z=>v9 (L z u1) (L z u2)):=by
 intro G;have qY:=T.h G;have jx:=V qY;have gt:=V (O qY);have U:=V (O (O qY));have p2:=O (O (O qY));have qZ:=v6 (bK (λ _=>u1) (ie (V (O (O (O jx)))) (mQ (λ _=>qn) (aS J)))) U
 exact gn λ h z hz=>si (ie (V (O (O (O (O (O (h.a jx))))))) (v6 (bK z (ie (h.a gt) (h.a qZ))) hz)) λ E w hw pw=>
  fY (y:=λ _=>h_ T ca) hw λ l c nc ew=>by have qk:=a6 (bE ew (aq _)) (l.a pw);have r1:=v6 (O (me (λ j=>(c j).2) (λ _=>qn) (l.a (E.a (h.a jx))) nc (aS J) qk (l.a (E.a (h.a U))))) (l.a (E.a hz));exact l9 (λ j p hj=>qS (c j).1 (c j).2 (sl (v_ r1 j p hj))) λ D hr=>v6 (V (me (λ j=>(c _).2) (λ _=>d2) (D.a (l.a (E.a (h.a jx)))) (D.a nc) (aS o) (D.a qk) (D.a (l.a (E.a (h.a p2)))))) (sj hr (D.a nc) (aS o))
lemma s_{X:zb}{W:X->cn}{A F:X->H T}:
 let G:X->T.c:=λ i=>vW (nX (h_ T (W i).ca) (gk T (W i).cr) (A i) (F i)) (sZ (A i))
 N G (λ i=>aC (A i) (pP T (W i))):=by
 intro G;have U:N G (λ i=>nX (h_ T (W i).ca) (gk T (W i).cr) (A i) (F i)):=V (T.h G);have gt:N G (λ i=>sZ (A i)):=O (T.h G);have qk:∀{β:zb}{Δ:β->T.c}{π:β->X},jX G Δ π->∀{n:β->Nat}{u:β->H T},(∀ j,aH (W (π j)).ca (n j))->N Δ (λ j=>vY (n j))-> N Δ (λ j=>L (a_ (ai T (n j)) (u j)) (F (π j)))->N Δ (λ j=>L (u j) (A (π j))):=λ{_ _ _} g{_ u} hd qY hp=>v6 (bK u (ie (V (O (O (O (g.a U))))) (mQ hd qY))) hp;have qn:∀{β:zb}{Δ:β->T.c}{π:β->X},jX G Δ π->∀{n:β->Nat}{u v:β->H T},(∀ j,aH (W (π j)).ca (n j))->N Δ (λ j=>vY (n j))-> N Δ (λ j=>L (a_ (ai T (n j)) (u j)) (F (π j)))-> N Δ (λ j=>L (a_ (ai T (n j)) (v j)) (F (π j)))->N Δ (λ j=>aC (u j) (v j)):=λ{_ _ _} g{_ u v} hd qY p1 p2=>v6 (bK v (bK u (ie (V (O (O (g.a U)))) (mQ hd qY)))) (vX p1 p2);have f:∀{β:zb}{Δ C:β->T.c}{π:β->X},jX G Δ π->∀z:β->H T,N Δ (λ j=>L (z j) (A (π j)))->(∀{γ:zb}{E:γ->T.c}{σ:γ->β},jX Δ E σ->∀c:(k:γ)->{n // aH (W (π (σ k))).ca n},N E (λ k=>vY (c k).1)-> N E (λ k=>L (a_ (ai T (c k).1) (z (σ k))) (F (π (σ k))))->N E λ k=>C (σ k))->N Δ C:=λ g z hz k=>si (ie (V (O (O (O (O (O (g.a U))))))) hz) λ D u hu pu=>fY (y:=λ j=>h_ T (W _).ca) hu λ o c nc eu=>k (kA D o) c nc (a6 (bE eu (aq _)) (o.a pu));let Q:zb:=Σ i:X,ah {n // aH (W i).ca n}
 have qZ:N (λ q:Q=>vW (G q.1) (vY q.2.1.1)) (λ q=>v8 λ z=>vW (L (a_ (ai T q.2.1.1) z) (F q.1))
   (aC z (bC T (W q.1) q.2.1))):=by
  refine T.u (r:=λ e qS:Q=>e.1=qS.1/\aP (W e.1).cr e.2.1.1 qS.2.1.1) ⟨λ⟨i,⟨a⟩⟩=>((W i).wf.apply a).rec λ _ _ ih=>⟨_,λ⟨_,⟨y⟩⟩⟨he,hr⟩=>by cases he;exact ih y hr⟩⟩ ?_
  refine aD λ d=>?_;let gq:jX G _ (λ q:Q=>q.1):=⟨λ h=>v5 (V (V d)) (vZ zR h)⟩
  have qY:N _ (λ q:Q=>vY q.2.1.1):=O (V d)
  refine jJ (ie (V (O (gq.a U))) (mQ (·.2.1.2) qY)) λ D z pz=>bU z (vX pz (tK
    (λ o w hw=>by
     let qS:=kA gq (kA D o)
     exact f qS w (v6 (bK w (ie (qS.a gt) (qk qS (λ _=>eF _) (o.a (D.a qY)) (o.a pz)))) hw) λ l c nc pc=>
      have pr:=v6 (O (me (λ j=>(c j).2) (λ _=>eF _) (l.a (qS.a U)) nc (l.a (o.a (D.a qY))) pc (l.a (o.a pz)))) (l.a hw)
      l9 (λ j p hj=>sl (v_ pr j p hj)) λ J hr=>
       jJ (v6 (bK (λ j=>(⟨⟨_,bp (c _)⟩,rfl,hr j⟩:{q':Q // _})) (J.a (l.a (o.a (D.a (O d)))))) (vX (J.a (l.a (qS.a (T.h G)))) (J.a nc)))
        λ b v jx=>a6 (au (aK (qn (kA qS (kA l (kA J b))) (λ _=>eF _)
         (b.a (J.a nc)) (b.a (J.a pc)) (V jx)) (O jx))) (pV (λ j=>hr _) (b.a (J.a nc))))
    (λ o w hw=>pn hw λ l c nc ew=>jJ (v6 (bK (λ j=>(⟨⟨_,bp (c j).1⟩,rfl,(c j).2⟩:{q':Q // _})) (l.a (o.a (D.a (O d))))) (vX (l.a (o.a (D.a (gq.a (T.h G))))) nc)) λ J v jx=>a6 (aK (O jx) (au (J.a ew))) (v6 (V (me (λ _=>eF _) (λ _=>eF _) (J.a (l.a (o.a (D.a (gq.a U))))) (J.a nc) (J.a (l.a (o.a (D.a qY)))) (V jx) (J.a (l.a (o.a pz)))))
     (sj (λ j=>(c _).2) (J.a nc) (J.a (l.a (o.a (D.a qY)))))))))
 exact tK (λ D z hz=>f D z hz λ o c nc pc=>jJ (v5 (vX (o.a (D.a (T.h G))) nc) (vZ (λ j=>(⟨_,bp (c j)⟩:Q)) qZ)) λ l v jx=>bo (λ j=>c _) (l.a nc) (aK (qn (kA D (kA o l)) (λ _=>eF _) (l.a nc) (l.a pc) (V jx)) (O jx))) (λ D _ hz=>fY hz λ o c nc ez=>jJ (v5 (vX (o.a (D.a (T.h G))) nc) (vZ (λ j=>(⟨_,bp (c j)⟩:Q)) qZ)) λ l v jx=>a6 (aK (O jx) (au (l.a ez))) (qk (kA D (kA o l)) (λ _=>eF _) (l.a nc) (V jx)))
lemma ta{X:zb}{Y B:X->T.c}{e:X->Nat->H T}(D:Nat)(t:N Y λ i=>an (e i) (isComputableOrdF D))(hB:N (λ s:Σ _:X,ah cn=>vW (Y s.1) (vW (vW (vY s.2.1.ca) (vY s.2.1.cr)) (aC (e s.1 D) (pP T s.2.1)))) λ s=>B s.1):N Y B:=by
 have qn:=u7 D (dd λ _=>rfl) (V (V t));have a1:N Y (λ i=>wa λ y=>v9 (L y (e i D)) (sZ y)):=gn λ g y hy=>u7 (D+1) (dd λ _=>bl _ _ _) (gr (by omega) (dd λ _=>rfl) y (g.a (O (V t))) hy);refine jJ (O t) λ g1 wv h1=>?_
 have hw:N _ (λ j=>aC (wv j) (bR T)):=K (λ _=>ay (aC · _) (bl _ _ _)) (tw (D+1) (V h1));refine jJ (O h1) λ M xv h2=>jJ h2 λ I rv h3=>jJ h3 λ C fv h4=>?_;have a0:=C.a (I.a (M.a hw))
 refine uP (D+1) (D+2) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) a0) (V h4) ?_
 refine uQ (D+1) (D+3) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (tL a0)) (tL (V (O h4))) ?_
 refine aD λ qZ=>?_;let w:jX _ _ (λ s=>zR (zR s)):=⟨λ h=>v5 (V (V qZ)) (vZ _ h)⟩;let f:=kA g1 (kA M (kA I (kA C w)))
 have U:=vm (D+2) (D+3) D (D+4) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (O (O (V qZ)))) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (O (O qZ))) (dd λ _=>by simp+zetaDelta(discharger:=omega)only[aI];try rfl) (dd λ _=>bl _ _ _) (w.a (O (O h4)))
 refine l9 (Q:=λ s=>(∀{a b c},aH s.1.2.1.1 a->aH s.1.2.1.1 b->aH s.1.2.1.1 c->aP s.2.1.1 a b->aP s.2.1.1 b c->aP s.2.1.1 a c)/\(∀{a b},aH s.1.2.1.1 a->aH s.1.2.1.1 b->(∀ c,aH s.1.2.1.1 c->(aP s.2.1.1 c a↔aP s.2.1.1 c b))->a=b)/\aY λ a b:{n // aH s.1.2.1.1 n}=>aP s.2.1.1 a.1 b.1)
  (λ s p hs=>by
   have qY:=v_ U s p hs;let ca:=s.1.2.1.1;let cr:=s.2.1.1;let l:=fv s.1.1;let ao:=(λ{qk R A F}(_:T.d p (nX qk R A F))=>A) qY;have ht:=v_ (f.a qn) s p hs;have hm:=v_ (f.a a1) s p hs;have ds:∀{n},aH ca n->T.d p (L (ai T n) (h_ T ca)):=λ{n} h=>(wc p _).mpr ⟨bp ⟨n,h⟩,wq ⟨wl p n,cJ p _⟩⟩;have o:∀{n},aH ca n->∃u,T.d p (L (a_ (ai T n) u) l):=λ h=>(wc p _).mp (wh p _ _ (wj p _ (wp (wp qY).2).1 _) (ds h))
   have E:∀{m n u v},aH ca m->aH ca n->T.d p (L (a_ (ai T m) u) l)-> T.d p (L (a_ (ai T n) v) l)->(aP cr m n↔T.d p (L u v)):=
    λ{m n u v} dm dn pu pv=>by have q:=wp (v_ (me (X:=aA) (Y:=λ _=>vW (nX (h_ T ca) (gk T cr) ao l) (vW (L (a_ (ai T m) u) l) (L (a_ (ai T n) v) l))) (λ _=>dm) (λ _=>dn) (V wo) (aS m) (aS n) (V (O wo)) (O (O wo))) aJ p (wq ⟨qY,wq ⟨pu,pv⟩⟩));exact⟨λ k=>wh p _ _ q.1 ((wc p _).mpr ⟨bp ⟨(m,n),k⟩,wq ⟨wq ⟨wl p m,wl p n⟩,cJ p _⟩⟩),λ hv=>sl (wh p _ _ q.2 hv)⟩
   refine⟨λ{a b c} da db dc ab bc=>?_,λ{a b} da db hcb=>?_,?_⟩
   ·obtain⟨G,qS⟩:=o da;obtain⟨J,jx⟩:=o db;obtain⟨uc,pc⟩:=o dc
    have a2:=(wp (wp (wp (wp qY).2).2).2).1;have mc:=wh p _ _ (wj p _ (wh p _ _ (wj p _ a2 _) (ds dc)) uc) pc;have tc:=wh p _ _ (wj p _ hm uc) mc;exact(E da dc qS pc).mpr (wh p _ _ (wj p _ (wh p _ _ (wj p _ tc J) ((E db dc jx pc).mp bc)) G) ((E da db qS jx).mp ab))
   ·obtain⟨G,qS⟩:=o da;obtain⟨J,jx⟩:=o db
    have sub:∀{n1 n2 u1 u2}(d1:aH ca n1)(P:aH ca n2),(∀ c,aH ca c->aP cr c n1->aP cr c n2)-> T.d p (L (a_ (ai T n1) u1) l)->T.d p (L (a_ (ai T n2) u2) l)-> T.d p (wa λ z=>v9 (L z u1) (L z u2)):=λ d1 P ac p1 p2=>v_ (ui (A:=ao) (F:=l) d1 P ac) aJ p (wq ⟨qY,wq ⟨ht,wq ⟨p1,p2⟩⟩⟩);have ag:T.d p (aC G J):=T.L (X:=aA) (Y:=λ _=>vW (wa λ z=>v9 (L z G) (L z J)) (wa λ z=>v9 (L z J) (L z G))) (fF (x:=λ _=>G) (y:=λ _=>J) (v6 (bK zT (V wn)) wm) (v6 (bK zT (O wn)) wm)) aJ p (wq ⟨sub da db (λ c hc=>(hcb c hc).mp) qS jx,sub db da (λ c hc=>(hcb c hc).mpr) jx qS⟩);have inj:=(wp (wp (wp (wp (wp qY).2).2).2).2).1;exact bL (wh p _ _ (wj p _ (wh p _ _ (wj p _ (wh p _ _ (wj p _ inj _) (ds da)) _) (ds db)) G) (wq ⟨qS,fE (nV (cJ p _) (i6 ag)) (cJ p _) jx⟩))
   ·exact jl (r:=InvImage (T.d p<|L · ·) λ a=>(o a.2).choose)
     (λ{a b} k=>(E a.2 b.2 (o a.2).choose_spec (o b.2).choose_spec).mp k) (dJ _ (tq p)))
  λ{_ _ r5} g5 hwo=>?_
 let Wf:=λ j=>(⟨(r5 j).1.2.1.1,(r5 j).2.1.1,(r5 j).1.2.1.2,(r5 j).2.1.2,(hwo j).1,(hwo j).2.1,(hwo j).2.2⟩:cn)
 exact v5 (vX (g5.a (f.a (T.h Y))) (vX (vX (g5.a (V (O (V qZ)))) (g5.a (V (O qZ)))) (v5 (vX (g5.a U) (g5.a (f.a qn))) (s_ (W:=Wf))))) (vZ (λ j=>(⟨_,bp (Wf j)⟩:Σ _:X,ah cn)) hB)
lemma uR{X:zb}{Y:X->T.c}{e:X->Nat->H T}(l:Nat)(E:N Y λ i=>aC (e i l) (qC T)):N Y (λ i=>an (e i) (isOmega1CKF l)):=i8 λ J b=>vX (gN λ o qZ=>fY (y:=λ _=>qC T) (aQ (o.a (J.a E)) (K (λ _=>by dsimp only[an];rw[bl,aV _ _ _ _ (by omega)]) qZ)) λ _ s hn D=>bU (λ j=>pP T (s j).1) (vX (s9 (l+2) (λ j=>(s j).1) (dd λ _=>bl _ _ _) (V (V hn)) (O (V hn))) (K (λ _=>by dsimp only[an];rw[aV _ _ _ _ (by omega),bl,bl]) (bo (y:=λ j=>pP T (s j).1) (λ j=>(s j).2) (O hn) D)))) (gN λ o qS=>jJ qS λ U _ jx=>ta (l+2) (V jx) (aD λ h=>fY (y:=λ q=>pP T q.2.1) (aQ (K (λ _=>ay (aC · _) (bl _ _ _)) (O (O h))) (K (λ _=>by dsimp only[an];rw[aV _ _ _ _ (by omega),bl,bl]) (v5 (V h) (vZ zR (O jx))))) λ G n qY D=>K (λ _=>by dsimp only[an];rw[bl,aV _ _ _ _ (by omega)]) (aQ (au (G.a (v5 (V h) (vZ zR (U.a (o.a (J.a E))))))) (bo (y:=λ _=>qC T) (λ j=>⟨_,n j⟩) (vX (G.a (V (O h))) qY) D))))
def eK{T:TV}(x y:H T):H T:=H.mk (vI x×vI y) (λ p=>vW (vM x p.1) (vM y p.2)) (λ p=>a_ (vF x p.1) (vF y p.2))
def sm{T:TV}(x t:H T):H T:=H.mk (Σ i:vI x,vI (kT (vF x i))) (λ s=>vW (vW (vM x s.1) (vM (kT (vF x s.1)) s.2)) (aC (vF x s.1) (a_ t (vF (kT (vF x s.1)) s.2)))) (λ s=>vF (kT (vF x s.1)) s.2)
def oU{T:TV}(x:H T):H T:=hT (kT (kT x)) λ w=>v8 λ v=>L (a_ w v) x
def mg{T:TV}(x:H T):H T:=hT (kT (kT x)) λ w=>v8 λ u=>L (a_ u w) x
def bO{T:TV}(k:Nat)(x y:H T):H T :=
 match k with
 |0=>hH x y
 |1=>hT x λ w=>wa λ v=>v9 (L v y) (L w v)
 |2=>kT x
 |3=>hT x λ w=>v9 (L w y) T.q
 |4=>eK x y
 |5=>hT x λ w=>v8 λ u=>v8 λ v=>
  vW (aC y (a_ u v)) (v9 (L w u) (L w v))
 |6=>H.mk (vI y) (vM y) λ j=>sm x (vF y j)
 |7=>oU x
 |8=>mg x
 |9=>hT (eK (oU x) (eK (mg x) y)) λ w=>
  v8 λ u=>v8 λ v=>vW (L (a_ u v) x)
   (v8 λ t=>vW (L t y) (aC w (eV u v t)))
 |10=>hT (eK (oU x) (eK y (mg x))) λ w=>
  v8 λ u=>v8 λ v=>vW (L (a_ u v) x)
   (v8 λ t=>vW (L t y) (aC w (eV u t v)))
 |11=>hT (eK y x) λ w=>
  v8 λ v=>vW (L v y) (v8 λ u=>vW (L u x) (vW (aC w (a_ v u)) (aC u v)))
 |_=>hT (eK y x) λ w=>
  v8 λ v=>vW (L v y) (v8 λ u=>vW (L u x) (vW (aC w (a_ v u)) (L u v)))
lemma lT{X:zb}{Y:X->T.c}{w v x:X->H T}(D:N Y λ a=>L (v a) (x a))(l:N Y λ a=>L (w a) (v a)):N Y (λ a=>L (w a) (kT (x a))):=a9 D (aD λ o=>a9 (aQ (O (O o)) (tL l)) (aD λ h=>bo (X:=Σ s:Σ a:X,ah (vI (x a)),ah (vI (vF (x s.1) s.2.1))) (y:=λ s=>kT (x s.1.1)) (λ s=>⟨s.1.2.1,s.2.1⟩) (vX (V (O (V h))) (V (O h))) (O (O h))))
lemma sn{X:zb}{Y B:X->T.c}{w x:X->H T}(h:N Y λ a=>L (w a) (kT (x a)))(o:N (λ s:Σ _:X,H T=>vW (Y s.1) (vW (L s.2 (x s.1)) (L (w s.1) s.2))) λ s=>B s.1):N Y B:=a9 h (aD λ l=>v5 (vX (V l) (vX (e9 (y:=λ s=>x s.1) (·.2.1.1) (V (V (O l)))) (bo (y:=λ s=>vF (x s.1) s.2.1.1) (·.2.1.2) (O (V (O l))) (O (O l))))) (vZ (λ s:Σ a:X,ah (vI (kT (x a)))=>(⟨s.1,vF (x s.1) s.2.1.1⟩:Σ _:X,H T)) o))
lemma gG{X:zb}{Y:X->T.c}{u v x y:X->H T}(o:N Y λ a=>L (u a) (x a))(l:N Y λ a=>L (v a) (y a)):N Y (λ a=>L (a_ (u a) (v a)) (eK (x a) (y a))):=a9 o (a9 (tL l) (aD λ h=>bo (X:=Σ s:Σ a:X,ah (vI (x a)),ah (vI (y s.1))) (y:=λ s=>eK (x s.1.1) (y s.1.1)) (λ s=>(s.1.2.1,s.2.1)) (vX (V (O (V h))) (V (O h))) (bE (O (O (V h))) (O (O h)))))
lemma po{X:zb}{Y B:X->T.c}{w x y:X->H T}(h:N Y λ a=>L (w a) (eK (x a) (y a)))(o:N (λ s:Σ _:X,H T×H T=>vW (Y s.1) (vW (L s.2.1 (x s.1)) (vW (L s.2.2 (y s.1)) (aC (w s.1) (a_ s.2.1 s.2.2))))) λ s=>B s.1):N Y B:=a9 h (aD λ l=>v5 (vX (V l) (vX (e9 (y:=λ s=>x s.1) (·.2.1.1) (V (V (O l)))) (vX (e9 (y:=λ s=>y s.1) (·.2.1.2) (O (V (O l)))) (O (O l))))) (vZ (λ s:Σ a:X,ah (vI (eK (x a) (y a)))=>(⟨s.1,(vF (x s.1) s.2.1.1,vF (y s.1) s.2.1.2)⟩:Σ _:X,H T×H T)) o))
lemma pW{X:zb}{Y:X->T.c}{u v x:X->H T}(h:N Y λ a=>L (a_ (u a) (v a)) (x a)):N Y (λ a=>L (u a) (oU (x a))):=gT (q:=λ a z=>v8 λ w=>L (a_ z w) (x a)) (wb (O wm) (aD λ l=>bU (·.2) (a6 (bE (V (O (V l))) (aq _)) (O l)))) (lT (lT h (di (aq _))) (eE (aq _))) (bU v h)
lemma td{X:zb}{Y:X->T.c}{w x:X->H T}(h:N Y λ a=>L (w a) (oU (x a))):N Y (λ a=>v8 λ v=>L (a_ (w a) v) (x a)):=O (iG (q:=λ a z=>v8 λ v=>L (a_ z v) (x a)) (wb (O wm) (aD λ l=>bU (·.2) (a6 (bE (V (O (V l))) (aq _)) (O l)))) h)
lemma kk{X:zb}{Y:X->T.c}{u v x:X->H T}(h:N Y λ a=>L (a_ (u a) (v a)) (x a)):N Y (λ a=>L (v a) (mg (x a))):=gT (q:=λ a z=>v8 λ w=>L (a_ w z) (x a)) (wb (O wm) (aD λ l=>bU (·.2) (a6 (bE (aq _) (V (O (V l)))) (O l)))) (lT (lT h (cy (aq _))) (cy (aq _))) (bU u h)
lemma nB{X:zb}{Y:X->T.c}{w x:X->H T}(h:N Y λ a=>L (w a) (mg (x a))):N Y (λ a=>v8 λ u=>L (a_ u (w a)) (x a)):=O (iG (q:=λ a z=>v8 λ u=>L (a_ u z) (x a)) (wb (O wm) (aD λ l=>bU (·.2) (a6 (bE (aq _) (V (O (V l)))) (O l)))) h)
lemma ro{X:zb}{Y:X->T.c}{u x t:X->H T}(h:N Y λ a=>L (a_ (t a) (u a)) (x a)):N Y (λ a=>L (u a) (sm (x a) (t a))):=a9 h (aD λ o=>a9 (lT (aQ (O (O o)) (cy (aq _))) (cy (aq _))) (aD λ l=>bo (X:=Σ s:Σ a:X,ah (vI (x a)),ah (vI (kT (vF (x s.1) s.2.1)))) (y:=λ r=>sm (x r.1.1) (t r.1.1)) (λ r=>⟨r.1.2.1,r.2.1⟩) (vX (vX (V (O (V l))) (V (O l))) (aK (au (O (O (V l)))) (bE (aq _) (O (O l))))) (O (O l))))
lemma pX{X:zb}{Y:X->T.c}{u x t:X->H T}(h:N Y λ a=>L (u a) (sm (x a) (t a))):N Y (λ a=>L (a_ (t a) (u a)) (x a)):=a9 h (aD λ l=>bo (y:=λ s=>x s.1) (·.2.1.1) (V (V (V (O l)))) (aK (bE (aq _) (O (O l))) (au (O (V (O l))))))
lemma uj(m:Nat):∀{X:zb}{Y:X->T.c}{B:X->Nat->T.c}{kv:X->Nat},(∀ i,kv i<m)->N Y (λ i=>vY (kv i))->(∀j<m,N (λ u:{i:X // kv i=j}=>Y u.1) λ u=>B u.1 j)-> N Y (λ i=>B i (kv i)):=by
 induction m with
 |zero=>intro _ _ _ _ hk _ _;exact iv λ i _ _=>bY _ (hk i)
 |succ m ih=>
  intro _ _ B f hk hn h;exact hE hn (aS m)
   (K (λ u=>ay (B u.1) u.2.symm) (h m (bN m)))
   (ih (λ u=>mY (gX (hk u.1)) u.2) (vZ Subtype.val hn) λ j l=>vZ (λ v:{u:{a // f a≠m} // f u.1=j}=>(⟨v.1.1,v.2⟩:{a // f a=j})) (h j (eQ l)))
lemma rt(i:vU){X:zb}{Y:X->T.c}{x y:X->H T}:
 let q:X->H T->T.c:=λ a w=>v8 λ u=>v8 λ v=>vW (L (a_ u v) (x a)) (v8 λ t=>vW (L t (y a)) (aC w (if i then eV u v t else eV u t v)))
 N (λ p:(X×H T)×H T=>vW (Y p.1.1) (vW (aC p.1.2 p.2) (q p.1.1 p.1.2)))
  (λ p=>q p.1.1 p.2):=
 wb (O wm) (wb wm (bU (·.1.2) (bU (·.2) (vX (V wm) (wb (O wm) (aD λ r=>bU zV (vX (V (O r)) (aK (au (V (O (V (V (V r)))))) (O (O r))))))))))
lemma pp(R:H T->H T->T.c){X:zb}{Y:X->T.c}{x y:X->H T}:
 let q:X->H T->T.c:=λ a w=>v8 λ v=>vW (L v (y a)) (v8 λ u=>vW (L u (x a)) (vW (aC w (a_ v u)) (R u v)))
 N (λ p:(X×H T)×H T=>vW (Y p.1.1) (vW (aC p.1.2 p.2) (q p.1.1 p.1.2)))
  (λ p=>q p.1.1 p.2):=
 wb (O wm) (bU zV (vX (V wm) (wb (O wm) (aD λ r=>bU zV (vX (V (O r)) (vX (aK (au (V (O (V (V r))))) (V (O (O r)))) (O (O (O r)))))))))
lemma oC{X:zb}{Y:X->T.c}{y:X->H T}:N (λ p:(X×H T)×H T=>vW (Y p.1.1) (vW (aC p.1.2 p.2) (wa λ v=>v9 (L v (y p.1.1)) (L p.1.2 v)))) (λ p=>wa λ v=>v9 (L v (y p.1.1)) (L p.2 v)):=b7 (aD λ q=>a6 (V (O (V q))) (bX zT (O (O (V q))) (O q)))
lemma uk{X:zb}{Y:X->T.c}{y:X->H T}:N (λ p:(X×H T)×H T=>vW (Y p.1.1) (vW (aC p.1.2 p.2) (v9 (L p.1.2 (y p.1.1)) T.q))) (λ p=>v9 (L p.2 (y p.1.1)) T.q):=wi (aD λ q=>v6 (O (O (V q))) (a6 (au (V (O (V q)))) (O q)))
lemma vn{X:zb}{Y:X->T.c}{y:X->H T}:N (λ p:(X×H T)×H T=>vW (Y p.1.1) (vW (aC p.1.2 p.2) (v8 λ u=>v8 λ v=>vW (aC (y p.1.1) (a_ u v)) (v9 (L p.1.2 u) (L p.1.2 v))))) (λ p=>v8 λ u=>v8 λ v=>vW (aC (y p.1.1) (a_ u v)) (v9 (L p.2 u) (L p.2 v))):=wb (O wm) (wb wm (bU (·.1.2) (bU zV (vX (V wm) (wi (aD λ r=>
  let a:=V (O (V (V (V r))));
  a6 a (v6 (O (O (V r))) (a6 (au a) (O r)))))))))
lemma zX{X:zb}{Y:X->T.c}{e:X->Nat->H T}(x y m:Nat)(_:x≤m)(_:y≤m)(fl:vU):N (λ p:X×H T=>Y p.1) (λ p=>eA T (L p.2 (hT (eK (oU (e p.1 x)) (if fl then eK (mg (e p.1 x)) (e p.1 y)else eK (e p.1 y) (mg (e p.1 x)))) λ w=>v8 λ u=>v8 λ v=>vW (L (a_ u v) (e p.1 x)) (v8 λ t=>vW (L t (e p.1 y)) (aC w (if fl then eV u v t else eV u t v))))) (v8 λ u=>v8 λ v=>vW (an (S (S (S (e p.1) (m+1) p.2) (m+2) u) (m+3) v) (hasPairF x (m+2) (m+3))) (an (S (S (S (e p.1) (m+1) p.2) (m+2) u) (m+3) v)
   (bEx (m+4) y (isKTripleF (m+1) (m+2) (if fl then m+3 else m+4) (if fl then m+4 else m+3)))))):=by
  refine cZ ?_ ?_
  ·refine aD λ jx=>?_
   have E:=O (iG (q:=λ(p:X×H T) w=>v8 λ u=>v8 λ v=>vW (L (a_ u v) (e p.1 x)) (v8 λ t=>vW (L t (e p.1 y)) (aC w ((if fl then eV u v t else eV u t v))))) (aD λ h=>v5 (vX (V (V h)) (O h)) (vZ (λ q:((X×H T)×H T)×H T=>((q.1.1.1,q.1.2),q.2)) (rt fl (x:=λ a=>e a x) (y:=λ a=>e a y)))) (O jx))
   exact wb E (wb wm (aD λ o=>bU (·.1.2) (bU (·.2) (vX (cm x (m+2) (m+3) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (V (O o)))) (wb (O (O o)) (aD λ l=>
     let R9:=Σ _:Σ _:Σ _:X×H T,H T,H T,H T;
     K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega)])
      (a3 (B:=λ(r:R9) t=>an (S (S (S (S (e r.1.1.1.1) (m+1) r.1.1.1.2) (m+2) r.1.1.2) (m+3) r.1.2) (m+4) t) (isKTripleF (m+1) (m+2) (if fl then m+3 else m+4) (if fl then m+4 else m+3))) (λ r:R9=>r.2) (V (O l)) (rh (m+1) (m+2) (if fl then m+3 else m+4) (if fl then m+4 else m+3)
       (K (λ _=>by cases fl<;>simp+zetaDelta(discharger:=omega)only[↓reduceIte,zG,aN,aI]) (O (O l)))))))))))
  ·refine wb wm (wb wm (aD λ o=>e_ (K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega)]) (O (O o)))
    (aD λ l=>?_)))
   let R9:=Σ _:Σ _:Σ _:X×H T,H T,H T,H T;have D:=K (B':=λ r:R9=>L (a_ r.1.1.2 r.1.2) (e r.1.1.1.1 x)) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (cW x (m+2) (m+3) (V (O (V l))));have G:=K (B':=λ r:R9=>aC r.1.1.1.2 (if fl then eV r.1.1.2 r.1.2 r.2 else eV r.1.1.2 r.2 r.1.2)) (λ _=>by cases fl;exacts[by simp+zetaDelta(discharger:=omega)only[zG,↓reduceIte,aN,aI],by simp+zetaDelta(discharger:=omega)only[↓reduceIte,aN,aI]]) (tB (m+1) (m+2) (if fl then m+3 else m+4) (if fl then m+4 else m+3) (O (O l)))
   exact gT (X:=R9) (z:=λ r=>r.1.1.1.2) (x:=λ r=>eK (oU (e r.1.1.1.1 x)) (if fl then eK (mg (e r.1.1.1.1 x)) (e r.1.1.1.1 y)else eK (e r.1.1.1.1 y) (mg (e r.1.1.1.1 x)))) (q:=λ r w=>v8 λ u=>v8 λ v=>vW (L (a_ u v) (e r.1.1.1.1 x)) (v8 λ t=>vW (L t (e r.1.1.1.1 y)) (aC w (if fl then eV u v t else eV u t v)))) (aD λ h=>v5 (vX (V (V (V (V (V h))))) (O h)) (vZ (λ q:(R9×H T)×H T=>((q.1.1.1.1.1.1,q.1.2),q.2)) (rt (Y:=Y) fl (x:=λ a=>e a x) (y:=λ a=>e a y)))) (by clear o;cases fl;exacts[a6 (au G) (gG (pW D) (gG (V (O l)) (kk D))),a6 (au G) (gG (pW D) (gG (kk D) (V (O l))))]) (bU (·.1.1.2) (bU (·.1.2) (vX D (bU (·.2) (vX (V (O l)) G)))))
lemma zY{X:zb}{Y:X->T.c}{e:X->Nat->H T}(x y m:Nat)(_:x≤m)(_:y≤m)(R:H T->H T->T.c):N (λ p:X×H T=>Y p.1) (λ p=>eA T (L p.2 (hT (eK (e p.1 y) (e p.1 x)) λ w=>v8 λ v=>vW (L v (e p.1 y)) (v8 λ u=>vW (L u (e p.1 x)) (vW (aC w (a_ v u)) (R u v))))) (v8 λ v=>vW (L v (e p.1 y)) (v8 λ u=>vW (L u (e p.1 x)) (vW (an (S (S (S (e p.1) (m+1) p.2) (m+3) v) (m+2) u)
   (eT (m+1) (m+3) (m+2))) (R u v))))):=by
  refine cZ ?_ ?_
  ·refine aD λ jx=>?_
   have E:=O (iG (q:=λ(p:X×H T) w=>v8 λ v=>vW (L v (e p.1 y)) (v8 λ u=>vW (L u (e p.1 x)) (vW (aC w (a_ v u)) (R u v)))) (aD λ h=>v5 (vX (V (V h)) (O h)) (vZ (λ q:((X×H T)×H T)×H T=>((q.1.1.1,q.1.2),q.2)) (pp R (x:=λ a=>e a x) (y:=λ a=>e a y)))) (O jx));exact wb E (aD λ o=>a3 (B:=λ(s:Σ _:X×H T,H T) v=>v8 λ u=>vW (L u (e s.1.1 x)) (vW (an (S (S (S (e s.1.1) (m+1) s.1.2) (m+3) v) (m+2) u) (eT (m+1) (m+3) (m+2))) (R u v))) (·.2) (V (O o)) (wb (O (O o)) (aD λ l=>a3 (B:=λ(r:Σ _:Σ _:X×H T,H T,H T) u=>vW (an (S (S (S (e r.1.1.1) (m+1) r.1.1.2) (m+3) r.1.2) (m+2) u) (eT (m+1) (m+3) (m+2))) (R u r.1.2)) (·.2) (V (O l)) (vX (jz (m+1) (m+3) (m+2) (K (λ _=>by simp(discharger:=omega)only[aN,aI]) (V (O (O l))))) (O (O (O l)))))))
  ·refine e_ wm (aD λ o=>e_ (O (O o)) (aD λ l=>?_))
   have J:=K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (jW (m+1) (m+3) (m+2) (V (O (O l))));exact gT (q:=λ r w=>v8 λ v=>vW (L v (e r.1.1.1 y)) (v8 λ u=>vW (L u (e r.1.1.1 x)) (vW (aC w (a_ v u)) (R u v)))) (aD λ h=>v5 (vX (V (V (V (V h)))) (O h)) (vZ (λ q:((Σ _:Σ _:X×H T,H T,H T)×H T)×H T=>((q.1.1.1.1.1,q.1.2),q.2)) (pp R (x:=λ a=>e a x) (y:=λ a=>e a y)))) (a6 (au J) (gG (V (O (V l))) (V (O l)))) (bU (·.1.2) (vX (V (O (V l))) (bU (·.2) (vX (V (O l)) (vX J (O (O (O l))))))))
lemma oD(k:Fin 13)(z x y:Nat):∀{X:zb}{Y:X->T.c}{e:X->Nat->H T},(∀ a,e a z=bO k.1 (e a x) (e a y))-> N Y (λ a=>an (e a) ((fundOpList z x y).getD k.1 bot)):=by
 obtain⟨k,hk⟩:=k
 have qS:k=0\/k=1\/k=2\/k=3\/k=4\/k=5\/k=6\/k=7 \/
  k=8\/k=9\/k=10\/k=11\/k=12:=by omega
 intro X Y e hz;let m:=max (max z x) y;
 have xm:x≤m:=b6 (cq _ _) (cz _ _);have ym:y≤m:=cq _ _
 rcases qS with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact wd (K (λ p=>by
   simp(discharger:=omega)only[iff,an,aN,aI,hz p.1];rfl)
   (cZ (fj wm) (wg wm (di wm) (cy wm))))
 ·exact wd (K (λ p=>by
   simp(discharger:=omega)only[iff,an,aM,aN,aI,hz p.1];rfl)
   (cZ (iG (q:=λ(p:X×H T) u=>wa λ v=>v9 (L v (e p.1 y)) (L u v)) (b7 (aD λ h=>a6 (V (O (V h))) (bX (·.2) (O (O (V h))) (O h)))) wm) (gT (q:=λ(p:X×H T) u=>wa λ v=>v9 (L v (e p.1 y)) (L u v)) (b7 (aD λ h=>a6 (V (O (V h))) (bX (·.2) (O (O (V h))) (O h))))
    (V wm) (O wm))))
 ·exact wd (K (λ p=>by
   simp(discharger:=omega)only[iff,an,aX,aN,aI,hz p.1];rfl)
   (cZ (sn wm (aD λ o=>a3 (B:=λ(s:Σ _:X×H T,H T) u=>L s.1.2 u) (·.2) (V (O o)) (O (O o)))) (e_ (d:=λ p:X×H T=>e p.1 x) (B:=λ p u=>L p.2 u)
    wm (aD λ o=>lT (V (O o)) (O (O o))))))
 ·exact wd (K (λ p=>by
   simp(discharger:=omega)only[iff,neg,an,aN,aI,hz p.1];rfl)
   (cZ (iG (q:=λ(p:X×H T) u=>v9 (L u (e p.1 y)) T.q) (wi (aD λ h=>v6 (O (O (V h))) (a6 (au (V (O (V h)))) (O h)))) wm) (gT (q:=λ(p:X×H T) u=>v9 (L u (e p.1 y)) T.q) (wi (aD λ h=>v6 (O (O (V h))) (a6 (au (V (O (V h)))) (O h))))
    (V wm) (O wm))))
 ·refine wd (K (λ p=>by
   simp(discharger:=omega)only[iff,an,aX,aN,aI,hz p.1];rfl)
   (cZ ?_ ?_))
  ·exact po wm (aD λ o=>
    let S0:=Σ _:X×H T,H T×H T;
    a3 (B:=λ(s:S0) u=>v8 λ v=>vW (L v (e s.1.1 y)) (an (S (S (S (e s.1.1) (m+1) s.1.2) (m+2) u) (m+3) v) (eT (m+1) (m+2) (m+3))))
     (λ s:S0=>s.2.1) (V (O o))
     (a3 (B:=λ(s:S0) v=>an (S (S (S (e s.1.1) (m+1) s.1.2) (m+2) s.2.1) (m+3) v) (eT (m+1) (m+2) (m+3))) (λ s:S0=>s.2.2) (V (O (O o))) (jz (m+1) (m+2) (m+3)
      (K (λ _=>by simp(discharger:=omega)only[aN,aI]) (O (O (O o)))))))
  ·exact e_ wm (aD λ o=>e_ (O (O o)) (aD λ l=>a6 (au (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI])
     (jW (m+1) (m+2) (m+3) (O (O l)))))
     (gG (V (O (V l))) (V (O l)))))
 ·have qZ:N (λ p:(X×H T)×H T=>vW (Y p.1.1) (vW (aC p.1.2 p.2) (v8 λ u=>v8 λ v=>vW (aC (e p.1.1 y) (a_ u v)) (v9 (L p.1.2 u) (L p.1.2 v))))) (λ p=>v8 λ u=>v8 λ v=>vW (aC (e p.1.1 y) (a_ u v)) (v9 (L p.2 u) (L p.2 v))):=wb (O wm) (wb wm (bU (·.1.2) (bU (·.2) (vX (V wm) (wi (aD λ l=>a6 (V (O (V (V (V l))))) (v6 (O (O (V l))) (a6 (au (V (O (V (V (V l)))))) (O l)))))))))
  refine wd (K (λ p=>by
   simp(discharger:=omega)only[iff,an,aN,aI,hz p.1];rfl) (cZ ?_ ?_))
  ·refine aD λ jx=>?_
   have E:=iG (q:=λ(p:X×H T) w=>v8 λ u=>v8 λ v=>vW (aC (e p.1 y) (a_ u v)) (v9 (L w u) (L w v))) (aD λ h=>v5 (vX (V (V h)) (O h)) (vZ (λ q:((X×H T)×H T)×H T=>((q.1.1.1,q.1.2),q.2)) qZ)) (O jx);exact vX (V E) (wb (O E) (wb wm (aD λ l=>bU (·.1.2) (bU (·.2) (vX (jz y (m+2) (m+3) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (V (O l)))) (O (O l)))))))
  ·exact gT (q:=λ(p:X×H T) w=>v8 λ u=>v8 λ v=>vW (aC (e p.1 y) (a_ u v)) (v9 (L w u) (L w v)))
    (aD λ h=>v5 (vX (V (V h)) (O h)) (vZ (λ q:((X×H T)×H T)×H T=>((q.1.1.1,q.1.2),q.2)) qZ))
    (V wm)
    (wb (O wm) (wb wm (aD λ l=>bU (·.1.2) (bU (·.2)
     (vX (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI])
      (jW y (m+2) (m+3) (V (O l))))
      (O (O l)))))))
 ·refine wd (K (λ p=>by
   simp(discharger:=omega)only[iff,an,aX,aN,aI,hz p.1];rfl)
   (cZ ?_ ?_))
  ·refine a9 wm (aD λ o=>
    let S0:=Σ p:X×H T,ah (vI (e p.1 y));
    a3 (B:=λ(s:S0) t=>wa λ u=>vW (v9 (L u s.1.2) (an (S (S (S (e s.1.1) (m+1) s.1.2) (m+4) t) (m+2) u) (hasPairF x (m+4) (m+2)))) (v9 (an (S (S (S (e s.1.1) (m+1) s.1.2) (m+4) t) (m+2) u) (hasPairF x (m+4) (m+2))) (L u s.1.2)))
     (λ s:S0=>vF (e s.1.1 y) s.2.1)
     (e9 (X:=S0) (y:=λ s=>e s.1.1 y) (·.2.1) (V (O o)))
     (wd (cZ ?_ ?_)))
   ·exact aD λ h=>cm x (m+4) (m+2)
     (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI])
      (pX (aQ (O (O (V h))) (O h))))
   ·exact aD λ h=>aQ (au (O (O (V h))))
     (ro (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI])
      (cW x (m+4) (m+2) (O h))))
  ·refine e_ wm (aD λ o=>a9 (V (O o)) (aD λ l=>?_))
   refine bo (X:=Σ s:Σ _:X×H T,H T,ah (vI (e s.1.1 y))) (y:=λ r=>bO 6 (e r.1.1.1 x) (e r.1.1.1 y)) (·.2.1) (V (O l)) (fF ?_ ?_)
   ·refine aD λ h=>?_
    let Q6:=(Σ s:Σ _:X×H T,H T,ah (vI (e s.1.1 y)))×H T;
    have qY:=V (bK (λ q:Q6=>q.2) (O (O (V (V h)))));exact ro (a6 (bE (O (O (V h))) (aq _)) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (cW (e:=λ q:Q6=>S (S (S (e q.1.1.1.1) (m+1) q.1.1.1.2) (m+4) q.1.1.2) (m+2) q.2) x (m+4) (m+2) (v6 qY (O h)))))
   ·refine aD λ h=>?_
    let Q6:=(Σ s:Σ _:X×H T,H T,ah (vI (e s.1.1 y)))×H T;
    have qY:=O (bK (λ q:Q6=>q.2) (O (O (V (V h)))));exact v6 qY (cm (e:=λ q:Q6=>S (S (S (e q.1.1.1.1) (m+1) q.1.1.1.2) (m+4) q.1.1.2) (m+2) q.2) x (m+4) (m+2) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (a6 (bE (au (O (O (V h)))) (aq _)) (pX (O h)))))
 ·exact wd (K (λ p=>by
   simp(discharger:=omega)only[iff,an,aN,aI,hz p.1];rfl)
   (cZ (wb (td wm) (aD λ o=>bU (B:=λ(s:Σ _:X×H T,H T) u=>an (S (S (e s.1.1) (m+1) s.1.2) (m+3) u) (hasPairF x (m+1) (m+3))) (·.2) (cm x (m+1) (m+3)
    (K (λ _=>by simp(discharger:=omega)only[aN,aI]) (O o)))))
    (T.exE (A:=λ(p:X×H T) u=>an (S (S (e p.1) (m+1) p.2) (m+3) u) (hasPairF x (m+1) (m+3))) wm (aD λ o=>pW (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl)
      (cW x (m+1) (m+3) (O o)))))))
 ·exact wd (K (λ p=>by
   simp(discharger:=omega)only[iff,an,aN,aI,hz p.1];rfl)
   (cZ (wb (nB wm) (aD λ o=>bU (B:=λ(s:Σ _:X×H T,H T) u=>an (S (S (e s.1.1) (m+1) s.1.2) (m+2) u) (hasPairF x (m+2) (m+1))) (·.2) (cm x (m+2) (m+1)
    (K (λ _=>by simp(discharger:=omega)only[aN,aI]) (O o)))))
    (T.exE (A:=λ(p:X×H T) u=>an (S (S (e p.1) (m+1) p.2) (m+2) u) (hasPairF x (m+2) (m+1))) wm (aD λ o=>kk (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl)
      (cW x (m+2) (m+1) (O o)))))))
 ·exact wd (K (λ p=>by simp(discharger:=omega)only[iff,an,aN,aI,hz p.1];rfl) (zX x y m xm ym true))
 ·exact wd (K (λ p=>by simp(discharger:=omega)only[iff,an,aN,aI,hz p.1];rfl) (zX x y m xm ym false))
 ·exact wd (K (λ p=>by simp(discharger:=omega)only[iff,an,aX,aN,aI,hz p.1];rfl) (zY x y m xm ym aC))
 ·exact wd (K (λ p=>by simp(discharger:=omega)only[iff,an,aX,aN,aI,hz p.1];rfl) (zY x y m xm ym L))
lemma qN(k:Fin 13){X:zb}{Y:X->T.c}{e:X->Nat->H T}(z x y:Nat)(h:N Y λ a=>an (e a) ((fundOpList z x y).getD k.1 bot))(G:z≠x)(J:z≠y):N Y (λ a=>aC (e a z) (bO k.1 (e a x) (e a y))):=by
 have qn:=oD (T:=T) k z x y (Y:=Y) (e:=λ a=>S (e a) z (bO k.1 (e a x) (e a y))) (λ _=>by rw[bl,aV _ _ _ _ G.symm,aV _ _ _ _ J.symm])
 have qS:∀(k':Fin 13)(e1:Nat->H T)(w:H T),∃l:vS,(fundOpList z x y).getD k'.1 bot=all (max (max z x) y+1) (iff (mem (max (max z x) y+1) z) l)/\
  ¬l.HasFree z:=λ⟨k',hk'⟩ _ _=>by
  have jx:k'=0\/k'=1\/k'=2\/k'=3\/k'=4\/k'=5\/k'=6\/k'=7 \/
   k'=8\/k'=9\/k'=10\/k'=11\/k'=12:=by omega
  rcases jx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
   refine⟨_,rfl,λ qk=>?_⟩ <;>
   (simp+zetaDelta [HasFree,bAll,bEx,neg,iff,isKPairF,isKTripleF,isSingletonF,isUPairF,hasPairF]at qk;omega)
 rcases qS k (λ _=>ci T) (ci T)with⟨l,D,qY⟩;have o:z≠max (max z x) y+1:=by omega
 have qZ:N (λ p:X×H T=>Y p.1) (λ p=>eA T (L p.2 (e p.1 z)) (an (S (e p.1) (max (max z x) y+1) p.2) l)):=K (λ _=>by dsimp only[iff,an,eA];rw[bl,aV _ _ _ _ o]) (bK (λ p:X×H T=>p.2) (vZ (λ p:X×H T=>p.1) (K (λ a=>ay (an (e a)) D) h)))
 have U:N (λ p:X×H T=>Y p.1) (λ p=>eA T (L p.2 (bO k.1 (e p.1 x) (e p.1 y))) (an (S (e p.1) (max (max z x) y+1) p.2) l)):=
  K (λ p=>by
   have hr:an (S (S (e p.1) z (bO k.1 (e p.1 x) (e p.1 y))) (max (max z x) y+1) p.2) l=an (S (e p.1) (max (max z x) y+1) p.2) l :=
    bq λ v hv=>by
     by_cases E:v=max (max z x) y+1
     ·subst E;rw[bl,bl]
     ·rw[aV _ _ _ _ E,aV _ _ _ _ E,aV _ _ _ _ λ h=>qY (by rwa[←h])]
   dsimp only[iff,an,eA];rw[bl,aV _ _ _ _ o,bl,hr])
   (bK (λ p:X×H T=>p.2) (vZ (λ p:X×H T=>p.1) (K (λ a=>ay (an _) D) qn)))
 exact fF (v6 (O (tL U)) (v6 (V (tL qZ)) wm)) (v6 (O (tL qZ)) (v6 (V (tL U)) wm))
def jA{T:TV}(b:H T):H T :=
 let b':=ee b;
 ji b' (H.mk (Fin 13×vI b'×vI b') (λ t=>vW (vY t.1.1) (vW (vM b' t.2.1) (vM b' t.2.2))) λ t=>bO t.1.1 (vF b' t.2.1) (vF b' t.2.2))
def ch{T:TV}(b:H T):Nat->H T
 |0=>b
 |n+1=>jA (ch b n)
def bb{T:TV}(b:H T):H T:=H.mk (Σ n:Nat,vI (ch b n)) (λ s=>vW (vY s.1) (vM (ch b s.1) s.2)) (λ s=>vF (ch b s.1) s.2)
lemma tM{X:zb}{Y:X->T.c}{e:X->Nat->H T}:∀(h:vR vS){kv:X->Nat},(∀ a,kv a<h.length)-> N Y (λ a=>vY (kv a))-> N Y (λ a=>an (e a) (h.getD (kv a) bot))-> N Y (λ a=>an (e a) (disjList h))
 |[],_,hk,_,_=>iv λ a _ _=>bY _ (hk a)
 |[p],kv,hk,_,hp=>K (λ a=>by
  have o:kv a=0:=by have:=hk a;simp only[List.length_cons,List.length_nil]at this;omega
  rw[o];rfl) hp
 |p::q::h,kv,hk,hkN,hp=>hE hkN (aS 0)
  (fi (K (λ s=>by rw[s.2];rfl) (vZ Subtype.val hp)))
  (eI (tM (q::h) (kv:=λ s=>kv s.1-1) (λ s=>by have l:=hk s.1;have h2:=s.2;simp only[List.length_cons]at l ⊢;omega)
   (bB Nat.pred pred.to_comp (vZ Subtype.val hkN))
   (K (λ s=>by
    obtain⟨m,D⟩:∃m,kv s.1=m+1:=⟨kv s.1-1,by have:=s.2;omega⟩
    rw[D];rfl) (vZ Subtype.val hp))))
lemma tN{X:zb}{Y B:X->T.c}{e:X->Nat->H T}:∀(l:vR vS),N Y (λ a=>an (e a) (disjList l))-> N (λ s:Σ _:X,ah (Fin l.length)=>vW (Y s.1) (vW (vY s.2.1.1) (an (e s.1) (l.getD s.2.1.1 bot)))) (λ s=>B s.1)->N Y B
 |[],h,_=>qL h
 |[_],h,hB=>v5 (vX (T.h Y) (vX (aS 0) h))
  (vZ (λ a=>(⟨a,bp ⟨0,gy 0⟩⟩:Σ _:X,ah (Fin 1))) hB)
 |p::q::l,h,hB=>wg h
  (v5 (vX wn (vX (aS 0) wm)) (vZ (λ a=>(⟨a,bp ⟨0,gy _⟩⟩:Σ _:X,ah (Fin (p::q::l).length))) hB))
  (tN (q::l) wm (aD λ o=>v5 (vX (V (V o)) (vX (bB Nat.succ succ.to_comp (V (O o))) (O (O o)))) (vZ (λ s:Σ _:X,ah (Fin (q::l).length)=>(⟨s.1,bp ⟨s.2.1.1+1,oZ s.2.1.2⟩⟩:Σ _:X,ah (Fin (p::q::l).length))) hB)))
lemma qO(k:Fin 13){X:zb}{Y:X->T.c}{x x' y y':X->H T}(G:N Y λ a=>aC (x a) (x' a))(jx:N Y λ a=>aC (y a) (y' a)):N Y (λ a=>aC (bO k.1 (x a) (y a)) (bO k.1 (x' a) (y' a))):=by
 let e0:X->Nat->H T:=λ a v=>if v=0 then bO k.1 (x a) (y a)else if v=1 then x a else y a;let o:X->Nat->H T:=λ a=>S (e0 a) 1 (x' a);
 have E:=oD (T:=T) k 0 1 2 (Y:=Y) (e:=e0) (λ _=>rfl)
 have D:N Y (λ a=>an (o a) ((fundOpList 0 1 2).getD k.1 bot)):=dB ((fundOpList 0 1 2).getD k.1 bot) 1 G
   (K (λ a=>bq λ v _=>by
    dsimp only[e0,S];by_cases l:v=1
    ·subst l;simp
    ·simp[l]) E)
 have J:N Y (λ a=>an (S (o a) 2 (y' a)) ((fundOpList 0 1 2).getD k.1 bot)):=dB ((fundOpList 0 1 2).getD k.1 bot) 2 jx
   (K (λ a=>bq λ v _=>by
    dsimp only[o,e0,S];by_cases h:v=2
    ·subst h;simp
    ·simp[h]) D)
 exact K (λ _=>by dsimp only[o,e0,S];simp) (qN k 0 1 2 J (by omega) (by omega))
lemma pY{X:zb}{Y:X->T.c}{e:X->Nat->H T}(d b:Nat)(j:N Y λ a=>aC (e a d) (jA (e a b))):N Y (λ a=>an (e a) (isStepDF d b)):=by
 refine bU (λ a=>ee (e a b)) (vX (iM (max d b+1) b (K (λ _=>by rw[bl,aV _ _ _ _ (by omega)]) (aq _))) (wd (K (λ _=>by simp(discharger:=omega)only[iff,an,aN,aI];rfl) (cZ ?_ ?_))))
 ·refine wg (kU (aQ (tL j) wm)) (fi wm) (eI ?_)
  refine a9 wm (aD λ G=>?_);let R0:=Σ p:X×H T,ah (Fin 13×vI (ee (e p.1 b))×vI (ee (e p.1 b)));
  have h:=V (V (O G));have jx:=e9 (X:=R0) (y:=λ s=>ee (e s.1.1 b)) (·.2.1.2.1) (V (O (V (O G))));have qn:=e9 (X:=R0) (y:=λ s=>ee (e s.1.1 b)) (·.2.1.2.2) (O (O (V (O G))));let D:=disjList (fundOpList (max d b+2) (max d b+3) (max d b+4));
  refine K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega),bl]) (a3 (B:=λ(s:R0) u=>an (S (S (S (e s.1.1) (max d b+1) (ee (e s.1.1 b))) (max d b+2) s.1.2) (max d b+3) u) (bEx (max d b+4) (max d b+1) D)) (λ s:R0=>vF (ee (e s.1.1 b)) s.2.1.2.1) jx (K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl]) (a3 (B:=λ(s:R0) v=>an (S (S (S (S (e s.1.1) (max d b+1) (ee (e s.1.1 b))) (max d b+2) s.1.2) (max d b+3) (vF (ee (e s.1.1 b)) s.2.1.2.1)) (max d b+4) v) D) (λ s:R0=>vF (ee (e s.1.1 b)) s.2.1.2.2) qn ?_)))
  have a0:∀(e0:Nat->H T)(J qY qZ:H T),S (S (S e0 (max d b+3) qY) (max d b+4) qZ) (max d b+2) J=S (S (S e0 (max d b+2) J) (max d b+3) qY) (max d b+4) qZ :=
   λ e0 J qY qZ=>funext λ v=>by simp only[S];split_ifs<;>first|rfl|omega
  refine K (λ s:R0=>ay (λ g=>an g D) (a0 _ _ _ _)) (dB (e:=λ s:R0=>S (S (S (e s.1.1) (max d b+1) (ee (e s.1.1 b))) (max d b+3) (vF (ee (e s.1.1 b)) s.2.1.2.1)) (max d b+4) (vF (ee (e s.1.1 b)) s.2.1.2.2)) D (max d b+2) (au (O (O G))) (tM (fundOpList (max d b+2) (max d b+3) (max d b+4)) (kv:=λ s:R0=>s.2.1.1.1) (λ s:R0=>by simp[fundOpList]) h ?_))
  have qS:∀m:Nat,m<=13->∀{β:zb}{Δ:β->T.c}{f:β->Nat->H T}{kv:β->Fin 13},(∀ i,(kv i).1<m)-> N Δ (λ i=>vY (kv i).1)->(∀ i,f i (max d b+2)=bO (kv i).1 (f i (max d b+3)) (f i (max d b+4)))-> N Δ (λ i=>an (f i)
    ((fundOpList (max d b+2) (max d b+3) (max d b+4)).getD (kv i).1 bot)):=by
   intro m;induction m with
   |zero=>intro _ _ _ _ _ hlt _ _;exact iv λ i _ _=>bY _ (hlt i)
   |succ m ih=>
    intro l β Δ f kv hlt hk' hf'
    exact hE hk' (aS m) (K (λ u=>by rw[u.2]) (oD ⟨m,cT (bN m) l⟩
      _ _ _ λ u=>by have hu:=hf' u.1;rwa[u.2]at hu))
     (ih (Nat.le_of_lt l) (λ u=>by have:=hlt u.1;have:=u.2;omega)
      (vZ Subtype.val hk') λ u=>hf' u.1)
  exact qS 13 le_rfl (f:=λ s:R0=>S (S (S (S (e s.1.1) (max d b+1) (ee (e s.1.1 b))) (max d b+3) (vF (ee (e s.1.1 b)) s.2.1.2.1)) (max d b+4) (vF (ee (e s.1.1 b)) s.2.1.2.2)) (max d b+2) (vF (H.mk (Fin 13×vI (ee (e s.1.1 b))×vI (ee (e s.1.1 b))) (λ t=>vW (vY t.1.1) (vW (vM _ t.2.1) (vM _ t.2.2))) λ t=>bO t.1.1 (vF _ t.2.1) (vF _ t.2.2)) s.2.1)) (kv:=λ s:R0=>s.2.1.1) (λ s:R0=>s.2.1.1.2) h (λ _=>by simp(discharger:=omega)only[aN,aI])
 ·refine aQ (au (tL j)) (wg wm (fD wm) ?_)
  refine e_ (K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega),bl]) wm)
   (aD λ s1=>e_ (K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega),
    aV _ _ _ _ (by omega),bl]) (O (O s1))) (aD λ E=>?_))
  refine a9 (V (O (V E))) (a9 (tL (V (O E))) (aD λ s3=>?_));refine tN (fundOpList _ _ _) (O (O (V (V s3)))) (aD λ o=>?_)
  have qS:∀m:Nat,m<=13->∀{β:zb}{Δ:β->T.c}{f:β->Nat->H T}{kv:β->Nat},(∀ i,kv i<m)-> N Δ (λ i=>vY (kv i))-> N Δ (λ i=>an (f i) ((fundOpList (max d b+2) (max d b+3) (max d b+4)).getD (kv i) bot))-> N Δ (λ i=>aC (f i (max d b+2))
    (bO (kv i) (f i (max d b+3)) (f i (max d b+4)))):=by
   intro m;induction m with
   |zero=>intro _ _ _ _ _ hlt _ _;exact iv λ i _ _=>bY _ (hlt i)
   |succ m ih=>
    intro l β Δ f kv hlt hk' hf';exact hE hk' (aS m) (K (λ u=>by rw[u.2]) (qN ⟨m,cT (bN m) l⟩ _ _ _ (K (λ u=>by dsimp only;rw[u.2]) (vZ Subtype.val hf')) (by omega) (by omega))) (ih (Nat.le_of_lt l) (λ u=>by have:=hlt u.1;have:=u.2;omega) (vZ Subtype.val hk') (vZ Subtype.val hf'))
  let S4:=Σ r:Σ q:Σ E:Σ _:Σ _:X×H T,H T,H T,ah (vI (ee (e E.1.1.1 b))),ah (vI (ee (e q.1.1.1.1 b))),ah (Fin (fundOpList (max d b+2) (max d b+3) (max d b+4)).length);have h:=V (O o);have U:N (iN o) (λ s:S4=>aC s.1.1.1.1.1.2 (bO s.2.1.1 s.1.1.1.1.2 s.1.1.1.2)):=K (λ _=>by simp(discharger:=omega)only[aN,aI]) (qS 13 le_rfl (f:=λ s:S4=>S (S (S (S (e s.1.1.1.1.1.1) (max d b+1) (ee (e s.1.1.1.1.1.1 b))) (max d b+2) s.1.1.1.1.1.2) (max d b+3) s.1.1.1.1.2) (max d b+4) s.1.1.1.2) (kv:=λ s:S4=>s.2.1.1) (λ s:S4=>by simp[fundOpList]) h (O (O o)))
  have qk:∀m:Nat,m<=13->∀{β:zb}{Δ:β->T.c}{x1 x2 y1 y2:β->H T}{kv:β->Nat},(∀ i,kv i<m)-> N Δ (λ i=>vY (kv i))-> N Δ (λ i=>aC (x1 i) (x2 i))->N Δ (λ i=>aC (y1 i) (y2 i))->
   N Δ (λ i=>aC (bO (kv i) (x1 i) (y1 i)) (bO (kv i) (x2 i) (y2 i))):=by
   intro m;induction m with
   |zero=>intro _ _ _ _ _ _ _ _ hlt _ _ _;exact iv λ i _ _=>bY _ (hlt i)
   |succ m ih=>
    intro l β Δ x1 x2 y1 y2 kv hlt hk' hx' hy';exact hE hk' (aS m) (K (λ u=>by rw[u.2]) (qO ⟨m,cT (bN m) l⟩ (vZ Subtype.val hx') (vZ Subtype.val hy'))) (ih (Nat.le_of_lt l) (λ u=>by have:=hlt u.1;have:=u.2;omega) (vZ Subtype.val hk') (vZ Subtype.val hx') (vZ Subtype.val hy'))
  have a1:=qk 13 le_rfl (x1:=λ s:S4=>s.1.1.1.1.2) (x2:=λ s:S4=>vF (ee (e s.1.1.1.1.1.1 b)) s.1.1.2.1) (y1:=λ s:S4=>s.1.1.1.2) (y2:=λ s:S4=>vF (ee (e s.1.1.1.1.1.1 b)) s.1.2.1) (kv:=λ s:S4=>s.2.1.1) (λ _=>by simp[fundOpList]) h (O (O (V (V o)))) (O (O (V o)));exact f9 (bo (X:=S4) (y:=λ s=>H.mk (Fin 13×vI (ee (e s.1.1.1.1.1.1 b))× vI (ee (e s.1.1.1.1.1.1 b))) (λ t=>vW (vY t.1.1) (vW (vM _ t.2.1) (vM _ t.2.2))) λ t=>bO t.1.1 (vF _ t.2.1) (vF _ t.2.2)) (λ s=>(⟨s.2.1.1,by simp[fundOpList]⟩,s.1.1.2.1,s.1.2.1)) (vX h (vX (V (O (V (V o)))) (V (O (V o))))) (aK U a1))
lemma sr{X:zb}{Y:X->T.c}{e:X->Nat->H T}(d b:Nat)(h:N Y λ a=>an (e a) (isStepDF d b))(E:d≠b):N Y (λ a=>aC (e a d) (jA (e a b))):=by
 let m:=max d b;
 let o:=bF (.mem (m+2) (m+1)) (.bEx (m+3) (m+1) (.bEx (m+4) (m+1) (disjList (fundOpList (m+2) (m+3) (m+4)))))
 have sw:∀(g:Nat->H T) u w,S (S g (m+1) u) (m+2) w=S (S g (m+2) w) (m+1) u:=λ g _ _=>rn g (by omega) _ _;refine wb h (aD λ qZ=>wb (pY d b (Y:=iN qZ) (e:=λ s=>S (e s.1) d (jA (e s.1 b))) (K (λ _=>by rw[bl,aV _ _ _ _ E.symm]) (aq _))) (aD λ D=>?_))
 have jx:=aK (v5 (V D) (vZ (zR:(Σ _:Σ _:X,H T,H T)->Σ _:X,H T) (K (λ _=>by rw[bl,aV _ _ _ _ (by omega)]) (mD (m+1) b (V (O qZ)))))) (au (K (λ _=>by rw[bl,aV _ _ _ _ (by omega),aV _ _ _ _ E.symm]) (mD (m+1) b (V (O D)))))
 have qk:¬o.HasFree d:=by
  rintro(h0|⟨_,h0|⟨_,h0|h0⟩⟩)<;>try (simp[HasFree]at h0;omega)
  have dl:∀l:vR vS,(∀q∈l,¬q.HasFree d)->¬(disjList l).HasFree d:=λ l=>by
   induction l with
   |nil=>exact λ _ J=>J
   |cons q rs ih=>cases rs with
    |nil=>exact λ qS J=>qS q cu J
    |cons r rs=>exact λ qS J=>J.elim (qS q cu) (ih λ u hu=>qS u (b9 q hu))
  refine dl _ (λ q qn hf=>?_) h0;simp only[fundOpList,List.mem_cons,List.not_mem_nil,or_false]at qn
  rcases qn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
   (simp+zetaDelta [HasFree,iff,bAll,bEx,neg,isKPairF,isKTripleF,isSingletonF,isUPairF,hasPairF]at hf;omega)
 have tr:∀{u1 u2:(Σ _:Σ _:X,H T,H T)->H T},N (iN D) (λ p=>aC (u1 p) (u2 p))-> N (λ p:_×H T=>vW (iN D p.1) (an (S (S (e p.1.1.1) (m+1) (u1 p.1)) (m+2) p.2) o)) (λ p=>an (S (S (e p.1.1.1) (m+1) (u2 p.1)) (m+2) p.2) o):=λ U=>K (λ _=>(ay (an · o) (sw _ _ _)).symm) (dB o (m+1) (v5 wn (vZ zS U)) (K (λ _=>ay (an · o) (sw _ _ _)) wm));have G:N (λ p:_×H T=>iN D p.1) (λ p=>eA T (L p.2 (e p.1.1.1 d)) (an (S (S (e p.1.1.1) (m+1) p.1.1.2) (m+2) p.2) o)):=K (λ _=>by simp+zetaDelta(discharger:=omega)only[iff,an,eA,aN,aI]) (bK zT (v5 (vZ zS (V D)) (vZ (λ p:(Σ _:Σ _:X,H T,H T)×H T=>p.1.1) (O (O qZ)))))
 have qY:N (λ p:_×H T=>iN D p.1) (λ p=>eA T (L p.2 (jA (e p.1.1.1 b))) (an (S (S (e p.1.1.1) (m+1) p.1.2) (m+2) p.2) o)):=
  K (λ p=>by
   have hr:an (S (S (S (e p.1.1.1) d (jA (e p.1.1.1 b))) (m+1) p.1.2) (m+2) p.2) o=an (S (S (e p.1.1.1) (m+1) p.1.2) (m+2) p.2) o :=
    bq λ v hv=>by
     by_cases G:v=m+2;· simp[G]
     by_cases qY:v=m+1;· simp[qY,S]
     simp[S,G,qY,show v≠d from λ U=>qk (U▸hv)]
   dsimp only[iff,eA];change vW (v9 (L _ _) _) (v9 _ (L _ _))=_
   rw[hr];simp+zetaDelta(discharger:=omega)only[aN,aI])
   (bK zT (vZ zS (O (O D))))
 exact fF (v6 (O (tL qY)) (v5 (vX wn (v6 (V (tL G)) wm)) (tr jx))) (v6 (O (tL G)) (v5 (vX wn (v6 (V (tL qY)) wm)) (tr (au jx))))
lemma oV{X:zb}{Y:X->T.c}{b h:X->H T}(l:N Y λ a=>aC (b a) (h a)):N Y (λ a=>aC (jA (b a)) (jA (h a))):=sr 0 1 (dB (isStepDF 0 1) 1 l (pY (e:=λ a=>S (λ _=>jA (b a)) 1 (b a)) 0 1 (aq _))) (by omega)
lemma su{X:zb}{Y:X->T.c}{e:X->Nat->H T}(d b:Nat)(U:N Y λ a=>aC (e a d) (bb (e a b))):N Y (λ a=>an (e a) (isDefF d b)):=by
 let m:=max d b;
 refine bU (λ _=>bR T) (vX (tu _ (K (λ _=>ay (λ z=>aC z (bR T)) (bl _ _ _).symm) (aq _))) (bU (λ a=>dM T (ch (e a b))) (vX (nz (m+2) (m+1) (K (λ _=>by rw[bl]) (aq _)) (K (λ _=>by rw[aV _ _ _ _ (by omega),bl]) (aq _))) (vX ?_ (vX ?_ ?_)))))
 ·refine jI [m+3] (by simp;omega) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (wi ?_)
  refine fz (Q:=λ s=>s.2.1.1.getD 0 0=0) (λ s p hs=>by
   have qn:=(wp hs).2;rcases eqs:s.2.1 with⟨_|⟨n,_|_⟩,hl⟩<;>simp at hl
   simp;rw[eqs]at qn
   exact bL (by simpa +zetaDelta(discharger:=omega) [df,ai]using mF qn)) ?_
  exact cm (m+2) (m+3) b (K (λ s=>by
   have qZ:=s.2;rcases eqs:s.1.2.1 with⟨_|⟨n,_|_⟩,hl⟩<;>simp[eqs]at hl qZ
   subst qZ;simp+zetaDelta(discharger:=omega) [df,ch])
   (cX (g:=λ s=>ch (e s.1.1 b)) (n:=λ _=>0) (aS 0)))
 ·refine jI [m+3,m+4] (by simp;omega) (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI])
   (wd (wd (wi (aD λ o=>?_))))
  have J:∀(e0:Nat->H T)(l:vR Nat)(u v:H T),S (S (df (S (S e0 (m+1) (bR T)) (m+2) (dM T (ch (e0 b))))
    [m+3,m+4] l) (m+5) u) (m+6) v (m+2)=dM T (ch (e0 b)):=λ e0 l u v=>by
   rw[aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),
    qM _ _ _ (by simp only[List.mem_cons,List.not_mem_nil,or_false];omega),bl]
  let Qs:=((Σ _:X,ah {l:vR Nat // l.length=2})×H T)×H T;
  have p1:N (iN o) (λ q:Qs=>L (a_ (df (S (S (e q.1.1.1) (m+1) (bR T)) (m+2) (dM T (ch (e q.1.1.1 b)))) [m+3,m+4] q.1.1.2.1.1 (m+3)) q.1.2) (dM T (ch (e q.1.1.1 b)))):=
   K (λ _=>by rw[aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),
    aV _ _ _ _ (by omega),bl,J])
    (cW (m+2) (m+3) (m+5) (V (O (O o))))
  have p2:N (iN o) (λ q:Qs=>L (a_ (df (S (S (e q.1.1.1) (m+1) (bR T)) (m+2) (dM T (ch (e q.1.1.1 b)))) [m+3,m+4] q.1.1.2.1.1 (m+4)) q.2) (dM T (ch (e q.1.1.1 b)))):=K (λ _=>by rw[aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl,J]) (cW (m+2) (m+4) (m+6) (O (O (O o))));refine a9 p1 (aD λ r1=>a9 (v5 (V r1) (vZ zR p2)) (aD λ h=>?_));have i1:=bM (O (O (V h)));have i2:=bM (O (O h))
  let R0:=Σ _:Σ _:Qs,ah Nat,ah Nat;
  refine fz (X:=R0) (Q:=λ r:R0=>r.2.1=r.1.2.1+1) (λ r p qS=>by
   have⟨ha1,_⟩:=wp qS;have⟨hg,_⟩:=wp ha1;have D:=lh (wp (wp hg).2).1;have E:=v_ (V i1) r p qS;have jx:=v_ (V i2) r p qS;rcases eqs:r.1.1.1.1.2.1 with⟨_|⟨n,_|⟨sv,_|_⟩⟩,hl⟩<;>simp at hl
   rw[eqs]at D E jx;have esv:sv=n+1:=bL (by simpa +zetaDelta(discharger:=omega) [df,ai]using D);have e1:n=(r.1.2.1:Nat):=bL (by simpa +zetaDelta(discharger:=omega) [df]using E);have e2:sv=(r.2.1:Nat):=bL (by simpa +zetaDelta(discharger:=omega) [df]using jx)
   omega) ?_
  exact pY (m+6) (m+5) (K (λ _=>by rw[bl,aV _ _ _ _ (by omega),bl]) (aK (vZ Subtype.val (O i2)) (K (λ u=>by rw[u.2];rfl) (oV (au (vZ Subtype.val (O i1)))))))
 ·refine wd (K (λ _=>by
   simp(discharger:=omega)only[iff,an,aN,aI];rfl)
   (cZ ?_ ?_))
  ·refine a9 (aQ (tL U) wm) (aD λ qY=>?_)
   have G:=V (V (O qY));let S0:=Σ p:X×H T,ah (vI (bb (e p.1 b)));
   exact K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl]) (a3 (d:=λ _:S0=>bR T) (B:=λ(s:S0) nv=>an (S (S (S (S (e s.1.1) (m+1) (bR T)) (m+2) (dM T (ch (e s.1.1 b)))) (m+7) s.1.2) (m+3) nv) (ex (m+5) ((hasPairF (m+2) (m+3) (m+5)).and (mem (m+7) (m+5))))) (λ s:S0=>ai T s.2.1.1) (a8 G) (bU (λ s:S0=>ch (e s.1.1 b) s.2.1.1) (vX (cm (m+2) (m+3) (m+5) (K (λ _=>by simp(discharger:=omega)only[aN,aI]) (cX (g:=λ s:S0=>ch (e s.1.1 b)) G))) (K (λ _=>by simp(discharger:=omega)only[an,aN,aI]) (bo (y:=λ s:S0=>ch (e s.1.1 b) s.2.1.1) (λ s:S0=>s.2.1.2) (O (V (O qY))) (O (O qY)))))))
  ·refine e_ (K (λ _=>by
    rw[aX (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl])
    wm) (aD λ qY=>wb (O (O qY)) (aD λ o=>?_))
   refine a9 (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (cW (m+2) (m+3) (m+5) (V (O o)))) (aD λ qk=>?_)
   refine a9 (aQ (O (bM (O (O qk)))) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[an,aN,aI];rfl) (O (O (V qk))))) (aD λ h=>?_)
   let R5:=Σ k:Σ _:Σ _:Σ _:X×H T,H T,H T,ah Nat,ah (vI (ch (e k.1.1.1.1 b) k.2.1))
   exact aQ (au (v5 (V (V (V (V (V h))))) (vZ (λ r:R5=>r.1.1.1.1.1) U))) (bo (X:=R5) (y:=λ r=>bb (e r.1.1.1.1.1 b)) (λ r=>⟨r.1.2.1,r.2.1⟩) (vX (V (O (V h))) (V (O h))) (O (O h)))
lemma sy{X:zb}{Y:X->T.c}{e:X->Nat->H T}(d b:Nat)(h:N Y λ a=>an (e a) (isDefF d b)):N Y (λ a=>aC (e a d) (bb (e a b))):=by
 let m:=max d b;let C:=Σ _:Σ _:X,H T,H T;
 refine wb h (wb (O wm) (aD λ qS=>?_))
 have qn:N (iN qS) (λ s:C=>aC s.1.2 (bR T)):=K (λ _=>ay (aC · _) (bl _ _ _)) (tw (m+1) (V (O (V qS))));have qZ:=V (O qS);have j:=O (O qS);have hU:=O (O j);have G:∀{β:zb}{Δ:β->T.c}(π:β->C){k:β->Nat},N Δ (λ i=>iN qS (π i))->N Δ (λ i=>vY (k i))->N Δ (λ i=>L (ai T (k i)) (π i).1.2):=λ{β Δ} π{k} hc f=>aQ (au (v5 hc (vZ π qn))) (a8 f)
 have J:N (λ p:C×ah Nat=>vW (iN qS p.1) (vY p.2.1)) (λ p=>v8 λ u=>vW (L (a_ (ai T p.2.1) u) p.1.2) (aC u (ch (e p.1.1.1 b) p.2.1))):=T.t (X:=C) (Y:=iN qS) (B:=λ p n=>v8 λ u=>vW (L (a_ (ai T n) u) p.2) (aC u (ch (e p.1.1 b) n))) (bU (λ s:C=>e s.1.1 b) (vX (K (λ _=>by dsimp only[m];simp(discharger:=omega)only[aN,aI];rfl) (cW (e:=λ s:C=>S (S (S (e s.1.1) (m+1) s.1.2) (m+2) s.2) (m+3) (ci T)) (m+2) (m+3) b (v6 (bX (d:=λ s:C=>s.1.2) (B:=λ s z=>an (S (S (S (e s.1.1) (m+1) s.1.2) (m+2) s.2) (m+3) z) (imp (aF (m+3)) (hasPairF (m+2) (m+3) b))) (λ _=>ci T) (K (λ _=>by rw[aM (by omega),aV _ _ _ _ (by omega),bl]) (V j)) (G id wo (aS 0))) (ia (e:=λ s:C=>S (S (S (e s.1.1) (m+1) s.1.2) (m+2) s.2) (m+3) (ci T)) (m+3) (K (λ _=>by rw[bl]) (aq _)))))) (aq _)))
  (wb (O wm) (aD λ r=>by
   let R:=Σ _:C×ah Nat,H T;have f:=V (O (V r));have M:=bB Nat.succ succ.to_comp f;
   refine wb (bX (X:=R) (d:=λ r=>r.1.1.1.2) (B:=λ r u=>an (S (S (S (e r.1.1.1.1) (m+1) r.1.1.1.2) (m+2) r.1.1.2) (max (m+2) (m+1)+2) u) (ex (max (m+2) (m+1)+3) (hasPairF (m+2) (max (m+2) (m+1)+2) (max (m+2) (m+1)+3)))) (λ r=>ai T (r.1.2.1+1)) (K (λ _=>by dsimp only[m];rw[aM (by omega),aV _ _ _ _ (by omega),bl]) (V (O (v5 (V (V r)) (vZ (λ r:R=>r.1.1) qZ))))) (G (λ r:R=>r.1.1) (V (V r)) M)) (aD λ q=>bU (B:=λ(q:Σ _:R,H T) u=>vW (L (a_ (ai T (q.1.1.2.1+1)) u) q.1.1.1.2) (aC u (ch (e q.1.1.1.1.1 b) (q.1.1.2.1+1)))) (·.2) ?_)
   have hC:=V (V (V q));have ps:=K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (cW (m+2) (max (m+2) (m+1)+2) (max (m+2) (m+1)+3) (O q));have a0:=bX (λ q=>ai T q.1.1.2.1) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aM];try simp+zetaDelta(discharger:=omega)only[aN,aI];try rfl) (v5 hC (vZ (λ q:Σ _:R,H T=>q.1.1.1) (V (O j))))) (G (k:=λ q=>q.1.1.2.1) (λ q:Σ _:R,H T=>q.1.1.1) hC (tL f));have a1:=bX (λ q=>ai T (q.1.1.2.1+1)) (K (λ _=>rfl) a0) (G (k:=λ q=>q.1.1.2.1+1) (λ q:Σ _:R,H T=>q.1.1.1) hC (tL M))
   exact vX ps (aK (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (sr (m+6) (m+5) (v6 (bK zV (bK (λ q:Σ _:R,H T=>q.1.2) a1)) (vX (iM (m+4) (m+3) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (aq _))) (vX (cm (m+2) (m+3) (m+5) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (V (O (V q))))) (cm (m+2) (m+4) (m+6) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) ps))))) (by omega))) (oV (O (O (V q)))))))
 refine fF ?_ ?_
 ·refine aD λ I=>?_
  have w:=V (K (λ _=>by simp(discharger:=omega)only[iff,an,aN,aI];rfl) (bK (λ q:C×H T=>q.2) (v5 (V I) (vZ zS hU))))
  refine e_ (d:=λ q:C×H T=>q.1.1.2) (B:=λ(q:C×H T) n=>an (S (S (S (S (e q.1.1.1) (m+1) q.1.1.2) (m+2) q.1.2) (m+7) q.2) (m+3) n) (ex (m+5) ((hasPairF (m+2) (m+3) (m+5)).and (mem (m+7) (m+5)))))
   (K (λ _=>by dsimp only[m];rw[aX (by omega),
    aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl])
    (v6 w (O I))) (aD λ s1=>wb (O (O s1)) (aD λ A=>?_))
  refine a9 (aQ (v5 (V (V (V A))) (vZ (λ s:Σ _:Σ _:C×H T,H T,H T=>s.1.1.1) qn)) (V (O (V A)))) (aD λ x=>?_);have o:=V (O x);refine wb (v5 (vX (V (V (V (V x)))) o) (vZ (λ r:Σ _:Σ _:Σ _:C×H T,H T,H T,ah Nat=>(r.1.1.1.1,r.2)) J)) (aD λ l=>?_)
  have ac:=a6 (bE (O (O (V l))) (aq _)) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI];rfl) (cW (m+2) (m+3) (m+5) (V (O (V (V l))))));let K0:=Σ _:Σ _:Σ _:Σ _:C×H T,H T,H T,ah Nat,H T;
  have D:=V (V (V (V (V l))));have U:=O (O (v5 D (vZ (λ k:K0=>k.1.1.1.1.1) qZ)));let E:=max (m+2) (m+1)+2;
  let qY:=max (m+2) (m+1)+3;
  let jx:=max (m+2) (m+1)+4;
  have a2:=bX (B:=λ(k:K0) n=>an (S (S (S (e k.1.1.1.1.1.1.1) (m+1) k.1.1.1.1.1.1.2) (m+2) k.1.1.1.1.1.2) E n) (all qY (all jx (((hasPairF (m+2) E qY).and (hasPairF (m+2) E jx)).imp (be qY jx))))) (λ k:K0=>ai T k.1.2.1) (K (λ _=>by dsimp only[E,qY,jx,m];rw[aM (by omega),aV _ _ _ _ (by omega),bl]) U) (aQ (au (v5 D (vZ (λ k:K0=>k.1.1.1.1.1) qn))) (a8 (v5 (V l) (vZ zR o))));have ab:N (iN l) (λ k:K0=>aC k.1.1.2 k.2):=K (λ _=>by dsimp only[an,E,qY,jx,m];simp(discharger:=omega)only[aN,aI]) (v6 (bK (λ k:K0=>k.2) (bK (λ k:K0=>k.1.1.2) a2)) (vX (cm (m+2) E qY (K (λ _=>by dsimp only[E,qY,jx,m];simp(discharger:=omega)only[aN,aI]) ac)) (cm (m+2) E jx (K (λ _=>by dsimp only[E,qY,jx,m];simp(discharger:=omega)only[aN,aI]) (V (O l))))));have qk:N (iN l) (λ k:K0=>L k.1.1.1.1.2 k.1.1.2):=K (λ _=>by dsimp only[an,m];simp(discharger:=omega)only[aN,aI]) (O (O (V (V l))));refine a9 (aQ (aK ab (O (O l))) qk) (aD λ g=>?_);let V0:=Σ k:K0,ah (vI (ch (e k.1.1.1.1.1.1.1 b) k.1.2.1));
  exact bo (X:=V0) (y:=λ v:V0=>bb (e v.1.1.1.1.1.1.1.1 b)) (λ v:V0=>⟨v.1.1.2.1,v.2.1⟩) (vX (v5 (V (V g)) (vZ (λ v:V0=>v.1.1) o)) (V (O g))) (O (O g))
 ·refine a9 wm (aD λ F=>?_)
  have o:=V (V (O F));refine wb (v5 (vX (V (V F)) o) (vZ (λ r:Σ q:C×H T,ah (vI (bb (e q.1.1.1 b)))=>(r.1.1,bp r.2.1.1)) J)) ?_;refine aD λ l=>?_;let K1:=Σ r:Σ q:C×H T,ah (vI (bb (e q.1.1.1 b))),H T;
  have D:=V (V (V l));have w:=O (K (λ _=>by simp(discharger:=omega)only[iff,an,aN,aI];rfl) (bK (λ k:K1=>k.1.1.2) (v5 D (vZ (λ k:K1=>k.1.1.1) hU))));exact v6 w (K (λ _=>by dsimp only[m];symm;rw[aX (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl]) (a3 (B:=λ(k:K1) nv=>an (S (S (S (S (e k.1.1.1.1.1) (m+1) k.1.1.1.1.2) (m+2) k.1.1.1.2) (m+7) k.1.1.2) (m+3) nv) (ex (m+5) ((hasPairF (m+2) (m+3) (m+5)).and (mem (m+7) (m+5))))) (λ k:K1=>ai T k.1.2.1.1) (aQ (au (v5 D (vZ (λ k:K1=>k.1.1.1) qn))) (a8 (tL o))) (bU (λ k:K1=>k.2) (vX (cm (m+2) (m+3) (m+5) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI]) (V (O l)))) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[an,aN,aI]) (aQ (au (O (O l))) (bo (X:=K1) (y:=λ k=>ch (e k.1.1.1.1.1 b) k.1.2.1.1) (·.1.2.1.2) (O (V (O (V l)))) (O (O (V l))))))))))
lemma mG{X:zb}{Y:X->T.c}{b h:X->H T}(l:N Y λ a=>aC (b a) (h a)):N Y (λ a=>aC (bb (b a)) (bb (h a))):=sy 0 1 (dB (isDefF 0 1) 1 l (su (e:=λ a=>S (λ _=>bb (b a)) 1 (b a)) 0 1 (aq _)))
lemma t5{X:zb}{Y:X->T.c}{b:X->H T}(n:Nat):N Y (λ a=>L (ch (b a) n) (ch (b a) (n+1))):=fD (jH (eI (aq _)))
lemma ul{X:zb}{Y:X->T.c}{b x y:X->H T}(k:Fin 13){n:X->Nat}(o:N Y λ a=>L (x a) (ee (ch (b a) (n a))))(l:N Y λ a=>L (y a) (ee (ch (b a) (n a)))):N Y (λ a=>L (bO k.1 (x a) (y a)) (ch (b a) (n a+1))):=a9 o (a9 (tL l) (f9 (bo (X:=Σ s:Σ a:X,ah (vI (ee (ch (b a) (n a)))),ah (vI (ee (ch (b s.1) (n s.1))))) (y:=λ s=>H.mk (Fin 13×vI (ee (ch (b s.1.1) (n s.1.1)))× vI (ee (ch (b s.1.1) (n s.1.1)))) (λ t=>vW (vY t.1.1) (vW (vM _ t.2.1) (vM _ t.2.2))) λ t=>bO t.1.1 (vF _ t.2.1) (vF _ t.2.2)) (λ s=>(k,s.1.2.1,s.2.1)) (aD λ h=>vX (aS k.1) (vX (V (O (V h))) (V (O h)))) (aD λ h=>qO k (O (O (V h))) (O (O h))))))
lemma cC{X:zb}{Y:X->T.c}{b x y:X->H T}(k:Fin 13)(jx:N Y λ a=>L (x a) (bb (b a)))(qY:N Y λ a=>L (y a) (bb (b a))):N Y (λ a=>L (bO k.1 (x a) (y a)) (bb (b a))):=by
 have up:∀{β:zb}{Δ:β->T.c}{bv zv:β->H T}{m d:β->Nat},N Δ (λ i=>vY (d i))-> N Δ (λ i=>L (zv i) (ch (bv i) (m i)))-> N Δ (λ i=>L (zv i) (ch (bv i) (m i+d i))):=λ{β Δ bv zv m d} hd hm=>nP (B:=λ i k=>L (zv i) (ch (bv i) (m i+k))) hd hm (fD (jH (fi (O wm))));refine a9 jx (a9 (tL qY) (aD λ h=>?_));let S0:=Σ r:Σ a:X,ah (vI (bb (b a))),ah (vI (bb (b r.1)));
 have G:=V (V (O (V h)));have D:=V (V (O h));have l:=dy max Primrec.nat_max.to_comp.to₂ G D;have E:=nat_sub.to_comp.to₂
 have J:=K (λ s:S0=>by rw[show s.1.2.1.1+(max s.1.2.1.1 s.2.1.1-s.1.2.1.1)=
  max s.1.2.1.1 s.2.1.1 by omega])
  (up (m:=λ s:S0=>s.1.2.1.1) (dy (· - ·) E l G) (bo (X:=S0) (y:=λ s=>ch (b s.1.1) s.1.2.1.1) (·.1.2.1.2) (O (V (O (V h)))) (O (O (V h)))))
 have qS:=K (λ s:S0=>by rw[show s.2.1.1+(max s.1.2.1.1 s.2.1.1-s.2.1.1)=
  max s.1.2.1.1 s.2.1.1 by omega])
  (up (m:=λ s:S0=>s.2.1.1) (dy (· - ·) E l D) (bo (X:=S0) (y:=λ s=>ch (b s.1.1) s.2.1.1) (·.2.1.2) (O (V (O h))) (O (O h))))
 refine a9 (ul k (jH (fi J)) (jH (fi qS))) (aD λ o=>?_)
 exact bo (X:=Σ s:Σ r:Σ a:X,ah (vI (bb (b a))),ah (vI (bb (b r.1))),ah (vI (ch (b s.1.1) (max s.1.2.1.1 s.2.1.1+1)))) (y:=λ r=>bb (b r.1.1.1)) (λ r=>⟨max r.1.1.2.1.1 r.1.2.1.1+1,r.2.1⟩) (vX (bB Nat.succ succ.to_comp (tL l)) (V (O o))) (O (O o))
lemma tO{X:zb}{Y:X->T.c}{b z:X->H T}(n:Nat)(h:N Y λ a=>L (z a) (ch (b a) n)):N Y (λ a=>L (z a) (bb (b a))):=a9 h (bo (X:=Σ a:X,ah (vI (ch (b a) n))) (y:=λ s=>bb (b s.1)) (λ s=>⟨n,s.2.1⟩) (vX (aS n) (V wm)) (O wm))
lemma dk{X:zb}{Y:X->T.c}(b:X->H T):N Y (λ a=>L (b a) (bb (b a))):=tO 1 (t5 0)
lemma ln{X:zb}{Y:X->T.c}{b z:X->H T}(h:N Y λ a=>L (z a) (b a)):N Y (λ a=>L (z a) (bb (b a))):=tO 0 h
lemma pt{X:zb}{Y:X->T.c}{b x y:X->H T}(h:N Y λ a=>L (x a) (bb (b a)))(l:N Y λ a=>L (y a) (bb (b a))):N Y (λ a=>L (a_ (x a) (y a)) (bb (b a))):=
by
 have e:N Y (λ a=>aC (hH (x a) (x a)) (eJ (x a))):=fF (eE (wg (fj wm) wm wm)) (di (fS wm));have d:N Y (λ a=>L (hH (x a) (x a)) (bb (b a))):=K (λ _=>rfl) (cC ⟨0,gy 12⟩ h h);exact cC ⟨0,by omega⟩ (a6 e d) (cC ⟨0,by omega⟩ h l)
def eW{T:TV}(x:H T):T.c:=wa λ y=>v9 (L y x) (wa λ z=>v9 (L z y) (L z x))
def gs{T:TV}(d:H T):H T->T.c
 |H.mk I m f=>vW (L (H.mk I m f) d) (lG T λ i=>v9 (m i) (gs d (f i)))
lemma mh(d x:H T):gs d x=vW (L x d) (lG T λ i:vI x=>v9 (vM x i) (gs d (vF x i))):=by cases x;rfl
lemma jS{X:zb}{Y:X->T.c}{d x:X->H T}(h:N Y λ a=>gs (d a) (x a)):N Y (λ a=>L (x a) (d a)):=V (K (λ a=>mh (d a) (x a)) h)
lemma kV{X:zb}{Y:X->T.c}{d x y:X->H T}(D:N Y λ a=>aC (x a) (y a))(o:N Y λ a=>gs (d a) (x a)):N Y (λ a=>gs (d a) (y a)):=by
 have u:N (λ q:(H T×H T)×H T=>vW (aC q.1.2 q.2) (gs q.1.1 q.1.2)) (λ q=>gs q.1.1 q.2):=T.u (dJ (λ q:(H T×H T)×H T=>hY q.1.2) fB) (K (λ q=>(mh q.1.1 q.2).symm) (vX (a6 (V (V wo)) (jS (O (V wo)))) (lH (aD λ l=>ke (rY (·.2.1) (V (V (V l))) (O l)) (aD λ h=>
  let R0:zb:=Σ s:Σ q:(H T×H T)×H T,ah (vI q.2),ah (vI s.1.1.2)
  v6 (bK (λ r:R0=>(⟨((r.1.1.1.1,vF r.1.1.1.2 r.2.1),vF r.1.1.2 r.1.2.1),i5 r.1.1.1.2 r.2.1⟩:{q':(H T×H T)×H T // hY q'.1.2<hY r.1.1.1.2})) (O (V (V h))))
  (vX (O (O h)) (v6 (mC (λ r:R0=>r.2.1) (O (K (λ r:R0=>mh r.1.1.1.1 r.1.1.1.2)
   (O (V (V (V h))))))) (V (O h)))))))))
 exact v5 (vX D o) (vZ (λ a=>((d a,x a),y a)) u)
lemma i9{X:zb}{Y:X->T.c}{d x z:X->H T}(l:N Y λ a=>gs (d a) (x a))(o:N Y λ a=>L (z a) (x a)):N Y (λ a=>gs (d a) (z a)):=a9 o (aD λ h=>kV (au (O (O h))) (v6 (mC (λ s:Σ a:X,ah (vI (x a))=>s.2.1) (O (K (λ s=>mh (d s.1) (x s.1)) (tL l)))) (V (O h))))
lemma mS{X:zb}{Y:X->T.c}{d x:X->H T}(l:N Y λ a=>L (x a) (d a))(h:N (λ p:X×H T=>vW (Y p.1) (L p.2 (x p.1))) λ p=>gs (d p.1) p.2):N Y (λ a=>gs (d a) (x a)):=K (λ a=>(mh (d a) (x a)).symm) (vX l (lH (v5 (vX wn (e9 (·.2.1) wm)) (vZ (λ s:Σ a:X,ah (vI (x a))=>(s.1,vF (x s.1) s.2.1)) h))))
lemma jY{X:zb}{Y:X->T.c}{b x:X->H T}(h:N Y λ a=>L (x a) (bb (b a))):N Y (λ a=>L (eJ (x a)) (bb (b a))):=a6 (fF (eE (wg (fj wm) wm wm)) (di (fS wm))) (cC ⟨0,by omega⟩ h h)
lemma zW{X:zb}{Y:X×H T->T.c}{x t:X->H T}(h:N Y λ p=>L p.2 (sm (x p.1) (t p.1))):N Y (λ p=>L p.2 (mg (hT (x p.1) λ w=>wa λ v=>v9 (L v (eJ (eK (eJ (t p.1)) (mg (x p.1))))) (L w v)))):=by let P:=X×H T;let Q:=P×H T;let k:=λ a=>eK (eJ (t a)) (mg (x a));let g:=λ a=>eJ (k a);have f:=pX (X:=P) (Y:=Y) (x:=λ p=>x p.1) (t:=λ p=>t p.1) (u:=zT) h;have d:N (λ q:Q=>vW (Y q.1) (L q.2 (g q.1.1))) (λ q=>L (a_ (t q.1.1) q.1.2) q.2):=aD λ q=>aQ (X:=Q) (x:=λ q=>a_ (t q.1.1) q.1.2) (y:=λ q=>k q.1.1) (y':=zT) (au (fS (X:=Q) (x:=λ q=>k q.1.1) (z:=zT) (O q))) (gG (X:=Q) (u:=λ q=>t q.1.1) (v:=λ q=>q.1.2) (x:=λ q=>eJ (t q.1.1)) (y:=λ q=>mg (x q.1.1)) (eE (aq λ q:Q=>t q.1.1)) (kk (X:=Q) (x:=λ q=>x q.1.1) (u:=λ q=>t q.1.1) (v:=λ q=>q.1.2) (v5 (V q) (vZ (zS:Q->P) f))));exact kk (X:=P) (Y:=Y) (x:=λ p=>hT (x p.1) λ w=>wa λ v=>v9 (L v (g p.1)) (L w v)) (u:=λ p=>t p.1) (v:=zT) (gT (X:=P) (Y:=Y) (z:=λ p=>a_ (t p.1) p.2) (x:=λ p=>x p.1) (q:=λ p w=>wa λ v=>v9 (L v (g p.1)) (L w v)) (oC (X:=P) (Y:=Y) (y:=λ p=>g p.1)) f (b7 (X:=P) (Y:=Y) (d:=λ p=>g p.1) (B:=λ p v=>L (a_ (t p.1) p.2) v) d))
lemma nC{X:zb}{Y:X->T.c}{b:X->H T}(e:N Y λ a=>eW (b a)):N Y (λ a=>eW (bb (b a))):=by
 have J:∀{β:zb}{Δ:β->T.c}{bv x y:β->H T},N Δ (λ i=>gs (bb (bv i)) (x i))->N Δ (λ i=>gs (bb (bv i)) (y i))-> N Δ (λ i=>gs (bb (bv i)) (hH (x i) (y i))):=λ l o=>mS (by simpa only[bO]using cC ⟨0,by omega⟩ (jS l) (jS o)) (wg (fj wm) (aD λ q=>kV (au (O q)) (v5 (V (V q)) (vZ zS l))) (aD λ q=>kV (au (O q)) (v5 (V (V q)) (vZ zS o))));have ab:∀{β:zb}{Δ:β->T.c}{bv x:β->H T},N Δ (λ i=>gs (bb (bv i)) (x i))->N Δ (λ i=>gs (bb (bv i)) (eJ (x i))):=λ l=>kV (fF (eE (wg (fj wm) wm wm)) (di (fS wm))) (J l l);have ag:∀{β:zb}{Δ:β->T.c}{bv x y:β->H T},N Δ (λ i=>gs (bb (bv i)) (x i))->N Δ (λ i=>gs (bb (bv i)) (y i))-> N Δ (λ i=>gs (bb (bv i)) (a_ (x i) (y i))):=λ l o=>J (ab l) (J l o);have D:∀{β:zb}{Δ:β->T.c}{bv x y:β->H T},N Δ (λ i=>gs (bb (bv i)) (x i))->N Δ (λ i=>gs (bb (bv i)) (y i))-> N (λ p:β×H T=>vW (Δ p.1) (L p.2 (eK (x p.1) (y p.1)))) (λ p=>gs (bb (bv p.1)) p.2):=λ{β Δ bv x y} l o=>po wm (aD λ s=>let qZ:=Σ _:β×H T,H T×H T;kV (au (O (O (O s)))) (ag (i9 (v5 (V (V s)) (vZ (λ q:qZ=>q.1.1) l)) (V (O s))) (i9 (v5 (V (V s)) (vZ (λ q:qZ=>q.1.1) o)) (V (O (O s))))))
 have am:∀(k:Fin 13){β:zb}{Δ:β->T.c}{bv x y:β->H T},N Δ (λ i=>gs (bb (bv i)) (x i))->N Δ (λ i=>gs (bb (bv i)) (y i))->
  N Δ (λ i=>gs (bb (bv i)) (bO k.1 (x i) (y i))):=λ k{β Δ bv x y} l o=>by
  have qY:∀{d:β->H T}{q:β->H T->T.c},N (λ p:β×H T=>vW (Δ p.1) (L p.2 (d p.1))) (λ p=>gs (bb (bv p.1)) p.2)-> N (λ p:β×H T=>vW (Δ p.1) (L p.2 (hT (d p.1) (q p.1)))) (λ p=>gs (bb (bv p.1)) p.2):=λ{d q} hd=>a9 (y:=λ p:β×H T=>hT (d p.1) (q p.1)) wm (aD λ s=>v5 (vX (V (V s)) (bo (y:=λ s=>d s.1.1) (·.2.1) (V (V (O s))) (O (O s)))) (vZ (λ s:Σ p:β×H T,ah (vI (d p.1))=>s.1) hd))
  have qj:∀{γ:zb}{E:γ->T.c}(π:γ->β){u v:γ->H T},N E (λ i=>Δ (π i))->N E (λ i=>L (a_ (u i) (v i)) (x (π i)))-> N E (λ i=>vW (gs (bb (bv (π i))) (u i)) (gs (bb (bv (π i))) (v i))):=λ{_ _} π{_ _} hD hp=>
   let h:=i9 (i9 (v5 hD (vZ π l)) hp) (cy (aq _));
   vX (i9 h (di (aq _))) (i9 h (cy (aq _)))
  have m:=mS (cC ⟨7,by omega⟩ (jS l) (jS o)) (wb (td wm) (aD λ s=>V (qj (λ s:Σ _:β×H T,H T=>s.1.1) (V (V s)) (O s))));have f:=mS (cC ⟨8,by omega⟩ (jS l) (jS o)) (wb (nB wm) (aD λ s=>O (qj (λ s:Σ _:β×H T,H T=>s.1.1) (V (V s)) (O s))));have C:∀{a b:β->H T},N Δ (λ i=>gs (bb (bv i)) (a i))->N Δ (λ i=>gs (bb (bv i)) (b i))-> N Δ (λ i=>gs (bb (bv i)) (eK (a i) (b i))):=λ{a b} ha e=>mS (d:=λ i=>bb (bv i)) (x:=λ i=>eK (a i) (b i)) (by simpa only[bO]using cC (b:=bv) ⟨4,by omega⟩ (jS ha) (jS e)) (D (Δ:=Δ) (bv:=bv) (x:=a) (y:=b) ha e);have g:N (λ p:β×H T=>vW (Δ p.1) (L p.2 (x p.1))) (λ p=>gs (bb (bv p.1)) p.2):=i9 (tL l) wm;refine mS (cC k (jS l) (jS o)) ?_
  obtain⟨_|_|_|_|_|_|_|_|_|_|_|_|_|k,hk⟩:=k
  ·exact i9 (tL (J l o)) wm
  ·exact qY (d:=x) (q:=λ i w=>wa λ v=>v9 (L v (y i)) (L w v)) g
  ·exact sn wm (aD λ s=>i9 (i9 (v5 (V (V s)) (vZ (λ s:Σ _:β×H T,H T=>s.1.1) l)) (V (O s))) (O (O s)))
  ·exact qY (d:=x) (q:=λ i u=>v9 (L u (y i)) T.q) g
  ·exact D l o
  ·exact qY (d:=x) (q:=λ i w=>v8 λ u=>v8 λ v=>vW (aC (y i) (a_ u v)) (v9 (L w u) (L w v))) g
  ·refine a9 (y:=λ p:β×H T=>bO 6 (x p.1) (y p.1)) wm (aD λ s=>?_)
   let S6:=Σ p:β×H T,ah (vI (bO 6 (x p.1) (y p.1)));
   let qS:=λ s:S6=>eK (eJ (vF (y s.1.1) s.2.1)) (mg (x s.1.1));let G:=λ s:S6=>eJ (qS s);
   have jx:=jS (v5 (V (V s)) (vZ (λ s:S6=>s.1.1) l));have aj:=jY (cC ⟨4,by omega⟩ (jY (jS (i9 (v5 (V (V s)) (vZ (λ s:Σ p:β×H T,ah (vI (bO 6 (x p.1) (y p.1)))=>s.1.1) o)) (e9 (y:=λ s:Σ p:β×H T,ah (vI (bO 6 (x p.1) (y p.1)))=>y s.1.1) (·.2.1) (V (O s)))))) (cC ⟨8,by omega⟩ jx jx))
   refine kV (au (O (O s))) (mS (a6 (fF (wb (nB wm) (aD λ r=>
    let R6:=Σ _:S6×H T,H T;let F:=iG (X:=R6) (x:=λ r=>x r.1.1.1.1) (q:=λ r w=>wa λ v=>v9 (L v (G r.1.1)) (L w v)) (z:=λ r=>a_ r.2 r.1.2) (oC (y:=λ r:R6=>G r.1.1)) (O r);
    po (x:=λ r:R6=>eJ (vF (y r.1.1.1.1) r.1.1.2.1)) (y:=λ r=>mg (x r.1.1.1.1)) (bX (λ r:R6=>qS r.1.1) (O F) (eE (aq _))) (aD λ u=>ro (a6 (bE (aK (V (bM (O (O (O u))))) (fS (V (O u)))) (aq _))
     (v5 (V u) (vZ (zR:(Σ _:R6,H T×H T)->R6) (V F)))))))
    (aD λ p=>zW (X:=S6) (x:=λ s=>x s.1.1) (t:=λ s=>vF (y s.1.1) s.2.1) (O p)))
    (cC ⟨8,by omega⟩ (cC ⟨1,by omega⟩ jx aj) jx))
    (aD λ p=>O (qj (λ p:S6×H T=>p.1.1.1) (V (V (V p))) (pX (O p)))))
  ·exact i9 (tL m) wm
  ·exact i9 (tL f) wm
  ·exact qY (d:=λ i=>eK (oU (x i)) (eK (mg (x i)) (y i))) (q:=λ i w=>v8 λ u=>v8 λ v=>vW (L (a_ u v) (x i)) (v8 λ t=>vW (L t (y i)) (aC w (eV u v t)))) (D m (C f o))
  ·exact qY (d:=λ i=>eK (oU (x i)) (eK (y i) (mg (x i)))) (q:=λ i w=>v8 λ u=>v8 λ v=>vW (L (a_ u v) (x i)) (v8 λ t=>vW (L t (y i)) (aC w (eV u t v)))) (D m (C o f))
  ·exact qY (d:=λ i=>eK (y i) (x i)) (q:=λ i w=>v8 λ v=>vW (L v (y i)) (v8 λ u=>vW (L u (x i)) (vW (aC w (a_ v u)) (aC u v)))) (D o l)
  ·exact qY (d:=λ i=>eK (y i) (x i)) (q:=λ i w=>v8 λ v=>vW (L v (y i)) (v8 λ u=>vW (L u (x i)) (vW (aC w (a_ v u)) (L u v)))) (D o l)
  ·omega
 have qk:N (λ p:X×ah Nat=>vW (Y p.1) (vY p.2.1)) (λ p=>gs (bb (b p.1)) (ch (b p.1) p.2.1)):=T.t (X:=X) (Y:=Y) (B:=λ a n=>gs (bb (b a)) (ch (b a) n)) (mS (dk b) (T.u (X:=X×H T) (r:=λ u v=>hY u.2<hY v.2) (A:=λ u=>vW (Y u.1) (L u.2 (b u.1))) (B:=λ u=>gs (bb (b u.1)) u.2) (dJ (λ u:X×H T=>hY u.2) fB) (mS (ln (O (V wo))) (a9 (y:=λ q:(X×H T)×H T=>q.1.2) wm (aD λ r=>
  let R0:=Σ q:(X×H T)×H T,ah (vI q.1.2);
  kV (au (O (O r))) (v6 (bK (λ r:R0=>⟨(r.1.1.1,vF r.1.1.2 r.2.1),i5 r.1.1.2 r.2.1⟩) (O (V (V r)))) (vX (V (V (V (V r)))) (bX (λ r:R0=>vF r.1.1.2 r.2.1) (bX (λ r:R0=>r.1.1.2) (v5 (V (V (V (V r)))) (vZ (λ r:R0=>r.1.1.1) e))
   (O (V (V (V r))))) (e9 (X:=R0) (y:=λ r=>r.1.1.2) (·.2.1) (V (O r)))))))))))
  (aD λ p=>
   let P0:=X×ah Nat;
   let qn:=O (O p);
   let I:N (λ p:P0=>vW (Y p.1) (vW (vY p.2.1) (gs (bb (b p.1)) (ch (b p.1) p.2.1)))) (λ p=>gs (bb (b p.1)) (ee (ch (b p.1) p.2.1))):=kV (fF (wg (kU wm) (jH (fi wm)) (jH (eI (fS wm)))) (wg (jG wm) (fD wm) (f9 (eE wm)))) (mS (x:=λ p:P0=>ji (ch (b p.1) p.2.1) (eJ (ch (b p.1) p.2.1))) (a6 (fF (sn wm (aD λ s=>wg (fj (V (O s))) (aD λ q=>fD (aQ (O q) (O (O (V q))))) (aD λ q=>f9 (aQ (O q) (O (O (V q))))))) (wg (kU wm) (lT (di (aq _)) wm) (lT (cy (aq _)) wm))) (cC ⟨2,by omega⟩ (jS (J qn (ab qn))) (jS qn))) (wg (kU wm) (i9 (d:=λ q:P0×H T=>bb (b q.1.1)) (v5 (V (V wo)) (vZ zS qn)) wm) (aD λ q=>kV (d:=λ q:P0×H T=>bb (b q.1.1)) (au (fS (O q))) (v5 (V (V q)) (vZ zS qn)))))
   mS (bo (y:=λ p:P0=>bb (b p.1)) (λ p:P0=>⟨p.2.1+2,Sum.inl (Sum.inr aJ)⟩) (vX (bB (· + 2) (nat_add.comp Primrec.id (cS 2)).to_comp (V (O p))) (vX (aS 0) (vX (aS 1) (T.k _)))) (aq _))
    (wg (kU wm) (i9 (d:=λ q:P0×H T=>bb (b q.1.1)) (v5 (V (V wo)) (vZ zS I)) wm)
     (let M:=λ p:P0=>let U:=ee (ch (b p.1) p.2.1);H.mk (Fin 13×vI U×vI U) (λ t=>vW (vY t.1.1) (vW (vM U t.2.1) (vM U t.2.2))) (λ t=>bO t.1.1 (vF U t.2.1) (vF U t.2.2))
     a9 (y:=λ q:P0×H T=>M q.1) wm (aD λ s=>
      let S1:=Σ q:P0×H T,ah (vI (M q.1));
      have ac:N _ (λ s:S1=>gs (bb (b s.1.1.1)) (ee (ch (b s.1.1.1) s.1.1.2.1))):=v5 (V (V (V s))) (vZ (λ s:S1=>s.1.1) I)
      kV (au (O (O s))) (uj 13 (B:=λ s k=>gs (bb (b s.1.1.1)) (bO k (vF (ee (ch (b s.1.1.1) s.1.1.2.1)) s.2.1.2.1) (vF (ee (ch (b s.1.1.1) s.1.1.2.1)) s.2.1.2.2))) (kv:=λ s:S1=>s.2.1.1.1) (·.2.1.1.2) (V (V (O s))) λ j hj=>(am ⟨j,hj⟩ (β:={i:S1 // i.2.1.1.1=j}) (bv:=λ u=>b u.1.1.1.1) (x:=λ u=>vF (ee (ch (b u.1.1.1.1) u.1.1.1.2.1)) u.1.2.1.2.1) (y:=λ u=>vF (ee (ch (b u.1.1.1.1) u.1.1.1.2.1)) u.1.2.1.2.2) (vZ Subtype.val (i9 ac (e9 (X:=S1) (y:=λ s=>ee (ch (b s.1.1.1) s.1.1.2.1)) (·.2.1.2.1) (V (O (V (O s)))))))
       (vZ (Subtype.val:{i:S1 // i.2.1.1.1=j}->S1) (i9 (X:=S1) (d:=λ s=>bb (b s.1.1.1)) ac (e9 (X:=S1) (y:=λ s=>ee (ch (b s.1.1.1) s.1.1.2.1)) (·.2.1.2.2) (O (O (V (O s)))))))))))))
 exact b7 (d:=λ a=>bb (b a)) (a9 (y:=λ q:X×H T=>bb (b q.1)) wm (b7 (X:=Σ q:X×H T,ah (vI (bb (b q.1)))) (d:=λ s=>s.1.2) (B:=λ s w=>L w (bb (b s.1.1))) (aD λ p=>jS (i9 (i9 (v5 (vX (V (V (V p))) (V (V (O (V p))))) (vZ (λ p:(Σ q:X×H T,ah (vI (bb (b q.1))))×H T=>(p.1.1.1,bp p.1.2.1.1)) qk)) (bo (y:=λ p:(Σ q:X×H T,ah (vI (bb (b q.1))))×H T=>ch (b p.1.1.1) p.1.2.1.1) (·.1.2.1.2) (O (V (O (V p)))) (O (O (V p))))) (O p)))))
def nD{T:TV}(d:H T):Nat->H T
 |0=>eJ (ci T)
 |k+1=>eK d (nD d k)
lemma ju{X:zb}{Y:X->T.c}{b x y:X->H T}(l:N Y λ a=>L (x a) (bb (b a)))(h:N Y λ a=>L (y a) (bb (b a))):N Y (λ a=>L (bO 1 (x a) (eJ (y a))) (bb (b a))):=cC ⟨1,by omega⟩ l (jY h)
lemma lo{X:zb}{Y:X->T.c}{w x y:X->H T}(l:N Y λ a=>L (w a) (x a))(h:N Y λ a=>L (w a) (y a)):N Y (λ a=>L (w a) (bO 1 (x a) (eJ (y a)))):=
 by dsimp only[bO];exact gT (oC (y:=λ a=>eJ (y a))) l (b7 (aQ (au (fS wm)) (tL h)))
lemma kn{X:zb}{Y:X->T.c}{w x y:X->H T}(h:N Y λ a=>L (w a) (bO 1 (x a) (eJ (y a)))):N Y (λ a=>vW (L (w a) (x a)) (L (w a) (y a))):=
 by dsimp only[bO]at h;let s:=iG (oC (y:=λ a=>eJ (y a))) h;exact vX (V s) (bX y (O s) (eE (aq _)))
lemma u8{X:zb}{Y:X->T.c}{u v t x y:X->H T}(h:N Y λ a=>L (a_ (u a) (v a)) (x a))(l:N Y λ a=>L (t a) (y a)):N Y (λ a=>L (eV (u a) (v a) (t a)) (bO 9 (x a) (y a))):=
 by dsimp only[bO];exact gT (rt true) (gG (pW h) (gG (kk h) l)) (bU u (bU v (vX h (bU t (vX l (aq _))))))
lemma u9{X:zb}{Y:X->T.c}{u v x y:X->H T}{t:X->H T}(h:N Y λ a=>L (eV (u a) (v a) (t a)) (bO 9 (x a) (y a))):N Y (λ a=>L (a_ (u a) (v a)) (x a)):=a9 h (wb (O (V wm)) (wb wm (wb (O wm) (aD λ r=>
  let e:=bM (aK (O (O (V (V (V r))))) (O (O r)));
  a6 (au (bE (V e) (V (bM (O e))))) (V (O (V r)))))))
lemma uo{X:zb}{Y:X->T.c}{u v t x y:X->H T}(h:N Y λ a=>L (a_ (u a) (v a)) (x a))(l:N Y λ a=>L (t a) (y a)):N Y (λ a=>L (eV (u a) (t a) (v a)) (bO 10 (x a) (y a))):=
 by dsimp only[bO];exact gT (rt false) (gG (pW h) (gG l (kk h))) (bU u (bU v (vX h (bU t (vX l (aq _))))))
lemma ur{X:zb}{Y:X->T.c}{u v t x y:X->H T}(h:N Y λ a=>L (eV (u a) (t a) (v a)) (bO 10 (x a) (y a))):N Y (λ a=>L (a_ (u a) (v a)) (x a)):=a9 h (wb (O (V wm)) (wb wm (wb (O wm) (aD λ r=>
  let e:=bM (aK (O (O (V (V (V r))))) (O (O r)));
  a6 (au (bE (V e) (O (bM (O e))))) (V (O (V r)))))))
lemma vo{X:zb}{Y:X->T.c}{u d:X->H T}(h:N Y λ a=>L (u a) (d a)):N Y (λ a=>L (a_ (u a) (u a)) (bO 11 (d a) (d a))):=
 by dsimp only[bO];exact gT (pp aC) (gG h h) (bU u (vX h (bU u (vX h (vX (aq _) (aq _))))))
lemma vp{X:zb}{Y:X->T.c}{v u d:X->H T}(h:N Y λ a=>L (a_ (v a) (u a)) (bO 11 (d a) (d a))):N Y (λ a=>aC (u a) (v a)):=a9 h (wb (O (V wm)) (wb (O wm) (aD λ r=>
  let e:=bM (aK (O (O (V (V r)))) (V (O (O r))));
  aK (O e) (aK (O (O (O r))) (au (V e))))))
lemma vq{X:zb}{Y:X->T.c}{v u d:X->H T}(h:N Y λ a=>L (v a) (d a))(l:N Y λ a=>L (u a) (d a))(o:N Y λ a=>L (u a) (v a)):N Y (λ a=>L (a_ (v a) (u a)) (bO 12 (d a) (d a))):=
 by dsimp only[bO];exact gT (pp L) (gG h l) (bU v (vX h (bU u (vX l (vX (aq _) o)))))
lemma vs{X:zb}{Y:X->T.c}{v u d:X->H T}(h:N Y λ a=>L (a_ (v a) (u a)) (bO 12 (d a) (d a))):N Y (λ a=>L (u a) (v a)):=a9 h (wb (O (V wm)) (wb (O wm) (aD λ r=>
  let e:=bM (aK (O (O (V (V r)))) (V (O (O r))));
  jV (au (O e)) (au (V e)) (O (O (O r))))))
lemma u_{X:zb}{Y:X->T.c}{w x u v:X->H T}(l:N Y λ a=>L (w a) (x a))(h:N (λ a=>vW (Y a) (L (w a) (u a))) λ a=>L (w a) (v a)):N Y (λ a=>L (w a) (bO 5 (x a) (a_ (u a) (v a)))):=
 by dsimp only[bO];exact gT (vn (y:=λ a=>a_ (u a) (v a))) l (bU u (bU v (vX (aq _) (wi h))))
lemma va{X:zb}{Y:X->T.c}{w x u v:X->H T}(h:N Y λ a=>L (w a) (bO 5 (x a) (a_ (u a) (v a))))(l:N Y λ a=>L (w a) (u a)):N Y (λ a=>L (w a) (v a)):=a9 h (wb (O (V wm)) (wb wm (aD λ r=>
  let e:=bM (V (O r));let we:=O (O (V (V r)));
  jV (au we) (au (O e)) (v6 (O (O r)) (jV we (V e)
   (v5 (V (V (V r))) (vZ (λ r=>zR (zR (zR r))) l)))))))
lemma sz{X:zb}{Y:X->T.c}(d:X->H T):N Y (λ a=>L (ci T) (bb (d a))):=a6 (fF (let s:=iG (X:=X×H T) (x:=λ p=>d p.1) (q:=λ p u=>v9 (L u (d p.1)) T.q) (z:=zT) (uk (Y:=_) (y:=λ p:X×H T=>d p.1)) (T.E (λ p:X×H T=>Y p.1) λ p=>L p.2 (bO 3 (d p.1) (d p.1)));qL (v6 (O s) (V s))) (kh wm)) (cC ⟨3,by omega⟩ (dk d) (dk d))
def ml{T:TV}(d:H T):Nat->Nat->H T
 |0,_=>ci T
 |k+1,i=>if i=k then bO 9 (bO 11 d d) (nD d k)else bO 10 (ml d k i) d
lemma mH{X:zb}{Y:X->T.c}(d:X->H T):∀k:Nat,N Y (λ a=>L (nD (d a) k) (bb (d a)))
 |0=>jY (sz d)
 |k+1=>cC ⟨4,by omega⟩ (dk d) (mH d k)
lemma nY{X:zb}{Y:X->T.c}(d:X->H T):∀(k i:Nat),i<k->N Y (λ a=>L (ml (d a) k i) (bb (d a)))
 |0,_,h=>absurd h (bY _)
 |k+1,i,hi=>by
  simp only[ml];split_ifs
  ·exact cC ⟨9,by omega⟩ (cC ⟨11,by omega⟩ (dk d) (dk d)) (mH d k)
  ·exact cC ⟨10,by omega⟩ (nY d k i (by omega)) (dk d)
def o9{T:TV}(d:H T)(k b:Nat):H T:=bO 8 (bO 1 (bO 9 (bO 12 d d) (nD d k)) (eJ (bO 10 (ml d k b) d))) d
lemma ru{X:zb}{Y:X->T.c}(d:X->H T){k b:Nat}(h:b<k):N Y (λ a=>L (o9 (d a) k b) (bb (d a))):=cC ⟨8,by omega⟩ (ju (cC ⟨9,by omega⟩ (cC ⟨12,by omega⟩ (dk d) (dk d)) (mH d k)) (cC ⟨10,by omega⟩ (nY d k b h) (dk d))) (dk d)
def fT(x:Nat):vR Nat->Nat|[]=>0|y::ys=>if x=y then ys.length else fT x ys
def eP{T:TV}:vR (H T)->H T|[]=>ci T|u::us=>a_ u (eP us)
def dY{T:TV}(d0:H T):vR Nat->vR (H T)->Nat->H T
 |y::ys,u::us=>S (dY d0 ys us) y u|_,_=>λ _=>d0
lemma i_{x:Nat}:∀{xs:vR Nat},x∈xs->fT x xs<xs.length
 |[],h=>nomatch h
 |_::_,h=>by simp only[fT,List.length_cons];split_ifs with e;exacts[bN _,eQ (i_ ((List.mem_cons.mp h).resolve_left e))]
lemma lp{X:zb}{Y:X->T.c}{d:X->H T}:∀{xs:vR Nat}{us:X->vR (H T)},(∀ a,(us a).length=xs.length)->(∀i<xs.length,N Y λ a=>L ((us a).getD i (ci T)) (d a))-> N Y (λ a=>L (eP (us a)) (nD (d a) xs.length))
 |[],us,hl,_=>K (λ a=>by cases h:us a<;>[rfl;(have:=h▸hl a;cases this)]) (eE (aq _))
 |_::ys,us,hl,h=>K (λ a=>by cases h:us a<;>[(have:=h▸hl a;cases this);rfl])
  (gG (h 0 (gy _)) (lp (xs:=ys) (us:=λ a=>(us a).tail) (λ a=>by cases h:us a<;>[(have:=h▸hl a;cases this);(have:=h▸hl a;simp_all)])
   λ i l=>K (λ a=>by cases h:us a<;>[(have:=h▸hl a;cases this);(have:=h▸hl a;simp_all)]) (h (i+1) (oZ l))))
lemma jO{X:zb}{Y:X->T.c}{d:X->H T}{d0:H T}{x:Nat}:∀{xs:vR Nat}{us:X->vR (H T)},x∈xs->(∀ a,(us a).length=xs.length)->((∀i<xs.length,N Y λ a=>L ((us a).getD i (ci T)) (d a))-> N Y (λ a=>L (a_ (dY d0 xs (us a) x) (eP (us a))) (ml (d a) xs.length (fT x xs)))/\N Y λ a=>L (dY d0 xs (us a) x) (d a))/\(∀{v:X->H T},N Y (λ a=>L (a_ (v a) (eP (us a))) (ml (d a) xs.length (fT x xs)))-> N Y λ a=>aC (v a) (dY d0 xs (us a) x))
 |[],_,hx,_=>nomatch hx
 |y::ys,us,hx,hl=>by
  have o:∀ a,(us a).tail.length=ys.length:=λ a=>by rcases h:us a with _|⟨_,_⟩<;>[exact absurd (h▸hl a) (by simp);simpa[h]using hl a]
  refine⟨λ J=>?_,λ{v} hm=>?_⟩
  ·have D:∀i<ys.length,N Y (λ a=>L ((us a).tail.getD i (ci T)) (d a)):=λ i jx=>K (λ a=>by rcases h:us a with _|⟨_,_⟩<;>[exact absurd (h▸hl a) (by simp);rfl]) (J (i+1) (oZ jx))
   have E:=J 0 (gy _);by_cases e:x=y
   ·subst e;refine⟨K (λ a=>?_) (u8 (vo E) (lp o D)),K (λ a=>?_) E⟩
    ·rcases h:us a with _|⟨_,tl⟩;· exact fH (h▸hl a) (by simp)
     dsimp only[eP,dY,ml,fT,List.length_cons,List.tail_cons,S];rw[if_pos rfl,if_pos rfl,if_pos rfl];rfl
    ·rcases h:us a with _|⟨_,_⟩;· exact fH (h▸hl a) (by simp)
     dsimp only[dY,S];rw[if_pos rfl];rfl
   ·have l:=(al hx).resolve_left e;have⟨p,m⟩:=(jO (d0:=d0) l o).1 D
    refine⟨K (λ a=>?_) (uo p E),K (λ a=>?_) m⟩
    ·rcases h:us a with _|⟨_,tl⟩;· exact fH (h▸hl a) (by simp)
     have G:fT x ys+1≠0:=dQ _;change L _ (bO 10 (ml (d a) ys.length (fT x ys)) (d a))=L (a_ (dY d0 (y::ys) (_::tl) x) (eP (_::tl))) (ml (d a) (ys.length+1) (fT x (y::ys)));simp only[eP,dY,fT,S,ml,List.tail_cons,List.getD_cons_zero,if_neg e,if_neg (Nat.ne_of_lt (i_ l))];rfl
    ·rcases h:us a with _|⟨_,_⟩;· exact fH (h▸hl a) (by simp)
     dsimp only[dY,S];rw[if_neg e];rfl
  ·by_cases e:x=y
   ·subst e;refine K (λ a=>?_) (au (vp (d:=d) (u:=λ a=>(us a).getD 0 (ci T)) (v:=v) (u9 (x:=λ a=>bO 11 (d a) (d a)) (y:=λ a=>nD (d a) ys.length) (u:=v) (v:=λ a=>(us a).getD 0 (ci T)) (t:=λ a=>eP (us a).tail) (K (λ a=>?_) hm))))
    ·rcases h:us a with _|⟨_,_⟩;· exact fH (h▸hl a) (by simp)
     dsimp only[dY,S,List.getD_cons_zero];rw[if_pos rfl];rfl
    ·rcases h:us a with _|⟨_,tl⟩;· exact fH (h▸hl a) (by simp)
     dsimp only[eP,ml,fT,List.length_cons,List.tail_cons];rw[if_pos rfl,if_pos rfl];rfl
   ·have l:=(al hx).resolve_left e
    refine K (λ a=>?_) ((jO (d0:=d0) (d:=d) (us:=λ a=>(us a).tail) l o).2 (ur (x:=λ a=>ml (d a) ys.length (fT x ys)) (y:=d) (u:=v) (v:=λ a=>eP (us a).tail) (t:=λ a=>(us a).getD 0 (ci T)) (K (λ a=>?_) hm)))
    ·rcases h:us a with _|⟨_,_⟩;· exact fH (h▸hl a) (by simp)
     dsimp only[dY,S];rw[if_neg e];rfl
    ·rcases h:us a with _|⟨_,tl⟩;· exact fH (h▸hl a) (by simp)
     have G:fT x ys+1≠0:=dQ _;change L (a_ _ (eP (_::tl))) (ml (d a) (ys.length+1) (fT x (y::ys)))=_;dsimp only[eP,fT,ml];rw[if_neg e,if_neg (Nat.ne_of_lt (i_ l))];rfl
lemma te{X:zb}{Y:X->T.c}{d u:X->H T}{d0:H T}{xs:vR Nat}{us:X->vR (H T)}{b:Nat}(D:b∈xs)(o:∀ a,(us a).length=xs.length)(h:∀i<xs.length,N Y λ a=>L ((us a).getD i (ci T)) (d a))(l:N Y λ a=>L (u a) (d a))(E:N Y λ a=>L (u a) (dY d0 xs (us a) b)):N Y (λ a=>L (a_ (u a) (eP (us a))) (o9 (d a) xs.length (fT b xs))):=
 let⟨p,m⟩:=(jO D o).1 h;kk (lo (u8 (vq m l E) (lp o h)) (uo p l))
lemma tf{X:zb}{Y:X->T.c}{d u:X->H T}{d0:H T}{xs:vR Nat}{us:X->vR (H T)}{b:Nat}(h:b∈xs)(o:∀ a,(us a).length=xs.length)(l:N Y λ a=>L (a_ (u a) (eP (us a))) (o9 (d a) xs.length (fT b xs))):N Y (λ a=>L (u a) (dY d0 xs (us a) b)):=
 wb (nB l) (aD λ s=>let i:=kn (O s);
  aQ ((jO (d:=λ r:Σ _:X,H T=>d r.1) (us:=λ r=>us r.1) (d0:=d0) h λ r=>o r.1).2 (ur (O i))) (vs (u9 (V i))))
def lX{T:TV}(d:H T):vS->vR Nat->H T
 |.bot,_=>bO 3 d d
 |.eq x y,xs=>bO 8 (bO 1 (ml d xs.length (fT x xs)) (eJ (ml d xs.length (fT y xs)))) d
 |.mem x y,xs=>bO 8 (bO 1 (o9 d xs.length (fT y xs)) (eJ (ml d xs.length (fT x xs)))) d
 |.and p q,xs=>bO 1 (lX d p xs) (eJ (lX d q xs))
 |.or p q,xs=>bO 2 (bO 0 (lX d p xs) (lX d q xs)) d
 |.imp p q,xs=>bO 5 (nD d xs.length) (a_ (lX d p xs) (lX d q xs))
 |.all x (.imp (.mem _ b) q),xs=>bO 1 (nD d xs.length)
  (bO 6 (bO 5 (nD d (x::xs).length) (a_ (o9 d xs.length (fT b xs)) (lX d q (x::xs)))) d)
 |.ex x (.and (.mem _ b) q),xs=>bO 8 (bO 1 (o9 d xs.length (fT b xs)) (eJ (lX d q (x::xs)))) d
 |_,_=>ci T
lemma ut{p:vS}(hp:vT p)(xs:vR Nat)(D:∀ v,p.HasFree v->v∈xs):(∀{X:zb}{Y:X->T.c}(d:X->H T),N Y λ a=>L (lX (d a) p xs) (bb (d a)))/\(∀{X:zb}{Y:X->T.c}{d:X->H T}{us:X->vR (H T)},(∀ a,(us a).length=xs.length)->N Y (λ a=>eW (d a))->(∀i<xs.length,N Y λ a=>L ((us a).getD i (ci T)) (d a))-> N Y λ a=>eA T (L (eP (us a)) (lX (d a) p xs)) (an (dY (ci T) xs (us a)) p)):=by
 have jx:∀{ys:vR Nat}{X β:zb}{Y:X->T.c}{Δ:β->T.c}(π:β->X){d:X->H T}{us:X->vR (H T)}{u:β->H T},N Δ (λ s=>Y (π s))->N Δ (λ s=>L (u s) (d (π s)))->(∀i<ys.length,N Y λ a=>L ((us a).getD i (ci T)) (d a))->∀i<ys.length+1,N Δ (λ s=>L ((u s::us (π s)).getD i (ci T)) (d (π s)))
  |_,_,_,_,_,_,_,_,_,_,hu,_,0,_=>hu
  |_,_,_,_,_,π,_,_,_,E,_,o,i+1,hi=>v5 E (vZ π (o i (f_ hi)))
 have m:∀{ys:vR Nat}{x b:Nat}{q:vS},b≠x->(∀ v,(bEx x b q).HasFree v->v∈ys)-> b∈ys/\∀ v,q.HasFree v->v∈x::ys:=λ{_ x _ _} hxb hf=>⟨hf _ ⟨hxb,bh (a4 rfl)⟩,λ v hv=>if e:v=x then e▸cu else b9 _ (hf v ⟨e,a4 hv⟩)⟩
 induction hp generalizing xs with
 |mem x y=>
  have qS:=D x (bh rfl);have U:=D y (a4 rfl)
  exact⟨λ d=>cC ⟨8,by omega⟩ (ju (ru d (i_ U)) (nY d _ _ (i_ qS))) (dk d),
   λ{X Y d us} l _ o=>cZ (wb (nB wm) (aD λ s=>let qZ:=Σ _:X,H T;let i:=kn (w:=λ r:qZ=>a_ r.2 (eP (us r.1))) (O s)
    a6 ((jO (X:=qZ) (d:=λ r=>d r.1) (us:=λ r=>us r.1) qS λ r=>l r.1).2 (O i)) (tf (X:=qZ) (d:=λ r=>d r.1) (u:=zV) (us:=λ r=>us r.1) U (λ r=>l r.1) (V i))))
    (let⟨px,mx⟩:=(jO qS l).1 o
     kk (lo (te U l (λ i h=>tL (o i h)) (tL mx) wm) (tL px)))⟩
 |eq x y=>
  have qS:=D x (bh rfl);have U:=D y (a4 rfl)
  exact⟨λ d=>cC ⟨8,by omega⟩ (ju (nY d _ _ (i_ qS)) (nY d _ _ (i_ U))) (dk d),
   λ{X Y d us} l _ o=>cZ (wb (nB wm) (aD λ s=>let qZ:=Σ _:X,H T;let i:=kn (w:=λ r:qZ=>a_ r.2 (eP (us r.1))) (O s)
    aK (au ((jO (X:=qZ) (d:=λ r=>d r.1) (us:=λ r=>us r.1) qS λ r=>l r.1).2 (V i))) ((jO (X:=qZ) (d:=λ r=>d r.1) (us:=λ r=>us r.1) U λ r=>l r.1).2 (O i))))
    (kk (lo (tL ((jO qS l).1 o).1) (a6 (bE (au wm) (aq _)) (tL ((jO U l).1 o).1))))⟩
 |bot=>exact⟨λ d=>cC ⟨3,by omega⟩ (dk d) (dk d),
  λ{X Y d us} _ _ _=>cZ (let s:=iG (X:=X) (x:=d) (q:=λ a u=>v9 (L u (d a)) T.q) (z:=λ a=>eP (us a)) (uk (Y:=_) (y:=d)) (T.E Y λ a=>L (eP (us a)) (bO 3 (d a) (d a)));v6 (O s) (V s)) (qL wm)⟩
 |and _ _ i1 i2=>
  have⟨qY,s1⟩:=i1 xs λ v h=>D v (bh h);have⟨f,s2⟩:=i2 xs λ v h=>D v (a4 h);exact⟨λ d=>ju (qY d) (f d),λ l G o=>cZ (vX (v6 (V (v5 wn (s1 l G o))) (V (kn wm))) (v6 (V (v5 wn (s2 l G o))) (O (kn wm)))) (lo (v6 (O (v5 wn (s1 l G o))) (V wm)) (v6 (O (v5 wn (s2 l G o))) (O wm)))⟩
 |or _ _ i1 i2=>
  have⟨qY,s1⟩:=i1 xs λ v h=>D v (bh h);have⟨f,s2⟩:=i2 xs λ v h=>D v (a4 h)
  exact⟨λ d=>cC ⟨2,by omega⟩ (cC ⟨0,by omega⟩ (qY d) (f d)) (dk d),λ l G o=>
   let k:=s1 l G o;let j:=s2 l G o;
   cZ (sn wm (aD λ s=>wg (fj (V (O s))) (aD λ q=>fi (v6 (V (v5 (V (V (V q))) (vZ zR k))) (aQ (O q) (O (O (V q)))))) (aD λ q=>eI (v6 (V (v5 (V (V (V q))) (vZ zR j))) (aQ (O q) (O (O (V q))))))))
    (wg wm (lT (di (aq _)) (v6 (O (v5 (V wn) k)) wm))
     (lT (cy (aq _)) (v6 (O (v5 (V wn) j)) wm)))⟩
 |imp _ _ i1 i2=>
  have⟨qY,s1⟩:=i1 xs λ v h=>D v (bh h);have⟨f,s2⟩:=i2 xs λ v h=>D v (a4 h);exact⟨λ d=>cC ⟨5,by omega⟩ (mH d _) (pt (qY d) (f d)),λ l G o=>cZ (wi (v6 (V (v5 (V wn) (s2 l G o))) (va (O wn) (v6 (O (v5 (V wn) (s1 l G o))) wm)))) (u_ (lp l λ i h=>v5 wn (o i h)) (v6 (O (v5 (V wn) (s2 l G o))) (v6 (O wn) (v6 (V (v5 (V wn) (s1 l G o))) wm))))⟩
 |@bAll x b q hxb _ iq=>
  have⟨hb,hq⟩:=m hxb.symm D;have⟨mq,sq⟩:=iq (x::xs) hq
  refine⟨λ d=>cC ⟨1,by omega⟩ (mH d _) (cC ⟨6,by omega⟩ (cC ⟨5,by omega⟩ (mH d _) (pt (ru d (i_ hb)) (mq d))) (dk d)),
   λ{X Y d us} l G o=>let qn:=λ a:X=>bO 6 (bO 5 (nD (d a) (x::xs).length) (a_ (o9 (d a) xs.length (fT b xs)) (lX (d a) q (x::xs)))) (d a);K (λ _=>by dsimp only[eA];rw[aM hxb.symm];rfl) (cZ (b7 (d:=λ a=>dY (ci T) xs (us a) b) (B:=λ a u=>an (S (dY (ci T) xs (us a)) x u) q) (aD λ p=>?_))
    (gT (x:=λ a=>nD (d a) xs.length) (q:=λ a w=>wa λ v=>v9 (L v (qn a)) (L w v)) (z:=λ a=>eP (us a)) (oC (Y:=λ a:X=>vW (Y a) (wa λ u=>v9 (L u (dY (ci T) xs (us a) b)) (an (S (dY (ci T) xs (us a)) x u) q))) (y:=qn)) (lp l λ i h=>tL (o i h)) (b7 (d:=λ a=>qn a) (B:=λ a v=>L (eP (us a)) v) (a9 (y:=λ p=>qn p.1) wm (aD λ s=>?_)))))⟩
  ·have E:=V (V p)
   have J:=bX zT (bX _ (v5 E (vZ zS G)) (v5 E (vZ zS ((jO hb l).1 o).2))) (O p);let S2:=Σ w:X×H T,ah (vI (d w.1));
   have h5:N (λ w:X×H T=>vW (vW (Y w.1) (L (eP (us w.1)) (hT (nD (d w.1) xs.length) λ z=>wa λ v=>v9 (L v (qn w.1)) (L z v)))) (L w.2 (dY (ci T) xs (us w.1) b))) (λ w=>L (a_ w.2 (eP (us w.1))) (bO 5 (nD (d w.1) (x::xs).length) (a_ (o9 (d w.1) xs.length (fT b xs)) (lX (d w.1) q (x::xs))))):=by
    let F5:=λ a:X=>bO 5 (nD (d a) (x::xs).length) (a_ (o9 (d a) xs.length (fT b xs)) (lX (d a) q (x::xs)));
    refine a9 (y:=λ w:X×H T=>d w.1) J (aD λ s=>?_)
    have h1:=pX (X:=S2) (x:=λ s=>F5 s.1.1) (t:=λ s=>vF (d s.1.1) s.2.1) (u:=λ s=>eP (us s.1.1)) (bX (d:=λ s:S2=>qn s.1.1) (λ s:S2=>sm (F5 s.1.1) (vF (d s.1.1) s.2.1)) (O (iG (X:=S2) (x:=λ s=>nD (d s.1.1) xs.length) (q:=λ s w=>wa λ v=>v9 (L v (qn s.1.1)) (L w v)) (z:=λ s=>eP (us s.1.1)) (oC (y:=λ s:S2=>qn s.1.1)) (O (V (V s))))) (e9 (X:=S2) (y:=λ s=>qn s.1.1) (·.2.1) (V (O s))));have a0:=bE (X:=S2) (au (O (O s))) (aq λ s=>eP (us s.1.1));exact a6 (y:=λ s:S2=>F5 s.1.1) a0 h1
   exact v6 (V (sq (us:=λ w:X×H T=>w.2::us w.1) (λ w=>ay Nat.succ (l w.1)) (v5 E (vZ zS G)) (jx zS E J o))) (va h5 (te hb (λ w=>l w.1) (λ i h=>v5 E (vZ zS (o i h))) J (O p)))
  ·let SY:=Σ w:X×H T,ah (vI (qn w.1))
   have E:=V (V (V s));have J:=e9 (y:=λ s:SY=>d s.1.1) (·.2.1) (V (O s));have a1:=sq (us:=λ s:SY=>vF (d s.1.1) s.2.1::us s.1.1) (λ s=>ay Nat.succ (l s.1.1)) (v5 E (vZ (λ s:SY=>s.1.1) G)) (jx (λ s:SY=>s.1.1) E J o);exact aQ (au (O (O s))) (ro (u_ (gG J (lp (λ s:SY=>l s.1.1) λ i h=>v5 E (vZ (λ s:SY=>s.1.1) (o i h)))) (aD λ r=>v6 (O (v5 (V r) a1)) (bX _ (O (V (V (V r)))) (tf hb (λ s:SY=>l s.1.1) (O r))))))
 |@bEx x b q hxb _ iq=>
  have⟨hb,hq⟩:=m hxb.symm D;have⟨mq,sq⟩:=iq (x::xs) hq
  refine⟨λ d=>cC ⟨8,by omega⟩ (ju (ru d (i_ hb)) (mq d)) (dk d),
   λ{X Y d us} l G o=>let qZ:=Σ _:X,H T;let mb:=((jO (d0:=ci T) (d:=d) (us:=us) hb l).1 o).2;let qk:=λ a:X=>bO 1 (o9 (d a) xs.length (fT b xs)) (eJ (lX (d a) q (x::xs)));K (λ _=>by dsimp only[eA];rw[aX hxb.symm];rfl) (cZ
    (wb (nB (x:=qk) (w:=λ a=>eP (us a)) wm) (aD (X:=qZ) λ s=>by
     have i:=kn (x:=λ s:qZ=>o9 (d s.1) xs.length (fT b xs)) (y:=λ s=>lX (d s.1) q (x::xs)) (w:=λ s=>a_ s.2 (eP (us s.1))) (O s);have E:=V (V s);have g:=tf (d0:=ci T) hb (λ s:qZ=>l s.1) (V i);have J:=bX zV (bX (λ s:qZ=>dY (ci T) xs (us s.1) b) (v5 E (vZ zR G)) (v5 E (vZ zR mb))) g
     exact a3 (d:=λ s:qZ=>dY (ci T) xs (us s.1) b) (B:=λ s u=>an (S (dY (ci T) xs (us s.1)) x u) q) zV g (v6 (V (sq (us:=λ s:qZ=>s.2::us s.1) (λ s=>ay Nat.succ (l s.1)) (v5 E (vZ zR G)) (jx zR E J o))) (O i))))
    (e_ (d:=λ a=>dY (ci T) xs (us a) b) (B:=λ a u=>an (S (dY (ci T) xs (us a)) x u) q) wm (aD λ s=>
     let E:=V (V s);let g:=V (O s);
     let J:=bX zV (bX (λ s:qZ=>dY (ci T) xs (us s.1) b) (v5 E (vZ zR G)) (v5 E (vZ zR mb))) g;
     by
      have qY:=te hb (λ s:qZ=>l s.1) (λ i h=>v5 E (vZ zR (o i h))) J g;have f:=v6 (O (sq (us:=λ s:qZ=>s.2::us s.1) (λ s=>ay Nat.succ (l s.1)) (v5 E (vZ zR G)) (jx zR E J o))) (O (O s));have mi:=lo (X:=qZ) (x:=λ s=>o9 (d s.1) xs.length (fT b xs)) (y:=λ s=>lX (d s.1) q (x::xs)) (w:=λ s=>a_ s.2 (eP (us s.1))) qY f
      exact kk (X:=qZ) (x:=λ s=>qk s.1) (u:=zV) (v:=λ s=>eP (us s.1)) mi)))⟩
lemma uv{p:vS}(hp:vT p)(z:Nat){X:zb}{Y:X->T.c}{d o:X->H T}{e:X->Nat->H T}(xs:vR Nat)(l:∀ v,p.HasFree v->v≠z->v∈xs)(qk:N Y λ a=>eW (d a))(qn:N Y λ a=>L (o a) (d a))(jx:∀x∈xs,N Y λ a=>L (e a x) (d a)):N Y (λ a=>L (hT (o a) λ u=>an (S (e a) z u) p) (bb (d a))):=by
 have⟨ms,ss⟩:=ut (T:=T) hp (z::xs) λ v U=>if D:v=z then D▸cu else b9 z (l v U D)
 have h:∀ a u,an (dY (ci T) (z::xs) (u::xs.map (e a))) p=an (S (e a) z u) p :=
  λ a u=>bq λ v U=>by
   by_cases D:v=z;· simp[D,dY]
   simp only[dY,S,if_neg D];have b:=l v U D;clear ss ms l
   induction xs with|nil=>nomatch b|cons y ys ih=>
    simp only[List.map,dY,S];split_ifs with h1
    exacts[ay (e a) h1.symm,ih (λ x G=>jx x (b9 y G)) ((List.mem_cons.mp b).resolve_left h1)]
 have J:N Y (λ a=>L (eP (xs.map (e a))) (bb (d a))):=by
  clear ss ms l h;induction xs with
  |nil=>exact sz d
  |cons y _ ih=>exact pt (ln (jx y cu)) (ih λ x G=>jx x (b9 y G))
 have gI:∀i<xs.length,N Y (λ a=>L ((xs.map (e a)).getD i (ci T)) (d a)):=by
  intro i qS;clear ss ms l h J;induction xs generalizing i with
  |nil=>nomatch qS
  |cons y _ ih=>cases i;exacts[jx y cu,ih (λ x G=>jx x (b9 y G)) _ (f_ qS)]
 have E:∀{β:zb}{Δ:β->T.c}(π:β->X){u:β->H T},N Δ (λ r=>Y (π r))->N Δ (λ r=>L (u r) (o (π r)))-> N Δ (λ r=>eA T (L (a_ (u r) (eP (xs.map (e (π r))))) (lX (d (π r)) p (z::xs))) (an (S (e (π r)) z (u r)) p)):=λ{β Δ} π{u} hG qY=>K (λ r=>ay (eA T _) (h (π r) _)) (ss (us:=λ r=>u r::xs.map (e (π r))) (λ _=>by simp)
   (v5 hG (vZ π qk)) λ i qS=>by
    cases i;exacts[bX u (bX (λ r=>o (π r)) (v5 hG (vZ π qk)) (v5 hG (vZ π qn))) qY,
     v5 hG (vZ π (gI _ (f_ qS)))])
 have qZ:N Y (λ a=>aC (bO 7 (bO 1 (lX (d a) p (z::xs)) (eJ (bO 4 (o a) (eJ (eP (xs.map (e a))))))) (d a)) (hT (o a) λ u=>an (S (e a) z u) p)):=fF (wb (td wm) (aD λ s=>
  let i:=kn (O s);
  po (x:=λ q=>o q.1.1) (y:=λ q=>eJ (eP (xs.map (e q.1.1)))) (O i) (aD λ r=>
   let R:=Σ _:Σ _:X×H T,H T,H T×H T;let eq:=bM (O (O (O r)));let qY:=a6 (au (V eq)) (V (O r));
   gT (dB p z (V wm) (O wm)) qY (v6 (V (E (λ q:R=>q.1.1.1) (V (V (V r))) qY)) (a6 (bE (aq _) (aK (O eq) (fS (V (O (O r)))))) (v5 (V r) (vZ zR (V i))))))))
  (aD λ w=>let s:=iG (dB p z (V wm) (O wm)) (O w);
   pW (lo (v6 (O (E zS (V w) (V s))) (O s)) (gG (V s) (eE (aq _)))))
 exact a6 qZ (cC ⟨7,by omega⟩ (ju (ms d) (cC ⟨4,by omega⟩ (ln qn) (jY J))) (dk d))
abbrev cU:Type:=Σ W:cn,{n:Nat // aH W.ca n}
def b8{T:TV}(l:H T->H T)(W:cn):{n:Nat // aH W.ca n}->H T:=W.wf.fix λ a h=>H.mk (Σ b:{c:{n // aH W.ca n} // aP W.cr c.1 a.1},vI (l (h b.1 b.2))) (λ s=>vW (vY s.1.1.1) (vM (l (h s.1.1 s.1.2)) s.2)) (λ s=>vF (l (h s.1.1 s.1.2)) s.2)
lemma dZ(h:H T->H T)(W:cn)(a:{n:Nat // aH W.ca n}):b8 h W a=H.mk (Σ b:{c:{n // aH W.ca n} // aP W.cr c.1 a.1},vI (h (b8 h W b.1))) (λ s=>vW (vY s.1.1.1) (vM (h (b8 h W s.1.1)) s.2)) (λ s=>vF (h (b8 h W s.1.1)) s.2):=W.wf.fix_eq _ a
def ry(T:TV)(h:H T->H T):H T:=H.mk (Σ s:cU,vI (h (b8 h s.1 s.2))) (λ r=>vW (vW (vW (vY r.1.1.ca) (vY r.1.1.cr)) (vY r.1.2.1)) (vM (h (b8 h r.1.1 r.1.2)) r.2)) (λ r=>vF (h (b8 h r.1.1 r.1.2)) r.2)
def ja(T:TV):H T:=H.mk cU (λ s=>vW (vW (vY s.1.ca) (vY s.1.cr)) (vY s.2.1)) (λ s=>a_ (bC T s.1 s.2) (b8 bb s.1 s.2))
abbrev fZ{T:TV}:=@b8 T bb
abbrev jj(T:TV):=ry T bb
noncomputable def kJ(W:cn):{n:Nat // aH W.ca n}->Ordinal.{0}:=W.wf.fix λ a h=>iSup λ b:{c:{n // aH W.ca n} // aP W.cr c.1 a.1}=>gA (h b.1 b.2)
noncomputable def fU(s:cU):Ordinal.{0}:=kJ s.1 s.2
lemma jK(W:cn){a b:{n // aH W.ca n}}(h:aP W.cr b.1 a.1):fU ⟨W,b⟩ < fU ⟨W,a⟩:=by
 change kJ W b<kJ W a;conv_rhs=>unfold kJ;rw[W.wf.fix_eq]
 exact cT (iV _) (le_ciSup (f:=λ d:{c:{n // aH W.ca n} // aP W.cr c.1 a.1}=>gA (kJ W d.1)) zA ⟨b,h⟩)
lemma vN{X β:zb}{Y:X->T.c}{Q:X×β->T.c}{B:X->T.c}(h:N Y B):N (λ p:X×β=>vW (Y p.1) (Q p)) (λ p=>B p.1):=v5 wn (vZ zS h)
lemma vb(l:H T->H T)(o:N (λ p:H T×H T=>aC p.1 p.2) λ p=>aC (l p.1) (l p.2)){X:zb}{Y:X->T.c}{x y:X->H T}(h:N Y λ a=>aC (x a) (y a)):N Y (λ a=>aC (l (x a)) (l (y a))):=v5 h (vZ (λ a=>(x a,y a)) o)
lemma sB(h:H T->H T)(E:N (λ p:H T×H T=>aC p.1 p.2) λ p=>aC (h p.1) (h p.2)):N (λ p:ah (cU×cU)=>aC (bC T p.1.1.1 p.1.1.2) (bC T p.1.2.1 p.1.2.2)) (λ p=>aC (b8 h p.1.1.1 p.1.1.2) (b8 h p.1.2.1 p.1.2.2)):=by
 refine T.u (dJ (λ p:ah (cU×cU)=>fU p.1.1) fB) (fF ?_ ?_)
 ·refine a9 (K (λ q=>ay (L _) (dZ h q.1.1.1.1 q.1.1.1.2)) wm) (aD λ G=>?_)
  have J:=K (λ _=>congrArg₂ aC (c_ _ _) (c_ _ _)) (V (V (V G)));refine ke (rX (·.2.1.1) J (V (V (O G)))) (aD λ l=>?_)
  let R0:=Σ s:Σ q:ah (cU×cU)×H T,ah (Σ b:{c:{n // aH q.1.1.1.1.ca n} //aP q.1.1.1.1.cr c.1 q.1.1.1.2.1},vI (h (b8 h q.1.1.1.1 b.1))),ah {c:{n // aH s.1.1.1.2.1.ca n} //aP s.1.1.1.2.1.cr c.1 s.1.1.1.2.2.1};have D:=v6 (bK (X:=R0) (ι:=λ r:R0=>{y:ah (cU×cU) // fU y.1.1<fU r.1.1.1.1.1}) (B:=λ _ u=>v9 (aC (bC T u.1.1.1.1 u.1.1.1.2) (bC T u.1.1.2.1 u.1.1.2.2)) (aC (b8 h u.1.1.1.1 u.1.1.1.2) (b8 h u.1.1.2.1 u.1.1.2.2))) (λ r=>⟨bp (⟨r.1.1.1.1.1.1,r.1.2.1.1.1⟩,⟨r.1.1.1.1.2.1,r.2.1.1⟩),jK _ r.1.2.1.1.2⟩) (O (V (V (V l))))) (O (O l));refine a9 (aQ (vb h E D) (bo (X:=R0) (x:=λ r=>r.1.1.2) (y:=λ r=>h (b8 h r.1.1.1.1.1.1 r.1.2.1.1.1)) (·.1.2.1.2) (O (V (O (V l)))) (O (O (V l))))) (aD λ o=>?_)
  exact K (λ _=>ay (L _) (dZ h _ _).symm) (bo (X:=Σ r:R0,ah (vI (h (b8 h r.1.1.1.1.2.1 r.2.1.1)))) (x:=λ v=>v.1.1.1.2) (y:=λ v=>H.mk (Σ b:{c:{n // aH v.1.1.1.1.1.2.1.ca n} //aP v.1.1.1.1.1.2.1.cr c.1 v.1.1.1.1.1.2.2.1},vI (h (b8 h v.1.1.1.1.1.2.1 b.1))) (λ s=>vW (vY s.1.1.1) (vM (h (b8 h v.1.1.1.1.1.2.1 s.1.1)) s.2)) λ s=>vF (h (b8 h v.1.1.1.1.1.2.1 s.1.1)) s.2) (λ v=>⟨v.1.2.1,v.2.1⟩) (vX (V (O (V o))) (V (O o))) (O (O o)))
 ·refine a9 (K (λ q=>ay (L _) (dZ h q.1.1.2.1 q.1.1.2.2)) wm) (aD λ G=>?_)
  have J:=K (λ _=>congrArg₂ aC (c_ _ _) (c_ _ _)) (V (V (V G)));refine ke (rY (·.2.1.1) J (V (V (O G)))) (aD λ l=>?_)
  let R0:=Σ s:Σ q:ah (cU×cU)×H T,ah (Σ b:{c:{n // aH q.1.1.2.1.ca n} //aP q.1.1.2.1.cr c.1 q.1.1.2.2.1},vI (h (b8 h q.1.1.2.1 b.1))),ah {c:{n // aH s.1.1.1.1.1.ca n} //aP s.1.1.1.1.1.cr c.1 s.1.1.1.1.2.1};have D:=v6 (bK (ι:=λ r:R0=>{y:ah (cU×cU) // fU y.1.1<fU r.1.1.1.1.1}) (B:=λ _ u=>v9 (aC (bC T u.1.1.1.1 u.1.1.1.2) (bC T u.1.1.2.1 u.1.1.2.2)) (aC (b8 h u.1.1.1.1 u.1.1.1.2) (b8 h u.1.1.2.1 u.1.1.2.2))) (λ r:R0=>⟨bp ((⟨r.1.1.1.1.1.1,r.2.1.1⟩:cU),(⟨r.1.1.1.1.2.1,r.1.2.1.1.1⟩:cU)),jK _ r.2.1.2⟩) (O (V (V (V l))))) (O (O l));refine a9 (aQ (au (vb h E D)) (bo (X:=R0) (x:=λ r=>r.1.1.2) (y:=λ r=>h (b8 h r.1.1.1.1.2.1 r.1.2.1.1.1)) (·.1.2.1.2) (O (V (O (V l)))) (O (O (V l))))) (aD λ o=>?_)
  exact K (λ _=>ay (L _) (dZ h _ _).symm) (bo (X:=Σ r:R0,ah (vI (h (b8 h r.1.1.1.1.1.1 r.2.1.1)))) (x:=λ v=>v.1.1.1.2) (y:=λ v=>H.mk (Σ b:{c:{n // aH v.1.1.1.1.1.1.1.ca n} //aP v.1.1.1.1.1.1.1.cr c.1 v.1.1.1.1.1.1.2.1},vI (h (b8 h v.1.1.1.1.1.1.1 b.1))) (λ s=>vW (vY s.1.1.1) (vM (h (b8 h v.1.1.1.1.1.1.1 s.1.1)) s.2)) λ s=>vF (h (b8 h v.1.1.1.1.1.1.1 s.1.1)) s.2) (λ v=>⟨v.1.2.1,v.2.1⟩) (vX (V (O (V o))) (V (O o))) (O (O o)))
lemma pZ(h:H T->H T)(D:N (λ x:H T=>eW x) λ x=>eW (h x)):N (λ _:ah cU=>T.e) (λ s=>eW (b8 h s.1.1 s.1.2)):=T.u (dJ (λ s:ah cU=>fU s.1) fB) (b7 (a9 (K (λ p=>ay (L _) (dZ h p.1.1.1 p.1.1.2)) wm) (b7 (aD λ l=>
   let Q0:=(Σ p:ah cU×H T,ah (Σ b:{c:{n // aH p.1.1.1.ca n} // aP p.1.1.1.cr c.1 p.1.1.2.1},vI (h (b8 h p.1.1.1 b.1))))×H T
   a9 (bX (B:=λ(q:Q0) u=>L u (h (b8 h q.1.1.1.1.1 q.1.2.1.1.1))) (λ q:Q0=>q.2) (bX (B:=λ(q:Q0) w=>wa λ u=>v9 (L u w) (L u (h (b8 h q.1.1.1.1.1 q.1.2.1.1.1)))) (λ q:Q0=>q.1.1.2) (v5 (v6 (bK (ι:=λ q:Q0=>{y:ah cU // fU y.1<fU q.1.1.1.1}) (B:=λ _ u=>v9 T.e (eW (b8 h u.1.1.1 u.1.1.2))) (λ q:Q0=>⟨bp ⟨q.1.1.1.1.1,q.1.2.1.1.1⟩,jK _ q.1.2.1.1.2⟩) (O (V (V (V l))))) (T.k _)) (vZ (λ q:Q0=>b8 h q.1.1.1.1.1 q.1.2.1.1.1) D)) (bo (X:=Q0) (x:=λ q=>q.1.1.2) (y:=λ q=>h (b8 h q.1.1.1.1.1 q.1.2.1.1.1)) (·.1.2.1.2) (O (V (O (V l)))) (O (O (V l))))) (O l))
   (aD λ o=>
    let R0:=Σ q:Q0,ah (vI (h (b8 h q.1.1.1.1.1 q.1.2.1.1.1)))
    K (λ _=>ay (L _) (dZ h _ _).symm)
     (bo (X:=R0) (x:=λ r=>r.1.2) (y:=λ r=>H.mk (Σ b:{c:{n // aH r.1.1.1.1.1.1.ca n} //aP r.1.1.1.1.1.1.cr c.1 r.1.1.1.1.1.2.1},vI (h (b8 h r.1.1.1.1.1.1 b.1))) (λ s=>vW (vY s.1.1.1) (vM (h (b8 h r.1.1.1.1.1.1 s.1.1)) s.2)) λ s=>vF (h (b8 h r.1.1.1.1.1.1 s.1.1)) s.2) (λ r=>⟨r.1.1.2.1.1,r.2.1⟩)
     (vX (V (V (O (V (V o))))) (V (O o))) (O (O o))))))))
lemma nZ(h:H T->H T)(l:N (λ x:H T=>eW x) λ x=>eW (h x)):N (λ _:aA=>T.e) (λ _=>eW (ry T h)):=b7 (a9 wm (b7 (aD λ o=>
  let Q0:=(Σ _:aA×H T,ah (Σ s:cU,vI (h (b8 h s.1 s.2))))×H T
  a9 (bX (B:=λ(q:Q0) u=>L u (h (b8 h q.1.2.1.1.1 q.1.2.1.1.2))) (λ q:Q0=>q.2) (bX (B:=λ(q:Q0) w=>wa λ u=>v9 (L u w) (L u (h (b8 h q.1.2.1.1.1 q.1.2.1.1.2)))) (λ q:Q0=>q.1.1.2) (v5 (v5 (T.k _) (vZ (λ q:Q0=>bp q.1.2.1.1) (pZ h l))) (vZ _ l)) (bo (X:=Q0) (y:=λ q=>h (b8 h q.1.2.1.1.1 q.1.2.1.1.2)) (·.1.2.1.2) (O (V (O (V o)))) (O (O (V o))))) (O o))
   (aD λ D=>bo (X:=Σ q:Q0,ah (vI (h (b8 h q.1.2.1.1.1 q.1.2.1.1.2)))) (x:=λ r=>r.1.2) (y:=λ _=>ry T h) (λ r=>⟨r.1.1.2.1.1,r.2.1⟩)
    (vX (V (V (O (V (V D))))) (V (O D))) (O (O D))))))
lemma uS{X:zb}{Y:X->T.c}{e:X->Nat->H T}(a:Nat)(D:N Y λ i=>aC (e i a) (qC T)):N Y (λ i=>an (e i) (isOrdinalF a)):=vX (K (λ _=>(aM (by omega)).symm) (b7 (aD λ l=>a9 (aQ (v5 (V l) (vZ zS D)) (O l)) (K (λ _=>by symm;rw[aM (by omega),bl]) (b7 (d:=λ s:Σ _:X×H T,ah cU=>s.1.2) (B:=λ s u=>an (S (S (e s.1.1) (a+1) s.1.2) (a+2) u) (mem (a+2) a)) (K (λ q=>by show L q.2 (e q.1.1.1 a)=_;dsimp only[an];rw[bl,aV _ _ _ _ (by omega),aV _ _ _ _ (by omega)]) (aD λ h=>
       let Q0:=(Σ _:X×H T,ah cU)×H T
       a9 (K (λ _=>ay (L _) (c_ _ _)) (aQ (O (O (V h))) (O h)))
        (aD λ o=>
         let R0:=Σ q:Q0,ah {c:{n // aH q.1.2.1.1.ca n} // aP q.1.2.1.1.cr c.1 q.1.2.1.2.1}
         aQ (au (v5 (V (V (V (V o)))) (vZ (λ r:R0=>r.1.1.1.1) D)))
          (bo (x:=λ r:R0=>r.1.2) (y:=λ _=>qC T) (λ r:R0=>⟨r.1.1.2.1.1,r.2.1.1⟩) (vX (V (V (O (V (V o))))) (V (O o)))
           (O (O o)))))))))))
  (K (λ _=>(aM (by omega)).symm) (b7 (aD λ l=>a9 (aQ (v5 (V l) (vZ zS D)) (O l)) (K (λ _=>by dsimp only[isTransF];symm;rw[aM (by omega),bl])
     (b7 (d:=λ s:Σ _:X×H T,ah cU=>s.1.2) (B:=λ s u=>an (S (S (e s.1.1) (a+1) s.1.2) (a+1+1) u) (bAll (a+1+2) (a+1+1) (mem (a+1+2) (a+1)))) (K (λ _=>by symm;rw[aM (by omega),bl])
       (b7 (d:=λ p:(Σ _:X×H T,ah cU)×H T=>p.2) (B:=λ p w=>an (S (S (S (e p.1.1.1) (a+1) p.1.1.2) (a+1+1) p.2) (a+1+2) w) (mem (a+1+2) (a+1))) (K (λ _=>by simp(discharger:=omega)only[an,aN,aI])
       (aD λ h=>
        let Q0:=((Σ _:X×H T,ah cU)×H T)×H T;have E:=O (O (V (V h)))
        aQ (au E) (bX (λ q:Q0=>q.2) (bX (λ q:Q0=>q.1.2) (nW (λ q:Q0=>q.1.1.2.1.1) λ q:Q0=>q.1.1.2.1.2)
         (aQ E (O (V h)))) (O h)))))))))))
lemma uw{X:zb}{Y:X->T.c}{e:X->Nat->H T}(a m:Nat)(qk:N Y λ i=>aC (e i a) (qC T))(n:N Y λ i=>aC (e i m) (jj T)):N Y (λ i=>an (e i) (isLStageF a m)):=by
 let b:=max a m;let k:=max (b+1) a
 have G:=uS a qk;have E:N Y (λ i=>aC (S (e i) (b+1) (ja T) a) (qC T)):=K (λ _=>by rw[aV _ _ _ _ (by omega)]) qk
 have jx:N Y (λ i=>an (S (e i) (b+1) (ja T)) (isFuncOnF (b+1) a)):=vX (K (λ _=>(aM (by omega)).symm) (b7 (a9 (y:=λ _=>ja T) (K (λ _=>by rw[bl]) wm) (aD λ s=>K (λ _=>by symm;rw[aX (by omega),aV _ _ _ _ (by omega)])
      (let S0:=Σ _:X×H T,ah cU;a3 (λ s:S0=>bC T s.2.1.1 s.2.1.2)
       (aQ (au (v5 (V (V s)) (vZ (λ s:S0=>s.1.1) E))) (bo (y:=λ _=>qC T) (λ s:S0=>s.2.1) (V (O s)) (aq _)))
       (bU (λ s:S0=>fZ s.2.1.1 s.2.1.2) (jz (e:=λ s:S0=>S (S (S (S (e s.1.1) (b+1) (ja T)) (k+1) s.1.2) (k+2) (bC T s.2.1.1 s.2.1.2)) (k+3) (fZ s.2.1.1 s.2.1.2)) (k+1) (k+2) (k+3) (K (λ _=>by dsimp only[b,k];simp(discharger:=omega)only[aN,aI];rfl) (O (O s))))))))))
   (vX (K (λ _=>(aM (by omega)).symm) (b7 (a9 (aQ (vN E) wm) (aD λ s=>bU (λ s=>fZ s.2.1.1 s.2.1.2) (cm (b+1) (k+2) (k+3) (K (λ _=>by simp+zetaDelta(discharger:=omega)only[aN,aI])
       (bo (y:=λ _=>ja T) (·.2.1) (V (O s))
        (bE (O (O s)) (aq _)))))))))
    (K (λ _=>(aM (by omega)).symm) (b7 (wd (wd (wi (aD λ q=>
     let Q0:=((X×H T)×H T)×H T;have p1:N (iN q) (λ q:Q0=>L (a_ q.1.1.2 q.1.2) (ja T)):=K (λ _=>by dsimp only[b,k];simp(discharger:=omega)only[aN,aI]) (cW (b+1) (k+2) (k+3) (V (O q)));have p2:N (iN q) (λ q:Q0=>L (a_ q.1.1.2 q.2) (ja T)):=K (λ _=>by dsimp only[b,k];simp(discharger:=omega)only[aN,aI]) (cW (b+1) (k+2) (k+4) (O (O q)));a9 p1 (aD λ r1=>a9 (v5 (V r1) (vZ zR p2))
       (aD λ r=>let i1:=bM (O (O (V r)));let i2:=bM (O (O r))
        K (λ _=>by dsimp only[an,b,k];simp(discharger:=omega)only[aN,aI])
         (aK (O i1) (aK (v5 (aK (au (V i1)) (V i2)) (vZ (λ r:Σ _:Σ _:Q0,ah cU,ah cU=>bp (r.1.2.1,r.2.1)) (sB bb (mG wo))))
          (au (O i2)))))))))))))
 have o:∀{β:zb}{Δ:β->T.c}{f:β->Nat->H T}(c s:Nat),b+1<c->c<s->s<b+6->(j:β->cU)->N Δ (λ i=>vW (vW (vY (j i).1.ca) (vY (j i).1.cr)) (vY (j i).2.1))->(∀ i,f i (b+1)=ja T)-> N Δ (λ i=>L (f i (b+7)) (bb (fZ (j i).1 (j i).2)))-> N Δ (λ i=>an (S (f i) c (bC T (j i).1 (j i).2)) (ex s (ex (b+6) (aZ (hasPairF (b+1) c s) (aZ (isDefF (b+6) s) (mem (b+7) (b+6))))))):=λ{β Δ f} c s _ _ _ j cN hf hz=>
  let g:=λ i:β=>S (S (S (f i) c (bC T (j i).1 (j i).2)) s (fZ (j i).1 (j i).2)) (b+6) (bb (fZ (j i).1 (j i).2))
  bU (λ i=>fZ (j i).1 (j i).2) (bU (λ i=>bb (fZ (j i).1 (j i).2)) (vX (cm (e:=g) (b+1) c s (K (λ i=>by dsimp only[g,b]at *;rw[aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl,aV _ _ _ _ (by omega),bl,aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),hf i];rfl)
    (bo (y:=λ _=>ja T) j cN (aq _))))
   (vX (su (e:=g) (b+6) s (K (λ _=>by simp only[g,S];split_ifs<;>first|rfl|omega) (aq _)))
    (K (λ _=>by dsimp only[an,b];simp(discharger:=omega)only[aN,aI]) hz))))
 have l:∀{β:zb}{Δ:β->T.c}{f:β->Nat->H T}{B:β->T.c}(c s:Nat),b+1<c->c<s->s<b+6->(∀ i,f i (b+1)=ja T)-> N Δ (λ i=>an (f i) (ex s (ex (b+6) (aZ (hasPairF (b+1) c s) (aZ (isDefF (b+6) s) (mem (b+7) (b+6)))))))-> N (λ r:Σ _:β,ah cU=>vW (Δ r.1) (vW (vW (vW (vY r.2.1.1.ca) (vY r.2.1.1.cr)) (vY r.2.1.2.1)) (vW (aC (f r.1 c) (bC T r.2.1.1 r.2.1.2)) (L (f r.1 (b+7)) (bb (fZ r.2.1.1 r.2.1.2)))))) (λ r=>B r.1)-> N Δ B:=λ{β Δ f B} c s _ _ _ hf h hB=>wb h (wb wm (aD λ U=>
  let R2:=Σ _:Σ _:β,H T,H T;let g:=λ r:R2=>S (S (f r.1.1) s r.1.2) (b+6) r.2
  have hp:N _ (λ r:R2=>L (a_ (f r.1.1 c) r.1.2) (ja T)):=K (λ r=>by dsimp only[g,b]at *;rw[aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl,aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),hf r.1.1]) (cW (e:=g) (b+1) c s (V (O U)));have qS:N _ (λ r:R2=>L (f r.1.1 (b+7)) (bb r.1.2)):=aQ (K (λ _=>by dsimp only[g,b]at *;rw[bl,aV _ _ _ _ (by omega),bl]) (sy (e:=g) (b+6) s (V (O (O U))))) (K (λ _=>by dsimp only[g,an,b]at *;rw[aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl]) (O (O (O U))))
  a9 hp (aD λ J=>
   let ic:=bM (O (O J))
   v5 (vX (V (V (V J))) (vX (V (O J)) (vX (V ic) (aQ (mG (O ic)) (v5 (V J) (vZ zR qS))))))
    (vZ (λ r:Σ _:R2,ah cU=>(⟨r.1.1.1,r.2⟩:Σ _:β,ah cU)) hB))))
 refine vX G (bU (λ _=>ja T) (vX jx (vX ?_ ?_)))
 ·refine K (λ _=>(aM (by omega)).symm) (b7 (wd (wi (wd (K (λ _=>by dsimp only[iff,an,b,k]at *;simp(discharger:=omega)only[aN,aI];rfl)
    (cZ ?_ ?_))))))
  ·refine aD λ p=>a9 (y:=λ _=>ja T) (K (λ _=>by dsimp only[b,k]at *;simp(discharger:=omega)only[aN,aI];rfl)
    (cW (b+1) (b+2) (b+4) (O (V p)))) (aD λ s=>?_)
   have D:=bM (O (O s));refine a9 (K (λ _=>ay (L _) (dZ bb _ _)) (aQ (O D) (O (V s)))) (aD λ r=>?_);let R:=Σ u:Σ _:((X×H T)×H T)×H T,ah cU,ah (Σ c:{c:{k // aH u.2.1.1.ca k} // aP u.2.1.1.cr c.1 u.2.1.2.1},vI (bb (fZ (T:=T) u.2.1.1 c.1)))
   have qY:=a6 (au (O (O r))) (e9 (y:=λ q:R=>bb (fZ q.1.2.1.1 q.2.1.1.1)) (·.2.1.2) (O (V (O r))));exact K (λ _=>by symm;rw[aX (by omega)];simp(discharger:=omega)only[b,aN,aI]) (a3 (d:=λ q:R=>q.1.1.1.1.2) (B:=λ q u=>an (S (S (S (S (S (e q.1.1.1.1.1) (b+1) (ja T)) (b+2) q.1.1.1.1.2) (b+4) q.1.1.1.2) (b+7) q.1.1.2) (b+3) u) (ex (b+5) (ex (b+6) (aZ (hasPairF (b+1) (b+3) (b+5)) (aZ (isDefF (b+6) (b+5)) (mem (b+7) (b+6))))))) (λ q:R=>bC T q.1.2.1.1 q.2.1.1.1) (aQ (au (v5 (V r) (vZ zR (V D)))) (K (λ _=>ay (L _) (c_ _ _).symm) (bo (y:=λ _=>H.mk _ _ _) (λ q:R=>q.2.1.1) (V (V (O r))) (aq _)))) (o (Δ:=_) (f:=λ q:R=>S (S (S (S (e q.1.1.1.1.1) (b+1) (ja T)) (b+2) q.1.1.1.1.2) (b+4) q.1.1.1.2) (b+7) q.1.1.2) (b+3) (b+5) (by omega) (by omega) (by omega) (λ q=>⟨q.1.2.1.1,q.2.1.1.1⟩) (vX (V (V (O (V r)))) (V (V (O r)))) (λ _=>by simp(discharger:=omega)only[b,aN,aI]) (K (λ _=>by simp(discharger:=omega)only[b,aN]) qY)))
  ·refine aD λ p=>a9 (y:=λ _=>ja T) (K (λ _=>by dsimp only[b,k]at *;simp(discharger:=omega)only[aN,aI];rfl)
    (cW (b+1) (b+2) (b+4) (O (V p)))) (aD λ s=>?_)
   have D:=bM (O (O s));let S0:=Σ _:((X×H T)×H T)×H T,ah cU
   exact e_ (X:=S0) (d:=λ s=>s.1.1.1.2) (B:=λ s u=>an (S (S (S (S (S (e s.1.1.1.1) (b+1) (ja T)) (b+2) s.1.1.1.2) (b+4) s.1.1.2) (b+7) s.1.2) (b+3) u) (ex (b+5) (ex (b+6) (aZ (hasPairF (b+1) (b+3) (b+5)) (aZ (isDefF (b+6) (b+5)) (mem (b+7) (b+6))))))) (K (λ _=>by rw[aX (by omega)];simp(discharger:=omega)only[b,aN,aI]) (O (V s))) (l (b+3) (b+5) (by omega) (by omega) (by omega) (λ _=>by simp(discharger:=omega)only[b,aN,aI]) (O wm)
     (aD λ r=>let R':=Σ _:(Σ _:(Σ _:((X×H T)×H T)×H T,ah cU),H T),ah cU;a9 (X:=R') (y:=λ q=>H.mk {c:{k // aH q.1.1.2.1.1.ca k} // aP q.1.1.2.1.1.cr c.1 q.1.1.2.1.2.1} (λ c=>vY c.1.1) λ c=>bC T q.1.1.2.1.1 c.1) (K (λ _=>ay (L _) (c_ _ _)) (aQ (v5 (V (V r)) (vZ (λ q:R'=>q.1.1) (V D))) (V (O (V r))))) (aD λ v=>
      let V':=Σ q:R',ah {c:{k // aH q.1.1.2.1.1.ca k} // aP q.1.1.2.1.1.cr c.1 q.1.1.2.1.2.1}
      a9 (X:=V') (y:=λ v=>bb (fZ v.1.1.1.2.1.1 v.2.1.1)) (aQ (mG (v5 (aK (au (v5 (V v) (vZ (zR:V'->R') (K (λ q=>ay (λ u=>aC u (bC T q.2.1.1 q.2.1.2)) (bl _ _ _)) (V (O (O r))))))) (O (O v))) (vZ (λ v:Σ q:R',ah {c:{k // aH q.1.1.2.1.1.ca k} // aP q.1.1.2.1.1.cr c.1 q.1.1.2.1.2.1}=>bp (v.1.2.1,(⟨v.1.1.1.2.1.1,v.2.1.1⟩:cU))) (sB bb (mG wo))))) (K (λ _=>by simp(discharger:=omega)only[b,aN,aI];rfl)
        (v5 (V v) (vZ (zR:V'->R') (O (O (O r)))))))
       (aD λ w=>aQ (au (v5 (V (V (V (V w)))) (vZ (λ w:Σ v:V',ah (vI (bb (fZ v.1.1.1.2.1.1 v.2.1.1)))=>w.1.1.1.1) (O D))))
        (K (λ w=>ay (L w.1.1.1.1.1.2) (dZ (T:=T) bb w.1.1.1.1.2.1.1 w.1.1.1.1.2.1.2).symm) (by
         let W':=Σ v:V',ah (vI (bb (fZ (T:=T) v.1.1.1.2.1.1 v.2.1.1)));exact a6 (au (O (O w))) (e9 (X:=W') (y:=λ w=>H.mk (Σ c:{c:{k // aH w.1.1.1.1.2.1.1.ca k} // aP w.1.1.1.1.2.1.1.cr c.1 w.1.1.1.1.2.1.2.1},vI (bb (fZ w.1.1.1.1.2.1.1 c.1))) (λ s=>vW (vY s.1.1.1) (vM (bb (fZ w.1.1.1.1.2.1.1 s.1.1)) s.2)) λ s=>vF (bb (fZ w.1.1.1.1.2.1.1 s.1.1)) s.2) (λ w=>⟨w.1.2.1,w.2.1⟩) (vX (V (O (V w))) (V (O w))))))))))
 ·refine wd (K (λ _=>by dsimp only[iff,an,b,k]at *;simp(discharger:=omega)only[aN,aI];rfl)
   (cZ ?_ ?_))
  ·refine a9 (y:=λ _:X×H T=>jj T) (aQ (vN n) wm) (aD λ s=>?_)
   let qZ:=Σ _:X×H T,ah (Σ c:cU,vI (bb (fZ (T:=T) c.1 c.2)))
   have qY:N _ (λ q:qZ=>L q.1.2 (bb (fZ q.2.1.1.1 q.2.1.1.2))):=a6 (au (O (O s))) (e9 (y:=λ q:qZ=>bb (fZ q.2.1.1.1 q.2.1.1.2)) (·.2.1.2) (O (V (O s))));let t:=λ q:qZ=>S (S (e q.1.1) (b+1) (ja T)) (b+7) q.1.2
   exact K (λ _=>by symm;rw[aX (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega)]) (a3 (d:=λ q:qZ=>e q.1.1 a) (B:=λ q u=>an (S (t q) (b+2) u) (ex (b+4) (ex (b+6) (aZ (hasPairF (b+1) (b+2) (b+4)) (aZ (isDefF (b+6) (b+4)) (mem (b+7) (b+6))))))) (λ q:qZ=>bC T q.2.1.1.1 q.2.1.1.2) (aQ (au (v5 (V (V s)) (vZ (λ q:qZ=>q.1.1) qk))) (bo (y:=λ _=>qC T) (·.2.1.1) (V (V (O s))) (aq _))) (o (f:=t) (b+2) (b+4) (by omega) (by omega) (by omega) (·.2.1.1) (V (V (O s))) (λ _=>(aV _ _ _ _ (by omega)).trans (bl _ _ _)) (K (λ q=>ay (λ u=>L u (bb (fZ q.2.1.1.1 q.2.1.1.2))) (bl _ _ _).symm) qY)))
  ·let qn:=λ p:X×H T=>S (S (e p.1) (b+1) (ja T)) (b+7) p.2
   exact e_ (d:=λ p:X×H T=>e p.1 a) (B:=λ p u=>an (S (qn p) (b+2) u) (ex (b+4) (ex (b+6) (aZ (hasPairF (b+1) (b+2) (b+4)) (aZ (isDefF (b+6) (b+4)) (mem (b+7) (b+6))))))) (K (λ _=>by rw[aX (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega)]) wm) (l (f:=λ q:Σ _:X×H T,H T=>S (qn q.1) (b+2) q.2) (b+2) (b+4) (by omega) (by omega) (by omega) (λ _=>(aV _ _ _ _ (by omega)).trans ((aV _ _ _ _ (by omega)).trans (bl _ _ _))) (O wm)
     (aD λ r=>let R2:=Σ _:Σ _:X×H T,H T,ah cU;a9 (X:=R2) (y:=λ r=>bb (fZ r.2.1.1 r.2.1.2)) (K (λ r=>ay (λ u=>L u (bb (fZ r.2.1.1 r.2.1.2))) ((aV _ _ _ _ (by omega)).trans (bl _ _ _)))
      (O (O (O r)))) (aD λ w=>
      let W2:=Σ r:R2,ah (vI (bb (fZ r.2.1.1 r.2.1.2)))
      aQ (au (v5 (V (V (V (V w)))) (vZ (λ w:W2=>w.1.1.1.1) n)))
       (a6 (au (O (O w))) (e9 (X:=W2) (y:=λ _=>jj T) (λ w=>⟨w.1.2.1,w.2.1⟩)
        (vX (V (O (V w))) (V (O w))))))))
lemma uT{p:vS}(qZ:vT p){m:Nat}(h:p.maxVar<m):∀{X:zb}{Y:X->T.c}{e:X->Nat->H T},N Y (λ a=>eW (e a m))->(∀ v,p.HasFree v->N Y λ a=>L (e a v) (e a m))-> N Y (λ a=>eA T (an (e a) (p.relativize m)) (an (e a) p)):=by
 have qY:∀{x b:Nat}{q:vS}(g:x≠b)(i:(bEx x b q).maxVar<m)(iq:q.maxVar<m->∀{X:zb} {Y:X->T.c}{e:X->Nat->H T},N Y (λ a=>eW (e a m))->(∀v,q.HasFree v->N Y λ a=>L (e a v) (e a m))-> N Y λ a=>eA T (an (e a) (q.relativize m)) (an (e a) q)){X β:zb}{Y:X->T.c}{Δ:β->T.c}{e:X->Nat->H T}(d:N Y λ a=>eW (e a m))(f:∀v,(bEx x b q).HasFree v->N Y λ a=>L (e a v) (e a m))(π:β->X)(u:β->H T)(hG:N Δ λ s=>Y (π s))(j:N Δ λ s=>L (u s) (e (π s) b)),x<m/\b<m/\N Δ (λ s=>L (u s) (e (π s) m))/\ N Δ (λ s=>eA T (an (S (e (π s)) x (u s)) (q.relativize m))
   (an (S (e (π s)) x (u s)) q)):=λ{x b q} g i iq{_ _ _ _ e} d f π u hG j=>by
  have G:x<m:=aR (cc _ _) i;have J:b<m:=aR (by simp only[bEx,maxVar];omega) i;have D:=bX u (bX (λ s=>e (π s) b) (v5 hG (vZ π d)) (v5 hG (vZ π (f b ⟨g.symm,bh (a4 rfl)⟩)))) j;refine⟨G,J,D,iq (aR (by simp only[bEx,maxVar];omega) i) (K (λ _=>by rw[aV _ _ _ _ (by omega)]) (v5 hG (vZ π d))) λ v qS=>?_⟩
  by_cases jx:v=x
  ·subst jx;exact K (λ _=>by rw[bl,aV _ _ _ _ (by omega)]) D
  ·exact K (λ _=>by rw[aV _ _ _ _ jx,aV _ _ _ _ (by omega)])
    (v5 hG (vZ π (f v ⟨jx,a4 qS⟩)))
 induction qZ with
 |mem _ _|eq _ _|bot=>intro _ _ _ _ _;exact cZ wm wm
 |and _ _ i1 i2=>
  intro _ _ _ d f;let l:=i1 (aR (cc _ _) h) d (f ·<|.inl ·)
  let o:=i2 (aR (cj _ _) h) d (f ·<|.inr ·);exact cZ (vX (v6 (V (v5 wn l)) (V wm)) (v6 (V (v5 wn o)) (O wm))) (vX (v6 (O (v5 wn l)) (V wm)) (v6 (O (v5 wn o)) (O wm)))
 |or _ _ i1 i2=>
  intro _ _ _ d f;let l:=i1 (aR (cc _ _) h) d (f ·<|.inl ·)
  let o:=i2 (aR (cj _ _) h) d (f ·<|.inr ·);exact cZ (wg wm (fi (v6 (V (v5 (V wn) l)) wm)) (eI (v6 (V (v5 (V wn) o)) wm))) (wg wm (fi (v6 (O (v5 (V wn) l)) wm)) (eI (v6 (O (v5 (V wn) o)) wm)))
 |imp _ _ i1 i2=>
  intro _ _ _ d f;let l:=i1 (aR (cc _ _) h) d (f ·<|.inl ·)
  let o:=i2 (aR (cj _ _) h) d (f ·<|.inr ·);exact cZ (wi (v6 (V (v5 (V wn) o)) (v6 (O wn) (v6 (O (v5 (V wn) l)) wm)))) (wi (v6 (O (v5 (V wn) o)) (v6 (O wn) (v6 (V (v5 (V wn) l)) wm))))
 |@bAll x b q g _ iq=>
  intro X Y e d f;have E:=λ{β Δ} π u hG j=>qY (β:=β) (Δ:=Δ) g h iq d f π u hG j;have G:x<m:=aR (cc _ _) h;have J:b<m:=aR (by simp only[bAll,maxVar];omega) h
  exact K (λ _=>by simp(discharger:=omega)only[bAll,relativize,an,aN,aI]) (cZ (A:=λ a=>wa λ u=>v9 (L u (e a m)) (v9 (L u (e a b)) (an (S (e a) x u) (q.relativize m)))) (B:=λ a=>wa λ u=>v9 (L u (e a b)) (an (S (e a) x u) q)) (b7 (let⟨_,_,D,sb⟩:=E (β:=X×H T) zS zT (V wn) wm;v6 (V sb) (v6 (bX zT (O wn) D) wm)))
   (b7 (wi (v6 (O (E (β:=X×H T) zS zT (V (V wn)) wm).2.2.2) (bX zT (O (V wn)) wm)))))
 |@bEx x b q g _ iq=>
  intro X Y e d f;have E:=λ{β Δ} π u hG j=>qY (β:=β) (Δ:=Δ) g h iq d f π u hG j;have G:x<m:=aR (cc _ _) h;have J:b<m:=aR (by simp only[bEx,maxVar];omega) h;exact K (λ _=>by simp(discharger:=omega)only[bEx,relativize,an,aN,aI]) (cZ (A:=λ a=>v8 λ u=>vW (L u (e a m)) (vW (L u (e a b)) (an (S (e a) x u) (q.relativize m)))) (B:=λ a=>v8 λ u=>vW (L u (e a b)) (an (S (e a) x u) q)) (e_ wm (aD λ s=>a3 (λ s:Σ _:X,H T=>s.2) (V (O (O s))) (v6 (V (E (β:=Σ _:X,H T) zR zV (V (V s)) (V (O (O s)))).2.2.2) (O (O (O s)))))) (e_ wm (aD λ s=>let⟨_,_,D,sb⟩:=E (β:=Σ _:X,H T) zR zV (V (V s)) (V (O s));a3 zV D (vX (V (O s)) (v6 (O sb) (O (O s)))))))
end s6
section s7
open Formula
variable {T:TV}
def Wk{T:TV}{X β:zb}(Y:X->T.c)(Δ:β->T.c)(π:β->X):Prop:=∀{P:X->T.c},N Y P->N Δ (λ b=>P (π b))
lemma aL{X:zb}{Y:X->T.c}:Wk Y Y id:=λ h=>h
lemma qD{X β o:zb}{Γ₀:X->T.c}{Y:β->T.c}{Δ:o->T.c}{π:β->X}(g:Wk Γ₀ Y π)(l:o->β)(h:N Δ λ c=>Y (l c)):Wk Γ₀ Δ (π∘l):=λ p=>v5 h (vZ l (g p))
lemma gV{X β:zb}{Γ₀:X->T.c}{Y A B:β->T.c}{π:β->X}(g:Wk Γ₀ Y π)(f:∀{l:zb}{Δ:l->T.c}{h:l->β},Wk Γ₀ Δ (π∘h)->N Δ (λ c=>A (h c))->N Δ λ c=>B (h c)):N Y (λ b=>v9 (A b) (B b)):=wi (f (qD g id wn) wm)
lemma lq{X β:zb}{Γ₀:X->T.c}{Y A B:β->T.c}{π:β->X}(g:Wk Γ₀ Y π)(o:∀{l:zb}{Δ:l->T.c}{h:l->β},Wk Γ₀ Δ (π∘h)->N Δ (λ c=>A (h c))->N Δ λ c=>B (h c))(D:∀{l:zb}{Δ:l->T.c}{h:l->β},Wk Γ₀ Δ (π∘h)->N Δ (λ c=>B (h c))->N Δ λ c=>A (h c)):N Y (λ b=>eA T (A b) (B b)):=vX (gV g o) (gV g D)
lemma jb{X β:zb}{Γ₀:X->T.c}{Y A B C:β->T.c}{π:β->X}(g:Wk Γ₀ Y π)(h:N Y λ b=>wk (A b) (B b))(D:∀{o:zb}{Δ:o->T.c}{l:o->β},Wk Γ₀ Δ (π∘l)->N Δ (λ c=>A (l c))->N Δ λ c=>C (l c))(E:∀{o:zb}{Δ:o->T.c}{l:o->β},Wk Γ₀ Δ (π∘l)->N Δ (λ c=>B (l c))->N Δ λ c=>C (l c)):N Y C:=wg h (D (qD g id wn) wm) (E (qD g id wn) wm)
lemma gH{X β:zb}{Γ₀:X->T.c}{Y:β->T.c}{π:β->X}(g:Wk Γ₀ Y π)(d:β->H T){B:β->H T->T.c}(f:∀{h:zb}{Δ:h->T.c}{l:h->β},Wk Γ₀ Δ (π∘l)->∀x:h->H T,N Δ (λ c=>L (x c) (d (l c)))->N Δ λ c=>B (l c) (x c)):N Y (λ b=>wa λ x=>v9 (L x (d b)) (B b x)):=b7 (f (qD g zS wn) zT wm)
lemma dh{X β:zb}{Γ₀:X->T.c}{Y C:β->T.c}{π:β->X}(g:Wk Γ₀ Y π){d:β->H T}{B:β->H T->T.c}(h:N Y λ b=>v8 λ x=>vW (L x (d b)) (B b x))(f:∀{o:zb}{Δ:o->T.c}{l:o->β},Wk Γ₀ Δ (π∘l)->∀x:o->H T,N Δ (λ c=>L (x c) (d (l c)))->N Δ (λ c=>B (l c) (x c))-> N Δ λ c=>C (l c)):N Y C:=wb h (f (qD g zR wn) zV (V wm) (O wm))
lemma d_{X β:zb}{Γ₀:X->T.c}{Y C:β->T.c}{π:β->X}(g:Wk Γ₀ Y π){x y:β->H T}(h:N Y λ b=>L (x b) (y b))(f:∀{o:zb}{Δ:o->T.c}{l:o->β},Wk Γ₀ Δ (π∘l)->∀i:(c:o)->vI (y (l c)),N Δ (λ c=>vM (y (l c)) (i c))-> N Δ (λ c=>aC (x (l c)) (vF (y (l c)) (i c)))->N Δ λ c=>C (l c)):N Y C:=a9 h (f (qD g zR wn) (·.2.1) (V wm) (O wm))
lemma o_{X β:zb}{Γ₀:X->T.c}{Y C:β->T.c}{π:β->X}(g:Wk Γ₀ Y π){Q:β->Prop}(h:N Y λ b=>T.v (Q b))(f:∀{o:zb}{Δ:o->T.c}{l:o->β},Wk Γ₀ Δ (π∘l)->(∀ c,Q (l c))->N Δ λ c=>C (l c)):N Y C:=T.qj h (f (qD g Subtype.val wo) Subtype.prop)
lemma vv{X β:zb}{Γ₀:X->T.c}{Y C:β->T.c}{π:β->X}(g:Wk Γ₀ Y π){Q:β->Prop}(h:∀ b p,T.d p (Y b)->Q b)(f:∀{o:zb}{Δ:o->T.c}{l:o->β},Wk Γ₀ Δ (π∘l)->(∀ c,Q (l c))->N Δ λ c=>C (l c)):N Y C:=o_ g (T.l h) f
lemma f6{X β:zb}{Γ₀:X->T.c}{Y C:β->T.c}{π:β->X}(g:Wk Γ₀ Y π){m n:β->Nat}(h:N Y λ b=>aC (ai T (m b)) (ai T (n b)))(f:∀{o:zb}{Δ:o->T.c}{l:o->β},Wk Γ₀ Δ (π∘l)->(∀ c,m (l c)=n (l c))->N Δ λ c=>C (l c)):N Y C:=vv g (λ b p D=>bL (v_ h b p D)) f
lemma uU{X β:zb}{Γ₀:X->T.c}{Y C:β->T.c}{π:β->X}(g:Wk Γ₀ Y π){m n:β->Nat}(h:N Y λ b=>L (ai T (m b)) (ai T (n b)))(f:∀{o:zb}{Δ:o->T.c}{l:o->β},Wk Γ₀ Δ (π∘l)->(∀ c,m (l c)<n (l c))->N Δ λ c=>C (l c)):N Y C:=vv g (λ b p D=>oy.mp (v_ h b p D)) f
lemma vw{X β:zb}{Γ₀:X->T.c}{Y C:β->T.c}{π:β->X}(g:Wk Γ₀ Y π){x y:β->Nat}(E:N Y λ b=>vY (x b))(G:N Y λ b=>vY (y b))(J:∀{o:zb}{Δ:o->T.c}{l:o->β},Wk Γ₀ Δ (π∘l)->(∀ c,x (l c)=y (l c))->N Δ λ c=>C (l c))(jx:∀{o:zb}{Δ:o->T.c}{l:o->β},Wk Γ₀ Δ (π∘l)->(∀ c,x (l c)≠y (l c))->N Δ λ c=>C (l c)):N Y C:=jb g (v5 (vX E G) (vZ (λ b=>bp (x b,y b)) T.N)) (λ D h=>o_ D h J) (λ D h=>o_ D h jx)
lemma mN{X β:zb}{Γ₀:X->T.c}{Y:β->T.c}{π:β->X}(g:Wk Γ₀ Y π){x y:β->H T}(D:∀{h:zb}{Δ:h->T.c}{l:h->β},Wk Γ₀ Δ (π∘l)->∀z:h->H T,N Δ (λ c=>L (z c) (x (l c)))->N Δ λ c=>L (z c) (y (l c)))(o:∀{h:zb}{Δ:h->T.c}{l:h->β},Wk Γ₀ Δ (π∘l)->∀z:h->H T,N Δ (λ c=>L (z c) (y (l c)))->N Δ λ c=>L (z c) (x (l c))):N Y (λ b=>aC (x b) (y b)):=fF (D (qD g zS wn) zT wm) (o (qD g zS wn) zT wm)
lemma gJ{X:zb}{Y:X->T.c}{d:X->H T}{B:X->H T->T.c}(h:N Y λ a=>wa λ x=>v9 (L x (d a)) (B a x)){x:X->H T}(l:N Y λ a=>L (x a) (d a)):N Y (λ a=>B a (x a)):=bX x h l
lemma rz{X:zb}{Y:X->T.c}{m x y:X->H T}(l:N Y λ a=>eW (m a))(o:N Y λ a=>L (x a) (m a))(h:N Y λ a=>L (y a) (x a)):N Y (λ a=>L (y a) (m a)):=gJ (gJ l o) h
lemma p8{X:zb}{Y:X->T.c}{x y a b:X->H T}(qY:N Y λ s=>L (a s) (x s))(E:N Y λ s=>L (b s) (y s)):N Y (λ s=>L (a_ (a s) (b s)) (bO 4 (x s) (y s))):=d_ aL qY λ g l o G=>d_ aL (g E) λ h J jx D=>bo (λ c=>(l _,J c)) (vX (h o) jx) (bE (h G) D)
lemma jL{X:zb}{Y:X->T.c}{x y:X->H T}(h:N Y λ a=>aC (x a) (y a)):N Y (λ a=>aC (ee (x a)) (ee (y a))):=mN aL (λ g _ z=>jb g (jG z) (λ l a=>fD (aQ (l h) a)) λ l a=>f9 (eE (aK a (l h)))) (λ g _ z=>jb g (jG z) (λ l a=>fD (aQ (au (l h)) a)) λ l a=>f9 (eE (aK a (au (l h)))))
lemma vz{X:zb}{Y:X->T.c}:N Y (λ _=>eW (bR T)):=by have o:N (λ p:aA×ah Nat=>vW T.e (vY p.2.1)) (λ p=>wa λ u=>v9 (L u (ai T p.2.1)) (L u (bR T))):=T.t (Y:=λ _:aA=>T.e) (B:=λ _ k=>wa λ u=>v9 (L u (ai T k)) (L u (bR T))) (gH aL _ λ _ _ h=>kh h) (aD λ q=>gH aL _ λ g _ u=>jb g (jG u) (λ l a=>gJ (l (O (O q))) a) λ l a=>a6 (au a) (a8 (l (V (O q)))));exact gH aL _ λ _ _ x=>d_ aL x λ _ n hn ex=>gH aL _ λ g _ z=>gJ (v5 (vX (T.k _) (g hn)) (vZ (λ c=>(aJ,bp (n _))) o)) (aQ (g ex) z)
lemma jB{X:zb}{Y:X->T.c}{g:X->Nat->H T}{n:X->Nat}{y:X->H T}(h:N Y λ a=>L (a_ (ai T (n a)) (y a)) (dM T (g a))):N Y (λ a=>aC (y a) (g a (n a))):=d_ aL h λ _ _ _ ek=>
  have ij:=bM ek
  f6 aL (V ij) λ l o=>K (λ c=>ay (aC _) (ay (g _) (o c).symm)) (l (O ij))
lemma hJ(f:Nat->H T){x y:Nat}(v:H T)(h:y=x):S f x v y=v:=f0 h
lemma gK(f:Nat->H T){x y:Nat}(v:H T)(h:y≠x):S f x v y=f y:=fM h
lemma vA{X:Type}[Primcodable X]{c:X->vU}{f g:X →. Nat}(l:ad c)(h:Partrec f)(o:Partrec g):Partrec (λ a=>bif c a then f a else g a):=((Partrec.nat_casesOn_right (dN l (aU 1) (aU 0)) (aU (none:af Nat)) ((h.map (Computable.option_some.comp jk).to₂).comp kR).to₂).bind (Partrec.nat_casesOn_right (dN (option_isSome.comp snd).to_comp (aU 0) (aU 1)) (Computable.option_getD jk (aU 0))
  ((o.comp kR).comp kR).to₂).to₂).of_eq λ a=>by cases c a<;>simp
lemma oE(W:cn){a:Nat}(o:aH W.ca a):¬aP W.cr a a:=(show ∀x:{n // aH W.ca n},¬aP W.cr x.1 x.1 from λ x=>W.wf.induction (C:=λ x=>¬aP W.cr x.1 x.1) x λ y l h=>l y h h) ⟨a,o⟩
lemma rA{A:Nat->Prop}{R:Nat->Nat->Prop}{ca cr:Nat}(h:∀ n,(1∈(ap ca).eval n↔A n)/\(1∈(ap ca).eval n\/0∈(ap ca).eval n))(l:∀ m n,(1∈(ap cr).eval (Nat.pair m n)↔R m n)/\(1∈(ap cr).eval (Nat.pair m n)\/0∈(ap cr).eval (Nat.pair m n)))(tr:∀{a b c},A a->A b->A c->R a b->R b c->R a c)(ext:∀{a b},A a->A b->(∀ c,A c->(R c a↔R c b))->a=b)(wf:aY λ a b:{n // A n}=>R a.1 b.1):∃W:cn,(∀ n,aH W.ca n↔A n)/\(∀ m n,aP W.cr m n↔R m n):=⟨⟨ca,cr,λ n=>(h n).2,λ m n=>(l m n).2,λ{a b c} h1 h2 h3 r1 r2=>(l a c).1.mpr (tr ((h a).1.mp h1) ((h b).1.mp h2) ((h c).1.mp h3) ((l a b).1.mp r1) ((l b c).1.mp r2)),λ{a b} h1 h2 he=>ext ((h a).1.mp h1) ((h b).1.mp h2) λ c o=>((l c a).1.symm.trans (he c ((h c).1.mpr o))).trans (l c b).1,jl (λ r=>(l _ _).1.mp r) (dJ (λ x:{n // aH ca n}=>(⟨x.1,(h x.1).1.mp x.2⟩:{n // A n})) wf)⟩,λ n=>(h n).1,λ m n=>(l m n).1⟩
lemma oF(P:Nat->Prop){F:Nat->Part Nat}(h:Partrec F)(o:∀ n,(1∈F n↔P n)/\(1∈F n\/0∈F n)):∃c,∀ n,(1∈(ap c).eval n↔P n)/\(1∈(ap c).eval n\/0∈(ap c).eval n):=by
 rcases gh (Partrec.nat_iff.mp h)with⟨c,l⟩;exact⟨a7 c,λ n=>by rw[bV,l];exact o n⟩
lemma mm{X:Type}[Primcodable X]{a b:X->Nat}(D:ad a)(l:ad b){f g:X->Part Nat}(o:Partrec f)(E:Partrec g):Partrec (λ x=>if a x=b x then f x else g x):=
 (vA (cV.to_comp.comp D l) o E).of_eq λ x=>by
  by_cases h:a x=b x
  ·simp only[h,Nat.beq_refl,cond_true,↓reduceIte]
  ·simp only[h,Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h),cond_false,↓reduceIte]
lemma ko(W:cn):∃W':cn,(∀ n,aH W'.ca n↔n=0\/aH W.ca (n-1))/\(∀ m n,aP W'.cr m n↔(m>0/\n=0/\aH W.ca (m-1))\/(m>0/\n>0/\aP W.cr (m-1) (n-1))):=by
 have o:∀(c:Nat){x:Nat->Nat},ad x->Partrec (λ n=>(ap c).eval (x n)):=λ c{_} hx=>Code.eval_part.comp (aU (ap c)) hx;have u1:=(fst.comp zU).to_comp;have u2:=(snd.comp zU).to_comp;have l:=pred.to_comp
 rcases oF (λ n=>n=0\/aH W.ca (n-1)) (mm oi (aU 0) (Partrec.const' (de 1)) (o W.ca l))
  (λ n=>by cases n with|zero=>exact⟨iff_of_true (ge 1) (bh rfl),bh (ge 1)⟩|succ n=>exact⟨⟨a4,λ h=>h.resolve_left (dQ n)⟩,W.da n⟩)with⟨ca,ha⟩
 rcases oF (λ q=>((unpair q).1>0/\(unpair q).2=0/\aH W.ca ((unpair q).1-1))\/((unpair q).1>0/\(unpair q).2>0/\aP W.cr ((unpair q).1-1) ((unpair q).2-1))) (mm u1 (aU 0) (Partrec.const' (de 0)) (mm u2 (aU 0) (o W.ca (l.comp u1)) (o W.cr (zK.to_comp.comp (l.comp u1) (l.comp u2)))))
  (λ q=>by
   rcases e1:(unpair q).1 with _|m;· simp
   rcases e2:(unpair q).2 with _|n
   ·simp only[dQ,if_false,if_true,Nat.succ_pos,zy];exact⟨by simp[aH],W.da m⟩
   ·simp only[dQ,if_false,Nat.succ_pos,zy];exact⟨by simp[aP],W.dr m n⟩)with⟨cr,hr⟩
 exact rA ha (λ m n=>by have h:=hr (Nat.pair m n);simp only[zn]at h;exact h)
  (λ{a b c} ha hb D r1 r2=>by
   rcases r1 with⟨_,rfl,_⟩|⟨_,_,h1⟩<;>rcases r2 with⟨_,rfl,_⟩|⟨_,_,h2⟩
   any_goals omega
   ·exact bh ⟨by omega,rfl,ha.resolve_left (by omega)⟩
   ·exact a4 ⟨by omega,by omega,W.tr (ha.resolve_left (by omega))
     (hb.resolve_left (by omega)) (D.resolve_left (by omega)) h1 h2⟩)
  (λ{a b} ha hb he=>by
   rcases a with _|a<;>rcases b with _|b
   ·rfl
   ·exact iB (oE W (hb.resolve_left (by omega))
     (by simpa using(he (b+1) hb).mp (bh ⟨by omega,rfl,hb.resolve_left (by omega)⟩)))
   ·exact iB (oE W (ha.resolve_left (by omega))
     (by simpa using(he (a+1) ha).mpr (bh ⟨by omega,rfl,ha.resolve_left (by omega)⟩)))
   ·congr 1;exact W.ext (ha.resolve_left (by omega)) (hb.resolve_left (by omega)) λ c D=>by
     simpa using he (c+1) (a4 D))
  (by
   let R:{n // n=0\/aH W.ca (n-1)}->{n // n=0\/aH W.ca (n-1)}->Prop:=λ a b=>(a.1>0/\b.1=0/\aH W.ca (a.1-1))\/(a.1>0/\b.1>0/\aP W.cr (a.1-1) (b.1-1))
   have E:∀x:{n // aH W.ca n},Acc R ⟨x.1+1,a4 x.2⟩:=λ x=>W.wf.induction (C:=λ x=>Acc R ⟨x.1+1,a4 x.2⟩) x λ _ ih=>
     ⟨_,λ⟨z,hz⟩ r=>by
      dsimp only[R]at r;rcases z with _|z;· rcases r with⟨k,_⟩|⟨k,_⟩<;>omega
      exact ih ⟨z,hz.resolve_left (by omega)⟩ (by obtain⟨_,k,_⟩|⟨_,_,d⟩:=r;exacts[absurd k (dQ _),d])⟩
   exact⟨λ⟨a,ha'⟩=>by
    rcases a with _|a
    ·exact⟨_,λ⟨z,hz⟩ r=>by
      dsimp only[R]at r;rcases z with _|z;· rcases r with⟨k,_⟩|⟨k,_⟩<;>omega
      exact E ⟨z,hz.resolve_left (by omega)⟩⟩
    ·exact E ⟨a,ha'.resolve_left (by omega)⟩⟩)
noncomputable def uV(W:cn):cn:=(ko W).choose
def pi(W:cn)(u1 i1 j1 u2 i2 j2:Nat):Prop:=(u1=u2/\(i1 < i2\/(i1=i2/\j1<j2)))\/(u1≠u2/\(u1=0\/u2=1\/(2<=u1/\2<=u2/\aP W.cr (u1-2) (u2-2))))
lemma kK(W:cn)(D:∀ k,aH W.ca k):∃E:cn,(∀ q,aH E.ca q)/\(∀ p q,aP E.cr p q↔pi W (unpair p).1 (unpair (unpair p).2).1 (unpair (unpair p).2).2 (unpair q).1 (unpair (unpair q).2).1 (unpair (unpair q).2).2):=by
 have u1:=(fst.comp zU).to_comp;have u2:=(snd.comp zU).to_comp;have qn:=pred.to_comp;have i:Partrec (λ _:Nat=>(de 0:Part Nat)):=Partrec.const' (de 0);have g:Partrec (λ _:Nat=>(de 1:Part Nat)):=Partrec.const' (de 1)
 have qY:∀{a b:Nat->Nat},ad a->ad b ->
  Partrec (λ x=>if a x<b x then(de 1:Part Nat)else de 0):=λ{a b} ha hb=>by
  refine(mm (nat_sub.to_comp.comp hb ha) (aU 0) i g).of_eq λ x=>?_
  by_cases l:a x<b x<;>simp[l,Nat.sub_eq_zero_iff_le]
 have qk:=u1.comp u1;have f:=u1.comp u2;have i1:=u1.comp (u2.comp u1);have i2:=u1.comp (u2.comp u2);have j1:=u2.comp (u2.comp u1);have j2:=u2.comp (u2.comp u2);rcases oF (λ _=>True) g (λ _=>by simp)with⟨ca,ha⟩
 have ag:∃cr,∀ q,(1∈(ap cr).eval q↔pi W (unpair (unpair q).1).1 (unpair (unpair (unpair q).1).2).1 (unpair (unpair (unpair q).1).2).2 (unpair (unpair q).2).1 (unpair (unpair (unpair q).2).2).1 (unpair (unpair (unpair q).2).2).2)/\(1∈(ap cr).eval q\/0∈(ap cr).eval q):=oF (λ q=>pi W (unpair (unpair q).1).1 (unpair (unpair (unpair q).1).2).1 (unpair (unpair (unpair q).1).2).2 (unpair (unpair q).2).1 (unpair (unpair (unpair q).2).2).1 (unpair (unpair (unpair q).2).2).2) (mm qk f (mm i1 i2 (qY j1 j2) (qY i1 i2)) (mm qk (aU 0) g (mm f (aU 1) g (mm qk (aU 1) i (mm f (aU 0) i (Code.eval_part.comp (aU (ap W.cr)) (zK.to_comp.comp (qn.comp (qn.comp qk)) (qn.comp (qn.comp f)))))))))
  (λ q=>by
   dsimp only[pi];by_cases o:(unpair (unpair q).1).1=(unpair (unpair q).2).1
   ·rw[if_pos o]
    by_cases ei:(unpair (unpair (unpair q).1).2).1 =
     (unpair (unpair (unpair q).2).2).1
    ·rw[if_pos ei];by_cases lj:(unpair (unpair (unpair q).1).2).2 <
      (unpair (unpair (unpair q).2).2).2<;>simp[o,ei,lj]
    ·rw[if_neg ei];by_cases li:(unpair (unpair (unpair q).1).2).1 <
      (unpair (unpair (unpair q).2).2).1<;>simp[o,ei,li]
   ·rw[if_neg o]
    by_cases jx:(unpair (unpair q).1).1=0;· rw[if_pos jx];exact⟨iff_of_true (ge 1) (a4 ⟨o,bh jx⟩),bh (ge 1)⟩
    rw[if_neg jx];by_cases qS:(unpair (unpair q).2).1=1;· rw[if_pos qS];exact⟨iff_of_true (ge 1) (a4 ⟨o,a4 (bh qS)⟩),bh (ge 1)⟩
    rw[if_neg qS];by_cases qZ:(unpair (unpair q).1).1=1;· rw[if_pos qZ];exact⟨iff_of_false (by simp) (by rintro(⟨e,_⟩|⟨_,h|h|⟨_,_,_⟩⟩)<;>omega),a4 (ge 0)⟩
    rw[if_neg qZ];by_cases b0:(unpair (unpair q).2).1=0;· rw[if_pos b0];exact⟨iff_of_false (by simp) (by rintro(⟨e,_⟩|⟨_,h|h|⟨_,_,_⟩⟩)<;>omega),a4 (ge 0)⟩
    rw[if_neg b0];have a2:2<=(unpair (unpair q).1).1:=by omega
    have ab:2<=(unpair (unpair q).2).1:=by omega
    have sb:∀x:Nat,x-1-1=x-2:=λ _=>by omega
    refine⟨⟨λ h=>a4 ⟨o,a4 (a4 ⟨a2,ab,by simpa[sb,aP]using h⟩)⟩,
     λ r=>by obtain⟨k,_⟩|⟨_,k|k|⟨_,_,d⟩⟩:=r;exacts[absurd k o,absurd k jx,absurd k qS,by simpa[sb,aP]using d]⟩,
     by simpa[sb,aP]using W.dr ((unpair (unpair q).1).1-2) ((unpair (unpair q).2).1-2)⟩)
 obtain⟨cr,hr⟩:=ag
 have G:∀{p},¬pi W (unpair p).1 (unpair (unpair p).2).1 (unpair (unpair p).2).2 (unpair p).1 (unpair (unpair p).2).1
  (unpair (unpair p).2).2:=by rintro p (⟨_,h|⟨_,h⟩⟩|⟨h,_⟩)<;>omega
 rcases rA (A:=λ _=>True) ha
  (λ m n=>by have h:=hr (Nat.pair m n);simp only[zn]at h;exact h)
  (λ{_ _ _} _ _ _ r1 r2=>by
   rcases r1 with⟨J,l1⟩|⟨n1,h1⟩<;>rcases r2 with⟨U,l2⟩|⟨n2,h2⟩
   ·exact bh ⟨J.trans U,by omega⟩
   ·exact a4 ⟨J▸n2,J▸h2⟩
   ·exact a4 ⟨U▸n1,U▸h1⟩
   ·rcases h1 with h1|h1|⟨x2,_,d1⟩
    ·exact a4 ⟨by rcases h2 with h2|h2|⟨_,_,_⟩<;>omega,bh h1⟩
    ·rcases h2 with h2|h2|⟨_,_,_⟩
     ·omega
     ·exact a4 ⟨by omega,a4 (bh h2)⟩
     ·omega
    ·rcases h2 with h2|h2|⟨_,z2,d2⟩
     ·omega
     ·exact a4 ⟨by omega,a4 (bh h2)⟩
     ·exact a4 ⟨λ e=>oE W (D _) (e▸W.tr (D _) (D _) (D _) d1 d2),
       a4 (a4 ⟨x2,z2,W.tr (D _) (D _) (D _) d1 d2⟩)⟩)
  (λ{a b} _ _ he=>by
   have pe:∀{x y},unpair x=unpair y->x=y:=λ{x y} h=>by rw[←zu x,←zu y,h]
   have o:(unpair a).1=(unpair b).1:=by
    by_contra h
    by_cases jx:(unpair a).1=0;· exact G ((he a trivial).mpr (a4 ⟨h,bh jx⟩))
    by_cases b0:(unpair b).1=0;· exact G ((he b trivial).mp (a4 ⟨Ne.symm h,bh b0⟩))
    by_cases qS:(unpair b).1=1;· exact G ((he a trivial).mpr (a4 ⟨h,a4 (bh qS)⟩))
    by_cases qZ:(unpair a).1=1;· exact G ((he b trivial).mp (a4 ⟨Ne.symm h,a4 (bh qZ)⟩))
    have:=W.ext (D ((unpair a).1-2)) (D ((unpair b).1-2)) λ c _=>⟨λ r=>by
     rcases(he (Nat.pair (c+2) 0) trivial).mp
      (a4 ⟨λ e=>oE W (D c) (by simp only[zn]at e;simpa[←e]using r),
       a4 (a4 ⟨by simp,by omega,by simpa using r⟩)⟩)
      with⟨ec,_⟩|⟨_,k|k|⟨_,_,d⟩⟩
     ·simp only[zn]at ec;exact iB (G ((he b trivial).mp (a4 ⟨Ne.symm h,a4 (a4 ⟨by omega,by omega,by simpa[←ec]using r⟩)⟩)))
     ·simp at k
     ·exact iB (qS k)
     ·simpa using d,λ r=>by
     rcases(he (Nat.pair (c+2) 0) trivial).mpr
      (a4 ⟨λ e=>oE W (D c) (by simp only[zn]at e;simpa[←e]using r),
       a4 (a4 ⟨by simp,by omega,by simpa using r⟩)⟩)
      with⟨ec,_⟩|⟨_,k|k|⟨_,_,d⟩⟩
     ·simp only[zn]at ec;exact iB (G ((he a trivial).mpr (a4 ⟨h,a4 (a4 ⟨by omega,by omega,by simpa[←ec]using r⟩)⟩)))
     ·simp at k
     ·exact iB (qZ k)
     ·simpa using d⟩
    omega
   have J:(unpair (unpair a).2).1=(unpair (unpair b).2).1:=by
    by_contra h;rcases lt_or_gt_of_ne h with l|l
    ·exact G ((he a trivial).mpr (bh ⟨o,bh l⟩))
    ·exact G ((he b trivial).mp (bh ⟨o.symm,bh l⟩))
   have U:(unpair (unpair a).2).2=(unpair (unpair b).2).2:=by
    by_contra h;rcases lt_or_gt_of_ne h with l|l
    ·exact G ((he a trivial).mpr (bh ⟨o,a4 ⟨J,l⟩⟩))
    ·exact G ((he b trivial).mp (bh ⟨o.symm,a4 ⟨J.symm,l⟩⟩))
   exact pe (Prod.ext o (pe (Prod.ext J U))))
  (by
   let R0:Nat->Nat->Prop:=λ x y=>x≠y/\(x=0\/y=1\/2<=x/\2<=y/\aP W.cr (x-2) (y-2));have jx:Acc R0 0:=⟨_,λ _⟨_,_⟩=>by omega⟩
   have ps:∀x:{n // aH W.ca n},Acc R0 (x.1+2):=λ x=>
    W.wf.induction (C:=λ x=>Acc R0 (x.1+2)) x λ _ ih=>⟨_,λ z⟨_,h⟩=>by
     rcases z with _|_|z;· exact jx
     ·omega
     ·exact ih ⟨z,D z⟩ (by rcases h with k|k|⟨_,_,d⟩<;>[omega;omega;exact d])⟩
   have ac:∀ u,u≠1->Acc R0 u
    |0,_=>jx|1,h=>iB (h rfl)|z+2,_=>ps ⟨z,D z⟩
   have w0:aY R0:=⟨λ u=>if h:u=1 then h▸⟨_,λ y⟨n,_⟩=>ac y n⟩else ac u h⟩;let w3:=(Prod.lex ⟨R0,w0⟩ (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf;refine jl (λ{x y} r=>?_) (dJ (λ x:{_n:Nat // True}=>((unpair x.1).1,unpair (unpair x.1).2)) w3)
   rcases r with⟨e,l|⟨J,l⟩⟩|h
   ·show Prod.Lex _ _ _ _;dsimp only;rw[e];exact Prod.Lex.right _ (Prod.Lex.left _ _ l)
   ·show Prod.Lex _ _ _ _;dsimp only
    rw[e,←Prod.eta (unpair (unpair x.1).2),←Prod.eta (unpair (unpair y.1).2),J];exact Prod.Lex.right _ (Prod.Lex.right _ l)
   ·exact Prod.Lex.left _ _ h)with⟨E,h1,h2⟩
 exact⟨E,λ q=>(h1 q).mpr trivial,h2⟩
structure jh where
 w:cn
 h:∀ k,aH w.ca k
noncomputable def gW:jh :=
 have ex:∃W:cn,∀ k,aH W.ca k:=by
  have E:Partrec (λ _:Nat=>(de 0:Part Nat)):=Partrec.const' (de 0);have o:Partrec (λ _:Nat=>(de 1:Part Nat)):=Partrec.const' (de 1);rcases oF (λ _=>True) o (λ _=>by simp)with⟨ca,D⟩
  rcases oF (λ q=>(unpair q).1<(unpair q).2)
   (mm (nat_sub.to_comp.comp (snd.comp zU).to_comp (fst.comp zU).to_comp) (aU 0) E o)
   (λ q=>if l:(unpair q).1<(unpair q).2 then by rw[if_neg (by omega)];exact⟨iff_of_true (ge 1) l,bh (ge 1)⟩else by rw[if_pos (by omega)];exact⟨iff_of_false (by simp) l,a4 (ge 0)⟩)
   with⟨cr,hr⟩
  rcases rA (A:=λ _=>True) (R:=(· < ·)) D
   (λ m n=>by have h:=hr (Nat.pair m n);simp only[zn]at h;exact h) (λ _ _ _=>Nat.lt_trans)
   (λ{a b} _ _ he=>by by_contra h;rcases lt_or_gt_of_ne h with l|l;exacts[zJ _ ((he a trivial).mpr l),zJ _ ((he b trivial).mp l)])
   (jl (λ h=>h) (dJ Subtype.val Nat.lt_wfRel.wf))with⟨W,h1,_⟩
  exact⟨W,λ k=>(h1 k).mpr trivial⟩
 ⟨ex.choose,ex.choose_spec⟩
noncomputable def mO(U:jh):cn:=(kK U.w U.h).choose
lemma rB(U:jh)(q:Nat):aH (mO U).ca q:=(kK U.w U.h).choose_spec.1 q
lemma n7(U:jh)(p q:Nat):aP (mO U).cr p q↔pi U.w (unpair p).1 (unpair (unpair p).2).1 (unpair (unpair p).2).2 (unpair q).1 (unpair (unpair q).2).1 (unpair (unpair q).2).2:=(kK U.w U.h).choose_spec.2 p q
lemma vB(U:jh){u1 i1 j1 u2 i2 j2:Nat}(h:pi U.w u1 i1 j1 u2 i2 j2):aP (mO U).cr (Nat.pair u1 (Nat.pair i1 j1)) (Nat.pair u2 (Nat.pair i2 j2)):=by exact(n7 U _ _).mpr (by simpa only[zn]using h)
lemma sC{X:zb}{Y:X->T.c}{b x y:X->H T}(l:N Y λ a=>L (x a) (bb (b a)))(h:N Y λ a=>L (y a) (bb (b a))):N Y (λ a=>L (hH (x a) (y a)) (bb (b a))):=by simpa only[bO]using cC ⟨0,by omega⟩ l h
lemma p_{X:zb}{Y:X->T.c}{b x y:X->H T}(o:N Y λ a=>L (x a) (bb (b a)))(h:N Y λ a=>L (y a) (bb (b a))):N Y (λ a=>L (ji (x a) (y a)) (bb (b a))):=a6 (mN aL (λ _ _ z=>sn z (jb aL (fj (V wm)) (λ g l=>fD (aQ l (g (O wm)))) λ g r=>f9 (aQ r (g (O wm))))) λ _ _ z=>jb aL (kU z) (λ _ l=>lT (di (aq _)) l) λ _ r=>lT (cy (aq _)) r) (cC ⟨2,by omega⟩ (sC o h) (sC o h))
noncomputable def vL(T:TV)(U:jh)(u i j:Nat):H T:=b8 bb (mO U) ⟨Nat.pair u (Nat.pair i j),rB U _⟩
lemma n8(U:jh){u i j:Nat}{X:zb}{Y:X->T.c}{z:X->H T}(h:N Y λ a=>L (z a) (vL T U u i j)):N Y (λ a=>L (z a) (jj T)):=d_ aL (K (λ _=>ay (L _) (dZ bb (mO U) ⟨Nat.pair u (Nat.pair i j),rB U _⟩)) h) λ _ s hs ez=>bo (y:=λ _=>jj T) (λ c=>⟨⟨mO U,(s c).1.1⟩,(s c).2⟩) (vX (vX (vX (aS (mO U).ca) (aS (mO U).cr)) (V hs)) (O hs)) ez
lemma qP(U:jh){X:zb}{Y:X->T.c}{u i j:X->Nat}:N Y (λ a=>eW (vL T U (u a) (i a) (j a))):=v5 (T.k Y) (vZ (λ a=>bp (⟨mO U,⟨Nat.pair (u a) (Nat.pair (i a) (j a)),rB U _⟩⟩:cU)) (pZ bb (nC wo)))
lemma tP(U:jh){i1 i2:Nat}{X:zb}{Y:X->T.c}{u1 u2 j1 j2:X->Nat}{z:X->H T}(E:∀ a,pi U.w (u1 a) i1 (j1 a) (u2 a) i2 (j2 a))(D:N Y λ a=>vY (u1 a))(h:N Y λ a=>vY (j1 a))(G:N Y λ a=>L (z a) (bb (vL T U (u1 a) i1 (j1 a)))):N Y (λ a=>L (z a) (vL T U (u2 a) i2 (j2 a))):=
 have np:=dy Nat.pair zK.to_comp.to₂ D (dy Nat.pair zK.to_comp.to₂ (aS i1) h)
 d_ aL G λ g s l o=>K (λ _=>ay (L _) (dZ bb _ _).symm)
  (bo (λ c=>⟨⟨⟨_,rB U _⟩,vB U (E _)⟩,s c⟩) (vX (g np) l) o)
lemma lL(U:jh){i1 i2:Nat}{X:zb}{Y:X->T.c}{u1 u2 j1 j2:X->Nat}(o:∀ a,pi U.w (u1 a) i1 (j1 a) (u2 a) i2 (j2 a))(h:N Y λ a=>vY (u1 a))(l:N Y λ a=>vY (j1 a)):N Y (λ a=>L (vL T U (u1 a) i1 (j1 a)) (vL T U (u2 a) i2 (j2 a))):=tP U o h l (dk _)
lemma jc(U:jh){i1 i2:Nat}{X:zb}{Y:X->T.c}{u1 u2 j1 j2:X->Nat}{z:X->H T}(o:∀ a,pi U.w (u1 a) i1 (j1 a) (u2 a) i2 (j2 a))(l:N Y λ a=>vY (u1 a))(h:N Y λ a=>vY (j1 a))(D:N Y λ a=>L (z a) (vL T U (u1 a) i1 (j1 a))):N Y (λ a=>L (z a) (vL T U (u2 a) i2 (j2 a))):=tP U o l h (ln D)
lemma jP(U:jh){i1 i2 j1 j2:Nat}(h:i1 < i2\/(i1=i2/\j1<j2)){X:zb}{Y:X->T.c}{z:X->H T}(l:N Y λ a=>L (z a) (vL T U 0 i1 j1)):N Y (λ a=>L (z a) (vL T U 0 i2 j2)):=jc U (λ _=>bh ⟨rfl,h⟩) (aS 0) (aS j1) l
lemma oG(U:jh){F:H T->H T->H T}(hF:∀{X:zb}{Y:X->T.c}{a b m:X->H T},N Y (λ x=>L (a x) (bb (m x)))->N Y (λ x=>L (b x) (bb (m x)))-> N Y λ x=>L (F (a x) (b x)) (bb (m x))){i:Nat}{X:zb}{Y:X->T.c}{u:X->Nat}{x y:X->H T}(G:N Y λ a=>vY (u a))(hx:N Y λ a=>L (x a) (vL T U (u a) (i+1) 0))(hy:N Y λ a=>L (y a) (vL T U (u a) (i+1) 0)):N Y (λ a=>L (F (x a) (y a)) (vL T U (u a) (i+1) 0)):=by
 have qY:∀{β:zb}{Δ C:β->T.c}{u':β->Nat}{z:β->H T},N Δ (λ b=>vY (u' b))-> N Δ (λ b=>L (z b) (vL T U (u' b) (i+1) 0))->(∀{qk:zb}{E:qk->T.c}{o:qk->β},Wk Δ E o->∀j:qk->Nat,N E (λ c=>vY (j c))-> N E (λ c=>L (z (o c)) (vL T U (u' (o c)) i (j c)))-> N E λ c=>C (o c))->N Δ C:=λ{β Δ C u' z} nu' hz k=>
  d_ aL (K (λ _=>ay (L _) (dZ bb _ _)) hz) λ{qk E o} g s hs ez=>by
   have u1:=(fst.comp zU).to_comp;have u2:=(snd.comp zU).to_comp;let up:=λ c=>unpair (s c).1.1.1;let qn:=λ c=>unpair (up c).2
   have n1:=bB _ u1 (V hs);have n2:=bB _ (u1.comp u2) (V hs);have n3:=bB _ (u2.comp u2) (V hs);let qZ:=λ c=>if(up c).1=u' (o c)/\(qn c).1=i then(qn c).2+1 else 0;have nm:N E (λ c=>vY (qZ c)):=vw aL n1 (g nu') (λ d e1=>vw d (d n2) (aS i) (λ m2 e2=>K (λ c=>ay vY (f0 ⟨e1 _,e2 c⟩).symm) (bB Nat.succ succ.to_comp (m2 n3))) λ _ ne=>K (λ c=>ay vY (fM λ h=>ne c h.2).symm) (aS 0)) (λ _ ne=>K (λ c=>ay vY (fM λ h=>ne c h.1).symm) (aS 0))
   have a0:∀ c,aP (mO U).cr (s c).1.1.1 (Nat.pair (u' (o c)) (Nat.pair i (qZ c))):=λ c=>by
    have f:=(n7 U _ _).mp (s c).1.2;simp only[zn]at f;rw[n7];simp only[zn];dsimp only[qZ,up,qn];split_ifs with h
    ·exact bh ⟨h.1,a4 ⟨h.2,bN _⟩⟩
    ·rcases f with⟨e,l|⟨_,l⟩⟩|r
     exacts[Or.inl ⟨e,Or.inl (mY (gX l) λ q=>h ⟨e,q⟩)⟩,False.elim (bY _ l),Or.inr r]
   exact k g qZ nm (K (λ c=>ay (L (z (o c))) (dZ bb (mO U) _).symm) (bo (y:=λ c=>H.mk (Σ b:{a:{n // aH (mO U).ca n} // aP (mO U).cr a.1 (Nat.pair (u' (o c)) (Nat.pair i (qZ c)))},vI (bb (b8 bb (mO U) b.1))) (λ r=>vW (vY r.1.1.1) (vM (bb (b8 bb (mO U) r.1.1)) r.2)) λ r=>vF (bb (b8 bb (mO U) r.1.1)) r.2) (λ c=>⟨⟨(s c).1.1,a0 c⟩,(s c).2⟩) hs ez))
 exact qY G hx λ J j1 jx x1=>qY (J G) (J hy) λ D j2 qS y2=>tP U (λ _=>bh ⟨rfl,bh (bN _)⟩) (D (J G)) (bB Nat.succ succ.to_comp (dy (· + ·) nat_add.to_comp.to₂ (D jx) qS)) (hF (ln (jc U (λ _=>bh ⟨rfl,a4 ⟨rfl,by omega⟩⟩) (D (J G)) (D jx) (D x1))) (ln (jc U (λ _=>bh ⟨rfl,a4 ⟨rfl,by omega⟩⟩) (D (J G)) qS y2)))
lemma mT(U:jh){i:Nat}{X:zb}{Y:X->T.c}{u:X->Nat}{x y:X->H T}(l:N Y λ a=>vY (u a))(o:N Y λ a=>L (x a) (vL T U (u a) (i+1) 0))(h:N Y λ a=>L (y a) (vL T U (u a) (i+1) 0)):N Y (λ a=>L (a_ (x a) (y a)) (vL T U (u a) (i+1) 0)):=oG U pt l o h
lemma rD(U:jh){i:Nat}{X:zb}{Y:X->T.c}{x y:X->H T}(l:N Y λ a=>L (x a) (vL T U 0 (i+1) 0))(h:N Y λ a=>L (y a) (vL T U 0 (i+1) 0)):N Y (λ a=>L (bO 4 (x a) (y a)) (vL T U 0 (i+1) 0)):=oG U (cC ⟨4,by omega⟩) (aS 0) l h
lemma jQ(U:jh){X:zb}{Y:X->T.c}{n:X->Nat}(l:N Y λ a=>vY (n a)):N Y (λ a=>L (ai T (n a)) (vL T U 0 1 0)):=by
 have e0:N Y (λ _=>L (ai T 0) (vL T U 0 1 0)):=a6 (mN aL (λ _ _ h=>d_ aL (K (λ _=>ay (L _) (dZ bb _ _)) h)
   λ _ s _ _=>iv λ c _ _=>by
    rcases(n7 U _ _).mp (s c).1.2 with⟨_,_|⟨_,_⟩⟩|⟨_,_|_|⟨_,_,_⟩⟩<;>simp only[zn]at *<;>omega)
   (λ _ _ h=>kh h))
   (lL U (λ _=>bh ⟨rfl,bh ck⟩) (aS 0) (aS 0))
 exact v5 (vX (T.h Y) l) (vZ (λ a=>(a,bp (n a))) (T.t (Y:=Y) (B:=λ _ k=>L (ai T k) (vL T U 0 1 0)) e0 (oG U (F:=λ x y=>ji x (eJ y)) (λ a b=>p_ a (jY b)) (aS 0) (O (O wo)) (O (O wo)))))
def jd{k:Nat}{X:zb}(e:Fin k->X)(x:X):Fin (k+1)->X:=λ i=>if h:i.1<k then e ⟨i.1,h⟩else x
def lY{k:Nat}(e:Fin k->H T)(d:H T)(i:Nat):H T:=if h:i<k then e ⟨i,h⟩else d
def fW{k:Nat}(i:Fin k):Fin (k+1):=⟨i.1,eQ i.2⟩
def fL(k:Nat):Fin (k+1):=⟨k,bN k⟩
def f3{X:zb}(a b c:X):Fin 3->X:=jd (jd (jd Fin.elim0 a) b) c
def f4{X:zb}(a b c d:X):Fin 4->X:=jd (f3 a b c) d
def f5{X:zb}(a b c d e:X):Fin 5->X:=jd (f4 a b c d) e
lemma qa{k:Nat}{X:zb}(e:Fin k->X)(x:X)(i:Fin k):jd e x (fW i)=e i:=dif_pos i.2
lemma qc{k:Nat}{X:zb}(e:Fin k->X)(x:X):jd e x (fL k)=x:=dif_neg (zJ k)
lemma kL{k:Nat}(e:Fin k->H T)(x d:H T):S (lY e d) k x=lY (jd e x) d:=by
 funext i;dsimp only[S,lY,jd];by_cases h:i=k
 ·rw[h,if_pos rfl,dif_pos (bN k),dif_neg (zJ k)]
 ·rw[if_neg h];by_cases l:i<k
  ·rw[dif_pos l,dif_pos (eQ l),dif_pos l]
  ·rw[dif_neg l,dif_neg (by omega)]
def fJ(k:Nat)(P:∀{T:TV},(Fin k->H T)->T.c):Prop:=∃p:vS,vT p/\(∀ v,p.HasFree v->v<k)/\∀(T:TV),N (λ _:Fin k->H T=>T.e) (λ e=>eA T (an (lY e (ai T 0)) p) (P e))
lemma kM{k:Nat}{p:vS}{P:∀{T:TV},(Fin k->H T)->T.c}(h:∀T:TV,N (λ _:Fin k->H T=>T.e) λ e=>eA T (an (lY e (ai T 0)) p) (P e)){X:zb}{Y:X->T.c}(e:X->Fin k->H T):N Y (λ a=>eA T (an (lY (e a) (ai T 0)) p) (P (e a))):=v5 (T.k Y) (vZ e (h T))
lemma je{k:Nat}(i j:Fin k):fJ k (λ e=>L (e i) (e j)):=⟨.mem i.1 j.1,.mem _ _,λ _ h=>h.elim (·▸i.2) (·▸j.2),λ _=>K (λ _=>by dsimp only[an,lY];rw[dif_pos i.2,dif_pos j.2]) (lq aL (λ _ h=>h) λ _ h=>h)⟩
lemma jR{k:Nat}(i j:Fin k):fJ k (λ e=>aC (e i) (e j)):=⟨.eq i.1 j.1,.eq _ _,λ _ h=>h.elim (·▸i.2) (·▸j.2),λ _=>K (λ _=>by dsimp only[an,lY];rw[dif_pos i.2,dif_pos j.2]) (lq aL (λ _ h=>h) λ _ h=>h)⟩
lemma uW{k:Nat}:fJ k (λ{T}(_:Fin k->H T)=>T.q):=⟨.bot,.bot,λ _ h=>h.elim,λ _=>lq aL (λ _ h=>h) λ _ h=>h⟩
lemma bs{k:Nat}{P Q:∀{T:TV},(Fin k->H T)->T.c}(G:fJ k @P)(qY:fJ k @Q):fJ k (λ{T}(e:_->H T)=>vW (P e) (Q e)):=by
 obtain⟨p,jx,J,o⟩:=G;obtain⟨q,D,E,l⟩:=qY;exact⟨p.and q,.and jx D,λ v h=>h.elim (J v) (E v),λ T=>lq aL (λ g h=>vX (v6 (V (g (o T))) (V h)) (v6 (V (g (l T))) (O h))) λ g h=>vX (v6 (O (g (o T))) (V h)) (v6 (O (g (l T))) (O h))⟩
lemma oH{k:Nat}{P Q:∀{T:TV},(Fin k->H T)->T.c}(jx:fJ k @P)(qZ:fJ k @Q):fJ k (λ{T}(e:_->H T)=>wk (P e) (Q e)):=by
 obtain⟨p,qS,qY,E⟩:=jx;obtain⟨q,G,J,D⟩:=qZ;exact⟨p.or q,.or qS G,λ v h=>h.elim (qY v) (J v),λ T=>lq aL (λ g h=>jb g h (λ o l=>fi (v6 (V (o (E T))) l)) λ o r=>eI (v6 (V (o (D T))) r)) λ g h=>jb g h (λ o l=>fi (v6 (O (o (E T))) l)) λ o r=>eI (v6 (O (o (D T))) r)⟩
lemma iz{k:Nat}{P Q:∀{T:TV},(Fin k->H T)->T.c}(J:fJ k @P)(qS:fJ k @Q):fJ k (λ{T}(e:_->H T)=>v9 (P e) (Q e)):=by
 obtain⟨p,qY,jx,D⟩:=J;obtain⟨q,E,G,o⟩:=qS;exact⟨p.imp q,.imp qY E,λ v h=>h.elim (jx v) (G v),λ T=>lq aL (λ _ h=>gV aL λ l a=>v6 (V (kM o _)) (v6 (l h) (v6 (O (kM D _)) a))) λ _ h=>gV aL λ l a=>v6 (O (kM o _)) (v6 (l h) (v6 (V (kM D _)) a))⟩
lemma dp{k:Nat}(b:Fin k){P:∀{T:TV},(Fin (k+1)->H T)->T.c}(E:fJ (k+1) @P):fJ k (λ{T}(e:_->H T)=>wa λ x=>v9 (L x (e b)) (P (jd e x))):=by
 obtain⟨p,J,G,D⟩:=E;have nb:b.1≠k:=Nat.ne_of_lt b.2;refine⟨.bAll k b.1 p,.bAll nb.symm J,λ v⟨h1,h2⟩=>h2.elim (λ h=>h.elim (λ e=>fH e h1) (·▸b.2)) (λ h=>by have:=G v h;omega),λ T=>lq aL (λ _ h=>gH aL _ λ o x l=>v6 (V (kM D _)) (K (λ _=>ay (an · p) (kL _ _ _)) (gJ (K (λ _=>aM (x:=k) (b:=b.1) (p:=p) nb) (o h)) (K (λ c=>ay (L (x c)) (show lY _ (ai T 0) b.1=_ from dif_pos b.2).symm) l)))) (λ _ h=>K (λ _=>(aM (x:=k) (b:=b.1) (p:=p) nb).symm) (gH aL _ λ o x l=>K (λ _=>ay (an · p) (kL _ _ _).symm) (v6 (O (kM D _)) (gJ (o h) (K (λ c=>ay (L (x c)) (show lY _ (ai T 0) b.1=_ from dif_pos b.2)) l)))))⟩
lemma bQ{k:Nat}(b:Fin k){P:∀{T:TV},(Fin (k+1)->H T)->T.c}(o:fJ (k+1) @P):fJ k (λ{T}(e:_->H T)=>v8 λ x=>vW (L x (e b)) (P (jd e x))):=by
 obtain⟨p,E,D,l⟩:=o;have nb:b.1≠k:=Nat.ne_of_lt b.2;refine⟨.bEx k b.1 p,.bEx nb.symm E,λ v⟨h1,h2⟩=>h2.elim (λ h=>h.elim (λ e=>fH e h1) (·▸b.2)) (λ h=>by have:=D v h;omega),λ T=>lq aL (λ _ h=>dh aL (K (λ _=>aX nb) h) λ _ x xm px=>a3 x (K (λ c=>ay (L (x c)) (dif_pos b.2)) xm) (v6 (V (kM l _)) (K (λ _=>ay (an · p) (kL _ _ _)) px))) (λ _ h=>K (λ _=>(aX nb).symm) (dh aL h λ _ x xm px=>a3 x (K (λ c=>ay (L (x c)) (dif_pos b.2).symm) xm) (K (λ _=>ay (an · p) (kL _ _ _).symm) (v6 (O (kM l _)) px))))⟩
def ux(g:Nat->Nat):Nat->Nat
 |0=>g 0+1
 |k+1=>max (ux g k) (g (k+1))+1
lemma py(g:Nat->Nat):∀{k v},v<=k->g v<ux g k
 |0,_,h=>by cases iA h;exact bN _
 |k+1,v,h=>(Nat.eq_or_lt_of_le h).elim (λ e=>by subst e;dsimp[ux];omega)
  λ l=>by have:=py g (gX l);dsimp[ux];omega
lemma vC{φ:vS}(hs:vT φ):∀g:Nat->Nat,(∀ x b,x≠b->g x≠g b)->∃E:vS,vT E/\(∀ v,E.HasFree v->∃w,φ.HasFree w/\v=g w)/\∀{T:TV}(e:Nat->H T),an e E=an (e∘g) φ:=by
 have qY:∀{x b:Nat}{p:vS}(c:x≠b),vT p->(∀g:Nat->Nat,(∀ u v,u≠v->g u≠g v)->∃E:vS,vT E/\(∀ v,E.HasFree v->∃w,p.HasFree w/\v=g w)/\∀{T:TV}(e:Nat->H T),an e E=an (e∘g) p)->∀(g:Nat->Nat),(∀ u v,u≠v->g u≠g v)->∃(y:Nat) (d:vS),g b≠y/\vT d/\(∀ v,v≠y->d.HasFree v->∃w,(w≠x/\p.HasFree w)/\v=g w)/\∀{T:TV}(e:Nat->H T)(u:H T),an (S e y u) d=an (S (e∘g) x u) p :=
  λ{x b p} _ _ ih g o=>by
   let y:=max (g b) (ux g p.maxVar)+1;let G:=λ v=>if v=x then y else if v<=p.maxVar then g v else y+1+v
   rcases ih G (λ u v jx=>by
    dsimp only[G];by_cases u1:u=x<;>by_cases U:v=x <;> by_cases u2:u<=p.maxVar<;>by_cases qZ:v<=p.maxVar <;> simp only[u1,U,u2,qZ,if_true,if_false]
    any_goals exact o u v jx
    any_goals (have:=py g u2;omega)
    any_goals (have:=py g qZ;omega)
    all_goals omega)with⟨d,q1,f1,e1⟩
   exact⟨y,d,by omega,q1,λ v D a=>by
    obtain⟨w,l,rfl⟩:=f1 v a;dsimp only[G]at D ⊢;by_cases J:w=x;· exact fH (f0 J) D
    exact⟨w,⟨J,l⟩,by rw[if_neg J,if_pos (bz l)]⟩,
    λ e u=>(e1 _).trans (bq λ v qk=>by
     have qS:=bz qk;have:=py g qS
     dsimp only[Function.comp,S,G];by_cases qn:v=x <;>
      simp[qn,qS,show g v≠y by omega])⟩
 induction hs with
 |mem x y=>exact λ g _=>⟨.mem (g x) (g y),.mem _ _,λ _ h=>h.elim (⟨x,bh rfl,·⟩) (⟨y,a4 rfl,·⟩),λ _=>rfl⟩
 |eq x y=>exact λ g _=>⟨.eq (g x) (g y),.eq _ _,λ _ h=>h.elim (⟨x,bh rfl,·⟩) (⟨y,a4 rfl,·⟩),λ _=>rfl⟩
 |bot=>exact λ _ _=>⟨.bot,.bot,λ _ h=>h.elim,λ _=>rfl⟩
 |and _ _ i1 i2=>exact λ g o=>let⟨d,q1,f1,e1⟩:=i1 g o;let⟨p2,q2,f2,e2⟩:=i2 g o
  ⟨d.and p2,.and q1 q2,λ v h=>h.elim (λ a=>let⟨w,l,ev⟩:=f1 v a;⟨w,bh l,ev⟩)
   (λ a=>let⟨w,l,ev⟩:=f2 v a;⟨w,a4 l,ev⟩),λ e=>by dsimp[an];rw[e1,e2]⟩
 |or _ _ i1 i2=>exact λ g o=>let⟨d,q1,f1,e1⟩:=i1 g o;let⟨p2,q2,f2,e2⟩:=i2 g o
  ⟨d.or p2,.or q1 q2,λ v h=>h.elim (λ a=>let⟨w,l,ev⟩:=f1 v a;⟨w,bh l,ev⟩)
   (λ a=>let⟨w,l,ev⟩:=f2 v a;⟨w,a4 l,ev⟩),λ e=>by dsimp[an];rw[e1,e2]⟩
 |imp _ _ i1 i2=>exact λ g o=>let⟨d,q1,f1,e1⟩:=i1 g o;let⟨p2,q2,f2,e2⟩:=i2 g o
  ⟨d.imp p2,.imp q1 q2,λ v h=>h.elim (λ a=>let⟨w,l,ev⟩:=f1 v a;⟨w,bh l,ev⟩)
   (λ a=>let⟨w,l,ev⟩:=f2 v a;⟨w,a4 l,ev⟩),λ e=>by dsimp[an];rw[e1,e2]⟩
 |@bAll x b p c s1 ih=>exact λ g o=>
  let⟨y,d,ne,q1,f1,e1⟩:=qY c s1 ih g o
  ⟨.bAll y (g b) d,.bAll ne.symm q1,λ v⟨D,h2⟩=>h2.elim (λ a=>⟨b,⟨c.symm,bh (a4 rfl)⟩,a.resolve_left D⟩) (λ a=>let⟨w,l,ev⟩:=f1 v D a;⟨w,⟨l.1,a4 l.2⟩,ev⟩),
   λ e=>by rw[aM ne,aM c.symm];congr 1;funext u;dsimp;rw[e1]⟩
 |@bEx x b p c s1 ih=>exact λ g o=>
  let⟨y,d,ne,q1,f1,e1⟩:=qY c s1 ih g o
  ⟨.bEx y (g b) d,.bEx ne.symm q1,λ v⟨D,h2⟩=>h2.elim (λ a=>⟨b,⟨c.symm,bh (a4 rfl)⟩,a.resolve_left D⟩) (λ a=>let⟨w,l,ev⟩:=f1 v D a;⟨w,⟨l.1,a4 l.2⟩,ev⟩),
   λ e=>by rw[aX ne,aX c.symm];congr 1;funext u;dsimp;rw[e1]⟩
lemma uX{k:Nat}{P:∀{T:TV},(Fin (k+1)->H T)->T.c}(o:fJ (k+1) @P){X:zb}{Y:X->T.c}{e:X->Fin k->H T}{x y:X->H T}(ex:N Y λ a=>aC (x a) (y a))(h:N Y λ a=>P (jd (e a) (x a))):N Y (λ a=>P (jd (e a) (y a))):=by
 obtain⟨p,_,_,l⟩:=o;exact v6 (V (kM l _)) (K (λ _=>ay (an · p) (kL _ _ _)) (dB p k ex (K (λ _=>ay (an · p) (kL _ _ _).symm) (v6 (O (kM l _)) h))))
lemma jZ(U:jh){k:Nat}{P:∀{T:TV},(Fin (k+1)->H T)->T.c}(G:fJ (k+1) @P){i:Nat}{X:zb}{Y:X->T.c}{u j:X->Nat}{d s:X->H T}{e:X->Fin k->H T}(J:N Y λ a=>vY (u a))(qk:N Y λ a=>vY (j a))(qZ:N Y λ a=>L (d a) (vL T U (u a) i (j a)))(qS:∀ r,N Y λ a=>L (e a r) (vL T U (u a) i (j a)))(qn:∀{β:zb}{Δ:β->T.c}{π:β->X},Wk Y Δ π->∀z:β->H T,N Δ (λ b=>L (z b) (d (π b)))->N Δ (λ b=>P (jd (e (π b)) (z b)))-> N Δ λ b=>L (z b) (s (π b)))(h2:∀{β:zb}{Δ:β->T.c}{π:β->X},Wk Y Δ π->∀z:β->H T,N Δ (λ b=>L (z b) (s (π b)))-> N Δ λ b=>vW (L (z b) (d (π b))) (P (jd (e (π b)) (z b)))):N Y (λ a=>L (s a) (vL T U (u a) i (j a+1))):=by
 obtain⟨p,jx,qY,E⟩:=G;have D:∀{β:zb}{Δ:β->T.c}(f:β->Fin k->H T),N (λ q:(β×H T)×H T=>vW (Δ q.1.1) (vW (aC q.1.2 q.2) (an (S (lY (f q.1.1) (ai T 0)) k q.1.2) p))) (λ q=>an (S (lY (f q.1.1) (ai T 0)) k q.2) p):=λ _=>dB p k (V wm) (O wm)
 refine tP U (λ _=>bh ⟨rfl,a4 ⟨rfl,bN _⟩⟩) J qk (a6 (mN aL
  (λ{_ _ h} g z hz=>by
   have q:=iG (q:=λ c w=>an (S (lY (e (h c)) (ai T 0)) k w) p) (D λ c=>e (h c)) hz
   exact qn g z (V q) (v6 (V (kM E _)) (K (λ _=>ay (an · p) (kL _ _ _)) (O q))))
  (λ{_ _ h} g z hz=>by
   have q:=h2 g z hz
   exact gT (q:=λ c w=>an (S (lY (e (h c)) (ai T 0)) k w) p) (D λ c=>e (h c)) (V q) (K (λ _=>ay (an · p) (kL _ _ _).symm) (v6 (O (kM E _)) (O q)))))
  (uv jx k (e:=λ a=>lY (e a) (ai T 0)) (zO k) (λ v o hn=>List.mem_range.mpr (by have:=qY v o;omega)) (qP U) qZ
   (λ v o=>by have l:=List.mem_range.mp o;simpa[lY,l]using qS ⟨v,l⟩)))
def mn(x:H T):T.c:=wa λ z=>v9 (L z x) T.q
def qd(s x:H T):T.c:=vW (L x s) (vW (wa λ z=>v9 (L z x) (L z s)) (wa λ z=>v9 (L z s) (wk (L z x) (aC z x))))
def tg(s a b:H T):T.c:=vW (wa λ z=>v9 (L z s) (wk (aC z a) (aC z b))) (vW (L a s) (L b s))
def lM(p a b:H T):T.c:=v8 λ u=>vW (L u p) (v8 λ v=>vW (L v p) (vW (tg u a a) (vW (tg v a b) (tg p u v))))
def fA(f a b:H T):T.c:=v8 λ p=>vW (L p f) (lM p a b)
lemma j3{k:Nat}(x:Fin k):fJ k (λ e=>mn (e x)):=dp x uW
lemma mu{k:Nat}(s x:Fin k):fJ k (λ e=>qd (e s) (e x)):=by simpa[qd,qc,qa]using bs (je x s) (bs (dp x (je (fL k) (fW s))) (dp s (oH (je (fL k) (fW x)) (jR (fL k) (fW x)))))
lemma th{k:Nat}(s a b:Fin k):fJ k (λ e=>tg (e s) (e a) (e b)):=by simpa[tg,qc,qa]using bs (dp s (oH (jR (fL k) (fW a)) (jR (fL k) (fW b)))) (bs (je a s) (je b s))
lemma iI{k:Nat}(p a b:Fin k):fJ k (λ e=>lM (e p) (e a) (e b)):=by simpa[lM,qc,qa]using bQ p (bQ (fW p) (bs (th (fW (fL k)) (fW (fW a)) (fW (fW a))) (bs (th (fL (k+1)) (fW (fW a)) (fW (fW b))) (th (fW (fW p)) (fW (fL k)) (fL (k+1))))))
lemma dG{k:Nat}(f a b:Fin k):fJ k (λ e=>fA (e f) (e a) (e b)):=by simpa[fA,qc,qa]using bQ f (iI (fL k) (fW a) (fW b))
lemma kq{X:zb}{Y:X->T.c}{x:X->H T}(h:N Y λ a=>mn (x a)):N Y (λ a=>aC (x a) (ai T 0)):=mN aL (λ g _ z=>qL (gJ (g h) z)) (λ _ _ z=>kh z)
lemma lN{X:zb}{Y:X->T.c}{x:X->H T}(h:N Y λ a=>aC (x a) (ai T 0)):N Y (λ a=>mn (x a)):=gH aL _ λ g _ z=>kh (aQ (g h) z)
lemma oW{X:zb}{Y:X->T.c}{s x:X->H T}(h:N Y λ a=>qd (s a) (x a)):N Y (λ a=>aC (s a) (ee (x a))):=mN aL (λ g _ z=>jb aL (gJ (O (O (g h))) z) (λ _ l=>fD l) λ _ r=>f9 (eE r)) (λ g _ z=>jb aL (jG z) (λ m l=>gJ (V (O (m (g h)))) l) λ m r=>a6 (au r) (V (m (g h))))
lemma oX{X:zb}{Y:X->T.c}{s x:X->H T}(h:N Y λ a=>aC (s a) (ee (x a))):N Y (λ a=>qd (s a) (x a)):=vX (aQ (au h) (f9 (eE (aq _)))) (vX (gH aL _ λ g _ z=>aQ (au (g h)) (fD z)) (gH aL _ λ g _ z=>jG (aQ (g h) z)))
lemma uy{X:zb}{Y:X->T.c}{s a b:X->H T}(h:N Y λ i=>tg (s i) (a i) (b i)):N Y (λ i=>aC (s i) (hH (a i) (b i))):=mN aL (λ g _ z=>jb aL (gJ (V (g h)) z) (λ _ l=>di l) λ _ r=>cy r) (λ g _ z=>jb aL (fj z) (λ m l=>a6 (au l) (V (O (m (g h))))) λ m r=>a6 (au r) (O (O (m (g h)))))
lemma uz{X:zb}{Y:X->T.c}{s a b:X->H T}(h:N Y λ i=>aC (s i) (hH (a i) (b i))):N Y (λ i=>tg (s i) (a i) (b i)):=vX (gH aL _ λ g _ z=>fj (aQ (g h) z)) (vX (aQ (au h) (di (aq _))) (aQ (au h) (cy (aq _))))
lemma kr{X:zb}{Y:X->T.c}{p a b:X->H T}(h:N Y λ i=>lM (p i) (a i) (b i)):N Y (λ i=>aC (p i) (a_ (a i) (b i))):=
 dh aL h λ{_ _ ρ1} g1 _ _ h1=>dh g1 h1 λ{_ Δ2 ρ2} _ _ _ h2=>by have J:N Δ2 (λ c=>aC (hH (a (ρ1 (ρ2 c))) (a (ρ1 (ρ2 c)))) (eJ (a (ρ1 (ρ2 c))))):=mN aL (λ _ _ z=>jb aL (fj z) (λ _ l=>eE l) λ _ r=>eE r) (λ _ _ z=>di (fS z));have G:∀{x1 x2 y1 y2:_->H T},N Δ2 (λ c=>aC (x1 c) (x2 c))->N Δ2 (λ c=>aC (y1 c) (y2 c))->N Δ2 (λ c=>aC (hH (x1 c) (y1 c)) (hH (x2 c) (y2 c))):=λ E D=>mN aL (λ g _ z=>jb aL (fj z) (λ o l=>di (aK l (o (g E)))) λ o r=>cy (aK r (o (g D)))) (λ g _ z=>jb aL (fj z) (λ o l=>di (aK l (au (o (g E))))) λ o r=>cy (aK r (au (o (g D)))));exact aK (uy (O (O h2))) (G (aK (uy (V h2)) J) (uy (V (O h2))))
lemma kt{X:zb}{Y:X->T.c}{p a b:X->H T}(h:N Y λ i=>aC (p i) (a_ (a i) (b i))):N Y (λ i=>lM (p i) (a i) (b i)):=a3 (λ i=>eJ (a i)) (aQ (au h) (di (aq _))) (a3 (λ i=>hH (a i) (b i)) (aQ (au h) (cy (aq _))) (vX (uz (mN aL (λ _ _ z=>di (fS z)) λ _ _ z=>jb aL (fj z) (λ _ l=>eE l) λ _ r=>eE r)) (vX (uz (aq _)) (uz h))))
lemma fG{X:zb}{Y:X->T.c}{f a b:X->H T}(h:N Y λ i=>fA (f i) (a i) (b i)):N Y (λ i=>L (a_ (a i) (b i)) (f i)):=dh aL h λ _ _ pm pk=>a6 (kr pk) pm
lemma jf{X:zb}{Y:X->T.c}{f a b:X->H T}(h:N Y λ i=>L (a_ (a i) (b i)) (f i)):N Y (λ i=>fA (f i) (a i) (b i)):=a3 _ h (kt (aq _))
lemma mw{X:zb}{Y:X->T.c}{f a a' b l:X->H T}(h:N Y λ i=>fA (f i) (a i) (b i))(o:N Y λ i=>aC (a i) (a' i))(D:N Y λ i=>aC (b i) (l i)):N Y (λ i=>L (a_ (a' i) (l i)) (f i)):=a6 (bE o D) (fG h)
lemma fK{X:zb}{Y:X->T.c}{f a a' b l:X->H T}(h:N Y λ i=>L (a_ (a' i) (l i)) (f i))(o:N Y λ i=>aC (a i) (a' i))(D:N Y λ i=>aC (b i) (l i)):N Y (λ i=>fA (f i) (a i) (b i)):=jf (a6 (bE (au o) (au D)) h)
lemma sD(U:jh){X:zb}{Y:X->T.c}:N Y (λ _=>L (bR T) (vL T U 0 1 2)):=by
 let J:∀{T:TV},H T->T.c:=λ{T} x=>wk (mn x) (v8 λ y=>vW (L y x) (qd x y));let b:∀{T:TV},H T->T.c:=λ{T} z=>vW (eW z) (vW (J z) (wa λ x=>v9 (L x z) (J x)))
 have D:∀{k}(x:Fin k),fJ k (λ{T}(e:_->H T)=>J (e x)):=λ{k} x=>by simpa[J,qc,qa]using oH (j3 x) (bQ x (mu (fW x) (fL k)))
 have f:fJ 1 (λ e=>b (e 0)):=by simpa[b,eW,jd,fL,fW]using bs (dp (0:Fin 1) (dp 1 (je 2 0))) (bs (D 0) (dp 0 (D 1)))
 have qY:N (λ p:aA×ah Nat=>vW T.e (vY p.2.1)) (λ p=>J (ai T p.2.1)):=T.t (Y:=λ _:aA=>T.e) (B:=λ _ k=>J (ai T k)) (fi (lN (aq _))) (eI (a3 (λ p:aA×ah Nat=>ai T p.2.1) (f9 (eE (aq _))) (oX (aq _))));have a0:N (λ p:aA×ah Nat=>vW T.e (vY p.2.1)) (λ p=>eW (ai T p.2.1)):=T.t (Y:=λ _:aA=>T.e) (B:=λ _ k=>eW (ai T k)) (gH aL _ λ _ _ h=>kh h) (aD λ q=>gH aL _ λ g _ x=>gH aL _ λ o _ y=>jb aL (jG (o x)) (λ l a=>fD (rz (l (o (g (O (O q))))) a (l y))) λ l a=>fD (aQ a (l y)))
 have qS:N (λ z:H T=>b z) (λ z=>L z (bR T)):=T.u (dJ hY fB) (aD λ q=>jb aL (V (O (V q))) (λ _ a=>a6 (au (kq a)) (a8 (aS 0)))
  (λ g a=>dh g a λ o _ ym sc=>d_ aL ym λ l s hs ey=>by
   have qZ:=l (o (V q));have fm:=e9 s hs;have jx:=aK (oW (l sc)) (jL ey)
   have fo:=v6 (bK (λ c=>⟨vF _ (s c),i5 _ (s c)⟩) (l (o (O q)))) (vX (gH aL _ λ m _ u=>gH aL _ λ E _ v=>jb aL (jG (aQ (E (m jx)) (rz (V (E (m qZ))) (rz (V (E (m qZ))) (E (m fm)) (E u)) v))) (λ _ h=>h)
    λ j ec=>iv λ c p hp=>by
     have qk:∀x y:H T,T.d p (L x y)->T.d p (L y x)->False:=λ x=>
      (dJ hY fB).induction (C:=λ x=>∀ y,T.d p (L x y)->T.d p (L y x)->False) x λ x ih y h1 h2=>by
       cases x with|mk I mf ff=>
       rcases(wc p _).mp h2 with⟨i,hi⟩;obtain⟨qn,ex⟩:=wp hi;have o:T.d p (L (H.mk I mf ff) (ff i.1)):=v_ (aQ (Y:=λ _:aA=>vW (aC y (ff i.1)) (L (H.mk I mf ff) y)) (V wo) (O wo)) aJ p (wq ⟨ex,h1⟩);have l:T.d p (L (ff i.1) (H.mk I mf ff)):=(wc p _).mpr ⟨i,wq ⟨qn,v_ (aq (Y:=λ _:aA=>T.e) λ _=>ff i.1) aJ p (T.o p)⟩⟩;exact ih (ff i.1) (i5 (H.mk I mf ff) i.1) (H.mk I mf ff) l o
     exact qk _ _ (v_ (j v) c p hp) (v_ (aQ (au ec) (j (E u))) c p hp))
    (vX (gJ (O (O qZ)) fm)
     (gH aL _ λ m _ u=>gJ (O (O (m qZ))) (rz (V (m qZ)) (m fm) u))))
   exact d_ aL fo λ m n G en=>a6 (au (aK (m jx) (jL en))) (a8 (bB Nat.succ succ.to_comp G))))
 exact jZ U (k:=0) f (d:=λ _=>vL T U 0 1 0) (e:=λ _=>Fin.elim0) (aS 0) (aS 1) (lL U (λ _=>bh ⟨rfl,a4 ⟨rfl,ck⟩⟩) (aS 0) (aS 0)) (λ i=>Fin.elim0 i) (λ _ _ _ h=>v5 h (vZ _ qS)) λ _ _ hz=>d_ aL hz λ _ n G ez=>vX (a6 (au ez) (jQ U G)) (uX f (au ez) (vX (v5 (vX (T.k _) G) (vZ (λ c=>(aJ,bp (n c))) a0)) (vX (v5 (vX (T.k _) G) (vZ (λ c=>(aJ,bp (n c))) qY)) (gH aL _ λ g _ xm=>d_ aL (rz vz (a8 (g G)) xm) λ _ k hk ek=>uX (k:=0) (D (0:Fin 1)) (e:=λ _=>Fin.elim0) (au ek) (v5 (vX (T.k _) hk) (vZ (λ c=>(aJ,bp (k c))) qY))))))
def jC(T:TV)(g:Nat->H T):Nat->H T
 |0=>eJ (a_ (ai T 0) (g 0))
 |k+1=>ji (jC T g k) (eJ (a_ (ai T (k+1)) (g (k+1))))
lemma qQ{X:zb}{Y:X->T.c}{g:X->Nat->H T}{j k:X->Nat}(J:∀ a,j a<=k a)(E:N Y λ a=>vY (j a))(G:N Y λ a=>vY (k a)):N Y (λ a=>L (a_ (ai T (j a)) (g a (j a))) (jC T (g a) (k a))):=v6 (v5 (vX (vX (T.h Y) E) G) (vZ (λ a=>((a,j a),bp (k a))) (T.t (Y:=λ p:X×Nat=>vW (Y p.1) (vY p.2)) (B:=λ p r=>v9 (T.v (p.2<=r)) (L (a_ (ai T p.2) (g p.1 p.2)) (jC T (g p.1) r))) (gV aL λ _ l=>o_ aL l λ _ h=>eE (K (λ c=>by rw[iA (h c)]) (aq _)))
  (gV aL λ m l=>o_ aL l λ D h=>by
   have q:=D (m wo)
   exact vw aL (O (V q)) (bB Nat.succ succ.to_comp (V (O q))) (λ _ e=>f9 (eE (K (λ c=>by have o:=e c;dsimp at o;rw[o]) (aq _)))) (λ{_ _ ρ2} m2 ne=>fD (v6 (O (O (m2 q))) (T.l λ c _ _=>gX (mY (h (ρ2 c)) (ne c)))))))))
  (T.l λ a _ _=>J a)
lemma tQ{X:zb}{Y C:X->T.c}{g:X->Nat->H T}{k:X->Nat}{p:X->H T}(E:N Y λ a=>vY (k a))(D:N Y λ a=>L (p a) (jC T (g a) (k a)))(f:∀{β:zb}{Δ:β->T.c}{π:β->X},Wk Y Δ π->∀j:β->Nat,N Δ (λ b=>vY (j b))-> N Δ (λ b=>aC (p (π b)) (a_ (ai T (j b)) (g (π b) (j b))))-> N Δ λ b=>C (π b)):N Y C:=v6 (v5 (vX (T.h Y) E) (vZ (λ a=>(a,bp (k a))) (T.t (Y:=Y) (B:=λ a r=>v9 (L (p a) (jC T (g a) r)) (C a)) (gV aL λ m h=>f m (λ _=>0) (aS 0) (fS h)) (gV aL λ m h=>jb aL (kU h) (λ o l=>v6 (o (m (O (O wo)))) l) λ o r=>f (λ x=>o (m (v5 (V wo) (vZ zS x)))) _ (bB Nat.succ succ.to_comp (o (m (V (O wo))))) (fS r))))) D
lemma uA{X:zb}{Y:X->T.c}{g:X->Nat->H T}{k:X->Nat}{m:X->H T}(D:N Y λ a=>vY (k a)):N Y (λ a=>wa λ x=>v9 (L x (bR T)) (wa λ u=>v9 (L u (m a)) (wa λ v=>v9 (L v (m a)) (v9 (vW (fA (jC T (g a) (k a)) x u) (fA (jC T (g a) (k a)) x v)) (aC u v))))):=gH aL _ λ qS _ _=>gH qS _ λ qZ _ _=>gH qZ _ λ qY _ _=>gV qY λ l h=>tQ (l D) (fG (V h)) λ o _ _ jx=>tQ (o (l D)) (fG (o (O h))) λ J _ _ G=>f6 aL (aK (au (J (V (bM jx)))) (V (bM G))) λ E e=>aK (E (J (O (bM jx)))) (aK (K (λ c=>ay (λ u=>aC u _) (ay (g _) (e c).symm)) (aq _)) (au (E (O (bM G)))))
lemma tS(U:jh){i:Nat}{X:zb}{Y:X->T.c}{g:X->Nat->H T}{k:X->Nat}(h:∀{β:zb}{Δ:β->T.c}{π:β->X},Wk Y Δ π->∀r:β->Nat,N Δ (λ b=>vY (r b))-> N Δ λ b=>L (a_ (ai T (r b)) (g (π b) (r b))) (vL T U 0 (i+1) 0))(l:N Y λ a=>vY (k a)):N Y (λ a=>L (jC T (g a) (k a)) (vL T U 0 (i+1) 0)):=v5 (vX (T.h Y) l) (vZ (λ a=>(a,bp (k a))) (T.t (Y:=Y) (B:=λ a r=>L (jC T (g a) r) (vL T U 0 (i+1) 0)) (oG U (F:=λ a _=>eJ a) (λ a _=>jY a) (aS 0) (h aL _ (aS 0)) (h aL _ (aS 0))) (aD λ q=>oG U (F:=λ a b=>ji a (eJ b)) (λ a b=>p_ a (jY b)) (aS 0) (O (O q)) (h (qD aL zS (V q)) _ (bB Nat.succ succ.to_comp (V (O q)))))))
lemma n9{k m:Nat}{P:∀{T:TV},(Fin k->H T)->T.c}(qY:fJ k @P)(g:Fin k->Fin m)(qS:Function.Injective g):fJ m (λ{_} e=>P λ i=>e (g i)):=by
 obtain⟨p,qZ,E,J⟩:=qY
 rcases vC qZ (λ v=>if h:v<k then(g ⟨v,h⟩).1 else m+v)
  (λ u v G=>by
   by_cases D:u<k<;>by_cases o:v<k
   ·simp only[D,o,dif_pos];exact λ e=>G (ay Fin.val (qS (Fin.ext e)))
   ·have:=(g ⟨u,D⟩).2;rw[dif_pos D,dif_neg o];omega
   ·have:=(g ⟨v,o⟩).2;rw[dif_neg D,dif_pos o];omega
   ·rw[dif_neg D,dif_neg o];omega)with⟨q,sq,fq,eq⟩
 refine⟨q,sq,λ v o=>by
  obtain⟨w,jx,rfl⟩:=fq v o;simp only[E w jx,dif_pos];exact(g _).2,
  λ T=>lq aL
   (λ _ h=>v6 (V (kM J _)) (K (λ _=>(eq _).trans (bq λ v o=>by
    have l:=E v o;simp[Function.comp,lY,l,(g ⟨v,l⟩).2])) h))
   (λ _ h=>K (λ _=>((eq _).trans (bq λ v o=>by
    have l:=E v o;simp[Function.comp,lY,l,(g ⟨v,l⟩).2])).symm)
    (v6 (O (kM J _)) h))⟩
lemma vO{P:∀{T:TV},(Fin 5->H T)->T.c}(o:fJ 5 @P){X:zb}{Y:X->T.c}{a b c x x' y y':X->H T}(ex:N Y λ s=>aC (x s) (x' s))(D:N Y λ s=>aC (y s) (y' s))(h:N Y λ s=>P (f5 (a s) (b s) (c s) (x s) (y s))):N Y (λ s=>P (f5 (a s) (b s) (c s) (x' s) (y' s))):=by
 have E:=uX (k:=4) o (e:=λ s=>f4 (a s) (b s) (c s) (x s)) D h
 have l:fJ 5 (λ{T}(e:_->H T)=>P (f5 (e 0) (e 1) (e 2) (e 4) (e 3))):=by
  have q:=n9 o (λ i:Fin 5=>if i.1=3 then 4 else if i.1=4 then 3 else i)
   (λ⟨i,hi⟩⟨j,hj⟩ e=>Fin.ext (by
    have h:=ay Fin.val e;dsimp only at h
    rcases i with _|_|_|_|_|i<;>rcases j with _|_|_|_|_|j <;>
     first|rfl|omega|(exfalso;exact fH h (by simp))))
  convert q using 1;funext T e;congr 1;funext ⟨i,hi⟩
  rcases i with _|_|_|_|_|i;exacts[rfl,rfl,rfl,rfl,rfl,absurd hi (by omega)]
 exact uX (k:=4) l (e:=λ s=>f4 (a s) (b s) (c s) (y' s)) ex E
lemma kW(U:jh){i:Nat}(hi:2<=i){X:zb}{Y:X->T.c}:N Y (λ _=>L (bR T) (vL T U 0 i 0)):=jP U (bh (by omega)) (sD U)
def kN(p:Nat×Nat):Nat×Nat:=if p.1+1<p.2 then(p.1+1,p.2)else if p.1<p.2 then(p.2,0) else if p.2<p.1 then(p.1,p.2+1)else(0,p.1+1)
lemma sE(n:Nat):unpair (n+1)=kN (unpair n):=by
 have e:n=Nat.pair (unpair n).1 (unpair n).2:=(cD n).symm
 generalize (unpair n).1=a,(unpair n).2=b at e;subst e;rw[zn];dsimp only[kN];have h:∀ x y,Nat.pair x y=if x<y then y*y+x else x*x+x+y:=λ _ _=>rfl;by_cases o:a<b
 ·by_cases l:a+1<b
  ·rw[if_pos l,show Nat.pair a b+1=Nat.pair (a+1) b by rw[h,h,if_pos o,if_pos l];omega,zn]
  ·have D:b=a+1:=by omega
   rw[if_neg l,if_pos o,D,show Nat.pair a (a+1)+1=Nat.pair (a+1) 0 by rw[h,h,if_pos (by omega),if_neg (by omega)];omega,zn]
 ·by_cases l:b<a
  ·rw[if_neg (by omega),if_neg o,if_pos l,show Nat.pair a b+1=Nat.pair a (b+1)by rw[h,h,if_neg o,if_neg (by omega)];omega,zn]
  ·have D:b=a:=by omega
   rw[if_neg (by omega),if_neg o,if_neg l,D,show Nat.pair a a+1=Nat.pair 0 (a+1)by rw[h,h,if_neg (by omega),if_pos (by omega)];simp only[Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul];omega,zn]
def sF(T:TV):H T:=dM T λ n=>a_ (ai T (unpair n).1) (ai T (unpair n).2)
def sG(w a b a' l:H T):T.c:=v8 λ h=>vW (L h w) (vW (qd h a) (wk (vW (L h b) (vW (aC a' h) (aC l b))) (wk (vW (aC h b) (vW (aC a' b) (mn l))) (wk (vW (L b a) (vW (aC a' a) (qd l b))) (vW (aC a b) (vW (mn a') (aC l h)))))))
lemma vD{X:zb}{Y:X->T.c}{qn bv:X->H T}{a b:X->Nat}(qS:N Y λ s=>aC (qn s) (ai T (a s)))(G:N Y λ s=>aC (bv s) (ai T (b s)))(na:N Y λ s=>vY (a s))(nb:N Y λ s=>vY (b s)):N Y (λ s=>sG (bR T) (qn s) (bv s) (ai T (kN (a s,b s)).1) (ai T (kN (a s,b s)).2)):=by
 have D:∀{β:zb}{Δ C:β->T.c}{jx}(_:Wk Y Δ jx)(x y:X->Nat),N Y (λ s=>vY (x s))->N Y (λ s=>vY (y s))->(∀{qZ:zb}{E:qZ->T.c}{o},Wk Δ E o->(∀ c,x (jx (o c))<y (jx (o c)))->N E (C∘o))->(∀{qZ:zb}{E:qZ->T.c}{o},Wk Δ E o->(∀ c,¬x (jx (o c))<y (jx (o c)))->N E (C∘o))-> N Δ C:=λ g x y nx ny k1 k2=>hE (dy (λ u v=>if u<v then 1 else 0) (cL (nat_lt.comp fst snd) (cS 1) (cS 0)).to_comp (g nx) (g ny)) (aS 1) (k1 (vZ Subtype.val) λ s=>by have h:=s.2;split_ifs at h with l;exact l) (k2 (vZ Subtype.val) λ s l=>s.2 (f0 l));have qk:=bB Nat.succ succ.to_comp na
 exact a3 _ (a8 qk) (vX (oX (jL (au qS))) (D aL (λ s=>a s+1) b qk nb (λ{_ _ r0} g l=>fi (K (λ s=>by have J:a (r0 s)+1<b (r0 s):=l s;dsimp only[kN];rw[if_pos J];rfl) (vX (aQ (au (g G)) (mE l (g qk) (g nb))) (vX (aq _) (au (g G)))))) (λ{_ _ r0} g nl=>D g a b na nb
   (λ{_ _ r1} g1 l=>eI (fi (K (λ s=>by
    have J:¬a (r0 (r1 s))+1<b (r0 (r1 s)):=nl (r1 s);have qY:a (r0 (r1 s))<b (r0 (r1 s)):=l s
    dsimp only[kN];rw[if_neg J,if_pos qY])
    (vX (aK (K (λ s=>ay (aC _) (ay (ai T) (Nat.le_antisymm (l s) (Nat.not_lt.mp (nl (r1 s)))))) (aq _)) (au (g1 (g G))))
     (vX (au (g1 (g G))) (lN (aq _)))))))
   (λ{_ _ r1} g1 nl1=>D (λ{P} x=>g1 (g x)) b a nb na
    (λ{_ _ r2} g2 l=>eI (eI (fi (K (λ s=>by
     have J:¬a (r0 (r1 (r2 s)))+1<b (r0 (r1 (r2 s))):=nl (r1 (r2 s));have qY:¬a (r0 (r1 (r2 s)))<b (r0 (r1 (r2 s))):=nl1 (r2 s);have U:b (r0 (r1 (r2 s)))<a (r0 (r1 (r2 s))):=l s
     dsimp only[kN];rw[if_neg J,if_neg qY,if_pos U];rfl)
     (vX (a6 (au (g2 (g1 (g G)))) (aQ (au (g2 (g1 (g qS)))) (mE l (g2 (g1 (g nb))) (g2 (g1 (g na))))))
      (vX (au (g2 (g1 (g qS)))) (oX (jL (au (g2 (g1 (g G))))))))))))
    (λ{_ _ r2} g2 nl2=>eI (eI (eI (K (λ s=>by
     have J:¬a (r0 (r1 (r2 s)))+1<b (r0 (r1 (r2 s))):=nl (r1 (r2 s));have qY:¬a (r0 (r1 (r2 s)))<b (r0 (r1 (r2 s))):=nl1 (r2 s);have U:¬b (r0 (r1 (r2 s)))<a (r0 (r1 (r2 s))):=nl2 s
     dsimp only[kN];rw[if_neg J,if_neg qY,if_neg U])
     (vX (aK (g2 (g1 (g qS))) (aK (K (λ s=>ay (aC _) (ay (ai T) (Nat.le_antisymm (Nat.not_lt.mp (nl2 s)) (Nat.not_lt.mp (nl1 (r2 s)))))) (aq _)) (au (g2 (g1 (g G))))))
      (vX (lN (aq _)) (aq _)))))))))))
lemma vE{X:zb}{Y:X->T.c}{a b:X->Nat}{a' E:X->H T}(h:N Y λ s=>sG (bR T) (ai T (a s)) (ai T (b s)) (a' s) (E s)):N Y (λ s=>vW (aC (a' s) (ai T (kN (a s,b s)).1)) (aC (E s) (ai T (kN (a s,b s)).2))):=
 dh aL h λ{_ _ r0} _ _ _ hs=>by
  have o:=oW (V hs);exact jb aL (O hs) (λ{_ _ r1} g c=>uU aL (m:=λ s=>a (r0 (r1 s))+1) (a6 (g o) (V c)) λ{_ _ r2} g1 l=>K (λ s=>by have D:a (r0 (r1 (r2 s)))+1<b (r0 (r1 (r2 s))):=l s;dsimp only[kN];rw[if_pos D];rfl) (vX (aK (g1 (V (O c))) (g1 (g o))) (g1 (O (O c))))) (λ{_ _ r1} g d=>jb aL d (λ{_ _ r2} g1 c=>f6 aL (m:=λ s=>a (r0 (r1 (r2 s)))+1) (aK (au (g1 (g o))) (V c)) λ{_ _ r3} g2 e=>K (λ s=>by have G:a (r0 (r1 (r2 (r3 s))))+1=b (r0 (r1 (r2 (r3 s)))):=e s;dsimp only[kN];rw[if_neg (by omega),if_pos (by omega)];rfl) (vX (g2 (V (O c))) (kq (g2 (O (O c)))))) (λ{_ _ r2} g1 d1=>jb aL d1 (λ{_ _ r3} g2 c=>uU aL (V c) λ{_ _ r4} g3 l=>K (λ s=>by have D:b (r0 (r1 (r2 (r3 (r4 s)))))<a (r0 (r1 (r2 (r3 (r4 s))))):=l s;dsimp only[kN];rw[if_neg (by omega),if_neg (by omega),if_pos D];rfl) (vX (g3 (V (O c))) (oW (g3 (O (O c)))))) (λ{_ _ r3} g2 c=>f6 aL (V c) λ{_ _ r4} g3 e=>K (λ s=>by have G:a (r0 (r1 (r2 (r3 (r4 s)))))=b (r0 (r1 (r2 (r3 (r4 s))))):=e s;dsimp only[kN];rw[if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl) (vX (kq (g3 (V (O c)))) (aK (g3 (O (O c))) (g3 (g2 (g1 (g o)))))))))
lemma rF{X:zb}{Y:X->T.c}{m n:X->Nat}(h:∀ a,m a=n a):N Y (λ a=>aC (ai T (m a)) (ai T (n a))):=K (λ a=>ay (aC (ai T (m a))∘ai T) (h a)) (aq _)
lemma rG(U:jh){X:zb}{Y:X->T.c}:N Y (λ _=>L (sF T) (vL T U 0 2 2)):=by
 let s:=vL T U 0 2 0;let pU:∀{T:TV},H T->H T->H T->H T->T.c:=λ{T} m w n q=>v8 λ g=>vW (L g m) (vW (wa λ k=>v9 (L k w) (wa λ u=>v9 (L u m) (wa λ v=>v9 (L v m) (v9 (vW (fA g k u) (fA g k v)) (aC u v))))) (vW (v8 λ z=>vW (L z w) (vW (mn z) (v8 λ p=>vW (L p m) (vW (lM p z z) (fA g z p))))) (vW (wa λ k=>v9 (L k w) (v9 (L k n) (wa λ G=>v9 (L G w) (v9 (qd G k) (wa λ a=>v9 (L a w) (wa λ b=>v9 (L b w) (wa λ p=>v9 (L p m) (v9 (vW (lM p a b) (fA g k p)) (v8 λ a'=>vW (L a' w) (v8 λ E=>vW (L E w) (vW (sG w a b a' E) (v8 λ p'=>vW (L p' m) (vW (lM p' a' E) (fA g G p')))))))))))))) (fA g n q))))
 have sS:∀{k}(w a b a' E:Fin k),fJ k (λ{T}(e:_->H T)=>sG (e w) (e a) (e b) (e a') (e E)):=
  λ{k} w a b a' E=>by simpa[sG,qc,qa]using bQ w (bs (mu (fL k) (fW a)) (oH (bs (je (fL k) (fW b)) (bs (jR (fW a') (fL k)) (jR (fW E) (fW b)))) (oH (bs (jR (fL k) (fW b)) (bs (jR (fW a') (fW b)) (j3 (fW E)))) (oH (bs (je (fW b) (fW a)) (bs (jR (fW a') (fW a)) (mu (fW E) (fW b)))) (bs (jR (fW a) (fW b)) (bs (j3 (fW a')) (jR (fW E) (fL k))))))))
 have sU:fJ 4 (λ{T}(e:_->H T)=>pU (e 0) (e 1) (e 2) (e 3)):=by simpa[pU,jd,fL,fW]using bQ (0:Fin 4) (bs (dp 1 (dp 0 (dp 0 (iz (bs (dG 4 5 6) (dG 4 5 7)) (jR 6 7))))) (bs (bQ 1 (bs (j3 5) (bQ 0 (bs (iI 6 5 5) (dG 4 5 6))))) (bs (dp 1 (iz (je 5 2) (dp 1 (iz (mu 6 5) (dp 1 (dp 1 (dp 0 (iz (bs (iI 9 7 8) (dG 4 5 9)) (bQ 1 (bQ 1 (bs (sS 1 7 8 10 11) (bQ 0 (bs (iI 12 10 11) (dG 4 6 12)))))))))))))) (dG 4 2 3))))
 have s0:fJ 3 (λ{T}(e:_->H T)=>v8 λ n=>vW (L n (e 1))
  (v8 λ q=>vW (L q (e 0)) (vW (lM (e 2) n q) (pU (e 0) (e 1) n q)))):=by
  have ag:=n9 sU (m:=5) (λ i=>if i.1<2 then⟨i.1,by omega⟩else⟨i.1+1,by omega⟩) (λ⟨i,hi⟩⟨j,hj⟩ h=>Fin.ext (by rcases i with _|_|_|_|i<;>rcases j with _|_|_|_|j<;>first|rfl|omega|cases h))
  simpa[jd,fL,fW]using bQ (1:Fin 3) (bQ 0 (bs (iI 2 3 4) ag))
 have u1:=(fst.comp zU).to_comp;have u2:=(snd.comp zU).to_comp;let qZ:=λ r=>a_ (ai T (unpair r).1) (ai T (unpair r).2)
 have o:∀{β:zb}{Δ:β->T.c}{r:β->Nat},N Δ (λ b=>vY (r b))-> N Δ (λ b=>L (qZ (r b)) s):=λ J=>mT U (aS 0) (jP U (bh (by omega)) (jQ U (bB _ u1 J))) (jP U (bh (by omega)) (jQ U (bB _ u2 J)));have ms:N Y (λ _=>L s (vL T U 0 2 1)):=lL U (λ _=>bh ⟨rfl,a4 ⟨rfl,ck⟩⟩) (aS 0) (aS 0)
 refine jZ U (k:=2) (i:=2) (u:=λ _=>0) (j:=λ _=>1) s0 (d:=λ _=>s) (e:=λ _=>jd (jd Fin.elim0 s) (bR T)) (aS 0) (aS 1) ms (λ⟨r,hr⟩=>by rcases r with _|_|r;exacts[ms,jP U (i2:=2) (Or.inr ⟨rfl,ck⟩) (kW U le_rfl),absurd hr (by omega)]) (λ _ _ _ h=>dh aL h λ d1 _ nw h1=>dh aL h1 λ d2 qv qm h2=>
   dh aL (O h2) λ Q gv _ hg=>d_ aL (Q (d2 nw)) λ{_ E0 r0} g0 n hn en=>by
    have ih:=T.t (Y:=E0) (B:=λ c k=>v9 (T.v (k<=n c)) (fA (gv (r0 c)) (ai T k) (qZ k))) (gV aL λ m _=>dh aL (V (O (m (g0 hg)))) λ qn _ _ qS=>dh aL (O qS) λ jx _ _ hp=>fK (fG (O hp)) (au (kq (jx (V qS)))) (au (aK (kr (V hp)) (bE (kq (jx (V qS))) (kq (jx (V qS)))))))
     (aD λ q=>gV aL λ{_ _ r0'} m l=>o_ aL l λ{_ _ r1} qn hl=>by
      have M:=qn (m q);have qY:=V (O M);have gq:=λ{P}(x:N E0 P)=>v5 (V M) (vZ (λ c=>(r0' (r1 c)).1) x);have pk:=v6 (O (O M)) (T.l λ c _ _=>cG (hl c));have G:=bB Nat.succ succ.to_comp qY;have n1:=bB _ u1 qY;have n2:=bB _ u2 qY;have a2:=v6 (gJ (gJ (gJ (v6 (gJ (v6 (gJ (V (O (O (gq (g0 hg))))) (a8 qY)) (aQ (au (gq en)) (mE hl qY (gq hn)))) (a8 G)) (oX (aq _))) (a8 n1)) (a8 n2)) (o qY)) (vX (kt (aq _)) pk)
      exact dh aL a2 λ jx _ _ k1=>dh aL k1 λ I _ _ k2=>dh aL (O k2) λ qk _ _ k3=>
       have R:=vE (qk (V k2))
       fK (fG (O k3)) (aq _) (au (aK (kr (V k3))
        (K (λ _=>by dsimp only[qZ];rw[←sE];rfl) (bE (V R) (O R))))))
    have ac:=v6 (v5 (vX (T.h E0) hn) (vZ (λ c=>(c,bp (n c))) ih)) (T.l λ _ _ _=>le_rfl);have uq:=v6 (gJ (gJ (gJ (V (g0 hg)) (a8 hn)) (g0 (Q qm))) (o hn)) (vX (fK (fG (O (O (O (g0 hg))))) (au en) (aq _)) ac)
    exact a6 (au (aK (kr (g0 (Q (V h2)))) (bE en uq))) (cX hn))
  (λ _ _ qS=>d_ aL qS λ{E1 E0 _} _ n hn ez=>by
   have ab:N E0 (λ c=>L (jC T qZ (n c)) s):=tS U (i:=1) (g:=λ _=>qZ) (k:=n) (λ _ _ J=>mT U (i:=1) (aS 0) (jP U (i2:=2) (bh (by omega)) (jQ U J)) (o J)) hn
   refine vX (a6 (au ez) (mT U (i:=1) (aS 0) (jP U (i2:=2) (bh (by omega)) (jQ U hn)) (o hn))) (a3 _ (a8 hn) (a3 _ (o hn) (vX (kt ez) (a3 _ ab (vX (uA (g:=λ _=>qZ) hn) (vX (a3 _ (a8 (aS 0)) (vX (lN (aq _)) (a3 _ (o (aS 0)) (vX (kt (aq _)) (jf (qQ (λ _=>Nat.zero_le _) (aS 0) hn)))))) (vX (gH aL _ λ m _ kw=>gV aL λ qn kl=>gH aL _ λ jx _ _=>gV aL λ I sc=>gH aL _ λ qk _ _=>gH aL _ λ F _ _=>gH aL _ λ C _ _=>gV aL λ A hp=>d_ aL (y:=λ _=>bR T) (A (C (F (qk (I (jx (qn kw))))))) λ f k qY ek=>
    uU aL (m:=k) (n:=λ _=>n _) (a6 ek (f (A (C (F (qk (I (jx kl)))))))) λ{_ _ p9} m9 lk=>by
     let q:=λ{P} x=>m9 (f (A (C (F (qk (I (jx (qn (m (P:=P) x)))))))))
     exact tQ (q hn) (mw (a':=λ c=>ai T (k (p9 c))) (m9 (f (O hp))) (m9 ek) (aq _)) λ{_ _ p10} m10 r J er=>
      f6 aL (m:=λ c=>k (p9 (p10 c))) (n:=r) (V (bM er)) λ D a1=>by
       let r':=λ{P} x=>D (m10 (P:=P) x);have ik:=bM (aK (au (kr (r' (m9 (f (V hp)))))) (D (O (bM er))));have G:=bB Nat.succ succ.to_comp (D J)
       exact a3 _ (a8 (bB _ u1 G)) (a3 _ (a8 (bB _ u2 G)) (vX (K (λ _=>by dsimp only[Function.comp_apply,id_eq];rw[sE];rfl) (vD (V ik) (O ik) (bB _ u1 (D J)) (bB _ u2 (D J)))) (a3 _ (o G) (vX (kt (aq _))
          (have aj:=aK (oW (r' (m9 (f (A (C (F (qk sc)))))))) (jL (r' (m9 ek)))
           fK (qQ (λ c=>Nat.succ_le_of_lt (a1 c▸lk _)) G (r' (q hn))) (aK aj (rF (T:=T) λ c=>ay Nat.succ (a1 c))) (aq _)))))))
    (jf (qQ (λ _=>le_rfl) hn hn))))))))))
def n_(h p a b:H T):T.c:=v8 λ u=>vW (L u h) (v8 λ v=>vW (L v u) (v8 λ q=>vW (L q v) (vW (lM q a b) (fA h p q))))
lemma jv{k:Nat}(h p a b:Fin k):fJ k (λ{_} e=>n_ (e h) (e p) (e a) (e b)):=by simpa[n_,qc,qa]using bQ h (bQ (fL k) (bQ (fL (k+1)) (bs (iI (fL (k+2)) (fW (fW (fW a))) (fW (fW (fW b)))) (dG (fW (fW (fW h))) (fW (fW (fW p))) (fL (k+2))))))
lemma lr{X:zb}{Y:X->T.c}{p a b:X->H T}{n x y:X->Nat}(h:∀ s,Nat.pair (x s) (y s)=n s)(D:N Y λ s=>vY (n s))(o:N Y λ s=>aC (p s) (ai T (n s)))(E:N Y λ s=>aC (a s) (ai T (x s)))(G:N Y λ s=>aC (b s) (ai T (y s))):N Y (λ s=>n_ (sF T) (p s) (a s) (b s)):=
 have l:N Y (λ s=>L (a_ (ai T (n s)) (a_ (ai T (unpair (n s)).1) (ai T (unpair (n s)).2))) (sF T)):=cX D
 a3 _ l (a3 _ (cy (aq _)) (a3 _ (cy (aq _)) (vX (kt (bE (K (λ s=>by rw[←h s,zn]) (au E))
   (K (λ s=>by rw[←h s,zn]) (au G)))) (fK l o (aq _)))))
lemma lw{X:zb}{Y:X->T.c}{o p a b:X->H T}{n:X->Nat}(qY:N Y λ s=>aC (o s) (sF T))(_hn:N Y λ s=>vY (n s))(G:N Y λ s=>aC (p s) (ai T (n s)))(h:N Y λ s=>n_ (o s) (p s) (a s) (b s)):N Y (λ s=>vW (aC (a s) (ai T (unpair (n s)).1)) (aC (b s) (ai T (unpair (n s)).2))):=dh aL h λ qS _ _ E=>dh qS E λ J _ _ jx=>dh J jx λ l _ _ D=>bM (aK (au (kr (V D))) (jB (g:=λ _ r=>a_ (ai T (unpair r).1) (ai T (unpair r).2)) (aQ (l qY) (mw (O D) (l G) (aq _)))))
lemma vG{P:∀{T:TV},(Fin 5->H T)->T.c}(o:fJ 5 @P):fJ 4 (λ{T}(e:_->H T)=>v8 λ x=>vW (L x (e 0)) (v8 λ y=>vW (L y (e 0)) (vW (lM (e 3) x y) (P (f5 (e 0) (e 1) (e 2) x y))))):=by
 have l:=n9 o (m:=6) (λ i=>if i.1<3 then⟨i.1,by omega⟩else⟨i.1+1,by omega⟩) (λ⟨a,_⟩⟨b,_⟩ h=>by dsimp only at h;split_ifs at h<;>cases h<;>[rfl;omega;omega;exact Fin.ext (by omega)])
 have eq:(λ{T:TV}(e:Fin 6->H T)=>P λ i=>e (if i.1<3 then⟨i.1,by omega⟩else⟨i.1+1,by omega⟩))=
  λ{T}(e:_->H T)=>P (f5 (e 0) (e 1) (e 2) (e 4) (e 5)):=by
  funext T e;congr 1;funext ⟨r,hr⟩;rcases r with _|_|_|_|_|r;exacts[rfl,rfl,rfl,rfl,rfl,absurd hr (by omega)]
 exact bQ (0:Fin 4) (bQ 0 (bs (iI 3 4 5) (eq▸l)))
lemma vH{f:Nat->Nat}{P:∀{T:TV},(Fin 5->H T)->T.c}(jx:fJ 5 @P){X:zb}{Y:X->T.c}{D E:X->H T}(G:∀{β:zb}{Δ:β->T.c}{π:β->X},Wk Y Δ π->∀n y:β->Nat,N Δ (λ b=>vY (n b))->N Δ (λ b=>vY (y b))-> N Δ (λ b=>P (f5 (bR T) (D (π b)) (E (π b)) (ai T (n b)) (ai T (y b))))-> N Δ λ b=>T.v (y b=f (n b))){β:zb}{Δ:β->T.c}{π:β->X}(g:Wk Y Δ π)(z:β->H T)(h:N Δ (λ b=>v8 λ x=>vW (L x (bR T)) (v8 λ y=>vW (L y (bR T)) (vW (lM (z b) x y) (P (f5 (bR T) (D (π b)) (E (π b)) x y)))))):N Δ (λ b=>L (z b) (dM T λ n=>ai T (f n))):=dh aL h λ{_ _ r1} g1 xv xw h'=>dh aL h' λ{_ _ r2} g2 yv yw hp=>d_ aL (y:=λ _=>bR T) (g2 xw) λ{_ _ r3} g3 n hn ex=>
   d_ aL (y:=λ _=>bR T) (g3 yw) λ{_ _ r4} g4 r hr ey=>by
    have o:=vO (T:=T) jx (a:=λ _=>bR T) (b:=λ c=>D (π (r1 (r2 (r3 (r4 c)))))) (c:=λ c=>E (π (r1 (r2 (r3 (r4 c)))))) (x:=λ c=>xv (r2 (r3 (r4 c)))) (x':=λ c=>ai T (n (r4 c))) (y:=λ c=>yv (r3 (r4 c))) (y':=λ c=>ai T (r c)) (g4 ex) ey (g4 (g3 (O hp)))
    exact o_ aL (G (λ{Q} u=>g4 (g3 (g2 (g1 (g (P:=Q) u))))) (λ c=>n (r4 c)) r (g4 hn) hr o) λ l qY=>
     have J:=bE (l (g4 ex)) (aK (l ey) (K (λ c=>ay (λ k=>aC (ai T k) (ai T (f _))) (qY c).symm) (aq _)))
     a6 (au (aK (kr (l (g4 (g3 (V hp))))) J)) (cX (l (g4 hn)))
lemma qe(U:jh){j:Nat}(hj:2<=j){f:Nat->Nat}(J:ad f){P:∀{T:TV},(Fin 5->H T)->T.c}(jx:fJ 5 @P){X:zb}{Y:X->T.c}{D E:X->H T}(qS:N Y λ a=>L (D a) (vL T U 0 (j+1) 0))(m2:N Y λ a=>L (E a) (vL T U 0 (j+1) 0))(qk:∀{β:zb}{Δ:β->T.c}{π:β->X},Wk Y Δ π->∀n y:β->Nat,N Δ (λ b=>vY (n b))->N Δ (λ b=>vY (y b))-> N Δ (λ b=>P (f5 (bR T) (D (π b)) (E (π b)) (ai T (n b)) (ai T (y b))))-> N Δ λ b=>T.v (y b=f (n b)))(qn:∀{β:zb}{Δ:β->T.c}{π:β->X},Wk Y Δ π->∀n:β->Nat,N Δ (λ b=>vY (n b))-> N Δ λ b=>P (f5 (bR T) (D (π b)) (E (π b)) (ai T (n b)) (ai T (f (n b))))):N Y (λ _=>L (dM T λ n=>ai T (f n)) (vL T U 0 (j+2) 0)):=by
 have G:N Y (λ _=>L (bR T) (vL T U 0 (j+1) 0)):=kW U (by omega);have l:∀{z:X->H T},N Y (λ a=>L (z a) (vL T U 0 (j+1) 0))-> N Y (λ a=>L (z a) (vL T U 0 (j+1) 1)):=λ h=>jP U (i2:=j+1) (a4 ⟨rfl,ck⟩) h;exact jP U (i2:=j+2) (bh (bN _)) (jZ U (k:=3) (i:=j+1) (u:=λ _=>0) (j:=λ _=>1) (vG jx) (d:=λ _=>bO 4 (bR T) (bR T)) (e:=λ a=>f3 (bR T) (D a) (E a)) (aS 0) (aS 1) (l (rD U (i:=j) G G)) (λ r=>match r with|⟨0,_⟩=>l G|⟨1,_⟩=>l qS|⟨2,_⟩=>l m2) (λ g z _ h=>vH jx qk g z h) (λ g _ hz=>d_ aL hz λ qZ n o qY=>vX (a6 (au qY) (p8 (a8 o) (a8 (bB f J o)))) (a3 _ (a8 o) (a3 _ (a8 (bB f J o)) (vX (kt qY) (qn (λ{P} x=>qZ (g x)) n o))))))
lemma uY{f:Nat->Nat}(qY:Nat.Primrec f):∃i:Nat,3<=i/\∀(U:jh){T:TV}{X:zb}{Y:X->T.c},N Y (λ _=>L (dM T λ n=>ai T (f n)) (vL T U 0 i 0)):=by
 have G:∀(U:jh){T:TV}{k:Nat},3<=k->∀{X:zb}{Y:X->T.c},N Y (λ _=>L (sF T) (vL T U 0 k 0)):=λ U{_ _} hk=>jP U (bh (show 2<_ by omega)) (rG U);have o:∀{h},Nat.Primrec h->ad h:=λ h=>(nat_iff.mpr h).to_comp
 induction qY with
 |zero=>exact⟨4,by omega,λ U{T}=>qe U le_rfl (o .zero) (j3 4)
  (kW U (by omega)) (kW U (by omega))
  (λ _ _ _ _ _ h=>f6 aL (kq h) λ _ e=>T.l λ s _ _=>e s)
  (λ _ _ _=>lN (aq _))⟩
 |succ=>exact⟨4,by omega,λ U{T}=>qe U le_rfl (o .succ) (mu 4 3)
  (kW U (by omega)) (kW U (by omega))
  (λ _ x y _ _ h=>f6 aL (m:=y) (n:=λ s=>x s+1) (oW h) λ _ e=>T.l λ s _ _=>e s)
  (λ _ _ _=>oX (aq _))⟩
 |left=>exact⟨4,by omega,λ U{T}=>qe U le_rfl (o .left) (bQ 0 (jv 1 3 4 5))
  (G U le_rfl) (G U le_rfl)
  (λ _ _ _ nn _ h=>dh aL h λ g _ _ hu=>f6 aL (V (lw (aq _) (g nn) (aq _) hu)) λ _ e=>T.l λ s _ _=>e s)
  (λ _ _ nn=>a3 _ (a8 (bB _ (o .right) nn))
   (lr (λ _=>cD _) nn (aq _) (aq _) (aq _)))⟩
 |right=>exact⟨4,by omega,λ U{T}=>qe U le_rfl (o .right) (bQ 0 (jv 1 3 5 4))
  (G U le_rfl) (G U le_rfl)
  (λ _ _ _ nn _ h=>dh aL h λ g _ _ hu=>f6 aL (O (lw (aq _) (g nn) (aq _) hu)) λ _ e=>T.l λ s _ _=>e s)
  (λ _ _ nn=>a3 _ (a8 (bB _ (o .left) nn))
   (lr (λ _=>cD _) nn (aq _) (aq _) (aq _)))⟩
 |@pair f g qY hg if1 ig1=>
  obtain⟨i1,I,qk⟩:=if1;obtain⟨i2,F,J⟩:=ig1;let j:=max i1 i2
  refine⟨j+2,by omega,λ U{T}=>qe U (j:=j) (by omega) (zK.comp (nat_iff.mpr qY) (nat_iff.mpr hg)).to_comp (bQ 1 (bQ 5 (bQ 5 (bs (iI 1 6 7) (bQ 0 (bQ 0 (bs (jv 2 4 8 9) (bs (dG 6 3 8) (dG 7 3 9)))))))))
   (mT U (aS 0) (jP U (bh (by omega)) (qk U)) (jP U (bh (by omega)) (J U))) (G U (by omega))
   (λ _ x y _ ny h=>dh aL h λ b1 _ _ k1=>dh aL k1 λ b2 _ _ k2=>
    dh aL k2 λ b3 _ _ k3=>dh aL (O k3) λ b4 _ _ k4=>dh aL k4 λ b5 _ _ k5=>by
     have ik:=bM (kr (b5 (b4 (V k3))));have iu:=lw (aq _) (b5 (b4 (b3 (b2 (b1 ny))))) (aq _) (V k5);have ef:N _ (λ s=>aC (ai T (unpair (y _)).1) (ai T (f (x _)))):=aK (au (V iu)) (jB (g:=λ _ k=>ai T (f k)) (aQ (au (V ik)) (fG (V (O k5)))));have eg:N _ (λ s=>aC (ai T (unpair (y _)).2) (ai T (g (x _)))):=aK (au (O iu)) (jB (g:=λ _ k=>ai T (g k)) (aQ (au (O ik)) (fG (O (O k5)))))
     exact f6 aL ef λ d e1=>f6 aL (d eg) λ{_ _ C} _ e2=>
      T.l λ s _ _=>by
       have I:=e1 (C s);have F:=e2 s
       dsimp only[Function.comp_apply,id_eq]at I F ⊢;rw[←I,←F,zu])
   (λ _ _ nn=>a3 _ (cy (aq _)) (a3 _ (di (aq _)) (a3 _ (cy (aq _)) (vX (kt (aq _)) (a3 _ (a8 (bB f (o qY) nn)) (a3 _ (a8 (bB g (o hg) nn)) (vX (lr (λ _=>rfl) (bB (λ k=>Nat.pair (f k) (g k)) (zK.comp (nat_iff.mpr qY) (nat_iff.mpr hg)).to_comp nn) (aq _) (aq _) (aq _))
    (vX (jf (cX nn)) (jf (cX nn))))))))))⟩
 |@comp f g qY hg if1 ig1=>
  obtain⟨i1,I,qk⟩:=if1;obtain⟨i2,F,J⟩:=ig1;let j:=max i1 i2
  exact⟨j+2,by omega,λ U{T}=>qe U (j:=j) (by omega) (o (.comp qY hg))
   (bQ 0 (bs (dG 2 3 5) (dG 1 5 4)))
   (jP U (bh (by omega)) (qk U)) (jP U (bh (by omega)) (J U))
   (λ _ x y _ _ h=>dh aL h λ{_ _ r0} _ _ _ k1=>f6 aL (m:=y∘r0) (n:=λ s=>f (g (x (r0 s)))) (jB (g:=λ _ k=>ai T (f k)) (mw (O k1) (jB (g:=λ _ k=>ai T (g k)) (fG (V k1))) (aq _))) λ _ e=>T.l λ s _ _=>e s)
   (λ _ _ nn=>a3 _ (a8 (bB g (o hg) nn))
    (vX (jf (cX nn)) (jf (cX (bB g (o hg) nn)))))⟩
 |@prec f g qY hg if1 ig1=>
  obtain⟨i1,I,qk⟩:=if1;obtain⟨i2,F,J⟩:=ig1;let j:=max i1 i2
  let A:Nat->Nat->Nat:=λ a k=>Nat.rec (motive:=λ _=>Nat) (f a) (λ r ih=>g (Nat.pair a (Nat.pair r ih))) k;have ac:=o (.prec qY hg);have a2:=zK.to_comp.to₂
  have av:fJ 5 (λ{T}(e:_->H T)=>v8 λ u1=>vW (L u1 (e 1)) (v8 λ gf=>vW (L gf u1) (v8 λ gg=>vW (L gg u1) (vW (lM (e 1) gf gg) (v8 λ u2=>vW (L u2 (e 2)) (v8 λ J=>vW (L J u2) (v8 λ G=>vW (L G u2) (vW (lM (e 2) J G) (v8 λ a=>vW (L a (e 0)) (v8 λ m=>vW (L m (e 0)) (vW (n_ G (e 3) a m) (v8 λ h=>vW (L h J) (vW (wa λ k=>v9 (L k (e 0)) (wa λ r=>v9 (L r (e 0)) (wa λ s=>v9 (L s (e 0)) (v9 (vW (fA h k r) (fA h k s)) (aC r s))))) (vW (v8 λ z=>vW (L z (e 0)) (vW (mn z) (v8 λ v0=>vW (L v0 (e 0)) (vW (fA gf a v0) (fA h z v0))))) (vW (wa λ k=>v9 (L k (e 0)) (v9 (L k m) (wa λ sk=>v9 (L sk (e 0)) (v9 (qd sk k) (wa λ r=>v9 (L r (e 0)) (v9 (fA h k r) (v8 λ p1=>vW (L p1 (e 0)) (v8 λ p2=>vW (L p2 (e 0)) (v8 λ r'=>vW (L r' (e 0)) (vW (n_ G p1 k r) (vW (n_ G p2 a p1) (vW (fA gg p2 r') (fA h sk r')))))))))))))
   (fA h m (e 4))))))))))))))))):=by
   simpa[jd,fL,fW]using bQ (1:Fin 5) (bQ 5 (bQ 5 (bs (iI 1 6 7) (bQ 2 (bQ 8 (bQ 8 (bs (iI 2 9 10) (bQ 0 (bQ 0 (bs (jv 10 3 11 12) (bQ 9 (bs (dp 0 (dp 0 (dp 0 (iz (bs (dG 13 14 15) (dG 13 14 16)) (jR 15 16))))) (bs (bQ 0 (bs (j3 14) (bQ 0 (bs (dG 6 11 15) (dG 13 14 15))))) (bs (dp 0 (iz (je 14 12) (dp 0 (iz (mu 15 14) (dp 0 (iz (dG 13 14 16) (bQ 0 (bQ 0 (bQ 0 (bs (jv 10 17 14 16) (bs (jv 10 18 11 17) (bs (dG 7 18 19) (dG 13 15 19))))))))))))) (dG 13 12 4)))))))))))))))
  refine⟨j+2,by omega,λ U{T X Y}=>?_⟩
  have ns:∀{T:TV}{β:zb}{Δ:β->T.c}{x r:β->Nat},N Δ (λ s=>vY (x s))->N Δ (λ s=>vY (r s))-> N Δ (λ s=>vY (A (x s) (r s))):=λ{_ _ _ x r} nx nr=>K (λ s=>by rw[zn]) (bB (λ q=>A (unpair q).1 (unpair q).2) ac (dy Nat.pair a2 nx nr))
  refine qe U (j:=j) (by omega) ac av (mT U (aS 0) (jP U (bh (by omega)) (qk U)) (jP U (bh (by omega)) (J U))) (mT U (aS 0) (lL U (i1:=1) (λ _=>bh ⟨rfl,bh (by omega)⟩) (aS 0) (aS 0)) (G U (by omega))) (λ _ n y nn ny h=>dh aL h λ{_ _ d} g1 _ _ k1=>dh aL k1 λ{_ _ qn} g2 _ _ k2=>dh aL k2 λ{_ _ q3} g3 _ _ k3=>dh aL (O k3) λ{_ _ q4} g4 _ _ k4=>dh aL k4 λ{_ _ q5} g5 _ _ k5=>dh aL k5 λ{_ _ q6} g6 _ _ k6=>dh aL (O k6) λ{_ _ q7} g7 _ _ k7=>dh aL k7 λ{_ _ q8} g8 _ _ k8=>
    dh aL (O k8) λ{_ _ q9} g9 hv _ k9=>by
     let g0:=λ{P} x=>g9 (g8 (g7 (g6 (g5 (g4 (g3 (g2 (g1 (P:=P) x))))))));let n0:=λ s=>n (d (qn (q3 (q4 (q5 (q6 (q7 (q8 (q9 s)))))))));have aj:=bM (au (kr (g9 (g8 (g7 (g6 (g5 (g4 (V k3)))))))));have eg:=O (bM (au (kr (g9 (g8 (g7 (V k6)))))));have iu:=lw eg (g0 nn) (aq _) (g9 (V k8));let a:=λ s=>(unpair (n0 s)).1;let m:=λ s=>(unpair (n0 s)).2
     have na:=bB _ (o .left) (g0 nn);have E:=bB _ (o .right) (g0 nn)
     have ih:=T.t (B:=λ c k=>v9 (T.v (k<=m c)) (fA (hv c) (ai T k) (ai T (A (a c) k)))) (gV aL λ w _=>dh aL (V (O (w k9))) λ p _ _ D=>dh aL (O D) λ w2 _ _ jx=>fK (fG (O jx)) (au (kq (w2 (V D)))) (au (jB (g:=λ _ k=>ai T (f k)) (aQ (w2 (p (w (V aj)))) (mw (V jx) (w2 (p (w (V iu)))) (aq _))))))
      (aD λ q=>gV aL λ{_ _ z0} w lk=>o_ aL lk λ{_ _ D} p l=>by
       let u:=λ{P} x=>v5 (V (p (w q))) (T.H (B:=P) (λ s=>(z0 (D s)).1) x);have nk:=V (O (p (w q)));have hk:=v6 (O (O (p (w q)))) (T.l λ s _ _=>cG (l s));have am:=v6 (gJ (v6 (gJ (v6 (gJ (V (O (O (u k9)))) (a8 nk)) (aQ (au (u (O iu))) (mE l nk (u E)))) (a8 (bB Nat.succ (o .succ) nk))) (oX (aq _))) (a8 (ns (u na) nk))) hk
       exact dh aL am λ r1 _ bc c1=>dh aL c1 λ C _ b0 c2=>dh aL c2 λ M _ _ c3=>
        d_ aL (y:=λ _=>bR T) (M (C bc)) λ b v1 ax ar=>d_ aL (y:=λ _=>bR T) (b (M b0)) λ qS v2 ba ab=>by
         let Q:=λ{P} x=>qS (b (M (C (r1 (u (P:=P) x)))));have nk':=qS (b (M (C (r1 nk))));have ag:=lw (Q eg) (qS ax) (qS ar) (qS (b (V c3)));have ao:=lw (Q eg) ba ab (qS (b (V (O c3))))
         exact f6 aL (V ag) λ{_ _ s1} D e1=>f6 aL (D (O ag)) λ{_ _ s2} jx e2=>f6 aL (jx (D (aK (au (Q (V iu))) (V ao)))) λ{_ _ s3} z3 e3=>f6 aL (aK (rF (T:=T) λ s=>(congrArg₂ Nat.pair (e1 (s2 (s3 s))) (e2 (s3 s))).trans (cD _)) (aK (au (z3 (jx (D (qS ar))))) (z3 (jx (D (O ao)))))) λ{_ _ s4} z4 e4=>
          have bd:=aK (z4 (z3 (jx (D ab)))) (rF (T:=T) λ s=>((congrArg₂ Nat.pair (e3 (s4 s)) (e4 s)).trans (cD _)).symm)
          fK (fG (z4 (z3 (jx (D (qS (b (O (O (O c3)))))))))) (aq _)
           (au (jB (g:=λ _ k=>ai T (g k)) (aQ (z4 (z3 (jx (D (Q (O aj)))))) (mw (z4 (z3 (jx (D (qS (b (V (O (O c3))))))))) bd (aq _)))))
          )
     have hm:=v6 (v5 (vX wo E) (vZ (λ s=>(s,bp (m s))) ih)) (T.l λ _ _ _=>le_rfl)
     exact f6 aL (v6 (gJ (gJ (gJ (V k9) (a8 E)) (a8 (g0 ny))) (a8 (ns na E))) (vX (fK (fG (O (O (O k9)))) (au (O iu)) (aq _)) hm)) λ _ e=>T.l λ s _ _=>e s)
   (λ _ n nn=>by
    let a:=λ s=>(unpair (n s)).1;let m:=λ s=>(unpair (n s)).2
    have na:=bB _ (o .left) nn;have E:=bB _ (o .right) nn;have aw:=tS U (T:=T) (g:=λ s k=>ai T (A (a s) k)) (i:=0) (λ w _ nr=>mT U (aS 0) (jQ U nr) (jQ U (ns (w na) nr))) E;refine a3 _ (cy (aq _)) (a3 _ (di (aq _)) (a3 _ (cy (aq _)) (vX (kt (aq _)) (a3 _ (cy (aq _)) (a3 _ (di (aq _)) (a3 _ (cy (aq _)) (vX (kt (aq _)) (a3 _ (a8 na) (a3 _ (a8 E) (vX (lr (λ _=>cD _) nn (aq _) (aq _) (aq _)) (a3 _ aw (vX (uA (g:=λ s k=>ai T (A (a s) k)) (m:=λ _=>bR T) E) (vX (a3 _ (a8 (aS 0)) (vX (lN (aq _)) (a3 _ (a8 (bB f (o qY) na)) (vX (jf (cX na)) (jf (qQ (λ _=>Nat.zero_le _) (aS 0) E)))))) (vX ?_ (jf (qQ (λ _=>le_rfl) E E))))))))))))))))
    exact gH aL _ λ qk _ _=>gV aL λ J km=>gH aL _ λ m3 _ _=>gV aL λ m4 sc=>gH aL _ λ W _ _=>gV aL λ R hk=>tQ (R (W (m4 (m3 (J (qk E)))))) (fG hk) λ d r nr er=>
      uU aL (a6 (V (bM er)) (d (R (W (m4 (m3 km)))))) λ qn rl=>by
       let w:=λ{P} x=>qn (d (R (W (m4 (m3 (J (qk (P:=P) x)))))));have a1:=qn nr;have a0:=dy Nat.pair a2 a1 (ns (w na) a1);have qZ:=dy Nat.pair a2 (w na) a0
       exact a3 _ (a8 a0) (a3 _ (a8 qZ) (a3 _ (a8 (bB g (o hg) qZ)) (vX (lr (λ _=>rfl) a0 (aq _) (qn (V (bM er))) (qn (O (bM er)))) (vX (lr (λ _=>rfl) qZ (aq _) (aq _) (aq _)) (vX (jf (cX qZ)) (fK (qQ rl (bB Nat.succ (o .succ) a1) (w E)) (aK (oW (qn (d (R (W sc))))) (jL (qn (V (bM er))))) (aq _))))))))
lemma qf{R:Nat->Nat->vU}(h:Primrec₂ R):∃i:Nat,3<=i/\∀(U:jh){T:TV}{X:zb}{Y:X->T.c},N Y (λ _=>L (dM T λ q=>ai T (bif R (unpair q).1 (unpair q).2 then 1 else 0)) (vL T U 0 i 0)):=uY (nat_iff.mp (Primrec.cond (h.comp (fst.comp zU) (snd.comp zU)) (cS 1) (cS 0)))
def mU(s c x:Nat):vU :=
 match Code.evaln s (ap c) x with
 |Option.some 1=>true|_=>false
lemma mI{s c x:Nat}:mU s c x=true↔Code.evaln s (ap c) x=Option.some 1:=by
 dsimp[mU];cases Code.evaln s (ap c) x with
 |none=>simp|some v=>rcases v with _|_|v<;>simp
lemma nE:aa (λ p:Nat×Nat×Nat=>mU p.1 p.2.1 p.2.2):=by
 have h:=Code.primrec_evaln.comp (pair (pair fst (f7.comp (fst.comp snd))) (snd.comp snd))
 exact(cP h (cS false)
  (cV.comp snd (cS 1)).to₂).of_eq λ⟨s,c,x⟩=>by
  dsimp[mU];cases Code.evaln s (ap c) x with
  |none=>rfl|some v=>cases v with|zero=>rfl|succ v=>cases v<;>rfl
lemma qR{Q:Nat->Nat->vU}(l:Primrec₂ Q){X:zb}{Y:X->T.c}{x:X->Nat}(D:N Y λ a=>vY (x a))(h:∀ a,∃s,Q s (x a)=true):N Y (λ a=>vY (Nat.find (h a))):=
 have hp:Nat.Partrec (λ x=>oL λ s=>de (Q s x)):=Partrec.nat_iff.mp (Partrec.rfind ((aW (l.comp snd fst)).partrec.of_eq λ⟨_,_⟩=>rfl))
 ov hp (λ a=>Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (lP (h a)).symm,λ o=>Part.mem_some_iff.mpr (aB (Nat.find_min (h a) o)).symm⟩) D
lemma tT:∀{b:vU},1=(bif b then 1 else 0)->b=true|true,_=>rfl|false,h=>nomatch h
lemma qg{R:Nat->Nat->Nat->Nat->vU}(hR:Primrec₂ (λ s q:Nat=>R s (unpair q).1 (unpair (unpair q).2).1 (unpair (unpair q).2).2)):N (λ _:aA=>T.e) (λ _=>L (H.mk {t:Nat×Nat×Nat //∃s,R s t.1 t.2.1 t.2.2=true} (λ t=>vW (vY t.1.1) (vW (vY t.1.2.1) (vY t.1.2.2))) (λ t=>eV (ai T t.1.1) (ai T t.1.2.1) (ai T t.1.2.2))) (jj T)):=by
 obtain⟨i,hi,hm⟩:=qf hR;let gp:=λ q:Nat=>ai T (bif R (unpair q).1 (unpair (unpair q).2).1 (unpair (unpair (unpair q).2).2).1 (unpair (unpair (unpair q).2).2).2 then 1 else 0)
 have sp:fJ 5 (λ{T}(e:_->H T)=>v8 λ a=>vW (L a (e 0)) (v8 λ b=>vW (L b (e 0)) (v8 λ c=>vW (L c (e 0)) (v8 λ bc=>vW (L bc (e 3)) (vW (lM bc b c) (vW (lM (e 4) a bc) (v8 λ s=>vW (L s (e 0)) (v8 λ y=>vW (L y (e 0)) (v8 λ u=>vW (L u (e 0)) (v8 λ p=>vW (L p (e 0)) (v8 λ o=>vW (L o (e 0)) (vW (n_ (e 1) y b c) (vW (n_ (e 1) u a y) (vW (n_ (e 1) p s u) (vW (v8 λ z=>vW (L z (e 0)) (vW (mn z) (qd o z)))
   (fA (e 2) p o)))))))))))))))):=by
  simpa[jd,fL,fW]using bQ (0:Fin 5) (bQ 0 (bQ 0 (bQ 3 (bs (iI 8 6 7) (bs (iI 4 5 8) (bQ 0 (bQ 0 (bQ 0 (bQ 0 (bQ 0 (bs (jv 1 10 6 7) (bs (jv 1 11 5 10) (bs (jv 1 12 9 11) (bs (bQ 0 (bs (j3 14) (mu 13 14))) (dG 2 12 13)))))))))))))))
 have om:=kW gW (i:=i+1) (by omega) (Y:=λ _:aA=>T.e);have C:=rD gW om om;have o3:=rD gW om C;have m:=λ{z:aA->H T}(h:N (λ _:aA=>T.e) λ a=>L (z a) (vL T gW 0 (i+1) 0))=>jP gW (a4 ⟨rfl,ck⟩) h;have pr:=zK.to_comp.to₂
 exact n8 gW (jZ gW (k:=4) sp (d:=λ _=>bO 4 (bR T) (bO 4 (bR T) (bR T))) (e:=λ _=>f4 (bR T) (sF T) (dM T gp) (bO 4 (bR T) (bR T))) (aS 0) (aS 1) (m o3)
  (λ r=>match r with
   |⟨0,_⟩=>m om|⟨1,_⟩=>m (jP gW (bh (by omega)) (rG gW))
   |⟨2,_⟩=>m (jP gW (bh (by omega)) (hm gW))|⟨3,_⟩=>m C)
  (λ _ _ _ h=>dh aL h λ d1 _ aw h1=>dh aL h1 λ d2 _ bw h2=>dh aL h2 λ W _ cw h3=>dh aL h3 λ A _ _ h4=>dh aL (O (O h4)) λ n _ sw h5=>dh aL h5 λ f _ ao h6=>dh aL h6 λ qk _ am h7=>dh aL h7 λ qZ _ ac h8=>dh aL h8 λ d9 _ _ h9=>dh aL (V (O (O (O h9)))) λ d0 _ _ hz=>
   let g:=λ{P} x=>d0 (d9 (P:=P) x)
   d_ aL (g (qZ (qk (f (n (A (W (d2 aw)))))))) λ qS a na ea=>
   d_ aL (qS (g (qZ (qk (f (n (A (W bw)))))))) λ jx b nb eb=>
   d_ aL (jx (qS (g (qZ (qk (f (n (A cw)))))))) λ J c nc ec=>
   d_ aL (J (jx (qS (g (qZ (qk (f sw))))))) λ G s _ es=>
   d_ aL (G (J (jx (qS (g (qZ (qk ao))))))) λ E n1 ab e1=>
   d_ aL (E (G (J (jx (qS (g (qZ am))))))) λ D n2 ag e2=>
   d_ aL (D (E (G (J (jx (qS (g ac))))))) λ l n3 aj j=>by
    let w:=λ{P} x=>l (D (E (G (J (jx (qS (P:=P) x))))));have u1:=lw (aq _) (l (D ab)) (l (D e1)) (w (d0 (V h9)));have u2:=lw (aq _) (l ag) (l e2) (w (d0 (V (O h9))));have B:=lw (aq _) aj j (w (d0 (V (O (O h9)))));have eo:=aK (oW (w (O hz))) (jL (kq (w (V hz))));have eg:=aK (au eo) (jB (g:=λ _=>gp) (mw (w (d0 (O (O (O (O h9)))))) j (aq _)))
    exact f6 aL (aK (au (l (D (E (G (J eb)))))) (V u1)) λ{_ _ q1} r1 k1=>f6 aL (r1 (aK (au (l (D (E (G ec))))) (O u1))) λ{_ _ q2} r2 k2=>f6 aL (r2 (r1 (aK (au (l (D (E (G (J (jx ea))))))) (V u2)))) λ{_ _ q3} r3 k3=>f6 aL (r3 (r2 (r1 (aK (au (l (D e1))) (O u2))))) λ{_ _ q4} r4 k4=>f6 aL (r4 (r3 (r2 (r1 (aK (au (l (D (E es)))) (V B)))))) λ{_ _ q5} r5 k5=>f6 aL (r5 (r4 (r3 (r2 (r1 (aK (au (l e2)) (O B))))))) λ{_ _ q6} r6 k6=>
     f6 aL (m:=λ _=>1) (r6 (r5 (r4 (r3 (r2 (r1 eg)))))) λ{_ _ q7} r7 k7=>by
      let q:=λ{P} x=>r7 (r6 (r5 (r4 (r3 (r2 (r1 (P:=P) x))))))
      exact bo (λ x=>⟨(a _,b _,c _),by
       have e:=k7 x;dsimp only[gp,Function.comp_apply,id_eq]at e;have M:=k5 (q6 (q7 x));have I:=k6 (q7 x);have j:=k3 (q4 (q5 (q6 (q7 x))));have Q:=k4 (q5 (q6 (q7 x)));have X:=k1 (q2 (q3 (q4 (q5 (q6 (q7 x))))));have a0:=k2 (q3 (q4 (q5 (q6 (q7 x)))));dsimp only[Function.comp_apply,id_eq]at M I j Q X a0;rw[←M,←I,←j,←Q,←X,←a0]at e
       exact⟨_,by have:=tT e;simpa only[Function.comp_apply,id_eq]using this⟩⟩)
       (vX (q (l (D (E (G (J (jx na))))))) (vX (q (l (D (E (G (J nb)))))) (q (l (D (E (G nc)))))))
       (aK (kr (q (l (D (E (G (J (jx (qS (g (qZ (qk (f (n (V (O h4)))))))))))))))) (bE (q (l (D (E (G (J (jx ea))))))) (aK (kr (q (l (D (E (G (J (jx (qS (g (qZ (qk (f (n (V h4)))))))))))))))
        (bE (q (l (D (E (G (J eb)))))) (q (l (D (E (G ec))))))))))
  (λ _ _ hz=>d_ aL hz λ _ t ht ez=>by
   have na:=V ht;have nb:=V (O ht);have nc:=O (O ht);have U:=dy Nat.pair pr nb nc;have qY:=dy Nat.pair pr na U;have a1:∀ x,∃s,R s (unpair (Nat.pair (t x).1.1 (Nat.pair (t x).1.2.1 (t x).1.2.2))).1 (unpair (unpair (Nat.pair (t x).1.1 (Nat.pair (t x).1.2.1 (t x).1.2.2))).2).1 (unpair (unpair (Nat.pair (t x).1.1 (Nat.pair (t x).1.2.1 (t x).1.2.2))).2).2=true:=λ x=>by simpa only[zn]using(t x).2
   have ns:=qR hR qY a1;have qn:=dy Nat.pair pr ns qY
   exact vX (a6 (au ez) (p8 (a8 na) (p8 (a8 nb) (a8 nc)))) (a3 _ (a8 na) (a3 _ (a8 nb) (a3 _ (a8 nc) (a3 _ (p8 (a8 nb) (a8 nc)) (vX (kt (aq _)) (vX (kt ez) (a3 _ (a8 ns) (a3 _ (a8 U) (a3 _ (a8 qY) (a3 _ (a8 qn) (a3 _ (a8 (aS 1)) (vX (lr (λ _=>rfl) U (aq _) (aq _) (aq _)) (vX (lr (λ _=>rfl) qY (aq _) (aq _) (aq _)) (vX (lr (λ _=>rfl) qn (aq _) (aq _) (aq _)) (vX (a3 _ (a8 (aS 0)) (vX (lN (aq _)) (oX (aq _))))
     (jf (K (λ x=>by
      have F:=lP (a1 x);simp only[zn]at F
      exact ay (λ v=>L (a_ _ v) _) (ay (ai T) (by simp only[zn];cases h0:R _ _ _ _<;>[exact absurd (h0.symm.trans F) Bool.false_ne_true;rfl])))
      (cX (g:=λ _=>gp) qn))))))))))))))))))))
lemma mJ:N (λ _:aA=>T.e) (λ _=>L (bR T) (jj T)):=n8 gW (sD gW)
lemma qT:N (λ _:aA=>T.e) (λ _=>L (H.mk {q:Nat×Nat×Nat // 1∈(ap q.1).eval (Nat.pair q.2.1 q.2.2)} (λ q=>vW (vY q.1.1) (vW (vY q.1.2.1) (vY q.1.2.2))) (λ q=>eV (ai T q.1.1) (ai T q.1.2.1) (ai T q.1.2.2))) (jj T)):=by
 have u1:=fst.comp zU;have u2:=snd.comp zU;let S1:H T:=H.mk {q:Nat×Nat×Nat //∃s,mU s q.1 (Nat.pair q.2.1 q.2.2)=true} (λ q=>vW (vY q.1.1) (vW (vY q.1.2.1) (vY q.1.2.2))) (λ q=>eV (ai T q.1.1) (ai T q.1.2.1) (ai T q.1.2.2));let S2:H T:=H.mk {q:Nat×Nat×Nat // 1∈(ap q.1).eval (Nat.pair q.2.1 q.2.2)} (λ q=>vW (vY q.1.1) (vW (vY q.1.2.1) (vY q.1.2.2))) (λ q=>eV (ai T q.1.1) (ai T q.1.2.1) (ai T q.1.2.2));have l:Primrec₂ (λ s q=>mU s (unpair q).1 (Nat.pair (unpair (unpair q).2).1 (unpair (unpair q).2).2)):=(nE.comp (pair fst (pair (u1.comp snd) (zK.comp (u1.comp (u2.comp snd)) (u2.comp (u2.comp snd)))))).to₂;have h:N (λ _:aA=>T.e) (λ _=>L S1 (jj T)):=qg (R:=λ s a b c=>mU s a (Nat.pair b c)) l
 have eq:N (λ _:aA=>T.e) (λ _=>aC S1 S2):=mN aL (λ _ _ m=>d_ aL m λ _ t ht ez=>bo (y:=λ _=>S2) (λ x=>⟨(t x).1,let⟨s,hs⟩:=(t x).2;Code.evaln_complete.mpr ⟨s,mI.mp hs⟩⟩) ht ez)
  (λ _ _ m=>d_ aL m λ _ t ht ez=>bo (y:=λ _=>S1) (λ x=>⟨(t x).1,let⟨s,hs⟩:=Code.evaln_complete.mp (t x).2;⟨s,mI.mpr hs⟩⟩) ht ez)
 exact a6 eq h
lemma qh:N (λ _:aA=>T.e) (λ _=>L (H.mk {q:Nat×Nat×Nat // f8 q.1 q.2.1 q.2.2=true} (λ q=>vW (vY q.1.1) (vW (vY q.1.2.1) (vY q.1.2.2))) (λ q=>eV (ai T q.1.1) (ai T q.1.2.1) (ai T q.1.2.2))) (jj T)):=by
 have u1:=fst.comp zU;have u2:=snd.comp zU;let S1:H T:=H.mk {q:Nat×Nat×Nat //∃_:Nat,f8 q.1 q.2.1 q.2.2=true} (λ q=>vW (vY q.1.1) (vW (vY q.1.2.1) (vY q.1.2.2))) (λ q=>eV (ai T q.1.1) (ai T q.1.2.1) (ai T q.1.2.2));let S2:H T:=H.mk {q:Nat×Nat×Nat // f8 q.1 q.2.1 q.2.2=true} (λ q=>vW (vY q.1.1) (vW (vY q.1.2.1) (vY q.1.2.2))) (λ q=>eV (ai T q.1.1) (ai T q.1.2.1) (ai T q.1.2.2));have h:N (λ _:aA=>T.e) (λ _=>L S1 (jj T)):=qg (lS.comp (pair (pair (u1.comp snd) (u1.comp (u2.comp snd))) (u2.comp (u2.comp snd)))).to₂;have eq:N (λ _:aA=>T.e) (λ _=>aC S1 S2):=mN aL (λ _ _ m=>d_ aL m λ _ t ht ez=>bo (y:=λ _=>S2) (λ x=>⟨(t x).1,(t x).2.choose_spec⟩) ht ez) (λ _ _ m=>d_ aL m λ _ t ht ez=>bo (y:=λ _=>S1) (λ x=>⟨(t x).1,0,(t x).2⟩) ht ez);exact a6 eq h
lemma t6:N (λ n:ah Nat=>vY n.1) (λ n=>L (H.mk {j:Nat // j∉fI n.1} (λ j=>vY j.1) λ j=>ai T j.1) (jj T)):=by
 have u1:=fst.comp zU;have u2:=snd.comp zU
 rcases qf (R:=λ a p=>f8 a (unpair p).1 (unpair p).2)
  (lS.comp (pair
   (pair fst (u1.comp snd)) (u2.comp snd))).to₂ with⟨i,hi,hm⟩
 let qn:=λ q:Nat=>ai T (bif f8 (unpair q).1 (unpair (unpair q).2).1 (unpair (unpair q).2).2 then 1 else 0)
 have sp:fJ 5 (λ{T}(e:_->H T)=>wa λ s=>v9 (L s (e 0)) (v8 λ qY=>vW (L qY (e 0)) (v8 λ D=>vW (L D (e 0)) (v8 λ z=>vW (L z (e 0)) (vW (mn z)
   (vW (n_ (e 1) qY (e 4) s) (vW (n_ (e 1) D (e 3) qY) (fA (e 2) D z)))))))):=by
  simpa[jd,fL,fW]using dp (0:Fin 5) (bQ 0 (bQ 0 (bQ 0 (bs (j3 8) (bs (jv 1 6 4 5) (bs (jv 1 7 3 6) (dG 2 7 8)))))))
 have m:=λ{z:ah Nat->H T}(h:N (λ n:ah Nat=>vY n.1) λ a=>L (z a) (vL T gW 0 i 0))=>jP gW (a4 ⟨rfl,ck⟩) h;have pr:=zK.to_comp.to₂
 exact n8 gW (jZ gW (k:=4) sp (d:=λ _=>bR T) (e:=λ n=>f4 (bR T) (sF T) (dM T qn) (ai T n.1)) (aS 0) (aS 1) (m (kW gW (by omega)))
  (λ r=>match r with
   |⟨0,_⟩=>m (kW gW (by omega))|⟨1,_⟩=>m (jP gW (bh (by omega)) (rG gW))
   |⟨2,_⟩=>m (hm gW)|⟨3,_⟩=>m (jP gW (bh (by omega)) (jQ gW wo)))
  (λ{_ _ ρ0} g _ zw h=>d_ aL zw λ{γ E σ} g1 j nj ez=>
   vv aL (λ x p hp=>show j x∉fI (ρ0 (σ x)).1 from λ⟨s,hs⟩=>by
    have fl:N E (λ y=>T.v (j y=j x->f8 (ρ0 (σ y)).1 (j x) s=false)):=dh aL (gJ (g1 h) (a8 (aS s))) λ d1 _ a0 h1=>dh aL h1 λ u _ ab h2=>dh aL h2 λ b _ _ qk=>
     d_ aL (b (u a0)) λ o n1 a1 e1=>d_ aL (o (b ab)) λ G n2 a2 e2=>by
      have l:=lw (aq _) (G a1) (G e1) (G (o (V (O qk))));have qZ:=lw (aq _) a2 e2 (G (o (V (O (O qk)))));have eg:=aK (au (kq (G (o (V qk))))) (jB (mw (G (o (O (O (O qk))))) e2 (aq _)))
      exact f6 aL (aK (au (G (o (b (u (d1 ez)))))) (V l)) λ{_ _ q1} r1 k1=>f6 aL (r1 (O l)) λ{_ _ q2} r2 k2=>f6 aL (r2 (r1 (V qZ))) λ{_ _ q3} r3 k3=>f6 aL (r3 (r2 (r1 (aK (au (G e1)) (O qZ))))) λ{_ _ q4} r4 k4=>
       f6 aL (m:=λ _=>0) (r4 (r3 (r2 (r1 eg)))) λ{_ _ q5} _ k5=>T.l λ y _ _ ej=>by
        have e:=k5 y;have t:=k3 (q4 (q5 y));have f:=k4 (q5 y);have U:=k1 (q2 (q3 (q4 (q5 y))));have qS:=k2 (q3 (q4 (q5 y)));dsimp only[qn,Function.comp_apply,id_eq]at e t f U qS ej;rw[←t,←f,←U,←qS,ej]at e;cases h0:f8 _ (j x) s<;>simp[h0]at e;rfl
    have e:f8 (ρ0 (σ x)).1 (j x) s=false:=(T.U p _).mp (v_ fl x p hp) rfl;rw[hs]at e;cases e)
   λ m' nh=>bo (λ x=>⟨j _,nh x⟩) (m' nj) (m' ez))
  (λ{_ _ p0} g _ hz=>d_ aL hz λ{_ _ qY} g1 j nj ez=>vX (a6 (au ez) (a8 nj))
   (gH aL _ λ{_ _ D} w _ sw=>d_ aL sw λ{_ _ p3} o s ns es=>by
    have jx:=dy Nat.pair pr (o (w nj)) ns;have J:=dy Nat.pair pr (o (w (g1 (g wo)))) jx
    exact a3 _ (a8 jx) (a3 _ (a8 J) (a3 _ (a8 (aS 0)) (vX (lN (aq _)) (vX (lr (λ _=>rfl) jx (aq _) (o (w ez)) es) (vX (lr (λ _=>rfl) J (aq _) (aq _) (aq _))
     (jf (K (λ x=>by
      exact ay (λ v=>L (a_ _ v) _) (ay (ai T) (by have c:=cE (p0 (qY (D (p3 x)))).1 (Nat.pair (j (D (p3 x))).1 (s x));have l:=cE (j (D (p3 x))).1 (s x);dsimp only[qn,Function.comp_apply,id_eq];rw[ay Prod.fst c,ay Prod.snd c,ay Prod.fst l,ay Prod.snd l];cases h0:f8 (p0 (qY (D (p3 x)))).1 (j (D (p3 x))).1 (s x)<;>[rfl;exact absurd ⟨s x,h0⟩ (j (D (p3 x))).2]))) (cX (g:=λ _=>qn) J)))))))))))
lemma vJ(U:jh):∃i:Nat,3<=i/\∀{T:TV}{X:zb}{Y:X->T.c},N Y (λ _=>L (gk T U.w.cr) (vL T U 0 i 0)):=by
 rcases qf (R:=λ s p=>mU s U.w.cr p)
  (nE.comp (pair fst (pair (cS U.w.cr) snd)))
  with⟨i,hi,hm⟩
 refine⟨i+2,by omega,λ{T X Y}=>?_⟩;let qn:=λ q:Nat=>ai T (bif mU (unpair q).1 U.w.cr (unpair q).2 then 1 else 0)
 have sp:fJ 4 (λ{T}(e:_->H T)=>v8 λ a=>vW (L a (e 0)) (v8 λ b=>vW (L b (e 0)) (vW (lM (e 3) a b) (v8 λ s=>vW (L s (e 0)) (v8 λ n=>vW (L n (e 0)) (v8 λ j=>vW (L j (e 0)) (v8 λ o=>vW (L o (e 0)) (vW (n_ (e 1) n a b) (vW (n_ (e 1) j s n)
   (vW (v8 λ z=>vW (L z (e 0)) (vW (mn z) (qd o z))) (fA (e 2) j o))))))))))):=by
  simpa[jd,fL,fW]using bQ (0:Fin 4) (bQ 0 (bs (iI 3 4 5) (bQ 0 (bQ 0 (bQ 0 (bQ 0 (bs (jv 1 7 4 5) (bs (jv 1 8 6 7) (bs (bQ 0 (bs (j3 10) (mu 9 10))) (dG 2 8 9))))))))))
 have om:=kW U (i:=i+1) (by omega) (Y:=Y);have m:=λ{z:X->H T}(h:N Y λ a=>L (z a) (vL T U 0 (i+1) 0))=>jP U (a4 ⟨rfl,ck⟩) h;have pr:=zK.to_comp.to₂
 exact jP U (bh (bN _)) (jZ U (k:=3) sp (d:=λ _=>bO 4 (bR T) (bR T)) (e:=λ _=>f3 (bR T) (sF T) (dM T qn)) (aS 0) (aS 1) (m (rD U om om))
  (λ r=>match r with
   |⟨0,_⟩=>m om|⟨1,_⟩=>m (jP U (bh (by omega)) (rG U))
   |⟨2,_⟩=>m (jP U (i2:=i+1) (bh (by omega)) (hm U)))
  (λ _ _ _ h=>dh aL h λ d1 _ aw h1=>dh aL h1 λ d2 _ bw h2=>dh aL (O h2) λ u _ sw h3=>dh aL h3 λ f _ a0 h4=>dh aL h4 λ qS _ ab h5=>dh aL h5 λ d6 _ _ h6=>dh aL (V (O (O h6))) λ d0 _ _ hz=>
   let g:=λ{P} x=>d0 (d6 (P:=P) x)
   d_ aL (g (qS (f (u (d2 aw))))) λ qk a na ea=>
   d_ aL (qk (g (qS (f (u bw))))) λ J b nb eb=>
   d_ aL (J (qk (g (qS (f sw))))) λ G s _ es=>
   d_ aL (G (J (qk (g (qS a0))))) λ E n1 a1 e1=>
   d_ aL (E (G (J (qk (g ab))))) λ l n2 a2 e2=>by
    let w:=λ{P} x=>l (E (G (J (qk (P:=P) x))));have u1:=lw (aq _) (l a1) (l e1) (w (d0 (V h6)));have u2:=lw (aq _) a2 e2 (w (d0 (V (O h6))));have eo:=aK (oW (w (O hz))) (jL (kq (w (V hz))));have eg:=aK (au eo) (jB (g:=λ _=>qn) (mw (w (d0 (O (O (O h6))))) e2 (aq _)))
    exact f6 aL (aK (au (l (E (G (J ea))))) (V u1)) λ{_ _ q1} r1 k1=>f6 aL (r1 (aK (au (l (E (G eb)))) (O u1))) λ{_ _ q2} r2 k2=>f6 aL (r2 (r1 (aK (au (l (E es))) (V u2)))) λ{_ _ q3} r3 k3=>f6 aL (r3 (r2 (r1 (aK (au (l e1)) (O u2))))) λ{_ _ q4} r4 k4=>
     f6 aL (m:=λ _=>1) (r4 (r3 (r2 (r1 eg)))) λ{_ _ q5} r5 k5=>by
      let q:=λ{P} x=>r5 (r4 (r3 (r2 (r1 (P:=P) x))))
      exact bo (λ x=>⟨(a _,b _),by
       have e:=k5 x;dsimp only[qn,Function.comp_apply,id_eq]at e;have A:=k3 (q4 (q5 x));have y:=k4 (q5 x);have qZ:=k1 (q2 (q3 (q4 (q5 x))));have qY:=k2 (q3 (q4 (q5 x)));dsimp only[Function.comp_apply,id_eq]at A y qZ qY;have ep:=(congrArg₂ Nat.pair qZ qY).trans (cD _);rw[←A,←y,←ep]at e
       exact Code.evaln_complete.mpr ⟨_,mI.mp (by have:=tT e;simpa only[Function.comp_apply,id_eq]using this)⟩⟩)
       (vX (q (l (E (G (J na))))) (q (l (E (G nb)))))
       (aK (kr (q (w (g (qS (f (u (V h2))))))))
        (bE (q (l (E (G (J ea))))) (q (l (E (G eb)))))))
  (λ _ _ hz=>d_ aL hz λ _ t ht ez=>by
   have na:=V ht;have nb:=O ht;have D:=dy Nat.pair pr na nb
   have ex:∀ x,∃s,mU s U.w.cr (Nat.pair (t x).1.1 (t x).1.2)=true:=λ x=>
    let⟨s,hs⟩:=Code.evaln_complete.mp (t x).2;⟨s,mI.mpr hs⟩
   have ns:=qR (nE.comp (pair fst (pair (cS U.w.cr) snd))).to₂ D ex;have jx:=dy Nat.pair pr ns D
   exact vX (a6 (au ez) (p8 (a8 na) (a8 nb))) (a3 _ (a8 na) (a3 _ (a8 nb) (vX (kt ez) (a3 _ (a8 ns) (a3 _ (a8 D) (a3 _ (a8 jx) (a3 _ (a8 (aS 1)) (vX (lr (λ _=>rfl) D (aq _) (aq _) (aq _)) (vX (lr (λ _=>rfl) jx (aq _) (aq _) (aq _)) (vX (a3 _ (a8 (aS 0)) (vX (lN (aq _)) (oX (aq _)))) (jf (K (λ x=>by exact ay (λ v=>L (a_ _ v) _) (ay (ai T) (by simp only[zn];rw[lP (ex x)];rfl))) (cX (g:=λ _=>qn) jx)))))))))))))))
def ti(m w r g:H T):T.c:=wa λ j=>v9 (L j w) (wa λ a=>v9 (L a m) (v9 (fA g j a) (vW (wa λ i=>v9 (L i w) (v9 (fA r i j) (v8 λ b=>vW (L b m) (fA g i b)))) (vW (wa λ z=>v9 (L z a) (v8 λ i=>vW (L i w) (vW (fA r i j) (fA g i z)))) (wa λ i=>v9 (L i w) (v9 (fA r i j) (wa λ b=>v9 (L b m) (v9 (fA g i b) (L b a)))))))))
def oI(m w r j a:H T):T.c:=v8 λ g=>vW (L g m) (vW (ti m w r g) (fA g j a))
lemma sH:fJ 5 (λ e=>oI (e 0) (e 1) (e 2) (e 3) (e 4)):=by simpa[oI,ti,jd,fL,fW]using bQ (0:Fin 5) (bs (dp 1 (dp 0 (iz (dG 5 6 7) (bs (dp 1 (iz (dG 2 8 6) (bQ 0 (dG 5 8 9)))) (bs (dp 7 (bQ 1 (bs (dG 2 9 6) (dG 5 9 8)))) (dp 1 (iz (dG 2 8 6) (dp 0 (iz (dG 5 8 9) (je 9 7)))))))))) (dG 5 3 4))
lemma tU(W:cn)(qS:∀ k,aH W.ca k){X:zb}{Y:X->T.c}{m a:X->H T}{k:X->Nat}(tr:N Y λ s=>eW (m s))(nk:N Y λ s=>vY (k s))(jx:N Y λ s=>L (a s) (m s))(h:N Y λ s=>oI (m s) (bR T) (gk T W.cr) (ai T (k s)) (a s)):N Y (λ s=>aC (a s) (bC T W ⟨k s,qS (k s)⟩)):=by
 let R:=gk T W.cr
 have rE:∀{X:zb}{Y:X->T.c}{i j:X->Nat},N Y (λ s=>fA R (ai T (i s)) (ai T (j s)))-> N Y (λ s=>T.v (aP W.cr (i s) (j s))):=λ h=>d_ aL (fG h) λ _ t _ et=>f6 aL (V (bM et)) λ E e1=>f6 E (E (O (bM et))) λ{_ _ ρ2} _ e2=>
   T.l λ s _ _=>by have f:=e1 (ρ2 s);have e:=e2 s;dsimp only[Function.comp_apply,id_eq]at f e;exact f▸e▸(t _).2
 have rI:∀{X:zb}{Y:X->T.c}{a b:X->Nat},(∀ s,aP W.cr (a s) (b s))-> N Y (λ s=>vY (a s))->N Y (λ s=>vY (b s))-> N Y (λ s=>fA R (ai T (a s)) (ai T (b s))):=λ{_ _ a b} hr qY nj=>jf (bo (λ s=>⟨(a s,b s),hr s⟩) (vX qY nj) (aq _))
 have qk:N (λ q:(H T×H T)×{n // aH W.ca n}=>vW (eW q.1.1) (vW (ti q.1.1 (bR T) R q.1.2) (vY q.2.1))) (λ q=>wa λ a=>v9 (L a q.1.1)
   (v9 (fA q.1.2 (ai T q.2.1) a) (aC a (bC T W q.2)))):=by
  refine T.u (r:=λ a b:(H T×H T)×{n // aH W.ca n}=>a.1=b.1/\aP W.cr a.2.1 b.2.1) (jl (·.2) (dJ zT W.wf)) (aD λ q=>gH aL _ λ g _ jx=>gV aL λ E ha=>?_)
  have D:=E (g (V q));have d:=E (g (O q));have U:=v6 (gJ (gJ (V (O D)) (a8 (O (O D)))) (E jx)) ha
  exact K (λ _=>ay (aC _) (c_ W _).symm) (mN aL (λ w _ qn=>dh aL (gJ (V (O (w U))) qn) λ J _ iw hi=>d_ aL iw λ o i qY ei=>
   o_ aL (rE (fK (fG (o (V hi))) (au ei) (aq _))) λ G dr=>by
    let l:=λ{P} x=>G (o (J (w (P:=P) x)))
    exact bo (λ s=>⟨⟨i _,qS _⟩,dr s⟩) (G qY) (v6 (gJ (v6 (bK (λ s=>⟨(_,⟨i _,qS _⟩),rfl,dr s⟩) (l d)) (vX (V (l D)) (vX (V (O (l D))) (G qY)))) (rz (V (l D)) (l (E jx)) (G (o (J qn))))) (fK (fG (G (o (O hi)))) (au (G ei)) (aq _))))
   (λ w _ zo=>d_ aL zo λ J b nb ez=>dh aL (v6 (gJ (V (J (w U))) (a8 nb))
    (rI (λ s=>(b s).2) nb (O (O (J (w D)))))) λ o y ym hy=>by
    let l:=λ{P} x=>o (J (w (P:=P) x))
    exact a6 (au (aK (o ez) (au (v6 (gJ (v6 (bK (λ s=>⟨(_,(b _).1),rfl,(b _).2⟩) (l d)) (vX (V (l D)) (vX (V (O (l D))) (o nb)))) ym) hy)))) (v6 (gJ (v6 (gJ (O (O (l U))) (a8 (o nb))) (rI (λ s=>(b _).2) (o nb) (O (O (l D))))) ym) hy)))
 exact dh aL h λ{_ _ qZ} g gv _ hg=>v6 (gJ (v5 (vX (g tr) (vX (V hg) (g nk))) (vZ (λ s=>((m (qZ s),gv s),(⟨k (qZ s),qS (k (qZ s))⟩:{n // aH W.ca n}))) qk)) (g jx)) (O hg)
lemma tV(W:cn)(o:∀ k,aH W.ca k){X:zb}{Y:X->T.c}{u k:X->Nat}(hu:∀ s,0<u s)(nu:N Y λ s=>vY (u s))(nk:N Y λ s=>vY (k s))(A:N Y λ s=>L (H.mk {j:Nat // aP W.cr j (k s)} (λ j=>vY j.1) λ j=>a_ (ai T j.1) (bC T W ⟨j.1,o j.1⟩)) (vL T ⟨W,o⟩ (u s) 1 0))(mo:N Y λ s=>L (bC T W ⟨k s,o (k s)⟩) (vL T ⟨W,o⟩ (u s) 1 0)):N Y (λ s=>oI (vL T ⟨W,o⟩ (u s) 1 0) (bR T) (gk T W.cr) (ai T (k s)) (bC T W ⟨k s,o (k s)⟩)):=by
 let U:jh:=⟨W,o⟩;let R:=gk T W.cr
 let fg:Nat->H T:=λ k=>H.mk {j:Nat // aP W.cr j k} (λ j=>vY j.1) λ j=>a_ (ai T j.1) (bC T W ⟨j.1,o j.1⟩)
 have rE:∀{X:zb}{Y:X->T.c}{i j:X->Nat},N Y (λ s=>fA R (ai T (i s)) (ai T (j s)))-> N Y (λ s=>T.v (aP W.cr (i s) (j s))):=λ h=>d_ aL (fG h) λ _ t _ et=>f6 aL (V (bM et)) λ d e1=>f6 d (d (O (bM et))) λ{_ _ ρ2} _ e2=>
   T.l λ s _ _=>by have z:=e1 (ρ2 s);have p:=e2 s;dsimp only[Function.comp_apply,id_eq]at z p;exact z▸p▸(t _).2
 have rI:∀{X:zb}{Y:X->T.c}{a b:X->Nat},(∀ s,aP W.cr (a s) (b s))-> N Y (λ s=>vY (a s))->N Y (λ s=>vY (b s))-> N Y (λ s=>fA R (ai T (a s)) (ai T (b s))):=λ{_ _ a b} hr ni nj=>jf (bo (λ s=>⟨(a s,b s),hr s⟩) (vX ni nj) (aq _));let d:=λ s=>ji (fg (k s)) (eJ (a_ (ai T (k s)) (bC T W ⟨k s,o (k s)⟩)));have gm:N Y (λ s=>L (d s) (vL T U (u s) 1 0)):=oG U (F:=λ a b=>ji a (eJ b)) (λ a b=>p_ a (jY b)) nu A (mT U nu (jc U (λ s=>a4 ⟨(hu s).ne,bh rfl⟩) (aS 0) (aS 0) (jQ U nk)) mo);have gE:∀{β:zb}{Δ C:β->T.c}{qZ}(_:Wk Y Δ qZ){j:β->Nat}{a:β->H T},N Δ (λ s=>fA (d (qZ s)) (ai T (j s)) (a s))->(∀(γ:zb)(E:γ->T.c)(ρ:γ->β),Wk Δ E ρ ->(∀ s,aP W.cr (j (ρ s)) (k (qZ (ρ s)))\/j (ρ s)=k (qZ (ρ s)))-> N E (λ s=>aC (a (ρ s)) (bC T W ⟨j (ρ s),o _⟩))-> N E λ s=>C (ρ s))->N Δ C:=λ{_ _ _ _} _{_ _} hp cb=>jb aL (kU (fG hp)) (λ{_ _ q1} qn l=>d_ aL l λ{_ _ q2} J r _ er=>f6 aL (V (bM er)) λ{_ _ q3} qk jx=>cb _ _ (λ s=>q1 (q2 (q3 s))) (λ{P} x=>qk (J (qn x))) (λ s=>bh (jx s▸(r (q3 s)).2)) (aK (qk (O (bM er))) (K (λ s=>by congr 2;exact Subtype.ext (jx s).symm) (aq _)))) (λ{_ _ q1} qn r=>f6 aL (V (bM (fS r))) λ{_ _ q2} J jx=>cb _ _ (λ s=>q1 (q2 s)) (λ{P} x=>J (qn x)) (λ s=>a4 (jx s)) (aK (J (O (bM (fS r)))) (K (λ s=>by congr 2;exact Subtype.ext (jx s).symm) (aq _))))
 have gI:∀{β:zb}{Δ:β->T.c}{qZ}(_:Wk Y Δ qZ){i:β->Nat},(∀ s,aP W.cr (i s) (k (qZ s)))->N Δ (λ s=>vY (i s))-> N Δ (λ s=>vW (L (bC T W ⟨i s,o _⟩) (vL T U (u (qZ s)) 1 0)) (fA (d (qZ s)) (ai T (i s)) (bC T W ⟨i s,o _⟩))):=λ{_ _ _} w{i} hr ni=>
  have n:N _ (λ s=>L (a_ (ai T (i s)) (bC T W ⟨i s,o _⟩)) (fg _)):=bo (λ s=>⟨i s,hr s⟩) ni (aq _)
  vX (rz (qP U) (rz (qP U) (rz (qP U) (w A) n) (cy (aq _))) (cy (aq _)))
   (jf (fD n))
 exact a3 d gm (vX (gH aL _ λ qn _ jw=>gH aL _ λ J _ _=>gV aL λ qk hj=>d_ aL (y:=λ _=>bR T) (qk (J jw)) λ f j nj jx=>gE (λ{P} x=>f (qk (J (qn x)))) (fK (fG (f hj)) (au jx) (aq _)) λ _ _ _ w5 dj ea=>vX (gH aL _ λ G _ iw=>gV aL λ D ij=>d_ aL (y:=λ _=>bR T) (D iw) λ qY i ni ei=>o_ aL (rE (fK (fG (qY ij)) (au ei) (au (qY (D (G (w5 jx))))))) λ qS dr=>
  have q:=gI (λ{P} x=>qS (qY (D (G (w5 (f (qk (J (qn x))))))))) (λ s=>(dj _).elim (W.tr (o _) (o _) (o _) (dr s)) λ e=>e▸dr s) (qS ni)
  a3 _ (V q) (fK (fG (O q)) (qS ei) (aq _)))
  (vX (gH aL _ λ G _ za=>d_ aL (K (λ _=>ay (L _) (c_ W _)) (aQ (G ea) za)) λ D b nb ez=>
   have q:=gI (λ{P} x=>D (G (w5 (f (qk (J (qn x))))))) (λ s=>(dj _).elim (W.tr (o _) (o _) (o _) (b s).2) λ e=>e▸(b s).2) nb
   a3 _ (a8 nb) (vX (fK (fG (rI (λ s=>(b s).2) nb (D (G (w5 nj))))) (aq _) (D (G (w5 jx))))
    (fK (fG (O q)) (aq _) ez)))
   (gH aL _ λ G _ iw=>gV aL λ D ij=>gH aL _ λ qY _ _=>gV aL λ qS ib=>d_ aL (y:=λ _=>bR T) (qS (qY (D iw))) λ m i ni ei=>o_ aL (rE (fK (fG (m (qS (qY ij)))) (au ei) (au (m (qS (qY (D (G (w5 jx))))))))) λ g dr=>gE (λ{P} x=>g (m (qS (qY (D (G (w5 (f (qk (J (qn x))))))))))) (fK (fG (g (m ib))) (au (g ei)) (aq _)) λ _ _ _ r7 _ eb=>aQ (au (r7 (g (m (qS (qY (D (G ea)))))))) (K (λ _=>ay (L _) (c_ W _).symm)
    (bo (λ s=>⟨⟨i _,o _⟩,dr _⟩) (r7 (g ni)) eb)))))
  (jf (f9 (eE (aq _)))))
lemma uB:fJ 5 (λ{T}(e:_->H T)=>v8 λ j=>vW (L j (e 1)) (vW (fA (e 2) j (e 3)) (v8 λ a=>vW (L a (e 0)) (vW (lM (e 4) j a) (oI (e 0) (e 1) (e 2) j a))))):=by
 have l:=n9 sH (m:=7) (λ i=>if i.1<3 then⟨i.1,by omega⟩else⟨i.1+2,by omega⟩) (λ⟨a,_⟩⟨b,_⟩ h=>by dsimp only at h;split_ifs at h<;>cases h<;>[rfl;omega;omega;exact Fin.ext (by omega)])
 simpa[jd,fL,fW]using bQ (1:Fin 5) (bs (dG 2 5 3) (bQ 0 (bs (iI 4 5 6) l)))
lemma qU(W:cn)(G:∀ k,aH W.ca k):N (λ _:aA=>T.e) (λ _=>L (H.mk Nat vY λ k=>a_ (ai T k) (bC T W ⟨k,G k⟩)) (jj T)):=by
 let U:jh:=⟨W,G⟩
 obtain⟨iR,_,mR⟩:=vJ U;let R:=gk T W.cr;let fg:Nat->H T:=λ k=>H.mk {j:Nat // aP W.cr j k} (λ j=>vY j.1) λ j=>a_ (ai T j.1) (bC T W ⟨j.1,G j.1⟩)
 have rE:∀{X:zb}{Y:X->T.c}{i j:X->Nat},N Y (λ s=>fA R (ai T (i s)) (ai T (j s)))-> N Y (λ s=>T.v (aP W.cr (i s) (j s))):=λ h=>d_ aL (fG h) λ _ t _ et=>f6 aL (V (bM et)) λ l e1=>f6 l (l (O (bM et))) λ{_ _ ρ2} _ e2=>
   T.l λ s _ _=>by have qk:=e1 (ρ2 s);have qY:=e2 s;dsimp only[Function.comp_apply,id_eq]at qk qY;exact qk▸qY▸(t _).2
 have rI:∀{X:zb}{Y:X->T.c}{a b:X->Nat},(∀ s,aP W.cr (a s) (b s))-> N Y (λ s=>vY (a s))->N Y (λ s=>vY (b s))-> N Y (λ s=>fA R (ai T (a s)) (ai T (b s))):=λ{_ _ a b} hr ni D=>jf (bo (λ s=>⟨(a s,b s),hr s⟩) (vX ni D) (aq _));have o:∀{i j:Nat}{X:zb}{Y:X->T.c}{u:X->Nat}(B:∀s,0<u s){z:X->H T},N Y (λ a=>L (z a) (vL T U 0 i j))->N Y (λ a=>L (z a) (vL T U (u a) 1 0)):=λ{i j _ _ u} B{_} h=>jc U (i1:=i) (i2:=1) (u1:=λ _=>0) (u2:=u) (λ s=>a4 ⟨(B s).ne,bh rfl⟩) (aS 0) (aS j) h;have f:=(nat_add.comp Primrec.id (cS 2)).to_comp;have ab:fJ 3 (λ{T}(e:_->H T)=>v8 λ j=>vW (L j (e 0)) (fA (e 1) j (e 2))):=bQ (0:Fin 3) (dG 1 3 2)
 have qn:N (λ x:ah {n // aH W.ca n}=>vY x.1.1) (λ x=>vW (L (fg x.1.1) (vL T U (x.1.1+2) 1 2)) (L (bC T W x.1) (vL T U (x.1.1+2) 1 4))):=
  T.u (X:=ah {n // aH W.ca n}) (A:=λ x=>vY x.1.1) (r:=λ a b=>aP W.cr a.1.1 b.1.1) (dJ ULift.down W.wf) (aD λ q=>by
   have E:=V q;have qS:N (iN q) (λ s=>vY (s.1.1+2)):=bB (λ n=>n+2) f E;have ih:=O q;have up:∀{j1 j2:Nat},j1<j2->∀{z:ah {n // aH W.ca n}->H T},N (iN q) (λ s=>L (z s) (vL T U (s.1.1+2) 1 j1))-> N (iN q) (λ s=>L (z s) (vL T U (s.1.1+2) 1 j2)):=λ{_ _} h{_} hm=>jc U (λ _=>bh ⟨rfl,a4 ⟨rfl,h⟩⟩) qS (aS _) hm
   have C:∀{β:zb}{Δ:β->T.c}{J:β->ah {n // aH W.ca n}}(_:Wk (iN q) Δ J){j:β->Nat},(∀ s,aP W.cr (j s) (J s).1.1)->N Δ (λ s=>vY (j s))-> N Δ (λ s=>vW (L (fg (j s)) (vL T U ((J s).1.1+2) 1 0))
     (L (bC T W ⟨j s,G _⟩) (vL T U ((J s).1.1+2) 1 0))):=λ{_ _ J} w{j} dr D=>by
    have p:=v6 (bK (λ s=>⟨bp ⟨j s,G _⟩,dr s⟩) (w ih)) D;have lt:∀{j0} s,pi W (j s+2) 1 j0 ((J s).1.1+2) 1 0:=λ s=>a4 ⟨λ e=>oE W (G (J s).1.1) (Nat.add_right_cancel e▸dr s),a4 (a4 ⟨by omega,by omega,by simpa using dr s⟩)⟩;exact vX (jc U (i1:=1) (i2:=1) (u1:=λ s=>j s+2) (u2:=λ s=>(J s).1.1+2) (j1:=λ _=>2) (j2:=λ _=>0) lt (bB (λ n=>n+2) f D) (aS 2) (V p)) (jc U (i1:=1) (i2:=1) (u1:=λ s=>j s+2) (u2:=λ s=>(J s).1.1+2) (j1:=λ _=>4) (j2:=λ _=>0) lt (bB (λ n=>n+2) f D) (aS 4) (O p))
   have ms:=lL U (i1:=1) (i2:=1) (j1:=λ _=>0) (j2:=λ _=>1) (λ _=>bh ⟨rfl,a4 ⟨rfl,ck⟩⟩) qS (aS 0)
   have mf:=jZ U (X:=ah {n // aH W.ca n}) (k:=4) (i:=1) (u:=λ s=>s.1.1+2) (j:=λ _=>1) (s:=λ s=>fg s.1.1) uB (d:=λ s=>vL T U (s.1.1+2) 1 0) (e:=λ s=>f4 (vL T U (s.1.1+2) 1 0) (bR T) R (ai T s.1.1)) qS (aS 1) ms
    (λ r=>match r with
     |⟨0,_⟩=>ms|⟨1,_⟩=>up ck (o (λ _=>by omega) (sD U))
     |⟨2,_⟩=>up ck (o (λ _=>by omega) mR)
     |⟨3,_⟩=>up ck (o (λ _=>by omega) (jQ U E)))
    (λ _ _ _ h=>dh aL h λ _ _ jw qk=>dh aL (O qk) λ g _ am qY=>d_ aL (y:=λ _=>bR T) (g jw) λ l j D ej=>o_ aL (rE (fK (fG (l (g (V qk)))) (au ej) (aq _))) λ qZ dr=>bo (λ s=>⟨j _,dr s⟩) (qZ D) (aK (kr (qZ (l (V qY)))) (bE (qZ ej) (tU W G (qP U) (qZ D) (qZ (l am)) (dh aL (qZ (l (O qY))) λ m gv gm hg=>a3 gv gm (vX (V hg) (fK (fG (O hg)) (au (m (qZ ej))) (aq _))))))))
    (λ g _ hz=>d_ g hz λ l j D jx=>by
     have p:=C l (λ s=>(j s).2) D
     exact vX (a6 (au jx) (mT U (l qS) (o (λ _=>by omega) (jQ U D)) (O p))) (a3 _ (a8 D) (vX (rI (λ s=>(j s).2) D (l E)) (a3 _ (O p) (vX (kt jx) (tV W G (λ _=>by omega) (l qS) D (V p) (O p)))))))
   exact vX mf (jZ U (X:=ah {n // aH W.ca n}) (k:=2) (i:=1) (u:=λ s=>s.1.1+2) (j:=λ _=>3) (s:=λ s=>bC T W s.1) ab (d:=λ s=>vL T U (s.1.1+2) 1 0) (e:=λ s=>jd (jd Fin.elim0 (bR T)) (fg s.1.1)) qS (aS 3) (lL U (λ _=>bh ⟨rfl,a4 ⟨rfl,by omega⟩⟩) qS (aS 0))
    (λ r=>match r with
     |⟨0,_⟩=>up (by omega) (o (λ _=>by omega) (sD U))|⟨1,_⟩=>up (by omega) mf)
    (λ _ _ _ h=>dh aL h λ _ _ _ hp=>d_ aL (fG hp) λ _ j D ej=>K (λ _=>ay (L _) (c_ W _).symm) (bo (λ s=>⟨⟨(j s).1,G _⟩,(j s).2⟩) D (O (bM ej))))
    (λ g _ hz=>d_ aL (K (λ _=>ay (L _) (c_ W _)) hz) λ l b nb jx=>vX (a6 (au jx) (O (C (λ{P} x=>l (g x)) (λ s=>(b s).2) nb)))
     (a3 _ (a8 nb) (fK (bo (λ s=>⟨(b s).1.1,(b s).2⟩) nb (aq _)) (aq _) jx)))))
 have ac:fJ 4 (λ{T}(e:_->H T)=>v8 λ k=>vW (L k (e 1))
  (v8 λ a=>vW (L a (e 0)) (vW (lM (e 3) k a) (oI (e 0) (e 1) (e 2) k a)))):=by
  have ag:=n9 sH (m:=6) (λ i=>if i.1<3 then⟨i.1,by omega⟩else⟨i.1+1,by omega⟩) (λ⟨a,_⟩⟨b,_⟩ h=>by dsimp only at h;split_ifs at h<;>cases h<;>[rfl;omega;omega;exact Fin.ext (by omega)])
  simpa[jd,fL,fW]using bQ (1:Fin 4) (bQ 0 (bs (iI 3 4 5) ag))
 have F:N (λ _:aA=>T.e) (λ _=>L (vL T U 1 1 0) (vL T U 1 1 1)):=lL U (λ _=>bh ⟨rfl,a4 ⟨rfl,ck⟩⟩) (aS 1) (aS 0);have u1:=λ{z:aA->H T}(h:N (λ _:aA=>T.e) λ a=>L (z a) (vL T U 1 1 0))=>jc U (λ _=>bh ⟨rfl,a4 ⟨rfl,ck⟩⟩) (aS 1) (aS 0) h
 exact n8 U (jZ U (k:=3) ac (d:=λ _=>vL T U 1 1 0) (e:=λ _=>f3 (vL T U 1 1 0) (bR T) R) (aS 1) (aS 1) F
  (λ r=>match r with
   |⟨0,_⟩=>F|⟨1,_⟩=>u1 (o (λ _=>ck) (sD U))
   |⟨2,_⟩=>u1 (o (λ _=>ck) mR))
  (λ _ _ _ h=>dh aL h λ _ _ kw qk=>dh aL qk λ g _ am qY=>d_ aL (g kw) λ l k E ek=>bo k E (aK (kr (l (V qY))) (bE ek (tU W G (qP U) E (l am) (dh aL (l (O qY)) λ m gv gm hg=>a3 gv gm (vX (V hg) (fK (fG (O hg)) (au (m ek)) (aq _))))))))
  (λ _ _ hz=>d_ aL hz λ _ k E jx=>by
   have p:=v5 E (vZ (λ s=>bp ⟨k s,G _⟩) qn);have lu:∀x j:Nat,pi W (x+2) 1 j 1 1 0:=λ _ _=>a4 ⟨by omega,a4 (bh rfl)⟩;have mf:=jc U (λ s=>lu (k s) 2) (bB (· + 2) f E) (aS 2) (V p);have mo:=jc U (λ s=>lu (k s) 4) (bB (· + 2) f E) (aS 4) (O p)
   exact vX (a6 (au jx) (mT U (aS 1) (o (λ _=>ck) (jQ U E)) mo)) (a3 _ (a8 E) (a3 _ mo (vX (kt jx) (tV W G (λ _=>ck) (aS 1) E mf mo))))))
lemma mV{p:vS}(h:vT p):vT p.neg:=.imp h .bot
lemma qF{p q:vS}(l:vT p)(h:vT q):vT (p.iff q):=.and (.imp l h) (.imp h l)
lemma lO{X:zb}{Y:X->T.c}{e:X->Nat->H T}{p:vS}(x b:Nat)(h:b≠x){d:X->H T}(D:∀ a,e a b=d a)(u:X->H T)(o:N Y λ a=>L (u a) (d a))(l:N Y λ a=>an (S (e a) x (u a)) p):N Y (λ a=>an (e a) (bEx x b p)):=K (λ a=>((aX h).trans (by rw[D a])).symm) (a3 u o l)
lemma rH{X:zb}{Y C:X->T.c}{e:X->Nat->H T}{x b:Nat}{p:vS}(h:b≠x)(l:N Y λ a=>an (e a) (bEx x b p))(o:N (λ q:Σ _,H T=>vW (Y q.1) (vW (L q.2 (e q.1 b)) (an (S (e q.1) x q.2) p))) λ q=>C q.1):N Y C:=wb (K (λ _=>aX h) l) o
def qV(s a:Nat):vS:=(mem a s).and (bAll (max s a+1) s (.eq (max s a+1) a))
def qW(s a b:Nat):vS :=
 let z:=max (max s a) b+1
 (mem a s).and ((mem b s).and (bAll z s ((be z a).or (.eq z b))))
def qi(p a b:Nat):vS :=
 let u:=max (max p a) b+1
 (bAll u p ((qV u a).or (qW u a b))).and ((bEx u p (qV u a)).and (bEx (u+1) p (qW (u+1) a b)))
def jT(f a b:Nat):vS:=let p:=max (max f a) b+1;bEx p f (qi p a b)
lemma uD{X:zb}{Y:X->T.c}{e:X->Nat->H T}(p a b:Nat):N Y (λ i=>eA T (an (e i) (qi p a b)) (aC (e i p) (a_ (e i a) (e i b)))):=by
 have E:∀{β:zb}{Δ:β->T.c}{f:β->Nat->H T}(s x:Nat),N Δ (λ i=>eA T (an (f i) (qV s x)) (aC (f i s) (eJ (f i x)))):=λ s x=>lq aL (λ _ h=>mN aL (λ m _ z=>eE (K (λ _=>by dsimp[an,S];rw[if_pos rfl,if_neg (by omega)]) (gJ (K (λ _=>aM (by omega)) (O (m h))) z))) (λ m _ z=>a6 (au (fS z)) (V (m h)))) (λ _ h=>vX (aQ (au h) (eE (aq _))) (K (λ _=>(aM (by omega)).symm) (gH aL _ λ m _ z=>K (λ _=>by dsimp[an,S];rw[if_pos rfl,if_neg (by omega)]) (fS (aQ (m h) z)))));have up:∀{β:zb}{Δ:β->T.c}{f:β->Nat->H T}(s x y:Nat),N Δ (λ i=>eA T (an (f i) (qW s x y)) (aC (f i s) (hH (f i x) (f i y)))):=λ s x y=>lq aL (λ _ h=>mN aL (λ m _ z=>jb aL (gJ (K (λ _=>aM (by omega)) (O (O (m h)))) z) (λ _ l=>di (K (λ _=>by dsimp[an,S];rw[if_pos rfl,if_neg (by omega)]) l)) (λ _ r=>cy (K (λ _=>by dsimp[an,S];rw[if_pos rfl,if_neg (by omega)]) r))) (λ m _ z=>jb aL (fj z) (λ n l=>a6 (au l) (V (n (m h)))) (λ n r=>a6 (au r) (V (O (n (m h))))))) (λ _ h=>vX (aQ (au h) (di (aq _))) (vX (aQ (au h) (cy (aq _))) (K (λ _=>(aM (by omega)).symm) (gH aL _ λ m _ z=>K (λ _=>by dsimp[an,S];rw[if_pos rfl,if_neg (by omega),if_neg (by omega)]) (fj (aQ (m h) z))))));let u:=max (max p a) b+1;have D:∀(f:Nat->H T)(v:Nat)(x:H T),S f v x v=x:=λ _ _ _=>f0 rfl;have o:∀(f:Nat->H T){v w:Nat}(x:H T),v≠w->S f v x w=f w:=λ _{_ _} _ h=>fM h.symm;exact lq aL (λ _ h=>dh aL (K (λ _=>aX (x:=u) (b:=p) (by omega)) (V (O h))) λ J _ jx qY=>dh aL (K (λ _=>aX (x:=u+1) (b:=p) (by omega)) (J (O (O h)))) λ G _ qS qZ=>mN aL (λ m _ z=>jb aL (gJ (K (λ _=>aM (x:=u) (b:=p) (by omega)) (V (m (G (J h))))) z) (λ _ l=>di (K (λ _=>by dsimp only[Function.comp_apply,id_eq];rw[D,o _ _ (by omega)]) (v6 (V (E u a)) l))) (λ _ r=>cy (K (λ _=>by dsimp only[Function.comp_apply,id_eq];rw[D,o _ _ (by omega),o _ _ (by omega)]) (v6 (V (up u a b)) r)))) (λ m _ z=>jb aL (fj z) (λ n l=>a6 (aK (K (λ _=>by dsimp only[Function.comp_apply,id_eq];rw[D,o _ _ (by omega)]) (v6 (V (E u a)) (n (m (G qY))))) (au l)) (n (m (G jx)))) (λ n r=>a6 (aK (K (λ _=>by dsimp only[Function.comp_apply,id_eq];rw[D,o _ _ (by omega),o _ _ (by omega)]) (v6 (V (up (u+1) a b)) (n (m qZ)))) (au r)) (n (m qS))))) (λ _ h=>vX (K (λ _=>(aM (x:=u) (b:=p) (by omega)).symm) (gH aL _ λ m _ z=>jb m (fj (aQ (m h) z)) (λ _ l=>fi (v6 (O (E u a)) (K (λ _=>by dsimp only[Function.comp_apply,id_eq];rw[D,o _ _ (by omega)]) l))) (λ _ r=>eI (v6 (O (up u a b)) (K (λ _=>by dsimp only[Function.comp_apply,id_eq];rw[D,o _ _ (by omega),o _ _ (by omega)]) r))))) (vX (lO u p (by omega) (λ _=>rfl) _ (aQ (au h) (di (aq _))) (v6 (O (E u a)) (K (λ _=>by rw[D,o _ _ (by omega)]) (aq _)))) (lO (u+1) p (by omega) (λ _=>rfl) _ (aQ (au h) (cy (aq _))) (v6 (O (up (u+1) a b)) (K (λ _=>by rw[D,o _ _ (by omega),o _ _ (by omega)]) (aq _))))))
lemma vP{X:zb}{Y:X->T.c}{e:X->Nat->H T}(f a b:Nat):N Y (λ i=>eA T (an (e i) (jT f a b)) (L (a_ (e i a) (e i b)) (e i f))):=
 let p:=max (max f a) b+1
 lq aL (λ _ h=>dh aL (K (λ _=>aX (by omega)) h) λ _ _ pf kp=>
  a6 (K (λ _=>by dsimp only[S];rw[if_pos rfl,if_neg (by omega),if_neg (by omega)]) (v6 (V (uD p a b)) kp)) pf)
  (λ _ h=>lO p f (by omega) (λ _=>rfl) _ h (v6 (O (uD p a b))
   (K (λ _=>by dsimp only[S];rw[if_pos rfl,if_neg (by omega),if_neg (by omega)]) (aq _))))
lemma oa(p:vS):p.univClose.maxVar=p.maxVar:=by
 suffices ∀l:vR Nat,(∀v∈l,v<=p.maxVar)->(l.foldr all p).maxVar=p.maxVar from
  this _ λ _ h=>gX (List.mem_range.mp h)
 intro l;induction l with
 |nil=>exact λ _=>rfl
 |cons x l ih=>intro h;simp only[List.foldr,maxVar,ih λ v o=>h v (b9 _ o)];exact Nat.max_eq_right (h x cu)
lemma ob(p:vS):p.univClose.IsSentence:=λ v D=>by
 have o:∀l:vR Nat,(l.foldr all p).HasFree v->v∉l/\p.HasFree v:=λ l=>by
  induction l with
  |nil=>exact λ h=>⟨List.not_mem_nil,h⟩
  |cons _ l ih=>exact λ⟨h1,h2⟩=>⟨λ m=>(List.mem_cons.mp m).elim h1 (ih h2).1,(ih h2).2⟩
 exact(o _ D).1 (List.mem_range.mpr (bI (bz (o _ D).2)))
end s7
def dI(e a b c:Nat):vS :=
 let p:=max (max e a) (max b c)+1
 bEx p e (bEx (p+1) p (bEx (p+2) (p+1) (aZ (qi (p+2) b c) (qi p a (p+2)))))
def tj(u f:Nat)(q:vS):vS :=
 let p:=max (max u f) q.maxVar+1
 bEx p f (bEx (p+1) p (bEx u (p+1) q))
def jg(u f:Nat)(q:vS):vS :=
 let p:=max (max u f) q.maxVar+1
 bAll p f (bAll (p+1) p (bAll u (p+1) q))
def cH:vS:=bF (aZ (bAll 5 2 (bF (mem 5 1) (neg (mem 5 1)))) (bAll 5 2 (iff (mem 5 1) (neg (bEx 6 2 (dI 4 0 5 6)))))) (aZ (bAll 5 2 (tj 7 1 (jT 1 5 7))) (aZ (bAll 5 2 (jg 7 1 (jg 8 1 (imp (aZ (jT 1 5 7) (jT 1 5 8)) (be 7 8))))) (bAll 5 2 (jg 7 1 (imp (jT 1 5 7) (bAll 6 2 (imp (dI 3 0 6 5) (jg 8 1 (imp (jT 1 6 8) (mem 8 7))))))))))
lemma lU:vT cH:=by
 have J:∀ s a,vT (qV s a):=λ _ _=>dw (dD _ _) (cY (by omega) (IsSigma0.eq _ _));have E:∀ s a b,vT (qW s a b):=λ _ _ _=>dw (dD _ _) (dw (dD _ _) (cY (by omega) (IsSigma0.or (IsSigma0.eq _ _) (IsSigma0.eq _ _))));have D:∀ p a b,vT (qi p a b):=λ _ _ _=>dw (cY (by omega) (IsSigma0.or (J _ _) (E _ _ _))) (dw (dg (by omega) (J _ _)) (dg (by omega) (E _ _ _)));have l:∀ f a b,vT (jT f a b):=λ _ _ _=>dg (by omega) (D _ _ _);have G:∀ e a b c,vT (dI e a b c):=λ _ _ _ _=>dg (by omega) (dg (by omega) (dg (by omega) (dw (D _ _ _) (D _ _ _))));have jx:∀ u f q,vT q->vT (tj u f q):=λ _ _ _ h=>dg (by omega) (dg (by omega) (dg (by omega) h));have o:∀ u f q,vT q->vT (jg u f q):=λ _ _ _ h=>cY (by omega) (cY (by omega) (cY (by omega) h));exact IsSigma0.or (dw (cY (by omega) (IsSigma0.or (dD _ _) (mV (dD _ _)))) (cY (by omega) (qF (dD _ _) (mV (dg (by omega) (G _ _ _ _)))))) (dw (cY (by omega) (jx _ _ _ (l _ _ _))) (dw (cY (by omega) (o _ _ _ (o _ _ _ (IsSigma0.imp (dw (l _ _ _) (l _ _ _)) (IsSigma0.eq _ _))))) (cY (by omega) (o _ _ _ (IsSigma0.imp (l _ _ _) (cY (by omega) (IsSigma0.imp (G _ _ _ _) (o _ _ _ (IsSigma0.imp (l _ _ _) (dD _ _))))))))))
lemma z5:4<cH.maxVar:=cT (by omega) (b6 (b6 (cz 5 _) (cz _ _)) (cz _ _))
def lz:vS:=axCol 0 1 cH
lemma oJ:lz∈IKP:=a4 (a4 (a4 (a4 (a4 (a4 (a4 ⟨0,1,cH,by omega,lU,rfl⟩))))))
def uE(T:TV):H T:=H.mk {q:Nat×Nat×Nat // 1∈(ap q.1).eval (Nat.pair q.2.1 q.2.2)} (λ q=>vW (vY q.1.1) (vW (vY q.1.2.1) (vY q.1.2.2))) λ q=>eV (ai T q.1.1) (ai T q.1.2.1) (ai T q.1.2.2)
def tX(T:TV):H T:=H.mk {q:Nat×Nat×Nat // f8 q.1 q.2.1 q.2.2=true} (λ q=>vW (vY q.1.1) (vW (vY q.1.2.1) (vY q.1.2.2))) λ q=>eV (ai T q.1.1) (ai T q.1.2.1) (ai T q.1.2.2)
def qG(T:TV)(n:Nat):H T:=H.mk {j:Nat // j∉fI n} (λ j=>vY j.1) λ j=>ai T j.1
def uZ(T:TV)(W:cn)(h:∀ k,aH W.ca k):H T:=H.mk Nat vY λ k=>a_ (ai T k) (bC T W ⟨k,h k⟩)
def bH(T:TV)(x y:H T):Nat->H T:=S (S (S (S (S (λ _=>ci T) 2 (bR T)) 3 (uE T)) 4 (tX T)) 0 x) 1 y
abbrev oc:=@uD
abbrev iJ:=@vP
lemma tY{T:TV}{X:zb}{Y:X->T.c}{e:X->Nat->H T}(h a b c:Nat):N Y (λ i=>eA T (an (e i) (dI h a b c)) (L (eV (e i a) (e i b) (e i c)) (e i h))):=by
 let p:=max (max h a) (max b c)+1;have _:p=max (max h a) (max b c)+1:=rfl;have _:h<p/\a<p/\b<p/\c<p:=⟨by omega,by omega,by omega,by omega⟩;refine cZ ?_ ?_
 ·refine rH (by omega) wm (rH (by omega) (O wm)
   (rH (by omega) (O wm) (aD λ D=>?_)))
  let R0:=Σ _:(Σ _:(Σ _:X,H T),H T),H T;let l:R0->Nat->H T:=λ r=>S (S (S (e r.1.1.1) p r.1.1.2) (p+1) r.1.2) (p+2) r.2
  have G:N _ (λ r:R0=>aC r.2 (a_ (e r.1.1.1 b) (e r.1.1.1 c))):=K (λ r:R0=>by dsimp only[l];simp(discharger:=omega)only[hJ,gK]) (v6 (V (oc (e:=l) (p+2) b c)) (V (O (O D))));have E:N _ (λ r:R0=>aC r.1.1.2 (a_ (e r.1.1.1 a) r.2)):=K (λ r:R0=>by dsimp only[l];simp(discharger:=omega)only[hJ,gK]) (v6 (V (oc (e:=l) p a (p+2))) (O (O (O D))));exact a6 (aK E (bE (aq _) G)) (V (O (V (V D))))
 ·let o:X->Nat->H T:=λ i=>S (S (S (e i) p (eV (e i a) (e i b) (e i c))) (p+1) (hH (e i a) (a_ (e i b) (e i c)))) (p+2) (a_ (e i b) (e i c))
  exact lO (x:=p) (b:=h) (by omega) (λ _=>rfl) (λ i=>eV (e i a) (e i b) (e i c)) wm (lO (x:=p+1) (b:=p) (by omega) (λ _=>f0 rfl) (λ i=>hH (e i a) (a_ (e i b) (e i c))) (cy (aq _)) (lO (x:=p+2) (b:=p+1) (by omega) (λ _=>f0 rfl) (λ i=>a_ (e i b) (e i c)) (cy (aq _)) (vX (v6 (O (oc (e:=o) (p+2) b c)) (K (λ i=>by dsimp only[o];simp(discharger:=omega)only[hJ,gK]) (aq λ i=>a_ (e i b) (e i c)))) (v6 (O (oc (e:=o) p a (p+2))) (K (λ i=>by dsimp only[o,eV];simp(discharger:=omega)only[hJ,gK]) (aq λ i=>eV (e i a) (e i b) (e i c)))))))
def t7(a b:Nat):vU:=(a+1-b)== 0
lemma od:Primrec₂ t7:=(Primrec.beq.comp (nat_sub.comp (succ.comp fst) snd) (cS 0)).to₂
lemma kO{a b:Nat}:t7 a b=true↔a<b:=by simp only[t7,beq_iff_eq,Nat.sub_eq_zero_iff_le];omega
noncomputable def sI(W:cn):Ordinal.{0}:=⨆ a:{n // aH W.ca n},gA (fU ⟨W,a⟩)
lemma eL{T:TV}{p:T.g}{x y:H T}(h:T.d p (L x y)):cQ T p x<cQ T p y:=by
 cases y with|mk Iy my fy=>
 rcases(wc p _).mp h with⟨⟨j⟩,l⟩;rw[T.w]at l;rw[l7 p l.2];exact cT (iV _) (le_ciSup (f:=λ s:{j:Iy // T.d p (my j)}=>gA (cQ T p (fy s.1))) (@Ordinal.bddAbove_of_small _ (small_range _)) ⟨j,l.1⟩)
lemma fd{T:TV}{p:T.g}{x:H T}{o:Ordinal.{0}}(h:∀s:{i:vI x // T.d p (vM x i)},cQ T p (vF x s.1)<o):cQ T p x<=o:=by
 cases x with|mk I m f=>
 rcases zq {i:I // T.d p (m i)}with _|_
 ·simp[cQ]
 ·exact ciSup_le λ s=>rP (h s)
lemma uF{T:TV}(p:T.g)(k:Nat)(hk:k<13)(x y:H T){o:Ordinal.{0}}(qY:cQ T p x<=o)(qn:cQ T p y<=o):cQ T p (bO k x y)<=o+5:=by
 have jx:∀{z u:H T},cQ T p u<=o->T.d p (L z u)->cQ T p z<o:=λ f hm=>cT (eL hm) f;have sg:∀{u:H T}{q:Ordinal.{0}},cQ T p u<q->cQ T p (eJ u)<=q:=λ h=>fd λ _=>h
 have up:∀{u v:H T}{q:Ordinal.{0}},cQ T p u<q->cQ T p v<q->cQ T p (hH u v)<=q:=λ J qS=>
  fd λ s=>by cases s.1 with|inl _=>exact J|inr _=>exact qS
 have U:∀{u v:H T}{q:Ordinal.{0}},cQ T p u<q->cQ T p v<q->cQ T p (a_ u v)<=q+1:=λ{_ _ q} J qS=>up (aR (sg J) (iV q)) (aR (up J qS) (iV q));have D:∀{a:Ordinal.{0}}(m n:Nat),m<n->a+(m:Ordinal.{0})<a+(n:Ordinal.{0}):=λ{_ _ _} h=>add_lt_add_right (Nat.cast_lt.mpr h) _;have G:o<o+5:=by simpa only[zF,add_zero,zD]using D (a:=o) 0 5 (by omega)
 have l:∀(u:H T)(i:vI u),T.d p (vM u i)->T.d p (L (vF u i) u):=
  λ u i hm=>by cases u;exact(wc p _).mpr ⟨bp i,wq ⟨hm,cJ p _⟩⟩
 have E:∀{u v:H T},T.d p (L (a_ u v) x)->cQ T p u<o/\cQ T p v<o :=
  λ{u v} hm=>by have J:=jx qY hm;have c:∀w:H T,N (λ _:aA=>T.e) (λ _=>aC w w):=λ _=>aq _;have qS:cQ T p (hH u v)<cQ T p (a_ u v):=eL (v_ (cy (x:=λ _=>eJ u) (c _)) aJ p (T.o p));exact⟨eG (eL (v_ (di (y:=λ _=>v) (c _)) aJ p (T.o p))) (eG qS J),eG (eL (v_ (cy (x:=λ _=>u) (c _)) aJ p (T.o p))) (eG qS J)⟩
 have a1:k=0\/k=1\/k=2\/k=3\/k=4\/k=5\/k=6\/k=7 \/
  k=8\/k=9\/k=10\/k=11\/k=12:=by omega
 rcases a1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact up (aR qY G) (aR qn G)
 ·exact b6 (fd λ s=>jx qY (l x s.1 (wp s.2).1)) (lV G)
 ·exact b6 (fd λ s=>by
   have h:=wp s.2
   exact eG (eL (l _ s.1.2 h.2)) (jx qY (l x s.1.1 h.1))) (lV G)
 ·exact b6 (fd λ s=>jx qY (l x s.1 (wp s.2).1)) (lV G)
 ·exact fd λ s=>by
   have h:=wp s.2;exact aR (U (jx qY (l x s.1.1 h.1)) (jx qn (l y s.1.2 h.2))) (by simpa only[zE,zD]using D (a:=o) 1 5 (by omega))
 ·exact b6 (fd λ s=>jx qY (l x s.1 (wp s.2).1)) (lV G)
 ·exact fd λ s=>aR (fd λ t=>by
   have J:=wp t.2;have qS:=wp J.1
   exact(E (v_ (a6 (Y:=λ _:aA=>vW (aC (vF x t.1.1) (a_ (vF y s.1) (vF (kT (vF x t.1.1)) t.1.2))) (L (vF x t.1.1) x)) (V wo) (O wo)) aJ p (wq ⟨J.2,l x t.1.1 qS.1⟩))).2) G
 ·exact b6 (fd λ s=>by
   rcases(wc p _).mp (wp s.2).2 with⟨_,hv⟩;exact(E hv).1) (lV G)
 ·exact b6 (fd λ s=>by
   rcases(wc p _).mp (wp s.2).2 with⟨_,f⟩;exact(E f).2) (lV G)
 ·exact fd λ s=>by
   have b:=wp (wp s.2).1;have J:=wp b.2;rcases(wc p _).mp (wp b.1).2 with⟨_,qZ⟩;rcases(wc p _).mp (wp J.1).2 with⟨_,qk⟩;have j:=jx qn (l y s.1.2.2 J.2);have a0:=aR (U (E qk).2 j) (by simpa only[zE,zD]using D (a:=o) 1 2 (by omega));exact aR (U (eG (E qZ).1 (by simpa only[zF,add_zero,zD]using D (a:=o) 0 2 (by omega))) a0) (by rw[add_assoc];exact add_lt_add_right (by have:=Nat.cast_lt (α:=Ordinal.{0}).mpr (show(2:Nat)+1<5 by omega);rwa[Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]at this) o)
 ·exact fd λ s=>by
   have b:=wp (wp s.2).1;have J:=wp b.2;rcases(wc p _).mp (wp b.1).2 with⟨_,qZ⟩;rcases(wc p _).mp (wp J.2).2 with⟨_,qk⟩;have j:=jx qn (l y s.1.2.1 J.1);have a2:=aR (U j (E qk).2) (by simpa only[zE,zD]using D (a:=o) 1 2 (by omega));exact aR (U (eG (E qZ).1 (by simpa only[zF,add_zero,zD]using D (a:=o) 0 2 (by omega))) a2) (by rw[add_assoc];exact add_lt_add_right (by have:=Nat.cast_lt (α:=Ordinal.{0}).mpr (show(2:Nat)+1<5 by omega);rwa[Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]at this) o)
 ·exact fd λ s=>by
   have h:=wp (wp s.2).1;exact aR (U (jx qn (l y s.1.1 h.1)) (jx qY (l x s.1.2 h.2))) (by simpa only[zE,zD]using D (a:=o) 1 5 (by omega))
 ·exact fd λ s=>by
   have h:=wp (wp s.2).1;exact aR (U (jx qn (l y s.1.1 h.1)) (jx qY (l x s.1.2 h.2))) (by simpa only[zE,zD]using D (a:=o) 1 5 (by omega))
lemma sJ{T:TV}(p:T.g)(x:H T):cQ T p (bb x)<=cQ T p x+eM:=by
 have l:∀(u:H T)(i:vI u),T.d p (vM u i)->T.d p (L (vF u i) u):=
  λ u i jx=>by cases u;exact(wc p _).mpr ⟨bp i,wq ⟨jx,cJ p _⟩⟩
 have o:∀u:H T,cQ T p (ee u)<=cQ T p u+1:=λ u=>
  fd λ s=>by
   obtain⟨i|_,hs⟩:=s
   ·exact eG (eL (l u i (wp hs).2)) (iV _)
   ·exact iV _
 have J:∀u:H T,cQ T p (jA u)<=cQ T p u+7:=λ u=>
  fd λ s=>by
   obtain⟨i|t,hs⟩:=s
   ·have h:=wp hs;exact cT (eL (l _ i h.2)) (b6 (o u) (by simpa only[zE,zD]using add_le_add_right (Nat.cast_le.mpr (show(1:Nat)<=7 by omega)) (cQ T p u)))
   ·have h:=wp hs
    have E:=wp (wp h.2).2;have G:=lV (cT (eL (l _ t.2.1 E.1)) (o u));have qY:=lV (cT (eL (l _ t.2.2 E.2)) (o u))
    exact aR (uF p t.1.1 t.1.2 _ _ G qY) (by
     have D:(1:Ordinal.{0})+5<(7:Nat):=by
      have:=Nat.cast_lt (α:=Ordinal.{0}).mpr (show(1:Nat)+5<7 by omega)
      rwa[Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]at this
     rw[add_assoc];exact add_lt_add_right D _)
 have qS:∀n:Nat,cQ T p (ch x n)<=cQ T p x+(7*n:Nat):=λ n=>by
  induction n with
  |zero=>simp[ch]
  |succ n ih=>
   exact b6 (J _) (b6 (add_le_add_left ih (7:Nat)) (by rw[add_assoc,←Nat.cast_add,Nat.mul_succ]))
 exact fd λ s=>by have h:=wp s.2;exact cT (eL (l _ s.1.2 h.2)) (b6 (qS s.1.1) (add_le_add_right (lV (Ordinal.natCast_lt_omega0 _)) _))
lemma uG{T:TV}(p:T.g)(W:cn)(a:{n // aH W.ca n}):cQ T p (bb (fZ W a))<=eM*sI W:=by
 have o:gA (fU ⟨W,a⟩)<=sI W:=le_ciSup (f:=λ b:{n // aH W.ca n}=>gA (fU ⟨W,b⟩)) (@Ordinal.bddAbove_of_small _ (small_range _)) a
 have l:∀(u:H T)(i:vI u),T.d p (vM u i)->T.d p (L (vF u i) u):=
  λ u i E=>by cases u;exact(wc p _).mpr ⟨bp i,wq ⟨E,cJ p _⟩⟩
 have G:∀b:{n // aH W.ca n},cQ T p (fZ (T:=T) W b)<=eM*fU ⟨W,b⟩:=
  λ b=>W.wf.induction (C:=λ b=>cQ T p (fZ (T:=T) W b)<=eM*fU ⟨W,b⟩) b λ b D=>by
   rw[fZ,dZ];exact fd λ s=>by
    have h:=wp s.2;exact cT (eL (l _ s.1.2 h.2)) (b6 (sJ p _) (b6 (add_le_add_left (D s.1.1.1 s.1.1.2) _) (by rw[←Ordinal.mul_succ];exact mul_le_mul_right (rP (jK W s.1.1.2)) _)))
 exact b6 (sJ p _) (b6 (add_le_add_left (G a) _) (by rw[←Ordinal.mul_succ];exact mul_le_mul_right o _))
lemma tk{T:TV}(W:cn)(o:∀ k,aH W.ca k)(l:Nat)(a1:∀ j k,1∈(ap l).eval (Nat.pair j k)↔aP W.cr j k):N (λ _:aA=>T.e) (λ _=>an (bH T (ai T l) (uZ T W o)) cH):=by
 let qn:=uZ T W o
 have E:∀{X:zb}{Y:X->T.c}{k:X->Nat}{u:X->H T},N Y (λ i=>L (a_ (ai T (k i)) (u i)) qn)-> N Y (λ i=>aC (u i) (bC T W ⟨k i,o _⟩)):=λ{_ _ k u} hm=>
  a9 (x:=λ i=>a_ (ai T (k i)) (u i)) (y:=λ _=>qn) hm (aD λ J=>by
   have ij:=bM (O (O J))
   exact fz (Q:=λ r=>r.2.1=k r.1) (λ r p hr=>(bL (v_ (V ij) r p hr)).symm) (K (λ q=>ay (λ m=>aC (u q.1.1) (bC T W ⟨m,o m⟩)) q.2) (vZ Subtype.val (O ij))))
 have h:∀{X:zb}{Y:X->T.c}{e:X->Nat->H T}(u f:Nat)(q:vS),f<u->N (λ s:X×H T=>Y s.1) (λ s=>an (S (e s.1) u s.2) q)->
  N Y (λ i=>an (e i) (jg u f q)):=λ{X _ _} u f q _ hq=>by
  let D:=max (max u f) q.maxVar+1
  have U:f≠D:=by dsimp only[D];omega
  have h2:D≠D+1:=by omega
  have h3:D+1≠u:=by dsimp only[D];omega
  have a0:∀(e0:Nat->H T)(a b c:H T),an (S (S (S e0 D a) (D+1) b) u c) q=an (S e0 u c) q :=
   λ e0 a b c=>bq λ v hv=>by
    have _:v<=q.maxVar:=bz hv;have qY:v≠D/\v≠D+1:=⟨by dsimp only[D];omega,by dsimp only[D];omega⟩;by_cases qS:v=u
    ·subst qS;simp only[hJ]
    ·simp only[gK _ _ qS,gK _ _ qY.2,gK _ _ qY.1]
  exact K (λ _=>(aM U).symm) (b7 (K (λ _=>(aM h2).symm) (b7 (K (λ _=>(aM h3).symm) (b7 (K (λ _=>(a0 _ _ _ _).symm) (v5 (V (V (V wo))) (vZ (λ s:((X×H T)×H T)×H T=>(s.1.1.1,s.2)) hq))))))))
 refine eI (vX ?_ (vX ?_ ?_))
 ·
  refine K (λ _=>(aM (by omega)).symm) (b7 (a9 (x:=zT) wm (aD λ J=>?_)));have nk:=V (O J);have G:=O (O J)
  exact K (λ _=>(aX (by omega)).symm) (a3 (λ r=>a_ (ai T r.2.1) (bC T W ⟨r.2.1,o _⟩)) (bo (y:=λ _=>qn) (·.2.1) nk (aq _)) (K (λ _=>(aX (by omega)).symm) (a3 (λ r=>hH (ai T r.2.1) (bC T W ⟨r.2.1,o _⟩)) (cy (aq _)) (K (λ _=>(aX (by omega)).symm) (a3 (λ r=>bC T W ⟨r.2.1,o _⟩) (cy (aq _))
       (by
        let R0:=Σ _:aA×H T,ah Nat;let qZ:=max (max 7 1) (jT 1 5 7).maxVar+1
        have _:8<qZ:=by dsimp only[qZ,jT,qi,qV,qW,bEx,bAll,Formula.and,Formula.or,imp,maxVar];omega
        let er:R0->Nat->H T:=λ r=>S (S (S (S (bH T (ai T l) qn) 5 r.1.2) qZ (a_ (ai T r.2.1) (bC T W ⟨r.2.1,o _⟩))) (qZ+1) (hH (ai T r.2.1) (bC T W ⟨r.2.1,o _⟩))) 7 (bC T W ⟨r.2.1,o _⟩)
        exact v6 (O (iJ (e:=er) 1 5 7)) (K (λ r:R0=>by dsimp only[er,bH];simp(discharger:=omega)only[hJ,gK]) (bo (y:=λ _=>qn) (λ r:R0=>r.2.1) nk (bE G (aq _))))))))))
 ·refine K (λ _=>(aM (by omega)).symm)
   (b7 (a9 (x:=zT) wm (aD λ J=>?_)))
  refine h 7 1 _ (by omega) (h 8 1 _ (by omega) (wi (aD λ qk=>?_)));have G:=v5 (V qk) (vZ (λ q:((Σ _:aA×H T,ah Nat)×H T)×H T=>q.1.1) (O (O J)))
  have p1:=a6 (bE G (aq _)) (K (λ _=>by dsimp only[bH];simp(discharger:=omega)only[hJ,gK];rfl) (v6 (V (iJ 1 5 7)) (V (O qk))));have p2:=a6 (bE G (aq _)) (K (λ _=>by dsimp only[bH];simp(discharger:=omega)only[hJ,gK];rfl) (v6 (V (iJ 1 5 8)) (O (O qk))));exact K (λ _=>by dsimp only[an];simp(discharger:=omega)only[hJ,gK]) (aK (E p1) (au (E p2)))
 ·refine K (λ _=>(aM (by omega)).symm) (b7 (h 7 1 _ (by omega) (wi (K (λ _=>(aM (by omega)).symm) (b7 (wi
     (h 8 1 _ (by omega) (wi (aD λ z0=>?_)))))))))
  let Z0:=(((aA×H T)×H T)×H T)×H T;have d:=V z0;have g2:=V (V d);refine a9 (x:=λ z:Z0=>z.1.1.1.2) (y:=λ _=>bR T) (O (V g2)) (aD λ z1=>a9 (x:=λ z:Σ _:Z0,ah Nat=>z.1.1.2) (y:=λ _=>bR T) (tL (O (V d))) (aD λ jx=>?_));have G:=O (O (V jx));have nj:=V (O jx);have ej:=O (O jx)
  have e7:=E (a6 (bE G (aq _)) (K (λ _=>by dsimp only[bH];simp(discharger:=omega)only[hJ,gK];rfl) (v6 (V (iJ 1 5 7)) (O (V (V (V (V (V jx)))))))));have e8:=E (a6 (bE ej (aq _)) (K (λ _=>by dsimp only[bH];simp(discharger:=omega)only[hJ,gK];rfl) (v6 (V (iJ 1 6 8)) (O (V (V jx))))));have tr:=a6 (bE (aq _) (bE ej G)) (K (λ _=>by dsimp only[bH];simp(discharger:=omega)only[hJ,gK];rfl) (v6 (V (tY 3 0 6 5)) (O (V (V (V jx))))))
  exact fz (Q:=λ r=>aP W.cr r.2.1 r.1.2.1)
   (λ r p hr=>by
    rcases(wc p _).mp (v_ tr r p hr)with⟨⟨⟨_,U⟩⟩,ha⟩;rw[T.w]at ha;have⟨c1,c2⟩:=i7 ha.2;have⟨c3,c4⟩:=i7 c2
    rw[←bL c1,←bL c3,←bL c4]at U;exact(a1 _ _).mp U)
   (let R1:={s:Σ _:(Σ _:Z0,ah Nat),ah Nat // aP W.cr s.2.1 s.1.2.1}
   K (λ _:R1=>by dsimp only[an];simp(discharger:=omega)only[hJ,gK])
    (a6 (au (vZ Subtype.val e8)) (aQ (aK (au (K (λ r:R1=>ay (aC (bC T W ⟨r.1.1.2.1,o _⟩)) (c_ (T:=T) W ⟨r.1.1.2.1,o _⟩)) (aq λ r:R1=>bC T W ⟨r.1.1.2.1,o _⟩))) (au (vZ Subtype.val e7))) (bo (y:=λ r:R1=>H.mk {b:{n // aH W.ca n} // aP W.cr b.1 r.1.1.2.1} (λ b=>vY b.1.1) λ b=>bC T W b.1) (λ r:R1=>⟨⟨r.1.2.1,o _⟩,r.2⟩) (vZ Subtype.val nj)
     (aq λ r:R1=>bC T W ⟨r.1.2.1,o _⟩)))))
lemma qH(W0:cn)(qS:Nat):∃(W:cn) (hW:∀ k,aH W.ca k) (G k0:Nat),qS<=G/\(∀ j k,1∈(ap G).eval (Nat.pair j k)↔aP W.cr j k)/\eM*sI W0<fU ⟨W,⟨k0,hW k0⟩⟩:=by
 let U:=uV W0;have jx:∀ n,aH U.ca n↔n=0\/aH W0.ca (n-1):=(ko W0).choose_spec.1;have M:∀ m n,aP U.cr m n↔(m>0/\n=0/\aH W0.ca (m-1))\/(m>0/\n>0/\aP W0.cr (m-1) (n-1)):=(ko W0).choose_spec.2
 have dC:∀{c},j5 c->∃d:Nat->vU,ad d/\∀ n,aH c n↔d n=true:=λ{c} hc=>by
  have F:Partrec λ n:Nat=>((ap c).eval n).map (· == 1):=Partrec.map (Code.eval_part.comp (aU _) oi) (Primrec.beq.comp snd (cS 1)).to_comp.to₂;have A:∀{n v},v∈(ap c).eval n->(v == 1)∈((ap c).eval n).map (· == 1):=λ h=>(gz _).mpr ⟨_,h,rfl⟩;refine⟨λ n=>(((ap c).eval n).map (· == 1)).get (Part.dom_iff_mem.mpr ((hc n).elim (λ h=>⟨_,A h⟩) λ h=>⟨_,A h⟩)),Partrec.of_eq F λ _=>Part.eq_some_iff.mpr (Part.get_mem _),λ n=>?_⟩
  rcases hc n with hv|hv<;>dsimp only<;>rw[Part.get_eq_of_mem (A hv)]
  ·exact⟨λ _=>rfl,λ _=>hv⟩
  ·exact⟨λ h=>fH (zH h hv) (by omega),Bool.noConfusion⟩
 have⟨dA,cA,hA⟩:=dC U.da;have⟨dR,cR,hR⟩:=dC (c:=U.cr) λ n=>by simpa only[aH,aP,zu]using U.dr n.unpair.1 n.unpair.2
 let l:Nat->Nat->vU:=λ a b=>if dA a then !dA b||dR (Nat.pair a b)else !dA b&&t7 a b
 have ab:ad λ q:Nat=>cond (l q.unpair.1 q.unpair.2) (1:Nat) 0:=dN (Computable.of_eq (dN (cA.comp (fst.comp zU).to_comp) (dN (cA.comp (snd.comp zU).to_comp) (cR.comp oi) (aU true)) (dN (cA.comp (snd.comp zU).to_comp) (aU false) (od.to_comp.comp (fst.comp zU).to_comp (snd.comp zU).to_comp)))
  λ q=>by dsimp only[l,id];rw[zu];cases dA q.unpair.1<;>cases dA q.unpair.2<;>rfl)
  (aU 1) (aU 0)
 have⟨c1',hc1'⟩:=gh (Partrec.nat_iff.mp ab.partrec);let J:=a7 c1'
 have P:∀ q,(ap J).eval q=de (cond (l q.unpair.1 q.unpair.2) 1 0):=λ q=>by rw[bV,hc1'];rfl
 have⟨cA1',hcA1'⟩:=gh (Partrec.nat_iff.mp (aU (1:Nat)).partrec);let E:=a7 cA1'
 have ag:∀ q,(ap E).eval q=de 1:=λ q=>by rw[bV,hcA1'];rfl
 have D:∀ n,aH E n:=λ n=>by simpa only[aH,ag]using ge 1
 have o:∀ a b,aP J a b↔l a b=true:=λ a b=>by simp only[aP,P,zn,Part.mem_some_iff];cases l a b<;>simp
 have aj:aY (λ a b:{n // aH E n}=>aP J a.1 b.1):=by
  have I:∀x:{n // aH U.ca n},Acc (λ a b:{n // aH E n}=>aP J a.1 b.1) ⟨x.1,D _⟩:=λ x=>U.wf.induction (C:=λ y=>Acc (λ a b:{n // aH E n}=>aP J a.1 b.1) ⟨y.1,D _⟩) x λ y ih=>
    Acc.intro _ λ⟨b,_⟩ p=>by
     have r:=(o b y.1).mp p;dsimp only[l]at r;by_cases hb:dA b=true
     ·simp only[hb,(hA y.1).mp y.2,↓reduceIte,Bool.not_true,Bool.false_or]at r;exact ih ⟨b,(hA b).mpr hb⟩ ((hR _).mpr r)
     ·simp[Bool.eq_false_iff.mpr hb,(hA y.1).mp y.2]at r
  have ac:∀ a,Acc (λ x y:{n // aH E n}=>aP J x.1 y.1) ⟨a,D a⟩:=λ a=>Nat.strongRecOn a λ a ar=>if ha:dA a=true then I ⟨a,(hA a).mpr ha⟩else
    Acc.intro _ λ⟨b,_⟩ p=>by
     have r:=(o b a).mp p;dsimp only[l]at r;by_cases hb:dA b=true
     ·exact I ⟨b,(hA b).mpr hb⟩
     ·simp only[Bool.eq_false_iff.mpr hb,Bool.eq_false_iff.mpr ha,zG,↓reduceIte,Bool.not_false,Bool.true_and]at r;exact ar b (kO.mp r)
  exact⟨λ⟨a,_⟩=>ac a⟩
 have nr:∀ x,¬aP J x x:=λ x=>aj.induction (C:=λ z=>¬aP J z.1 z.1) ⟨x,D x⟩ λ z ih h=>ih z h h
 let W1:cn:=
  {ca:=E,cr:=J,da:=λ n=>bh (D n),
   dr:=λ a b=>by simp only[aP,P,zn,Part.mem_some_iff];cases l a b<;>simp,
   tr:=λ{a b c} _ _ _ r1 r2=>(o a c).mpr (by
    have w:=(o a b).mp r1;have s:=(o b c).mp r2;dsimp only[l]at w s ⊢
    cases ea:dA a<;>cases eb:dA b<;>cases ec:dA c <;>
     simp only[ea,eb,ec,Bool.not_true,Bool.not_false,zG,↓reduceIte,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or]at w s ⊢<;>try trivial
    ·exact kO.mpr (eG (kO.mp w) (kO.mp s))
    ·exact(hR _).mp (U.tr ((hA a).mpr ea) ((hA b).mpr eb) ((hA c).mpr ec) ((hR _).mpr w) ((hR _).mpr s))),
   ext:=λ{a b} _ _ he=>by
    by_cases qn:dA a=true<;>by_cases h2:dA b=true
    ·exact U.ext ((hA a).mpr qn) ((hA b).mpr h2) λ z hz=>by
      have:=he z (D z);simp only[o,l,(hA z).mp hz,qn,h2,Bool.not_true,Bool.false_or,←hR,↓reduceIte]at this;exact this
    ·exact fH ((he a (D a)).mpr ((o a b).mpr (by simp[l,qn,h2]))) (nr a)
    ·exact fH ((he b (D b)).mp ((o b a).mpr (by simp[l,qn,h2]))) (nr b)
    ·rcases zI a b with h|rfl|h
     ·exact fH ((he a (D a)).mpr ((o a b).mpr (by simp[l,qn,h2,kO.mpr h]))) (nr a)
     ·rfl
     ·exact fH ((he b (D b)).mp ((o b a).mpr (by simp[l,qn,h2,kO.mpr h]))) (nr b),
   wf:=aj}
 have⟨W,hW,hWr⟩:=kK W1 D
 have ao:∀ k(c:Code),∃qY:Code,k<=a7 qY/\qY.eval=c.eval:=by
  intro k;induction k with
  |zero=>intro c;exact⟨c,Nat.zero_le _,rfl⟩
  |succ k ih=>
   intro c;obtain⟨qY,hk,he⟩:=ih c;let B:=qY.comp (Code.pair .left .right)
   have F:a7 qY<=Nat.pair (a7 qY) (a7 (Code.pair .left .right)):=by simpa only[zn]using ii (Nat.pair (a7 qY) (a7 (Code.pair .left .right)))
   have he2:a7 B=4*Nat.pair (a7 qY) (a7 (Code.pair .left .right))+5:=rfl
   exact⟨B,by omega,funext λ x=>Part.ext λ y=>by
    simp[B,Code.eval,Seq.seq,he];exact⟨λ h=>let⟨_,qn,h2⟩:=Part.mem_bind_iff.mp h;(Part.mem_some_iff.mp qn)▸h2,λ h=>Part.mem_bind_iff.mpr ⟨x,ge x,h⟩⟩⟩
 have⟨cN,hNle,hNe⟩:=ao qS (ap W.cr);let f:{n // aH W0.ca n}->Nat->{n // aH W.ca n}:=λ a i=>⟨Nat.pair (a.1+3) (Nat.pair i 0),hW _⟩
 have qk:∀{u v},aP U.cr u v->aH U.ca u->aH U.ca v->aP W1.cr u v:=λ p hu hv=>(o _ _).mpr (by simp[l,(hA _).mp hu,(hA _).mp hv,(hR _).mp p])
 have qZ:∀{ι:Type}(g:ι->Ordinal.{0}){t:Ordinal.{0}},
  (∀ b(j:Nat),eM*g b+j<t)->eM*(⨆ b,gA (g b))<=t:=λ{ι} g{_} ht=>by
  rcases zq ι with _|_;· simp
  rw[(Ordinal.isNormal_mul_right Ordinal.omega0_pos).map_iSup zA];refine ciSup_le λ b=>?_;dsimp only[gA];rw[Order.succ_eq_add_one,mul_add,mul_one,show eM*g b+eM=⨆ j:Nat,eM*g b+j by rw[←(Ordinal.isNormal_add_right _).map_iSup zA,Ordinal.iSup_natCast]];exact ciSup_le λ j=>lV (ht b j)
 have k3 (k):k+3-2=k+1:=by omega
 have gf:∀(a:{n // aH W0.ca n})(i:Nat),eM*fU ⟨W0,a⟩+i<=fU ⟨W,f a i⟩:=
  λ a=>W0.wf.induction (C:=λ a=>∀i:Nat,eM*fU ⟨W0,a⟩+i<=fU ⟨W,f a i⟩) a λ a ih i=>by
   induction i with
   |zero=>
    simp only[zF,add_zero];have e0:fU ⟨W0,a⟩=⨆ b:{c:{n // aH W0.ca n} // aP W0.cr c.1 a.1},gA (fU ⟨W0,b.1⟩):=by change kJ W0 a=_;unfold kJ;rw[W0.wf.fix_eq];rfl
    rw[e0];refine @qZ {c:{n // aH W0.ca n} // aP W0.cr c.1 a.1} (λ b=>fU ⟨W0,b.1⟩) (fU ⟨W,f a 0⟩) λ b j=>aR (ih b.1 b.2 j) (jK W ((hWr (f b.1 j).1 (f a 0).1).mpr ?_))
    simp only[f,zn];have wr:=qk ((M (b.1.1+1) (a.1+1)).mpr (a4 ⟨by omega,by omega,by simpa using b.2⟩)) ((jx _).mpr (a4 (by simpa using b.1.2))) ((jx _).mpr (a4 (by simpa using a.2)));exact a4 ⟨λ e=>nr _ (show b.1.1+1=a.1+1 by omega▸wr),a4 (a4 ⟨by omega,by omega,by simpa only[k3]using wr⟩)⟩
   |succ i ihi=>
    rw[Nat.cast_succ,←add_assoc];exact Order.succ_le_iff.mpr (aR ihi (jK W ((hWr _ _).mpr (by simp only[f,zn];exact bh ⟨rfl,bh (bN i)⟩))))
 have am:eM*sI W0<=fU ⟨W,⟨Nat.pair 2 (Nat.pair 0 0),hW _⟩⟩:=by
  dsimp only[sI];refine @qZ {n // aH W0.ca n} (λ a=>fU ⟨W0,a⟩) _ λ a j=>aR (gf a j) (jK W ((hWr (f a j).1 _).mpr ?_));simp only[f,zn]
  have wr:=qk ((M (a.1+1) 0).mpr (bh ⟨by omega,rfl,by simpa using a.2⟩)) ((jx _).mpr (a4 (by simpa using a.2))) ((jx 0).mpr (bh rfl));exact a4 ⟨by omega,a4 (a4 ⟨by omega,by omega,by simpa only[k3]using wr⟩)⟩
 exact⟨W,hW,a7 cN,Nat.pair 2 (Nat.pair 1 0),hNle,λ j k=>by
  dsimp only[aP];rw[bV,hNe],
  aR am (jK W ((hWr _ _).mpr (by simp only[zn];exact bh ⟨rfl,bh ck⟩)))⟩
lemma u5{a b:Nat}(h:a≠b):a.beq b=false:=aB λ e=>h (Nat.beq_eq.mp e)
lemma mz:Primrec₂ λ(xs:vR Nat)(i:Nat)=>xs.getD i 0:=(cP (list_getElem?.comp fst snd)
  (cS 0) snd.to₂).of_eq λ⟨xs,i⟩=>by dsimp only;rw[zz];cases xs[i]?<;>rfl
lemma oK{h:Nat->vR Nat->Nat}(l:ad λ p:Nat×vR Nat=>h p.1 p.2):bu (hO h):=(dN (cV.to_comp.comp oi (aU 0)) (aU 1) (l.comp (Computable.pair (fst.comp (zU.comp pred)).to_comp (du.comp (snd.comp (zU.comp pred))).to_comp))).of_eq fun
  |0=>by dsimp only[id,hO];rw[show bP 0=[]by rw[bP]];rfl
  |n+1=>by dsimp only[id,Nat.pred,hO];rw[u5 (dQ n),show bP (n+1)=(unpair n).1::bP (unpair n).2 by rw[bP]];rfl
lemma qX{idx:Nat->Nat->Nat}(G:Primrec₂ idx):∃c:bk,bu c/\∀(g:bk)(n x:Nat),∃m,bT c (gS g (fC n)) x m=g (idx x n)+1/\∀k<m,bT c (gS g (fC n)) x k=0:=by
 let c:bk:=hO λ x xs=>match xs[1]? with
  |none=>0|some n=>match xs[2*idx x n]? with|none=>0|some v=>v+1
 refine⟨c,(dS ((cP (list_getElem?.comp snd (cS 1)) (cS 0) (cP (list_getElem?.comp (snd.comp fst) (nat_mul.comp (cS 2) (G.comp (fst.comp fst) snd)))
  (cS 0) (succ.comp snd).to₂).to₂).of_eq λ⟨x,xs⟩=>by
  cases xs[1]?<;>[rfl;(dsimp only;cases xs[2*idx x _]?<;>rfl)])).to_comp,λ g n x=>?_⟩
 let u:=gS g (fC n);let t:=2*idx x n
 have o:u 1=n:=by change gS g (fC n) (2*0+1)=n;simp[gS,fC]
 have l:∀ m i,i<m->(az u m)[i]?=some (u i):=λ _ _ h=>by simp[az,h]
 have D:∀ m i,m<=i->(az u m)[i]?=none:=λ _ _ h=>ak (by simpa[az]using h);refine⟨max 2 (t+1),?_,λ k hk=>?_⟩
 ·dsimp only[c];rw[bj,l _ 1 (by omega)];dsimp only;rw[o,l _ t (by omega)];simp[u,t,gS]
 ·dsimp only[c];rw[bj]
  by_cases E:1<k;· rw[l _ 1 E];dsimp only;rw[o,D _ t (by omega)]
  ·rw[D _ 1 (by omega)]
lemma rJ{T:TV}{X:zb}{Y:X->T.c}{e0:X->Nat->H T}{q:vS}(d:X->H T)(x bv:Nat)(h:bv≠x)(l:∀ i,e0 i bv=d i)(o:N (λ r:X×H T=>vW (Y r.1) (L r.2 (d r.1))) λ r=>an (S (e0 r.1) x r.2) q):N Y (λ i=>an (e0 i) (bAll x bv q)):=K (λ i=>((aM h).trans (by rw[l i])).symm) (b7 (d:=d) o)
lemma rK{T:TV}(p:T.g)(W:cn)(qn:∀ k,aH W.ca k)(ns:Nat)(qZ:∀ j k,1∈(ap ns).eval (Nat.pair j k)↔aP W.cr j k)(y:H T)(hr:T.d p (an (bH T (ai T ns) y) (aZ (bAll 5 2 (tj 7 1 (jT 1 5 7))) (aZ (bAll 5 2 (jg 7 1 (jg 8 1 (imp (aZ (jT 1 5 7) (jT 1 5 8)) (be 7 8))))) (bAll 5 2 (jg 7 1 (imp (jT 1 5 7) (bAll 6 2 (imp (dI 3 0 6 5) (jg 8 1 (imp (jT 1 6 8) (mem 8 7))))))))))))(k:Nat):fU ⟨W,⟨k,qn k⟩⟩ < cQ T p y:=by
 have⟨h1,h2⟩:=wp hr;have h3:=(wp h2).2;have U:∀ m,T.d p (L (ai T m) (bR T)):=λ m=>(wc p _).mpr ⟨bp m,wq ⟨wl p m,cJ p _⟩⟩;have G:∀{m u}(e:Nat->H T) i j,e 1=y->e i=ai T m->e j=u->T.d p (L (a_ (ai T m) u) y)->T.d p (an e (jT 1 i j)):=λ e i j e1 ei ej hh=>v_ (v6 (O (iJ (e:=λ _:aA=>e) 1 i j)) (K (λ _=>by rw[e1,ei,ej]) wo)) aJ p hh
 have o:∀ m,∃u,(∃h l,T.d p (L h y)/\T.d p (L l h)/\T.d p (L u l))/\
  T.d p (L (a_ (ai T m) u) y):=λ m=>by
  rcases(wc p _).mp (wh p _ _ (wj p _ h1 (ai T m)) (U m))with⟨h,qk⟩;obtain⟨D,qk⟩:=wp qk;rcases(wc p _).mp qk with⟨l,qY⟩;obtain⟨qS,qY⟩:=wp qY;rcases(wc p _).mp qY with⟨u,s3⟩;obtain⟨E,hp⟩:=wp s3;exact⟨u,⟨h,l,D,qS,E⟩,v_ (K (λ _=>by dsimp only[bH,S,↓reduceIte]) (v6 (V (iJ (e:=λ _:aA=>_) 1 5 7)) wo)) aJ p hp⟩
 have jx:∀{f:T.c}{u},(∃h l,T.d p (L h y)/\T.d p (L l h)/\T.d p (L u l))->∀{B:H T->H T->H T->T.c},f=(wa λ h=>v9 (L h y) (wa λ l=>v9 (L l h) (wa λ z=>v9 (L z l) (B h l z))))-> T.d p f->∃h l,T.d p (B h l u):=λ⟨h,l,D,qS,E⟩ _ e hf=>⟨h,l,wh p _ _ (wj p _ (wh p _ _ (wj p _ (wh p _ _ (wj p _ (e▸hf) h) D) l) qS) _) E⟩
 have J:∀a:{n // aH W.ca n},fU ⟨W,a⟩<=cQ T p (o a.1).choose/\cQ T p (o a.1).choose<cQ T p y :=
  λ a=>W.wf.induction (C:=λ a=>fU ⟨W,a⟩<=cQ T p (o a.1).choose/\cQ T p (o a.1).choose<cQ T p y) a λ a ih=>by
   have⟨ma,pa⟩:=(o a.1).choose_spec;refine And.intro ?_ (let⟨_,_,D,qS,E⟩:=ma;eG (eL E) (eG (eL qS) (eL D)))
   dsimp only[fU,kJ];rw[W.wf.fix_eq];rcases zq {c:{n // aH W.ca n} // aP W.cr c.1 a.1}with _|_;· simp
   refine ciSup_le λ c=>rP (aR (ih c.1 c.2).1 (eL ?_));have⟨mc,pc⟩:=(o c.1.1).choose_spec
   rcases jx ma rfl (wh p _ _ (wj p _ h3 (ai T a.1)) (U a.1))with⟨_,_,qY⟩;have s4:=wh p _ _ (wj p _ (wh p _ _ qY (G _ 5 7 rfl rfl rfl pa)) (ai T c.1.1)) (U c.1.1);have tr:T.d p (L (eV (ai T ns) (ai T c.1.1) (ai T a.1)) (uE T)):=(wc p _).mpr ⟨bp ⟨(ns,c.1.1,a.1),(qZ _ _).mpr c.2⟩,wq ⟨wq ⟨wl p _,wq ⟨wl p _,wl p _⟩⟩,cJ p _⟩⟩
   rcases jx mc rfl (wh p _ _ s4 (wh p _ _ (v_ (O (tY (X:=aA) (Y:=λ _=>T.e) (e:=λ _=>_) 3 0 6 5)) aJ p (T.o p)) (by simp(discharger:=omega)only[aI,aN,bH];exact tr))
)with⟨_,_,s6⟩
   exact wh p _ _ s6 (G _ 6 8 rfl rfl rfl pc)
 exact aR (J ⟨k,qn k⟩).1 (J ⟨k,qn k⟩).2
lemma sK{v:Nat}(qS:cH.HasFree v):v<5:=by
 have l:∀{x a q},(bAll x a q).HasFree v->v=a\/(v≠x/\q.HasFree v):=λ⟨h1,h2⟩=>h2.elim (λ h=>bh (h.resolve_left h1)) λ h=>a4 ⟨h1,h⟩;have D:∀{x a q},(bEx x a q).HasFree v->v=a\/(v≠x/\q.HasFree v):=l;have jx:∀{z a},(qV z a).HasFree v->v=z\/v=a:=λ h=>h.elim (λ e=>e.symm) λ h=>(l h).elim bh λ⟨h1,h2⟩=>a4 (h2.resolve_left h1)
 have qY:∀{z a b},(qW z a b).HasFree v->v=z\/v=a\/v=b:=λ h=>by
  rcases h with(h|h)|(h|h)|h<;>try (rcases h with e|e<;>omega)
  rcases l h with rfl|⟨_,h|h⟩;· omega
  ·rcases h with e|e<;>omega
  ·rcases h with e|e<;>omega
 have G:∀{z a b},(qi z a b).HasFree v->v=z\/v=a\/v=b:=λ h=>by
  rcases h with h|h|h
  ·rcases l h with rfl|⟨_,h|h⟩;· omega
   ·have:=jx h;omega
   ·have:=qY h;omega
  ·rcases D h with rfl|⟨_,h⟩;· omega
   have:=jx h;omega
  ·rcases D h with rfl|⟨_,h⟩;· omega
   have:=qY h;omega
 have E:∀{w a b},(jT w a b).HasFree v->v=w\/v=a\/v=b:=λ h=>by
  rcases D h with rfl|⟨_,h⟩<;>[omega;(have:=G h;omega)]
 have J:∀{w a b c},(dI w a b c).HasFree v->v=w\/v=a\/v=b\/v=c:=λ h=>by
  rcases D h with rfl|⟨_,h⟩;· omega
  rcases D h with rfl|⟨_,h⟩;· omega
  rcases D h with rfl|⟨_,h|h⟩<;>[omega;(have:=G h;omega);(have:=G h;omega)]
 have o:∀{x w q},(jg x w q).HasFree v->v=w\/(v≠x/\q.HasFree v):=λ h=>by
  rcases l h with rfl|⟨_,h⟩;· omega
  rcases l h with rfl|⟨_,h⟩;· omega
  rcases l h with rfl|⟨_,h⟩<;>[omega;exact Or.inr ⟨‹_›,h⟩]
 rcases qS with(h|h)|h|h|h
 ·rcases l h with rfl|⟨_,(rfl|rfl)|(rfl|rfl)|h⟩<;>[omega;omega;omega;omega;omega;nomatch h]
 ·rcases l h with rfl|⟨_,h|h⟩;· omega
  ·rcases h with(rfl|rfl)|h|h<;>[omega;omega;skip;nomatch h]
   rcases D h with rfl|⟨_,h⟩<;>[omega;(have:=J h;omega)]
  ·rcases h with(h|h)|rfl|rfl<;>[skip;nomatch h;omega;omega]
   rcases D h with rfl|⟨_,h⟩<;>[omega;(have:=J h;omega)]
 ·rcases l h with rfl|⟨_,h⟩;· omega
  rcases o h with rfl|⟨_,h⟩<;>[omega;(have:=E h;omega)]
 ·rcases l h with rfl|⟨_,h⟩;· omega
  rcases o h with rfl|⟨_,h⟩;· omega
  rcases o h with rfl|⟨_,(h|h)|h⟩<;>[omega;(have:=E h;omega);(have:=E h;omega);(rcases h with e|e<;>omega)]
 ·rcases l h with rfl|⟨_,h⟩;· omega
  rcases o h with rfl|⟨_,h|h⟩<;>[omega;(have:=E h;omega);skip]
  rcases l h with rfl|⟨_,h|h⟩<;>[omega;(have:=J h;omega);skip]
  rcases o h with rfl|⟨_,h|h⟩<;>[omega;(have:=E h;omega);(rcases h with e|e<;>omega)]
lemma oY(hA:jD (Set.univ:Set bk)){m:Nat}(hm:cH.maxVar<m)
 (qn:let P:=gQ hA;let T:=ow P;let M:=jj T
  ∃b2∈P.bJ,∀g∈P.sub,
   (an (S (bH T (ci T) (ci T)) m M) (bAll 0 2 (bEx 1 m (cH.relativize m)))) g ->
   ∃o,P.app b2 g o/\(an (S (bH T (ci T) (ci T)) m M)
    (bEx (m+1) m (bAll 0 2 (bEx 1 (m+1) (cH.relativize m))))) o):False:=by
 let P:=gQ hA;let T:=ow P;let M:=jj T
 have hm4:4<m:=eG z5 hm;obtain⟨b2,c3,qn⟩:=qn;have ac:N (λ _:aA=>T.e) (λ _=>eW M):=nZ bb (nC wo);have ax:N (λ _:aA=>T.e) (λ _=>L (bR T) M):=mJ
 have U:N (λ q:H T×H T=>vW (L q.1 M) (L q.2 M)) (λ q=>eA T (an (S (bH T q.1 q.2) m M) (cH.relativize m)) (an (bH T q.1 q.2) cH)):=K (λ q=>by dsimp only[eA];rw[rd _ hm]) (uT (e:=λ q:H T×H T=>S (bH T q.1 q.2) m M) lU hm (K (λ _=>by simp[S])
    (v5 (T.k _) (vZ (λ _=>aJ) ac))) λ v hv=>by
    have h5:=sK hv;have l0:∀{z},N (λ _:aA=>T.e) (λ _=>L z M)-> N (λ q:H T×H T=>vW (L q.1 M) (L q.2 M)) (λ _=>L z M):=λ h=>v5 (T.k _) (vZ (λ _=>aJ) h);rcases v with _|_|_|_|_|v;
    exacts[K (λ _=>by simp[bH,S,show 0≠m by omega]) (V wo),
     K (λ _=>by simp[bH,S,show 1≠m by omega]) (O wo),
     K (λ _=>by simp[bH,S,show 2≠m by omega]) (l0 ax),
     K (λ q=>by change L (uE T) M=L (S (bH T q.1 q.2) m M 3) (S (bH T q.1 q.2) m M m);rw[bl,aV _ _ _ _ (by omega)];simp[bH,S]) (l0 qT),
     K (λ q=>by change L (tX T) M=L (S (bH T q.1 q.2) m M 4) (S (bH T q.1 q.2) m M m);rw[bl,aV _ _ _ _ (by omega)];simp[bH,S]) (l0 qh),by omega])
 have fb:∀(q:vS)(x y:H T),an (S (S (S (bH T (ci T) (ci T)) m M) 0 x) 1 y) q=an (S (bH T x y) m M) q :=
  λ _ _ _=>bq λ v _=>by
   rcases eq_or_ne v 1 with rfl|D;· simp[bH,S,show 1≠m by omega]
   rcases eq_or_ne v 0 with rfl|h0;· simp[bH,S,show 0≠m by omega]
   by_cases E:v=m<;>simp[bH,S,h0,D,E,show m≠0 by omega,show m≠1 by omega]
 have eb:∀(n j s:Nat)(y:H T),f8 n j s=true->N (λ _:aA=>T.e) (λ _=>an (S (bH T (ai T n) y) 5 (ai T j)) (bEx 6 2 (dI 4 0 5 6))):=λ n j s _ hs=>lO 6 2 (by omega) (λ _=>rfl) (λ _=>ai T s) (a8 (aS s)) (v6 (O (tY 4 0 5 6)) (bo (y:=λ _=>tX T) (λ _=>⟨(n,j,s),hs⟩) (vX (aS n) (vX (aS j) (aS s))) (aq _)))
 have b5:∀{p:T.g}{n j:Nat}{y:H T},T.d p (an (S (bH T (ai T n) y) 5 (ai T j)) (bEx 6 2 (dI 4 0 5 6)))->
  j∈fI n:=λ{p n j y} hex=>by
  rw[aX (by omega)]at hex;rcases(wc p _).mp hex with⟨sv,hv⟩
  rcases(wc p _).mp (v_ (v6 (V (tY (e:=λ _:aA=>S (S (bH T (ai T n) y) 5 (ai T j)) 6 sv) 4 0 5 6)) wo) aJ p
   (wp hv).2)with⟨⟨qv,hs⟩,ha⟩
  obtain⟨c1,c2⟩:=i7 (wp ha).2;exact⟨qv.2.2,bL c1▸bL (i7 c2).1▸hs⟩
 let qZ:Nat->bk->T.c:=λ n c7 r=>r=c7/\∀ j,c7 j=0↔j∉fI n
 rcases qX (snd (α:=Nat) (β:=Nat)).to₂ with⟨fp,en,f4⟩;have ev:N (λ p:ah (Nat×Nat)×bk=>vW (qZ p.1.1.1 p.2) (vY p.1.1.2)) (λ p=>vY (p.2 p.1.1.2)):=⟨fp,en,λ p g _⟨⟨D,_⟩,E⟩=>⟨P.c _,λ x=>by rw[←P.u g,D,E];exact f4 p.2 p.1.1.2 x,rfl⟩⟩
 have ce:N (λ p:ah (Nat×Nat)×bk=>vW (qZ p.1.1.1 p.2) (vY p.1.1.2)) (λ p=>wk (L (ai T p.1.1.2) (qG T p.1.1.1)) (v9 (L (ai T p.1.1.2) (qG T p.1.1.1)) T.q)):=hE ev (aS 0) (fi (fz (Q:=λ u=>u.1.1.1.2∉fI u.1.1.1.1) (λ u p h=>(let⟨_,_,_,hi⟩:=(wp h).1;(hi _).mp u.2))
  (bo (X:={u:{p:ah (Nat×Nat)×bk // p.2 p.1.1.2=0} // u.1.1.1.2∉fI u.1.1.1.1}) (y:=λ u=>qG T u.1.1.1.1.1) (λ u=>⟨u.1.1.1.1.2,u.2⟩) (O wo) (aq _))))
  (eI (wi (iv λ u p hu=>by
   obtain⟨D,E⟩:=wp hu;rcases(wp D).1 with⟨_,_,_,hi⟩;rcases(wc p _).mp E with⟨⟨_,am⟩,hq⟩
   cases bL (wp hq).2;exact u.2 ((hi _).mpr am))))
 have ef:N (λ p:ah Nat×bk=>vW (vY p.1.1) (qZ p.1.1 p.2)) (λ p=>an (bH T (ai T p.1.1) (qG T p.1.1)) cH):=fi (vX (rJ (λ _=>bR T) 5 2 (by omega) (λ _=>rfl) (a9 wm (aD λ r=>wg (v5 (vX (O (V (V r))) (V (O r))) (vZ (λ r:Σ _:(ah Nat×bk)×H T,ah Nat=>(bp (r.1.1.1.1,r.2.1),r.1.1.2)) ce)) (fi (a6 (au (O (O (V wo)))) wm)) (eI (wi (v6 (O (V wo)) (a6 (O (O (V (V wo)))) wm))))))) (rJ (λ _=>bR T) 5 2 (by omega) (λ _=>rfl) (cZ
    (a9 (y:=λ q=>qG T q.1.1.1) wm (wi (iv λ r p hr=>by
     obtain⟨D,E⟩:=wp hr;have ej:=(wp (wp D).2).2
     exact r.2.1.2 (b5 (v_ (dB (X:=aA) (e:=λ _=>bH T (ai T r.1.1.1.1) (qG T r.1.1.1.1)) (u:=λ _=>r.1.2) (v:=λ _=>ai T r.2.1.1) (bEx 6 2 (dI 4 0 5 6)) 5 wn wm) aJ p (wq ⟨ej,E⟩))))))
    (aD λ q=>a9 (O (V q)) (fz (Q:=λ r=>r.2.1∉fI r.1.1.1.1)
     (λ r p hr⟨s,hs⟩=>by
      have neg:=(wp (wp hr).1).2;have ej:=(wp (wp hr).2).2
      exact T.G p (wh p _ _ neg (v_ (dB (X:=aA) (e:=λ _=>bH T (ai T r.1.1.1.1) (qG T r.1.1.1.1)) (u:=λ _=>ai T r.2.1) (v:=λ _=>r.1.2) (bEx 6 2 (dI 4 0 5 6)) 5 (au wo) (v5 (T.k _) (eb _ _ s _ hs))) aJ p ej)))
     (bo (X:={r:Σ _:(ah Nat×bk)×H T,ah Nat // r.2.1∉fI r.1.1.1.1}) (y:=λ u=>qG T u.1.1.1.1.1) (λ u=>⟨u.1.2.1,u.2⟩) (V wm) (K (λ _=>by rw[bl];rfl) (O wm))))))))
 let J:bk->Prop:=λ g=>∀ n,(g (Nat.pair n 0)=0/\∀ j,g (Nat.pair n (j+1))=0↔j∉fI n)\/(g (Nat.pair n 0)≠0/\(an (S (bH T (ai T n) (ci T)) m M) (bEx 1 m (cH.relativize m))) λ k=>g (Nat.pair n (k+1)));let ag:Nat->Nat->Nat:=λ x n=>if x%2=0 then Nat.pair n 0 else Nat.pair n (x/2+1)
 rcases qX (idx:=ag) (cL (Primrec.eq.comp (nat_mod.comp fst (cS 2)) (cS 0)) (zK.comp snd (cS 0))
  (zK.comp snd (succ.comp (nat_div.comp fst (cS 2)))))with⟨cCol,hcCol,hColOp⟩
 have aw:N (λ g:ah bk=>(λ r=>r=g.1/\J g.1:T.c))
  (λ _=>an (S (bH T (ci T) (ci T)) m M) (bAll 0 2 (bEx 1 m (cH.relativize m)))):=by
  refine rJ (λ _=>bR T) 0 2 (by omega) (λ _=>by simp[bH,S,show 2≠m by omega]) (a9 wm ?_);let S0:=Σ _:ah bk×H T,ah Nat;refine aD λ s0=>?_
  have ba:N _ (λ s:S0=>vW (vY (s.1.1.1 (Nat.pair s.2.1 0))) λ r=>r=λ k=>s.1.1.1 (Nat.pair s.2.1 (k+1))):=v5 (vX (V (V s0)) (V (O s0))) (show N (T:=T) _ _ from ⟨cCol,hcCol,λ s u _ h=>⟨P.pair (P.c (s.1.1.1 (Nat.pair s.2.1 0))) λ k=>s.1.1.1 (Nat.pair s.2.1 (k+1)),
    λ x=>by
     rw[show u=gS s.1.1.1 (fC s.2.1)from(P.u u).symm.trans (congrArg₂ P.pair h.1.1 h.2)]
     have eq:gS (fC (s.1.1.1 (Nat.pair s.2.1 0))) (λ k=>s.1.1.1 (Nat.pair s.2.1 (k+1))) x =
      s.1.1.1 (ag x s.2.1):=by dsimp only[gS,fC,ag];split_ifs<;>simp
     dsimp only[P,gQ];rw[eq];exact hColOp _ _ x,P.d _ _,P.e _ _⟩⟩:N (λ s:S0=>vW (λ r=>r=s.1.1.1/\J s.1.1.1) (vY s.2.1)) _)
  exact hE (B:=λ a=>an (S (S (bH T (ci T) (ci T)) m M) 0 a.1.2) (bEx 1 m (cH.relativize m))) (V ba) (aS 0)
   (aD λ s1=>by
    have nn:=V (O s1);have ym:=v5 nn (vZ (λ s:{a:S0 // _}=>bp s.1.2.1) t6);have nm:=bX _ (bX _ (v5 (T.k _) (vZ (λ _=>aJ) ac)) (v5 (T.k _) (vZ (λ _=>aJ) ax))) (a8 nn);let S1:={a:S0 // a.1.1.1 (Nat.pair a.2.1 0)=0}
    rcases O (vZ Subtype.val ba)with⟨c2,bd,s2⟩;have co:N _ (λ s:S1=>qZ s.1.2.1 λ k=>s.1.1.1.1 (Nat.pair s.1.2.1 (k+1))):=⟨c2,bd,λ s u hu h=>let⟨r,ar,er⟩:=s2 s u hu h;⟨r,ar,er,((h.1.1.2 _).resolve_right λ x=>x.1 s.2).2⟩⟩
    exact dB (bEx 1 m (cH.relativize m)) 0 (au (O (O s1))) (lO 1 m (by omega) (λ _=>by simp[S,show m≠0 by omega];rfl) (λ s:S1=>qG T s.1.2.1) ym (K (λ _=>(fb _ _ _).symm) (v6 (O (v5 (vX nm ym) (vZ (λ s:S1=>(ai T s.1.2.1,qG T s.1.2.1)) U))) (v5 (vX nn co) (vZ (λ s:S1=>(bp s.1.2.1,λ k=>s.1.1.1.1 (Nat.pair s.1.2.1 (k+1)))) ef))))))
   (by
    rcases O (vZ Subtype.val ba)with⟨c2,bd,s2⟩
    exact dB (bEx 1 m (cH.relativize m)) 0 (au (O (O wo)))
     (K (λ _=>bq λ v _=>by
      rcases eq_or_ne v 0 with rfl|h0;· simp[bH,S,show 0≠m by omega]
      rcases eq_or_ne v m with e|E;· simp[e,S,Ne.symm (show 0≠m by omega)]
      simp[bH,S,h0,E])
      ⟨c2,bd,λ s u hu h=>let⟨r,ar,er⟩:=s2 s u hu h
       ⟨r,ar,er▸((h.1.1.2 _).resolve_left λ x=>s.2 x.1).2⟩⟩))
 obtain⟨el,c5,b3⟩:=aw;let W:bk:=λ q=>if(unpair q).2=0 then 0 else dU (fI (unpair q).1) ((unpair q).2-1)
 have cw:J W:=λ n=>bh ⟨by simp[W],λ j=>by
  simp only[W,zn,dQ,↓reduceIte,zy,dU]
  by_cases h:j∈fI n<;>simp[h]⟩
 rcases b3 (bp W) W trivial ⟨rfl,cw⟩with⟨a0,fn,dm⟩;obtain⟨o0,da,b0,d7,_⟩:=qn a0 trivial dm;have bt:L b0 M (P.fst o0):=by simpa[an,S,show m≠m+1 by omega]using d7
 obtain⟨⟨⟨W0,_⟩,_⟩,⟨⟨⟨cv,cl⟩,_⟩,_⟩,_⟩:=bt;have⟨M1,hM1⟩:=iX da 0;have⟨M2,hM2⟩:=iX da 16
 have c4:∀ k,∃qS,∀ g' a',(∀q<qS,g' q=W q)->P.app el g' a'->∀i<k,a' i=a0 i:=λ k=>by
  induction k with
  |zero=>exact⟨0,λ _ _ _ _ _ h=>nomatch h⟩
  |succ k ih=>rcases ih with⟨N1,D⟩;obtain⟨N2,E⟩:=iX fn k;exact
   ⟨max N1 N2,λ g' a' hg dj i hi=>(cI hi).elim (D g' a' (λ q hq=>hg q (by omega)) dj i) λ e=>e▸E g' a' (λ q hq=>hg q (by omega)) dj⟩
 rcases c4 (max M1 M2)with⟨qS,hN⟩;obtain⟨Ws,a2,ns,k0,fx,e2,ec⟩:=qH W0 qS
 have et:N (λ _:aA=>T.e) (λ _=>an (S (bH T (ai T ns) (ci T)) m M) (bEx 1 m (cH.relativize m))):=lO 1 m (by omega) (λ _=>f0 rfl) (λ _=>uZ T Ws a2) (qU Ws a2)
   (K (λ _=>bq λ v _=>by
    rcases eq_or_ne v 1 with rfl|D;· simp[bH,S,show 1≠m by omega]
    rcases eq_or_ne v m with e|E;· simp[e,S,Ne.symm (show 1≠m by omega)]
    simp[bH,S,D,E])
    (v6 (O (v5 (vX (bX _ (bX _ ac ax) (a8 (aS ns))) (qU Ws a2))
     (vZ (λ _=>(ai T ns,uZ T Ws a2)) U))) (tk Ws a2 ns e2)))
 have qk:∀{A:T.c},N (λ _:aA=>T.e) (λ _=>A)->∃r∈mZ,A r :=
  λ⟨c,hc,hs⟩=>let⟨r,ar,hr⟩:=hs aJ (P.c 0) trivial trivial
   ⟨r,P.q hc (P.l 0) ar,hr⟩
 obtain⟨rS,ea,fo⟩:=qk et;let F:bk:=λ q=>if(unpair q).1=ns then(if(unpair q).2=0 then 1 else rS ((unpair q).2-1))else W q
 have e3:eR F (dU (gL ns)):=by
  let c:bk:=hO λ q xs=>if(unpair q).1=ns then(if(unpair q).2=0 then 1 else rS ((unpair q).2-1))+1 else if(unpair q).2=0 then 1
   else let t:=Nat.pair (unpair q).1 ((unpair q).2-1);if xs.length<=t then 0 else xs.getD t 0+1
  have u1:=(fst.comp zU).to_comp.comp (kR (α:=Nat) (β:=vR Nat));have u2:=(snd.comp zU).to_comp.comp (kR (α:=Nat) (β:=vR Nat));have pL:=jk (α:=Nat) (β:=vR Nat);have pT:=zK.to_comp.comp u1 (pred.to_comp.comp u2)
  have hc:bu c:=oK ((dN (cV.to_comp.comp u1 (aU ns)) (succ.to_comp.comp (dN (cV.to_comp.comp u2 (aU 0)) (aU 1) ((ea:ad rS).comp (pred.to_comp.comp u2)))) (dN (cV.to_comp.comp u2 (aU 0)) (aU 1) (dN (od.to_comp.comp pT (list_length.to_comp.comp pL))
    (succ.to_comp.comp (mz.to_comp.comp pL pT)) (aU 0)))).of_eq λ⟨q,xs⟩=>by
   dsimp only[id];simp only[Nat.pred_eq_sub_one];by_cases D:(unpair q).1=ns
   ·simp only[D,↓reduceIte,Nat.beq_refl,cond_true];by_cases E:(unpair q).2=0<;>simp[E,u5]
   ·simp only[if_neg D,u5 D,cond_false];by_cases E:(unpair q).2=0;· simp[E]
    simp only[if_neg E,u5 E,cond_false];by_cases h3:xs.length<=Nat.pair (unpair q).1 ((unpair q).2-1)
    ·rw[show t7 (Nat.pair (unpair q).1 ((unpair q).2-1)) xs.length=false from Bool.eq_false_iff.mpr (mt kO.mp (by omega)),if_pos h3];rfl
    ·rw[show t7 (Nat.pair (unpair q).1 ((unpair q).2-1)) xs.length=true from kO.mpr (by omega),if_neg h3];rfl)
  refine⟨c,hc,λ q=>?_⟩
  by_cases D:(unpair q).1=ns;· exact⟨0,by simp[bj,c,F,D],λ _ h=>nomatch h⟩
  by_cases E:(unpair q).2=0;· exact⟨0,by simp[bj,c,F,W,D,E],λ _ h=>nomatch h⟩
  let t:=Nat.pair (unpair q).1 ((unpair q).2-1);refine⟨t+1,?_,λ k hk=>by dsimp only[c];rw[bj,if_neg D,if_neg E,if_pos (by simp[az];omega)]⟩
  dsimp only[c];rw[bj,if_neg D,if_neg E,if_neg (by simp[az];omega)];simp[List.getD_eq_getElem?_getD,az,F,W,t,D,E]
  by_cases hj:(unpair q).2-1∈fI (unpair q).1<;>simp[dU,gL,D,hj]
 have ez:J F:=λ n=>if hn:n=ns then a4 ⟨by simp[F,hn],by rw[show(λ k=>F (Nat.pair n (k+1)))=rS from funext λ k=>by simp[F,hn]];exact hn▸fo⟩
  else bh ⟨by simp[F,W,hn],λ j=>by
   simpa[F,hn,zn]using((cw n).resolve_right λ x=>x.1 (by simp[W])).2 j⟩
 rcases b3 (bp F) F trivial ⟨rfl,ez⟩with⟨a1,d1,cs⟩;obtain⟨o1,bw,b1,e5,bc⟩:=qn a1 trivial cs;have av:L b1 M (P.fst o1):=by simpa[an,S,show m≠m+1 by omega]using e5
 have eu:=hN F a1 (λ q hq=>fM (by have:=ii q;omega)) d1
 have e1:cQ T aJ b1<eM*sI W0:=by
  obtain⟨⟨⟨W1,dl⟩,i1⟩,⟨⟨⟨d9,dc⟩,_⟩,f1⟩,fu⟩:=av;have fa:W1.ca=W0.ca:=(congrFun d9 0).symm.trans ((hM1 a1 o1 (λ i h=>eu i (cT h (cz _ _))) bw).trans (congrFun cv 0));have fh:W1.cr=W0.cr:=(congrFun dc 0).symm.trans ((hM2 a1 o1 (λ i h=>eu i (cT h (cq _ _))) bw).trans (congrFun cl 0));have:W1=W0:=by cases W1;cases W0;cases fa;cases fh;rfl
  subst this;rw[@l7 T aJ _ _ ⟨_,trivial,fu⟩];exact cT (eL (v_ (e9 (y:=λ _:aA=>bb (b8 bb W1 dl)) (λ _=>i1) wo) aJ aJ ⟨_,trivial,f1⟩)) (@uG T aJ W1 dl)
 let R:bk->Prop:=λ f=>eR f (dU (gL ns));have tR:∀{f c o},R f->c∈mZ->dK c f o->R o:=λ hf hc=>eX (gb hc _) hf;have fR:∀{f},R f->R (nF f):=λ h=>tR h P.w (P.C _);have sR:∀{f},R f->R (oM f):=λ h=>tR h P.A (P.D _);have d8:=tR (tR e3 c5 d1) c3 bw;rcases qk (a8 (T:=T) (aS ns))with⟨fv,c0,cx⟩;have e8:an (S (S (bH T (ci T) (ci T)) m M) (m+1) b1) (bAll 0 2 (bEx 1 (m+1) (cH.relativize m))) (P.snd o1):=bc;rw[aM (by omega)]at e8
 rcases e8 (ai T ns) fv trivial (by simpa[bH,S,show 2≠m+1 by omega,show 2≠m by omega]using cx)
  with⟨ey,aey,y1,hmy1,hpy1⟩
 have aj:L y1 b1 (P.fst ey):=by simpa[an,S,show m+1≠1 by omega,show m+1≠0 by omega,show m≠0 by omega]using hmy1
 have e7:=eX (sR d8) (gb c0 _) aey;obtain⟨rTr,cp,eo⟩:=qk ac;obtain⟨rTb,e4,ei⟩:=eo b1 (P.fst o1) trivial av;obtain⟨es,cg,ds⟩:=ei y1 (P.fst ey) trivial aj;rcases qk (bX _ (bX _ ac ax) (a8 (aS ns)))with⟨d2,eg,ek⟩;obtain⟨cRl,dr,fl⟩:=U
 rcases fl (ai T ns,y1) (P.pair d2 es) trivial
  ⟨by simpa[P.d]using ek,by simpa[P.e]using ds⟩with⟨rIff,arIff,hIff⟩
 obtain⟨_,d6,ep⟩:=P.I d2 es;have pR:=eX (tR (gb eg _) P.H d6) (eX (tR (fR d8) cp e4) (fR e7) cg) ep
 have ff:∀q:vS,(q.relativize m).HasFree (m+1)->q.HasFree (m+1):=λ q=>by
  induction q with
  |mem|eq|bot=>exact id
  |and _ _ a b|or _ _ a b|imp _ _ a b=>exact λ h=>h.imp a b
  |all _ _ a|ex _ _ a=>exact λ⟨D,E⟩=>⟨D,E.elim (λ h=>h.elim (absurd · D) (by omega)) a⟩
 have d3:an (S (bH T (ai T ns) y1) m M) (cH.relativize m) (P.snd ey):=bq (e₁:=S (S (S (S (bH T (ci T) (ci T)) m M) (m+1) b1) 0 (ai T ns)) 1 y1)
   (e₂:=S (bH T (ai T ns) y1) m M) (p:=cH.relativize m) (λ v hv=>by
    have h3:v≠m+1:=λ e=>Nat.not_le_of_lt (eG hm (bN m)) (bz (ff _ (e▸hv)));rcases eq_or_ne v 1 with rfl|D;· simp[bH,S,show 1≠m by omega]
    rcases eq_or_ne v 0 with rfl|h0;· simp[bH,S,show 0≠m by omega]
    rcases eq_or_ne v m with e|E;· subst e;simp[S,show v≠1 by omega,show v≠0 by omega]
    simp[bH,S,h0,D,E,h3])▸hpy1
 obtain⟨d5,bn,⟨_,d4,cb⟩|⟨_,hR⟩⟩:=hIff.1 (P.snd ey) trivial d3
 ·have bm:=eX (fR (tR pR dr arIff)) (sR e7) bn
  have b4:∀ j,T.d aJ (L (ai T j) y1)↔j∉fI ns:=λ j=>by have hM:T.d aJ (an (bH T (ai T ns) y1) (bAll 5 2 (iff (mem 5 1) (neg (bEx 6 2 (dI 4 0 5 6)))))):=⟨_,trivial,cb⟩;rw[aM (by omega)]at hM;have ij:=wp (wh (T:=T) aJ _ _ (wj (T:=T) aJ _ hM (ai T j)) (v_ (a8 (Y:=λ _:aA=>T.e) (aS j)) aJ aJ (T.o _)));exact⟨λ c6⟨s,hs⟩=>T.G _ (wh _ _ _ (wh _ _ _ ij.1 c6) (v_ (eb ns j s y1 hs) aJ aJ (T.o _))),λ am=>wh _ _ _ ij.2 (v_ (T.impI (X:=aA) (Y:=λ _=>T.e) (A:=λ _=>an (S (bH T (ai T ns) y1) 5 (ai T j)) (bEx 6 2 (dI 4 0 5 6))) (B:=λ _=>T.q) (iv λ _ _ h=>am (b5 (wp h).2))) aJ aJ (T.o _))⟩
  rcases a8 (T:=T) (T.h λ u:ah Nat=>vY u.1)with⟨dn,cd,fc⟩;let d:=nF (oM d5);let bg:=aO.br (.fst (.app (.var 1) (.app (.cst dn) (.var 0)))) (.cst (P.c 0)) (.cst (P.c 1));let gD:=eh P (dx d (jr P)) bg;have f3:kc P (.lam bg)∈P.bJ:=dW ⟨⟨trivial,cd,trivial⟩,P.l 0,P.l 1⟩;have ew:=tR (fR (sR bm)) f3 (dF (dV P (dx d (jr P)) bg))
  have f2:∀ j,∃o,dK gD (fC j) o/\o 0=dU (fI ns) j:=λ j=>by
   obtain⟨rj,fq,fm⟩:=fc (bp j) (P.c j) trivial rfl;have hd:=d4;rw[aM (by omega)]at hd;have e6:=λ{oj}(ab:P.app d rj oj)=>gB (bA (bi (env:=dx (P.c j) (dx d (jr P))) 1) (bA (bD dn) (bi 0) fq) ab);obtain⟨oj,ab,⟨ht,c6⟩|⟨ht,hnm⟩⟩:=hd (ai T j) rj trivial fm
   ·exact⟨_,c9 (lC (e6 ab) ht (bD _)),by simp[dU,(b4 j).mp ⟨_,trivial,c6⟩];rfl⟩
   ·have hj:j∈fI ns:=byContradiction λ am=>
     let⟨rw',_,hmw'⟩:=(b4 j).mpr am;let⟨_,_,hf⟩:=hnm rw' trivial hmw';hf
    exact⟨_,c9 (lD (e6 ab) ht (bD _)),by simp[dU,hj];rfl⟩
  let G:Nat->Nat->Nat:=λ j k=>b_ (0::List.replicate k j);let ao:vR Nat->Nat->Nat->Nat->Nat:=λ xs j a k=>if a=0 then(if G j k<xs.length then xs.getD (G j k) 0 else 0)else a;let cF:bk:=hO λ j xs=>Nat.rec 0 (λ k a=>ao xs j a k) xs.length
  have db:Primrec₂ (List.replicate (α:=Nat)):=(Primrec.nat_rec' fst (cS []) (list_cons.comp (snd.comp fst)
    (snd.comp snd)).to₂).of_eq λ⟨k,j⟩=>by induction k with|zero=>rfl|succ _ ih=>exact ay (j::·) ih
  have pQ:Primrec₂ G:=ga.comp (list_cons.comp (cS 0) (db.comp snd fst));have xA:=snd.comp (fst (α:=(vR Nat×Nat)×Nat) (β:=Nat));have xL:=fst.comp (fst.comp (fst (α:=(vR Nat×Nat)×Nat) (β:=Nat)));have qv:=pQ.comp (snd.comp (fst.comp (fst (α:=(vR Nat×Nat)×Nat) (β:=Nat)))) snd;have fe:aa λ z:((vR Nat×Nat)×Nat)×Nat=>ao z.1.1.1 z.1.1.2 z.1.2 z.2:=cL (Primrec.eq.comp xA (cS 0)) (cL (PrimrecRel.comp nat_lt qv (list_length.comp xL)) (mz.comp xL qv) (cS 0)) xA;have fk:bu cF:=(dS (Primrec.nat_rec' (list_length.comp (snd (α:=Nat) (β:=vR Nat))) (cS 0) (fe.comp (pair (pair (pair (snd.comp fst) (fst.comp fst)) (snd.comp snd)) (fst.comp snd))).to₂)).to_comp
  exact jq ns (tR ew fk λ j=>by
   obtain⟨oj,ab,fg⟩:=f2 j;obtain⟨m0,f5,ft⟩:=ab 0
   have cf:∀{a b},a<b->G j a<G j b:=λ{a b} h=>oZ (Nat.pair_lt_pair_right 0 (by
    induction h with
    |refl=>simp only[List.replicate_succ,b_];have:=Nat.right_le_pair j (b_ (List.replicate a j));omega
    |@step l _ ih=>exact eG ih (by simp only[List.replicate_succ,b_];have:=Nat.right_le_pair j (b_ (List.replicate l j));omega)))
   have fs:∀ n qY,Nat.rec 0 (λ k a=>ao (az gD qY) j a k) n =
    if m0<n/\G j m0<qY then dU (fI ns) j+1 else 0:=λ n qY=>by
    induction n with
    |zero=>simp
    |succ n ih=>
     dsimp only;rw[ih];by_cases D:m0<n/\G j m0<qY;· simp[D,ao,show m0<n+1 by omega]
     rw[if_neg D];dsimp only[ao];rw[if_pos rfl,show(az gD qY).length=qY by simp[az]];by_cases hq:G j n<qY
     ·have qE:G j n=b_ (0::az (fC j) n):=ay (λ l=>b_ (0::l)) (List.ext_getElem (by simp[az]) λ _ _ _=>by simp[az,fC])
      rw[if_pos hq,show(az gD qY).getD (G j n) 0=gD (G j n)by simp[az,hq],qE];change bT gD (fC j) 0 n=_
      rcases zI n m0 with l|rfl|g
      exacts[by rw[ft n l];simp[show ¬m0<n+1 by omega],by rw[f5,fg];simp[hq],absurd ⟨g,eG (cf g) hq⟩ D]
     ·rw[if_neg hq,if_neg λ⟨a,b⟩=>by rcases eq_or_ne n m0 with rfl|ne;exacts[hq b,D ⟨by omega,b⟩]]
   let jx:=max (m0+1) (G j m0+1)
   exact⟨jx,by dsimp only[cF];rw[bj,show(az gD jx).length=jx by simp[az],fs,if_pos ⟨by omega,by omega⟩],
    λ k hk=>by dsimp only[cF];rw[bj,show(az gD k).length=k by simp[az],fs,if_neg (by omega)]⟩)
 ·exact rO _ (eG ec (eG (rK aJ Ws a2 ns e2 y1 ⟨_,trivial,hR⟩ k0) (eG (eL ⟨_,trivial,aj⟩) e1)))
section s8
open Formula
lemma j6{m v:Nat}:∀f:vS,(f.relativize m).HasFree v->f.HasFree v\/v=m
 |.mem _ _|.eq _ _|.bot=>bh
 |.and a b|.or a b|.imp a b=>λ h=>
  h.elim (λ h=>(j6 a h).imp_left bh) λ h=>(j6 b h).imp_left a4
 |.all _ a|.ex _ a=>λ⟨h1,h2⟩=>
  h2.elim (λ h=>a4 (h.resolve_left h1)) λ h=>(j6 a h).imp_left (⟨h1,·⟩)
lemma sL(hA:jD (Set.univ:Set bk)):
 let T:=ow (gQ hA);let M:=jj T
 ¬(∃r∈(gQ hA).bJ,an (λ _=>M) (lz.relativize (lz.maxVar+2)) r):=by
 rintro T M ⟨r0,hr0,hs0⟩;let P:=gQ hA;let m:=lz.maxVar+2;let b:=max (max 0 1) cH.maxVar
 let J:vS:=all (b+1) (imp (bAll 0 (b+1) (ex 1 cH)) (ex (b+2) (bAll 0 (b+1) (bEx 1 (b+2) cH))))
 have ab:J.maxVar<m:=by change J.maxVar<(univClose J).maxVar+2;rw[oa];omega
 have hbm:b+2<m:=aR (b6 (b6 (cz (b+2) _) (cq _ _)) (cq _ _)) ab;have hpm:cH.maxVar<b+1:=by omega
 have hm2:2<=cH.maxVar:=b6 (by omega) (lV z5)
 have b1:N (λ _:aA=>T.e) (λ _=>eW M):=nZ bb (nC wo);have qY:∀{X:zb}{Y:X->T.c}{u:X->H T},N Y (λ i=>L (u i) (bR T))->N Y (λ i=>L (u i) M):=λ{_ _ u} hu=>bX u (bX (λ _=>bR T) (v5 (T.k _) (vZ (λ _=>aJ) b1)) (v5 (T.k _) (vZ (λ _=>aJ) mJ))) hu
 have n:∀{A:T.c},N (λ _:aA=>T.e) (λ _=>A)->∃r∈P.bJ,A r :=
  λ⟨c,hc,s⟩=>let⟨r,a,h⟩:=s aJ (P.c 0) (P.p (P.l 0)) trivial
   ⟨r,P.q hc (P.l 0) a,h⟩
 let e0:=S (bH T (ci T) (ci T)) m M
 have E:e0 2=bR T:=by simp[e0,bH,S,show(2:Nat)≠m by omega]
 have a1:∀v<m,∃r∈P.bJ,L (e0 v) M r:=λ v hv=>n (by
  have ne:v≠m:=by omega
  by_cases h2:v=2;· subst h2;exact K (λ _=>by rw[E]) mJ
  by_cases h3:v=3;· subst h3;exact K (λ _=>by change L (uE T) M=L (e0 3) M;simp[e0,bH,S,show(3:Nat)≠m by omega]) qT
  by_cases h4:v=4;· subst h4;exact K (λ _=>by change L (tX T) M=L (e0 4) M;simp[e0,bH,S,show(4:Nat)≠m by omega]) qh
  have:e0 v=ci T:=by rcases v with _|_|_|_|_|v<;>simp[e0,bH,S,ne]at h2 h3 h4 ⊢
  exact K (λ _=>by change L (ci T) M=L (e0 v) M;rw[this]) (qY (a8 (aS 0))))
 have qk:∀(ls:vR Nat)(f:Nat->H T)(g:bk),(∀x∈ls,x<m)->f m=M->(∀v≤J.maxVar,v∉ls->f v=e0 v)-> g∈P.bJ->an f ((ls.foldr all J).relativize m) g ->
  ∃r'∈P.bJ,an e0 (J.relativize m) r':=by
  intro ls;induction ls with
  |nil=>
   refine λ f g _ G qS qn hq=>⟨g,qn,bq (λ v hv=>(j6 J hv).elim (λ j=>qS v (bz j) List.not_mem_nil)
    λ e=>by subst e;rw[G];simp[e0])▸hq⟩
  |cons x xs ih=>
   intro f g ao G qS qn hq;have b2:x<m:=ao x cu;obtain⟨rx,ag,b4⟩:=a1 x b2
   rcases hq (e0 x) rx (P.p ag) (by simpa[an,S,show m≠x by omega,G]using b4)
    with⟨r1,ar1,hr1⟩
   exact ih (S f x (e0 x)) r1 (λ y hy=>ao y (b9 x hy)) (by simp[S,show m≠x by omega,G])
    (λ v U hn=>if e:v=x then by simp[e]
     else by simp[S,e,qS v U (List.mem_cons.mp · |>.elim e hn)])
    (P.q qn ag ar1) hr1
 rcases qk (zO (J.maxVar+1)) (λ _=>M) r0
  (λ x hx=>aR (gX (List.mem_range.mp hx)) ab) rfl
  (λ v U hn=>fH (List.mem_range.mpr (bI U)) hn) hr0 hs0 with⟨r1,hr1,hs1⟩
 obtain⟨b3,jx,aw⟩:=n mJ
 rcases hs1 (bR T) b3 (P.p jx)
  (by simpa[an,e0,S,show m≠b+1 by omega]using aw)with⟨rC,arC,hC⟩
 have ac:=P.q hr1 jx arC;refine oY hA (by omega) ?_;let l:=b+1;let bv:=b+2;let o:=S e0 l (bR T)
 have aj:∀(g1 g2:Nat->H T),g1 m=g2 m->g1 0=g2 0->g1 1=g2 1->(∀ v,v<=cH.maxVar->v≠0->v≠1->g1 v=g2 v)-> an g1 (cH.relativize m)=an g2 (cH.relativize m):=λ _ _ em e0' e1 ef=>bq λ v hv=>(j6 cH hv).elim (λ j=>if c0:v=0 then c0▸e0' else if qZ:v=1 then qZ▸e1 else ef v (bz j) c0 qZ) (·▸em)
 have am:N (λ _:aA=>vW (an o ((imp (bAll 0 l (ex 1 cH)) (ex bv (bAll 0 l (bEx 1 bv cH)))).relativize m)) (an e0 (bAll 0 2 (bEx 1 m (cH.relativize m)))))
  (λ _=>an e0 (bEx (m+1) m (bAll 0 2 (bEx 1 (m+1) (cH.relativize m))))):=by
  have b5:N (λ _:aA=>vW (an o ((imp (bAll 0 l (ex 1 cH)) (ex bv (bAll 0 l (bEx 1 bv cH)))).relativize m)) (an e0 (bAll 0 2 (bEx 1 m (cH.relativize m))))) (λ _=>an o ((bAll 0 l (ex 1 cH)).relativize m)):=rJ (X:=aA) (e0:=λ _=>o) (q:=imp (mem 0 l) ((ex 1 cH).relativize m)) (λ _=>M) 0 m (by omega) (λ _=>by change S e0 l (bR T) m=M;rw[aV _ _ _ _ (by omega)];simp[e0])
   (wi (K (λ q=>by
    rw[aX (by omega)];dsimp only[relativize,an];simp only[o,e0,S,show m≠0 by omega,↓reduceIte]
    exact ay v8 (funext λ u=>ay (vW _) (aj _ _ (by simp[S,show m≠1 by dsimp only[m,b]at *;omega,show m≠0 by dsimp only[m,b]at *;omega,show m≠l by dsimp only[m,b]at *;omega]) (by simp[S]) (by simp[S])
     λ v hl c0 qZ=>by simp[S,c0,qZ,show v≠l by dsimp only[l,m,b]at *;omega])))
    (bX (d:=λ _=>bR T) (B:=λ _ u=>an (S e0 0 u) (bEx 1 m (cH.relativize m))) zT (K (λ _=>(aM (by omega)).trans (by rw[E])) (O (V wn)))
     (K (λ q=>by change L q.2 (S o 0 q.2 l)=L q.2 (bR T);rw[aV _ _ _ _ (by omega)];exact ay (L q.2) (bl _ _ _)) wm))))
  refine e_ (d:=λ _=>M) (B:=λ _ u=>an (S o bv u) ((bAll 0 l (bEx 1 bv cH)).relativize m)) (K (λ _=>(aX (by omega)).trans (by dsimp only[o,e0];rw[aV _ _ _ _ (by omega),bl])) (v6 wn b5)) (K (λ _=>((aX (by omega)).trans (by dsimp only[e0];rw[bl])).symm) (a3 (d:=λ _=>M) (B:=λ _ u=>an (S e0 (m+1) u) (bAll 0 2 (bEx 1 (m+1) (cH.relativize m)))) zV (V wm) (K (λ _=>((aM (by omega)).trans (by rw[aV _ _ _ _ (by omega),E])).symm) (b7 (d:=λ _=>bR T) (aD λ D=>?_)))))
  have st:=v6 (bX (d:=λ _=>M) (B:=λ D u=>v9 (L u (S (S o bv D.1.2) 0 u l)) (an (S (S o bv D.1.2) 0 u) ((bEx 1 bv cH).relativize m))) zT (K (λ _=>(aM (by omega)).trans (by dsimp only[o,e0];rw[aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl];rfl)) (O (O (V D)))) (qY (O D))) (K (λ _=>by simp[o,S,show l≠0 by omega,show l≠bv by omega]) (O D))
  exact e_ (d:=λ _=>M) (B:=λ D u=>vW (L u (S (S (S o bv D.1.2) 0 D.2) 1 u bv)) (an (S (S (S o bv D.1.2) 0 D.2) 1 u) (cH.relativize m))) (K (λ _=>(aX (by omega)).trans (by dsimp only[o,e0];rw[aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),aV _ _ _ _ (by omega),bl];rfl)) st) (aD λ r=>K (λ _=>((aX (by omega)).trans (by rw[aV _ _ _ _ (by omega),bl])).symm) (a3 (d:=λ r=>r.1.1.2) (B:=λ r u=>an (S (S (S e0 (m+1) r.1.1.2) 0 r.1.2) 1 u) (cH.relativize m)) zV (K (λ _=>by simp[S,show bv≠1 by omega,show bv≠0 by omega]) (V (O (O r)))) (K (λ _=>aj _ _ (by simp[o,S,show m≠1 by omega,show m≠0 by omega,show m≠bv by omega,show m≠l by omega]) (by simp[S]) (by simp[S])
      λ v hl c0 qZ=>by simp[o,S,c0,qZ,show v≠bv by omega,show v≠l by omega,show v≠m+1 by omega])
      (O (O (O r))))))
 rcases n (wi (wi (v5 (vX (O wn) wm) am)))with⟨qZ,b0,s1⟩;obtain⟨ax,a2,ar⟩:=s1 rC (P.p ac) hC;exact(oY hA (by omega) ⟨ax,P.q b0 ac a2,ar⟩).elim
lemma sM(l:jD (Set.univ:Set bk))(s:vS)(G:s.IsSentence)(o:gC (ow (gQ l)) (lOmega1CKModels s)):
 let T:=ow (gQ l)
 ∃r∈(gQ l).bJ,an (λ _=>jj T) (s.relativize (s.maxVar+2)) r:=by
 let P:=gQ l;let T:=ow P;let M:=jj T
 have ae:N (λ _:aA=>T.e) (λ _=>an (λ _=>M) (s.relativize (s.maxVar+2))):=K (λ _=>bq λ v h=>by rcases j6 s h with hf|rfl;exacts[(G v hf).elim,by simp[S]]) (v6 (bK (λ _=>M) (v6 (bK (λ _=>qC T) (o λ _=>M)) (uR (s.maxVar+1) (K (λ _=>by rw[bl]) (aq _))))) (uw (s.maxVar+1) (s.maxVar+2) (K (λ _=>by rw[aV _ _ _ _ (by omega),bl]) (aq _)) (K (λ _=>by rw[bl]) (aq _))))
 obtain⟨c,D,jx⟩:=ae;obtain⟨r,E,J⟩:=jx aJ (P.c 0) (P.p (P.l 0)) trivial;exact⟨r,P.q D (P.l 0) E,J⟩
end s8
lemma uH:¬(∀p∈IKP,Provable IZFRep (lOmega1CKModels p)):=λ h=>sL kZ (sM kZ lz (ob _) (re (λ _ hq=>pJ hq) (h lz oJ)))
end Z
open OMA.S_mo_509991 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509991.main) := Z.uH
