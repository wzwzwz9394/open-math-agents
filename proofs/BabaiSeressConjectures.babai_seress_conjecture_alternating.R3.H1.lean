import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3

/-
Credit: @GusEllerm
This file contains a shortened port of parts of the Lean proof of the polynomial diameter bound for alternating groups by
Matija Bucić, https://github.com/mbucic4/polynomial-diameter-palomar (commit 9834e442632fb44b1041533d8567e115e70bf31a,
folder BabaiDiameter/), licensed under the Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0. Changes: ported to
Lean 4.33.1, merged into one file, only the needed declarations kept, comments removed, names and layout shortened.
The bridge to the statement of this step at the end of the file is new.
-/
section
namespace aa
section
namespace cf
lemma a3{α ι:Type*}[Fintype α][Fintype ι](x y:ι↪α):
  ∃p:Equiv.Perm α,∀i,p (x i)=y i:=
 Equiv.Perm.exists_extending_pair x y x.injective y.injective
end cf
end
section
namespace aG
open Module.End Finset
open scoped RealInnerProductSpace
noncomputable section
variable{E F H:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][NormedAddCommGroup F][InnerProductSpace ℝ F][NormedAddCommGroup H][InnerProductSpace ℝ H]
variable{G X Y:Type*}
abbrev sW (X:Type*):=EuclideanSpace ℝ X
variable{V:Type*}{t s D:ℕ}
abbrev aq (V:Type*) (s:ℕ):=Fin s↪V
def aw(s:ℕ)(g:Equiv.Perm V):Equiv.Perm (aq V s):=
 (Equiv.refl (Fin s)).embeddingCongr g
end
end aG
end
end aa
namespace aa
section
namespace aG
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable{V X G:Type*}
def cw(G:Type*)[Fintype G](_:G):ℝ:=(Fintype.card G:ℝ)⁻¹
lemma f1[Fintype G][Nonempty G]:
  (∑g:G,cw G g)=1:=by
 have h:(Fintype.card G:ℝ)≠0:=(Nat.cast_pos.mpr Fintype.card_pos).ne'
 simp only[cw,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ h]
variable[Fintype G][Fintype X]
variable[Group G]
lemma bh(D:ℕ)(g h:Equiv.Perm V)(z:aq V D):
  aw D (g*h) z=aw D g (aw D h z):=
 Function.Embedding.ext fun _=>rfl
lemma bV(D:ℕ)(z:aq V D):
  aw D (1:Equiv.Perm V) z=z:=
 Function.Embedding.ext fun _=>rfl
variable[Fintype V][DecidableEq V]
end
end aG
end
section
open Finset
namespace dJ
def mq{A B:Type*}(p:A→B):Prop:=
 ∀b c,∃e:Equiv.Perm A,∀a,p a=b↔p (e a)=c
lemma k9{A B:Type*}[Fintype A][Fintype B]{p:A→B}
  (hp:mq p)(f:B→ℝ):
  (∑a,f (p a))=(Fintype.card A:ℝ)*((∑b,f b)/(Fintype.card B:ℝ)):=by
 classical
 cases isEmpty_or_nonempty A with
 | inl h=>simp
 | inr h=>
  let r5:=p (Classical.arbitrary A)
  let c:=Fintype.card {a//p a=r5}
  have card (b:B):Fintype.card {a//p a=b}=c:=by
   obtain⟨e,he⟩:=hp b r5
   exact Fintype.card_congr (e.subtypeEquiv he)
  have eq (g:B→ℝ):(∑a,g (p a))=(c:ℝ)*∑b,g b:=by
   rw[←Fintype.sum_fiberwise' p g,mul_sum]
   apply sum_congr rfl
   intro b _
   rw[sum_const,card_univ,nsmul_eq_mul,card b]
  have o7:=eq (fun _=>1)
  simp only[sum_const,card_univ,nsmul_eq_mul,mul_one]at o7
  have hb:0<(Fintype.card B:ℝ):=by
   exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty B from⟨r5⟩)
  rw[eq,o7,mul_assoc,←mul_div_assoc,mul_comm (Fintype.card B:ℝ),
    mul_div_cancel_right₀ _ hb.ne']
variable{α κ:Type*}[Fintype α][DecidableEq α][Fintype κ][DecidableEq κ]
def fH(x:κ↪α)(h:Equiv.Perm α):κ↪α:=x.trans h.toEmbedding
omit [DecidableEq α] [DecidableEq κ]in
lemma jd(x:κ↪α):mq (fH x):=by
 intro X Y
 obtain⟨p,hp⟩:=cf.a3 X Y
 let e:Equiv.Perm (Equiv.Perm α):=
  { toFun := fun h => h.trans p
    invFun:=fun h=>h.trans p.symm
    left_inv:=by intro h;ext;simp
    right_inv:=by intro h;ext;simp}
 refine⟨e,fun h=> ?_⟩
 constructor
 ·intro he
  apply Function.Embedding.ext
  intro i
  change p (fH x h i)=Y i
  rw[he,hp]
 ·intro he
  apply Function.Embedding.ext
  intro i
  apply p.injective
  rw[hp]
  exact congrArg (fun z:κ↪α=>z i) he
end dJ
end
end aa
end
section
namespace aa
section
namespace af
open Finset
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{W:ℕ}
def qb(S:Finset (Equiv.Perm V))(W:ℕ)(g:Equiv.Perm V):Prop:=
 ∃l:List (Equiv.Perm V),(∀a∈l,a∈S)∧l.length≤W∧l.prod=g
def ball(S:Finset (Equiv.Perm V))(W:ℕ):Finset (Equiv.Perm V):=by
 classical
 exact univ.filter (qb S W)
variable{S:Finset (Equiv.Perm V)}{a b:Equiv.Perm V}
@[simp] lemma bl:a∈ball S W↔qb S W a:=by
 classical
 simp[ball]
lemma one_mem(S:Finset (Equiv.Perm V))(W:ℕ):1∈ball S W:=
 bl.mpr ⟨[],by simp⟩
lemma mul_mem{R:ℕ}(ha:a∈ball S W)(hb:b∈ball S R):
  a*b∈ball S (W+R):=by
 obtain⟨u,hu,hU,rfl⟩:=bl.mp ha
 obtain⟨v,hv,hV,rfl⟩:=bl.mp hb
 refine bl.mpr ⟨u++v, ?_, ?_,List.prod_append⟩
 ·intro c hc
  exact(List.mem_append.mp hc).elim (hu c) (hv c)
 ·rw[List.length_append]
  exact Nat.add_le_add hU hV
lemma inv_mem(hs:∀g∈S,g⁻¹∈S)(ha:a∈ball S W):a⁻¹∈ball S W:=by
 obtain⟨u,hu,hU,rfl⟩:=bl.mp ha
 refine bl.mpr ⟨(u.reverse.map fun g=>g⁻¹), ?_,by simpa, ?_⟩
 ·intro c hc
  obtain⟨g,hg,rfl⟩:=List.mem_map.mp hc
  exact hs g (hu g (List.mem_reverse.mp hg))
 ·clear hu hU ha
  induction u with
  | nil=>simp
  | cons x u ih=>
   rw[List.reverse_cons,List.map_append,List.prod_append,ih]
   simp
end
end af
end
section
open Finset aG
namespace af
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{W m:ℕ}
lemma bX(V:Type*)[Fintype V](m:ℕ):
  Fintype.card (aq V m)=(Fintype.card V).descFactorial m:=by
 unfold aq
 rw[Fintype.card_embedding_eq,Fintype.card_fin]
end
end af
end
section
open Finset aG
namespace af
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{W m i s:ℕ}
def bm(S:Finset (Equiv.Perm V))(W:ℕ):ℝ:=
 Real.log (ball S W).card/Real.log (Fintype.card V)
end
end af
end
end aa
namespace aa
section
namespace fI
open Finset aG
noncomputable section
structure aN(V:Type*)[Fintype V][DecidableEq V]where
 w:Equiv.Perm V→ℝ
 a0:∀g,0≤w g
 aT:∑g,w g=1
namespace aN
variable{V:Type*}[Fintype V][DecidableEq V]{p q:aN V}{S:Finset (Equiv.Perm V)}{R T i k:ℕ}{e:ℝ}
def E(p:aN V)(f:Equiv.Perm V→ℝ):ℝ:=∑g,p.w g*f g
def je(V:Type*)[Fintype V][DecidableEq V]:aN V where
 w:=cw _
 a0 _:=inv_nonneg.mpr (Nat.cast_nonneg _)
 aT:=f1
def a1(p:aN V)(S:Finset (Equiv.Perm V))(R:ℕ):Prop:=
 ∀g,p.w g≠0→ g∈af.ball S R
def kN(p:aN V)(k:ℕ)(e:ℝ):Prop:=
 ∀x:aq V k,∀f:aq V k→ℝ,(∀y, |f y| ≤1)→
  |p.E (fun g=>f (aw k g x))-(je V).E (fun g=>f (aw k g x))| ≤e
lemma ext(h:∀g,p.w g=q.w g):p=q:=by
 cases p
 cases q
 congr
 exact funext h
lemma c4(p:aN V)(c:ℝ):p.E (fun _=>c)=c:=by
 rw[E,←sum_mul,p.aT,one_mul]
lemma kO(p:aN V)(f g:Equiv.Perm V→ℝ):
  p.E (fun h=>f h-g h)=p.E f-p.E g:=by
 simp only[E,mul_sub,sum_sub_distrib]
lemma rO(p:aN V)(c:ℝ)(f:Equiv.Perm V→ℝ):
  p.E (fun h=>c*f h)=c*p.E f:=by
 unfold E
 rw[mul_sum]
 exact sum_congr rfl fun h _=>mul_left_comm _ _ _
lemma mr(p:aN V)(f:Equiv.Perm V→ℝ){a:ℝ}
  (hf:∀g, |f g| ≤a): |p.E f| ≤a:=by
 unfold E
 refine(abs_sum_le_sum_abs _ _).trans ?_
 refine le_trans ?_ (p.c4 a).le
 refine sum_le_sum fun g _=> ?_
 rw[abs_mul,abs_of_nonneg (p.a0 g)]
 exact mul_le_mul_of_nonneg_left (hf g) (p.a0 g)
def cn(p q:aN V):aN V where
 w k:=∑h,q.w h*p.w (h⁻¹*k)
 a0 _:=sum_nonneg fun h _=>mul_nonneg (q.a0 h) (p.a0 _)
 aT:=by
  rw[sum_comm]
  have la (h:Equiv.Perm V):∑k,p.w (h⁻¹*k)=1:=
   (Equiv.sum_comp (Equiv.mulLeft h⁻¹) p.w).trans p.aT
  simp only[←mul_sum,la,mul_one,q.aT]
lemma ee(p q:aN V)(f:Equiv.Perm V→ℝ):
  (p.cn q).E f=p.E (fun g=>q.E (fun h=>f (h*g))):=by
 simp only[E,cn,sum_mul,mul_sum]
 rw[sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun g h=>
  p.w g*(q.w h*f (h*g)))]
 refine sum_congr rfl fun h _=> ?_
 symm
 apply Fintype.sum_equiv (Equiv.mulLeft h)
 intro g
 change p.w g*(q.w h*f (h*g))=q.w h*p.w (h⁻¹*(h*g))*f (h*g)
 rw[inv_mul_cancel_left]
 ac_rfl
lemma fJ(p:aN V):(je V).cn p=je V:=by
 apply ext
 intro g
 simp only[cn,je,cw,←sum_mul,p.aT,one_mul]
lemma a1.cn(hp:p.a1 S R)(hq:q.a1 S T):
  (p.cn q).a1 S (R+T):=by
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
lemma kN.cn(hp:p.kN k e)(q:aN V):(p.cn q).kN k e:=by
 intro x f hf
 rw[←fJ q,ee,ee]
 simp only[bh]
 exact hp x (fun y=>q.E (fun h=>f (aw k h y)))
  (fun _=>q.mr _ (fun _=>hf _))
lemma kN.eN(hp:p.kN k e)(hk:i≤k)(hn:k≤Fintype.card V):
  p.kN i e:=by
 intro x f hf
 let r6:Fin i↪Fin k:=
  ⟨fun a=>⟨a.val,Nat.lt_of_lt_of_le a.isLt hk⟩,fun _ _ h=>Fin.ext (congrArg (fun t:Fin k=>t.val) h)⟩
 obtain⟨y⟩:Nonempty (aq V k):=
  Function.Embedding.nonempty_of_card_le (by rw[Fintype.card_fin];exact hn)
 obtain⟨b,hb⟩:=cf.a3 (r6.trans y) x
 let z:=aw k b y
 have he (g:Equiv.Perm V):r6.trans (aw k g z)=aw i g x:=
  Function.Embedding.ext fun a=>congrArg g (hb a)
 have h:=hp z (fun t=>f (r6.trans t)) (fun _=>hf _)
 simpa only[he]using h
end aN
end
end fI
end
section
namespace fI.aN
open Finset aG
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{p q:aN V}{S:Finset (Equiv.Perm V)}{R k:ℕ}{e d:ℝ}
def ar(p:aN V)(x y:aq V k):ℝ:=
 ∑g,if aw k g x=y then p.w g else 0
lemma i7(p:aN V)(x:aq V k)(f:aq V k→ℝ):
  p.E (fun g=>f (aw k g x))=∑y,p.ar x y*f y:=by
 simp only[ar,sum_mul,ite_mul,zero_mul]
 rw[sum_comm]
 simp only[sum_ite_eq,mem_univ,↓reduceIte,E]
lemma lb(x:aq V k)(f:aq V k→ℝ):
  (je V).E (fun g=>f (aw k g x))=
    ∑y,(Fintype.card (aq V k):ℝ)⁻¹*f y:=by
 have hu:=dJ.k9 (dJ.jd x) f
 have hG:(Fintype.card (Equiv.Perm V):ℝ)≠0:=
  Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
 simp only[E,je,cw,←mul_sum]
 change(Fintype.card (Equiv.Perm V):ℝ)⁻¹*
  (∑g,f (dJ.fH x g))=_
 rw[hu,inv_mul_cancel_left₀ hG,div_eq_inv_mul]
lemma kN.qc(hp:p.kN k e)(hd:0≤d)(x:aq V k)
  (f:aq V k→ℝ)(hf:∀y, |f y| ≤d):
  |p.E (fun g=>f (aw k g x))-(je V).E (fun g=>f (aw k g x))| ≤e*d:=by
 rcases hd.eq_or_lt with hd | hd
 ·subst d
  have hz (y):f y=0:=abs_eq_zero.mp (le_antisymm (hf y) (abs_nonneg _))
  simp only[hz,c4,sub_self,abs_zero,mul_zero,le_rfl]
 ·have sX (y): |f y/d| ≤1:=by
   rw[abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul]
   exact hf y
  have h:=hp x (fun y=>f y/d) sX
  simp only[E,←mul_div_assoc,←sum_div,←sub_div,abs_div,abs_of_pos hd]at h
  exact(div_le_iff₀ hd).mp h
lemma kN.q5(hp:p.kN k e)(hq:q.kN k d)(hd:0≤d):
  (p.cn q).kN k (e*d):=by
 intro x f hf
 let c:=∑y,(Fintype.card (aq V k):ℝ)⁻¹*f y
 let F (y:aq V k):=q.E (fun h=>f (aw k h y))
 have hF (y): |F y-c| ≤d:=by
  have h:=hq y f hf
  rw[lb]at h
  exact h
 have h:=hp.qc hd x (fun y=>F y-c) hF
 rw[kO,kO,c4,c4,sub_sub_sub_cancel_right]at h
 rw[←fJ q,ee,ee]
 simp only[bh]
 exact h
def reverse(p:aN V):aN V where
 w g:=p.w g⁻¹
 a0 _:=p.a0 _
 aT:=(Equiv.sum_comp (Equiv.inv _) p.w).trans p.aT
lemma a1.reverse(hp:p.a1 S R)(hs:∀g∈S,g⁻¹∈S):
  p.reverse.a1 S R:=by
 intro g hg
 simpa only[inv_inv]using af.inv_mem hs (hp g⁻¹ hg)
lemma ke(p:aN V)(g:Equiv.Perm V):
  (p.cn p.reverse).w g⁻¹=(p.cn p.reverse).w g:=by
 apply Fintype.sum_equiv (Equiv.mulLeft g)
 intro h
 change p.w h⁻¹*p.w (h⁻¹*g⁻¹)=
  p.w (g*h)⁻¹*p.w ((g*h)⁻¹*g)
 rw[mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,mul_comm]
lemma r7(hp:p.kN k e)(he:0≤e)(hb:p.a1 S R)(l:ℕ):
  ∃q:aN V,q.kN k (e^(l+1))∧q.a1 S ((l+1)*R):=by
 induction l with
 | zero=>
  rw[zero_add,pow_one,one_mul]
  exact⟨p,hp,hb⟩
 | succ l ih=>
  obtain⟨q,hq,ud⟩:=ih
  rw[pow_succ,Nat.succ_mul]
  exact⟨q.cn p,hq.q5 hp he,ud.cn hb⟩
lemma o8(hs:∀g∈S,g⁻¹∈S)(hp:p.kN k e)(he:0≤e)
  (hb:p.a1 S R)(l:ℕ)(hl:1≤l):
  ∃q:aN V,q.kN k (e^l)∧q.a1 S (2*l*R)∧∀g,q.w g⁻¹=q.w g:=by
 have h:=r7 hp he hb (l-1)
 rw[Nat.sub_add_cancel hl]at h
 obtain⟨q,hq,ud⟩:=h
 rw[two_mul,add_mul]
 exact⟨q.cn q.reverse,hq.cn _,ud.cn (ud.reverse hs),ke q⟩
end
end fI.aN
end
section
open fI aG Finset
namespace af
lemma aD{V:Type*}[Fintype V][DecidableEq V]
  {S:Finset (Equiv.Perm V)}{R T:ℕ}(h:R≤T):ball S R⊆ball S T:=by
 intro g hg
 obtain⟨l,hs,hr,he⟩:=bl.mp hg
 exact bl.mpr ⟨l,hs,hr.trans h,he⟩
end af
end
end aa
namespace aa
section
open Finset aG fI fI.aN af
namespace fK
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{W i s:ℕ}{σ p:aN V}
def kP(V:Type*)[Fintype V][DecidableEq V]:aN V where
 w g:=if g=1 then 1 else 0
 a0 _:=by split<;>norm_num
 aT:=by simp
end
end fK
end
section
open Finset aG fI fI.aN
namespace fI.aN
variable{V:Type*}[Fintype V][DecidableEq V]{k:ℕ}{p:aN V}{e:ℝ}
lemma kN.rP(hp:p.kN k e)(x:aq V k)(A:Finset (aq V k)):
  |(∑ g, if aw k g x ∈ A then p.w g else 0) -
    (A.card:ℝ)/Fintype.card (aq V k)| ≤e/2:=by
 let f:=fun y:aq V k=>if y∈A then(1:ℝ)else 0
 have h:=hp x (fun y=>2*f y-1) (by intro y;unfold f;split<;>norm_num)
 have hA:(je V).E (fun g=>f (aw k g x))=
   (A.card:ℝ)/Fintype.card (aq V k):=by
  rw[lb]
  simp only[f,mul_ite,mul_one,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter,
   sum_const,nsmul_eq_mul,div_eq_mul_inv]
 have hB:p.E (fun g=>f (aw k g x))=
   ∑g,if aw k g x∈A then p.w g else 0:=by
  simp only[E,f,mul_ite,mul_one,mul_zero]
 rw[kO,kO,c4,c4,sub_sub_sub_cancel_right,rO,rO,hA,hB,
  ←mul_sub,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]at h
 linarith only[h]
end fI.aN
end
end aa
end
section
namespace aa
section
namespace sY
open Finset aG fI
variable{V:Type*}[Fintype V][DecidableEq V]{k:ℕ}
lemma ld(p:aN V)(x y:aq V k):0≤p.ar x y:=by
 refine sum_nonneg fun g _=> ?_
 split
 ·exact p.a0 _
 ·exact le_rfl
lemma et(p:aN V)(x y:aq V k):
  p.ar x y=p.E (fun g=>if aw k g x=y then(1:ℝ)else 0):=by
 simp only[aN.ar,aN.E,mul_ite,mul_one,mul_zero]
lemma kg(p:aN V)(x y:aq V k):
  p.reverse.ar x y=p.ar y x:=by
 apply Fintype.sum_equiv (Equiv.inv _)
 intro g
 change(if aw k g x=y then p.w g⁻¹ else 0)=
  (if aw k g⁻¹ y=x then p.w g⁻¹ else 0)
 have he:aw k g x=y↔aw k g⁻¹ y=x:=by
  constructor
  ·intro h
   rw[←h,←bh,inv_mul_cancel,bV]
  ·intro h
   rw[←h,←bh,mul_inv_cancel,bV]
 simp only[he]
end sY
end
end aa
namespace aa
section
namespace aS
open Finset af aG
noncomputable section
variable{L:ℝ}{a b W R c:ℕ}
lemma two_le(n:ℕ)(hL:100000000≤Real.log n):2≤n:=by
 by_contra! h
 have hu:(n:ℝ)≤1:=by exact_mod_cast(by omega:n≤1)
 linarith only[hL,Real.log_nonpos (Nat.cast_nonneg n) hu]
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}
lemma kh(S:Finset (Equiv.Perm V))(hr:W≤R):
  Real.log (ball S W).card≤Real.log (ball S R).card:=
 Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,af.one_mem S W⟩))
  (Nat.cast_le.mpr (card_le_card (aD hr)))
lemma mv(S:Finset (Equiv.Perm V))(hL:100000000≤Real.log (Fintype.card V))
  (hr:W≤R):bm S W≤bm S R:=
 div_le_div_of_nonneg_right (kh S hr) (by linarith only[hL])
end
end aS
end
end aa
namespace aa
section
namespace aS
open af Real
lemma qd{n:ℕ}(hL:100000000≤log n):0<(n:ℝ):=by
 by_contra! h
 linarith only[hL,log_nonpos (Nat.cast_nonneg n) (h.trans zero_le_one)]
lemma cU (n : ℕ) (hL : 100000000 ≤ Real.log n) :
  4*(⌈Real.log n^4⌉₊:ℝ)≤5*Real.log n^4∧
  5*Real.log n^4≤(n:ℝ)^((1:ℝ)/10000)∧
  19*Real.log (Real.log n)≤(9/10:ℝ)*Real.log n:=by
 have hn:=qd hL
 let L:=log n
 change 100000000≤L at hL
 have vv:0<L:=by linarith only[hL]
 refine⟨?_,?_,?_⟩
 ·change 4*(⌈L^4⌉₊:ℝ)≤5*L^4
  linarith only[Nat.ceil_lt_add_one (show 0≤L^4 by positivity),
   pow_le_pow_left₀ (by norm_num) hL 4]
 ·rw[rpow_def_of_pos hn]
  change 5*L^4≤exp (L*(1/10000))
  have hs:5*(120000:ℝ)^12≤L^8:=
   (by norm_num:5*(120000:ℝ)^12≤(100000000:ℝ)^8).trans
     (pow_le_pow_left₀ (by norm_num) hL 8)
  calc
   _=(5*(120000:ℝ)^12)*L^4/(120000:ℝ)^12:=by ring
   _≤L^8*L^4/(120000:ℝ)^12:=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
          (by norm_num)
   _=(L/120000)^12:=by ring
   _≤exp (L/120000)^12:=
    pow_le_pow_left₀ (by positivity)
          (by linarith only[add_one_le_exp (L/120000)]) 12
   _=_:=by rw[←exp_nat_mul];congr 1;push_cast;ring
 ·change 19*log L≤9/10*L
  have hh:=log_le_sub_one_of_pos (show 0<L/100 by positivity)
  rw[log_div vv.ne' (by norm_num)]at hh
  linarith only[hL,hh,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<100)]
end aS
end
section
namespace aS
open Finset af aG
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]
def eO(S:Finset (Equiv.Perm V)):Prop:=
 ∀p q:aq V 9,∃g∈Subgroup.closure (S:Set (Equiv.Perm V)),
  ∀i,g (p i)=q i
end
end aS
end
end aa
end
section
namespace aa
namespace aS
open af aG fI fI.aN Finset
def vw{V:Type*}[Fintype V][DecidableEq V]
  (S:Finset (Equiv.Perm V))(W k:ℕ):Prop:=
 ∃p:aN V,p.a1 S W∧∀x y:aq V k,
  1/(2*(Fintype.card (aq V k):ℝ))≤p.ar x y
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{W k:ℕ}
lemma kQ(p:aN V)(hn:k≤Fintype.card V)
  (hp:∀x y:aq V k,
    1/(2*(Fintype.card (aq V k):ℝ))≤p.ar x y)
  (x:aq V k)(f:aq V k→ℝ)(hf:∀y, |f y| ≤1):
  |p.E (fun g=>f (aw k g x))-(je V).E (fun g=>f (aw k g x))/2| ≤
   1/2:=by
 let M:ℝ:=Fintype.card (aq V k)
 let c:=1/(2*M)
 have hM:0<M:=by
  unfold M
  rw[bX]
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
 have hc:(∑_y:aq V k,c)=1/2:=by
  rw[sum_const,card_univ,nsmul_eq_mul]
  change M*(1/(2*M))=1/2
  field_simp
 have r8:∑y,p.ar x y=1:=by
  have h:=p.i7 x (fun _=>1)
  simp only[c4,mul_one]at h
  exact h.symm
 have hu:(je V).E (fun g=>f (aw k g x))/2=∑y,c*f y:=by
  rw[lb,sum_div]
  refine sum_congr rfl fun y _=> ?_
  change M⁻¹*f y/2=(1/(2*M))*f y
  ring
 rw[i7,hu,←sum_sub_distrib]
 refine(abs_sum_le_sum_abs _ _).trans ?_
 calc
  _≤∑y,(p.ar x y-c):=by
   refine sum_le_sum fun y _=> ?_
   have u5:0≤p.ar x y-c:=sub_nonneg.mpr (hp x y)
   rw[←sub_mul,abs_mul,abs_of_nonneg u5]
   exact mul_le_of_le_one_right u5 (hf y)
  _=_:=by rw[sum_sub_distrib,r8,hc];norm_num
lemma kR(p:aN V)(hn:k≤Fintype.card V)
  (hp:∀x y:aq V k,1/(2*(Fintype.card (aq V k):ℝ))≤p.ar x y):
  (p.cn p).kN k (1/2):=by
 have he:p.kN k 1:=by
  intro x f hf
  have hr:=abs_le.mp (kQ p hn hp x f hf)
  have hu:=abs_le.mp ((je V).mr (fun g=>f (aw k g x)) (fun _=>hf _))
  exact abs_le.mpr ⟨by linarith only[hr.1,hu.2],by linarith only[hr.2,hu.1]⟩
 intro x f hf
 let c:=(∑y,(Fintype.card (aq V k):ℝ)⁻¹*f y)/2
 let F (y:aq V k):=p.E (fun g=>f (aw k g y))
 have hF (y): |F y-c| ≤1/2:=by
  have h:=kQ p hn hp y f hf
  rw[lb]at h
  exact h
 have hh:=he.qc (by norm_num:(0:ℝ)≤1/2) x (fun y=>F y-c) hF
 rw[kO,kO,c4,c4,sub_sub_sub_cancel_right,one_mul]at hh
 rw[←fJ p,ee,ee]
 simp only[bh]
 exact hh
end aS
end aa
namespace aa
namespace aS
open af aG fI Finset
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{k:ℕ}
lemma fL (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : aq V k) (g : Equiv.Perm V)
  (hg:g∈Subgroup.closure (S:Set (Equiv.Perm V))):
  ∃b∈ball S (Fintype.card (aq V k)),aw k b x=aw k g x:=by
 let N:=Fintype.card (aq V k)
 let C (r:ℕ):=(ball S r).image fun b=>aw k b x
 have hx (r:ℕ):x∈C r:=mem_image.mpr ⟨1,one_mem S r,bV k x⟩
 have cq:∃r<N,C (r+1)⊆C r:=by
  by_contra! h
  have bI (r:ℕ) (hr:r≤N):r<(C r).card:=by
   induction r with
   | zero=>exact card_pos.mpr ⟨x,hx 0⟩
   | succ r ih=>
    have r9:(C r).card<(C (r+1)).card:=
          card_lt_card ⟨image_mono _ (aD (Nat.le_succ _)),h r hr⟩
    exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hr)) r9
  exact(bI N le_rfl).not_ge (card_le_univ _)
 obtain⟨r,hr,q9⟩:=cq
 have rQ (a:Equiv.Perm V) (ha:a∈S) (z:aq V k) (hz:z∈C r):
   aw k a z∈C r:=by
  obtain⟨b,hb,rfl⟩:=mem_image.mp hz
  have nX:a∈ball S 1:=bl.mpr ⟨[a],by simp[ha]⟩
  apply q9
  refine mem_image.mpr ⟨a*b,?_,bh _ _ _ _⟩
  rw[Nat.add_comm]
  exact af.mul_mem nX hb
 have sa:∀z,z∈C r↔aw k g z∈C r:=by
  refine Subgroup.closure_induction
   (p:=fun a _=>∀z,z∈C r↔aw k a z∈C r) ?_ ?_ ?_ ?_ hg
  ·intro a ha z
   refine⟨rQ a ha z,fun hz=> ?_⟩
   simpa only[←bh,inv_mul_cancel,bV]using rQ a⁻¹ (hs a ha) _ hz
  ·intro z
   rw[bV]
  ·intro a b _ _ aj an z
   rw[bh]
   exact(an z).trans (aj _)
  ·intro a _ aj z
   simpa only[←bh,mul_inv_cancel,bV]using(aj (aw k a⁻¹ z)).symm
 obtain⟨b,hb,he⟩:=mem_image.mp ((sa x).mp (hx r))
 exact⟨b,aD hr.le hb,he⟩
lemma ef(hs:∀g∈S,g⁻¹∈S)(hn:9≤Fintype.card V)(h:eO S)
  (hk:k≤9)(x y:aq V k):
  ∃b∈ball S (Fintype.card (aq V k)),aw k b x=y:=by
 obtain⟨z⟩:Nonempty (aq V 9):=
  Function.Embedding.nonempty_of_card_le (by rw[Fintype.card_fin];exact hn)
 let i:Fin k↪Fin 9:=Fin.castLEEmb hk
 obtain⟨a,ha⟩:=cf.a3 (i.trans z) x
 obtain⟨b,hb⟩:=cf.a3 (i.trans z) y
 obtain⟨g,hg,he⟩:=h (aw 9 a z) (aw 9 b z)
 obtain⟨c,hc,eP⟩:=fL hs x g hg
 refine⟨c,hc,eP.trans (Function.Embedding.ext fun j=> ?_)⟩
 change g (x j)=y j
 rw[←ha j,←hb j]
 exact he (i j)
lemma mw (R : ℕ) [Nonempty (aq V k)]
  (ht:∀x y:aq V k,∃b∈ball S R,aw k b x=y):
  ∃q:aN V,q.a1 S R∧∀x y:aq V k,
   1/(Fintype.card (aq V k):ℝ)^2≤q.ar x y:=by
 choose f iI ur using ht
 let B:=(univ:Finset (aq V k×aq V k)).image fun z=>f z.1 z.2
 have hf (x y:aq V k):f x y∈B:=mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
 have hc:0<B.card:=by
  obtain⟨x⟩:Nonempty (aq V k):=inferInstance
  exact card_pos.mpr ⟨_,hf x x⟩
 have hu:B.card≤Fintype.card (aq V k)^2:=by
  refine card_image_le.trans ?_
  rw[card_univ,Fintype.card_prod,pow_two]
 let q:aN V:=
  { w := fun g => if g ∈ B then (B.card : ℝ)⁻¹ else 0
    a0:=fun g=>by split<;>positivity
    aT := by
     rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity)]}
 refine⟨q,?_,?_⟩
 ·intro g hg
  have nZ:g∈B:=by by_contra h;simp[q,h]at hg
  obtain⟨z,_,rfl⟩:=mem_image.mp nZ
  exact iI _ _
 ·intro x y
  unfold aN.ar
  refine le_trans ?_ (single_le_sum (f:=fun g=>if aw k g x=y then q.w g else 0)
   (fun g _=>ite_nonneg (q.a0 g) le_rfl) (mem_univ (f x y)))
  rw[if_pos (ur x y)]
  change _≤ if f x y∈B then(B.card:ℝ)⁻¹ else 0
  rw[if_pos (hf x y),←one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)
lemma o9(p:aN V)(x:aq V k):
  ∑y,p.ar x y=1:=by
 simpa only[aN.c4,mul_one]using(p.i7 x (fun _=>1)).symm
lemma mx(p q:aN V)(x y:aq V k):
  (p.cn q.reverse).ar x y=∑z,p.ar x z*q.ar y z:=by
 have h (z:aq V k):
   q.reverse.E (fun g=>if aw k g z=y then(1:ℝ)else 0)=q.ar y z:=
  (sY.et q.reverse z y).symm.trans (sY.kg q z y)
 rw[sY.et,aN.ee]
 simp only[bh,h]
 exact p.i7 x (q.ar y)
lemma qe{X:Type*}[Fintype X][Nonempty X]
  (p q:X→ℝ)(hp:∑z,p z=1)(hq:∑z,q z=1)
  (j:ℕ)(hj:j≤Fintype.card X)
  (c5:∀z,(j:ℝ)/(2*(Fintype.card X:ℝ)^2)≤p z)
  (eQ:∀z,1/(Fintype.card X:ℝ)^2≤q z):
  ((j:ℝ)+1)/(2*(Fintype.card X:ℝ)^2)≤∑z,p z*q z:=by
 let N:=(Fintype.card X:ℝ)
 let a:=(j:ℝ)/(2*N^2)
 have hn:0<N:=Nat.cast_pos.mpr Fintype.card_pos
 have lf:(j:ℝ)≤N:=Nat.cast_le.mpr hj
 have qf:1/2≤1-N*a:=by
  unfold a
  field_simp
  linarith only[lf]
 calc
  _=(1/2)*(1/N^2)+a:=by unfold a N;ring
  _≤(1-N*a)*(1/N^2)+a:=
   add_le_add (mul_le_mul_of_nonneg_right qf (by positivity)) le_rfl
  _=∑z,((p z-a)*(1/N^2)+a*q z):=by
   rw[sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,hp,hq,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  _≤_:=by
   refine sum_le_sum fun z _=> ?_
   have h:=mul_le_mul_of_nonneg_left (eQ z) (sub_nonneg.mpr (c5 z))
   exact(add_le_add h (le_refl (a*q z))).trans_eq (by unfold a N;ring)
lemma jf[Nonempty (aq V k)](hs:∀g∈S,g⁻¹∈S)
  {R:ℕ}(q:aN V)(jg:q.a1 S R)
  (hq:∀x y:aq V k,1/(Fintype.card (aq V k):ℝ)^2≤q.ar x y)
  (j:ℕ)(hj:j≤Fintype.card (aq V k)):
  ∃p:aN V,p.a1 S (j*R)∧∀x y:aq V k,
   (j:ℝ)/(2*(Fintype.card (aq V k):ℝ)^2)≤p.ar x y:=by
 induction j with
 | zero=>
  refine⟨fK.kP V,?_,?_⟩
  ·intro g hg
   have h:g=1:=by by_contra h;simp[fK.kP,h]at hg
   rw[h]
   exact one_mem _ _
  ·intro x y
   rw[Nat.cast_zero,zero_div]
   exact sY.ld _ x y
 | succ j ih=>
  have rR:=Nat.le_of_succ_le hj
  obtain⟨p,hp,c5⟩:=ih rR
  rw[Nat.succ_mul]
  refine⟨p.cn q.reverse,hp.cn (jg.reverse hs),fun x y=> ?_⟩
  rw[mx,Nat.cast_succ]
  exact qe _ _ (o9 p x) (o9 q y) j rR (c5 x) (hq y)
lemma ra(hs:∀g∈S,g⁻¹∈S)(hn:9≤Fintype.card V):
  eO S→∃p:aN V,p.a1 S ((Fintype.card V)^30)∧∀x y:aq V 6,
   1/(2*(Fintype.card (aq V 6):ℝ))≤p.ar x y:=by
 intro h
 let N:=Fintype.card (aq V 6)
 let:Nonempty (aq V 6):=
  Function.Embedding.nonempty_of_card_le (by rw[Fintype.card_fin];omega)
 have hN:N≤(Fintype.card V)^6:=by
  have hu:=Fintype.card_le_of_injective (fun x:aq V 6=>(x:Fin 6→V))
   (fun _ _ h=>Function.Embedding.ext (congrFun h))
  rwa[Fintype.card_fun,Fintype.card_fin]at hu
 obtain⟨q,hq,eQ⟩:=mw N (ef hs hn h (by decide:6≤9))
 obtain⟨p,hp,c5⟩:=jf hs q hq eQ N le_rfl
 have hr:N*N≤(Fintype.card V)^30:=by
  refine(Nat.mul_le_mul hN hN).trans ?_
  rw[←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)
 refine⟨p,fun g hg=>aD hr (hp g hg),fun x y=> ?_⟩
 refine le_of_eq_of_le ?_ (c5 x y)
 have b7:0<(Fintype.card (aq V 6):ℝ):=Nat.cast_pos.mpr Fintype.card_pos
 unfold N
 field_simp
end aS
end aa
namespace aa
section
namespace bs
open Finset Equiv
variable{V:Type*}[Fintype V][DecidableEq V]
def bE(a b:Perm V):=a*b*a⁻¹*b⁻¹
def cV(a:Perm V)(x:V):Finset V:={a x,a⁻¹ x}
def kS(a b:Perm V):Finset V:=
 (a.support∩b.support).filter fun x=>
   Disjoint (cV a x) b.support∧Disjoint (cV b x) a.support
def cS(a:Perm V)(N:Finset V):=a.support.filter fun x=>x∈N∧a x∈N
end bs
end
section
namespace bs
open Finset Equiv
variable{V:Type*}{a b:Perm V}{x:V}
lemma my(a:Perm V)(x:V):a (a⁻¹ x)=x:=a.apply_symm_apply x
lemma sZ(a:Perm V)(x:V):a⁻¹ (a x)=x:=a.symm_apply_apply x
variable[Fintype V][DecidableEq V]
lemma f2(h:x∉a.support):a⁻¹ x=x:=by
 apply a.injective
 rw[my,Perm.notMem_support.mp h]
lemma inv_mem(h:x∈a.support):a⁻¹ x∈a.support:=by
 rw[←Perm.apply_mem_support (f:=a),my]
 exact h
lemma ki(a b:Perm V):
  let I:=a.support∩b.support
  (bE a b).support⊆I∪I.image a∪I.image b:=by
 intro I x hx
 have hm:=Perm.mem_support.mp hx
 change a (b (a⁻¹ (b⁻¹ x)))≠x at hm
 by_cases ha:x∈a.support
 ·by_cases hb:x∈b.support
  ·exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_inter.mpr ⟨ha,hb⟩))))
  ·have h':a⁻¹ x∈b.support:=by
    by_contra hn
    exact hm (by rw[f2 hb,Perm.notMem_support.mp hn,my])
   exact mem_union.mpr (.inl (mem_union.mpr (.inr
    (mem_image.mpr ⟨_,mem_inter.mpr ⟨inv_mem ha,h'⟩,my _ _⟩))))
 ·have h':b⁻¹ x∈a.support:=by
   by_contra hn
   exact hm (by rw[f2 hn,my,Perm.notMem_support.mp ha])
  have hb:x∈b.support:=by
   by_contra hn
   rw[f2 hn]at h'
   exact ha h'
  exact mem_union.mpr (.inr
   (mem_image.mpr ⟨_,mem_inter.mpr ⟨h',inv_mem hb⟩,my _ _⟩))
lemma pa(a b:Perm V):
  let I:=a.support∩b.support
  (cS a b.support).card≤(I∩I.image a).card:=by
 intro I
 rw[←card_image_of_injective (cS a b.support) a.injective]
 apply card_le_card
 intro y hy
 obtain⟨x,hx,rfl⟩:=mem_image.mp hy
 obtain⟨ha,hb,i8⟩:=mem_filter.mp hx
 exact mem_inter.mpr ⟨mem_inter.mpr ⟨Perm.apply_mem_support.mpr ha,i8⟩,
  mem_image.mpr ⟨x,mem_inter.mpr ⟨ha,hb⟩,rfl⟩⟩
lemma ib(a b:Perm V):
  let I:=a.support∩b.support
  (bE a b).support.card+(cS a b.support).card+(cS b a.support).card≤
    3*I.card:=by
 intro I
 have ha:=pa a b
 have hb:=pa b a
 dsimp only at ha hb
 rw[inter_comm b.support a.support]at hb
 have aj:=card_union_add_card_inter I (I.image a)
 have an:=card_union_add_card_inter (I∪I.image a) (I.image b)
 rw[card_image_of_injective I a.injective]at aj
 rw[card_image_of_injective I b.injective]at an
 have i8:(cS b a.support).card≤((I∪I.image a)∩I.image b).card:=
  hb.trans (card_le_card (inter_subset_inter (subset_union_left) (Subset.refl _)))
 have hs:=card_le_card (ki a b)
 change(cS a b.support).card≤(I∩I.image a).card at ha
 change(bE a b).support.card≤(I∪I.image a∪I.image b).card at hs
 omega
lemma a5(h:x∈kS a b):
  x∈a.support∧x∈b.support∧a x∉b.support∧a⁻¹ x∉b.support∧
   b x∉a.support∧b⁻¹ x∉a.support:=by
 obtain⟨hi,aj,an⟩:=mem_filter.mp h
 obtain⟨ha,hb⟩:=mem_inter.mp hi
 exact⟨ha,hb,disjoint_left.mp aj (by simp[cV]),disjoint_left.mp aj (by simp[cV]),
  disjoint_left.mp an (by simp[cV]),disjoint_left.mp an (by simp[cV])⟩
lemma bT (h:x∈kS a b):
  bE a b x=a x∧bE a b (a x)=b x∧bE a b (b x)=x:=by
 obtain⟨_,_,ha,nX,hb,i8⟩:=a5 h
 simp only[bE,Perm.mul_apply]
 refine⟨?_,?_,?_⟩
 ·rw[f2 i8,my]
 ·rw[f2 ha,sZ,Perm.notMem_support.mp hb]
 ·rw[sZ,Perm.notMem_support.mp nX,my]
def i9(a b:Perm V):=
 kS a b∪(kS a b).image a∪(kS a b).image b
lemma f3(a b:Perm V):(i9 a b).card=3*(kS a b).card:=by
 have aj:Disjoint (kS a b) ((kS a b).image a):=by
  refine disjoint_left.mpr fun y hy dg=> ?_
  obtain⟨x,hx,rfl⟩:=mem_image.mp dg
  exact(a5 hx).2.2.1 (a5 hy).2.1
 have an:Disjoint (kS a b∪(kS a b).image a) ((kS a b).image b):=by
  refine disjoint_left.mpr fun y hy dg=> ?_
  obtain⟨x,hx,rfl⟩:=mem_image.mp dg
  apply(a5 hx).2.2.2.2.1
  rcases mem_union.mp hy with h | h
  ·exact(a5 h).1
  ·obtain⟨z,hz,he⟩:=mem_image.mp h
   rw[←he]
   exact Perm.apply_mem_support.mpr (a5 hz).1
 rw[i9,card_union_of_disjoint an,card_union_of_disjoint aj,
  card_image_of_injective _ a.injective,card_image_of_injective _ b.injective]
 omega
lemma f4(a b:Perm V):i9 a b⊆(bE a b).support:=by
 intro y hy
 rw[Perm.mem_support]
 rcases mem_union.mp hy with h | h
 ·rcases mem_union.mp h with h | h
  ·rw[(bT h).1]
   exact Perm.mem_support.mp (a5 h).1
  ·obtain⟨x,hx,rfl⟩:=mem_image.mp h
   rw[(bT hx).2.1]
   intro he
   apply(a5 hx).2.2.1
   rw[←he]
   exact Perm.apply_mem_support.mpr (a5 hx).2.1
 ·obtain⟨x,hx,rfl⟩:=mem_image.mp h
  rw[(bT hx).2.2]
  exact(Perm.mem_support.mp (a5 hx).2.1).symm
lemma kj(a b:Perm V):
  Disjoint ((bE a b)^3).support (i9 a b):=by
 refine disjoint_right.mpr fun y hy=>Perm.notMem_support.mpr ?_
 rw[pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply]
 rcases mem_union.mp hy with h | h
 ·rcases mem_union.mp h with h | h
  ·obtain⟨aj,an,bc⟩:=bT h
   rw[aj,an,bc]
  ·obtain⟨x,hx,rfl⟩:=mem_image.mp h
   obtain⟨aj,an,bc⟩:=bT hx
   rw[an,bc,aj]
 ·obtain⟨x,hx,rfl⟩:=mem_image.mp h
  obtain⟨aj,an,bc⟩:=bT hx
  rw[bc,aj,an]
lemma n0(a b:Perm V):
  ((bE a b)^3).support.card + (cS a b.support).card + (cS b a.support).card +
    3*(kS a b).card≤3*(a.support∩b.support).card:=by
 have h:=card_le_card (union_subset (Perm.support_pow_le (bE a b) 3) (f4 a b))
 rw[card_union_of_disjoint (kj a b),f3]at h
 have hb:=ib a b
 dsimp only at hb
 omega
lemma lg(a b:Perm V)(h:(a.support∩b.support).card=1):
  (bE a b).IsThreeCycle:=by
 obtain⟨x,hx⟩:=card_eq_one.mp h
 have hi:x∈a.support∩b.support:=by rw[hx];simp
 obtain⟨ha,hb⟩:=mem_inter.mp hi
 have only(y:V) (vz:y∈a.support) (vA:y∈b.support):y=x:=
  mem_singleton.mp (hx▸(show y∈a.support∩b.support from mem_inter.mpr ⟨vz,vA⟩))
 have vB:x∈kS a b:=by
  refine mem_filter.mpr ⟨hi,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  ·intro y hy h'
   rcases mem_insert.mp hy with rfl | dg
   ·exact Perm.mem_support.mp ha (only _ (Perm.apply_mem_support.mpr ha) h')
   ·obtain rfl:=mem_singleton.mp dg
    have aP:x∈a⁻¹.support:=by rwa[Perm.support_inv]
    exact Perm.mem_support.mp aP (only _ (inv_mem ha) h')
  ·intro y hy h'
   rcases mem_insert.mp hy with rfl | dg
   ·exact Perm.mem_support.mp hb (only _ h' (Perm.apply_mem_support.mpr hb))
   ·obtain rfl:=mem_singleton.mp dg
    have aP:x∈b⁻¹.support:=by rwa[Perm.support_inv]
    exact Perm.mem_support.mp aP (only _ h' (inv_mem hb))
 apply card_support_eq_three_iff.mp
 have ht:=card_le_card (f4 a b)
 rw[f3]at ht
 have hp:=card_pos.mpr (show(kS a b).Nonempty from⟨x,vB⟩)
 have hc:=ib a b
 dsimp only at hc
 omega
end bs
end
section
namespace bs
open Finset Equiv
variable{V:Type*}{a b:Perm V}{x y:V}
lemma kT (f5:x≠y)(h:a x=y)(h':a y=x):a^3≠1:=by
 intro he
 have hh:=congrArg (fun c:Perm V=>c x) he
 change(a^3) x=x at hh
 rw[pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply,h,h',h]at hh
 exact f5 hh.symm
lemma gK{p:Perm V}{u v:V}(hp:p u=v):p⁻¹ v=u:=by
 rw[←hp]
 exact p.symm_apply_apply u
lemma cD{p:Perm V}{u v:V}(hx:p u=x)
  (ha:a u=v)(hy:p v=y):(p*a*p⁻¹) x=y:=by
 change p (a (p⁻¹ x))=y
 rw[gK hx,ha,hy]
lemma eg{p q r:V}
  (hb:b p=x)(ha:a q=p)(i8:b q=r)(nX:a r=y):
  bE a b x=y:=by
 change a (b (a⁻¹ (b⁻¹ x)))=y
 rw[gK hb,gK ha,i8,nX]
variable[DecidableEq V]
lemma pb(u v s t:V):({u,v,s,t}:Finset V).card≤4:=by
 have aj:=card_insert_le u ({v,s,t}:Finset V)
 have an:=card_insert_le v ({s,t}:Finset V)
 have bc:=card_insert_le s ({t}:Finset V)
 rw[card_singleton]at bc
 omega
lemma qg{p u:V}(qa:a p=x)(rS:a x=y)
  (ue:a u=u)(vC:x≠p)(vD:y≠p)(eu:x≠y)
  (vE:x≠u)(vF:y≠u):
  ∃(A:Finset V) (g:Perm V),A.card≤4∧
   ∀h:Perm V,(∀z∈A,h z=g z)→(bE a (h*a*h⁻¹))^3≠1:=by
 refine⟨{p,x,y,u},swap p u,pb _ _ _ _,?_⟩
 intro h hh
 have hp:h p=u:=(hh p (by simp)).trans (swap_apply_left _ _)
 have hu:h u=p:=(hh u (by simp)).trans (swap_apply_right _ _)
 have hx:h x=x:=(hh x (by simp)).trans (swap_apply_of_ne_of_ne vC vE)
 have hy:h y=y:=(hh y (by simp)).trans (swap_apply_of_ne_of_ne vD vF)
 have uf:=cD hp qa hx
 have s0:=cD hx rS hy
 have vG:=cD hu ue hu
 exact kT eu (eg uf ue uf rS) (eg s0 qa vG qa)
lemma py{u v p q:V}(ue:a u=x)(rS:a x=u)
  (u6:a y=v)(qa:a p=p)(uu:a q=q)
  (u7:u≠x)(sR:u≠y)(mz:u≠v)(eu:x≠y)
  (vH:x≠v)(vI:y≠v)(vJ:p≠u)(s3:p≠x)(rb:p≠y)
  (s4:q≠u)(uv:q≠x)(sb:q≠y)(uw:q≠p):
  ∃(A:Finset V) (g:Perm V),A.card≤4∧
   ∀h:Perm V,(∀z∈A,h z=g z)→(bE a (h*a*h⁻¹))^3≠1:=by
 let g:Perm V:=swap q v*swap p u*swap u x*swap x y
 refine⟨{u,x,p,q},g,pb _ _ _ _,?_⟩
 intro h hh
 have hu:h u=x:=by
  rw[hh u (by simp)]
  simp only[g,Perm.mul_apply,swap_apply_of_ne_of_ne u7 sR,swap_apply_left,
   swap_apply_of_ne_of_ne s3.symm u7.symm,swap_apply_of_ne_of_ne uv.symm vH]
 have hx:h x=y:=by
  rw[hh x (by simp)]
  simp only[g,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne sR.symm eu.symm,
   swap_apply_of_ne_of_ne rb.symm sR.symm,swap_apply_of_ne_of_ne sb.symm vI]
 have hp:h p=u:=by
  rw[hh p (by simp)]
  simp only[g,Perm.mul_apply,swap_apply_of_ne_of_ne s3 rb,swap_apply_of_ne_of_ne vJ s3,
   swap_apply_left,swap_apply_of_ne_of_ne s4.symm mz]
 have hq:h q=v:=by
  rw[hh q (by simp)]
  simp only[g,Perm.mul_apply,swap_apply_of_ne_of_ne uv sb,swap_apply_of_ne_of_ne s4 uv,
   swap_apply_of_ne_of_ne uw s4,swap_apply_left]
 have uf:=cD hp qa hp
 have vK:=cD hq uu hq
 have s0:=cD hu ue hx
 have vL:=cD hx rS hu
 exact kT mz (eg uf rS s0 u6) (eg vK u6 vL rS)
lemma b8[Fintype V]{u x:V}(hu:u∉a.support)
  (hx:x∈a.support):u≠x:=by
 intro he
 exact hu (he.symm▸hx)
lemma jh[Fintype V](a:Perm V)(hm:4<a.support.card)
  (hn:100*a.support.card≤51*Fintype.card V):
  ∃(A:Finset V) (g:Perm V),A.card≤4∧
   ∀h:Perm V,(∀x∈A,h x=g x)→(bE a (h*a*h⁻¹))^3≠1:=by
 have hc:1<(univ\a.support).card:=by
  rw[card_sdiff_of_subset (subset_univ _),card_univ]
  omega
 obtain⟨p,hp,q,hq,vM⟩:=one_lt_card.mp hc
 have c5:=(mem_sdiff.mp hp).2
 have eQ:=(mem_sdiff.mp hq).2
 have qa:=Perm.notMem_support.mp c5
 have uu:=Perm.notMem_support.mp eQ
 by_cases rd:∀z,a (a z)=z
 ·obtain⟨u,hu⟩:=card_pos.mp (show 0<a.support.card by omega)
  have hx:=Perm.apply_mem_support.mpr hu
  have se:0<(a.support\{u,a u}).card:=by
   rw[card_sdiff]
   have ht:(({u,a u}:Finset V)∩a.support).card≤({u,a u}:Finset V).card:=
    card_le_card inter_subset_left
   have hz:=card_insert_le u ({a u}:Finset V)
   rw[card_singleton]at hz
   omega
  obtain⟨y,hy⟩:=card_pos.mp se
  obtain⟨dg,hd⟩:=mem_sdiff.mp hy
  have sR:u≠y:=fun h=>hd (by simp[h])
  have eu:a u≠y:=fun h=>hd (by simp[h])
  have mz:u≠a y:=by
   intro h
   exact eu ((congrArg a h).trans (rd y))
  exact py (a:=a) (x:=a u) (v:=a y) rfl (rd u) rfl qa uu
   (Perm.mem_support.mp hu).symm sR mz eu
   (fun h=>sR (a.injective h)) (Perm.mem_support.mp dg).symm
   (b8 c5 hu) (b8 c5 hx) (b8 c5 dg)
   (b8 eQ hu) (b8 eQ hx) (b8 eQ dg) vM.symm
 ·push Not at rd
  obtain⟨z,hz⟩:=rd
  have rT:a z≠z:=fun e=>hz (by rw[e,e])
  have eu:a z≠a (a z):=fun e=>rT (a.injective e).symm
  have hx:=Perm.mem_support.mpr eu.symm
  exact qg (a:=a) (p:=z) (y:=a (a z)) rfl rfl qa rT hz eu (b8 c5 hx).symm
   (b8 c5 (Perm.apply_mem_support.mpr hx)).symm
end bs
end
section
namespace bs
open Finset Equiv af
variable{V:Type*}[Fintype V][DecidableEq V]
lemma ds (a h:Perm V)(x:V):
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
lemma pz(a h:Perm V):
  (cS (h*a*h⁻¹) a.support).card=
    (a.support.filter (fun x=>h x∈a.support∧h (a x)∈a.support)).card:=by
 let U:=a.support.filter (fun x=>h x∈a.support∧h (a x)∈a.support)
 have he:cS (h*a*h⁻¹) a.support=U.image h:=by
  ext x
  obtain⟨z,rfl⟩:=h.surjective x
  rw[h.injective.mem_finset_image]
  have hh:h⁻¹ (h z)=z:=h.symm_apply_apply z
  unfold cS U
  rw[mem_filter,mem_filter,ds,Perm.mul_apply,Perm.mul_apply,hh]
 rw[he,card_image_of_injective _ h.injective]
lemma sf(a h:Perm V)(x z:V)
  (hx:x∈a.support)(hz:z∈a.support)(he:h⁻¹ x=z)
  (aj:∀y∈cV a x,h⁻¹ y∉a.support)
  (an:∀y∈cV a z,h y∉a.support):x∈kS a (h*a*h⁻¹):=by
 refine mem_filter.mpr ⟨mem_inter.mpr ⟨hx,(ds a h x).mpr (he.symm▸hz)⟩,
  disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
 ·intro y hy dg
  exact aj y hy ((ds a h y).mp dg)
 ·intro y hy
  rcases mem_insert.mp hy with rfl | dg
  ·rw[Perm.mul_apply,Perm.mul_apply,he]
   exact an (a z) (by simp[cV])
  ·obtain rfl:=mem_singleton.mp dg
   rw[mul_inv_rev,mul_inv_rev,inv_inv,Perm.mul_apply,Perm.mul_apply,he]
   exact an (a⁻¹ z) (by simp[cV])
lemma kU{S:Finset (Perm V)}{W R:ℕ}{a h:Perm V}
  (hs:∀g∈S,g⁻¹∈S)(ha:a∈ball S W)(hh:h∈ball S R):
  bE a (h*a*h⁻¹)∈ball S (12*(W+R))∧(bE a (h*a*h⁻¹))^3∈ball S (12*(W+R)):=by
 have hb:=af.mul_mem (af.mul_mem hh ha) (af.inv_mem hs hh)
 have hc:bE a (h*a*h⁻¹)∈ball S (4*(W+R)):=by
  have hw:=af.mul_mem (af.mul_mem (af.mul_mem ha hb)
   (af.inv_mem hs ha)) (af.inv_mem hs hb)
  exact aD (by omega:W+(R+W+R)+W+(R+W+R)≤4*(W+R)) hw
 refine⟨aD (by omega:4*(W+R)≤12*(W+R)) hc,?_⟩
 rw[pow_succ,pow_two]
 exact aD (by omega:4*(W+R)+4*(W+R)+4*(W+R)≤12*(W+R))
  (af.mul_mem (af.mul_mem hc hc) hc)
end bs
end
section
namespace bs
open Finset Equiv fI af aG
noncomputable section
open scoped Classical
variable{V:Type*}[Fintype V][DecidableEq V]
def dh(p:aN V):Prop:=
 ∀k≤9,∀x y:aq V k,(99999/100000:ℝ)≤p.ar x y*Fintype.card (aq V k)∧
  p.ar x y*Fintype.card (aq V k)≤(100001/100000:ℝ)
def dk(d:Bool)(h:Perm V):Perm V:=if d then h⁻¹ else h
def bd(d:Bool)(A:Finset V)(g:Perm V):=
 univ.filter fun h:Perm V=>∀x∈A,dk d h x=g x
@[simp] lemma b9 {d : Bool} {A : Finset V} {g h : Perm V} :
  h∈bd d A g↔∀x∈A,dk d h x=g x:=by simp[bd]
def bQ(p:aN V)(U:Finset (Perm V)):=∑h∈U,p.w h
def cW(p:aN V)(U:Finset (Perm V))(Q:Perm V→Prop):=
 ∑h∈U,if Q h then p.w h else 0
variable{p:aN V}{U:Finset (Perm V)}{Q:Perm V→Prop}{A:Finset V}{g:Perm V}{d:Bool}
lemma dK(p:aN V)(U:Finset (Perm V)):0≤bQ p U:=
 sum_nonneg fun h _=>p.a0 h
lemma rf(p:aN V)(U:Finset (Perm V))(Q:Perm V→Prop):0≤cW p U Q:=by
 refine sum_nonneg fun h _=> ?_
 split
 ·exact p.a0 h
 ·exact le_rfl
lemma pc(p:aN V)(U:Finset (Perm V))(Q:Perm V→Prop):
  cW p U Q≤bQ p U:=by
 refine sum_le_sum fun h _=> ?_
 split
 ·exact le_rfl
 ·exact p.a0 h
lemma mA(p:aN V)(h:∀t∈U,Q t):cW p U Q=bQ p U:=by
 exact sum_congr rfl fun t ht=>by simp only[h t ht,↓reduceIte]
lemma gL(A:Finset V)(g:Perm V):
  bd false A g=bd true (A.image g) g⁻¹:=by
 ext h
 simp only[b9,dk,Bool.false_eq_true,↓reduceIte,mem_image]
 constructor
 ·rintro hh _ ⟨x,hx,rfl⟩
  have hg:g⁻¹ (g x)=x:=g.symm_apply_apply x
  rw[hg,←hh x hx]
  exact h.symm_apply_apply x
 ·intro hh x hx
  have he:=hh (g x) ⟨x,hx,rfl⟩
  rw[show g⁻¹ (g x)=x from g.symm_apply_apply x]at he
  exact(congrArg h he).symm.trans (h.apply_symm_apply _)
lemma eR(hp:dh p)(hk:A.card≤9)(d:Bool)(g:Perm V):
  (99999/100000:ℝ)≤bQ p (bd d A g)*(Fintype.card V).descFactorial A.card∧
  bQ p (bd d A g)*(Fintype.card V).descFactorial A.card≤(100001/100000:ℝ):=by
 let e:=(Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
 let x:aq V A.card:=e.toEmbedding.trans (Function.Embedding.subtype _)
 let y:=aw A.card g x
 have rU (h:Perm V):(∀t∈A,dk d h t=g t)↔
   aw A.card (dk d h) x=y:=by
  constructor
  ·intro hh
   exact Function.Embedding.ext fun i=>hh _ (e i).property
  ·intro hh t ht
   obtain⟨i,hi⟩:=e.surjective ⟨t,ht⟩
   have he:dk d h (e i).val=g (e i).val:=congrArg (fun z:aq V A.card=>z i) hh
   rwa[hi]at he
 rw[←bX]
 unfold bQ bd
 rw[sum_filter]
 cases d
 ·have he:(∑h:Perm V,if∀t∈A,dk false h t=g t then p.w h else 0)=
    p.ar x y:=by
   unfold aN.ar
   simp only[rU]
   rfl
  rw[he]
  exact hp _ hk x y
 ·have he:(∑h:Perm V,if∀t∈A,dk true h t=g t then p.w h else 0)=
    p.ar y x:=by
   refine sum_congr rfl fun h _=> ?_
   have ht:aw A.card h⁻¹ x=y↔aw A.card h y=x:=by
    constructor
    ·intro hy
     rw[←hy,←bh,mul_inv_cancel,bV]
    ·intro hy
     rw[←hy,←bh,inv_mul_cancel,bV]
   simp only[rU]
   simp only[dk,↓reduceIte,ht]
  rw[he]
  exact hp _ hk y x
end
end bs
end
section
namespace bs
open af Finset fI Equiv
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]
def a9(p:aN V)(U:Finset (Perm V))(f:Perm V→ℕ):ℝ:=
 ∑h∈U,p.w h*(f h:ℝ)
lemma mB(p:aN V)(U:Finset (Perm V))(F:Perm V→Finset V)
  (M:Finset V)(eI:∀h,F h⊆M):
  a9 p U (fun h=>(F h).card)=∑x∈M,cW p U (fun h=>x∈F h):=by
 unfold a9 cW
 rw[sum_comm]
 refine sum_congr rfl fun h _=> ?_
 symm
 refine Eq.trans (b:=∑x∈M,if x∈F h then p.w h else 0) ?_ ?_
 ·refine sum_congr rfl fun x _=> ?_
  by_cases hx:x∈F h<;>simp[hx]
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 have hf:M.filter (fun x=>x∈F h)=F h:=by
  ext x
  exact mem_filter.trans (and_iff_right_of_imp (fun hx=>eI h hx))
 rw[hf,mul_comm]
lemma pd(p:aN V)(U:Finset (Perm V))(F:Perm V→Finset V)
  (M:Finset V)(k:ℕ)(r:ℝ)(hr:0≤r)
  (se:∃E:Finset V,E.card≤k∧∀x∈M,x∉E→
    r*bQ p U≤cW p U (fun h=>x∈F h)):
  ((M.card:ℝ)-k)*r*bQ p U≤a9 p U (fun h=>(F h).card):=by
 obtain⟨E,hk,hE⟩:=se
 have n1:(M.card:ℝ)-k≤(M\E).card:=by
  apply sub_le_iff_le_add.mpr
  have he:(M∩E).card≤k:=(card_le_card inter_subset_right).trans hk
  exact_mod_cast(show M.card≤(M\E).card+k by
   have:=card_sdiff_add_card_inter M E
   omega)
 rw[mB p U F univ (fun _=>subset_univ _)]
 calc
  _≤((M\E).card:ℝ)*r*bQ p U:=
   mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n1 hr) (dK p U)
  _=∑_x∈M\E,r*bQ p U:=by rw[sum_const,nsmul_eq_mul,mul_assoc]
  _≤∑x∈M\E,cW p U (fun h=>x∈F h):=
   sum_le_sum fun x hx=>hE x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _)
   (fun _ _ _=>rf _ _ _)
lemma mC (p:aN V)(U:Finset (Perm V))(F:Perm V→Finset V)
  (M:Finset V)(eI:∀h,F h⊆M)(k:ℕ)(r:ℝ)(hr:0≤r)
  (se:∃E:Finset V,E.card≤k∧∀x∈M,x∉E→
    cW p U (fun h=>x∈F h)≤r*bQ p U):
  a9 p U (fun h=>(F h).card)≤((k:ℝ)+M.card*r)*bQ p U:=by
 obtain⟨E,hk,hE⟩:=se
 have ji:((M.filter fun x=>x∈E).card:ℝ)≤k:=by
  exact Nat.cast_le.mpr ((card_le_card (show M.filter (fun x=>x∈E)⊆E from
   fun _ hx=>(mem_filter.mp hx).2)).trans hk)
 rw[mB p U F M eI]
 calc
  _≤∑x∈M,((if x∈E then bQ p U else 0)+r*bQ p U):=by
   refine sum_le_sum fun x hx=> ?_
   split
   ·exact(pc _ _ _).trans (le_add_of_nonneg_right (mul_nonneg hr (dK p U)))
   ·rename_i he
    rw[zero_add]
    exact hE x hx he
  _≤_:=by
   rw[sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    add_mul,mul_assoc]
   exact add_le_add (mul_le_mul_of_nonneg_right ji (dK p U)) le_rfl
lemma ic(p:aN V)(U:Finset (Perm V))(f:Perm V→ℕ)
  (r:ℝ)(hu:0<bQ p U)(ha:a9 p U f≤r*bQ p U):
  ∃h∈U,p.w h≠0∧(f h:ℝ)≤r:=by
 have hw:∃h∈U,0<p.w h:=by
  by_contra! h
  exact hu.not_ge (sum_nonpos h)
 obtain⟨a,nX,eJ⟩:=hw
 by_contra! h
 apply ha.not_gt
 unfold a9 bQ
 rw[mul_comm,sum_mul]
 refine sum_lt_sum (fun b hb=> ?_) ⟨a,nX,?_⟩
 ·by_cases hz:p.w b=0
  ·simp only[hz,zero_mul,le_refl]
  ·exact mul_le_mul_of_nonneg_left (h b hb hz).le (p.a0 b)
 ·exact mul_lt_mul_of_pos_left (h a nX eJ.ne') eJ
end
end bs
end
end aa
namespace aa
namespace bs
open af aG fI Finset aS
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}
lemma eh(V:Type*)[Fintype V][DecidableEq V](k:ℕ):
  Fintype.card (aq V k)≤(Fintype.card V)^k:=by
 have hu:=Fintype.card_le_of_injective (fun x:aq V k=>(x:Fin k→V))
   (fun _ _ h=>Function.Embedding.ext (congrFun h))
 rwa[Fintype.card_fun,Fintype.card_fin]at hu
lemma lh(n N:ℕ)(hn:100000000≤n)(hN:N≤n^9):
  2*(n*10)*(N*N+N*N)≤n^60:=by
 calc
  _=40*n*N*N:=by ring
  _≤n*n*n^9*n^9:=by
   have h:40≤n:=by omega
   gcongr
  _=n^20:=by ring
  _≤n^60:=Nat.pow_le_pow_right (by omega) (by decide)
lemma eS(n K:ℕ)(hn:100000000≤n)(hK:K≤n^9):
  ((1/2:ℝ)^(n*10)/2)*K≤1/100000:=by
 have sg:100000*K≤2^(n*10):=by
  calc
   _≤n*n^9:=Nat.mul_le_mul (by omega) hK
   _=n^10:=by ring
   _≤(2^n)^10:=Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le _
   _=_:=(pow_mul 2 n 10).symm
 have s5:100000*(K:ℝ)≤2^(n*10):=by exact_mod_cast sg
 rw[one_div_pow]
 field_simp
 linarith only[s5,Nat.cast_nonneg (α:=ℝ) K]
lemma mD(hs:∀g∈S,g⁻¹∈S)(h9:eO S)
  (hn:100000000≤Fintype.card V):
  ∃p:aN V,p.a1 S ((Fintype.card V)^60)∧
   ∀k≤9,∀x y:aq V k,
    (99999/100000:ℝ)≤p.ar x y*Fintype.card (aq V k)∧
    p.ar x y*Fintype.card (aq V k)≤(100001/100000:ℝ):=by
 let n:=Fintype.card V
 have ux:9≤Fintype.card V:=by omega
 let N:=Fintype.card (aq V 9)
 let:Nonempty (aq V 9):=
  Function.Embedding.nonempty_of_card_le (by rw[Fintype.card_fin];omega)
 obtain⟨q,hq,eQ⟩:=mw N (ef hs ux h9 le_rfl)
 obtain⟨p,hp,c5⟩:=jf hs q hq eQ N le_rfl
 have hm (x y:aq V 9):1/(2*(N:ℝ))≤p.ar x y:=by
  refine le_of_eq_of_le ?_ (c5 x y)
  have b7:0<(Fintype.card (aq V 9):ℝ):=Nat.cast_pos.mpr Fintype.card_pos
  unfold N
  field_simp
 obtain⟨u,hu,jg,_⟩:=aN.o8 hs (kR p ux hm)
  (by norm_num) (hp.cn hp) (n*10) (by unfold n;omega)
 refine⟨u,fun g hg=>aD (lh n N hn (eh V 9)) (jg g hg),
  fun k hk x y=> ?_⟩
 let K:=Fintype.card (aq V k)
 have ji:K≤n^9:=
  (eh V k).trans (Nat.pow_le_pow_right (by omega) hk)
 have rV:0<(K:ℝ):=Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
 have n2:=(hu.eN hk ux).rP x {y}
 simp only[mem_singleton,card_singleton,Nat.cast_one]at n2
 change |u.ar x y-1/(K:ℝ)| ≤_ at n2
 have hb:=(mul_le_mul_of_nonneg_right n2 rV.le).trans (eS n K hn ji)
 have sS (r:ℝ): |r| *(K:ℝ)= |r*K| :=by rw[abs_mul,abs_of_pos rV]
 rw[sS,sub_mul]at hb
 have hK:(1/(K:ℝ))*K=1:=by field_simp
 rw[hK]at hb
 have hh:=abs_le.mp hb
 change(99999/100000:ℝ)≤u.ar x y*(K:ℝ)∧
   u.ar x y*(K:ℝ)≤(100001/100000:ℝ)
 constructor<;>linarith only[hh.1,hh.2]
end bs
end aa
namespace aa
section
namespace bs
open Finset Equiv fI
noncomputable section
open scoped Classical
variable{V:Type*}[Fintype V][DecidableEq V]{p:aN V}{A:Finset V}{g:Perm V}{x y:V}{d:Bool}
lemma mE(hp:dh p)(hk:A.card≤9)(d:Bool)(g:Perm V):
  0<bQ p (bd d A g):=by
 by_contra! h
 have hu:=mul_nonpos_of_nonpos_of_nonneg h
  (Nat.cast_nonneg (α:=ℝ) ((Fintype.card V).descFactorial A.card))
 linarith only[hu,(eR hp hk d g).1]
lemma ie(hp:dh p)(hn:100000000≤Fintype.card V)
  (hk:A.card<9)(hx:x∉A)(d:Bool)(g t:Perm V):
  (999/1000:ℝ)/Fintype.card V*bQ p (bd d A g)≤bQ p (bd d (insert x A) t)∧
  bQ p (bd d (insert x A) t)≤(101/100:ℝ)/Fintype.card V*bQ p (bd d A g):=by
 let n:=Fintype.card V
 let B:=bQ p (bd d A g)
 let C:=bQ p (bd d (insert x A) t)
 let r:ℝ:=n.descFactorial A.card
 have hr:0<r:=Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by unfold n;omega))
 have hN:100000000≤(n:ℝ):=by exact_mod_cast hn
 have b7:0<(n:ℝ):=by linarith only[hN]
 have vN:(A.card:ℝ)≤9:=by exact_mod_cast hk.le
 have lf:A.card≤Fintype.card V:=by omega
 obtain⟨aj,an⟩:=eR hp hk.le d g
 have h:=eR hp (A:=insert x A) (by rw[card_insert_of_notMem hx];omega) d t
 rw[card_insert_of_notMem hx,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub lf]at h
 change(99999/100000:ℝ)≤B*r at aj
 change B*r≤(100001/100000:ℝ)at an
 change(99999/100000:ℝ)≤C*((n-A.card)*r)∧C*((n-A.card)*r)≤(100001/100000:ℝ)at h
 have c5:0≤C*r:=mul_nonneg (dK _ _) hr.le
 have hl:=mul_nonneg c5 (Nat.cast_nonneg (α:=ℝ) A.card)
 have hu:=mul_le_mul_of_nonneg_left (show(A.card:ℝ)≤(n:ℝ)/1000 by linarith only[vN,hN]) c5
 change(999/1000:ℝ)/n*B≤C∧C≤(101/100:ℝ)/n*B
 constructor
 ·rw[div_mul_eq_mul_div]
  apply(div_le_iff₀ b7).mpr
  apply(mul_le_mul_iff_left₀ hr).mp
  linarith only[hl,h.1,an]
 ·rw[div_mul_eq_mul_div]
  apply(le_div_iff₀ b7).mpr
  apply(mul_le_mul_iff_left₀ hr).mp
  linarith only[hu,h.2,aj]
lemma pe(hx:x∉A)(hy:y∉A.image g)(d:Bool):
  ∃t:Perm V,t x=y∧(∀z∈A,t z=g z)∧
   (bd d A g).filter (fun h=>dk d h x=y)=bd d (insert x A) t:=by
 let t:=swap (g x) y*g
 have ht:t x=y:=by simp[t]
 have he (z:V) (hz:z∈A):t z=g z:=by
  have hn:g z≠y:=fun h=>hy (mem_image.mpr ⟨z,hz,h⟩)
  exact swap_apply_of_ne_of_ne (g.injective.ne (by rintro rfl;contradiction)) hn
 refine⟨t,ht,he,?_⟩
 ext h
 simp only[mem_filter,b9,forall_mem_insert]
 exact⟨fun⟨aj,an⟩=>⟨an.trans ht.symm,fun z hz=>(aj z hz).trans (he z hz).symm⟩,
  fun⟨aj,an⟩=>⟨fun z hz=>(an z hz).trans (he z hz),aj.trans ht⟩⟩
lemma kV(p:aN V)(U:Finset (Perm V))(Q:Perm V→Prop)
  (F:Finset V)(d:Bool)(x:V):
  (∑y∈F,cW p (U.filter (fun h=>dk d h x=y)) Q)=
    cW p U (fun h=>dk d h x∈F∧Q h):=by
 unfold cW
 simp only[sum_filter]
 rw[sum_comm]
 refine sum_congr rfl fun h _=> ?_
 by_cases he:dk d h x∈F<;>simp[he]
lemma ig(hp:dh p)(hn:100000000≤Fintype.card V)
  (hk:A.card<9)(hx:x∉A)(d:Bool)(g:Perm V)
  (F:Finset V)(Q:Perm V→Prop)
  (hq:∀h∈bd d A g,Q h→dk d h x∈F):
  cW p (bd d A g) Q≤
   ((F.card:ℝ)*((101/100:ℝ)/Fintype.card V))*bQ p (bd d A g):=by
 have he:cW p (bd d A g) Q=
   cW p (bd d A g) (fun h=>dk d h x∈F∧Q h):=by
  refine sum_congr rfl fun h hh=> ?_
  by_cases eQ:Q h
  ·simp[eQ,hq h hh eQ]
  ·simp[eQ]
 rw[he,←kV,mul_assoc,←nsmul_eq_mul,←sum_const]
 refine sum_le_sum fun y _=>(pc _ _ _).trans ?_
 by_cases hy:y∈A.image g
 ·obtain⟨z,hz,rfl⟩:=mem_image.mp hy
  have jj:(bd d A g).filter (fun h=>dk d h x=g z)=∅:=by
   apply eq_empty_iff_forall_notMem.mpr
   intro h hh
   obtain⟨hm,eP⟩:=mem_filter.mp hh
   have rT:=(dk d h).injective (eP.trans ((b9.mp hm) z hz).symm)
   exact hx (rT.symm▸hz)
  rw[jj]
  simpa only[bQ,sum_empty]using mul_nonneg
   (show(0:ℝ)≤(101/100:ℝ)/Fintype.card V by positivity) (dK p (bd d A g))
 ·obtain⟨t,_,_,ht⟩:=pe hx hy d
  rw[ht]
  exact(ie hp hn hk hx d g t).2
lemma qh(hp:dh p)(hn:100000000≤Fintype.card V)
  (hk:A.card<9)(hx:x∉A)(d:Bool)(g:Perm V)
  (F:Finset V)(Q:Perm V→Prop)
  {q r:ℝ}(hq:q≤((F\A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V))
  (hr:0≤r)
  (aB:∀y∈F,y∉A.image g→∀t:Perm V,t x=y→(∀z∈A,t z=g z)→
    r*bQ p (bd d (insert x A) t)≤cW p (bd d (insert x A) t) Q):
  q*r*bQ p (bd d A g)≤cW p (bd d A g) Q:=by
 let B:=F\A.image g
 let l:=(999/1000:ℝ)/Fintype.card V
 have he:cW p (bd d A g) (fun h=>dk d h x∈B∧Q h)≤cW p (bd d A g) Q:=by
  refine sum_le_sum fun h _=> ?_
  by_cases eQ:Q h
  ·by_cases ht:dk d h x∈B<;>simp[ht,eQ,p.a0 h]
  ·simp[eQ]
 refine le_trans ?_ he
 rw[←kV]
 let m:=bQ p (bd d A g)
 have lf:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hr)
  (dK p (bd d A g))
 refine lf.trans ?_
 rw[show B.card*l*r*m=B.card*(r*(l*m)) by ring,←nsmul_eq_mul,←sum_const]
 refine sum_le_sum fun y hy=> ?_
 obtain⟨s6,rW⟩:=mem_sdiff.mp hy
 obtain⟨t,ht,ed,eP⟩:=pe hx rW d
 rw[eP]
 exact(mul_le_mul_of_nonneg_left (ie hp hn hk hx d g t).1 hr).trans
  (aB y s6 rW t ht ed)
end
end bs
end
section
namespace bs
open Finset Equiv fI
noncomputable section
open scoped Classical
variable{V:Type*}[Fintype V][DecidableEq V]{p:aN V}{q r:ℝ}
omit [Fintype V]in
lemma jk(F A:Finset V)(g:Perm V):
  F.card≤(F\A.image g).card+A.card:=by
 have h:=card_sdiff_add_card_inter F (A.image g)
 have hu:=card_le_card (show F∩A.image g⊆A.image g from inter_subset_right)
 rw[card_image_of_injective _ g.injective]at hu
 omega
lemma mF(hp:dh p)(hn:100000000≤Fintype.card V)
  (d:Bool)(Q:Perm V→Prop)(F:Finset V)
  (ew:0≤q)(hq:q≤((F.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
  (hr:0≤r)(A D:Finset V)(g:Perm V)
  (hk:A.card+D.card≤9)(hd:Disjoint D A)
  (aB:∀t:Perm V,(∀z∈A,t z=g z)→(∀z∈D,t z∈F)→
    r*bQ p (bd d (A∪D) t)≤cW p (bd d (A∪D) t) Q):
  q^D.card*r*bQ p (bd d A g)≤cW p (bd d A g) Q:=by
 induction D using Finset.induction_on generalizing A g with
 | empty=>
  simpa using aB g (fun _ _=>rfl) (by simp)
 | @insert x D hx ih=>
  have kc:x∉A:=fun he=>disjoint_left.mp hd (mem_insert_self _ _) he
  rw[card_insert_of_notMem hx]at hk⊢
  rw[pow_succ',mul_assoc q]
  have u8:=jk F A g
  have eQ:q≤((F\A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V):=by
   refine hq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
   have hu:(F.card:ℝ)≤(F\A.image g).card+9:=by
    exact_mod_cast(show F.card≤(F\A.image g).card+9 by omega)
   linarith only[hu]
  apply qh hp hn (by omega) kc d g F Q eQ (by positivity)
  intro y hy _ t ht he
  have fM:Disjoint D (insert x A):=by
   refine disjoint_left.mpr fun z hz jj=> ?_
   rcases mem_insert.mp jj with rfl | hh
   ·contradiction
   ·exact disjoint_left.mp hd (mem_insert_of_mem hz) hh
  apply ih (insert x A) t (by rw[card_insert_of_notMem kc];omega) fM
  intro u hu hv
  rw[show insert x A∪D=A∪insert x D by ext;simp]
  apply aB u (fun z hz=>(hu z (mem_insert_of_mem hz)).trans (he z hz))
  intro z hz
  rcases mem_insert.mp hz with rfl | hh
  ·rwa[hu _ (mem_insert_self _ _),ht]
  ·exact hv z hh
lemma fN(hp:dh p)(hn:100000000≤Fintype.card V)
  (d:Bool)(Q:Perm V→Prop)(F:Finset V)
  (ew:0≤q)(ft:q≤1)(hq:q≤((F.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
  (hr:0≤r)(A D:Finset V)(g:Perm V)
  (hk:A.card≤7)(hD:D.card≤2)(hd:Disjoint D A)
  (aB:∀t:Perm V,(∀z∈A,t z=g z)→(∀z∈D,t z∈F)→
    r*bQ p (bd d (A∪D) t)≤cW p (bd d (A∪D) t) Q):
  q^2*r*bQ p (bd d A g)≤cW p (bd d A g) Q:=by
 refine le_trans ?_ (mF hp hn d Q F ew hq hr A D g (by omega) hd aB)
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ew ft hD) hr) (dK _ _)
end
end bs
end
section
namespace bs
open Finset Equiv fI
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{p:aN V}{A:Finset V}{q:ℝ}
omit [Fintype V]in
lemma fj(x y:V):({x,y}:Finset V).card≤2:=
 (card_insert_le x {y}).trans (by simp)
lemma pA(hp:dh p)(hn:100000000≤Fintype.card V)
  (hk:A.card≤4)(g a:Perm V):
  a9 p (bd true A g) (fun h=>(a.support∩(h*a*h⁻¹).support).card)≤
   (4+(a.support.card:ℝ)*((a.support.card:ℝ)*((101/100:ℝ)/Fintype.card V)))*
   bQ p (bd true A g):=by
 have he:=mC p (bd true A g) (fun h=>a.support∩(h*a*h⁻¹).support)
  a.support (fun _=>inter_subset_left) 4
  ((a.support.card:ℝ)*((101/100:ℝ)/Fintype.card V)) (by positivity)
 push_cast at he
 apply he
 refine⟨A,hk,?_⟩
 intro x _ hx
 exact ig hp hn (by omega) hx true g a.support _
  (fun h _ eP=>(ds a h x).mp (mem_inter.mp eP).2)
lemma mG(hp:dh p)(hn:100000000≤Fintype.card V)
  (hk:A.card≤4)(d:Bool)(g a:Perm V)(F:Perm V→Finset V)
  (ew:0≤q)(ft:q≤1)
  (hq:q≤((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V))
  (hF:∀h x,x∈a.support→dk d h x∈a.support→
    dk d h (a x)∈a.support→x∈F h):
  ((a.support.card:ℝ)-8)*q^2*bQ p (bd d A g) ≤
    a9 p (bd d A g) (fun h=>(F h).card):=by
 have he:=pd p (bd d A g) F a.support 8 (q^2) (by positivity)
 push_cast at he
 apply he
 refine⟨A∪A.image ⇑(a⁻¹),(card_union_le _ _).trans ?_,?_⟩
 ·rw[card_image_of_injective _ (a⁻¹).injective]
  omega
 intro x hx eP
 have hd:Disjoint ({x,a x}:Finset V) A:=by
  refine disjoint_left.mpr fun z hz jj=>eP ?_
  rcases mem_insert.mp hz with rfl | nY
  ·exact mem_union_left _ jj
  ·rw[mem_singleton.mp nY]at jj
   exact mem_union_right _ (mem_image.mpr ⟨_,jj,a.symm_apply_apply x⟩)
 have eQ:q≤((a.support.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V):=
  hq.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
 rw[←mul_one (q^2)]
 refine fN hp hn d _ _ ew ft eQ zero_le_one A _ g
  (by omega) (fj _ _) hd ?_
 intro t _ ht
 rw[one_mul]
 apply le_of_eq
 refine(mA p ?_).symm
 intro h hh
 have dU (z:V) (hz:z∈({x,a x}:Finset V)):dk d h z∈a.support:=by
  rw[b9.mp hh z (mem_union_right _ hz)]
  exact ht z hz
 exact hF h x hx (dU _ (by simp)) (dU _ (by simp))
lemma qi(hp:dh p)(hn:100000000≤Fintype.card V)
  (hk:A.card≤4)(g a:Perm V)(ew:0≤q)(ft:q≤1)
  (hq:q≤((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V)):
  let U:=bd false A g
  let B:=((a.support.card:ℝ)-8)*q^2*bQ p U
  B≤a9 p U (fun h=>(cS a (h*a*h⁻¹).support).card)∧
  B≤a9 p U (fun h=>(cS (h*a*h⁻¹) a.support).card):=by
 dsimp only
 constructor
 ·rw[gL]
  have hh:(A.image g).card≤4:=card_image_le.trans hk
  exact mG hp hn hh true g⁻¹ a (fun h=>cS a (h*a*h⁻¹).support) ew ft hq
   (fun h x hx aj an=>mem_filter.mpr ⟨hx,(ds a h x).mpr aj,
     (ds a h (a x)).mpr an⟩)
 ·simp only[pz]
  exact mG hp hn hk false g a
   (fun h=>a.support.filter fun x=>h x∈a.support∧h (a x)∈a.support)
   ew ft hq (fun _ _ hx aj an=>mem_filter.mpr ⟨hx,aj,an⟩)
end
end bs
end
section
namespace bs
open Finset Equiv fI
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{p:aN V}{A B:Finset V}{a t:Perm V}{x z:V}{q f:ℝ}
def jl(a:Perm V)(A:Finset V):=A∪A.image a∪A.image ⇑(a⁻¹)
omit [Fintype V]in
lemma ij(a:Perm V)(ha:A.card≤4):(jl a A).card≤12:=by
 unfold jl
 refine(card_union_le _ _).trans ?_
 have hh:=card_union_le A (A.image a)
 rw[card_image_of_injective _ a.injective]at hh
 rw[card_image_of_injective _ (a⁻¹).injective]
 omega
omit [Fintype V]in
lemma s7(h:x∉jl a A):x∉A∧Disjoint (cV a x) A:=by
 refine⟨fun hx=>h (mem_union_left _ (mem_union_left _ hx)),?_⟩
 refine disjoint_left.mpr fun y hy dg=>h ?_
 rcases mem_insert.mp hy with rfl | hy
 ·exact mem_union_right _ (mem_image.mpr ⟨_,dg,a.symm_apply_apply x⟩)
 ·rw[mem_singleton.mp hy]at dg
  exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,dg,a.apply_symm_apply x⟩))
lemma fO(hx:x∈a.support):
  x∉cV a x∧cV a x⊆a.support:=by
 have h:=Perm.mem_support.mp hx
 constructor
 ·intro kc
  rcases mem_insert.mp kc with he | he
  ·exact h he.symm
  ·exact h ((congrArg a (mem_singleton.mp he)).trans (a.apply_symm_apply _))
 ·intro z hz
  rcases mem_insert.mp hz with rfl | hz
  ·exact Perm.apply_mem_support.mpr hx
  ·rw[mem_singleton.mp hz,←Perm.apply_mem_support (f:=a),
    show a (a⁻¹ x)=x from a.apply_symm_apply x]
   exact hx
lemma kW(B:Finset V)(t:Perm V):
  bd true B t=bd false (B.image t) t⁻¹:=by
 rw[gL,inv_inv]
 have hh:(B.image t).image ⇑(t⁻¹)=B:=by
  rw[image_image]
  rw[show(⇑(t⁻¹)∘⇑t)=id from funext t.symm_apply_apply,image_id]
 rw[hh]
lemma kk(hp:dh p)(hn:100000000≤Fintype.card V)
  (hx:x∈a.support)(hz:z∈a.support)
  (kX:0≤f)(kY:f≤1)
  (hf:f≤(((univ\a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
  (hk:B.card≤7)(vO:x∈B)(ht:t x=z)
  (hb:cV a x⊆B)(cq:∀y∈cV a x,t y∉a.support)
  (hd:Disjoint (cV a z) (B.image t)):
  f^2*bQ p (bd true B t)≤
   cW p (bd true B t) (fun h=>x∈kS a (h*a*h⁻¹)):=by
 rw[kW,←mul_one (f^2)]
 refine fN hp hn false _ _ kX kY hf zero_le_one _ (cV a z) _
  (card_image_le.trans hk) (fj _ _) hd ?_
 intro u hu he
 rw[one_mul]
 apply le_of_eq
 refine(mA p ?_).symm
 intro h hh
 have dU:h∈bd true B t:=by
  rw[kW]
  refine b9.mpr fun y hy=> ?_
  exact(b9.mp hh y (mem_union_left _ hy)).trans (hu y hy)
 refine sf a h x z hx hz ((b9.mp dU x vO).trans ht) ?_ ?_
 ·intro y hy
  change dk true h y∉a.support
  rw[b9.mp dU y (hb hy)]
  exact cq y hy
 ·intro y hy
  change dk false h y∉a.support
  rw[b9.mp hh y (mem_union_right _ hy)]
  exact(mem_sdiff.mp (he y hy)).2
lemma iJ(hp:dh p)(hn:100000000≤Fintype.card V)
  (hx:x∈a.support)(hz:z∈a.support)
  (kX:0≤f)(kY:f≤1)
  (hf:f≤(((univ\a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
  (hk:A.card≤4)(ht:t x=z)
  (hd:Disjoint (cV a x) A)(fM:Disjoint (cV a z) (A.image t)):
  f^2*f^2*bQ p (bd true (insert x A) t)≤
   cW p (bd true (insert x A) t) (fun h=>x∈kS a (h*a*h⁻¹)):=by
 have ha:(insert x A).card≤5:=(card_insert_le x A).trans (by omega)
 have he:Disjoint (cV a x) (insert x A):=by
  refine disjoint_left.mpr fun y hy dg=> ?_
  rcases mem_insert.mp dg with rfl | h
  ·exact(fO hx).1 hy
  ·exact disjoint_left.mp hd hy h
 refine fN hp hn true _ _ kX kY hf (sq_nonneg f) _ (cV a x) _
  (by omega) (fj _ _) he ?_
 intro u hu cq
 have kd:u x=z:=(hu x (mem_insert_self _ _)).trans ht
 have bI:(insert x A∪cV a x).card≤7:=
  (card_union_le _ _).trans (Nat.add_le_add ha (fj _ _))
 refine kk hp hn hx hz kX kY hf bI (mem_union_left _ (mem_insert_self _ _))
  kd (fun _ hy=>mem_union_right _ hy)
  (fun y hy=>(mem_sdiff.mp (cq y hy)).2) ?_
 refine disjoint_left.mpr fun y hy dg=> ?_
 obtain⟨w,hw,rfl⟩:=mem_image.mp dg
 rcases mem_union.mp hw with hw | hw
 ·rcases mem_insert.mp hw with rfl | hw
  ·exact(fO hz).1 (kd▸hy)
  ·exact disjoint_left.mp fM hy (mem_image.mpr ⟨w,hw,(hu w (mem_insert_of_mem hw)).symm⟩)
 ·exact(mem_sdiff.mp (cq w hw)).2 ((fO hz).2 hy)
end
end bs
end
section
namespace bs
open Finset Equiv fI
variable{V:Type*}[Fintype V][DecidableEq V]{p:aN V}{A:Finset V}{q f:ℝ}
lemma lj(hp:dh p)(hn:100000000≤Fintype.card V)
  (hk:A.card≤4)(g a:Perm V)(ew:0≤q)
  (hq:q≤((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V))
  (kX:0≤f)(kY:f≤1)
  (hf:f≤((Fintype.card V:ℝ)-a.support.card-10)*((999/1000:ℝ)/Fintype.card V)):
  ((a.support.card:ℝ)-12)*(q*(f^2*f^2))*bQ p (bd true A g) ≤
    a9 p (bd true A g) (fun h=>(kS a (h*a*h⁻¹)).card):=by
 have sX:f≤(((univ\a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V):=by
  rw[card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
  exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
 have he:=pd p (bd true A g) (fun h=>kS a (h*a*h⁻¹))
  a.support 12 (q*(f^2*f^2)) (by positivity)
 push_cast at he
 apply he
 refine⟨jl a A,ij a hk,?_⟩
 intro x hx se
 obtain⟨vP,hd⟩:=s7 se
 let E:=jl a (A.image g)
 let F:=a.support\E
 have hE:E.card≤12:=ij a (card_image_le.trans hk)
 have h1:a.support.card≤F.card+E.card:=by
  have h:=card_sdiff_add_card_inter a.support E
  have hu:=card_le_card (show a.support∩E⊆E from inter_subset_right)
  unfold F
  omega
 have h2:=jk F A g
 have u8:q≤((F\A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V):=by
  have hc:(a.support.card:ℝ)≤(F\A.image g).card+20:=by
   exact_mod_cast(show a.support.card≤(F\A.image g).card+20 by omega)
  exact hq.trans (mul_le_mul_of_nonneg_right (by linarith only[hc]) (by positivity))
 refine qh hp hn (by omega) vP true g F _ u8 (by positivity) ?_
 intro z hz _ t ht eP
 obtain⟨jj,vQ⟩:=mem_sdiff.mp hz
 refine iJ hp hn hx jj kX kY sX hk ht hd ?_
 rw[show A.image t=A.image g from image_congr eP]
 exact(s7 vQ).2
end bs
end
section
namespace bs
lemma s8 (n m : ℕ) (hn : 10^16 ≤ n) (hm : 1000000 < m) (hc : 100*m ≤ 51*n) :
  let δ:=(m:ℝ)/n
  let q:=(99/100:ℝ)*δ
  let f:ℝ:=48/100
  (0≤q∧q≤1)∧
  q≤((m:ℝ)-20)*((999/1000:ℝ)/n)∧
  f≤((n:ℝ)-m-10)*((999/1000:ℝ)/n)∧
  3*(4+(m:ℝ)*((m:ℝ)*((101/100:ℝ)/n)))-2*((m:ℝ)-8)*q^2 -
   3*((m:ℝ)-12)*(q*(f^2*f^2))≤(98/100:ℝ)*m:=by
 intro δ q f
 have b7:(10:ℝ)^16≤n:=by exact_mod_cast hn
 have cX:(1000000:ℝ)< m:=by exact_mod_cast hm
 have f6:100*(m:ℝ)≤51*n:=by exact_mod_cast hc
 have hp:0<(n:ℝ):=by linarith only[b7]
 have hd:δ≤51/100:=by
  apply(div_le_iff₀ hp).mpr
  linarith only[f6]
 have hq:0≤q:=by unfold q δ;positivity
 have eQ:q≤1:=by unfold q;linarith only[hd]
 refine⟨⟨hq,eQ⟩,?_,?_,?_⟩
 ·unfold q δ
  rw[←mul_div_assoc,←mul_div_assoc]
  exact(div_le_div_iff_of_pos_right hp).mpr (by linarith only[cX])
 ·unfold f
  rw[←mul_div_assoc]
  apply(le_div_iff₀ hp).mpr
  linarith only[b7,f6]
 ·have sh:3*(101/100)*δ-2*q^2-3*q*(f^2*f^2)≤97/100:=by
   have ht:=sq_nonneg (q-1/2)
   unfold q at ht⊢
   unfold f
   linarith only[hd,ht]
  have rg:12+16*q^2+36*q*(f^2*f^2)≤64:=by
   have vR:=mul_le_mul_of_nonneg_left eQ hq
   unfold f
   linarith only[eQ,vR]
  have he:(m:ℝ)*((101/100:ℝ)/n)=(101/100)*δ:=by unfold δ;ring
  rw[he]
  calc
   _=(m:ℝ)*(3*(101/100)*δ-2*q^2-3*q*(f^2*f^2))+
          (12+16*q^2+36*q*(f^2*f^2)):=by ring
   _≤(m:ℝ)*(97/100)+64:=add_le_add
    (mul_le_mul_of_nonneg_left sh (Nat.cast_nonneg m)) rg
   _≤_:=by linarith only[cX]
lemma uy(n m:ℕ)(hn:10^16≤n)(hm:m≤1000000):
  (m:ℝ)*((m:ℝ)*((101/100:ℝ)/n))<1:=by
 have b7:(10:ℝ)^16≤n:=by exact_mod_cast hn
 have cX:(m:ℝ)≤1000000:=by exact_mod_cast hm
 have hp:0<(n:ℝ):=by linarith only[b7]
 rw[←mul_div_assoc,←mul_div_assoc]
 apply(div_lt_iff₀ hp).mpr
 linarith only[b7,pow_le_pow_left₀ (Nat.cast_nonneg m) cX 2]
end bs
end
section
namespace bs
open Finset Equiv fI
variable{V:Type*}[Fintype V][DecidableEq V]{p:aN V}{A:Finset V}
lemma jm(p:aN V)(U:Finset (Perm V))(a:Perm V):
  a9 p U (fun h=>((bE a (h*a*h⁻¹))^3).support.card)+
   a9 p U (fun h=>(cS a (h*a*h⁻¹).support).card)+
   a9 p U (fun h=>(cS (h*a*h⁻¹) a.support).card)+
   3*a9 p U (fun h=>(kS a (h*a*h⁻¹)).card)≤
   3*a9 p U (fun h=>(a.support∩(h*a*h⁻¹).support).card):=by
 unfold a9
 rw[mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
 refine sum_le_sum fun h _=> ?_
 have he:=Nat.cast_le (α:=ℝ) |>.mpr (n0 a (h*a*h⁻¹))
 push_cast at he
 linarith only[mul_le_mul_of_nonneg_left he (p.a0 h)]
lemma pB(hp:dh p)(hn:10^16≤Fintype.card V)
  (hk:A.card≤4)(g a:Perm V)
  (hm:1000000<a.support.card)(hc:100*a.support.card≤51*Fintype.card V):
  a9 p (bd false A g) (fun h=>((bE a (h*a*h⁻¹))^3).support.card)≤
   (98/100:ℝ)*a.support.card*bQ p (bd false A g):=by
 have b7:100000000≤Fintype.card V:=by omega
 obtain⟨⟨ew,ft⟩,hq,hf,uz⟩:=s8 _ _ hn hm hc
 have ji:(A.image g).card≤4:=card_image_le.trans hk
 have hI:=pA hp b7 ji g⁻¹ a
 obtain⟨aj,an⟩:=qi hp b7 hk g a ew ft hq
 have bc:=lj hp b7 ji g⁻¹ a ew hq
  (by norm_num:(0:ℝ)≤48/100) (by norm_num) hf
 rw[←gL]at hI bc
 have s9:=mul_le_mul_of_nonneg_right uz (dK p (bd false A g))
 linarith only[jm p (bd false A g) a,hI,aj,an,bc,s9]
end bs
end
section
namespace bs
open Finset Equiv fI af aS
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
lemma n3(p:aN V)(hp:dh p)(hn:10^16≤Fintype.card V)
  (M:Finset V)(hm:M.card≤1000000)(x:V):
  ∃h:Perm V,p.w h≠0∧h x=x∧∀y∈M,h y∈M→y=x:=by
 let U:=bd false {x} (1:Perm V)
 let F (h:Perm V):=M.filter fun y=>y≠x∧h y∈M
 let r:=(M.card:ℝ)*((101/100:ℝ)/Fintype.card V)
 have hu:0<bQ p U:=mE hp (by simp:({x}:Finset V).card≤9) false 1
 have hb:a9 p U (fun h=>(F h).card)≤((M.card:ℝ)*r)*bQ p U:=by
  have he (y:V) (_:y∈M) (_:y∉(∅:Finset V)):
    cW p U (fun h=>y∈F h)≤r*bQ p U:=by
   by_cases hy:y=x
   ·have hz:cW p U (fun h=>y∈F h)=0:=by simp[cW,F,hy]
    rw[hz]
    exact mul_nonneg (by unfold r;positivity) hu.le
   apply ig hp (by omega) (by simp:({x}:Finset V).card<9)
    (by simpa using hy:y∉({x}:Finset V)) false 1 M
   exact fun _ _ hh=>(mem_filter.mp hh).2.2
  simpa only[Nat.cast_zero,zero_add]using mC p U F M
   (fun h=>filter_subset _ M) 0 r (by unfold r;positivity) ⟨∅,le_rfl,he⟩
 obtain⟨h,hh,c5,hc⟩:=ic p U _ _ hu hb
 have hz:(F h).card=0:=by
  have ht:(F h).card<1:=by exact_mod_cast hc.trans_lt (uy _ _ hn hm)
  omega
 refine⟨h,c5,b9.mp hh x (mem_singleton_self _),?_⟩
 intro y hy dg
 by_contra f5
 exact(card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,f5,dg⟩⟩:0<(F h).card).ne' hz
lemma n4(hs:∀g∈S,g⁻¹∈S)(h9:eO S)(hn:10^16≤Fintype.card V)
  (W:ℕ)(a:Perm V)(ha:a∈ball S W)(f5:a≠1)(hm:a.support.card≤1000000):
  ∃b∈ball S (12*(W+(Fintype.card V)^60)),b.IsThreeCycle:=by
 obtain⟨x,hx⟩:=card_pos.mp (lt_trans Nat.zero_lt_one (Perm.one_lt_card_support_of_ne_one f5))
 obtain⟨p,jg,hp⟩:=mD hs h9 (by omega)
 obtain⟨h,hw,kc,n5⟩:=n3 p hp hn a.support hm x
 refine⟨_,(kU hs ha (jg h hw)).1,lg _ _ (card_eq_one.mpr ⟨x,?_⟩)⟩
 ext z
 rw[mem_singleton,mem_inter,ds]
 constructor
 ·intro hz
  have he:=n5 (h⁻¹ z) hz.2 (by simpa using hz.1)
  calc
   z=h (h⁻¹ z):=(h.apply_symm_apply z).symm
   _=x:=by rw[he,kc]
 ·intro hz
  subst z
  have he:h⁻¹ x=x:=by simpa only[kc]using(show h⁻¹ (h x)=x from h.symm_apply_apply x)
  exact⟨hx,by rwa[he]⟩
end bs
end
section
namespace bs
open af aS Finset Equiv Equiv.Perm aG
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{W:ℕ}
lemma jn(hs:∀g∈S,g⁻¹∈S)(h9:eO S)(hn:9≤Fintype.card V)
  (a:Perm V)(ha:a∈ball S W)(h3:a.IsThreeCycle)
  (g:Perm V)(hg:g.IsThreeCycle):
  g∈ball S (W+2*(Fintype.card V)^3):=by
 have hc:IsConj a g:=isConj_iff_cycleType_eq.mpr (h3.cycleType.trans hg.cycleType.symm)
 obtain⟨π,rfl⟩:=isConj_iff.mp hc
 let e:=(Fintype.equivFinOfCardEq (α:=↥a.support)
  (by rw[Fintype.card_coe,h3.card_support]:Fintype.card ↥a.support=3)).symm
 let x:aq V 3:=e.toEmbedding.trans (Function.Embedding.subtype _)
 obtain⟨b,hb,s0⟩:=ef hs hn h9 (by decide:3≤9) x (aw 3 π x)
 have qj:a.Disjoint (π⁻¹*b):=by
  apply disjoint_iff_disjoint_support.mpr
  apply Finset.disjoint_left.mpr
  intro y hy h
  obtain⟨i,hi⟩:=e.surjective ⟨y,hy⟩
  have he:b (x i)=π (x i):=DFunLike.congr_fun s0 i
  have hx:x i=y:=congrArg Subtype.val hi
  rw[hx]at he
  exact(mem_support.mp h) (by simp[he])
 have ht:b*a*b⁻¹=π*a*π⁻¹:=by
  have he:=congrArg (fun f:Perm V=>π*f*b⁻¹) qj.commute.eq
  simpa only[mul_assoc,inv_mul_cancel,mul_inv_cancel,mul_one,mul_inv_cancel_left]
   using he.symm
 have bI:Fintype.card (aq V 3)≤Fintype.card V^3:=by
  have hu:=Fintype.card_le_of_injective (fun x:aq V 3=>(x:Fin 3→V))
   (fun _ _ h=>Function.Embedding.ext (congrFun h))
  rwa[Fintype.card_fun,Fintype.card_fin]at hu
 rw[←ht]
 exact aD (by omega) (af.mul_mem (af.mul_mem hb ha) (af.inv_mem hs hb))
lemma n6(hc:∀g:Perm V,g.IsThreeCycle→ g∈ball S W)
  {a b c d:V}(sS:a≠b)(uA:c≠d):
  swap a b*swap c d∈ball S (W+W):=by
 have qk {x y z:V} (eu:x≠y) (rT:x≠z):
   swap x y*swap x z∈ball S W:=by
  by_cases vS:y=z
  ·subst z
   simpa using af.one_mem S W
  exact hc _ (isThreeCycle_swap_mul_swap_same eu rT vS)
 by_cases u9:a=c
 ·subst c
  exact aD (by omega) (qk sS uA)
 have nY:swap a b*swap c d=swap a b*swap a c*(swap c a*swap c d):=by
  simp[swap_comm c a,mul_assoc]
 rw[nY]
 exact af.mul_mem (qk sS u9) (qk (Ne.symm u9) uA)
lemma kZ(hc:∀g:Perm V,g.IsThreeCycle→ g∈ball S W)
  (g:Perm V)(he:g∈alternatingGroup V):g∈ball S (g.support.card*W):=by
 by_cases ho:g=1
 ·subst g
  exact af.one_mem _ _
 obtain⟨x,hx⟩:=Finset.card_pos.mp (lt_trans Nat.zero_lt_one
  (one_lt_card_support_of_ne_one ho))
 have sT:x≠g x:=(mem_support.mp hx).symm
 let b:=swap x (g x)*g
 have hb:b.support.card<g.support.card:=card_support_swap_mul sT.symm
 have vT:b≠1:=by
  intro h
  have hs:=congrArg sign h
  rw[show b=swap x (g x)*g from rfl,map_mul,sign_swap sT,
   mem_alternatingGroup.mp he,map_one,mul_one]at hs
  exact(by decide:(-1:ℤˣ)≠1) hs
 obtain⟨y,hy⟩:=Finset.card_pos.mp (lt_trans Nat.zero_lt_one
  (one_lt_card_support_of_ne_one vT))
 have ta:y≠b y:=(mem_support.mp hy).symm
 let c:=swap y (b y)*b
 have vU:c.support.card<b.support.card:=card_support_swap_mul ta.symm
 have vV:c∈alternatingGroup V:=by
  change swap y (b y)*(swap x (g x)*g)∈alternatingGroup V
  rw[←mul_assoc]
  exact(alternatingGroup V).mul_mem (mul_mem_alternatingGroup_of_isSwap
   ⟨_,_,ta,rfl⟩ ⟨_,_,sT,rfl⟩) he
 have uB:=kZ hc c vV
 have hp:=af.mul_mem (n6 hc sT ta) uB
 rw[show swap x (g x)*swap y (b y)*c=g by
  dsimp only[c,b];simp[mul_assoc]]at hp
 apply aD _ hp
 have hl:2+c.support.card≤g.support.card:=by omega
 simpa only[Nat.add_mul,two_mul]using Nat.mul_le_mul_right W hl
termination_by g.support.card
decreasing_by exact vU.trans hb
lemma gM(hs:∀g∈S,g⁻¹∈S)
  (h9:eO S)(hn:9≤Fintype.card V)
  (a:Perm V)(ha:a∈ball S W)(h3:a.IsThreeCycle):
  ∀g∈alternatingGroup V,g∈ball S ((Fintype.card V)^2*(W+2*(Fintype.card V)^3)):=by
 intro g hg
 have vW:=kZ (jn hs h9 hn a ha h3) g hg
 refine aD (Nat.mul_le_mul_right _ ((card_le_univ g.support).trans ?_)) vW
 rw[sq]
 exact Nat.le_mul_of_pos_right _ (by omega)
end bs
end
section
namespace bs
open af aS Equiv Finset
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
lemma mH(W A m k:ℕ)(hk:100*k≤98*m):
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
lemma n7(n W m:ℕ)(hn:10^16≤n)(hw:1≤W)(hm:m≤n):
  n^2*(12*(W+n^60)*m^256+2*n^3)≤W*n^400:=by
 have va:1≤n:=by omega
 have h0:W+n^60≤2*(W*n^60):=by
  have h1:=Nat.le_mul_of_pos_right W (one_le_pow₀ va:1≤n^60)
  have h2:=Nat.le_mul_of_pos_left (n^60) hw
  omega
 have h1:n^3≤W*n^60*n^256:=by
  have he:=Nat.pow_le_pow_right (show 0<n by omega) (by decide:3≤60)
  exact he.trans ((Nat.le_mul_of_pos_left _ hw).trans
   (Nat.le_mul_of_pos_right _ (one_le_pow₀ va)))
 have h2:26≤n^82:=by
  exact(show 26≤n by omega).trans (by
   simpa using Nat.pow_le_pow_right (show 0<n by omega) (by decide:1≤82))
 calc
  _≤n^2*(12*(2*(W*n^60))*n^256+2*(W*n^60*n^256)):=by gcongr
  _=(W*n^318)*26:=by ring
  _≤(W*n^318)*n^82:=Nat.mul_le_mul_left _ h2
  _=_:=by rw[mul_assoc,←pow_add]
lemma iK(hs:∀g∈S,g⁻¹∈S)(h9:eO S)
  (hn:10^16≤Fintype.card V)
  (aB:∀(W:ℕ) (a:Perm V),a∈ball S W→
    1000000<a.support.card→100*a.support.card≤51*Fintype.card V→
    ∃b∈ball S (12*(W+(Fintype.card V)^60)),b≠1∧
     100*b.support.card≤98*a.support.card)
  (last:∀(W:ℕ) (a:Perm V),a∈ball S W→a≠1→a.support.card≤1000000→
    ∃b∈ball S (12*(W+(Fintype.card V)^60)),b.IsThreeCycle)
  (W:ℕ)(hw:1≤W)(a:Perm V)(ha:a∈ball S W)
  (f5:a≠1)(hc:100*a.support.card≤51*Fintype.card V):
  ∀g∈alternatingGroup V,g∈ball S (W*(Fintype.card V)^400):=by
 let n:=Fintype.card V
 have reduce (m:ℕ) (R:ℕ) (b:Perm V) (hb:b∈ball S R)
   (he:b≠1) (hl:b.support.card=m) (hu:100*m≤51*n):
   ∃t∈ball S (12*(R+n^60)*m^256),t.IsThreeCycle:=by
  induction m using Nat.strong_induction_on generalizing R b
  rename_i m ih
  by_cases dV:m≤1000000
  ·obtain⟨t,ht,tb⟩:=last R b hb he (hl.le.trans dV)
   have hm:1≤ m:=by
    have h:=Perm.one_lt_card_support_of_ne_one he
    omega
   exact⟨t,aD (Nat.le_mul_of_pos_right _ (one_le_pow₀ hm)) ht,tb⟩
  ·obtain⟨u,hU,kd,vb⟩:=aB R b hb (by omega) (by rw[hl];exact hu)
   rw[hl]at vb
   obtain⟨t,ht,tb⟩:=ih u.support.card (by omega) _ u hU kd rfl (by omega)
   exact⟨t,aD (mH R (n^60) m _ vb) ht,tb⟩
 obtain⟨t,ht,tb⟩:=reduce _ W a ha f5 rfl hc
 intro g hg
 have uC:=gM hs h9 (by omega) t ht tb g hg
 exact aD (n7 (Fintype.card V) W _ hn hw (card_le_univ a.support)) uC
end bs
end
section
namespace bs
open Finset Equiv fI af aS
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}
lemma eT (hs:∀g∈S,g⁻¹∈S)
  (h9:eO S)(hn:10^16≤Fintype.card V)(a:Perm V)
  (hm:1000000<a.support.card)(hc:100*a.support.card≤51*Fintype.card V):
  ∃h∈ball S ((Fintype.card V)^60),
   (bE a (h*a*h⁻¹))^3≠1∧
   100*((bE a (h*a*h⁻¹))^3).support.card≤98*a.support.card:=by
 obtain⟨p,vX,hp⟩:=mD hs h9 (by omega)
 obtain⟨A,g,hA,tc⟩:=jh a (by omega) hc
 have hu:=mE (p:=p) hp (A:=A) (by omega) false g
 obtain⟨h,hh,c5,d5⟩:=ic p _ _ _ hu (pB hp hn hA g a hm hc)
 refine⟨h,vX h c5,tc h (b9.mp hh),?_⟩
 exact_mod_cast(show 100*(((bE a (h*a*h⁻¹))^3).support.card:ℝ)≤
  98*(a.support.card:ℝ) by linarith only[d5])
lemma jo(hs:∀g∈S,g⁻¹∈S)(h9:eO S)
  (hn:10^16≤Fintype.card V)(W:ℕ)(a:Perm V)(ha:a∈ball S W)
  (hm:1000000<a.support.card)(hc:100*a.support.card≤51*Fintype.card V):
  ∃b∈ball S (12*(W+(Fintype.card V)^60)),b≠1∧
   100*b.support.card≤98*a.support.card:=by
 obtain⟨h,hh,f5,d5⟩:=eT hs h9 hn a hm hc
 exact⟨_,(kU hs ha hh).2,f5,d5⟩
end bs
namespace af
open aS bs Finset Equiv
universe u
lemma f7{V:Type u}[Fintype V][DecidableEq V]
  {S:Finset (Perm V)}(hs:∀g∈S,g⁻¹∈S)(h9:eO S)
  (hn:10^16≤Fintype.card V)(W:ℕ)(hw:1≤W)
  (a:Perm V)(ha:a∈ball S W)(f5:a≠1)
  (hc:100*a.support.card≤51*Fintype.card V):
  ∀g∈alternatingGroup V,g∈ball S (W*(Fintype.card V)^400):=
 iK hs h9 hn (jo hs h9 hn) (n4 hs h9 hn)
  W hw a ha f5 hc
end af
end
section
namespace da
open Finset af aG fI
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{k j:ℕ}
def rX(p:aN V)(k:ℕ)(ε:ℝ):Prop:=
 ∀x y:aq V k, |(Fintype.card (aq V k):ℝ)*p.ar x y-1| ≤ε
def si(p:aN V)(k:ℕ):Prop:=
 ∀j≤k,rX p j ((Fintype.card V:ℝ)^(-100:ℝ))
end
end da
end
end aa
namespace aa
section
namespace da
open af fI aG aS Finset
lemma kl(n K k:ℕ)(hL:100000000≤Real.log n)
  (hk:(k:ℝ)≤Real.log n^3+1)
  (hK:0<K)(sU:K≤n^k):
  Real.exp (-(Real.log n)^5/2)*K≤(n:ℝ)^(-100:ℝ):=by
 let L:=Real.log n
 change 100000000≤L at hL
 have hn:0<(n:ℝ):=by
  by_contra! h
  have hz:=le_antisymm h (Nat.cast_nonneg n)
  unfold L at hL
  rw[hz,Real.log_zero]at hL
  norm_num at hL
 have hp:1≤L:=by linarith only[hL]
 have fp:L≤L^4:=by simpa using pow_le_pow_right₀ hp (by decide:1≤4)
 have n8:100000000*L^4≤L^5:=by
  rw[show L^5=L*L^4 by ring]
  exact mul_le_mul_of_nonneg_right hL (by positivity)
 have vc:=Real.log_le_log (Nat.cast_pos.mpr hK) (Nat.cast_le (α:=ℝ) |>.mpr sU)
 rw[Nat.cast_pow,Real.log_pow]at vc
 have vY:Real.log K≤(L^3+1)*L:=vc.trans (mul_le_mul_of_nonneg_right hk (by linarith only[hp]))
 rw[Real.rpow_def_of_pos hn,←Real.exp_log (Nat.cast_pos (α:=ℝ) |>.mpr hK),
  ←Real.exp_add,Real.exp_le_exp]
 change -L^5/2+Real.log K≤L*-100
 linarith only[vY,fp,n8,hp]
lemma mI(V:Type*)[Fintype V](k:ℕ):
  Fintype.card (aq V k)≤(Fintype.card V)^k:=by
 have hu:=Fintype.card_le_of_injective (fun x:aq V k=>(x:Fin k→V))
  (fun _ _ h=>Function.Embedding.ext (congrFun h))
 rwa[Fintype.card_fun,Fintype.card_fin]at hu
lemma n9(L:ℝ)(hL:100000000≤L)(W:ℕ):
  2*⌈L^5⌉₊*(W+W)≤⌊(W:ℝ)*L^10⌋₊:=by
 have hp:1≤L:=by linarith only[hL]
 have hu:8≤L^5:=
  le_trans (by linarith only[hL]:8≤L)
   (by simpa using pow_le_pow_right₀ hp (by decide:1≤5))
 have hc:(⌈L^5⌉₊:ℝ)≤2*L^5:=
  (Nat.ceil_lt_add_one (by positivity:0≤L^5)).le.trans (by linarith only[hu])
 apply Nat.le_floor
 push_cast
 calc
  _=(W:ℝ)*(4*⌈L^5⌉₊):=by ring
  _≤(W:ℝ)*(L^5*L^5):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact(by linarith only[hc]:4*(⌈L^5⌉₊:ℝ)≤8*L^5).trans
    (mul_le_mul_of_nonneg_right hu (by positivity))
  _=_:=by rw[←pow_add]
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{W k:ℕ}
lemma lk(hs:∀g∈S,g⁻¹∈S)(hL:100000000≤Real.log (Fintype.card V))
  (hk:(k:ℝ)≤Real.log (Fintype.card V)^3)(ug:k≤Fintype.card V)
  (h:vw S W k):
  ∃p:aN V,p.a1 S ⌊(W:ℝ)*Real.log (Fintype.card V)^10⌋₊∧si p k:=by
 let n:=Fintype.card V
 let L:=Real.log n
 let t:=⌈L^5⌉₊
 have vZ:100000000≤L:=hL
 have ht:L^5≤(t:ℝ):=Nat.le_ceil _
 have ed:1≤t:=by
  exact_mod_cast((one_le_pow₀ (by linarith only[vZ]:1≤L) (n:=5)).trans ht)
 obtain⟨p,hp,hm⟩:=h
 obtain⟨u,hu,jg,_⟩:=aN.o8 hs (kR p ug hm)
  (by norm_num) (hp.cn hp) t ed
 refine⟨u,fun g hg=>aD (n9 L hL W) (jg g hg),fun j hj x y=> ?_⟩
 let K:=Fintype.card (aq V j)
 have hK:0<K:=Fintype.card_pos_iff.mpr ⟨x⟩
 have sU:0<(K:ℝ):=Nat.cast_pos.mpr hK
 have rR:(j:ℝ)≤L^3+1:=
  (Nat.cast_le.mpr hj).trans (le_trans hk (by change L^3≤_;linarith))
 have he:(1/2:ℝ)^t/2≤Real.exp (-L^5/2):=by
  calc
   _≤(1/2:ℝ)^t:=by linarith only[show 0≤(1/2:ℝ)^t by positivity]
   _≤Real.exp (-1/2)^t:=
    pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
   _≤_:=by
    rw[←Real.exp_nat_mul,Real.exp_le_exp]
    linarith only[ht]
 have n2:=(hu.eN hj ug).rP x {y}
 simp only[mem_singleton,card_singleton,Nat.cast_one]at n2
 change |u.ar x y-1/(K:ℝ)| ≤_ at n2
 have hb:=(mul_le_mul_of_nonneg_left (n2.trans he) sU.le).trans
  (by rw[mul_comm];exact kl n K j hL rR hK (mI V j):
    (K:ℝ)*Real.exp (-L^5/2)≤(n:ℝ)^(-100:ℝ))
 rw[←abs_of_pos sU,←abs_mul,mul_sub,mul_one_div,abs_of_pos sU,div_self sU.ne']at hb
 exact hb
end da
end
section
namespace da
open Finset af aG fI
noncomputable section
universe u
variable{V:Type u}[Fintype V][DecidableEq V]{j W v3 C:ℕ}{S:Finset (Equiv.Perm V)}
lemma ql(n:ℕ)(hL:100000000≤Real.log n):100000000≤n:=by
 have hn:0<(n:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (aS.two_le n hL))
 exact_mod_cast(show(100000000:ℝ)≤n by linarith only[hL,Real.log_le_sub_one_of_pos hn])
end
end da
end
section
namespace da
open Finset fI
open scoped Classical
noncomputable section
variable{V J:Type*}[Fintype V][DecidableEq V][Fintype J]{s m C:ℕ}
def aK(w:J→ℝ)(a:Fin s→J):=∏i,w (a i)
omit [Fintype J]in
lemma ch(w:J→ℝ)(hw:∀j,0≤w j)(a:Fin s→J):0≤aK w a:=
 prod_nonneg fun _ _=>hw _
lemma bY(w:J→ℝ)(ht:∑j,w j=1):
  ∑a:Fin s→J,aK w a=1:=by
 unfold aK
 rw[←Fintype.prod_sum (κ:=fun _:Fin s=>J) (fun _=>w)]
 simp only[ht,prod_const_one]
end
end da
end
section
namespace aE
open Finset da
variable{A E:Type*}[Fintype A][NormedAddCommGroup E][InnerProductSpace ℝ E]{j:ℕ}
def a3(q:Fin j→A)(a:A):Fin (j+1)→A:=
 Fin.snoc (α:=fun _=>A) q a
def cG(Y:A→E)(X:∀j:ℕ,(Fin j→A)→E)(m:ℕ):Prop:=
 ∀j,j< m→∀q:Fin j→A,
  ∃O:E≃ₗᵢ[ℝ] E,∀a,X (j+1) (a3 q a)=X j q+O (Y a)
omit [Fintype A]in
lemma dW(w:A→ℝ)(q:Fin j→A)(a:A):
  aK w (a3 q a)=aK w q*w a:=by
 unfold aK a3
 rw[Fin.prod_univ_castSucc]
 simp only[Fin.snoc_castSucc,Fin.snoc_last]
lemma dt(w:A→ℝ)(f:(Fin (j+1)→A)→ℝ):
  (∑q,aK w q*f q)=
    ∑q:Fin j→A,aK w q*∑a,w a*f (a3 q a):=by
 let e:=Fin.snocEquiv (fun _:Fin (j+1)=>A)
 rw[←Equiv.sum_comp e,Fintype.sum_prod_type_right]
 refine sum_congr rfl fun q _=> ?_
 rw[mul_sum]
 refine sum_congr rfl fun a _=> ?_
 change aK w (a3 q a)*f (a3 q a)=_
 rw[dW,mul_assoc]
end aE
end
end aa
end
section
namespace aa
section
namespace aE
open Finset da Equiv
variable{A G E:Type*}[Monoid G][NormedAddCommGroup E][InnerProductSpace ℝ E]
def qm(f:A→G):∀j:ℕ,(Fin j→A)→G
 | 0,_=>1
 | j+1,q=>qm f j (fun i=>q i.castSucc)*f (q (Fin.last j))
end aE
end
section
namespace b3
open Finset
open scoped Pointwise
noncomputable section
variable{G:Type*}[Group G][DecidableEq G][Fintype G]
def cJ(H:Subgroup G):Finset G:=by
 classical
 exact univ.filter (·∈H)
omit [DecidableEq G]in
lemma cH{H:Subgroup G}{g:G}:g∈cJ H↔g∈H:=by
 classical
 simp[cJ]
lemma rh{H K:Subgroup G}{g:G}(h:H≤K)
  (q6:g∈K)(oa:g∉H):2*(cJ H).card≤(cJ K).card:=by
 let P:=(cJ H).image (fun x=>g*x)
 have hd:Disjoint (cJ H) P:=by
  refine disjoint_left.mpr fun y hy hp=>oa ?_
  obtain⟨x,hx,rfl⟩:=mem_image.mp hp
  exact(mul_inv_cancel_right g x)▸H.mul_mem (cH.mp hy)
   (H.inv_mem (cH.mp hx))
 have hp:P.card=(cJ H).card:=card_image_of_injective _ (mul_right_injective g)
 rw[two_mul,←show(cJ H).card+P.card=(cJ H).card+(cJ H).card by rw[hp],
  ←card_union_of_disjoint hd]
 apply card_le_card
 intro y hy
 apply cH.mpr
 rcases mem_union.mp hy with hy|hy
 ·exact h (cH.mp hy)
 ·obtain⟨x,hx,rfl⟩:=mem_image.mp hy
  exact K.mul_mem q6 (h (cH.mp hx))
lemma td (S : Finset G) :
  ∃T⊆S,Subgroup.closure (T:Set G)=Subgroup.closure (S:Set G)∧
   2^T.card≤(cJ (Subgroup.closure (S:Set G))).card:=by
 induction S using Finset.induction_on with
 | empty=>
  refine⟨∅,subset_rfl,rfl,?_⟩
  rw[card_empty,pow_zero]
  exact card_pos.mpr ⟨1,cH.mpr (Subgroup.one_mem _)⟩
 | @insert g S hg ih=>
  obtain⟨T,ht,he,hc⟩:=ih
  have lf:Subgroup.closure (S:Set G)≤Subgroup.closure (↑(insert g S):Set G):=
   Subgroup.closure_mono (by exact_mod_cast(subset_insert g S))
  have iI:g∈Subgroup.closure (↑(insert g S):Set G):=
   Subgroup.subset_closure (mem_insert_self _ _:g∈insert g S)
  by_cases h:g∈Subgroup.closure (S:Set G)
  ·have nY:Subgroup.closure (↑(insert g S):Set G)=Subgroup.closure (S:Set G):=by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) lf
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    ·exact h
    ·exact Subgroup.subset_closure hx
   refine⟨T,ht.trans (subset_insert _ _),he.trans nY.symm,?_⟩
   rwa[nY]
  ·refine⟨insert g T,insert_subset_insert g ht,?_,?_⟩
   ·rw[coe_insert,coe_insert,Set.insert_eq,Set.insert_eq,
          Subgroup.closure_union,Subgroup.closure_union,he]
   ·rw[card_insert_of_notMem (fun uD=>hg (ht uD)),pow_succ']
    exact(Nat.mul_le_mul_left 2 hc).trans (rh lf iI h)
lemma gN(S:Finset G):
  ∃T⊆S,Subgroup.closure (T:Set G)=Subgroup.closure (S:Set G)∧
   2^T.card≤Fintype.card G:=by
 obtain⟨T,ht,he,hc⟩:=td S
 exact⟨T,ht,he,hc.trans (card_le_univ _)⟩
omit [Fintype G]in
lemma dq(S:Finset G):∀g∈S∪S⁻¹,g⁻¹∈S∪S⁻¹:=by
 intro g hg
 rcases mem_union.mp hg with hg|hg
 ·exact mem_union_right _ (inv_mem_inv hg)
 ·exact mem_union_left _ (mem_inv'.mp hg)
omit [Fintype G]in
lemma dL(S:Finset G):
  Subgroup.closure (↑(S∪S⁻¹):Set G)=Subgroup.closure (S:Set G):=by
 refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono ?_)
 ·intro g hg
  rcases mem_union.mp hg with hg|hg
  ·exact Subgroup.subset_closure hg
  ·exact(Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (mem_inv'.mp hg))
 ·exact fun _ h=>mem_union_left _ h
end
end b3
end
section
namespace b3
open Finset Equiv af aG aS
open scoped Pointwise
variable{V:Type*}[Fintype V][DecidableEq V]{S T:Finset (Perm V)}{W:ℕ}{g:Perm V}
lemma mJ(h:T⊆S):ball T W⊆ball S W:=by
 intro a ha
 obtain⟨l,hl,hk,he⟩:=bl.mp ha
 exact bl.mpr ⟨l,fun x hx=>h (hl x hx),hk,he⟩
lemma iL(hS:Subgroup.closure (S:Set (Perm V))=alternatingGroup V)
  (hg:g∈alternatingGroup V):
  g∈ball (S∪S⁻¹) (Fintype.card V).factorial:=by
 let e:=(Fintype.equivFin V).symm
 have hm:g∈Subgroup.closure (↑(S∪S⁻¹):Set (Perm V)):=by
  rwa[dL,hS]
 obtain⟨a,ha,he⟩:=fL (dq S) e.toEmbedding g hm
 have nY:a=g:=by
  ext x
  obtain⟨i,rfl⟩:=e.surjective x
  exact DFunLike.congr_fun he i
 rwa[nY,af.bX,Nat.descFactorial_self]at ha
lemma iM(hn:11≤Fintype.card V)
  (hS:Subgroup.closure (S:Set (Perm V))=alternatingGroup V):eO S:=by
 intro p q
 rw[hS]
 obtain⟨a,ha⟩:=cf.a3 p q
 rcases Int.units_eq_one_or (Perm.sign a)with he|he
 ·exact⟨a,Perm.mem_alternatingGroup.mpr he,ha⟩
 let U:Finset V:=(univ.image q)ᶜ
 have bI:1<U.card:=by
  unfold U
  rw[card_compl,card_image_of_injective _ q.injective,
   card_univ,Fintype.card_fin]
  omega
 obtain⟨x,hx,y,hy,f5⟩:=Finset.one_lt_card.mp bI
 have te (z:V) (hz:z∈U) (i:Fin 9):q i≠z:=fun h=>
  (mem_compl.mp hz) (mem_image.mpr ⟨i,mem_univ _,h⟩)
 refine⟨swap x y*a,Perm.mem_alternatingGroup.mpr ?_,fun i=> ?_⟩
 ·rw[map_mul,Perm.sign_swap f5,he,neg_mul_neg,one_mul]
 ·rw[Perm.mul_apply,ha,swap_apply_of_ne_of_ne (te x hx i) (te y hy i)]
lemma iN(hn:2≤Fintype.card V)
  (hT:2^T.card≤Fintype.card (Perm V)):
  (T∪T⁻¹).card≤(Fintype.card V)^3:=by
 let n:=Fintype.card V
 have hb:2^T.card≤2^(n*n):=by
  rw[Fintype.card_perm]at hT
  exact hT.trans (n.factorial_le_pow.trans
   ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le n).trans_eq (pow_mul _ _ _).symm))
 have hc:T.card≤n*n:=by
  by_contra! hf
  exact hb.not_gt (Nat.pow_lt_pow_right (by decide:1<2) hf)
 calc
  _≤T.card+(T⁻¹).card:=card_union_le _ _
  _=2*T.card:=by rw[card_inv,two_mul]
  _≤n*(n*n):=Nat.mul_le_mul hn hc
  _=_:=by unfold n;ring
lemma qn(hn:11≤Fintype.card V)
  (hS:Subgroup.closure (S:Set (Perm V))=alternatingGroup V):
  ∃T⊆S∪S⁻¹,(∀a∈T,a⁻¹∈T)∧T.card≤(Fintype.card V)^3∧
   Subgroup.closure (T:Set (Perm V))=alternatingGroup V∧eO T:=by
 obtain⟨U,hu,he,hc⟩:=gN S
 have hg:=(dL U).trans (he.trans hS)
 exact⟨U∪U⁻¹,union_subset_union hu (inv_subset_inv hu),dq _,
  iN (by omega) hc,hg,iM hn hg⟩
end b3
end
section
namespace du
open Equiv af Finset
open scoped Pointwise
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{r:ℕ}
lemma ob(d:Perm V→ℝ){B:ℝ}(hB:0≤B)(h1:d 1=0)
  (hm:∀x y,d (x*y)≤d x+d y)(hd:∀x∈S,d x≤B)
  {g:Perm V}(hg:g∈ball S r):d g≤r*B:=by
 obtain⟨l,hl,hk,rfl⟩:=bl.mp hg
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hB)
 clear hk hg
 induction l with
 | nil=>simp[h1]
 | cons x l ih=>
  have hx:=hd x (hl x List.mem_cons_self)
  have hi:=ih fun a ha=>hl a (List.mem_cons_of_mem x ha)
  rw[List.prod_cons,List.length_cons,Nat.cast_succ]
  exact(hm x l.prod).trans ((add_le_add hx hi).trans_eq (by ring))
lemma qo(hg:Subgroup.closure (S:Set (Perm V))=alternatingGroup V)
  {x:Perm V}(hx:x∈ball S r):x∈alternatingGroup V:=by
 obtain⟨l,hl,_,rfl⟩:=bl.mp hx
 rw[←hg]
 exact Subgroup.list_prod_mem _ (fun g h=>Subgroup.subset_closure (hl g h))
lemma db(hs:∀g∈S,g⁻¹∈S)
  (hg:Subgroup.closure (S:Set (Perm V))=alternatingGroup V)
  {x:Perm V}(hx:x∈alternatingGroup V):x∈ball S (Fintype.card V).factorial:=by
 refine b3.mJ ?_ (b3.iL hg hx)
 intro a ha
 rcases mem_union.mp ha with h|h
 ·exact h
 ·obtain⟨g,hg,rfl⟩:=mem_inv.mp h
  exact hs g hg
end du
end
section
namespace du
open Finset Equiv af aE da Real
noncomputable section
variable{V E:Type*}[Fintype V][DecidableEq V][NormedAddCommGroup E][InnerProductSpace ℝ E]{S:Finset (Perm V)}{T:ℕ}
structure ey(S:Finset (Perm V))(E:Type*)[NormedAddCommGroup E]
  [InnerProductSpace ℝ E](T:ℕ)where
 w:S→ℝ
 nn:∀a,0≤w a
 aT:∑a,w a=1
 ρ:Perm V→E≃ₗᵢ[ℝ] E
 q5:∀g h v,ρ (g*h) v=ρ g (ρ h v)
 b:Perm V→E
 zero:b 1=0
 vd:∀g h,b (g*h)=b g+ρ g (b h)
 bound:∀a:S, ‖b a.val‖ ≤2*(Fintype.card V:ℝ)^2
 ei:∑a:S,w a* ‖b a.val‖^2=2
 a8: ‖∑a:S,w a•b a.val‖^2*(T:ℝ)^39≤1
namespace ey
variable(M:ey S E T)
def uE:= ‖∑a:S,M.w a•M.b a.val‖
end ey
end
end du
end
section
namespace du
open Finset
noncomputable section
def oc(t j:ℕ):ℝ:=(1-j/(2*(t:ℝ)))/(2*(t:ℝ))
end
end du
end
section
namespace du.ey
open Finset da aE Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable{V E:Type*}[Fintype V][NormedAddCommGroup E][InnerProductSpace ℝ E]{S:Finset (Perm V)}{T:ℕ}(M:ey S E T)
lemma jq{A:Type*}[Fintype A](w:A→ℝ)(f:A→E)
  (hw:∀a,0≤w a){C:ℝ}(ht:∑a,w a=1)(hf:∀a, ‖f a‖ ≤C):
  ‖∑a,w a•f a‖ ≤C:=by
 refine(norm_sum_le _ _).trans ?_
 calc
  _≤∑a,w a*C:=by
   refine sum_le_sum fun a _=> ?_
   rw[norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw _)]
   exact mul_le_mul_of_nonneg_left (hf a) (hw a)
  _=C:=by rw[←sum_mul,ht,one_mul]
lemma sj:0≤M.uE:=norm_nonneg _
lemma pC{t:ℕ}(ht:t≤T)(hp:0<T):
  √(t:ℝ)*M.uE≤((T:ℝ)^19)⁻¹:=by
 have hn:(0:ℝ)<T:=by exact_mod_cast hp
 refine(mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr ht)) M.sj).trans ?_
 apply le_of_sq_le_sq _ (by positivity)
 rw[mul_pow,sq_sqrt hn.le,inv_pow,←one_div,le_div_iff₀ (by positivity)]
 refine le_trans (le_of_eq ?_) M.a8
 unfold uE
 ring
end
end du.ey
end
section
namespace jr
open Finset
open scoped RealInnerProductSpace
variable{J E:Type*}[Fintype J][NormedAddCommGroup E][InnerProductSpace ℝ E]
lemma od(e:OrthonormalBasis J ℝ E)(B:E→L[ℝ] E):
  ‖B‖^2≤∑j, ‖B (e j)‖^2:=by
 have ht:0≤∑j, ‖B (e j)‖^2:=sum_nonneg fun _ _=>sq_nonneg _
 apply(Real.le_sqrt (norm_nonneg _) ht).mp
 refine B.opNorm_le_bound (by positivity) fun x=> ?_
 have h (y:E):∑j, ⟪e j,y⟫•B (e j)=B y:=by
  simpa only[map_sum,map_smul]using congrArg B (e.sum_repr' y)
 have hh:=norm_sum_le (univ:Finset J) fun j=> ⟪e j,x⟫•B (e j)
 rw[h]at hh
 simp only[norm_smul,Real.norm_eq_abs]at hh
 refine hh.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
 rw[mul_pow,Real.sq_sqrt ht,mul_comm]
 have hc:=sum_mul_sq_le_sq_mul_sq univ (fun j=> |⟪e j,x⟫|) (fun j=> ‖B (e j)‖)
 simpa only[sq_abs,e.sum_sq_inner_right]using hc
end jr
end
section
namespace jr
open Finset Module Submodule
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section
variable{J E:Type*}[Fintype J][NormedAddCommGroup E][InnerProductSpace ℝ E](e:OrthonormalBasis J ℝ E)(S:Finset J)
def slice:Submodule ℝ E:=span ℝ (Set.range fun j:↥S=>e j.val)
lemma oe:finrank ℝ (slice e S)=S.card:=by
 have h:LinearIndependent ℝ (fun j:↥S=>e j.val):=
  e.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
 rw[slice,finrank_span_eq_card h,Fintype.card_coe]
variable[FiniteDimensional ℝ E]
lemma eU{j:J}(hj:j∈S):(slice e S).starProjection (e j)=e j:=by
 apply starProjection_eq_self_iff.mpr
 exact subset_span ⟨⟨j,hj⟩,rfl⟩
lemma ej{j:J}(hj:j∉S):(slice e S).starProjection (e j)=0:=by
 have lf:slice e S≤(ℝ∙e j)ᗮ:=by
  apply span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact mem_orthogonal_singleton_iff_inner_right.mpr
   (e.inner_eq_zero (by rintro rfl;exact hj k.property))
 have ho:e j∈(slice e S)ᗮ:=by
  rw[mem_orthogonal']
  exact fun _ hx=>mem_orthogonal_singleton_iff_inner_right.mp (lf hx)
 rw[starProjection_apply,orthogonalProjectionOnto_apply_of_mem_orthogonal ho,Submodule.coe_zero]
lemma js (x:E):
  ‖(slice e S).starProjection x‖^2=∑j∈S, ⟪e j,x⟫^2:=by
 rw[←e.sum_sq_inner_right]
 simp_rw[←inner_starProjection_left_eq_right]
 have hm (j) (hj:j∉S): ⟪(slice e S).starProjection (e j),x⟫^2=0:=by
  rw[ej e S hj,inner_zero_left];norm_num
 rw[←sum_subset (subset_univ S) (fun j _ hj=>hm j hj)]
 exact sum_congr rfl fun j hj=>by rw[eU e S hj]
lemma ik(V:E≃ₗᵢ[ℝ] E):
  ∑j, ‖(slice e S).starProjection (V (e j))‖^2=(S.card:ℝ):=by
 simp_rw[js]
 rw[sum_comm]
 have h (k:J):∑j, ⟪e k,V (e j)⟫^2=1:=by
  have he (j): ⟪e k,V (e j)⟫= ⟪V.symm (e k),e j⟫:=by
   rw[V.symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm]
  simp_rw[he,e.sum_sq_inner_left,V.symm.norm_map,e.norm_eq_one,one_pow]
 simp_rw[h]
 simp
end
end jr
end
section
namespace jr
open Finset
variable{J:Type*}[Fintype J]{θ:J→ℝ}{h:ℝ}
lemma il(uh:∀j,0≤θ j)(ht:∑j,θ j≤1)(hh:0<h)
  (S:Finset J)(hl:∀j∈S,h/2≤θ j):
  (S.card:ℝ)≤2/h:=by
 have hs:=sum_le_sum hl
 rw[sum_const,nsmul_eq_mul]at hs
 have hu:=sum_le_univ_sum_of_nonneg (s:=S) (f:=θ) fun j=>uh j
 rw[le_div_iff₀ hh]
 linarith only[hs,hu,ht]
lemma uF(uh:∀j,0≤θ j)(ht:∑j,θ j≤1)(hh:0<h)(dU:h≤1)
  (he:∃j,θ j=h):
  ∃(S:Finset J) (a:ℝ),1≤S.card∧(S.card:ℝ)≤2/h∧h/2≤a∧
   (∀j∈S,a+h^2/6≤θ j)∧(∀j∉S,θ j≤a):=by
 classical
 let T:=univ.filter (fun j=>h/2≤θ j)
 have ed:(T.card:ℝ)*h≤2:=(le_div_iff₀ hh).mp
  (il uh ht hh T fun _ hj=>(mem_filter.mp hj).2)
 let a (i:Fin (T.card+1)):ℝ:=h/2+(i.val:ℝ)*(h^2/6)
 have sm (i):h/2≤a i:=le_add_of_nonneg_right (by positivity)
 have tf (i:Fin (T.card+1)):a i+h^2/6≤h:=by
  have hi:(i.val:ℝ)≤T.card:=by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hp:=mul_le_mul_of_nonneg_right hi (sq_nonneg h)
  unfold a
  linarith only[hp,mul_le_mul_of_nonneg_right ed hh.le,mul_le_mul_of_nonneg_left dU hh.le]
 have hn:∃i,∀j,a i<θ j→a i+h^2/6≤θ j:=by
  by_contra! hf
  choose p hp hq using hf
  have v5 (i):p i∈T:=mem_filter.mpr ⟨mem_univ _,(sm i).trans (hp i).le⟩
  let q (i):↥T:=⟨p i,v5 i⟩
  have ri:StrictMono (θ∘Subtype.val∘q):=by
   intro i j iO
   change θ (p i)<θ (p j)
   refine(hq i).trans_le (le_trans ?_ (hp j).le)
   have uG:(i.val:ℝ)+1≤j.val:=by exact_mod_cast Nat.succ_le_of_lt iO
   unfold a
   linarith only[mul_le_mul_of_nonneg_right uG (sq_nonneg h)]
  have bI:=Fintype.card_le_of_injective q
   (fun i j iO=>ri.injective (congrArg (θ∘Subtype.val) iO))
  rw[Fintype.card_fin,Fintype.card_coe]at bI
  omega
 obtain⟨i,hi⟩:=hn
 let S:=univ.filter (fun j=>a i<θ j)
 have hs:S.Nonempty:=by
  obtain⟨j,hj⟩:=he
  exact⟨j,mem_filter.mpr ⟨mem_univ _,by rw[hj];linarith only[tf i,sq_pos_of_pos hh]⟩⟩
 have hm (j) (hj:j∈S):a i<θ j:=(mem_filter.mp hj).2
 refine⟨S,a i,card_pos.mpr hs,il uh ht hh S (fun j hj=>
  (sm i).trans (hm j hj).le),sm i,fun j hj=>hi j (hm j hj),?_⟩
 intro j hj
 exact le_of_not_gt fun uD=>hj (mem_filter.mpr ⟨mem_univ _,uD⟩)
end jr
end
section
namespace jr
open Finset Module
noncomputable section
variable{J E:Type*}[Fintype J][NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E](e:OrthonormalBasis J ℝ E)(S:Finset J)(V:E≃ₗᵢ[ℝ] E){θ:J→ℝ}{a h:ℝ}
def cY(U:Submodule ℝ E)(V:E≃ₗᵢ[ℝ] E):E→L[ℝ] E:=
 U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
  V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection
lemma ll(U:Submodule ℝ E)(x:E):
  cY U V x=U.starProjection (V x)-V (U.starProjection x):=rfl
lemma sh(q6:∀j∈S,a+h^2/6≤θ j)(oa:∀j∉S,θ j≤a)(j:J):
  θ j* ‖(slice e S).starProjection (V (e j))‖^2+
   h^2/12* ‖cY (slice e S) V (e j)‖^2≤
  θ j* ‖(slice e S).starProjection (e j)‖^2+
   (a+h^2/12)*(‖(slice e S).starProjection (V (e j))‖^2 -
     ‖(slice e S).starProjection (e j)‖^2):=by
 rw[ll]
 by_cases hj:j∈S
 ·rw[eU e S hj,e.norm_eq_one,norm_sub_rev]
  have he:=(slice e S).norm_sq_eq_add_norm_sq_starProjection (V (e j))
  rw[Submodule.starProjection_orthogonal_val,V.norm_map,e.norm_eq_one,one_pow]at he
  have hs:=sq_nonneg ‖V (e j)-(slice e S).starProjection (V (e j))‖
  rw[show ‖V (e j)-(slice e S).starProjection (V (e j))‖^2=
   1- ‖(slice e S).starProjection (V (e j))‖^2 by linarith only[he]]at hs⊢
  linarith only[mul_nonneg (sub_nonneg.mpr (q6 j hj)) hs]
 ·rw[ej e S hj,map_zero,sub_zero,norm_zero]
  linarith only[mul_nonneg (sub_nonneg.mpr (oa j hj))
   (sq_nonneg ‖(slice e S).starProjection (V (e j))‖)]
lemma jt:∑j, ‖(slice e S).starProjection (e j)‖^2=(S.card:ℝ):=
 ik e S (LinearIsometryEquiv.refl ℝ E)
lemma og(q6:∀j∈S,a+h^2/6≤θ j)(oa:∀j∉S,θ j≤a):
  (∑j,θ j* ‖(slice e S).starProjection (V (e j))‖^2)+
    h^2/12* ‖cY (slice e S) V‖^2≤
  ∑j,θ j* ‖(slice e S).starProjection (e j)‖^2:=by
 have ht:=sum_le_sum (s:=univ) fun j _=>sh e S V q6 oa j
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
  ik,jt,sub_self,mul_zero,add_zero]at ht
 exact(add_le_add le_rfl (mul_le_mul_of_nonneg_left (od e _) (by positivity))).trans ht
lemma mK(q6:∀j∈S,a+h^2/6≤θ j)(ha:h/2≤a):
  (S.card:ℝ)*h/2≤∑j,θ j* ‖(slice e S).starProjection (e j)‖^2:=by
 have hh (j:J):(h/2)*‖(slice e S).starProjection (e j)‖^2≤
   θ j* ‖(slice e S).starProjection (e j)‖^2:=by
  by_cases hj:j∈S
  ·exact mul_le_mul_of_nonneg_right (by linarith only[q6 j hj,ha,sq_nonneg h]) (sq_nonneg _)
  ·simp[ej e S hj]
 have ht:=sum_le_sum (s:=univ) (fun j _=>hh j)
 rw[←mul_sum,jt]at ht
 linarith only[ht]
end
end jr
end
section
namespace jr
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable{I E J:Type*}[Fintype I][Fintype J][NormedAddCommGroup E][InnerProductSpace ℝ E]
def bo(f:I→E)(w:I→ℝ):E→ₗ[ℝ] E where
 toFun x:=∑i,(w i* ⟪x,f i⟫)•f i
 map_add' x y:=by simp only[inner_add_left,mul_add,add_smul,sum_add_distrib]
 map_smul' c x:=by
  simp only[real_inner_smul_left,RingHom.id_apply,smul_sum,smul_smul]
  exact sum_congr rfl fun i _=>by rw[mul_left_comm]
lemma dq(f:I→E)(w:I→ℝ):(bo f w).IsSymmetric:=by
 intro x y
 simp only[bo,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_sum,
  real_inner_smul_left,real_inner_smul_right]
 exact sum_congr rfl fun i _=>by rw[real_inner_comm y (f i)];ring
lemma k0(f:I→E)(w:I→ℝ)(x:E):
  ∑i,w i* ⟪x,f i⟫^2= ⟪x,bo f w x⟫:=by
 simp only[bo,LinearMap.coe_mk,AddHom.coe_mk,inner_sum,real_inner_smul_right,sq,mul_assoc]
structure dv(f:I→E)(w:I→ℝ)(e:OrthonormalBasis J ℝ E)(θ:J→ℝ):Prop where
 a0:∀j,0≤θ j
 trace:∑j,θ j≤1
 eval:∀x:E,∑i,w i* ⟪x,f i⟫^2=∑j,θ j* ⟪x,e j⟫^2
 mL:∀j,∑i,w i* ⟪e j,f i⟫^2=θ j
lemma qr[FiniteDimensional ℝ E](f:I→E)(w:I→ℝ)
  (hw:∀i,0≤w i)(hm:∑i,w i* ‖f i‖^2≤1):
  ∃(e:OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (θ:Fin (finrank ℝ E)→ℝ),
   dv f w e θ:=by
 let s:=dq f w
 let e:=s.eigenvectorBasis rfl
 let θ:=s.eigenvalues rfl
 have sn (j):bo f w (e j)=θ j•e j:=by
  simpa only[RCLike.ofReal_real_eq_id,id_eq]using s.apply_eigenvectorBasis rfl j
 have mL (j):∑i,w i* ⟪e j,f i⟫^2=θ j:=by
  rw[k0,sn,real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one]
  ring
 refine⟨e,θ,?_,?_,?_,mL⟩
 ·intro j
  rw[←mL]
  exact sum_nonneg fun i _=>mul_nonneg (hw i) (sq_nonneg _)
 ·simp_rw[←mL]
  rw[sum_comm]
  simp_rw[←mul_sum,e.sum_sq_inner_right]
  exact hm
 ·intro x
  rw[k0,←e.sum_inner_mul_inner x (bo f w x)]
  refine sum_congr rfl fun j _=> ?_
  rw[←s (e j) x,sn,real_inner_smul_left,real_inner_comm x (e j)]
  ring
lemma dv.v7{f:I→E}{w:I→ℝ}{e:OrthonormalBasis J ℝ E}{θ:J→ℝ}
  (H:dv f w e θ):
  ∃h:ℝ,0≤h∧h≤1∧
   (∀x:E,∑i,w i* ⟪x,f i⟫^2≤h* ‖x‖^2)∧(0<h→∃j,θ j=h):=by
 classical
 let S:=insert 0 (univ.image θ)
 have hs:(0:ℝ)∈S:=mem_insert_self _ _
 let h:=S.max' ⟨0,hs⟩
 have hm:h∈S:=max'_mem S _
 have he (hp:0<h):∃j,θ j=h:=by
  obtain⟨j,_,hj⟩:=mem_image.mp ((mem_insert.mp hm).resolve_left hp.ne')
  exact⟨j,hj⟩
 refine⟨h,le_max' _ _ hs,?_,?_,he⟩
 ·by_cases hp:0<h
  ·obtain⟨j,hj⟩:=he hp
   rw[←hj]
   exact(single_le_sum (f:=θ) (fun i _=>H.a0 i) (mem_univ j)).trans H.trace
  ·linarith only[hp]
 ·intro x
  rw[H.eval,←e.sum_sq_inner_left x,mul_sum]
  refine sum_le_sum fun j _=>mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact le_max' S _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))
end
end jr
end
section
namespace jr
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable{I E J:Type*}[Fintype I][Fintype J][NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
lemma dv.pg{f:I→E}{w:I→ℝ}{e:OrthonormalBasis J ℝ E}{θ:J→ℝ}
  (H:dv f w e θ)(S:Finset J)(V:E≃ₗᵢ[ℝ] E):
  ∑i,w i* ‖(slice e S).starProjection (V (f i))‖^2=
   ∑j,θ j* ‖(slice e S).starProjection (V (e j))‖^2:=by
 have he (k) (x:E): ⟪e k,V x⟫= ⟪V.symm (e k),x⟫:=by
  rw[V.symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm]
 simp_rw[js,he,mul_sum]
 conv_lhs=>rw[sum_comm]
 conv_rhs=>rw[sum_comm]
 exact sum_congr rfl fun k _=>H.eval _
lemma dv.k1{f:I→E}{w:I→ℝ}{e:OrthonormalBasis J ℝ E}{θ:J→ℝ}
  (H:dv f w e θ)(S:Finset J):
  ∑i,w i* ‖(slice e S).starProjection (f i)‖^2=
   ∑j,θ j* ‖(slice e S).starProjection (e j)‖^2:=
 H.pg S (LinearIsometryEquiv.refl ℝ E)
def dh(f:I→E)(w:I→ℝ)(h:ℝ)(U:Submodule ℝ E):Prop:=
 1≤finrank ℝ U∧(finrank ℝ U:ℝ)≤2/h∧
 (finrank ℝ U:ℝ)*h/2≤∑i,w i* ‖U.starProjection (f i)‖^2∧
 ∀V:E≃ₗᵢ[ℝ] E,(∑i,w i* ‖U.starProjection (V (f i))‖^2)+
  h^2/12* ‖cY U V‖^2≤∑i,w i* ‖U.starProjection (f i)‖^2
lemma qs (f:I→E)(w:I→ℝ)(hw:∀i,0≤w i)
  (hm:∑i,w i* ‖f i‖^2≤1):
  ∃h:ℝ,0≤h∧h≤1∧(∀x:E,∑i,w i* ⟪x,f i⟫^2≤h* ‖x‖^2)∧
   (0<h→(∃x:E, ‖x‖ =1∧∑i,w i* ⟪x,f i⟫^2=h)∧
     ∃U:Submodule ℝ E,dh f w h U):=by
 obtain⟨e,θ,H⟩:=qr f w hw hm
 obtain⟨h,hl,hu,hx,he⟩:=H.v7
 refine⟨h,hl,hu,hx,?_⟩
 intro hp
 obtain⟨j,hj⟩:=he hp
 obtain⟨S,a,hs,ht,ha,q6,oa⟩:=uF H.a0 H.trace hp hu (he hp)
 refine⟨⟨e j,e.norm_eq_one j,(H.mL j).trans hj⟩,slice e S,?_⟩
 unfold dh
 rw[oe]
 refine⟨hs,ht,?_,?_⟩
 ·rw[H.k1]
  exact mK e S q6 ha
 ·intro V
  rw[H.pg,H.k1]
  exact og e S V q6 oa
end
end jr
end
section
namespace du
open Real
variable{n T r:ℕ}
lemma gO (hn : 2 ≤ n) (ht : n^10 ≤ T) (hr : r ≤ n^3) :
  (n.factorial:ℝ)^4*2*r*(2*exp (-(T:ℝ)/2))<1:=by
 have b7:(2:ℝ)≤n:=by exact_mod_cast hn
 have v8:(0:ℝ)<n:=by linarith
 have hf:(n.factorial:ℝ)≤(n:ℝ)^n:=by exact_mod_cast n.factorial_le_pow
 have mo:(r:ℝ)≤(n:ℝ)^3:=by exact_mod_cast hr
 have h4:(4:ℝ)≤(n:ℝ)^2:=by nlinarith
 have tg:(n.factorial:ℝ)^4*2*r*2≤(n:ℝ)^(n*4+5):=by
  calc
   _=(n.factorial:ℝ)^4*r*4:=by ring
   _≤((n:ℝ)^n)^4*n^3*n^2:=
    mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hf 4) mo
          (by positivity) (by positivity)) h4 (by norm_num) (by positivity)
   _=_:=by rw[pow_add,pow_mul];ring
 have th:(n:ℝ)^2*2^8≤T:=by
  calc
   _≤(n:ℝ)^2*n^8:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) b7 8) (by positivity)
   _=(n:ℝ)^10:=by ring
   _≤T:=by exact_mod_cast ht
 have he:(n:ℝ)^(n*4+5)<exp ((T:ℝ)/2):=by
  rw[←log_lt_iff_lt_exp (by positivity),log_pow,Nat.cast_add,Nat.cast_mul,
   Nat.cast_ofNat,Nat.cast_ofNat]
  have pD:=log_le_sub_one_of_pos v8
  nlinarith only[th,b7,mul_le_mul_of_nonneg_left pD
   (by positivity:0≤(n:ℝ)*4+5)]
 rw[neg_div,exp_neg,←mul_assoc,←div_eq_mul_inv,div_lt_one (exp_pos _)]
 exact tg.trans_lt he
end du
end
end aa
namespace aa
section
namespace aE
open Finset
variable{p:ℕ}{Z B r δ z:ℝ}
def offset (B:ℝ)(p:ℕ):ℝ:=(100*B*p)^4
lemma dw(hB:1≤B)(hp:1≤p):0<offset B p:=by
 unfold offset
 have:(0:ℝ)<p:=Nat.cast_pos.mpr hp
 positivity
lemma fu(hB:1≤B)(hp:1≤p):
  10*(p:ℝ)^2*(B^2+1)^2≤offset B p:=by
 have c5:(1:ℝ)≤p:=by exact_mod_cast hp
 have hh:B^2+1≤2*B^2:=by linarith only[one_le_pow₀ hB (n:=2)]
 calc
  _≤10*(p:ℝ)^4*(2*B^2)^2:=
   mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c5 (by decide:2≤4)) (by norm_num))
    (pow_le_pow_left₀ (by positivity) hh 2) (by positivity) (by positivity)
  _=40*(B^4*(p:ℝ)^4):=by ring
  _≤100^4*(B^4*(p:ℝ)^4):=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  _=_:=by unfold offset;ring
lemma mM(hB:1≤B)(hp:1≤p)(hz:r^2+offset B p≤Z)
  (hd:-(2*r*B+1/2)≤δ):Z/2≤Z+(p:ℝ)*δ:=by
 have c5:(1:ℝ)≤p:=by exact_mod_cast hp
 have aP:4*(p:ℝ)^2*B^2+p≤10*(p:ℝ)^2*(B^2+1)^2:=by
  have aj:(p:ℝ)≤(p:ℝ)^2:=by nlinarith only[c5]
  linarith only[aj,sq_nonneg (p:ℝ),
   mul_nonneg (sq_nonneg (p:ℝ)) (sq_nonneg B),
   mul_nonneg (sq_nonneg (p:ℝ)) (show 0≤B^4 by positivity)]
 linarith only[aP.trans (fu hB hp),hz,sq_nonneg (r-2*(p:ℝ)*B),
  mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p)]
lemma pE{p:ℕ}(hz:0<1+z)
  (hl:1/2≤1+(p:ℝ)*z):
  ((1+z)^p)⁻¹≤1-(p:ℝ)*z+2*((p:ℝ)*z)^2:=by
 have ht:0<1+(p:ℝ)*z:=by linarith only[hl]
 calc
  _≤(1+(p:ℝ)*z)⁻¹:=by
   rw[←one_div,←one_div]
   exact one_div_le_one_div_of_le ht (one_add_mul_le_pow (by linarith only[hz]) p)
  _=1-(p:ℝ)*z+((p:ℝ)*z)^2/(1+(p:ℝ)*z):=by
   field_simp
   ring
  _≤_:=by
   apply add_le_add_right
   rw[div_le_iff₀ ht]
   linarith only[mul_le_mul_of_nonneg_left hl (sq_nonneg ((p:ℝ)*z))]
lemma iP(hz:0<Z)(hd:0<Z+δ)
  (hl:Z/2≤Z+(p:ℝ)*δ):
  ((Z+δ)^p)⁻¹ ≤ (Z^p)⁻¹ *
    (1-((p:ℝ)/Z)*δ+2*((p:ℝ)/Z)^2*δ^2):=by
 have hx:Z*(1+δ/Z)=Z+δ:=by field_simp
 have hy:Z*(1+(p:ℝ)*(δ/Z))=Z+(p:ℝ)*δ:=by field_simp
 have ha:0<1+δ/Z:=pos_of_mul_pos_right (hx.symm▸hd) hz.le
 have hb:1/2≤1+(p:ℝ)*(δ/Z):=by
  apply le_of_mul_le_mul_left _ hz
  linarith only[hy,hl]
 rw[←hx,mul_pow,mul_inv]
 refine mul_le_mul_of_nonneg_left ((pE ha hb).trans_eq ?_) (by positivity)
 ring
end aE
end
section
namespace aE
open Finset
variable{A:Type*}[Fintype A]{p:ℕ}{Z M Q r B:ℝ}
lemma ln(hz:0<Z)(hm:2/5≤M)(hq:5*(p:ℝ)*Q≤Z):
  1-((p:ℝ)/Z)*M+2*((p:ℝ)/Z)^2*Q≤1:=by
 have h:(p:ℝ)/Z*(2*Q)≤M:=by
  rw[div_mul_eq_mul_div,div_le_iff₀ hz]
  linarith only[hq,hz,mul_le_mul_of_nonneg_right hm hz.le]
 linarith only[mul_le_mul_of_nonneg_left h (by positivity:0≤(p:ℝ)/Z)]
lemma km(hB:1≤B)(hp:1≤p)(hz:r^2+offset B p≤Z)
  {D:ℝ}(hd:D≤r^2/(50*p))
  (hq:Q≤8*D+2*(B^2+1)^2):
  5*(p:ℝ)*Q≤Z:=by
 have c5:(1:ℝ)≤p:=by exact_mod_cast hp
 rw[le_div_iff₀ (by positivity)]at hd
 have h:(p:ℝ)≤(p:ℝ)^2:=by nlinarith only[c5]
 linarith only[hd,hz,fu hB hp,sq_nonneg r,
  mul_le_mul_of_nonneg_left h (sq_nonneg (B^2+1)),
  mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg p)]
lemma pF(w Δ:A→ℝ)(hw:∀a,0≤w a)(ht:∑a,w a=1)
  (hz:0<Z)
  (hd:∀a,w a≠0→0<Z+Δ a)
  (hl:∀a,w a≠0→Z/2≤Z+(p:ℝ)*Δ a)
  (hm:2/5≤∑a,w a*Δ a)(hq:5*(p:ℝ)*(∑a,w a*(Δ a)^2)≤Z):
  (∑a,w a*((Z+Δ a)^p)⁻¹)≤(Z^p)⁻¹:=by
 let t:=(p:ℝ)/Z
 have hu (a:A):w a*((Z+Δ a)^p)⁻¹≤(Z^p)⁻¹*
   (w a-t*(w a*Δ a)+(2*t^2)*(w a*(Δ a)^2)):=by
  by_cases ha:w a=0
  ·simp[ha]
  refine(mul_le_mul_of_nonneg_left
   (iP hz (hd _ ha) (hl _ ha)) (hw a)).trans_eq ?_
  unfold t
  ring
 apply(sum_le_sum (s:=univ) fun a _=>hu a).trans
 rw[←mul_sum,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,ht]
 exact mul_le_of_le_one_right (by positivity) (ln hz hm hq)
end aE
end
section
namespace aE
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable{A E:Type*}[Fintype A][NormedAddCommGroup E][InnerProductSpace ℝ E]{p m:ℕ}{B:ℝ}
def dX(x y:E):ℝ:=2*⟪x,y⟫+ ‖y‖^2-1/2
lemma mN(x y:E)(O:E≃ₗᵢ[ℝ] E):
  ‖x+O y‖^2= ‖x‖^2+dX (O.symm x) y+1/2:=by
 have he: ⟪O.symm x,y⟫= ⟪x,O y⟫:=by
  rw[←O.inner_map_map,O.apply_symm_apply]
 rw[norm_add_sq_real,O.norm_map,dX,he]
 ring
lemma oh(x y:E)(hy: ‖y‖ ≤B):
  -(2*‖x‖*B+1/2)≤dX x y:=by
 have h:=(abs_le.mp (abs_real_inner_le_norm x y)).1
 unfold dX
 linarith only[h,mul_le_mul_of_nonneg_left hy (norm_nonneg x),sq_nonneg ‖y‖]
lemma oi(x y:E)(hy: ‖y‖ ≤B):
  dX x y^2≤8*⟪x,y⟫^2+2*(B^2+1)^2:=by
 have h: |‖y‖^2-1/2| ≤B^2+1:=by
  rw[abs_le]
  constructor
  ·linarith only[sq_nonneg B,sq_nonneg ‖y‖]
  ·linarith only[pow_le_pow_left₀ (norm_nonneg y) hy 2]
 have hh:=pow_le_pow_left₀ (abs_nonneg _) h 2
 rw[sq_abs]at hh
 unfold dX
 linarith only[hh,sq_nonneg (2*⟪x,y⟫-(‖y‖^2-1/2))]
lemma oj(w:A→ℝ)(Y:A→E)(x:E)(ht:∑a,w a=1)
  (hx: ‖x‖ ≤2*(m:ℝ)*B)
  (hm:(m:ℝ)*B*‖∑a,w a•Y a‖ ≤1/10)
  (hv:3/2≤∑a,w a* ‖Y a‖^2):
  2/5≤∑a,w a*dX x (Y a):=by
 let M:=∑a,w a•Y a
 have hi:=(abs_le.mp (abs_real_inner_le_norm x M)).1
 have h:-(2/10:ℝ)≤ ⟪x,M⟫:=by
  have v9:(m:ℝ)*B*‖M‖ ≤1/10:=hm
  linarith only[hi,v9,mul_le_mul_of_nonneg_right hx (norm_nonneg M)]
 have he (a:A):w a*dX x (Y a)=
   2*⟪x,w a•Y a⟫+w a* ‖Y a‖^2-w a*(1/2):=by
  rw[dX,real_inner_smul_right]
  ring
 simp only[he,sum_sub_distrib,sum_add_distrib,←mul_sum,←inner_sum,←sum_mul,ht]
 unfold M at h
 linarith only[h,hv]
lemma om(w:A→ℝ)(Y:A→E)(x:E)
  (hw:∀a,0≤w a)(ht:∑a,w a=1)
  (hb:∀a,w a≠0→ ‖Y a‖ ≤B):
  (∑a,w a*(dX x (Y a))^2)≤
    8*(∑a,w a* ⟪x,Y a⟫^2)+2*(B^2+1)^2:=by
 have h (a:A):
   w a*(dX x (Y a))^2≤8*(w a* ⟪x,Y a⟫^2)+w a*(2*(B^2+1)^2):=by
  by_cases ha:w a=0
  ·simp[ha]
  exact(mul_le_mul_of_nonneg_left (oi x (Y a) (hb _ ha)) (hw a)).trans_eq (by ring)
 have hu:=sum_le_sum (s:=univ) fun a _=>h a
 rw[sum_add_distrib,←mul_sum,←sum_mul,ht,one_mul]at hu
 exact hu
end
end aE
end
section
namespace aE
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable{A E:Type*}[Fintype A][NormedAddCommGroup E][InnerProductSpace ℝ E]{w:A→ℝ}{Y:A→E}{p m:ℕ}{B:ℝ}
structure rY(w:A→ℝ)(Y:A→E)(m p:ℕ)(B:ℝ):Prop where
 nn:∀a,0≤w a
 aT:∑a,w a=1
 eV:1≤p
 ez:1≤B
 c6:∀a,w a≠0→ ‖Y a‖ ≤B
 a8:(m:ℝ)*B*‖∑a,w a•Y a‖ ≤1/10
 dx:3/2≤∑a,w a* ‖Y a‖^2
 gP:∀x:E,(∑a,w a* ⟪x,Y a⟫^2)≤ ‖x‖^2/(50*p)
def ax(B:ℝ)(p k:ℕ)(x:E):= ‖x‖^2+offset B p+(k:ℝ)/2
def bK(B:ℝ)(p k:ℕ)(x:E):=((ax B p k x)^p)⁻¹
omit [InnerProductSpace ℝ E]in
lemma cZ(hB:1≤B)(hp:1≤p)(k:ℕ)(x:E):
  0<ax B p k x:=by
 have:=dw hB hp
 unfold ax
 positivity
lemma ip(B:ℝ)(p k:ℕ)(x y:E)(O:E≃ₗᵢ[ℝ] E):
  ax B p k (x+O y)=ax B p (k+1) x+dX (O.symm x) y:=by
 unfold ax
 rw[mN,Nat.cast_add,Nat.cast_one]
 ring
lemma aB(h:rY w Y m p B)(k:ℕ)(x:E)(O:E≃ₗᵢ[ℝ] E)
  (hx: ‖x‖ ≤2*(m:ℝ)*B):
  (∑a,w a*bK B p k (x+O (Y a)))≤bK B p (k+1) x:=by
 let Z:=ax B p (k+1) x
 have eJ:=cZ h.ez h.eV (k+1) x
 have hz: ‖O.symm x‖^2+offset B p≤Z:=by
  rw[O.symm.norm_map]
  exact le_add_of_nonneg_right (by positivity)
 have kc: ‖O.symm x‖ ≤2*(m:ℝ)*B:=by rwa[O.symm.norm_map]
 unfold bK
 simp_rw[ip]
 refine pF w (fun a=>dX (O.symm x) (Y a)) h.nn h.aT eJ ?_ ?_
  (oj w Y _ h.aT kc h.a8 h.dx)
  (km h.ez h.eV hz (h.gP _) (om w Y _ h.nn h.aT h.c6))
 ·intro a _
  rw[←ip]
  exact cZ h.ez h.eV _ _
 ·intro a ha
  exact mM h.ez h.eV hz (oh _ _ (h.c6 a ha))
end
end aE
end
section
namespace aE
open Finset da
variable{A E:Type*}[Fintype A][NormedAddCommGroup E][InnerProductSpace ℝ E]{w:A→ℝ}{Y:A→E}{p m:ℕ}{B:ℝ}{X:∀j:ℕ,(Fin j→A)→E}
lemma qt(h:rY w Y m p B)(aP:∀q,X 0 q=0)
  (hX:cG Y X m){j:ℕ}(hj:j≤ m)(q:Fin j→A)
  (hq:aK w q≠0): ‖X j q‖ ≤(j:ℝ)*B:=by
 induction j with
 | zero=>simp[aP]
 | succ j ih=>
  obtain⟨⟨a,q⟩,rfl⟩:=(Fin.snocEquiv (fun _:Fin (j+1)=>A)).surjective q
  change aK w (a3 q a)≠0 at hq
  rw[dW]at hq
  have ft:=left_ne_zero_of_mul hq
  have ha:=right_ne_zero_of_mul hq
  obtain⟨O,hO⟩:=hX j hj q
  change ‖X (j+1) (a3 q a)‖ ≤_
  rw[hO,Nat.cast_succ,add_mul,one_mul]
  apply le_trans (norm_add_le _ _)
  rw[O.norm_map]
  exact add_le_add (ih (by omega) q ft) (h.c6 a ha)
lemma ju(h:rY w Y m p B)(aP:∀q,X 0 q=0)
  (hX:cG Y X m)(c:E)(hc: ‖c‖ ≤(m:ℝ)*B)(j:ℕ)(hj:j≤ m):
  (∑q,aK w q*bK B p (m-j) (X j q-c))≤bK B p m (0:E):=by
 induction j with
 | zero=>
  simp_rw[aP,Nat.sub_zero]
  rw[←sum_mul,bY w h.aT,one_mul]
  have lf:ax B p m (0:E)≤ax B p m (0-c):=by
   unfold ax
   rw[norm_zero]
   exact add_le_add_left (add_le_add_left (pow_le_pow_left₀ le_rfl (norm_nonneg _) 2) _) _
  unfold bK
  rw[←one_div,←one_div]
  exact one_div_le_one_div_of_le (pow_pos (cZ h.ez h.eV m (0:E)) p)
   (pow_le_pow_left₀ (cZ h.ez h.eV m (0:E)).le lf p)
 | succ j ih=>
  rw[dt w (fun q=>bK B p (m-(j+1)) (X (j+1) q-c))]
  refine le_trans ?_ (ih (by omega))
  refine sum_le_sum fun q _=> ?_
  by_cases hq:aK w q=0
  ·simp[hq]
  obtain⟨O,hO⟩:=hX j hj q
  have hx: ‖X j q‖ ≤(m:ℝ)*B:=(qt h aP hX (by omega) q hq).trans
   (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zero_le_one.trans h.ez))
  apply mul_le_mul_of_nonneg_left _ (ch w h.nn q)
  have hu: ‖X j q-c‖ ≤2*(m:ℝ)*B:=by
   linarith only[norm_sub_le (X j q) c,hx,hc]
  have he (a):X (j+1) (a3 q a)-c=X j q-c+O (Y a):=by
   rw[hO,add_sub_right_comm]
  simp_rw[he]
  rw[show m-j=m-(j+1)+1 by omega]
  exact aB h _ _ O hu
end aE
end
section
namespace aE
open Finset da
open scoped RealInnerProductSpace
variable{A E:Type*}[Fintype A][NormedAddCommGroup E][InnerProductSpace ℝ E]{w:A→ℝ}{Y:A→E}{p m:ℕ}{B:ℝ}{X:∀j:ℕ,(Fin j→A)→E}
omit [InnerProductSpace ℝ E]in
lemma f8(hB:1≤B)(hp:1≤p)(x:E)(hx: ‖x‖ ≤1):
  1≤(offset B p+1)^p*bK B p 0 x:=by
 have h:ax B p 0 x≤offset B p+1:=by
  unfold ax
  rw[Nat.cast_zero,zero_div,add_zero,add_comm]
  exact add_le_add_right ((pow_le_pow_left₀ (norm_nonneg x) hx 2).trans_eq (one_pow _)) _
 have he:=cZ hB hp 0 x
 rw[bK,←div_eq_mul_inv,one_le_div (pow_pos he p)]
 exact pow_le_pow_left₀ he.le h p
lemma f9(h:rY w Y m p B)(aP:∀q,X 0 q=0)
  (hX:aE.cG Y X m)(c:E)(hc: ‖c‖ ≤(m:ℝ)*B):
  (∑q,if ‖X m q-c‖ ≤1 then aK w q else 0)≤
    ((offset B p+1)/(offset B p+(m:ℝ)/2))^p:=by
 let C:=(offset B p+1)^p
 have eJ:=dw h.ez h.eV
 have hC:0≤C:=by unfold C;positivity
 have hq (q:Fin m→A):(if ‖X m q-c‖ ≤1 then aK w q else 0)≤
   C*(aK w q*bK B p 0 (X m q-c)):=by
  have hw:=ch w h.nn q
  split
  ·rename_i hx
   rw[mul_left_comm]
   exact le_mul_of_one_le_right hw (f8 h.ez h.eV _ hx)
  ·have:=cZ h.ez h.eV 0 (X m q-c)
   unfold bK
   positivity
 have la:=ju h aP hX c hc m le_rfl
 rw[Nat.sub_self]at la
 refine(sum_le_sum (s:=univ) fun q _=>hq q).trans ?_
 rw[←mul_sum]
 refine(mul_le_mul_of_nonneg_left la hC).trans_eq ?_
 rw[div_pow,div_eq_mul_inv]
 simp[C,bK,ax]
end aE
end
section
namespace aE
open Finset da
variable{A E K:Type*}[Fintype A][NormedAddCommGroup E][InnerProductSpace ℝ E][DecidableEq K]{w:A→ℝ}{Y:A→E}{p m:ℕ}{B:ℝ}{X:∀j:ℕ,(Fin j→A)→E}
lemma oo(h:rY w Y m p B)(aP:∀q,X 0 q=0)
  (hX:aE.cG Y X m)
  (F:(Fin m→A)→K)
  (hd:∀q r,aK w q≠0→aK w r≠0→F q=F r→ ‖X m q-X m r‖ ≤1)
  (k:K):
  (∑q,if F q=k then aK w q else 0)≤
    ((offset B p+1)/(offset B p+(m:ℝ)/2))^p:=by
 by_cases hk:∃r,aK w r≠0∧F r=k
 ·obtain⟨r,hr,rfl⟩:=hk
  have hu:=f9 h aP hX (X m r) (qt h aP hX le_rfl r hr)
  refine le_trans (sum_le_sum ?_) hu
  intro q _
  split
  ·rename_i hq
   by_cases hw:aK w q=0
   ·simp[hw]
   rw[if_pos (hd q r hw hr hq)]
  ·split
   ·exact ch _ h.nn _
   ·exact le_rfl
 ·have hz (q):(if F q=k then aK w q else 0)=0:=by
   split
   ·rename_i hq
    exact Classical.byContradiction fun he=>hk ⟨q,he,hq⟩
   ·rfl
  simp_rw[hz,sum_const_zero]
  have:=dw h.ez h.eV
  positivity
lemma kn(h:rY w Y m p B)(aP:∀q,X 0 q=0)
  (hX:aE.cG Y X m)
  (T:Finset K)(F:(Fin m→A)→K)
  (hs:∀q,aK w q≠0→F q∈T)
  (hd:∀q r,aK w q≠0→aK w r≠0→F q=F r→ ‖X m q-X m r‖ ≤1):
  ((offset B p+(m:ℝ)/2)/(offset B p+1))^p≤(T.card:ℝ):=by
 have hm:=sum_le_sum (s:=T) fun k _=>oo h aP hX F hd k
 rw[sum_comm,sum_const,nsmul_eq_mul]at hm
 have he (q):(∑k∈T,if F q=k then aK w q else 0)=aK w q:=by
  rw[sum_ite_eq]
  split
  ·rfl
  ·rename_i hq
   exact(not_ne_iff.mp fun hu=>hq (hs _ hu)).symm
 simp_rw[he,bY w h.aT]at hm
 have hu:=dw h.ez h.eV
 have hx:0<((offset B p+1)/(offset B p+(m:ℝ)/2))^p:=by positivity
 refine le_of_mul_le_mul_right (le_trans ?_ hm) hx
 have nY:((offset B p+(m:ℝ)/2)/(offset B p+1))*
   ((offset B p+1)/(offset B p+(m:ℝ)/2))=1:=by
  field_simp
 rw[←mul_pow,nY,one_pow]
end aE
end
section
namespace aE
open Real
variable{n T p:ℕ}{R B:ℝ}
lemma mO(hn:2≤n)(hT:10≤(T:ℝ))(ht:(n:ℝ)^6≤T)
  (hp:1≤p)(hu:200*(p:ℝ)≤n)
  (hb:B=2*(n:ℝ)^2*sqrt T):
  1≤B∧B≤T∧offset B p≤(T:ℝ)^4:=by
 have ed:0≤(T:ℝ):=Nat.cast_nonneg _
 have b7:(1:ℝ)≤n:=by exact_mod_cast(show 1≤n by omega)
 have c5:(1:ℝ)≤p:=by exact_mod_cast hp
 have aj:1≤B:=by
  rw[hb]
  refine one_le_mul_of_one_le_of_one_le
   (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ b7)) ?_
  exact(le_sqrt (by norm_num) ed).mpr (by linarith only[hT])
 have an:100*B*p≤(T:ℝ):=by
  have hc:(n:ℝ)^3≤ sqrt T:=
   (le_sqrt (by positivity) ed).mpr (by rw[←pow_mul];exact ht)
  calc
   _=(200*(p:ℝ))*((n:ℝ)^2*sqrt T):=by rw[hb];ring
   _≤(n:ℝ)*((n:ℝ)^2*sqrt T):=mul_le_mul_of_nonneg_right hu (by positivity)
   _=(n:ℝ)^3*sqrt T:=by ring
   _≤ sqrt T*sqrt T:=mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)
   _=_:=mul_self_sqrt ed
 refine⟨aj,?_,pow_le_pow_left₀ (by positivity) an 4⟩
 have bc:=mul_le_mul_of_nonneg_left c5 (zero_le_one.trans aj)
 linarith only[aj,an,bc]
end aE
end
section
namespace aE
open Real
variable{T p n:ℕ}{u R:ℝ}
lemma mP(ht:10≤(T:ℝ))(hu:u≤(T:ℝ)^4)(hp:0≤u):
  (T:ℝ)^2≤(u+((T^10:ℕ):ℝ)/2)/(u+1):=by
 have aj:(1:ℝ)≤T:=by linarith only[ht]
 rw[Nat.cast_pow,le_div_iff₀ (by positivity)]
 have an:=mul_le_mul_of_nonneg_left hu (sq_nonneg (T:ℝ))
 have bc:=mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (α:=ℝ) T) 6)
 linarith only[an,bc,hp,pow_le_pow_right₀ aj (by decide:2≤6),
  pow_le_pow_right₀ aj (by decide:7≤10),pow_nonneg (Nat.cast_nonneg (α:=ℝ) T) 6]
end aE
end
section
namespace du
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable{A E:Type*}[Fintype A][NormedAddCommGroup E][InnerProductSpace ℝ E]
structure dY(A E:Type*)[Fintype A][NormedAddCommGroup E][InnerProductSpace ℝ E]where
 w:A→ℝ
 nn:∀a,0≤w a
 aT:∑a,w a=1
 au:A→E≃ₗᵢ[ℝ] E
 jv:A≃A
 ti:∀a,au (jv a)=(au a).symm
 tj:∀a,w (jv a)=w a
namespace dY
variable(K:dY A E)
def a8(x:E):=∑a,K.w a•(K.au a x-x)
def ax(x:E):ℝ:=-⟪x,K.a8 x⟫
def aB(x:E):=x+(1/2:ℝ)•K.a8 x
lemma dq(x y:E): ⟪x,K.a8 y⟫= ⟪y,K.a8 x⟫:=by
 unfold a8
 rw[inner_sum,inner_sum,←Equiv.sum_comp K.jv]
 refine sum_congr rfl fun a _=> ?_
 rw[K.ti,K.tj,real_inner_smul_right,real_inner_smul_right,
  inner_sub_right,inner_sub_right,←(K.au a).inner_map_map x ((K.au a).symm y),
  (K.au a).apply_symm_apply,real_inner_comm y (K.au a x),real_inner_comm x y]
lemma ja(x:E):
  (∑a,K.w a* ‖K.au a x-x‖^2)=2*K.ax x:=by
 unfold ax a8
 rw[inner_sum,←sum_neg_distrib,mul_sum]
 refine sum_congr rfl fun a _=> ?_
 rw[norm_sub_sq_real,(K.au a).norm_map,real_inner_smul_right,inner_sub_right,
  real_inner_self_eq_norm_sq,real_inner_comm x (K.au a x)]
 ring
lemma a0(x:E):0≤K.ax x:=by
 have h:=sum_nonneg (s:=univ) fun a _=>
  mul_nonneg (K.nn a) (sq_nonneg ‖K.au a x-x‖)
 rw[K.ja]at h
 linarith only[h]
lemma k2(x:E):K.ax x≤2*‖x‖^2:=by
 have h (a:A): ‖K.au a x-x‖^2≤4*‖x‖^2:=by
  have h':=norm_sub_le (K.au a x) x
  rw[(K.au a).norm_map]at h'
  exact(pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (by ring)
 have hh:=sum_le_sum (s:=univ) fun a _=>mul_le_mul_of_nonneg_left (h a) (K.nn a)
 rw[K.ja,←sum_mul,K.aT,one_mul]at hh
 linarith only[hh]
lemma pG(x y:E):K.a8 (x+y)=K.a8 x+K.a8 y:=by
 unfold a8
 rw[←sum_add_distrib]
 refine sum_congr rfl fun a _=> ?_
 rw[map_add,←smul_add,add_sub_add_comm]
lemma oq(c:ℝ)(x:E):K.a8 (c•x)=c•K.a8 x:=by
 unfold a8
 rw[smul_sum]
 refine sum_congr rfl fun a _=> ?_
 rw[map_smul,←smul_sub,smul_comm]
lemma rj(x:E):K.ax (K.aB x)≤K.ax x- ‖K.a8 x‖^2/2:=by
 have h:=K.k2 (K.a8 x)
 unfold ax at*
 unfold aB
 rw[K.pG,K.oq,inner_add_left,inner_add_right,inner_add_right,
  real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
  K.dq x (K.a8 x),real_inner_self_eq_norm_sq]
 linarith only[h]
end dY
end
end du
end
section
namespace du.dY
open Real
variable{A E:Type*}[Fintype A][NormedAddCommGroup E][InnerProductSpace ℝ E]
variable(K:dY A E)
lemma uH{T:ℕ}(ht:0<T)(v:E)(hv: ‖v‖ =1)
  (hl:2*exp (-(T:ℝ)/2)<K.ax (K.aB^[T^40] v)):
  ∃x,0<K.ax x∧ ‖K.a8 x‖^2*(T:ℝ)^39≤K.ax x:=by
 have ed:(0:ℝ)<T:=by exact_mod_cast ht
 let c:=(2*(T:ℝ)^39)⁻¹
 by_contra! hf
 have bound (x:E):K.ax (K.aB x)≤K.ax x*exp (-c):=by
  have hs:K.ax x≤ ‖K.a8 x‖^2*(T:ℝ)^39:=by
   rcases (K.a0 x).eq_or_lt with h|h
   ·rw[←h]
    positivity
   ·exact(hf x h).le
  have hd:K.ax x*c≤ ‖K.a8 x‖^2/2:=by
   unfold c
   rw[←div_eq_mul_inv,div_le_iff₀ (by positivity)]
   linarith only[hs]
  refine(K.rj x).trans ?_
  linarith only[hd,mul_le_mul_of_nonneg_left (add_one_le_exp (-c)) (K.a0 x)]
 have aT (j:ℕ):K.ax (K.aB^[j] v)≤2*exp (j*(-c)):=by
  induction j with
  | zero=>simpa[hv]using K.k2 v
  | succ j ih=>
   rw[Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,exp_add,←mul_assoc]
   exact(bound _).trans (mul_le_mul_of_nonneg_right ih (exp_pos _).le)
 have he:(↑(T^40:ℕ):ℝ)*(-c)=-(T:ℝ)/2:=by
  unfold c
  rw[Nat.cast_pow]
  field_simp
 have hu:=aT (T^40)
 rw[he]at hu
 exact hl.not_ge hu
end du.dY
end
section
namespace du
open Finset Equiv af
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]
abbrev dc (V:Type*) [Fintype V] [DecidableEq V]:=EuclideanSpace ℝ (Perm V)
def aW(g:Perm V):dc V≃ₗᵢ[ℝ] dc V:=
 LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft g)
lemma cx(g:Perm V)(v:dc V)(x:Perm V):
  aW g v x=v (g⁻¹*x):=rfl
lemma dM(g h:Perm V)(v:dc V):
  aW (g*h) v=aW g (aW h v):=by
 ext x
 simp only[cx,mul_inv_rev,mul_assoc]
lemma mQ(g:Perm V):aW g⁻¹=(aW g).symm:=by
 apply LinearIsometryEquiv.ext
 intro v
 apply(aW g).injective
 rw[←dM,mul_inv_cancel,(aW g).apply_symm_apply]
 ext x
 simp[cx]
variable{S:Finset (Perm V)}
def reverse(hs:∀g∈S,g⁻¹∈S):S≃S where
 toFun g:=⟨g.val⁻¹,hs g.val g.property⟩
 invFun g:=⟨g.val⁻¹,hs g.val g.property⟩
 left_inv _:=Subtype.ext (inv_inv _)
 right_inv _:=Subtype.ext (inv_inv _)
def bq(hs:∀g∈S,g⁻¹∈S)(hp:0<S.card):
  dY S (dc V) where
 w _:=(S.card:ℝ)⁻¹
 nn _:=by positivity
 aT:=by simp[Nat.ne_of_gt hp]
 au a:=aW a.val
 jv:=reverse hs
 ti g:=mQ g.val
 tj _:=rfl
variable(hs:∀g∈S,g⁻¹∈S)(hp:0<S.card)
lemma jw(v:dc V)(x:Perm V):
  (bq hs hp).aB v x=
    v x+(1/2:ℝ)*∑a:S,(S.card:ℝ)⁻¹*(v (a.val⁻¹*x)-v x):=by
 let L:dc V→ₗ[ℝ] ℝ:=PiLp.projₗ 2 (fun _=>ℝ) x
 change L ((bq hs hp).aB v)=_
 rw[dY.aB,map_add,map_smul,dY.a8,map_sum]
 simp only[map_smul,map_sub]
 rfl
lemma pH(v:dc V):
  ∑x,(bq hs hp).aB v x=∑x,v x:=by
 simp only[jw]
 rw[sum_add_distrib,←mul_sum]
 rw[sum_comm (f:=fun x (a:S)=>(S.card:ℝ)⁻¹*(v (a.val⁻¹*x)-v x))]
 have h (a:S):∑x,(S.card:ℝ)⁻¹*(v (a.val⁻¹*x)-v x)=0:=by
  have he:∑x,v (a.val⁻¹*x)=∑x,v x:=Equiv.sum_comp (Equiv.mulLeft a.val⁻¹) v
  rw[←mul_sum,sum_sub_distrib,he,sub_self,mul_zero]
 simp[h]
def c7(j:ℕ):dc V:=
 ((bq hs hp).aB)^[j] (PiLp.single 2 1 1)
lemma lq(j:ℕ):∑x,c7 hs hp j x=1:=by
 induction j with
 | zero=>simp[c7,PiLp.single_apply]
 | succ j ih=>
  unfold c7
  rw[Function.iterate_succ_apply',pH]
  exact ih
lemma os{a:Perm V}(ha:a∈S):a∈ball S 1:=by
 exact bl.mpr ⟨[a],by simp[ha]⟩
lemma ga(j:ℕ)(x:Perm V)(hx:x∉ball S j):
  c7 hs hp j x=0:=by
 induction j generalizing x with
 | zero=>
  have h:x≠1:=fun h=>hx (h.symm▸one_mem S 0)
  simp[c7,h]
 | succ j ih=>
  have hz:=ih x fun h=>hx (aD (Nat.le_succ _) h)
  have ha (a:S):c7 hs hp j (a.val⁻¹*x)=0:=by
   apply ih
   intro h
   have hh:=af.mul_mem (os a.property) h
   rw[mul_inv_cancel_left,add_comm]at hh
   exact hx hh
  have he:c7 hs hp (j+1)=(bq hs hp).aB (c7 hs hp j):=
   Function.iterate_succ_apply' _ _ _
  rw[he,jw]
  simp[hz,ha]
end
end du
end
section
namespace du
open Finset Equiv af Real
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}(hs:∀g∈S,g⁻¹∈S)(hp:0<S.card)
lemma fv(v:dc V)(a:S):
  ‖aW a.val v-v‖^2≤2*S.card*(bq hs hp).ax v:=by
 let K:=bq hs hp
 have hh:=single_le_sum (f:=fun g=>K.w g* ‖K.au g v-v‖^2)
  (fun g _=>mul_nonneg (K.nn g) (sq_nonneg _)) (mem_univ a)
 rw[K.ja]at hh
 have h:(0:ℝ)<S.card:=by exact_mod_cast hp
 change(S.card:ℝ)⁻¹* ‖aW a.val v-v‖^2≤_ at hh
 rw[inv_mul_le_iff₀ h]at hh
 exact hh.trans_eq (by unfold K;ring)
lemma jx(v:dc V)(x y:Perm V):
  ‖aW (x*y) v-v‖ ≤ ‖aW x v-v‖ + ‖aW y v-v‖ :=by
 rw[dM,add_comm]
 refine(norm_sub_le_norm_sub_add_norm_sub _ (aW x v) _).trans ?_
 rw[←map_sub,(aW x).norm_map]
lemma ot(v:dc V)(hm:∑x,v x=1)
  (hg:Subgroup.closure (S:Set (Perm V))=alternatingGroup V)
  (hz:∀x,v x≠0→x∈alternatingGroup V)
  (y:Perm V)(hy:y∈alternatingGroup V)(h0:v y=0):
  1≤((Fintype.card V).factorial:ℝ)^4*2*S.card*(bq hs hp).ax v:=by
 let B:=√(2*S.card*(bq hs hp).ax v)
 have hB:B^2=2*S.card*(bq hs hp).ax v:=
  sq_sqrt (mul_nonneg (by positivity) ((bq hs hp).a0 _))
 have hb:0≤B:=sqrt_nonneg _
 have h1: ‖aW (1:Perm V) v-v‖ =0:=by
  have h:aW 1 v=v:=by ext;simp[cx]
  rw[h,sub_self,norm_zero]
 have ha (x:Perm V) (hx:x∈S): ‖aW x v-v‖ ≤B:=by
  have h:=fv hs hp v ⟨x,hx⟩
  exact le_of_sq_le_sq ((show ‖aW x v-v‖^2≤_ from h).trans_eq hB.symm) hb
 have hx (x:Perm V):v x≤(Fintype.card V).factorial*B:=by
  by_cases h:v x=0
  ·rw[h]
   positivity
  have eu:x*y⁻¹∈alternatingGroup V:=
   (alternatingGroup V).mul_mem (hz _ h) ((alternatingGroup V).inv_mem hy)
  have hu:=ob (fun g=> ‖aW g v-v‖) hb h1 (jx v)
   ha (db hs hg eu)
  have hh:=(PiLp.norm_apply_le (aW (x*y⁻¹) v-v) x).trans hu
  change ‖aW (x*y⁻¹) v x-v x‖ ≤_ at hh
  rw[cx,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one,
   h0,zero_sub,norm_neg,Real.norm_eq_abs]at hh
  exact(le_abs_self _).trans hh
 have hu:=sum_le_sum (s:=univ) fun x _=>hx x
 rw[hm,sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]at hu
 have hh:=pow_le_pow_left₀ zero_le_one hu 2
 rw[one_pow,mul_pow,mul_pow,hB]at hh
 exact hh.trans_eq (by ring)
lemma bu{T:ℕ}(hn:2≤Fintype.card V)(ht:(Fintype.card V)^10≤T)
  (hc:S.card≤(Fintype.card V)^3)
  (hg:Subgroup.closure (S:Set (Perm V))=alternatingGroup V)
  (y:Perm V)(hy:y∈alternatingGroup V)(dg:y∉ball S (T^40)):
  2*exp (-(T:ℝ)/2)<(bq hs hp).ax (c7 hs hp (T^40)):=by
 have hz (x:Perm V) (hx:c7 hs hp (T^40) x≠0):x∈alternatingGroup V:=by
  exact qo (r:=T^40) hg (by by_contra h;exact hx (ga hs hp _ x h))
 have h:=ot hs hp _ (lq hs hp (T^40)) hg hz y hy (ga hs hp _ _ dg)
 exact lt_of_mul_lt_mul_left ((gO hn ht hc).trans_le h) (by positivity)
end
end du
end
section
namespace du
open Finset Equiv af Real
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{T:ℕ}(hs:∀g∈S,g⁻¹∈S)(hp:0<S.card)(v:dc V)
def a6(g:Perm V):dc V:=
 (√((bq hs hp).ax v))⁻¹•(aW g v-v)
lemma gQ(g h:Perm V):
  a6 hs hp v (g*h)=
   a6 hs hp v g+aW g (a6 hs hp v h):=by
 unfold a6
 rw[dM,map_smul,map_sub,←smul_add,add_comm (_-v),sub_add_sub_cancel]
lemma eA(g:Perm V):
  ‖a6 hs hp v g‖^2=
   ((bq hs hp).ax v)⁻¹* ‖aW g v-v‖^2:=by
 rw[a6,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
  sq_sqrt ((bq hs hp).a0 _)]
variable{v}
def ou(hc:S.card≤(Fintype.card V)^3)(hn:2≤Fintype.card V)
  (hv:0<(bq hs hp).ax v)
  (hd: ‖(bq hs hp).a8 v‖^2*(T:ℝ)^39≤(bq hs hp).ax v):
  ey S (dc V) T where
 w:=(bq hs hp).w
 nn:=(bq hs hp).nn
 aT:=(bq hs hp).aT
 ρ:=aW
 q5:=dM
 b:=a6 hs hp v
 zero:=by
  have he:aW 1 v=v:=by ext;simp[cx]
  rw[a6,he,sub_self,smul_zero]
 vd:=gQ hs hp v
 bound a:=by
  have b7:(2:ℝ)≤Fintype.card V:=by exact_mod_cast hn
  have f6:(S.card:ℝ)≤(Fintype.card V:ℝ)^3:=by exact_mod_cast hc
  apply le_of_sq_le_sq _ (by positivity)
  rw[eA,inv_mul_le_iff₀ hv]
  refine(fv hs hp v a).trans ?_
  rw[mul_comm _ ((bq hs hp).ax v)]
  apply mul_le_mul_of_nonneg_left _ hv.le
  have hh:=mul_le_mul_of_nonneg_left b7 (show 0≤(Fintype.card V:ℝ)^3 by positivity)
  linarith only[f6,hh,show 0≤(Fintype.card V:ℝ)^3 by positivity]
 ei := by
  simp_rw[eA]
  let K:=bq hs hp
  calc
   _=(K.ax v)⁻¹*∑a,K.w a* ‖K.au a v-v‖^2:=by
       rw[mul_sum]
       refine sum_congr rfl fun a _=> ?_
       exact mul_left_comm _ _ _
   _=_:=by rw[K.ja];unfold K;field_simp
 a8 := by
  have he:∑a:S,(bq hs hp).w a•a6 hs hp v a.val=
       (√((bq hs hp).ax v))⁻¹•(bq hs hp).a8 v:=by
   rw[dY.a8,smul_sum]
   refine sum_congr rfl fun a _=> ?_
   rw[a6,smul_comm]
   rfl
  rw[he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
   sq_sqrt hv.le,mul_assoc,inv_mul_le_iff₀ hv,mul_one]
  exact hd
include hs in
lemma lr(hn:2≤Fintype.card V)(ht:(Fintype.card V)^10≤T)
  (hc:S.card≤(Fintype.card V)^3)
  (hg:Subgroup.closure (S:Set (Perm V))=alternatingGroup V)
  (y:Perm V)(hy:y∈alternatingGroup V)(dg:y∉ball S (T^40)):
  Nonempty (ey S (dc V) T):=by
 have hp:0<S.card:=by
  obtain⟨l,hl,_,rfl⟩:=bl.mp (db hs hg hy)
  cases l with
  | nil=>exact False.elim (dg (one_mem _ _))
  | cons a l=>exact card_pos.mpr ⟨a,hl _ List.mem_cons_self⟩
 have hl:=bu hs hp hn ht hc hg y hy dg
 have ed:0<T:=lt_of_lt_of_le (pow_pos (by omega) _) ht
 have hv: ‖(PiLp.single 2 1 1:dc V)‖ =1:=by simp
 obtain⟨x,hx,hd⟩:=(bq hs hp).uH ed _ hv hl
 exact⟨ou hs hp hc hn hx hd⟩
end
end du
end
section
namespace aE.gR
open Finset Real
variable{I E:Type*}[Fintype I][NormedAddCommGroup E]{D q c:ℝ}
lemma rk(w C:I→ℝ)(Y:I→E)(hw:∀i,0≤w i)(hc:0<c):
  (∑i,if C i≤c∧ ‖Y i‖ ≤q then 0 else w i*(1+‖Y i‖^2))≤
    (∑i,if q< ‖Y i‖ then w i*(1+ ‖Y i‖^2)else 0)+
      (1+q^2)/c^2*(∑i,w i*C i^2):=by
 rw[mul_sum,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 have vg:=hw i
 have hb:0≤(1+q^2)/c^2*(w i*C i^2):=by positivity
 by_cases hy:q< ‖Y i‖
 ·rw[if_neg (fun h=>hy.not_ge h.2),if_pos hy]
  exact le_add_of_nonneg_right hb
 rw[if_neg hy,zero_add]
 replace hy:=le_of_not_gt hy
 by_cases hi:C i≤c
 ·rwa[if_pos ⟨hi,hy⟩]
 rw[if_neg (fun h=>hi h.1)]
 have hu:=pow_le_pow_left₀ hc.le ((lt_of_not_ge hi).le) 2
 calc
  _≤w i*(1+q^2):=mul_le_mul_of_nonneg_left
   (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) _) vg
  _=(1+q^2)/c^2*(w i*c^2):=by field_simp
  _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu vg) (by positivity)
lemma bG(hd:2≤D)(hq:0≤q)(uI:q≤D):
  D^(-10:ℝ)+(1+q^2)/(D^(-400:ℝ))^2*D^(-1999:ℝ)≤D^(-9:ℝ):=by
 have fM:1≤D:=by linarith only[hd]
 have ph:0<D:=zero_lt_one.trans_le fM
 have hu:1+q^2≤D^(3:ℝ):=by
  rw[show(3:ℝ)=↑(3:ℕ) by norm_num,rpow_natCast]
  linarith only[pow_le_pow_left₀ hq uI 2,one_le_pow₀ fM (n:=2),
   mul_le_mul_of_nonneg_right hd (sq_nonneg D)]
 have h:(1+q^2)/(D^(-400:ℝ))^2*D^(-1999:ℝ)≤D^(-10:ℝ):=by
  refine(mul_le_mul_of_nonneg_right
   (div_le_div_of_nonneg_right hu (sq_nonneg _)) (by positivity)).trans ?_
  rw[←rpow_mul_natCast ph.le,←rpow_sub ph,←rpow_add ph]
  exact rpow_le_rpow_of_exponent_le fM (by norm_num)
 have h':D*D^(-10:ℝ)=D^(-9:ℝ):=by
  rw[show(-9:ℝ)=1+(-10:ℝ) by norm_num,rpow_add ph,rpow_one]
 linarith only[h,h',mul_le_mul_of_nonneg_right hd (show 0≤D^(-10:ℝ) by positivity)]
lemma tk(w C:I→ℝ)(Y:I→E)
  (hd:2≤D)(hq:0≤q)(uI:q≤D)(hw:∀i,0≤w i)
  (hc:(∑i,w i*C i^2)≤D^(-1999:ℝ))
  (hy:(∑i,if q< ‖Y i‖ then w i*(1+ ‖Y i‖^2)else 0)≤D^(-10:ℝ)):
  (∑i,if C i≤D^(-400:ℝ)∧ ‖Y i‖ ≤q then 0 else w i*(1+‖Y i‖^2))≤
    D^(-9:ℝ):=by
 refine(rk w C Y hw (by positivity)).trans ?_
 exact(add_le_add hy (mul_le_mul_of_nonneg_left hc (by positivity))).trans (bG hd hq uI)
end aE.gR
end
section
namespace ab
noncomputable section
abbrev ca (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]:=E≃ₗᵢ[ℝ] E
variable{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
def op(X:ca E):E→L[ℝ] E:=X.toLinearIsometry.toContinuousLinearMap
def aQ(X Y:ca E):ℝ:= ‖op X-op Y‖
lemma aU(X Y:ca E):0≤aQ X Y:=norm_nonneg _
@[simp] lemma dy(X:ca E):aQ X X=0:=by simp[aQ]
lemma cy(X Y:ca E):aQ X Y=aQ Y X:=norm_sub_rev _ _
lemma bO(X Y Z:ca E):aQ X Z≤aQ X Y+aQ Y Z:=
 calc
  _= ‖(op X-op Y)+(op Y-op Z)‖ :=by rw[sub_add_sub_cancel];rfl
  _≤_:=norm_add_le _ _
lemma cj(X Y:ca E)(x:E): ‖X x-Y x‖ ≤aQ X Y* ‖x‖ :=
 (op X-op Y).le_opNorm x
lemma gS{X Y:ca E}{r:ℝ}(hr:0≤r)
  (hn:∀x, ‖X x-Y x‖ ≤r* ‖x‖):aQ X Y≤r:=
 (op X-op Y).opNorm_le_bound hr hn
lemma ba(X Y:ca E)(x:E):(X*Y) x=X (Y x):=rfl
lemma ck(x:E):(1:ca E) x=x:=rfl
lemma aZ(X:ca E)(u v:E): ‖X u-X v‖ = ‖u-v‖ :=by
 rw[←map_sub,X.norm_map]
lemma pj(X Y Z:ca E):aQ (X*Y) (X*Z)≤aQ Y Z:=by
 refine gS (aU _ _) fun x=> ?_
 rw[ba,ba,aZ]
 exact cj _ _ _
lemma mR(X Y Z:ca E):aQ (X*Z) (Y*Z)≤aQ X Y:=by
 refine gS (aU _ _) fun x=> ?_
 simpa only[ba,Z.norm_map]using cj X Y (Z x)
lemma dd(X Y Z:ca E):aQ (X*Y) (X*Z)=aQ Y Z:=by
 refine le_antisymm (pj _ _ _) ?_
 simpa only[inv_mul_cancel_left]using pj X⁻¹ (X*Y) (X*Z)
lemma b5(X Y Z:ca E):aQ (X*Z) (Y*Z)=aQ X Y:=by
 refine le_antisymm (mR _ _ _) ?_
 simpa only[mul_inv_cancel_right]using mR (X*Z) (Y*Z) Z⁻¹
lemma pI(X:ca E)(j:ℕ):aQ (X^j) 1≤(j:ℝ)*aQ X 1:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  have h:=bO (X^(j+1)) (X^j) 1
  have he:aQ (X^(j+1)) (X^j)=aQ X 1:=by
   simpa only[←pow_succ,mul_one]using dd (X^j) X 1
  rw[he]at h
  rw[Nat.cast_succ]
  linarith only[h,ih]
def bE(X Y:ca E):ca E:=X*Y*X⁻¹*Y⁻¹
lemma d6(X Y:ca E):aQ (bE X Y) 1=aQ (X*Y) (Y*X):=by
 rw[←b5 (bE X Y) 1 (Y*X),one_mul,bE]
 simp only[mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
lemma ov(X Y:ca E):aQ (bE X Y) 1≤2*aQ X 1*aQ Y 1:=by
 rw[d6]
 refine gS (mul_nonneg (mul_nonneg (by norm_num) (aU _ _))
  (aU _ _)) fun x=> ?_
 have he:(X*Y) x-(Y*X) x=
   (X (Y x-x)-(Y x-x))-(Y (X x-x)-(X x-x)):=by
  rw[ba,ba,map_sub,map_sub]
  abel
 have h (P Q:ca E):
   ‖P (Q x-x)-(Q x-x)‖ ≤aQ P 1*(aQ Q 1* ‖x‖):=
  (cj P 1 (Q x-x)).trans
    (mul_le_mul_of_nonneg_left (cj Q 1 x) (aU P 1))
 rw[he]
 exact(norm_sub_le _ _).trans ((add_le_add (h X Y) (h Y X)).trans_eq (by ring))
end
end ab
end
end aa
namespace aa
section
namespace ab
noncomputable section
variable{n D:ℕ}
lemma dN(hn:2≤n)(hD:n≤D):
  ∃j:ℕ,n^2≤2^(j+1)∧6*D^3*2^(j+1)≤D^10:=by
 have h:∃j:ℕ,n^2≤2^(j+1):=by
  refine⟨n^2,?_⟩
  rw[pow_succ 2 (n^2)]
  have:=Nat.lt_two_pow_self (n:=n^2)
  omega
 let j:=Nat.find h
 refine⟨j,Nat.find_spec h,?_⟩
 have hu:2^(j+1)≤2*n^2:=by
  cases he:j with
  | zero=>
   have:=Nat.pow_le_pow_left hn 2
   norm_num
   omega
  | succ i=>
   have hi:i<Nat.find h:=by change i<j;omega
   have:=Nat.find_min h hi
   rw[pow_succ _ (i+1)]
   omega
 have ha:2≤D:=hn.trans hD
 have hb:12≤D^5:=(by decide:12≤2^5).trans (Nat.pow_le_pow_left ha 5)
 calc
  6*D^3*2^(j+1)≤6*D^3*(2*D^2):=Nat.mul_le_mul_left _ (hu.trans
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)))
  _=12*D^5:=by ring
  _≤D^5*D^5:=Nat.mul_le_mul_right _ hb
  _=D^10:=by ring
def bn(D:ℕ):ℝ:=1/(D:ℝ)^200
lemma bZ(D:ℕ):0≤bn D:=by unfold bn;positivity
lemma eS(hn:2≤n)(hD:n≤D):(n:ℝ)^4*bn D≤1/4:=by
 have b7:(2:ℝ)≤D:=by exact_mod_cast hn.trans hD
 have hd:(n:ℝ)≤D:=by exact_mod_cast hD
 have hu:(4:ℝ)≤(D:ℝ)^2:=
  (by norm_num:(4:ℝ)≤2^2).trans (pow_le_pow_left₀ (by norm_num) b7 2)
 have hp:0<(D:ℝ):=by linarith only[b7]
 rw[bn,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
 calc
  _≤(D:ℝ)^4*D^2:=mul_le_mul (pow_le_pow_left₀ (by positivity) hd 4)
   hu (by norm_num) (by positivity)
  _=(D:ℝ)^6:=by ring
  _≤(D:ℝ)^200:=pow_le_pow_right₀ (by linarith only[b7]) (by decide)
end
end ab
end
section
namespace ab
open Real aE
noncomputable section
structure c0(n D:ℕ)(u:ℝ):Prop where
 aA:100≤n
 bu:(n:ℝ)≤u
 time:u^16≤(D:ℝ)
 log:1000000000*Real.log n≤Real.log u
namespace c0
variable{n D d p:ℕ}{u:ℝ}
variable(h:c0 n D u)
include h
lemma aO:100≤u:=(show(100:ℝ)≤n by exact_mod_cast h.aA).trans h.bu
lemma one:1≤u:=by linarith only[h.aO]
lemma pos:0<u:=by linarith only[h.aO]
lemma c8:u≤(D:ℝ):=(le_self_pow₀ h.one (by decide:16≠0)).trans h.time
lemma hD:n≤D:=by exact_mod_cast h.bu.trans h.c8
lemma bR:(100:ℝ)≤D:=h.aO.trans h.c8
lemma mS:(1:ℝ)≤D:=h.one.trans h.c8
lemma gb:(0:ℝ)<D:=h.pos.trans_le h.c8
lemma iq:u*(4*bn D)≤1:=by
 have hd:=h.gb
 rw[bn,←mul_div_assoc,mul_one,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
 calc
  _≤(D:ℝ)*(D:ℝ):=mul_le_mul h.c8 (by linarith only[h.bR])
   (by norm_num) hd.le
  _≤(D:ℝ)^200:=by rw[←sq];exact pow_le_pow_right₀ h.mS (by decide)
lemma lu{M:ℕ}(hc:(M:ℝ)≤u):(M:ℝ)*u+4*bn D≤u^3:=by
 have he:4*bn D≤1:=
  (le_mul_of_one_le_left (mul_nonneg (by norm_num) (bZ D)) h.one).trans h.iq
 linarith only[he,mul_le_mul_of_nonneg_right hc h.pos.le,one_le_pow₀ h.one (n:=2),
  mul_le_mul_of_nonneg_right h.aO (sq_nonneg u)]
lemma a8:(D:ℝ)*u^2*(u*(1/(D:ℝ)^8))≤1/10:=by
 have hd:=h.gb
 rw[←mul_div_assoc,mul_one,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
 calc
  _=u^3*(D:ℝ)*10:=by ring
  _≤(D:ℝ)^3*D*D:=mul_le_mul
   (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le h.c8 _) hd.le)
   (by linarith only[h.bR]) (by norm_num) (by positivity)
  _=(D:ℝ)^5:=by ring
  _≤(D:ℝ)^8:=pow_le_pow_right₀ h.mS (by decide)
lemma ss{x:ℝ}(hx:1≤x*u):
  (u^3)^2<(D:ℝ)*(2/5*x-2*u^3*(1/(D:ℝ)^8)):=by
 have kc:0≤x:=nonneg_of_mul_nonneg_left (by linarith only[hx]:0≤x*u) h.pos
 have hu:u^8≤(D:ℝ):=(pow_le_pow_right₀ h.one (by decide:8≤16)).trans h.time
 linarith only[mul_le_mul_of_nonneg_right hu kc,
  mul_le_mul_of_nonneg_right hx (pow_nonneg h.pos.le 7),
  mul_le_mul_of_nonneg_right h.aO (pow_nonneg h.pos.le 6),
  one_le_pow₀ h.one (n:=6),h.a8]
end c0
end
end ab
end
section
namespace ir
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable{E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{ε:ℝ}
lemma qu(A:E→ₗ[ℝ] E)(he:ε<1)
  (hl:∀x,(1-ε)*‖x‖ ≤ ‖A x‖)(hu:∀x, ‖A x‖ ≤ ‖x‖):
  ∃(e f:OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (s:Fin (finrank ℝ E)→ℝ),
   (∀j,1-ε≤ s j∧s j≤1)∧∀j x, ⟪f j,A x⟫=s j* ⟪e j,x⟫:=by
 let H:=A.isSymmetric_adjoint_comp_self
 let e:=H.eigenvectorBasis rfl
 let θ:=H.eigenvalues rfl
 let s (j):= ‖A (e j)‖
 have qv (j):1-ε≤ s j∧s j≤1:=by
  have ha:=hl (e j)
  have hb:=hu (e j)
  rw[e.norm_eq_one,mul_one]at ha
  rw[e.norm_eq_one]at hb
  exact⟨ha,hb⟩
 have pos (j):0<s j:=lt_of_lt_of_le (sub_pos.mpr he) (qv j).1
 have sn (j):A.adjoint (A (e j))=θ j•e j:=by
  simpa only[LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq]using
   H.apply_eigenvectorBasis rfl j
 have mT (j) (x:E): ⟪A (e j),A x⟫=θ j* ⟪e j,x⟫:=by
  rw[←A.adjoint_inner_left,sn,real_inner_smul_left]
 have pk (j):θ j=s j^2:=by
  have hh:=mT j (e j)
  rw[real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one]at hh
  exact hh.symm
 let v (j):=(s j)⁻¹•A (e j)
 have hv:Orthonormal ℝ v:=by
  constructor
  ·intro j
   rw[show v j=(s j)⁻¹•A (e j)from rfl,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pos j))]
   exact inv_mul_cancel₀ (pos j).ne'
  ·intro i j iO
   unfold v
   rw[real_inner_smul_left,real_inner_smul_right,mT,e.inner_eq_zero iO]
   ring
 have span:⊤≤Submodule.span ℝ (Set.range v):=by
  apply le_of_eq
  symm
  apply Submodule.eq_top_of_finrank_eq
  rw[finrank_span_eq_card hv.linearIndependent,Fintype.card_fin]
 let f:=OrthonormalBasis.mk hv span
 refine⟨e,f,s,qv,?_⟩
 intro j x
 unfold f
 rw[OrthonormalBasis.coe_mk]
 unfold v
 rw[real_inner_smul_left,mT,pk,←mul_assoc,sq,←mul_assoc,
  inv_mul_cancel₀ (pos j).ne',one_mul]
end
end ir
end
section
namespace ab
open Finset
noncomputable section
variable{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{X:ca E}{m:ℕ}{δ:ℝ}
def bz(X:ca E)(m:ℕ)(v:E):E:=∑j∈range m,(X^j) v
lemma gT (X:ca E)(m:ℕ)(x:E):
  bz X m (X x-x)=(X^m) x-x:=by
 induction m with
 | zero=>simp[bz,ck]
 | succ m ih=>
  unfold bz at ih⊢
  rw[sum_range_succ,ih,map_sub,pow_succ,ba]
  abel
lemma fw(hm:1≤ m)
  (hs:(∑j∈range m,aQ (X^j) 1)≤(m:ℝ)/2)(v:E):
  ‖v‖ ≤2* ‖bz X m v‖ :=by
 have he: ‖(∑_j∈range m,v)-bz X m v‖ ≤(m:ℝ)/2* ‖v‖ :=by
  unfold bz
  rw[←sum_sub_distrib]
  refine(norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs (norm_nonneg v)))
  rw[sum_mul]
  refine sum_le_sum fun j _=> ?_
  rw[norm_sub_rev]
  exact cj _ 1 v
 have aP: ‖∑_j∈range m,v‖ =(m:ℝ)*‖v‖ :=by
  rw[sum_const,card_range,←Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]
 have h:=norm_add_le ((∑_j∈range m,v)-bz X m v) (bz X m v)
 rw[sub_add_cancel,aP]at h
 have hu:(1:ℝ)≤ m:=by exact_mod_cast hm
 linarith only[h,he,mul_le_mul_of_nonneg_right hu (norm_nonneg v)]
lemma eW(hm:1≤ m)
  (hs:(∑j∈range m,aQ (X^j) 1)≤(m:ℝ)/2)
  (hp:aQ (X^m) 1≤δ):aQ X 1≤2*δ:=by
 have iQ:=(aU _ _).trans hp
 refine gS (by positivity) fun x=> ?_
 have h:=fw hm hs (X x-x)
 rw[gT]at h
 rw[ck,mul_assoc]
 exact h.trans (mul_le_mul_of_nonneg_left
  ((cj (X^m) 1 x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg x))) (by norm_num))
lemma ko(X:ca E)(m:ℕ):
  (∑j∈range m,aQ (X^j) 1)≤(m:ℝ)*((m:ℝ)-1)/2*aQ X 1:=by
 induction m with
 | zero=>simp
 | succ j ih=>
  rw[sum_range_succ,Nat.cast_succ]
  linarith only[ih,pI X j]
lemma kp(h:(m:ℝ)*aQ X 1≤1):
  (∑j∈range m,aQ (X^j) 1)≤(m:ℝ)/2:=by
 refine(ko X m).trans ?_
 have hm:(0:ℝ)≤ m:=Nat.cast_nonneg _
 linarith only[mul_le_mul_of_nonneg_left h hm,mul_nonneg hm (aU X 1)]
end
end ab
end
section
namespace ab
noncomputable section
variable{J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
structure ak(J E:Type*)[NormedAddCommGroup E][NormedSpace ℝ E]where
 ao:J→ca E
 aB:J→E
 jv:J→J
 lv:∀a,ao (jv a)=(ao a)⁻¹
def ai(w:List J):ℕ→List J
 | 0=>[]
 | m+1=>ai w m++w
lemma bt(w:List J)(m:ℕ):
  (ai w m).length=w.length*m:=by
 induction m with
 | zero=>simp[ai]
 | succ m ih=>rw[ai,List.length_append,ih,Nat.mul_succ]
lemma aX{G:Type*}[Group G](p:J→G)(w:List J)(m:ℕ):
  ((ai w m).map p).prod=(w.map p).prod^m:=by
 induction m with
 | zero=>simp[ai]
 | succ m ih=>rw[ai,List.map_append,List.prod_append,ih,pow_succ]
def bG(n:ℕ):ℝ:=1/(n:ℝ)^2
lemma jy{n:ℕ}(hn:0<n):0<bG n:=by unfold bG;positivity
namespace ak
variable(A:ak J E){u v w:List J}{m H n:ℕ}{δ:ℝ}
def au(w:List J):ca E:=(w.map A.ao).prod
def al:List J→E
 | []=>0
 | a::w=>A.aB a+A.ao a (al w)
def aV(w:List J):List J:=w.reverse.map A.jv
lemma br(u v:List J):A.au (u++v)=A.au u*A.au v:=by
 simp only[au,List.map_append,List.prod_append]
lemma a7(u v:List J):
  A.al (u++v)=A.al u+A.au u (A.al v):=by
 induction u with
 | nil=>simp[al,au,ck]
 | cons a u ih=>
  rw[List.cons_append,al,al,ih,map_add]
  change A.aB a+(_+_)=_+A.ao a (A.au u (A.al v))
  rw[add_assoc]
@[simp] lemma b6(u:List J):(A.aV u).length=u.length:=by
 simp[aV]
lemma cE(u:List J):A.au (A.aV u)=(A.au u)⁻¹:=by
 induction u with
 | nil=>simp[au,aV]
 | cons a u ih=>
  rw[show A.aV (a::u)=A.aV u++[A.jv a] by simp[aV],br,ih]
  simp only[au,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
   mul_inv_rev,A.lv]
lemma ek(w:List J)(m:ℕ):
  A.al (ai w m)=bz (A.au w) m (A.al w):=by
 induction m with
 | zero=>simp[ai,al,bz]
 | succ m ih=>
  rw[ai,a7,ih,show A.au (ai w m)=A.au w^m from
   aX A.ao w m]
  unfold bz
  rw[Finset.sum_range_succ]
def aJ(H n:ℕ)(δ:ℝ):Prop:=
 ∀w:List J,w.length≤H→∃m:ℕ,1≤ m∧m≤n^2∧
  aQ (A.au w^m) 1≤δ∧ ‖A.al (ai w m)‖ ≤δ
lemma d7{G:Type*}[Group G][Finite G](p:J→G)
  (ho:∀w:List J,w.length≤H→ orderOf (w.map p).prod≤n^2)
  (he:∀w:List J,w.length≤H*n^2→(w.map p).prod=1→
    aQ (A.au w) 1+ ‖A.al w‖ ≤δ):A.aJ H n δ:=by
 intro w hw
 let m:=orderOf (w.map p).prod
 have hm:m≤n^2:=ho w hw
 have h:=he (ai w m) (by rw[bt];exact Nat.mul_le_mul hw hm)
  (by rw[aX];exact pow_orderOf_eq_one _)
 rw[show A.au (ai w m)=A.au w^m from aX A.ao w m]at h
 exact⟨m,orderOf_pos _,hm,(le_add_of_nonneg_right (norm_nonneg _)).trans h,
  (le_add_of_nonneg_left (aU _ _)).trans h⟩
def cz(n:ℕ)(u v:List J):Prop:=aQ (A.au u) (A.au v)<bG n
lemma a4(h:A.aJ H n δ)(hw:w.length≤H)
  (hc:aQ (A.au w) 1<bG n):
  aQ (A.au w) 1≤2*δ∧ ‖A.al w‖ ≤2*δ:=by
 obtain⟨m,hm,hu,hp,hb⟩:=h w hw
 have hn:0<n:=Nat.pos_of_ne_zero (by intro he;simp[he]at hu;omega)
 have rl:(m:ℝ)*aQ (A.au w) 1≤1:=by
  have cX:(m:ℝ)≤(n:ℝ)^2:=by exact_mod_cast hu
  have hh:=(lt_div_iff₀ (by positivity:0<(n:ℝ)^2)).mp hc
  linarith only[hh,mul_le_mul_of_nonneg_right cX (aU (A.au w) 1)]
 have hs:=kp rl
 rw[ek]at hb
 exact⟨eW hm hs hp,
  (fw hm hs (A.al w)).trans (mul_le_mul_of_nonneg_left hb (by norm_num))⟩
lemma eB(h:A.aJ H n δ)
  (hu:u.length+u.length≤H)(hv:u.length+v.length≤H)
  (hc:A.cz n u v):
  aQ (A.au u) (A.au v)≤2*δ∧ ‖A.al u-A.al v‖ ≤4*δ:=by
 have hq (x:List J):
   aQ (A.au (A.aV u++x)) 1=aQ (A.au u) (A.au x):=by
  rw[br,cE,←dd (A.au u),mul_inv_cancel_left,mul_one,cy]
 have ha:=A.a4 h
  (show(A.aV u++v).length≤H by simpa using hv) (by rwa[hq])
 rw[hq]at ha
 have hp:0<bG n:=(aU _ _).trans_lt hc
 have hb:=A.a4 h
  (show(A.aV u++u).length≤H by simpa using hu) (by rwa[hq,dy])
 have hd:=norm_sub_le (A.al (A.aV u++u)) (A.al (A.aV u++v))
 have he:A.al (A.aV u++u)-A.al (A.aV u++v)=
   A.au (A.aV u) (A.al u)-A.au (A.aV u) (A.al v):=by
  rw[a7,a7,add_sub_add_left_eq_sub]
 rw[he,aZ]at hd
 exact⟨ha.1,by linarith only[ha.2,hb.2,hd]⟩
end ak
end
end ab
end
section
namespace ab
open Finset
noncomputable section
variable{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{X Y:ca E}{m:ℕ}{δ:ℝ}
lemma iR(X Y:ca E):aQ (X*Y) (Y*X)≤2*aQ Y 1:=by
 have aj:aQ (X*Y) X=aQ Y 1:=by simpa only[mul_one]using dd X Y 1
 have an:aQ X (Y*X)=aQ Y 1:=by
  rw[cy]
  simpa only[one_mul]using b5 Y 1 X
 have h:=bO (X*Y) X (Y*X)
 rwa[aj,an,←two_mul]at h
lemma kq(X C:ca E)(j:ℕ):
  aQ (X^j*C) (C*X^j)≤(j:ℝ)*aQ (bE X C) 1:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  have h:=bO (X^(j+1)*C) (X*(C*X^j)) (C*X^(j+1))
  have aj:aQ (X^(j+1)*C) (X*(C*X^j))=aQ (X^j*C) (C*X^j):=by
   rw[pow_succ',mul_assoc,dd]
  have an:aQ (X*(C*X^j)) (C*X^(j+1))=aQ (bE X C) 1:=by
   rw[pow_succ',←mul_assoc,←mul_assoc C X,b5,d6]
  rw[aj,an]at h
  rw[Nat.cast_succ]
  linarith only[h,ih]
lemma iS(iQ:0≤δ)(hc:aQ (bE X (bE X Y)) 1≤2*δ)(j:ℕ):
  aQ (X^j*Y) ((bE X Y)^j*Y*X^j)≤(j:ℝ)^2*δ:=by
 let C:=bE X Y
 have eu:X*Y=C*(Y*X):=by
  simp only[C,bE,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
 change aQ (X^j*Y) (C^j*Y*X^j)≤(j:ℝ)^2*δ
 induction j with
 | zero=>simp
 | succ j ih=>
  have hh:=bO (X^(j+1)*Y) ((C*X^j)*(Y*X)) (C^(j+1)*Y*X^(j+1))
  have aj:aQ (X^(j+1)*Y) ((C*X^j)*(Y*X))=aQ (X^j*C) (C*X^j):=by
   rw[pow_succ,mul_assoc,eu,←mul_assoc,b5]
  have an:aQ ((C*X^j)*(Y*X)) (C^(j+1)*Y*X^(j+1))=
    aQ (X^j*Y) (C^j*Y*X^j):=by
   rw[←dd C (X^j*Y) (C^j*Y*X^j),←b5 (C*(X^j*Y)) (C*(C^j*Y*X^j)) X]
   simp only[pow_succ' C,pow_succ X,mul_assoc]
  rw[aj,an]at hh
  have hu:=(kq X C j).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  rw[Nat.cast_succ]
  linarith only[hh,hu,ih,iQ]
lemma jz(iQ:0≤δ)(hc:aQ (bE X (bE X Y)) 1≤2*δ)(j:ℕ):
  aQ ((bE X Y)^j) 1≤(j:ℝ)^2*δ+2*aQ Y 1:=by
 rw[←b5 ((bE X Y)^j) 1 (Y*X^j),one_mul,←mul_assoc]
 refine(bO _ (X^j*Y) _).trans (add_le_add ?_ (iR _ _))
 rw[cy]
 exact iS iQ hc j
lemma lx(hm:1≤ m)(iQ:0≤δ)(hs:(m:ℝ)^2*δ≤1/4)
  (hy:aQ Y 1≤1/10)(hp:aQ ((bE X Y)^m) 1≤δ)
  (hc:aQ (bE X (bE X Y)) 1≤2*δ):
  aQ (bE X Y) 1≤2*δ:=by
 refine eW hm ?_ hp
 calc
  _≤∑_j∈range m,(1:ℝ)/2:=by
   refine sum_le_sum fun j hj=> ?_
   have hu:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (mem_range.mp hj).le:(j:ℝ)≤ m) 2) iQ
   linarith only[jz iQ hc j,hy,hs,hu]
  _=_:=by rw[sum_const,card_range,nsmul_eq_mul];ring
end
end ab
end
section
namespace ab.ak
noncomputable section
variable{J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](A:ak J E){u v:List J}{r H n:ℕ}{δ:ℝ}
def ly(u v:List J):List J:=u++v++A.aV u++A.aV v
def fq(u v:List J):ℕ→List J
 | 0=>v
 | j+1=>A.ly u (fq u v j)
lemma cA(u v:List J)(j:ℕ):
  A.au (A.fq u v (j+1))=bE (A.au u) (A.au (A.fq u v j)):=by
 simp only[fq,ly,br,cE,bE]
lemma iu(hu:u.length≤2*r)(hv:v.length≤2*r)(j:ℕ):
  (A.fq u v j).length+4*r≤6*r*2^j:=by
 induction j with
 | zero=>simp only[fq,pow_zero,mul_one];omega
 | succ j ih=>
  simp only[fq,ly,List.length_append,b6,pow_succ,←mul_assoc]
  omega
lemma rZ(hx:aQ (A.au u) 1≤1/10)(hy:aQ (A.au v) 1≤1/10)
  (j:ℕ):(2:ℝ)^j*aQ (A.au (A.fq u v j)) 1≤1/10:=by
 induction j with
 | zero=>simpa only[fq,pow_zero,one_mul]using hy
 | succ j ih=>
  rw[cA,pow_succ]
  refine le_trans ?_ ih
  let Y:=A.au (A.fq u v j)
  have hc:aQ (bE (A.au u) Y) 1≤1/2*aQ Y 1:=
   (ov _ _).trans (mul_le_mul_of_nonneg_right (by linarith only[hx]) (aU _ _))
  rw[mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only[hc]) (by positivity)
lemma qw(hx:aQ (A.au u) 1≤1/10)(hy:aQ (A.au v) 1≤1/10)
  (j:ℕ):aQ (A.au (A.fq u v j)) 1≤1/10:=by
 refine le_trans ?_ (A.rZ hx hy j)
 exact le_mul_of_one_le_left (aU _ _) (one_le_pow₀ (by norm_num))
lemma qx(hP:A.aJ H n δ)(iQ:0≤δ)(hs:(n:ℝ)^4*δ≤1/4)
  (hx:aQ (A.au u) 1≤1/10)(hy:aQ (A.au v) 1≤1/10)
  (j:ℕ)(dH:(A.fq u v (j+1)).length≤H)
  (hc:aQ (A.au (A.fq u v (j+2))) 1≤2*δ):
  aQ (A.au (A.fq u v (j+1))) 1≤2*δ:=by
 obtain⟨m,hm,hu,hp,_⟩:=hP _ dH
 have rl:(m:ℝ)^2*δ≤1/4:=by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ iQ) hs
  have cX:(m:ℝ)≤(n:ℝ)^2:=by exact_mod_cast hu
  exact(pow_le_pow_left₀ (Nat.cast_nonneg _) cX 2).trans_eq (by ring)
 rw[cA]at hp⊢
 rw[cA,cA]at hc
 exact lx hm iQ rl (A.qw hx hy j) hp hc
lemma kr(hP:A.aJ H n δ)(iQ:0≤δ)
  (hs:(n:ℝ)^4*δ≤1/4)(hu:u.length≤2*r)(hv:v.length≤2*r)
  (hx:aQ (A.au u) 1≤1/10)(hy:aQ (A.au v) 1≤1/10)
  (j:ℕ)(hb:6*r*2^(j+1)≤H)
  (hc:aQ (A.au (A.fq u v (j+1))) 1≤2*δ):
  aQ (A.au u*A.au v) (A.au v*A.au u)≤2*δ:=by
 induction j with
 | zero=>
  rw[cA,d6]at hc
  exact hc
 | succ j ih=>
  have i8:6*r*2^(j+1)≤H:=by
   rw[pow_succ _ (j+1),←mul_assoc]at hb
   omega
  have hl:=A.iu hu hv (j+1)
  exact ih i8 (A.qx hP iQ hs hx hy j (by omega) hc)
lemma gU(hP:A.aJ H n δ)(iQ:0≤δ)
  (hs:(n:ℝ)^4*δ≤1/4)(hu:u.length≤2*r)(hv:v.length≤2*r)
  (hx:aQ (A.au u) 1≤1/10)(hy:aQ (A.au v) 1≤1/10)
  (j:ℕ)(hn:0<n)(hd:n^2≤2^(j+1))(hb:6*r*2^(j+1)≤H):
  aQ (A.au u*A.au v) (A.au v*A.au u)≤2*δ:=by
 have hl:=A.iu hu hv (j+1)
 apply A.kr hP iQ hs hu hv hx hy j hb
 apply(A.a4 hP (w:=A.fq u v (j+1)) (by omega) ?_).1
 apply(lt_div_iff₀ (by positivity:0<(n:ℝ)^2)).mpr
 rw[mul_comm]
 have ht:(n:ℝ)^2≤2^(j+1):=by exact_mod_cast hd
 refine(mul_le_mul_of_nonneg_right ht (aU _ _)).trans_lt ?_
 exact(A.rZ hx hy (j+1)).trans_lt (by norm_num)
end
end ab.ak
end
section
namespace ab.ak
noncomputable section
variable{J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](A:ak J E){n D:ℕ}
lemma di(hn:2≤n)(hD:n≤D)
  (hP:A.aJ (D^10) n (bn D))
  (u v:List J)(hu:u.length≤2*D^3)(hv:v.length≤2*D^3)
  (hx:aQ (A.au u) 1≤1/10)(hy:aQ (A.au v) 1≤1/10):
  aQ (bE (A.au u) (A.au v)) 1≤2/(D:ℝ)^200:=by
 obtain⟨j,hd,hb⟩:=dN hn hD
 rw[d6]
 refine(A.gU hP (bZ D) (eS hn hD) hu hv hx hy j
  (by omega) hd hb).trans_eq ?_
 rw[bn,←mul_div_assoc,mul_one]
end
end ab.ak
end
section
namespace jA
open Finset MeasureTheory Metric Module
open scoped ENNReal
noncomputable section
variable{I E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
lemma gd(S:Finset I)(f:I→E)(hs:∀i∈S, ‖f i‖ ≤1)
  (h:∀i∈S,∀j∈S,i≠j→1/20≤ ‖f i-f j‖):
  S.card≤41^finrank ℝ E:=by
 borelize E
 let μ:Measure E:=Measure.addHaar
 let r:ℝ:=1/40
 have hr:0<r:=by norm_num
 have hd:Set.PairwiseDisjoint (↑S:Set I) (fun i=>ball (f i) r):=by
  intro i hi j hj iO
  apply ball_disjoint_ball
  rw[dist_eq_norm,show r+r=1/20 by unfold r;norm_num]
  exact h i hi j hj iO
 have eI:(⋃i∈S,ball (f i) r)⊆ball (0:E) (41*r):=by
  refine Set.iUnion₂_subset fun i hi=>ball_subset_ball' ?_
  rw[dist_zero_right]
  unfold r
  linarith only[hs i hi]
 have uJ:(S.card:ℝ≥0∞)*μ (ball 0 r)≤
   ENNReal.ofReal ((41:ℝ)^finrank ℝ E)*μ (ball 0 r):=by
  rw[←μ.addHaar_ball_mul_of_pos (0:E) (by norm_num:(0:ℝ)<41) r]
  refine le_trans ?_ (measure_mono eI)
  rw[measure_biUnion_finset hd (fun _ _=>measurableSet_ball)]
  have he (i:I):μ (ball (f i) r)=μ (ball 0 r):=μ.addHaar_ball_center _ _
  simp only[he,sum_const,nsmul_eq_mul,le_refl]
 have rm:=(ENNReal.mul_le_mul_iff_left
  (measure_ball_pos μ (0:E) hr).ne' measure_ball_lt_top.ne).mp uJ
 have hn:=ENNReal.toReal_le_of_le_ofReal (by positivity) rm
 have tl:(S.card:ℝ)≤(41:ℝ)^finrank ℝ E:=by simpa using hn
 exact_mod_cast tl
end
end jA
end
end aa
namespace aa
section
namespace ab.ak
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable{J E:Type*}[Fintype J][NormedAddCommGroup E][InnerProductSpace ℝ E](A:ak J E)(w:J→ℝ){K μ σ:ℝ}
omit [Fintype J]in
lemma ow(u:List J)(a:J):
  A.al (u++[a])=A.al u+A.au u (A.aB a):=by
 rw[a7,al,al,map_zero,add_zero]
lemma gf(hw:∀a,0≤w a)(ht:∑a,w a=1)
  (hm: ‖∑a,w a•A.aB a‖ ≤μ)
  (hv:σ≤∑a,w a* ‖A.aB a‖^2)
  (u:List J)(hu: ‖A.al u‖ ≤K):
  ∃a, ‖A.al u‖^2+σ-2*K*μ≤ ‖A.al (u++[a])‖^2:=by
 let x:=(A.au u).symm (A.al u)
 have hx: ‖x‖ ≤K:=by simpa only[x,LinearIsometryEquiv.norm_map]using hu
 have hi:-(K*μ)≤ ⟪x,∑a,w a•A.aB a⟫:=by
  exact(neg_le_neg (mul_le_mul hx hm (norm_nonneg _) ((norm_nonneg _).trans hx))).trans
   (abs_le.mp (abs_real_inner_le_norm _ _)).1
 have he (a:J):w a* ‖A.al (u++[a])‖^2=
   w a* ‖A.al u‖^2+2*⟪x,w a•A.aB a⟫+w a* ‖A.aB a‖^2:=by
  have eP: ⟪x,A.aB a⟫= ⟪A.al u,A.au u (A.aB a)⟫:=by
   rw[←(A.au u).inner_map_map]
   simp only[x,LinearIsometryEquiv.apply_symm_apply]
  rw[ow,norm_add_sq_real,LinearIsometryEquiv.norm_map,real_inner_smul_right,eP]
  ring
 have ha: ‖A.al u‖^2+σ-2*K*μ≤∑a,w a* ‖A.al (u++[a])‖^2:=by
  simp only[he,sum_add_distrib,←sum_mul,←mul_sum,←inner_sum,ht]
  linarith only[hi,hv]
 have hn:(univ:Finset J).Nonempty:=by
  by_contra wa
  rw[not_nonempty_iff_eq_empty.mp wa,sum_empty]at ht
  exact zero_ne_one ht
 obtain⟨a,_,wb⟩:=exists_max_image univ (fun a=> ‖A.al (u++[a])‖^2) hn
 refine⟨a,ha.trans ?_⟩
 have h:=sum_le_sum (s:=univ) fun b hb=>
  mul_le_mul_of_nonneg_left (wb b hb) (hw b)
 rwa[←sum_mul,ht,one_mul]at h
lemma jB(hw:∀a,0≤w a)(ht:∑a,w a=1)
  (hm: ‖∑a,w a•A.aB a‖ ≤μ)
  (hv:σ≤∑a,w a* ‖A.aB a‖^2)
  (m:ℕ)(hK:∀u:List J,u.length≤ m→ ‖A.al u‖ ≤K):
  (m:ℝ)*(σ-2*K*μ)≤K^2:=by
 have h (j:ℕ) (hj:j≤ m):
   ∃u:List J,u.length=j∧(j:ℝ)*(σ-2*K*μ)≤ ‖A.al u‖^2:=by
  induction j with
  | zero=>exact⟨[],rfl,by simp[al]⟩
  | succ j ih=>
   obtain⟨u,hu,kd⟩:=ih (by omega)
   obtain⟨a,ha⟩:=A.gf w hw ht hm hv u (hK u (by omega))
   refine⟨u++[a],by simp[hu],?_⟩
   rw[Nat.cast_succ]
   linarith only[kd,ha]
 obtain⟨u,hu,he⟩:=h m le_rfl
 exact he.trans (pow_le_pow_left₀ (norm_nonneg _) (hK u hu.le) 2)
end
end ab.ak
end
section
namespace ab.ak
noncomputable section
variable{J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](A:ak J E){w:List J}{r M n H:ℕ}{q δ:ℝ}
lemma lz(c:{w:List J//w.length≤r}→Fin M)
  (hc:∀u v,c u=c v→A.cz n u v)
  (hw:w.length≤r)(hl:M≤w.length):
  ∃v:List J,v.length<w.length∧A.cz n v w:=by
 let uK (i:Fin (w.length+1)):{v:List J//v.length≤r}:=
  ⟨w.take i.val,by rw[List.length_take];omega⟩
 obtain⟨i,j,iO,he⟩:=Fintype.exists_ne_map_eq_of_card_lt (fun i=>c (uK i))
  (by rw[Fintype.card_fin,Fintype.card_fin];omega)
 have rn:∃i j:Fin (w.length+1),i.val<j.val∧c (uK i)=c (uK j):=by
  rcases lt_or_gt_of_ne iO with h|h
  ·exact⟨i,j,h,he⟩
  ·exact⟨j,i,h,he.symm⟩
 obtain⟨i,j,iO,he⟩:=rn
 refine⟨w.take i.val++w.drop j.val,?_,?_⟩
 ·rw[List.length_append,List.length_take,List.length_drop]
  omega
 ·have h:=hc _ _ he
  have hx:A.au w=A.au (w.take j.val)*A.au (w.drop j.val):=by
   rw[←br,List.take_append_drop]
  rw[cz,br,hx,b5]
  exact h
lemma eX(c:{w:List J//w.length≤r}→Fin M)
  (hc:∀u v,c u=c v→A.cz n u v)
  (he:Equivalence (fun u v:{w:List J//w.length≤r}=>A.cz n u v))
  (hw:w.length≤r):∃v:List J,v.length<M∧v.length≤r∧A.cz n v w:=by
 let ro (i:ℕ):=∃u:List J,u.length=i∧u.length≤r∧A.cz n u w
 have h:∃i,ro i:=⟨_,w,rfl,hw,he.refl ⟨w,hw⟩⟩
 classical
 obtain⟨u,hk,hu,vh⟩:=Nat.find_spec h
 refine⟨u,?_,hu,vh⟩
 by_contra! hl
 obtain⟨v,hv,wc⟩:=A.lz c hc hu hl
 have ui:=hv.le.trans hu
 have tn:A.cz n v w:=
  he.trans (x:=⟨v,ui⟩) (y:=⟨u,hu⟩) (z:=⟨w,hw⟩) wc vh
 exact Nat.find_min h (hv.trans_eq hk) ⟨v,rfl,ui,tn⟩
lemma eY(hq:∀a, ‖A.aB a‖ ≤q)(u:List J):
  ‖A.al u‖ ≤(u.length:ℝ)*q:=by
 induction u with
 | nil=>simp[al]
 | cons a u ih=>
  rw[al,List.length_cons,Nat.cast_succ]
  refine(norm_add_le _ _).trans ?_
  rw[LinearIsometryEquiv.norm_map]
  linarith only[hq a,ih]
end
end ab.ak
end
section
namespace ab
open Finset aE
noncomputable section
variable{J E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
def bU:∀j:ℕ,(Fin j→J)→List J
 | 0,_=>[]
 | j+1,q=>bU j (fun i=>q i.castSucc)++[q (Fin.last j)]
@[simp] lemma dO(j:ℕ)(q:Fin j→J):(bU j q).length=j:=by
 induction j with
 | zero=>rfl
 | succ j ih=>simp[bU,ih]
lemma iv{j:ℕ}(q:Fin j→J)(a:J):
  bU (j+1) (a3 q a)=bU j q++[a]:=by
 rw[bU]
 simp only[a3,Fin.snoc_castSucc,Fin.snoc_last]
end
end ab
end
section
namespace ab
open af Finset
open scoped RealInnerProductSpace
noncomputable section
variable{J E F V:Type*}[Fintype J][Fintype V][DecidableEq V][NormedAddCommGroup E][InnerProductSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]{S:Finset (Equiv.Perm V)}{n D s T d:ℕ}{h u:ℝ}
def cK(w:J→ℝ):J⊕J→ℝ:=Sum.elim w (fun _=>0)
end
end ab
end
section
namespace ab
open af du Finset Real Module
open scoped RealInnerProductSpace
noncomputable section
variable{J F V:Type*}[Fintype J][Fintype V][DecidableEq V][NormedAddCommGroup F][InnerProductSpace ℝ F][FiniteDimensional ℝ F]{S:Finset (Equiv.Perm V)}{n D s T d:ℕ}{h u:ℝ}
def lA(M:du.ey S F T):Equiv.Perm V→*ca F:=
 MonoidHom.mk' M.ρ (by
  intro g k
  ext x
  exact M.q5 g k x)
end
end ab
end
section
namespace aE.gR
open Finset
variable{I E:Type*}[Fintype I][NormedAddCommGroup E]{w:I→ℝ}{ε δ:ℝ}
lemma gV{F:Type*}[AddCommMonoid F](g:I→Prop)[DecidablePred g](f:I→F):
  (∑i∈univ.filter g,f i)+(∑i,if g i then 0 else f i)=∑i,f i:=by
 rw[sum_filter,←sum_add_distrib]
 exact sum_congr rfl fun i _=>by by_cases h:g i<;>simp[h]
lemma ks (g:I→Prop)[DecidablePred g]
  (hw:∀i,0≤w i)(ht:∑i,w i=1)
  (b:I→ℝ)(eZ:(∑i,if g i then 0 else w i*(1+b i^2))≤δ):
  1≤(∑i∈univ.filter g,w i)+δ∧(∑i∈univ.filter g,w i)≤1:=by
 have he:=(gV g w).trans ht
 refine⟨he.symm.trans_le (add_le_add_right (le_trans (sum_le_sum ?_) eZ) _),?_⟩
 ·intro i _
  split
  ·exact le_rfl
  ·exact le_mul_of_one_le_right (hw i) (le_add_of_nonneg_right (sq_nonneg _))
 ·exact(sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>hw i)).trans_eq ht
lemma kt[NormedSpace ℝ E](g:I→Prop)[DecidablePred g](b:I→ℝ)(Y:I→E)
  (hw:∀i,0≤w i)(hp:∀i, ‖Y i‖ ≤b i)
  (eZ:(∑i,if g i then 0 else w i*(1+b i^2))≤δ)
  (hm: ‖∑i,w i•Y i‖ ≤ε):
  ‖∑i∈univ.filter g,w i•Y i‖ ≤ε+δ:=by
 have he:=gV g (fun i=>w i•Y i)
 have hv: ‖∑i,if g i then(0:E)else w i•Y i‖ ≤δ:=by
  refine(norm_sum_le _ _).trans ((sum_le_sum ?_).trans eZ)
  intro i _
  split
  ·rw[norm_zero]
  ·rw[norm_smul,Real.norm_of_nonneg (hw i)]
   exact mul_le_mul_of_nonneg_left (by
    linarith only[hp i,sq_nonneg (b i-1),sq_nonneg (b i)]) (hw i)
 rw[eq_sub_of_add_eq he]
 exact(norm_sub_le _ _).trans (add_le_add hm hv)
lemma iT (g:I→Prop)[DecidablePred g](b:I→ℝ)(Y:I→E)
  (hw:∀i,0≤w i)(hp:∀i, ‖Y i‖ ≤b i)
  (eZ:(∑i,if g i then 0 else w i*(1+b i^2))≤δ):
  (∑i,w i* ‖Y i‖^2)≤(∑i∈univ.filter g,w i* ‖Y i‖^2)+δ:=by
 refine(gV g (fun i=>w i* ‖Y i‖^2)).symm.trans_le
  (add_le_add_right (le_trans (sum_le_sum ?_) eZ) _)
 intro i _
 split
 ·exact le_rfl
 ·exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hp i) 2).trans
   (le_add_of_nonneg_left zero_le_one)) (hw i)
end aE.gR
end
section
namespace aE.gR
open Real
variable{D h m:ℝ}{d:ℕ}
lemma rg(hd:1≤d)(hD:100≤D)(hh:1≤h*D)
  (hm:1≤ m+D^(-9:ℝ)):
  0< m∧
  D^(-10:ℝ)+D^(-9:ℝ)≤ m*D^(-8:ℝ)∧
  2/5*((d:ℝ)*h)+D^(-9:ℝ)≤(d:ℝ)*h/2-3*D^(-10:ℝ)∧
  6*h+3*D^(-10:ℝ)≤ m*(7*h):=by
 have fM:(1:ℝ)≤d:=by exact_mod_cast hd
 have uj:1≤D:=by linarith only[hD]
 have qy:0<D:=zero_lt_one.trans_le uj
 have hp:0≤D^(-9:ℝ):=by positivity
 have he:D^(-10:ℝ)≤D^(-9:ℝ):=rpow_le_rpow_of_exponent_le uj (by norm_num)
 have ha:D*(D^(-9:ℝ))=D^(-8:ℝ):=by
  rw[show(-8:ℝ)=1+(-9:ℝ) by norm_num,rpow_add qy,rpow_one]
 have hb:D^2*D^(-9:ℝ)≤1:=by
  rw[←rpow_natCast,←rpow_add qy]
  exact rpow_le_one_of_one_le_of_nonpos uj (by norm_num)
 have hc:100*D^(-9:ℝ)≤D^(-8:ℝ):=
  (mul_le_mul_of_nonneg_right hD hp).trans_eq ha
 have jC:D^(-8:ℝ)≤1:=rpow_le_one_of_one_le_of_nonpos uj (by norm_num)
 have jD:D^(-8:ℝ)≤h:=by
  rw[←ha]
  apply le_of_mul_le_mul_right _ qy
  linarith only[hb,hh]
 have cX:99/100≤ m:=by linarith only[hc,jC,hm]
 have dU:0≤h:=(show 0≤D^(-8:ℝ) by positivity).trans jD
 refine⟨by linarith only[cX],?_,?_,?_⟩
 ·linarith only[he,hc,hp,mul_le_mul_of_nonneg_right cX
   (show 0≤D^(-8:ℝ) by positivity)]
 ·linarith only[he,hc,hp,jD,mul_le_mul_of_nonneg_right fM dU]
 ·linarith only[he,hc,hp,jD,mul_le_mul_of_nonneg_right cX dU]
end aE.gR
end
end aa
end
section
namespace aa
section
namespace ay
open Finset Equiv af
noncomputable section
variable{X:Type*}[Fintype X][DecidableEq X]
def cL(A:Finset (Perm X))(U F:Finset X)(R:ℕ):Finset (↥U→X):=
 ((ball A R).filter fun g=>∀z∈F,g z=z).image fun g u=>g u
def aA(U:Finset X)(M:Finset (↥U→X))(x:X):=
 (M.filter fun f=>x∈univ.image f).card
variable{A:Finset (Perm X)}{U F V:Finset X}{R W:ℕ}
lemma dP{f:↥U→X}:
  f∈cL A U F R↔∃g∈ball A R,(∀z∈F,g z=z)∧(fun u:↥U=>g u)=f:=by
 simp only[cL,mem_image,mem_filter,and_assoc]
omit [Fintype X]in
lemma k3(U:Finset X)(M:Finset (↥U→X))(Z:Finset X):
  (∑x∈Z,aA U M x)=∑f∈M,(Z∩univ.image f).card:=by
 calc
  _=∑x∈Z,∑f∈M,if x∈univ.image f then 1 else 0:=by
   simp[aA]
  _=_:=by
   rw[sum_comm]
   refine sum_congr rfl fun f _=> ?_
   rw[←sum_filter,filter_mem_eq_inter,sum_const]
   simp
omit [Fintype X]in
lemma lB(U:Finset X)(M:Finset (↥U→X))(Z:Finset X)
  {d:ℕ}(hd:∀x∈Z,d≤aA U M x):
  Z.card*d≤U.card*M.card:=by
 calc
  _=∑_x∈Z,d:=by simp
  _≤∑x∈Z,aA U M x:=sum_le_sum hd
  _≤∑_f∈M,U.card:=by
   rw[k3]
   refine sum_le_sum fun f _=> ?_
   exact(card_le_card inter_subset_right).trans
    (card_image_le.trans (by simp))
  _=_:=by simp[Nat.mul_comm]
omit [Fintype X]in
lemma lC (U:Finset X)(M:Finset (↥U→X))(Z:Finset X)
  (uL:∀f∈M,(Z∩univ.image f).Nonempty)
  {d:ℕ}(hd:∀x∈Z,aA U M x≤d):
  M.card≤Z.card*d:=by
 calc
  _=∑_f∈M,1:=by simp
  _≤∑x∈Z,aA U M x:=by
   rw[k3]
   exact sum_le_sum fun f hf=>card_pos.mpr (uL f hf)
  _≤∑_x∈Z,d:=sum_le_sum hd
  _=_:=by simp
lemma mU(U:Finset X)(R:ℕ){x y:X}
  {a:Perm X}(ha:a∈ball A W)(cq:∀z∈F,a z=z)(eu:a x=y):
  aA U (cL A U F R) x≤aA U (cL A U F (W+R)) y:=by
 unfold aA
 refine card_le_card_of_injOn (fun f:↥U→X=>a∘f) ?_ ?_
 ·intro f hf
  obtain⟨hf,hx⟩:=mem_filter.mp hf
  obtain⟨g,hg,nZ,rfl⟩:=dP.mp hf
  refine mem_filter.mpr ⟨dP.mpr ⟨a*g,mul_mem ha hg,?_,rfl⟩,?_⟩
  ·intro z hz
   rw[Perm.mul_apply,nZ z hz,cq z hz]
  ·obtain⟨u,hu,kd⟩:=mem_image.mp hx
   exact mem_image.mpr ⟨u,hu,(congrArg a kd).trans eu⟩
 ·exact fun _ _ _ _ he=>funext fun u=>a.injective (congrFun he u)
omit [Fintype X] [DecidableEq X]in
lemma lD{g:Perm X}(cq:∀z∈F,g z=z){x:X}
  (hx:x∉F):g x∉F:=by
 intro h
 exact hx ((g.injective (cq (g x) h))▸h)
lemma mV(hU:∀x∈U,x∉F)
  (hh:∀g∈ball A R,(∀z∈F,g z=z)→∃x∈U,g x∈V):
  ∀f∈cL A U F R,((V\F)∩univ.image f).Nonempty:=by
 intro f hf
 obtain⟨g,hg,nZ,rfl⟩:=dP.mp hf
 obtain⟨x,hx,hv⟩:=hh g hg nZ
 exact⟨g x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv,lD nZ (hU x hx)⟩,
  mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩⟩
end
end ay
end
section
namespace ay
open Finset Equiv af
variable{X:Type*}[Fintype X][DecidableEq X]{A:Finset (Perm X)}{U F V:Finset X}{W k:ℕ}
lemma lE(A:Finset (Perm X))(hu:0<U.card)(hU:∀x∈U,x∉F):
  ∃x∉F,1≤aA U (cL A U F 0) x:=by
 obtain⟨x,hx⟩:=card_pos.mp hu
 refine⟨x,hU x hx,card_pos.mpr ?_⟩
 refine⟨(fun u:↥U=>(u.val:X)),mem_filter.mpr ⟨?_,?_⟩⟩
 ·exact dP.mpr ⟨1,one_mem A _,fun _ _=>rfl,rfl⟩
 ·exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩
end ay
end
section
namespace ay
open Finset Equiv af aG
variable{X:Type*}[Fintype X][DecidableEq X]{A:Finset (Perm X)}{U F V:Finset X}{k W R:ℕ}
def bw(A:Finset (Perm X))(k W:ℕ):Prop:=
 ∀x y:aq X k,∃g∈ball A W,aw k g x=y
lemma bw.pl(h:bw A k W)(hk:k≤Fintype.card X)(hF:F.card≤k)
  (g:Perm X):∃a∈ball A W,∀z∈F,a z=g z:=by
 obtain⟨T,hT,_,ht⟩:=exists_subsuperset_card_eq (subset_univ F) hF
  (by rwa[card_univ]:k≤(univ:Finset X).card)
 let e:=(Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans ht)).symm
 let x:aq X k:=e.toEmbedding.trans (Function.Embedding.subtype _)
 obtain⟨a,ha,he⟩:=h x (aw k g x)
 refine⟨a,ha,fun z hz=> ?_⟩
 obtain⟨i,hi⟩:=e.surjective ⟨z,hT hz⟩
 have hu:a (e i).val=g (e i).val:=DFunLike.congr_fun he i
 rwa[hi]at hu
lemma bw.wd(h:bw A k W)(hk:k≤Fintype.card X)(hF:F.card<k):
  ∀x∉F,∀y∉F,∃g∈ball A W,(∀z∈F,g z=z)∧g x=y:=by
 intro x hx y hy
 obtain⟨g,hg,he⟩:=h.pl hk
  ((card_insert_le x F).trans hF) (swap x y)
 refine⟨g,hg,fun z hz=> ?_,(he x (mem_insert_self _ _)).trans (swap_apply_left _ _)⟩
 exact(he z (mem_insert_of_mem hz)).trans
  (swap_apply_of_ne_of_ne (fun h=>hx (h▸hz)) (fun h=>hy (h▸hz)))
lemma bw.succ(h:bw A k W)
  (hm:∀F:Finset X,F.card=k→∀x∉F,∀y∉F,x≠y→
    ∃g∈ball A R,(∀z∈F,g z=z)∧g x=y):
  bw A (k+1) (W+R):=by
 intro x y
 let p:=(Fin.succEmb k).trans x
 let q:=(Fin.succEmb k).trans y
 obtain⟨a,ha,he⟩:=h p q
 have hu (i:Fin k):a (x i.succ)=y i.succ:=DFunLike.congr_fun he i
 let F:=univ.image q
 have hc:F.card=k:=by unfold F;rw[card_image_of_injective _ q.injective,card_univ,Fintype.card_fin]
 have hx:a (x 0)∉F:=by
  intro hh
  obtain⟨i,_,hi⟩:=mem_image.mp hh
  exact Fin.succ_ne_zero i (x.injective (a.injective ((hu i).trans hi)))
 have hy:y 0∉F:=by
  intro hh
  obtain⟨i,_,hi⟩:=mem_image.mp hh
  exact Fin.succ_ne_zero i (y.injective hi)
 have hb:∃b∈ball A R,(∀z∈F,b z=z)∧b (a (x 0))=y 0:=by
  by_cases hf:a (x 0)=y 0
  ·exact⟨1,one_mem _ _,fun _ _=>rfl,hf⟩
  ·exact hm F hc _ hx _ hy hf
 obtain⟨b,hb,cq,aP⟩:=hb
 rw[Nat.add_comm]
 refine⟨b*a,mul_mem hb ha,Function.Embedding.ext ?_⟩
 intro i
 change b (a (x i))=y i
 cases i using Fin.cases with
 | zero=>exact aP
 | succ i=>
  rw[hu i]
  exact cq _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
omit [Fintype X]in
lemma qz{x y u v:X}
  (hx:x∉F)(hy:y∉F)(eu:x≠y)(hu:u∉U)(hv:v∉U)
  (mz:u≠v)(d5:F.card≤U.card):
  ∃p:Perm X,p x=u∧p y=v∧∀z∈F,p z∈U:=by
 classical
 obtain⟨T,ht,he⟩:=exists_subset_card_eq d5
 obtain⟨p,hp⟩:=Perm.exists_map_finset_eq F T he.symm
 have hz (z:X) (h:z∈F):p z∈U:=ht (hp▸mem_map.mpr ⟨z,h,rfl⟩)
 let q:=swap (p x) u*p
 have hq:q x=u:=swap_apply_left _ _
 have su (z:X) (h:z∈F):q z∈U:=by
  change swap (p x) u (p z)∈U
  rw[swap_apply_of_ne_of_ne (fun h':p z=p x=>hx (p.injective h'▸h))
   (fun h':p z=u=>hu (h'▸hz z h))]
  exact hz z h
 refine⟨swap (q y) v*q,?_,swap_apply_left _ _,?_⟩
 ·change swap (q y) v (q x)=u
  rw[swap_apply_of_ne_of_ne (fun h=>eu (q.injective h)) (fun h=>mz (hq.symm.trans h)),hq]
 ·intro z h
  change swap (q y) v (q z)∈U
  rw[swap_apply_of_ne_of_ne (fun h':q z=q y=>hy (q.injective h'▸h))
   (fun h':q z=v=>hv (h'▸su z h))]
  exact su z h
end ay
end
section
namespace ay
open Finset af aG aS Equiv Real
variable{X:Type*}[Fintype X][DecidableEq X]{A:Finset (Perm X)}{U V:Finset X}{k K W R:ℕ}{jE jF:X}
lemma bw.eN(h:bw A k W)(hr:W≤R):bw A k R:=by
 intro x y
 obtain⟨g,hg,he⟩:=h x y
 exact⟨g,aD hr hg,he⟩
end ay
end
end aa
namespace aa
section
namespace ay
open Finset Equiv
variable{V:Type*}[Fintype V][DecidableEq V]
lemma bW(h:Perm V)(x:V)(m:ℕ):
  (h^m) x=x↔orderOf (h.cycleOf x)∣m:=by
 rw[←h.cycleOf_pow_apply_self x m,orderOf_dvd_iff_pow_eq_one]
 by_cases hx:h x=x
 ·simp[(h.cycleOf_eq_one_iff).mpr hx]
 ·exact((h.isCycle_cycleOf hx).pow_eq_one_iff'
   (show h.cycleOf x x≠x by rwa[h.cycleOf_apply_self])).symm
lemma dr(h:Perm V)(x:V):orderOf (h.cycleOf x)≤Fintype.card V:=by
 by_cases hx:h x=x
 ·rw[(h.cycleOf_eq_one_iff).mpr hx,orderOf_one]
  exact Fintype.card_pos_iff.mpr ⟨x⟩
 ·rw[(h.isCycle_cycleOf hx).orderOf]
  exact card_le_univ _
lemma ox(h:Perm V)(x:V):orderOf (h.cycleOf x)∣orderOf h:=
 h.orderOf_cycleOf_dvd_orderOf x
lemma gg(h:Perm V)(m:ℕ)(x:V)(hx:x∉(h^m).support):
  orderOf (h.cycleOf x)≤
   ((((h^m).support)ᶜ).filter fun y=>orderOf (h.cycleOf y)=orderOf (h.cycleOf x)).card:=by
 by_cases he:h x=x
 ·have iI:x∈(((h^m).support)ᶜ).filter
    (fun y=>orderOf (h.cycleOf y)=orderOf (h.cycleOf x)):=
   mem_filter.mpr ⟨mem_compl.mpr hx,rfl⟩
  exact le_trans (by rw[(h.cycleOf_eq_one_iff).mpr he,orderOf_one]:orderOf (h.cycleOf x)≤1)
   (card_pos.mpr ⟨x,iI⟩)
 ·refine(h.isCycle_cycleOf he).orderOf.le.trans (card_le_card ?_)
  intro y hy
  have dg:=(Perm.mem_support_cycleOf_iff.mp hy).1.cycleOf_eq
  have hd:=(bW h x m).mp (Perm.notMem_support.mp hx)
  have we:orderOf (h.cycleOf y)∣m:=by rw[←dg];exact hd
  exact mem_filter.mpr ⟨mem_compl.mpr (Perm.notMem_support.mpr
   ((bW h y m).mpr we)),congrArg orderOf dg.symm⟩
end ay
end
section
namespace ay
open Finset
lemma mW{d m p:ℕ}(hm:m≠0)(hd:d∣m)
  (hp:p.Prime)(sv:p∣m)(f5:¬d∣m/p):
  m.factorization p≤d.factorization p:=by
 by_contra! hl
 have fM:d≠0:=ne_zero_of_dvd_ne_zero hm hd
 have ht:0< m/p:=Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) sv) hp.pos
 apply f5
 rw[←Nat.factorization_le_iff_dvd fM ht.ne']
 intro q
 rw[Nat.factorization_div sv,hp.factorization,Finsupp.tsub_apply,Finsupp.single_apply]
 split
 ·rename_i he
  subst q
  omega
 ·rw[Nat.sub_zero]
  exact(Nat.factorization_le_iff_dvd fM hm).mpr hd q
lemma jG{V:Type*}[Fintype V]{m s:ℕ}(d:V→ℕ)
  (hm:m≠0)(hd:∀x,d x∣m)
  (hs:∀p:ℕ,p.Prime→p∣m→s≤(univ.filter (fun x=>¬d x∣m/p)).card):
  m^s∣∏x,d x:=by
 have fM (x:V):d x≠0:=ne_zero_of_dvd_ne_zero hm (hd x)
 have hn:(∏x,d x)≠0:=prod_ne_zero_iff.mpr fun x _=>fM x
 rw[←Nat.factorization_le_iff_dvd (pow_ne_zero s hm) hn]
 intro p
 rw[Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
  Nat.factorization_prod_apply (fun x _=>fM x)]
 by_cases hz:m.factorization p=0
 ·rw[hz,mul_zero]
  exact Nat.zero_le _
 ·have hp:p.Prime:=by
   by_contra he
   exact hz (Nat.factorization_eq_zero_of_not_prime m he)
  have sv:p∣m:=by
   by_contra he
   exact hz (Nat.factorization_eq_zero_of_not_dvd he)
  let U:=univ.filter (fun x=>¬d x∣m/p)
  calc
   _≤U.card*m.factorization p:=Nat.mul_le_mul_right _ (hs p hp sv)
   _=∑_x∈U,m.factorization p:=by rw[sum_const,smul_eq_mul]
   _≤∑x∈U,(d x).factorization p:=
    sum_le_sum fun x hx=>mW hm (hd x) hp sv (mem_filter.mp hx).2
   _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _=>Nat.zero_le _)
end ay
end
section
namespace ay
open Finset Equiv
variable{V:Type*}[Fintype V][DecidableEq V]
lemma iU(h:Perm V)(ho:1<orderOf h):
  ∃m≤orderOf h,h^m≠1∧
   (orderOf h)^(h^m).support.card∣∏x,orderOf (h.cycleOf x):=by
 let B:=(range (orderOf h+1)).filter fun i=>h^i≠1
 have aj:h≠1:=by
  intro he
  rw[he,orderOf_one]at ho
  exact lt_irrefl _ ho
 have hb:1∈B:=mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa[pow_one]⟩
 obtain⟨m,hm,sx⟩:=exists_min_image B (fun i=>(h^i).support.card) ⟨1,hb⟩
 obtain⟨jH,tp⟩:=mem_filter.mp hm
 refine⟨m,Nat.le_of_lt_succ (mem_range.mp jH),tp,
  jG _ (by omega) (ox h) ?_⟩
 intro p hp sv
 have hq:0<orderOf h/p:=Nat.div_pos (Nat.le_of_dvd (by omega) sv) hp.pos
 have hu:orderOf h/p<orderOf h:=Nat.div_lt_self (by omega) hp.one_lt
 have hn:h^(orderOf h/p)≠1:=by
  intro hh
  exact hu.not_ge (Nat.le_of_dvd hq (orderOf_dvd_iff_pow_eq_one.mpr hh))
 have iI:orderOf h/p∈B:=mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
 have he:(h^(orderOf h/p)).support=
   univ.filter (fun x=>¬orderOf (h.cycleOf x)∣orderOf h/p):=by
  ext x
  simp only[Perm.mem_support,ne_eq,bW,mem_filter,mem_univ,true_and]
 rw[←he]
 exact sx _ iI
lemma cr(h:Perm V)(r:ℕ)(hn:2≤Fintype.card V)
  (ho:(Fintype.card V)^r<orderOf h):
  ∃m≤orderOf h,h^m≠1∧r*(h^m).support.card<Fintype.card V:=by
 have dj:0<Fintype.card V:=by omega
 have aj:1<orderOf h:=lt_of_le_of_lt (one_le_pow₀ (by omega:1≤Fintype.card V) (n:=r)) ho
 obtain⟨m,hm,he,pJ⟩:=iU h aj
 have eJ:0<∏x,orderOf (h.cycleOf x):=
  prod_pos fun _ _=>orderOf_pos _
 have hu:(orderOf h)^(h^m).support.card≤(Fintype.card V)^Fintype.card V:=by
  refine le_trans (Nat.le_of_dvd eJ pJ) ?_
  calc
   _≤∏_:V,Fintype.card V:=
    prod_le_prod' (s:=univ) (fun x _=>dr h x)
   _=_:=by rw[prod_const,card_univ]
 refine⟨m,hm,he,?_⟩
 have hs:(h^m).support.card≠0:=by
  intro hz
  exact he (Perm.support_eq_empty_iff.mp (card_eq_zero.mp hz))
 have hl:=Nat.pow_lt_pow_left ho hs
 by_contra! hh
 rw[←pow_mul]at hl
 exact hl.not_ge (hu.trans (Nat.pow_le_pow_right dj hh))
end ay
end
section
namespace ay
open Finset Equiv
variable{V:Type*}[Fintype V][DecidableEq V]
lemma ku(h:Perm V)(m K:ℕ)
  (hn:K^2<Fintype.card V-(h^m).support.card):
  ∃d:ℕ,0<d∧d≤Fintype.card V∧d∣m∧
   ∃U:Finset V,K<U.card∧
    ∀x∈U,x∉(h^m).support∧orderOf (h.cycleOf x)=d:=by
 let T:=(h^m).supportᶜ
 let f (x:V):=orderOf (h.cycleOf x)
 let C (d:ℕ):=T.filter fun x=>f x=d
 obtain ⟨d,hd⟩ : ∃ d, K < (C d).card := by
  by_contra! dV
  have hl (x:V) (hx:x∈T):f x∈Icc 1 K:=
   mem_Icc.mpr ⟨orderOf_pos _,(gg h m x (mem_compl.mp hx)).trans (dV (f x))⟩
  have hc:T.card≤K^2:=by
   calc
    _=∑d∈Icc 1 K,(C d).card:=by
         unfold C
         rw[sum_card_fiberwise_eq_card_filter T (Icc 1 K) f,filter_eq_self.mpr hl]
    _≤∑_d∈Icc 1 K,K:=sum_le_sum fun d _=>dV d
    _=_:=by rw[sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,pow_two]
  exact hn.not_ge (by simpa only[T,card_compl]using hc)
 obtain⟨x,hx⟩:=card_pos.mp (Nat.zero_le K |>.trans_lt hd)
 obtain⟨kc,he⟩:=mem_filter.mp hx
 have cq:=(bW h x m).mp (Perm.notMem_support.mp (mem_compl.mp kc))
 change orderOf (h.cycleOf x)=d at he
 refine⟨d,he▸orderOf_pos _,he▸dr h x,he▸cq,C d,hd,?_⟩
 intro y hy
 obtain⟨dg,eP⟩:=mem_filter.mp hy
 exact⟨mem_compl.mp dg,eP⟩
end ay
end
section
namespace ay
open Finset Equiv af
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{U T:Finset V}{R c:ℕ}{h:Perm V}
lemma dz(hh:h∈ball S R)(m:ℕ):h^m∈ball S (R*m):=by
 induction m with
 | zero=>rw[pow_zero];exact one_mem S _
 | succ m ih=>
  rw[pow_succ,Nat.mul_succ]
  exact mul_mem ih hh
lemma gh(h:Perm V)(x:V)(m a:ℕ)
  (hx:orderOf (h.cycleOf x)∣a):(h^(m%a)) x=(h^m) x:=by
 have hf:=(bW h x (a*(m/a))).mpr (hx.trans (dvd_mul_right _ _))
 calc
  _=(h^(m%a)*h^(a*(m/a))) x:=by rw[Perm.mul_apply,hf]
  _=_:=by rw[←pow_add,Nat.mod_add_div]
lemma e3(h:Perm V)(B:Finset V)
  (hb:B.card≤3)(hn:0<Fintype.card V):
  (∏z∈B,orderOf (h.cycleOf z))≤(Fintype.card V)^3:=by
 calc
  _≤∏_z∈B,Fintype.card V:=Finset.prod_le_prod' (fun z _=>dr h z)
  _=(Fintype.card V)^B.card:=prod_const _
  _≤_:=Nat.pow_le_pow_right hn hb
lemma e4(h:Perm V)(m:ℕ)(x:V)
  (hu:U.Nonempty)(hc:∀z∈U,orderOf (h.cycleOf z)=c)
  (ht:(T\U).card≤3):
  ∃q≤(Fintype.card V)^5,(h^q) x=(h^m) x∧
   ∀z∈T,(h^q) z=(h^m) z:=by
 let a:=orderOf (h.cycleOf x)*c*∏z∈T\U,orderOf (h.cycleOf z)
 have hn:0<Fintype.card V:=Fintype.card_pos_iff.mpr ⟨x⟩
 obtain⟨u,kd⟩:=hu
 have f6:0<c:=by rw[←hc u kd];exact orderOf_pos _
 have qA:c≤Fintype.card V:=by rw[←hc u kd];exact dr h u
 have hp:0<a:=mul_pos (mul_pos (orderOf_pos _) f6)
  (prod_pos fun _ _=>orderOf_pos _)
 have ha:a≤(Fintype.card V)^5:=by
  refine(Nat.mul_le_mul (Nat.mul_le_mul (dr h x) qA)
   (e3 h _ ht hn)).trans_eq ?_
  ring
 refine⟨m%a,(Nat.mod_lt _ hp).le.trans ha,gh h x m a ?_,?_⟩
 ·exact(dvd_mul_right _ c).trans (dvd_mul_right _ _)
 ·intro z hz
  apply gh
  by_cases tq:z∈U
  ·rw[hc z tq]
   exact(dvd_mul_left _ _).trans (dvd_mul_right _ _)
  ·exact(dvd_prod_of_mem (fun y=>orderOf (h.cycleOf y)) (mem_sdiff.mpr ⟨hz,tq⟩)).trans
    (dvd_mul_left _ _)
lemma jI(hh:h∈ball S R)(m:ℕ)(x:V)
  (hu:U.Nonempty)(hc:∀z∈U,orderOf (h.cycleOf z)=c)
  (hs:Disjoint T (h^m).support)(ht:(T\U).card≤3):
  ∃b∈ball S (R*(Fintype.card V)^5),b x=(h^m) x∧∀z∈T,b z=z:=by
 obtain⟨q,hq,hx,hf⟩:=e4 h m x hu hc ht
 exact⟨h^q,aD (Nat.mul_le_mul_left R hq) (dz hh q),hx,
  fun z hz=>(hf z hz).trans (Perm.notMem_support.mp (disjoint_left.mp hs hz))⟩
end ay
end
section
namespace ay
open af aS Real
lemma fP{n:ℕ}{C:ℝ}(hL:100000000≤log n)
  (hc:0<C)(hu:C+1≤log n):2*⌈C*log n⌉₊^2≤n:=by
 have hn:(1:ℝ)≤n:=by exact_mod_cast(show 1≤n by have:=aS.two_le n hL;omega)
 have aP:0<log n:=by linarith only[hL]
 have he:(⌈C*log n⌉₊:ℝ)≤log n^2:=by
  linarith only[Nat.ceil_lt_add_one (by positivity:0≤C*log n),
   mul_le_mul_of_nonneg_right hu aP.le,hL]
 have hh:=(cU n hL).2.1.trans
  ((rpow_le_rpow_of_exponent_le hn (by norm_num:(1:ℝ)/10000≤1)).trans_eq (rpow_one _))
 exact_mod_cast(show 2*(⌈C*log n⌉₊:ℝ)^2≤n by
  linarith only[hh,pow_le_pow_left₀ (Nat.cast_nonneg _) he 2,pow_nonneg aP.le 4])
end ay
end
section
namespace b3
open Real af Equiv ay
variable{n M R W:ℕ}{A B:ℝ}
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
def dZ(S:Finset (Perm V))(W:ℕ):Prop:=
 ∀g∈alternatingGroup V,g∈ball S W
lemma dZ.eN(h:dZ S W)(hR:W≤R):dZ S R:=
 fun g hg=>aD hR (h g hg)
end b3
end
section
namespace ay
open Real af aS aG Finset
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{k W:ℕ}
lemma bw.oy(h:bw S k W)(hk:k≤Fintype.card V):
  (Fintype.card V-k)^k≤(ball S W).card:=by
 have hp:0<Fintype.card (aq V k):=by
  rw[bX,Nat.descFactorial_pos]
  exact hk
 obtain⟨x⟩:=Fintype.card_pos_iff.mp hp
 have hf:Function.Surjective (fun g:↥(ball S W)=>aw k g.val x):=by
  intro y
  obtain⟨g,hg,he⟩:=h x y
  exact⟨⟨g,hg⟩,he⟩
 have bI:=Fintype.card_le_of_surjective _ hf
 rw[Fintype.card_coe,bX]at bI
 exact(Nat.pow_le_pow_left (by omega:Fintype.card V-k≤Fintype.card V+1-k) k).trans
  ((Nat.pow_sub_le_descFactorial _ _).trans bI)
lemma iV{n k:ℕ}{H:ℝ}
  (hn:9≤n)(hk:2*k≤n)
  (ht:(2*H+2)*log n≤k):
  H*log n*log n≤log (((n-k)^k:ℕ):ℝ):=by
 have b7:(1:ℝ)≤n:=by exact_mod_cast(show 1≤n by omega)
 have hl:=log_nonneg b7
 have an:(n:ℝ)≤((n-k:ℕ):ℝ)^2:=by
  exact_mod_cast(show n≤(n-k)^2 by
   have hm:2≤n-k:=by omega
   have hu:n≤2*(n-k):=by omega
   nlinarith only[hm,hu])
 have hd:=log_le_log (zero_lt_one.trans_le b7) an
 rw[log_pow]at hd
 rw[Nat.cast_pow,log_pow]
 push_cast at hd
 linarith only[mul_le_mul_of_nonneg_right ht hl,
  mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) k),sq_nonneg (log n)]
lemma bw.jJ{H:ℝ}(h:bw S k W)
  (hn:9≤Fintype.card V)(hk:2*k≤Fintype.card V)
  (ht:(2*H+2)*log (Fintype.card V)≤k):
  H*log (Fintype.card V)≤bm S W:=by
 have aP:0<(Fintype.card V-k)^k:=Nat.pow_pos (by omega)
 have aj:(1:ℝ)<Fintype.card V:=by exact_mod_cast(show 1<Fintype.card V by omega)
 apply(le_div_iff₀ (log_pos aj)).mpr
 exact(iV hn hk ht).trans (log_le_log (Nat.cast_pos.mpr aP)
  (Nat.cast_le.mpr (h.oy (by omega))))
end ay
end
end aa
namespace aa
section
namespace aE.gR.rp
open aE.gR
open Finset
open scoped RealInnerProductSpace
variable{I E:Type*}[Fintype I][NormedAddCommGroup E][InnerProductSpace ℝ E]{D h k:ℝ}{d:ℕ}
lemma mX(g:I→Prop)[DecidablePred g](w b:I→ℝ)(Y Z:I→E)
  (hd:1≤d)(hD:100≤D)(hh:1≤h*D)(hk:h≤k)
  (hw:∀i,0≤w i)(ht:∑i,w i=1)
  (hY:∀i, ‖Y i‖ ≤b i)(hZ:∀i, ‖Z i‖ ≤b i)
  (eZ:(∑i,if g i then 0 else w i*(1+b i^2))≤D^(-9:ℝ))
  (hm: ‖∑i,w i•Y i‖ ≤D^(-10:ℝ))
  (hv:(d:ℝ)*h/2-3*D^(-10:ℝ)≤∑i,w i* ‖Z i‖^2)
  (hu:∀x:E,(∑i,w i* ⟪x,Y i⟫^2)≤(6*k+3*D^(-10:ℝ))*‖x‖^2):
  ∃v:I→ℝ,(∀i,0≤v i)∧∑i,v i=1∧
    (∀i,v i≠0→ g i)∧ ‖∑i,v i•Y i‖ ≤D^(-8:ℝ)∧
    2/5*((d:ℝ)*h)≤∑i,v i* ‖Z i‖^2∧
    ∀x:E,(∑i,v i* ⟪x,Y i⟫^2)≤7*k*‖x‖^2:=by
 let s:=univ.filter g
 let m:=∑i∈s,w i
 let v:=fun i=>if g i then m⁻¹*w i else 0
 obtain⟨aj,an⟩:=ks g hw ht b eZ
 obtain⟨jH,cX,rr,_⟩:=rg hd hD hh (m:=m) aj
 have dU:=hh.trans (mul_le_mul_of_nonneg_right hk (by linarith only[hD]))
 have kd:=(rg hd hD dU (m:=m) aj).2.2.2
 have he (a:I→ℝ):∑i,v i*a i=m⁻¹*(∑i∈s,w i*a i):=by
  unfold v s
  simp only[ite_mul,zero_mul,mul_assoc,←sum_filter,mul_sum]
 refine⟨v,?_,?_,?_,?_,?_,?_⟩
 ·intro i
  unfold v
  split
  ·exact mul_nonneg (inv_nonneg.mpr jH.le) (hw i)
  ·exact le_rfl
 ·change(∑i,if g i then m⁻¹*w i else 0)=1
  rw[←sum_filter,←mul_sum]
  exact inv_mul_cancel₀ jH.ne'
 ·intro i hi
  exact Classical.byContradiction fun h=>hi (if_neg h)
 ·have hy:∑i,v i•Y i=m⁻¹•(∑i∈s,w i•Y i):=by
   unfold v s
   simp only[ite_smul,zero_smul,mul_smul,←sum_filter,smul_sum]
  rw[hy,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ jH]
  exact(kt g b Y hw hY eZ hm).trans cX
 ·rw[he (fun i=> ‖Z i‖^2),le_inv_mul_iff₀ jH]
  have eJ:0<h:=pos_of_mul_pos_left (zero_lt_one.trans_le hh) (by positivity)
  have hb:m*(2/5*((d:ℝ)*h))≤2/5*((d:ℝ)*h):=mul_le_of_le_one_left
   (by positivity) an
  refine hb.trans ?_
  exact le_of_add_le_add_right (rr.trans (hv.trans (iT g b Z hw hZ eZ)))
 ·intro x
  rw[he (fun i=> ⟪x,Y i⟫^2),inv_mul_le_iff₀ jH,←mul_assoc]
  refine le_trans ?_ ((hu x).trans (mul_le_mul_of_nonneg_right kd (sq_nonneg _)))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
   (fun i _ _=>mul_nonneg (hw i) (sq_nonneg _))
end aE.gR.rp
namespace aE.gR.rp
open aE.gR
open Finset
open scoped RealInnerProductSpace
variable{I E:Type*}[Fintype I][NormedAddCommGroup E][InnerProductSpace ℝ E]{D u h k:ℝ}{d:ℕ}
lemma cM{F:Type*}[AddCommMonoid F](g:I→Prop)
  [DecidablePred g](f:I→F)(hf:∀i,¬g i→f i=0):
  ∑i:univ.filter g,f i.val=∑i,f i:=by
 rw[sum_coe_sort,sum_filter]
 refine sum_congr rfl fun i _=> ?_
 split
 ·rfl
 ·rename_i h
  exact(hf i h).symm
lemma pK(w C:I→ℝ)(Y:I→E)(P:E→L[ℝ] E)
  (hd:1≤d)(hD:100≤D)(hh:1≤h*D)(hk:h≤k)
  (hw:∀i,0≤w i)(ht:∑i,w i=1)(hp:∀x, ‖P x‖ ≤ ‖x‖)
  (eZ:(∑i,if C i≤D^(-400:ℝ)∧ ‖Y i‖ ≤u then 0 else w i*(1+‖Y i‖^2))≤D^(-9:ℝ))
  (hm: ‖∑i,w i•Y i‖ ≤D^(-10:ℝ))
  (hv:(d:ℝ)*h/2-3*D^(-10:ℝ)≤∑i,w i* ‖P (Y i)‖^2)
  (hu:∀x:E,(∑i,w i* ⟪x,P (Y i)⟫^2)≤(6*k+3*D^(-10:ℝ))*‖x‖^2):
  ∃(s:Finset I) (v:s→ℝ),(∀a,0≤v a)∧∑a,v a=1∧
      (∀a:s, ‖Y a.val‖ ≤u)∧(∀a:s,C a.val≤D^(-400:ℝ))∧
      ‖∑a,v a•P (Y a.val)‖ ≤D^(-8:ℝ)∧
      2/5*((d:ℝ)*h)≤∑a,v a* ‖P (Y a.val)‖^2∧
      ∀x:E,(∑a,v a* ⟪x,P (Y a.val)⟫^2)≤7*k*‖x‖^2:=by
 let g:=fun i=>C i≤D^(-400:ℝ)∧ ‖Y i‖ ≤u
 have cX: ‖∑i,w i•P (Y i)‖ ≤D^(-10:ℝ):=by
  simpa only[map_sum,map_smul]using(hp _).trans hm
 obtain⟨v,hn,aj,an,bc,fp,n8⟩:=mX g w (fun i=> ‖Y i‖)
  (fun i=>P (Y i)) (fun i=>P (Y i)) hd hD hh hk hw ht
  (fun i=>hp (Y i)) (fun i=>hp (Y i)) eZ cX hv hu
 have hz (i) (hi:¬g i):v i=0:=not_ne_iff.mp fun hv=>hi (an i hv)
 refine⟨univ.filter g,fun a=>v a.val,fun a=>hn a.val,
  (cM g v hz).trans aj,?_,?_,?_,?_,?_⟩
 ·intro a
  exact(mem_filter.mp a.property).2.2
 ·intro a
  exact(mem_filter.mp a.property).2.1
 ·rw[cM g (fun i=>v i•P (Y i)) (fun i hi=>by rw[hz i hi,zero_smul])]
  exact bc
 ·rw[cM g (fun i=>v i* ‖P (Y i)‖^2) (fun i hi=>by rw[hz i hi,zero_mul])]
  exact fp
 ·intro x
  rw[cM g (fun i=>v i* ⟪x,P (Y i)⟫^2) (fun i hi=>by rw[hz i hi,zero_mul])]
  exact n8 x
end aE.gR.rp
end
section
namespace aF
open Real b3 af Equiv aS ay
variable{V:Type}[Fintype V][DecidableEq V]
structure dA(S:Finset (Perm V)):Prop where
 symm:∀g∈S,g⁻¹∈S
 wg:Subgroup.closure (S:Set (Perm V))=alternatingGroup V
 wh:S.card≤(Fintype.card V)^3
 rt:eO S
 aA:10^16≤Fintype.card V
 aO:100000000≤log (Fintype.card V)
def mY(S:Finset (Perm V))(W:ℕ):Prop:=
 ∃g∈ball S W,g≠1∧100*g.support.card≤51*Fintype.card V
def fQ(C:ℝ)(b kv:ℕ):Prop:=
 ∀{X:Type} [Fintype X] [DecidableEq X] (S:Finset (Perm X)),
  let n:=Fintype.card X
  kv≤n→dA S→∀R:ℕ,1≤R→
  ∀g∈ball S R,n^2<orderOf g→
   mY S (R*n^b)∨bw S ⌈C*log n⌉₊ (R*n^b)
def el(H:ℝ)(b kv:ℕ):Prop:=
 ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
  let n:=Fintype.card X
  kv≤n→dA S→¬dZ S ((n^b)^40)→
  (∀g∈ball S (n^b),orderOf g≤n^2)→
    H*(log n)^2≤log (ball S (n^b)).card
lemma lF{S:Finset (Perm V)}(h:dA S){R:ℕ}
  (hr:1≤R)(ha:mY S R):dZ S (R*(Fintype.card V)^400):=by
 obtain⟨a,ha,f5,d5⟩:=ha
 exact f7 h.symm h.rt h.aA R hr a ha f5 d5
lemma fR{n:ℕ}{S:Finset (Perm V)}{H:ℝ}
  (hn:n=Fintype.card V)(h:dA S)(hp:0<H)
  (hc:2*H+3≤log n){W:ℕ}
  (ht:bw S ⌈(2*H+2)*log n⌉₊ W):
  H*log n≤bm S W:=by
 subst n
 have hl:=h.aO
 have hn:=h.aA
 have ts:=fP hl (by linarith only[hp]:0<2*H+2) (by linarith only[hc])
 let k:=⌈(2*H+2)*log (Fintype.card V)⌉₊
 have ug:2*k≤Fintype.card V:=
  (Nat.mul_le_mul_left 2 (show k≤k^2 by nlinarith)).trans ts
 exact ht.jJ (by omega) ug (Nat.le_ceil _)
end aF
end
end aa
end
section
namespace aa
lemma ct{ι κ:Type*}[DecidableEq κ]{s:Finset ι}{t:Finset κ}
  {f:ι→ℝ}{g:κ→ℝ}(e:ι→κ)(he:Set.InjOn e ↑s)(wj:s.image e⊆t)
  (h:∀i∈s,f i≤g (e i))(h0:∀j∈t,j∉s.image e→0≤g j):
  ∑i∈s,f i≤∑j∈t,g j:=
 (Finset.sum_le_sum h).trans ((Finset.sum_image he).ge.trans
   (Finset.sum_le_sum_of_subset_of_nonneg wj h0))
section
namespace ah
open Finset Equiv af ay
variable{X:Type*}[Fintype X][DecidableEq X]{A:Finset (Perm X)}{U F V:Finset X}{W k:ℕ}
lemma lG(hm:∀x∉F,∀y∉F,
   ∃g∈ball A W,(∀z∈F,g z=z)∧g x=y)
  (hU:∀x∈U,x∉F)
  (hh:∀g∈ball A ((k+1)*W),(∀z∈F,g z=z)→∃x∈U,g x∈V)
  (hi:∃x∉F,(Fintype.card X-F.card)^k≤
    (U.card*V.card)^k*aA U (cL A U F (k*W)) x):
  ∃y∉F,(Fintype.card X-F.card)^(k+1)≤
   (U.card*V.card)^(k+1)*aA U (cL A U F ((k+1)*W)) y:=by
 obtain⟨x,hx,wk⟩:=hi
 let M:=cL A U F ((k+1)*W)
 let b:=aA U (cL A U F (k*W)) x
 have hd (z:X) (hz:z∈Fᶜ):b≤aA U M z:=by
  obtain⟨g,hg,hf,rT⟩:=hm x hx z (mem_compl.mp hz)
  unfold M
  rw[show(k+1)*W=W+k*W by ring]
  exact mU U _ hg hf rT
 have aj:=lB U M Fᶜ hd
 rw[card_compl]at aj
 have hv:(V\F).Nonempty:=by
  obtain⟨a,ha,hv⟩:=hh 1 (one_mem _ _) (fun _ _=>rfl)
  exact⟨a,mem_sdiff.mpr ⟨hv,hU a ha⟩⟩
 obtain⟨y,hy,mZ⟩:=exists_max_image _ (aA U M) hv
 have an:=lC U M _ (mV hU hh) mZ
 refine⟨y,(mem_sdiff.mp hy).2,?_⟩
 calc
  _=(Fintype.card X-F.card)^k*(Fintype.card X-F.card):=pow_succ _ _
  _≤((U.card*V.card)^k*b)*(Fintype.card X-F.card):=
   Nat.mul_le_mul_right _ wk
  _=(U.card*V.card)^k*((Fintype.card X-F.card)*b):=by ring
  _≤(U.card*V.card)^k*(U.card*M.card):=Nat.mul_le_mul_left _ aj
  _≤(U.card*V.card)^k*(U.card*(V.card*aA U M y)):=by
   exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (an.trans
    (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))))
  _=_:=by rw[pow_succ];ring
lemma a6(hm:∀x∉F,∀y∉F,
   ∃g∈ball A W,(∀z∈F,g z=z)∧g x=y)
  (hU:∀x∈U,x∉F)
  (hk:(U.card*V.card)^k*(Fintype.card X)^U.card<(Fintype.card X-F.card)^k):
  ∃g∈ball A (k*W),(∀z∈F,g z=z)∧∀x∈U,g x∉V:=by
 by_cases hu:0<U.card
 swap
 ·exact⟨1,one_mem _ _,fun _ _=>rfl,by simp[card_eq_zero.mp (by omega:U.card=0)]⟩
 by_contra! hf
 have hd (i:ℕ) (hi:i≤k):
   ∃x∉F,(Fintype.card X-F.card)^i≤
    (U.card*V.card)^i*aA U (cL A U F (i*W)) x:=by
  induction i with
  | zero=>
   simp only[pow_zero,one_mul,zero_mul]
   exact lE A hu hU
  | succ i ih=>
   refine lG hm hU ?_ (ih (by omega))
   exact fun g hg=>hf g (aD (Nat.mul_le_mul_right _ hi) hg)
 obtain⟨x,_,hx⟩:=hd k le_rfl
 apply hk.not_ge
 refine hx.trans (Nat.mul_le_mul_left _ (le_trans (card_le_univ _) ?_))
 rw[Fintype.card_fun,Fintype.card_coe]
end ah
end
section
namespace ah
open Finset Equiv af ay
variable{X:Type*}[Fintype X][DecidableEq X]{A:Finset (Perm X)}{U F V:Finset X}{k W R d:ℕ}{x y jE jF:X}
lemma qB(h:bw A k W)(hk:3≤k)
  (aP:k≤Fintype.card X)
  (hs:(3*V.card)^d*(Fintype.card X)^3<(Fintype.card X-k)^d)(hu:k≤U.card)(hd:Disjoint U V)
  (m0:jE∈V)(gj:jF∈V)(f5:jE≠jF)
  (hf:F.card=k)(hx:x∉F)(hy:y∉F)(eu:x≠y):
  ∃g∈ball A (((1+d)*W)),g x=jE∧g y=jF∧
   Disjoint (F.map g.toEmbedding) V∧(F.map g.toEmbedding\U).card≤3:=by
 obtain⟨T,ht,ed⟩:=exists_subset_card_eq (by omega:k-3≤F.card)
 obtain⟨p,s3,rb,hp⟩:=qz (fun h=>hx (ht h)) (fun h=>hy (ht h))
  eu (fun h=>disjoint_left.mp hd h m0) (fun h=>disjoint_left.mp hd h gj)
  f5 (by omega)
 let P:=insert x (insert y T)
 have hc:P.card<k:=by
  have aj:=card_insert_le x (insert y T)
  have an:=card_insert_le y T
  unfold P
  omega
 have ji:k≤Fintype.card X:=by omega
 obtain⟨a,ha,hh⟩:=h.pl ji hc.le p
 let H:=P.map a.toEmbedding
 let B:=(F\T).map a.toEmbedding
 have hH:H.card<k:=by simpa only[H,card_map]using hc
 have hb:B.card≤3:=by
  unfold B
  rw[card_map,card_sdiff_of_subset ht]
  omega
 have hB (z:X) (hz:z∈B):z∉H:=by
  obtain⟨u,hu,rfl⟩:=mem_map.mp hz
  obtain⟨hu,wm⟩:=mem_sdiff.mp hu
  change a.toEmbedding u∉P.map a.toEmbedding
  rw[mem_map']
  simp only[P,mem_insert]
  rintro(he|he|he)
  ·exact hx (he▸hu)
  ·exact hy (he▸hu)
  ·exact wm he
 obtain ⟨b,i8,cq,n5⟩ :=
  a6 (V := V) (k := d) (h.wd ji hH) hB
   (lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right V.card hb) _)
      (Nat.pow_le_pow_right (by omega) hb)) (hs.trans_le
         (Nat.pow_le_pow_left (Nat.sub_le_sub_left hH.le _) _)))
 have he (z:X) (hz:z∈P):(b*a) z=p z:=
  (cq (a z) (mem_map.mpr ⟨z,hz,rfl⟩)).trans (hh z hz)
 have hg:b*a∈ball A (((1+d)*W)):=by
  rw[Nat.add_mul,one_mul,Nat.add_comm]
  exact mul_mem i8 ha
 have vi (z:X) (hz:z∈T):(b*a) z∈U:=by
  rw[he z (by simp[P,hz])]
  exact hp z hz
 refine⟨b*a,hg,(he x (by simp[P])).trans s3,(he y (by simp[P])).trans rb,?_,?_⟩
 ·refine disjoint_left.mpr fun z hz=> ?_
  obtain⟨v,hv,rfl⟩:=mem_map.mp hz
  by_cases rr:v∈T
  ·exact disjoint_left.mp hd (vi v rr)
  ·exact n5 (a v) (mem_map.mpr ⟨v,mem_sdiff.mpr ⟨hv,rr⟩,rfl⟩)
 ·have eI:F.map (b*a).toEmbedding\U⊆(F\T).map (b*a).toEmbedding:=by
   intro z hz
   obtain⟨hz,kd⟩:=mem_sdiff.mp hz
   obtain⟨v,hv,rfl⟩:=mem_map.mp hz
   exact mem_map.mpr ⟨v,mem_sdiff.mpr ⟨hv,fun h=>kd (vi v h)⟩,rfl⟩
  refine(card_le_card eI).trans ?_
  simpa only[B,card_map]using hb
lemma lH(h:bw A k W)(ha:∀g∈A,g⁻¹∈A)(hk:3≤k)
  (aP:k≤Fintype.card X)
  (hs:(3*V.card)^d*(Fintype.card X)^3<(Fintype.card X-k)^d)(hu:k≤U.card)(hd:Disjoint U V)
  (m0:jE∈V)(gj:jF∈V)(f5:jE≠jF)
  (m1:∀T:Finset X,T.card=k→Disjoint T V→(T\U).card≤3→
    ∃b∈ball A R,b jE=jF∧∀z∈T,b z=z):
  bw A (k+1) (W+(2*((1+d)*W)+R)):=by
 apply h.succ
 intro F hf x hx y hy eu
 obtain⟨g,hg,kc,dg,hv,hc⟩:=qB h hk aP hs hu hd m0 gj f5 hf hx hy eu
 obtain⟨b,hb,i8,cq⟩:=m1 (F.map g.toEmbedding) (by rwa[card_map]) hv hc
 refine⟨g⁻¹*b*g,?_,?_,?_⟩
 ·rw[show 2*((1+d)*W)+R=
   ((1+d)*W)+R+((1+d)*W) by omega]
  exact mul_mem (mul_mem (inv_mem ha hg) hb) hg
 ·intro z hz
  change g.symm (b (g z))=z
  rw[cq (g z) (mem_map.mpr ⟨z,hz,rfl⟩),g.symm_apply_apply]
 ·change g.symm (b (g x))=y
  rw[kc,i8,←dg,g.symm_apply_apply]
end ah
end
section
namespace ah
open af aG fI aS Equiv Finset Real
noncomputable section
variable{X:Type}[Fintype X][DecidableEq X]{S:Finset (Perm X)}{u v x y i j z t:X}
def bA(x y:X):=({x,y}:Finset X)ᶜ
@[simp] lemma en:z∈bA x y↔z≠x∧z≠y:=by simp[bA]
lemma c1(h:x≠y):(bA x y).card=Fintype.card X-2:=by
 simp[bA,card_compl,h]
 omega
structure b0(U Y:Finset X)(ε:ℝ)(w:Perm X→ℝ):Prop where
 a0:∀g,0≤w g
 aT: |(∑g,w g)-1| ≤ε
 ru:∀g,w g≠0→∀i∈U,g i∈Y
 one:∀i∈U,∀z∈Y, |(Y.card:ℝ)*(∑g:Perm X,if g i=z then w g else 0)-1| ≤ε
 two:∀i∈U,∀j∈U,i≠j→∀z∈Y,∀t∈Y,z≠t→
  |(Y.card:ℝ)*((Y.card:ℝ)-1)*(∑g:Perm X,if g i=z∧g j=t then w g else 0)-1| ≤ε
lemma rv(h:aF.dA S):
  ∃p:aN X,p.a1 S ((Fintype.card X)^40)∧
   ∀k≤4,da.rX p k (1/(Fintype.card X:ℝ)):=by
 let n:=Fintype.card X
 have hn:9≤n:=le_trans (by decide) h.aA
 have b7:(1:ℝ)≤n:=by exact_mod_cast(show 1≤n by omega)
 have hl:100000000≤log n:=h.aO
 have hk:((6:ℕ):ℝ)≤log n^3:=by
  exact le_trans (by norm_num;linarith only[hl]:((6:ℕ):ℝ)≤log n)
   (le_self_pow₀ (by linarith only[hl]) (by decide))
 obtain⟨p,hp,hq⟩:=da.lk h.symm h.aO hk (by omega:6≤n)
  (ra h.symm hn h.rt)
 refine⟨p,fun g hg=>aD ?_ (hp g hg),fun k hk x y=>(hq k (by omega) x y).trans ?_⟩
 ·have hu:log n≤(n:ℝ):=(log_le_sub_one_of_pos (zero_lt_one.trans_le b7)).trans
   (sub_le_self _ zero_le_one)
  refine Nat.floor_le_of_le ?_
  rw[Nat.cast_pow,Nat.cast_pow,show(40:ℕ)=30+10 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only[hl]) hu 10) (by positivity)
 ·rw[one_div,←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le b7 (by norm_num)
def two(a b:X)(h:a≠b):aq X 2 where
 toFun j:=if j=0 then a else b
 inj':=by intro i j he;fin_cases i<;>fin_cases j<;>simp_all
def pn(a b c:X)(h:a≠b)(hc:c∈bA a b):aq X 3 where
 toFun j:=if j=0 then a else if j=1 then b else c
 inj':=by
  obtain⟨aj,an⟩:=en.mp hc
  intro i j he
  fin_cases i<;>fin_cases j<;>simp_all
def rx(a b c d:X)(h:a≠b)(hc:c∈bA a b)
  (hd:d∈bA a b)(uA:c≠d):aq X 4 where
 toFun j:=if j=0 then a else if j=1 then b else if j=2 then c else d
 inj':=by
  obtain⟨aj,an⟩:=en.mp hc
  obtain⟨bc,fp⟩:=en.mp hd
  intro i j he
  fin_cases i<;>fin_cases j<;>simp_all
def cB(u v x y:X)(p:aN X)(g:Perm X):ℝ:=
 if g u=x∧g v=y then(Fintype.card (aq X 2):ℝ)*p.w g else 0
lemma e5{p:aN X}{g:Perm X}(h:cB u v x y p g≠0):
  g u=x∧g v=y∧p.w g≠0:=by
 unfold cB at h
 split at h
 ·rename_i he
  exact⟨he.1,he.2,right_ne_zero_of_mul h⟩
 ·exact(h rfl).elim
lemma jK(p:aN X)(hu:u≠v)(hx:x≠y):
  ∑g,cB u v x y p g=
   (Fintype.card (aq X 2):ℝ)*p.ar (two u v hu) (two x y hx):=by
 have rU (g:Perm X):aw 2 g (two u v hu)=two x y hx↔g u=x∧g v=y:=by
  constructor
  ·intro he
   exact⟨congrArg (fun z:aq X 2=>z 0) he,congrArg (fun z:aq X 2=>z 1) he⟩
  ·intro he
   refine Function.Embedding.ext fun j=> ?_
   fin_cases j
   ·exact he.1
   ·exact he.2
 simp only[aN.ar,rU,mul_sum,mul_ite,mul_zero,cB]
lemma lI(p:aN X)(hu:u≠v)(hx:x≠y)
  (hi:i∈bA u v)(hz:z∈bA x y):
  (↑(bA x y).card:ℝ)*(∑g:Perm X,if g i=z then cB u v x y p g else 0)=
    (Fintype.card (aq X 3):ℝ)*p.ar (pn u v i hu hi) (pn x y z hx hz):=by
 have rU (g:Perm X):
   aw 3 g (pn u v i hu hi)=pn x y z hx hz↔(g u=x∧g v=y)∧g i=z:=by
  constructor
  ·intro he
   exact⟨⟨congrArg (fun t:aq X 3=>t 0) he,congrArg (fun t:aq X 3=>t 1) he⟩,
    congrArg (fun t:aq X 3=>t 2) he⟩
  ·intro he
   refine Function.Embedding.ext fun j=> ?_
   fin_cases j
   ·exact he.1.1
   ·exact he.1.2
   ·exact he.2
 have bI:(Fintype.card (aq X 3):ℝ)=
   (↑(bA x y).card:ℝ)*Fintype.card (aq X 2):=by
  rw[c1 hx,bX,bX,Nat.descFactorial_succ,Nat.cast_mul]
 rw[bI,aN.ar,mul_assoc]
 simp only[rU,mul_sum]
 refine sum_congr rfl fun g _=> ?_
 by_cases aj:g u=x∧g v=y<;>by_cases an:g i=z<;>simp[aj,an,cB]
lemma lJ(p:aN X)(hu:u≠v)(hx:x≠y)
  (hi:i∈bA u v)(hj:j∈bA u v)(iO:i≠j)
  (hz:z∈bA x y)(ht:t∈bA x y)(uk:z≠t)
  (hn:3≤Fintype.card X):
  (↑(bA x y).card:ℝ)*((↑(bA x y).card:ℝ)-1)*
    (∑g:Perm X,if g i=z∧g j=t then cB u v x y p g else 0)=
    (Fintype.card (aq X 4):ℝ)*
      p.ar (rx u v i j hu hi hj iO) (rx x y z t hx hz ht uk):=by
 have rU (g:Perm X):
   aw 4 g (rx u v i j hu hi hj iO)=rx x y z t hx hz ht uk↔
    (g u=x∧g v=y)∧(g i=z∧g j=t):=by
  constructor
  ·intro he
   exact⟨⟨congrArg (fun r:aq X 4=>r 0) he,congrArg (fun r:aq X 4=>r 1) he⟩,
    congrArg (fun r:aq X 4=>r 2) he,congrArg (fun r:aq X 4=>r 3) he⟩
  ·intro he
   refine Function.Embedding.ext fun l=> ?_
   fin_cases l
   ·exact he.1.1
   ·exact he.1.2
   ·exact he.2.1
   ·exact he.2.2
 have bI:(Fintype.card (aq X 4):ℝ)=
   (↑(bA x y).card:ℝ)*((↑(bA x y).card:ℝ)-1)*Fintype.card (aq X 2):=by
  rw[c1 hx,bX,bX,Nat.descFactorial_succ,Nat.descFactorial_succ,
   Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_sub (by omega)]
  push_cast
  ring
 rw[bI,aN.ar,mul_assoc (_*(_-1))]
 simp only[rU,mul_sum]
 refine sum_congr rfl fun g _=> ?_
 by_cases aj:g u=x∧g v=y<;>by_cases an:g i=z∧g j=t<;>
  simp[aj,an,cB]
lemma sample(s:aF.dA S)(hu:u≠v)(hx:x≠y):
  ∃w:Perm X→ℝ,b0 (bA u v) (bA x y) (1/(Fintype.card X:ℝ)) w∧
   ∀g,w g≠0→ g∈ball S ((Fintype.card X)^40)∧g u=x∧g v=y:=by
 obtain⟨p,hp,h⟩:=rv s
 have hn:3≤Fintype.card X:=le_trans (by decide) s.aA
 refine⟨cB u v x y p,⟨?_,?_,?_,?_,?_⟩,?_⟩
 ·intro g
  unfold cB
  split
  ·exact mul_nonneg (Nat.cast_nonneg _) (p.a0 g)
  ·exact le_rfl
 ·rw[jK p hu hx]
  exact h _ (by decide) _ _
 ·intro g hg i hi
  obtain⟨rfl,rfl,_⟩:=e5 hg
  simp only[en]at hi⊢
  exact⟨g.injective.ne hi.1,g.injective.ne hi.2⟩
 ·intro i hi z hz
  rw[lI p hu hx hi hz]
  exact h _ (by decide) _ _
 ·intro i hi j hj iO z hz t ht uk
  rw[lJ p hu hx hi hj iO hz ht uk hn]
  exact h _ (by decide) _ _
 ·intro g hg
  obtain⟨aj,an,bc⟩:=e5 hg
  exact⟨hp g bc,aj,an⟩
end
end ah
end
section
open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log id
open Chebyshev
namespace ah.cT
noncomputable section
def H(A:Finset ℕ):ℝ:=∑m∈A,(m:ℝ)⁻¹
def qC (A:Finset ℕ):Prop:=
 ∀m∈A,∀d,d∣m→d∈A
variable{A:Finset ℕ}{X:ℕ}
lemma d0(n:ℕ):H (Icc 1 n)=(harmonic n:ℝ):=by
 rw[harmonic_eq_sum_Icc]
 simp[H]
lemma ry(ha:A⊆Icc 1 X)(hd:qC A):
  (∑m∈A,log m)≤(log 4+4)*X*H A:=by
 let P:=A.sigma fun m=>m.divisors
 let Q:=A.sigma fun a=>Icc 0 ⌊(X:ℝ)/a⌋₊
 let f:(Σ _:ℕ,ℕ)→(Σ _:ℕ,ℕ):=fun p=>⟨p.1/p.2,p.2⟩
 have qD (v:Σ _:ℕ,ℕ) (hv:v∈P):(f v).1*(f v).2=v.1:=
  Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_sigma.mp hv).2)
 have hi:Set.InjOn f ↑P:=by
  intro u hu v hv he
  have jC:u.1=v.1:=by rw[←qD u hu,←qD v hv,he]
  have jD:u.2=v.2:=congrArg Sigma.snd he
  exact Sigma.ext jC (heq_of_eq jD)
 have hs:P.image f⊆Q:=by
  intro u hu
  obtain⟨v,hv,rfl⟩:=mem_image.mp hu
  have aj:=(mem_sigma.mp hv).1
  have an:(f v).1∈A:=hd _ aj _
   (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_sigma.mp hv).2))
  have bc:(0:ℝ)<(f v).1:=Nat.cast_pos.mpr (mem_Icc.mp (ha an)).1
  refine mem_sigma.mpr ⟨an,mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor ?_⟩⟩
  rw[le_div_iff₀ bc,mul_comm]
  exact_mod_cast(qD v hv).le.trans (mem_Icc.mp (ha aj)).2
 calc
  _=∑p∈P,Λ p.2:=by
   unfold P
   rw[sum_sigma]
   simp only[vonMangoldt_sum]
  _≤∑p∈Q,Λ p.2:=
   ct f hi hs (fun _ _=>le_rfl) (fun _ _ _=>vonMangoldt_nonneg)
  _=∑a∈A,ψ ((X:ℝ)/a):=by
   unfold Q
   rw[sum_sigma]
   simp only[psi_eq_sum_Icc]
  _≤∑a∈A,(log 4+4)*X*(a:ℝ)⁻¹:=by
   refine sum_le_sum fun a _=> ?_
   rw[mul_assoc,←div_eq_mul_inv]
   exact psi_le_const_mul_self (by positivity)
  _=_:=(mul_sum _ _ _).symm
lemma o7(ha:A⊆Icc 1 X)(hd:qC A)(hx:0<X):
  (A.card:ℝ)*log X≤(log 4+5)*X*H A:=by
 have hb (a:ℕ) (hh:a∈A):log X≤log a+(X:ℝ)*(a:ℝ)⁻¹:=by
  have hp:(0:ℝ)<a:=Nat.cast_pos.mpr (mem_Icc.mp (ha hh)).1
  have dU:=Real.log_le_sub_one_of_pos (by positivity:0<(X:ℝ)/a)
  rw[log_div (by positivity) hp.ne',div_eq_mul_inv]at dU
  linarith only[dU]
 calc
  _=∑_a∈A,log X:=by rw[sum_const,nsmul_eq_mul]
  _≤∑a∈A,(log a+(X:ℝ)*(a:ℝ)⁻¹):=sum_le_sum hb
  _=(∑a∈A,log a)+X*H A:=by rw[sum_add_distrib,H,mul_sum]
  _≤(log 4+4)*X*H A+X*H A:=add_le_add_left (ry ha hd) _
  _=_:=by ring
end
end ah.cT
end
section
namespace ah.cT
open Nat hiding log
open Finset Real
lemma iw{a:ℕ}(ha:0<a):
  log a=∑p∈a.primeFactors,(a.factorization p:ℝ)*log p:=by
 have he:=congrArg (fun z:ℕ=>(z:ℝ)) (Nat.prod_primeFactors_pow_factorization ha.ne')
 simp only[Nat.cast_prod,Nat.cast_pow]at he
 calc
  _=log (∏p∈a.primeFactors,(p:ℝ)^a.factorization p):=congrArg Real.log he
  _=_:=by
   rw[log_prod]
   ·simp only[Real.log_pow]
   ·intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)
lemma lK{a z:ℕ}(ha:0<a)
  (h:∀p:ℕ,p.Prime→p∣a→p≤z):
  log a=∑p∈z.primesLE,(a.factorization p:ℝ)*log p:=by
 rw[iw ha]
 refine sum_subset ?_ ?_
 ·intro p hp
  obtain⟨hp,tu,_⟩:=Nat.mem_primeFactors.mp hp
  exact mem_primesLE.mpr ⟨h p hp tu,hp⟩
 ·intro p hp ht
  have tu:¬p∣a:=
   fun h'=>ht (mem_primeFactors.mpr ⟨(mem_primesLE.mp hp).2,h',ha.ne'⟩)
  rw[factorization_eq_zero_of_not_dvd tu,Nat.cast_zero,zero_mul]
lemma gW{z p:ℕ}(hp:p.Prime)(h:p≤z):
  (z:ℝ)≤4*((p:ℝ)-1)*(z !).factorization p:=by
 have c5:=hp.two_le
 have ix:=hp.pos
 let q:=z/p
 have ht:p*q≤z:=Nat.mul_div_le _ _
 have hq:1≤q:=Nat.div_pos h ix
 have hc:(p*q)!.factorization p≤(z !).factorization p:=
  (factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).mpr
    (factorial_dvd_factorial ht) p
 rw[factorization_factorial_mul hp]at hc
 have hx:z≤4*(p-1)*(z !).factorization p:=by
  have wq:z<p*q+p:=by
   have he:p*q+z%p=z:=Nat.div_add_mod z p
   have:=Nat.mod_lt z ix
   omega
  have hpp:p≤p*q:=le_mul_of_one_le_right (Nat.zero_le _) hq
  calc
   _≤(2*p)*q:=by rw[Nat.mul_assoc];omega
   _≤_:=Nat.mul_le_mul (by omega) (by omega)
 rw[←Nat.cast_one (R:=ℝ),←Nat.cast_sub hp.one_lt.le]
 exact_mod_cast hx
lemma jL(z:ℕ):
  (∑p∈z.primesLE,((z !).factorization p:ℝ)*log p)≤(z:ℝ)*log z:=by
 have he:∑p∈z.primesLE,((z !).factorization p:ℝ)*log p=
   ∑p∈(z !).primeFactors,((z !).factorization p:ℝ)*log p:=by
  refine sum_subset ?_ ?_
  ·intro p hp
   obtain⟨h,hp⟩:=mem_primesLE.mp hp
   exact mem_primeFactors.mpr ⟨hp,dvd_factorial hp.pos h,factorial_ne_zero _⟩
  ·intro p hp hz
   have ht:z<p:=lt_of_not_ge fun h=>
    hz (mem_primesLE.mpr ⟨h,(mem_primeFactors.mp hp).1⟩)
   rw[factorization_factorial_eq_zero_of_lt ht,Nat.cast_zero,zero_mul]
 rw[he,←iw (factorial_pos _),←Real.log_pow]
 apply Real.log_le_log (by positivity)
 exact_mod_cast Nat.factorial_le_pow z
end ah.cT
end
section
namespace ah.cT
open Finset Real
noncomputable section
variable{U:Finset ℕ}{z p:ℕ}
def cN(U:Finset ℕ)(p:ℕ):ℝ:=
 ∑m∈U,(m.factorization p:ℝ)*(m:ℝ)⁻¹
lemma gk(U:Finset ℕ):0≤H U:=sum_nonneg fun _ _=>by positivity
lemma e6(U:Finset ℕ)(p:ℕ):0≤cN U p:=
 sum_nonneg fun _ _=>by positivity
lemma rz (hp : p.Prime) (hu : ∀ m ∈ U, 0 < m) (hd : qC U) :
  ((p:ℝ)-1)*cN U p≤H U:=by
 let T:=U.filter (p∣·)
 have hi:Set.InjOn (fun v=>v/p) ↑T:=by
  intro a ha b hb he
  exact(Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
   ((congrArg (p*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
 have ht:T.image (·/p)⊆U:=by
  intro z hz
  obtain⟨m,hm,rfl⟩:=mem_image.mp hz
  obtain⟨h,h'⟩:=mem_filter.mp hm
  exact hd m h _ (Nat.div_dvd_of_dvd h')
 have tv (m : ℕ) (hm : m ∈ T) :
   (p:ℝ)*((m.factorization p:ℝ)*(m:ℝ)⁻¹)≤
     (↑(m/p:ℕ):ℝ)⁻¹+((m/p).factorization p:ℝ)*(↑(m/p:ℕ):ℝ)⁻¹:=by
  obtain⟨h,h'⟩:=mem_filter.mp hm
  have hm:=hu m h
  have aj:0< m/p:=Nat.div_pos (Nat.le_of_dvd hm h') hp.pos
  have cX:p*(m/p)=m:=Nat.mul_div_cancel' h'
  have hc:m.factorization p=1+(m/p).factorization p:=by
   calc
    _=(p*(m/p)).factorization p:=congrArg (fun x:ℕ=>x.factorization p) cX.symm
    _=_:=by
          rw[Nat.factorization_mul hp.ne_zero aj.ne',Finsupp.coe_add,Pi.add_apply,
           hp.factorization_self]
  have an:(0:ℝ)<p:=Nat.cast_pos.mpr hp.pos
  have he:(m:ℝ)=(p:ℝ)*(↑(m/p:ℕ):ℝ):=by exact_mod_cast cX.symm
  rw[hc,Nat.cast_add,Nat.cast_one,he,mul_inv]
  field_simp
  exact le_of_eq (by ring)
 have h:(p:ℝ)*cN U p≤H U+cN U p:=by
  calc
   _=∑m∈T,(p:ℝ)*((m.factorization p:ℝ)*(m:ℝ)⁻¹):=by
    rw[cN,mul_sum]
    symm
    refine sum_subset (filter_subset _ _) fun m hm ht=> ?_
    have hn:¬p∣m:=fun h=>ht (mem_filter.mpr ⟨hm,h⟩)
    simp[Nat.factorization_eq_zero_of_not_dvd hn]
   _≤∑k∈U,((k:ℝ)⁻¹+(k.factorization p:ℝ)*(k:ℝ)⁻¹):=
    ct (·/p) hi ht tv (fun _ _ _=>by positivity)
   _=_:=sum_add_distrib
 linarith only[h]
lemma oz(hz:2≤z)(hu:∀m∈U,0< m)
  (hd:qC U)(hs:∀m∈U,∀p:ℕ,p.Prime→p∣m→p≤z):
  (∑m∈U,log m*(m:ℝ)⁻¹)≤4*H U*log z:=by
 have wz (p:ℕ) (hp:p∈z.primesLE):
   (z:ℝ)*cN U p≤4*H U*(z.factorial.factorization p:ℝ):=by
  obtain⟨lf,hp⟩:=Nat.mem_primesLE.mp hp
  calc
   _≤4*((p:ℝ)-1)*(z.factorial.factorization p:ℝ)*cN U p:=
    mul_le_mul_of_nonneg_right (gW hp lf) (e6 _ _)
   _=4*(((p:ℝ)-1)*cN U p)*(z.factorial.factorization p:ℝ):=by ring
   _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rz hp hu hd)
    (by norm_num)) (by positivity)
 have jj:(0:ℝ)<z:=Nat.cast_pos.mpr (by omega)
 have he:(∑m∈U,log m*(m:ℝ)⁻¹)=∑p∈z.primesLE,cN U p*log p:=by
  calc
   _=∑m∈U,∑p∈z.primesLE,(m.factorization p:ℝ)*(m:ℝ)⁻¹*log p:=by
    refine sum_congr rfl fun m hm=> ?_
    rw[lK (hu m hm) (hs m hm),sum_mul]
    exact sum_congr rfl fun p _=>by ring
   _=_:=by rw[sum_comm];simp only[cN,sum_mul]
 rw[he]
 apply le_of_mul_le_mul_left _ jj
 calc
  _=∑p∈z.primesLE,(z:ℝ)*cN U p*log p:=by rw[mul_sum];simp only[mul_assoc]
  _≤∑p∈z.primesLE,4*H U*(z.factorial.factorization p:ℝ)*log p:=by
   refine sum_le_sum fun p hp=>mul_le_mul_of_nonneg_right (wz p hp) (log_nonneg ?_)
   exact_mod_cast(Nat.mem_primesLE.mp hp).2.one_lt.le
  _=4*H U*(∑p∈z.primesLE,(z.factorial.factorization p:ℝ)*log p):=by
   rw[mul_sum]
   simp only[mul_assoc]
  _≤4*H U*(z*log z):=
   mul_le_mul_of_nonneg_left (jL z) (mul_nonneg (by norm_num) (gk _))
  _=_:=by ring
end
end ah.cT
end
end aa
namespace aa
section
namespace ah.cT
open Finset Real
noncomputable section
open scoped Classical
def dh(z y m:ℕ):Prop:=
 ∀p:ℕ,p.Prime→z≤p→p≤y→¬p∣m
def A(X z y:ℕ):Finset ℕ:=
 (Icc 1 X).filter (dh z y)
variable{X z y m:ℕ}
lemma jM:A X z y⊆Icc 1 X:=filter_subset _ _
lemma qE:qC (A X z y):=by
 intro a ha d hd
 obtain⟨ha,hg⟩:=mem_filter.mp ha
 obtain⟨hl,hu⟩:=mem_Icc.mp ha
 exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hl,
  (Nat.le_of_dvd hl hd).trans hu⟩,fun p hp hz hy h=>hg p hp hz hy (h.trans hd)⟩
lemma oA(z:ℕ)(hm:m∈Icc 1 y):
  ∃u v:ℕ,u∈A y z y∧u*v=m∧∀a,dh z y a→Nat.Coprime a v:=by
 obtain⟨hm,wt⟩:=mem_Icc.mp hm
 let S:=m.divisors.filter (dh z y)
 have hs:1∈S:=mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,
  fun _ hp _ _=>hp.not_dvd_one⟩
 obtain⟨u,hu,mZ⟩:=exists_max_image S id ⟨1,hs⟩
 obtain⟨hd,hg⟩:=mem_filter.mp hu
 have pJ:=Nat.dvd_of_mem_divisors hd
 have sV:0<u:=Nat.pos_of_dvd_of_pos pJ hm
 refine⟨u,m/u,mem_filter.mpr ⟨mem_Icc.mpr ⟨sV,(Nat.le_of_dvd hm pJ).trans wt⟩,hg⟩,
  Nat.mul_div_cancel' pJ,fun a ha=>Nat.coprime_of_dvd ?_⟩
 intro p hp tu wu
 have aj:u*p∣m:=(Nat.mul_dvd_mul_left u wu).trans
  (Nat.mul_div_cancel' pJ).dvd
 have an:dh z y (u*p):=by
  intro q hq su sb s4
  rcases hq.dvd_mul.mp s4 with h|h
  ·exact hg q hq su sb h
  ·exact ha q hq su sb (h.trans tu)
 have bc:u*p≤u:=mZ (u*p)
  (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨aj,by omega⟩,an⟩)
 exact(lt_mul_of_one_lt_right sV hp.one_lt).not_ge bc
lemma r0(U V:Finset ℕ):
  H U*H V=∑i∈U×ˢ V,((i.1:ℝ)*(i.2:ℝ))⁻¹:=by
 rw[sum_product]
 simp only[H,Finset.sum_mul,Finset.mul_sum,mul_inv]
 rw[sum_comm]
lemma qF(X z y:ℕ):
  H (A X z y)*H (Icc 1 y)≤H (Icc 1 (X*y))*H (A y z y):=by
 choose! u v hu hv hc using(fun m (hm:m∈Icc 1 y)=>oA z hm)
 let f:ℕ×ℕ→ℕ×ℕ:=fun r=>(r.1*v r.2,u r.2)
 have hi:Set.InjOn f ↑(A X z y×ˢ Icc 1 y):=by
  rintro⟨a,m⟩ ha ⟨b,n⟩ hb he
  obtain⟨ha,hm⟩:=mem_product.mp ha
  obtain⟨hb,hn⟩:=mem_product.mp hb
  change(a*v m,u m)=(b*v n,u n)at he
  obtain⟨jC,jD⟩:=Prod.mk.inj he
  have sS:a∣b:=(hc _ hn a (mem_filter.mp ha).2).dvd_of_dvd_mul_right
   ((dvd_mul_right a (v m)).trans jC.dvd)
  have wv:b∣a:=(hc _ hm b (mem_filter.mp hb).2).dvd_of_dvd_mul_right
   ((dvd_mul_right b (v n)).trans jC.symm.dvd)
  obtain rfl:=Nat.dvd_antisymm sS wv
  have eP:=Nat.eq_of_mul_eq_mul_left (mem_Icc.mp (jM ha)).1 jC
  have he:m=n:=by rw[←hv m hm,←hv n hn,jD,eP]
  rw[he]
 rw[r0,r0]
 refine ct f hi ?_ ?_ (fun _ _ _=>by positivity)
 ·intro r hr
  obtain⟨⟨a,m⟩,h,rfl⟩:=mem_image.mp hr
  obtain⟨ha,hm⟩:=mem_product.mp h
  obtain⟨qa,rS⟩:=mem_Icc.mp (jM ha)
  have vj:v m∣m:=(dvd_mul_left _ _).trans (hv _ hm).dvd
  have vk:=(mem_Icc.mp hm).1
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos qa (Nat.pos_of_dvd_of_pos vj vk),
   Nat.mul_le_mul rS ((Nat.le_of_dvd vk vj).trans (mem_Icc.mp hm).2)⟩,hu _ hm⟩
 ·rintro⟨a,m⟩ h
  have hm:m∈Icc 1 y:=(mem_product.mp h).2
  have he:a*m=a*v m*u m:=by
   calc
    _=a*(u m*v m):=congrArg (a*·) (hv _ hm).symm
    _=_:=by ring
  simp only[f,←Nat.cast_mul,he,le_refl]
end
end ah.cT
end
section
namespace ah
open Finset Equiv
noncomputable section
variable{X:Type}[Fintype X][DecidableEq X]
def a9(w:Perm X→ℝ)(f:Perm X→ℝ):=∑g,w g*f g
lemma gl{I:Type*}(w:Perm X→ℝ)(s:Finset I)(f:I→Perm X→ℝ):
  a9 w (fun g=>∑i∈s,f i g)=∑i∈s,a9 w (f i):=by
 simp only[a9,mul_sum]
 rw[sum_comm]
lemma po(w:Perm X→ℝ)(c:ℝ)(f:Perm X→ℝ):
  a9 w (fun g=>c*f g)=c*a9 w f:=by
 unfold a9
 rw[mul_sum]
 exact sum_congr rfl fun _ _=>mul_left_comm _ _ _
lemma eo(w:Perm X→ℝ)(f h:Perm X→ℝ):
  a9 w (fun g=>f g+h g)=a9 w f+a9 w h:=by
 simp only[a9,mul_add,sum_add_distrib]
lemma dm(w:Perm X→ℝ)(f h:Perm X→ℝ):
  a9 w (fun g=>f g-h g)=a9 w f-a9 w h:=by
 simp only[a9,mul_sub,sum_sub_distrib]
lemma pL(w:Perm X→ℝ)(c:ℝ):
  a9 w (fun _=>c)=(∑g,w g)*c:=by rw[a9,sum_mul]
variable{U Y:Finset X}{ε:ℝ}{w:Perm X→ℝ}{i j:X}
namespace b0
variable(s:b0 U Y ε w)
include s
lemma single(hi:i∈U)(f:X→ℝ)(hf:∀z,0≤f z):
  (1-ε)*(∑z∈Y,f z)≤(Y.card:ℝ)*a9 w (fun g=>f (g i))∧
  (Y.card:ℝ)*a9 w (fun g=>f (g i))≤(1+ε)*(∑z∈Y,f z):=by
 have he:a9 w (fun g=>f (g i))=
   ∑z∈Y,(∑g:Perm X,if g i=z then w g else 0)*f z:=by
  simp only[a9,sum_mul,ite_mul,zero_mul]
  rw[sum_comm (s:=Y)]
  refine sum_congr rfl fun g _=> ?_
  by_cases h:w g=0
  ·simp[h]
  ·simp[sum_ite_eq,s.ru g h _ hi]
 rw[he,mul_sum,mul_sum,mul_sum]
 simp only[←mul_assoc]
 constructor
 ·exact sum_le_sum fun z hz=>mul_le_mul_of_nonneg_right
   (by linarith only[(abs_le.mp (s.one i hi z hz)).1]) (hf z)
 ·exact sum_le_sum fun z hz=>mul_le_mul_of_nonneg_right
   (by linarith only[(abs_le.mp (s.one i hi z hz)).2]) (hf z)
lemma tw(hi:i∈U)(hj:j∈U)(iO:i≠j)
  (f:X→X→ℝ)(hf:∀z t,0≤f z t)(hd:∀z,f z z=0):
  (1-ε)*(∑z∈Y,∑t∈Y,f z t)≤
    (Y.card:ℝ)*((Y.card:ℝ)-1)*a9 w (fun g=>f (g i) (g j))∧
  (Y.card:ℝ)*((Y.card:ℝ)-1)*a9 w (fun g=>f (g i) (g j))≤
    (1+ε)*(∑z∈Y,∑t∈Y,f z t):=by
 have he:a9 w (fun g=>f (g i) (g j))=
   ∑z∈Y,∑t∈Y,(∑g:Perm X,if g i=z∧g j=t then w g else 0)*f z t:=by
  simp only[a9,sum_mul,ite_mul,zero_mul,ite_and]
  have sw (F:X→X→Perm X→ℝ):
    (∑z∈Y,∑t∈Y,∑g,F z t g)=∑g,∑z∈Y,∑t∈Y,F z t g:=by
   exact(sum_congr rfl fun z _=>sum_comm (f:=F z)).trans sum_comm
  rw[sw]
  refine sum_congr rfl fun g _=> ?_
  by_cases h:w g=0
  ·simp[h]
  rw[sum_eq_single_of_mem (g i) (s.ru g h _ hi)]
  ·simp[sum_ite_eq,s.ru g h _ hj]
  ·intro z _ f5
   simp[Ne.symm f5]
 rw[he]
 simp only[mul_sum]
 constructor
 ·refine sum_le_sum fun z hz=>sum_le_sum fun t ht=> ?_
  by_cases h:z=t
  ·subst t;simp[hd]
  rw[←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only[(abs_le.mp (s.two i hi j hj iO z hz t ht h)).1]) (hf _ _)
 ·refine sum_le_sum fun z hz=>sum_le_sum fun t ht=> ?_
  by_cases h:z=t
  ·subst t;simp[hd]
  rw[←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only[(abs_le.mp (s.two i hi j hj iO z hz t ht h)).2]) (hf _ _)
end b0
end
end ah
end
section
namespace aF.ir
open ab Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable{E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{ε:ℝ}
def lL(T:E→ₗ[ℝ] E)(R:ca E):Prop:=
 ∃(e:OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
  (s:Fin (finrank ℝ E)→ℝ),∀i,0<s i∧
     T (e i)=s i•R (e i)∧∀y, ⟪R (e i),T y⟫=s i* ⟪e i,y⟫
omit [FiniteDimensional ℝ E]in
lemma iy{I:Type*}[Fintype I](f:OrthonormalBasis I ℝ E)
  {x y:E}(h:∀i, ⟪f i,x⟫= ⟪f i,y⟫):x=y:=
 calc
  _=∑i, ⟪f i,x⟫•f i:=(f.sum_repr' x).symm
  _=∑i, ⟪f i,y⟫•f i:=by simp only[h]
  _=_:=f.sum_repr' y
lemma kx(T:E→ₗ[ℝ] E)(he:0≤ε)(eP:ε<1)
  (hl:∀x,(1-ε)*‖x‖ ≤ ‖T x‖)(hu:∀x, ‖T x‖ ≤ ‖x‖):
  ∃R:ca E,lL T R∧∀x, ‖R x-T x‖ ≤ε* ‖x‖ :=by
 obtain⟨e,f,s,hs,h⟩:=_root_.aa.ir.qu T eP hl hu
 let R:=e.equiv f (Equiv.refl _)
 have hv (j):R (e j)=f j:=e.equiv_apply_basis f (Equiv.refl _) j
 refine⟨R,⟨e,s,fun i=>⟨lt_of_lt_of_le (sub_pos.mpr eP) (hs i).1,?_,?_⟩⟩,?_⟩
 ·refine iy f fun j=> ?_
  rw[h,real_inner_smul_right,hv]
  by_cases iO:j=i
  ·subst j
   simp only[real_inner_self_eq_norm_sq,e.norm_eq_one,f.norm_eq_one]
  ·rw[e.inner_eq_zero iO,f.inner_eq_zero iO,mul_zero,mul_zero]
 ·intro y
  rw[hv,h]
 ·intro x
  apply(sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
  rw[←f.sum_sq_inner_right,mul_pow,←e.sum_sq_inner_right,mul_sum]
  refine sum_le_sum fun j _=> ?_
  have hc:1-s j≤ε:=by linarith only[(hs j).1]
  rw[inner_sub_right,h,←hv,R.inner_map_map,
   show ⟪e j,x⟫-s j* ⟪e j,x⟫=(1-s j)* ⟪e j,x⟫by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (hs j).2) hc _) (sq_nonneg _)
omit [FiniteDimensional ℝ E]in
lemma pM{T U:E→ₗ[ℝ] E}{R S:ca E}
  (h:∀x y, ⟪T x,y⟫= ⟪x,U y⟫)(hR:lL T R)(hS:lL U S):
  S=R⁻¹:=by
 obtain⟨e,s,he⟩:=hR
 obtain⟨f,t,hf⟩:=hS
 have ht (i j): ⟪e i,S (f j)⟫= ⟪R (e i),f j⟫:=by
  have ha:=h (e i) (f j)
  rw[(he i).2.1,(hf j).2.1,real_inner_smul_left,real_inner_smul_right]at ha
  have hb:=h (S (f j)) (R (e i))
  rw[real_inner_comm,(he i).2.2,(hf j).2.2,
   show ⟪f j,R (e i)⟫= ⟪R (e i),f j⟫from real_inner_comm _ _]at hb
  apply mul_left_cancel₀ (add_pos (he i).1 (hf j).1).ne'
  linarith only[ha,hb]
 have hj (j):S (f j)=R⁻¹ (f j):=by
  refine iy e fun i=> ?_
  rw[ht,←R.inner_map_map (e i) (R⁻¹ (f j)),←ba,mul_inv_cancel,ck]
 ext x
 conv_lhs=>rw[←f.sum_repr' x]
 conv_rhs=>rw[←f.sum_repr' x]
 simp only[map_sum,map_smul,hj]
end
end aF.ir
end
section
namespace ag
open Finset Module
open scoped RealInnerProductSpace
variable{E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{ε:ℝ}
lemma gX (A : E →ₗ[ℝ] E) (he : 0 ≤ ε)
  (hc:∀x, ‖A x‖ ≤ ‖x‖)
  (ha:∀x, ‖A.adjoint (A x)-A x‖ ≤ε* ‖x‖):
  ∃P:Submodule ℝ E,∀x, ‖A x-P.starProjection x‖ ≤5*ε*‖x‖ :=by
 let H:=A.isSymmetric_adjoint_comp_self
 let e:=H.eigenvectorBasis rfl
 let θ:=H.eigenvalues rfl
 let s (j):= ‖A (e j)‖
 have sn (j):A.adjoint (A (e j))=θ j•e j:=by
  simpa only[LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq]using
   H.apply_eigenvectorBasis rfl j
 have mT (j) (x:E): ⟪e j,A.adjoint (A x)⟫=θ j* ⟪e j,x⟫:=by
  rw[A.adjoint_inner_right,←A.adjoint_inner_left,sn,real_inner_smul_left]
 have pk (j):θ j=s j^2:=by
  have h:=mT j (e j)
  rw[A.adjoint_inner_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
   e.norm_eq_one,one_pow,mul_one]at h
  exact h.symm
 have hs (j):0≤ s j∧s j≤1∧s j-s j^2≤ε:=by
  refine⟨norm_nonneg _,(hc _).trans_eq (e.norm_eq_one j),?_⟩
  have hh:=ha (e j)
  rw[norm_sub_rev]at hh
  have h:=(norm_sub_norm_le _ _).trans hh
  rw[sn,pk,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
   e.norm_eq_one,mul_one,mul_one]at h
  exact h
 let S:=univ.filter fun j=>1/2≤ s j
 let P:=jr.slice e S
 have sy (x : E) : ‖A.adjoint (A x) - P.starProjection x‖ ≤ 4*ε*‖x‖ := by
  apply(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw[←e.sum_sq_inner_right,mul_pow,←e.sum_sq_inner_right,mul_sum]
  refine sum_le_sum fun j _=> ?_
  obtain⟨aP,aj,an⟩:=hs j
  rw[inner_sub_right,mT,pk,←Submodule.inner_starProjection_left_eq_right]
  by_cases h:1/2≤ s j
  ·have hj:j∈S:=mem_filter.mpr ⟨mem_univ _,h⟩
   have hx:1-s j^2≤4*ε:=by
    linarith only[an,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr aj),
          sq_nonneg (1-s j)]
   have ht:0≤1-s j^2:=sub_nonneg.mpr (by
    simpa only[one_pow]using pow_le_pow_left₀ aP aj 2)
   rw[show P.starProjection (e j)=e j from jr.eU e S hj,
    show s j^2* ⟪e j,x⟫- ⟪e j,x⟫=-((1-s j^2)*⟪e j,x⟫) by ring,
    neg_sq,mul_pow]
   exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hx _) (sq_nonneg _)
  ·have hj:j∉S:=fun hj=>h (mem_filter.mp hj).2
   have hx:s j^2≤4*ε:=by
    linarith only[an,mul_le_mul_of_nonneg_right (not_le.mp h).le aP,he]
   rw[show P.starProjection (e j)=0 from jr.ej e S hj,inner_zero_left,
    sub_zero,mul_pow]
   exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hx _) (sq_nonneg _)
 refine⟨P,fun x=> ?_⟩
 have nX:=ha x
 rw[norm_sub_rev]at nX
 exact(norm_sub_le_norm_sub_add_norm_sub (A x) (A.adjoint (A x)) (P.starProjection x)).trans
  (by linarith only[nX,sy x])
end ag
end
section
namespace ag
open Polynomial Module ab
variable{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
lemma iW(A:E→ₗ[ℝ] E):
  ∃L:Submodule ℝ (E→L[ℝ] E),finrank ℝ L≤finrank ℝ E∧
   ∀k:ℕ,LinearMap.toContinuousLinearMap (A^k)∈L:=by
 let d:=finrank ℝ E
 let tx:=degreeLTEquiv ℝ d
 let ev:(Fin d→ℝ)→ₗ[ℝ] (E→L[ℝ] E):=
  LinearMap.toContinuousLinearMap.toLinearMap.comp
   ((aeval A).toLinearMap.comp ((degreeLT ℝ d).subtype.comp tx.symm.toLinearMap))
 refine⟨LinearMap.range ev,ev.finrank_range_le.trans_eq ?_,?_⟩
 ·rw[Module.finrank_pi,Fintype.card_fin]
 ·intro k
  have hm:(X^k%ₘ A.charpoly)∈degreeLT ℝ d:=by
   rw[mem_degreeLT]
   have h:=degree_modByMonic_lt (X^k) A.charpoly_monic
   rwa[degree_eq_natDegree A.charpoly_monic.ne_zero,A.charpoly_natDegree]at h
  let p:degreeLT ℝ d:=⟨X^k%ₘ A.charpoly,hm⟩
  refine⟨tx p,?_⟩
  change LinearMap.toContinuousLinearMap (aeval A (tx.symm (tx p)).val)=
   LinearMap.toContinuousLinearMap (A^k)
  rw[tx.symm_apply_apply,A.pow_eq_aeval_mod_charpoly]
omit [FiniteDimensional ℝ E]in
lemma m2(U:ca E)(k:ℕ)(x:E):
  (U.toLinearEquiv.toLinearMap^k) x=(U^k) x:=by
 induction k generalizing x with
 | zero=>rfl
 | succ k ih=>
  rw[pow_succ,pow_succ,Module.End.mul_apply,ba,ih]
  rfl
lemma gm(U:ca E):
  ∃L:Submodule ℝ (E→L[ℝ] E),finrank ℝ L≤finrank ℝ E∧
   ∀k:ℕ,op (U^k)∈L:=by
 obtain⟨L,hd,h⟩:=iW U.toLinearEquiv.toLinearMap
 refine⟨L,hd,?_⟩
 intro k
 have he:LinearMap.toContinuousLinearMap (U.toLinearEquiv.toLinearMap^k)=op (U^k):=
  ContinuousLinearMap.ext (m2 U k)
 rw[←he]
 exact h k
end ag
end
end aa
namespace aa
section
namespace ah
open Finset Equiv
noncomputable section
variable{X:Type}[Fintype X][DecidableEq X]{U Y:Finset X}{ε:ℝ}{w:Perm X→ℝ}{i j:X}{f:X→ℝ}
def ax(Y:Finset X)(f:X→ℝ):=∑z∈Y,(f z)^2
omit [Fintype X] [DecidableEq X]in
lemma cm(Y:Finset X)(f:X→ℝ):0≤ax Y f:=
 sum_nonneg fun _ _=>sq_nonneg _
omit [Fintype X] [DecidableEq X]in
lemma qG(hf:∑z∈Y,f z=0):
  (∑z∈Y,∑t∈Y,(f z-f t)^2)=2*Y.card*ax Y f:=by
 have h (z:X):(∑t∈Y,(f z-f t)^2)=Y.card*(f z)^2+ax Y f:=by
  simp only[sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
   ←mul_sum,hf,mul_zero,sub_zero,ax]
 simp only[h,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,ax]
 ring
lemma b0.wx(s:b0 U Y ε w)(hn:1<(Y.card:ℝ))(he:0≤ε)(eP:ε≤1)
  (hf:∑z∈Y,f z=0)(hi:i∈U)(hj:j∈U):
  (Y.card:ℝ)*a9 w (fun g=>f (g i)*f (g j))≤
    ((if i=j then 1 else 0)+2*ε)*ax Y f:=by
 have hc (x:X) (hx:x∈U):
   (Y.card:ℝ)*a9 w (fun g=>(f (g x))^2)≤(1+ε)*ax Y f:=
  (s.single hx (fun z=>(f z)^2) (fun _=>sq_nonneg _)).2
 by_cases h:i=j
 ·subst j
  simp only[↓reduceIte,←sq]
  exact(hc _ hi).trans (mul_le_mul_of_nonneg_right (by linarith only[he]) (cm _ _))
 have hd:=(s.tw hi hj h (fun z t=>(f z-f t)^2) (fun _ _=>sq_nonneg _)
  (fun z=>by simp)).1
 rw[qG hf]at hd
 have hx:2*(1-ε)*ax Y f≤(Y.card:ℝ)*a9 w (fun g=>(f (g i)-f (g j))^2):=by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
  linarith only[hd,mul_nonneg (sub_nonneg.mpr eP) (cm Y f)]
 have hk:(fun g:Perm X=>(f (g i)-f (g j))^2)=
   fun g=>(f (g i))^2+(f (g j))^2-2*(f (g i)*f (g j)):=by
  funext g
  ring
 rw[hk,dm,eo,po]at hx
 rw[if_neg h,zero_add]
 linarith only[hx,hc _ hi,hc _ hj]
end
end ah
end
section
namespace ah
open Finset Equiv Real ay
noncomputable section
structure cO(n R:ℕ)(W:ℝ)(D:Finset ℕ)(w:ℕ→ℕ):Prop where
 aA:2≤n
 m3:2≤R
 pos:∀d∈D,1≤d
 c6:∀d∈D,d≤n
 oc:∀d∈D,d≤w d
 aT:(∑d∈D,(w d:ℝ))=n
 db:∀U⊆D,∀Q:ℕ,1≤Q→Q≤n^R→(∀d∈U,d∣Q)→
  (∑d∈U,(w d:ℝ))<W
variable{n R:ℕ}{W:ℝ}{D:Finset ℕ}{w:ℕ→ℕ}
lemma rA{X:Type*}[Fintype X][DecidableEq X](h:Perm X)
  (hn:2≤Fintype.card X)(hr:2≤R)
  (hb:∀Q:ℕ,1≤Q→Q≤(Fintype.card X)^R→
    (((h^Q).supportᶜ).card:ℝ)<W):
  ∃D w,cO (Fintype.card X) R W D w:=by
 let f (x:X):=orderOf (h.cycleOf x)
 let D:=univ.image f
 let w (d:ℕ):=(univ.filter fun x=>f x=d).card
 have he (U:Finset ℕ):
   (∑d∈U,(w d:ℝ))=((univ.filter fun x=>f x∈U).card:ℝ):=by
  unfold w
  exact_mod_cast sum_card_fiberwise_eq_card_filter univ U f
 refine⟨D,w,hn,hr,?_,?_,?_,?_,?_⟩
 ·intro d hd
  obtain⟨x,_,rfl⟩:=mem_image.mp hd
  exact orderOf_pos _
 ·intro d hd
  obtain⟨x,_,rfl⟩:=mem_image.mp hd
  exact dr _ _
 ·intro d hd
  obtain⟨x,_,rfl⟩:=mem_image.mp hd
  have ht:=gg h 0 x (by simp)
  simpa[f,w]using ht
 ·rw[he,filter_eq_self.mpr (fun x hx=>mem_image_of_mem _ hx),card_univ]
 ·intro U _ Q hp hq hd
  rw[he]
  refine lt_of_le_of_lt ?_ (hb Q hp hq)
  apply Nat.cast_le.mpr
  refine card_le_card fun x hx=>mem_compl.mpr (Perm.notMem_support.mpr ?_)
  exact(bW h x Q).mpr (hd _ (mem_filter.mp hx).2)
namespace cO
variable(H:cO n R W D w)
include H
lemma tz(d:ℕ)(hd:d∈D):(w d:ℝ)<W:=by
 have h:=H.db {d} (singleton_subset_iff.mpr hd) d (H.pos d hd)
  ((H.c6 d hd).trans (le_self_pow₀ (le_trans (by decide : 1 ≤ 2) H.aA)
    (by have:=H.m3;omega))) (fun a ha=>(mem_singleton.mp ha).dvd)
 simpa using h
omit H in
lemma choose{s:ℕ}(hs:1≤ s){U:Finset ℕ}(hw:∀d∈U,W≤(s:ℝ)*w d)(hc:s≤U.card):
  ∃T⊆U,T.card=s∧W≤∑d∈T,(w d:ℝ):=by
 obtain⟨T,ht,hc⟩:=exists_subset_card_eq hc
 refine⟨T,ht,hc,?_⟩
 apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hs:(0:ℝ)<s)
 rw[mul_sum]
 have h:=sum_le_sum (s:=T) fun d hd=>hw d (ht hd)
 rwa[sum_const,nsmul_eq_mul,hc]at h
lemma tA{U:Finset ℕ}(hU:U⊆D)
  (hw:∀d∈U,W≤(R:ℝ)*w d):
  (∑d∈U,(w d:ℝ))≤R*W:=by
 have hr:1≤R:=(by decide:1≤2).trans H.m3
 by_cases hc:R≤U.card
 ·obtain⟨T,ht,hc,hs⟩:=choose hr hw hc
  have hd:=ht.trans hU
  have hu:∏d∈T,d≤n^R:=by
   rw[←hc,←prod_const]
   exact prod_le_prod' fun d h=>H.c6 d (hd h)
  exact False.elim (hs.not_gt (H.db T hd (∏d∈T,d)
   (show 0<∏d∈T,d from prod_pos fun d h=>H.pos d (hd h)) hu (fun d h=>dvd_prod_of_mem id h)))
 have hp:0≤W:=by
  simpa using(H.db ∅ (empty_subset _) 1 le_rfl
   (one_le_pow₀ ((by decide:1≤2).trans H.aA)) (by simp)).le
 calc
  _≤∑_d∈U,W:=sum_le_sum fun d hd=>(H.tz d (hU hd)).le
  _=U.card*W:=by rw[sum_const,nsmul_eq_mul]
  _≤_:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lt_of_not_ge hc).le) hp
end cO
end
end ah
end
section
namespace ah.cO
open Finset Real
noncomputable section
variable{n R r:ℕ}{W:ℝ}{D:Finset ℕ}{w:ℕ→ℕ}
def ky(D:Finset ℕ)(w:ℕ→ℕ)(W:ℝ)(r:ℕ):=
 D.filter fun d=>(r:ℝ)*w d<W
lemma oB(D:Finset ℕ)(w:ℕ→ℕ)(W:ℝ)(r:ℕ):
  ky D w W (2*r)⊆ky D w W r:=by
 intro d hd
 obtain⟨h,h'⟩:=mem_filter.mp hd
 exact mem_filter.mpr ⟨h,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
  (Nat.cast_le.mpr (by omega:r≤2*r)) (Nat.cast_nonneg _)) h'⟩
lemma pN (H : cO n R W D w) (hw : 0 < W)
  (hb:∀r:ℕ,2≤r→∀U⊆D,(∀d∈U,(r:ℝ)*w d<W)→
    (∀d∈U,W≤((2*r:ℕ):ℝ)*w d)→(U.card:ℝ)*log n≤46080*W*log (4*r)):
  (n:ℝ)*log n≤R*W*log n+184320*W^2*log (4*R)/R:=by
 have hn:=H.aA
 have hl:0≤log n:=log_nonneg (by exact_mod_cast(show 1≤n by omega))
 have tB (k r : ℕ) (hr : 2 ≤ r) (hk : W < (2:ℝ)^k*r) :
   (∑d∈ky D w W r,(w d:ℝ))*log n≤184320*W^2*log (4*r)/r:=by
  induction k generalizing r with
  | zero=>
   rw[pow_zero,one_mul]at hk
   have he:ky D w W r=∅:=by
    refine eq_empty_iff_forall_notMem.mpr fun d hd=> ?_
    obtain⟨hd,h⟩:=mem_filter.mp hd
    have fM:(1:ℝ)≤w d:=by exact_mod_cast(H.pos d hd).trans (H.oc d hd)
    exact h.not_ge (hk.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) fM))
   rw[he,sum_empty,zero_mul]
   have ht:(2:ℝ)≤r:=by exact_mod_cast hr
   have pD:0≤log (4*r):=log_nonneg (by linarith)
   positivity
  | succ k ih=>
   have mo:(2:ℝ)≤r:=by exact_mod_cast hr
   have hp:(0:ℝ)<r:=by linarith
   let U:=ky D w W r\ky D w W (2*r)
   have hd:U⊆D:=sdiff_subset.trans (filter_subset _ _)
   have hu (d:ℕ) (h:d∈U):(r:ℝ)*w d<W:=
    (mem_filter.mp (mem_sdiff.mp h).1).2
   have kd (d:ℕ) (h:d∈U):W≤((2*r:ℕ):ℝ)*w d:=
    le_of_not_gt fun h'=>(mem_sdiff.mp h).2 (mem_filter.mpr ⟨hd h,h'⟩)
   have n1:=hb r hr U hd hu kd
   have tC:(∑d∈U,(w d:ℝ))*log n≤46080*W^2*log (4*r)/r:=by
    have la:(∑d∈U,(w d:ℝ))≤U.card*(W/r):=by
          have h:=sum_le_sum (s:=U) fun d hd=>
           (le_div_iff₀ hp).mpr ((mul_comm (w d:ℝ) _).le.trans (hu d hd).le)
          rwa[sum_const,nsmul_eq_mul]at h
    refine(mul_le_mul_of_nonneg_right la hl).trans ?_
    rw[mul_right_comm]
    refine(mul_le_mul_of_nonneg_right n1 (by positivity:0≤W/r)).trans_eq ?_
    ring
   have ji:W<(2:ℝ)^k*↑(2*r:ℕ):=by
    rw[Nat.cast_mul,Nat.cast_ofNat,←mul_assoc,←pow_succ]
    exact hk
   have hh:=ih (2*r) (by omega) ji
   rw[Nat.cast_mul,Nat.cast_ofNat]at hh
   have pD:log (4*(2*r))≤3/2*log (4*r):=by
    have h:=log_le_log (by norm_num:(0:ℝ)<2^2)
          (by linarith:(2:ℝ)^2≤4*r)
    rw[log_pow]at h
    rw[show 4*(2*(r:ℝ))=2*(4*r) by ring,log_mul (by norm_num) (by positivity)]
    push_cast at h
    linarith only[h]
   have dU:=hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left pD (by positivity)) (by positivity))
   rw[←sum_sdiff (oB D w W r),add_mul]
   refine(add_le_add tC dU).trans_eq ?_
   ring
 obtain⟨k,hk⟩:=pow_unbounded_of_one_lt W (by norm_num:(1:ℝ)<2)
 have hr:(1:ℝ)≤R:=by exact_mod_cast(show 1≤R by have:=H.m3;omega)
 have ht:=tB k R H.m3 (hk.trans_le (le_mul_of_one_le_right (by positivity) hr))
 have hh:=H.tA (show D\ky D w W R⊆D from sdiff_subset)
  (fun d h=>le_of_not_gt fun h'=>(mem_sdiff.mp h).2
    (mem_filter.mpr ⟨(mem_sdiff.mp h).1,h'⟩))
 have he:(∑d∈D\ky D w W R,(w d:ℝ))+(∑d∈ky D w W R,(w d:ℝ))=n:=
  (sum_sdiff (show ky D w W R⊆D from filter_subset _ _)).trans H.aT
 have dU:=add_le_add (mul_le_mul_of_nonneg_right hh hl) ht
 rwa[←add_mul,he]at dU
end
end ah.cO
end
section
namespace ah
open Finset af aG aS Equiv Real ay
variable{X:Type*}[Fintype X][DecidableEq X]{A:Finset (Perm X)}{U V:Finset X}{k K d R:ℕ}{jE jF:X}
lemma rB(ha:∀g∈A,g⁻¹∈A)(h9:eO A)
  (hn:9≤Fintype.card X)(hk:k≤3)(hr:(Fintype.card X)^3≤R):
  bw A k R:=by
 intro x y
 obtain⟨g,hg,he⟩:=ef ha hn h9 (by omega:k≤9) x y
 refine⟨g,aD ?_ hg,he⟩
 have hc:=Fintype.card_le_of_injective (fun u:aq X k=>(u:Fin k→X))
  (fun _ _ h=>Function.Embedding.ext (congrFun h))
 rw[Fintype.card_fun,Fintype.card_fin]at hc
 exact hc.trans ((pow_le_pow_right₀ (by omega:1≤Fintype.card X) (by omega:k≤3)).trans hr)
lemma oC{b:ℕ}:
  b*(4+2*d)^k+(2*((1+d)*(b*(4+2*d)^k))+b)≤
   b*(4+2*d)^(k+1):=by
 have h:b≤b*(4+2*d)^k:=
  le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by omega))
 rw[pow_succ]
 calc
  _≤b*(4+2*d)^k+(2*((1+d)*(b*(4+2*d)^k))+b*(4+2*d)^k):=by omega
  _=_:=by ring
lemma fx (ha : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : eO A)
  (hn:9≤Fintype.card X)(hr:(Fintype.card X)^3≤R)
  (hs:(3*V.card)^d*(Fintype.card X)^3<(Fintype.card X-K)^d)(hu:K≤U.card)(hd:Disjoint U V)
  (m0:jE∈V)(gj:jF∈V)(f5:jE≠jF)
  (m1:∀T:Finset X,T.card<K→Disjoint T V→(T\U).card≤3→
    ∃b∈ball A R,b jE=jF∧∀z∈T,b z=z):
  bw A K (R*(4+2*d)^K):=by
 have tD (j:ℕ) (hj:j≤3):
   bw A j (R*(4+2*d)^j):=
  (rB ha h9 hn hj hr).eN
    (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by omega)))
 have tB (j : ℕ) (hj : j ≤ K) :
   bw A j (R*(4+2*d)^j):=by
  induction j with
  | zero=>exact tD 0 (by omega)
  | succ j ih=>
   by_cases h:j<3
   ·exact tD _ (by omega)
   ·have tE:=lH (ih (by omega)) ha (by omega)
          ((Nat.le_of_succ_le hj).trans (hu.trans (card_le_univ _))) (hs.trans_le
            (Nat.pow_le_pow_left (Nat.sub_le_sub_left (by omega:j≤K) _) _))
          (show j≤U.card by omega) hd m0 gj f5 (R:=R)
          (fun T hT=>m1 T (by omega))
    exact tE.eN oC
 exact tB K le_rfl
lemma jN{n:ℕ}{C:ℝ}(hL:1≤log n)(hC:0<C)(d:ℕ):
  (4+2*d)^⌈C*log n⌉₊≤n^((4+2*d)*⌈C+1⌉₊):=by
 have hp:(0:ℝ)<n:=by
  have:n≠0:=by intro h;rw[h,Nat.cast_zero,log_zero]at hL;norm_num at hL
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero this)
 have hl:0<log n:=by linarith only[hL]
 have aj:(⌈C*log n⌉₊:ℝ)≤⌈C+1⌉₊*log n:=by
  linarith only[hL,Nat.ceil_lt_add_one (by positivity:0≤C*log n),
   mul_le_mul_of_nonneg_right (Nat.le_ceil (C+1)) hl.le]
 let a:ℕ:=4+2*d
 have ha:(1:ℝ)≤a:=by exact_mod_cast(show 1≤a by unfold a;omega)
 have an:log a≤(a:ℝ):=(Real.log_le_sub_one_of_pos
  (by linarith only[ha]:0<(a:ℝ))).trans (by linarith)
 suffices hh:(a:ℝ)^⌈C*log n⌉₊≤(n:ℝ)^(a*⌈C+1⌉₊) by exact_mod_cast hh
 apply(Real.log_le_log_iff (by positivity) (by positivity)).mp
 rw[log_pow,log_pow,Nat.cast_mul,mul_assoc,mul_comm (⌈C*log n⌉₊:ℝ)]
 exact mul_le_mul an aj (by positivity) (by positivity)
end ah
end
section
namespace ah
open Finset Equiv
noncomputable section
variable{X:Type}[Fintype X][DecidableEq X]{R:ℕ}{T:ℝ}
lemma rC (h:Perm X)(ht:0<T)
  (uM:∃Q:ℕ,1≤Q∧Q≤(Fintype.card X)^R∧T≤(((h^Q).supportᶜ).card:ℝ)):
  ∃Q:ℕ,1≤Q∧Q≤(Fintype.card X)^(R+1)∧T≤(((h^Q).supportᶜ).card:ℝ)∧
   ∀j:ℕ,1≤j→(((h^Q)^j).supportᶜ).card≤j*((h^Q).supportᶜ).card:=by
 let n:=Fintype.card X
 let f:=fun Q:ℕ=>((h^Q).supportᶜ).card
 let D:=(Icc 1 (n^(R+1))).filter fun Q=>Q≤n^R*f Q
 have ro {Q:ℕ} (hp:1≤Q) (hq:Q≤n^R*f Q):Q∈D:=by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,?_⟩,hq⟩
  rw[pow_succ]
  exact hq.trans (Nat.mul_le_mul_left _ (card_le_univ _))
 obtain⟨q,hq,eQ,hf⟩:=uM
 have sX:1≤f q:=Nat.cast_pos.mp (ht.trans_le hf)
 have vl:=ro hq (eQ.trans (le_mul_of_one_le_right (Nat.zero_le _) sX))
 obtain⟨Q,hQ,mZ⟩:=exists_max_image D f ⟨q,vl⟩
 obtain⟨hQ,uN⟩:=mem_filter.mp hQ
 obtain⟨aj,an⟩:=mem_Icc.mp hQ
 refine⟨Q,aj,an,hf.trans (Nat.cast_le.mpr (mZ q vl)),?_⟩
 intro j hj
 rw[←pow_mul]
 change f (Q*j)≤j*f Q
 by_contra! he
 have iI:Q*j∈D:=by
  apply ro (Nat.mul_pos aj hj)
  refine(Nat.mul_le_mul_right j uN).trans ?_
  rw[Nat.mul_assoc,Nat.mul_comm (f Q)]
  exact Nat.mul_le_mul_left _ he.le
 exact he.not_ge ((mZ _ iI).trans (le_mul_of_one_le_left (Nat.zero_le _) hj))
lemma oD{n f:ℕ}(hf:1≤f)(hu:f≤n):
  ∃k:ℕ,1≤k∧k^2*f≤n∧n<(k+1)^2*f:=by
 let D:=(Icc 1 n).filter fun k=>k^2*f≤n
 have iI {k:ℕ} (hp:1≤k) (h:k^2*f≤n):k∈D:=by
  have ht:=le_self_pow₀ hp (by decide:2≠0)
  have ed:=le_mul_of_one_le_right (Nat.zero_le (k^2)) hf
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,ht.trans (ed.trans h)⟩,h⟩
 obtain⟨k,hk,h⟩:=exists_max_image D id ⟨1,iI le_rfl (by simpa using hu)⟩
 obtain⟨hk,ji⟩:=mem_filter.mp hk
 refine⟨k,(mem_Icc.mp hk).1,ji,lt_of_not_ge ?_⟩
 exact fun hx=>(Nat.not_succ_le_self k) (h _ (iI (by omega) hx))
end
end ah
end
section
namespace ah
open Finset Equiv
noncomputable section
variable{X:Type}[Fintype X][DecidableEq X]{T C U Y:Finset X}{ε μ:ℝ}{w:Perm X→ℝ}{i j:X}
def cu(C:Finset X)(x:X):ℝ:=if x∈C then 1 else 0
def cS(T C:Finset X)(g:Perm X):ℝ:=∑i∈T,cu C (g i)
def sA(T C:Finset X)(g:Perm X):=(T.filter fun i=>g i∈C).image g
omit [Fintype X]in
lemma pO(T C:Finset X)(g:Perm X):((sA T C g).card:ℝ)=cS T C g:=by
 simp only[sA,card_image_of_injective _ g.injective,cS,cu,←sum_filter,
  sum_const,nsmul_eq_mul,mul_one]
omit [Fintype X]in
lemma m4(hc:C⊆Y):(∑z∈Y,cu C z)=(C.card:ℝ):=by
 simp only[cu,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hc,
  sum_const,nsmul_eq_mul,mul_one]
omit [Fintype X]in
lemma gn(C:Finset X)(z:X):0≤cu C z:=by unfold cu;split<;>norm_num
lemma b0.first(s:b0 U Y ε w)(ht:T⊆U)(hc:C⊆Y)(hn:0<(Y.card:ℝ))
  (hm:Y.card*μ=(T.card:ℝ)*C.card):
  (1-ε)*μ≤a9 w (cS T C)∧a9 w (cS T C)≤(1+ε)*μ:=by
 have h (i:X) (hi:i∈T):=s.single (ht hi) (cu C) (gn C)
 simp only[m4 hc]at h
 have la:=gl w T (fun i g=>cu C (g i))
 change a9 w (cS T C)=_ at la
 rw[la]
 constructor
 ·apply le_of_mul_le_mul_left _ hn
  rw[mul_left_comm (Y.card:ℝ) (1-ε),hm,mul_sum]
  have he:=sum_le_sum (s:=T) fun i hi=>(h i hi).1
  rw[sum_const,nsmul_eq_mul]at he
  linarith only[he]
 ·apply le_of_mul_le_mul_left _ hn
  rw[mul_left_comm (Y.card:ℝ) (1+ε),hm,mul_sum]
  have he:=sum_le_sum (s:=T) fun i hi=>(h i hi).2
  rw[sum_const,nsmul_eq_mul]at he
  linarith only[he]
lemma b0.qH(s:b0 U Y ε w)(he:0≤ε)(hn:1<(Y.card:ℝ))
  (hc:C⊆Y)(hi:i∈U)(hj:j∈U):
  a9 w (fun g=>cu C (g i)*cu C (g j))≤
   (if i=j then a9 w (fun g=>cu C (g i))else 0)+
   (1+ε)*(C.card:ℝ)^2/(Y.card*((Y.card:ℝ)-1)):=by
 have b7:=sub_pos.mpr hn
 have hN:0<(Y.card:ℝ)*((Y.card:ℝ)-1):=mul_pos (zero_lt_one.trans hn) b7
 by_cases h:i=j
 ·subst j
  have hm (z:X):cu C z*cu C z=cu C z:=by unfold cu;split<;>simp
  simp only[hm,↓reduceIte]
  exact le_add_of_nonneg_right (by positivity)
 rw[if_neg h,zero_add,le_div_iff₀ hN,mul_comm]
 let F:=fun z t=>if z=t then(0:ℝ)else cu C z*cu C t
 have hf (z t):0≤F z t:=by
  unfold F
  split
  ·exact le_rfl
  ·exact mul_nonneg (gn _ _) (gn _ _)
 have hh:=(s.tw hi hj h F hf (by intro z;simp[F])).2
 have nY (g:Perm X):F (g i) (g j)=cu C (g i)*cu C (g j):=
  if_neg (g.injective.ne h)
 simp only[nY]at hh
 refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
 calc
  _≤∑z∈Y,∑t∈Y,cu C z*cu C t:=by
   refine sum_le_sum fun z _=>sum_le_sum fun t _=> ?_
   unfold F
   split
   ·exact mul_nonneg (gn _ _) (gn _ _)
   ·exact le_rfl
  _=_:=by rw[←sum_mul_sum,m4 hc,sq]
lemma b0.ei(s:b0 U Y ε w)(he:0≤ε)(hn:1<(Y.card:ℝ))
  (ht:T⊆U)(hc:C⊆Y)(hm:Y.card*μ=(T.card:ℝ)*C.card):
  a9 w (fun g=>cS T C g^2)≤a9 w (cS T C)+
   ((1+ε)*(Y.card:ℝ)/((Y.card:ℝ)-1))*μ^2:=by
 have h':=zero_lt_one.trans hn
 have hp:=sub_pos.mpr hn
 have h:=sum_le_sum (s:=T) fun i hi=>sum_le_sum (s:=T) fun j hj=>
  s.qH he hn hc (ht hi) (ht hj)
 simp only[sum_add_distrib,sum_ite_eq]at h
 rw[show(fun g=>cS T C g^2)=fun g=>∑i∈T,∑j∈T,
    cu C (g i)*cu C (g j) by simp only[cS,sq,sum_mul_sum]]
 rw[show a9 w (cS T C)=∑i∈T,a9 w (fun g=>cu C (g i))from
  gl w T (fun i g=>cu C (g i))]
 simp only[gl]
 refine h.trans_eq ?_
 rw[sum_congr rfl (show∀i∈T,(if i∈T then a9 w (fun g=>cu C (g i))else 0)=
  a9 w (fun g=>cu C (g i))from fun i hi=>if_pos hi)]
 simp only[sum_const,nsmul_eq_mul]
 congr 1
 field_simp
 linarith only[congrArg (fun x=>x^2) hm]
end
end ah
end
section
namespace ah
open Real
noncomputable section
def dB(k:ℕ):ℝ:=min (19/20) (4/((k:ℝ)+1))
lemma gp(k:ℕ):0<dB k:=by unfold dB;positivity
lemma pq(k:ℕ):dB k≤19/20:=min_le_left _ _
lemma lM(k:ℕ):dB k*((k:ℝ)+1)≤4:=
 (le_div_iff₀ (by positivity:0<(k:ℝ)+1)).mp (min_le_right _ _)
lemma oE{n k f:ℕ}(hu:n<(k+1)^2*f):
  (dB k)^130*(n:ℝ)≤(f:ℝ)/8:=by
 have aP:=gp k
 have aj:dB k^128≤1/128:=
  (pow_le_pow_left₀ aP.le (pq _) _).trans (by norm_num)
 have an:dB k^2*((k:ℝ)+1)^2≤16:=by
  rw[←mul_pow]
  exact(pow_le_pow_left₀ (by positivity) (lM k) 2).trans (by norm_num)
 have bc:(n:ℝ)≤((k:ℝ)+1)^2*f:=by exact_mod_cast hu.le
 calc
  _≤dB k^130*(((k:ℝ)+1)^2*f):=
   mul_le_mul_of_nonneg_left bc (by positivity)
  _=dB k^128*(dB k^2*((k:ℝ)+1)^2)*f:=by
   rw[show(130:ℕ)=128+2 from rfl,pow_add]
   ring
  _≤1/128*16*(f:ℝ):=mul_le_mul_of_nonneg_right
   (mul_le_mul aj an (by positivity) (by norm_num)) (Nat.cast_nonneg _)
  _=_:=by ring
lemma oF{n k f:ℕ}{N:ℝ}(hn:100000000≤n)
  (hN:N=(n:ℝ)-2)(hk:1≤k)(hf:1≤f)
  (aj:k^2*f≤n)(an:2*f≤n):
  1+k*((k:ℝ)*f/N)+((k:ℝ)+1)*(2*(1/(n:ℝ)))≤
   ((k:ℝ)+1)*(9/10*dB k):=by
 have b7:(100000000:ℝ)≤n:=by exact_mod_cast hn
 have dj:0<(n:ℝ):=by linarith only[b7]
 have vm:0<N:=by linarith only[hN,b7]
 have ht:(k:ℝ)^2*f≤n:=by exact_mod_cast aj
 have ed:(k:ℝ)^2≤n:=by
  exact_mod_cast(le_mul_of_one_le_right (Nat.zero_le _) hf).trans aj
 have q7:((k:ℝ)+1)*(2*(1/(n:ℝ)))≤1/20:=by
  rw[←mul_div_assoc,mul_one,←mul_div_assoc,div_le_iff₀ dj]
  linarith only[ed,b7,sq_nonneg ((k:ℝ)-40)]
 have hb:(k:ℝ)*((k:ℝ)*f/N)≤11/10:=by
  rw[←mul_div_assoc,div_le_iff₀ vm]
  linarith only[hN,ht,b7]
 unfold dB
 rw[←mul_assoc ((k:ℝ)+1) (9/10:ℝ)]
 rw[mul_min_of_nonneg _ _ (by positivity)]
 apply le_min
 ·by_cases h:k=1
  ·subst k
   have tF:2*(f:ℝ)≤n:=by exact_mod_cast an
   have hs:(f:ℝ)/N≤3/5:=by
    rw[div_le_iff₀ vm]
    linarith only[hN,b7,tF]
   norm_num at q7⊢
   linarith only[hs,q7]
  have tG:(2:ℝ)≤k:=by exact_mod_cast(by omega:2≤k)
  linarith only[q7,hb,tG]
 ·rw[mul_right_comm _ (9/10:ℝ),mul_div_cancel₀ _ (by positivity)]
  linarith only[hb,q7]
end
end ah
end
section
namespace ah
open Finset Equiv
noncomputable section
lemma rD{ε N μ M A B:ℝ}(he:ε≤1/100000)(hN:100000≤N)
  (hm:1000≤μ)(ht: |M-1| ≤ε)
  (aj:(1-ε)*μ≤A∧A≤(1+ε)*μ)
  (an:B≤A+(1+ε)*N/(N-1)*μ^2):
  B-2*μ*A+M*μ^2≤μ^2/200:=by
 have hp:0≤μ:=by linarith only[hm]
 have bc:(1+ε)*N/(N-1)≤1001/1000:=by
  rw[div_le_iff₀ (by linarith only[hN])]
  linarith only[hN,mul_le_mul_of_nonneg_right he (by linarith only[hN]:0≤N)]
 have fp:M≤1+1/100000:=by linarith only[he,(abs_le.mp ht).2]
 have n8:99999/100000*μ≤A:=by
  linarith only[aj.1,mul_le_mul_of_nonneg_right he hp]
 have qI:A≤2*μ:=by
  linarith only[aj.2,mul_le_mul_of_nonneg_right he hp,hp]
 linarith only[an,qI,mul_le_mul_of_nonneg_right bc (sq_nonneg μ),
  mul_le_mul_of_nonneg_right fp (sq_nonneg μ),mul_le_mul_of_nonneg_right n8 hp,
  mul_le_mul_of_nonneg_right hm hp,hp]
variable{X:Type}[Fintype X][DecidableEq X]{U Y:Finset X}{ε μ H:ℝ}{w:Perm X→ℝ}
lemma b0.oG(s:b0 U Y ε w)(he:ε≤1/100000)
  (hn:100000≤(Y.card:ℝ))(hm:1000≤μ)
  (F G:Perm X→ℝ)(hg:∀g,0≤G g)(hH:0≤H)
  (aj:(1-ε)*μ≤a9 w F∧a9 w F≤(1+ε)*μ)
  (an:a9 w (fun g=>(F g)^2)≤a9 w F+
    ((1+ε)*(Y.card:ℝ)/((Y.card:ℝ)-1))*μ^2)
  (bc:a9 w G≤9/10*H):
  ∃g,w g≠0∧μ/2≤F g∧G g≤H:=by
 let A:=univ.filter fun g=>w g≠0∧μ/2≤F g
 have hp:0<μ:=by linarith only[hm]
 have hd:a9 w (fun g=>(F g-μ)^2)≤μ^2/200:=by
  have uO:(fun g=>(F g-μ)^2)=
    fun g=>(F g)^2-2*μ*F g+μ^2:=by funext g;ring
  rw[uO,eo,dm,po,pL]
  exact rD he hn hm s.aT aj an
 have hl:(∑g,w g)*μ^2≤(∑g∈A,w g)*μ^2+
   4*a9 w (fun g=>(F g-μ)^2):=by
  rw[show(∑g∈A,w g)=∑g,if w g≠0∧μ/2≤F g then w g else 0 from sum_filter _ _]
  rw[sum_mul,sum_mul,a9,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun g _=> ?_
  have hw:=s.a0 g
  by_cases h:w g=0
  ·simp[h]
  by_cases ha:μ/2≤F g
  ·rw[if_pos (And.intro h ha)]
   exact le_add_of_nonneg_right (by positivity)
  rw[if_neg (fun hh=>ha hh.2),zero_mul,zero_add]
  have hx:=pow_le_pow_left₀ (by positivity:0≤μ/2)
   (show μ/2≤μ-F g by linarith only[lt_of_not_ge ha]) 2
  linarith only[mul_le_mul_of_nonneg_left hx hw]
 have m5:9/10≤∑g∈A,w g:=by
  have r8:99/100≤∑g,w g:=by linarith only[he,(abs_le.mp s.aT).1]
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  linarith only[hl,hd,mul_le_mul_of_nonneg_right r8 (sq_nonneg μ),sq_nonneg μ]
 have f5:A.Nonempty:=by
  by_contra! hh
  rw[hh,sum_empty]at m5
  norm_num at m5
 by_contra! hu
 have hs:(∑g∈A,w g*H)<∑g∈A,w g*G g:=by
  apply sum_lt_sum_of_nonempty f5
  intro g h
  obtain⟨hw,hf⟩:=(mem_filter.mp h).2
  exact mul_lt_mul_of_pos_left (hu g hw hf) (lt_of_le_of_ne (s.a0 g) hw.symm)
 rw[←sum_mul]at hs
 have ha:(∑g∈A,w g*G g)≤a9 w G:=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _=>mul_nonneg (s.a0 g) (hg g)
 exact hs.not_ge (ha.trans (bc.trans (mul_le_mul_of_nonneg_right m5 hH)))
end
end ah
end
section
namespace ah.cT
open Finset Real
open scoped Classical
lemma gq{z:ℕ}(hz:2≤z):(1:ℝ)/2≤log z:=by
 have h:=log_le_sub_one_of_pos (by norm_num:(0:ℝ)<(2:ℝ)⁻¹)
 rw[log_inv]at h
 have ht:(2:ℝ)≤z:=by exact_mod_cast hz
 norm_num at h
 linarith only[h,log_le_log (by norm_num) ht]
lemma lN{z y:ℕ}(hz:2≤z):
  H (A y z y)≤20*log z:=by
 let U:=A y z y
 have hu (a:ℕ) (ha:a∈U):0<a:=(mem_Icc.mp (jM ha)).1
 have hs (a:ℕ) (ha:a∈U) (p:ℕ) (hp:p.Prime) (hd:p∣a):p≤z:=by
  have rb:=(Nat.le_of_dvd (hu a ha) hd).trans (mem_Icc.mp (jM ha)).2
  exact le_of_not_gt fun h=>(mem_filter.mp ha).2 p hp h.le rb hd
 have aj:=oz hz hu qE hs
 let T:=U.filter fun a=>z^8<a
 have an:(8*log z)*H T≤4*H U*log z:=by
  calc
   _=∑m∈T,8*log z*(m:ℝ)⁻¹:=by rw[H,mul_sum]
   _≤∑m∈T,log m*(m:ℝ)⁻¹:=by
    refine sum_le_sum fun m hm=>mul_le_mul_of_nonneg_right ?_ (by positivity)
    have jj:(0:ℝ)<z:=Nat.cast_pos.mpr (by omega)
    have ht:z^8≤ m:=(mem_filter.mp hm).2.le
    have hl:=Real.log_le_log (by positivity:(0:ℝ)<(z:ℝ)^8)
     (by exact_mod_cast ht:(z:ℝ)^8≤ m)
    rw[Real.log_pow]at hl
    simpa using hl
   _≤∑m∈U,log m*(m:ℝ)⁻¹:=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m hm _=>
     mul_nonneg (log_nonneg (by exact_mod_cast(show 1≤ m from hu m hm))) (by positivity)
   _≤_:=aj
 have hl:=gq hz
 have bc:2*H T≤H U:=by
  apply le_of_mul_le_mul_right _ (by linarith only[hl]:0<4*log z)
  linarith only[an]
 have eI:U\T⊆Icc 1 (z^8):=by
  intro a ha
  obtain⟨ha,ht⟩:=mem_sdiff.mp ha
  exact mem_Icc.mpr ⟨hu a ha,le_of_not_gt fun h=>ht (mem_filter.mpr ⟨ha,h⟩)⟩
 have fp:H (U\T)≤1+8*log z:=by
  calc
   _≤H (Icc 1 (z^8)):=sum_le_sum_of_subset_of_nonneg eI fun _ _ _=>by positivity
   _=(harmonic (z^8):ℝ):=d0 _
   _≤1+log ((z^8:ℕ):ℝ):=harmonic_le_one_add_log _
   _=_:=by rw[Nat.cast_pow,Real.log_pow];norm_num
 have he:H (U\T)+H T=H U:=
  sum_sdiff (show T⊆U by exact filter_subset _ _)
 change H U≤_
 linarith only[he,bc,fp,hl]
lemma eh{X z y:ℕ}(hz:2≤z)(hy:2≤y)(eu:y≤X):
  ((A X z y).card:ℝ)*log ((y+1:ℕ):ℝ)≤640*(X:ℝ)*log z:=by
 have hx:2≤X:=hy.trans eu
 have hp:(0:ℝ)<X:=Nat.cast_pos.mpr (by omega)
 have rb:(0:ℝ)<y:=Nat.cast_pos.mpr (by omega)
 have he:=gq hx
 have hl:0<log X:=by linarith only[he]
 have uP:log ((y+1:ℕ):ℝ)≤H (Icc 1 y):=by
  rw[d0]
  exact log_add_one_le_harmonic _
 have sV:H (Icc 1 (X*y))≤4*log X:=by
  rw[d0]
  refine(harmonic_le_one_add_log _).trans ?_
  rw[Nat.cast_mul,log_mul hp.ne' rb.ne']
  linarith only[he,log_le_log rb (show(y:ℝ)≤X by exact_mod_cast eu)]
 have wy:=qF X z y
 have dV:=lN (y:=y) hz
 have hc:((A X z y).card:ℝ)*log X≤8*(X:ℝ)*H (A X z y):=by
  refine(o7 jM qE (by omega:0<X)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
   linarith only[log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]) hp.le) (gk _)
 apply le_of_mul_le_mul_right _ hl
 calc
  _≤((A X z y).card:ℝ)*H (Icc 1 y)*log X:=
   mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left uP (by positivity)) hl.le
  _=((A X z y).card:ℝ)*log X*H (Icc 1 y):=by ring
  _≤8*X*H (A X z y)*H (Icc 1 y):=
   mul_le_mul_of_nonneg_right hc (gk _)
  _=8*X*(H (A X z y)*H (Icc 1 y)):=by ring
  _≤8*X*(4*log X*(20*log z)):=
   mul_le_mul_of_nonneg_left (wy.trans (mul_le_mul sV dV (gk _) (by positivity)))
    (by positivity)
  _=_:=by ring
lemma tH(x y z:ℝ)(eu:y≤x)(hy:2≤y)(hz:2≤z):
  (((Icc 1 ⌊x⌋₊).filter fun m => ∀ p : ℕ, p.Prime → z ≤ p → (p:ℝ) ≤ y →
    ¬p∣m).card:ℝ)≤640*x*log (2*z)/log y:=by
 have he:((Icc 1 ⌊x⌋₊).filter fun m=>∀p:ℕ,p.Prime→z≤p→(p:ℝ)≤y→
   ¬p∣m)=A ⌊x⌋₊ ⌈z⌉₊ ⌊y⌋₊:=by
  ext m
  simp only[A,dh,mem_filter,Nat.ceil_le,Nat.le_floor_iff (by linarith:0≤y)]
 have hl:0<log y:=log_pos (by linarith)
 have jj:2≤⌈z⌉₊:=by
  exact_mod_cast(show(2:ℝ)≤⌈z⌉₊from hz.trans (Nat.le_ceil _))
 have dg:2≤⌊y⌋₊:=Nat.le_floor (by simpa using hy)
 rw[he,le_div_iff₀ hl]
 have h:=eh jj dg (Nat.floor_mono eu)
 refine le_trans ?_ (h.trans ?_)
 ·exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by
   rw[Nat.cast_add,Nat.cast_one]
   exact(Nat.lt_floor_add_one _).le)) (by positivity)
 ·have hc:(⌈z⌉₊:ℝ)≤2*z:=by
   linarith only[hz,Nat.ceil_lt_add_one (by linarith:0≤z)]
  have f6:(1:ℝ)≤⌈z⌉₊:=by exact_mod_cast(show 1≤⌈z⌉₊ by omega)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
   (log_le_log (by linarith only[f6]) hc) (log_nonneg f6) (by linarith)
end ah.cT
end
section
namespace ah.cT
open Finset Real
noncomputable section
open scoped Classical
def kz(x y z:ℝ):Finset ℕ:=
 (Icc 1 ⌊x⌋₊).filter fun m=>∀p:ℕ,p.Prime→z≤p→(p:ℝ)≤y→¬p∣m
lemma jO{x y z:ℝ}(eu:y≤x)(hy:2≤y)(hz:2≤z):
  ((kz x y z).card:ℝ)*log y≤640*x*log (2*z):=
 (le_div_iff₀ (log_pos (by linarith:1<y))).mp (tH x y z eu hy hz)
variable{x y z:ℝ}{r:ℕ}{T:Finset ℕ}{a p:ℕ→ℕ}
def fk(x y z:ℝ)(a p:ℕ→ℕ)(d:ℕ):Prop:=
 1≤a d∧d=a d*p d∧(d:ℝ)≤x∧z≤p d∧(p d:ℝ)≤y∧
  ∀q:ℕ,q.Prime→(p d:ℝ)<q→(q:ℝ)≤y→¬q∣a d
lemma qJ(hy:2≤y)(hz:2≤z)(um:z≤y)(hx:y*y≤x)
  (hc:∀d∈T,fk x y z a p d)
  (hr:∀b:ℕ,(T.filter fun d=>a d=b).card≤r):
  ((T.filter fun d => (p d:ℝ) < 2*z).card:ℝ)*log y ≤
    (r:ℝ)*(640*(x/z)*log (4*z)):=by
 have jj:0<z:=by linarith
 let S:=T.filter fun d=>(p d:ℝ)<2*z
 have ha (d:ℕ) (hd:d∈S):a d∈kz (x/z) y (2*z):=by
  obtain⟨hd,hp⟩:=mem_filter.mp hd
  obtain⟨aj,an,bc,fp,_,qI⟩:=hc d hd
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨aj,Nat.le_floor ((le_div_iff₀ jj).mpr ?_)⟩,?_⟩
  ·exact(mul_le_mul_of_nonneg_left fp (Nat.cast_nonneg _)).trans
    ((Nat.cast_mul _ _).symm.le.trans ((congrArg Nat.cast an.symm).le.trans bc))
  ·exact fun q hq su sb=>qI q hq (hp.trans_le su) sb
 have aj:S.card≤r*(kz (x/z) y (2*z)).card:=
  card_le_mul_card_image_of_maps_to ha r fun b _=>
   le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hr b)
 have dg:y≤x/z:=
  (le_div_iff₀ jj).mpr ((mul_le_mul_of_nonneg_left um (by linarith)).trans hx)
 have an:=jO dg hy (by linarith:2≤2*z)
 rw[show 2*(2*z)=4*z by ring]at an
 refine le_trans (mul_le_mul_of_nonneg_right
  (by exact_mod_cast aj:(S.card:ℝ)≤(r:ℝ)*(kz (x/z) y (2*z)).card)
  (log_nonneg (by linarith:1≤y))) ?_
 rw[mul_assoc]
 exact mul_le_mul_of_nonneg_left an (Nat.cast_nonneg r)
lemma pP(hy:2≤y)(hz:2≤z)(hx:y*y≤x)
  (hc:∀d∈T,fk x y z a p d)
  (hr:∀b:ℕ,(T.filter fun d=>a d=b).card≤r):
  (T.card:ℝ)*log y≤2560*r*(x/z)*log (4*z):=by
 have kc:0≤x:=(mul_self_nonneg _).trans hx
 obtain⟨k,hk⟩:=pow_unbounded_of_one_lt y (by norm_num:(1:ℝ)<2)
 have hb:y<2^k*z:=hk.trans_le (le_mul_of_one_le_right (by positivity) (by linarith))
 clear hk
 induction k generalizing z T with
 | zero=>
  have he:T=∅:=by
   refine eq_empty_iff_forall_notMem.mpr fun d hd=> ?_
   obtain⟨_,_,_,aj,an,_⟩:=hc d hd
   rw[pow_zero,one_mul]at hb
   exact hb.not_ge (aj.trans an)
  rw[he,card_empty,Nat.cast_zero,zero_mul]
  have:0<z:=by linarith
  exact mul_nonneg (by positivity) (log_nonneg (by linarith))
 | succ k ih=>
  have jj:0<z:=by linarith
  by_cases um:z≤y
  swap
  ·have he:T=∅:=by
    refine eq_empty_iff_forall_notMem.mpr fun d hd=> ?_
    obtain⟨_,_,_,aj,an,_⟩:=hc d hd
    exact um (aj.trans an)
   rw[he,card_empty,Nat.cast_zero,zero_mul]
   exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  let U:=T.filter fun d=>¬(p d:ℝ)<2*z
  have hu (d:ℕ) (hd:d∈U):fk x y (2*z) a p d:=by
   obtain⟨hd,fM⟩:=mem_filter.mp hd
   obtain⟨aj,an,bc,_,n8,qI⟩:=hc d hd
   exact⟨aj,an,bc,le_of_not_gt fM,n8,qI⟩
  have hv (b:ℕ):(U.filter fun d=>a d=b).card≤r:=
   le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hr b)
  rw[pow_succ,mul_assoc]at hb
  have hh:=ih (by linarith:2≤2*z) hu hv hb
  have hl:=qJ hy hz um hx hc hr
  have pD:log (4*(2*z))≤3/2*log (4*z):=by
   have ht:=log_le_log (by norm_num:(0:ℝ)<2^2)
    (by linarith:(2:ℝ)^2≤4*z)
   rw[log_pow]at ht
   rw[show 4*(2*z)=2*(4*z) by ring,log_mul (by norm_num) (by positivity)]
   push_cast at ht
   linarith only[ht]
  have f6:=hh.trans (mul_le_mul_of_nonneg_left pD (by positivity))
  have hf:=card_filter_add_card_filter_not (s:=T) (fun d=>(p d:ℝ)<2*z)
  rw[←hf,Nat.cast_add,add_mul]
  refine(add_le_add hl f6).trans_eq ?_
  field_simp
  ring
end
end ah.cT
end
end aa
end
section
namespace aa
section
namespace ag
open Module Finset ab
variable{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
lemma rE(U:ca E){i j:ℕ}(hi:i≤j):
  aQ (U^j) (U^i)=aQ (U^(j-i)) 1:=by
 rw[←b5 (U^(j-i)) 1 (U^i),one_mul,←pow_add,Nat.sub_add_cancel hi]
variable[FiniteDimensional ℝ E]
lemma e4(U:ca E):
  ∃m:ℕ,1≤ m∧m≤41^finrank ℝ E∧aQ (U^m) 1<1/20:=by
 obtain⟨L,hd,hp⟩:=gm U
 let N:=41^finrank ℝ E
 let f (i:ℕ):L:=⟨op (U^i),hp i⟩
 have hb (i:ℕ): ‖f i‖ ≤1:=by
  change ‖op (U^i)‖ ≤1
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(U^i) x‖ ≤1* ‖x‖
  rw[LinearIsometryEquiv.norm_map,one_mul]
 by_contra! h
 have sB (i j:ℕ) (hj:j∈range (N+1)) (iO:i<j):
   1/20≤ ‖f j-f i‖ :=by
  change 1/20≤aQ (U^j) (U^i)
  rw[rE U iO.le]
  have rR:=mem_range.mp hj
  exact h (j-i) (by omega) (show j-i≤N by omega)
 have hs (i:ℕ) (hi:i∈range (N+1)) (j:ℕ) (hj:j∈range (N+1))
   (iO:i≠j):1/20≤ ‖f i-f j‖ :=by
  rcases lt_or_gt_of_ne iO with r9|r9
  ·change 1/20≤aQ (U^i) (U^j)
   rw[cy]
   exact sB i j hj r9
  ·exact sB j i hi r9
 have hc:=jA.gd (range (N+1)) f (fun i _=>hb i) hs
 rw[card_range]at hc
 exact(Nat.not_succ_le_self N) (hc.trans (Nat.pow_le_pow_right (by decide) hd))
end ag
end
section
namespace aF.sC
open Finset aG
open scoped RealInnerProductSpace
noncomputable section
variable{I J:Type}[Fintype I][Fintype J]
def vn(A:I→J→ℝ):sW I→ₗ[ℝ] sW J where
 toFun u:=WithLp.toLp 2 (fun j=>∑i,u i*A i j)
 map_add' u v:=by
  ext j
  change(∑i,(u i+v i)*A i j)=(∑i,u i*A i j)+∑i,v i*A i j
  simp only[add_mul,sum_add_distrib]
 map_smul' c u:=by
  ext j
  change(∑i,c*u i*A i j)=c*∑i,u i*A i j
  simp only[mul_assoc,mul_sum]
end
end aF.sC
end
section
namespace ah
open Finset Equiv
noncomputable section
variable{X:Type}[Fintype X][DecidableEq X]{U Y:Finset X}{ε:ℝ}{w:Perm X→ℝ}{u v:X}{a:Perm X}{k m:ℕ}
omit [Fintype X] [DecidableEq X]in
lemma oH(h:a u=u)(j:ℕ):(a^j) u=u:=by
 induction j with
 | zero=>simp
 | succ j ih=>rw[pow_succ,Perm.mul_apply,h,ih]
lemma m6(hu:a u=u)(hv:a v=v)(j:ℕ){z:X}
  (hz:z∈bA u v):(a^j) z∈bA u v:=by
 rw[en]at hz⊢
 exact⟨fun h=>hz.1 ((a^j).injective (h.trans (oH hu j).symm)),
  fun h=>hz.2 ((a^j).injective (h.trans (oH hv j).symm))⟩
lemma oI(a:Perm X)(U:Finset X)
  (hb:∀j:ℕ,1≤j→((a^j).supportᶜ).card≤j*m)
  (r s:Fin (k+1))(h:r≠s):
  (U.filter fun x=>(a^r.val) x=(a^s.val) x).card≤k*m:=by
 have bu (i j:ℕ) (hi:i<j) (hj:j≤k):
   (U.filter fun x=>(a^i) x=(a^j) x).card≤k*m:=by
  refine le_trans (card_le_card ?_) ((hb (j-i) (by omega)).trans
   (Nat.mul_le_mul_right _ (by omega)))
  intro x hx
  obtain⟨_,he⟩:=mem_filter.mp hx
  refine mem_compl.mpr (Perm.notMem_support.mpr ((a^i).injective ?_))
  rw[←Perm.mul_apply,←pow_add,Nat.add_sub_of_le hi.le,he]
 rcases lt_or_gt_of_ne h with hh|hh
 ·exact bu _ _ hh (by omega)
 ·have he:(U.filter fun x=>(a^r.val) x=(a^s.val) x)=
    (U.filter fun x=>(a^s.val) x=(a^r.val) x):=by
   ext x
   rw[mem_filter,mem_filter]
   exact and_congr_right fun _=>eq_comm
  rw[he]
  exact bu _ _ hh (by omega)
lemma b0.uQ(s:b0 U Y ε w)(he:0≤ε)(eP:ε≤1)
  (hn:1<(Y.card:ℝ))(bI:U.card=Y.card)
  (ha:∀j:ℕ,∀z∈U,(a^j) z∈U)
  (hb:∀j:ℕ,1≤j→((a^j).supportᶜ).card≤j*m)
  (f:X→ℝ)(hf:∑z∈Y,f z=0)(r t:Fin (k+1)):
  a9 w (fun g=>∑z∈U,f (g ((a^r.val) z))*f (g ((a^t.val) z)))≤
   ((if r=t then 1 else(k:ℝ)*m/Y.card)+2*ε)*ax Y f:=by
 let D:=U.filter fun z=>(a^r.val) z=(a^t.val) z
 have hp:=zero_lt_one.trans hn
 have hd:(D.card:ℝ)≤Y.card*(if r=t then 1 else(k:ℝ)*m/Y.card):=by
  by_cases h:r=t
  ·rw[if_pos h,mul_one]
   exact Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq bI)
  rw[if_neg h,mul_div_cancel₀ _ hp.ne']
  exact_mod_cast oI a U hb r t h
 have hc:=sum_le_sum (s:=U) fun z hz=>
  s.wx hn he eP hf (ha r.val z hz) (ha t.val z hz)
 rw[←mul_sum,←sum_mul,sum_add_distrib,←sum_filter,sum_const,sum_const,
  nsmul_eq_mul,nsmul_eq_mul,mul_one,bI]at hc
 apply le_of_mul_le_mul_left _ hp
 rw[gl]
 refine hc.trans ?_
 rw[←mul_assoc (Y.card:ℝ) _ (ax Y f),mul_add]
 exact mul_le_mul_of_nonneg_right (add_le_add hd le_rfl) (cm _ _)
end
end ah
end
section
namespace ah
open Finset Equiv af ay aS
variable{X:Type*}[Fintype X][DecidableEq X]{A:Finset (Perm X)}{a h:Perm X}{C B:Finset X}{R K W d m Q E:ℕ}{x y:X}
def lO(A:Finset (Perm X))(a:Perm X)(m:ℕ)(x:X)
  (C B:Finset X)(W:ℕ):Prop:=
 ∀Z:Finset X,Z.card≤3→Disjoint Z B→Disjoint Z C→
  ∃v∈ball A W,v x=x∧v ((a^m) x)=(a^m) x∧
   (∀z∈C,v z=z)∧∀z∈Z,v z∉(a^m).support
lemma sD(hs:∀g∈A,g⁻¹∈A)(ha:a∈ball A W)
  (hc:C.Nonempty)(hC:∀z∈C,a z=z)
  (he:lO A a m x C B W)
  (T:Finset X)(ht:Disjoint T B)(hu:(T\C).card≤3):
  ∃b∈ball A (W+W*(Fintype.card X)^5+W),b x=(a^m) x∧∀z∈T,b z=z:=by
 obtain⟨v,hv,vx,vy,vf,ve⟩:=
  he (T\C) hu (ht.mono_left sdiff_subset) sdiff_disjoint
 have hp (z:X) (hz:z∈C):orderOf (a.cycleOf z)=1:=by
  rw[(a.cycleOf_eq_one_iff).mpr (hC z hz),orderOf_one]
 have qj:Disjoint (T.map v.toEmbedding) (a^m).support:=by
  refine disjoint_left.mpr fun z hz=> ?_
  obtain⟨u,hu,rfl⟩:=mem_map.mp hz
  change v u∉(a^m).support
  by_cases f6:u∈C
  ·rw[vf u f6,Perm.notMem_support,bW,hp u f6]
   exact one_dvd _
  exact ve u (mem_sdiff.mpr ⟨hu,f6⟩)
 have ed:(T.map v.toEmbedding\C).card≤3:=by
  have wA:T.map v.toEmbedding\C⊆(T\C).map v.toEmbedding:=by
   intro z hz
   obtain⟨hz,jj⟩:=mem_sdiff.mp hz
   obtain⟨u,hu,rfl⟩:=mem_map.mp hz
   exact mem_map.mpr ⟨u,mem_sdiff.mpr ⟨hu,fun h=>jj ((vf u h).symm▸h)⟩,rfl⟩
  exact(card_le_card wA).trans (by rwa[card_map])
 obtain⟨b,hb,bx,bf⟩:=jI ha m x hc hp qj ed
 refine⟨v⁻¹*b*v,mul_mem (mul_mem (inv_mem hs hv) hb) hv,?_,?_⟩
 ·change v.symm (b (v x))=_
  rw[vx,bx]
  exact v.symm_apply_eq.mpr vy.symm
 ·intro z hz
  change v.symm (b (v z))=_
  rw[bf (v z) (mem_map.mpr ⟨z,hz,rfl⟩),v.symm_apply_apply]
def m7(A:Finset (Perm X))(a:Perm X)(K d W:ℕ):Prop:=
 ∀m:ℕ,a^m≠1→100*(a^m).support.card<Fintype.card X→
  ∃(x:X) (C B:Finset X),(a^m) x≠x∧K≤C.card∧
   (∀z∈C,a z=z)∧Disjoint C B∧x∈B∧(a^m) x∈B∧
   (3*B.card)^d*(Fintype.card X)^3<(Fintype.card X-K)^d∧
   lO A a m x C B W
omit [DecidableEq X]in
lemma gr(hq:0<Q)(hu:Q≤(Fintype.card X)^E)
  (ho:(Fintype.card X)^(E+100)<orderOf h):
  (Fintype.card X)^100<orderOf (h^Q):=by
 have hh:orderOf h∣Q*orderOf (h^Q):=
  orderOf_dvd_iff_pow_eq_one.mpr (by rw[pow_mul,pow_orderOf_eq_one])
 by_contra! he
 apply ho.not_ge
 rw[pow_add]
 exact(Nat.le_of_dvd (Nat.mul_pos hq (orderOf_pos _)) hh).trans (Nat.mul_le_mul hu he)
lemma oJ(hs:∀g∈A,g⁻¹∈A)(h9:eO A)
  (hn:9≤Fintype.card X)(hr:1≤W)(hk:1≤K)
  (ha:a∈ball A W)(ho:(Fintype.card X)^100<orderOf a)
  (hp:m7 A a K d W):
  bw A K (W*(Fintype.card X)^100*(4+2*d)^K):=by
 obtain⟨m,_,hm,cX⟩:=cr a 100 (by omega) ho
 obtain⟨x,C,B,hx,hc,hC,hd,hb,i8,d5,he⟩:=hp m hm cX
 have hw:(Fintype.card X)^3≤W*(Fintype.card X)^100:=
  (Nat.pow_le_pow_right (by omega) (by decide:3≤(100:ℕ))).trans
    (le_mul_of_one_le_left (Nat.zero_le _) hr)
 refine ah.fx hs h9 hn hw d5 hc hd hb i8 hx.symm ?_
 intro T _ ht hu
 obtain⟨b,qK,aj,an⟩:=sD hs ha (card_pos.mp (hk.trans hc)) hC he T ht hu
 refine⟨b,aD ?_ qK,aj,an⟩
 have tg:1≤(Fintype.card X)^5:=one_le_pow₀ (by omega)
 have vo:=Nat.mul_le_mul_left ((Fintype.card X)^5) hn
 have hh:1+(Fintype.card X)^5+1≤(Fintype.card X)^100:=by
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide:6≤(100:ℕ)))
  rw[pow_succ _ 5]
  omega
 simpa only[Nat.mul_add,Nat.mul_one]using Nat.mul_le_mul_left W hh
end ah
end
section
namespace ah
open Finset af ay Equiv Real aS
lemma gs{n K b r e:ℕ}(hn:2≤n)(hk:2*K≤n)
  (hr:n≤r^e)(hb:6*r*b<n):
  (3*b)^(e*4)*n^3<(n-K)^(e*4):=by
 have he:e≠0:=by intro he;rw[he,pow_zero]at hr;omega
 have aj:n^3≤r^(e*4):=by
  rw[pow_mul]
  exact(Nat.pow_le_pow_right (by omega) (by decide:3≤(4:ℕ))).trans
   (Nat.pow_le_pow_left hr 4)
 have an:(3*b)*r<n-K:=by
  rw[show 6*r*b=2*(3*b*r) by ring]at hb
  omega
 calc
  _≤(3*b)^(e*4)*r^(e*4):=Nat.mul_le_mul_left _ aj
  _=(3*b*r)^(e*4):=(mul_pow _ _ _).symm
  _<_:=Nat.pow_lt_pow_left an (by omega)
lemma kA{X:Type*}[Fintype X][DecidableEq X]
  {S:Finset (Perm X)}{g:Perm X}{R r e:ℕ}{C:ℝ}
  (hs:∀a∈S,a⁻¹∈S)(h9:eO S)
  (hL:100000000≤log (Fintype.card X))(hc:0<C)
  (hu:C+1≤log (Fintype.card X))(hR:1≤R)(hg:g∈ball S R)
  (hr:Fintype.card X≤r^e)(ho:(Fintype.card X)^(6*r)<orderOf g):
  bw S ⌈C*log (Fintype.card X)⌉₊
   (R*(Fintype.card X)^(5+(4+2*(e*4))*⌈C+1⌉₊)):=by
 let n:=Fintype.card X
 let K:=⌈C*log n⌉₊
 have hn:9≤n:=le_trans (by decide:9≤100000000) (da.ql _ hL)
 have aj:2*K^2≤n:=fP hL hc hu
 have an:K≤K^2:=by nlinarith
 have bc:r≠0:=by
  intro hh
  cases e with
  | zero=>rw[pow_zero]at hr;exact(by omega:n≤1→False) hr
  | succ e=>rw[hh,zero_pow (by omega:e+1≠0)]at hr;exact(by omega:n≤0→False) hr
 obtain⟨m,_,hm,hv⟩:=cr g (6*r) (show 2≤n by omega) ho
 have wB:(g^m).support.card≤r*(g^m).support.card:=
  le_mul_of_one_le_left (Nat.zero_le _) (by omega)
 have ht:K^2<n-(g^m).support.card:=by
  change 6*r*(g^m).support.card<n at hv
  rw[Nat.mul_assoc]at hv
  omega
 obtain⟨c,_,_,_,U,hk,hU⟩:=ku g m K ht
 obtain⟨x,hx⟩:∃x,(g^m) x≠x:=by
  by_contra! he
  exact hm (Equiv.ext he)
 have kc:=Perm.mem_support.mpr hx
 have hy:(g^m) x∈(g^m).support:=
  Perm.mem_support.mpr (fun he=>hx ((g^m).injective he))
 have hd:Disjoint U (g^m).support:=
  disjoint_left.mpr fun z hz=>(hU z hz).1
 have d5:=gs (show 2≤n by omega) (show 2*K≤n by omega) hr hv
 have hw:n^3≤R*n^5:=(Nat.pow_le_pow_right (by omega)
  (by decide:3≤(5:ℕ))).trans (le_mul_of_one_le_left (Nat.zero_le _) hR)
 have m1 (T:Finset X) (_:T.card<K) (qj:Disjoint T (g^m).support)
   (hT:(T\U).card≤3):=
  jI hg m x (card_pos.mp (by omega:0<U.card)) (c:=c)
   (fun z hz=>(hU z hz).2) qj hT
 refine(ah.fx hs h9 hn hw d5 hk.le hd kc hy hx.symm m1).eN ?_
 rw[pow_add,←Nat.mul_assoc R]
 exact Nat.mul_le_mul_left _ (jN (by linarith only[hL]:1≤log (Fintype.card X))
  hc (e*4))
end ah
end
section
namespace ah
open Finset Equiv af
noncomputable section
variable{X:Type}[Fintype X][DecidableEq X]
structure fy(a:Perm X)(K k:ℕ)(T:ℝ):Prop where
 aA:100000000≤Fintype.card X
 a2:1≤K
 cU:10000≤T
 enough:10000*(K:ℝ)*Fintype.card X≤T^2
 k2:T^4≤(Fintype.card X:ℝ)^3
 bu:T≤((a.supportᶜ).card:ℝ)
 tI:2*(a.supportᶜ).card≤Fintype.card X
 pQ:∀j:ℕ,1≤j→((a^j).supportᶜ).card≤j*(a.supportᶜ).card
 tJ:1≤k
 oD:k^2*(a.supportᶜ).card≤Fintype.card X
 rF:Fintype.card X<(k+1)^2*(a.supportᶜ).card
variable{a:Perm X}{K k:ℕ}{T:ℝ}{x y u v:X}{C:Finset X}
def oK(a:Perm X)(u v:X):=((a.supportᶜ).erase u).erase v
lemma qL(a:Perm X)(u v:X):oK a u v⊆bA u v:=by
 intro i hi
 obtain⟨hv,ht⟩:=mem_erase.mp hi
 exact en.mpr ⟨(mem_erase.mp ht).1,hv⟩
lemma m8(a:Perm X)(u v:X):oK a u v⊆a.supportᶜ:=
 (erase_subset _ _).trans (erase_subset _ _)
namespace fy
variable(H:fy a K k T)
include H
lemma k4:2≤(a.supportᶜ).card:=by
 have h:(2:ℝ)≤(a.supportᶜ).card:=by linarith only[H.cU,H.bu]
 exact_mod_cast h
lemma k5(hx:x≠y):
  (↑(bA x y).card:ℝ)=(Fintype.card X:ℝ)-2∧100000≤(↑(bA x y).card:ℝ):=by
 have hn:=H.aA
 rw[c1 hx,Nat.cast_sub (by omega),Nat.cast_ofNat]
 have b7:(100000000:ℝ)≤Fintype.card X:=by exact_mod_cast hn
 exact⟨rfl,by linarith only[b7]⟩
lemma oL(u v:X):((a.supportᶜ).card:ℝ)≤2*(oK a u v).card:=by
 have hc:4≤(a.supportᶜ).card:=by
  have h:(4:ℝ)≤(a.supportᶜ).card:=by linarith only[H.cU,H.bu]
  exact_mod_cast h
 have hh:(a.supportᶜ).card-1≤((a.supportᶜ).erase u).card:=pred_card_le_card_erase
 have hi:((a.supportᶜ).erase u).card-1≤(oK a u v).card:=pred_card_le_card_erase
 exact_mod_cast(show(a.supportᶜ).card≤2*(oK a u v).card by omega)
lemma choose(hx:x≠y)(s:Perm X→ℝ)
  (hs:b0 (bA u v) (bA x y) (1/(Fintype.card X:ℝ)) s)
  (hc:C⊆bA x y)(d5:T≤(C.card:ℝ))
  (G:Perm X→ℝ)(B:ℝ)(hg:∀g,0≤G g)(hb:0≤B)
  (hG:a9 s G≤9/10*B):
  ∃g:Perm X,s g≠0∧G g≤B∧
   ∃D⊆sA (oK a u v) C g,D.card<C.card∧K≤D.card∧
    ((a.supportᶜ).card:ℝ)*C.card≤4*Fintype.card X*D.card:=by
 let U:=oK a u v
 let Y:=bA x y
 let n:=Fintype.card X
 let μ:=(U.card:ℝ)*C.card/Y.card
 have hn:(100000000:ℝ)≤n:=by exact_mod_cast H.aA
 have dj:0<(n:ℝ):=by linarith only[hn]
 have hy:100000≤(Y.card:ℝ):=(H.k5 hx).2
 have gj:0<(Y.card:ℝ):=by linarith only[hy]
 have wC:1<(Y.card:ℝ):=by linarith only[hy]
 have uo:(Y.card:ℝ)*μ=U.card*(C.card:ℝ):=mul_div_cancel₀ _ gj.ne'
 have hp:0≤μ:=by unfold μ;positivity
 have he:1/(n:ℝ)≤1/100000:=one_div_le_one_div_of_le (by norm_num)
  (by linarith only[hn])
 have ht:0<T:=by linarith only[H.cU]
 have hm:((a.supportᶜ).card:ℝ)*C.card≤2*n*μ:=by
  have aj:=mul_le_mul_of_nonneg_right (H.oL u v) (Nat.cast_nonneg (α:=ℝ) C.card)
  have an:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ Y)) hp
  change((a.supportᶜ).card:ℝ)*C.card≤2*(U.card:ℝ)*C.card at aj
  change(Y.card:ℝ)*μ≤n*μ at an
  linarith only[aj,uo,an]
 have hk:5000*(K:ℝ)≤μ:=by
  apply le_of_mul_le_mul_left _ dj
  have hh:10000*(K:ℝ)*n≤T^2:=H.enough
  have h:=mul_le_mul H.bu d5 ht.le (Nat.cast_nonneg _)
  linarith only[h,hm,hh]
 have ji:(1:ℝ)≤K:=by exact_mod_cast H.a2
 have ed:=qL a u v
 obtain⟨g,hw,nZ,uR⟩:=hs.oG he hy (by linarith only[hk,ji]:1000≤μ)
  (cS U C) G hg hb (hs.first ed hc gj uo)
    (hs.ei (by positivity) wC ed hc uo) hG
 rw[←pO]at nZ
 have lf:μ≤C.card:=by
  apply le_of_mul_le_mul_left _ gj
  rw[uo]
  have hu:U.card≤Y.card:=by
   rw[show Y=bA x y by rfl,c1 hx]
   have ha:=H.tI
   unfold U
   have aj:=card_le_card (m8 a u v)
   have an:=H.aA
   omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)
 obtain⟨D,hd,bI⟩:=exists_subset_card_eq (Nat.ceil_le.mpr nZ)
 have aj:μ/2≤(D.card:ℝ):=by rw[bI];exact Nat.le_ceil _
 have an:(D.card:ℝ)<μ/2+1:=by rw[bI];exact Nat.ceil_lt_add_one (by positivity)
 refine⟨g,hw,uR,D,hd,?_,?_,?_⟩
 ·exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith only[an,lf,hk,ji])
 ·exact Nat.cast_le (α:=ℝ) |>.mp (by linarith only[aj,hk,ji])
 ·change((a.supportᶜ).card:ℝ)*C.card≤4*(n:ℝ)*D.card
  linarith only[hm,mul_le_mul_of_nonneg_left aj dj.le]
end fy
end
end ah
end
section
namespace ah
open Real
variable{n k b:ℕ}{C D E F m:ℝ}
lemma lP(hn:0<(n:ℝ))
  (hr:dB k^130*n≤ m/8)
  (hd:m*m≤4*n*D)(he:E≤n)(hf:0≤F)(hu:F≤dB k*E):
  (F/n)^260*n≤D:=by
 have mo:=gp k
 have ha:F/n≤dB k:=
  (div_le_iff₀ hn).mpr (hu.trans (mul_le_mul_of_nonneg_left he mo.le))
 refine(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 260) hn.le).trans ?_
 apply le_of_mul_le_mul_right _ hn
 have hh:=pow_le_pow_left₀ (by positivity) hr 2
 rw[mul_pow,←pow_mul]at hh
 change(dB k)^260*(n:ℝ)^2≤(m/8)^2 at hh
 linarith only[hh,hd,sq_nonneg m]
lemma m9(hn:0<(n:ℝ))(hc:0≤C)(hm:0≤ m)
  (hr:dB k^130*n≤ m/8)
  (hd:m*C≤4*n*D)(he:(E/n)^260*n≤C)(hf:0≤F)
  (hu:F≤dB k*E):(F/n)^260*n≤D:=by
 have mo:=gp k
 have ha:F/n≤dB k*(E/n):=by
  rw[←mul_div_assoc]
  exact div_le_div_of_nonneg_right hu hn.le
 refine(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 260) hn.le).trans ?_
 rw[mul_pow,mul_assoc]
 refine(mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
 have hb:dB k^260≤dB k^130:=
  pow_le_pow_of_le_one mo.le ((pq _).trans (by norm_num)) (by decide)
 refine(mul_le_mul_of_nonneg_right hb hc).trans ?_
 apply le_of_mul_le_mul_right _ hn
 linarith only[hd,mul_le_mul_of_nonneg_right hr hc,mul_nonneg hm hc]
lemma kB(hn:0<(n:ℝ))
  (he:(E/n)^260*n≤C)(ht:C^4≤(n:ℝ)^3):
  E^1040*n≤(n:ℝ)^1040:=by
 have hx:=(pow_le_pow_left₀ (by positivity) he 4).trans ht
 rw[mul_pow,←pow_mul]at hx
 have hs:(E/n)^1040*n≤1:=by
  apply le_of_mul_le_mul_right _ (pow_pos hn 3)
  rw[mul_assoc,←pow_succ',one_mul]
  exact hx
 rw[div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]at hs
 exact hs
lemma lQ(hn:0<n)(hl:210^2080≤n)(hp:0≤E)
  (he:E^1040*n≤(n:ℝ)^1040):
  ∃b:ℕ,E≤(b:ℝ)/32∧(6*(b+2))^2080*n≤n^2080:=by
 let b:=⌈32*E⌉₊
 have aj:32*E≤(b:ℝ):=Nat.le_ceil _
 have an:(b:ℝ)<32*E+1:=Nat.ceil_lt_add_one (by positivity)
 refine⟨b,by linarith only[aj],?_⟩
 have hN:(0:ℝ)<n:=Nat.cast_pos.mpr hn
 have hL:(210:ℝ)^2080≤n:=by exact_mod_cast hl
 have h':(1:ℝ)^1040*n≤(n:ℝ)^1040:=by
  rw[one_pow,one_mul]
  exact le_self_pow₀ (by exact_mod_cast(show 1≤n from hn)) (by decide)
 have ht:(max E 1)^1040*n≤(n:ℝ)^1040:=by
  rcases le_total E 1 with h|h
  ·rw[max_eq_right h];exact h'
  ·rw[max_eq_left h];exact he
 have h3:6*((b:ℝ)+2)≤210*max E 1:=by
  linarith only[an,le_max_left E 1,le_max_right E 1]
 suffices hh:(6*((b:ℝ)+2))^2080*n≤(n:ℝ)^2080 by exact_mod_cast hh
 refine(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2080) hN.le).trans ?_
 rw[mul_pow]
 have hs:=pow_le_pow_left₀ (by positivity) ht 2
 rw[mul_pow,←pow_mul,←pow_mul]at hs
 calc
  _≤(n:ℝ)*(max E 1)^2080*n:=by gcongr
  _=(max E 1)^2080*(n:ℝ)^2:=by rw[sq];ac_rfl
  _≤_:=hs
end ah
end
section
namespace ah
open aF Finset af ay Equiv Real
noncomputable def bm(C:ℝ)(E d:ℕ):ℕ:=
 E+100+(4+2*d)*⌈C+1⌉₊
end ah
end
section
namespace ah.cT
open Finset Real
noncomputable section
open scoped Classical
variable{x y z:ℝ}{T:Finset ℕ}{r:ℕ}
lemma oM{d:ℕ}(hd:1≤d)(hx:(d:ℝ)≤x)(he:d∉kz x y z):
  ∃a p:ℕ,1≤a∧d=a*p∧(d:ℝ)≤x∧z≤p∧(p:ℝ)≤y∧
   ∀q:ℕ,q.Prime→(p:ℝ)<q→(q:ℝ)≤y→¬q∣a:=by
 let S:=d.primeFactors.filter fun p:ℕ=>z≤(p:ℝ)∧(p:ℝ)≤y
 have hs:S.Nonempty:=by
  by_contra hn
  apply he
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,Nat.le_floor hx⟩,fun p hp hz hy tK=> ?_⟩
  exact hn ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,tK,by omega⟩,hz,hy⟩⟩
 obtain⟨p,hp,hm⟩:=exists_max_image S id hs
 obtain⟨hp,hz,hy⟩:=mem_filter.mp hp
 obtain⟨hp,tK,_⟩:=Nat.mem_primeFactors.mp hp
 refine⟨d/p,p,Nat.div_pos (Nat.le_of_dvd hd tK) hp.pos,(Nat.div_mul_cancel tK).symm,
  hx,hz,hy,fun q hq hl hu wD=> ?_⟩
 have uw:q≤p:=hm q (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
  ⟨hq,wD.trans (Nat.div_dvd_of_dvd tK),by omega⟩,hz.trans hl.le,hu⟩)
 exact hl.not_ge (by exact_mod_cast uw)
def uS(T:Finset ℕ)(r:ℕ)(y:ℝ):Prop:=
 ∀U⊆T,∀(a:ℕ) (p:ℕ→ℕ),1≤a→
  (∀d∈U,d=a*p d∧(p d:ℝ)≤y)→U.card≤r
lemma pR(hy:2≤y)(hz:2≤z)(hx:y*y≤x)
  (ha:∀d∈T,1≤d∧(d:ℝ)≤x)
  (hc:uS T r y):
  (T.card:ℝ)*log y≤640*x*log (2*z)+2560*r*(x/z)*log (4*z):=by
 let S:=T\kz x y z
 have ex (d:ℕ) (hd:d∈S):=oM
  (ha _ (mem_sdiff.mp hd).1).1 (ha _ (mem_sdiff.mp hd).1).2 (mem_sdiff.mp hd).2
 choose! a p qa using ex
 have ht:∀d∈S,fk x y z a p d:=qa
 have hr (b:ℕ):(S.filter fun d=>a d=b).card≤r:=by
  by_cases hb:1≤b
  ·refine hc _ ((filter_subset _ S).trans sdiff_subset) b p hb ?_
   intro d hd
   obtain⟨hd,he⟩:=mem_filter.mp hd
   obtain⟨_,h,_,_,h',_⟩:=ht d hd
   exact⟨by rw[←he];exact h,h'⟩
  have he:S.filter (fun d=>a d=b)=∅:=by
   refine eq_empty_iff_forall_notMem.mpr fun d hd=> ?_
   obtain⟨hd,he⟩:=mem_filter.mp hd
   exact hb (he▸(ht d hd).1)
  rw[he,card_empty]
  omega
 have hf:T.card≤(kz x y z).card+S.card:=by
  have eI:T⊆kz x y z∪S:=by
   intro d hd
   by_cases h:d∈kz x y z
   ·exact mem_union.mpr (Or.inl h)
   ·exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hd,h⟩))
  exact(card_le_card eI).trans (card_union_le _ _)
 have eu:=(le_mul_of_one_le_right (by linarith:0≤y) (by linarith:1≤y)).trans hx
 refine le_trans (mul_le_mul_of_nonneg_right
  (by exact_mod_cast hf:(T.card:ℝ)≤(kz x y z).card+(S.card:ℝ))
  (log_nonneg (by linarith:1≤y))) ?_
 rw[add_mul]
 exact add_le_add (jO eu hy hz) (pP hy hz hx ht hr)
end
end ah.cT
end
section
namespace ah
open Finset Equiv
noncomputable section
variable{X:Type}[Fintype X][DecidableEq X]{U Y:Finset X}{w:Perm X→ℝ}{a:Perm X}{k m n:ℕ}
def eC (k:ℕ)(a:Perm X)(f:X→ℝ)(g:Perm X)(z:X):ℝ:=
 (∑r:Fin (k+1),f (g ((a^r.val) (g⁻¹ z))))/((k:ℝ)+1)
omit [Fintype X] [DecidableEq X]in
lemma lR(k:ℕ)(a:Perm X)(f:X→ℝ)(g:Perm X)(z:X):
  (eC k a f g (g z))^2*((k:ℝ)+1)^2=
    ∑r:Fin (k+1),∑t:Fin (k+1),
     f (g ((a^r.val) z))*f (g ((a^t.val) z)):=by
 rw[←mul_pow]
 unfold eC
 rw[div_mul_cancel₀ _ (by positivity)]
 rw[show g⁻¹ (g z)=z from g.symm_apply_apply z,sq,sum_mul_sum]
omit [Fintype X]in
lemma lS(k:ℕ)(a:Perm X)(f:X→ℝ)(g:Perm X)
  (hm:∀z∈U,g z∈Y)(hc:U.card=Y.card):
  ax Y (eC k a f g)*((k:ℝ)+1)^2=
   ∑r:Fin (k+1),∑t:Fin (k+1),∑z∈U,
    f (g ((a^r.val) z))*f (g ((a^t.val) z)):=by
 have h:U.image g=Y:=eq_of_subset_of_card_le
  (image_subset_iff.mpr hm) (by rw[card_image_of_injective _ g.injective,hc])
 rw[ax,←h,sum_image g.injective.injOn,sum_mul]
 simp_rw[lR]
 rw[sum_comm]
 exact sum_congr rfl fun _ _=>sum_comm
lemma qM(k:ℕ)(x e E:ℝ):
  (∑r:Fin (k+1),∑t:Fin (k+1),((if r=t then 1 else x)+2*e)*E)=
    ((k:ℝ)+1)*(1+k*x+((k:ℝ)+1)*(2*e))*E:=by
 have he (r t:Fin (k+1)):(if r=t then(1:ℝ)else x)=
   (if r=t then 1-x else 0)+x:=by
  split<;>ring
 simp only[he,←sum_mul,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,
  sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
 ring
lemma b0.na(s:b0 U Y (1/(n:ℝ)) w)(hn:100000000≤n)
  (hN:(Y.card:ℝ)=(n:ℝ)-2)(bI:U.card=Y.card)
  (ha:∀j:ℕ,∀z∈U,(a^j) z∈U)
  (hb:∀j:ℕ,1≤j→((a^j).supportᶜ).card≤j*m)
  (hk:1≤k)(hm:1≤ m)(aj:k^2*m≤n)(an:2*m≤n)
  (f:X→ℝ)(hf:∑z∈Y,f z=0):
  a9 w (fun g=>ax Y (eC k a f g))≤9/10*(dB k*ax Y f):=by
 have b7:(100000000:ℝ)≤n:=by exact_mod_cast hn
 have hu:1<(Y.card:ℝ):=by linarith only[b7,hN]
 have he:1/(n:ℝ)≤1:=(one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1)
  (by linarith only[b7]:(1:ℝ)≤n)).trans (by norm_num)
 have nX:=sum_le_sum (s:=univ) fun(r:Fin (k+1)) _=>
  sum_le_sum (s:=univ) fun(t:Fin (k+1)) _=>s.uQ (by positivity) he hu bI ha hb f hf r t
 rw[qM]at nX
 have tL:a9 w (fun g=>ax Y (eC k a f g))*((k:ℝ)+1)^2=
   a9 w (fun g=>∑r:Fin (k+1),∑t:Fin (k+1),∑z∈U,
    f (g ((a^r.val) z))*f (g ((a^t.val) z))):=by
  rw[a9,a9,sum_mul]
  refine sum_congr rfl fun g _=> ?_
  by_cases hw:w g=0
  ·simp[hw]
  rw[mul_assoc,lS k a f g (s.ru g hw) bI]
 apply le_of_mul_le_mul_right _ (by positivity:0<((k:ℝ)+1)^2)
 rw[tL]
 simp_rw[gl w (univ:Finset (Fin (k+1)))]
 refine nX.trans ?_
 have h:=oF hn hN hk hm aj an
 have h':=mul_le_mul_of_nonneg_left h (by positivity:0≤(k:ℝ)+1)
 exact(mul_le_mul_of_nonneg_right h' (cm Y f)).trans_eq (by ring)
end
end ah
end
section
namespace ah
open Finset Equiv af
variable{X:Type}[Fintype X][DecidableEq X]{S:Finset (Perm X)}{W K k:ℕ}{x y:X}{T:ℝ}{C:Finset X}{a:Perm X}
def dC (S:Finset (Perm X))(W:ℕ)(a:Perm X):Prop:=
 ∀g∈ball S ((Fintype.card X)^40),g*a*g⁻¹∈ball S W
lemma fy.aB(H:fy a K k T)(s:aF.dA S)(ha:dC S W a)
  (hx:x≠y)(hc:C⊆bA x y)(ht:T≤(C.card:ℝ))
  (f:X→ℝ)(hf:∑z∈bA x y,f z=0):
  ∃(g:Perm X) (D:Finset X),D⊆C∧D.card<C.card∧K≤D.card∧
   ((a.supportᶜ).card:ℝ)*C.card≤4*Fintype.card X*D.card∧
   g*a*g⁻¹∈ball S W∧(∀z∈insert x (insert y D),(g*a*g⁻¹) z=z)∧
   ax (bA x y) (eC k a f g)≤dB k*ax (bA x y) f:=by
 obtain⟨u,hu,v,hv,mz⟩:=one_lt_card.mp H.k4
 have kd:=Perm.notMem_support.mp (mem_compl.mp hu)
 have rr:=Perm.notMem_support.mp (mem_compl.mp hv)
 obtain⟨w,hs,hw⟩:=sample s mz hx
 have bI:(bA u v).card=(bA x y).card:=by rw[c1 mz,c1 hx]
 have h:=hs.na H.aA (H.k5 hx).1 bI
  (fun j z hz=>m6 kd rr j hz) H.pQ H.tJ
  ((by decide:1≤2).trans H.k4) H.oD H.tI f hf
 obtain⟨g,hg,nZ,D,hd,aj,an,bc⟩:=H.choose hx w hs hc ht
  (fun g=>ax (bA x y) (eC k a f g)) _ (fun _=>cm _ _)
    (mul_nonneg (gp k).le (cm _ _)) h
 obtain⟨hm,kc,dg⟩:=hw g hg
 have cq (z:X) (hz:a z=z):(g*a*g⁻¹) (g z)=g z:=by
  rw[Perm.mul_apply,Perm.mul_apply,show g⁻¹ (g z)=z from g.symm_apply_apply z,hz]
 refine⟨g,D,?_,aj,an,bc,ha g hm,?_,nZ⟩
 ·intro z hz
  obtain⟨t,ht,rfl⟩:=mem_image.mp (hd hz)
  exact(mem_filter.mp ht).2
 ·intro z hz
  rcases mem_insert.mp hz with rfl | hz
  ·rw[←kc]
   exact cq _ kd
  rcases mem_insert.mp hz with rfl | hz
  ·rw[←dg]
   exact cq _ rr
  obtain⟨t,ht,rfl⟩:=mem_image.mp (hd hz)
  exact cq _ (Perm.notMem_support.mp (mem_compl.mp (m8 a u v (mem_filter.mp ht).1)))
end ah
end
section
namespace ah
open Finset Equiv af ay aS aG
variable{X:Type*}[Fintype X][DecidableEq X]{A D:Finset (Perm X)}{C Z:Finset X}{W R:ℕ}{g:Perm X}
lemma iX(hD:∀a∈D,a∈ball A W∧∀z∈C,a z=z)
  (hg:g∈ball D R):
  g∈ball A (W*R)∧∀z∈C,g z=z:=by
 obtain⟨l,hl,hw,rfl⟩:=bl.mp hg
 have tB (w:List (Perm X)) (ha:∀f∈w,f∈D):
   w.prod∈ball A (W*w.length)∧∀z∈C,w.prod z=z:=by
  induction w with
  | nil=>exact⟨one_mem _ _,fun _ _=>rfl⟩
  | cons f w ih=>
   obtain⟨hf,he⟩:=hD f (ha _ List.mem_cons_self)
   obtain⟨hw,cq⟩:=ih (fun a h=>ha a (List.mem_cons_of_mem f h))
   rw[List.prod_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
   refine⟨mul_mem hf hw,fun z hz=> ?_⟩
   rw[Perm.mul_apply,cq z hz,he z hz]
 obtain⟨hb,hc⟩:=tB l hl
 exact⟨aD (Nat.mul_le_mul_left _ hw) hb,hc⟩
lemma sE(hs:∀a∈D,a⁻¹∈D)
  (hD:∀a∈D,a∈ball A W∧∀z∈C,a z=z)
  (hn:1≤Fintype.card X)(hz:Z.card≤3)
  (hg:g∈Subgroup.closure (D:Set (Perm X))):
  ∃b∈ball A (W*(Fintype.card X)^3),(∀z∈C,b z=z)∧
   ∀z∈Z,b z=g z:=by
 let e:=(Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
 let x:aq X Z.card:=e.toEmbedding.trans (Function.Embedding.subtype _)
 obtain⟨b,hb,he⟩:=fL hs x g hg
 have hN:=Fintype.card_le_of_injective (fun u:aq X Z.card=>(u:Fin Z.card→X))
  (fun _ _ h=>Function.Embedding.ext (congrFun h))
 rw[Fintype.card_fun,Fintype.card_fin]at hN
 obtain⟨i8,hf⟩:=iX hD
  (aD (hN.trans (Nat.pow_le_pow_right hn hz)) hb)
 refine⟨b,i8,hf,fun z hz=> ?_⟩
 obtain⟨i,hi⟩:=e.surjective ⟨z,hz⟩
 have hu:b (e i).val=g (e i).val:=DFunLike.congr_fun he i
 rwa[hi]at hu
end ah
end
end aa
namespace aa
section
namespace ah
open Finset Equiv af
noncomputable section
variable{X I:Type*}[Fintype X][DecidableEq X][Fintype I]{A D:Finset (Perm X)}{C Z V:Finset X}{W m b d K:ℕ}{a:Perm X}{x:X}{w:I→ℝ}{g:I→Perm X}{p:ℝ}
def gu(w:I→ℝ)(g:I→Perm X)(V:Finset X)(z:X):ℝ:=
 ∑i,if g i z∈V then w i else 0
omit [Fintype X]in
lemma nb(hw:∀i,0≤w i)(ht:∑i,w i=1)
  (hz:Z.card≤3)(hl:∀z∈Z,gu w g V z≤1/5):
  ∃i,∀z∈Z,g i z∉V:=by
 by_contra! h
 have bu (i:I):w i≤∑z∈Z,if g i z∈V then w i else 0:=by
  obtain⟨z,hz,hg⟩:=h i
  have he:=single_le_sum (s:=Z) (f:=fun y=>if g i y∈V then w i else(0:ℝ))
   (fun y _=>by split<;>first | exact hw i | exact le_rfl) hz
  simpa[hg]using he
 have hu:(1:ℝ)≤Z.card*(1/5:ℝ):=by
  calc
   _=∑i,w i:=ht.symm
   _≤∑i,∑z∈Z,if g i z∈V then w i else 0:=sum_le_sum fun i _=>bu i
   _=∑z∈Z,gu w g V z:=sum_comm
   _≤∑_z∈Z,(1/5:ℝ):=sum_le_sum hl
   _=_:=by rw[sum_const,nsmul_eq_mul]
 linarith only[hu,show(Z.card:ℝ)≤3 by exact_mod_cast hz]
def gY(w:I→ℝ)(g:I→Perm X)(V Y:Finset X):Finset X:=
 Y.filter fun z=>1/5<gu w g V z
omit [Fintype X]in
lemma lT{Y:Finset X}(hp:p≤1/50)
  (hv:(∑z∈Y,(gu w g V z-p)^2)≤(b:ℝ)/32):
  (gY w g V Y).card≤b:=by
 have hd:(gY w g V Y).card*(1/32:ℝ)≤(b:ℝ)/32:=by
  calc
   _=∑_z∈gY w g V Y,(1/32:ℝ):=by rw[sum_const,nsmul_eq_mul]
   _≤∑z∈gY w g V Y,(gu w g V z-p)^2:=by
    refine sum_le_sum fun z hz=> ?_
    have hl:=(mem_filter.mp hz).2
    have h:9/50≤gu w g V z-p:=by linarith only[hp,hl]
    linarith only[pow_le_pow_left₀ (by norm_num:(0:ℝ)≤9/50) h 2]
   _≤∑z∈Y,(gu w g V z-p)^2:=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _=>sq_nonneg _
   _≤_:=hv
 exact_mod_cast(show((gY w g V Y).card:ℝ)≤b by linarith only[hd])
lemma iY{y:X}(hy:(a^m) x=y)
  (hn:1≤Fintype.card X)
  (hx:x∉C)(dg:y∉C)
  (hs:∀u∈D,u⁻¹∈D)
  (hD:∀u∈D,u∈ball A W∧∀z∈insert x (insert y C),u z=z)
  (hw:∀i,0≤w i)(ht:∑i,w i=1)
  (hg:∀i,g i∈Subgroup.closure (D:Set (Perm X)))
  (hp:p≤1/50)
  (hv:(∑z∈({x,y}:Finset X)ᶜ,(gu w g (a^m).support z-p)^2)≤(b:ℝ)/32):
  ∃B:Finset X,B.card≤b+2∧Disjoint C B∧x∈B∧y∈B∧
   lO A a m x C B (W*(Fintype.card X)^3):=by
 let E:=gY w g (a^m).support ({x,y}:Finset X)ᶜ
 let B:=insert x (insert y (E\C))
 have he:E.card≤b:=lT hp hv
 have hb:B.card≤b+2:=by
  have aj:=card_insert_le x (insert y (E\C))
  have an:=card_insert_le y (E\C)
  have bc:(E\C).card≤E.card:=card_le_card sdiff_subset
  unfold B
  omega
 have hd:Disjoint C B:=by
  refine disjoint_left.mpr fun z hz h=> ?_
  simp only[B,mem_insert,mem_sdiff]at h
  rcases h with h|h|h
  ·exact hx (h▸hz)
  ·exact dg (h▸hz)
  ·exact h.2 hz
 refine⟨B,hb,hd,by simp[B],by simp[B],?_⟩
 intro T hT wE wF
 have hl (z:X) (hz:z∈T):gu w g (a^m).support z≤1/5:=by
  have h:=disjoint_left.mp wE hz
  by_contra! hu
  refine h (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨?_,disjoint_left.mp wF hz⟩)))
  refine mem_filter.mpr ⟨?_,hu⟩
  have sT:z≠x:=fun e=>h (e▸mem_insert_self _ _)
  have ta:z≠y:=fun e=>h (e▸mem_insert_of_mem (mem_insert_self _ _))
  simp[sT,ta]
 obtain⟨i,hi⟩:=nb hw ht hT hl
 obtain⟨v,hh,hf,hr⟩:=sE hs hD hn hT (hg i)
 refine⟨v,hh,hf _ (mem_insert_self _ _),?_,?_,?_⟩
 ·rw[hy]
  exact hf _ (mem_insert_of_mem (mem_insert_self _ _))
 ·exact fun z hz=>hf _ (mem_insert_of_mem (mem_insert_of_mem hz))
 ·exact fun z hz=>(hr z hz).symm▸hi z hz
end
end ah
end
section
namespace ag
open ab
variable{J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](A:ak J E){n D:ℕ}
lemma dD(X Y:ca E)(i:ℕ):
  aQ (X^i*Y) (Y*X^i)≤ i*aQ (X*Y) (Y*X):=by
 induction i with
 | zero=>simp
 | succ i ih=>
  rw[pow_succ,Nat.cast_succ,add_mul,one_mul]
  have h:=bO (X^i*X*Y) (X^i*Y*X) (Y*(X^i*X))
  have aj:aQ (X^i*X*Y) (X^i*Y*X)=aQ (X*Y) (Y*X):=by
   rw[mul_assoc,mul_assoc,dd]
  have an:aQ (X^i*Y*X) (Y*(X^i*X))=aQ (X^i*Y) (Y*X^i):=by
   rw[←mul_assoc Y,b5]
  rw[aj,an]at h
  exact h.trans (by linarith only[ih])
lemma e7(X Y:ca E)(i j:ℕ):
  aQ (X^i*Y^j) (Y^j*X^i)≤(i:ℝ)*j*aQ (X*Y) (Y*X):=by
 have h:=dD Y X j
 rw[cy,cy (Y*X)]at h
 rw[mul_assoc]
 exact(dD X (Y^j) i).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i))
lemma kC (hn:2≤n)(hD:n≤D):
  8*D^5≤D^10∧(n:ℝ)^4*(2/(D:ℝ)^200)<bG n:=by
 have hd:2≤D:=hn.trans hD
 have h8:=(by decide:8≤2^5).trans (Nat.pow_le_pow_left hd 5)
 refine⟨(Nat.mul_le_mul_right (D^5) h8).trans_eq (by ring),?_⟩
 have b7:(2:ℝ)≤n:=by exact_mod_cast hn
 have fM:(n:ℝ)≤D:=by exact_mod_cast hD
 have hp:(0:ℝ)<n:=by linarith only[b7]
 have c5:=hp.trans_le fM
 rw[bG,←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
 calc
  _=(n:ℝ)^6*2:=by ring
  _<(n:ℝ)^6*n^2:=mul_lt_mul_of_pos_left
   (by nlinarith only[b7]) (by positivity)
  _=(n:ℝ)^8:=by ring
  _≤(D:ℝ)^8:=pow_le_pow_left₀ hp.le fM _
  _≤_:=pow_le_pow_right₀ (by linarith only[c5,fM,b7]) (by decide)
lemma kD(hn:2≤n)(hD:n≤D)
  (hP:A.aJ (D^10) n (bn D))
  (u v:List J)(hu:u.length≤2*D^3)(hv:v.length≤2*D^3)
  (hx:aQ (A.au u) 1≤1/10)(hy:aQ (A.au v) 1≤1/10)
  {i j:ℕ}(hi:i≤n^2)(hj:j≤n^2):
  aQ (A.au (ai u i++ai v j))
   (A.au (ai v j++ai u i))≤2*bn D∧
  ‖A.al (ai u i++ai v j) -
   A.al (ai v j++ai u i)‖ ≤4*bn D:=by
 obtain⟨hl,hb⟩:=kC hn hD
 have dH {w:List J} (hw:w.length≤2*D^3) {k:ℕ} (hk:k≤n^2):
   (ai w k).length≤2*D^5:=by
  rw[bt]
  exact(Nat.mul_le_mul hw (hk.trans (Nat.pow_le_pow_left hD _))).trans_eq (by ring)
 have ha:=dH hu hi
 have hc:=dH hv hj
 apply A.eB hP (by rw[List.length_append];omega)
  (by rw[List.length_append,List.length_append];omega)
 rw[ak.cz,A.br,A.br,
  show A.au (ai u i)=A.au u^i from aX A.ao u i,
  show A.au (ai v j)=A.au v^j from aX A.ao v j]
 have h:=A.di hn hD hP u v hu hv hx hy
 rw[d6]at h
 have qD:(i:ℝ)*j≤(n:ℝ)^4:=by
  have aj:(i:ℝ)≤(n:ℝ)^2:=by exact_mod_cast hi
  have an:(j:ℝ)≤(n:ℝ)^2:=by exact_mod_cast hj
  exact(mul_le_mul aj an (Nat.cast_nonneg _) (sq_nonneg _)).trans_eq (by ring)
 exact(e7 _ _ i j).trans_lt
  ((mul_le_mul qD h (aU _ _) (by positivity)).trans_lt hb)
end ag
end
section
namespace ag
open Module Finset ab
variable{I E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{d k:ℕ}
lemma fS:
  finrank ℝ (E→L[ℝ] E)=(finrank ℝ E)^2:=by
 let e:(E→ₗ[ℝ] E)≃ₗ[ℝ] (E→L[ℝ] E):=LinearMap.toContinuousLinearMap
 rw[←e.finrank_eq,Module.finrank_linearMap,sq]
lemma gZ(W:I→ca E)(hd:finrank ℝ E≤d):
  ∃C:Finset I,C.card≤41^(d^2)∧∀i,∃j:↥C,aQ (W i) (W j.val)<1/20:=by
 classical
 let sB (C:Finset I):=∀i∈C,∀j∈C,i≠j→1/20≤aQ (W i) (W j)
 have bound (C:Finset I) (hc:sB C):C.card≤41^(d^2):=by
  have hb (i:I) (_:i∈C): ‖op (W i)‖ ≤1:=by
   apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
   intro x
   change ‖W i x‖ ≤1* ‖x‖
   rw[LinearIsometryEquiv.norm_map,one_mul]
  have hs:=jA.gd C (fun i=>op (W i)) hb hc
  rw[fS]at hs
  exact hs.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hd _))
 let P (n:ℕ):=∃C:Finset I,C.card=n∧sB C
 have h0:P 0:=⟨∅,card_empty,by simp[sB]⟩
 obtain⟨C,hc,hs⟩:=Nat.findGreatest_spec (Nat.zero_le (41^(d^2))) h0
 refine⟨C,bound C hs,?_⟩
 intro i
 by_contra! h
 have he (j:I) (hj:j∈C):1/20≤aQ (W i) (W j):=h ⟨j,hj⟩
 have hi:i∉C:=by
  intro hi
  have hh:=he i hi
  norm_num at hh
 have hn:sB (insert i C):=by
  intro x hx y hy eu
  rcases mem_insert.mp hx with rfl|vq
  ·exact he y ((mem_insert.mp hy).resolve_left (Ne.symm eu))
  rcases mem_insert.mp hy with rfl|wG
  ·rw[cy]
   exact he x vq
  ·exact hs x vq y wG eu
 have lf:=Nat.le_findGreatest (bound _ hn) (show P (insert i C).card from⟨_,rfl,hn⟩)
 rw[card_insert_of_notMem hi,←hc]at lf
 exact Nat.not_succ_le_self _ lf
lemma jP(W:I→ca E)(hd:finrank ℝ E≤d)(hk:41^(d^2)≤k):
  ∃c:I→Fin k,∀i j,c i=c j→aQ (W i) (W j)<1/10:=by
 obtain⟨C,hc,h⟩:=gZ W hd
 choose p hp using h
 obtain⟨f⟩:Nonempty (↥C↪Fin k):=by
  apply Function.Embedding.nonempty_of_card_le
  rw[Fintype.card_coe,Fintype.card_fin]
  exact hc.trans hk
 refine⟨fun i=>f (p i),?_⟩
 intro i j he
 have hi:=hp i
 rw[f.injective he]at hi
 have hj:=hp j
 rw[cy]at hj
 exact(bO _ (W (p j).val) _).trans_lt (by linarith only[hi,hj])
end ag
end
section
namespace ag
open Finset Module ab
noncomputable section
variable{E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]{m:ℕ}{ε:ℝ}
def a9(m:ℕ)(f:ℕ→E):E:=(m:ℝ)⁻¹•∑i∈range m,f i
lemma gv(hm:1≤ m)(x:E):a9 m (fun _=>x)=x:=by
 have hp:0<(m:ℝ):=Nat.cast_pos.mpr hm
 rw[a9,sum_const,card_range,←Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp.ne']
lemma dm(m:ℕ)(f g:ℕ→E):
  a9 m f-a9 m g=a9 m (fun i=>f i-g i):=by
 rw[a9,a9,a9,←smul_sub,sum_sub_distrib]
lemma eo(m:ℕ)(f g:ℕ→E):
  a9 m f+a9 m g=a9 m (fun i=>f i+g i):=by
 rw[a9,a9,a9,←smul_add,sum_add_distrib]
lemma fA(hm:1≤ m)(x:E)(f:ℕ→E):
  x+a9 m f=a9 m (fun i=>x+f i):=by
 exact(congrArg (fun y=>y+a9 m f) (gv hm x).symm).trans (eo _ _ _)
lemma rG(A:E→ₗ[ℝ] F)(m:ℕ)(f:ℕ→E):
  A (a9 m f)=a9 m (fun i=>A (f i)):=by
 rw[a9,map_smul,map_sum,a9]
lemma nc(m n:ℕ)(f:ℕ→ℕ→E):
  a9 m (fun i=>a9 n (f i))=a9 n (fun j=>a9 m (fun i=>f i j)):=by
 simp only[a9,←smul_sum]
 rw[smul_comm,sum_comm]
lemma bP(hm:1≤ m)(f:ℕ→E)(h:∀i< m, ‖f i‖ ≤ε):
  ‖a9 m f‖ ≤ε:=by
 have hp:0<(m:ℝ):=Nat.cast_pos.mpr hm
 rw[a9,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
 exact(norm_sum_le _ _).trans ((sum_le_sum (s:=range m)
  (fun i hi=>h i (mem_range.mp hi))).trans_eq (by rw[sum_const,card_range,nsmul_eq_mul]))
lemma fB(U:ca E)(m:ℕ)(x:E): ‖bz U m x‖ ≤ m*‖x‖ :=by
 refine(norm_sum_le _ _).trans ?_
 simp only[LinearIsometryEquiv.norm_map,sum_const,card_range,nsmul_eq_mul,le_refl]
def bH(U:ca E)(m:ℕ):End ℝ E where
 toFun x:=a9 m (fun i=>(U^i) x)
 map_add' x y:=by simp only[map_add,eo]
 map_smul' r x:=by
  simp only[RingHom.id_apply,map_smul,a9,←smul_sum]
  rw[smul_comm]
lemma bj(U:ca E)(m:ℕ)(x:E):
  bH U m x=a9 m (fun i=>(U^i) x):=rfl
lemma fC (U:ca E)(hm:1≤ m)(x:E):
  ‖bH U m x‖ ≤ ‖x‖ :=by
 rw[bj]
 exact bP hm _ fun _ _=>(LinearIsometryEquiv.norm_map _ _).le
lemma oN(U:ca E)(m:ℕ)(x:E):
  U (bH U m x)-bH U m x=(m:ℝ)⁻¹•((U^m) x-x):=by
 have h (i:ℕ):U ((U^i) x)=(U^i) (U x):=by
  rw[←ba,←ba,←pow_succ',←pow_succ]
 rw[bj,a9,map_smul,map_sum,←smul_sub,←gT]
 simp only[h,bz,map_sub,sum_sub_distrib]
lemma eD(U:ca E)(hm:1≤ m)(h:aQ (U^m) 1≤ε)
  (x:E){i:ℕ}(hi:i≤ m):
  ‖(U^i) (bH U m x)-bH U m x‖ ≤ε*‖x‖ :=by
 have hp:0<(m:ℝ):=Nat.cast_pos.mpr hm
 rw[←gT]
 refine(fB _ _ _).trans ((mul_le_mul_of_nonneg_right
  (Nat.cast_le.mpr hi) (norm_nonneg _)).trans ?_)
 rw[oN,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
  mul_inv_cancel_left₀ hp.ne']
 exact(cj _ 1 x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
end
end ag
end
section
namespace ag
open Module
open scoped RealInnerProductSpace
variable{I E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]{A B T:End ℝ E}{ε δ η:ℝ}
def bk(A:End ℝ E):Prop:=∀x, ‖A x‖ ≤ ‖x‖
def c2(A:End ℝ E)(ε:ℝ):Prop:=
 ∀x y, |⟪A x,A y⟫- ⟪x,A y⟫| ≤ε*‖x‖*‖y‖
def dQ(A B:End ℝ E)(δ:ℝ):Prop:=
 ∀x, ‖A (B x)-B (A x)‖ ≤δ*‖x‖
lemma c2.mT[FiniteDimensional ℝ E](h:c2 A ε)(he:0≤ε)(x:E):
  ‖A.adjoint (A x)-A x‖ ≤ε*‖x‖ :=by
 let y:=A.adjoint (A x)-A x
 have hh:=h y x
 rw[←A.adjoint_inner_right,←inner_sub_right]at hh
 change |⟪y,y⟫| ≤ε*‖y‖*‖x‖ at hh
 rw[real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq,mul_right_comm]at hh
 change ‖y‖ ≤_
 by_cases hy:0< ‖y‖
 ·exact le_of_mul_le_mul_right hh hy
 exact(not_lt.mp hy).trans (mul_nonneg he (norm_nonneg x))
lemma bk.q5(ha:bk A)(hb:bk B):bk (A*B):=
 fun x=>(ha _).trans (hb x)
lemma dQ.q5(ha:bk A)(hb:bk B)
  (hu:dQ T A ε)(hv:dQ T B δ)(he:0≤ε):
  dQ T (A*B) (ε+δ):=by
 intro x
 rw[End.mul_apply,End.mul_apply,add_mul]
 refine(norm_sub_le_norm_sub_add_norm_sub _ (A (T (B x))) _).trans (add_le_add ?_ ?_)
 ·exact(hu _).trans (mul_le_mul_of_nonneg_left (hb _) he)
 rw[←map_sub]
 exact(ha _).trans (hv _)
lemma c2.q5(ha:bk A)(hb:bk B)
  (hu:c2 A ε)(hv:c2 B η)(hc:dQ A B δ)
  (he:0≤ε)(hh:0≤η):
  c2 (A*B) (ε+η+2*δ):=by
 intro x y
 have aj:=(hu (B x) (B y)).trans
  (mul_le_mul (mul_le_mul_of_nonneg_left (hb x) he) (hb y) (norm_nonneg _) (by positivity))
 have an:=(hv x (A y)).trans (mul_le_mul_of_nonneg_left (ha y) (by positivity))
 have bc:=(abs_real_inner_le_norm (B x-x) (A (B y)-B (A y))).trans
  (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hb x) le_rfl)) (hc y)
    (norm_nonneg _) (by positivity))
 rw[inner_sub_left,inner_sub_right,inner_sub_right]at bc
 rw[End.mul_apply,End.mul_apply]
 exact abs_le.mpr ⟨by linarith only[(abs_le.mp aj).1,(abs_le.mp an).1,(abs_le.mp bc).1],
  by linarith only[(abs_le.mp aj).2,(abs_le.mp an).2,(abs_le.mp bc).2]⟩
noncomputable def bD(F:I→End ℝ E)(L:List I):=(L.map F).prod
variable{F:I→End ℝ E}
lemma d1(h:∀i,bk (F i))(L:List I):bk (bD F L):=by
 induction L with
 | nil=>exact fun _=>le_rfl
 | cons i L ih=>
  rw[bD,List.map_cons,List.prod_cons]
  exact(h i).q5 ih
lemma nd(h:∀i,bk (F i))(hc:∀i,dQ T (F i) δ)
  (hd:0≤δ)(L:List I):dQ T (bD F L) (L.length*δ):=by
 induction L with
 | nil=>intro x;simp[bD]
 | cons i L ih=>
  rw[List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,bD,List.map_cons,List.prod_cons]
  exact(hc i).q5 (h i) (d1 h L) ih hd
lemma lU(h:∀i,bk (F i))(hs:∀i,c2 (F i) ε)
  (hc:∀i j,dQ (F i) (F j) δ)(he:0≤ε)(hd:0≤δ)(L:List I):
  c2 (bD F L) (L.length*ε+(L.length:ℝ)^2*δ):=by
 induction L with
 | nil=>intro x y;simp[bD]
 | cons i L ih=>
  have hx:=(hs i).q5 (h i) (d1 h L) ih (nd h (hc i) hd L) he
   (by positivity)
  intro x y
  rw[List.length_cons,Nat.cast_succ,bD,List.map_cons,List.prod_cons]
  refine(hx x y).trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
  linarith only[hd]
end ag
end
section
namespace ag
open Module
open scoped RealInnerProductSpace
variable{E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{ε:ℝ}{P Q:Submodule ℝ E}{B:End ℝ E}
lemma iz(he:0≤ε)
  (h:∀x, ‖B (P.starProjection x)-Q.starProjection x‖ ≤ε*‖x‖)
  {x:E}(hx:x∈Q): ‖x-P.starProjection x‖ ≤ε*‖x‖ :=by
 let z:=x-P.starProjection x
 have hz:P.starProjection z=0:=by
  unfold z
  rw[map_sub,P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),sub_self]
 have hh:=h z
 rw[hz,map_zero,zero_sub,norm_neg]at hh
 have kP: ‖z‖^2= ⟪Q.starProjection z,x⟫:=by
  rw[Q.inner_starProjection_left_eq_right,Q.starProjection_eq_self_iff.mpr hx,
   ←real_inner_self_eq_norm_sq]
  calc
   ⟪z,z⟫= ⟪z,x-P.starProjection x⟫:=rfl
   _=_:=by rw[inner_sub_right,←P.inner_starProjection_left_eq_right,hz,
    inner_zero_left,sub_zero]
 change ‖z‖ ≤_
 by_cases hc:0< ‖z‖
 ·apply le_of_mul_le_mul_right _ hc
  rw[←sq,kP,mul_right_comm ε]
  exact(le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
   (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
 exact(not_lt.mp hc).trans (mul_nonneg he (norm_nonneg _))
lemma kE(he:0≤ε)(eP:ε≤1/2)
  (h:∀x, ‖B (P.starProjection x)-Q.starProjection x‖ ≤ε*‖x‖)
  (hr:finrank ℝ P≤finrank ℝ Q){y:E}(hy:y∈P):
  ‖B y-y‖ ≤4*ε*‖y‖ :=by
 let f:Q→ₗ[ℝ] P:=P.orthogonalProjectionOnto.toLinearMap.comp Q.subtype
 have hf (x:Q):(f x).val=P.starProjection x.val:=rfl
 have hn (x:Q): ‖x.val‖ ≤2*‖(f x).val‖ :=by
  have hc:=iz he h x.property
  rw[hf]
  linarith only[hc,norm_sub_norm_le x.val (P.starProjection x.val),
   mul_le_mul_of_nonneg_right eP (norm_nonneg x.val)]
 have tM:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  have hh:=hn x
  rw[hx,Submodule.coe_zero,norm_zero,mul_zero]at hh
  exact Subtype.ext (norm_le_zero_iff.mp hh)
 have tN:Function.Surjective f:=by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw[LinearMap.finrank_range_of_inj tM]
  exact(LinearMap.finrank_le_finrank_of_injective tM).antisymm hr
 obtain⟨x,hx⟩:=tN ⟨y,hy⟩
 have hp:P.starProjection x.val=y:=(hf _).symm.trans (congrArg Subtype.val hx)
 have hu:=hn x
 rw[hf,hp]at hu
 have hc:=iz he h x.property
 rw[hp]at hc
 have hb:=h x.val
 rw[hp,Q.starProjection_eq_self_iff.mpr x.property]at hb
 exact(norm_sub_le_norm_sub_add_norm_sub _ x.val _).trans
  (by linarith only[hc,hb,mul_le_mul_of_nonneg_left hu he])
end ag
end
section
namespace ag
open Finset Module ab
variable{J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](A:ak J E){m k n D:ℕ}{ε M:ℝ}
noncomputable def bJ(w:List J)(m:ℕ):E:=
 a9 m (fun i=>A.al (ai w i))
lemma lV(w:List J)(hm:1≤ m)(hM:0≤M)(hs:∀a, ‖A.aB a‖ ≤M):
  ‖bJ A w m‖ ≤w.length*(m:ℝ)*M:=by
 refine bP hm _ fun i hi=>(A.eY hs _).trans ?_
 rw[bt,Nat.cast_mul]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr hi.le) (Nat.cast_nonneg _)) hM
lemma nf(U:ca E)(m i:ℕ)(x:E):
  bH U m (bz U i x)=bz U i (bH U m x):=by
 have hh (a b:ℕ):(U^a) ((U^b) x)=(U^b) ((U^a) x):=by
  rw[←ba,←ba,←pow_add,←pow_add,add_comm]
 unfold bz
 rw[map_sum]
 refine sum_congr rfl fun j _=> ?_
 rw[bj,bj,a9,a9,map_smul,map_sum]
 exact congrArg _ (sum_congr rfl fun _ _=>hh _ _)
lemma lW(w:List J)(hm:1≤ m)(h: ‖A.al (ai w m)‖ ≤ε):
  ‖bH (A.au w) m (bJ A w m)‖ ≤ε:=by
 unfold bJ
 rw[rG]
 refine bP hm _ fun i hi=> ?_
 have hp:0<(m:ℝ):=Nat.cast_pos.mpr hm
 rw[A.ek,nf]
 refine(fB _ _ _).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le)
  (norm_nonneg _)).trans ?_)
 rw[bj,a9,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
  mul_inv_cancel_left₀ hp.ne']
 rwa[A.ek]at h
lemma gw(u v:List J)(m:ℕ)(hk:1≤k):
  bJ A u m+bH (A.au u) m (bJ A v k)=
   a9 m (fun i=>a9 k (fun j=>A.al (ai u i++ai v j))):=by
 rw[bJ,bJ,bj,eo]
 congr 1
 funext i
 rw[show A.au u^i=A.au (ai u i)from(aX A.ao u i).symm]
 simp only[A.a7,←fA hk]
 simp only[a9,map_smul,map_sum]
lemma kF(hn:2≤n)(hD:n≤D)
  (hP:A.aJ (D^10) n (bn D))
  (u v:List J)(hu:u.length≤2*D^3)(hv:v.length≤2*D^3)
  (hx:aQ (A.au u) 1≤1/10)(hy:aQ (A.au v) 1≤1/10)
  (hm:1≤ m)(cX:m≤n^2)(hk:1≤k)(ji:k≤n^2):
  ‖(bJ A u m + bH (A.au u) m (bJ A v k)) -
    (bJ A v k+bH (A.au v) k (bJ A u m))‖ ≤4*bn D:=by
 rw[gw A u v m hk,gw A v u k hm,
  nc k m (fun j i=>A.al (ai v j++ai u i)),dm]
 refine bP hm _ fun i hi=> ?_
 rw[dm]
 exact bP hk _ fun j hj=>(kD A hn hD hP u v hu hv hx hy
  (hi.le.trans cX) (hj.le.trans ji)).2
end ag
end
section
namespace ag
open ab
variable{J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](A:ak J E){m n H:ℕ}{δ:ℝ}
def b1(w s:List J):=s++w++A.aV s
lemma gx(w s:List J):
  (b1 A w s).length=s.length+w.length+s.length:=by
 rw[b1,List.length_append,List.length_append,A.b6]
lemma jQ(w s:List J):
  A.au (b1 A w s)=A.au s*A.au w*(A.au s)⁻¹:=by
 rw[b1,A.br,A.br,A.cE]
lemma c3(w s:List J)(i:ℕ):
  A.au (b1 A w s)^i=A.au s*(A.au w)^i*(A.au s)⁻¹:=by
 induction i with
 | zero=>simp
 | succ i ih=>
  rw[pow_succ,ih,jQ,pow_succ]
  simp only[mul_assoc,inv_mul_cancel_left]
lemma dE(w s:List J)(i:ℕ):
  aQ (A.au (b1 A w s)^i) 1=aQ (A.au w^i) 1:=by
 rw[c3,←b5 _ _ (A.au s),inv_mul_cancel_right,one_mul]
 simpa only[mul_one]using dd (A.au s) (A.au w^i) 1
lemma eE(w s:List J)(a:J)(i:ℕ):
  A.au (b1 A w s)^i*A.ao a=
   A.ao a*A.au (b1 A w (A.jv a::s))^i:=by
 rw[c3,c3,
  show A.au (A.jv a::s)=(A.ao a)⁻¹*A.au s by simp[ak.au,A.lv],
  mul_inv_rev,inv_inv]
 simp only[mul_assoc,mul_inv_cancel_left]
lemma eF(u v:List J)(a:J)
  (h:∀i,A.au u^i*A.ao a=A.ao a*A.au v^i)
  (m:ℕ)(x:E):
  bH (A.au u) m (A.ao a x)=A.ao a (bH (A.au v) m x):=by
 rw[bj,bj,a9,a9,map_smul,map_sum]
 refine congrArg _ (Finset.sum_congr rfl fun i _=> ?_)
 rw[←ba,h,ba]
lemma g0(hn:0<n)(hP:A.aJ H n δ)
  (u v:List J)(a:J)
  (h:∀i,A.au u^i*A.ao a=A.ao a*A.au v^i)
  (hm:1≤ m)
  (hu:2*(u.length*m+1)≤H)(hv:2*(v.length*m+1)≤H):
  ‖bJ A u m+bH (A.au u) m (A.aB a) -
   (A.aB a+A.ao a (bJ A v m))‖ ≤4*δ:=by
 have he:A.ao a (bJ A v m)=
   a9 m (fun i=>A.ao a (A.al (ai v i))):=by
  rw[bJ,a9,map_smul,map_sum,a9]
 rw[he,bJ,bj,eo,fA hm,dm]
 refine bP hm _ fun i hi=> ?_
 let r:=ai u i++[a]
 let t:=a::ai v i
 have hr:2*r.length≤H:=by
  simp only[r,List.length_append,bt,List.length_cons,List.length_nil]
  exact(Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)).trans hu
 have ht:2*t.length≤H:=by
  simp only[t,List.length_cons,bt]
  exact(Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)).trans hv
 have hc:A.cz n r t:=by
  have eP:A.au r=A.au t:=by
   rw[show A.au r=A.au (ai u i)*A.ao a by simp[r,ak.au],
    show A.au t=A.ao a*A.au (ai v i) by simp[t,ak.au],
    show A.au (ai u i)=A.au u^i from aX A.ao u i,
    show A.au (ai v i)=A.au v^i from aX A.ao v i,h]
  rw[ak.cz,eP,dy]
  exact jy hn
 have hh:=(A.eB hP (show r.length+r.length≤H by omega)
  (show r.length+t.length≤H by omega) hc).2
 unfold r t at hh
 rw[A.a7,ak.al,ak.al,ak.al,map_zero,add_zero,
  show A.au (ai u i)=A.au u^i from aX A.ao u i]at hh
 exact hh
lemma g1(hn:0<n)(hP:A.aJ H n δ)
  (u v:List J)(a:J)
  (h:∀i,A.au u^i*A.ao a=A.ao a*A.au v^i)
  (hm:1≤ m)
  (hu:2*(u.length*m+1)≤H)(hv:2*(v.length*m+1)≤H)
  (x:E):
  ‖bJ A u m+bH (A.au u) m (A.aB a+A.ao a x) -
   (A.aB a+A.ao a (bJ A v m+bH (A.au v) m x))‖ ≤4*δ:=by
 rw[map_add,map_add,eF A u v a h,←add_assoc,←add_assoc (A.aB a),
  add_sub_add_right_eq_sub]
 exact g0 A hn hP u v a h hm hu hv
end ag
end
section
namespace ah
open Real Finset
lemma pS{n r:ℕ}{U:Finset ℕ}{W:ℝ}
  (hL:100≤log n)(hw:exp (log n/2)≤W)(hr:2≤r)
  (hu:∀d∈U,1≤d∧(d:ℝ)≤W/r)
  (hc:cT.uS U (2*r) (exp (log n/(8*r)))):
  (U.card:ℝ)*log n≤46080*W*log (4*r):=by
 have mo:(2:ℝ)≤r:=by exact_mod_cast hr
 have hp:(0:ℝ)<r:=by linarith
 have vr:0<W:=lt_of_lt_of_le (exp_pos _) hw
 have hl:1/2≤log (4*r):=
  (show(1:ℝ)/2≤log 2 by simpa using cT.gq (by decide:2≤(2:ℕ))).trans
    (log_le_log (by norm_num) (by linarith))
 let y:=exp (log n/(8*r))
 have he:log y=log n/(8*r):=log_exp _
 by_cases hy:2≤y
 ·have hx:y*y≤W/r:=by
   have an:1/2≤log y:=
    (show(1:ℝ)/2≤log 2 by simpa using cT.gq (by decide:2≤(2:ℕ))).trans
      (log_le_log (by norm_num) hy)
   rw[he,le_div_iff₀ (by positivity)]at an
   have qN:(r:ℝ)≤exp (log n/4):=
    le_trans (by linarith only[an]) (add_one_le_exp _)
   have tO:y*y≤exp (log n/4):=by
    unfold y
    rw[←exp_add,exp_le_exp,←two_mul,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only[hL,mul_le_mul_of_nonneg_left mo (by linarith only[hL]:0≤log n)]
   rw[le_div_iff₀ hp]
   exact(mul_le_mul tO qN hp.le (exp_pos _).le).trans (by
    rw[←exp_add,show log n/4+log n/4=log n/2 by ring]
    exact hw)
  have hs:=cT.pR hy mo hx hu hc
  rw[he,Nat.cast_mul,Nat.cast_ofNat]at hs
  have hh:=log_le_log (by positivity:(0:ℝ)<2*r) (by linarith:(2:ℝ)*r≤4*r)
  have dU:=hs.trans (add_le_add_left
   (mul_le_mul_of_nonneg_left hh (by positivity:0≤640*(W/r))) _)
  rw[←mul_div_assoc,div_le_iff₀ (by positivity)]at dU
  refine dU.trans_eq ?_
  field_simp
  ring
 ·have hb:log n≤8*r:=by
   have h:=(log_le_log (by unfold y;positivity:0<y) (lt_of_not_ge hy).le).trans
    (log_le_sub_one_of_pos (by norm_num))
   rw[he,div_le_iff₀ (by positivity)]at h
   linarith only[h]
  have eI:U⊆Icc 1 ⌊W/r⌋₊:=fun d hd=>
   mem_Icc.mpr ⟨(hu d hd).1,Nat.le_floor (hu d hd).2⟩
  have bI:U.card≤⌊W/r⌋₊:=
   (card_le_card eI).trans_eq (by rw[Nat.card_Icc,Nat.add_sub_cancel])
  have aj:(U.card:ℝ)≤W/r:=(Nat.cast_le.mpr bI).trans (Nat.floor_le (by positivity))
  refine(mul_le_mul aj hb (by linarith only[hL]) (by positivity)).trans ?_
  rw[mul_comm (8:ℝ) (r:ℝ),←mul_assoc,div_mul_cancel₀ _ hp.ne']
  linarith only[mul_le_mul_of_nonneg_left hl vr.le,vr]
end ah
end
end aa
namespace aa
section
namespace ah.cO
open Finset Real
variable{n R r:ℕ}{W:ℝ}{D U:Finset ℕ}{w:ℕ→ℕ}
lemma wH(H:cO n R W D w)(hr:2≤r)
  (hs:U⊆D)(hw:∀d∈U,W≤((2*r:ℕ):ℝ)*w d):
  cT.uS U (2*r) (exp (log n/(8*r))):=by
 intro V hv a p ha he
 by_contra! hc
 obtain⟨T,ht,bI,rH⟩:=
  ah.cO.choose (by omega:1≤2*r) (U:=V) (fun d h=>hw d (hv h)) hc.le
 have hd:=ht.trans (hv.trans hs)
 have hp (d:ℕ) (h:d∈T):0<p d:=by
  have aj:=H.pos d (hd h)
  rw[(he d (ht h)).1]at aj
  by_contra! hn
  rw[show p d=0 by omega,Nat.mul_zero]at aj
  omega
 have hu:a≤n:=by
  obtain⟨d,h⟩:=card_pos.mp (by omega:0<T.card)
  exact(Nat.le_mul_of_pos_right _ (hp _ h)).trans
   (((he d (ht h)).1.symm.le).trans (H.c6 d (hd h)))
 have hn:=H.aA
 have ng:(1:ℝ)≤n:=by exact_mod_cast(show 1≤n by omega)
 have dj:(0:ℝ)<n:=zero_lt_one.trans_le ng
 have r2:(0:ℝ)<r:=Nat.cast_pos.mpr (by omega)
 have tP:∏d∈T,p d≤n:=by
  suffices hh:(∏d∈T,(p d:ℝ))≤n by exact_mod_cast hh
  calc
   _≤∏_d∈T,exp (log n/(8*r)):=
    prod_le_prod (fun _ _=>by positivity) fun d h=>(he _ (ht h)).2
   _=exp (log n/4):=by
    rw[prod_const,bI,←exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    field_simp
    ring
   _≤n:=(exp_le_exp.mpr (by linarith only[log_nonneg ng]:log n/4≤log n)).trans_eq
    (exp_log dj)
 have aj:0<a*∏d∈T,p d:=Nat.mul_pos ha (prod_pos hp)
 have an:a*(∏d∈T,p d)≤n^R:=
  (Nat.mul_le_mul hu tP).trans ((sq n).symm.le.trans
    (Nat.pow_le_pow_right (by omega) H.m3))
 apply rH.not_gt
 refine H.db T hd _ aj an fun d h=> ?_
 rw[(he d (ht h)).1]
 exact Nat.mul_dvd_mul_left a (dvd_prod_of_mem p h)
end ah.cO
end
section
namespace ah
open Finset Equiv af
noncomputable section
variable{X:Type}[Fintype X][DecidableEq X]{S:Finset (Perm X)}{W k:ℕ}{x y:X}{V C D:Finset X}{p:ℝ}{f:X→ℝ}{a g:Perm X}
def bB(S:Finset (Perm X))(W:ℕ)(x y:X)(C:Finset X):=
 (ball S W).filter fun b=>∀z∈insert x (insert y C),b z=z
lemma nh(hs:∀u∈S,u⁻¹∈S)(b:Perm X)(hb:b∈bB S W x y C):
  b⁻¹∈bB S W x y C:=by
 obtain⟨hm,h⟩:=mem_filter.mp hb
 refine mem_filter.mpr ⟨af.inv_mem hs hm,fun z hz=> ?_⟩
 exact(congrArg b.symm (h z hz).symm).trans (b.symm_apply_apply z)
lemma lX(hd:D⊆C):bB S W x y C⊆bB S W x y D:=by
 intro b hb
 obtain⟨hm,h⟩:=mem_filter.mp hb
 exact mem_filter.mpr ⟨hm,fun z hz=>h z (insert_subset_insert x (insert_subset_insert y hd) hz)⟩
def d8(S:Finset (Perm X))(W:ℕ)(x y:X)(C V:Finset X)(p:ℝ)
  (f:X→ℝ):Prop:=
 ∃(I:Type) (_i:Fintype I) (w:I→ℝ) (q:I→Perm X),
  (∀i,0≤w i)∧(∑i,w i=1)∧
  (∀i,q i∈Subgroup.closure (bB S W x y C:Set (Perm X)))∧
  ∀z,f z=gu w q V z-p
lemma pT (S:Finset (Perm X))(W:ℕ)(x y:X)(C V:Finset X)(p:ℝ):
  d8 S W x y C V p (fun z=>cu V z-p):=by
 refine⟨Unit,inferInstance,fun _=>1,fun _=>1,fun _=>zero_le_one,
  by simp,fun _=>Subgroup.one_mem _,fun z=> ?_⟩
 by_cases h:z∈V<;>simp[gu,cu,h]
omit [Fintype X] [DecidableEq X]in
lemma oO(g a:Perm X)(j:ℕ):(g*a*g⁻¹)^j=g*a^j*g⁻¹:=by
 induction j with
 | zero=>simp
 | succ j ih=>rw[pow_succ,ih,pow_succ];simp only[mul_assoc,inv_mul_cancel_left]
omit [Fintype X] [DecidableEq X]in
lemma jR(g a:Perm X)(j:ℕ)(z:X):
  ((g*a*g⁻¹)^j) z=g ((a^j) (g⁻¹ z)):=by
 rw[oO,Perm.mul_apply,Perm.mul_apply]
lemma d8.c9(h:d8 S W x y C V p f)(hd:D⊆C)
  (ha:g*a*g⁻¹∈bB S W x y D)(k:ℕ):
  d8 S W x y D V p (eC k a f g):=by
 obtain⟨I,i,w,q,aj,an,bc,fp⟩:=h
 let A:=g*a*g⁻¹
 let M:=(k:ℝ)+1
 have hp:0<M:=by unfold M;positivity
 refine⟨Fin (k+1)×I,inferInstance,fun r=>w r.2/M,
  fun r=>q r.2*A^r.1.val,fun r=>div_nonneg (aj _) hp.le,?_,?_,?_⟩
 ·rw[Fintype.sum_prod_type]
  simp only[←sum_div,an,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
   Nat.cast_add,Nat.cast_one]
  exact mul_div_cancel_left₀ _ hp.ne'
 ·intro r
  refine Subgroup.mul_mem _ ?_ (Subgroup.pow_mem _ (Subgroup.subset_closure ha) _)
  exact Subgroup.closure_mono (show(bB S W x y C:Set (Perm X))⊆
   (bB S W x y D:Set (Perm X))from lX hd) (bc _)
 ·intro z
  have sF:(∑_r:Fin (k+1),p)/M=p:=by
   rw[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
   exact mul_div_cancel_left₀ _ hp.ne'
  unfold eC
  simp_rw[fp]
  rw[sum_sub_distrib,sub_div]
  change _-(∑_r:Fin (k+1),p)/M=_
  rw[sF]
  congr 1
  simp only[gu,Fintype.sum_prod_type,Perm.mul_apply,A,jR]
  change _/M=_
  simp only[sum_div,ite_div,zero_div]
lemma oP(hx:(g*a*g⁻¹) x=x)(hy:(g*a*g⁻¹) y=y)
  (hf:∑z∈bA x y,f z=0)(k:ℕ):
  ∑z∈bA x y,eC k a f g z=0:=by
 have hz (r:Fin (k+1)):∑z∈bA x y,f (g ((a^r.val) (g⁻¹ z)))=0:=by
  let b:=(g*a*g⁻¹)^r.val
  have h:(bA x y).image b=bA x y:=eq_of_subset_of_card_le
   (image_subset_iff.mpr (fun z hz=>m6 hx hy r.val hz))
   (by rw[card_image_of_injective _ b.injective])
  have hs:=(sum_image (f:=f) (s:=bA x y) b.injective.injOn).symm.trans
   ((congrArg (fun A:Finset X=>∑z∈A,f z) h).trans hf)
  simpa only[b,jR]using hs
 unfold eC
 rw[←sum_div,sum_comm]
 simp only[hz,sum_const_zero,zero_div]
end
end ah
end
section
namespace ah
open Finset Equiv Real
noncomputable section
lemma ni(A:ℝ)(ha:1≤A):
  ∃R:ℕ,2≤R∧1000000*A*log (4*R)≤R:=by
 let b:=⌈4000000*A⌉₊
 have hb:4000000*A≤(b:ℝ):=Nat.le_ceil _
 have i8:2≤(b:ℝ):=by linarith only[ha,hb]
 have qK:0<(b:ℝ):=by linarith only[i8]
 have an:2≤b:=by exact_mod_cast i8
 refine⟨b^2,an.trans (le_self_pow₀ (by omega:1≤b) (by decide:2≠0)),?_⟩
 rw[Nat.cast_pow,show 4*(b:ℝ)^2=(2*b)^2 by ring,log_pow,Nat.cast_ofNat]
 have hh:log (2*b)≤2*b:=(log_le_sub_one_of_pos (by positivity)).trans
  (sub_le_self _ zero_le_one)
 linarith only[mul_le_mul_of_nonneg_left hh (zero_le_one.trans ha),
  mul_le_mul_of_nonneg_right hb qK.le]
lemma nj{X:Type}[Fintype X][DecidableEq X](a:Perm X)
  {R:ℕ}{A T:ℝ}(hr:2≤R)(hs:1000000*A*log (4*R)≤R)
  (hn:2≤Fintype.card X)(hl:100≤log (Fintype.card X))
  (ht:exp (log (Fintype.card X)/2)≤T)
  (he:T^2=A*Fintype.card X*log (Fintype.card X))
  (hu:4*R*T≤Fintype.card X):
  ∃Q:ℕ,1≤Q∧Q≤(Fintype.card X)^R∧T≤(((a^Q).supportᶜ).card:ℝ):=by
 let n:=Fintype.card X
 have aP:0<T:=(exp_pos _).trans_le ht
 have b7:0<(n:ℝ):=Nat.cast_pos.mpr (by omega)
 have oQ:0<log n:=by linarith only[hl]
 by_contra! h
 obtain⟨D,w,H⟩:=rA a hn hr h
 have hb:(n:ℝ)*log n≤R*T*log n+184320*T^2*log (4*R)/R:=by
  apply H.pN aP
  intro r hr U hd hu hw
  apply pS hl ht hr _ (H.wH hr hd hw)
  intro d h
  refine⟨H.pos d (hd h),(le_div_iff₀ (Nat.cast_pos.mpr (by omega):(0:ℝ)<r)).mpr ?_⟩
  rw[mul_comm]
  exact(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (H.oc d (hd h)))
   (Nat.cast_nonneg _)).trans (hu d h).le
 have mo:0<(R:ℝ):=Nat.cast_pos.mpr (by omega)
 have ha:184320*T^2*log (4*R)/R≤(n:ℝ)*log n/4:=by
  rw[he,div_le_iff₀ mo]
  change 184320*(A*n*log n)*log (4*R)≤_
  linarith only[mul_le_mul_of_nonneg_right hs (mul_pos b7 oQ).le,
   mul_pos (mul_pos b7 oQ) mo]
 change 4*R*T≤(n:ℝ)at hu
 linarith only[ha,hb,mul_le_mul_of_nonneg_right hu oQ.le,mul_pos b7 oQ]
lemma cU{n R:ℕ}{A:ℝ}(hn:0<n)(ha:1≤A)
  (hL:100≤log n)(aj:16*A≤log n)(an:64*(R:ℝ)^2≤log n):
  ∃T:ℝ,exp (log n/2)≤T∧T^2=A*n*log n∧
   4*R*T≤(n:ℝ)∧T^4≤(n:ℝ)^3:=by
 have b7:0<(n:ℝ):=Nat.cast_pos.mpr hn
 have hl:1≤log n:=by linarith only[hL]
 have oQ:=zero_lt_one.trans_le hl
 have aP:=zero_lt_one.trans_le ha
 let T:=√(A*n*log n)
 have he:T^2=A*n*log n:=sq_sqrt (by positivity)
 have hx:exp (log n/2)^2=n:=by rw[sq,←exp_add,add_halves,exp_log b7]
 have hy:A*log n≤exp (log n/2):=by
  rw[show log n/2=log n/4+log n/4 by ring,exp_add,←sq]
  have hb:log n/4≤exp (log n/4):=by linarith only[add_one_le_exp (log n/4)]
  exact le_trans (by linarith only[mul_le_mul_of_nonneg_right aj oQ.le])
   (pow_le_pow_left₀ (by positivity) hb 2)
 refine⟨T,?_,he,?_,?_⟩
 ·apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw[hx,he]
  linarith only[mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ha hl) b7.le]
 ·apply le_of_sq_le_sq _ b7.le
  have hb:(4*(R:ℝ))^2≤exp (log n/2):=by
   linarith only[an,hL,add_one_le_exp (log n/2)]
  have hc:=(mul_le_mul hb hy (by positivity) (exp_pos _).le).trans_eq
   ((sq _).symm.trans hx)
  rw[mul_pow,he]
  linarith only[mul_le_mul_of_nonneg_right hc b7.le]
 ·have hs:=(pow_le_pow_left₀ (by positivity) hy 2).trans_eq hx
  rw[show T^4=(T^2)^2 by ring,he]
  linarith only[mul_le_mul_of_nonneg_right hs (sq_nonneg (n:ℝ))]
end
end ah
end
section
namespace ah
open Finset Equiv af
variable{X:Type}[Fintype X][DecidableEq X]{S:Finset (Perm X)}{W K k:ℕ}{x y:X}{T:ℝ}{a:Perm X}
def tQ(a:Perm X)(x y:X)(K:ℕ)(C:Finset X)(f:X→ℝ):Prop:=
 let n:=Fintype.card X
 let E:=ax (bA x y) f
 (C=a.supportᶜ∧E≤n)∨(K≤C.card∧(E/n)^260*n≤C.card)
lemma fy.vs (H:fy a K k T)(s:aF.dA S)(ha:dC S W a)
  (hx:x≠y)(V:Finset X)(p:ℝ)(C:Finset X)(f:X→ℝ)
  (hc:C⊆bA x y)(cq:C⊆a.supportᶜ)
  (hf:∑z∈bA x y,f z=0)(hr:d8 S W x y C V p f)
  (hs:tQ a x y K C f):
  ∃D⊆a.supportᶜ,K≤D.card∧∃F:X→ℝ,d8 S W x y D V p F∧
   ax (bA x y) F^1040*Fintype.card X≤(Fintype.card X:ℝ)^1040:=by
 have hn:0<(Fintype.card X:ℝ):=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) H.aA)
 by_cases ht:T≤(C.card:ℝ)
 ·obtain⟨g,D,hd,r9,hk,hl,hw,hg,he⟩:=H.aB s ha hx hc ht f hf
  have hz:=oP (hg x (mem_insert_self _ _))
   (hg y (mem_insert_of_mem (mem_insert_self _ _))) hf k
  have mo:=hr.c9 hd (show g*a*g⁻¹∈bB S W x y D from mem_filter.mpr ⟨hw,hg⟩) k
  refine H.vs s ha hx V p D (eC k a f g) (hd.trans hc) (hd.trans cq) hz mo ?_
  refine Or.inr ⟨hk,?_⟩
  have hq:=oE H.rF
  rcases hs with⟨rfl,qO⟩|⟨_,qO⟩
  ·exact lP hn hq hl qO (cm _ _) he
  ·exact m9 hn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq hl qO
    (cm _ _) he
 rcases hs with⟨rfl,_⟩|⟨hk,he⟩
 ·exact False.elim (ht H.bu)
 refine⟨C,cq,hk,f,hr,kB hn he ?_⟩
 exact(pow_le_pow_left₀ (Nat.cast_nonneg _) (lt_of_not_ge ht).le _).trans H.k2
termination_by C.card
decreasing_by exact r9
end ah
end
section
namespace ah
open Finset Equiv af
lemma sG{n b B K e:ℕ}(hn:2≤n)(hk:2*K≤n)(hb:1≤B)
  (hB:B≤b+2)(hs:(6*(b+2))^e*n≤n^e):
  (3*B)^(e*4)*n^3<(n-K)^(e*4):=by
 have h:(3*B)^e*n≤(n-K)^e:=by
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^e by positivity)
  calc
   _=(2*(3*B))^e*n:=by rw[mul_pow 2 (3*B),Nat.mul_assoc]
   _≤(6*(b+2))^e*n:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
   _≤n^e:=hs
   _≤(2*(n-K))^e:=Nat.pow_le_pow_left (by omega) _
   _=_:=mul_pow _ _ _
 have h':n^3<n^4:=Nat.pow_lt_pow_right hn (by decide)
 rw[pow_mul,pow_mul]
 exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h' (show 0<((3*B)^e)^4 by positivity))
  ((mul_pow _ _ _).symm.le.trans (Nat.pow_le_pow_left h 4))
variable{X:Type*}[Fintype X][DecidableEq X]{A:Finset (Perm X)}{a:Perm X}{e W K:ℕ}
def gy(A:Finset (Perm X))(a:Perm X)(K e W:ℕ):Prop:=
 ∀m:ℕ,a^m≠1→100*(a^m).support.card<Fintype.card X→
 ∃(x:X) (C:Finset X) (D:Finset (Perm X)) (b:ℕ) (p:ℝ)
  (I:Type) (_i:Fintype I) (w:I→ℝ) (g:I→Perm X),
  let y:=(a^m) x
  y≠x∧K≤C.card∧(∀z∈C,a z=z)∧
  (∀u∈D,u⁻¹∈D)∧
  (∀u∈D,u∈ball A W∧∀z∈insert x (insert y C),u z=z)∧
  (∀i,0≤w i)∧(∑i,w i=1)∧
  (∀i,g i∈Subgroup.closure (D:Set (Perm X)))∧
  p≤1/50∧
  (∑z∈({x,y}:Finset X)ᶜ,(gu w g (a^m).support z-p)^2)≤(b:ℝ)/32∧
  (6*(b+2))^e*Fintype.card X≤(Fintype.card X)^e
lemma gy.qP(h:gy A a K e W)
  (hn:2≤Fintype.card X)(hk:2*K≤Fintype.card X):
  m7 A a K (e*4) (W*(Fintype.card X)^3):=by
 intro m hm cX
 obtain⟨x,C,D,b,p,I,i,w,g,hx,hc,hf,hs,hD,hw,ht,hg,hp,hv,hb⟩:=h m hm cX
 have cq (z:X) (hz:z∈C):(a^m) z=z:=
  (ay.bW a z m).mpr (by
    rw[(a.cycleOf_eq_one_iff).mpr (hf z hz),orderOf_one]
    exact one_dvd _)
 have kc:x∉C:=fun hz=>hx (cq _ hz)
 have hy:(a^m) x∉C:=fun hz=>hx ((a^m).injective (cq _ hz))
 obtain⟨B,hB,hd,aj,an,he⟩:=
  iY (a:=a) (m:=m) (x:=x) rfl (by omega) kc hy hs hD hw ht hg hp hv
 exact⟨x,C,B,hx,hc,hf,hd,aj,an,sG hn hk (card_pos.mpr ⟨x,aj⟩) hB hb,he⟩
end ah
end
section
namespace ag
open Module ab
variable{J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](A:ak J E){D d k:ℕ}{δ:ℝ}
def bL(D:ℕ)(δ:ℝ):Prop:=
 ∀w:List J,w.length≤2*D→aQ (A.au w) 1≤1/10→
  aQ (A.au w) 1+ ‖A.al w‖ ≤δ
lemma cP(oR:bL A D δ){u v:List J}
  (hu:u.length≤D)(hv:v.length≤D)(h:aQ (A.au u) (A.au v)≤1/10):
  aQ (A.au u) (A.au v)≤δ∧ ‖A.al u-A.al v‖ ≤2*δ:=by
 have hq (x:List J):
   aQ (A.au (A.aV u++x)) 1=aQ (A.au u) (A.au x):=by
  rw[A.br,A.cE,←dd (A.au u),mul_inv_cancel_left,mul_one,cy]
 have ha:=oR (A.aV u++v) (by rw[List.length_append,A.b6];omega)
  (by rwa[hq])
 have hb:=oR (A.aV u++u) (by rw[List.length_append,A.b6];omega)
  (by rw[hq,dy];norm_num)
 rw[hq]at ha
 rw[hq,dy,zero_add]at hb
 have hd:=norm_sub_le (A.al (A.aV u++u)) (A.al (A.aV u++v))
 have he:A.al (A.aV u++u)-A.al (A.aV u++v)=
   A.au (A.aV u) (A.al u)-A.au (A.aV u) (A.al v):=by
  rw[A.a7,A.a7,add_sub_add_left_eq_sub]
 rw[he,aZ]at hd
 exact⟨(le_add_of_nonneg_right (norm_nonneg _)).trans ha,
  by linarith only[ha,hb,hd,aU (A.au u) (A.au v)]⟩
variable[FiniteDimensional ℝ E]
lemma dR(hd:finrank ℝ E≤d)(hk:41^(d^2)≤k)
  (oR:bL A D δ):
  ∃c:{w:List J//w.length≤D}→Fin k,∀u v,c u=c v→
   aQ (A.au u) (A.au v)≤δ∧ ‖A.al u-A.al v‖ ≤2*δ:=by
 let W (w:{w:List J//w.length≤D}):=A.au w
 obtain⟨c,hc⟩:=jP W hd hk
 exact⟨c,fun u v mz=>cP A oR u.property v.property (hc u v mz).le⟩
lemma rI(hd:finrank ℝ E≤d)(oR:bL A D δ):
  ∃c:{w:List J//w.length≤D}→Fin (128^(d^2)),∀u v,c u=c v→
   aQ (A.au u) (A.au v)≤δ∧ ‖A.al u-A.al v‖ ≤2*δ:=
 dR A hd (Nat.pow_le_pow_left (by decide) _) oR
end ag
end
section
namespace ag
open Module ab Finset
open scoped RealInnerProductSpace
variable{E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]{m k:ℕ}{ε δ:ℝ}
lemma gz(U:ca E)(hm:1≤ m)(h:aQ (U^m) 1≤ε):
  c2 (bH U m) ε:=by
 intro x y
 let z:=bH U m y
 have aj (i:ℕ) (hi:i< m):
   ‖⟪(U^i) x,z⟫- ⟪x,z⟫‖ ≤ε*‖x‖*‖y‖ :=by
  rw[Real.norm_eq_abs,←(U^i).inner_map_map x z,←inner_sub_right]
  refine(abs_real_inner_le_norm _ _).trans ?_
  rw[LinearIsometryEquiv.norm_map,norm_sub_rev]
  exact(mul_le_mul_of_nonneg_left (eD U hm h y hi.le)
   (norm_nonneg x)).trans_eq (by ring)
 have hb:=bP hm _ aj
 rw[←dm m (fun i=> ⟪(U^i) x,z⟫) (fun _=> ⟪x,z⟫),gv hm,
  Real.norm_eq_abs]at hb
 change |⟪bH U m x,z⟫- ⟪x,z⟫| ≤_
 rw[bj,a9,real_inner_smul_left,sum_inner]
 simpa only[a9,smul_eq_mul]using hb
lemma iA(U V:ca E)(hm:1≤ m)(hk:1≤k)
  (h:∀i< m,∀j<k,aQ (U^i*V^j) (V^j*U^i)≤δ):
  dQ (bH U m) (bH V k) δ:=by
 intro x
 have he (X Y:ca E) (a b:ℕ):
   bH X a (bH Y b x)=a9 a (fun i=>a9 b (fun j=>(X^i*Y^j) x)):=by
  rw[bj,bj]
  simp only[a9,map_smul,map_sum,ba]
 rw[he,he,nc k m (fun j i=>(V^j*U^i) x),dm]
 refine bP hm _ fun i hi=> ?_
 rw[dm]
 exact bP hk _ fun j hj=>
  (cj _ _ _).trans (mul_le_mul_of_nonneg_right (h i hi j hj) (norm_nonneg x))
variable[FiniteDimensional ℝ E]
lemma gA(R:I→ca E)(r:I→ℕ)
  (hr:∀i,1≤r i)(he:0≤ε)(hd:0≤δ)
  (hp:∀i,aQ (R i^r i) 1≤ε)
  (hc:∀i j,∀a<r i,∀b<r j,aQ (R i^a*R j^b) (R j^b*R i^a)≤δ)
  (L:List I):
  ∃P:Submodule ℝ E,∀x,
   ‖bD (fun i=>bH (R i) (r i)) L x-P.starProjection x‖ ≤
    5*(L.length*ε+(L.length:ℝ)^2*δ)* ‖x‖ :=by
 let F:=fun i=>bH (R i) (r i)
 have hh (i:I):bk (F i):=fC _ (hr i)
 have hs (i:I):c2 (F i) ε:=gz _ (hr i) (hp i)
 have tR (i j:I):dQ (F i) (F j) δ:=iA _ _ (hr i) (hr j) (hc i j)
 exact gX (bD F L) (by positivity) (d1 hh L)
  ((lU hh hs tR he hd L).mT (by positivity))
end ag
end
section
namespace ag
open ab
noncomputable section
def cC (P k:ℕ):ℝ:=1/(P:ℝ)^k
namespace aR
variable{n P k j r:ℕ}
lemma a2(hp:100≤P)(k:ℕ):0<cC P k:=by
 have ha:0<P:=by omega
 unfold cC
 positivity
lemma aO(hp:100≤P):(100:ℝ)≤P:=by exact_mod_cast hp
lemma one(hp:100≤P):(1:ℝ)≤P:=by linarith only[aO hp]
lemma e8(hp:100≤P)(hi:r+j≤k):
  (P:ℝ)^r*cC P k≤cC P j:=by
 have ha:(0:ℝ)<P:=zero_lt_one.trans_le (one hp)
 rw[cC,cC,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
  one_mul,←pow_add]
 exact pow_le_pow_right₀ (one hp) hi
lemma eN(hp:100≤P)(hi:j≤k):cC P k≤cC P j:=by
 simpa only[pow_zero,one_mul]using e8 hp (r:=0) (j:=j) (k:=k) (by omega)
lemma k2(hp:100≤P)(k:ℕ):cC P k≤1:=by
 simpa only[cC,pow_zero,div_one]using eN hp (k:=k) (j:=0) (by omega)
lemma a8(hp:100≤P):4*bn (P^4)≤cC P 700:=by
 have he:bn (P^4)=cC P 800:=by rw[bn,Nat.cast_pow,←pow_mul,cC]
 rw[he]
 have ha:(4:ℝ)≤(P:ℝ)^1:=by rw[pow_one];linarith only[aO hp]
 exact(mul_le_mul_of_nonneg_right ha (a2 hp _).le).trans (e8 hp (by decide))
lemma rJ(hp:100≤P):cC P 1600≤1/4:=by
 have ha:(4:ℝ)≤(P:ℝ)^1:=by rw[pow_one];linarith only[aO hp]
 have hb:=(mul_le_mul_of_nonneg_right ha (a2 hp 1600).le).trans
  (e8 hp (j:=0) (by decide))
 linarith only[hb,k2 hp 0]
lemma jS(hp:100≤P)(hn:2≤n)(q8:n≤P):
  2*cC P 1600+cC P 1650<bG n:=by
 have ha:(4:ℝ)≤(P:ℝ)^1:=by rw[pow_one];linarith only[aO hp]
 have hb:=(mul_le_mul_of_nonneg_right ha (a2 hp 1600).le).trans
  (e8 hp (j:=2) (by decide))
 have b7:(0:ℝ)<n:=Nat.cast_pos.mpr (by omega)
 have hc:cC P 2≤bG n:=one_div_le_one_div_of_le (by positivity:0<(n:ℝ)^2)
  (pow_le_pow_left₀ b7.le (Nat.cast_le.mpr q8) _)
 linarith only[hb,hc,a2 hp 1600,eN hp (j:=1600) (k:=1650) (by decide)]
lemma commute(hp:100≤P)(q8:n≤P){a b:ℕ}(ha:a≤n^2)(hb:b≤n^2):
  (a:ℝ)*b*cC P 1700≤cC P 1650:=by
 have hc:(a:ℝ)≤(P:ℝ)^2:=by exact_mod_cast ha.trans (Nat.pow_le_pow_left q8 2)
 have hd:(b:ℝ)≤(P:ℝ)^2:=by exact_mod_cast hb.trans (Nat.pow_le_pow_left q8 2)
 have he:=mul_le_mul hc hd (Nat.cast_nonneg _) (by positivity)
 rw[←pow_add]at he
 exact(mul_le_mul_of_nonneg_right he (a2 hp _).le).trans (e8 hp (by decide))
lemma qQ(hp:100≤P){l:ℕ}(hl:l≤P+1):
  5*((l:ℝ)*cC P 1650+(l:ℝ)^2*cC P 1650)≤cC P 1600:=by
 have aj:(l:ℝ)≤(P:ℝ)+1:=by exact_mod_cast hl
 have an:(l:ℝ)≤(P:ℝ)^2:=by nlinarith only[aj,aO hp]
 have bc:(l:ℝ)^2≤(P:ℝ)^4:=
  (pow_le_pow_left₀ (Nat.cast_nonneg _) an 2).trans_eq (by rw[←pow_mul])
 have fp:=an.trans (pow_le_pow_right₀ (one hp) (by decide:2≤4))
 have he:5*((l:ℝ)+(l:ℝ)^2)≤(P:ℝ)^5:=by
  rw[pow_succ (P:ℝ) 4]
  linarith only[bc,fp,mul_le_mul_of_nonneg_left (aO hp) (by positivity:0≤(P:ℝ)^4),
   show 0≤(P:ℝ)^4 by positivity]
 rw[←add_mul,←mul_assoc]
 exact(mul_le_mul_of_nonneg_right he (a2 hp _).le).trans (e8 hp (by decide))
lemma pU(hp:100≤P)(q8:n≤P)
  {l m:ℕ}(hl:l≤4*P)(hm:m≤n^2):
  2*(l*m+1)≤(P^4)^10∧l≤2*(P^4)^3∧(l:ℝ)*m*P≤(P:ℝ)^5:=by
 have aP:0<P:=by omega
 have aj:l≤P^2:=hl.trans (by rw[sq];exact Nat.mul_le_mul_right _ (by omega))
 have an:=Nat.mul_le_mul aj (hm.trans (Nat.pow_le_pow_left q8 2))
 rw[←pow_add]at an
 change l*m≤P^4 at an
 refine⟨?_,?_,?_⟩
 ·rw[←pow_mul]
  have h:1≤P^4:=one_le_pow₀ aP
  refine le_trans (b:=4*P^4) (by omega) ?_
  exact(Nat.mul_le_mul_right _ (by omega:4≤P)).trans
   ((pow_succ' P 4).symm.le.trans (Nat.pow_le_pow_right aP (by decide)))
 ·rw[←pow_mul]
  exact aj.trans ((Nat.pow_le_pow_right aP (by decide:2≤4*3)).trans (by omega))
 ·have he:=Nat.mul_le_mul_right P an
  rw[←pow_succ]at he
  exact_mod_cast he
end aR
end
end ag
end
section
namespace ag
open ab Module
variable{I E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{d:ℕ}{ε:ℝ}
lemma pV(r:List I→ℕ)(dN:I→ℕ)(kG:I)
  (qR:dN kG=0)(h:r [kG]<d):
  ∃L:List I,L.length≤d∧r L<d∧(∀i∈L,dN i<L.length)∧
   ∀i,dN i≤L.length→ r L≤r (i::L):=by
 suffices∀k:ℕ,∀L:List I,L.length+k≤d∧r L≤k→
   r L<d→(∀i∈L,dN i<L.length)→
   ∃T:List I,T.length≤d∧r T<d∧(∀i∈T,dN i<T.length)∧
    ∀i,dN i≤T.length→ r T≤r (i::T) by
  exact this (r [kG]) [kG] ⟨by simp;omega,le_rfl⟩ h (by simp[qR])
 intro k
 induction k with
 | zero=>
  intro L hL hr ht
  exact⟨L,by omega,hr,ht,fun _ _=>by omega⟩
 | succ k ih=>
  intro L hL hr ht
  by_cases ha:∀i,dN i≤L.length→ r L≤r (i::L)
  ·exact⟨L,by omega,hr,ht,ha⟩
  push Not at ha
  obtain⟨i,hi,mo⟩:=ha
  refine ih (i::L) ⟨by rw[List.length_cons];omega,by omega⟩ (mo.trans hr) ?_
  intro j hj
  rw[List.length_cons]
  rcases List.mem_cons.mp hj with rfl|hj
  ·omega
  exact(ht j hj).trans (Nat.lt_succ_self _)
lemma oS(R:ca E){m:ℕ}(hm:1≤ m){δ:ℝ}
  (h:aQ (R^m) 1≤δ)(hu:2*ε+δ<aQ R 1)
  (he:0≤ε)(P:Submodule ℝ E)
  (hp:∀x, ‖bH R m x-P.starProjection x‖ ≤ε*‖x‖):
  finrank ℝ P<finrank ℝ E:=by
 by_contra! uT
 have uU:=Submodule.eq_top_of_finrank_eq (P.finrank_le.antisymm uT)
 have hd:=(aU _ _).trans h
 apply hu.not_ge
 apply gS (by positivity)
 intro x
 have hh:=hp x
 rw[P.starProjection_eq_self_iff.mpr (by rw[uU];trivial)]at hh
 have hi:=eD R hm h x hm
 rw[pow_one]at hi
 have aj:=norm_sub_le_norm_sub_add_norm_sub (R x) (R (bH R m x)) x
 have an:=norm_sub_le_norm_sub_add_norm_sub (R (bH R m x)) (bH R m x) x
 rw[aZ,norm_sub_rev x]at aj
 rw[ck]
 linarith only[aj,an,hi,hh]
end ag
end
section
namespace ag
open Module ab
section tS
variable{J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](A:ak J E){D d:ℕ}{M δ:ℝ}
lemma gB(oR:bL A D δ)(he:δ≤1/100):
  Equivalence (fun u v:{w:List J//w.length≤D}=>A.cz 4 u v):=by
 have hk:bG 4=1/16:=by norm_num[bG]
 constructor
 ·intro u
  rw[ak.cz,dy,hk]
  norm_num
 ·intro u v hu
  unfold ak.cz at*
  rwa[cy]
 ·intro u v w mz tn
  have dV:bG 4≤1/10:=by rw[hk];norm_num
  have aj:=(cP A oR u.property v.property (mz.le.trans dV)).1
  have an:=(cP A oR v.property w.property (tn.le.trans dV)).1
  rw[ak.cz,hk]
  exact(bO _ (A.au v.val) _).trans_lt (by linarith only[aj,an,he])
variable[FiniteDimensional ℝ E]
lemma fT (hd:finrank ℝ E≤d)(oR:bL A D δ)
  (he:δ≤1/100)(hM:0≤M)(hs:∀a, ‖A.aB a‖ ≤M)
  (w:List J)(hw:w.length≤D):
  ‖A.al w‖ ≤((41^(d^2):ℕ):ℝ)*M+2*δ:=by
 obtain⟨c,hc⟩:=dR A hd le_rfl oR
 have sH (u v:{w:List J//w.length≤D}) (h:c u=c v):A.cz 4 u v:=by
  have hx:(1:ℝ)/100<bG 4:=by norm_num[bG]
  exact(hc u v h).1.trans_lt (he.trans_lt hx)
 obtain⟨v,hv,ui,tn⟩:=A.eX c sH (gB A oR he) hw
 have sI:aQ (A.au v) (A.au w)≤1/10:=
  tn.le.trans (by norm_num[bG])
 have hu:=(A.eY hs v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.le) hM)
 have hh:=norm_sub_le (A.al v) (A.al v-A.al w)
 rw[sub_sub_cancel]at hh
 exact hh.trans (add_le_add hu (cP A oR ui hw sI).2)
end tS
end ag
end
section
namespace aF
open ab Module Real Finset
open scoped RealInnerProductSpace
noncomputable section
def e9(P k r:ℕ):=1/((P:ℝ)^k*2^r)
def lY{J E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
  (A:ak J E)(n P:ℕ):Prop:=
 ∃v:List J,v.length≤2*P∧bG n≤aQ (A.au v) 1∧aQ (A.au v) 1≤1/10
variable{n P d k r:ℕ}{h:ℝ}
lemma dn(hp:(2:ℝ)≤P){i:ℕ}(hi:i≤k):
  e9 P k r≤1/(P:ℝ)^i:=by
 have aj:(1:ℝ)≤P:=by linarith only[hp]
 exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le aj) _)
  ((pow_le_pow_right₀ aj hi).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))
lemma iB(hn:0<(n:ℝ))(hh:1/log n≤h)
  (hl:0<log n)(hd:(d:ℝ)≤2/h):
  (2:ℝ)^d≤(n:ℝ)^2:=by
 have aP:0<h:=(one_div_pos.mpr hl).trans_le hh
 have aj:(d:ℝ)≤2*log n:=by
  apply le_of_mul_le_mul_right _ aP
  linarith only[(div_le_iff₀ hl).mp hh,(le_div_iff₀ aP).mp hd]
 rw[←log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
 exact(mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only[log_two_lt_d9])).trans aj
lemma pr(hp:(2:ℝ)≤P)(hr:(2:ℝ)^r≤(P:ℝ)^2){i:ℕ}
  (hi:k+2≤10*i):1/(((P^10:ℕ):ℝ)^i)≤e9 P k r:=by
 have aj:(1:ℝ)≤P:=by linarith only[hp]
 rw[Nat.cast_pow,←pow_mul]
 unfold e9
 refine one_div_le_one_div_of_le (by positivity) ?_
 exact(mul_le_mul_of_nonneg_left hr (by positivity)).trans
  ((pow_add (P:ℝ) k 2).symm.le.trans (pow_le_pow_right₀ aj hi))
end
end aF
end
end aa
end
section
namespace aa
section
namespace aF
open Real
variable{P r t L k:ℕ}{u:ℝ}
lemma de(hp:(2:ℝ)≤P)(ht:t<r):
  e9 P k r+e9 P k r≤e9 P k t:=by
 have aP:0<(P:ℝ):=by linarith only[hp]
 unfold e9
 rw[←add_div,div_le_div_iff₀ (by positivity) (by positivity)]
 have hh:=pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) (show t+1≤r from ht)
 rw[pow_succ]at hh
 linarith only[mul_le_mul_of_nonneg_left hh (pow_nonneg aP.le k)]
lemma iC (hp:(2:ℝ)≤P)(hr:(2:ℝ)^r≤(P:ℝ)^2)
  (hu:u≤(P:ℝ))(hl:L≤P^102):
  (L:ℝ)^2*(1/(P:ℝ)^1200)^2≤e9 P 1850 r∧
  (L:ℝ)^2*(1/(P:ℝ)^1200)*u≤e9 P 800 r:=by
 have c5:(1:ℝ)≤P:=by linarith only[hp]
 have aP:=zero_lt_one.trans_le c5
 have oQ:(L:ℝ)≤(P:ℝ)^102:=by exact_mod_cast hl
 have he:(L:ℝ)^2≤(P:ℝ)^204:=
  (pow_le_pow_left₀ (Nat.cast_nonneg _) oQ 2).trans_eq (by rw[←pow_mul])
 have h (k:ℕ):1/(P:ℝ)^(k+2)≤e9 P k r:=by
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw[pow_add]
  exact mul_le_mul_of_nonneg_left hr (by positivity)
 constructor
 ·refine le_trans ?_ (h 1850)
  rw[div_pow,one_pow,←pow_mul,←mul_div_assoc,mul_one,
   div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine(mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw[←pow_add]
  exact pow_le_pow_right₀ c5 (by decide)
 ·refine le_trans ?_ (h 800)
  rw[←mul_div_assoc,mul_one,div_mul_eq_mul_div,
   div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hb:=(mul_le_mul_of_nonneg_left hu (sq_nonneg (L:ℝ))).trans
   (mul_le_mul_of_nonneg_right he aP.le)
  refine(mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw[←pow_succ,←pow_add]
  exact pow_le_pow_right₀ c5 (by decide)
lemma iD{n m:ℕ}(hn:n≤P)(hm:m≤n^2)(hl:L≤(P^10)^10):
  L*m≤P^102:=by
 refine(Nat.mul_le_mul hl (hm.trans (Nat.pow_le_pow_left hn _))).trans_eq ?_
 rw[←pow_mul,←pow_add]
end aF
end
section
namespace aF
open ab Module
def jT:Prop:=
 ∀ {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n P:ℕ}
  (A:ak J E) (_hp:100≤P) (_hn:2≤n) (wI:n≤P)
  (_hr:finrank ℝ E≤P) (_hj:∀a, ‖A.aB a‖ ≤(P:ℝ))
  (_hP:A.aJ ((P^4)^10) n (bn (P^4)))
  (_hR:∀u v:List J,u.length≤4*P→v.length≤4*P→
    aQ (A.au u) 1≤1/10→aQ (A.au v) 1≤1/10→
    aQ (A.au u*A.au v) (A.au v*A.au u)≤1/(P:ℝ)^1700)
  (w:List J) (_hw:w.length≤2*P) (wJ:bG n≤aQ (A.au w) 1)
  (wK:aQ (A.au w) 1≤1/10) {m:ℕ} (_hm:1≤ m) (wL:m≤n^2)
  (wM:aQ (A.au w^m) 1≤1/(P:ℝ)^1700),
  ∃(Q:Submodule ℝ E) (c:E),finrank ℝ Q<finrank ℝ E∧ ‖c‖ ≤(P:ℝ)^10∧
   (∀a x, ‖Q.starProjection (A.ao a x)-A.ao a (Q.starProjection x)‖ ≤
      1/(P:ℝ)^1202* ‖x‖)∧
   ∀a, ‖(A.aB a+A.ao a c-c) -
      Q.starProjection (A.aB a+A.ao a c-c)‖ ≤1/(P:ℝ)^16
end aF
end
end aa
namespace aa
section
namespace ag
open ab
lemma g2{J E:Type*}[Fintype J][NormedAddCommGroup E]
  [InnerProductSpace ℝ E][FiniteDimensional ℝ E]{n D d:ℕ}{u h:ℝ}
  (A:ab.ak J E)(w:J→ℝ)(b:ab.c0 n D u)
  (hd:Module.finrank ℝ E≤d)(hc:((128^(d^2):ℕ):ℝ)≤u)
  (hx:1≤(d:ℝ)*h*u)(hw:∀a,0≤w a)(ht:∑a,w a=1)
  (hj:∀a, ‖A.aB a‖ ≤u)(hm: ‖∑a,w a•A.aB a‖ ≤1/(D:ℝ)^8)
  (hv:2/5*((d:ℝ)*h)≤∑a,w a* ‖A.aB a‖^2)
  (oR:ag.bL A D (ab.bn D)):False:=by
 have he:bn D≤1/100:=by
  have aj:=mul_le_mul_of_nonneg_right b.aO (bZ D)
  linarith only[aj,b.iq,bZ D]
 have f6:((41^(d^2):ℕ):ℝ)≤u:=
  (Nat.cast_le.mpr (Nat.pow_le_pow_left (by decide:41≤128) _)).trans hc
 have hb (v:List J) (hv:v.length≤D): ‖A.al v‖ ≤u^3:=by
  refine(fT A hd oR he b.pos.le hj v hv).trans ?_
  exact(add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num:(2:ℝ)≤4)
   (bZ D))).trans (b.lu f6)
 exact(b.ss hx).not_ge (A.jB w hw ht hm hv D hb)
end ag
end
section
namespace ag
open ab Module
open scoped RealInnerProductSpace
variable{I E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]{F:I→End ℝ E}{d:ℕ}{ε δ:ℝ}
lemma nk(h:∀i,bk (F i))(x:E)(L:List I)
  (hx:∀i∈L, ‖F i x-x‖ ≤δ):
  ‖bD F L x-x‖ ≤L.length*δ:=by
 induction L with
 | nil=>simp[bD]
 | cons i L ih=>
  have hb:=ih (fun j hj=>hx j (List.mem_cons_of_mem _ hj))
  rw[List.length_cons,Nat.cast_succ,add_mul,one_mul]
  change ‖F i (bD F L x)-x‖ ≤_
  refine(norm_sub_le_norm_sub_add_norm_sub _ (F i x) _).trans
   (add_le_add ?_ (hx _ List.mem_cons_self))
  rw[←map_sub]
  exact(h i _).trans hb
variable[FiniteDimensional ℝ E]
lemma qS(h:∀i,bk (F i))(he:0≤ε)(eP:ε≤1/4)
  (dN:I→ℕ)(kG:I)(qR:dN kG=0)
  (hP:∀L:List I,∃P:Submodule ℝ E,∀x,
    L.length≤d+1→ ‖bD F L x-P.starProjection x‖ ≤ε*‖x‖)
  (oT:∀P:Submodule ℝ E,(∀x, ‖F kG x-P.starProjection x‖ ≤ε*‖x‖)→
    finrank ℝ P<d):
  ∃(L:List I) (P:Submodule ℝ E),L.length≤d∧finrank ℝ P<d∧
   (∀i∈L,dN i<L.length)∧
   (∀x, ‖bD F L x-P.starProjection x‖ ≤ε*‖x‖)∧
   ∀i,dN i≤L.length→∀x∈P, ‖F i x-x‖ ≤8*ε*‖x‖ :=by
 choose Q hQ using hP
 have aP:=oT (Q [kG]) (fun x=>by
  simpa[bD]using hQ [kG] x (by simp))
 obtain⟨L,hl,hr,ht,sx⟩:=pV (fun L=>finrank ℝ (Q L)) dN kG qR aP
 have hb:=fun x=>hQ L x (by omega)
 refine⟨L,Q L,hl,hr,ht,hb,?_⟩
 intro i hi x hx
 have hc (y:E): ‖F i ((Q L).starProjection y)-(Q (i::L)).starProjection y‖ ≤
   2*ε*‖y‖ :=by
  have hu:=hQ (i::L) y (by simp[hl])
  change ‖F i (bD F L y)-_‖ ≤_ at hu
  refine(norm_sub_le_norm_sub_add_norm_sub _ (F i (bD F L y)) _).trans ?_
  rw[←map_sub]
  have hv:=h i ((Q L).starProjection y-bD F L y)
  rw[norm_sub_rev ((Q L).starProjection y)]at hv
  linarith only[hv,hu,hb y]
 have hf:=kE (by positivity) (by linarith only[eP]) hc (sx i hi) hx
 exact hf.trans_eq (by ring)
lemma iZ{P:Submodule ℝ E}(h:∀i,bk (F i))(V:ca E)
  (L:List I)(hc:∀x, ‖bD F L x-P.starProjection x‖ ≤ε*‖x‖)
  (hv:∀i∈L,∀x∈P, ‖F i (V x)-V x‖ ≤8*ε*‖x‖)
  {x:E}(hx:x∈P):
  ‖V x-P.starProjection (V x)‖ ≤(1+8*(L.length:ℝ))*ε*‖x‖ :=by
 have ha:=nk h (V x) L (fun i hi=>hv i hi x hx)
 have hb:=hc (V x)
 rw[V.norm_map]at hb
 rw[norm_sub_rev]at ha
 exact(norm_sub_le_norm_sub_add_norm_sub _ (bD F L (V x)) _).trans
  (by linarith only[ha,hb])
lemma lZ{P:Submodule ℝ E}(V:ca E)(he:0≤ε)
  (h:∀y∈P, ‖V⁻¹ y-P.starProjection (V⁻¹ y)‖ ≤ε*‖y‖)
  (x:E)(hx:P.starProjection x=0):
  ‖P.starProjection (V x)‖ ≤ε*‖x‖ :=by
 let y:=P.starProjection (V x)
 have hy:y∈P:=by simp[y]
 have kP: ‖y‖^2= ⟪V⁻¹ y-P.starProjection (V⁻¹ y),x⟫:=by
  rw[inner_sub_left,P.inner_starProjection_left_eq_right,hx,inner_zero_right,sub_zero,
   ←V.inner_map_map,←ba,mul_inv_cancel,ck]
  have eu:=P.inner_starProjection_left_eq_right y (V x)
  rw[P.starProjection_eq_self_iff.mpr hy]at eu
  exact(real_inner_self_eq_norm_sq y).symm.trans eu.symm
 change ‖y‖ ≤_
 by_cases eJ:0< ‖y‖
 ·apply le_of_mul_le_mul_right _ eJ
  rw[←sq,kP,mul_right_comm ε]
  exact(le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
   (mul_le_mul_of_nonneg_right (h y hy) (norm_nonneg _)))
 exact(not_lt.mp eJ).trans (mul_nonneg he (norm_nonneg _))
lemma eK{P:Submodule ℝ E}(V:ca E)(he:0≤ε)
  (h:∀y∈P, ‖V y-P.starProjection (V y)‖ ≤ε*‖y‖)
  (hi:∀y∈P, ‖V⁻¹ y-P.starProjection (V⁻¹ y)‖ ≤ε*‖y‖)
  (x:E):
  ‖P.starProjection (V x)-V (P.starProjection x)‖ ≤3*ε*‖x‖ :=by
 have hu:=lZ V he hi (x-P.starProjection x) (by
  rw[map_sub,P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),sub_self])
 have hv:=P.norm_starProjection_apply_le x
 have hw:=h (P.starProjection x) (by simp)
 rw[map_sub,map_sub]at hu
 rw[norm_sub_rev]at hw
 exact(norm_sub_le_norm_sub_add_norm_sub _ (P.starProjection (V (P.starProjection x))) _).trans
  (by linarith only[hu,hw,mul_le_mul_of_nonneg_left hv he,
    mul_le_mul_of_nonneg_left (norm_sub_le x (P.starProjection x)) he])
end ag
end
section
namespace ag.aR
noncomputable section
variable{P l:ℕ}
def cN(P:ℕ):ℝ:=
 P*(cC P 700+cC P 1600*(P:ℝ)^6)+(cC P 700+10*cC P 1600*(P:ℝ)^5)
lemma e6(hp:100≤P):0≤cN P:=by
 unfold cN
 have aj:=a2 hp 700
 have an:=a2 hp 1600
 exact add_nonneg (mul_nonneg (Nat.cast_nonneg P)
  (add_nonneg aj.le (mul_nonneg an.le (by positivity))))
  (add_nonneg aj.le (mul_nonneg (mul_nonneg (by norm_num) an.le) (by positivity)))
lemma oU(hp:100≤P):
  cN P≤(P:ℝ)^2*cC P 700:=by
 have aj:cC P 1600*(P:ℝ)^6≤cC P 700:=by
  rw[mul_comm]
  exact e8 hp (by decide)
 have an:cC P 1600*(P:ℝ)^5≤cC P 700:=by
  rw[mul_comm]
  exact e8 hp (by decide)
 have he:2*(P:ℝ)+11≤(P:ℝ)^2:=by nlinarith only[aO hp]
 unfold cN
 linarith only[mul_le_mul_of_nonneg_left aj (Nat.cast_nonneg P),an,
  mul_le_mul_of_nonneg_right he (a2 hp 700).le]
lemma nm(hp:100≤P)(hl:l≤P):
  (l:ℝ)*(cC P 700+cC P 1600*(P:ℝ)^6)+(cC P 700+10*cC P 1600*(P:ℝ)^5)≤
    cN P:=by
 unfold cN
 have aj:=a2 hp 700
 have an:=a2 hp 1600
 have he:0≤cC P 700+cC P 1600*(P:ℝ)^6:=
  add_nonneg aj.le (mul_nonneg an.le (by positivity))
 exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) he) le_rfl
lemma np(hp:100≤P):
  (P:ℝ)+(P:ℝ)^6≤(P:ℝ)^7:=by
 have h:=le_self_pow₀ (one hp) (by decide:6≠0)
 rw[pow_succ (P:ℝ) 6]
 linarith only[h,mul_le_mul_of_nonneg_left (aO hp) (by positivity:0≤(P:ℝ)^6),
  show 0≤(P:ℝ)^6 by positivity]
lemma l0(hp:100≤P)(hl:l≤P):
  (l:ℝ)*(cC P 700+cN P)+cC P 1600*(P:ℝ)^7≤cC P 16:=by
 have aj:cC P 1600*(P:ℝ)^7≤cC P 700:=by
  rw[mul_comm]
  exact e8 hp (by decide)
 have an:(l:ℝ)≤(P:ℝ):=by exact_mod_cast hl
 have bc:(l:ℝ)*(cC P 700+cN P)≤
   (P:ℝ)*(cC P 700+(P:ℝ)^2*cC P 700):=
  mul_le_mul an (add_le_add le_rfl (oU hp))
   (add_nonneg (a2 hp _).le (e6 hp)) (Nat.cast_nonneg _)
 have fp:(P:ℝ)+(P:ℝ)^3+1≤(P:ℝ)^4:=by
  have h:=le_self_pow₀ (one hp) (by decide:3≠0)
  rw[pow_succ (P:ℝ) 3]
  linarith only[h,aO hp,mul_le_mul_of_nonneg_left (aO hp) (by positivity:0≤(P:ℝ)^3)]
 apply le_trans _ (e8 hp (r:=4) (k:=700) (j:=16) (by decide))
 linarith only[aj,bc,mul_le_mul_of_nonneg_right fp (a2 hp 700).le]
lemma g3(hp:100≤P)(hl:l≤P):
  3*((1+8*(l:ℝ))*cC P 1600)≤cC P 1202:=by
 have oQ:(l:ℝ)≤(P:ℝ):=by exact_mod_cast hl
 have he:3*(1+8*(l:ℝ))≤(P:ℝ)^2:=by nlinarith only[aO hp,oQ]
 rw[←mul_assoc]
 exact(mul_le_mul_of_nonneg_right he (a2 hp _).le).trans (e8 hp (by decide))
end
end ag.aR
end
section
namespace ag
open Module
noncomputable section
variable{I E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
def bC (F:I→End ℝ E)(b:I→E):List I→E
 | []=>0
 | i::L=>b i+F i (bC F b L)
variable{F:I→End ℝ E}{b:I→E}{δ η M N:ℝ}
lemma iE(hf:∀i,bk (F i))(hb:∀i, ‖b i‖ ≤M)
  (L:List I): ‖bC F b L‖ ≤L.length*M:=by
 induction L with
 | nil=>simp[bC]
 | cons i L ih=>
  rw[bC,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((L.length:ℝ)*M)]
  exact(norm_add_le _ _).trans (add_le_add (hb i) ((hf i _).trans ih))
lemma l1(hf:∀i,bk (F i))(L:List I)(x:E)
  (hx:∀i∈L, ‖b i+F i x-x‖ ≤η):
  ‖bC F b L+bD F L x-x‖ ≤L.length*η:=by
 induction L with
 | nil=>simp[bC,bD]
 | cons i L ih=>
  have hb:=ih (fun j hj=>hx j (List.mem_cons_of_mem _ hj))
  rw[List.length_cons,Nat.cast_succ,add_mul,one_mul]
  change ‖b i+F i (bC F b L)+F i (bD F L x)-x‖ ≤_
  refine(norm_sub_le_norm_sub_add_norm_sub _ (b i+F i x) _).trans
   (add_le_add ?_ (hx i List.mem_cons_self))
  rw[add_assoc,add_sub_add_left_eq_sub,←map_add,←map_sub]
  exact(hf i _).trans hb
lemma nq(i j:I)(h:dQ (F i) (F j) δ)
  (hs: ‖b i+F i (b j)-(b j+F j (b i))‖ ≤η)(x:E):
  ‖b i+F i (b j+F j x)-(b j+F j (b i+F i x))‖ ≤η+δ*‖x‖ :=by
 rw[map_add,map_add,←add_assoc,←add_assoc (b j),add_sub_add_comm]
 exact(norm_add_le _ _).trans (add_le_add hs (h x))
lemma nr(hf:∀i,bk (F i))(hb:∀i, ‖b i‖ ≤M)
  (hm:0≤M)(hd:0≤δ)(i:I)
  (hc:∀j,dQ (F i) (F j) δ)
  (hs:∀j, ‖b i+F i (b j)-(b j+F j (b i))‖ ≤η)
  (L:List I)(hl:(L.length:ℝ)*M≤N):
  ‖b i+F i (bC F b L)-(bC F b L+bD F L (b i))‖ ≤
   L.length*(η+δ*N):=by
 induction L with
 | nil=>simp[bC,bD]
 | cons j L ih=>
  rw[List.length_cons,Nat.cast_succ,add_mul,one_mul]at hl⊢
  have hu:(L.length:ℝ)*M≤N:=by linarith only[hl,hm]
  have hx:=(iE hf hb L).trans hu
  rw[add_comm ((L.length:ℝ)*_)]
  change ‖b i+F i (b j+F j (bC F b L)) -
   (b j+F j (bC F b L)+F j (bD F L (b i)))‖ ≤_
  refine(norm_sub_le_norm_sub_add_norm_sub _
   (b j+F j (b i+F i (bC F b L))) _).trans (add_le_add ?_ ?_)
  ·exact(nq i j (hc j) (hs j) _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hd))
  rw[add_assoc (b j) (F j (bC F b L)),add_sub_add_left_eq_sub,←map_add,←map_sub]
  exact(hf j _).trans (ih hu)
end
end ag
end
section
namespace ag
open ab Module aR
noncomputable section
abbrev bS (J:Type*) (P:ℕ):={s:List J//s.length≤P}
variable{J E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
structure d2(A:ak J E)(w:List J)(n P m:ℕ):Prop where
 aO:100≤P
 aA:2≤n
 cv:n≤P
 dX:∀a, ‖A.aB a‖ ≤(P:ℝ)
 ep:A.aJ ((P^4)^10) n (bn (P^4))
 commute:∀u v:List J,u.length≤4*P→v.length≤4*P→
  aQ (A.au u) 1≤1/10→aQ (A.au v) 1≤1/10→
  aQ (A.au u*A.au v) (A.au v*A.au u)≤cC P 1700
 db:w.length≤2*P
 wN:bG n≤aQ (A.au w) 1
 l2:aQ (A.au w) 1≤1/10
 pos:1≤ m
 jU:m≤n^2
 qT:aQ (A.au w^m) 1≤cC P 1700
variable(A:ak J E)(w:List J){n P m:ℕ}
def gC (i:bS J P):=b1 A w i.val
def eG(i:bS J P):=A.au (gC A w i)
def bb(m:ℕ)(i:bS J P):=bH (eG A w i) m
def bg(m:ℕ)(i:bS J P):=bJ A (gC A w i) m
namespace d2
variable{A w}(s:d2 A w n P m)
include s
lemma uV(i:bS J P):(gC A w i).length≤4*P:=by
 rw[gC,gx]
 have hi:=i.property
 have hw:=s.db
 omega
lemma k6(i:bS J P):
  2*((gC A w i).length*m+1)≤(P^4)^10∧
  (gC A w i).length≤2*(P^4)^3∧
  ((gC A w i).length:ℝ)*m*P≤(P:ℝ)^5:=
 pU s.aO s.cv (s.uV i) s.jU
lemma cV(i:bS J P):aQ (eG A w i) 1≤1/10:=by
 have h:=dE A w i.val 1
 rw[pow_one,pow_one]at h
 exact h.trans_le s.l2
lemma er(i:bS J P):aQ ((eG A w i)^m) 1≤cC P 1650:=
 (dE A w i.val m).trans_le (s.qT.trans (eN s.aO (by decide)))
lemma jV(i j:bS J P){a b:ℕ}(ha:a< m)(hb:b< m):
  aQ ((eG A w i)^a*(eG A w j)^b)
   ((eG A w j)^b*(eG A w i)^a)≤cC P 1650:=by
 refine(e7 _ _ a b).trans ?_
 have h:=s.commute _ _ (s.uV i) (s.uV j) (s.cV i) (s.cV j)
 exact(mul_le_mul_of_nonneg_left h (by positivity:0≤(a:ℝ)*b)).trans
  (aR.commute s.aO s.cv (ha.le.trans s.jU) (hb.le.trans s.jU))
lemma d9(i:bS J P):bk (bb A w m i):=fC _ s.pos
lemma sJ(i:bS J P):c2 (bb A w m i) (cC P 1600):=
 gz _ s.pos ((s.er i).trans (eN s.aO (by decide)))
lemma tT (i j:bS J P):dQ (bb A w m i) (bb A w m j) (cC P 1600):=
 iA _ _ s.pos s.pos (fun _ ha _ hb=>
  (s.jV i j ha hb).trans (eN s.aO (by decide)))
lemma ps (i:bS J P): ‖bg A w m i‖ ≤(P:ℝ)^5:=
 (lV A _ s.pos (Nat.cast_nonneg _) s.dX).trans (s.k6 i).2.2
lemma fa(i:bS J P):
  ‖bb A w m i (bg A w m i)‖ ≤cC P 700:=by
 have hl:(ai (gC A w i) m).length≤(P^4)^10:=by
  rw[bt]
  have ha:=(s.k6 i).1
  omega
 have hx:aQ (A.au (ai (gC A w i) m)) 1<bG n:=by
  rw[show A.au (ai (gC A w i) m)=(eG A w i)^m from
   aX A.ao _ _]
  have he:=a2 s.aO 1600
  linarith only[s.er i,jS s.aO s.aA s.cv,he]
 have h:=(A.a4 s.ep hl hx).2
 apply lW A (gC A w i) s.pos
 linarith only[h,a8 s.aO,bZ (P^4)]
lemma l3(i j:bS J P):
  ‖bg A w m i+bb A w m i (bg A w m j) -
   (bg A w m j+bb A w m j (bg A w m i))‖ ≤cC P 700:=by
 have hP:=s.cv.trans (le_self_pow₀ ((by decide:1≤100).trans s.aO) (by decide:4≠0))
 exact(kF A s.aA hP s.ep _ _ (s.k6 i).2.1 (s.k6 j).2.1
  (s.cV i) (s.cV j) s.pos s.jU s.pos s.jU).trans (a8 s.aO)
end d2
end
end ag
end
end aa
namespace aa
section
namespace ah
open aF Finset af ay Equiv Real
def jW (C : ℝ) (E e kv : ℕ) : Prop :=
 ∀{X:Type} [Fintype X] [DecidableEq X] (S:Finset (Perm X)),
  let n:=Fintype.card X
  kv≤n→dA S→C+1≤log n→∀R:ℕ,1≤R→
   ∀h∈ball S R,n^(E+100)<orderOf h→
        (∀r:ℕ,n≤r^e→ orderOf h≤n^(6*r))→¬mY S (R*n^E)→
        ∃Q:ℕ,0<Q∧Q≤n^E∧gy S (h^Q) ⌈C*log n⌉₊ e (R*n^E)
lemma eL{C:ℝ}{E e kv:ℕ}
  (hc:0<C)(uW:jW C E e kv):
  fQ C (bm C (E+3) (e*4)) (max kv ⌈exp (C+1)⌉₊):=by
 intro X _ _ S n aP h R hr g hg ho
 have hn:9≤n:=le_trans (by decide:9≤10^16) h.aA
 have b7:0<n:=by omega
 have hl:1≤log n:=le_trans (by norm_num:(1:ℝ)≤100000000) h.aO
 have ht:C+1≤log n:=(le_log_iff_exp_le (by positivity)).mpr
  (Nat.ceil_le.mp (le_trans (le_max_right _ _) aP))
 have ha:R*n^(E+100)≤R*n^(bm C (E+3) (e*4)):=
  Nat.mul_le_mul_left R (Nat.pow_le_pow_right b7 (by unfold bm;omega))
 by_cases hu:orderOf g≤n^(E+100)
 ·obtain⟨m,hm,cX,wO⟩:=cr g 2 (by change 9≤Fintype.card X at hn;omega) ho
  exact Or.inl ⟨g^m,aD ((Nat.mul_le_mul_left R (hm.trans hu)).trans ha)
   (dz hg m),cX,by omega⟩
 by_cases hv:mY S (R*n^E)
 ·obtain⟨a,nX,tU,hc⟩:=hv
  exact Or.inl ⟨a,aD ((Nat.mul_le_mul_left R
   (Nat.pow_le_pow_right b7 (by omega:E≤E+100))).trans ha) nX,tU,hc⟩
 by_cases hx:∀r:ℕ,n≤r^e→ orderOf g≤n^(6*r)
 swap
 ·push Not at hx
  obtain⟨r,r2,qN⟩:=hx
  exact Or.inr ((kA h.symm h.rt h.aO hc ht hr hg r2 qN).eN
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right b7 (by unfold bm;omega))))
 obtain⟨Q,hq,eQ,hp⟩:=
  uW S (le_trans (le_max_left _ _) aP) h ht R hr g hg (lt_of_not_ge hu) hx hv
 have hm:g^Q∈ball S (R*n^E*n^3):=
  aD (le_trans (Nat.mul_le_mul_left _ eQ)
   (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ b7))) (dz hg Q)
 have hk:1≤⌈C*log n⌉₊:=Nat.ceil_pos.mpr (mul_pos hc (zero_lt_one.trans_le hl))
 have kd:n^100<orderOf (g^Q):=gr hq eQ (lt_of_not_ge hu)
 have hw:1≤R*n^E*n^3:=Nat.mul_pos (Nat.mul_pos hr (pow_pos b7 _)) (pow_pos b7 _)
 have ji:2*⌈C*log n⌉₊≤n:=
  (Nat.mul_le_mul_left 2 (show⌈C*log n⌉₊≤⌈C*log n⌉₊^2 by nlinarith)).trans
    (fP h.aO hc ht)
 refine Or.inr ((oJ h.symm h.rt hn hw hk hm kd
  (hp.qP (show 2≤n by omega) ji)).eN ?_)
 change R*n^E*n^3*n^100*(4+2*(e*4))^⌈C*log n⌉₊≤R*n^(bm C (E+3) (e*4))
 rw[bm,pow_add,pow_add,pow_add,←Nat.mul_assoc R,←Nat.mul_assoc R,←Nat.mul_assoc R]
 exact Nat.mul_le_mul_left _ (jN hl hc (e*4))
end ah
end
section
namespace ah
open Finset Equiv af
variable{X:Type}[Fintype X][DecidableEq X]{S:Finset (Perm X)}{W K k:ℕ}{T:ℝ}{a:Perm X}
lemma cb(Y V:Finset X)(hp:0<(Y.card:ℝ))
  (h:((Y∩V).card:ℝ)/Y.card≤1):
  let p:=((Y∩V).card:ℝ)/Y.card
  let f:=fun z=>cu V z-p
  (∑z∈Y,f z)=0∧ax Y f≤Fintype.card X:=by
 intro p f
 have nt:0≤p:=by unfold p;positivity
 have ix:p≤1:=h
 constructor
 ·unfold f
  rw[sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold p
  rw[mul_div_cancel₀ _ hp.ne']
  simp only[cu,←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,sub_self]
 ·calc
   _≤∑_z∈Y,(1:ℝ):=by
    refine sum_le_sum fun z _=> ?_
    unfold f cu
    split
    ·nlinarith only[nt,ix]
    ·nlinarith only[nt,ix]
   _≤_:=by
    rw[sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_univ _)
lemma fy.qU(H:fy a K k T)(s:aF.dA S)(ha:dC S W a)
  (hl:210^2080≤Fintype.card X):gy S a K 2080 W:=by
 intro m hm dV
 obtain⟨x,hx⟩:∃x,(a^m) x≠x:=by
  by_contra! he
  exact hm (Equiv.ext he)
 let y:=(a^m) x
 let V:=(a^m).support
 let Y:=bA x y
 let p:=((Y∩V).card:ℝ)/Y.card
 let f:=fun z=>cu V z-p
 have hn:=H.aA
 have hy:=c1 hx.symm
 have hp:0<(Y.card:ℝ):=Nat.cast_pos.mpr (by unfold Y y;omega)
 have c5:p≤1/50:=by
  refine(div_le_iff₀ hp).mpr ?_
  have rl:(Y∩V).card≤(a^m).support.card:=card_le_card inter_subset_right
  have sg:(Y∩V).card*50≤1*Y.card:=by
   rw[show Y.card=Fintype.card X-2 from hy]
   omega
  rw[div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
  exact_mod_cast sg
 obtain⟨hf,he⟩:=cb Y V hp (c5.trans (by norm_num))
 have eI:a.supportᶜ⊆bA x y:=by
  intro z hz
  have jj:=oH (Perm.notMem_support.mp (mem_compl.mp hz)) m
  rw[en]
  exact⟨fun e=>hx (e▸jj),fun e=>hx ((a^m).injective (show(a^m) y=y from e▸jj))⟩
 obtain⟨C,hc,hK,F,hF,hb⟩:=H.vs s ha hx.symm V p a.supportᶜ f eI (Subset.refl _)
  hf (pT _ _ _ _ _ _ _) (Or.inl ⟨rfl,he⟩)
 obtain⟨b,i8,tV⟩:=lQ (by omega) hl (cm _ _) hb
 obtain⟨I,i,w,q,hw,ht,hq,nY⟩:=hF
 refine⟨x,C,bB S W x y C,b,p,I,i,w,q,hx,hK,
  fun z hz=>Perm.notMem_support.mp (mem_compl.mp (hc hz)),nh s.symm,
  fun _ h=>mem_filter.mp h,hw,ht,hq,c5,?_,tV⟩
 change ax Y (fun z=>gu w q V z-p)≤(b:ℝ)/32
 rw[←funext nY]
 exact i8
end ah
end
end aa
end
section
namespace aa
section
namespace ah
open aF Finset Equiv Real af ay
variable{X:Type}[Fintype X][DecidableEq X]{S:Finset (Perm X)}{W R Q:ℕ}{a:Perm X}{A C:ℝ}
lemma nv(s:dA S)(hw:1≤W)(ha:a∈ball S W)
  (hq:Q≤(Fintype.card X)^(R+1)):
  dC S (W*(Fintype.card X)^(R+41)) (a^Q):=by
 let n:=Fintype.card X
 have hn:3≤n:=le_trans (by decide) s.aA
 have b7:0<n:=by omega
 have aj:n^40≤W*n^(R+40):=
  (Nat.pow_le_pow_right b7 (by omega:40≤R+40)).trans
    (le_mul_of_one_le_left (Nat.zero_le _) hw)
 have an:W*Q≤W*n^(R+40):=
  Nat.mul_le_mul_left _ (hq.trans (Nat.pow_le_pow_right b7 (by omega)))
 intro g hg
 refine aD ?_ (af.mul_mem (af.mul_mem hg (dz ha Q))
  (af.inv_mem s.symm hg))
 calc
  n^40+W*Q+n^40≤3*(W*n^(R+40)):=by omega
  _≤n*(W*n^(R+40)):=Nat.mul_le_mul_right _ hn
  _=W*n^(R+41):=by rw[pow_succ n (R+40)];ac_rfl
lemma l4(s:dA S)(hc:0<C)(he:A=10000*(C+1))
  (hr:2≤R)(hs:1000000*A*log (4*R)≤R)
  (aj:16*A≤log (Fintype.card X))(an:64*(R:ℝ)^2≤log (Fintype.card X))
  (hw:1≤W)(ha:a∈ball S W)
  (ho:(Fintype.card X)^(R+41+100)<orderOf a)
  (sK:¬mY S (W*(Fintype.card X)^(R+41))):
  ∃Q k:ℕ,∃T:ℝ,1≤Q∧Q≤(Fintype.card X)^(R+41)∧
   fy (a^Q) ⌈C*log (Fintype.card X)⌉₊ k T∧
   dC S (W*(Fintype.card X)^(R+41)) (a^Q):=by
 let n:=Fintype.card X
 have hn:100000000≤n:=le_trans (by decide) s.aA
 have b7:0<n:=by omega
 have hl:100000000≤log n:=s.aO
 have oQ:100≤log n:=by linarith only[hl]
 obtain⟨T,ht,ed,hu,sV⟩:=cU b7 (by linarith only[he,hc]:1≤A) oQ aj an
 have hT:10000≤T:=by linarith only[ht,hl,add_one_le_exp (log n/2)]
 have uq:0<T:=by linarith only[hT]
 obtain⟨Q,hp,hq,cq,hm⟩:=rC a uq
  (nj a hr hs (le_trans (by decide) hn) oQ ht ed hu)
 obtain⟨k,hk,ji,mZ⟩:=oD (Nat.cast_pos.mp (uq.trans_le cq)) (card_le_univ _)
 have eQ:Q≤n^(R+41):=hq.trans (Nat.pow_le_pow_right b7 (by omega))
 have tW:=aD (Nat.mul_le_mul_left W eQ) (dz ha Q)
 have f5:a^Q≠1:=by
  intro h
  have hb:=Nat.le_of_dvd hp (orderOf_dvd_iff_pow_eq_one.mpr h)
  exact ho.not_ge (hb.trans (eQ.trans (Nat.pow_le_pow_right b7 (by omega))))
 have qf:2*((a^Q).supportᶜ).card≤n:=by
  have hh:¬100*(a^Q).support.card≤51*n:=fun h=>sK ⟨a^Q,tW,f5,h⟩
  rw[card_compl]
  omega
 have eJ:0<C*log n:=mul_pos hc (by linarith only[hl])
 refine⟨Q,k,T,hp,eQ,⟨hn,Nat.ceil_pos.mpr eJ,hT,?_,sV,cq,qf,hm,hk,ji,mZ⟩,
  nv s hw ha hq⟩
 have tX:(⌈C*log n⌉₊:ℝ)≤(C+1)*log n:=by
  linarith only[Nat.ceil_lt_add_one eJ.le,hl]
 rw[ed,he]
 linarith only[mul_le_mul_of_nonneg_right tX (Nat.cast_nonneg n)]
end ah
end
section
namespace ah
open aF Finset Equiv Real
lemma fU{A:ℝ}(ha:1≤A):
  ∃R d:ℕ,2≤R∧1000000*A*log (4*R)≤R∧
   ∀n:ℕ,d≤n→2≤n∧100≤log n∧16*A≤log n∧64*(R:ℝ)^2≤log n:=by
 obtain⟨R,hr,hs⟩:=ni A ha
 let L:=max 100 (max (16*A) (64*(R:ℝ)^2))
 refine⟨R,max 2 ⌈exp L⌉₊,hr,hs,?_⟩
 intro n hn
 obtain⟨hn,uX⟩:=max_le_iff.mp hn
 have h:L≤log n:=(le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr
  (Nat.ceil_le.mp uX)
 exact⟨hn,(max_le_iff.mp h).1,max_le_iff.mp (max_le_iff.mp h).2⟩
lemma nw{C:ℝ}(hc:0<C):∃E d:ℕ,jW C E 2080 d:=by
 let A:=10000*(C+1)
 obtain⟨R,d,hr,hs,h⟩:=fU (by unfold A;linarith only[hc]:1≤A)
 refine⟨R+41,max d (210^2080),?_⟩
 intro X _ _ S n hn s _ W hw a ha ho _ sK
 obtain⟨hd,hl⟩:=max_le_iff.mp hn
 obtain⟨_,_,aj,an⟩:=h n hd
 obtain⟨Q,k,T,hp,hq,H,tY⟩:=l4 s hc rfl hr hs aj an hw ha ho sK
 exact⟨Q,hp,hq,H.qU s tY hl⟩
lemma nx{C:ℝ}(hc:0<C):∃j d:ℕ,fQ C j d:=by
 obtain⟨E,d,h⟩:=nw hc
 exact⟨_,_,eL hc h⟩
end ah
end
end aa
namespace aa
section
namespace ag
open Module
open scoped RealInnerProductSpace
variable{I E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{Q:Submodule ℝ E}{F:I→End ℝ E}{b:I→E}{ε η δ M N:ℝ}
lemma eM(T:End ℝ E)(z:E)
  (he:0≤ε)(hz: ‖z‖ ≤M)(hT:bk T)
  (hs:c2 T ε)(ht: ‖T z‖ ≤η)
  (hf:∀x∈Q, ‖T x-x‖ ≤8*ε*‖x‖):
  ‖Q.starProjection z‖ ≤η+9*ε*M:=by
 let y:=Q.starProjection z
 have hy:y∈Q:=Q.starProjection_apply_mem _
 have hM:=(norm_nonneg _).trans hz
 have wP:=(norm_nonneg _).trans ht
 by_cases hp:0< ‖y‖
 ·change ‖y‖ ≤_
  apply le_of_mul_le_mul_right _ hp
  have wQ: ‖y‖^2= ⟪z,y⟫:=by
   have ha:=Q.inner_starProjection_left_eq_right z y
   rw[Q.starProjection_eq_self_iff.mpr hy]at ha
   exact(real_inner_self_eq_norm_sq y).symm.trans ha
  have aj:=(abs_real_inner_le_norm z (T y-y)).trans
   (mul_le_mul hz (hf y hy) (norm_nonneg _) hM)
  rw[inner_sub_right]at aj
  have an:=(abs_real_inner_le_norm (T z) (T y)).trans
   (mul_le_mul ht (hT y) (norm_nonneg _) wP)
  have bc:=(hs z y).trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left hz he) (norm_nonneg _))
  rw[←sq,wQ]
  linarith only[(abs_le.mp aj).1,(abs_le.mp an).2,(abs_le.mp bc).1]
 exact(not_lt.mp hp).trans (by positivity)
lemma l5(hf:∀i,bk (F i))(hb:∀i, ‖b i‖ ≤M)
  (hm:0≤M)(he:0≤ε)(i:I)(hs:c2 (F i) ε)(ht: ‖F i (b i)‖ ≤η)
  (hc:∀j,dQ (F i) (F j) ε)
  (ha:∀j, ‖b i+F i (b j)-(b j+F j (b i))‖ ≤η)
  (L:List I)(hl:(L.length:ℝ)*M≤N)
  (hQ:∀x, ‖bD F L x-Q.starProjection x‖ ≤ε*‖x‖)
  (hx:∀x∈Q, ‖F i x-x‖ ≤8*ε*‖x‖):
  ‖b i+F i (bC F b L)-bC F b L‖ ≤
   L.length*(η+ε*N)+(η+10*ε*M):=by
 refine(norm_sub_le_norm_sub_add_norm_sub _
  (bC F b L+bD F L (b i)) _).trans
  (add_le_add (nr hf hb hm he i hc ha L hl) ?_)
 rw[add_sub_cancel_left]
 have hp:=eM _ _ he (hb i) (hf i) hs ht hx
 have aj:=(hQ (b i)).trans (mul_le_mul_of_nonneg_left (hb i) he)
 exact(norm_le_norm_sub_add _ (Q.starProjection (b i))).trans
  (by linarith only[hp,aj])
lemma g4(T:End ℝ E)(x c:E)
  (h: ‖c+T x-x‖ ≤η)(hc: ‖T x-Q.starProjection x‖ ≤δ):
  ‖(x-c)-Q.starProjection (x-c)‖ ≤η+δ:=by
 calc
  _≤ ‖x-c-Q.starProjection x‖ :=by
   rw[Submodule.starProjection_minimal]
   exact ciInf_le (show BddBelow (Set.range (fun y:Q=> ‖x-c-y.val‖))from
    ⟨0,by rintro _ ⟨y,rfl⟩;exact norm_nonneg _⟩) (Q.orthogonalProjectionOnto x)
  _= ‖x-(c+T x)+(T x-Q.starProjection x)‖ :=by congr 1;abel
  _≤_:=(norm_add_le _ _).trans (add_le_add ((norm_sub_rev _ _).trans_le h) hc)
end ag
end
section
namespace ag
open ab Module aR
noncomputable section
variable{J E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
structure jX(A:ak J E)(w:List J)(m:ℕ){P:ℕ}
  (L:List (bS J P))(Q:Submodule ℝ E):Prop where
 cv:L.length≤P
 jY:finrank ℝ Q<finrank ℝ E
 pv:∀i∈L,i.val.length<L.length
 cz:∀x, ‖bD (bb A w m) L x-Q.starProjection x‖ ≤cC P 1600* ‖x‖
 r3:∀i:bS J P,i.val.length≤L.length→
  ∀x∈Q, ‖bb A w m i x-x‖ ≤8*cC P 1600* ‖x‖
namespace d2
variable{A:ak J E}{w:List J}{n P m:ℕ}(s:d2 A w n P m)
include s
lemma rK(L:List (bS J P)):
  ∃Q:Submodule ℝ E,∀x,
   L.length≤P+1→ ‖bD (bb A w m) L x-Q.starProjection x‖ ≤cC P 1600* ‖x‖ :=by
 have he:=(aR.a2 s.aO 1650).le
 obtain⟨Q,hQ⟩:=gA (eG A w) (fun _=>m) (fun _=>s.pos) he he
  s.er (fun i j _ hi _ hj=>s.jV i j hi hj) L
 exact⟨Q,fun x hl=>(hQ x).trans (mul_le_mul_of_nonneg_right (qQ s.aO hl)
  (norm_nonneg x))⟩
lemma oG(hr:finrank ℝ E≤P):
  ∃(L:List (bS J P)) (Q:Submodule ℝ E),jX A w m L Q:=by
 let z:bS J P:=⟨[],Nat.zero_le _⟩
 have he:=(aR.a2 s.aO 1600).le
 have oT (Q:Submodule ℝ E)
   (h:∀x, ‖bb A w m z x-Q.starProjection x‖ ≤cC P 1600* ‖x‖):
   finrank ℝ Q<finrank ℝ E:=by
  have sI:aQ (eG A w z) 1=aQ (A.au w) 1:=by
   simpa only[eG,gC,pow_one]using dE A w z.val 1
  exact oS (eG A w z) s.pos (s.er z)
   ((jS s.aO s.aA s.cv).trans_le (s.wN.trans_eq sI.symm)) he Q h
 have hh (L:List (bS J P)):
   ∃Q:Submodule ℝ E,∀x,
    L.length≤finrank ℝ E+1→ ‖bD (bb A w m) L x-Q.starProjection x‖ ≤cC P 1600* ‖x‖ :=by
  obtain⟨Q,hQ⟩:=s.rK L
  exact⟨Q,fun x hl=>hQ x (by omega)⟩
 obtain⟨L,Q,hl,hQ,wR,hc,hf⟩:=qS s.d9 he (rJ s.aO)
  (fun i:bS J P=>i.val.length) z rfl hh oT
 exact⟨L,Q,hl.trans hr,hQ,wR,hc,hf⟩
variable{L:List (bS J P)}{Q:Submodule ℝ E}(q:jX A w m L Q)
include q
lemma ny(a:J)(x:E)(hx:x∈Q):
  ‖A.ao a x-Q.starProjection (A.ao a x)‖ ≤
   (1+8*(L.length:ℝ))*cC P 1600*‖x‖ :=by
 refine iZ s.d9 (A.ao a) L q.cz ?_ hx
 intro i hi y hy
 have hd:(A.jv a::i.val).length≤L.length:=q.pv i hi
 let j:bS J P:=⟨A.jv a::i.val,hd.trans q.cv⟩
 have he:bb A w m i (A.ao a y)=A.ao a (bb A w m j y):=
  eF A _ _ a (eE A w i.val a) m y
 rw[he,aZ]
 exact q.r3 j hd y hy
lemma i0(a:J)(x:E):
  ‖Q.starProjection (A.ao a x)-A.ao a (Q.starProjection x)‖ ≤
   cC P 1202* ‖x‖ :=by
 have hh:=s.ny q (A.jv a)
 rw[A.lv]at hh
 have ht:=aR.a2 s.aO 1600
 have he:0≤(1+8*(L.length:ℝ))*cC P 1600:=mul_nonneg (by positivity) ht.le
 exact(eK _ he (s.ny q a) hh x).trans
  (mul_le_mul_of_nonneg_right (g3 s.aO q.cv) (norm_nonneg _))
end d2
end
end ag
end
end aa
namespace aa
section
namespace aF
open ab ag Finset aE Module Real
open scoped RealInnerProductSpace
variable{n P d:ℕ}{u h:ℝ}
lemma l6(hn:100≤n)(he:P=n^100000000000)
  (hu:u=(n:ℝ)^1000000000):c0 n P u:=by
 have h:(1:ℝ)≤n:=by exact_mod_cast(show 1≤n by omega)
 subst u
 refine⟨hn,le_self_pow₀ h (by decide),?_,?_⟩
 ·rw[he,Nat.cast_pow,←pow_mul]
  exact pow_le_pow_right₀ h (by decide)
 ·rw[Real.log_pow]
  norm_num
lemma iF(b:c0 n P u)(hl:0<log n)(hh:1/log n≤h)
  (hd:1≤d):1≤(d:ℝ)*(h/2)*u:=by
 have hn:0<(n:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) b.aA)
 have dU:=(one_div_pos.mpr hl).trans_le hh
 have hs:=add_one_le_exp (log n/2)
 have he:(exp (log n/2))^2=n:=by
  rw[sq,←Real.exp_add,add_halves,exp_log hn]
 have an:2*log n≤u:=by
  have ha:=pow_le_pow_left₀ (by positivity) hs 2
  rw[he]at ha
  linarith only[ha,sq_nonneg (log n/2-1),b.bu]
 have aj:1≤(d:ℝ):=by exact_mod_cast hd
 rw[mul_assoc]
 apply one_le_mul_of_one_le_of_one_le aj
 linarith only[mul_le_mul_of_nonneg_left an dU.le,(div_le_iff₀ hl).mp hh]
variable{J E:Type}[Fintype J][NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{A:ak J E}{w:J→ℝ}
end aF
end
section
namespace aF
open ab Real Module
noncomputable section
variable{J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
def g5(A:ak J E):ak J E:=⟨A.ao,fun _=>0,A.jv,A.lv⟩
lemma jZ(A:ak J E)(v:List J):(g5 A).al v=0:=by
 induction v with
 | nil=>rfl
 | cons a v ih=>rw[ak.al,ih,map_zero,add_zero];rfl
variable[FiniteDimensional ℝ E][Fintype J]{n P d:ℕ}{A:ak J E}{w:J→ℝ}{u h:ℝ}
end
end aF
end
end aa
end
section
namespace aa
namespace Br
open Finset Real Equiv af fI aG aS
open scoped Pointwise
lemma pw{V:Type*}[Fintype V][DecidableEq V](S:Finset (Perm V))(W:ℕ):
  ball S W=(insert 1 S)^W:=by
 ext g
 rw[bl]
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
lemma l7{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{W:ℕ}{a:ℝ}
  (h:0<log (Fintype.card V)):
  a≤bm S W↔a*log (Fintype.card V)≤log #((insert 1 S)^W):=by
 rw[←pw,bm,le_div_iff₀ h]
lemma oV{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{W:ℕ}:
  b3.dZ S W↔∀g∈alternatingGroup V,g∈(insert 1 S)^W:=by
 rw[←pw];rfl
end Br
end aa
end
section
namespace aa
section
namespace ag.d2
open ab Module aR
noncomputable section
variable{J E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{A:ak J E}{w:List J}{n P m:ℕ}{L:List (bS J P)}{Q:Submodule ℝ E}(s:d2 A w n P m)(q:jX A w m L Q)
include q
lemma gD:(L.length:ℝ)*(P:ℝ)^5≤(P:ℝ)^6:=by
 exact(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q.cv)
  (by positivity:0≤(P:ℝ)^5)).trans_eq (pow_succ' (P:ℝ) 5).symm
include s
lemma gE:
  ‖bC (bb A w m) (bg A w m) L‖ ≤(P:ℝ)^6:=
 (iE s.d9 s.ps L).trans (gD q)
lemma l8(i:bS J P)(hi:i.val.length≤L.length):
  let c:=bC (bb A w m) (bg A w m) L
  ‖bg A w m i+bb A w m i c-c‖ ≤cN P:=by
 exact(l5 s.d9 s.ps (by positivity) (aR.a2 s.aO 1600).le
  i (s.sJ i) (s.fa i) (s.tT i) (s.l3 i)
  L (gD q) q.cz (q.r3 i hi)).trans (nm s.aO q.cv)
lemma nA(a:J)(i:bS J P)(hi:i∈L):
  let c:=bC (bb A w m) (bg A w m) L
  let y:=A.aB a+A.ao a c
  ‖bg A w m i+bb A w m i y-y‖ ≤cC P 700+cN P:=by
 let c:=bC (bb A w m) (bg A w m) L
 have hd:(A.jv a::i.val).length≤L.length:=q.pv i hi
 let j:bS J P:=⟨A.jv a::i.val,hd.trans q.cv⟩
 have hn:0<n:=(by decide:0<2).trans_le s.aA
 have h:=g1 A hn s.ep (gC A w i) (gC A w j) a
  (eE A w i.val a) s.pos (s.k6 i).1 (s.k6 j).1 c
 refine(norm_sub_le_norm_sub_add_norm_sub _
  (A.aB a+A.ao a (bg A w m j+bb A w m j c)) _).trans
  (add_le_add (h.trans (a8 s.aO)) ?_)
 rw[add_sub_add_left_eq_sub,aZ]
 exact s.l8 q j hd
lemma qV(a:J):
  let c:=bC (bb A w m) (bg A w m) L
  ‖(A.aB a + A.ao a c - c) - Q.starProjection (A.aB a + A.ao a c - c)‖ ≤
    cC P 16:=by
 let c:=bC (bb A w m) (bg A w m) L
 let y:=A.aB a+A.ao a c
 have hb: ‖y‖ ≤(P:ℝ)^7:=by
  refine(norm_add_le _ _).trans (le_trans ?_ (np s.aO))
  rw[LinearIsometryEquiv.norm_map]
  exact add_le_add (s.dX a) (s.gE q)
 have hx:=l1 s.d9 L y (fun i hi=>s.nA q a i hi)
 have hc:=(q.cz y).trans (mul_le_mul_of_nonneg_left hb (aR.a2 s.aO _).le)
 exact(g4 _ y c hx hc).trans (l0 s.aO q.cv)
end
end ag.d2
end
section
namespace ag
open ab Module
lemma qW{J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]{n P:ℕ}
  (A:ak J E)(hp:100≤P)(hn:2≤n)(q8:n≤P)
  (hr:finrank ℝ E≤P)(hj:∀a, ‖A.aB a‖ ≤(P:ℝ))
  (hP:A.aJ ((P^4)^10) n (bn (P^4)))
  (hR:∀u v:List J,u.length≤4*P→v.length≤4*P→
    aQ (A.au u) 1≤1/10→aQ (A.au v) 1≤1/10→
    aQ (A.au u*A.au v) (A.au v*A.au u)≤1/(P:ℝ)^1700)
  (w:List J)(hw:w.length≤2*P)(sm:bG n≤aQ (A.au w) 1)
  (tf:aQ (A.au w) 1≤1/10){m:ℕ}(hm:1≤ m)(cX:m≤n^2)
  (wS:aQ (A.au w^m) 1≤1/(P:ℝ)^1700):
  ∃(Q:Submodule ℝ E) (c:E),finrank ℝ Q<finrank ℝ E∧ ‖c‖ ≤(P:ℝ)^10∧
   (∀a x, ‖Q.starProjection (A.ao a x)-A.ao a (Q.starProjection x)‖ ≤
      1/(P:ℝ)^1202* ‖x‖)∧
   ∀a, ‖(A.aB a+A.ao a c-c) -
      Q.starProjection (A.aB a+A.ao a c-c)‖ ≤1/(P:ℝ)^16:=by
 have s:d2 A w n P m:=⟨hp,hn,q8,hj,hP,hR,hw,sm,tf,hm,cX,wS⟩
 obtain⟨L,Q,q⟩:=s.oG hr
 exact⟨Q,bC (bb A w m) (bg A w m) L,q.jY,
  (s.gE q).trans (pow_le_pow_right₀ (aR.one hp) (by decide)),
  s.i0 q,s.qV q⟩
lemma gF:aF.jT:=@qW
end ag
end
end aa
namespace aa
namespace aF
open ab Real
noncomputable section
variable{J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
structure r4(A:ak J E)(U:Submodule ℝ E)(B:ak J U)(δ:ℝ):Prop where
 a0:0≤δ
 aB:∀a,B.aB a=U.orthogonalProjectionOnto (A.aB a)
 qE:∀a x, ‖B.ao a (U.orthogonalProjectionOnto x) -
  U.orthogonalProjectionOnto (A.ao a x)‖ ≤δ* ‖x‖
 up:∀a (x:U), ‖(B.ao a x).val-A.ao a x.val‖ ≤δ* ‖x‖
 tZ:∀a (x:U), ‖B.ao a x -
  U.orthogonalProjectionOnto (A.ao a x.val)‖ ≤δ^2* ‖x‖
namespace r4
variable{A:ak J E}{U:Submodule ℝ E}{B:ak J U}{δ u:ℝ}(c:r4 A U B δ)
include c
lemma pW(v:List J)(x:U):
  ‖(B.au v x).val-A.au v x.val‖ ≤(v.length:ℝ)*δ*‖x‖ :=by
 induction v with
 | nil=>simp[ak.au,ck]
 | cons a v ih=>
  rw[show A.au (a::v)=A.ao a*A.au v by simp[ak.au],
   show B.au (a::v)=B.ao a*B.au v by simp[ak.au],
   ba,ba,List.length_cons,Nat.cast_succ]
  have ht:=dist_triangle (B.ao a (B.au v x)).val
   (A.ao a (B.au v x).val) (A.ao a (A.au v x.val))
  simp only[dist_eq_norm,aZ]at ht
  have h:=c.up a (B.au v x)
  rw[LinearIsometryEquiv.norm_map]at h
  linarith only[ht,ih,h]
lemma g6(a:J)(x:E)(y:U):
  ‖B.ao a (U.orthogonalProjectionOnto x)-U.orthogonalProjectionOnto (A.ao a x)‖ ≤
   δ^2* ‖y‖ +δ* ‖x-y.val‖ :=by
 let e:=fun t=>B.ao a (U.orthogonalProjectionOnto t)-U.orthogonalProjectionOnto (A.ao a t)
 have h:e x=e y.val+e (x-y.val):=by
  simp only[e,map_sub]
  abel
 change ‖e x‖ ≤_
 rw[h]
 refine(norm_add_le _ _).trans (add_le_add ?_ (c.qE a _))
 unfold e
 rw[U.orthogonalProjectionOnto_mem_subspace_eq_self y]
 exact c.tZ a y
lemma j0(v:List J)(x:U):
  ‖B.au v x-U.orthogonalProjectionOnto (A.au v x.val)‖ ≤(v.length:ℝ)^2*δ^2*‖x‖ :=by
 induction v with
 | nil=>simp[ak.au,ck]
 | cons a v ih=>
  rw[show A.au (a::v)=A.ao a*A.au v by simp[ak.au],
   show B.au (a::v)=B.ao a*B.au v by simp[ak.au],
   ba,ba,List.length_cons,Nat.cast_succ]
  have ht:=dist_triangle (B.ao a (B.au v x))
   (B.ao a (U.orthogonalProjectionOnto (A.au v x.val)))
   (U.orthogonalProjectionOnto (A.ao a (A.au v x.val)))
  simp only[dist_eq_norm,aZ]at ht
  have h:=c.g6 a (A.au v x.val) (B.au v x)
  rw[LinearIsometryEquiv.norm_map,norm_sub_rev (A.au v x.val)]at h
  have hl:=mul_le_mul_of_nonneg_left (c.pW v x) c.a0
  have hn:0≤(v.length:ℝ)*δ^2*‖x‖ :=by positivity
  linarith only[ht,ih,h,hl,hn]
lemma gG(hu:0≤u)(hj:∀a, ‖A.aB a‖ ≤u)(v:List J):
  ‖B.al v-U.orthogonalProjectionOnto (A.al v)‖ ≤(v.length:ℝ)^2*δ*u:=by
 have he:=c.a0
 induction v with
 | nil=>simp[ak.al]
 | cons a v ih=>
  rw[ak.al,ak.al,c.aB,map_add,add_sub_add_left_eq_sub,
   List.length_cons,Nat.cast_succ]
  have ht:=dist_triangle (B.ao a (B.al v))
   (B.ao a (U.orthogonalProjectionOnto (A.al v)))
   (U.orthogonalProjectionOnto (A.ao a (A.al v)))
  simp only[dist_eq_norm,aZ]at ht
  have h:=(c.qE a (A.al v)).trans (mul_le_mul_of_nonneg_left (A.eY hj v) he)
  have hn:0≤(v.length:ℝ)*δ*u:=by positivity
  linarith only[ht,ih,h,hn,mul_nonneg he hu]
end r4
end
end aF
end aa
namespace aa
namespace aF
open ab Module
open scoped RealInnerProductSpace
noncomputable section
variable{J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{ε δ:ℝ}
lemma fW(Q:Submodule ℝ E)(x:E):
  ‖x‖^2= ‖Q.orthogonalProjectionOnto x‖^2+ ‖x-Q.starProjection x‖^2:=by
 have he:x-Q.starProjection x=Qᗮ.starProjection x:=by
  rw[sub_eq_iff_eq_add,add_comm,Q.starProjection_add_starProjection_orthogonal]
 rw[he]
 exact Q.norm_sq_eq_add_norm_sq_projection x
namespace ir
def b2(Q:Submodule ℝ E)(V:ca E):Q→ₗ[ℝ] Q:=
 Q.orthogonalProjectionOnto.toLinearMap.comp (V.toLinearEquiv.toLinearMap.comp Q.subtype)
lemma fb(Q:Submodule ℝ E)(V:ca E)(x y:Q):
  ⟪b2 Q V x,y⟫= ⟪x,b2 Q V⁻¹ y⟫:=by
 change ⟪Q.orthogonalProjectionOnto (V x.val),y⟫=
  ⟪x,Q.orthogonalProjectionOnto (V⁻¹ y.val)⟫
 rw[Q.inner_orthogonalProjectionOnto_eq_of_mem_right,
  Q.inner_orthogonalProjectionOnto_eq_of_mem_left,←V.inner_map_map x.val (V⁻¹ y.val),
  ←ba,mul_inv_cancel,ck]
lemma fD(Q:Submodule ℝ E)(V:ca E)(x:Q):
  ‖b2 Q V x‖ ≤ ‖x‖ :=
 (Q.norm_orthogonalProjectionOnto_apply_le (V x.val)).trans_eq (V.norm_map _)
lemma g7(Q:Submodule ℝ E)(V:ca E)
  (hc:∀x, ‖Q.starProjection (V x)-V (Q.starProjection x)‖ ≤ε* ‖x‖)
  (x:Q):(1-ε^2)*‖x‖ ≤ ‖b2 Q V x‖ :=by
 by_cases hx:x=0
 ·simp[hx]
 have eJ:=norm_pos_iff.mpr hx
 apply le_of_mul_le_mul_right _ eJ
 have h:=hc x.val
 rw[Q.starProjection_eq_self_iff.mpr x.property,norm_sub_rev]at h
 have an:=pow_le_pow_left₀ (norm_nonneg _) h 2
 rw[mul_pow]at an
 have hp:=fW Q (V x.val)
 rw[V.norm_map]at hp
 have bc:=mul_le_mul_of_nonneg_left (fD Q V x) (norm_nonneg (b2 Q V x))
 change(1-ε^2)*‖x.val‖*‖x.val‖ ≤ ‖Q.orthogonalProjectionOnto (V x.val)‖*‖x.val‖
 change ‖Q.orthogonalProjectionOnto (V x.val)‖*‖Q.orthogonalProjectionOnto (V x.val)‖ ≤
  ‖Q.orthogonalProjectionOnto (V x.val)‖*‖x.val‖ at bc
 linarith only[hp,an,bc]
lemma sL(Q:Submodule ℝ E)(V:ca E)(R:ca Q)
  (hc:∀x, ‖Q.starProjection (V x)-V (Q.starProjection x)‖ ≤ε* ‖x‖)
  (hr:∀x, ‖R x-b2 Q V x‖ ≤ε^2*‖x‖)(x:Q):
  ‖(R x).val-V x.val‖ ≤(ε^2+ε)*‖x‖ :=by
 have hs:=hc x.val
 rw[Q.starProjection_eq_self_iff.mpr x.property]at hs
 rw[add_mul]
 exact(norm_sub_le_norm_sub_add_norm_sub _ (Q.starProjection (V x.val)) _).trans
  (add_le_add (hr x) hs)
lemma qX(Q:Submodule ℝ E)(V:ca E)(R:ca Q)
  (hc:∀x, ‖Q.starProjection (V x)-V (Q.starProjection x)‖ ≤ε* ‖x‖)
  (hr:∀x, ‖R x-b2 Q V x‖ ≤ε^2*‖x‖)(x:E):
  ‖R (Q.orthogonalProjectionOnto x)-Q.orthogonalProjectionOnto (V x)‖ ≤
   (ε^2+ε)*‖x‖ :=by
 let y:=Q.orthogonalProjectionOnto x
 have h:=Q.norm_orthogonalProjectionOnto_apply_le (Q.starProjection (V x)-V (Q.starProjection x))
 have he:Q.orthogonalProjectionOnto (Q.starProjection (V x))=Q.orthogonalProjectionOnto (V x):=
  Q.orthogonalProjectionOnto_mem_subspace_eq_self (Q.orthogonalProjectionOnto (V x))
 have hs:=h.trans (hc x)
 rw[map_sub,he,norm_sub_rev]at hs
 rw[add_mul]
 refine(norm_sub_le_norm_sub_add_norm_sub _ (b2 Q V y) _).trans (add_le_add ?_ hs)
 exact(hr _).trans (mul_le_mul_of_nonneg_left (Q.norm_orthogonalProjectionOnto_apply_le x)
  (sq_nonneg _))
lemma nB(A:ak J E)(Q:Submodule ℝ E)
  (he:0≤ε)(eP:ε<1)(hd:2*ε≤δ)
  (hc:∀a x, ‖Q.starProjection (A.ao a x)-A.ao a (Q.starProjection x)‖ ≤
    ε* ‖x‖):
  ∃B:ak J Q,r4 A Q B δ:=by
 have hl:=mul_le_of_le_one_right he eP.le
 have hq:ε^2<1:=by linarith only[eP,hl]
 have iQ:ε≤δ:=by linarith only[he,hd]
 have hs:ε^2+ε≤δ:=by linarith only[hl,hd]
 choose R hR hB using fun a=>kx (b2 Q (A.ao a))
  (sq_nonneg ε) hq (g7 _ _ (hc a)) (fD _ _)
 have inv (a:J):R (A.jv a)=(R a)⁻¹:=by
  have hr:=hR (A.jv a)
  rw[A.lv]at hr
  exact pM (fb Q (A.ao a)) (hR a) hr
 let B:ak J Q:=⟨R,fun a=>Q.orthogonalProjectionOnto (A.aB a),A.jv,inv⟩
 refine⟨B,he.trans iQ,fun _=>rfl,?_,?_,?_⟩
 ·intro a x
  exact(qX _ _ _ (hc a) (hB a) x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
 ·intro a x
  exact(sL _ _ _ (hc a) (hB a) x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
 ·intro a x
  exact(hB a x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he iQ _) (norm_nonneg _))
end ir
end
end aF
end aa
namespace aa
namespace aF
open ab Finset Module Real
open scoped RealInnerProductSpace
noncomputable section
variable{J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
def aH(Q:Submodule ℝ E)(c:E):=c-Q.starProjection c
lemma fc(Q:Submodule ℝ E)(c:E): ‖aH Q c‖ ≤ ‖c‖ :=by
 unfold aH
 apply le_of_sq_le_sq _ (norm_nonneg _)
 exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (fW Q c).symm.le
lemma i1(Q:Submodule ℝ E)(c v:E):
  ⟪aH Q c,aH Q v⟫= ⟪aH Q c,v⟫:=by
 have hz:Q.starProjection (aH Q c)=0:=by
  rw[aH,map_sub,Q.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem c),sub_self]
 change ⟪aH Q c,v-Q.starProjection v⟫=_
 rw[inner_sub_right,←Q.inner_starProjection_left_eq_right,hz,inner_zero_left,sub_zero]
lemma g8(Q:Submodule ℝ E)(c v:E)(V:ca E)
  {ε δ:ℝ}
  (hc: ‖Q.starProjection (V c)-V (Q.starProjection c)‖ ≤ε)
  (hv: ‖aH Q (v+V c-c)‖ ≤δ):
  ‖aH Q v-aH Q c‖ ≤ ‖aH Q c‖ +(δ+ε):=by
 have he:aH Q v-aH Q c=
   -(V (aH Q c)) + (aH Q (v+V c-c) +
     (Q.starProjection (V c)-V (Q.starProjection c))):=by
  simp only[aH,map_add,map_sub]
  abel
 rw[he]
 refine(norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add hv hc)))
 rw[norm_neg,V.norm_map]
lemma oW(Q:Submodule ℝ E)(c v:E){δ M:ℝ}
  (iQ:0≤δ)(hc: ‖c‖ ≤M)
  (hv: ‖aH Q v-aH Q c‖ ≤ ‖aH Q c‖ +δ):
  ‖v‖^2≤ ‖Q.orthogonalProjectionOnto v‖^2+2* ⟪aH Q c,v⟫+(2*M*δ+δ^2):=by
 have h:=pow_le_pow_left₀ (norm_nonneg _) hv 2
 rw[norm_sub_rev,norm_sub_sq_real,i1]at h
 have hm:=mul_le_mul_of_nonneg_right ((fc Q c).trans hc) iQ
 have hs: ‖v‖^2= ‖Q.orthogonalProjectionOnto v‖^2+ ‖aH Q v‖^2:=fW Q v
 linarith only[hs,h,hm]
variable[Fintype J]
lemma nC (Q:Submodule ℝ E)(c:E)(v:J→E)(w:J→ℝ)
  {δ M μ:ℝ}(iQ:0≤δ)(hc: ‖c‖ ≤M)(hw:∀i,0≤w i)(ht:∑i,w i=1)
  (hm: ‖∑i,w i•v i‖ ≤μ)
  (hv:∀i, ‖aH Q (v i)-aH Q c‖ ≤ ‖aH Q c‖ +δ):
  (∑i,w i* ‖v i‖^2)≤(∑i,w i* ‖Q.orthogonalProjectionOnto (v i)‖^2)+
    (2*M*μ+2*M*δ+δ^2):=by
 have he (i:J):w i* ‖v i‖^2≤w i* ‖Q.orthogonalProjectionOnto (v i)‖^2+
   2* ⟪aH Q c,w i•v i⟫+w i*(2*M*δ+δ^2):=by
  refine(mul_le_mul_of_nonneg_left (oW Q c (v i) iQ hc (hv i)) (hw i)).trans_eq ?_
  rw[real_inner_smul_right]
  ring
 have h:=sum_le_sum (s:=univ) (fun i _=>he i)
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,←inner_sum,←sum_mul,ht,one_mul]at h
 have ha:=(le_abs_self ⟪aH Q c,∑i,w i•v i⟫).trans
  ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((fc Q c).trans hc) hm (norm_nonneg _) ((norm_nonneg _).trans hc)))
 linarith only[h,ha]
end
end aF
end aa
namespace aa
namespace aF
open ab Module Real Finset
open scoped RealInnerProductSpace
variable{J E:Type}[Fintype J][NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{A:ak J E}{U:Submodule ℝ E}{B:ak J U}{w:J→ℝ}{n P d:ℕ}{u h:ℝ}
omit [Fintype J]in
lemma r4.fe{δ q:ℝ}(c:r4 A U B δ)
  (v:List J)(hq:aQ (A.au v) 1≤q):
  aQ (B.au v) 1≤(v.length:ℝ)^2*δ^2+q:=by
 have eQ:=(aU _ _).trans hq
 refine gS (by positivity) fun x=> ?_
 rw[ck,add_mul]
 have ha:=dist_triangle (B.au v x) (U.orthogonalProjectionOnto (A.au v x.val)) x
 simp only[dist_eq_norm]at ha
 refine ha.trans (add_le_add (c.j0 v x) ?_)
 have hb:=(U.norm_orthogonalProjectionOnto_apply_le (A.au v x.val-x.val)).trans
  ((cj (A.au v) 1 x.val).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
 rw[map_sub,U.orthogonalProjectionOnto_mem_subspace_eq_self x]at hb
 exact hb
end aF
end aa
namespace aa
namespace aF
open ab Real Module
variable{n P:ℕ}{x h:ℝ}
lemma gH(hp:100≤x):
  1/x^1202<1∧2*(1/x^1202)≤1/x^1200∧
  1/x^1202*x^10≤1/x^16:=by
 have aj:1≤x:=by linarith only[hp]
 have aP:=zero_lt_one.trans_le aj
 refine⟨(div_lt_one (by positivity:0<x^1202)).mpr
  ((by linarith only[hp]:1<x).trans_le (le_self_pow₀ aj (by decide))),?_,?_⟩
 ·rw[←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have an:2≤x^2:=le_trans (by linarith only[hp]:2≤x) (le_self_pow₀ aj (by decide))
  exact(mul_le_mul_of_nonneg_right an (by positivity)).trans_eq (by rw[←pow_add])
 ·rw[div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
   ←pow_add]
  exact pow_le_pow_right₀ aj (by decide)
lemma l9(hp:100≤x)(hh:1/x≤h):
  2*x^10*(1/x^16)+2*x^10*(1/x^16+1/x^16)+(1/x^16+1/x^16)^2≤h/10:=by
 have aj:1≤x:=by linarith only[hp]
 have aP:=zero_lt_one.trans_le aj
 have hb:1/x^16≤x^10:=((div_le_one (by positivity:0<x^16)).mpr
  (one_le_pow₀ aj)).trans (one_le_pow₀ aj)
 have he:10*x^10*(1/x^16)≤1/x/10:=by
  rw[←mul_div_assoc,mul_one,show 1/x/10=1/(x*10) by ring]
  rw[div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have ht:=hp.trans (le_self_pow₀ aj (by decide:5≠0))
  linarith only[mul_le_mul_of_nonneg_right ht (by positivity:0≤x^11)]
 linarith only[he,hh,mul_le_mul_of_nonneg_right hb (by positivity:0≤1/x^16)]
end aF
end aa
end
section
namespace aa
section
namespace aI
open ab aF Module Real Finset ag
noncomputable section
structure b4{J E:Type}[Fintype J][NormedAddCommGroup E]
  [InnerProductSpace ℝ E][FiniteDimensional ℝ E]
  (A:ak J E)(w:J→ℝ)(n P d:ℕ)(u h:ℝ):Prop where
 jY:finrank ℝ E≤d
 nn:∀a,0≤w a
 aT:∑a,w a=1
 dX:∀a, ‖A.aB a‖ ≤u
 pX: ‖∑a,w a•A.aB a‖ ≤e9 P 20 (finrank ℝ E)
 dx:2/5*((d:ℝ)*(h/2))+(finrank ℝ E:ℝ)*h/10≤∑a,w a* ‖A.aB a‖^2
 c6:∀a, ‖A.aB a‖ ≤5
 ep:∀v:List J,v.length≤(P^10)^10→
  ∃m:ℕ,1≤ m∧m≤n^2∧
   aQ (A.au v^m) 1≤e9 P 1850 (finrank ℝ E)∧
   ‖A.al (ai v m)‖ ≤e9 P 800 (finrank ℝ E)
variable{J E:Type}[Fintype J][NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{A:ak J E}{w:J→ℝ}{U:Submodule ℝ E}{B:ak J U}{n P d:ℕ}{u h:ℝ}
lemma b4.j1(s:b4 A w n P d u h)(hp:100≤P):
  A.aJ ((P^4)^10) n (bn (P^4)):=by
 have c5:(2:ℝ)≤P:=by exact_mod_cast(show 2≤P by omega)
 have dH:(P^4)^10≤(P^10)^10:=
  Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _
 have he:bn (P^4)=1/(P:ℝ)^800:=by rw[bn,Nat.cast_pow,←pow_mul]
 intro v hv
 obtain⟨m,hm,cX,hg,ht⟩:=s.ep v (hv.trans dH)
 rw[he]
 exact⟨m,hm,cX,hg.trans (dn c5 (by decide)),ht.trans (dn c5 (by decide))⟩
lemma b4.j2(s:b4 A w n P d u h)(hp:100≤P):
  (g5 A).aJ ((P^9)^10) n (bn (P^9)):=by
 have c5:(2:ℝ)≤P:=by exact_mod_cast(show 2≤P by omega)
 have dH:(P^9)^10≤(P^10)^10:=
  Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _
 intro v hv
 obtain⟨m,hm,cX,hg,_⟩:=s.ep v (hv.trans dH)
 refine⟨m,hm,cX,?_,by rw[jZ,norm_zero];exact bZ _⟩
 rw[bn,Nat.cast_pow,←pow_mul]
 exact hg.trans (dn c5 (by decide))
lemma b4.pY(s:b4 A w n P d u h)(hp:100≤P)
  (hn:2≤n)(q8:n≤P)(v z:List J)(hv:v.length≤4*P)(hz:z.length≤4*P)
  (hx:aQ (A.au v) 1≤1/10)(hy:aQ (A.au z) 1≤1/10):
  aQ (A.au v*A.au z) (A.au z*A.au v)≤1/(P:ℝ)^1700:=by
 have c5:(2:ℝ)≤P:=by exact_mod_cast(show 2≤P by omega)
 have aj:(1:ℝ)≤P:=by linarith only[c5]
 have ix:1≤P:=by omega
 have hb:n≤P^9:=q8.trans (le_self_pow₀ ix (by decide))
 have dH:4*P≤2*(P^9)^3:=by
  have an:=Nat.mul_le_mul_right P (show 4≤P by omega)
  rw[←pow_mul]
  exact an.trans ((sq P).symm.le.trans ((Nat.pow_le_pow_right ix (by decide)).trans
   (Nat.le_mul_of_pos_left _ (by decide))))
 have hc:=(g5 A).di hn hb (s.j2 hp) v z
  (hv.trans dH) (hz.trans dH) hx hy
 rw[d6,Nat.cast_pow,←pow_mul]at hc
 refine hc.trans ?_
 rw[div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 refine(mul_le_mul_of_nonneg_right c5 (by positivity:0≤(P:ℝ)^1700)).trans ?_
 rw[←pow_succ']
 exact pow_le_pow_right₀ aj (by decide)
lemma b4.t3(s:b4 A w n P d u h)(uY:jT)(b:c0 n P u)
  (hl:0<log n)(hh:1/log n≤h)(hd:(d:ℝ)≤2/h)(hm:lY A n P):
  ∃(Q:Submodule ℝ E) (c:E),finrank ℝ Q<finrank ℝ E∧ ‖c‖ ≤(P:ℝ)^10∧
   (∀a x, ‖Q.starProjection (A.ao a x)-A.ao a (Q.starProjection x)‖ ≤
      1/(P:ℝ)^1202* ‖x‖)∧
   ∀a, ‖(A.aB a+A.ao a c-c) -
      Q.starProjection (A.aB a+A.ao a c-c)‖ ≤1/(P:ℝ)^16:=by
 have hp:=b.aA.trans b.hD
 have hn:=(by decide:2≤100).trans b.aA
 have c5:(2:ℝ)≤P:=by exact_mod_cast hn.trans b.hD
 have fM:d≤P:=by
  have dU:=(one_div_pos.mpr hl).trans_le hh
  apply Nat.cast_le (α:=ℝ) |>.mp
  have ht:2≤h*u:=by
   have hf:=iF (d:=1) b hl hh le_rfl
   rw[Nat.cast_one,one_mul]at hf
   linarith only[hf]
  exact hd.trans ((div_le_iff₀ dU).mpr (by
   linarith only[ht,mul_le_mul_of_nonneg_left b.c8 dU.le]))
 obtain⟨v,hv,sm,tf⟩:=hm
 have oQ:2*P≤(P^10)^10:=by
  rw[←pow_mul]
  exact(Nat.mul_le_mul_right _ (hn.trans b.hD)).trans
   ((sq P).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
 obtain⟨m,hm,cX,hg,_⟩:=s.ep v (hv.trans oQ)
 exact uY A hp hn b.hD (s.jY.trans fM) (fun a=>(s.dX a).trans b.c8)
  (s.j1 hp) (s.pY hp hn b.hD) v hv sm tf hm cX
  (hg.trans (dn c5 (by decide)))
lemma b4.reduce(s:b4 A w n P d u h)(b:c0 n P u)
  (hl:0<log n)(hh:1/log n≤h)(hd:(d:ℝ)≤2/h)
  (ht:finrank ℝ U<finrank ℝ E)(c:r4 A U B (1/(P:ℝ)^1200))
  (hv:(∑a,w a* ‖A.aB a‖^2)≤(∑a,w a* ‖B.aB a‖^2)+h/10):
  b4 B w n P d u h:=by
 have hp:(2:ℝ)≤P:=by linarith only[b.bR]
 have aP:=(one_div_pos.mpr hl).trans_le hh
 have hr:(2:ℝ)^(finrank ℝ E)≤(P:ℝ)^2:=by
  have hn:(0:ℝ)<n:=Nat.cast_pos.mpr ((by decide:0<100).trans_le b.aA)
  exact(pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) s.jY).trans
   ((iB hn hh hl hd).trans (pow_le_pow_left₀ hn.le (Nat.cast_le.mpr b.hD) _))
 refine⟨ht.le.trans s.jY,s.nn,s.aT,?_,?_,?_,?_,?_⟩
 ·intro a
  rw[c.aB]
  exact(U.norm_orthogonalProjectionOnto_apply_le _).trans (s.dX _)
 ·have hm:=(U.norm_orthogonalProjectionOnto_apply_le
    (∑a,w a•A.aB a)).trans s.pX
  simp only[c.aB,←map_smul,←map_sum]
  exact hm.trans ((le_add_of_nonneg_right (by unfold e9;positivity)).trans
   (de hp ht))
 ·have ha:(finrank ℝ U:ℝ)+1≤(finrank ℝ E:ℝ):=by exact_mod_cast ht
  linarith only[mul_le_mul_of_nonneg_right ha aP.le,s.dx,hv]
 ·intro a
  rw[c.aB]
  exact(U.norm_orthogonalProjectionOnto_apply_le _).trans (s.c6 _)
 ·intro v dH
  obtain⟨m,hm,cX,hg,hy⟩:=s.ep v dH
  have t4:(ai v m).length≤P^102:=by
   rw[bt]
   exact iD b.hD cX dH
  obtain⟨nZ,dg⟩:=iC hp hr b.c8 t4
  have he (C:ak J E):C.au (ai v m)=C.au v^m:=aX C.ao v m
  rw[←he]at hg
  refine⟨m,hm,cX,?_,?_⟩
  ·rw[show B.au v^m=B.au (ai v m)from(aX B.ao v m).symm]
   exact(c.fe _ hg).trans
    ((add_le_add nZ le_rfl).trans (de hp ht))
  ·have dU:=(c.gG b.pos.le s.dX (ai v m)).trans dg
   have uZ:=(U.norm_orthogonalProjectionOnto_apply_le _).trans hy
   exact(norm_le_norm_sub_add _ _).trans ((add_le_add dU uZ).trans (de hp ht))
lemma b4.pZ(s:b4 A w n P d u h)
  (hp:(2:ℝ)≤P)(u0:¬lY A n P):bL A P (bn P):=by
 have aj:1≤P:=by exact_mod_cast(le_trans (by norm_num:(1:ℝ)≤2) hp)
 have an:2≤P:=by exact_mod_cast hp
 have dH:2*P≤(P^10)^10:=by
  rw[←pow_mul]
  exact(Nat.mul_le_mul_right _ an).trans
   ((sq P).symm.le.trans (Nat.pow_le_pow_right aj (by decide)))
 have hb:A.aJ ((P^10)^10) n (1/(P:ℝ)^800):=by
  intro v hv
  obtain⟨m,hm,cX,hg,ht⟩:=s.ep v hv
  exact⟨m,hm,cX,hg.trans (dn hp (by decide)),ht.trans (dn hp (by decide))⟩
 intro v hv hg
 have hc:aQ (A.au v) 1<bG n:=lt_of_not_ge fun hx=>u0 ⟨v,hv,hx,hg⟩
 obtain⟨ha,ht⟩:=A.a4 hb (hv.trans dH) hc
 refine(add_le_add ha ht).trans ?_
 rw[←add_mul,bn,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
  one_mul]
 have h4:2+2≤(P:ℝ)^2:=(by norm_num:(2:ℝ)+2≤2^2).trans
  (pow_le_pow_left₀ (by norm_num) hp _)
 refine(mul_le_mul_of_nonneg_right h4 (by positivity:0≤(P:ℝ)^200)).trans ?_
 rw[←pow_add]
 exact pow_le_pow_right₀ (by linarith only[hp]) (by decide)
lemma b4.bu(s:b4 A w n P d u h)(b:c0 n P u)
  (hl:0<log n)(hh:1/log n≤h)(hd:(d:ℝ)≤2/h)(hm:lY A n P):
  ∃U:Submodule ℝ E,finrank ℝ U<finrank ℝ E∧
   ∃B:ak J U,b4 B w n P d u h:=by
 have uY:jT:=ag.gF
 obtain⟨Q,c,hr,hc,hp,f6⟩:=s.t3 uY b hl hh hd hm
 have c5:=b.bR
 have hP:=b.gb
 obtain⟨q7,iQ,wT⟩:=gH c5
 obtain⟨B,C⟩:=ir.nB A Q (by positivity) q7 iQ hp
 refine⟨Q,hr,B,s.reduce b hl hh hd hr C ?_⟩
 have aP:1/(P:ℝ)≤h:=by
  have hn:0<(n:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) b.aA)
  refine(one_div_le_one_div_of_le hl ?_).trans hh
  exact(log_le_sub_one_of_pos hn).trans ((sub_le_self _ zero_le_one).trans
   (Nat.cast_le.mpr b.hD))
 have wU:=s.pX.trans (dn (by linarith only[c5]) (by decide:16≤20))
 have ha (a:J): ‖aH Q (A.aB a)-aH Q c‖ ≤
   ‖aH Q c‖ +(1/(P:ℝ)^16+1/(P:ℝ)^16):=by
  have hv:=(hp a c).trans ((mul_le_mul_of_nonneg_left hc
   (by positivity:0≤1/(P:ℝ)^1202)).trans wT)
  exact g8 Q c (A.aB a) (A.ao a) hv (f6 a)
 have u1:=nC Q c A.aB w (by positivity) hc s.nn s.aT wU ha
 simp only[C.aB]
 exact u1.trans (add_le_add le_rfl (l9 c5 aP))
lemma b4.f8{E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]{A:ak J E}(s:b4 A w n P d u h)(b:c0 n P u)
  (hl:0<log n)(hh:1/log n≤h)(hd:(d:ℝ)≤2/h)
  (Z:Prop)
  (ma:∀{F:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (B:ak J F),b4 B w n P d u h→
    bL B P (bn P)→Z):Z:=by
 by_cases hm:lY A n P
 ·obtain⟨U,hr,B,s'⟩:=s.bu b hl hh hd hm
  exact b4.f8 s' b hl hh hd Z ma
 exact ma A s (s.pZ (by linarith only[b.bR]) hm)
termination_by finrank ℝ E
decreasing_by exact hr
end
end aI
end
section
namespace aI
open ab Real Finset da aE
open scoped RealInnerProductSpace
noncomputable section
variable{J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E](A:ak J E)(N:ℕ)
def c9(u:List J)(a:J):List J:=
 if ‖A.al u‖ <N then u++[a]else u
def ea:∀j:ℕ,(Fin j→J)→List J
 | 0,_=>[]
 | j+1,q=>c9 A N (ea j (fun i=>q i.castSucc)) (q (Fin.last j))
lemma ff{j:ℕ}(q:Fin j→J)(a:J):
  ea A N (j+1) (a3 q a)=c9 A N (ea A N j q) a:=by
 rw[ea]
 simp only[a3,Fin.snoc_castSucc,Fin.snoc_last]
lemma d3(u:List J)(a:J):
  A.al (c9 A N u a)=
   A.al u+if ‖A.al u‖ <N then A.au u (A.aB a)else 0:=by
 unfold c9
 split
 ·rw[ak.a7,ak.al,ak.al,map_zero,add_zero]
 ·rw[add_zero]
lemma p0(hb:∀a, ‖A.aB a‖ ≤N)(j:ℕ)(q:Fin j→J):
  (ea A N j q).length≤j∧ ‖A.al (ea A N j q)‖ ≤2*N:=by
 induction j with
 | zero=>simp[ea,ak.al]
 | succ j ih=>
  obtain⟨⟨a,q⟩,rfl⟩:=(Fin.snocEquiv (fun _:Fin (j+1)=>J)).surjective q
  change(ea A N (j+1) (a3 q a)).length≤_∧
   ‖A.al (ea A N (j+1) (a3 q a))‖ ≤_
  rw[ff,d3]
  obtain⟨hl,hu⟩:=ih q
  unfold c9
  split
  ·rename_i h
   refine⟨by simp[hl],(norm_add_le _ _).trans ?_⟩
   rw[LinearIsometryEquiv.norm_map]
   linarith only[hb a,h]
  ·exact⟨by omega,by rwa[add_zero]⟩
variable[Fintype J](w:J→ℝ){ε:ℝ}
lemma fh{j:ℕ}(f:(Fin (j+1)→J)→E):
  (∑q,aK w q•f q)=
    ∑q:Fin j→J,aK w q•∑a,w a•f (a3 q a):=by
 let e:=Fin.snocEquiv (fun _:Fin (j+1)=>J)
 rw[←Equiv.sum_comp e,Fintype.sum_prod_type_right]
 refine sum_congr rfl fun q _=> ?_
 rw[smul_sum]
 refine sum_congr rfl fun a _=> ?_
 change aK w (a3 q a)•f (a3 q a)=_
 rw[dW,smul_smul]
lemma p3(hw:∀a,0≤w a)(ht:∑a,w a=1)
  (hm: ‖∑a,w a•A.aB a‖ ≤ε)(j:ℕ):
  ‖∑q,aK w q•A.al (ea A N j q)‖ ≤j*ε:=by
 induction j with
 | zero=>simp[ea,ak.al]
 | succ j ih=>
  rw[fh w (fun q=>A.al (ea A N (j+1) q)),Nat.cast_succ,add_mul,one_mul]
  simp_rw[ff,d3,smul_add,sum_add_distrib]
  simp only[←sum_smul,ht,one_smul,smul_add,sum_add_distrib]
  refine(norm_add_le _ _).trans (add_le_add ih ?_)
  refine du.ey.jq _ _ (ch w hw) (bY w ht) ?_
  intro q
  by_cases h: ‖A.al (ea A N j q)‖ <N
  ·simp only[h,↓reduceIte,←map_smul,←map_sum,LinearIsometryEquiv.norm_map]
   exact hm
  ·simp only[h,↓reduceIte,smul_zero,sum_const_zero,norm_zero]
   exact(norm_nonneg _).trans hm
lemma j3(hn:1≤N)(ht:∑a,w a=1)
  (hm: ‖∑a,w a•A.aB a‖ ≤ε)(he:2*(N:ℝ)*ε≤1)
  (hv:(∑a,w a* ‖A.aB a‖^2)=2)(u:List J):
  ‖A.al u‖^2+1- ‖A.al u‖^2/(N:ℝ)^2≤
   ∑a,w a* ‖A.al (c9 A N u a)‖^2:=by
 by_cases h: ‖A.al u‖ <N
 ·let x:=(A.au u).symm (A.al u)
  have hx: ‖x‖ ≤N:=(LinearIsometryEquiv.norm_map _ _).le.trans h.le
  have hi:-((N:ℝ)*ε)≤ ⟪x,∑a,w a•A.aB a⟫:=
   (neg_le_neg (mul_le_mul hx hm (norm_nonneg _) (Nat.cast_nonneg _))).trans
     (abs_le.mp (abs_real_inner_le_norm _ _)).1
  have ha (a:J):w a* ‖A.al (c9 A N u a)‖^2=
    w a* ‖A.al u‖^2+2*⟪x,w a•A.aB a⟫+w a* ‖A.aB a‖^2:=by
   have hj: ⟪x,A.aB a⟫= ⟪A.al u,A.au u (A.aB a)⟫:=by
    rw[←(A.au u).inner_map_map]
    simp only[x,LinearIsometryEquiv.apply_symm_apply]
   rw[d3,if_pos h,norm_add_sq_real,LinearIsometryEquiv.norm_map,
    real_inner_smul_right,hj]
   ring
  simp only[ha,sum_add_distrib,←sum_mul,←mul_sum,←inner_sum,ht,hv]
  linarith only[he,hi,show 0≤ ‖A.al u‖^2/(N:ℝ)^2 by positivity]
 ·simp only[c9,h,↓reduceIte,←sum_mul,ht,one_mul]
  have hl:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) (le_of_not_gt h) 2
  have aj:1≤(N:ℝ):=by exact_mod_cast(show 1≤N from hn)
  have hd:=(one_le_div (by positivity:0<(N:ℝ)^2)).mpr hl
  linarith only[hd]
lemma nD(hn:1≤N)(hw:∀a,0≤w a)(ht:∑a,w a=1)
  (hm: ‖∑a,w a•A.aB a‖ ≤ε)(he:2*(N:ℝ)*ε≤1)
  (hv:(∑a,w a* ‖A.aB a‖^2)=2)(j:ℕ)(hj:j≤N^2):
  (j:ℝ)/2≤∑q,aK w q* ‖A.al (ea A N j q)‖^2:=by
 induction j with
 | zero=>simp[ea,ak.al]
 | succ j ih=>
  let f:=fun q=> ‖A.al (ea A N j q)‖^2
  rw[dt w (fun q=> ‖A.al (ea A N (j+1) q)‖^2)]
  simp only[ff]
  refine le_trans ?_ (sum_le_sum (s:=univ) fun q _=>
   mul_le_mul_of_nonneg_left (j3 A N w hn ht hm he hv (ea A N j q))
    (ch w hw q))
  let e:=∑q,aK w q*f q
  simp only[mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,←mul_div_assoc,
   ←sum_div,bY w ht,Nat.cast_succ]
  change((j:ℝ)+1)/2≤e+1-e/(N:ℝ)^2
  have aj:(1:ℝ)≤N:=by exact_mod_cast hn
  have an:(j:ℝ)≤(N:ℝ)^2:=by exact_mod_cast(show j≤N^2 by omega)
  have hi:(j:ℝ)/2≤e:=ih (by omega)
  apply le_sub_iff_add_le.mpr
  rw[←le_sub_iff_add_le',div_le_iff₀ (by positivity:0<(N:ℝ)^2)]
  linarith only[mul_nonneg (sub_nonneg.mpr hi)
   (sub_nonneg.mpr (one_le_pow₀ aj (n:=2))),an]
end
end aI
end
section
namespace aI
open ab Real Finset da aE
open scoped RealInnerProductSpace
noncomputable section
def cv(r:ℕ):ℕ:=2^(100*r)
def cp(r:ℕ):=2*r/1000000000000
def df(r:ℕ):=r/1000000000000000
def av(n:ℕ):=n^1000000000000000000
def aY(n:ℕ):=n^10000000000000000
def aC (n:ℕ):=n^100000000000
def aL(n:ℕ):=n^1000000000000
structure aR(r n:ℕ):Prop where
 l2:2000000000000000≤r
 eq:n=cv r
variable{I J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]{r n:ℕ}
def eb(A:ak J E)(r n:ℕ):Prop:=
 ∃c:{v:List J//v.length≤av n}→Fin (128^(r^2)),∀u v,
  c u=c v→ ‖A.al u.val-A.al v.val‖ ≤1
structure mb[Fintype J](A:ak J E)(w:J→ℝ)(r n:ℕ):Prop where
 nn:∀a,0≤w a
 aT:∑a,w a=1
 j4:∀a, ‖A.aB a‖ ≤n
 a8: ‖∑a,w a•A.aB a‖ ≤1/(av n:ℝ)
 ei:(∑a,w a* ‖A.aB a‖^2)=2
 rL:A.aJ (av n) n (1/(av n:ℝ))
 sM:eb A r n
def aM(A:ak J E)(f:I→List J)(c:ℝ)(a:I):=c•A.al (f a)
def dF(A:ak J E)(f:I→List J)(a:I):=A.au (f a)
structure ec [Fintype I](A:ak J E)(n:ℕ)(w:I→ℝ)(f:I→List J)
  (c:ℝ):Prop where
 nn:∀i,0≤w i
 aT:∑i,w i=1
 pos:0≤c
 oX:c≤1
 db:∀i,(f i).length≤n^2
 j4:∀i, ‖aM A f c i‖ ≤4
 a8: ‖∑i,w i•aM A f c i‖ ≤1/(aY n:ℝ)^30
 ei:(∑i,w i* ‖aM A f c i‖^2)=2
lemma iG{b z:ℝ}(hb:0≤b)(hz:0<z)(h:2≤b^2*z):
  ∃c:ℝ,0≤c∧c≤b∧c^2*z=2:=by
 refine⟨√(2/z),by positivity,?_,?_⟩
 ·exact(sqrt_le_iff.mpr ⟨hb,(div_le_iff₀ hz).mpr h⟩)
 ·rw[sq_sqrt (by positivity),div_mul_cancel₀ _ hz.ne']
lemma fE[Fintype I](w:I→ℝ)(b:I→E)(c:ℝ):
  (∑i,w i* ‖c•b i‖^2)=c^2*(∑i,w i* ‖b i‖^2):=by
 rw[mul_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
 ring
lemma iH[Fintype I](w:I→ℝ)(b:I→E){c:ℝ}(hc:0≤c):
  ‖∑i,w i•c•b i‖ =c*‖∑i,w i•b i‖ :=by
 rw[show(∑i,w i•c•b i)=c•(∑i,w i•b i)from by
  rw[smul_sum]
  exact sum_congr rfl fun i _=>smul_comm _ _ _,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
lemma nE(hn:1≤n):0<(aY n:ℝ):=by
 unfold aY
 positivity
lemma cI(hn:1≤n):0<(av n:ℝ):=by
 unfold av
 positivity
lemma nF(hn:2≤n):
  2*(n:ℝ)*(1/(av n:ℝ))≤1∧
  ((n:ℝ)^2)*(1/(av n:ℝ))≤1/(aY n:ℝ)^30:=by
 have dj:(2:ℝ)≤n:=by exact_mod_cast hn
 have ng:(1:ℝ)≤n:=by linarith
 have hh:=cI (by omega:1≤n)
 have ht:=nE (by omega:1≤n)
 constructor
 ·rw[←mul_div_assoc,mul_one,div_le_iff₀ hh,one_mul,av,Nat.cast_pow]
  exact(mul_le_mul_of_nonneg_right dj (Nat.cast_nonneg _)).trans
   ((sq _).symm.le.trans (pow_le_pow_right₀ ng (by decide)))
 ·rw[←mul_div_assoc,mul_one,div_le_div_iff₀ hh (pow_pos ht 30),one_mul]
  rw[av,aY,Nat.cast_pow,Nat.cast_pow,←pow_mul,←pow_add]
  exact pow_le_pow_right₀ ng (by decide)
variable[Fintype J]{A:ak J E}{w:J→ℝ}
lemma mb.t5(l:mb A w r n)(hn:2≤n):
  ∃c,ec A n (aK w) (ea A n (n^2)) c:=by
 have dj:(2:ℝ)≤n:=by exact_mod_cast hn
 have b7:1≤n:=by omega
 let z:=∑q,aK w q* ‖A.al (ea A n (n^2) q)‖^2
 obtain⟨aj,an⟩:=nF hn
 have hl:(n:ℝ)^2/2≤z:=by
  simpa only[Nat.cast_pow]using
   (nD A n w b7 l.nn l.aT l.a8 aj l.ei (n^2) le_rfl)
 have hz:0<z:=lt_of_lt_of_le (by positivity) hl
 have hm:2≤(2/(n:ℝ))^2*z:=by
  rw[div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only[hl]
 obtain⟨c,hc,f6,he⟩:=iG (by positivity) hz hm
 have hu:=f6.trans ((div_le_one (by positivity:0<(n:ℝ))).mpr dj)
 have hb:=p0 A n l.j4 (n^2)
 refine⟨c,ch _ l.nn,bY _ l.aT,hc,hu,fun i=>(hb i).1,?_,?_,?_⟩
 ·intro i
  rw[aM,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  refine(mul_le_mul f6 (hb i).2 (norm_nonneg _) (by positivity)).trans ?_
  field_simp
  linarith
 ·unfold aM
  rw[iH _ _ hc]
  refine(mul_le_of_le_one_left (norm_nonneg _) hu).trans
   ((p3 A n w l.nn l.aT l.a8 (n^2)).trans ?_)
  rw[Nat.cast_pow]
  exact an
 ·unfold aM
  rw[fE]
  exact he
end
end aI
end
section
namespace aI
open ab Real Finset da aE
open scoped RealInnerProductSpace
noncomputable section
variable{I E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
def dI(U:I→ca E)(Y:I→E):∀j:ℕ,(Fin j→I)→E
 :=Nat.rec (motive:=fun j=>(Fin j→I)→E) (fun _=>0) fun j u2 q=>
  Y (q (Fin.last j))+U (q (Fin.last j)) (u2 (fun i=>q i.castSucc))
variable(U:I→ca E)(Y:I→E)
lemma dS{j:ℕ}(q:Fin j→I)(a:I):
  dI U Y (j+1) (a3 q a)=Y a+U a (dI U Y j q):=by
 change Y ((a3 q a) (Fin.last j))+U ((a3 q a) (Fin.last j))
  (dI U Y j (fun i=>a3 q a i.castSucc))=_
 simp only[a3,Fin.snoc_castSucc,Fin.snoc_last]
lemma oY{B:ℝ}(hb:∀i, ‖Y i‖ ≤B)(j:ℕ)(q:Fin j→I):
  ‖dI U Y j q‖ ≤j*B:=by
 induction j with
 | zero=>simp[dI]
 | succ j ih=>
  obtain⟨⟨a,q⟩,rfl⟩:=(Fin.snocEquiv (fun _:Fin (j+1)=>I)).surjective q
  change ‖dI U Y (j+1) (a3 q a)‖ ≤_
  rw[dS,Nat.cast_succ,add_mul,one_mul,add_comm ((j:ℝ)*B)]
  refine(norm_add_le _ _).trans (add_le_add (hb _) ?_)
  rw[LinearIsometryEquiv.norm_map]
  exact ih _
variable[Fintype I](w:I→ℝ)
def cb(w:I→ℝ)(f:I→E)(a:I):=f a-∑b,w b•f b
lemma fF(ht:∑i,w i=1)(f:I→E):
  ∑i,w i•cb w f i=0:=by
 simp only[cb,smul_sub,sum_sub_distrib,←sum_smul,ht,one_smul,sub_self]
lemma eH(ht:∑i,w i=1)(f:I→E)(Q:E→ₗ[ℝ] E):
  (∑i,w i* ‖Q (cb w f i)‖^2)=
    (∑i,w i* ‖Q (f i)‖^2)- ‖Q (∑i,w i•f i)‖^2:=by
 let b:=∑i,w i•f i
 have he (i:I):w i* ‖Q (cb w f i)‖^2=
   w i* ‖Q (f i)‖^2+w i* ‖Q b‖^2-2*⟪Q (w i•f i),Q b⟫:=by
  unfold cb
  rw[map_sub,norm_sub_sq_real,map_smul,real_inner_smul_left]
  unfold b
  ring
 simp only[he,sum_sub_distrib,sum_add_distrib,←sum_mul,ht,one_mul,
  ←mul_sum,←sum_inner,←map_sum]
 unfold b
 rw[real_inner_self_eq_norm_sq]
 ring
lemma k7(_ht:∑i,w i=1)(hm:∑i,w i•Y i=0)(j:ℕ):
  (∑q,aK w q•dI U Y j q)=0:=by
 induction j with
 | zero=>simp[dI]
 | succ j ih=>
  rw[fh w (dI U Y (j+1))]
  simp only[dS,smul_add,sum_add_distrib,hm,
   zero_add,smul_sum]
  rw[sum_comm]
  refine sum_eq_zero fun a _=> ?_
  simp_rw[smul_comm _ (w a),←map_smul]
  rw[←map_sum,←smul_sum,ih,smul_zero,map_zero]
def V(j:ℕ)(Q:E→ₗ[ℝ] E):=∑q,aK w q* ‖Q (dI U Y j q)‖^2
def K(Q:E→ₗ[ℝ] E):=∑a,w a* ‖Q (Y a)‖^2
def dG(Q:E→ₗ[ℝ] E)(a:I):=Q.comp (U a).toLinearEquiv.toLinearMap
lemma oZ(Q:E→ₗ[ℝ] E):V U Y w 0 Q=0:=by simp[V,dI]
lemma j5(ht:∑i,w i=1)(hm:∑i,w i•Y i=0)
  (j:ℕ)(Q:E→ₗ[ℝ] E):
  V U Y w (j+1) Q=K Y w Q+∑a,w a*V U Y w j (dG U Q a):=by
 have he (q:Fin j→I) (a:I):
   aK w q* ‖Q (dI U Y (j+1) (a3 q a))‖^2=
    aK w q* ‖Q (Y a)‖^2+aK w q* ‖dG U Q a (dI U Y j q)‖^2+
    2*⟪Q (Y a),dG U Q a (aK w q•dI U Y j q)⟫:=by
  rw[dS,map_add,norm_add_sq_real,map_smul,real_inner_smul_right]
  change _=aK w q* ‖Q (Y a)‖^2+aK w q* ‖Q (U a (dI U Y j q))‖^2+
    2*(aK w q* ⟪Q (Y a),Q (U a (dI U Y j q))⟫)
  ring
 rw[V,dt w (fun q=> ‖Q (dI U Y (j+1) q)‖^2)]
 simp_rw[mul_sum]
 rw[sum_comm,K,←sum_add_distrib]
 refine sum_congr rfl fun a _=> ?_
 simp_rw[mul_left_comm _ (w a),he]
 rw[←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←inner_sum,←map_sum,
  k7 U Y w ht hm,map_zero,inner_zero_right,mul_zero,add_zero,←sum_mul,
  bY _ ht,one_mul,mul_add]
 rfl
lemma sN(hw:∀a,0≤w a)(ht:∑i,w i=1)
  (hm:∑i,w i•Y i=0)(Q:E→ₗ[ℝ] E):Monotone (fun j=>V U Y w j Q):=by
 apply monotone_nat_of_le_succ
 intro j
 induction j generalizing Q with
 | zero=>
  rw[oZ]
  exact sum_nonneg fun q _=>mul_nonneg (ch w hw q) (sq_nonneg _)
 | succ j ih=>
  rw[j5 U Y w ht hm (j+1),j5 U Y w ht hm j Q]
  exact add_le_add le_rfl (sum_le_sum fun a _=>
   mul_le_mul_of_nonneg_left (ih _) (hw a))
lemma sO(ht:∑i,w i=1)(hm:∑i,w i•Y i=0)(j:ℕ):
  V U Y w j LinearMap.id=j*∑i,w i* ‖Y i‖^2:=by
 induction j with
 | zero=>simp[oZ]
 | succ j ih=>
  have he (a:I):V U Y w j (dG U LinearMap.id a)=
    V U Y w j LinearMap.id:=by
   simp[V,dG]
  rw[j5 U Y w ht hm]
  simp only[he,←sum_mul,ht,one_mul,ih,K,LinearMap.id_apply,Nat.cast_succ]
  ring
end
end aI
end
section
namespace aI
open ab Real Finset da aE
open scoped RealInnerProductSpace
noncomputable section
variable{I E:Type}[Fintype I][NormedAddCommGroup E][InnerProductSpace ℝ E](U:I→ca E)(Y:I→E)(w:I→ℝ){t:ℕ}{h:ℝ}
def bF(t:ℕ)(Q:E→ₗ[ℝ] E):=
 ∑i∈range t,V U Y w (i+1) Q
def bo(t:ℕ)(Q:E→ₗ[ℝ] E):=
 bF U Y w t Q/(2*(t:ℝ)^2)
lemma i2(ht:∑i,w i=1)(hm:∑i,w i•Y i=0)(t:ℕ):
  bF U Y w t LinearMap.id=(t:ℝ)*(t+1)/2*∑i,w i* ‖Y i‖^2:=by
 unfold bF
 induction t with
 | zero=>simp
 | succ t ih=>
  rw[sum_range_succ,ih,sO U Y w ht hm,Nat.cast_succ]
  ring
lemma i3(Q:E→ₗ[ℝ] E)(t:ℕ):
  ∑j∈range t,V U Y w j Q=bF U Y w t Q-V U Y w t Q:=by
 apply eq_sub_iff_add_eq.mpr
 rw[←sum_range_succ,sum_range_succ',oZ,add_zero]
 rfl
lemma mc(ht:∑i,w i=1)(hm:∑i,w i•Y i=0)
  (Q:E→ₗ[ℝ] E)(t:ℕ):
  bF U Y w t Q=(t:ℝ)*K Y w Q+
   (∑a,w a*bF U Y w t (dG U Q a)) -
   ∑a,w a*V U Y w t (dG U Q a):=by
 unfold bF
 simp_rw[j5 U Y w ht hm]
 conv_lhs=>
  rw[sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  arg 2
  rw[sum_comm]
 rw[add_sub_assoc]
 congr 1
 rw[←sum_sub_distrib]
 refine sum_congr rfl fun a _=> ?_
 rw[←mul_sum,i3,mul_sub]
 simp only[bF,j5 U Y w ht hm]
lemma kH(hw:∀a,0≤w a)(ht:∑i,w i=1)
  (hm:∑i,w i•Y i=0)(Q:E→ₗ[ℝ] E)(t:ℕ):
  bF U Y w t Q≤(t:ℝ)*V U Y w t Q:=by
 refine(sum_le_sum (s:=range t) (fun i hi=>
  sN U Y w hw ht hm Q (show i+1≤t from mem_range.mp hi))).trans_eq ?_
 rw[sum_const,card_range,nsmul_eq_mul]
lemma fi(t:ℕ)(Q:E→ₗ[ℝ] E):
  (∑a,w a*bo U Y w t (dG U Q a))=
  (∑a,w a*bF U Y w t (dG U Q a))/(2*(t:ℝ)^2):=by
 simp only[bo,←mul_div_assoc,←sum_div]
lemma nG(hw:∀a,0≤w a)(ht:∑i,w i=1)
  (hm:∑i,w i•Y i=0)(hp:1≤t)
  (Q:E→ₗ[ℝ] E)
  (hx:(∑a,w a*bo U Y w t (dG U Q a))≤bo U Y w t Q):
  2*bo U Y w t Q≤K Y w Q∧
  2*t*(bo U Y w t Q-∑a,w a*bo U Y w t (dG U Q a))≤K Y w Q:=by
 have nt:(1:ℝ)≤t:=by exact_mod_cast hp
 have c5:=zero_lt_one.trans_le nt
 let s:=bF U Y w t Q
 let a:=∑i,w i*bF U Y w t (dG U Q i)
 let b:=∑i,w i*V U Y w t (dG U Q i)
 have aj:a≤ s:=by
  rw[fi,bo,div_le_div_iff_of_pos_right (by positivity)]at hx
  exact hx
 have an:s=t*K Y w Q+a-b:=mc U Y w ht hm Q t
 have bc:a≤t*b:=by
  unfold b
  rw[mul_sum]
  refine sum_le_sum fun i _=> ?_
  rw[mul_left_comm]
  exact mul_le_mul_of_nonneg_left (kH U Y w hw ht hm _ t) (hw i)
 have hb:0≤b:=sum_nonneg fun i _=>
  mul_nonneg (hw i) (sum_nonneg fun q _=>mul_nonneg (ch w hw q) (sq_nonneg _))
 rw[fi,bo]
 change 2*(s/(2*(t:ℝ)^2))≤_∧
  2*t*(s/(2*(t:ℝ)^2)-a/(2*(t:ℝ)^2))≤_
 constructor
 ·field_simp
  linarith only[bc,mul_nonneg (sub_nonneg.mpr nt) (sub_nonneg.mpr aj),
   congrArg (fun z=>(t:ℝ)*z) an]
 ·field_simp
  linarith only[an,hb]
end
end aI
end
section
namespace aI
open ab Real Finset da aE
open scoped RealInnerProductSpace
noncomputable section
abbrev j6 (I:Type) (t:ℕ):=Σ j:Fin t,Fin (j.val+1)→I
variable{I E:Type}[Fintype I][NormedAddCommGroup E][InnerProductSpace ℝ E](U:I→ca E)(Y:I→E)(w:I→ℝ){t:ℕ}
def nH(w:I→ℝ)(t:ℕ)(i:j6 I t):=aK w i.2/t
def sample(t:ℕ)(i:j6 I t):=((2:ℝ)/√t)•dI U Y (i.1.val+1) i.2
omit [Fintype I]in
lemma qY(hw:∀a,0≤w a)(t:ℕ)(i:j6 I t):
  0≤nH w t i:=div_nonneg (ch _ hw _) (Nat.cast_nonneg _)
lemma p4(ht:∑i,w i=1)(hp:1≤t):
  ∑i,nH w t i=1:=by
 simp only[nH,Fintype.sum_sigma,←sum_div,bY w ht,sum_const,
  card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 exact div_self (by positivity)
omit [Fintype I]in
lemma md(hy:∀i, ‖Y i‖ ≤5)(hp:1≤t)(i:j6 I t):
  ‖sample U Y t i‖ ≤10*√t:=by
 have ht:0<(t:ℝ):=Nat.cast_pos.mpr hp
 rw[sample,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
 have h:=(oY U Y hy (i.1.val+1) i.2).trans
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show i.1.val+1≤t from i.1.isLt))
    (by norm_num))
 refine(mul_le_mul_of_nonneg_left h (by positivity:0≤(2:ℝ)/√t)).trans ?_
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,←sq,sq_sqrt ht.le]
 linarith
lemma nI(ht:∑i,w i=1)(hm:∑i,w i•Y i=0)(t:ℕ):
  (∑i,nH w t i•sample U Y t i)=0:=by
 rw[Fintype.sum_sigma]
 refine sum_eq_zero fun j _=> ?_
 have h (q:Fin (j.val+1)→I):
   nH w t ⟨j,q⟩•sample U Y t ⟨j,q⟩=
   ((2:ℝ)/√t/t)•(aK w q•dI U Y (j.val+1) q):=by
  rw[sample,nH,smul_smul,smul_smul]
  congr 1
  ring
 simp only[h,←smul_sum,k7 U Y w ht hm,smul_zero]
lemma dT (hp:1≤t)(Q:E→ₗ[ℝ] E):
  (∑i,(nH w t i/8)* ‖Q (sample U Y t i)‖^2)=bo U Y w t Q:=by
 have ht:0<(t:ℝ):=Nat.cast_pos.mpr hp
 have he (j:Fin t) (q:Fin (j.val+1)→I):
   (nH w t ⟨j,q⟩/8)* ‖Q (sample U Y t ⟨j,q⟩)‖^2=
   aK w q* ‖Q (dI U Y (j.val+1) q)‖^2/(2*(t:ℝ)^2):=by
  rw[sample,nH,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,sq_sqrt ht.le]
  ring
 rw[Fintype.sum_sigma,bo,bF,←Fin.sum_univ_eq_sum_range]
 simp only[he,V,←sum_div]
lemma fG(ht:∑i,w i=1)(hm:∑i,w i•Y i=0)(hp:1≤t)
  (he:3/2≤∑i,w i* ‖Y i‖^2)(hu:(∑i,w i* ‖Y i‖^2)≤2):
  3≤(∑i,nH w t i* ‖sample U Y t i‖^2)∧
  (∑i,nH w t i* ‖sample U Y t i‖^2)≤8:=by
 have hx:=dT U Y w hp LinearMap.id
 simp only[LinearMap.id_apply,div_mul_eq_mul_div,←sum_div,bo,
  i2 U Y w ht hm]at hx
 have aj:(1:ℝ)≤t:=by exact_mod_cast hp
 have aP:=zero_lt_one.trans_le aj
 field_simp at hx
 constructor
 ·apply le_of_mul_le_mul_left _ aP
  linarith only[hx,he,mul_le_mul_of_nonneg_left he aP.le]
 ·apply le_of_mul_le_mul_left _ aP
  linarith only[hx,aj,hu,mul_le_mul_of_nonneg_left hu aP.le]
end
end aI
end
section
namespace aI
open ab Real Finset da aE Module
open scoped RealInnerProductSpace
noncomputable section
variable{I J E:Type}[Fintype I][NormedAddCommGroup E][InnerProductSpace ℝ E](U:I→ca E)(Y:I→E)(w:I→ℝ){t:ℕ}{h:ℝ}
lemma p5[FiniteDimensional ℝ E](hw:∀i,0≤w i)(ht:∑i,w i=1)
  (hm:∑i,w i•Y i=0)(hp:1≤t)(he:(∑i,w i* ‖Y i‖^2)≤2)
  (Q:Submodule ℝ E)
  (hg:jr.dh (sample U Y t) (fun i=>nH w t i/8) h Q):
  (finrank ℝ Q:ℝ)*h≤∑i,w i* ‖Q.starProjection (Y i)‖^2∧
  h^2*(∑i,w i* ‖jr.cY Q (U i)‖^2)≤12/t:=by
 let R:=Q.starProjection.toLinearMap
 have aj:(finrank ℝ Q:ℝ)*h/2≤bo U Y w t R:=
  hg.2.2.1.trans_eq (dT U Y w hp R)
 have an (i:I):bo U Y w t (dG U R i)+
   h^2/12* ‖jr.cY Q (U i)‖^2≤bo U Y w t R:=by
  rw[←dT U Y w hp,←dT U Y w hp]
  exact hg.2.2.2 (U i)
 let z:=∑i,w i*bo U Y w t (dG U R i)
 let y:=∑i,w i* ‖jr.cY Q (U i)‖^2
 have bc:z+h^2/12*y≤bo U Y w t R:=by
  unfold z y
  rw[mul_sum,←sum_add_distrib]
  refine le_trans (b:=∑i,w i*bo U Y w t R) ?_ (by rw[←sum_mul,ht,one_mul])
  refine sum_le_sum fun i _=> ?_
  rw[mul_left_comm (h^2/12),←mul_add]
  exact mul_le_mul_of_nonneg_left (an i) (hw i)
 have hy:0≤y:=sum_nonneg fun i _=>mul_nonneg (hw i) (sq_nonneg _)
 have hz:z≤bo U Y w t R:=
  (le_add_of_nonneg_right (mul_nonneg (by positivity) hy)).trans bc
 obtain⟨hu,hv⟩:=nG U Y w hw ht hm hp R hz
 have hr:K Y w R≤2:=by
  refine le_trans ?_ he
  exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ (norm_nonneg _) (Q.norm_starProjection_apply_le _) 2) (hw i)
 constructor
 ·change _≤K Y w R
  linarith only[hu,aj]
 ·have vt:0<(t:ℝ):=Nat.cast_pos.mpr hp
  change h^2*y≤_
  rw[le_div_iff₀ vt]
  change 2*t*(bo U Y w t R-z)≤_ at hv
  linarith only[mul_le_mul_of_nonneg_left bc vt.le,hv,hr]
variable{w}{A:ak J E}{f:I→List J}{c:ℝ}{n:ℕ}
lemma ec.bJ(b:ec A n w f c)(hn:2≤n):
  let Z:=cb w (aM A f c)
  (∀i, ‖Z i‖ ≤5)∧3/2≤(∑i,w i* ‖Z i‖^2)∧
    (∑i,w i* ‖Z i‖^2)≤2:=by
 intro Z
 have ht:(2:ℝ)≤aY n:=by
  exact_mod_cast(hn.trans (le_self_pow₀ (by omega) (by decide:10000000000000000≠0)))
 let m:=∑i,w i•aM A f c i
 have hm: ‖m‖ ≤1/2:=
  b.a8.trans (one_div_le_one_div_of_le (by norm_num)
   (ht.trans (le_self_pow₀ (by linarith only[ht]) (by decide))))
 have he:(∑i,w i* ‖Z i‖^2)=2- ‖m‖^2:=by
  simpa only[LinearMap.id_apply,b.ei]using
   eH w b.aT (aM A f c) LinearMap.id
 refine⟨?_,by linarith only[he,pow_le_pow_left₀ (norm_nonneg _) hm 2],
  by linarith only[he,sq_nonneg ‖m‖]⟩
 intro i
 exact(norm_sub_le (aM A f c i) m).trans (by linarith only[b.j4 i,hm])
def fl(A:ak J E)(w:I→ℝ)(f:I→List J)(c:ℝ)(t:ℕ):=
 sample (dF A f) (cb w (aM A f c)) t
lemma ec.rM[FiniteDimensional ℝ E](b:ec A n w f c)(hn:2≤n):
  let t:=aY n
  ∃h:ℝ,0≤h∧h≤1∧
   (∀x:E,(∑i,nH w t i* ⟪x,fl A w f c t i⟫^2)≤8*h*‖x‖^2)∧
   (0<h→∃Q:Submodule ℝ E,
     1≤finrank ℝ Q∧(finrank ℝ Q:ℝ)≤2/h∧
     (finrank ℝ Q:ℝ)*h≤∑i,w i* ‖Q.starProjection (aM A f c i)‖^2∧
     h^2*(∑i,w i* ‖jr.cY Q (dF A f i)‖^2)≤12/t):=by
 intro t
 let U:=dF A f
 let Y:=cb w (aM A f c)
 obtain⟨_,he,hu⟩:=b.bJ hn
 have hm:∑i,w i•Y i=0:=fF w b.aT _
 have hp:1≤t:=Nat.cast_pos.mp (nE (by omega:1≤n))
 have ht:=(fG U Y w b.aT hm hp he hu).2
 have ed:(∑i,(nH w t i/8)*‖sample U Y t i‖^2)≤1:=by
  simp only[div_mul_eq_mul_div,←sum_div]
  linarith only[ht]
 obtain⟨h,aj,an,hx,hg⟩:=jr.qs (sample U Y t) _ (fun i=>
  div_nonneg (qY w b.nn t i) (by norm_num)) ed
 refine⟨h,aj,an,?_,?_⟩
 ·intro x
  have ha:=hx x
  simp only[div_mul_eq_mul_div,←sum_div]at ha
  change(∑i,nH w t i* ⟪x,sample U Y t i⟫^2)≤_
  linarith only[ha]
 ·intro eJ
  obtain⟨Q,hQ⟩:=(hg eJ).2
  obtain⟨hv,hd⟩:=p5 U Y w b.nn b.aT hm hp hu Q hQ
  refine⟨Q,hQ.1,hQ.2.1,hv.trans ?_,hd⟩
  exact(eH w b.aT (aM A f c) Q.starProjection.toLinearMap).le.trans
   (sub_le_self _ (sq_nonneg _))
end
end aI
end
section
namespace aI
open Real
noncomputable section
variable{r n d:ℕ}{h:ℝ}
lemma gI(r:ℕ):r+1≤2^r:=by
 induction r with
 | zero=>decide
 | succ r ih=>rw[pow_succ];omega
lemma fX(r:ℕ):r+1≤cv r:=
 (gI r).trans (Nat.pow_le_pow_right (by decide) (by omega:r≤100*r))
namespace aR
variable(s:aR r n)
include s
lemma aA:100000000≤n:=by
 have h:=(fX r).trans_eq s.eq.symm
 have hl:=s.l2
 omega
lemma bu:2≤n:=le_trans (by decide) s.aA
lemma qZ:0<r:=lt_of_lt_of_le (by decide) s.l2
lemma bm:50*(r:ℝ)≤log n:=by
 rw[s.eq,cv,Nat.cast_pow,log_pow]
 push_cast
 linarith only[mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) r)]
lemma aO:100000000≤log n:=by
 have h:(2000000000000000:ℝ)≤r:=by exact_mod_cast s.l2
 linarith only[s.bm,h]
lemma span:100000000≤aY n:=
 s.aA.trans (le_self_pow₀ (by have:=s.bu;omega) (by decide))
lemma jb:1≤df r:=by
 have hl:=s.l2
 unfold df
 omega
lemma me:1000000000000000*df r≤r∧r≤2000000000000000*df r:=by
 have hl:=s.l2
 unfold df
 omega
omit s in
lemma j7{x a b:ℕ}(hx:0<x)(h:(2+a)+a*10≤b):
  x^2*x^a*(x^a)^10≤x^b:=by
 rw[←pow_mul,←pow_add,←pow_add]
 exact Nat.pow_le_pow_right hx h
lemma p6:n^2*aY n*(aY n)^10≤av n:=by
 unfold aY av
 exact j7 (lt_of_lt_of_le (by decide) s.bu) (by decide)
lemma o0:128^(r^2)<(aY n)^df r:=by
 have h:=s.me.2
 rw[show(128:ℕ)=2^7 by decide,←pow_mul,aY,s.eq,cv,←pow_mul,←pow_mul]
 apply Nat.pow_lt_pow_right (by decide)
 nlinarith only[Nat.mul_le_mul_right r h,show 0<r^2 by have:=s.qZ;positivity]
lemma gP(hh:h≤1000000000000/r):
  8*h≤1/(50*(df r:ℝ)):=by
 have hp:0<(df r:ℝ):=Nat.cast_pos.mpr s.jb
 have hr:0<(r:ℝ):=Nat.cast_pos.mpr s.qZ
 have dU:(1000000000000000:ℝ)*df r≤r:=by exact_mod_cast s.me.1
 refine(mul_le_mul_of_nonneg_left hh (by norm_num:(0:ℝ)≤8)).trans ?_
 field_simp
 linarith only[dU,hp]
lemma kI(hh:1000000000000/r<h):
  0<h∧1/log n≤h∧1/(aL n:ℝ)≤h:=by
 have hr:0<(r:ℝ):=Nat.cast_pos.mpr s.qZ
 have hl:0<log n:=by linarith only[s.aO]
 have hn:0<(n:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) s.bu)
 have hd:n≤aL n:=le_self_pow₀ (by have:=s.bu;omega) (by decide)
 have ht:1/log n≤h:=by
  refine le_trans ?_ hh.le
  field_simp
  linarith only[s.bm,hr]
 refine⟨(one_div_pos.mpr hl).trans_le ht,ht,(one_div_le_one_div_of_le hl ?_).trans ht⟩
 exact(log_le_sub_one_of_pos hn).trans ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hd))
lemma cQ:r≤1000000000000*cp r∧
  1000000000000*cp r≤2*r∧cp r<r:=by
 have hl:=s.l2
 unfold cp
 omega
lemma jY(hh:1000000000000/r<h)(hd:(d:ℝ)≤2/h):d≤cp r:=by
 have hr:0<(r:ℝ):=Nat.cast_pos.mpr s.qZ
 have hu:=(le_div_iff₀ (s.kI hh).1).mp hd
 have hb:(d:ℝ)*1000000000000≤2*r:=by
  linarith only[mul_le_mul_of_nonneg_left ((div_lt_iff₀ hr).mp hh).le
   (Nat.cast_nonneg (α:=ℝ) d),mul_le_mul_of_nonneg_right hu hr.le]
 exact(Nat.le_div_iff_mul_le (by decide:0<1000000000000)).mpr (by exact_mod_cast hb)
lemma o1(hd:d≤cp r)(fM:d<2000000000000000):
  ((128^(d^2):ℕ):ℝ)≤(n:ℝ)^1000000000:=by
 have h:=s.cQ.2.1
 have hb:1000000000000*d≤2*r:=by omega
 have hh:d^2≤4000*r:=by nlinarith only[hb,Nat.mul_le_mul_right d fM.le]
 refine(Nat.cast_le (α:=ℝ) |>.mpr (show 128^(d^2)≤n^1000000000 from ?_)).trans_eq ?_
 ·rw[show(128:ℕ)=2^7 by decide,←pow_mul,s.eq,cv,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)
 ·rw[Nat.cast_pow]
lemma g9:av (cv (cp r))*cv (cp r)^2≤aC n:=by
 have h:=s.cQ.2.1
 rw[av,←pow_add,aC,s.eq,cv,cv,←pow_mul,←pow_mul]
 exact Nat.pow_le_pow_right (by decide) (by omega)
lemma fm:100≤cv (cp r):=by
 have hl:=s.l2
 have h:=s.cQ.1
 exact le_trans (by omega) (fX _)
omit s in
lemma p7(hd:d≤cp r):41^d≤cv (cp r):=by
 refine(Nat.pow_le_pow_left (by decide:41≤2^6) d).trans ?_
 rw[←pow_mul,cv]
 exact Nat.pow_le_pow_right (by decide) (by omega)
lemma nJ(hh:1000000000000/r<h):
  10/h≤cv (cp r):=by
 have hr:0<(r:ℝ):=Nat.cast_pos.mpr s.qZ
 have hn:(r:ℝ)≤1000000000000*cp r:=by exact_mod_cast s.cQ.1
 have hb:100*(cp r:ℝ)+1≤cv (cp r):=by exact_mod_cast gI (100*cp r)
 rw[div_le_iff₀ (s.kI hh).1]
 have aj:=(div_lt_iff₀ hr).mp hh
 have dU:=(s.kI hh).1
 linarith only[mul_le_mul_of_nonneg_left hn dU.le,
  mul_le_mul_of_nonneg_left hb dU.le,aj,dU]
end aR
end
end aI
end
section
namespace aI
open ab Real Finset da aE
open scoped RealInnerProductSpace
noncomputable section
variable{I J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]{m n r t:ℕ}{c ε:ℝ}
lemma hJ(f:I→List J){k:ℕ}(hf:∀a,(f a).length≤k)(v:List I):
  (v.flatMap f).length≤k*v.length:=by
 induction v with
 | nil=>simp
 | cons a v ih=>
  rw[List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,add_comm (k*_)]
  exact Nat.add_le_add (hf _) ih
def kJ(A:ak J E)(f:I→List J)(Y:I→E):List I→E:=
 List.rec (motive:=fun _=>E) 0 (fun a _ z=>Y a+A.au (f a) z)
variable(A:ak J E)(f:I→List J)(Y:I→E)
lemma h5(a:I)(v:List I):
  kJ A f Y (a::v)=Y a+A.au (f a) (kJ A f Y v):=rfl
lemma nK(v:List I)(a:I):
  kJ A f Y (v++[a])=kJ A f Y v+A.au (v.flatMap f) (Y a):=by
 induction v with
 | nil=>
  change Y a+A.au (f a) 0=0+A.au [] (Y a)
  simp[ak.au,ck]
 | cons b v ih=>
  rw[List.cons_append,h5,ih,map_add,h5,List.flatMap_cons,ak.br,
   ba,add_assoc]
lemma h6(m:ℕ):
  cG Y (fun j q=>kJ A f Y (bU j q)) m:=by
 intro j _ q
 refine⟨A.au ((bU j q).flatMap f),fun a=> ?_⟩
 dsimp only
 rw[iv,nK]
lemma j8(h:∀i, ‖Y i-c•A.al (f i)‖ ≤ε)(v:List I):
  ‖kJ A f Y v-c•A.al (v.flatMap f)‖ ≤v.length*ε:=by
 induction v with
 | nil=>simp[kJ,ak.al]
 | cons i v ih=>
  rw[h5,List.flatMap_cons,ak.a7,smul_add,add_sub_add_comm,
   ←map_smul,←map_sub,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_*ε)]
  refine(norm_add_le _ _).trans (add_le_add (h i) ?_)
  rw[LinearIsometryEquiv.norm_map]
  exact ih
lemma p8(j:ℕ)(q:Fin j→I):
  dI (dF A f) Y j q=kJ A f Y (bU j q).reverse:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  obtain⟨⟨a,q⟩,rfl⟩:=(Fin.snocEquiv (fun _:Fin (j+1)=>I)).surjective q
  change dI _ _ _ (a3 q a)=kJ _ _ _ (bU _ (a3 q a)).reverse
  rw[dS,ih,iv,List.reverse_append]
  rfl
def fo(f:I→List J)(t:ℕ)(a:j6 I t):=
 (bU (a.1.val+1) a.2).reverse.flatMap f
lemma o2(hf:∀i,(f i).length≤n^2)(a:j6 I t):
  (fo f t a).length≤n^2*t:=by
 refine(hJ f hf _).trans (Nat.mul_le_mul_left _ ?_)
 rw[List.length_reverse,dO]
 exact a.1.isLt
variable[Fintype I]{A f}{w:I→ℝ}
lemma ec.nL(b:ec A n w f c)(ht:t=aY n)(hp:4≤(t:ℝ))
  (a:j6 I t):
  ‖fl A w f c t a-((2:ℝ)/√t*c)•A.al (fo f t a)‖ ≤
    t*(1/(t:ℝ)^30):=by
 have hm (i:I): ‖cb w (aM A f c) i-c•A.al (f i)‖ ≤
   1/(t:ℝ)^30:=by
  change ‖aM A f c i-_-aM A f c i‖ ≤_
  rw[sub_right_comm,sub_self,zero_sub,norm_neg,ht]
  exact b.a8
 have aj:2/√(t:ℝ)≤1:=by
  have an:2≤√(t:ℝ):=(le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  exact(div_le_one (by linarith)).mpr an
 rw[fl,sample,p8,fo,←smul_smul,←smul_sub,norm_smul,
  Real.norm_eq_abs,abs_of_nonneg (by positivity)]
 refine(mul_le_of_le_one_left (norm_nonneg _) aj).trans
  ((j8 A f _ hm _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
 rw[List.length_reverse,dO]
 exact Nat.cast_le.mpr a.1.isLt
variable{Y}
lemma nM(A:ak J E)(f:I→List J){B:ℝ}{p k:ℕ}
  (h:eb A r n)(hf:∀a,(f a).length≤k)(hs:k*m≤av n)
  (he:∀i, ‖Y i-c•A.al (f i)‖ ≤ε)(hc:0≤c)
  (q7:c+2*m*ε≤1)(hb:rY w Y m p B):
  ((offset B p+(m:ℝ)/2)/(offset B p+1))^p≤((128^(r^2):ℕ):ℝ):=by
 obtain⟨g,hg⟩:=h
 let u (q:Fin m→I):{v:List J//v.length≤av n}:=
  ⟨(bU m q).flatMap f,(hJ f hf _).trans (by rwa[dO])⟩
 let X:=fun(j:ℕ) (q:Fin j→I)=>kJ A f Y (bU j q)
 have hD (q:Fin m→I): ‖X m q-c•A.al (u q).val‖ ≤ m*ε:=
  (j8 A f Y he _).trans_eq (by rw[dO])
 have hd (q s:Fin m→I) (nY:g (u q)=g (u s)): ‖X m q-X m s‖ ≤1:=by
  have aj:=norm_sub_le_norm_sub_add_norm_sub (X m q) (c•A.al (u q).val) (X m s)
  have an:=norm_sub_le_norm_sub_add_norm_sub (c•A.al (u q).val)
   (c•A.al (u s).val) (X m s)
  have bc: ‖c•A.al (u q).val-c•A.al (u s).val‖ ≤c:=by
   rw[←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
   exact mul_le_of_le_one_right hc (hg _ _ nY)
  rw[norm_sub_rev (c•A.al (u s).val)]at an
  linarith only[aj,an,bc,hD q,hD s,q7]
 have hu:=kn hb (fun _=>rfl) (h6 A f Y m)
  univ (fun q=>g (u q)) (fun _ _=>mem_univ _) (fun q s _ _=>hd q s)
 simpa only[card_univ,Fintype.card_fin]using hu
end
end aI
end
end aa
namespace aa
section
section
namespace aI
open ab Real Finset da aE
open scoped RealInnerProductSpace
noncomputable section
variable{r n t p:ℕ}{c h:ℝ}
lemma nN(ht:16≤(t:ℝ))(hc:c≤1):
  2/√(t:ℝ)*c+2*((t^10:ℕ):ℝ)*(t*(1/(t:ℝ)^30))≤1:=by
 have hu:4≤√(t:ℝ):=(le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
 have aj:2/√(t:ℝ)*c≤1/2:=
  (mul_le_of_le_one_right (by positivity) hc).trans
    ((div_le_iff₀ (by positivity)).mpr (by linarith only[hu]))
 have an:2*((t^10:ℕ):ℝ)*(t*(1/(t:ℝ)^30))≤1/2:=by
  have aP:(1:ℝ)≤t:=by linarith
  rw[Nat.cast_pow,←mul_div_assoc,mul_one,←mul_div_assoc,
   div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  linarith only[pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 11,pow_le_pow_right₀ aP (by decide:12≤30),
   mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 11)]
 linarith only[aj,an]
lemma aR.mf(s:aR r n)(ht:t=aY n):
  let B:=2*(n:ℝ)^2*√(t:ℝ)
  1≤B∧10*√(t:ℝ)≤B∧offset B (df r)≤(t:ℝ)^4:=by
 intro B
 have hn:(100000000:ℝ)≤n:=by exact_mod_cast s.aA
 have ed:(100000000:ℝ)≤t:=by exact_mod_cast s.span.trans_eq ht.symm
 have hr:(r:ℝ)+1≤n:=by exact_mod_cast(fX _).trans_eq s.eq.symm
 have aj:1000000000000000*(df r:ℝ)≤r:=by exact_mod_cast s.me.1
 have aP:200*(df r:ℝ)≤n:=by
  linarith only[hr,aj,Nat.cast_nonneg (α:=ℝ) (df r)]
 have an:(n:ℝ)^6≤t:=by
  rw[ht,aY,Nat.cast_pow]
  exact pow_le_pow_right₀ (by linarith only[hn]) (by decide)
 obtain⟨hB,_,hu⟩:=aE.mO s.bu
  (by linarith only[ed]:10≤(t:ℝ)) an s.jb aP (show B=_ from rfl)
 exact⟨hB,mul_le_mul_of_nonneg_right (by nlinarith only[hn]) (sqrt_nonneg _),hu⟩
variable{I J E:Type}[Fintype I][NormedAddCommGroup E][InnerProductSpace ℝ E]{A:ak J E}{f:I→List J}{w:I→ℝ}
lemma ec.rN(b:ec A n w f c)(s:aR r n)
  (hl:eb A r n)(ht:t=aY n)
  (hd:∀x:E,(∑i,nH w t i* ⟪x,fl A w f c t i⟫^2)≤8*h*‖x‖^2)
  (hh:h≤1000000000000/r):False:=by
 let B:=2*(n:ℝ)^2*√(t:ℝ)
 have ed:(100000000:ℝ)≤t:=by exact_mod_cast s.span.trans_eq ht.symm
 have aP:1≤t:=Nat.cast_le (α:=ℝ) |>.mp (by push_cast;linarith only[ed])
 obtain⟨hB,wV,hu⟩:=s.mf ht
 obtain⟨hb,he,eP⟩:=b.bJ s.bu
 have hm:=fF w b.aT (aM A f c)
 have hY:rY (nH w t) (fl A w f c t) (t^10) (df r) B:=by
  refine⟨qY _ b.nn _,p4 _ b.aT aP,s.jb,hB,?_,?_,?_,?_⟩
  ·exact fun i _=>(md _ _ hb aP i).trans wV
  ·rw[fl,nI _ _ _ b.aT hm,norm_zero,mul_zero]
   norm_num
  ·exact le_trans (by norm_num:(3:ℝ)/2≤3)
    (fG _ _ _ b.aT hm aP he eP).1
  ·intro x
   refine(hd x).trans ((mul_le_mul_of_nonneg_right (s.gP hh) (sq_nonneg _)).trans_eq ?_)
   ring
 have hs:n^2*t*t^10≤av n:=by rw[ht];exact s.p6
 have hc:0≤2/√(t:ℝ)*c:=mul_nonneg (by positivity) b.pos
 have hx:=nM A (fo f t) hl (o2 f b.db) hs
  (b.nL ht (by linarith only[ed])) hc
  (nN (by linarith only[ed]) b.oX) hY
 have hy:(t:ℝ)^2≤(offset B (df r)+((t^10:ℕ):ℝ)/2)/(offset B (df r)+1):=
  aE.mP (by linarith only[ed]) hu (dw hB s.jb).le
 have hz:=(pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) t)
  ((le_self_pow₀ (by linarith only [ed]) (by decide : (2:ℕ) ≠ 0)).trans hy)
    (df r)).trans hx
 apply s.o0.not_ge
 rw[←ht]
 exact_mod_cast hz
end
end aI
end
section
namespace aI
open ab Real Finset da aE Module
open scoped RealInnerProductSpace
noncomputable section
variable{r n D:ℕ}{h c x:ℝ}
lemma aR.es (s:aR r n):100≤(aL n:ℝ):=by
 have hn:=s.aA
 exact_mod_cast(show 100≤aL n from
  (le_trans (by omega:100≤n) (le_self_pow₀ (by omega) (by decide))))
lemma aR.kK(s:aR r n)(hh:1000000000000/r<h)
  (hx:h^2*x≤12/(aY n:ℝ)):
  x≤(aL n:ℝ)^(-1999:ℝ):=by
 let D:=(aL n:ℝ)
 have hd:100≤D:=s.es
 have aP:0<D:=by linarith
 obtain⟨hp,_,hm⟩:=s.kI hh
 have he:(aY n:ℝ)=D^10000:=by
  rw[aY,Nat.cast_pow]
  unfold D aL
  rw[Nat.cast_pow,←pow_mul]
 change x≤D^(-1999:ℝ)
 rw[Real.rpow_neg aP.le,show(1999:ℝ)=↑(1999:ℕ) by norm_num,rpow_natCast,←one_div]
 apply le_of_mul_le_mul_left _ (pow_pos hp 2)
 rw[he]at hx
 refine hx.trans ((le_trans ?_ (mul_le_mul_of_nonneg_right
  (pow_le_pow_left₀ (by positivity:0≤1/D) hm 2)
    (by positivity:0≤1/D^1999))))
 change 12/D^10000≤(1/D)^2*(1/D^1999)
 rw[div_pow,one_pow,div_mul_div_comm,one_mul,←pow_add,
  div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 refine(mul_le_mul_of_nonneg_right (show 12≤D by linarith)
  (show 0≤D^(2+1999) by positivity)).trans ?_
 rw[←pow_succ']
 exact pow_le_pow_right₀ (by linarith) (by decide)
lemma aR.o3(s:aR r n):
  1/(aY n:ℝ)^30≤(aL n:ℝ)^(-10:ℝ):=by
 have hd:=s.es
 have ht:(aL n:ℝ)≤aY n:=by
  rw[aL,aY,Nat.cast_pow,Nat.cast_pow]
  exact pow_le_pow_right₀ (by exact_mod_cast(show 1≤n by have:=s.bu;omega))
   (by decide)
 rw[Real.rpow_neg (by linarith:0≤(aL n:ℝ)),
  show(10:ℝ)=↑(10:ℕ) by norm_num,rpow_natCast,←one_div]
 exact one_div_le_one_div_of_le (pow_pos (by linarith) _)
  ((pow_le_pow_left₀ (by linarith) ht 10).trans (pow_le_pow_right₀ (by linarith) (by decide)))
variable{I J E:Type}[Fintype I][NormedAddCommGroup E][InnerProductSpace ℝ E]{A:ak J E}{f:I→List J}{w:I→ℝ}
structure cR(A:ak J E)(n:ℕ)(Q:Submodule ℝ E)[FiniteDimensional ℝ E]
  (f:I→List J)(c h:ℝ)(w:I→ℝ):Prop where
 nn:∀a,0≤w a
 aT:∑a,w a=1
 db:∀a,(f a).length≤n^2
 oX:0≤c∧c≤1
 j4:∀a, ‖aM A f c a‖ ≤4
 cY:∀a, ‖jr.cY Q (dF A f a)‖ ≤1/(aL n:ℝ)^400
 pX: ‖∑a,w a•Q.starProjection (aM A f c a)‖ ≤1/(aL n:ℝ)^8
 dx:2/5*((finrank ℝ Q:ℝ)*h)≤∑a,w a* ‖Q.starProjection (aM A f c a)‖^2
variable[FiniteDimensional ℝ E]
lemma ec.i4(b:ec A n w f c)(Q:Submodule ℝ E)(x:E):
  (∑i,w i* ⟪x,Q.starProjection (aM A f c i)⟫^2)≤2*‖x‖^2:=by
 rw[←b.ei,sum_mul]
 refine sum_le_sum fun i _=> ?_
 rw[mul_assoc,mul_comm (‖aM A f c i‖^2),←mul_pow]
 have hb:=(abs_real_inner_le_norm x (Q.starProjection (aM A f c i))).trans
  (mul_le_mul_of_nonneg_left (Q.norm_starProjection_apply_le _) (norm_nonneg _))
 refine mul_le_mul_of_nonneg_left ?_ (b.nn _)
 simpa only[sq_abs]using pow_le_pow_left₀ (abs_nonneg _) hb 2
lemma ec.sP(b:ec A n w f c)(s:aR r n)(hl:eb A r n):
  ∃(h:ℝ) (Q:Submodule ℝ E) (H:Finset I) (v:H→ℝ),
   1000000000000/r<h∧1≤finrank ℝ Q∧(finrank ℝ Q:ℝ)≤2/h∧
   cR A n Q (fun i:H=>f i.val) c h v:=by
 obtain⟨h,_,hh,hd,hP⟩:=b.rM s.bu
 have hx:1000000000000/r<h:=lt_of_not_ge (b.rN s hl rfl hd)
 obtain⟨hp,_,hm⟩:=s.kI hx
 obtain⟨Q,hQ,uN,m5,t6⟩:=hP hp
 let D:=(aL n:ℝ)
 let C:=fun i=> ‖jr.cY Q (dF A f i)‖
 let Y:=aM A f c
 have hD:100≤D:=s.es
 have aP:0<D:=by linarith
 have hk:1≤h*D:=(div_le_iff₀ aP).mp hm
 have hu:(∑i,if 4< ‖Y i‖ then w i*(1+‖Y i‖^2)else 0)≤D^(-10:ℝ):=by
  simp only[Y,not_lt.mpr (b.j4 _),↓reduceIte,sum_const_zero]
  positivity
 have ht:=aE.gR.tk w C Y (by linarith:2≤D) (by norm_num)
  (by linarith:(4:ℝ)≤D) b.nn (s.kK hx t6) hu
 have hv:(finrank ℝ Q:ℝ)*h/2-3*D^(-10:ℝ)≤∑i,w i* ‖Q.starProjection (Y i)‖^2:=
  le_trans (by linarith only[mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ Q)) hp.le,
   show 0≤D^(-10:ℝ) by positivity]) m5
 have dU (x:E):(∑i,w i* ⟪x,Q.starProjection (Y i)⟫^2)≤
   (6*1+3*D^(-10:ℝ))*‖x‖^2:=
  (b.i4 Q x).trans (mul_le_mul_of_nonneg_right (by
    linarith only[show 0≤D^(-10:ℝ) by positivity]) (sq_nonneg _))
 obtain⟨H,v,t7,t8,hj,he,hb,rr,_⟩:=
  aE.gR.rp.pK w C Y Q.starProjection hQ hD hk hh b.nn b.aT
   Q.norm_starProjection_apply_le ht (b.a8.trans s.o3) hv dU
 rw[Real.rpow_neg aP.le,show(8:ℝ)=↑(8:ℕ) by norm_num,rpow_natCast,←one_div]at hb
 refine⟨h,Q,H,v,hx,hQ,uN,t7,t8,fun a=>b.db _,⟨b.pos,b.oX⟩,hj,?_,hb,rr⟩
 intro a
 have ha:=he a
 rw[Real.rpow_neg aP.le,show(400:ℝ)=↑(400:ℕ) by norm_num,rpow_natCast,←one_div]at ha
 exact ha
end
end aI
end
section
namespace aI
open ab Real Finset Module
noncomputable section
variable{I J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]{n r m:ℕ}{c h:ℝ}
def bB(A:ak J E)(f:I→List J):I⊕I→List J:=
 Sum.elim f (fun i=>A.aV (f i))
def cd(A:ak J E)(f:I→List J)(c:ℝ):ak (I⊕I) E where
 ao a:=A.au (bB A f a)
 aB a:=c•A.al (bB A f a)
 jv:=Sum.swap
 lv a:=by cases a<;>simp[bB,A.cE]
variable(A:ak J E)(f:I→List J)
lemma i5(v:List (I⊕I)):
  (cd A f c).au v=A.au (v.flatMap (bB A f)):=by
 induction v with
 | nil=>rfl
 | cons a v ih=>
  rw[List.flatMap_cons,A.br,←ih]
  rfl
lemma gJ(v:List (I⊕I)):
  (cd A f c).al v=c•A.al (v.flatMap (bB A f)):=by
 induction v with
 | nil=>simp[ak.al]
 | cons a v ih=>
  rw[List.flatMap_cons,A.a7,ak.al,ih,smul_add,map_smul]
  rfl
lemma nO(v:List I)(m:ℕ):
  (ai v m).flatMap f=ai (v.flatMap f) m:=by
 induction m with
 | zero=>rfl
 | succ m ih=>rw[ai,List.flatMap_append,ih,ai]
variable{A f}{w:I→ℝ}{Q:Submodule ℝ E}
lemma nP{n:ℕ}(hn:0<n){a b:ℕ}(h:a≤b):
  n^a≤n^b:=Nat.pow_le_pow_right hn h
lemma h7{n a b:ℕ}(hn:0<n)(h:2+a*(10*10)≤b):
  n^2*((n^a)^10)^10≤n^b:=by
 rw[←pow_mul,←pow_mul,←pow_add]
 exact Nat.pow_le_pow_right hn h
lemma aR.j9(s:aR r n):
  n^2*(aC n^10)^10≤av n:=by
 have hn:0<n:=lt_of_lt_of_le (by decide) s.bu
 unfold aC av
 exact h7 hn (by decide)
lemma aR.mg(s:aR r n):
  n^2+n^2≤av n∧2*(1/(av n:ℝ))≤1:=by
 have hn:=s.bu
 have dj:0<n:=lt_of_lt_of_le (by decide) hn
 have hp:=cI dj
 constructor
 ·rw[←two_mul]
  exact(Nat.mul_le_mul_right _ hn).trans
   ((pow_succ' n 2).symm.le.trans (nP dj (a:=2+1) (b:=1000000000000000000) (by decide)))
 ·rw[←mul_div_assoc,mul_one,div_le_one hp]
  exact_mod_cast hn.trans (show n≤av n from le_self_pow₀ dj (by decide))
variable[Fintype I][FiniteDimensional ℝ E]
lemma cR.ka(l:cR A n Q f c h w)(s:aR r n)
  (hp:A.aJ (av n) n (1/(av n:ℝ))):
  (cd A f c).aJ ((aC n^10)^10) n (1/(av n:ℝ)):=by
 have dH (a:I⊕I):(bB A f a).length≤n^2:=by
  cases a with
  | inl a=>exact l.db a
  | inr a=>simpa only[bB,Sum.elim_inr,A.b6]using l.db a
 intro v hv
 obtain⟨m,hm,cX,hg,ht⟩:=hp (v.flatMap (bB A f))
  ((hJ _ dH _).trans ((Nat.mul_le_mul_left _ hv).trans s.j9))
 rw[i5]
 refine⟨m,hm,cX,hg,?_⟩
 rw[gJ,nO,norm_smul,Real.norm_eq_abs,abs_of_nonneg l.oX.1]
 exact(mul_le_of_le_one_left (norm_nonneg _) l.oX.2).trans ht
lemma cR.mh(l:cR A n Q f c h w)(s:aR r n)
  (hp:A.aJ (av n) n (1/(av n:ℝ)))(a:I⊕I):
  ‖(cd A f c).aB a‖ ≤5:=by
 cases a with
 | inl i=>exact(l.j4 i).trans (by norm_num)
 | inr i=>
  obtain⟨ha,hb⟩:=s.mg
  have dH:(A.aV (f i)++f i).length≤av n:=by
   rw[List.length_append,A.b6]
   exact(Nat.add_le_add (l.db _) (l.db _)).trans ha
  have ht:=(A.a4 hp dH (by
   rw[A.br,A.cE,inv_mul_cancel,dy]
   exact jy (by have:=s.bu;omega))).2.trans hb
  have hd:=(mul_le_of_le_one_left (norm_nonneg _) l.oX.2).trans ht
  rw[←abs_of_nonneg l.oX.1,←Real.norm_eq_abs,←norm_smul,
   A.a7,smul_add,←map_smul]at hd
  change ‖c•A.al (A.aV (f i))‖ ≤5
  have i8:=l.j4 i
  unfold aM at i8
  have hr:=norm_sub_le
   (c•A.al (A.aV (f i))+A.au (A.aV (f i)) (c•A.al (f i)))
   (A.au (A.aV (f i)) (c•A.al (f i)))
  rw[add_sub_cancel_right,LinearIsometryEquiv.norm_map]at hr
  linarith only[hr,hd,i8]
lemma cR.mi(l:cR A n Q f c h w)(a:I⊕I)(x:E):
  ‖Q.starProjection ((cd A f c).ao a x) -
   (cd A f c).ao a (Q.starProjection x)‖ ≤
   1/(aL n:ℝ)^400* ‖x‖ :=by
 have he (i:I) (z:E):
   ‖Q.starProjection (A.au (f i) z)-A.au (f i) (Q.starProjection z)‖ ≤
    1/(aL n:ℝ)^400* ‖z‖ :=
  ((jr.cY Q (dF A f i)).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (l.cY i) (norm_nonneg _))
 cases a with
 | inl i=>exact he i x
 | inr i=>
  change ‖Q.starProjection (A.au (A.aV (f i)) x) -
   A.au (A.aV (f i)) (Q.starProjection x)‖ ≤_
  rw[A.cE,←aZ (A.au (f i)),←ba,mul_inv_cancel,ck,norm_sub_rev]
  have h':=he i ((A.au (f i))⁻¹ x)
  rw[←ba,mul_inv_cancel,ck,LinearIsometryEquiv.norm_map]at h'
  exact h'
end
end aI
end
section
namespace aI
open ab Real Finset Module aF
noncomputable section
variable{r n P d:ℕ}{h u:ℝ}
lemma aR.fY(s:aR r n):
  c0 n (aC n) ((n:ℝ)^1000000000):=
 l6 ((by decide:100≤100000000).trans s.aA) rfl rfl
lemma aR.sQ(s:aR r n)(he:P=aC n)(hh:1000000000000/r<h)
  (hd:(d:ℝ)≤2/h):(2:ℝ)^(d+1)≤(P:ℝ)^2:=by
 have hl:0<log n:=by linarith only[s.aO]
 have hn:(2:ℝ)≤n:=by exact_mod_cast s.bu
 have ho:1≤(n:ℝ):=by linarith
 have hr:=iB (by linarith:(0:ℝ)<n) (s.kI hh).2.1 hl hd
 rw[pow_succ]
 refine(mul_le_mul hr hn (by norm_num) (sq_nonneg _)).trans ?_
 rw[←pow_succ,he,aC,Nat.cast_pow,←pow_mul]
 exact pow_le_pow_right₀ ho (by decide)
lemma aR.nQ(s:aR r n)(he:P=aC n)
  (hr:(2:ℝ)^d≤(P:ℝ)^2){k:ℕ}(hk:k≤1850):
  1/(av n:ℝ)≤e9 P k d:=by
 have hn:(2:ℝ)≤n:=by exact_mod_cast s.bu
 have hp:(2:ℝ)≤P:=hn.trans (Nat.cast_le.mpr (he.symm▸s.fY.hD))
 have aP:0<(P:ℝ):=by linarith
 refine le_trans ?_ (pr (i:=200) hp hr (by omega:k+2≤10*200))
 rw[Nat.cast_pow,←pow_mul]
 refine one_div_le_one_div_of_le (by positivity) ?_
 rw[he,aC,Nat.cast_pow,av,Nat.cast_pow,←pow_mul]
 exact pow_le_pow_right₀ (by linarith) (by decide)
lemma aR.mj(s:aR r n)(he:P=aC n):
  1/(aL n:ℝ)^400≤1/(P:ℝ)^1202:=by
 have hn:(2:ℝ)≤n:=by exact_mod_cast s.bu
 rw[he,aC,aL,Nat.cast_pow,Nat.cast_pow,←pow_mul,←pow_mul]
 exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
variable{I J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]{Q:Submodule ℝ E}{A:ak J E}
lemma fZ(s:aR r n)(he:P=aC n)
  (b:c0 n P u)(hr:(2:ℝ)^(finrank ℝ Q+1)≤(P:ℝ)^2)
  (hj:∀a, ‖A.aB a‖ ≤u)
  (hb:A.aJ ((P^10)^10) n (1/(av n:ℝ)))
  {B:ak J Q}(c:r4 A Q B (1/(P:ℝ)^1200))
  (v:List J)(hv:v.length≤(P^10)^10):
  ∃m:ℕ,1≤ m∧m≤n^2∧
   aQ (B.au v^m) 1≤e9 P 1850 (finrank ℝ Q)∧
   ‖B.al (ai v m)‖ ≤e9 P 800 (finrank ℝ Q):=by
 have hp:(2:ℝ)≤P:=by linarith only[b.bR]
 obtain⟨m,hm,cX,hg,hy⟩:=hb v hv
 have dH:(ai v m).length≤P^102:=by
  rw[bt]
  exact iD b.hD cX hv
 obtain⟨nZ,dg⟩:=iC hp hr b.c8 dH
 have ht:=Nat.lt_succ_self (finrank ℝ Q)
 rw[show A.au v^m=A.au (ai v m)from(aX A.ao v m).symm]at hg
 refine⟨m,hm,cX,?_,?_⟩
 ·rw[show B.au v^m=B.au (ai v m)from(aX B.ao v m).symm]
  exact(c.fe _ hg).trans
   ((add_le_add nZ (s.nQ he hr le_rfl)).trans (de hp ht))
 ·have hh:=(c.gG b.pos.le hj (ai v m)).trans dg
  have dU:=(Q.norm_orthogonalProjectionOnto_apply_le _).trans hy
  exact(norm_le_norm_sub_add _ _).trans
   ((add_le_add hh (dU.trans (s.nQ he hr (by decide)))).trans (de hp ht))
variable[Fintype I]{w:I→ℝ}{f:I→List J}{c:ℝ}
lemma cR.q0(l:cR A n Q f c h w)(s:aR r n)
  (hh:1000000000000/r<h)(hd:(finrank ℝ Q:ℝ)≤2/h)
  (hb:A.aJ (av n) n (1/(av n:ℝ))):
  ∃B:ak (I⊕I) Q,b4 B (cK w) n (aC n)
   (finrank ℝ Q) ((n:ℝ)^1000000000) h:=by
 let P:=aC n
 let U:=(n:ℝ)^1000000000
 let D:=cd A f c
 have b:c0 n P U:=s.fY
 have hp:(2:ℝ)≤P:=by linarith only[b.bR]
 have hP:=b.gb
 have hr:(2:ℝ)^(finrank ℝ Q+1)≤(P:ℝ)^2:=s.sQ rfl hh hd
 have mo:=(pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2)
  (Nat.le_succ (finrank ℝ Q))).trans hr
 have hu:5≤U:=by linarith only[b.aO]
 have hj (a): ‖D.aB a‖ ≤5:=l.mh s hb a
 obtain⟨q7,iQ,_⟩:=gH b.bR
 obtain⟨B,C⟩:=ir.nB D Q (by positivity) q7 iQ
  (fun a x=>(l.mi a x).trans
    (mul_le_mul_of_nonneg_right (s.mj rfl) (norm_nonneg _)))
 have rR (a): ‖B.aB a‖ ≤5:=by
  rw[C.aB]
  exact(Q.norm_orthogonalProjectionOnto_apply_le _).trans (hj a)
 refine⟨B,le_rfl,?_,?_,fun a=>(rR a).trans hu,?_,?_,rR,?_⟩
 ·intro a
  cases a with
  | inl a=>exact l.nn a
  | inr _=>exact le_rfl
 ·simpa[Fintype.sum_sum_type,cK]using l.aT
 ·have hm:=l.pX
  have hD:aL n=P^10:=by unfold aL P aC;rw[←pow_mul]
  rw[hD]at hm
  have cX:=hm.trans (pr (k:=20) hp mo (by decide))
  simp only[C.aB,Fintype.sum_sum_type,cK,Sum.elim_inl,Sum.elim_inr,zero_smul,
   sum_const_zero,add_zero,←map_smul,←map_sum]
  simp only[←map_smul,←map_sum]at cX
  exact cX
 ·refine le_trans ?_ (show 2/5*((finrank ℝ Q:ℝ)*h)≤
    ∑a,cK w a* ‖B.aB a‖^2 from ?_)
  ·linarith only[mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ Q)) (s.kI hh).1.le]
  ·simp only[C.aB,Fintype.sum_sum_type,cK,Sum.elim_inl,Sum.elim_inr,zero_mul,
    sum_const_zero,add_zero]
   exact l.dx
 ·exact fZ s rfl b hr (fun a=>(hj a).trans hu) (l.ka s hb) C
end
end aI
end
section
namespace aI
open ab ag aF Real Module
noncomputable section
variable{r n d P y:ℕ}{c h z:ℝ}
lemma ml{e:ℕ}(hy:100≤y)(hp:av y*y^2≤P)
  (he:1≤e)(hc:c≤(y:ℝ)):
  c*(1/(P:ℝ)^e)≤1/(av y:ℝ):=by
 have ht:=cI (by omega:1≤y)
 have dg:(1:ℝ)≤y:=by exact_mod_cast(show 1≤y by omega)
 have hm:av y*y≤P:=
  (Nat.mul_le_mul_left _ (le_self_pow₀ (by omega:1≤y) (by decide))).trans hp
 have aP:0<(P:ℝ):=Nat.cast_pos.mpr
  (lt_of_lt_of_le (Nat.mul_pos (Nat.cast_pos.mp ht) (by omega)) hm)
 have aj:1≤(P:ℝ):=by exact_mod_cast(Nat.cast_pos.mp aP:1≤P)
 rw[←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) ht,one_mul,mul_comm c]
 refine(mul_le_mul_of_nonneg_left hc ht.le).trans (le_trans ?_ (le_self_pow₀ aj (Nat.ne_of_gt he)))
 exact_mod_cast hm
lemma i6(hy:100≤(y:ℝ))(hh:0<h)(hb:10/h≤y)
  (hz:h/5≤z):2≤((y:ℝ)/5)^2*z:=by
 have ht:=(div_le_iff₀ hh).mp hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (sq_nonneg ((y:ℝ)/5)))
 linarith only[mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) y),hy]
variable{J E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
def jc(A:ak J E)(c:ℝ):ak J E where
 ao:=A.ao
 aB a:=c•A.aB a
 jv:=A.jv
 lv:=A.lv
lemma d4(A:ak J E)(v:List J):
  (jc A c).al v=c•A.al v:=by
 induction v with
 | nil=>simp[ak.al]
 | cons a v ih=>
  rw[ak.al,ak.al,ih,smul_add,map_smul]
  rfl
variable[FiniteDimensional ℝ E]{A:ak J E}
lemma kL(hy:100≤y)(hp:av y*y^2≤P)
  (hr:41^finrank ℝ E≤y)(hc:0≤c)(f6:c≤(y:ℝ))
  (ha:bL A P (bn P)):
  (jc A c).aJ (av y) y (1/(av y:ℝ)):=by
 intro v hv
 obtain⟨m,hm,cX,hg⟩:=ag.e4 (A.au v)
 have hb:=cX.trans (hr.trans (show y≤y^2 from le_self_pow₀ (by omega) (by decide)))
 have hl:(ai v m).length≤2*P:=by
  rw[bt]
  exact((Nat.mul_le_mul hv hb).trans hp).trans (Nat.le_mul_of_pos_left _ (by decide))
 have he:A.au (ai v m)=A.au v^m:=aX A.ao v m
 have ht:=ha (ai v m) hl (by rw[he];exact hg.le.trans (by norm_num))
 rw[he]at ht
 have aj:bn P≤1/(av y:ℝ):=by
  simpa only[one_mul,bn]using ml (e:=200) hy hp (by decide)
   (by exact_mod_cast(show 1≤y by omega):(1:ℝ)≤y)
 refine⟨m,hm,hb,((le_add_of_nonneg_right (norm_nonneg _)).trans ht).trans aj,?_⟩
 rw[d4,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
 have an:=(le_add_of_nonneg_left (aU _ _)).trans ht
 exact(mul_le_mul_of_nonneg_left an hc).trans (ml hy hp (by decide) f6)
lemma mm(hy:100≤y)(hp:av y*y^2≤P)
  (hr:finrank ℝ E≤d)(hc:0≤c)(f6:c≤(y:ℝ))
  (ha:bL A P (bn P)):
  eb (jc A c) d y:=by
 obtain⟨f,hf⟩:=ag.rI A hr ha
 have aP:1≤av y:=Nat.cast_pos.mp (cI (by omega))
 have hl:=(Nat.le_mul_of_pos_right (av y) (pow_pos (by omega:0<y) 2)).trans hp
 let r6 (v:{v:List J//v.length≤av y}):
   {v:List J//v.length≤P}:=⟨v.val,v.property.trans hl⟩
 refine⟨fun v=>f (r6 v),fun u v mz=> ?_⟩
 rw[d4,d4,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
 refine(mul_le_mul_of_nonneg_left (hf (r6 u) (r6 v) mz).2 hc).trans ?_
 rw[mul_left_comm]
 have hx:=ml (e:=200) hy hp (by decide) f6
 refine(mul_le_mul_of_nonneg_left hx (by norm_num:(0:ℝ)≤2)).trans ?_
 have ht:2≤av y:=
  le_trans (by omega:2≤y) (le_self_pow₀ (by omega) (by decide))
 rw[←mul_div_assoc,mul_one,div_le_one (Nat.cast_pos.mpr aP)]
 exact_mod_cast ht
variable[Fintype J]{w:J→ℝ}
lemma b4.t9(p:b4 A w n (aC n) d ((n:ℝ)^1000000000) h)
  (s:aR r n)(hh:1000000000000/r<h)(hd:(d:ℝ)≤2/h)(fM:1≤d)
  (ha:bL A (aC n) (bn (aC n))):
  ∃c:ℝ,mb (jc A c) w (cp r) (cv (cp r)):=by
 let y:=cv (cp r)
 let z:=∑i,w i* ‖A.aB i‖^2
 have dU:=(s.kI hh).1
 have hy:(100:ℝ)≤y:=by exact_mod_cast s.fm
 have hz:h/5≤z:=by
  have aj:(1:ℝ)≤d:=by exact_mod_cast fM
  refine le_trans ?_ p.dx
  linarith only[mul_le_mul_of_nonneg_right aj dU.le,
   mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)) dU.le]
 obtain⟨c,hc,f6,he⟩:=iG (by positivity) (lt_of_lt_of_le (by positivity) hz)
  (i6 hy dU (s.nJ hh) hz)
 have qA:c≤(y:ℝ):=by linarith only[f6,hy]
 have hr:=p.jY.trans (s.jY hh hd)
 refine⟨c,p.nn,p.aT,?_,?_,?_,kL s.fm s.g9
  (aR.p7 hr) hc qA ha,mm s.fm s.g9 hr hc qA ha⟩
 ·intro a
  change ‖c•A.aB a‖ ≤(y:ℝ)
  rw[norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  exact(mul_le_mul_of_nonneg_left (p.c6 a) hc).trans (by linarith only[f6])
 ·change ‖∑i,w i•c•A.aB i‖ ≤_
  rw[iH _ _ hc]
  have hp:(2:ℝ)≤aC n:=by linarith only[s.fY.bR]
  have hm:=p.pX.trans (dn hp (le_rfl:20≤20))
  exact(mul_le_mul_of_nonneg_left hm hc).trans (ml s.fm s.g9 (by decide) qA)
 ·exact(fE w A.aB c).trans he
lemma b4.ma(p:b4 A w n (aC n) d ((n:ℝ)^1000000000) h)
  (s:aR r n)(hh:1000000000000/r<h)(hd:(d:ℝ)≤2/h)(fM:1≤d)
  (ha:bL A (aC n) (bn (aC n)))
  (hs:d<2000000000000000):False:=by
 have hp:(2:ℝ)≤aC n:=by linarith only[s.fY.bR]
 have hl:0<log n:=by linarith only[s.aO]
 obtain⟨aP,aj,_⟩:=s.kI hh
 exact ag.g2 A w s.fY p.jY (s.o1 (s.jY hh hd) hs)
  (iF s.fY hl aj fM) p.nn p.aT p.dX (p.pX.trans (dn hp (by decide)))
  ((le_add_of_nonneg_right (by positivity)).trans p.dx) ha
end
end aI
end
section
namespace aI
open ab ag Real Module
def nR(r:ℕ):Prop:=
 ∀{J E:Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A:ak J E} {w:J→ℝ} {n:ℕ},
   aR r n→mb A w r n→False
lemma o4(r:ℕ):nR r:=by
 induction r using Nat.strong_induction_on with
 | h r ih=>
  intro J E _ _ _ _ A w n s l
  obtain⟨c,b⟩:=l.t5 s.bu
  obtain⟨h,Q,H,v,hh,hQ,hd,hv⟩:=b.sP s l.sM
  obtain⟨B,p⟩:=hv.q0 s hh hd l.rL
  have hl:0<log n:=by linarith only[s.aO]
  refine p.f8 s.fY hl (s.kI hh).2.1 hd False ?_
  intro F _ _ _ C q ha
  by_cases hs:finrank ℝ Q<2000000000000000
  ·exact q.ma s hh hd hQ ha hs
  have hy:aR (cp r) (cv (cp r)):=⟨(le_of_not_gt hs).trans (s.jY hh hd),rfl⟩
  obtain⟨a,hc⟩:=q.t9 s hh hd hQ ha
  exact ih (cp r) s.cQ.2.2 hy hc
end aI
end
section
namespace aI
open ab du aF af b3 Equiv Real
noncomputable section
variable{X E:Type}[Fintype X][NormedAddCommGroup E][InnerProductSpace ℝ E]{S:Finset (Perm X)}{r n T:ℕ}
def cF(M:ey S E T)(hs:∀g∈S,g⁻¹∈S):ak S E where
 ao a:=lA M a.val
 aB a:=M.b a.val
 jv a:=⟨a.val⁻¹,hs _ a.property⟩
 lv a:=map_inv (lA M) a.val
variable(M:ey S E T)(hs:∀g∈S,g⁻¹∈S)
lemma q1(v:List S):
  (cF M hs).au v=lA M (v.map Subtype.val).prod:=by
 induction v with
 | nil=>simp[ak.au]
 | cons a v ih=>
  rw[List.map_cons,List.prod_cons,map_mul,←ih]
  rfl
lemma f0(v:List S):
  (cF M hs).al v=M.b (v.map Subtype.val).prod:=by
 induction v with
 | nil=>simp[ak.al,M.zero]
 | cons a v ih=>
  rw[List.map_cons,List.prod_cons,M.vd,ak.al,ih]
  rfl
lemma p9(hn:1≤n)(ht:av n≤T):
  ‖∑i,M.w i•(cF M hs).aB i‖ ≤1/(av n:ℝ):=by
 have ed:=cI hn
 have aj:1≤T:=(Nat.cast_pos.mp ed).trans_le ht
 have hm:=M.pC aj aj
 rw[Nat.cast_one,sqrt_one,one_mul,←one_div]at hm
 refine hm.trans (one_div_le_one_div_of_le ed ?_)
 exact(Nat.cast_le.mpr ht).trans
  (le_self_pow₀ (by exact_mod_cast aj) (by decide))
variable[DecidableEq X]
lemma nS(v:List S)(hv:v.length≤T):(v.map Subtype.val).prod∈ball S T:=by
 refine bl.mpr ⟨v.map Subtype.val,?_,?_,rfl⟩
 ·intro g hg
  obtain⟨a,_,rfl⟩:=List.mem_map.mp hg
  exact a.property
 ·rwa[List.length_map]
lemma mn(hn:Fintype.card X≤n)(ht:av n≤T)
  (ho:∀g∈ball S T,orderOf g≤(Fintype.card X)^2):
  (cF M hs).aJ (av n) n (1/(av n:ℝ)):=by
 refine(cF M hs).d7 Subtype.val (fun v hv=>
  (ho _ (nS v (hv.trans ht))).trans (Nat.pow_le_pow_left hn _)) ?_
 intro v _ he
 rw[q1,f0,he,map_one,M.zero,dy,norm_zero,zero_add]
 exact div_nonneg zero_le_one (Nat.cast_nonneg _)
lemma nT (ht:av n≤T)(hb:(ball S T).card≤128^(r^2)):
  eb (cF M hs) r n:=by
 let f:(ball S T)↪Fin (128^(r^2)):=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (ball S T))).toEmbedding.trans (Fin.castLEEmb hb)
 let val (v:{v:List S//v.length≤av n}):(ball S T):=
  ⟨(v.val.map Subtype.val).prod,nS _ (v.property.trans ht)⟩
 refine⟨fun v=>f (val v),fun u v mz=> ?_⟩
 have he:(u.val.map Subtype.val).prod=(v.val.map Subtype.val).prod:=
  congrArg Subtype.val (f.injective mz)
 rw[f0,f0,he,sub_self,norm_zero]
 exact zero_le_one
lemma nU(a:dA S)(s:aR r n)
  (hn:2*(Fintype.card X)^2≤n)(ht:av n≤T)
  (ed:(Fintype.card X)^10≤T)
  (hm:¬dZ S (T^40))(ho:∀g∈ball S T,orderOf g≤(Fintype.card X)^2):
  128^(r^2)<(ball S T).card:=by
 have aP:=(by decide:2≤10^16).trans a.aA
 have hx:Fintype.card X≤n:=
  (le_self_pow₀ (by omega:1≤Fintype.card X) (by decide:2≠0)).trans
    ((Nat.le_mul_of_pos_left _ (by decide)).trans hn)
 unfold dZ at hm
 push Not at hm
 obtain⟨y,hy,dg⟩:=hm
 obtain⟨M⟩:=lr a.symm aP ed a.wh a.wg y hy dg
 apply lt_of_not_ge
 intro hb
 refine o4 r (A:=cF M a.symm) (w:=M.w) s
  ⟨M.nn,M.aT,?_,p9 M a.symm (by omega) ht,M.ei,
    mn M a.symm hx ht ho,nT M a.symm ht hb⟩
 intro i
 exact(M.bound i).trans (by exact_mod_cast hn)
end
end aI
end
section
namespace aI
open Real aF af
noncomputable section
def cN(K:ℕ):=200*K*1000000000000000000
def px:=⌈exp (2000000000000000:ℝ)⌉₊
variable{m n r K:ℕ}{H:ℝ}
lemma kb(hk:1≤K):10≤cN K:=by
 unfold cN
 omega
lemma k8(hm:px≤ m):2000000000000000≤log m:=by
 have h:exp (2000000000000000:ℝ)≤ m:=(Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
 simpa only[log_exp]using log_le_log (exp_pos _) h
lemma nV(hm:px≤ m)(hk:1≤K)
  (hr:r=K*⌈log m⌉₊):aR r (cv r):=by
 have hh:=(k8 hm).trans (Nat.le_ceil (log m))
 refine⟨?_,rfl⟩
 rw[hr]
 exact le_trans (by exact_mod_cast hh:2000000000000000≤⌈log m⌉₊)
  (Nat.le_mul_of_pos_left _ hk)
lemma o5(hm:2≤ m)(hl:1≤log m)(hk:1≤K)
  (hr:r=K*⌈log m⌉₊)(s:aR r n):2*m^2≤n:=by
 have hn:0<n:=lt_of_lt_of_le (by decide) s.bu
 have hh:log m≤r:=(Nat.le_ceil _).trans (Nat.cast_le.mpr (hr.symm▸
  Nat.le_mul_of_pos_left _ hk))
 apply Nat.cast_le (α:=ℝ) |>.mp
 rw[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 apply(log_le_log_iff (by positivity) (by positivity)).mp
 rw[log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
 linarith only[hh,s.bm,hl,log_two_lt_d9]
lemma o6(hm:2≤ m)(hl:1≤log m)
  (hr:r=K*⌈log m⌉₊)(s:aR r n):
  av n≤ m^(cN K):=by
 have hn:=cI (show 1≤n by have:=s.bu;omega)
 have cX:0<(m:ℝ):=by positivity
 apply Nat.cast_le (α:=ℝ) |>.mp
 rw[Nat.cast_pow]
 apply(log_le_log_iff hn (pow_pos cX _)).mp
 rw[av,Nat.cast_pow,log_pow,log_pow,cN,s.eq,cv,Nat.cast_pow,log_pow]
 push_cast
 have hu:(r:ℝ)≤K*(2*log m):=by
  rw[hr,Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact(Nat.ceil_lt_add_one (by linarith only[hl]:0≤log m)).le.trans (by linarith)
 have ht:=mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) r)
 linarith only[hu,ht,Nat.cast_nonneg (α:=ℝ) r]
lemma nW(hl:1≤log m)(hk:1≤K)(hh:H≤K)
  (hr:r=K*⌈log m⌉₊):
  H*(log m)^2≤log ((128^(r^2):ℕ):ℝ):=by
 rw[Nat.cast_pow,log_pow,Nat.cast_pow,Nat.cast_ofNat]
 have aj:(1:ℝ)≤K:=by exact_mod_cast hk
 have an:1≤log 128:=by
  have ht:=log_le_log (by norm_num:(0:ℝ)<2^2) (by norm_num:(2:ℝ)^2≤128)
  rw[log_pow,Nat.cast_ofNat]at ht
  linarith only[ht,log_two_gt_d9]
 have hb:(K:ℝ)*log m≤r:=by
  rw[hr,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
 refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) an)
 refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb 2)
 rw[mul_pow]
 exact mul_le_mul_of_nonneg_right (hh.trans (le_self_pow₀ aj (by decide))) (sq_nonneg _)
lemma ia(hk:1≤K)(hh:H≤K):
  el H (cN K) px:=by
 intro X _ _ S m hm a u0 ho
 have cX:2≤ m:=(by decide:2≤10^16).trans a.aA
 have hl:1≤log m:=by linarith only[k8 hm]
 let r:=K*⌈log m⌉₊
 have s:aR r (cv r):=nV hm hk rfl
 have hb:=nU a s (o5 cX hl hk rfl s) (o6 cX hl rfl s)
  (Nat.pow_le_pow_right (by omega:0< m) (kb hk)) u0 ho
 exact(nW hl hk hh rfl).trans
  (log_le_log (Nat.cast_pos.mpr (pow_pos (by decide) _)) (Nat.cast_le.mpr hb.le))
lemma kM(H:ℝ)(hp:0<H):
  ∃b kv:ℕ,1≤b∧aF.el H b kv:=by
 have hk:1≤⌈H⌉₊:=Nat.ceil_pos.mpr hp
 exact⟨cN ⌈H⌉₊,px,(by decide:1≤10).trans (kb hk),
  ia hk (Nat.le_ceil _)⟩
end
end aI
end
end
end aa
end
namespace aa.Br
open Finset Real Equiv b3 af aF
lemma q2{H:ℝ}{b j d:ℕ}(hp:0<H)(ho:fQ (2*H+2) j d)
  (hb:el H b d){V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
  (h:dA S)(hd:d≤Fintype.card V)(hx:2*H+3≤log (Fintype.card V)){c:ℕ}
  (hc:b*40+b+j+400≤c):dZ S (Fintype.card V^c)∨
    H*log (Fintype.card V)≤bm S (Fintype.card V^c):=by
 have hn:1≤Fintype.card V:=(by decide:1≤10^16).trans h.aA
 have up:∀{a},a≤c→Fintype.card V^a≤Fintype.card V^c:=Nat.pow_le_pow_right hn
 by_cases q3:dZ S ((Fintype.card V^b)^40)
 ·rw[←pow_mul]at q3
  exact Or.inl (q3.eN (up (by omega)))
 by_cases bound:∀g∈ball S (Fintype.card V^b),orderOf g≤Fintype.card V^2
 ·refine Or.inr (le_trans ?_ (aS.mv S h.aO (up (by omega:b≤c))))
  apply(le_div_iff₀ (show 0<log (Fintype.card V:ℝ) by linarith only[h.aO])).mpr
  rw[mul_assoc,←sq]
  exact hb S hd h q3 bound
 push Not at bound
 obtain⟨g,hg,hl⟩:=bound
 have q4:=ho S hd h _ (one_le_pow₀ hn) g hg hl
 rw[←pow_add]at q4
 rcases q4 with ua | oJ
 ·have hh:=lF h (one_le_pow₀ hn) ua
  rw[←pow_add]at hh
  exact Or.inl (hh.eN (up (by omega)))
 ·exact Or.inr ((fR rfl h hp hx oJ).trans
   (aS.mv S h.aO (up (by omega))))
end aa.Br
open Finset Real Equiv aa aa.af aa.aF in
open scoped Pointwise in
theorem OMA.solution:OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3.H1:=by
  intro H
  have hp:0< max H 1:=lt_max_of_lt_right one_pos
  obtain⟨b,ub,_,hb⟩:=aI.kM (max H 1) hp
  obtain⟨j,uc,ho⟩:=ah.nx (by linarith only[hp]:0<2*max H 1+2)
  refine⟨b*40+b+j+400,
    ub+uc+10^16+⌈exp (max 100000000 (2*max H 1+3))⌉₊, ?_⟩
  intro n hn S hs hS
  have hc:Fintype.card (Fin n)=n:=Fintype.card_fin n
  have h0:0<(n:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hr:max 100000000 (2*max H 1+3)≤log (n:ℝ):=
    (le_log_iff_exp_le h0).mpr (Nat.ceil_le.mp (le_trans (Nat.le_add_left _ _) hn))
  obtain⟨hL,hx⟩:=max_le_iff.mp hr
  obtain⟨T,hT,wW,u3,u4,h9⟩:=b3.qn (by omega) hS
  have uq:T⊆S:=fun g hg=>by
    rcases mem_union.mp (hT hg)with h | h
    ·exact h
    ·simpa only[inv_inv]using hs _ (mem_inv'.mp h)
  have h:dA T:=⟨wW,u4,u3,h9,by omega,by rwa[hc]⟩
  have eI:∀W,(insert 1 T)^W⊆(insert 1 S)^W:=fun W=>
    pow_subset_pow_left (insert_subset_insert 1 uq)
  have vu:=Br.q2 (d:=ub+uc) hp
    (fun{X} _ _ P h1=>ho P ((Nat.le_add_left _ _).trans h1))
    (fun{X} _ _ P h1=>hb P ((Nat.le_add_right _ _).trans h1)) h (by omega) (by rwa[hc]) le_rfl
  rw[Br.l7 (by rw[hc];linarith only[hL]),Br.oV,hc]at vu
  refine vu.imp (fun h1 g hg=>eI _ (h1 g hg)) fun h1=> ?_
  have h2:(0:ℝ)<#((insert 1 T)^n^(b*40+b+j+400)):=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem_pow (mem_insert_self 1 T)⟩)
  refine le_trans ?_ (h1.trans (log_le_log h2 (Nat.cast_le.mpr (card_le_card (eI _)))))
  rw[mul_assoc,←sq]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

