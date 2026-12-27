import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3_H4_R1

/-
Credit: @GusEllerm
This file contains a shortened port of parts of the Lean proof of the polynomial diameter bound for alternating groups by
Matija Bucić, https://github.com/mbucic4/polynomial-diameter-palomar (commit 9834e442632fb44b1041533d8567e115e70bf31a,
folder BabaiDiameter/), licensed under the Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0. Changes: ported to
Lean 4.33.1, merged into one file, only the needed declarations kept, comments removed, names and layout shortened.
The bridge to the statement of this step at the end of the file is new.
-/
section
namespace ab
section
open Finset
namespace ak
variable{A B G C:Type*}[Fintype A][Fintype B][Fintype G][Fintype C]
def sq(f:B→ℝ):ℝ:=∑z,(f z)^2
end ak
end
section
namespace bH
open Finset
variable{α:Type*}[DecidableEq α]
def dN(A:Finset α)(f:α→ℝ):ℝ:=
 ∑x∈A,∑y∈A.erase x,f x*f y
lemma jx(A:Finset α)(f:α→ℝ):
  dN A f=(∑x∈A,f x)^2-∑x∈A,f x^2:=by
 unfold dN
 rw[sq,sum_mul,←sum_sub_distrib]
 apply sum_congr rfl
 intro x hx
 rw[←mul_sum,←sum_erase_add _ f hx]
 ring
lemma jy(A:Finset α)(f:α→ℝ):
  (A.card:ℝ)*dN A f≤((A.card:ℝ)-1)*(∑x∈A,f x)^2:=by
 have cs:=sum_mul_sq_le_sq_mul_sq A (fun _=>(1:ℝ)) f
 simp only[one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one]at cs
 rw[jx]
 linarith only[cs]
lemma eU(U:Finset α)(k:ℕ)(f:Finset α→α→ℝ):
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
def pZ(f:Finset α→ℝ)(S:Finset α):=∑x∈S,f (S.erase x)
def jz(U:Finset α)(f:Finset α→ℝ)(R:Finset α):=
 ∑x∈U\R,f (insert x R)
private lemma oE(f:Finset α→ℝ){B:Finset α}{x:α}(hx:x∉B):
  pZ f (insert x B)=f B+∑y∈B,f (insert x (B.erase y)):=by
 unfold pZ
 rw[sum_insert hx,erase_insert hx]
 congr 1
 apply sum_congr rfl
 intro y hy
 rw[erase_insert_of_ne (show x≠y from fun h=>hx (h.symm▸hy))]
lemma gQ (U : Finset α) (k : ℕ) (f : Finset α → ℝ) :
  (∑S∈U.powersetCard (k+2),(pZ f S)^2)=
    ((U.card - (k+1) : ℕ) : ℝ) * (∑ B ∈ U.powersetCard (k+1), f B ^ 2) +
      ∑R∈U.powersetCard k,dN (U\R) (fun x=>f (insert x R)):=by
 let g:=fun(B:Finset α) (y:α)=>∑x∈U\B,f B*f (insert x (B.erase y))
 calc
  _=∑S∈U.powersetCard (k+2),∑x∈S,f (S.erase x)*pZ f S:=by
   apply sum_congr rfl
   intro S _
   rw[←sum_mul,sq]
   rfl
  _=∑B∈U.powersetCard (k+1),∑x∈U\B,
          f ((insert x B).erase x)*pZ f (insert x B):=
    eU U (k+1) (fun S x=>f (S.erase x)*pZ f S)
  _=∑B∈U.powersetCard (k+1),
          (((U.card-(k+1):ℕ):ℝ)*(f B)^2+∑y∈B,g B y):=by
   apply sum_congr rfl
   intro B hB
   have hc:(U\B).card=U.card-(k+1):=by
    rw[card_sdiff_of_subset (mem_powersetCard.mp hB).1,(mem_powersetCard.mp hB).2]
   have rD:((U.card-(k+1):ℕ):ℝ)*(f B)^2=
          ∑_x∈U\B,f B^2:=by rw[sum_const,hc,nsmul_eq_mul]
   unfold g
   rw[rD,sum_comm (s:=B),←sum_add_distrib]
   apply sum_congr rfl
   intro x hx
   have hn:=(mem_sdiff.mp hx).2
   rw[erase_insert hn,oE f hn,mul_add,mul_sum,sq]
  _=_:=by
   rw[sum_add_distrib,←mul_sum,eU U k g]
   congr 1
   apply sum_congr rfl
   intro R _
   unfold dN
   apply sum_congr rfl
   intro y hy
   unfold g
   rw[erase_insert (mem_sdiff.mp hy).2,sdiff_insert]
lemma jA(U:Finset α)(k:ℕ)(hk:k+2≤U.card)
  (f:Finset α→ℝ):
  ((U.card - k : ℕ) : ℝ) * (∑ S ∈ U.powersetCard (k+2), (pZ f S)^2) ≤
    ((U.card - k : ℕ) : ℝ) * (((U.card - (k+1) : ℕ) : ℝ) *
      ∑B∈U.powersetCard (k+1),f B^2)+
    ((U.card-(k+1):ℕ):ℝ)*(∑R∈U.powersetCard k,(jz U f R)^2):=by
 rw[gQ,mul_add]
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
 have h:=jy (U\R) (fun x=>f (insert x R))
 rw[hc,hq]at h
 exact h
lemma eF(U:Finset α)(k:ℕ):
  ((U.powersetCard (k+1)).card : ℝ) * ((k+1 : ℕ) : ℝ) =
    ((U.powersetCard k).card:ℝ)*((U.card-k:ℕ):ℝ):=by
 have h:=eU U k (fun _ _=>1)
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
private lemma qt{a b c j r q m x y z:ℝ}
  (ha:0<a)(hb:0<b)(hc:0<c)(hj:0<j)(hm:0< m)
  (ry:a*j=b*q)(xw:b*r=c*m)
  (h:m*x≤ m*(q*y)+q*z):
  x/j^2/a≤1/j*(y/b)+r/j*(z/m^2/c):=by
 have hx:m*a*j^2*(x/j^2/a)=m*x:=by
  calc
   _=m*(x/j^2/a*a*j^2):=by ring
   _=_:=by rw[div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ (pow_ne_zero 2 hj.ne')]
 have hy:m*a*j^2*(1/j*(y/b))=m*(q*y):=by
  calc
   _=m*(a*j)*(1/j*j)*(y/b):=by ring
   _=m*(b*q)*1*(y/b):=by rw[ry,div_mul_cancel₀ _ hj.ne']
   _=m*(q*(y/b*b)):=by ring
   _=_:=by rw[div_mul_cancel₀ _ hb.ne']
 have hz:m*a*j^2*(r/j*(z/m^2/c))=q*z:=by
  calc
   _=m*(a*j)*(r/j*j)*(z/m^2/c):=by ring
   _=m*(b*q)*r*(z/m^2/c):=by rw[ry,div_mul_cancel₀ _ hj.ne']
   _=q*(b*r)*m*(z/m^2/c):=by ring
   _=q*(c*m)*m*(z/m^2/c):=by rw[xw]
   _=q*(z/m^2/c*c*m^2):=by ring
   _=_:=by rw[div_mul_cancel₀ _ hc.ne',div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
 apply(mul_le_mul_iff_right₀ (show 0< m*a*j^2 by positivity)).mp
 rw[mul_add,hx,hy,hz]
 exact h
noncomputable def aw(U:Finset α)(t:ℕ)(f:Finset α→ℝ):ℝ:=
 (∑S∈U.powersetCard t,f S^2)/(U.powersetCard t).card
noncomputable def up(t:ℕ)(f:Finset α→ℝ)(S:Finset α):ℝ:=pZ f S/t
noncomputable def cR(U:Finset α)(t:ℕ)(f:Finset α→ℝ)(S:Finset α):ℝ:=
 jz U f S/(U.card-t:ℕ)
private lemma jB{β:Type*}(S:Finset β)(f:β→ℝ)(r:ℝ):
  (∑x∈S,(f x/r)^2)=(∑x∈S,f x^2)/r^2:=by
 simp only[div_pow]
 simp only[div_eq_mul_inv,sum_mul]
lemma gh(U:Finset α)(k:ℕ)(hk:k+2≤U.card)
  (f:Finset α→ℝ):
  aw U (k+2) (up (k+2) f)≤
   1/((k+2:ℕ):ℝ)*aw U (k+1) f+
   ((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)*aw U k (cR U k f):=by
 have hp (t:ℕ) (ht:t≤U.card):0<((U.powersetCard t).card:ℝ):=
  Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr ht))
 unfold aw up cR
 rw[jB,jB]
 exact qt (hp _ hk) (hp (k+1) (by omega)) (hp k (by omega))
  (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  (eF U (k+1)) (eF U k) (jA U k hk f)
end bH
end
section
open Finset
namespace aL
variable{ι α:Type*}[DecidableEq ι][Fintype ι][Fintype α]
def bo(f:(ι→α)→ℝ):Prop:=
 ∀i z,∑a,f (Function.update z i a)=0
private lemma oF(i:ι)(f:(ι→α)→ℝ)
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
  have tV (a:α):Function.update (e.symm (b,y)) i a=e.symm (a,y):=by
   funext j
   by_cases hj:j=i
   ·subst j;simp[e,Equiv.funSplitAt]
   ·simp[e,Equiv.funSplitAt,hj]
  simpa only[tV]using h (e.symm (b,y))
variable[DecidableEq α]
private lemma rE{f:(ι→α)→ℝ}(hf:bo f)
  (S:ι→Finset α)(i:ι):
  ∑z∈Fintype.piFinset (Function.update S i univ),f z=0:=by
 classical
 let U:=Fintype.piFinset (Function.update S i univ)
 have hu:(univ:Finset (ι→α)).filter (·∈U)=U:=by ext;simp
 change∑z∈U,f z=0
 rw[←hu,sum_filter]
 apply oF i
 intro z
 have sZ (a:α):Function.update z i a∈U↔z∈U:=by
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
 ·simp only[sZ,hz,ite_true,hf i z]
 ·simp only[sZ,hz,ite_false,sum_const_zero]
lemma rF{f:(ι→α)→ℝ}(hf:bo f)
  (S:ι→Finset α)(i:ι)(B:Finset α):
  (∑z∈Fintype.piFinset (Function.update S i Bᶜ),f z)=
    -∑z∈Fintype.piFinset (Function.update S i B),f z:=by
 let R:=Function.update S i (univ:Finset α)
 have tV (E:Finset α):
   Fintype.piFinset (Function.update S i E)=
   (Fintype.piFinset R).filter (fun z=>z i∈E):=by
  have h:E⊆R i:=by simp[R]
  simpa only[R,Function.update_idem]using
   Fintype.piFinset_update_eq_filter_piFinset_mem R i h
 rw[tV Bᶜ,tV B,eq_neg_iff_add_eq_zero,add_comm]
 simp only[mem_compl,sum_filter_add_sum_filter_not]
 exact rE hf S i
lemma jC{f:(ι→α)→ℝ}(hf:bo f)(B:Finset α):
  (∑z∈Fintype.piFinset (fun _:ι=>Bᶜ),f z)=
  (-1:ℝ)^Fintype.card ι*∑z∈Fintype.piFinset (fun _:ι=>B),f z:=by
 let S (T:Finset ι) (j:ι):=if j∈T then Bᶜ else B
 have tV (T:Finset ι):
   (∑z∈Fintype.piFinset (S T),f z)=
   (-1:ℝ)^T.card*∑z∈Fintype.piFinset (fun _:ι=>B),f z:=by
  induction T using Finset.induction_on with
  | empty=>simp[S]
  | @insert i T hi ih=>
   have ay:Function.update (S T) i Bᶜ=S (insert i T):=by
    funext j
    by_cases hj:j=i
    ·subst j;simp[S]
    ·simp[S,hj]
   have aF:Function.update (S T) i B=S T:=by
    funext j
    by_cases hj:j=i
    ·subst j;simp[S,hi]
    ·simp[hj]
   have step:=rF hf (S T) i B
   rw[ay,aF,ih]at step
   rw[step,card_insert_of_notMem hi,pow_succ,mul_neg_one,neg_mul]
 simpa[S]using tV univ
def e9(Y:Finset α)(x:ι→α):Finset α:=Y∪univ.image x
def aK(Y:Finset α)(f:(ι→α)→ℝ):Prop:=
 ∀z,f z≠0→Function.Injective z∧∀i,z i∉Y
omit [Fintype α]in
lemma kK{Y:Finset α}{f:(ι→α)→ℝ}(hs:aK Y f)
  (x:ι→α):
  (∑z∈Fintype.piFinset (fun _:ι=>e9 Y x),f z)=
    ∑σ:Equiv.Perm ι,f (x∘σ):=by
 symm
 refine sum_bij_ne_zero (fun σ _ _=>x∘σ) ?_ ?_ ?_ ?_
 ·intro σ _ _
  refine Fintype.mem_piFinset.mpr ?_
  intro i
  exact mem_union_right _ (mem_image_of_mem x (mem_univ (σ i)))
 ·intro σ _ jk τ _ _ jD
  have mR:=(hs (x∘σ) jk).1
  have hx:Function.Injective x:=by
   intro i j wa
   have h:σ.symm i=σ.symm j:=mR (by simpa using wa)
   exact σ.symm.injective h
  exact Equiv.ext (fun i=>hx (congrFun jD i))
 ·intro z hz dn
  obtain⟨mR,wb⟩:=hs z dn
  have ex (i:ι):∃j,x j=z i:=by
   have h:z i∈e9 Y x:=Fintype.mem_piFinset.mp hz i
   obtain⟨j,_,hj⟩:=mem_image.mp ((mem_union.mp h).resolve_left (wb i))
   exact⟨j,hj⟩
  choose r hr using ex
  have vb:Function.Injective r:=by
   intro i j he
   exact mR ((hr i).symm.trans ((congrArg x he).trans (hr j)))
  let σ:=Equiv.ofBijective r vb.bijective_of_finite
  have jD:x∘σ=z:=funext hr
  exact⟨σ,mem_univ _,by rw[jD];exact dn,jD⟩
 ·intros;rfl
noncomputable def af(Y:Finset α)(f:(ι→α)→ℝ)(x:ι→α):ℝ:=
 ∑z∈Fintype.piFinset (fun _:ι=>(e9 Y x)ᶜ),f z
lemma oG{Y:Finset α}{f:(ι→α)→ℝ}
  (hf:bo f)(hs:aK Y f)(x:ι→α):
  af Y f x=(-1:ℝ)^Fintype.card ι*∑σ:Equiv.Perm ι,f (x∘σ):=by
 rw[af,jC hf,kK hs]
omit [DecidableEq α]in
private lemma oH(σ:Equiv.Perm ι)(f:(ι→α)→ℝ):
  ∑x,f (x∘σ)^2=∑x,f x^2:=by
 exact(σ.symm.arrowCongr (Equiv.refl α)).sum_comp (fun x=>f x^2)
lemma kL{Y:Finset α}{f:(ι→α)→ℝ}
  (hf:bo f)(hs:aK Y f):
  ∑x,af Y f x^2≤
   ((Fintype.card ι).factorial:ℝ)^2*∑x,f x^2:=by
 let d:ℝ:=(Fintype.card ι).factorial
 have qu (x:ι→α):
   af Y f x^2≤d*∑σ:Equiv.Perm ι,f (x∘σ)^2:=by
  rw[oG hf hs x,mul_pow,←pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow,
   one_mul]
  have cs:=sum_mul_sq_le_sq_mul_sq univ (fun _:Equiv.Perm ι=>(1:ℝ))
   (fun σ=>f (x∘σ))
  simpa only[one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,
   Fintype.card_perm,d]using cs
 calc
  _≤∑x,d*∑σ:Equiv.Perm ι,f (x∘σ)^2:=
   sum_le_sum fun x _=>qu x
  _=_:=by
   rw[←mul_sum,sum_comm]
   simp only[oH,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,d]
   rw[sq,mul_assoc]
variable{κ J:Type*}[DecidableEq κ][Fintype κ][DecidableEq J][Fintype J]
def aU(e:J⊕ι≃κ)(α:Type*):
  (κ→α)≃(J→α)×(ι→α):=
 (e.symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow J ι α)
omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [Fintype α]
  [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J]in
private lemma fG(e:J⊕ι≃κ)(y:J→α)(z:ι→α)(j:J):
  (aU e α).symm (y,z) (e (.inl j))=y j:=by
 simp[aU]
omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [Fintype α]
  [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J]in
private lemma dv(e:J⊕ι≃κ)(y:J→α)(z:ι→α)(i:ι):
  (aU e α).symm (y,z) (e (.inr i))=z i:=by
 simp[aU]
def dq(e:J⊕ι≃κ)(f:(κ→α)→ℝ)(y:J→α)(z:ι→α):ℝ:=
 f ((aU e α).symm (y,z))
omit [Fintype ι] [DecidableEq α] [Fintype κ] [DecidableEq J] [Fintype J]in
lemma gR{f:(κ→α)→ℝ}(hf:bo f)
  (e:J⊕ι≃κ)(y:J→α):bo (dq e f y):=by
 intro i z
 refine Eq.trans ?_ (hf (e (.inr i)) ((aU e α).symm (y,z)))
 apply sum_congr rfl
 intro a _
 apply congrArg f
 funext j
 obtain⟨q,rfl⟩:=e.surjective j
 cases q with
 | inl t=>
  rw[fG,Function.update_of_ne (by simp),fG]
 | inr t=>
  by_cases ht:t=i
  ·subst t;rw[dv,Function.update_self,Function.update_self]
  ·rw[dv,Function.update_of_ne ht,Function.update_of_ne (by simp[ht]),dv]
omit [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq κ] [DecidableEq J] [DecidableEq ι]in
lemma eN{f:(κ→α)→ℝ}(hz:∀x,f x≠0→Function.Injective x)
  (e:J⊕ι≃κ)(y:J→α):aK (univ.image y) (dq e f y):=by
 intro z h
 have inj:=hz ((aU e α).symm (y,z)) h
 constructor
 ·intro i j he
  have jD:=inj ((dv e y z i).trans (he.trans (dv e y z j).symm))
  exact Sum.inr.inj (e.injective jD)
 ·intro i hi
  obtain⟨j,_,he⟩:=mem_image.mp hi
  have jD:=inj ((fG e y z j).trans (he.trans (dv e y z i).symm))
  exact Sum.inl_ne_inr (e.injective jD)
noncomputable def cU(eO d3:J⊕ι≃κ)(f:(κ→α)→ℝ)(x:κ→α):ℝ:=
 let y:=(aU eO α x).1
 let z:=(aU eO α x).2
 af (univ.image y) (dq d3 f y) z/
  ((Fintype.card α-Fintype.card κ).descFactorial (Fintype.card ι):ℝ)
omit [DecidableEq ι] [Fintype α] [DecidableEq κ] [DecidableEq J]in
lemma jl(eO:J⊕ι≃κ)(x:κ→α):
  e9 (univ.image (aU eO α x).1) (aU eO α x).2=
   univ.image x:=by
 ext a
 simp only[e9,mem_union,mem_image,mem_univ,true_and]
 constructor
 ·rintro(⟨j,hj⟩ | ⟨i,hi⟩)
  ·exact⟨eO (.inl j),hj⟩
  ·exact⟨eO (.inr i),hi⟩
 ·rintro⟨k,hk⟩
  obtain⟨j,rfl⟩:=eO.surjective k
  cases j with
  | inl j=>exact Or.inl ⟨j,hk⟩
  | inr i=>exact Or.inr ⟨i,hk⟩
omit [DecidableEq κ] [DecidableEq J]in
lemma gv{f:(κ→α)→ℝ}(hz:∀x,f x≠0→Function.Injective x)
  (eO d3:J⊕ι≃κ)(x:κ→α)(hx:Function.Injective x):
  cU eO d3 f x=
   (∑z:ι↪↥(univ.image x)ᶜ,
     dq d3 f (aU eO α x).1 (fun i=>(z i).val))/
   (Fintype.card (ι↪↥(univ.image x)ᶜ):ℝ):=by
 unfold cU af
 dsimp only
 rw[jl,Fintype.card_embedding_eq,Fintype.card_coe,card_compl,
   card_image_of_injective _ hx,card_univ]
 congr 1
 symm
 refine sum_bij_ne_zero (fun z _ _ i=>(z i).val) ?_ ?_ ?_ ?_
 ·intro z _ _
  exact Fintype.mem_piFinset.mpr (fun i=>(z i).property)
 ·intro z _ _ w _ _ he
  exact Function.Embedding.ext fun i=>Subtype.ext (congrFun he i)
 ·intro z qv dn
  have hi:=(eN hz d3 (aU eO α x).1 z dn).1
  let e:ι↪↥(univ.image x)ᶜ:=
   ⟨fun i=>⟨z i,Fintype.mem_piFinset.mp qv i⟩,
    fun _ _ h=>hi (congrArg Subtype.val h)⟩
  exact⟨e,mem_univ _,dn,rfl⟩
 ·intros;rfl
section s4
variable{Ω β:Type*}[Fintype β]
lemma kM(S:Finset Ω)(g:Ω→β→ℝ)(c:Ω→ℝ)(R:ℝ)
  (hc:∀ω∈S,0≤c ω)(hR:0≤R)
  (hb:∀ω∈S,∑x,(g ω x)^2≤(c ω)^2*R):
  ∑x,(∑ω∈S,g ω x)^2≤(∑ω∈S,c ω)^2*R:=by
 have oI (u:Ω) (hu:u∈S) (v:Ω) (hv:v∈S):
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
 exact sum_le_sum (fun v hv=>oI v hv u hu)
end s4
omit [DecidableEq α]in
lemma jE(f g:(κ→α)→ℝ)(R:ℝ)
  (hz:∀z,f z≠0→Function.Injective z)
  (hb:∑z,g z^2≤R*∑z,f z^2):
  (∑z:κ↪α,g z^2)≤R*∑z:κ↪α,f z^2:=by
 classical
 let val:=fun z:κ↪α=>(z:κ→α)
 let U:=(univ:Finset (κ↪α)).image val
 have eq (u:(κ→α)→ℝ):
   (∑z∈U,u z^2)=∑z:κ↪α,u z^2:=by
  unfold U
  rw[sum_image]
  intro a _ b _ h
  exact Function.Embedding.ext (fun i=>congrFun h i)
 have vc:(∑z∈U,f z^2)=∑z,f z^2:=by
  refine sum_subset (subset_univ _) ?_
  intro z _ h
  have he:f z=0:=by
   by_contra he
   exact h (mem_image.mpr ⟨⟨z,hz z he⟩,mem_univ _,rfl⟩)
  rw[he,zero_pow (by decide:2≠0)]
 rw[←eq,←eq,vc]
 exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
  (fun _ _ _=>sq_nonneg _)) hb
end aL
end
section
namespace c3
lemma l3{α ι:Type*}[Fintype α][Fintype ι](x y:ι↪α):
  ∃p:Equiv.Perm α,∀i,p (x i)=y i:=
 Equiv.Perm.exists_extending_pair x y x.injective y.injective
lemma mS{α ι:Type*}[Fintype α][Fintype ι]
  (B:Finset α)[DecidableEq α](x y:ι↪↥(Bᶜ)):
  ∃p:Equiv.Perm α,(∀a∈B,p a=a)∧∀i,p (x i).val=(y i).val:=by
 classical
 obtain⟨q,hq⟩:=l3 x y
 let r:=Equiv.refl {a:α//a∉Bᶜ}
 refine⟨Equiv.Perm.subtypeCongr (p:=fun a=>a∈Bᶜ) q r, ?_, ?_⟩
 ·intro a ha
  have hn:a∉Bᶜ:=by simpa using ha
  exact Equiv.Perm.subtypeCongr.right_apply q r hn
 ·intro i
  exact(Equiv.Perm.subtypeCongr.left_apply_subtype q r (x i)).trans
   (congrArg Subtype.val (hq i))
end c3
end
section
namespace ai
open Module.End Finset
open scoped RealInnerProductSpace
noncomputable section
variable{E F H:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][NormedAddCommGroup F][InnerProductSpace ℝ F][NormedAddCommGroup H][InnerProductSpace ℝ H]
lemma gS{ι:Type*}[Fintype ι]{T:E→ₗ[ℝ] E}
  (hs:T.IsSymmetric)(r:ι→ℝ)(hr:Function.Injective r)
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
lemma ee[FiniteDimensional ℝ E]
  {T:E→ₗ[ℝ] E}{S:F→ₗ[ℝ] F}
  (ht:T.IsSymmetric)(hs:S.IsSymmetric)
  (A:E→ₗ[ℝ] F)(hA:∀x,S (A x)=A (T x))
  {b:ℝ}(hb:0≤b)
  (he:∀(r:ℝ) (x:E),T x=r•x→ ‖A x‖ ≤b* ‖x‖)
  (x:E): ‖A x‖ ≤b* ‖x‖ :=by
 classical
 let v:Eigenvalues T→E:=fun i=>(ht.diagonalization x i).val
 have eP:x=∑i,v i:=by
  exact(ht.diagonalization.symm_apply_apply x).symm.trans
   (ht.diagonalization_symm_apply (ht.diagonalization x))
 have hv (i:Eigenvalues T):T (v i)=i.val•v i:=
  mem_eigenspace_iff.mp (ht.diagonalization x i).property
 have hw (i:Eigenvalues T):S (A (v i))=i.val•A (v i):=by
  rw[hA,hv,map_smul]
 have mR:Function.Injective (fun i:Eigenvalues T=>i.val):=Subtype.val_injective
 apply(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
 rw[eP,map_sum,mul_pow,gS ht _ mR v hv,
  gS hs _ mR (fun i=>A (v i)) hw,mul_sum]
 apply sum_le_sum
 intro i _
 rw[←mul_pow]
 exact(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mpr (he _ _ (hv i))
lemma cu{T:E→ₗ[ℝ] E}{U:H→ₗ[ℝ] H}
  (L:E→ₗ[ℝ] H)(hL:∀x,U (L x)=L (T x))
  {ξ:ℝ}(hU:∀z, ‖U z‖ ≤ξ* ‖z‖)
  {r:ℝ}{x:E}(he:T x=r•x)(hr:ξ< |r|):L x=0:=by
 by_contra hx
 have h:=hU (L x)
 rw[hL,he,map_smul,norm_smul,Real.norm_eq_abs]at h
 exact(mul_lt_mul_of_pos_right hr (norm_pos_iff.mpr hx)).not_ge h
lemma mT[FiniteDimensional ℝ E]
  {T:E→ₗ[ℝ] E}{S:F→ₗ[ℝ] F}{U:H→ₗ[ℝ] H}
  (ht:T.IsSymmetric)(hs:S.IsSymmetric)
  (D:E→ₗ[ℝ] F)(L:E→ₗ[ℝ] H)
  (hD:∀x,S (D x)=D (T x))(hL:∀x,U (L x)=L (T x))
  {ξ β:ℝ}(lr:0≤ξ)
  (hU:∀z, ‖U z‖ ≤ξ* ‖z‖)
  (hS:∀y, ‖S y‖ ≤ ‖y‖)
  (oJ:∀x, ‖D x‖ ≤ ‖x‖)
  (gT:∀x,L x=0→ ‖D x‖ ≤β* ‖x‖)
  (x:E): ‖S (D x)‖ ≤ max ξ β* ‖x‖ :=by
 have jD (u:E):S ((S.comp D) u)=(S.comp D) (T u):=
  congrArg S (hD u)
 refine ee ht hs (S.comp D) jD (lr.trans (le_max_left _ _)) ?_ x
 intro r u hu
 change ‖S (D u)‖ ≤_
 rcases le_or_gt |r| ξ with hr | hr
 ·rw[hD,hu,map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (hr.trans (le_max_left _ _)) (oJ u) (norm_nonneg _)
   (lr.trans (le_max_left _ _))
 ·have hz:=cu L hL hU hu hr
  exact(hS _).trans ((gT _ hz).trans
   (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
variable{G X Y:Type*}
abbrev aO (X:Type*):=EuclideanSpace ℝ X
def bm[Fintype G][Fintype X](w:G→ℝ)(a:G→Equiv.Perm X):
  aO X→ₗ[ℝ] aO X where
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
lemma bw[Fintype G][Fintype X](w:G→ℝ)(a:G→Equiv.Perm X)
  (f:aO X)(x:X):
  bm w a f x=∑g,w g*f (a g x):=rfl
lemma ef[Fintype G][Fintype X]
  (w:G→ℝ)(a:G→Equiv.Perm X)(inv:Equiv.Perm G)
  (hw:∀g,w (inv g)=w g)
  (ha:∀g x,a (inv g) (a g x)=x):(bm w a).IsSymmetric:=by
 intro f h
 rw[PiLp.inner_apply,PiLp.inner_apply]
 simp only[Real.inner_apply,bw,sum_mul,mul_sum]
 rw[sum_comm,sum_comm (s:=(univ:Finset X))]
 apply Fintype.sum_equiv inv
 intro g
 apply Fintype.sum_equiv (a g)
 intro x
 rw[hw,ha]
 ring
def pull[Fintype X][Fintype Y](p:X→Y):aO Y→ₗ[ℝ] aO X where
 toFun f:=WithLp.toLp 2 (fun i=>f (p i))
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma iI[Fintype G][Fintype X][Fintype Y]
  (w:G→ℝ)(a:G→Equiv.Perm X)(b:G→Equiv.Perm Y)
  (hs:(bm w b).IsSymmetric)
  (oK:∀y,∃p:X→Y,(∀g x,p (a g x)=b g (p x))∧∃z,p z=y)
  {ξ:ℝ}(lr:0≤ξ)
  (bW:∀u, ‖bm w a u‖ ≤ξ* ‖u‖)
  (f:aO Y): ‖bm w b f‖ ≤ξ* ‖f‖ :=by
 refine ee hs hs (bm w b) (fun _=>rfl) lr ?_ f
 intro r v hv
 rcases le_or_gt |r| ξ with hr | hr
 ·rw[hv,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
 have hz:v=0:=by
  ext y
  obtain⟨p,hp,z,rfl⟩:=oK y
  have jD (u:aO Y):bm w a (pull p u)=pull p (bm w b u):=by
   ext x
   change(∑g,w g*u (p (a g x)))=∑g,w g*u (b g (p x))
   simp only[hp]
  have h:=cu (pull p) jD bW hv hr
  exact congrArg (fun u:aO X=>u z) h
 simp[hz]
variable{V:Type*}{t s D:ℕ}
abbrev aa (V:Type*) (s:ℕ):=Fin s↪V
abbrev aR (V:Type*) (t:ℕ):={P:Finset V//P.card=t}
abbrev aM (V:Type*) (t s:ℕ):=aR V t×aa V s×aa V s
def ah(s:ℕ)(g:Equiv.Perm V):Equiv.Perm (aa V s):=
 (Equiv.refl (Fin s)).embeddingCongr g
def cI(t:ℕ)(g:Equiv.Perm V):Equiv.Perm (aR V t):=
 g.finsetCongr.subtypeEquiv (by intro P;simp[Equiv.finsetCongr_apply])
def aX(t s:ℕ)(g:Equiv.Perm V):Equiv.Perm (aM V t s):=
 (cI t g).prodCongr ((ah s g).prodCongr (ah s g))
lemma gU(g k:Equiv.Perm V)(h:∀x,k (g x)=x)(y:aM V t s):
  aX t s k (aX t s g y)=y:=by
 obtain⟨P,x,z⟩:=y
 have ht (v:aa V s):ah s k (ah s g v)=v:=
  Function.Embedding.ext fun i=>h (v i)
 have hp:cI t k (cI t g P)=P:=by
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
 change(cI t k (cI t g P),ah s k (ah s g x),
  ah s k (ah s g z))=_
 rw[hp,ht,ht]
def p0(p:aM (Fin D) t s)(z:aa V D):aM V t s:=
 (⟨p.1.val.map z,by rw[card_map,p.1.property]⟩,p.2.1.trans z,p.2.2.trans z)
lemma kN(p:aM (Fin D) t s)(g:Equiv.Perm V)(z:aa V D):
  p0 p (ah D g z)=aX t s g (p0 p z):=by
 apply Prod.ext
 ·apply Subtype.ext
  change p.1.val.map (ah D g z)=(p.1.val.map z).map g.toEmbedding
  rw[map_map]
  rfl
 ·apply Prod.ext<;>exact Function.Embedding.ext fun _=>rfl
lemma l4[Fintype V](hd:t+2*s≤D)(hn:D≤Fintype.card V)
  (y:aM V t s):
  ∃(p:aM (Fin D) t s) (z:aa V D),p0 p z=y:=by
 classical
 obtain⟨P,x,y⟩:=y
 let A:=P.val∪univ.map x∪univ.map y
 have ha:A.card≤D:=by
  have hx:(univ.map x).card=s:=by simp
  have hy:(univ.map y).card=s:=by simp
  have ay:=card_union_le P.val (univ.map x)
  have aF:=card_union_le (P.val∪univ.map x) (univ.map y)
  have hp:=P.property
  unfold A
  omega
 obtain⟨B,hB,eV⟩:=exists_superset_card_eq ha hn
 let e:↥B≃Fin D:=Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans eV)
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
 have lift (v:aa V s) (hv:∀i,v i∈B):
   ∃u:aa (Fin D) s,u.trans z=v:=by
  let u:aa (Fin D) s:=
   ⟨fun i=>e ⟨v i,hv i⟩,by
     intro i j wa
     exact v.injective (congrArg Subtype.val (e.injective wa))⟩
  exact⟨u,Function.Embedding.ext fun i=>hz ⟨v i,hv i⟩⟩
 obtain⟨u,hu⟩:=lift x (fun i=>hB<| mem_union_left _<|
  mem_union_right _<| mem_map.mpr ⟨i,mem_univ _,rfl⟩)
 obtain⟨v,hv⟩:=lift y (fun i=>hB<| mem_union_right _<|
  mem_map.mpr ⟨i,mem_univ _,rfl⟩)
 have hj:J.card=t:=by rw[←card_map z,hJ,P.property]
 refine⟨(⟨J,hj⟩,u,v),z, ?_⟩
 exact Prod.ext (Subtype.ext hJ) (Prod.ext hu hv)
lemma gV[Fintype V][Fintype G]
  (hd:t+2*s≤D)(hn:D≤Fintype.card V)
  (w:G→ℝ)(a:G→Equiv.Perm V)(inv:Equiv.Perm G)
  (hw:∀g,w (inv g)=w g)
  (ha:∀g x,a (inv g) (a g x)=x)
  {ξ:ℝ}(lr:0≤ξ)
  (bW:∀u, ‖bm w (fun g=>ah D (a g)) u‖ ≤ξ* ‖u‖)
  (f:aO (aM V t s)):
  ‖bm w (fun g=>aX t s (a g)) f‖ ≤ξ* ‖f‖ :=by
 apply iI w (fun g=>ah D (a g)) (fun g=>aX t s (a g))
  (ef _ _ inv hw (fun g y=>gU _ _ (ha g) y)) _ lr bW f
 intro y
 obtain⟨p,z,h⟩:=l4 hd hn y
 exact⟨p0 p,fun g v=>kN p (a g) v,z,h⟩
lemma fH[Fintype V][DecidableEq V][Fintype G]{m i:ℕ}
  (w:G→ℝ)(a:G→Equiv.Perm V)
  (B:aO (aM V m s)→ₗ[ℝ] aO (aM V i s))(r:ℝ)
  (hB:∀f e,B f e=r*∑P:aR V m,
    if e.1.val⊆P.val then f (P,e.2)else 0)
  (x:aO (aM V m s)):
  bm w (fun g=>aX i s (a g)) (B x)=
   B (bm w (fun g=>aX m s (a g)) x):=by
 ext e
 rw[bw,hB]
 have jF (g:G):
   B x (aX i s (a g) e)=r*∑P:aR V m,
    if e.1.val⊆P.val then x (aX m s (a g) (P,e.2))else 0:=by
  rw[hB]
  apply congrArg (r*·)
  symm
  apply Fintype.sum_equiv (cI m (a g))
  intro P
  have tW:(aX i s (a g) e).1.val⊆(cI m (a g) P).val↔
    e.1.val⊆P.val:=map_subset_map (f:=(a g).toEmbedding)
  by_cases hc:e.1.val⊆P.val
  ·rw[if_pos hc,if_pos (tW.mpr hc)]
   rfl
  ·rw[if_neg hc,if_neg (mt tW.mp hc)]
 calc
  _=r*∑g,∑P:aR V m,w g*
    (if e.1.val⊆P.val then x (aX m s (a g) (P,e.2))else 0):=by
   rw[mul_sum]
   apply sum_congr rfl
   intro g _
   rw[jF,←mul_sum,mul_left_comm]
  _=_:=by
   rw[sum_comm]
   apply congrArg (r*·)
   apply sum_congr rfl
   intro P _
   by_cases hc:e.1.val⊆P.val<;>simp[hc,bw]
lemma gW[Fintype V][Fintype G]{m i:ℕ}
  (hd:t+2*s≤D)(hn:D≤Fintype.card V)
  (w:G→ℝ)(a:G→Equiv.Perm V)(inv:Equiv.Perm G)
  (hw:∀g,w (inv g)=w g)(ha:∀g x,a (inv g) (a g x)=x)
  (B:aO (aM V m s)→ₗ[ℝ] aO (aM V i s))
  (L:aO (aM V m s)→ₗ[ℝ] aO (aM V t s))
  (hB:∀x,bm w (fun g=>aX i s (a g)) (B x)=
    B (bm w (fun g=>aX m s (a g)) x))
  (hL:∀x,bm w (fun g=>aX t s (a g)) (L x)=
    L (bm w (fun g=>aX m s (a g)) x))
  {ξ β:ℝ}(lr:0≤ξ)
  (bW:∀u, ‖bm w (fun g=>ah D (a g)) u‖ ≤ξ* ‖u‖)
  (hS:∀y, ‖bm w (fun g=>aX i s (a g)) y‖ ≤ ‖y‖)
  (oJ:∀x, ‖B x‖ ≤ ‖x‖)
  (gT:∀x,L x=0→ ‖B x‖ ≤β* ‖x‖)
  (f:aO (aM V m s)):
  ‖bm w (fun g=>aX i s (a g)) (B f)‖ ≤ max ξ β* ‖f‖ :=by
 have s5 (j:ℕ):(bm w (fun g=>aX j s (a g))).IsSymmetric:=
  ef _ _ inv hw (fun g y=>gU _ _ (ha g) y)
 exact mT (s5 m) (s5 i) B L hB hL lr
  (gV hd hn w a inv hw ha lr bW) hS oJ gT f
end
end ai
end
end ab
namespace ab
section
open Finset
namespace aQ
variable{α:Type*}[DecidableEq α]
def bF(w:Equiv.Perm α)(S:Finset α):Finset α:=S.image w\S
def jG(w:Equiv.Perm α)(S:Finset α):Finset α:=
 S.image w∪S.image w.symm
lemma qw(w:Equiv.Perm α)(S:Finset α)(z:α)(hz:z∉jG w S):
  bF w (insert z S)=if w z=z then bF w S else insert (w z) (bF w S):=by
 have hx:z∉S.image w:=fun h=>hz (mem_union.mpr (.inl h))
 have hw:w z∉S:=fun h=>hz (mem_union.mpr (.inr
  (mem_image.mpr ⟨w z,h,w.symm_apply_apply z⟩)))
 unfold bF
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
  by_cases xx:y=w z
  ·subst y;simp[hw,h]
  simp[h',xx]
variable[Fintype α]
def a1(w:Equiv.Perm α):=univ.filter (fun z=>w z=z)
end aQ
end
section
namespace bj
open Finset bH
variable{α:Type*}[DecidableEq α]
noncomputable def bb(U:Finset α)(m:ℕ)(f g:Finset α→ℝ):ℝ:=
 (∑S∈U.powersetCard m,f S*g S)/(U.powersetCard m).card
def bO(A S:Finset α):ℝ:=if A⊆S then 1 else 0
def eW(U:Finset α)(m d:ℕ)(f:Finset α→ℝ):Prop:=
 ∀A⊆U,A.card<d→bb U m f (bO A)=0
omit [DecidableEq α]in
lemma cr(U:Finset α)(m:ℕ)(f:Finset α→ℝ):
  0≤aw U m f:=
 div_nonneg (sum_nonneg fun _ _=>sq_nonneg _) (Nat.cast_nonneg _)
omit [DecidableEq α]in
lemma l5(U:Finset α)(m:ℕ)(f:Finset α→ℝ):
  bb U m f f=aw U m f:=by simp only[bb,aw,sq]
omit [DecidableEq α]in
lemma kO(U:Finset α)(m:ℕ)(f g:Finset α→ℝ):
  (bb U m f g)^2≤aw U m f*aw U m g:=by
 unfold bb aw
 rw[div_pow,div_mul_div_comm,←sq]
 exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
omit [DecidableEq α]in
private lemma lu(U:Finset α){m:ℕ}(hm:m≤U.card):
  0<((U.powersetCard m).card:ℝ):=
 Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr hm))
lemma l6(U:Finset α)(k:ℕ)(f g:Finset α→ℝ):
  bb U k (cR U k f) g=bb U (k+1) f (up (k+1) g):=by
 have h:(∑R∈U.powersetCard k,jz U f R*g R)=
   ∑S∈U.powersetCard (k+1),f S*pZ g S:=by
  unfold jz pZ
  simp only[sum_mul,mul_sum]
  rw[eU U k (fun S x=>f S*g (S.erase x))]
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro x hx
  rw[erase_insert (mem_sdiff.mp hx).2]
 have hd:((U.card-k:ℕ):ℝ)*(U.powersetCard k).card=
   ((k+1:ℕ):ℝ)*(U.powersetCard (k+1)).card:=by
  rw[mul_comm,←eF,mul_comm]
 unfold bb cR up
 simp only[div_mul_eq_mul_div,←mul_div_assoc]
 have rG (S:Finset (Finset α)) (v:Finset α→ℝ) (r:ℝ):
   (∑x∈S,v x/r)=(∑x∈S,v x)/r:=by
  simp only[div_eq_mul_inv,sum_mul]
 rw[rG,rG,div_div,div_div,h,hd]
lemma l7(A S:Finset α):
  pZ (bO A) S=((S.card-A.card:ℕ):ℝ)*bO A S:=by
 by_cases hs:A⊆S
 ·have hf:S.filter (fun x=>A⊆S.erase x)=S\A:=by
   ext x
   rw[mem_filter,mem_sdiff]
   constructor
   ·exact fun h=>⟨h.1,fun hx=>notMem_erase _ _ (h.2 hx)⟩
   ·rintro⟨hx,hn⟩
    exact⟨hx,fun y hy=>mem_erase.mpr ⟨fun e=>hn (e▸hy),hs hy⟩⟩
  unfold pZ bO
  rw[if_pos hs,mul_one,←sum_filter,hf,sum_const,nsmul_eq_mul,mul_one,
   card_sdiff_of_subset hs]
 ·have hn (x:α):¬A⊆S.erase x:=fun h=>hs (h.trans (erase_subset _ _))
  simp[pZ,bO,hn,hs]
lemma bT (U:Finset α)(k:ℕ)(f:Finset α→ℝ)(A:Finset α):
  bb U k (cR U k f) (bO A)=
   (((k+1-A.card:ℕ):ℝ)/((k+1:ℕ):ℝ))*
   bb U (k+1) f (bO A):=by
 rw[l6]
 unfold bb
 rw[←mul_div_assoc,mul_sum]
 congr 1
 apply sum_congr rfl
 intro S hS
 unfold up
 rw[l7,(mem_powersetCard.mp hS).2]
 ring
lemma eW.f5{U:Finset α}{k d:ℕ}{f:Finset α→ℝ}
  (h:eW U (k+1) d f):eW U k d (cR U k f):=by
 intro A ha hc
 rw[bT,h A ha hc,mul_zero]
lemma eQ{U A:Finset α}{k:ℕ}(ha:A∈U.powersetCard k)
  (f:Finset α→ℝ):
  bb U k f (bO A)=f A/(U.powersetCard k).card:=by
 unfold bb
 rw[sum_eq_single_of_mem A ha]
 ·simp[bO]
 ·intro B hb hn
  have bC:¬A⊆B:=by
   intro h
   have hc:B.card≤A.card:=by
    rw[(mem_powersetCard.mp hb).2,(mem_powersetCard.mp ha).2]
   exact hn (eq_of_subset_of_card_le h hc).symm
  simp[bO,bC]
lemma eW.i6{U:Finset α}{k d:ℕ}{f:Finset α→ℝ}
  (h:eW U k d f)(hk:k<d):aw U k f=0:=by
 unfold aw
 have hv:∀A∈U.powersetCard k,f A^2=0:=by
  intro A ha
  have hp:=h A (mem_powersetCard.mp ha).1 (by rw[(mem_powersetCard.mp ha).2];exact hk)
  have hn:0<((U.powersetCard k).card:ℝ):=
   Nat.cast_pos.mpr (card_pos.mpr ⟨A,ha⟩)
  rw[eQ ha]at hp
  have hz:=(div_eq_zero_iff.mp hp).resolve_right hn.ne'
  rw[hz,zero_pow (by decide:2≠0)]
 rw[sum_eq_zero hv,zero_div]
noncomputable def aS(d j:ℕ):ℝ:=max (1-(d:ℝ)/j) 0
lemma b1(d j:ℕ):0≤aS d j:=le_max_right _ _
private lemma lv{d j:ℕ}(hj:0<j)(hd:d≤j):
  aS d j=1-(d:ℝ)/j:=
 max_eq_left (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hj)).mpr (Nat.cast_le.mpr hd)))
private lemma cx{d k:ℕ}(hd:d≤k+1):
  1/((k+2:ℕ):ℝ)+((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)*aS d (k+1)
   =aS d (k+2):=by
 have ay:0<((k+1:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 have aF:0<((k+2:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 rw[lv (by omega) hd,lv (by omega) (by omega),div_mul_eq_mul_div,
  ←add_div,mul_sub,mul_one,mul_div_cancel₀ _ ay.ne']
 have he:1+(((k+1:ℕ):ℝ)-d)=((k+2:ℕ):ℝ)-d:=by
  simp only[Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring
 rw[he,sub_div,div_self aF.ne']
private lemma mU{U:Finset α}{k:ℕ}{f:Finset α→ℝ}{c:ℝ}(hc:0≤c)
  (hu:aw U (k+1) (up (k+1) (cR U k f))≤c*aw U k (cR U k f)):
  aw U k (cR U k f)≤c*aw U (k+1) f:=by
 let g:=cR U k f
 have hs:=kO U (k+1) f (up (k+1) g)
 rw[←l6]at hs
 change(bb U k g g)^2≤_ at hs
 rw[l5]at hs
 rcases (cr U k g).eq_or_lt with hz | hp
 ·change aw U k g≤_
  rw[←hz]
  exact mul_nonneg hc (cr _ _ _)
 ·apply(mul_le_mul_iff_left₀ hp).mp
  calc
   aw U k g*aw U k g=(aw U k g)^2:=(sq _).symm
   _≤aw U (k+1) f*aw U (k+1) (up (k+1) g):=hs
   _≤aw U (k+1) f*(c*aw U k g):=
    mul_le_mul_of_nonneg_left hu (cr _ _ _)
   _=_:=by ring
private lemma eX(U:Finset α){k:ℕ}(hk:k+1≤U.card)
  (g:Finset α→ℝ):
  bb U k (cR U k (fun _=>1)) g=bb U k (fun _=>1) g:=by
 unfold bb
 congr 1
 apply sum_congr rfl
 intro S hs
 have hm:0<((U.card-k:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 unfold cR jz
 rw[sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset (mem_powersetCard.mp hs).1,
  (mem_powersetCard.mp hs).2,div_self hm.ne']
private lemma kP(U:Finset α)(hu:1≤U.card)(g:Finset α→ℝ):
  aw U 1 (up 1 g)=aw U 0 g:=by
 let gs:=fun S=>g S^2
 calc
  _=bb U 1 (fun _=>1) (up 1 gs):=by
   unfold aw bb
   congr 1
   apply sum_congr rfl
   intro S hs
   obtain⟨x,rfl⟩:=card_eq_one.mp (mem_powersetCard.mp hs).2
   simp[up,pZ,gs]
  _=bb U 0 (cR U 0 (fun _=>1)) gs:=(l6 U 0 _ _).symm
  _=bb U 0 (fun _=>1) gs:=eX U hu _
  _=_:=by simp only[bb,aw,gs,one_mul]
lemma eW.step{U:Finset α}{d:ℕ}(k:ℕ)
  (hk:k+1≤U.card){f:Finset α→ℝ}(h:eW U (k+1) d f):
  aw U k (cR U k f)≤aS d (k+1)*aw U (k+1) f:=by
 induction k generalizing f with
 | zero=>
   by_cases hd:d=0
   ·subst d
    apply mU (b1 _ _)
    rw[show aS 0 (0+1)=1 by simp[aS],one_mul]
    exact(kP U hk _).le
   ·rw[h.f5.i6 (by omega)]
    exact mul_nonneg (b1 _ _) (cr _ _ _)
 | succ k ih=>
   by_cases hs:k+1<d
   ·rw[h.f5.i6 hs]
    exact mul_nonneg (b1 _ _) (cr _ _ _)
   have u7:d≤k+1:=by omega
   let g:=cR U (k+1) f
   have hi:=ih (by omega) h.f5
   apply mU (b1 _ _)
   calc
    aw U (k+2) (up (k+2) g)
     ≤1/((k+2:ℕ):ℝ)*aw U (k+1) g+
      ((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)*aw U k (cR U k g):=
     gh U k hk g
    _≤1/((k+2:ℕ):ℝ)*aw U (k+1) g+
      ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) *
        (aS d (k+1)*aw U (k+1) g):=
     add_le_add_right (mul_le_mul_of_nonneg_left hi (by positivity)) _
    _=_:=by rw[←mul_assoc,←add_mul,cx u7]
noncomputable def bt(U:Finset α)(m:ℕ)(f:Finset α→ℝ)
  (A:Finset α):ℝ:=
 let T:=(U.powersetCard m).filter (fun S=>A⊆S)
 (∑S∈T,f S)/T.card
private lemma dH(U:Finset α){m:ℕ}(hm:m≤U.card)
  (f:Finset α→ℝ)(A:Finset α):
  bt U m f A=bb U m f (bO A)/bb U m (fun _=>1) (bO A):=by
 unfold bb
 rw[div_div_div_cancel_right₀ (lu U hm).ne']
 simp only[bO,mul_ite,mul_one,mul_zero]
 rw[←sum_filter,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 rfl
lemma gX(U:Finset α){k:ℕ}(hk:k+1≤U.card)
  (f:Finset α→ℝ){A:Finset α}(ha:A.card≤k):
  bt U (k+1) f A=bt U k (cR U k f) A:=by
 have hc:0<(((k+1-A.card:ℕ):ℝ)/((k+1:ℕ):ℝ)):=
  div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
 rw[dH U hk,dH U (by omega:k≤U.card),
  ←eX U hk (bO A),bT,bT,
  mul_div_mul_left _ _ hc.ne']
lemma gl{U A:Finset α}{i:ℕ}(ha:A∈U.powersetCard i)
  (f:Finset α→ℝ):bt U i f A=f A:=by
 have hi:i≤U.card:=powersetCard_nonempty.mp ⟨A,ha⟩
 rw[dH U hi,eQ ha,eQ ha,
  div_div_div_cancel_right₀ (lu U hi).ne',div_one]
omit [DecidableEq α]in
private lemma lx{U:Finset α}{i:ℕ}{f g:Finset α→ℝ}
  (h:∀S∈U.powersetCard i,f S=g S):aw U i f=aw U i g:=by
 unfold aw
 congr 1
 exact sum_congr rfl fun S hs=>congrArg (fun x:ℝ=>x^2) (h S hs)
private lemma gw(U:Finset α)(r k:ℕ)(hk:r+k≤U.card)
  (f:Finset α→ℝ):
  eW U (r+k) (r+1) f↔
   ∀A∈U.powersetCard r,bt U (r+k) f A=0:=by
 constructor
 ·intro h A ha
  rw[dH U hk,h A (mem_powersetCard.mp ha).1 (by
   rw[(mem_powersetCard.mp ha).2]
   omega),zero_div]
 ·intro hz
  induction k generalizing f with
  | zero=>
    intro B _ _
    unfold bb
    have hv:∀A∈U.powersetCard r,f A*bO B A=0:=by
     intro A ha
     have hA:=hz A ha
     rw[Nat.add_zero,gl ha]at hA
     rw[hA,zero_mul]
    rw[Nat.add_zero,sum_eq_zero hv,zero_div]
  | succ k ih=>
    have hr:eW U (r+k) (r+1) (cR U (r+k) f):=by
     apply ih (by omega)
     intro A ha
     have rH:A.card≤r+k:=by rw[(mem_powersetCard.mp ha).2];omega
     rw[←gX U (by omega:r+k+1≤U.card) f rH]
     exact hz A ha
    intro B hb hB
    have hv:=hr B hb hB
    rw[bT]at hv
    have hc:0<(((r+k+1-B.card:ℕ):ℝ)/((r+k+1:ℕ):ℝ)):=
     div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    exact(mul_eq_zero.mp hv).resolve_left hc.ne'
lemma fC{U:Finset α}{r m:ℕ}(hr:r≤ m)(hm:m≤U.card)
  (f:Finset α→ℝ):
  eW U m (r+1) f↔∀A∈U.powersetCard r,bt U m f A=0:=by
 have h:=gw U r (m-r) (by omega) f
 rw[Nat.add_sub_of_le hr]at h
 exact h
private lemma mV(d:ℕ){j m:ℕ}(hj:0<j)(p3:j≤ m):
  aS d j≤aS d m:=by
 apply max_le_max _ le_rfl
 exact sub_le_sub_left
  (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (Nat.cast_pos.mpr hj)
    (Nat.cast_le.mpr p3)) 1
lemma eW.mW{U:Finset α}{d:ℕ}(i k:ℕ)
  (hm:i+k≤U.card){f:Finset α→ℝ}(h:eW U (i+k) d f):
  aw U i (bt U (i+k) f)≤
   (∏r∈range k,aS d (i+r+1))*aw U (i+k) f:=by
 induction k generalizing f with
 | zero=>
   simp only[range_zero,prod_empty,one_mul,Nat.add_zero]
   exact le_of_eq (lx fun _ hS=>gl hS f)
 | succ k ih=>
   have vd:=ih (by omega) h.f5
   have dr:=h.step (i+k) hm
   have hE:aw U i (bt U (i+k+1) f)=
     aw U i (bt U (i+k) (cR U (i+k) f)):=by
    apply lx
    intro S hs
    exact gX U hm f (by rw[(mem_powersetCard.mp hs).2];exact Nat.le_add_right i k)
   rw[prod_range_succ,mul_assoc]
   apply le_trans (le_of_eq hE)
   apply le_trans vd
   exact mul_le_mul_of_nonneg_left dr (prod_nonneg fun _ _=>b1 _ _)
lemma eW.l8{U:Finset α}{i m d:ℕ}
  (hi:i≤ m)(hm:m≤U.card){f:Finset α→ℝ}(h:eW U m d f):
  aw U i (bt U m f)≤
   (∏r∈range (m-i),aS d (i+r+1))*aw U m f:=by
 have he:=Nat.add_sub_of_le hi
 have h':eW U (i+(m-i)) d f:=by rw[he];exact h
 have hv:=h'.mW i (m-i) (by omega)
 rw[he]at hv
 exact hv
private lemma iJ(d i k m:ℕ)(hk:i+k≤ m):
  (∏r∈range k,aS d (i+r+1))≤aS d m^k:=by
 induction k with
 | zero=>simp
 | succ k ih=>
   rw[prod_range_succ,pow_succ]
   exact mul_le_mul (ih (by omega)) (mV d (by omega) hk)
    (b1 _ _) (pow_nonneg (b1 _ _) _)
lemma eW.eG{U:Finset α}{i m d:ℕ}
  (hi:i≤ m)(hm:m≤U.card){f:Finset α→ℝ}(h:eW U m d f):
  aw U i (bt U m f)≤
   max (1-(d:ℝ)/m) 0^(m-i)*aw U m f:=by
 apply le_trans (h.l8 hi hm)
 exact mul_le_mul_of_nonneg_right (iJ d i (m-i) m (by omega))
  (cr _ _ _)
lemma eG{U:Finset α}{i m:ℕ}
  (hi:i≤ m)(hm:m≤U.card)(f:Finset α→ℝ):
  aw U i (bt U m f)≤aw U m f:=by
 have h:eW U m 0 f:=fun _ _ hc=>(Nat.not_lt_zero _ hc).elim
 simpa using h.eG hi hm
lemma gx{ι:Type*}(I:Finset ι){U:Finset α}{i m d:ℕ}
  (hi:i≤ m)(hm:m≤U.card)(F:ι→Finset α→ℝ)
  (h:∀a∈I,eW U m d (F a)):
  (∑a∈I,aw U i (bt U m (F a)))≤
    max (1-(d:ℝ)/m) 0^(m-i)*∑a∈I,aw U m (F a):=by
 rw[mul_sum]
 exact sum_le_sum fun a ha=>(h a ha).eG hi hm
end bj
end
section
open Finset
namespace ak
variable{B:Type*}[Fintype B]
def fI(M:B→B→ℝ):=∑i,∑j,M i j^2
variable{A G C:Type*}[Fintype G][Fintype C]
end ak
end
section
open Finset
namespace ak
variable{α I J A G:Type*}
def aG(I:Type*)(w:Equiv.Perm α):Equiv.Perm (I→α) where
 toFun z i:=w (z i)
 invFun z i:=w.symm (z i)
 left_inv z:=funext fun i=>w.symm_apply_apply (z i)
 right_inv z:=funext fun i=>w.apply_symm_apply (z i)
def fJ(x:J→α)(z:I→α):Prop:=
 Function.Injective z∧∀i j,z i≠x j
variable[DecidableEq I][Fintype α]
def a3(X:A→J→α)(x:A)(f:(I→α)→ℝ):Prop:=
 (∀z,¬fJ (X x) z→f z=0)∧
 (∀z i,∑y,f (Function.update z i y)=0)
lemma kQ(X:A→J→α)(x:A):
  a3 (I:=I) X x 0:=by simp[a3]
variable[Fintype G]
end ak
end
section
namespace ai
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable{V X G:Type*}
def aA(G:Type*)[Fintype G](_:G):ℝ:=(Fintype.card G:ℝ)⁻¹
def aE[Fintype G](w:G→ℝ)(g:G):ℝ:=
 w g-aA G g
lemma cy[Fintype G][Nonempty G]:
  (∑g:G,aA G g)=1:=by
 have h:(Fintype.card G:ℝ)≠0:=(Nat.cast_pos.mpr Fintype.card_pos).ne'
 simp only[aA,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ h]
variable[Fintype G][Fintype X]
lemma rI(w:G→ℝ)(a:G→Equiv.Perm X)(f:aO X):
  bm w a f=∑g,w g•pull (a g) f:=by
 ext x
 let ev:aO X→ₗ[ℝ] ℝ:=
  {toFun:=fun u=>u x,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
 change(∑g,w g*f (a g x))=ev (∑g,w g•pull (a g) f)
 rw[map_sum]
 rfl
lemma kR(p:Equiv.Perm X)(f:aO X): ‖pull p f‖ = ‖f‖ :=by
 apply(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
 rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
 exact Equiv.sum_comp p (fun x=> ‖f x‖ ^2)
lemma eY(w:G→ℝ)
  (hw:∀g,0≤w g)(eg:∑g,w g=1)
  (a:G→Equiv.Perm X)(f:aO X): ‖bm w a f‖ ≤ ‖f‖ :=by
 rw[rI]
 apply(norm_sum_le _ _).trans
 calc
  _=∑g,w g* ‖f‖ :=by
   apply sum_congr rfl
   intro g _
   rw[norm_smul,kR,Real.norm_of_nonneg (hw g)]
  _≤ ‖f‖ :=by rw[←sum_mul,eg,one_mul]
lemma gy(w:G→ℝ)(eg:∑g,w g=1)
  (a:G→Equiv.Perm X)(f:aO X):
  (∑x,bm w a f x)=∑x,f x:=by
 simp only[bw]
 rw[sum_comm]
 simp only[←mul_sum,Equiv.sum_comp,←sum_mul,eg,one_mul]
variable[Group G]
lemma gY(a:G→Equiv.Perm X)
  (ha:∀g h x,a (g*h) x=a g (a h x))(f:aO X)(k:G)(x:X):
  bm (aA G) a f (a k x)=bm (aA G) a f x:=by
 rw[bw,bw]
 apply Fintype.sum_equiv (Equiv.mulRight k)
 intro g
 change aA G g*f (a g (a k x))=aA G (g*k)*f (a (g*k) x)
 rw[ha]
 rfl
lemma fK(w:G→ℝ)(eg:∑g,w g=1)
  (a:G→Equiv.Perm X)(ha:∀g h x,a (g*h) x=a g (a h x))
  (f:aO X):bm w a (bm (aA G) a f)=bm (aA G) a f:=by
 ext x
 rw[bw]
 simp only[gY a ha,←sum_mul,eg,one_mul]
lemma eZ(a:G→Equiv.Perm X)
  (ha:∀g h x,a (g*h) x=a g (a h x))(t6:∀x,a 1 x=x)
  (f:aO X): ‖f-bm (aA G) a f‖ ≤ ‖f‖ :=by
 have hs:(bm (aA G) a).IsSymmetric:=by
  apply ef _ _ (Equiv.inv G) (fun _=>rfl)
  intro g x
  change a g⁻¹ (a g x)=x
  rw[←ha,inv_mul_cancel,t6]
 have he:=hs f (bm (aA G) a f)
 rw[fK _ cy a ha,real_inner_self_eq_norm_sq]at he
 apply(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
 rw[norm_sub_sq_real,←he]
 linarith only[sq_nonneg ‖bm (aA G) a f‖]
lemma i7(w:G→ℝ)(eg:∑g,w g=1)
  (a:G→Equiv.Perm X)(ha:∀g h x,a (g*h) x=a g (a h x))
  (f:aO X):
  bm (aE w) a f=bm w a (f-bm (aA G) a f):=by
 rw[map_sub,fK _ eg a ha]
 ext x
 change(∑g,(w g-aA G g)*f (a g x))=
  (∑g,w g*f (a g x))-∑g,aA G g*f (a g x)
 simp only[sub_mul,sum_sub_distrib]
lemma fL(w:G→ℝ)(hw:∀g,0≤w g)
  (eg:∑g,w g=1)(a:G→Equiv.Perm X)
  (ha:∀g h x,a (g*h) x=a g (a h x))(t6:∀x,a 1 x=x)
  (f:aO X): ‖bm (aE w) a f‖ ≤ ‖f‖ :=by
 rw[i7 _ eg a ha]
 exact(eY w hw eg a _).trans (eZ a ha t6 f)
lemma fD(w:G→ℝ)
  (eg:∑g,w g=1)(a:G→Equiv.Perm X)
  (ha:∀g h x,a (g*h) x=a g (a h x))(t6:∀x,a 1 x=x)
  {ξ:ℝ}(lr:0≤ξ)
  (gz:∀u:aO X,(∑x,u x)=0→ ‖bm w a u‖ ≤ξ* ‖u‖)
  (f:aO X): ‖bm (aE w) a f‖ ≤ξ* ‖f‖ :=by
 rw[i7 _ eg a ha]
 have h0:(∑x,(f-bm (aA G) a f) x)=0:=by
  change(∑x,(f x-bm (aA G) a f x))=0
  rw[sum_sub_distrib,gy _ cy,sub_self]
 exact(gz _ h0).trans (mul_le_mul_of_nonneg_left (eZ a ha t6 f) lr)
lemma bJ(D:ℕ)(g h:Equiv.Perm V)(z:aa V D):
  ah D (g*h) z=ah D g (ah D h z):=
 Function.Embedding.ext fun _=>rfl
lemma dO(D:ℕ)(z:aa V D):
  ah D (1:Equiv.Perm V) z=z:=
 Function.Embedding.ext fun _=>rfl
lemma mX(i s:ℕ)(g h:Equiv.Perm V)(z:aM V i s):
  aX i s (g*h) z=aX i s g (aX i s h z):=by
 apply Prod.ext
 ·apply Subtype.ext
  change z.1.val.map (g*h).toEmbedding=
   (z.1.val.map h.toEmbedding).map g.toEmbedding
  rw[map_map]
  rfl
 ·exact Prod.ext (bJ s g h _) (bJ s g h _)
lemma mY(i s:ℕ)(z:aM V i s):
  aX i s (1:Equiv.Perm V) z=z:=by
 apply Prod.ext
 ·apply Subtype.ext
  change z.1.val.map (1:Equiv.Perm V).toEmbedding=z.1.val
  ext x
  rw[mem_map]
  constructor
  ·rintro⟨y,hy,h⟩
   exact(show y=x from h)▸hy
  ·intro hx
   exact⟨x,hx,rfl⟩
 ·exact Prod.ext (dO s _) (dO s _)
variable[Fintype V][DecidableEq V]
lemma eh(i s:ℕ)
  (w:Equiv.Perm V→ℝ)(hw:∀g,0≤w g)(eg:∑g,w g=1)
  (f:aO (aM V i s)):
  ‖bm (aE w) (aX i s) f‖ ≤ ‖f‖ :=
 fL w hw eg _ (mX i s) (mY i s) f
lemma ei(D:ℕ)
  (w:Equiv.Perm V→ℝ)(eg:∑g,w g=1){ξ:ℝ}(lr:0≤ξ)
  (gz:∀u:aO (aa V D),(∑x,u x)=0→
    ‖bm w (ah D) u‖ ≤ξ* ‖u‖)(f:aO (aa V D)):
  ‖bm (aE w) (ah D) f‖ ≤ξ* ‖f‖ :=
 fD w eg _ (bJ D) (dO D) lr gz f
lemma e3{t s D i m:ℕ}
  (hd:t+2*s≤D)(hn:D≤Fintype.card V)
  (w:Equiv.Perm V→ℝ)(hw:∀g,0≤w g)(eg:∑g,w g=1)
  (gj:∀g,w g⁻¹=w g)
  (B:aO (aM V m s)→ₗ[ℝ] aO (aM V i s))
  (L:aO (aM V m s)→ₗ[ℝ] aO (aM V t s))
  (hB:∀x,bm (aE w) (aX i s) (B x)=
    B (bm (aE w) (aX m s) x))
  (hL:∀x,bm (aE w) (aX t s) (L x)=
    L (bm (aE w) (aX m s) x))
  {ξ β:ℝ}(lr:0≤ξ)
  (gz:∀u:aO (aa V D),(∑x,u x)=0→
    ‖bm w (ah D) u‖ ≤ξ* ‖u‖)
  (oJ:∀x, ‖B x‖ ≤ ‖x‖)
  (gT:∀x,L x=0→ ‖B x‖ ≤β* ‖x‖)
  (f:aO (aM V m s)):
  ‖bm (aE w) (aX i s) (B f)‖ ≤ max ξ β* ‖f‖ :=by
 have xA (g:Equiv.Perm V):aE w g⁻¹=aE w g:=by
  simp only[aE,aA,gj]
 exact gW hd hn (aE w) id (Equiv.inv _) xA
  (fun g x=>g.symm_apply_apply x) B L hB hL lr
  (ei D w eg lr gz)
  (eh i s w hw eg) oJ gT f
end
end ai
end
section
namespace dw
open ai Finset
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{i m s t:ℕ}
def bq(V:Type*)[Fintype V](m:ℕ):ℝ:=
 ((univ:Finset V).powersetCard m).card
def aV(V:Type*)[Fintype V](m i:ℕ):ℝ:=
 Real.sqrt (bq V m/bq V i)
def beta(m i t:ℕ):ℝ:=
 Real.sqrt (max (1-((t+1:ℕ):ℝ)/m) 0^(m-i))
def c4(x:aO (aM V m s))(p:aa V s×aa V s)(S:Finset V):ℝ:=
 if h:S.card=m then x (⟨S,h⟩,p)else 0
omit [Fintype V] [DecidableEq V]in
@[simp] lemma mZ (x : aO (aM V m s)) (p : aa V s × aa V s)
  (S:aR V m):c4 x p S.val=x (S,p):=by
 unfold c4
 rw[dif_pos S.property]
omit [DecidableEq V]in
lemma c5(V:Type*)[Fintype V](m:ℕ):0≤bq V m:=Nat.cast_nonneg _
omit [DecidableEq V]in
lemma iK(hm:m≤Fintype.card V):0<bq V m:=by
 unfold bq
 apply Nat.cast_pos.mpr
 rw[card_pos,powersetCard_nonempty,card_univ]
 exact hm
omit [DecidableEq V]in
lemma m0(V:Type*)[Fintype V](m i:ℕ):
  (aV V m i)^2=bq V m/bq V i:=
 Real.sq_sqrt (div_nonneg (c5 _ _) (c5 _ _))
lemma p4(m i t:ℕ):
  (beta m i t)^2=max (1-((t+1:ℕ):ℝ)/m) 0^(m-i):=
 Real.sq_sqrt (pow_nonneg (le_max_right _ _) _)
lemma m1(m i t:ℕ):0≤beta m i t:=Real.sqrt_nonneg _
lemma rJ(m i t:ℕ):beta m i (min m t)=beta m i t:=by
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
omit [DecidableEq V]in
private lemma qx(j:ℕ)(g:aR V j→ℝ)(f:Finset V→ℝ)
  (h:∀S,g S=f S.val):
  (∑S,g S)=∑S∈(univ:Finset V).powersetCard j,f S:=by
 refine sum_bij' (fun S _=>S.val) (fun S hS=>⟨S,(mem_powersetCard.mp hS).2⟩)
  (fun S _=>mem_powersetCard.mpr ⟨subset_univ _,S.property⟩)
  (fun _ _=>mem_univ _) (fun _ _=>rfl) (fun _ _=>rfl) (fun S _=>h S)
omit [DecidableEq V]in
private lemma iL(j:ℕ)(f:Finset V→ℝ):
  bq V j*bH.aw univ j f=
   ∑S∈(univ:Finset V).powersetCard j,f S^2:=by
 unfold bq bH.aw
 by_cases hc:((univ:Finset V).powersetCard j).card=0
 ·rw[card_eq_zero.mp hc]
  simp
 ·exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc)
omit [DecidableEq V]in
lemma gZ(y:aO (aM V i s))(a:ℝ)
  (F:aa V s×aa V s→Finset V→ℝ)
  (h:∀e:aM V i s,y e=a*F e.2 e.1.val):
  ‖y‖ ^2=bq V i*(a^2*∑p,bH.aw univ i (F p)):=by
 rw[←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_prod_type,sum_comm]
 rw[mul_sum,mul_sum]
 apply sum_congr rfl
 intro p _
 rw[←mul_assoc,mul_comm _ (a^2),mul_assoc,iL,mul_sum]
 apply qx
 intro S
 rw[Real.inner_apply,h]
 ring
omit [DecidableEq V]in
lemma g0(x:aO (aM V m s)):
  ‖x‖ ^2=bq V m*∑p,bH.aw univ m (c4 x p):=by
 have h:=gZ x 1 (c4 x) (by
  rintro⟨S,p⟩
  rw[one_mul]
  exact(mZ x p S).symm)
 simpa only[one_pow,one_mul]using h
lemma fx(hi:i≤ m)(hm:m≤Fintype.card V)
  (B:aO (aM V m s)→ₗ[ℝ] aO (aM V i s))
  (hb:∀x (e:aM V i s),
    B x e=aV V m i*bj.bt univ m (c4 x e.2) e.1.val)
  (x:aO (aM V m s)):
  ‖B x‖ ^2=bq V m*
   ∑p,bH.aw univ i (bj.bt univ m (c4 x p)):=by
 rw[gZ (B x) (aV V m i)
  (fun p=>bj.bt univ m (c4 x p)) (hb x)]
 rw[m0,←mul_assoc,mul_div_cancel₀ _ (iK (hi.trans hm)).ne']
lemma oJ(hi:i≤ m)(hm:m≤Fintype.card V)
  (B:aO (aM V m s)→ₗ[ℝ] aO (aM V i s))
  (hb:∀x (e:aM V i s),
    B x e=aV V m i*bj.bt univ m (c4 x e.2) e.1.val)
  (x:aO (aM V m s)): ‖B x‖ ≤ ‖x‖ :=by
 apply(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
 rw[fx hi hm B hb x,g0 x]
 apply mul_le_mul_of_nonneg_left _ (c5 _ _)
 exact sum_le_sum fun p _=>bj.eG hi (by rw[card_univ];exact hm) (c4 x p)
lemma jH(hm:m≤Fintype.card V)(ht:t≤ m)
  (L:aO (aM V m s)→ₗ[ℝ] aO (aM V t s))
  (hl:∀x (e:aM V t s),
    L x e=bj.bt univ m (c4 x e.2) e.1.val)
  (x:aO (aM V m s))(hz:L x=0)(p:aa V s×aa V s):
  bj.eW univ m (t+1) (c4 x p):=by
 apply(bj.fC ht (by rw[card_univ];exact hm) (c4 x p)).mpr
 intro S hS
 let e:aM V t s:=(⟨S,(mem_powersetCard.mp hS).2⟩,p)
 change bj.bt univ m (c4 x e.2) e.1.val=0
 rw[←hl x e,hz]
 rfl
lemma gT (hi:i≤ m)(hm:m≤Fintype.card V)(ht:t≤ m)
  (B:aO (aM V m s)→ₗ[ℝ] aO (aM V i s))
  (L:aO (aM V m s)→ₗ[ℝ] aO (aM V t s))
  (hb:∀x (e:aM V i s),
    B x e=aV V m i*bj.bt univ m (c4 x e.2) e.1.val)
  (hl:∀x (e:aM V t s),
    L x e=bj.bt univ m (c4 x e.2) e.1.val)
  (x:aO (aM V m s))(hz:L x=0): ‖B x‖ ≤beta m i t* ‖x‖ :=by
 have xB:=m1 m i t
 apply(sq_le_sq₀ (norm_nonneg _) (mul_nonneg xB (norm_nonneg _))).mp
 rw[fx hi hm B hb x,mul_pow,p4,g0 x,mul_left_comm _ (bq V m)]
 apply mul_le_mul_of_nonneg_left _ (c5 _ _)
 exact bj.gx univ hi (by rw[card_univ];exact hm)
  (c4 x) (fun p _=>jH hm ht L hl x hz p)
end
end dw
end
section
open Finset aQ aL
namespace bI
abbrev aR (α:Type*) [Fintype α] (s:ℕ):=
 ↥((univ:Finset α).powersetCard s)
variable{α κ Ω O:Type*}[Fintype α][DecidableEq α][Fintype κ][DecidableEq κ][Fintype Ω][Fintype O]
omit [DecidableEq α]in
lemma jI{s:ℕ}(h:s≤Fintype.card α):Nonempty (aR α s):=by
 obtain⟨A,hA⟩:=powersetCard_nonempty.mpr (show s≤(univ:Finset α).card by simpa)
 exact⟨⟨A,hA⟩⟩
omit [DecidableEq α]in
lemma gA{s:ℕ}(A:aR α s):A.val.card=s:=
 (mem_powersetCard.mp A.property).2
lemma m2{s:ℕ}(w:Equiv.Perm α)(A:aR α s):
  (bF w A.val).card≤ s:=
 (card_le_card sdiff_subset).trans (card_image_le.trans (gA A).le)
abbrev ly (κ:Type*) [Fintype κ] (k:ℕ):=
 Fin (Fintype.card κ-k)⊕Fin k
omit [DecidableEq α] [DecidableEq κ]in
noncomputable def bl(A:aR α (Fintype.card κ)):κ≃↥A.val:=
 Fintype.equivOfCardEq (by rw[Fintype.card_coe,gA])
noncomputable def d4(p:aR α (Fintype.card κ)×Equiv.Perm κ):
  κ↪α where
 toFun i:=(bl p.1 (p.2 i)).val
 inj' _ _ h:=p.2.injective ((bl p.1).injective (Subtype.ext h))
def bn(a:κ↪α):Finset α:=univ.image a
omit [DecidableEq κ]in
lemma dU(p:aR α (Fintype.card κ)×Equiv.Perm κ):
  bn (d4 p)=p.1.val:=by
 ext a
 constructor
 ·intro ha
  obtain⟨i,_,rfl⟩:=mem_image.mp ha
  exact(bl p.1 (p.2 i)).property
 ·intro ha
  let b:↥p.1.val:=⟨a,ha⟩
  refine mem_image.mpr ⟨p.2.symm ((bl p.1).symm b),mem_univ _, ?_⟩
  change(bl p.1 (p.2 (p.2.symm ((bl p.1).symm b)))).val=a
  rw[Equiv.apply_symm_apply,Equiv.apply_symm_apply]
omit [DecidableEq κ]in
lemma g1:
  Function.Bijective (d4 (κ:=κ) (α:=α)):=by
 constructor
 ·rintro⟨A,σ⟩ ⟨B,τ⟩ he
  have rK:=congrArg bn he
  rw[dU,dU]at rK
  have hAB:A=B:=Subtype.ext rK
  subst B
  have ve:σ=τ:=by
   apply Equiv.ext
   intro i
   apply(bl A).injective
   exact Subtype.ext (congrArg (fun a:κ↪α=>a i) he)
  rw[ve]
 ·intro a
  let A:aR α (Fintype.card κ):=⟨bn a,mem_powersetCard.mpr
   ⟨subset_univ _,(card_image_of_injective _ a.injective).trans card_univ⟩⟩
  let r:κ→↥A.val:=fun i=>⟨a i,mem_image_of_mem a (mem_univ i)⟩
  let t:=(bl A).symm∘r
  have ht:Function.Injective t:=by
   intro i j he
   exact a.injective (congrArg Subtype.val ((bl A).symm.injective he))
  let σ:Equiv.Perm κ:=Equiv.ofBijective t ht.bijective_of_finite
  refine⟨(A,σ), ?_⟩
  apply Function.Embedding.ext
  intro i
  change(bl A ((bl A).symm (r i))).val=a i
  rw[Equiv.apply_symm_apply]
noncomputable def ej:
  (κ↪α)≃aR α (Fintype.card κ)×Equiv.Perm κ:=
 (Equiv.ofBijective d4 g1).symm
omit [DecidableEq κ]in
lemma ek(a:κ↪α):
  bn a=(ej a).1.val:=by
 have h:d4 (ej a)=a:=ej.symm_apply_apply a
 exact(congrArg bn h).symm.trans (dU _)
omit [Fintype α]in
private lemma g2(X:κ↪α){k:ℕ}(hk:k≤Fintype.card κ)
  {D:Finset α}(hD:D⊆bn X)
  (e:Fin (Fintype.card κ-k)≃↥D):
  ∃p:ly κ k≃κ,∀j,X (p (.inl j))=(e j).val:=by
 have ex (j:Fin (Fintype.card κ-k)):∃i,X i=(e j).val:=by
  obtain⟨i,_,he⟩:=mem_image.mp (hD (e j).property)
  exact⟨i,he⟩
 choose a ha using ex
 have ia:Function.Injective a:=by
  intro i j he
  exact e.injective (Subtype.ext ((ha i).symm.trans ((congrArg X he).trans (ha j))))
 let C:=(univ.image a)ᶜ
 have hc:C.card=k:=by
  unfold C
  rw[card_compl,card_image_of_injective _ ia,card_univ,Fintype.card_fin]
  omega
 let b:Fin k≃↥C:=Fintype.equivOfCardEq (by rw[Fintype.card_fin,Fintype.card_coe,hc])
 let p:ly κ k→κ:=Sum.elim a (fun j=>(b j).val)
 have dn (i:Fin (Fintype.card κ-k)) (j:Fin k):a i≠(b j).val:=by
  intro h
  exact mem_compl.mp (b j).property (mem_image.mpr ⟨i,mem_univ _,h⟩)
 have hp:Function.Bijective p:=by
  apply(Fintype.bijective_iff_injective_and_card p).mpr
  constructor
  ·rintro(i|i) (j|j) h
   ·exact congrArg Sum.inl (ia h)
   ·exact False.elim (dn i j h)
   ·exact False.elim (dn j i h.symm)
   ·exact congrArg Sum.inr (b.injective (Subtype.ext h))
  ·simp only[ly,Fintype.card_sum,Fintype.card_fin]
   omega
 exact⟨Equiv.ofBijective p hp,ha⟩
omit [Fintype α]in
lemma g3(w:Equiv.Perm α)(X:κ↪α):
  ∃eO d3:ly κ (bF w (bn X)).card≃κ,
   (∀j,X (eO (.inl j))=w (X (d3 (.inl j))))∧
   (∀j,w (X (d3 (.inr j)))∉bn X):=by
 let Z:κ↪α:=X.trans w.toEmbedding
 let D:=bn Z∩bn X
 let k:=(bF w (bn X)).card
 have s6:bn Z=(bn X).image w:=by
  unfold bn
  rw[image_image]
  rfl
 have hc:k+D.card=Fintype.card κ:=by
  unfold k bF D
  rw[←s6,card_sdiff_add_card_inter,bn,card_image_of_injective _ Z.injective,card_univ]
 have hk:k≤Fintype.card κ:=by omega
 let e:Fin (Fintype.card κ-k)≃↥D:=Fintype.equivOfCardEq (by
  rw[Fintype.card_fin,Fintype.card_coe];omega)
 obtain⟨eO,hi⟩:=g2 X hk inter_subset_right e
 obtain⟨d3,ho⟩:=g2 Z hk inter_subset_left e
 refine⟨eO,d3,fun j=>(hi j).trans (ho j).symm,?_⟩
 intro j hj
 have hm:Z (d3 (.inr j))∈D:=
  mem_inter.mpr ⟨mem_image_of_mem Z (mem_univ _),hj⟩
 obtain⟨i,he⟩:=e.surjective ⟨_,hm⟩
 have h:Z (d3 (.inl i))=Z (d3 (.inr j)):=(ho i).trans (congrArg Subtype.val he)
 exact Sum.inl_ne_inr (d3.injective (Z.injective h))
end bI
end
section
open Finset bI aQ aL
namespace cX
def jJ{A B:Type*}(p:A→B):Prop:=
 ∀b c,∃e:Equiv.Perm A,∀a,p a=b↔p (e a)=c
lemma fa{A B:Type*}[Fintype A][Fintype B]{p:A→B}
  (hp:jJ p)(f:B→ℝ):
  (∑a,f (p a))=(Fintype.card A:ℝ)*((∑b,f b)/(Fintype.card B:ℝ)):=by
 classical
 cases isEmpty_or_nonempty A with
 | inl h=>simp
 | inr h=>
  let t7:=p (Classical.arbitrary A)
  let c:=Fintype.card {a//p a=t7}
  have card (b:B):Fintype.card {a//p a=b}=c:=by
   obtain⟨e,he⟩:=hp b t7
   exact Fintype.card_congr (e.subtypeEquiv he)
  have eq (g:B→ℝ):(∑a,g (p a))=(c:ℝ)*∑b,g b:=by
   rw[←Fintype.sum_fiberwise' p g,mul_sum]
   apply sum_congr rfl
   intro b _
   rw[sum_const,card_univ,nsmul_eq_mul,card b]
  have bq:=eq (fun _=>1)
  simp only[sum_const,card_univ,nsmul_eq_mul,mul_one]at bq
  have hb:0<(Fintype.card B:ℝ):=by
   exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty B from⟨t7⟩)
  rw[eq,bq,mul_assoc,←mul_div_assoc,mul_comm (Fintype.card B:ℝ),
    mul_div_cancel_right₀ _ hb.ne']
variable{α κ:Type*}[Fintype α][DecidableEq α][Fintype κ][DecidableEq κ]
def cV(x:κ↪α)(h:Equiv.Perm α):κ↪α:=x.trans h.toEmbedding
omit [DecidableEq α] [DecidableEq κ]in
lemma fM(x:κ↪α):jJ (cV x):=by
 intro X Y
 obtain⟨p,hp⟩:=c3.l3 X Y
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
  change p (cV x h i)=Y i
  rw[he,hp]
 ·intro he
  apply Function.Embedding.ext
  intro i
  apply p.injective
  rw[hp]
  exact congrArg (fun z:κ↪α=>z i) he
abbrev m3 (x X:κ↪α):={h:Equiv.Perm α//cV x h=X}
omit [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]in
lemma cY{x X:κ↪α}(h:m3 x X)(i:κ):h.val (x i)=X i:=
 congrArg (fun y:κ↪α=>y i) h.property
def m4(x X:κ↪α)(p:Equiv.Perm α)(hp:∀i,p (x i)=x i):
  Equiv.Perm (m3 x X) where
 toFun h:=⟨p.symm.trans h.val,by
  apply Function.Embedding.ext
  intro i
  change h.val (p.symm (x i))=X i
  rw[show p.symm (x i)=x i from p.symm_apply_eq.mpr (hp i).symm,cY]⟩
 invFun h:=⟨p.trans h.val,by
  apply Function.Embedding.ext
  intro i
  change h.val (p (x i))=X i
  rw[hp,cY]⟩
 left_inv h:=by apply Subtype.ext;ext;simp
 right_inv h:=by apply Subtype.ext;ext;simp
section wc
variable{ι:Type*}
def t8(x X:κ↪α)(u:ι↪α)(hu:∀i,u i∉bn X)(h:m3 x X):
  ι↪↥(bn x)ᶜ where
 toFun i:=⟨h.val.symm (u i),by
  apply mem_compl.mpr
  intro hm
  obtain⟨j,_,hj⟩:=mem_image.mp hm
  apply hu i
  refine mem_image.mpr ⟨j,mem_univ _,?_⟩
  rw[←cY h j,hj,Equiv.apply_symm_apply]⟩
 inj' i j he:=u.injective (h.val.symm.injective (congrArg Subtype.val he))
omit [DecidableEq κ]in
lemma kS[Fintype ι](x X:κ↪α)(u:ι↪α)
  (hu:∀i,u i∉bn X):jJ (t8 x X u hu):=by
 intro y z
 obtain⟨p,jF,hp⟩:=c3.mS (bn x) y z
 let e:=m4 x X p (fun i=>jF _ (mem_image_of_mem x (mem_univ i)))
 refine⟨e,fun h=> ?_⟩
 have he (i:ι):(t8 x X u hu (e h) i).val=p (t8 x X u hu h i).val:=rfl
 constructor
 ·intro eq
  apply Function.Embedding.ext
  intro i
  apply Subtype.ext
  rw[he,eq,hp]
 ·intro eq
  apply Function.Embedding.ext
  intro i
  apply Subtype.ext
  apply p.injective
  rw[←he,eq,hp]
end wc
def ec(w h:Equiv.Perm α)(x:κ↪α):κ→α:=
 fun i=>h.symm (w (h (x i)))
section m5
variable{ι J:Type*}[Fintype ι][DecidableEq ι][Fintype J][DecidableEq J]
omit [DecidableEq κ] [DecidableEq J]in
lemma qy(w:Equiv.Perm α)(x X:κ↪α)(eO d3:J⊕ι≃κ)
  (t9:∀j,X (eO (.inl j))=w (X (d3 (.inl j))))
  (vf:∀i,w (X (d3 (.inr i)))∉bn X)
  {f:(κ→α)→ℝ}(hz:∀z,f z≠0→Function.Injective z):
  (∑h:m3 x X,f (ec w h.val x))=
    (Fintype.card (m3 x X):ℝ)*cU eO d3 f x:=by
 let u:ι↪α:=⟨fun i=>w (X (d3 (.inr i))),fun _ _ h=>
  Sum.inr.inj (d3.injective (X.injective (w.injective h)))⟩
 have hu:∀i,u i∉bn X:=vf
 let F (z:ι↪↥(bn x)ᶜ):=
  dq d3 f (aU eO α x).1 (fun i=>(z i).val)
 rw[gv hz eO d3 x x.injective]
 refine Eq.trans ?_ (fa (kS x X u hu) F)
 apply sum_congr rfl
 intro h _
 apply congrArg f
 apply(aU d3 α).injective
 rw[Equiv.apply_symm_apply]
 apply Prod.ext
 ·funext j
  change h.val.symm (w (h.val (x (d3 (.inl j)))))=x (eO (.inl j))
  rw[cY,←t9,←cY h (eO (.inl j)),Equiv.symm_apply_apply]
 ·funext i
  change h.val.symm (w (h.val (x (d3 (.inr i)))))=
   h.val.symm (w (X (d3 (.inr i))))
  rw[cY]
end m5
noncomputable def b2(w:Equiv.Perm α)(f:(κ→α)→ℝ)(x:κ↪α):ℝ:=
 (∑h:Equiv.Perm α,f (ec w h x))/(Fintype.card (Equiv.Perm α):ℝ)
omit [DecidableEq κ]in
lemma s7(w:Equiv.Perm α)(x:κ↪α)
  (eO d3:∀X:κ↪α,ly κ (bF w (bn X)).card≃κ)
  (s8:∀X,(∀j,X (eO X (.inl j))=w (X (d3 X (.inl j))))∧
    (∀j,w (X (d3 X (.inr j)))∉bn X))
  {f:(κ→α)→ℝ}(hz:∀z,f z≠0→Function.Injective z):
  b2 w f x=
  (∑X,cU (eO X) (d3 X) f x)/(Fintype.card (κ↪α):ℝ):=by
 let G (X:κ↪α):=cU (eO X) (d3 X) f x
 have hs:(∑h:Equiv.Perm α,f (ec w h x))=∑h,G (cV x h):=by
  rw[←Fintype.sum_fiberwise (cV x) (fun h=>f (ec w h x)),
    ←Fintype.sum_fiberwise' (cV x) G]
  apply sum_congr rfl
  intro X _
  rw[sum_const,card_univ,nsmul_eq_mul]
  exact qy w x X (eO X) (d3 X) (s8 X).1 (s8 X).2 hz
 have fE:(Fintype.card (Equiv.Perm α):ℝ)≠0:=by positivity
 rw[b2,hs,fa (fM x) G,mul_comm,mul_div_cancel_right₀ _ fE]
end cX
end
end ab
namespace ab
section
open Finset ai
namespace cE
variable{V:Type*}[Fintype V][DecidableEq V]{m i:ℕ}
lemma dV(hi:i≤ m)(A:aR V i):
  (((univ : Finset V).powersetCard m).filter (fun S => A.val ⊆ S)).card =
    (Fintype.card V-i).choose (m-i):=by
 have hc:((univ:Finset V)\A.val).card=Fintype.card V-i:=by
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
  obtain⟨hr,eV⟩:=mem_powersetCard.mp hR
  have hd:Disjoint R A.val:=
   disjoint_left.mpr fun _ hx=>(mem_sdiff.mp (hr hx)).2
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,subset_union_right⟩
  rw[card_union_of_disjoint hd,eV,A.property,Nat.sub_add_cancel hi]
 ·intro S hS
  exact sdiff_union_of_subset (mem_filter.mp hS).2
 ·intro R hR
  have hr:=(mem_powersetCard.mp hR).1
  ext x
  rw[mem_sdiff,mem_union]
  exact⟨fun h=>h.1.resolve_right h.2,
   fun hx=>⟨Or.inl hx,(mem_sdiff.mp (hr hx)).2⟩⟩
end cE
end
section
open Finset
namespace ak
variable{A G C I J α:Type*}[Fintype A]
lemma fN{c p δ:ℝ}(hc:0≤c)(oA:0<δ)(E:A→ℝ)
  (h0:∀x,0≤E x)(hE:c*∑x,E x≤p*δ^2):
  c*(∑x,if δ^2<E x then(1:ℝ)else 0)≤p:=by
 apply le_of_mul_le_mul_right _ (pow_pos oA 2)
 rw[mul_assoc,sum_mul]
 apply le_trans _ hE
 apply mul_le_mul_of_nonneg_left _ hc
 apply sum_le_sum
 intro x _
 split
 ·rw[one_mul];exact le_of_lt ‹_›
 ·rw[zero_mul];exact h0 x
variable[Fintype I][DecidableEq I][Fintype α][DecidableEq α][Fintype G][Fintype C]
end ak
end
section
namespace aC
open Finset
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{i s:ℕ}
def af(x:Fin i↪V):Finset V:=(univ.image x)ᶜ
def cS(x:Fin i↪V)(f:(Fin s→V)→ℝ)
  (z:Fin s→↥(af x)):ℝ:=f (fun a=>(z a).val)
lemma card(x:Fin i↪V):Fintype.card ↥(af x)=Fintype.card V-i:=by
 rw[Fintype.card_coe,af,card_compl,card_image_of_injective _ x.injective,
  card_univ,Fintype.card_fin]
lemma aI{x:Fin i↪V}{a:V}:
  a∈af x↔∀j,a≠x j:=by
 simp[af,eq_comm]
variable{x:Fin i↪V}{f:(Fin s→V)→ℝ}
omit [DecidableEq V]in
private lemma fO
  (hf:ak.a3 (fun x:Fin i↪V=>(x:Fin i→V)) x f)
  {z:Fin s→V}(hz:f z≠0):ak.fJ x z:=by
 by_contra h
 exact hz (hf.1 _ h)
lemma support
  (hf:ak.a3 (fun x:Fin i↪V=>(x:Fin i→V)) x f):
  ∀z,cS x f z≠0→Function.Injective z:=by
 intro z hz a b ry
 have h:=fO hf (z:=fun t=>(z t).val) hz
 exact h.1 (congrArg Subtype.val ry)
lemma a3
  (hf:ak.a3 (fun x:Fin i↪V=>(x:Fin i→V)) x f):
  aL.bo (cS x f):=by
 intro j z
 let u:Fin s→V:=fun t=>(z t).val
 calc
  _=∑a∈af x,f (Function.update u j a):=by
   refine sum_bij' (fun a _=>a.val) (fun a ha=>⟨a,ha⟩)
    (fun a _=>a.property) (fun _ _=>mem_univ _) (fun _ _=>rfl)
    (fun _ _=>rfl) ?_
   intro a _
   unfold cS
   apply congrArg f
   funext t
   by_cases h:t=j<;>simp[h,u]
  _=∑a,f (Function.update u j a):=by
   apply sum_subset (subset_univ _)
   intro a _ ha
   by_contra dn
   apply ha
   apply aI.mpr
   intro k
   simpa only[Function.update_self]using(fO hf dn).2 j k
  _=0:=hf.2 u j
lemma vg
  (hf:ak.a3 (fun x:Fin i↪V=>(x:Fin i→V)) x f):
  (∑z:Fin s↪↥(af x),cS x f z^2)=ak.sq f:=by
 classical
 let lift (z:Fin s↪↥(af x)):Fin s→V:=fun k=>(z k).val
 let S:=univ.image lift
 have hS:(∑z∈S,f z^2)=∑z:Fin s↪↥(af x),cS x f z^2:=by
  unfold S
  rw[sum_image]
  ·rfl
  ·intro a _ b _ h
   exact Function.Embedding.ext fun k=>Subtype.ext (congrFun h k)
 rw[←hS,ak.sq]
 apply sum_subset (subset_univ _)
 intro z _ hz
 have h0:f z=0:=by
  by_contra dn
  have hv:=fO hf dn
  let v:Fin s↪↥(af x):=
   ⟨fun k=>⟨z k,aI.mpr (hv.2 k)⟩,
     fun _ _ h=>hv.1 (congrArg Subtype.val h)⟩
  exact hz (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
 rw[h0,zero_pow (by decide:2≠0)]
end
end aC
end
section
open Finset ai dw
namespace cE
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{m i s:ℕ}
def rL(V:Type*)[Fintype V][DecidableEq V](m i s:ℕ)(b:ℝ):
  aO (aM V m s)→ₗ[ℝ] aO (aM V i s) where
 toFun f:=WithLp.toLp 2 (fun e=>
  (b/(Fintype.card V-i).choose (m-i))*
    ∑P:aR V m,if e.1.val⊆P.val then f (P,e.2)else 0)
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
lemma m6{G:Type*}[Fintype G](w:G→ℝ)(a:G→Equiv.Perm V)
  (b:ℝ)(x:aO (aM V m s)):
  bm w (fun g=>aX i s (a g)) (rL V m i s b x)=
   rL V m i s b (bm w (fun g=>aX m s (a g)) x):=
 fH w a _ (b/(Fintype.card V-i).choose (m-i)) (fun _ _=>rfl) x
lemma f6(hi:i≤ m)(b:ℝ)(x:aO (aM V m s))(e:aM V i s):
  rL V m i s b x e=b*bj.bt univ m (c4 x e.2) e.1.val:=by
 change(b/(Fintype.card V-i).choose (m-i))*
  (∑P:aR V m,if e.1.val⊆P.val then x (P,e.2)else 0)=_
 unfold bj.bt
 dsimp only
 rw[dV hi e.1,sum_filter,div_mul_eq_mul_div,←mul_div_assoc]
 congr 2
 symm
 apply sum_bij (fun S hS=>(⟨S,(mem_powersetCard.mp hS).2⟩:aR V m))
 ·exact fun _ _=>mem_univ _
 ·exact fun _ _ _ _ h=>congrArg Subtype.val h
 ·exact fun P _=>⟨P.val,mem_powersetCard.mpr ⟨subset_univ _,P.property⟩,rfl⟩
 ·intro S hS
  rw[c4,dif_pos (mem_powersetCard.mp hS).2]
lemma m7(hi:i≤ m)(x:aO (aM V m s))(e:aM V i s):
  rL V m i s 1 x e=bj.bt univ m (c4 x e.2) e.1.val:=by
 rw[f6 hi,one_mul]
lemma rM(hi:i≤ m)(b:ℝ)(f:aO (aM V m s)):
  rL V m i s b f=b•rL V m i s 1 f:=by
 ext e
 rw[f6 hi,PiLp.smul_apply,m7 hi]
 rfl
lemma l9{D:ℕ}(hi:i≤ m)(hm:m≤Fintype.card V)
  (hs:2*s≤D)(hn:D≤Fintype.card V)
  (w:Equiv.Perm V→ℝ)(hw:∀g,0≤w g)(eg:∑g,w g=1)
  (gj:∀g,w g⁻¹=w g){ξ:ℝ}(lr:0≤ξ)
  (gz:∀u:aO (aa V D),(∑x,u x)=0→
    ‖bm w (ah D) u‖ ≤ξ* ‖u‖)
  (f:aO (aM V m s)):
  ‖bm (aE w) (aX i s) (rL V m i s (aV V m i) f)‖ ≤
    max ξ (beta m i (D-2*s))* ‖f‖ :=by
 let t:=min m (D-2*s)
 have ht:t≤ m:=min_le_left _ _
 have hd:t+2*s≤D:=by unfold t;omega
 let B:=rL V m i s (aV V m i)
 let L:=rL V m t s 1
 have h1:=oJ hi hm B (f6 hi _)
 have h2:=gT hi hm ht B L (f6 hi _) (m7 ht)
 rw[←rJ m i (D-2*s)]
 exact e3 hd hn w hw eg gj B L
  (m6 (aE w) id _) (m6 (aE w) id _)
  lr gz h1 h2 f
def iM{j:ℕ}(f:aO (aM V j s)):ℝ:= ‖f‖^2/bq V j
lemma qz{D:ℕ}(hi:i≤ m)(hm:m≤Fintype.card V)
  (hs:2*s≤D)(hn:D≤Fintype.card V)
  (w:Equiv.Perm V→ℝ)(hw:∀g,0≤w g)(eg:∑g,w g=1)
  (gj:∀g,w g⁻¹=w g){ξ:ℝ}(lr:0≤ξ)
  (gz:∀u:aO (aa V D),(∑x,u x)=0→
    ‖bm w (ah D) u‖ ≤ξ* ‖u‖)
  (f:aO (aM V m s)):
  iM (bm (aE w) (aX i s) (rL V m i s 1 f)) ≤
      (max ξ (beta m i (D-2*s)))^2*iM f:=by
 have h:=pow_le_pow_left₀ (norm_nonneg _) (l9 hi hm hs hn w hw eg gj lr gz f) 2
 rw[rM hi,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
  m0,mul_pow,div_mul_eq_mul_div,mul_div_assoc]at h
 unfold iM
 rw[←mul_div_assoc,le_div_iff₀ (iK hm),mul_comm _ (bq V m)]
 exact h
end
end cE
end
section
open Finset ai dw cE ak
namespace aj
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{i s m D:ℕ}
def jK(V:Type*)[Fintype V](i:ℕ):
  bI.aR V (Fintype.card (Fin i))≃aR V i where
 toFun S:=⟨S.val,(bI.gA S).trans (Fintype.card_fin i)⟩
 invFun S:=⟨S.val,mem_powersetCard.mpr ⟨subset_univ _,
  S.property.trans (Fintype.card_fin i).symm⟩⟩
 left_inv _:=rfl
 right_inv _:=rfl
def wd(V:Type*)[Fintype V][DecidableEq V](i:ℕ):
  aa V i≃aR V i×Equiv.Perm (Fin i):=
 bI.ej.trans ((jK V i).prodCongr (Equiv.refl _))
def cj(x:aa V i):aR V i:=(wd V i x).1
lemma lz(x:aa V i):(cj x).val=univ.image x:=
 (bI.ek x).symm
omit [DecidableEq V]in
lemma jL:(Fintype.card (aR V i):ℝ)=bq V i:=by
 rw[←Fintype.card_congr (jK V i)]
 simp[bI.aR,bq]
lemma oL(c:ℝ)(u8:(∑_x:aa V i,c)=1)
  (f:aR V i→ℝ):
  c*∑x:aa V i,f (cj x)=(∑S,f S)/bq V i:=by
 have hc:(Fintype.card (Equiv.Perm (Fin i)):ℝ)*c*bq V i=1:=by
  rw[sum_const,card_univ,nsmul_eq_mul,Fintype.card_congr (wd V i),
   Fintype.card_prod,Nat.cast_mul,jL]at u8
  exact Eq.trans (by ring) u8
 have hn:bq V i≠0:=by intro he;rw[he,mul_zero]at hc;exact zero_ne_one hc
 unfold cj
 rw[Equiv.sum_comp (wd V i) (fun p=>f p.1),Fintype.sum_prod_type_right]
 simp only[sum_const,card_univ,nsmul_eq_mul]
 apply(eq_div_iff hn).mpr
 calc
  _=((Fintype.card (Equiv.Perm (Fin i)):ℝ)*c*bq V i)*∑S,f S:=by ring
  _=_:=by rw[hc,one_mul]
def block(E:aO (aM V i s))(S:aR V i)(z t:Fin s→V):ℝ:=
 if hz:Function.Injective z then
  if ht:Function.Injective t then E (S,⟨z,hz⟩,⟨t,ht⟩)else 0
 else 0
lemma g4(f:(Fin s→V)→ℝ)(g:aa V s→ℝ)
  (hi:∀z:aa V s,f z=g z)
  (hz:∀z,¬Function.Injective z→f z=0):
  (∑z,f z)=∑z,g z:=by
 let u:=fun z:aa V s=>(z:Fin s→V)
 have he:(∑z∈univ.image u,f z)=∑z,g z:=by
  rw[sum_image]
  ·exact sum_congr rfl fun z _=>hi z
  ·exact fun _ _ _ _ h=>Function.Embedding.ext (congrFun h)
 rw[←he]
 symm
 apply sum_subset (subset_univ _)
 intro z _ hn
 exact hz z (fun h=>hn (mem_image.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩))
lemma oM(E:aO (aM V i s)):
  (∑S,fI (block E S))= ‖E‖^2:=by
 rw[←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_prod_type]
 apply sum_congr rfl
 intro S _
 rw[Fintype.sum_prod_type]
 unfold fI
 apply g4
 ·intro z
  apply g4
  ·intro t
   simp[block,z.injective,t.injective,pow_two]
  ·intro t ht
   simp[block,ht]
 ·intro z hz
  simp[block,hz]
lemma oN(E:aO (aM V i s))(c:ℝ)
  (u8:(∑_x:aa V i,c)=1):
  c*∑x:aa V i,fI (block E (cj x))=iM E:=by
 rw[oL c u8 (fun S=>fI (block E S)),oM]
 rfl
def d5(i:ℕ)(σ:Equiv.Perm V→ℝ)(M:aO (aM V m s)):=
 bm σ (aX i s) (rL V m i s 1 M)
lemma jM(σ:Equiv.Perm V→ℝ)(M:aO (aM V m s))(e:aM V i s):
  d5 i (aE σ) M e=
   d5 i σ M e-d5 i (aA _) M e:=by
 simp only[d5,bw,aE,sub_mul,sum_sub_distrib]
def aT (x:aa V i):Fin i→V:=x
variable{G C:Type*}[Fintype G][Fintype C]
end
end aj
end
section
namespace gB
open ai Finset
variable{V A L:Type*}[Fintype V][DecidableEq V][Fintype A][Fintype L]{m s:ℕ}
lemma oO(v:A→ℝ):
  (∑b,∑c,v b*v c/(∑k,v k))=∑k,v k:=by
 simp only[←sum_div,←mul_sum,←sum_mul]
 by_cases h:(∑k,v k)=0
 ·simp[h]
 ·exact mul_div_cancel_right₀ _ h
lemma kT (v:L→A→ℝ)
  (hv:∀l b,v l b=0∨v l b=1/(Fintype.card A:ℝ)):
  (∑l,∑b,v l b*v l b/(∑k,v l k))=
    ((univ.filter (fun l=>(∑k,v l k)≠0)).card:ℝ)/Fintype.card A:=by
 classical
 let c:=(1:ℝ)/(Fintype.card A:ℝ)
 let M (l:L):=∑k,v l k
 have ua (l:L) (b:A):v l b*v l b=c*v l b:=by
  rcases hv l b with h | h
  ·simp only[h,mul_zero]
  ·rw[h]
 have rD (l:L):
   (∑b,v l b*v l b/(∑k,v l k))=if M l≠0 then c else 0:=by
  simp only[ua,←sum_div,←mul_sum]
  change c*M l/M l=_
  by_cases h:M l=0
  ·simp[h]
  ·rw[if_pos h,mul_div_cancel_right₀ _ h]
 simp only[rD,←sum_filter,sum_const,nsmul_eq_mul,c,M,←mul_div_assoc,mul_one]
end gB
end
section
namespace bX
open ai Finset ak
variable{V A L:Type*}[Fintype V][DecidableEq V][Fintype A][Fintype L]{i m s:ℕ}
noncomputable def cx(i m:ℕ)(σ:Equiv.Perm V→ℝ)(x:aa V i)
  (h:Equiv.Perm V)(Q:aR V m):=
 if(cI i h (aj.cj x)).val⊆Q.val then
  σ h/(Fintype.card V-i).choose (m-i)
 else 0
lemma g5(σ:Equiv.Perm V→ℝ)(jk:∀h,0≤σ h)
  (x:aa V i)(h:Equiv.Perm V)(Q:aR V m):0≤cx i m σ x h Q:=by
 unfold cx
 split
 ·exact div_nonneg (jk h) (Nat.cast_nonneg _)
 ·exact le_rfl
lemma lA(hi:i≤ m)(hm:m≤Fintype.card V)(σ:Equiv.Perm V→ℝ)
  (x:aa V i)(h:Equiv.Perm V):(∑Q,cx i m σ x h Q)=σ h:=by
 let P:=cI i h (aj.cj x)
 have hc:((univ:Finset (aR V m)).filter (fun Q=>P.val⊆Q.val)).card=
   (Fintype.card V-i).choose (m-i):=by
  rw[←cE.dV hi P]
  refine card_bij' (fun Q _=>Q.val)
   (fun S hs=>⟨S,(mem_powersetCard.mp (mem_filter.mp hs).1).2⟩) ?_ ?_ ?_ ?_
  ·intro Q hQ
   exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,Q.property⟩,
    (mem_filter.mp hQ).2⟩
  ·intro S hs
   exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
  ·exact fun _ _=>rfl
  ·exact fun _ _=>rfl
 have hp:0<(((Fintype.card V-i).choose (m-i)):ℝ):=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))
 unfold cx
 rw[←sum_filter,sum_const,nsmul_eq_mul,hc,mul_div_cancel₀ _ hp.ne']
end bX
end
section
open Finset ai dw ak aj
namespace dx
noncomputable section
variable{V A L Ω:Type*}[Fintype V][DecidableEq V][Fintype A][Fintype L][Fintype Ω]{i m s D:ℕ}
def g6(m8:aR V m→A→L)[DecidableEq L](ν:A→ℝ)
  (Q:aR V m)(l:L)(b:A):ℝ:=if m8 Q b=l then ν b else 0
end
end dx
end
end ab
end
section
namespace ab
section
namespace dy
open Finset ai aj _root_.ab.aC
variable{V:Type*}[Fintype V][DecidableEq V]{m i s:ℕ}
def lift(x:aa V i)(z:Fin s↪↥(af x)):aa V s:=
 ⟨fun k=>(z k).val,fun _ _ h=>z.injective (Subtype.ext h)⟩
end dy
end
section
namespace aq
open Finset aQ
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{W:ℕ}
def rN(S:Finset (Equiv.Perm V))(W:ℕ)(g:Equiv.Perm V):Prop:=
 ∃l:List (Equiv.Perm V),(∀a∈l,a∈S)∧l.length≤W∧l.prod=g
def aD(S:Finset (Equiv.Perm V))(W:ℕ):Finset (Equiv.Perm V):=by
 classical
 exact univ.filter (rN S W)
variable{S:Finset (Equiv.Perm V)}{a b:Equiv.Perm V}
@[simp] lemma c6:a∈aD S W↔rN S W a:=by
 classical
 simp[aD]
lemma bU(S:Finset (Equiv.Perm V))(W:ℕ):1∈aD S W:=
 c6.mpr ⟨[],by simp⟩
instance(S:Finset (Equiv.Perm V))(W:ℕ):Nonempty ↥(aD S W):=⟨⟨1,bU S W⟩⟩
lemma b7{R:ℕ}(ha:a∈aD S W)(hb:b∈aD S R):
  a*b∈aD S (W+R):=by
 obtain⟨u,hu,hU,rfl⟩:=c6.mp ha
 obtain⟨v,hv,hV,rfl⟩:=c6.mp hb
 refine c6.mpr ⟨u++v, ?_, ?_,List.prod_append⟩
 ·intro c hc
  exact(List.mem_append.mp hc).elim (hu c) (hv c)
 ·rw[List.length_append]
  exact Nat.add_le_add hU hV
lemma fb(hs:∀g∈S,g⁻¹∈S)(ha:a∈aD S W):a⁻¹∈aD S W:=by
 obtain⟨u,hu,hU,rfl⟩:=c6.mp ha
 refine c6.mpr ⟨(u.reverse.map fun g=>g⁻¹), ?_,by simpa, ?_⟩
 ·intro c hc
  obtain⟨g,hg,rfl⟩:=List.mem_map.mp hc
  exact hs g (hu g (List.mem_reverse.mp hg))
 ·clear hu hU ha
  induction u with
  | nil=>simp
  | cons x u ih=>
   rw[List.reverse_cons,List.map_append,List.prod_append,ih]
   simp
lemma cJ(hs:∀g∈S,g⁻¹∈S)(ha:a∈aD S W)(hb:b∈aD S W):
  b⁻¹*a∈aD S (2*W):=by
 rw[two_mul]
 exact b7 (fb hs hb) ha
def p5(S:Finset (Equiv.Perm V))(W:ℕ):Prop:=
 ∀g∈aD S (2*W),g≠1→
  51*Fintype.card V<100*(univ.filter (fun v=>g v≠v)).card
lemma rO(hs:∀g∈S,g⁻¹∈S)(h:p5 S W)
  (a b:↥(aD S W))(dn:a≠b):
  100*(a1 (b.val⁻¹*a.val)).card<49*Fintype.card V:=by
 have hd:b.val⁻¹*a.val≠1:=by
  intro he
  exact dn (Subtype.ext (inv_mul_eq_one.mp he).symm)
 have hp:=h _ (cJ hs a.property b.property) hd
 have he:=card_filter_add_card_filter_not (s:=(univ:Finset V))
  (fun v=>(b.val⁻¹*a.val) v=v)
 rw[card_univ]at he
 change 51*Fintype.card V<
  100*(univ.filter (fun v=>¬(b.val⁻¹*a.val) v=v)).card at hp
 unfold a1
 omega
end
end aq
end
section
namespace cb
open Finset ai _root_.ab.aC aQ
variable{V:Type*}[Fintype V][DecidableEq V]{i s:ℕ}
def el(a b:Equiv.Perm V):=univ.filter (fun v=>a v=b v)
lemma bP{a b:Equiv.Perm V}{v:V}:
  v∈el a b↔a v=b v:=by simp[el]
def f7(h a b:Equiv.Perm V):Equiv.Perm V:=
 h.trans (a.trans (b.symm.trans h.symm))
omit [Fintype V] [DecidableEq V]in
lemma jN(h a b:Equiv.Perm V)(v w:V):
  f7 h a b v=w↔a (h v)=b (h w):=by
 change h.symm (b.symm (a (h v)))=w↔_
 rw[Equiv.symm_apply_eq,Equiv.symm_apply_eq]
lemma qA(x:aa V i)(h a b:Equiv.Perm V)
  (s9:∀j,a (h (x j))=b (h (x j)))(v:V):
  v∈af x↔f7 h a b v∈af x:=by
 have hf (j:Fin i):f7 h a b (x j)=x j:=(jN _ _ _ _ _).mpr (s9 j)
 rw[aI,aI]
 constructor
 ·intro hv j we
  exact hv j ((f7 h a b).injective (we.trans (hf j).symm))
 ·intro hv j we
  exact hv j ((congrArg (f7 h a b) we).trans (hf j))
noncomputable def iN(x:aa V i)(h a b:Equiv.Perm V):Equiv.Perm ↥(af x):=
 if s9:∀j,a (h (x j))=b (h (x j))then
  (f7 h a b).subtypeEquiv (qA x h a b s9)
 else Equiv.refl _
lemma ma(x:aa V i)(h a b:Equiv.Perm V)
  (s9:∀j,a (h (x j))=b (h (x j)))(v w:↥(af x)):
  iN x h a b v=w↔a (h v.val)=b (h w.val):=by
 rw[iN,dif_pos s9,←jN h a b v.val w.val]
 exact⟨fun e=>congrArg Subtype.val e,fun e=>Subtype.ext e⟩
lemma m9(x:aa V i)(h a b:Equiv.Perm V)
  (s9:∀j,a (h (x j))=b (h (x j))):
  (a1 (iN x h a b)).card+i=(el a b).card:=by
 let S:=univ.image x
 let E:=el (h.trans a) (h.trans b)
 have hc:S.card=i:=by
  unfold S
  rw[card_image_of_injective _ x.injective,card_univ,Fintype.card_fin]
 have jO:S⊆E:=by
  intro v hv
  obtain⟨j,_,rfl⟩:=mem_image.mp hv
  exact bP.mpr (s9 j)
 have he:E.card=(el a b).card:=by
  refine card_bij' (fun v _=>h v) (fun v _=>h.symm v) ?_ ?_
   (fun v _=>h.symm_apply_apply v) (fun v _=>h.apply_symm_apply v)
  ·intro v hv
   exact bP.mpr ((bP (a:=h.trans a) (b:=h.trans b) (v:=v)).mp hv)
  ·intro v hv
   apply bP.mpr
   change a (h (h.symm v))=b (h (h.symm v))
   rw[h.apply_symm_apply]
   exact bP.mp hv
 have hf:(a1 (iN x h a b)).card=(E\S).card:=by
  refine card_bij (fun v _=>v.val) ?_ (fun _ _ _ _ e=>Subtype.ext e) ?_
  ·intro v hv
   refine mem_sdiff.mpr ⟨?_,mem_compl.mp v.property⟩
   exact bP.mpr ((ma x h a b s9 v v).mp (mem_filter.mp hv).2)
  ·intro v hv
   obtain⟨rK,hs⟩:=mem_sdiff.mp hv
   let w:↥(af x):=⟨v,mem_compl.mpr hs⟩
   exact⟨w,mem_filter.mpr ⟨mem_univ _,(ma x h a b s9 w w).mpr
    ((bP (a:=h.trans a) (b:=h.trans b) (v:=v)).mp rK)⟩,rfl⟩
 rw[hf,card_sdiff_of_subset jO,←hc,Nat.sub_add_cancel (card_le_card jO),he]
end cb
end
section
open Finset ai aQ cb
namespace aq
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{W m:ℕ}
def bl(Q:aR V m):Fin m≃↥Q.val:=
 Fintype.equivOfCardEq (by rw[Fintype.card_fin,Fintype.card_coe,Q.property])
def m8(Q:aR V m)(a:↥(aD S W)):aa V m where
 toFun k:=a.val (bl Q k).val
 inj' _ _ h:=(bl Q).injective (Subtype.ext (a.val.injective h))
lemma qB(Q:aR V m)(a b:↥(aD S W)):
  m8 Q a=m8 Q b↔∀v∈Q.val,a.val v=b.val v:=by
 constructor
 ·intro he v hv
  obtain⟨k,hk⟩:=(bl Q).surjective ⟨v,hv⟩
  have hh:a.val (bl Q k).val=b.val (bl Q k).val:=
   congrArg (fun z:aa V m=>z k) he
  rwa[hk]at hh
 ·intro h
  exact Function.Embedding.ext fun k=>h _ (bl Q k).property
lemma b3(V:Type*)[Fintype V](m:ℕ):
  Fintype.card (aa V m)=(Fintype.card V).descFactorial m:=by
 unfold aa
 rw[Fintype.card_embedding_eq,Fintype.card_fin]
end
end aq
end
section
namespace jP
lemma jQ(n m B:ℕ)(hn:1<n)(hB:0<B):
  (n.descFactorial m:ℝ)/B≤
    (n:ℝ)^((m:ℝ)-Real.log (B:ℝ)/Real.log (n:ℝ)):=by
 have bC:(1:ℝ)<n:=by exact_mod_cast hn
 have hp:0<(n:ℝ):=by positivity
 have qC:=(Real.log_pos bC).ne'
 have he:(n:ℝ)^(Real.log (B:ℝ)/Real.log (n:ℝ))=B:=by
  rw[Real.rpow_def_of_pos hp,mul_div_cancel₀ _ qC,Real.exp_log (by positivity)]
 rw[Real.rpow_sub hp,Real.rpow_natCast,he]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast Nat.descFactorial_le_pow n m
open dw
end jP
end
section
open Finset ai aQ _root_.ab.aC aj
namespace aq
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{W m i s:ℕ}
def fP(S:Finset (Equiv.Perm V))(W m:ℕ):
  aR V m→↥(aD S W)→aa V m:=m8
def p6(S:Finset (Equiv.Perm V))(W:ℕ):↥(aD S W)→Equiv.Perm V:=
 Subtype.val
lemma g7(S:Finset (Equiv.Perm V))(W m:ℕ)(Q:aR V m)
  (b c:↥(aD S W))(he:fP S W m Q b=fP S W m Q c):
  ∀v∈Q.val,p6 S W b v=p6 S W c v:=(qB Q b c).mp he
def i8(S:Finset (Equiv.Perm V))(W m:ℕ):ℝ:=
 ((Fintype.card V).descFactorial m:ℝ)/(aD S W).card
def ax(S:Finset (Equiv.Perm V))(W:ℕ):ℝ:=
 Real.log (aD S W).card/Real.log (Fintype.card V)
end
end aq
end
section
namespace bc
open Finset ai aq
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{m s:ℕ}(S:Finset (Equiv.Perm V))(W:ℕ)(Q:aR V m)
def e9:Finset (aa V m):=univ.image (fP S W m Q)
def eH(l:aa V m):Finset ↥(aD S W):=
 univ.filter (fun b=>fP S W m Q b=l)
abbrev aJ (Q:aR V m):=
 dx.g6 (fP S W m) (aA ↥(aD S W)) Q
lemma ta:(1:ℝ)/(aD S W).card≠0:=
 div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨1,bU S W⟩).ne')
lemma iO(l:aa V m)(b:↥(aD S W)):
  aJ S W Q l b=
   if fP S W m Q b=l then(1:ℝ)/(aD S W).card else 0:=by
 simp only[aJ,dx.g6,aA,Fintype.card_coe,one_div]
lemma oP(l:aa V m):
  (∑b,aJ S W Q l b)=(eH S W Q l).card*((1:ℝ)/(aD S W).card):=by
 simp only[iO,←sum_filter,sum_const,nsmul_eq_mul,eH]
lemma support:
  (univ.filter fun l=>(∑b,aJ S W Q l b)≠0)=e9 S W Q:=by
 ext l
 simp only[mem_filter,mem_univ,true_and,oP,mul_ne_zero_iff,
  and_iff_left (ta S W),Nat.cast_ne_zero,←Nat.pos_iff_ne_zero,card_pos]
 simp[Finset.Nonempty,eH,e9]
def rP:ℝ:=∑l,∑b,aJ S W Q l b*aJ S W Q l b/(∑k,aJ S W Q l k)
lemma rQ:rP S W Q=((e9 S W Q).card:ℝ)/(aD S W).card:=by
 have hv (l:aa V m) (b:↥(aD S W)):
   aJ S W Q l b=0∨aJ S W Q l b=1/(Fintype.card ↥(aD S W):ℝ):=by
  rw[iO,Fintype.card_coe]
  split
  ·exact Or.inr rfl
  ·exact Or.inl rfl
 rw[rP,gB.kT (aJ S W Q) hv,support,Fintype.card_coe]
lemma na:rP S W Q≤ i8 S W m:=by
 rw[rQ,i8,←b3]
 exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)
lemma nb(hn:1<Fintype.card V):
  rP S W Q≤(Fintype.card V:ℝ)^((m:ℝ)-ax S W):=
 (na S W Q).trans
   (jP.jQ _ _ _ hn (card_pos.mpr ⟨1,bU S W⟩))
end
end bc
end
section
namespace en
open Finset ai
variable{V:Type*}[Fintype V][DecidableEq V]{D:ℕ}
def e4(D:ℕ)(σ:Equiv.Perm V→ℝ):Prop:=
 ∀z:aa V D,(∑t:aa V D,
  |(∑ g : Equiv.Perm V, if ah D g z = t then σ g else 0) -
    (Fintype.card (aa V D):ℝ)⁻¹|)/2≤Real.exp (-10*D)
noncomputable def ck(σ:Equiv.Perm V→ℝ)(z t:aa V D):ℝ:=
 (∑g:Equiv.Perm V,if ah D g z=t then σ g else 0) -
   (Fintype.card (aa V D):ℝ)⁻¹
lemma oQ(σ:Equiv.Perm V→ℝ)(gj:∀g,σ g⁻¹=σ g)
  (z t:aa V D):ck σ z t=ck σ t z:=by
 unfold ck
 congr 1
 apply Fintype.sum_equiv (Equiv.inv _)
 intro g
 change(if ah D g z=t then σ g else 0)=
  (if ah D g⁻¹ t=z then σ g⁻¹ else 0)
 have he:ah D g z=t↔ah D g⁻¹ t=z:=by
  constructor
  ·intro e
   rw[←e,←bJ,inv_mul_cancel,dO]
  ·intro e
   rw[←e,←bJ,mul_inv_cancel,dO]
 simp only[he,gj]
lemma jm(σ:Equiv.Perm V→ℝ)(u:aO (aa V D))
  (hu:(∑t,u t)=0)(z:aa V D):
  bm σ (ah D) u z=∑t,ck σ z t*u t:=by
 rw[bw]
 unfold ck
 simp only[sub_mul,sum_sub_distrib,←mul_sum,hu,mul_zero,sub_zero]
 simp only[sum_mul]
 rw[sum_comm]
 apply sum_congr rfl
 intro g _
 simp[ite_mul]
lemma ub{X:Type*}[Fintype X](a v:X→ℝ)
  {r:ℝ}(hr:(∑t, |a t|)≤r):
  (∑t,a t*v t)^2≤r*∑t, |a t| *(v t)^2:=by
 have w9:=sum_mul_sq_le_sq_mul_sq univ
  (fun t=>Real.sqrt |a t|) (fun t=>Real.sqrt |a t| * |v t|)
 have he (t:X):Real.sqrt |a t| *(Real.sqrt |a t| * |v t|)= |a t*v t| :=by
  rw[←mul_assoc,←sq,Real.sq_sqrt (abs_nonneg _),abs_mul]
 simp only[he,mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]at w9
 calc
  _= |∑t,a t*v t|^2:=(sq_abs _).symm
  _≤(∑t, |a t*v t|)^2:=pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _
  _≤(∑t, |a t|)*∑t, |a t| *(v t)^2:=w9
  _≤_:=mul_le_mul_of_nonneg_right hr
   (sum_nonneg fun _ _=>mul_nonneg (abs_nonneg _) (sq_nonneg _))
lemma g0{X:Type*}[Fintype X](u:aO X):
  ‖u‖ ^2=∑t,(u t)^2:=by
 rw[←real_inner_self_eq_norm_sq,PiLp.inner_apply]
 simp only[Real.inner_apply,sq]
lemma rR(σ:Equiv.Perm V→ℝ)(gj:∀g,σ g⁻¹=σ g)
  (h:e4 D σ)(u:aO (aa V D))(hu:(∑x,u x)=0):
  ‖bm σ (ah D) u‖ ≤(2*Real.exp (-10*D))* ‖u‖ :=by
 let r:=2*Real.exp (-10*D)
 have hr:0≤r:=mul_nonneg (by norm_num) (Real.exp_pos _).le
 have tb (z:aa V D):(∑t, |ck σ z t|)≤r:=by
  unfold ck r
  rw[mul_comm]
  exact(div_le_iff₀ (by norm_num:(0:ℝ)<2)).mp (h z)
 have wg (t:aa V D):(∑z, |ck σ z t|)≤r:=by
  simp_rw[fun z=>oQ σ gj z t]
  exact tb t
 apply(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
 rw[g0,mul_pow,g0]
 calc
  _≤∑z,r*∑t, |ck σ z t| *(u t)^2:=by
   apply sum_le_sum
   intro z _
   rw[jm σ u hu]
   exact ub (ck σ z) (fun t=>u t) (tb z)
  _=r*∑t,(∑z, |ck σ z t|)*(u t)^2:=by
   rw[←mul_sum,sum_comm]
   simp only[sum_mul]
  _≤r*∑t,r*(u t)^2:=
   mul_le_mul_of_nonneg_left
    (sum_le_sum fun t _=>mul_le_mul_of_nonneg_right (wg t) (sq_nonneg _)) hr
  _=_:=by rw[←mul_sum,←mul_assoc,←sq]
end en
end
end ab
namespace ab
section
open Finset ai aj ak
namespace aq
noncomputable section
def wh:ℝ:=1/10^12
def aZ:ℝ:=wh/10^5
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{W i s D:ℕ}
end
end aq
end
section
namespace br
open Finset ai
noncomputable section
structure an(V:Type*)[Fintype V][DecidableEq V]where
 w:Equiv.Perm V→ℝ
 aN:∀g,0≤w g
 a6:∑g,w g=1
namespace an
variable{V:Type*}[Fintype V][DecidableEq V]{p q:an V}{S:Finset (Equiv.Perm V)}{R T i k:ℕ}{e:ℝ}
def E(p:an V)(f:Equiv.Perm V→ℝ):ℝ:=∑g,p.w g*f g
def bf(V:Type*)[Fintype V][DecidableEq V]:an V where
 w:=aA _
 aN _:=inv_nonneg.mpr (Nat.cast_nonneg _)
 a6:=cy
def aK(p:an V)(S:Finset (Equiv.Perm V))(R:ℕ):Prop:=
 ∀g,p.w g≠0→ g∈aq.aD S R
def oR(p:an V)(k:ℕ)(e:ℝ):Prop:=
 ∀x:aa V k,∀f:aa V k→ℝ,(∀y, |f y| ≤1)→
  |p.E (fun g=>f (ah k g x))-(bf V).E (fun g=>f (ah k g x))| ≤e
lemma ext(h:∀g,p.w g=q.w g):p=q:=by
 cases p
 cases q
 congr
 exact funext h
lemma d6(p:an V)(c:ℝ):p.E (fun _=>c)=c:=by
 rw[E,←sum_mul,p.a6,one_mul]
lemma p7(p:an V)(f g:Equiv.Perm V→ℝ):
  p.E (fun h=>f h-g h)=p.E f-p.E g:=by
 simp only[E,mul_sub,sum_sub_distrib]
lemma nc(p:an V)(c:ℝ)(f:Equiv.Perm V→ℝ):
  p.E (fun h=>c*f h)=c*p.E f:=by
 unfold E
 rw[mul_sum]
 exact sum_congr rfl fun h _=>mul_left_comm _ _ _
lemma nd(p:an V)(f:Equiv.Perm V→ℝ){a:ℝ}
  (hf:∀g, |f g| ≤a): |p.E f| ≤a:=by
 unfold E
 refine(abs_sum_le_sum_abs _ _).trans ?_
 refine le_trans ?_ (p.d6 a).le
 refine sum_le_sum fun g _=> ?_
 rw[abs_mul,abs_of_nonneg (p.aN g)]
 exact mul_le_mul_of_nonneg_left (hf g) (p.aN g)
def ds (p q:an V):an V where
 w k:=∑h,q.w h*p.w (h⁻¹*k)
 aN _:=sum_nonneg fun h _=>mul_nonneg (q.aN h) (p.aN _)
 a6:=by
  rw[sum_comm]
  have eP (h:Equiv.Perm V):∑k,p.w (h⁻¹*k)=1:=
   (Equiv.sum_comp (Equiv.mulLeft h⁻¹) p.w).trans p.a6
  simp only[←mul_sum,eP,mul_one,q.a6]
lemma g8(p q:an V)(f:Equiv.Perm V→ℝ):
  (p.ds q).E f=p.E (fun g=>q.E (fun h=>f (h*g))):=by
 simp only[E,ds,sum_mul,mul_sum]
 rw[sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun g h=>
  p.w g*(q.w h*f (h*g)))]
 refine sum_congr rfl fun h _=> ?_
 symm
 apply Fintype.sum_equiv (Equiv.mulLeft h)
 intro g
 change p.w g*(q.w h*f (h*g))=q.w h*p.w (h⁻¹*(h*g))*f (h*g)
 rw[inv_mul_cancel_left]
 ac_rfl
lemma gC (p:an V):(bf V).ds p=bf V:=by
 apply ext
 intro g
 simp only[ds,bf,aA,←sum_mul,p.a6,one_mul]
lemma aK.ds (hp:p.aK S R)(hq:q.aK S T):
  (p.ds q).aK S (R+T):=by
 intro k hk
 by_contra h
 apply hk
 refine sum_eq_zero fun b _=> ?_
 by_cases hb:q.w b=0
 ·rw[hb,zero_mul]
 by_cases ha:p.w (b⁻¹*k)=0
 ·rw[ha,mul_zero]
 have hm:=aq.b7 (hq b hb) (hp _ ha)
 rw[mul_inv_cancel_left,Nat.add_comm]at hm
 exact(h hm).elim
lemma oR.c7(hp:p.oR k e)(hk:i≤k)(hn:k≤Fintype.card V):
  p.oR i e:=by
 intro x f hf
 let wj:Fin i↪Fin k:=
  ⟨fun a=>⟨a.val,Nat.lt_of_lt_of_le a.isLt hk⟩,fun _ _ h=>Fin.ext (congrArg (fun t:Fin k=>t.val) h)⟩
 obtain⟨y⟩:Nonempty (aa V k):=
  Function.Embedding.nonempty_of_card_le (by rw[Fintype.card_fin];exact hn)
 obtain⟨b,hb⟩:=c3.l3 (wj.trans y) x
 let z:=ah k b y
 have he (g:Equiv.Perm V):wj.trans (ah k g z)=ah i g x:=
  Function.Embedding.ext fun a=>congrArg g (hb a)
 have h:=hp z (fun t=>f (wj.trans t)) (fun _=>hf _)
 simpa only[he]using h
end an
end
end br
end
section
namespace br.an
open Finset ai
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{p q:an V}{S:Finset (Equiv.Perm V)}{R k:ℕ}{e d:ℝ}
def aP(p:an V)(x y:aa V k):ℝ:=
 ∑g,if ah k g x=y then p.w g else 0
lemma p8(p:an V)(x:aa V k)(f:aa V k→ℝ):
  p.E (fun g=>f (ah k g x))=∑y,p.aP x y*f y:=by
 simp only[aP,sum_mul,ite_mul,zero_mul]
 rw[sum_comm]
 simp only[sum_ite_eq,mem_univ,↓reduceIte,E]
lemma gD(x:aa V k)(f:aa V k→ℝ):
  (bf V).E (fun g=>f (ah k g x))=
    ∑y,(Fintype.card (aa V k):ℝ)⁻¹*f y:=by
 have hu:=cX.fa (cX.fM x) f
 have hG:(Fintype.card (Equiv.Perm V):ℝ)≠0:=
  Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
 simp only[E,bf,aA,←mul_sum]
 change(Fintype.card (Equiv.Perm V):ℝ)⁻¹*
  (∑g,f (cX.cV x g))=_
 rw[hu,inv_mul_cancel_left₀ hG,div_eq_inv_mul]
lemma oS(p:an V)(x:aa V k)(f:aa V k→ℝ):
  p.E (fun g=>f (ah k g x))-(bf V).E (fun g=>f (ah k g x))=
  ∑y,(p.aP x y-(Fintype.card (aa V k):ℝ)⁻¹)*f y:=by
 rw[p8,gD,←sum_sub_distrib]
 exact sum_congr rfl fun y _=>(sub_mul _ _ _).symm
lemma p9(p:an V)(k:ℕ)(e:ℝ):
  p.oR k e↔∀x:aa V k,
   (∑y:aa V k, |(∑g:Equiv.Perm V,if ah k g x=y then p.w g else 0) -
     (Fintype.card (aa V k):ℝ)⁻¹|)≤e:=by
 constructor
 ·intro hp x
  let r (y:aa V k):=p.aP x y-(Fintype.card (aa V k):ℝ)⁻¹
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
  rw[oS]at h
  change |∑y,r y*f y| ≤e at h
  simp only[hr]at h
  exact(le_abs_self _).trans h
 ·intro hp x f hf
  rw[oS]
  refine(abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hp x))
  refine sum_le_sum fun y _=> ?_
  rw[abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf y)
def reverse(p:an V):an V where
 w g:=p.w g⁻¹
 aN _:=p.aN _
 a6:=(Equiv.sum_comp (Equiv.inv _) p.w).trans p.a6
end
end br.an
end
section
open br ai Finset
namespace aq
lemma a7{V:Type*}[Fintype V][DecidableEq V]
  {S:Finset (Equiv.Perm V)}{R T:ℕ}(h:R≤T):aD S R⊆aD S T:=by
 intro g hg
 obtain⟨l,hs,hr,he⟩:=c6.mp hg
 exact c6.mpr ⟨l,hs,hr.trans h,he⟩
end aq
end
end ab
namespace ab
section
open Finset ai br br.an ak aq aj
namespace gE
noncomputable section
variable{V:Type*}{i r k:ℕ}
def left(x:aa V (i+r)):aa V i where
 toFun j:=x (finSumFinEquiv (.inl j))
 inj' _ _ h:=Sum.inl.inj (finSumFinEquiv.injective (x.injective h))
def right(x:aa V (i+r)):Fin r→V:=
 fun j=>x (finSumFinEquiv (.inr j))
def rS(x:aa V i)(z:Fin r→V)(h:fJ (aT x) z):aa V (i+r):=
 let a:Fin i⊕Fin r↪V:=⟨Sum.elim x z,by
  rintro(b|b) (c|c) he
  ·exact congrArg Sum.inl (x.injective he)
  ·exact(h.2 c b (Eq.symm he)).elim
  ·exact(h.2 b c he).elim
  ·exact congrArg Sum.inr (h.1 he)⟩
 finSumFinEquiv.symm.toEmbedding.trans a
lemma qD(x:aa V i)(z:Fin r→V)(h:fJ (aT x) z):
  left (rS x z h)=x:=by
 apply Function.Embedding.ext
 intro j
 simp[left,rS]
 rfl
lemma oT (x:aa V i)(z:Fin r→V)(h:fJ (aT x) z):
  right (rS x z h)=z:=by
 funext j
 simp[right,rS]
 rfl
lemma nf(x:aa V (i+r))(g:Equiv.Perm V):
  left (ah (i+r) g x)=ah i g (left x):=rfl
lemma lB(x:aa V (i+r))(g:Equiv.Perm V):
  right (ah (i+r) g x)=aG (Fin r) g (right x):=rfl
end
end gE
end
section
open Finset ai br br.an
namespace br.an
variable{V:Type*}[Fintype V][DecidableEq V]{k:ℕ}{p:an V}{e:ℝ}
lemma c8(p:an V)(k:ℕ):
  en.e4 k p.w↔p.oR k (2*Real.exp (-10*k)):=by
 rw[p9]
 constructor
 ·intro h x
  linarith only[h x]
 ·intro h x
  linarith only[h x]
end br.an
end
end ab
end
section
namespace ab
section
open Finset ai aq br br.an _root_.ab.aC
namespace cO
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{j s U:ℕ}{p:an V}
lemma i9(x:aa V j)(s:ℕ):
  Fintype.card (aa ↥(af x) s)=(Fintype.card V-j).descFactorial s:=by
 rw[b3,aC.card]
lemma qE(V:Type*)[Fintype V](j s:ℕ):
  Fintype.card (aa V (j+s))=
   Fintype.card (aa V j)*(Fintype.card V-j).descFactorial s:=by
 rw[b3,b3,Nat.mul_comm]
 simpa only[Nat.add_sub_cancel_left]using
  (Nat.descFactorial_mul_descFactorial (n:=Fintype.card V) (Nat.le_add_right j s)).symm
def bx(S:Finset (Equiv.Perm V))(U:ℕ)(x:aa V j):=
 (aD S U).image (fun g=>ah j g x)
end
end cO
end
section
namespace cO
open ai Finset br br.an _root_.ab.aC dy gE
variable{V:Type*}[Fintype V][DecidableEq V]{j s:ℕ}
def cm(x:aa V j)(z:aa ↥(af x) s):aa V (j+s):=
 gE.rS x (lift x z)
  ⟨(lift x z).injective,fun a=>aI.mp (z a).property⟩
lemma dI(x:aa V j)(z:aa ↥(af x) s):
  left (cm x z)=x:=qD _ _ _
lemma c9(x:aa V j)(z:aa ↥(af x) s):
  right (cm x z)=(lift x z:Fin s→V):=oT _ _ _
lemma jR(x:aa V j):
  Function.Injective (lift (s:=s) x):=by
 intro z t h
 apply Function.Embedding.ext
 intro a
 exact Subtype.ext (congrArg (fun u:aa V s=>u a) h)
omit [Fintype V] [DecidableEq V]in
lemma qF{u v:aa V (j+s)}
  (hl:left u=left v)(hr:right u=right v):u=v:=by
 apply Function.Embedding.ext
 intro i
 obtain⟨a,rfl⟩:=finSumFinEquiv.surjective i
 cases a with
 | inl b=>exact congrArg (fun x:aa V j=>x b) hl
 | inr b=>exact congrFun hr b
lemma mb(x y:aa V j)(h:Equiv.Perm V)
  (hh:ah j h x=y)(v:aa ↥(af x) s):
  ∃t:aa ↥(af y) s,lift y t=ah s h (lift x v):=by
 subst y
 have ho (a:Fin s):h (v a).val∈af (ah j h x):=by
  apply aI.mpr
  intro b he
  exact aI.mp (v a).property b (h.injective he)
 refine⟨⟨fun a=>⟨h (v a).val,ho a⟩,?_⟩,rfl⟩
 intro a b he
 exact v.injective (Subtype.ext (h.injective (congrArg Subtype.val he)))
lemma kU(x y:aa V j)(z:aa ↥(af x) s)
  (v:aa ↥(af y) s)(g:Equiv.Perm V):
  ah (j+s) g (cm x z)=cm y v↔
   ah j g x=y∧ah s g (lift x z)=lift y v:=by
 constructor
 ·intro he
  have hl:=congrArg (left (i:=j) (r:=s)) he
  have hr:=congrArg (right (i:=j) (r:=s)) he
  rw[nf,dI,dI]at hl
  rw[lB,c9,c9]at hr
  exact⟨hl,Function.Embedding.ext (congrFun hr)⟩
 ·rintro⟨hl,hr⟩
  apply qF
  ·rw[nf,dI,dI,hl]
  ·rw[lB,c9,c9]
   exact congrArg (fun t:aa V s=>(t:Fin s→V)) hr
lemma kV(p:an V)(x y:aa V j)(z:aa ↥(af x) s)
  (v:aa ↥(af y) s):
  p.aP (cm x z) (cm y v)=
   ∑g,if ah j g x=y∧ah s g (lift x z)=lift y v then p.w g else 0:=by
 simp only[aP,kU]
lemma bD(p:an V)(x y:aa V j)(z:aa ↥(af x) s):
  (∑v:aa ↥(af y) s,p.aP (cm x z) (cm y v))=
    p.aP x y:=by
 simp only[kV]
 rw[sum_comm,aP]
 apply sum_congr rfl
 intro g _
 by_cases hg:ah j g x=y
 ·obtain⟨t,ht⟩:=mb x y g hg z
  rw[if_pos hg,sum_eq_single t]
  ·exact if_pos ⟨hg,ht.symm⟩
  ·intro v _ xC
   exact if_neg (fun h=>xC (jR y (h.2.symm.trans ht.symm)))
  ·simp
 ·simp[hg]
end cO
end
section
open Finset ai br br.an aq _root_.ab.aC
namespace cO
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{j s:ℕ}{ε:ℝ}
abbrev tc (x:aa V j) (s:ℕ):=aa ↥(af x) s
def bq(V:Type*)[Fintype V](j:ℕ):ℝ:=Fintype.card (aa V j)
def bQ(V:Type*)[Fintype V](j s:ℕ):ℝ:=(Fintype.card V-j).descFactorial s
omit [DecidableEq V]in
lemma qG(hs:j+s≤Fintype.card V):0<bQ V j s:=by
 unfold bQ
 rw[Nat.cast_pos,Nat.descFactorial_pos]
 omega
lemma qH(V:Type*)[Fintype V](j s:ℕ):
  (Fintype.card (aa V (j+s)):ℝ)=bq V j*bQ V j s:=by
 rw[qE,Nat.cast_mul]
 rfl
lemma qI(x:aa V j)(s:ℕ):
  (Fintype.card (tc x s):ℝ)=bQ V j s:=by
 rw[i9]
 rfl
lemma ng(x:aa V j)(hs:j+s≤Fintype.card V):
  Nonempty (tc x s):=by
 apply Fintype.card_pos_iff.mp
 rw[i9,Nat.descFactorial_pos]
 omega
lemma oU(p:an V)(x y:aa V j)(z:tc x s)
  {γ:ℝ}(hb:0<bQ V j s)
  (uc:∀v:tc y s, |bq V j*bQ V j s*
    p.aP (cm x z) (cm y v)-1| ≤γ):
  |bq V j*p.aP x y-1| ≤γ:=by
 have ha:=(abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun v _=>uc v)
 rw[sum_sub_distrib,←mul_sum,bD,sum_const,sum_const,card_univ,nsmul_eq_mul,
  nsmul_eq_mul,qI,mul_one,mul_comm (bq V j),mul_assoc,←mul_sub_one,abs_mul,
  abs_of_pos hb]at ha
 exact(mul_le_mul_iff_right₀ hb).mp ha
end
end cO
end
section
namespace cO
open Finset ai br br.an
variable{V:Type*}[Fintype V][DecidableEq V]{i k:ℕ}
lemma kW{p:an V}{δ:ℝ}(hi:i≤k)(hk:k≤Fintype.card V)
  (h:∀x y:aa V k, |(Fintype.card (aa V k):ℝ)*p.aP x y-1| ≤δ):
  ∀x y:aa V i, |(Fintype.card (aa V i):ℝ)*p.aP x y-1| ≤δ:=by
 obtain⟨s,rfl⟩:=Nat.exists_eq_add_of_le hi
 intro x y
 obtain⟨z⟩:=ng x hk
 apply oU p x y z (qG hk)
 intro v
 rw[←qH]
 exact h (cm x z) (cm y v)
end cO
end
end ab
namespace ab
section
open Finset
namespace gF
noncomputable section
variable{X:Type*}[Fintype X]
def ud(E:Setoid X)(x:X):Finset X:=by
 classical
 exact univ.filter (fun y=>E.r x y)
lemma fc(E:Setoid X)(x y:X):y∈ud E x↔E.r x y:=by
 simp[ud]
def fe(L:List (Equiv.Perm X)):Setoid X where
 r x y:=∀P:X→Prop,(∀g∈L,∀z,P z↔P (g z))→(P x↔P y)
 iseqv:=⟨fun _ _ _=>Iff.rfl,fun h P hP=>(h P hP).symm,
  fun h k P hP=>(h P hP).trans (k P hP)⟩
omit [Fintype X]in
lemma td{L:List (Equiv.Perm X)}{g:Equiv.Perm X}(hg:g∈L)(x:X):
  (fe L).r x (g x):=fun _ hP=>hP _ hg x
end
end gF
end
end ab
namespace ab
section
namespace da
open Finset br br.an ai aQ
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]
def iP(p:an V){q:ℕ}(g:Fin q→Equiv.Perm V):ℝ:=
 ∏i,p.w (g i)
lemma te(p:an V){q:ℕ}(g:Fin q→Equiv.Perm V):0≤ iP p g:=
 prod_nonneg fun _ _=>p.aN _
lemma oV(p:an V)(q:ℕ):∑g:Fin q→Equiv.Perm V,iP p g=1:=by
 unfold iP
 rw[←Fintype.prod_sum (κ:=fun _:Fin q=>Equiv.Perm V) (fun _=>p.w)]
 simp only[p.a6,prod_const_one]
end
end da
end
section
namespace aH
open Finset aq ai aQ
noncomputable section
variable{L:ℝ}{a b W R c:ℕ}
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}
lemma kX(S:Finset (Equiv.Perm V))(hr:W≤R):
  Real.log (aD S W).card≤Real.log (aD S R).card:=
 Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,aq.bU S W⟩))
  (Nat.cast_le.mpr (card_le_card (a7 hr)))
lemma jS(S:Finset (Equiv.Perm V))(hL:100000000≤Real.log (Fintype.card V))
  (hr:W≤R):ax S W≤ax S R:=
 div_le_div_of_nonneg_right (kX S hr) (by linarith only[hL])
end
end aH
end
end ab
namespace ab
section
namespace aH
open aq Real
lemma rT{n:ℕ}(hL:100000000≤log n):0<(n:ℝ):=by
 by_contra! h
 linarith only[hL,log_nonpos (Nat.cast_nonneg n) (h.trans zero_le_one)]
lemma bB (n : ℕ) (hL : 100000000 ≤ Real.log n) :
  4*(⌈Real.log n^4⌉₊:ℝ)≤5*Real.log n^4∧
  5*Real.log n^4≤(n:ℝ)^((1:ℝ)/10000)∧
  19*Real.log (Real.log n)≤(9/10:ℝ)*Real.log n:=by
 have hn:=rT hL
 let L:=log n
 change 100000000≤L at hL
 have vh:0<L:=by linarith only[hL]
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
  rw[log_div vh.ne' (by norm_num)]at hh
  linarith only[hL,hh,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<100)]
end aH
end
section
open Finset aq br br.an
namespace aH
def lC{V:Type*}[Fintype V][DecidableEq V]
  (S:Finset (Equiv.Perm V))(W D:ℕ):Prop:=
 ∃σ:an V,σ.aK S W∧(∀g,σ.w g⁻¹=σ.w g)∧en.e4 D σ.w
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{W D R J:ℕ}
lemma lC.c7(h:lC S W D)(hW:W≤R)(hJ:J≤D)
  (hd:D≤Fintype.card V):lC S R J:=by
 obtain⟨σ,jk,gj,gz⟩:=h
 refine⟨σ,fun g hg=>a7 hW (jk g hg),gj,(c8 σ J).mpr ?_⟩
 have he:=((c8 σ D).mp gz).c7 hJ hd
 intro x f hf
 refine(he x f hf).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
 rw[Real.exp_le_exp]
 linarith only[Nat.cast_le (α:=ℝ) |>.mpr hJ]
end aH
end
section
namespace aH
open aq Finset
lemma lD{V:Type*}[Fintype V][DecidableEq V]
  (S:Finset (Equiv.Perm V))(W:ℕ)(hn:9≤Fintype.card V):
  ax S W≤(Fintype.card V:ℝ):=by
 have bC:(1:ℝ)<Fintype.card V:=by
  exact_mod_cast(show 1<Fintype.card V by omega)
 have eV:(aD S W).card≤Fintype.card V^Fintype.card V:=by
  refine(card_le_univ _).trans ?_
  have he:=Fintype.card_le_of_injective (fun g:Equiv.Perm V=>(g:V→V))
   (fun _ _ h=>Equiv.ext (congrFun h))
  rwa[Fintype.card_fun]at he
 have vi:((aD S W).card:ℝ)≤(Fintype.card V:ℝ)^Fintype.card V:=by
  exact_mod_cast eV
 have fE:0<((aD S W).card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr ⟨1,bU S W⟩)
 rw[ax,div_le_iff₀ (Real.log_pos bC)]
 simpa only[Real.log_pow]using Real.log_le_log fE vi
end aH
end
section
namespace aH
open Finset aq ai aQ
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]
def ue(S:Finset (Equiv.Perm V)):Prop:=
 ∀p q:aa V 9,∃g∈Subgroup.closure (S:Set (Equiv.Perm V)),
  ∀i,g (p i)=q i
end
end aH
end
end ab
namespace ab
section
namespace aH
open aq Real
lemma mc(n:ℕ)(hL:100000000≤Real.log n)
  (xb:100000≤Real.log (Real.log n)):
  let L:=Real.log n
  let D:=⌈(100/aZ)*L⌉₊
  6≤D∧D≤n∧(D:ℝ)≤L^3∧(D:ℝ)≤10^21*L:=by
 intro L D
 change 100000000≤L at hL
 change 100000≤log L at xb
 have hn:0<(n:ℝ):=by
  have hl:0<log n:=by change 0<L;linarith only[hL]
  by_contra! hh
  exact hl.not_ge (log_nonpos (Nat.cast_nonneg n) (hh.trans zero_le_one))
 have vh:0<L:=by linarith only[hL]
 have dP:(10:ℝ)^21≤L:=calc
  _≤(1000:ℝ)^10:=by norm_num
  _≤exp 10000^10:=pow_le_pow_left₀ (by norm_num)
   (le_trans (by norm_num) (add_one_le_exp 10000)) _
  _=exp 100000:=by rw[←exp_nat_mul];norm_num
  _≤L:=(le_log_iff_exp_le vh).mp xb
 have ha:(100/aZ:ℝ)=10^19:=by norm_num[aZ,wh]
 have hl:(100/aZ)*L≤(D:ℝ):=Nat.le_ceil _
 have hu:(D:ℝ)<(100/aZ)*L+1:=Nat.ceil_lt_add_one (by rw[ha];positivity)
 rw[ha]at hl hu
 have hD:(D:ℝ)≤10^21*L:=by linarith only[hu,hL]
 have xc:(D:ℝ)≤L^3:=calc
  _≤10^21*L:=hD
  _≤L*L:=mul_le_mul_of_nonneg_right dP vh.le
  _=L^2:=(sq _).symm
  _≤L^3:=pow_le_pow_right₀ (by linarith only[hL]) (by decide)
 refine⟨?_,?_,xc,hD⟩
 ·exact_mod_cast(show(6:ℝ)≤D by linarith only[hl,hL])
 ·have qC:=log_le_sub_one_of_pos (show 0<L/4 by positivity)
  rw[log_div vh.ne' (by norm_num)]at qC
  apply(Nat.cast_le (α:=ℝ)).mp
  refine xc.trans ((log_le_log_iff (by positivity) hn).mp ?_)
  rw[log_pow,Nat.cast_ofNat]
  change 3*log L≤L
  linarith only[qC,hL,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]
end aH
end
end ab
end
section
namespace ab
section
namespace dW
open Finset aq ai br _root_.ab.aC
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{k j:ℕ}
def ja(p:an V)(k:ℕ)(ε:ℝ):Prop:=
 ∀x y:aa V k, |(Fintype.card (aa V k):ℝ)*p.aP x y-1| ≤ε
def bE(S:Finset (Equiv.Perm V))(W:ℕ):an V where
 w g:=if g∈aD S W then((aD S W).card:ℝ)⁻¹ else 0
 aN _:=by split<;>positivity
 a6:=by
  have he:((aD S W).card:ℝ)≠0:=
   (Nat.cast_pos.mpr (card_pos.mpr ⟨_,aq.bU S W⟩)).ne'
  rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ he]
end
end dW
end
end ab
namespace ab
section
namespace dW
open aq br ai aH Finset
lemma nh(V:Type*)[Fintype V](k:ℕ):
  Fintype.card (aa V k)≤(Fintype.card V)^k:=by
 have hu:=Fintype.card_le_of_injective (fun x:aa V k=>(x:Fin k→V))
  (fun _ _ h=>Function.Embedding.ext (congrFun h))
 rwa[Fintype.card_fun,Fintype.card_fin]at hu
variable{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Equiv.Perm V)}{W k:ℕ}
end dW
end
section
namespace dW
open Finset br
open scoped Classical
noncomputable section
variable{V J:Type*}[Fintype V][DecidableEq V][Fintype J]{s m C:ℕ}
def uf(w:J→ℝ)(a:Fin s→J):=∏i,w (a i)
end
end dW
end
end ab
end
section
namespace ab
section
namespace xD
open Finset Module
noncomputable section
variable{J E:Type*}[Fintype J][NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E](e:OrthonormalBasis J ℝ E)(S:Finset J)(V:E≃ₗᵢ[ℝ] E){θ:J→ℝ}{a h:ℝ}
def wk(U:Submodule ℝ E)(V:E≃ₗᵢ[ℝ] E):E→L[ℝ] E:=
 U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
  V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection
end
end xD
end
end ab
namespace ab
section
namespace bY
noncomputable section
abbrev tX (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]:=E≃ₗᵢ[ℝ] E
variable{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
def op(X:tX E):E→L[ℝ] E:=X.toLinearIsometry.toContinuousLinearMap
def oB(X Y:tX E):ℝ:= ‖op X-op Y‖
@[simp] lemma vj(X:tX E):oB X X=0:=by simp[oB]
end
end bY
end
end ab
namespace ab
section
namespace bY
noncomputable section
variable{n D:ℕ}
def bg(D:ℕ):ℝ:=1/(D:ℝ)^200
end
end bY
end
section
namespace bY
noncomputable section
variable{J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
structure md(J E:Type*)[NormedAddCommGroup E][NormedSpace ℝ E]where
 fQ:J→tX E
 step:J→E
 xE:J→J
 xF:∀a,fQ (xE a)=(fQ a)⁻¹
def jT (w:List J):ℕ→List J
 | 0=>[]
 | m+1=>jT w m++w
def ug(n:ℕ):ℝ:=1/(n:ℝ)^2
namespace md
variable(A:md J E){u v w:List J}{m H n:ℕ}{δ:ℝ}
def s0(w:List J):tX E:=(w.map A.fQ).prod
def tY:List J→E
 | []=>0
 | a::w=>A.step a+A.fQ a (tY w)
def oW(H n:ℕ)(δ:ℝ):Prop:=
 ∀w:List J,w.length≤H→∃m:ℕ,1≤ m∧m≤n^2∧
  oB (A.s0 w^m) 1≤δ∧ ‖A.tY (jT w m)‖ ≤δ
end md
end
end bY
end
end ab
end
section
namespace ab
section
namespace ni.nj
open Finset br br.an ai Equiv
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{σ:an V}{e:ℝ}{k:ℕ}
def cK(S:Finset V)(F:Perm V→ℝ):Prop:=
 ∀g h:Perm V,(∀z∈S,g z=h z)→F g=F h
lemma ff(hc:dW.ja σ k e):σ.oR k e:=by
 rw[p9]
 intro x
 let n:=Fintype.card (aa V k)
 have hn:(0:ℝ)<n:=Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
 apply(mul_le_mul_iff_right₀ hn).mp
 rw[mul_sum]
 refine le_trans (sum_le_sum (g:=fun _=>e) ?_) ?_
 ·intro y _
  change(n:ℝ)* |σ.aP x y-(n:ℝ)⁻¹| ≤e
  rw[←abs_of_pos hn,←abs_mul,abs_of_pos hn,mul_sub,mul_inv_cancel₀ hn.ne']
  exact hc x y
 ·rw[sum_const,card_univ,nsmul_eq_mul]
lemma fR(jk:σ.oR k e){S:Finset V}(hs:S.card≤k)
  (hn:k≤Fintype.card V)(F:Perm V→ℝ)
  (hF:cK S F)(hb:∀g, |F g| ≤1):
  |σ.E F-(bf V).E F| ≤e:=by
 let a:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 let x:aa V S.card:=a.toEmbedding.trans (Function.Embedding.subtype _)
 choose p hp using fun y:aa V S.card=>c3.l3 x y
 have xG:(fun g:Perm V=>F (p (ah S.card g x)))=F:=by
  funext g
  refine hF _ _ fun z hz=> ?_
  obtain⟨i,hi⟩:=a.surjective ⟨z,hz⟩
  have hx:x i=z:=congrArg Subtype.val hi
  rw[←hx]
  exact hp _ i
 have h:=jk.c7 hs hn x (fun y=>F (p y)) fun _=>hb _
 rwa[xG]at h
lemma rU{I:Type*}(p:an V)(A:Finset I)(f:I→Perm V→ℝ):
  p.E (fun g=>∑i∈A,f i g)=∑i∈A,p.E (f i):=by
 simp only[an.E,mul_sum]
 rw[sum_comm]
lemma rV(p:an V)(U:Finset V)(F:Perm V→ℝ)
  (f:V→Perm V→ℝ)(r:ℕ):
  p.E (fun g=>F g*(∑z∈U,f z g)^(r+1))=
   ∑z∈U,p.E (fun g=>(F g*f z g)*(∑w∈U,f w g)^r):=by
 rw[←rU p U (fun z g=>(F g*f z g)*(∑w∈U,f w g)^r)]
 refine congrArg p.E (funext fun g=> ?_)
 rw[←sum_mul,←mul_sum,pow_succ']
 ring
omit [Fintype V]in
lemma kY{S:Finset V}{F G:Perm V→ℝ}{z:V}
  (hF:cK S F)(hG:cK (insert z S) G):
  cK (insert z S) (fun g=>F g*G g):=by
 intro g h hh
 change F g*G g=F h*G h
 rw[hF g h (fun a ha=>hh a (mem_insert_of_mem ha)),hG g h hh]
lemma rW(jk:σ.oR k e)(hn:k≤Fintype.card V)
  (U:Finset V)(f:V→Perm V→ℝ)(hf:∀z g, |f z g| ≤1)
  (r:ℕ){S:Finset V}(eo:S.card+r≤k)
  (hl:∀z,cK (insert z S) (f z))(F:Perm V→ℝ)
  (hF:cK S F)(hb:∀g, |F g| ≤1):
  |σ.E (fun g=>F g*(∑z∈U,f z g)^r) -
   (bf V).E (fun g=>F g*(∑z∈U,f z g)^r)| ≤(U.card:ℝ)^r*e:=by
 induction r generalizing S F with
 | zero=>
  simpa only[pow_zero,mul_one,one_mul]using fR jk eo hn F hF hb
 | succ r ih=>
  rw[rV,rV,←sum_sub_distrib]
  refine(abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum (g:=fun _=>(U.card:ℝ)^r*e) ?_) ?_
  ·intro z _
   apply ih (S:=insert z S) _ _ _ (kY hF (hl z))
   ·intro g
    rw[abs_mul]
    exact(mul_le_of_le_one_right (abs_nonneg _) (hf z g)).trans (hb g)
   ·have h:=card_insert_le z S
    omega
   ·intro w g h hh
    apply hl w g h
    intro i hi
    apply hh
    rcases mem_insert.mp hi with rfl|hi
    ·exact mem_insert_self _ _
    ·exact mem_insert_of_mem (mem_insert_of_mem hi)
  ·rw[sum_const,nsmul_eq_mul,pow_succ',mul_assoc]
end
end ni.nj
end
end ab
namespace ab
section
namespace ao
open Real aq Equiv aH
variable{V:Type}[Fintype V][DecidableEq V]
def db(S:Finset (Perm V))(W:ℕ):Prop:=
 ∃g∈aD S W,g≠1∧100*g.support.card≤51*Fintype.card V
end ao
end
end ab
end
section
namespace ab
section
namespace ao.oX
open Equiv Real aq aH aQ
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{f:Perm V}{W D:ℕ}{H:ℝ}
noncomputable def uh(n:ℕ):=exp (log n/log (log n))
end ao.oX
end
section
namespace ao.vk
open Equiv aq Finset ai gF
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R b q k:ℕ}
lemma oY(hs:∀g∈S,g⁻¹∈S)(hn:¬db S (12*R))
  {H:List (Perm V)}{r:Fin b→V}{Y:Finset V}
  (hy:49*Fintype.card V≤100*Y.card)
  (oK:∀y∈Y,∃i,(fe H).r (r i) y)
  {a d:Perm V}(ha:a∈aD S (6*R))(hd:d∈aD S (6*R))
  (hr:∀i,a (r i)=d (r i))
  (he:∀h∈H,a*h*a⁻¹=d*h*d⁻¹):a=d:=by
 let v:=d⁻¹*a
 have hv:v∈aD S (12*R):=
  a7 (by omega:2*(6*R)≤12*R) (cJ hs ha hd)
 have hc (h:Perm V) (hh:h∈H):v*h=h*v:=by
  have ui:=congrArg (fun g:Perm V=>d⁻¹*g*a) (he h hh)
  simpa only[v,mul_assoc,inv_mul_cancel,inv_mul_cancel_left,
   mul_one]using ui
 let P (z:V):=v z=z
 have dr (h:Perm V) (hh:h∈H) (z:V):P z↔P (h z):=by
  have vl:v (h z)=h (v z):=congrArg (fun g:Perm V=>g z) (hc h hh)
  unfold P
  rw[vl,h.injective.eq_iff]
 have jF (y:V) (h:y∈Y):v y=y:=by
  obtain⟨i,hi⟩:=oK y h
  apply(hi P dr).mp
  change d.symm (a (r i))=r i
  rw[hr,d.symm_apply_apply]
 by_contra dn
 apply hn
 refine⟨v,hv,fun h=>dn (inv_mul_eq_one.mp h).symm,?_⟩
 have hu:v.support⊆univ\Y:=by
  intro z hz
  exact mem_sdiff.mpr ⟨mem_univ _,fun h=>(Perm.mem_support.mp hz) (jF z h)⟩
 have hb:=card_le_card hu
 rw[card_sdiff_of_subset (subset_univ _),card_univ]at hb
 omega
end ao.vk
end
end ab
end
section
namespace ab
section
namespace ao.uj
open Finset ai
noncomputable section
variable{V:Type}[Fintype V]{a b θ:ℝ}
abbrev vm (V:Type):=aO (V×V)
def vec(u:V→V→ℝ):vm V:=
 WithLp.toLp 2 (fun s:V×V=>u s.1 s.2)
end
end ao.uj
end
section
namespace ao
open bY Module
def vn:Prop:=
 ∀ {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n P:ℕ}
  (A:md J E) (_hp:100≤P) (_hn:2≤n) (xH:n≤P)
  (_hr:finrank ℝ E≤P) (_hj:∀a, ‖A.step a‖ ≤(P:ℝ))
  (_hP:A.oW ((P^4)^10) n (bg (P^4)))
  (_hR:∀u v:List J,u.length≤4*P→v.length≤4*P→
    oB (A.s0 u) 1≤1/10→ oB (A.s0 v) 1≤1/10→
    oB (A.s0 u*A.s0 v) (A.s0 v*A.s0 u)≤1/(P:ℝ)^1700)
  (w:List J) (_hw:w.length≤2*P) (xI:ug n≤oB (A.s0 w) 1)
  (xJ:oB (A.s0 w) 1≤1/10) {m:ℕ} (_hm:1≤ m) (xK:m≤n^2)
  (xL:oB (A.s0 w^m) 1≤1/(P:ℝ)^1700),
  ∃(Q:Submodule ℝ E) (c:E),finrank ℝ Q<finrank ℝ E∧ ‖c‖ ≤(P:ℝ)^10∧
   (∀a x, ‖Q.starProjection (A.fQ a x)-A.fQ a (Q.starProjection x)‖ ≤
      1/(P:ℝ)^1202* ‖x‖)∧
   ∀a, ‖(A.step a+A.fQ a c-c) -
      Q.starProjection (A.step a+A.fQ a c-c)‖ ≤1/(P:ℝ)^16
end ao
end
section
namespace ao.bd
open Real aq Equiv aH
noncomputable section
structure dt{V:Type}[Fintype V][DecidableEq V](S:Finset (Perm V)):Prop where
 symm:∀g∈S,g⁻¹∈S
 xM:ue S
 me:10^16≤Fintype.card V
 a8:100000000≤log (Fintype.card V)
 qJ:100000≤log (log (Fintype.card V))
def base(n:ℕ):=⌈(100/aZ)*log n⌉₊
def dc(n:ℕ):=⌈log n^4⌉₊
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R W:ℕ}{A B C H:ℝ}
lemma dt.cd(h:dt S):9≤Fintype.card V:=
 le_trans (by decide) h.me
lemma dt.b4(h:dt S):0<log (Fintype.card V):=by
 linarith only[h.a8]
end
end ao.bd
end
section
namespace ao.aY
open Equiv Real ai br aq bd
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{i:ℕ}
def bQ(n:ℕ):=⌈10*log n⌉₊
def bg(n:ℕ):=exp (-1000*(log n)^2)
def cz(P:aa V i)(g:Perm V):Prop:=∀j,g (P j)=P j
def fh(U:Finset V)(f:Perm V→ℝ):Prop:=
 ∀g h:Perm V,(∀x∈U,g x=h x)→f g=f h
structure aW(S:Finset (Perm V))(R:ℕ)(P:aa V i)where
 κ:an V
 ρ:an V
 d:ℕ
 rX:51*Fintype.card V<100*d
 qK:κ.aK S (4*R)
 a1:∀g,κ.w g≠0→cz P g∧g.support.card=d
 jU:∀g,ρ.w g≠0→cz P g∧g.support.card=d
 symm:∀t,cz P t→∀g,ρ.w (t*g*t⁻¹)=ρ.w g
 oZ:∀U:Finset V,U.card≤bQ (Fintype.card V)→
  ∀f:Perm V→ℝ,fh U f→(∀g, |f g| ≤1)→
   |κ.E f-ρ.E f| ≤bg (Fintype.card V)
def b5(S:Finset (Perm V))(R i:ℕ):Prop:=
 ∃G:Finset (aa V i),
  ((Finset.univ \ G).card:ℝ) ≤ bg (Fintype.card V)*Fintype.card (aa V i) ∧
    ∀P∈G,Nonempty (aW S R P)
end
end ao.aY
end
section
namespace ao.bd
open Equiv Finset Real aq aQ oX
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{W:ℕ}
lemma fS(h:dt S):
  let n:=Fintype.card V
  let L:=log n
  L≤(base n:ℝ)∧base n≤dc n∧dc n≤n∧
   (dc n:ℝ)≤(n:ℝ)^((1:ℝ)/1000)∧
   (dc n:ℝ)≤oX.uh n∧log (dc n)≤10*log L:=by
 intro n L
 have hl:100000000≤L:=h.a8
 have oC:1≤L:=by linarith only[hl]
 have ha:100000≤log L:=h.qJ
 have hn:1≤(n:ℝ):=by exact_mod_cast(le_trans (by decide:1≤9) h.cd)
 have hb:(base n:ℝ)≤L^3:=(aH.mc n hl ha).2.2.1
 have hm:L^4≤(dc n:ℝ):=Nat.le_ceil _
 have hs:(dc n:ℝ)≤L^5:=by
  have hu:4*(dc n:ℝ)≤5*L^4:=(aH.bB n hl).1
  rw[pow_succ L 4]
  linarith only[hu,mul_le_mul_of_nonneg_left hl (show 0≤L^4 by positivity),hm,
   show 0≤L^4 by positivity]
 have hL:L≤(base n:ℝ):=by
  refine le_trans ?_ (Nat.le_ceil _)
  unfold L
  norm_num[aZ,wh]
  linarith only[h.b4]
 have hM:base n≤dc n:=Nat.cast_le.mp
  (hb.trans ((pow_le_pow_right₀ oC (by decide:3≤4)).trans hm))
 have hp:=(zero_lt_one.trans_le oC).trans_le (hL.trans (Nat.cast_le.mpr hM))
 have hc:(dc n:ℝ)≤(n:ℝ)^((1:ℝ)/1000):=by
  have uk:=(aH.bB n hl).1.trans (aH.bB n hl).2.1
  exact(le_mul_of_one_le_left hp.le (by norm_num:(1:ℝ)≤4)).trans
   (uk.trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
 have ht:=log_le_log hp hs
 rw[log_pow,Nat.cast_ofNat]at ht
 refine⟨hL,hM,Nat.cast_le.mp (hc.trans ((rpow_le_rpow_of_exponent_le hn
  (by norm_num:(1:ℝ)/1000≤1)).trans_eq (rpow_one _))),hc,?_,by linarith only[ht,ha]⟩
 change(dc n:ℝ)≤exp (L/log L)
 rw[←log_le_iff_le_exp hp,le_div_iff₀ (by linarith only[ha]:0<log L)]
 have hh:5*(log L)^2≤L:=by
  have hu:=log_le_sub_one_of_pos (by positivity:0<√L/10)
  rw[log_div (by positivity) (by norm_num),log_sqrt (by positivity)]at hu
  have xN:=log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)
  have hh:3*log L≤√L:=by linarith only[hu,xN,ha]
  have hn:=pow_le_pow_left₀ (by linarith only[ha]) hh 2
  rw[sq_sqrt (by positivity)]at hn
  linarith only[hn,sq_nonneg (log L)]
 linarith only[hh,mul_le_mul_of_nonneg_right ht (by linarith only[ha]:0≤log L)]
end ao.bd
end
section
namespace ao.aY
open Equiv ai Finset br aq
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{s d:ℕ}{δ:ℝ}
lemma dd(h g:Perm V):(h*g*h⁻¹).support.card=g.support.card:=by
 have he:(h*g*h⁻¹).support=g.support.map h.toEmbedding:=by
  ext x
  rw[Perm.mem_support,mem_map]
  constructor
  ·intro hx
   refine⟨h⁻¹ x,Perm.mem_support.mpr ?_,h.apply_symm_apply x⟩
   intro h'
   apply hx
   rw[Perm.mul_apply,Perm.mul_apply,h']
   exact h.apply_symm_apply x
  ·rintro⟨y,hy,rfl⟩
   change h (g (h⁻¹ (h y)))≠h y
   simpa using(Perm.mem_support.mp hy)
 rw[he,card_map]
def kZ(p:an V)(d:ℕ)(g:Perm V):=if g.support.card=d then p.w g else 0
def aJ(p:an V)(d:ℕ):=∑g,kZ p d g
lemma rY(p:an V)(d:ℕ)(g:Perm V):0≤kZ p d g:=by
 unfold kZ
 split
 ·exact p.aN g
 exact le_rfl
lemma k0(p:an V)(hn:1<Fintype.card V)(hp:p.w 1≤1/2):
  ∃d,0<d∧d≤Fintype.card V∧1/2≤Fintype.card V*aJ p d:=by
 let n:=Fintype.card V
 have ht:∑d∈range (n+1),aJ p d=1:=by
  unfold aJ
  rw[sum_comm]
  refine Eq.trans ?_ p.a6
  refine sum_congr rfl fun g _=> ?_
  have hg:g.support.card∈range (n+1):=mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  simp[kZ,hg]
 have hz:aJ p 0=p.w 1:=by simp[aJ,kZ]
 let D:=(range (n+1)).erase 0
 have h0:0∈range (n+1):=mem_range.mpr (by omega)
 have hc:D.card=n:=by unfold D;rw[card_erase_of_mem h0,card_range];omega
 obtain⟨d,hd,hm⟩:=D.exists_max_image (aJ p)
  ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_range.mpr (by unfold n;omega)⟩⟩
 have ha:(∑k∈D,aJ p k)+aJ p 0=1:=
  (sum_erase_add _ _ h0).trans ht
 have hb:=sum_le_sum hm
 rw[sum_const,nsmul_eq_mul,hc]at hb
 obtain⟨um,h⟩:=mem_erase.mp hd
 exact⟨d,Nat.pos_of_ne_zero um,Nat.le_of_lt_succ (mem_range.mp h),
  by change 1/2≤(n:ℝ)*aJ p d;linarith only[ha,hb,hz,hp]⟩
def bK(p:an V)(d:ℕ)(h:0<aJ p d):an V where
 w g:=kZ p d g/aJ p d
 aN g:=div_nonneg (rY p d g) h.le
 a6:=by rw[←sum_div];exact div_self h.ne'
lemma cn{p:an V}{h:0<aJ p d}{g:Perm V}
  (hg:(bK p d h).w g≠0):p.w g≠0∧g.support.card=d:=by
 by_cases he:g.support.card=d
 ·exact⟨fun hz=>hg (by simp[bK,kZ,he,hz]),he⟩
 exact False.elim (hg (by simp[bK,kZ,he]))
def ck(p:an V)(d:ℕ)(z t:aa V s):=
 ∑g,if ah s g z=t then kZ p d g else 0
lemma rZ(p:an V)(d:ℕ)(z t:aa V s): |ck p d z t| ≤1:=by
 have h:0≤ck p d z t:=
  sum_nonneg fun g _=>by split;exact rY p d g;exact le_rfl
 rw[abs_of_nonneg h]
 refine le_trans ?_ p.a6.le
 refine sum_le_sum fun g _=> ?_
 unfold kZ
 split_ifs<;>first | exact le_rfl | exact p.aN _
lemma qL(hs:s≤Fintype.card V)(U:Finset V)(hu:U.card≤ s)
  (f:Perm V→ℝ)(hf:fh U f)(hb:∀g, |f g| ≤1):
  ∃(z:aa V s) (a:aa V s→ℝ),(∀t, |a t| ≤1)∧
   ∀g:Perm V,f g=a (ah s g z):=by
 classical
 obtain⟨B,hB,hc⟩:=exists_superset_card_eq hu hs
 let e:=(Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hc)).symm
 let z:aa V s:=e.toEmbedding.trans (Function.Embedding.subtype _)
 let a (t:aa V s):=if h:∃g,ah s g z=t then f h.choose else 0
 refine⟨z,a,fun t=> ?_,fun g=> ?_⟩
 ·unfold a
  split
  ·exact hb _
  simp
 have vo:∃g',ah s g' z=ah s g z:=⟨g,rfl⟩
 unfold a
 rw[dif_pos vo]
 apply hf
 intro x hx
 obtain⟨j,hj⟩:=e.surjective ⟨x,hB hx⟩
 have hh:g (e j).val=vo.choose (e j).val:=DFunLike.congr_fun vo.choose_spec.symm j
 rwa[hj]at hh
lemma g9{p q:an V}(hs:s≤Fintype.card V)(oA:0≤δ)
  (he:∀z t:aa V s, |ck p d z t-ck q d z t| ≤δ)
  (U:Finset V)(hu:U.card≤ s)(f:Perm V→ℝ)(hf:fh U f)
  (hb:∀g, |f g| ≤1):
  |(∑g,kZ p d g*f g)-(∑g,kZ q d g*f g)| ≤(Fintype.card V:ℝ)^s*δ:=by
 obtain⟨z,a,ha,h⟩:=qL hs U hu f hf hb
 have eP (u:an V):(∑g,kZ u d g*f g)=∑t,ck u d z t*a t:=by
  simp only[ck,sum_mul]
  rw[sum_comm (s:=(univ:Finset (aa V s)))]
  exact sum_congr rfl fun g _=>by simp[h g,ite_mul]
 rw[eP,eP,←sum_sub_distrib]
 refine(abs_sum_le_sum_abs _ _).trans ?_
 calc
  _≤∑_t:aa V s,δ:=by
   refine sum_le_sum fun t _=> ?_
   rw[←sub_mul,abs_mul]
   exact(mul_le_of_le_one_right (abs_nonneg _) (ha t)).trans (he z t)
  _≤_:=by
   rw[sum_const,card_univ,nsmul_eq_mul,b3]
   exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ _) oA
lemma h8{p q:an V}{a b:ℝ}
  (hp:0<aJ p d)(hq:0<aJ q d)
  (ay: |aJ p d-aJ q d| ≤a)(aF:2*a≤b*aJ p d)
  (f:Perm V→ℝ)(hb:∀g, |f g| ≤1)
  (bz: |(∑g,kZ p d g*f g)-(∑g,kZ q d g*f g)| ≤a):
  |(bK p d hp).E f-(bK q d hq).E f| ≤b:=by
 have he (u:an V) (h:0<aJ u d):
   aJ u d*(bK u d h).E f=∑g,kZ u d g*f g:=by
  rw[an.E,mul_sum]
  refine sum_congr rfl fun g _=> ?_
  change _*(kZ u d g/aJ u d*f g)=_
  rw[←mul_assoc,mul_div_cancel₀ _ h.ne']
 rw[←he p hp,←he q hq]at bz
 have dz:=mul_le_of_le_one_right (abs_nonneg (aJ p d-aJ q d))
  ((bK q d hq).nd f hb)
 rw[←abs_mul]at dz
 apply(mul_le_mul_iff_right₀ hp).mp
 rw[←show∀x, |aJ p d*x| =aJ p d*|x| from
  fun x=>by rw[abs_mul,abs_of_pos hp]]
 apply abs_le.mpr
 constructor<;>linarith only[aF,(abs_le.mp (dz.trans ay)).1,(abs_le.mp (dz.trans ay)).2,
  (abs_le.mp bz).1,(abs_le.mp bz).2]
end
end ao.aY
end
end ab
namespace ab
section
namespace aB
open Real Finset
noncomputable section
def mf(n t:ℝ):=max 0 (log (n*t))
def xd(n t:ℝ):=t*mf n t
def fF{X:Type*}[Fintype X](n:ℝ)(p:X→ℝ):=∑x,xd n (p x)
variable{n p r t u:ℝ}
lemma k1(n t:ℝ):0≤ mf n t:=le_max_left _ _
lemma lE(hn:1<n)(ht:0≤t)(hu:t≤1):mf n t≤log n:=by
 apply max_le (log_pos hn).le
 rcases ht.eq_or_lt with he|he
 ·rw[←he,mul_zero,log_zero];exact(log_pos hn).le
 exact log_le_log (by have:=zero_lt_one.trans hn;positivity)
  (mul_le_of_le_one_right (zero_lt_one.trans hn).le hu)
end
end aB
end
end ab
namespace ab
section
namespace ao.aY
open Equiv Real ai Finset br aq aj
open dw cE ak
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{m i s D:ℕ}
omit [DecidableEq V]in
lemma o0(hm:m≤Fintype.card V)
  (M:aO (aM V m s))(hb:∀e, |M e| ≤1):
  iM M≤((Fintype.card V:ℝ)^s)^2:=by
 unfold iM
 rw[div_le_iff₀ (iK hm),←real_inner_self_eq_norm_sq,
  PiLp.inner_apply]
 calc
  _≤∑_e:aM V m s,(1:ℝ):=by
   refine sum_le_sum fun e _=> ?_
   simpa only[Real.inner_apply]using
    (show M e*M e≤1 by nlinarith only[sq_abs (M e),hb e,abs_nonneg (M e)])
  _≤_:=by
   rw[sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,Fintype.card_prod,
    Nat.cast_mul,Nat.cast_mul,jL,mul_comm (bq V m),←pow_two]
   have hh:(Fintype.card (aa V s):ℝ)≤(Fintype.card V:ℝ)^s:=by
    rw[b3]
    exact_mod_cast Nat.descFactorial_le_pow _ _
   exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
    (c5 V m)
lemma o1(E:aO (aM V i s))(x:aa V i)(z t:aa V s):
  E (cj x,z,t)^2≤fI (block E (cj x)):=by
 have h:block E (cj x) z t=E (cj x,z,t):=by
  simp[block,z.injective,t.injective]
 rw[←h]
 unfold fI
 refine le_trans ?_ (single_le_sum (fun _ _=>sum_nonneg fun _ _=>sq_nonneg _)
  (mem_univ (z:Fin s→V)))
 exact single_le_sum (fun _ _=>sq_nonneg _) (mem_univ (t:Fin s→V))
lemma k2 (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
  (hd:D≤Fintype.card V)(σ:an V)(gj:∀g,σ.w g⁻¹=σ.w g)
  (gz:en.e4 D σ.w)
  (A:ℕ→aO (aM V m s))(hA:∀d e, |A d e| ≤1)
  (p δ:ℝ)(oA:0<δ)
  (uo:(Fintype.card V+1:ℝ)*
    ((max (2*exp (-10*D)) (beta m i (D-2*s)))^2*((Fintype.card V:ℝ)^s)^2)≤p*δ^2):
  ∃G:Finset (aa V i),((univ\G).card:ℝ)≤p*Fintype.card (aa V i)∧
   ∀x∈G,∀d≤Fintype.card V,∀z t:aa V s,
    |d5 i σ.w (A d) (cj x,z,t) -
          d5 i (aA _) (A d) (cj x,z,t)| ≤δ:=by
 let n:=Fintype.card V
 let K:=(max (2*exp (-10*D)) (beta m i (D-2*s)))^2*((Fintype.card V:ℝ)^s)^2
 let c:=(Fintype.card (aa V i):ℝ)⁻¹
 have hc:0≤c:=by unfold c;positivity
 have hp:0<Fintype.card (aa V i):=by
  rw[b3,Nat.descFactorial_pos]
  exact hi.trans hm
 have u8:(∑_x:aa V i,c)=1:=by
  unfold c
  rw[sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
 let E (d:ℕ):=d5 i (aE σ.w) (A d)
 let Z (x:aa V i):=∑d∈range (n+1),fI (block (E d) (cj x))
 have hz (x:aa V i) (d:ℕ):0≤fI (block (E d) (cj x)):=
  sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _
 have hZ (x:aa V i):0≤Z x:=sum_nonneg fun d _=>hz x d
 have eP:c*∑x,Z x≤p*δ^2:=by
  unfold Z
  rw[sum_comm,mul_sum]
  refine le_trans ?_ uo
  calc
   _≤∑_d∈range (n+1),K:=by
    refine sum_le_sum fun d _=> ?_
    rw[oN (E d) c u8]
    exact(qz hi hm hs hd σ.w σ.aN σ.a6 gj (by positivity:0≤2*exp (-10*D))
          (en.rR σ.w gj gz) (A d)).trans
            (mul_le_mul_of_nonneg_left (o0 hm _ (hA d)) (sq_nonneg _))
   _=_:=by rw[sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
 let G:=univ.filter fun x=>Z x≤δ^2
 refine⟨G,?_,?_⟩
 ·have he:=fN hc oA Z hZ eP
  have jD:univ\G=univ.filter (fun x=>δ^2<Z x):=by ext;simp[G]
  rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one,←jD]at he
  unfold c at he
  rw[mul_comm,←div_eq_mul_inv,div_le_iff₀ (by positivity)]at he
  exact he
 intro x hx d um z t
 rw[←jM]
 have h:=(o1 (E d) x z t).trans ((single_le_sum
  (fun j _=>hz x j) (mem_range.mpr (Nat.lt_succ_of_le um))).trans (mem_filter.mp hx).2)
 change |E d (cj x,z,t)| ≤δ
 nlinarith only[h,sq_abs (E d (cj x,z,t)),oA,abs_nonneg (E d (cj x,z,t))]
end
end ao.aY
end
section
namespace ao.cp
open Finset gF
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
def cZ(b:ℝ)(p:V→ℝ):ℝ:=
 (∑y,p y)^2+b*(∑y,(p y)^2)-2*(∑y,p y)+1
omit [DecidableEq V]in
lemma r0(b:ℝ)(hb:0<b)(p:V→ℝ):0≤cZ b p:=by
 unfold cZ
 linarith only[sq_nonneg ((∑y,p y)-1),
  mul_nonneg hb.le (sum_nonneg (s:=univ) (fun y _=>sq_nonneg (p y)))]
omit [DecidableEq V]in
lemma k3(b:ℝ)(_hb:0<b)(p:V→ℝ)(T:Finset V)
  (h:cZ b p<1/2)(hp:∀y,p y≠0→y∈T):b≤4*(T.card:ℝ):=by
 by_contra! hh
 have hs:(∑y,p y)^2≤T.card*∑y,(p y)^2:=by
  have hc:=sum_mul_sq_le_sq_mul_sq T (fun _=>(1:ℝ)) p
  have ht:∑y∈T,p y=∑y,p y:=
   sum_subset (subset_univ _) fun y _ hn=>Classical.byContradiction fun he=>hn (hp y he)
  simp only[one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ht]at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
   (subset_univ _) (fun _ _ _=>sq_nonneg _)) (Nat.cast_nonneg _))
 have ht:=mul_le_mul_of_nonneg_right hh.le
  (sum_nonneg (s:=univ) (fun y _=>sq_nonneg (p y)))
 unfold cZ at h
 linarith only[h,hs,ht,sq_nonneg ((∑y,p y)-1/2),sq_nonneg (∑y,p y)]
lemma jn(X Y:Finset V)(E:Setoid V)(b D:ℝ)(hb:0<b)
  (eo:4*(X.card:ℝ)≤D*b)(h:∀x∈Y,b≤4*((X∩ud E x).card:ℝ)):
  ∃k:ℕ,(k:ℝ)≤D∧∃r:Fin k→V,∀y∈Y,∃j,E.r (r j) y:=by
 classical
 let T (x:V):=X∩ud E x
 let U:=Y.image T
 have hd:(U:Set (Finset V)).PairwiseDisjoint id:=by
  intro A ha B kH dn
  refine disjoint_left.mpr fun z hz rz=> ?_
  obtain⟨x,_,rfl⟩:=mem_image.mp ha
  obtain⟨y,_,rfl⟩:=mem_image.mp kH
  have hx:=(fc _ _ _).mp (mem_inter.mp hz).2
  have hy:=(fc _ _ _).mp (mem_inter.mp rz).2
  have he:=E.trans hx (E.symm hy)
  apply dn
  have jD:ud E x=ud E y:=by
   ext a
   rw[fc,fc]
   exact⟨E.trans (E.symm he),E.trans he⟩
  unfold T
  rw[jD]
 have hu:(U.biUnion id).card≤X.card:=by
  apply card_le_card
  intro z hz
  obtain⟨A,hA,hz⟩:=mem_biUnion.mp hz
  obtain⟨x,_,rfl⟩:=mem_image.mp hA
  exact(mem_inter.mp hz).1
 rw[card_biUnion hd]at hu
 have nk:(U.card:ℝ)≤D:=by
  apply(mul_le_mul_iff_left₀ hb).mp
  have oD:=Nat.cast_le (α:=ℝ) |>.mpr hu
  rw[Nat.cast_sum]at oD
  simp only[id_eq]at oD
  have he:∑_A∈U,b≤∑A∈U,4*(A.card:ℝ):=by
   refine sum_le_sum fun A hA=> ?_
   obtain⟨x,hx,rfl⟩:=mem_image.mp hA
   exact h x hx
  rw[sum_const,nsmul_eq_mul,←mul_sum]at he
  linarith only[he,oD,eo]
 have vo (A:↥U):∃y,T y=A.val:=by
  obtain⟨y,_,hy⟩:=mem_image.mp A.property
  exact⟨y,hy⟩
 choose g hg using vo
 let e:=(Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
 refine⟨U.card,nk,g∘e,fun y hy=> ?_⟩
 let A:↥U:=⟨T y,mem_image_of_mem T hy⟩
 obtain⟨j,hj⟩:=e.surjective A
 have hh:T (g A)=T y:=hg A
 have nm:b≤4*((T y).card:ℝ):=h y hy
 have ht:0<(T y).card:=Nat.cast_pos (α:=ℝ) |>.mp (by linarith only[nm,hb])
 obtain⟨z,hz⟩:=card_pos.mp ht
 have rz:z∈T (g A):=hh.symm▸hz
 refine⟨j,?_⟩
 rw[Function.comp_apply,hj]
 exact E.trans ((fc _ _ _).mp (mem_inter.mp rz).2)
  (E.symm ((fc _ _ _).mp (mem_inter.mp hz).2))
lemma tf(X:Finset V)(E:Setoid V)(b D:ℝ)(hb:0<b)
  (eo:4*(X.card:ℝ)≤D*b)(p:V→V→ℝ)
  (hp:∀x∈X,∀y,p x y≠0→y∈X∧E.r x y)
  (hs:∑x∈X,cZ b (p x)≤(X.card:ℝ)/200):
  ∃k:ℕ,(k:ℝ)≤D∧∃(r:Fin k→V) (Y:Finset V),
   99*X.card≤100*Y.card∧∀y∈Y,∃j,E.r (r j) y:=by
 let Y:=X.filter fun x=>cZ b (p x)<1/2
 have h (x) (hx:x∈Y):b≤4*((X∩ud E x).card:ℝ):=by
  obtain⟨hx,hl⟩:=mem_filter.mp hx
  exact k3 b hb _ _ hl fun y hy=>
   mem_inter.mpr ⟨(hp x hx y hy).1,(fc _ _ _).mpr (hp x hx y hy).2⟩
 obtain⟨k,hk,r,hr⟩:=jn X Y E b D hb eo h
 refine⟨k,hk,r,Y,?_,hr⟩
 have hY:Y⊆X:=filter_subset _ _
 have hy (x) (hx:x∈X\Y):1/2≤cZ b (p x):=
  le_of_not_gt fun he=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
 have hc:=((sum_le_sum hy).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
  (fun x _ _=>r0 b hb (p x)))).trans hs
 rw[sum_const,nsmul_eq_mul,card_sdiff_of_subset hY,Nat.cast_sub (card_le_card hY)]at hc
 exact_mod_cast(show 99*(X.card:ℝ)≤100*(Y.card:ℝ) by linarith only[hc])
end
end ao.cp
end
section
namespace ao.cp
open aY Equiv Finset br ai _root_.ab.aC
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i:ℕ}{P:aa V i}
structure a9(V:Type)[Fintype V][DecidableEq V]where
 a4:Finset V
 test:Perm V→ℝ
 nn:∀g,0≤test g
 le:∀g,test g≤1
 uq:fh a4 test
 inv:∀t:Perm V,(∀x∈a4,t x=x)→∀g,test (t*g*t⁻¹)=test g
namespace a9
def nil(V:Type)[Fintype V][DecidableEq V]:a9 V where
 a4:=∅
 test _:=1
 nn _:=zero_le_one
 le _:=le_rfl
 uq _ _ _:=rfl
 inv _ _ _:=rfl
def eC (A B:a9 V):a9 V where
 a4:=A.a4∪B.a4
 test g:=A.test g*B.test g
 nn g:=mul_nonneg (A.nn g) (B.nn g)
 le g:=(mul_le_of_le_one_right (A.nn g) (B.le g)).trans (A.le g)
 uq g h he:=by
  dsimp only
  rw[A.uq g h (fun x hx=>he x (mem_union_left _ hx)),
   B.uq g h (fun x hx=>he x (mem_union_right _ hx))]
 inv t ht g:=by
  rw[A.inv t (fun x hx=>ht x (mem_union_left _ hx)),
   B.inv t (fun x hx=>ht x (mem_union_right _ hx))]
def push(A:a9 V)(x y:V):a9 V where
 a4:=insert x (insert y A.a4)
 test g:=if g x=y then A.test g else 0
 nn g:=by split;exact A.nn g;exact le_rfl
 le g:=by split;exact A.le g;exact zero_le_one
 uq g h he:=by
  dsimp only
  rw[he _ (mem_insert_self _ _),A.uq g h
   (fun z hz=>he z (mem_insert_of_mem (mem_insert_of_mem hz)))]
 inv t ht g:=by
  have hx:t⁻¹ x=x:=by
   have h:=ht _ (mem_insert_self _ _)
   exact(show t⁻¹ x=t⁻¹ (t x) by rw[h]).trans (t.symm_apply_apply x)
  have hy:=ht _ (mem_insert_of_mem (mem_insert_self y _))
  have he:(t*g*t⁻¹) x=y↔g x=y:=by
   rw[Perm.mul_apply,Perm.mul_apply,hx]
   exact(show t (g x)=y↔t (g x)=t y by rw[hy]).trans t.injective.eq_iff
  rw[A.inv t (fun z hz=>ht z (mem_insert_of_mem (mem_insert_of_mem hz)))]
  exact if_congr he rfl rfl
def val(A:a9 V)(p:an V):=p.E A.test
lemma b4(A:a9 V)(p:an V):0≤A.val p:=
 sum_nonneg fun g _=>mul_nonneg (p.aN g) (A.nn g)
lemma bound(A:a9 V)(p:an V):A.val p≤1:=
 le_trans (sum_le_sum (fun g _=>mul_le_of_le_one_right (p.aN g) (A.le g))) p.a6.le
lemma np(A:a9 V)(w:aW S R P)(hs:A.a4.card≤bQ (Fintype.card V)):
  |A.val w.κ-A.val w.ρ| ≤bg (Fintype.card V):=
 w.oZ A.a4 hs A.test A.uq (fun g=>by rw[abs_of_nonneg (A.nn g)];exact A.le _)
lemma mg(A:a9 V)(p:an V)(x:V):
  ∑y,(A.push x y).val p=A.val p:=by
 unfold val an.E
 rw[sum_comm]
 exact sum_congr rfl fun g _=>by simp[push]
lemma ur(A:a9 V)(p:an V)(y:V):
  ∑x,(A.push x y).val p=A.val p:=by
 unfold val an.E
 rw[sum_comm]
 refine sum_congr rfl fun g _=> ?_
 change(∑x,p.w g*(if g x=y then A.test g else 0))=_
 rw[Equiv.sum_comp g (fun x=>p.w g*(if x=y then A.test g else 0))]
 simp
lemma lF(A:a9 V)(w:aW S R P)(t:Perm V)
  (ht:cz P t)(ha:∀v∈A.a4,t v=v)(x y:V):
  (A.push (t x) (t y)).val w.ρ=(A.push x y).val w.ρ:=by
 unfold val an.E
 rw[←(MulAut.conj t).toEquiv.sum_comp
  (fun g=>w.ρ.w g*(A.push (t x) (t y)).test g)]
 refine sum_congr rfl fun g _=> ?_
 change w.ρ.w (t*g*t⁻¹)*(if(t*g*t⁻¹) (t x)=t y then A.test (t*g*t⁻¹)else 0)=
  w.ρ.w g*(if g x=y then A.test g else 0)
 rw[w.symm t ht g,A.inv t ha g]
 simp
lemma nq(A:a9 V)(p:an V)(hp:∀g,p.w g≠0→cz P g)
  {x:V}(hx:x∈af P):∑y∈af P,(A.push x y).val p=A.val p:=by
 refine(sum_subset (subset_univ _) ?_).trans (A.mg p x)
 intro y _ hy
 refine sum_eq_zero fun g _=> ?_
 by_cases hg:p.w g=0
 ·simp[hg]
 have he:g x≠y:=by
  rintro rfl
  apply hy
  rw[aI]at hx⊢
  intro j
  rw[←hp g hg j]
  exact fun h=>hx j (g.injective h)
 simp[push,he]
lemma jV{x y:V}(hx:x∈af P)(hy:y∈af P):
  cz P (swap x y):=by
 intro j
 exact swap_apply_of_ne_of_ne (fun h=>aI.mp hx j h.symm)
  (fun h=>aI.mp hy j h.symm)
lemma tg(A:a9 V)(w:aW S R P){x y:V}
  (hx:x∈af P)(hy:y∈af P)(qa:x∉A.a4)(nm:y∉A.a4):
  (A.push y y).val w.ρ=(A.push x x).val w.ρ:=by
 have h:=A.lF w _ (jV hx hy)
  (fun z hz=>swap_apply_of_ne_of_ne (fun he=>qa (he▸hz)) (fun he=>nm (he▸hz))) x x
 simpa only[swap_apply_left]using h
lemma wm(A:a9 V)(w:aW S R P){x y:V}
  (hx:x∈af P)(qa:x∉A.a4)(dn:x≠y):
  ((af P).card-(A.a4.card:ℝ)-1)*(A.push x y).val w.ρ≤A.val w.ρ:=by
 let T:=af P\insert y A.a4
 have eV:(af P).card≤T.card+(A.a4.card+1):=by
  have hc:=card_le_card (show af P⊆T∪insert y A.a4 by
   intro v hv
   by_cases h:v∈insert y A.a4
   ·exact mem_union_right _ h
   exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩))
  exact hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
 have he (z) (hz:z∈T):(A.push z y).val w.ρ=(A.push x y).val w.ρ:=by
  obtain⟨hz,rz⟩:=mem_sdiff.mp hz
  have wq:y≠z:=fun he=>rz (he▸mem_insert_self _ _)
  have h:=A.lF w _ (jV hx hz)
   (fun u hu=>swap_apply_of_ne_of_ne (fun oD=>qa (oD▸hu))
     (fun oD=>rz (mem_insert_of_mem (oD▸hu)))) x y
  rwa[swap_apply_left,swap_apply_of_ne_of_ne dn.symm wq]at h
 have hh:=sum_congr rfl he
 rw[sum_const,nsmul_eq_mul]at hh
 refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
  (fun _ _ _=>(A.push _ y).b4 w.ρ)).trans_eq (A.ur w.ρ y))
 rw[hh]
 apply mul_le_mul_of_nonneg_right _ ((A.push x y).b4 w.ρ)
 have hc:((af P).card:ℝ)≤(T.card:ℝ)+(A.a4.card+1):=by exact_mod_cast eV
 linarith only[hc]
end a9
end
end ao.cp
end
section
namespace ao.aY
open Equiv Real ai Finset br aq
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{m:ℕ}{S:Finset (Perm V)}{R:ℕ}
def vq{I:Type}[Fintype I](w:I→ℝ)(f:I→Perm V)
  (hn:∀i,0≤w i)(ht:∑i,w i=1):an V where
 w g:=∑i,if f i=g then w i else 0
 aN _:=sum_nonneg fun i _=>by split;exact hn i;exact le_rfl
 a6:=by
  rw[sum_comm]
  simpa using ht
lemma r2{I:Type}[Fintype I](w:I→ℝ)(f:I→Perm V)
  (hn:∀i,0≤w i)(ht:∑i,w i=1)(g:Perm V)(hg:(vq w f hn ht).w g≠0):
  ∃i,w i≠0∧f i=g:=by
 by_contra! h
 apply hg
 refine sum_eq_zero fun i _=> ?_
 by_cases hi:w i=0
 ·simp[hi]
 ·simp[h i hi]
abbrev th (S:Finset (Perm V)) (R m:ℕ):=aa V m×↥(aD S R)×↥(aD S R)
def jW(S:Finset (Perm V))(R:ℕ)(Q:aR V m)(x:th S R m):ℝ:=
 let u:=bc.aJ S R Q
 u x.1 x.2.1*u x.1 x.2.2/(∑k,u x.1 k)
def jX(x:th S R m):Perm V:=x.2.2.val⁻¹*x.2.1.val
lemma nr(S:Finset (Perm V))(R:ℕ)(Q:aR V m)(x:th S R m):
  0≤jW S R Q x:=by
 have h (b):0≤bc.aJ S R Q x.1 b:=by
  rw[bc.iO]
  split<;>positivity
 exact div_nonneg (mul_nonneg (h _) (h _)) (sum_nonneg fun _ _=>h _)
lemma jb(S:Finset (Perm V))(R:ℕ)(Q:aR V m):
  ∑x,jW S R Q x=1:=by
 simp only[Fintype.sum_prod_type,jW,gB.oO]
 rw[sum_comm]
 simp only[bc.aJ,dx.g6,sum_ite_eq,mem_univ,↓reduceIte,cy]
def kernel(S:Finset (Perm V))(R:ℕ)(Q:aR V m):an V:=
 vq (jW S R Q) jX (nr S R Q) (jb S R Q)
lemma o2(hs:∀g∈S,g⁻¹∈S)(Q:aR V m)(g:Perm V)
  (hg:(kernel S R Q).w g≠0):
  g∈aD S (2*R)∧∀v∈Q.val,g v=v:=by
 obtain⟨⟨l,b,c⟩,hp,rfl⟩:=r2 _ _ (nr S R Q) (jb S R Q) g hg
 have hb:fP S R m Q b=l:=by
  by_contra h
  simp[jW,bc.aJ,dx.g6,h]at hp
 have hc:fP S R m Q c=l:=by
  by_contra h
  simp[jW,bc.aJ,dx.g6,h]at hp
 refine⟨cJ hs b.property c.property,fun v hv=> ?_⟩
 have he:b.val v=c.val v:=g7 S R m Q b c (hb.trans hc.symm) v hv
 change c.val⁻¹ (b.val v)=v
 rw[he]
 exact c.val.symm_apply_apply v
lemma o3(S:Finset (Perm V))(R:ℕ)(Q:aR V m):
  (kernel S R Q).w 1=bc.rP S R Q:=by
 change(∑x:th S R m,if jX x=1 then jW S R Q x else 0)=_
 simp only[Fintype.sum_prod_type,jX,inv_mul_eq_one,Subtype.val_inj,
  sum_ite_eq',mem_univ,↓reduceIte]
 rfl
open aj
variable{i:ℕ}
def cM(hi:i≤ m)(hm:m≤Fintype.card V)
  (μ:aR V m→an V)(σ:an V)(P:aa V i):an V where
 w g:=∑h:Perm V,∑Q:aR V m,bX.cx i m σ.w P h Q*(μ Q).w (h*g*h⁻¹)
 aN g:=sum_nonneg fun h _=>sum_nonneg fun Q _=>
  mul_nonneg (bX.g5 σ.w σ.aN P h Q) ((μ Q).aN _)
 a6:=by
  rw[sum_comm]
  refine Eq.trans ?_ σ.a6
  refine sum_congr rfl fun h _=> ?_
  rw[sum_comm,←bX.lA hi hm σ.w P h]
  refine sum_congr rfl fun Q _=> ?_
  rw[←mul_sum]
  have ht:(∑g,(μ Q).w (h*g*h⁻¹))=1:=
   ((MulAut.conj h).toEquiv.sum_comp (μ Q).w).trans (μ Q).a6
  rw[ht,mul_one]
lemma ti(hi:i≤ m)(hm:m≤Fintype.card V)
  (μ:aR V m→an V)(σ:an V)(P:aa V i)(f:Perm V→ℝ):
  (cM hi hm μ σ P).E f=∑h:Perm V,∑Q:aR V m,
    bX.cx i m σ.w P h Q*(μ Q).E (fun g=>f (h⁻¹*g*h)):=by
 unfold an.E cM
 simp only[sum_mul]
 rw[sum_comm]
 refine sum_congr rfl fun h _=> ?_
 rw[sum_comm]
 refine sum_congr rfl fun Q _=> ?_
 rw[←(MulAut.conj h).toEquiv.sum_comp (fun g=>(μ Q).w g*f (h⁻¹*g*h)),mul_sum]
 refine sum_congr rfl fun g _=> ?_
 change _=_*((μ Q).w (h*g*h⁻¹)*f (h⁻¹*(h*g*h⁻¹)*h))
 simp only[mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]
lemma o4(hi:i≤ m)(hm:m≤Fintype.card V)
  (μ:aR V m→an V)(P:aa V i)(t:Perm V)(ht:cz P t)(g:Perm V):
  (cM hi hm μ (an.bf V) P).w (t*g*t⁻¹)=
    (cM hi hm μ (an.bf V) P).w g:=by
 let c:=bX.cx i m (an.bf V).w P
 have mh (h:Perm V):cI i (h*t) (cj P)=cI i h (cj P):=by
  apply Subtype.ext
  change(cj P).val.map (h*t).toEmbedding=(cj P).val.map h.toEmbedding
  rw[lz]
  ext v
  simp only[mem_map,mem_image,mem_univ,true_and]
  constructor
  ·rintro⟨_,⟨j,rfl⟩,he⟩
   exact⟨P j,⟨j,rfl⟩,show h (P j)=v by rw[←ht j];exact he⟩
  ·rintro⟨_,⟨j,rfl⟩,he⟩
   exact⟨P j,⟨j,rfl⟩,show h (t (P j))=v by rw[ht j];exact he⟩
 change _=∑h,∑Q,c h Q*(μ Q).w (h*g*h⁻¹)
 rw[←Equiv.sum_comp (Equiv.mulRight t) (fun h=>∑Q,c h Q*(μ Q).w (h*g*h⁻¹))]
 refine sum_congr rfl fun h _=>sum_congr rfl fun Q _=> ?_
 change c h Q*(μ Q).w (h*(t*g*t⁻¹)*h⁻¹)=c (h*t) Q*(μ Q).w (h*t*g*(h*t)⁻¹)
 simp only[c,bX.cx,mh,mul_inv_rev,mul_assoc,an.bf,aA]
lemma lG(hi:i≤ m)(hm:m≤Fintype.card V)
  (hs:∀g∈S,g⁻¹∈S)(σ:an V)(P:aa V i)
  (g:Perm V)(hg:(cM hi hm (kernel S R) σ P).w g≠0):
  cz P g∧(σ.aK S R→ g∈aD S (4*R)):=by
 obtain⟨h,_,hh⟩:=exists_ne_zero_of_sum_ne_zero hg
 obtain⟨Q,_,hq⟩:=exists_ne_zero_of_sum_ne_zero hh
 obtain⟨hc,vr⟩:=mul_ne_zero_iff.mp hq
 obtain⟨ha,jF⟩:=o2 hs Q _ vr
 have jk:σ.w h≠0:=by
  intro he
  simp[bX.cx,he]at hc
 have jO:(cI i h (cj P)).val⊆Q.val:=by
  by_contra he
  simp[bX.cx,he]at hc
 constructor
 ·intro j
  have hj:P j∈(cj P).val:=by rw[lz];exact mem_image_of_mem P (mem_univ j)
  have hx:h (P j)∈Q.val:=jO (mem_map.mpr ⟨P j,hj,rfl⟩)
  have he:=jF _ hx
  simpa using he
 ·intro hp
  have qv:=hp h jk
  have hx:=aq.b7 (fb hs qv) (aq.b7 ha qv)
  rw[show 4*R=R+(2*R+R) by omega]
  simpa only[mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]using hx
lemma qM(hi:i≤ m)(hm:m≤Fintype.card V)
  (σ:an V)(P:aa V i)(hn:1<Fintype.card V):
  (cM hi hm (kernel S R) σ P).w 1≤(Fintype.card V:ℝ)^((m:ℝ)-ax S R):=by
 let b:=(Fintype.card V:ℝ)^((m:ℝ)-ax S R)
 refine le_trans ?_ (σ.d6 b).le
 refine sum_le_sum fun h _=> ?_
 rw[←bX.lA hi hm σ.w P h,sum_mul]
 refine sum_le_sum fun Q _=>mul_le_mul_of_nonneg_left ?_
  (bX.g5 σ.w σ.aN P h Q)
 rw[mul_one,mul_inv_cancel,o3]
 exact bc.nb S R Q hn
end
end ao.aY
end
section
namespace ao.aY
open Real bd dw
noncomputable section
variable{L T:ℝ}{i m s D n:ℕ}
lemma ib(hl:0<L)(ha:100000≤log L):10^16≤L:=calc
 _≤(1000:ℝ)^6:=by norm_num
 _≤exp 10000^6:=pow_le_pow_left₀ (by norm_num)
   (le_trans (by norm_num) (add_one_le_exp 10000)) _
 _≤_:=by
  rw[←exp_nat_mul,←le_log_iff_exp_le hl,Nat.cast_ofNat]
  linarith only[ha]
lemma oB(hL:10^16≤L)(hT:L^3≤T)(ht:6≤log T)
  (hm:m=⌊T-1⌋₊)(hi:(i:ℝ)≤(1-(log T/L)/100000000/4)*T):
  i≤ m∧0<(m:ℝ)∧(m:ℝ)≤10^9*L*((m-i:ℕ):ℝ):=by
 have hl:0<L:=by linarith only[hL]
 have hb:10^11*L≤T:=by
  have hh:10^11≤L^2:=by nlinarith only[hL]
  linarith only[mul_le_mul_of_nonneg_right hh hl.le,hT]
 have hp:0<T:=by linarith only[hb,hl]
 have ay:(m:ℝ)≤T-1:=by rw[hm];exact Nat.floor_le (by linarith only[hb,hL])
 have aF:T-1<(m:ℝ)+1:=by rw[hm];exact Nat.lt_floor_add_one _
 have bz:=mul_le_mul_of_nonneg_right hi hl.le
 have dz:=mul_le_mul_of_nonneg_right (div_mul_cancel₀ (log T) hl.ne').le hp.le
 have mi:=mul_le_mul_of_nonneg_right (div_mul_cancel₀ (log T) hl.ne').ge hp.le
 have he:(m:ℝ)≤10^9*L*((m:ℝ)-i):=by
  linarith only[ay,mul_le_mul_of_nonneg_right aF.le hl.le,bz,dz,mi,
   mul_le_mul_of_nonneg_right ht hp.le,hb,hl]
 have rA:0<(m:ℝ):=by linarith only[aF,hb,hL]
 have jt:i≤ m:=Nat.cast_le.mp (sub_nonneg.mp
  (pos_of_mul_pos_right (rA.trans_le he) (by positivity)).le)
 exact⟨jt,rA,by rwa[Nat.cast_sub jt]⟩
lemma nt (hL : 10^16 ≤ L) (hs : (s:ℝ) ≤ 11*L) (hD : L^4 ≤ D)
  (hm:0<(m:ℝ))(hi:(m:ℝ)≤10^9*L*((m-i:ℕ):ℝ)):
  2*s≤D∧(max (2*exp (-10*D)) (beta m i (D-2*s)))^2≤exp (-10000*L^2):=by
 have hl:0<L:=by linarith only[hL]
 have h1:L^2≤L^3:=pow_le_pow_right₀ (by linarith only[hL]:1≤L) (by decide)
 have h2:10^16*L^3≤D:=by
  linarith only[mul_le_mul_of_nonneg_right hL (by positivity:0≤L^3),hD]
 have h3:L≤L^2:=by nlinarith only[hL]
 have hd:2*s≤D:=by
  exact_mod_cast(show 2*(s:ℝ)≤D by linarith only[hs,h2,h1,h3,hl])
 refine⟨hd,?_⟩
 rcases max_choice (2*exp (-10*D)) (beta m i (D-2*s))with he|he
 ·rw[he]
  calc
   _≤(exp 1*exp (-10*D))^2:=
    pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only[add_one_le_exp 1]) (by positivity)) _
   _≤_:=by
    rw[←exp_add,←exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    linarith only[h2,h1,h3,hL]
 rw[he,p4]
 let a:=((D-2*s+1:ℕ):ℝ)
 have ha:10000*10^9*L^3≤a:=by
  unfold a
  rw[Nat.cast_add,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith only[h2,h1,h3,hs,hl]
 have dr:max (1-a/m) 0≤exp (-(a/m)):=
  max_le (by linarith only[add_one_le_exp (-(a/m))]) (exp_pos _).le
 refine(pow_le_pow_left₀ (le_max_right _ _) dr _).trans ?_
 rw[←exp_nat_mul,exp_le_exp,mul_neg,neg_mul,neg_le_neg_iff,←mul_div_assoc,le_div_iff₀ hm]
 linarith only[mul_le_mul_of_nonneg_right hi (sq_nonneg L),
  mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (m-i))]
lemma r3(hn:0<(n:ℝ))(hL:10^16≤log n)(hs:(s:ℝ)≤11*log n)
  {a:ℝ}(tZ:0≤a)(ha:a≤exp (-10000*(log n)^2)):
  ((n:ℝ)+1)*(a*((n:ℝ)^s)^2)≤bg n*(bg n^2)^2∧
  4*n*((n:ℝ)^s*bg n^2)≤bg n∧bg n<1:=by
 let L:=log n
 change 10^16≤L at hL
 change(s:ℝ)≤11*L at hs
 change a≤exp (-10000*L^2)at ha
 have hl:0<L:=by linarith only[hL]
 have aF:L≤L^2:=by nlinarith only[hL]
 have hb:(n:ℝ)=exp L:=(exp_log hn).symm
 have hc:(n:ℝ)^s≤exp (11*L^2):=by
  rw[hb,←exp_nat_mul,exp_le_exp]
  linarith only[mul_le_mul_of_nonneg_right hs hl.le]
 have h4:4*(n:ℝ)≤exp (2*L):=by
  rw[two_mul,exp_add,hb]
  exact mul_le_mul_of_nonneg_right (by linarith only[add_one_le_exp L,hL]) (exp_pos _).le
 have vs:(n:ℝ)+1≤exp (2*L):=by linarith only[h4,hb,add_one_le_exp L,hL]
 change((n:ℝ)+1)*(a*((n:ℝ)^s)^2)≤exp (-1000*L^2)*(exp (-1000*L^2)^2)^2∧
  4*n*((n:ℝ)^s*exp (-1000*L^2)^2)≤exp (-1000*L^2)∧exp (-1000*L^2)<1
 refine⟨?_,?_,exp_lt_one_iff.mpr (by nlinarith only[hl])⟩
 ·have hh:=mul_le_mul ha (pow_le_pow_left₀ (by positivity) hc 2) (by positivity) (exp_pos _).le
  refine le_trans (mul_le_mul vs hh (by positivity) (exp_pos _).le) ?_
  simp only[←exp_nat_mul,←exp_add,exp_le_exp,Nat.cast_ofNat]
  linarith only[aF,hl]
 ·refine(mul_le_mul h4 (mul_le_mul_of_nonneg_right hc (by positivity))
   (by positivity) (exp_pos _).le).trans ?_
  simp only[←exp_nat_mul,←exp_add,exp_le_exp,Nat.cast_ofNat]
  linarith only[aF,hl]
end
end ao.aY
end
end ab
end
section
namespace ab
section
namespace ao.aY
open Real Equiv ai Finset br aq aj
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{m s i:ℕ}{S:Finset (Perm V)}{R:ℕ}
def r4(μ:aR V m→an V)(s d:ℕ):aO (aM V m s):=
 WithLp.toLp 2 (fun e=>ck (μ e.1) d e.2.1 e.2.2)
lemma vt(p:an V)(d:ℕ)(z t:aa V s):
  ck p d z t=p.E
   (fun g=>if ah s g z=t then if g.support.card=d then 1 else 0 else 0):=by
 unfold ck an.E
 refine sum_congr rfl fun g _=> ?_
 simp only[kZ,mul_ite,mul_one,mul_zero]
lemma jc(hi:i≤ m)(hm:m≤Fintype.card V)
  (μ:aR V m→an V)(σ:an V)(P:aa V i)(d:ℕ)(z t:aa V s):
  ck (cM hi hm μ σ P) d z t=d5 i σ.w (r4 μ s d) (cj P,z,t):=by
 rw[vt,ti,d5,bw]
 refine sum_congr rfl fun h _=> ?_
 change _=σ.w h*(1/((Fintype.card V-i).choose (m-i):ℝ)*
   ∑Q:aR V m,if(cI i h (cj P)).val⊆Q.val then
    ck (μ Q) d (ah s h z) (ah s h t)else 0)
 rw[←mul_assoc,mul_one_div,mul_sum]
 refine sum_congr rfl fun Q _=> ?_
 unfold bX.cx
 split
 ·rw[vt]
  congr 1
  apply congrArg (μ Q).E
  funext g
  have eo:(h⁻¹*g*h).support.card=g.support.card:=by
   simpa only[inv_inv]using dd h⁻¹ g
  have he:ah s (h⁻¹*g*h) z=t↔ah s g (ah s h z)=ah s h t:=by
   rw[←(ah s h).injective.eq_iff,←bJ,←mul_assoc,←mul_assoc,
    mul_inv_cancel,one_mul,bJ]
  rw[eo,if_congr he rfl rfl]
 rw[zero_mul,mul_zero]
lemma oI(P:aa V i)(p q:an V)(hp:p.w 1≤1/2)
  (hn:1<Fintype.card V)(hs:bQ (Fintype.card V)≤Fintype.card V)
  (uu:∀g,p.w g≠0→cz P g∧g∈aD S (4*R))
  (vu:∀g,q.w g≠0→cz P g)
  (s5:∀t,cz P t→∀g,q.w (t*g*t⁻¹)=q.w g)
  (wu:¬db S (12*R))
  (uo:let n:=Fintype.card V;
           4*n*((n:ℝ)^bQ n*bg n^2)≤bg n∧bg n<1)
  (he:∀d≤Fintype.card V,∀z t:aa V (bQ (Fintype.card V)),
    |ck p d z t-ck q d z t| ≤bg (Fintype.card V)^2):
  Nonempty (aW S R P):=by
 let n:=Fintype.card V
 have vY:0<(n:ℝ):=Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
 let a:=(n:ℝ)^bQ n*bg n^2
 obtain⟨d,hd,vZ,ju⟩:=k0 p hn hp
 have fE:0<aJ p d:=pos_of_mul_pos_right
  (show 0<(n:ℝ)*aJ p d by linarith only[ju]) vY.le
 have hc: |aJ p d-aJ q d| ≤a:=by
  simpa only[mul_one,aJ]using g9 hs (sq_nonneg _) (he d vZ) ∅
   (by simp) (fun _=>1) (fun _ _ _=>rfl) (by simp)
 obtain⟨ay,aF⟩:=uo
 change 4*(n:ℝ)*a≤bg n at ay
 have hq:0<aJ q d:=by
  apply pos_of_mul_pos_right _ vY.le
  have h:=mul_le_mul_of_nonneg_left (abs_le.mp hc).2 vY.le
  change 1/2≤(n:ℝ)*aJ p d at ju
  linarith only[h,ay,aF,ju]
 have hf:2*a≤bg n*aJ p d:=by
  apply(mul_le_mul_iff_right₀ vY).mp
  have h:=mul_le_mul_of_nonneg_left ju (show 0≤bg n from(exp_pos _).le)
  linarith only[h,ay]
 have hm:51*n<100*d:=by
  obtain⟨g,_,hg⟩:=exists_ne_zero_of_sum_ne_zero fE.ne'
  by_cases he:g.support.card=d
  ·have hb:p.w g≠0:=by simpa[kZ,he]using hg
   have dn:g≠1:=by
    intro h
    rw[h]at he
    exact hd.ne ((Perm.card_support_eq_zero.mpr (rfl:(1:Perm V)=1)).symm.trans he)
   by_contra! p3
   exact wu ⟨g,a7 (by omega:4*R≤12*R) (uu g hb).2,dn,by rw[he];exact p3⟩
  simp[kZ,he]at hg
 refine⟨⟨bK p d fE,bK q d hq,d,hm,?_,?_,?_,?_,?_⟩⟩
 ·exact fun g hg=>(uu g (cn hg).1).2
 ·exact fun g hg=>⟨(uu g (cn hg).1).1,(cn hg).2⟩
 ·exact fun g hg=>⟨vu g (cn hg).1,(cn hg).2⟩
 ·intro t ht g
  simp only[bK,kZ,dd,s5 t ht g]
 ·intro U hu f wv hb
  exact h8 fE hq hc hf f hb
   (g9 hs (sq_nonneg _) (he d vZ) U hu f wv hb)
end
end ao.aY
end
section
namespace ao.cp
open aY Equiv Finset br ai _root_.ab.aC
noncomputable section
abbrev ep:=Fin 50000
abbrev gG:=Bool×ep
abbrev b9 (V:Type):=gG→Perm V
variable{V:Type}[Fintype V][DecidableEq V]
structure bA(V:Type)[Fintype V][DecidableEq V]where
 cD:Finset V
 x:V
 phase:Bool
 a4:gG→a9 V
namespace bA
def a5(x:V):bA V:=⟨{x},x,false,fun _=>a9.nil V⟩
def next(B:bA V)(j:ep)(y:V):bA V:=
 let c:=(B.phase,j)
 ⟨insert y B.cD,y,!B.phase,
   fun k=>if k=c then(B.a4 c).push B.x y else B.a4 k⟩
structure Ok(B:bA V)(X:Finset V)(L:ℝ):Prop where
 sZ:B.x∈B.cD
 f8:B.cD⊆X
 t3:(B.cD.card:ℝ)≤L
 er:∀c,(B.a4 c).a4⊆B.cD
 cA:∀j,B.x∉(B.a4 (B.phase,j)).a4
 uv:∀a x,∃wx:ep,∀j,x∈(B.a4 (a,j)).a4→j=wx
variable{X:Finset V}{L:ℝ}{B:bA V}
lemma qb{x:V}(hx:x∈X){l:ℝ}(hl:1≤l):(a5 x).Ok X l:=by
 refine⟨by simp[a5],by simpa[a5]using hx,by simpa[a5]using hl,?_,?_,?_⟩
 ·simp[a5,a9.nil]
 ·simp[a5,a9.nil]
 ·intro _ _
  exact⟨0,by simp[a5,a9.nil]⟩
lemma Ok.next(h:B.Ok X L)(j:ep){y:V}(hy:y∈X\B.cD):
  (B.next j y).Ok X (L+1):=by
 obtain⟨hy,wy⟩:=mem_sdiff.mp hy
 let c:=(B.phase,j)
 refine⟨mem_insert_self _ _,insert_subset hy h.f8,?_,?_,?_,?_⟩
 ·change((insert y B.cD).card:ℝ)≤_
  rw[card_insert_of_notMem wy,Nat.cast_add,Nat.cast_one]
  exact add_le_add h.t3 le_rfl
 ·intro k z hz
  by_cases hk:k=c
  ·subst k
   change z∈(if c=c then(B.a4 c).push B.x y else B.a4 c).a4 at hz
   rw[if_pos rfl]at hz
   obtain rfl|hz:=mem_insert.mp hz
   ·exact mem_insert_of_mem h.sZ
   obtain rfl|hz:=mem_insert.mp hz
   ·exact mem_insert_self _ _
   exact mem_insert_of_mem (h.er c hz)
  ·change k≠(B.phase,j)at hk
   exact mem_insert_of_mem (h.er k (by simpa only[bA.next,if_neg hk]using hz))
 ·intro k
  have he:(!B.phase,k)≠c:=by simp[c]
  change(!B.phase,k)≠(B.phase,j)at he
  simpa only[bA.next,if_neg he]using
   (show y∉(B.a4 (!B.phase,k)).a4 from fun hh=>wy (h.er _ hh))
 intro a z
 obtain⟨t,ht⟩:=h.uv a z
 by_cases he:z=B.x∨z=y
 ·by_cases ha:a=B.phase
  ·subst a
   refine⟨j,fun k hk=> ?_⟩
   by_contra dn
   have hc:(B.phase,k)≠c:=by simp[c,dn]
   change(B.phase,k)≠(B.phase,j)at hc
   have hz:z∈(B.a4 (B.phase,k)).a4:=by simpa only[bA.next,if_neg hc]using hk
   rcases he with rfl|rfl
   ·exact h.cA k hz
   ·exact wy (h.er _ hz)
  ·refine⟨t,fun k hk=>ht k ?_⟩
   have hc:(a,k)≠c:=by simp[c,ha]
   change(a,k)≠(B.phase,j)at hc
   simpa only[bA.next,if_neg hc]using hk
 ·refine⟨t,fun k hk=>ht k ?_⟩
  simp only[bA.next]at hk
  split at hk
  ·rename_i hc
   rw[hc]
   simpa[a9.push,(not_or.mp he).1,(not_or.mp he).2]using hk
  ·exact hk
def d7(A B:bA V)(c:gG):=(A.a4 c).eC (B.a4 c)
def jY(p:an V)(A B:bA V)(b:b9 V):=
 ∏c,p.w (b c)*(A.d7 B c).test (b c)
def bh(p:an V)(A B:bA V):=∑b,jY p A B b
lemma qc(p:an V)(A B:bA V)(b:b9 V):
  0≤jY p A B b:=
 prod_nonneg fun c _=>mul_nonneg (p.aN _) ((A.d7 B c).nn _)
lemma ic(p:an V)(A B:bA V):0≤bh p A B:=
 sum_nonneg fun b _=>qc p A B b
lemma mj(p:an V)(A B:bA V):
  bh p A B=∏c,(A.d7 B c).val p:=
 (Fintype.prod_sum (κ:=fun _:gG=>Perm V)
   (fun c g=>p.w g*(A.d7 B c).test g)).symm
lemma o5(p:an V)(x:V):bh p (a5 x) (a5 x)=1:=by
 rw[mj]
 simp[d7,a5,a9.val,a9.nil,a9.eC,an.d6]
lemma qN(p:an V)(A B:bA V)(j:ep)(y:V)(b:b9 V):
  jY p A (B.next j y) b=if b (B.phase,j) B.x=y then jY p A B b else 0:=by
 let c:=(B.phase,j)
 split
 ·rename_i he
  refine prod_congr rfl fun k _=> ?_
  by_cases hk:k=c
  ·subst k
   simp[d7,next,a9.eC,a9.push,c,he]
  change k≠(B.phase,j)at hk
  simp only[d7,next,if_neg hk,a9.eC]
 ·rename_i he
  apply prod_eq_zero (mem_univ c)
  simp[d7,next,c,a9.eC,a9.push,he]
lemma lH(p:an V)(A B:bA V)(b:b9 V):
  jY p A B b=jY p B A b:=by
 refine prod_congr rfl fun k _=> ?_
 change _*((A.a4 k).test _*(B.a4 k).test _)=
  _*((B.a4 k).test _*(A.a4 k).test _)
 rw[mul_comm ((A.a4 k).test _)]
lemma qO(p:an V)(A B:bA V)(j:ep):
  let c:=(B.phase,j)
  ∃a:ℝ,0≤a∧a≤1∧bh p A B=a*(A.d7 B c).val p∧
   ∀y,bh p A (B.next j y)=a*((A.d7 B c).push B.x y).val p:=by
 intro c
 let a:=∏k∈univ.erase c,(A.d7 B k).val p
 refine⟨a,prod_nonneg (fun k _=>(A.d7 B k).b4 _),?_,?_,?_⟩
 ·exact prod_le_one (fun k _=>(A.d7 B k).b4 _) (fun k _=>(A.d7 B k).bound _)
 ·rw[mj]
  exact(prod_erase_mul _ _ (mem_univ c)).symm
 intro y
 rw[mj,←prod_erase_mul _ _ (mem_univ c)]
 refine congrArg₂ (fun a b:ℝ=>a*b) ?_ ?_
 ·refine prod_congr rfl fun k hk=> ?_
  have h:k≠c:=(mem_erase.mp hk).1
  change k≠(B.phase,j)at h
  simp only[d7,next,if_neg h]
 ·unfold a9.val an.E
  refine sum_congr rfl fun g _=> ?_
  simp[d7,next,c,a9.push,a9.eC,mul_ite]
end bA
end
end ao.cp
namespace ao.cp.bA
open aY Equiv Finset br ai _root_.ab.aC gF
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
def cv(X:Finset V)(a:ℝ)(b:b9 V)(f:V→ℝ):ℕ→bA V→ℝ
 | 0,B=>f B.x
 | r+1,B=>a*∑j:ep,∑y∈X\B.cD,
   if b (B.phase,j) B.x=y then cv X a b f r (B.next j y)else 0
def rB(p:an V)(X:Finset V)(a:ℝ)(A B:bA V)
  (r:ℕ)(f:b9 V→V→ℝ):=
 ∑b,jY p A B b*cv X a b (f b) r B
def a6(X:Finset V)(a:ℝ)(b:b9 V)(r:ℕ)(B:bA V):=
 cv X a b (fun _=>1) r B
def dq(X:Finset V)(a:ℝ)(b:b9 V)(r:ℕ)(B:bA V)(v:V):=
 cv X a b (fun z=>if z=v then 1 else 0) r B
lemma jZ(p:an V)(X:Finset V)(a:ℝ)(A B:bA V)
  (r:ℕ)(f:b9 V→V→ℝ):
  rB p X a A B (r+1) f=a*∑j:ep,∑y∈X\B.cD,
   rB p X a A (B.next j y) r f:=by
 unfold rB
 simp only[cv,mul_sum]
 rw[sum_comm]
 refine sum_congr rfl fun j _=> ?_
 rw[sum_comm]
 refine sum_congr rfl fun y _=>sum_congr rfl fun b _=> ?_
 rw[qN]
 split<;>ring
lemma nv(p:an V)(X:Finset V)(a:ℝ)(A B:bA V)(f:V→ℝ):
  rB p X a A B 0 (fun _=>f)=bh p A B*f B.x:=by
 simp only[rB,cv,bh,sum_mul]
lemma fi(X:Finset V)(a:ℝ)(b:b9 V)(B:bA V)
  (r:ℕ)(f:V→ℝ):
  cv X a b f r B=∑z,dq X a b r B z*f z:=by
 induction r generalizing B with
 | zero=>simp[dq,cv]
 | succ r ih=>
  simp only[dq,cv,mul_sum,sum_mul,mul_assoc]
  rw[sum_comm (s:=(univ:Finset V))]
  refine sum_congr rfl fun j _=> ?_
  rw[sum_comm (s:=(univ:Finset V))]
  refine sum_congr rfl fun y _=> ?_
  by_cases he:b (B.phase,j) B.x=y
  ·simp only[he,↓reduceIte,←mul_sum]
   exact congrArg (a*·) (ih _)
  ·simp[he]
lemma ie(X:Finset V)(a:ℝ)(b:b9 V)(B:bA V)(r:ℕ):
  ∑z,dq X a b r B z=a6 X a b r B:=by
 simpa only[a6,mul_one]using
  (fi X a b B r (fun _=>1)).symm
lemma eC (p:an V)(X:Finset V)(a l:ℝ)(A B:bA V)(r:ℕ):
  rB p X a A B 0 (fun b y=>cv X a b (fun z=>1+if z=y then l else 0) r A)=
   rB p X a B A r (fun _ z=>1+if z=B.x then l else 0):=by
 unfold rB
 refine sum_congr rfl fun b _=> ?_
 simp only[cv,lH p A B]
lemma o6(p:an V)(X:Finset V)(a l:ℝ)(B:bA V)(r:ℕ):
  rB p X a B B r (fun b y=>cv X a b (fun z=>1+if z=y then l else 0) r B)=
   ∑b,jY p B B b*
    ((a6 X a b r B)^2+l*∑z,(dq X a b r B z)^2):=by
 unfold rB
 refine sum_congr rfl fun b _=>congrArg (fun z=>jY p B B b*z) ?_
 let t:=a6 X a b r B
 let f:=dq X a b r B
 have he (y):cv X a b (fun z=>1+if z=y then l else 0) r B=t+f y*l:=by
  rw[fi]
  simp only[mul_add,mul_one,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',
   mem_univ,↓reduceIte,ie]
  rfl
 rw[fi]
 simp only[he,mul_add,sum_add_distrib,←sum_mul,ie]
 change t*t+(∑z,f z*(f z*l))=t^2+l*∑z,(f z)^2
 rw[pow_two,mul_sum]
 exact congrArg (t*t+·) (sum_congr rfl fun z _=>by ring)
end
end ao.cp.bA
end
section
namespace ao.cp
open Real aY
noncomputable section
structure du(n:ℕ)(N:ℝ)where
 L:ℝ
 r:ℕ
 u:ℝ
 ig:ℝ
 cF:ℕ→ℝ
 uw:L=log n
 a8:10^16≤L
 t3:(r:ℝ)+1≤2*L
 dQ:100*L≤N
 qd:0<u
 tj:u≤1/10^6
 cf:(r:ℝ)*u≤1/10^6
 ux:u*N=100*L
 wz:∀j,20*N*bg n+2*N*cF j≤u*cF (j+1)
 de:∀j,0≤cF j
 er:cF (2*r)≤1/10^6
 a5:0< ig
 tk:u*ig≤1/10^6
 nt:ig*(1/10)^r≤1/10^6
 bq:4*N≤(log n)^2*ig
variable{n:ℕ}{N:ℝ}
lemma r3 (hn : 0 < (n:ℝ)) (dP : 10^16 ≤ log n)
  (hN:(n:ℝ)≤2*N)(hu:N≤n):Nonempty (du n N):=by
 let L:=log n
 change 10^16≤L at dP
 have hl:0<L:=by linarith only[dP]
 have hp:0<N:=by linarith only[hn,hN]
 have bC:100≤(n:ℝ):=by
  have h:L≤(n:ℝ)-1:=log_le_sub_one_of_pos hn
  linarith only[h,dP]
 have hh:10^14*L^2≤N:=by
  have hx:(L/4)^4≤(n:ℝ):=calc
   _≤exp (L/4)^4:=pow_le_pow_left₀ (by positivity)
    (by linarith only[add_one_le_exp (L/4)]) _
   _=_:=by rw[←exp_nat_mul,show(↑(4:ℕ):ℝ)*(L/4)=log n by unfold L;push_cast;ring,exp_log hn]
  linarith only[hx,hN,mul_le_mul_of_nonneg_right
   (pow_le_pow_left₀ (by norm_num) dP 2) (sq_nonneg L),sq_nonneg L]
 have wA:L≤L^2:=by nlinarith only[dP]
 let r:=⌈L⌉₊
 let u:=100*L/N
 let v:=N/(10^8*L)
 let t (j:ℕ):=((n:ℝ)^3)^j*bg n
 have hr:L≤(r:ℝ):=Nat.le_ceil _
 have qe:(r:ℝ)+1≤2*L:=by
  have h:(r:ℝ)<L+1:=Nat.ceil_lt_add_one hl.le
  linarith only[h,dP]
 have he:u*N=100*L:=div_mul_cancel₀ _ hp.ne'
 have h0:0<u:=by unfold u;positivity
 have h1:u≤1/10^6:=(mul_le_mul_iff_left₀ hp).mp (by linarith only[hh,he,wA,hl])
 have ht (j:ℕ):bg n≤t j:=le_mul_of_one_le_left (exp_pos _).le
  (one_le_pow₀ (one_le_pow₀ (by linarith only[bC]:1≤(n:ℝ))))
 have xe (j:ℕ):0≤t j:=(exp_pos _).le.trans (ht j)
 refine⟨⟨L,r,u,v,t,rfl,dP,qe,by linarith only[hh,wA,hl],h0,h1,?_,he,?_,xe,?_,
  by unfold v;positivity,?_,?_,?_⟩⟩
 ·apply(mul_le_mul_iff_left₀ hp).mp
  rw[mul_assoc,he]
  linarith only[hh,mul_le_mul_of_nonneg_right qe hl.le,hl,sq_nonneg L]
 ·intro j
  have xO:1≤u*n:=by linarith only[he,mul_le_mul_of_nonneg_left hu h0.le,dP]
  have h2:22*N≤u*(n:ℝ)^3:=by
   linarith only[mul_le_mul_of_nonneg_right xO (by positivity:0≤(n:ℝ)^2),
    mul_le_mul_of_nonneg_right bC hn.le,hu,hn]
  rw[show t (j+1)=(n:ℝ)^3*t j by unfold t;rw[pow_succ];ring]
  linarith only[mul_le_mul_of_nonneg_right h2 (xe j),mul_le_mul_of_nonneg_left (ht j) hp.le]
 ·have hx:t (2*r)=exp (L*3*(2*r)-1000*L^2):=by
   unfold t bg
   rw[exp_sub,show L*3*(2*r)=((↑(2*r:ℕ):ℝ))*((↑(3:ℕ):ℝ)*log n) by unfold L;push_cast;ring,
    exp_nat_mul,exp_nat_mul,exp_log hn,neg_mul,exp_neg,div_eq_mul_inv]
  rw[hx]
  let z:=L*3*(2*r)-1000*L^2
  have hz:z≤-10^6:=by
   unfold z
   linarith only[mul_le_mul_of_nonneg_right qe hl.le,wA,dP]
  rw[show L*3*(2*r)-1000*L^2=-(-z) by unfold z;ring,exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only[hz,add_one_le_exp (-z)])
 ·unfold v
  rw[←mul_div_assoc,he,div_le_iff₀ (by positivity)]
  linarith only[hl]
 ·have hx:(1/10:ℝ)^r≤1/(n:ℝ):=by
   calc
    _≤exp (-1)^r:=pow_le_pow_left₀ (by norm_num) (by
          rw[exp_neg,←one_div]
          exact one_div_le_one_div_of_le (exp_pos _) (by linarith only[exp_one_lt_three])) _
    _≤exp (-L):=by rw[←exp_nat_mul,exp_le_exp];linarith only[hr]
    _=_:=by rw[exp_neg,exp_log hn,one_div]
  have hv:v≤(n:ℝ)/10^6:=
   (div_le_div_of_nonneg_left hp.le (by norm_num)
     (by linarith only[dP]:(10:ℝ)^6≤10^8*L)).trans
     (div_le_div_of_nonneg_right hu (by norm_num))
  exact(mul_le_mul hv hx (by positivity) (by positivity)).trans_eq (by field_simp)
 ·change 4*N≤L^2*(N/(10^8*L))
  rw[←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only[mul_le_mul_of_nonneg_right dP (mul_pos hp hl).le,mul_pos hp hl]
namespace du
variable(c:du n N)
def a(j:ℕ):ℝ:=1+3*j*c.u+3/10^6*(1-(1/10)^j)
def b(j:ℕ):ℝ:=1/10000+c.ig*(1/10)^j
def up(j:ℕ):ℝ:=1+2*j*c.u
def cR(j:ℕ):ℝ:=1-j*c.u
lemma nw(j:ℕ):0≤(1/10:ℝ)^j∧(1/10:ℝ)^j≤1:=
 ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
lemma b4(j:ℕ):1≤c.a j∧0≤c.b j∧0≤c.up j:=by
 have hu:=c.qd
 have hv:=c.a5
 unfold a b up
 exact⟨by linarith only[(nw j).2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hu.le],
  by positivity,by positivity⟩
lemma ml(j:ℕ)(hj:j≤c.r):
  c.a j≤1+1/100000∧c.up j≤1+1/100000∧1-1/100000≤c.cR j:=by
 have h:=(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) c.qd.le).trans c.cf
 unfold a up cR
 constructor
 ·linarith only[h,(nw j).1]
 constructor<;>linarith only[h]
lemma es (j:ℕ)(hj:j≤c.r):
  c.a j*(1+c.u)+c.b j*c.u≤c.a (j+1)∧
  (c.a j+c.b j)*(2/50000)≤c.b (j+1)∧
  (1+c.u)*c.up j≤c.up (j+1)∧
  c.cR (j+1)≤(1-c.u)*c.cR j:=by
 have hu:=c.qd
 obtain⟨ha,hb,_⟩:=c.ml j hj
 have hv:=c.a5
 have ht:=(nw j).1
 refine⟨?_,?_,?_,?_⟩
 ·have hx:=mul_le_mul_of_nonneg_right ha hu.le
  have hy:=mul_le_mul_of_nonneg_right c.tk ht
  have hz:c.a (j+1)=c.a j+3*c.u+27/10^7*(1/10)^j:=by
   unfold a
   rw[Nat.cast_succ,pow_succ]
   ring
  rw[hz]
  unfold b
  linarith only[hx,hy,ht,hu]
 ·unfold b
  rw[pow_succ]
  linarith only[ha,mul_nonneg hv.le ht]
 ·have he:c.up (j+1)=c.up j+2*c.u:=by unfold up;rw[Nat.cast_succ];ring
  linarith only[he,mul_le_mul_of_nonneg_left hb hu.le,hu]
 ·unfold cR
  rw[Nat.cast_succ]
  linarith only[mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg c.u)]
lemma nx:(c.a c.r+c.b c.r)*c.up c.r*(1+c.cF (2*c.r))≤1+1/1000∧
  1-1/1000≤c.cR c.r*(1-c.cF (2*c.r)):=by
 obtain⟨ha,hb,hc⟩:=c.ml c.r le_rfl
 have hx:c.a c.r+c.b c.r≤1+1/1000/2:=by unfold b;linarith only[ha,c.nt]
 have hy:1+c.cF (2*c.r)≤1+1/10^6:=by linarith only[c.er]
 have hz:1-1/10^6≤1-c.cF (2*c.r):=by linarith only[c.er]
 have hp:=(c.b4 c.r).2.2
 have ht:=c.de (2*c.r)
 constructor
 ·exact(mul_le_mul (mul_le_mul hx hb hp (by norm_num)) hy (by positivity) (by norm_num)).trans
   (by norm_num)
 ·exact le_trans (by norm_num) (mul_le_mul hc hz (by norm_num) (by linarith only[hc]))
end du
end
end ao.cp
end
section
namespace aB
open Real Finset Equiv br ai
noncomputable section
lemma qP(F:ℕ→ℝ)(k:ℕ):
  (∑j:Fin k,(F (j.val+1)-F j.val))=F k-F 0:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[Fin.sum_univ_castSucc]
  simp only[Fin.val_castSucc,Fin.val_last,ih]
  ring
variable{V:Type*}[Fintype V][DecidableEq V]{k:ℕ}
def g7(X:aa V k)(i:ℕ)(g h:Perm V):Prop:=
 ∀j:Fin k,j.val< i→ g (X j)=h (X j)
instance(X:aa V k)(i:ℕ)(g h:Perm V):Decidable (g7 X i g h):=by
 unfold g7
 infer_instance
def eH(X:aa V k)(i:ℕ)(g:Perm V):=
 univ.filter (g7 X i g)
def bh(p:an V)(X:aa V k)(i:ℕ)(g:Perm V):=
 ∑h∈eH X i g,p.w h
def ny(p:an V)(X:aa V k)(j:Fin k)(g:Perm V)(y:V):=
 (∑h∈eH X j.val g,if h (X j)=y then p.w h else 0)/bh p X j.val g
def cZ(p:an V)(X:aa V k)(j:Fin k)(g:Perm V):=
 log ((Fintype.card V:ℝ)*ny p X j g (g (X j)))
variable(p:an V)(X:aa V k)(j:Fin k)(g:Perm V)
lemma nA(hg:0<p.w g)(i:ℕ):0<bh p X i g:=by
 refine hg.trans_le (single_le_sum (fun h _=>p.aN h) ?_)
 exact mem_filter.mpr ⟨mem_univ _,fun _ _=>rfl⟩
lemma o7:
  ny p X j g (g (X j))=bh p X (j.val+1) g/bh p X j.val g:=by
 have he:(eH X j.val g).filter (fun h=>h (X j)=g (X j))=eH X (j.val+1) g:=by
  ext a
  simp only[eH,mem_filter,mem_univ,true_and]
  constructor
  ·rintro⟨h,hj⟩ i hi
   rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi)with ht|ht
   ·exact h i ht
   ·rw[Fin.ext ht];exact hj.symm
  ·exact fun h=>⟨fun i hi=>h i (by omega),(h j (by omega)).symm⟩
 rw[ny,←sum_filter,he]
 rfl
lemma qQ(hn:0<(Fintype.card V:ℝ))(hg:0<p.w g):
  (∑j:Fin k,cZ p X j g)=
    (k:ℝ)*log (Fintype.card V)+log (bh p X k g):=by
 have h0:bh p X 0 g=1:=by
  have ha:eH X 0 g=univ:=by ext h;simp[eH,g7]
  rw[bh,ha,p.a6]
 have he (i:Fin k):cZ p X i g=log (Fintype.card V)+
   (log (bh p X (i.val+1) g)-log (bh p X i.val g)):=by
  have hp:=nA p X g hg
  rw[cZ,o7,log_mul hn.ne' (div_pos (hp _) (hp _)).ne',
   log_div (hp _).ne' (hp _).ne']
 simp_rw[he]
 rw[sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
  qP (fun i=>log (bh p X i g))]
 rw[h0,log_one,sub_zero]
end
end aB
end
section
namespace aB
open Real Finset Equiv br ai cO aq aQ
noncomputable section
variable{V:Type*}[Fintype V][DecidableEq V]{k R:ℕ}{S:Finset (Perm V)}{p:an V}
lemma qR(p:an V)(X:aa V k)(g:Perm V):
  bh p X k g=p.aP X (ah k g X):=by
 rw[bh,eH,sum_filter,an.aP]
 refine sum_congr rfl fun h _=> ?_
 have he:g7 X k g h↔ah k h X=ah k g X:=
  ⟨fun a=>Function.Embedding.ext fun i=>(a i i.isLt).symm,
    fun a i _=>(congrArg (fun f:aa V k=>f i) a).symm⟩
 simp only[he]
lemma iQ(hs:p.aK S R)(X:aa V k):
  (∑g,p.w g/bh p X k g)≤((bx S R X).card:ℝ):=by
 have he:=p.p8 X (fun y=>1/p.aP X y)
 unfold an.E at he
 simp only[←mul_div_assoc,mul_one]at he
 simp_rw[qR]
 rw[he]
 let M:=bx S R X
 have hu (y:aa V k):p.aP X y/p.aP X y≤
   if y∈M then(1:ℝ)else 0:=by
  by_cases hy:p.aP X y=0
  ·rw[hy,zero_div]
   split<;>norm_num
  have hm:y∈M:=by
   by_contra hw
   apply hy
   refine sum_eq_zero fun g _=> ?_
   split
   ·rename_i h
    by_contra hg
    exact hw (mem_image.mpr ⟨g,hs g hg,h⟩)
   ·rfl
  simp[hm,hy]
 refine(sum_le_sum (s:=univ) fun y _=>hu y).trans_eq ?_
 rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
lemma f9(S:Finset (Perm V))(R:ℕ)(X:aa V k):
  0<((bx S R X).card:ℝ):=
 Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem_image.mpr ⟨1,aq.bU S R,rfl⟩⟩)
lemma mm(a b w:ℝ)(ha:0<a)(hb:0<b)(hw:0≤w):
  w-w/b/a≤w*(log a+log b):=by
 have h:=one_sub_inv_le_log_of_pos (mul_pos ha hb)
 rw[log_mul ha.ne' hb.ne']at h
 exact le_trans (by simp only[div_eq_mul_inv,mul_inv_rev];exact le_of_eq (by ring):
  w-w/b/a≤w*(1-(a*b)⁻¹)) (mul_le_mul_of_nonneg_left h hw)
lemma k4(hs:p.aK S R)(X:aa V k):
  0≤∑g,p.w g*(log (bx S R X).card+log (bh p X k g)):=by
 let a:=((bx S R X).card:ℝ)
 have ha:0<a:=f9 _ _ _
 have hh (g:Perm V):p.w g-p.w g/bh p X k g/a≤
   p.w g*(log a+log (bh p X k g)):=by
  rcases (p.aN g).eq_or_lt with h|h
  ·simp[←h]
  exact mm _ _ _ ha (nA p X g h k) h.le
 refine le_trans ?_ (sum_le_sum (s:=univ) fun g _=>hh g)
 rw[sum_sub_distrib,p.a6,←sum_div]
 exact sub_nonneg.mpr ((div_le_one ha).mpr (iQ hs X))
def eI(S:Finset (Perm V))(R:ℕ)(X:aa V k):=
 (k:ℝ)*log (Fintype.card V)-log (bx S R X).card
lemma j0(S:Finset (Perm V))(R:ℕ)(X:aa V k):0≤eI S R X:=by
 have h:(bx S R X).card≤(Fintype.card V)^k:=by
  apply(card_le_univ _).trans
  rw[b3]
  exact Nat.descFactorial_le_pow _ _
 have h':=log_le_log (f9 S R X) (Nat.cast_le.mpr h)
 rw[Nat.cast_pow,log_pow]at h'
 exact sub_nonneg.mpr h'
lemma k5(hn:0<(Fintype.card V:ℝ))(hs:p.aK S R)
  (X:aa V k):
  eI S R X≤∑j:Fin k,p.E (cZ p X j):=by
 let a:=log (bx S R X).card
 have ht (g:Perm V):(∑j:Fin k,p.w g*cZ p X j g)=
   p.w g*eI S R X+p.w g*(a+log (bh p X k g)):=by
  rcases (p.aN g).eq_or_lt with h|h
  ·simp[←h]
  rw[←mul_sum,qQ p X g hn h]
  unfold a eI
  ring
 unfold an.E
 rw[sum_comm]
 simp_rw[ht]
 rw[sum_add_distrib,←sum_mul,p.a6,one_mul]
 exact le_add_of_nonneg_right (k4 hs X)
end
end aB
end
section
namespace aB
open Real Finset Equiv br
noncomputable section
variable{I M J:Type}[Fintype I][Fintype M]{w:I→ℝ}{et:ℝ}{fT:I→M→ℝ}
lemma mn(ij:Finset J)(o8:I→M→J)
  (hw:∀i,0≤w i)(ht:∑i,w i=1)
  (hm:∀i,0<w i→∀m,o8 i m∈ij)
  (hb:0<et)(hn:∀i m,0≤fT i m)
  (ha:∀m,∑i,w i*fT i m≤et/2)
  (hd:∀i m r,m≠r→ o8 i m=o8 i r→2*et<fT i m+fT i r):
  Fintype.card M≤2*ij.card:=by
 have h (i:I):w i*((Fintype.card M:ℝ)*et)≤
   w i*((ij.card:ℝ)*et)+∑m,w i*fT i m:=by
  rcases (hw i).eq_or_lt with hi|hi
  ·simp[←hi]
  rw[←mul_sum,←mul_add]
  apply mul_le_mul_of_nonneg_left _ hi.le
  let G:=univ.filter (fun m=>fT i m≤et)
  have hc:G.card≤ ij.card:=by
   refine card_le_card_of_injOn (o8 i) (fun m _=>hm i hi m) ?_
   intro m ay r aF he
   by_contra dn
   exact(hd i m r dn he).not_ge (by
    rw[two_mul]
    exact add_le_add (mem_filter.mp ay).2 (mem_filter.mp aF).2)
  have hk (m:M):et≤(if fT i m≤et then et else 0)+fT i m:=by
   split
   ·exact le_add_of_nonneg_right (hn i m)
   ·rename_i he
    rw[zero_add]
    exact le_of_not_ge he
  have hu:=sum_le_sum (s:=univ) fun m _=>hk m
  rw[sum_add_distrib,←sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]at hu
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb.le) le_rfl)
 have hj:=sum_le_sum (s:=univ) fun i _=>h i
 rw[sum_add_distrib,←sum_mul,←sum_mul,ht,one_mul,one_mul,sum_comm]at hj
 have hz:=sum_le_sum (s:=univ) fun m _=>ha m
 rw[sum_const,card_univ,nsmul_eq_mul]at hz
 have hf:(Fintype.card M:ℝ)*et≤(2*ij.card:ℝ)*et:=by
  linarith only[hj,hz]
 exact_mod_cast le_of_mul_le_mul_right hf hb
variable{V:Type}[Fintype V][DecidableEq V]{b:ℕ}{p:an V}
lemma nB(f:Fin b→Perm V→ℝ)(c t:ℝ)
  (h:∀i,p.E (fun g=>exp (f i g))≤exp t):
  (∑H,da.iP p H*exp (c+∑i,f i (H i)))≤exp (c+b*t):=by
 have he (H:Fin b→Perm V):da.iP p H*exp (c+∑i,f i (H i))=
   exp c*∏i,(p.w (H i)*exp (f i (H i))):=by
  rw[exp_add,Real.exp_sum,prod_mul_distrib,da.iP]
  ring
 simp_rw[he]
 rw[←mul_sum,←Fintype.prod_sum (κ:=fun _:Fin b=>Perm V)
  (fun i g=>p.w g*exp (f i g)),exp_add]
 apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
 refine(prod_le_prod (s:=univ) (fun i _=>sum_nonneg fun g _=>
  mul_nonneg (p.aN g) (exp_pos _).le) (fun i _=>h i)).trans_eq ?_
 rw[prod_const,card_univ,Fintype.card_fin,Real.exp_nat_mul]
lemma o9{S:Perm V→ℝ}{a:ℝ}
  (hn:∀g,0≤S g)(hu:∀g,S g≤1)(ha:a/3≤p.E S):
  p.E (fun g=>exp (-S g))≤exp (-a/10):=by
 have hs (g:Perm V):exp (-S g)≤1-(1/2)*S g:=by
  rw[exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (S g))
   (by linarith only[hu g]:0≤1-(1/2)*S g)
  nlinarith only[hn g,hu g,h]
 have he:p.E (fun g=>exp (-S g))≤p.E (fun g=>1-(1/2)*S g):=
  sum_le_sum fun g _=>mul_le_mul_of_nonneg_left (hs g) (p.aN g)
 rw[an.p7,an.d6,an.nc]at he
 have hz:0≤p.E S:=sum_nonneg fun g _=>mul_nonneg (p.aN g) (hn g)
 linarith only[ha,he,hz,Real.add_one_le_exp (-a/10)]
lemma pa{S:Fin b→Perm V→ℝ}{a:ℝ}
  (hs:1000≤b*a)
  (h:∀i,p.E (fun g=>exp (-S i g))≤exp (-a/10)):
  (∑H,da.iP p H*exp (5-∑i,S i (H i)))≤1/50:=by
 have he:=nB (fun i g=>-S i g) 5 _ h
 simp only[sum_neg_distrib,←sub_eq_add_neg]at he
 refine he.trans ?_
 have ht:(50:ℝ)≤exp (-(5+b*(-a/10))):=by
  linarith only[hs,Real.add_one_le_exp (-(5+b*(-a/10)))]
 rw[exp_neg]at ht
 simpa only[one_div,inv_inv]using
  (one_div_le_one_div_of_le (by norm_num:(0:ℝ)<50) ht)
lemma nC{S:Fin b→Perm V→ℝ}{L n:ℝ}
  (hn:0<n)(hl:L=log n)(hL:100≤L)(hb:100*(b:ℝ)≤L)
  (h:∀i,p.E (fun g=>exp (L*S i g))≤exp 100):
  (∑H,da.iP p H*exp (L*((∑i,S i (H i))-5)))≤(1/50)/n:=by
 have he:=nB (fun i g=>L*S i g) (-(L*5)) _ h
 simp only[←mul_sum]at he
 have hh (H:Fin b→Perm V):L*((∑i,S i (H i))-5)=
   -(L*5)+L*∑i,S i (H i):=by ring
 simp_rw[hh]
 refine he.trans ((le_div_iff₀ hn).mpr ?_)
 rw[show n=exp L by rw[hl,exp_log hn],←exp_add]
 have ht:(50:ℝ)≤exp (-(-(L*5)+b*100+L)):=by
  linarith only[hL,hb,Real.add_one_le_exp (-(-(L*5)+b*100+L))]
 rw[exp_neg]at ht
 simpa only[one_div,inv_inv]using
  (one_div_le_one_div_of_le (by norm_num:(0:ℝ)<50) ht)
end
end aB
namespace aB
open Real Finset Equiv br aq
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{C:Finset (Perm V)}{X:Finset V}{p:an V}{b:ℕ}{α:ℝ}{u:V→V→ℝ}
def pb(u:V→V→ℝ)(r x:V)(g:Perm V):=
 if g x=x then(0:ℝ)else u r (g x)
def sample(u:V→V→ℝ)(a x:V)(c g:Perm V):=
 pb u (c⁻¹ (g a)) x g
structure nD(X:Finset V)(p:an V)(C:Finset (Perm V))(u:V→V→ℝ)(α:ℝ):Prop where
 af:∀c∈C,∀y∈X,c y∈X
 pc:∀a∈X,∀c∈C,p.E (fun g=>exp (-sample u a a c g))≤exp (-α/10)
 nE:∀a∈X,∀x∈X,x≠a→∀c∈C,
  p.E (fun g=>exp (log (Fintype.card V)*sample u a x c g))≤exp 100
abbrev uy (C:Finset (Perm V)) (b:ℕ):=↥C×(Fin b→↥C)
def r5(H:Fin b→Perm V)(m:uy C b)(i:Fin b):Perm V:=
 (m.2 i).val⁻¹*(H i*m.1.val)
def test(u:V→V→ℝ)(H z:Fin b→Perm V)(y x:V):=
 ∑i,pb u (z i y) x (H i)
def lI(X:Finset V)(s:V→ℝ)(a:V):=
 exp (5-s a)+∑x∈X.erase a,exp (log (Fintype.card V)*(s x-5))
def c0(X:Finset V)(u:V→V→ℝ)(H:Fin b→Perm V)(m:uy C b):=
 ∑y∈X,lI X (test u H (r5 H m) y) (m.1.val y)
lemma fU(s:V→ℝ)(a:V):
  0≤lI X s a:=
 add_nonneg (exp_pos _).le (sum_nonneg fun _ _=>(exp_pos _).le)
lemma pd(hL:0≤log (Fintype.card V))(s:V→ℝ)(a d:V)(hd:d∈X)
  (dn:d≠a):1≤lI X s a+lI X s d:=by
 rcases le_total (s d) 5 with h|h
 ·refine le_add_of_nonneg_of_le (fU _ _) ?_
  exact(Real.one_le_exp_iff.mpr (sub_nonneg.mpr h)).trans
   (le_add_of_nonneg_right (sum_nonneg fun _ _=>(exp_pos _).le))
 have H:=Real.one_le_exp_iff.mpr (mul_nonneg hL (sub_nonneg.mpr h))
 refine le_add_of_le_of_nonneg ?_ (fU _ _)
 exact H.trans ((single_le_sum (fun x _=>(exp_pos (log (Fintype.card V)*(s x-5))).le)
  (mem_erase.mpr ⟨dn,hd⟩)).trans (le_add_of_nonneg_left (exp_pos _).le))
lemma pe(h:nD X p C u α)
  (hn:0<(Fintype.card V:ℝ))(hL:100≤log (Fintype.card V))
  (hb:100*(b:ℝ)≤log (Fintype.card V))(ha:1000≤b*α)
  (m:uy C b)(y:V)(hy:y∈X):
  (∑H,da.iP p H*lI X (test u H (r5 H m) y) (m.1.val y))≤1/25:=by
 let a:=m.1.val y
 let S (x:V) (i:Fin b) (g:Perm V):=sample u a x (m.2 i).val g
 have hx:=h.af _ m.1.property y hy
 have ay:=pa (p:=p) (S:=S a) ha fun i=>
  h.pc a hx _ (m.2 i).property
 have aF (x:V) (xf:x∈X.erase a):=nC (p:=p) (S:=S x) hn rfl hL hb
  (fun i=>h.nE a hx x (mem_erase.mp xf).2 (mem_erase.mp xf).1 _ (m.2 i).property)
 unfold lI
 simp only[mul_add,sum_add_distrib,mul_sum]
 rw[sum_comm (s:=univ) (t:=X.erase (m.1.val y))]
 refine(add_le_add ay (sum_le_sum aF)).trans ?_
 rw[sum_const,nsmul_eq_mul]
 have hc:=Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ (X.erase a))
 have hu:=mul_le_mul_of_nonneg_right hc (by positivity:0≤(1/50)/(Fintype.card V:ℝ))
 rw[mul_div_cancel₀ _ hn.ne']at hu
 linarith only[hu]
lemma pg(h:nD X p C u α)
  (hn:0<(Fintype.card V:ℝ))(hL:100≤log (Fintype.card V))
  (hb:100*(b:ℝ)≤log (Fintype.card V))(ha:1000≤b*α)(m:uy C b):
  (∑H,da.iP p H*c0 X u H m)≤(Fintype.card V:ℝ)/5/2:=by
 simp only[c0,mul_sum]
 rw[sum_comm]
 refine(sum_le_sum fun y hy=>pe h hn hL hb ha m y hy).trans ?_
 rw[sum_const,nsmul_eq_mul]
 linarith only[hn,Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ X)]
omit [Fintype V] [DecidableEq V]in
lemma qS(H:Fin b→Perm V)(m r:uy C b)
  (he:r5 H m=r5 H r)(h:m.1.val=r.1.val):m=r:=by
 apply Prod.ext (Subtype.ext h)
 funext i
 apply Subtype.ext
 have hi:=congrFun he i
 unfold r5 at hi
 rw[h]at hi
 exact inv_injective (mul_right_cancel hi)
def r6(X:Finset V)(C:Finset (Perm V)):Prop:=
 ∀a∈C,∀c∈C,a≠c→
  2*((Fintype.card V:ℝ)/5)<((X.filter (fun y=>c y≠a y)).card:ℝ)
lemma qT (h:nD X p C u α)(hL:0≤log (Fintype.card V))
  (uz:r6 X C)(H:Fin b→Perm V)(m r:uy C b)
  (dn:m≠r)(he:r5 H m=r5 H r):
  2*((Fintype.card V:ℝ)/5)<c0 X u H m+c0 X u H r:=by
 refine(uz _ m.1.property _ r.1.property (fun e=>dn (qS H m r he e))).trans_le ?_
 let A:=X.filter (fun y=>r.1.val y≠m.1.val y)
 rw[c0,c0,he,←sum_add_distrib]
 change(A.card:ℝ)≤_
 rw[←mul_one (A.card:ℝ),←nsmul_eq_mul,←sum_const]
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show A⊆X from filter_subset _ X)
  (fun _ _ _=>add_nonneg (fU _ _) (fU _ _)))
 refine sum_le_sum fun y hy=> ?_
 exact pd hL _ _ _ (h.af _ r.1.property y (mem_filter.mp hy).1)
  (mem_filter.mp hy).2
lemma ph(h:nD X p C u α)
  (hn:0<(Fintype.card V:ℝ))(hL:100≤log (Fintype.card V))
  (hb:100*(b:ℝ)≤log (Fintype.card V))(ha:1000≤b*α)
  (uz:r6 X C)(B:Finset (Perm V))
  (hm:∀c∈C,∀d∈C,∀g:Perm V,p.w g≠0→c⁻¹*(g*d)∈B):
  C.card^(b+1)≤2*B.card^b:=by
 let Y:=univ.image (fun z:Fin b→↥B=>fun i=>(z i).val)
 have hc:Y.card≤B.card^b:=by
  refine card_image_le.trans ?_
  rw[card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
 have rA (H:Fin b→Perm V) (hH:0<da.iP p H) (m:uy C b):
   r5 H m∈Y:=by
  have he (i:Fin b):p.w (H i)≠0:=by
   intro e
   exact hH.ne' (prod_eq_zero (mem_univ i) e)
  exact mem_image.mpr ⟨fun i=>⟨r5 H m i,hm _ (m.2 i).property _ m.1.property _ (he i)⟩,
   mem_univ _,rfl⟩
 have ht:=mn Y (r5 (C:=C) (b:=b)) (da.te p)
  (da.oV p b) rA (by positivity:0<(Fintype.card V:ℝ)/5)
  (fun H m=>sum_nonneg fun y _=>fU (X:=X) (test u H (r5 H m) y) (m.1.val y))
  (pg h hn hL hb ha) (qT h (by linarith only[hL]) uz)
 change Fintype.card (↥C×(Fin b→↥C))≤2*Y.card at ht
 rw[Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
  mul_comm C.card,←pow_succ]at ht
 exact ht.trans (Nat.mul_le_mul_left _ hc)
end
end aB
end
end ab
namespace ab
section
namespace aB
open Real Finset Equiv br ai _root_.ab.aC ao.aY
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i:ℕ}{P:aa V i}
lemma fW{g:Perm V}(h:cz P g){x:V}(hx:x∈af P):
  g x∈af P:=by
 refine aI.mpr fun j he=>aI.mp hx j ?_
 exact g.injective (he.trans (h j).symm)
def cN(p:an V)(x y:V):=p.E (fun g=>if g x=y then 1 else 0)
def d0(p:an V)(a x t v:V):=
 p.E (fun g=>if g a=t∧g x=v then 1 else 0)
def cM(p:an V)(a:V):=p.E (fun g=>if g a≠a then 1 else 0)
variable(p:an V)
lemma ik(x y:V):0≤cN p x y:=by
 refine sum_nonneg fun g _=>mul_nonneg (p.aN g) ?_
 change(0:ℝ)≤ if g x=y then 1 else 0
 split<;>norm_num
lemma nF(a x t v:V):0≤d0 p a x t v:=by
 refine sum_nonneg fun g _=>mul_nonneg (p.aN g) ?_
 change(0:ℝ)≤ if g a=t∧g x=v then 1 else 0
 split<;>norm_num
lemma lJ(x:V)(f:V→ℝ):
  (∑t,cN p x t*f t)=p.E (fun g=>f (g x)):=by
 simp only[cN,an.E,sum_mul,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
 rw[sum_comm]
 simp only[sum_ite_eq,mem_univ,↓reduceIte]
lemma lK(x:V):∑t,cN p x t=1:=by
 simpa only[mul_one,an.d6]using lJ p x (fun _=>1)
lemma lL(a x t:V)(U:Finset V)(f:V→ℝ):
  (∑v∈U,d0 p a x t v*f v)=
  p.E (fun g=>if g a=t then(if g x∈U then f (g x)else 0)else 0):=by
 simp only[d0,an.E,sum_mul,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
 rw[sum_comm]
 refine sum_congr rfl fun g _=> ?_
 by_cases h:g a=t
 ·simp[h]
 ·simp[h]
lemma pj(a x t:V)(U:Finset V):
  ∑v∈U,d0 p a x t v≤cN p a t:=by
 refine(sum_le_sum_of_subset_of_nonneg (subset_univ U)
  (fun v _ _=>nF p a x t v)).trans_eq ?_
 simpa only[cN,mem_univ,↓reduceIte,mul_one]using lL p a x t univ (fun _=>1)
variable(W:aW S R P)
lemma dX(b:Perm V)(hb:cz P b)(f:Perm V→ℝ):
  W.ρ.E f=W.ρ.E (fun g=>f (b*g*b⁻¹)):=by
 unfold an.E
 let e:=(Equiv.mulLeft b).trans (Equiv.mulRight b⁻¹)
 refine(Equiv.sum_comp e (fun g=>W.ρ.w g*f g)).symm.trans ?_
 exact sum_congr rfl fun g _=>congrArg (·*f (e g)) (W.symm b hb g)
lemma j1{a b:V}(ha:a∈af P)(hb:b∈af P):
  cz P (swap a b):=
 fun j=>swap_apply_of_ne_of_ne (aI.mp ha j).symm (aI.mp hb j).symm
omit [Fintype V] [DecidableEq V]in
lemma fj{b:Perm V}{a x y z:V}(ha:b a=x)(hy:b y=z)(g:Perm V):
  (b*g*b⁻¹) x=z↔g a=y:=by
 rw[←ha,←hy,Perm.mul_apply,show b⁻¹ (b a)=a from b.symm_apply_apply a,Perm.mul_apply]
 exact b.injective.eq_iff
lemma pk{a b:V}(ha:a∈af P)(hb:b∈af P):
  cM W.ρ a=cM W.ρ b:=by
 rw[cM,cM,dX W (swap a b) (j1 ha hb)]
 have he:swap a b b=a:=swap_apply_right _ _
 simp only[ne_eq,fj he he]
lemma j2{a v r:V}(hv:v∈(af P).erase a)(hr:r∈(af P).erase a):
  cN W.ρ a v=cN W.ρ a r:=by
 obtain⟨wB,hv⟩:=mem_erase.mp hv
 obtain⟨qe,hr⟩:=mem_erase.mp hr
 rw[cN,cN,dX W (swap v r) (j1 hv hr)]
 have he:swap v r r=v:=swap_apply_right _ _
 have ha:swap v r a=a:=swap_apply_of_ne_of_ne wB.symm qe.symm
 simp only[fj ha he]
def il(X:Finset V)(a x t:V):=((X.erase a).erase x).erase t
lemma pl{a x t v r:V}(hv:v∈il (af P) a x t)
  (hr:r∈il (af P) a x t):
  d0 W.ρ a x t v=d0 W.ρ a x t r:=by
 simp only[il,mem_erase]at hv hr
 rw[d0,d0,dX W (swap v r) (j1 hv.2.2.2 hr.2.2.2)]
 have he:swap v r r=v:=swap_apply_right _ _
 have ha:swap v r a=a:=swap_apply_of_ne_of_ne hv.2.2.1.symm hr.2.2.1.symm
 have hx:swap v r x=x:=swap_apply_of_ne_of_ne hv.2.1.symm hr.2.1.symm
 have ht:swap v r t=t:=swap_apply_of_ne_of_ne hv.1.symm hr.1.symm
 simp only[fj ha ht,fj hx he]
lemma iR(f h:Perm V→ℝ)(he:∀g,cz P g→ g.support.card=W.d→f g=h g):
  W.ρ.E f=W.ρ.E h:=by
 refine sum_congr rfl fun g _=> ?_
 by_cases hg:W.ρ.w g=0
 ·simp only[hg,zero_mul]
 rw[he g (W.jU g hg).1 (W.jU g hg).2]
lemma r7{a:V}(ha:a∈af P):
  ((af P).card:ℝ)*cM W.ρ a=W.d:=by
 calc
  _=∑b∈af P,cM W.ρ b:=by
   rw[←nsmul_eq_mul,←sum_const]
   exact sum_congr rfl fun b hb=>pk W ha hb
  _=W.ρ.E (fun g=>∑b∈af P,if g b≠b then(1:ℝ)else 0):=by
   simp only[cM,an.E,mul_sum]
   rw[sum_comm]
  _=W.ρ.E (fun _=>W.d):=by
   refine iR W _ _ fun g hg hd=> ?_
   have hs:(af P).filter (fun b=>g b≠b)=g.support:=by
    ext b
    rw[mem_filter,Perm.mem_support]
    refine⟨And.right,fun h=>⟨aI.mpr ?_,h⟩⟩
    rintro j rfl
    exact h (hg j)
   rw[←sum_filter,hs,sum_const,hd,nsmul_eq_mul,mul_one]
  _=_:=an.d6 _ _
lemma qU{a:V}(ha:a∈af P):
  (∑v∈(af P).erase a,cN W.ρ a v)=cM W.ρ a:=by
 refine Eq.trans (b:=W.ρ.E (fun g=>
  if g a∈(af P).erase a then 1 else 0)) ?_ ?_
 ·simp only[cN,an.E,mul_ite,mul_one,mul_zero]
  rw[sum_comm]
  exact sum_congr rfl fun g _=>by rw[sum_ite_eq]
 ·exact iR W _ _ fun g hg _=>by simp only[mem_erase,fW hg ha,and_true]
lemma pn{a v:V}(ha:a∈af P)(hv:v∈(af P).erase a):
  (((af P).erase a).card:ℝ)*cN W.ρ a v=cM W.ρ a:=by
 rw[←qU W ha,←nsmul_eq_mul,←sum_const]
 exact sum_congr rfl fun _ hr=>j2 W hv hr
lemma nG{a v:V}(hv:v∈(af P).erase a):
  (((af P).erase a).card:ℝ)*cN W.ρ a v≤1:=by
 rw[←nsmul_eq_mul,←sum_const]
 refine(sum_congr rfl (fun _ hr=>j2 W hv hr)).le.trans ?_
 exact(sum_le_sum_of_subset_of_nonneg (subset_univ _)
  (fun _ _ _=>ik _ _ _)).trans_eq (lK _ _)
lemma nH{a x t v:V}(hv:v∈il (af P) a x t):
  ((il (af P) a x t).card:ℝ)*d0 W.ρ a x t v≤cN W.ρ a t:=by
 rw[←nsmul_eq_mul,←sum_const]
 exact(sum_congr rfl (fun _ hr=>pl W hv hr)).le.trans (pj _ _ _ _ _)
lemma po{a:V}(ha:a∈af P)(f:V→ℝ):
  W.ρ.E (fun g=>if g a=a then 0 else f (g a))=
   ∑v∈(af P).erase a,cN W.ρ a v*f v:=by
 calc
  _=W.ρ.E (fun g=>if g a∈(af P).erase a then f (g a)else 0):=by
   refine iR W _ _ fun g hg _=> ?_
   simp only[mem_erase,fW hg ha,and_true,ite_not]
  _=_:=by
   rw[←lJ W.ρ a (fun v=>if v∈(af P).erase a then f v else 0)]
   simp only[mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
lemma nI{a x:V}(f:V→V→ℝ):
  W.ρ.E (fun g=>if g x∈il (af P) a x (g a)then f (g a) (g x)else 0)=
   ∑t,∑v∈il (af P) a x t,d0 W.ρ a x t v*f t v:=by
 simp_rw[lL]
 unfold an.E
 rw[sum_comm (s:=univ) (t:=univ) (f:=fun t g=>
  W.ρ.w g*(if g a=t then(if g x∈il (af P) a x t then f t (g x)else 0)else 0))]
 simp only[mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
lemma nJ{a x:V}{f:V→V→ℝ}(hn:0<(Fintype.card V:ℝ))
  (hX:Fintype.card V+12≤3*(af P).card)
  (hf:∀t v,0≤f t v)
  (hs:∀t,∑v∈af P,f t v≤2*Fintype.card V):
  W.ρ.E (fun g=>if g x∈il (af P) a x (g a)then f (g a) (g x)else 0)≤6:=by
 rw[nI]
 have hh (t:V):(∑v∈il (af P) a x t,d0 W.ρ a x t v*f t v)≤
   cN W.ρ a t*6:=by
  let U:=il (af P) a x t
  have hu:Fintype.card V≤3*U.card:=by
   have he (Y:Finset V) (z:V):Y.card≤(Y.erase z).card+1:=by
    by_cases h:z∈Y
    ·rw[card_erase_of_mem h];omega
    rw[erase_eq_of_notMem h];omega
   have ay:=he (af P) a
   have aF:=he ((af P).erase a) x
   have bz:=he (((af P).erase a).erase x) t
   unfold U il
   omega
  have hp:=ik W.ρ a t
  have he (v:V) (hv:v∈U):
    (Fintype.card V:ℝ)*(d0 W.ρ a x t v*f t v)≤(3*cN W.ρ a t)*f t v:=by
   rw[←mul_assoc]
   apply mul_le_mul_of_nonneg_right _ (hf t v)
   refine(mul_le_mul_of_nonneg_right (by exact_mod_cast hu:(Fintype.card V:ℝ)≤3*U.card)
    (nF _ _ _ _ _)).trans ?_
   rw[mul_assoc]
   exact mul_le_mul_of_nonneg_left (nH W hv) (by norm_num)
  have hb:(∑v∈U,f t v)≤2*Fintype.card V:=
   (sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans
     ((erase_subset _ _).trans (erase_subset _ _))) (fun _ _ _=>hf _ _)).trans (hs t)
  have hg:=sum_le_sum he
  rw[←mul_sum,←mul_sum]at hg
  apply le_of_mul_le_mul_left _ hn
  exact hg.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))
 exact(sum_le_sum (s:=univ) (fun t _=>hh t)).trans_eq
  (by rw[←sum_mul,lK,one_mul])
end
end aB
namespace aB
open Real Finset Equiv br ai _root_.ab.aC ao.aY
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S C:Finset (Perm V)}{R i:ℕ}{P:aa V i}{α:ℝ}{u:V→V→ℝ}
structure qf(P:aa V i)(C:Finset (Perm V))(u:V→V→ℝ)(α:ℝ):Prop where
 nn:∀r y,0≤u r y
 le:∀r y,u r y≤1
 exp:∀r,∑y∈af P,Real.exp (log (Fintype.card V)*u r y)≤2*Fintype.card V
 uA:∀c∈C,α*(af P).card≤∑v∈af P,u (c⁻¹ v) v
variable(W:aW S R P)(w:qf P C u α)(hn:0<(Fintype.card V:ℝ))(hL:100000000≤log (Fintype.card V))(hX:Fintype.card V+12≤3*(af P).card)(mo:20≤α*(af P).card)
omit [DecidableEq V]in
include hn hL in
lemma fX:(Fintype.card V:ℝ)*bg (Fintype.card V)≤1:=by
 rw[bg,←exp_log hn,log_exp,←exp_add,exp_le_one_iff]
 nlinarith only[hL]
omit [DecidableEq V]in
include hL in
lemma lM:2≤bQ (Fintype.card V):=by
 exact_mod_cast(show(2:ℝ)≤(bQ (Fintype.card V):ℝ)from
  le_trans (by linarith only[hL]) (Nat.le_ceil _))
include w in
lemma df(a x:V)(c g:Perm V):
  0≤ sample u a x c g∧sample u a x c g≤1:=by
 unfold sample pb
 split
 ·norm_num
 exact⟨w.nn _ _,w.le _ _⟩
include w in
lemma pq{a:V}(ha:a∈af P){c:Perm V}(hc:c∈C):
  α*(af P).card-1≤2*(af P).card*W.ρ.E (sample u a a c):=by
 let f (v:V):=u (c⁻¹ v) v
 let X:=af P
 have xg:0<(X.card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr ⟨_,ha⟩)
 have xP:1/2≤cM W.ρ a:=by
  apply le_of_mul_le_mul_left _ xg
  rw[r7 W ha]
  have hm:51*(Fintype.card V:ℝ)<100*W.d:=by exact_mod_cast W.rX
  linarith only[hm,Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ X),xg]
 have hs:α*X.card-1≤∑v∈X.erase a,f v:=by
  have he:=add_sum_erase X f ha
  have hu:f a≤1:=w.le _ _
  have hv:α*X.card≤∑v∈X,f v:=w.uA c hc
  linarith only[he,hu,hv]
 change α*X.card-1≤2*X.card*W.ρ.E (fun g=>if g a=a then 0 else f (g a))
 rw[po W ha]
 have hb (v:V) (hv:v∈X.erase a):
   f v≤2*X.card*(cN W.ρ a v*f v):=by
  have hu:=mul_le_mul_of_nonneg_right
   (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (erase_subset a X))) (ik W.ρ a v)
  have he:=pn W ha hv
  have h:1≤2*X.card*cN W.ρ a v:=by
   unfold X at*
   linarith only[xP,hu,he]
  rw[←mul_assoc]
  exact le_mul_of_one_le_left (w.nn _ _) h
 rw[mul_sum]
 exact hs.trans (sum_le_sum hb)
include w hn hL mo in
lemma nK{a:V}(ha:a∈af P){c:Perm V}(hc:c∈C):
  W.κ.E (fun g=>exp (-sample u a a c g))≤exp (-α/10):=by
 have h:=W.oZ {a} (by rw[card_singleton];exact le_trans (by decide) (lM hL))
  (sample u a a c) (fun g h e=>by unfold sample pb;rw[e a (mem_singleton_self _)])
  (fun g=>by
    obtain⟨hn,hu⟩:=df w a a c g
    rw[abs_of_nonneg hn]
    exact hu)
 have ht:=pq W w ha hc
 have hu:=mul_le_mul_of_nonneg_left (neg_le_of_abs_le h)
  (Nat.cast_nonneg (α:=ℝ) (af P).card)
 have he:=(mul_le_mul_of_nonneg_right
  (Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ (af P)))
  (show 0≤bg (Fintype.card V)from(exp_pos _).le)).trans (fX hn hL)
 apply o9 (fun g=>(df w a a c g).1) (fun g=>(df w a a c g).2)
 apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ⟨a,ha⟩))
 linarith only[hu,he,ht,mo]
include w hn hL hX in
lemma nL{a x:V}(ha:a∈af P)(hx:x∈af P)(dn:x≠a)
  (c:Perm V):
  W.ρ.E (fun g=>exp (log (Fintype.card V)*sample u a x c g))≤10:=by
 let n:=(Fintype.card V:ℝ)
 let f (t v:V):=exp (log n*u (c⁻¹ t) v)
 let F (g:Perm V):=exp (log n*sample u a x c g)
 let H (g:Perm V):=if g x∈il (af P) a x (g a)then f (g a) (g x)else 0
 have hH (g:Perm V):0≤H g:=by unfold H;split;exact(exp_pos _).le;exact le_rfl
 have hF (g:Perm V):F g≤n:=by
  refine(exp_le_exp.mpr (mul_le_of_le_one_right
   (by unfold n;linarith only[hL]:0≤log n) (df w a x c g).2)).trans_eq ?_
  exact exp_log hn
 have he (g:Perm V) (hg:cz P g):
   F g≤1+n*(if g x=a then 1 else 0)+H g:=by
  by_cases ht:g x=a
  ·simp only[ht,↓reduceIte,mul_one]
   linarith only[hF g,hH g]
  simp only[ht,↓reduceIte,mul_zero,add_zero]
  by_cases hv:g x=x
  ·have:F g=1:=by simp[F,sample,pb,hv]
   rw[this]
   exact le_add_of_nonneg_right (hH g)
  have hu:g x∈il (af P) a x (g a):=
   mem_erase.mpr ⟨g.injective.ne dn,
    mem_erase.mpr ⟨hv,mem_erase.mpr ⟨ht,fW hg hx⟩⟩⟩
  have:H g=F g:=by simp[H,hu,F,sample,pb,hv,f]
  rw[this]
  exact le_add_of_nonneg_left zero_le_one
 have hr:=nJ W (a:=a) (x:=x) (f:=f) hn hX
  (fun _ _=>(exp_pos _).le) (fun t=>w.exp (c⁻¹ t))
 have hp:=nG W (a:=x) (v:=a) (mem_erase.mpr ⟨dn.symm,ha⟩)
 have hs:n≤3*(((af P).erase x).card:ℝ):=by
  unfold n
  exact_mod_cast(show Fintype.card V≤3*((af P).erase x).card by
   rw[card_erase_of_mem hx];omega)
 have hg:=mul_le_mul_of_nonneg_right hs (ik W.ρ x a)
 change W.ρ.E F≤10
 calc
  _≤W.ρ.E (fun g=>1+n*(if g x=a then 1 else 0)+H g):=by
   refine sum_le_sum fun g _=> ?_
   by_cases hb:W.ρ.w g=0
   ·simp[hb]
   exact mul_le_mul_of_nonneg_left (he g (W.jU g hb).1) (W.ρ.aN g)
  _=1+n*cN W.ρ x a+W.ρ.E H:=by
   rw[cN,←an.nc]
   simp only[an.E,mul_add,sum_add_distrib,mul_one,W.ρ.a6]
  _≤10:=by
   change W.ρ.E H≤6 at hr
   linarith only[hr,hp,hg]
include w hn hL hX in
lemma mq{a x:V}(ha:a∈af P)(hx:x∈af P)(dn:x≠a)
  (c:Perm V):
  W.κ.E (fun g=>exp (log (Fintype.card V)*sample u a x c g))≤exp 100:=by
 let n:=(Fintype.card V:ℝ)
 let F (g:Perm V):=exp (log n*sample u a x c g)
 have he (g:Perm V):F g≤n:=
  (exp_le_exp.mpr (mul_le_of_le_one_right
    (by unfold n;linarith only[hL]:0≤log n) (df w a x c g).2)).trans_eq
    (exp_log hn)
 have hj:({a,x}:Finset V).card≤bQ (Fintype.card V):=by
  apply le_trans _ (lM hL)
  rw[card_insert_of_notMem (by simp[dn.symm]),card_singleton]
 have hh:=W.oZ {a,x} hj (fun g=>n⁻¹*F g) (by
  intro g h e
  simp only[F,sample,pb,e a (by simp),e x (by simp)]) (by
   intro g
   have fE:0<n:=hn
   have hfg:0≤F g:=(exp_pos _).le
   rw[abs_of_nonneg (by positivity),inv_mul_le_iff₀ fE,mul_one]
   exact he g)
 rw[an.nc,an.nc,←mul_sub]at hh
 have hu:=(inv_mul_le_iff₀ hn).mp (le_of_abs_le hh)
 change W.κ.E F≤exp 100
 have hl:W.ρ.E F≤10:=nL W w hn hL hX ha hx dn c
 linarith only[hl,hu,fX hn hL,Real.add_one_le_exp 100]
open aq ao aQ
def dJ(S:Finset (Perm V))(R:ℕ)(P:aa V i):=
 (aD S R).filter (fun g=>ah i g P=P)
lemma bZ{c:Perm V}:
  c∈dJ S R P↔c∈aD S R∧cz P c:=by
 rw[dJ,mem_filter]
 exact and_congr_right fun _=>⟨fun h j=>congrArg (fun X:aa V i=>X j) h,
  fun h=>Function.Embedding.ext h⟩
lemma pr(hs:∀g∈S,g⁻¹∈S)(bW:¬db S (12*R))
  (hc:C⊆dJ S (2*R) P):r6 (af P) C:=by
 intro a ha c wC xQ
 obtain⟨ha,xR⟩:=bZ.mp (hc ha)
 obtain⟨wC,u9⟩:=bZ.mp (hc wC)
 have hq:a⁻¹*c∈aD S (12*R):=
  a7 (by omega:2*(2*R)≤12*R) (cJ hs wC ha)
 have hn:a⁻¹*c≠1:=fun h=>xQ (inv_mul_eq_one.mp h)
 have hd:51*Fintype.card V<100*(a⁻¹*c).support.card:=
  lt_of_not_ge fun h=>bW ⟨_,hq,hn,h⟩
 have he:(a⁻¹*c).support=(af P).filter (fun y=>c y≠a y):=by
  ext y
  have ht:(a⁻¹*c) y=y↔c y=a y:=a.symm_apply_eq
  rw[Perm.mem_support,mem_filter,ne_eq,ht]
  refine⟨fun h=>⟨aI.mpr ?_,h⟩,And.right⟩
  rintro j rfl
  exact h ((u9 j).trans (xR j).symm)
 rw[←he]
 have h:51*(Fintype.card V:ℝ)<100*(a⁻¹*c).support.card:=by exact_mod_cast hd
 linarith only[h,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
include W w hn hL hX mo in
lemma nM(hs:∀g∈S,g⁻¹∈S)(bW:¬db S (12*R))
  (hc:C⊆dJ S (2*R) P){b:ℕ}(hb:100*(b:ℝ)≤log (Fintype.card V))
  (ha:1000≤b*α):
  C.card^(b+1)≤2*(dJ S (8*R) P).card^b:=by
 have ht:nD (af P) W.κ C u α:=
  ⟨fun c h _=>fW (bZ.mp (hc h)).2,
    fun _ h _ h'=>nK W w hn hL mo h h',
    fun _ h _ h' dn c _=>mq W w hn hL hX h h' dn c⟩
 refine ph ht hn (by linarith only[hL]) hb ha (pr hs bW hc) _ ?_
 intro c h d hd g hg
 obtain⟨h,u9⟩:=bZ.mp (hc h)
 obtain⟨hd,xS⟩:=bZ.mp (hc hd)
 refine bZ.mpr ⟨a7 (by omega:2*R+(4*R+2*R)≤8*R)
  (aq.b7 (aq.fb hs h) (aq.b7 (W.qK g hg) hd)),?_⟩
 intro j
 change c.symm (g (d (P j)))=P j
 rw[xS,(W.a1 g hg).1,c.symm_apply_eq]
 exact(u9 j).symm
end
end aB
end
section
namespace aB
open Real Finset Equiv br ai
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V](p:an V)(q:Finset V)(g:Perm V)
def eR(q:Finset V)(a b:Perm V):=∀x∈q,a x=b x
instance(q:Finset V)(a b:Perm V):Decidable (eR q a b):=by
 unfold eR
 infer_instance
def eD:=∑b,if eR q g b then p.w b else 0
lemma ip(hg:0<p.w g):0<eD p q g:=by
 have H (b:Perm V) (_:b∈(univ:Finset (Perm V))):
   (0:ℝ)≤ if eR q g b then p.w b else 0:=by split;exact p.aN b;exact le_rfl
 have he:eR q g g:=fun _ _=>rfl
 exact lt_of_lt_of_le (by simpa only[he,↓reduceIte]using hg)
  (single_le_sum H (mem_univ g))
def cA:an V where
 w b:=if 0<eD p q g then
   (if eR q g b then p.w b else 0)/eD p q g
  else if b=g then 1 else 0
 aN b:=by
  split
  ·rename_i hp
   apply div_nonneg _ hp.le
   split;exact p.aN b;exact le_rfl
  ·split<;>norm_num
 a6:=by
  by_cases h:0<eD p q g
  ·simp only[h,↓reduceIte,←sum_div]
   exact div_self h.ne'
  ·simp[h]
lemma gH(b:Perm V)(hb:(cA p q g).w b≠0):eR q g b:=by
 by_contra h
 have hn:b≠g:=fun e=>h (by subst b;exact fun _ _=>rfl)
 simp[cA,h,hn]at hb
lemma k6(b:Perm V):
  p.w g*(cA p q g).w b=p.w b*(cA p q b).w g:=by
 have hr:eR q b g↔eR q g b:=
  ⟨fun a x hx=>(a x hx).symm,fun a x hx=>(a x hx).symm⟩
 by_cases h:eR q g b
 ·have he:eD p q g=eD p q b:=by
   have hi (u:Perm V):eR q g u↔eR q b u:=
    ⟨fun a x hx=>(h x hx).symm.trans (a x hx),fun a x hx=>(h x hx).trans (a x hx)⟩
   simp only[eD,hi]
  by_cases ht:0<eD p q b
  ·simp only[cA,he,ht,h,hr,↓reduceIte]
   ring
  have hg:=(p.aN g).eq_or_lt.resolve_right (fun e=>ht (he▸ip p q g e))
  have hb:=(p.aN b).eq_or_lt.resolve_right (fun e=>ht (ip p q b e))
  simp[←hg,←hb]
 have ay:(cA p q g).w b=0:=by
  by_contra e;exact h (gH p q g b e)
 have aF:(cA p q b).w g=0:=by
  by_contra e;exact h (hr.mp (gH p q b g e))
 rw[ay,aF,mul_zero,mul_zero]
lemma r8(f:Perm V→ℝ):
  p.E f=p.E (fun a=>(cA p q a).E f):=by
 unfold an.E
 simp only[mul_sum,←mul_assoc]
 rw[sum_comm (f:=fun a b=>p.w a*(cA p q a).w b*f b)]
 refine sum_congr rfl fun b _=> ?_
 calc
  _=∑a,p.w b*(cA p q b).w a*f b:=by
   rw[←sum_mul,←mul_sum,an.a6,mul_one]
  _=_:=sum_congr rfl fun a _=>by rw[k6 p q b a]
def dq(x y:V):=∑b,if b x=y then(cA p q g).w b else 0
lemma mr(x y:V):0≤dq p q g x y:=
 sum_nonneg fun b _=>by split;exact(cA p q g).aN b;exact le_rfl
lemma mv(x:V):∑y,dq p q g x y=1:=by
 unfold dq
 rw[sum_comm]
 simpa only[sum_ite_eq,mem_univ,↓reduceIte]using(cA p q g).a6
lemma uB(x y:V):dq p q g x y≤1:=
 (single_le_sum (fun z _=>mr p q g x z) (mem_univ y)).trans_eq (mv p q g x)
lemma ie(x:V)(f:V→ℝ):
  (∑y,dq p q g x y*f y)=(cA p q g).E (fun b=>f (b x)):=by
 simp only[dq,sum_mul,ite_mul,zero_mul]
 rw[sum_comm]
 simp only[sum_ite_eq,mem_univ,↓reduceIte]
 rfl
end
end aB
end
section
namespace aB
open Finset Equiv br ai
noncomputable section
structure ps (V:Type)[Fintype V][DecidableEq V]where
 d:Finset V→Finset V→ℝ
 nn:∀y q,0≤d y q
 one:∀y,∑q,d y q=1
 f8:∀y q,d y q≠0→y⊆q
variable{V:Type}[Fintype V][DecidableEq V]{k:ℕ}(μ σ:an V)(D:ps V)
lemma mw(f g:Perm V→ℝ)(he:∀u,μ.w u≠0→f u=g u):
  μ.E f=μ.E g:=by
 refine sum_congr rfl fun u _=> ?_
 by_cases hu:μ.w u=0
 ·simp only[hu,zero_mul]
 rw[he u hu]
def s3(X:aa V k)(j:Fin k):=
 (univ.filter fun i:Fin k=>i.val<j.val).image X
omit [Fintype V]in
lemma tl(X:aa V k)(j i:Fin k)(h:i.val<j.val):X i∈s3 X j:=
 mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
omit [Fintype V]in
lemma r9(X:aa V k)(j:Fin k):X j∉s3 X j:=by
 intro h
 obtain⟨i,hi,he⟩:=mem_image.mp h
 obtain rfl:=X.injective he
 exact lt_irrefl _ (mem_filter.mp hi).2
variable(X:aa V k)(j:Fin k)(F:Perm V→V→ℝ)(hf:∀a b,g7 X j.val a b→F a=F b)
end
end aB
end
section
namespace aB
open Real Finset Equiv br ai
noncomputable section
variable{V I J:Type}[Fintype V][DecidableEq V][Fintype I][Fintype J]{k:ℕ}
abbrev dQ (V:Type) [Fintype V] [DecidableEq V] (k:ℕ):=
 (Fintype.card (aa V k):ℝ)
omit [DecidableEq V]in
lemma tn{n:ℝ}{p:V→ℝ}(hn:1<n)(hp:∀x,0≤p x)
  (ht:∑x,p x=1):fF n p≤log n:=by
 have hu (x:V):p x≤1:=(single_le_sum (fun z _=>hp z) (mem_univ x)).trans_eq ht
 refine(sum_le_sum (s:=univ) fun x _=>
  mul_le_mul_of_nonneg_left (lE hn (hp x) (hu x)) (hp x)).trans_eq ?_
 rw[←sum_mul,ht,one_mul]
variable{ν:an V}{j:Fin k}{a:ℝ}(hn:1<(Fintype.card V:ℝ))
end
end aB
end
end ab
namespace ab
section
namespace ao.cp
open aY Equiv Finset br ai _root_.ab.aC
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i:ℕ}{P:aa V i}
def N(P:aa V i):ℝ:=(af P).card
def aV(w:aW S R P):=N P/w.d
lemma gm(w:aW S R P):
  0<(w.d:ℝ)∧(w.d:ℝ)≤N P∧N P≤2*(w.d:ℝ)∧1≤aV w∧aV w≤2:=by
 have hm:=w.rX
 have hn:(af P).card≤Fintype.card V:=card_le_univ _
 have hd:0<(w.d:ℝ):=Nat.cast_pos.mpr (by omega)
 have hu:N P≤2*(w.d:ℝ):=by
  unfold N
  exact_mod_cast(show(af P).card≤2*w.d by omega)
 have hl:(w.d:ℝ)≤N P:=by
  obtain⟨g,_,hg⟩:=exists_ne_zero_of_sum_ne_zero (w.ρ.a6.trans_ne one_ne_zero)
  obtain⟨jF,eo⟩:=w.jU g hg
  rw[←eo]
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro x hx
  exact aI.mpr (fun j he=>Perm.mem_support.mp hx (by rw[he,jF j]))
 exact⟨hd,hl,hu,(one_le_div hd).mpr hl,(div_le_iff₀ hd).mpr hu⟩
namespace a9
lemma sa(A:a9 V)(w:aW S R P):
  ∑z∈af P,(A.push z z).val w.ρ=(N P-w.d)*A.val w.ρ:=by
 unfold val an.E
 rw[sum_comm,mul_sum]
 refine sum_congr rfl fun g _=> ?_
 by_cases hg:w.ρ.w g=0
 ·simp[hg]
 obtain⟨jF,eo⟩:=w.jU g hg
 have jO:g.support⊆af P:=by
  intro x hx
  apply aI.mpr
  intro j he
  subst x
  exact Perm.mem_support.mp hx (jF j)
 have hx:((af P).filter fun z=>g z=z)=af P\g.support:=by
  ext z
  simp
 have p3:=card_le_card jO
 simp only[push,mul_ite,mul_zero,←sum_filter,hx,sum_const,nsmul_eq_mul,
  card_sdiff_of_subset jO,N]
 rw[Nat.cast_sub p3,eo]
lemma qV(A:a9 V)(w:aW S R P){x:V}
  (hx:x∈af P)(qa:x∉A.a4):
  |N P*(A.push x x).val w.ρ-(N P-w.d)*A.val w.ρ| ≤
   A.a4.card*A.val w.ρ:=by
 let f y:=(A.push y y).val w.ρ
 have p3 (y:V):f y≤A.val w.ρ:=
  (single_le_sum (fun z _=>(A.push y z).b4 w.ρ) (mem_univ y)).trans_eq (A.mg w.ρ y)
 have h (y) (hy:y∈af P):
   |f x-f y| ≤ if y∈A.a4 then A.val w.ρ else 0:=by
  split
  ·have xT:0≤f x:=(A.push x x).b4 _
   have xU:0≤f y:=(A.push y y).b4 _
   exact abs_le.mpr ⟨by linarith only[xT,p3 y],by linarith only[xU,p3 x]⟩
  ·rename_i dn
   rw[show f y=f x from A.tg w hx hy qa dn,sub_self,abs_zero]
 have hb:=(abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
 rw[sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul]at hb
 rw[←A.sa w]
 exact hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
  (fun _ hv=>(mem_filter.mp hv).2))) (A.b4 _))
lemma j3(A:a9 V)(w:aW S R P)(hA:A.a4.card+2≤bQ (Fintype.card V))
  (x y:V):
  |(A.push x y).val w.κ-(A.push x y).val w.ρ| ≤bg (Fintype.card V):=by
 apply np
 exact(card_insert_le x _).trans ((Nat.succ_le_succ (card_insert_le y _)).trans hA)
def rC (A:a9 V)(w:aW S R P)(x:V)(U:Finset V):=
 ∑y∈U,(A.push x y).val w.κ
lemma qW(A:a9 V)(w:aW S R P){x:V}
  (hx:x∈af P)(qa:x∉A.a4)(hA:A.a4.card+2≤bQ (Fintype.card V))
  (hn:2*((A.a4.card:ℝ)+1)≤N P)(U:Finset V)(hu:x∉U):
  A.rC w x U≤U.card*(2*A.val w.κ/N P+2*bg (Fintype.card V)):=by
 have bC:0<N P:=by linarith only[hn,Nat.cast_nonneg (α:=ℝ) A.a4.card]
 have hh:=(abs_le.mp (A.np w (by omega))).1
 refine le_trans ?_ (show(∑_y∈U,(2*A.val w.κ/N P+2*bg (Fintype.card V)))=
   U.card*(2*A.val w.κ/N P+2*bg (Fintype.card V)) by rw[sum_const,nsmul_eq_mul]).le
 refine sum_le_sum fun y hy=> ?_
 have hz:=A.wm w hx qa (fun he=>hu (he.symm▸hy))
 have fE:=(A.push x y).b4 w.ρ
 change(N P-(A.a4.card:ℝ)-1)*(A.push x y).val w.ρ≤A.val w.ρ at hz
 have hb:(A.push x y).val w.ρ≤2*A.val w.κ/N P+bg (Fintype.card V):=by
  rw[←sub_le_iff_le_add,le_div_iff₀ bC]
  have he:=mul_le_mul_of_nonneg_right hn (show 0≤bg (Fintype.card V)from(Real.exp_pos _).le)
  linarith only[hz,mul_le_mul_of_nonneg_right hn fE,hh,he,
   mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.a4.card)
    (show 0≤bg (Fintype.card V)from(Real.exp_pos _).le)]
 linarith only[hb,(abs_le.mp (A.j3 w hA x y)).2]
lemma wD(A:a9 V)(w:aW S R P){x:V}
  (hx:x∈af P)(qa:x∉A.a4)(hA:A.a4.card+2≤bQ (Fintype.card V))
  (hn:2*((A.a4.card:ℝ)+1)≤N P):
  |N P*(A.val w.κ-(A.push x x).val w.κ)-w.d*A.val w.κ| ≤
   A.a4.card*A.val w.κ+3*N P*bg (Fintype.card V):=by
 obtain⟨hd,u7,_⟩:=gm w
 obtain⟨ay,aF⟩:=abs_le.mp (A.np w (by omega))
 obtain⟨bz,dz⟩:=abs_le.mp (A.j3 w hA x x)
 obtain⟨mi,uC⟩:=abs_le.mp (A.qV w hx qa)
 have he:0≤bg (Fintype.card V):=(Real.exp_pos _).le
 have xh:0≤N P-w.d:=sub_nonneg.mpr u7
 have xi:0≤N P:=hd.le.trans u7
 apply abs_le.mpr
 constructor<;>linarith only[mi,uC,mul_le_mul_of_nonneg_left ay xh,
  mul_le_mul_of_nonneg_left aF xh,mul_le_mul_of_nonneg_left bz xi,
  mul_le_mul_of_nonneg_left dz xi,mul_le_mul_of_nonneg_left ay
   (Nat.cast_nonneg (α:=ℝ) A.a4.card),mul_le_mul_of_nonneg_right hn he,mul_nonneg hd.le he,he]
lemma wE(A:a9 V)(w:aW S R P){x:V}
  (hx:x∈af P)(qa:x∉A.a4)
  (U:Finset V)(hu:x∈U)(jO:U⊆af P)
  {L u:ℝ}(hL:10^16≤L)(he:L=Real.log (Fintype.card V))
  (hn:100*L≤N P)(pv:u*N P=100*L)
  (ha:(A.a4.card:ℝ)≤4*L)(hU:(U.card:ℝ)≤2*L):
  let e:=bg (Fintype.card V)
  let Z:=A.val w.κ
  |aV w*A.rC w x (af P\U)-Z| ≤u*Z+20*N P*e∧
  ∀Y:Finset V,x∉Y→(Y.card:ℝ)≤2*L→aV w*A.rC w x Y≤u*Z+20*N P*e:=by
 intro e Z
 have tZ:0<N P:=by linarith only[hL,hn]
 have hl:0<L:=by linarith only[hL]
 have rK:0≤e:=(Real.exp_pos _).le
 have hz:0≤Z:=A.b4 _
 have dn:0≤N P*e:=mul_nonneg tZ.le rK
 obtain⟨hd,_,_,hs,tp⟩:=gm w
 have hw:A.a4.card+2≤bQ (Fintype.card V):=by
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw[Nat.cast_add,Nat.cast_ofNat,←he]
  linarith only[ha,hL]
 have bC:2*((A.a4.card:ℝ)+1)≤N P:=by linarith only[hn,ha,hL]
 have hp:0≤aV w:=zero_le_one.trans hs
 have oD:0≤u:=(pos_of_mul_pos_left (show 0<u*N P by linarith only[pv,hl]) tZ.le).le
 have hb (Y:Finset V) (hy:x∉Y) (nm:(Y.card:ℝ)≤2*L):
   aV w*A.rC w x Y≤u*Z/2+10*N P*e:=by
  have h0:=A.qW w hx qa hw bC Y hy
  have h:aV w*A.rC w x Y≤2*(2*L*(2*Z/N P+2*e)):=
   mul_le_mul tp (h0.trans (mul_le_mul_of_nonneg_right nm (by positivity)))
    (sum_nonneg fun _ _=>(A.push x _).b4 _) (by norm_num)
  have h1:2*L*(2*Z/N P)≤u*Z/4:=by
   rw[←mul_div_assoc,div_le_iff₀ tZ]
   linarith only[congrArg (fun z=>z*Z) pv,mul_nonneg hl.le hz]
  linarith only[h,h1,mul_le_mul_of_nonneg_right hn rK,dn]
 refine⟨?_,fun Y hy nm=>(hb Y hy nm).trans
  (by linarith only[dn,mul_nonneg oD hz])⟩
 have hm:=A.wD w hx qa hw bC
 have wF:aV w=N P/w.d:=rfl
 let b:=(A.push x x).val w.κ
 have ay: |aV w*(Z-b)-Z| ≤u*Z/2+10*N P*e:=by
  apply(mul_le_mul_iff_left₀ tZ).mp
  have hh:(aV w*(Z-b)-Z)*N P=aV w*(N P*(Z-b)-w.d*Z):=by
   rw[wF];field_simp
  rw[←show∀t, |t*N P| = |t| *N P from fun t=>by rw[abs_mul,abs_of_pos tZ],
   hh,abs_mul,abs_of_nonneg hp]
  have ui:=(mul_le_mul tp hm (abs_nonneg _) (by norm_num))
  change aV w* |N P*(Z-b)-w.d*Z| ≤2*((A.a4.card:ℝ)*Z+3*N P*e)at ui
  refine ui.trans ?_
  have rH:=congrArg (fun t=>t*Z) pv
  have h2:=mul_le_mul_of_nonneg_right (by linarith only[hL,hn]:1≤N P) dn
  linarith only[rH,h2,mul_le_mul_of_nonneg_right ha hz,mul_nonneg hl.le hz,dn]
 have aF:=hb (U.erase x) (notMem_erase _ _) ((Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans hU)
 have eP:A.rC w x (af P\U)+(A.rC w x (U.erase x)+b)=Z:=by
  unfold rC
  rw[sum_erase_add _ _ hu,sum_sdiff jO]
  exact A.nq w.κ (fun g hg=>(w.a1 g hg).1) hx
 have bz:=congrArg (aV w*·) eP
 have dz:0≤A.rC w x (U.erase x):=sum_nonneg fun y _=>(A.push x y).b4 _
 apply abs_le.mpr
 constructor<;>linarith only[bz,aF,(abs_le.mp ay).1,(abs_le.mp ay).2,mul_nonneg hp dz,
  mul_nonneg oD hz,dn]
end a9
end
end ao.cp
end
section
namespace ao.cp.bA
open aY Equiv Finset br ai _root_.ab.aC gF
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i:ℕ}{P:aa V i}
def fk(b:b9 V):=(univ:Finset gG).toList.map b
lemma j4{α:Type}{n:ℕ}(b:Bool×Fin n→α):
  ((univ:Finset (Bool×Fin n)).toList.map b).length=2*n:=by
 rw[List.length_map,length_toList,card_univ,Fintype.card_prod,Fintype.card_bool,
  Fintype.card_fin]
omit [Fintype V] [DecidableEq V]in
lemma length(b:b9 V):(fk b).length=100000:=j4 b
omit [Fintype V] [DecidableEq V]in
lemma nN(b:b9 V)(k:gG):b k∈fk b:=
 List.mem_map.mpr ⟨k,mem_toList.mpr (mem_univ _),rfl⟩
def wt(p:an V)(b:b9 V):=∏k,p.w (b k)
lemma sb(p:an V)(x:V)(b:b9 V):
  jY p (a5 x) (a5 x) b=wt p b:=by
 simp[jY,a5,d7,a9.eC,a9.nil,wt]
lemma j5(p:an V):∑b,wt p b=1:=by
 have he:=Fintype.prod_sum (κ:=fun _:gG=>Perm V) (fun _=>p.w)
 simpa only[wt,p.a6,prod_const_one]using he.symm
lemma vv(p:an V)(b:b9 V):0≤wt p b:=
 prod_nonneg (fun _ _=>p.aN _)
lemma tq(X:Finset V)(a:ℝ)(b:b9 V)(r:ℕ)(B:bA V)
  (hx:B.x∈X)(y:V)(hy:dq X a b r B y≠0):
  y∈X∧(fe (fk b)).r B.x y:=by
 induction r generalizing B with
 | zero=>
  have he:B.x=y:=by
   by_contra h
   simp[dq,cv,h]at hy
  rw[←he]
  exact⟨hx,(fe (fk b)).refl B.x⟩
 | succ r ih=>
  rw[dq,cv]at hy
  obtain⟨j,_,hj⟩:=exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hy).2
  obtain⟨z,hz,rz⟩:=exists_ne_zero_of_sum_ne_zero hj
  split at rz
  ·rename_i he
   obtain⟨ay,aF⟩:=ih (B.next j z) (mem_sdiff.mp hz).1 rz
   have h:=td (nN b (B.phase,j)) B.x
   rw[he]at h
   exact⟨ay,(fe (fk b)).trans h aF⟩
  exact False.elim (rz rfl)
lemma wG{ι:Type}[Fintype ι](p F:ι→ℝ)(M:ℝ)
  (hn:∀i,0≤p i)(ht:∑i,p i=1)(hu:∑i,p i*F i≤M):
  ∃i,0<p i∧F i≤M:=by
 by_contra! hf
 have hp:∑b,p b*M<∑b,p b*F b:=by
  obtain⟨b,kH,hb⟩:=exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  have he:=(hn b).lt_of_ne hb.symm
  refine sum_lt_sum ?_ ⟨b,kH,mul_lt_mul_of_pos_left (hf b he) he⟩
  intro z _
  rcases (hn z).eq_or_lt with hz|hz
  ·rw[←hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hf z hz).le hz.le
 rw[←sum_mul,ht,one_mul]at hp
 exact hp.not_ge hu
end
end ao.cp.bA
end
section
namespace ao.cp.bA
open aY Equiv Finset br ai _root_.ab.aC
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i:ℕ}{P:aa V i}
def aS(w:aW S R P):ℝ:=aV w/50000
lemma c1(w:aW S R P):0≤aS w:=
 div_nonneg (zero_le_one.trans (gm w).2.2.2.1) (by norm_num)
def cw(c:du (Fintype.card V) (N P))(B:bA V):=
 B.Ok (af P) (2*c.L)
def ga(x:V)(U:Finset V):ℝ:=if x∈U then 2/50000 else 0
lemma gI(w:aW S R P)(c:du (Fintype.card V) (N P))
  (A B:bA V)(ha:cw c A)(hb:cw c B)(j:ep)
  (Y:Finset V)(hy:B.x∉Y)(nm:(Y.card:ℝ)≤2*c.L):
  let Z:=bh w.κ A B
  let E:=20*N P*bg (Fintype.card V)
  let F:=fun y=>bh w.κ A (B.next j y)
  let v3:=aV w*∑y∈af P\B.cD,F y
  let eT:=aV w*∑y∈Y,F y
  v3≤2*Z∧eT≤2*Z∧(B.x∉(A.a4 (B.phase,j)).a4→
   |v3-Z| ≤c.u*Z+E∧eT≤c.u*Z+E):=by
 intro Z E F v3 eT
 let T:=A.d7 B (B.phase,j)
 obtain⟨a,v5,t6,hz,se⟩:=qO w.κ A B j
 have he (D:Finset V):aV w*∑y∈D,F y=a*(aV w*T.rC w B.x D):=by
  have hh (y):F y=a*((T.push B.x y).val w.κ):=se y
  simp only[hh,a9.rC,←mul_sum,mul_left_comm (aV w) a]
 have ht (D:Finset V):aV w*∑y∈D,F y≤2*Z:=by
  have p3:T.rC w B.x D≤T.val w.κ:=
   (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _=>(T.push _ _).b4 _)).trans_eq
     (T.mg _ _)
  rw[he,show Z=a*T.val w.κ from hz,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (gm w).2.2.2.2 p3
   (sum_nonneg (fun _ _=>(T.push _ _).b4 _)) (by norm_num)) v5
 refine⟨ht _,ht _,fun uD=> ?_⟩
 have eV:(T.a4.card:ℝ)≤4*c.L:=by
  have h:=(card_union_le (A.a4 (B.phase,j)).a4 (B.a4 (B.phase,j)).a4).trans
   (Nat.add_le_add (card_le_card (ha.er _)) (card_le_card (hb.er _)))
  refine(Nat.cast_le.mpr h).trans ?_
  rw[Nat.cast_add]
  linarith only[ha.t3,hb.t3]
 have hx:B.x∉T.a4:=fun hh=>(mem_union.mp hh).elim uD (hb.cA j)
 obtain⟨ay,aF⟩:=T.wE w (hb.f8 hb.sZ) hx B.cD hb.sZ hb.f8
  c.a8 c.uw c.dQ c.ux eV hb.t3
 have wH:0≤E:=mul_nonneg (mul_nonneg (by norm_num)
  ((gm w).1.le.trans (gm w).2.1)) (Real.exp_pos _).le
 have bz:=mul_le_of_le_one_left wH t6
 unfold v3 eT
 rw[he,he,show Z=a*T.val w.κ from hz,←mul_sub,abs_mul,abs_of_nonneg v5]
 constructor
 ·refine(mul_le_mul_of_nonneg_left ay v5).trans ?_
  change a*(c.u*T.val w.κ+E)≤_
  linarith only[bz]
 ·refine(mul_le_mul_of_nonneg_left (aF Y hy nm) v5).trans ?_
  change a*(c.u*T.val w.κ+E)≤_
  linarith only[bz]
lemma lN(w:aW S R P)(c:du (Fintype.card V) (N P))
  (D:Finset V)(hd:D⊆af P)(r:ℕ):
  let E:=20*N P*bg (Fintype.card V)
  let t:=c.cF
  let a:=aV w
  E+a*t r*D.card≤c.u*t (r+1):=by
 intro E t a
 have hn:(D.card:ℝ)≤N P:=Nat.cast_le.mpr (card_le_card hd)
 have p3:a*t r*D.card≤2*(t r)*N P:=
  mul_le_mul (mul_le_mul_of_nonneg_right (gm w).2.2.2.2 (c.de r))
   hn (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (c.de _))
 have h:=c.wz r
 change E+2*N P*t r≤c.u*t (r+1)at h
 linarith only[h,p3]
lemma iS (w : aW S R P) (c : du (Fintype.card V) (N P))
  (A B:bA V)(ha:cw c A)(hb:cw c B)
  (U:Finset V)(hu:∀k,(A.a4 k).a4⊆U)
  (r:ℕ)(Y:Finset V)(hy:Y⊆af P)(nm:B.x∉Y)
  (b:ℝ)(hc:(b=0∧(Y.card:ℝ)≤2*c.L)∨
    (b=1∧Y=af P\B.cD)):
  let Z:=bh w.κ A B
  let t:=c.cF
  let F:=fun j y=>bh w.κ A (B.next j y)
  aS w*(∑j:ep,∑y∈Y,(F j y+t r))≤
   (b+c.u+ga B.x U)*(Z+t (r+1)):=by
 intro Z t F
 let E:=20*N P*bg (Fintype.card V)
 let M:=Z+t (r+1)
 have hz:0≤Z:=ic _ _ _
 have ht:0≤t (r+1):=c.de _
 have hm:0≤M:=add_nonneg hz ht
 have h0:0≤b:=by rcases hc with h|h<;>linarith only[h.1]
 have wH:0≤E:=mul_nonneg (mul_nonneg (by norm_num)
  ((gm w).1.le.trans (gm w).2.1)) (Real.exp_pos _).le
 let v7 j:=aV w*(∑y∈Y,(F j y+t r))
 have he:=lN w c Y hy r
 change E+aV w*t r*Y.card≤c.u*t (r+1)at he
 obtain⟨k,hk⟩:=ha.uv B.phase B.x
 let d (j:ep):ℝ:=if j=k then if B.x∈U then 2*M else 0 else 0
 have wI (j : ep) : v7 j ≤ (b+c.u)*M + d j := by
  have ay:v7 j=aV w*(∑y∈Y,F j y)+aV w*t r*Y.card:=by
   unfold v7
   rw[sum_add_distrib,sum_const,nsmul_eq_mul]
   ring
  have hr:aV w*(∑y∈Y,F j y)≤(b+c.u)*Z+E+d j:=by
   have hh:(b+c.u)*Z≥0:=mul_nonneg (add_nonneg h0 c.qd.le) hz
   have tZ:0≤d j:=by unfold d;split_ifs<;>linarith only[hm]
   have ui:aV w*(∑y∈Y,F j y)≤2*Z∧
          (B.x∉(A.a4 (B.phase,j)).a4→
            aV w*(∑y∈Y,F j y)≤(b+c.u)*Z+E):=by
    rcases hc with⟨rfl,nk⟩ | ⟨rfl,rfl⟩
    ·obtain⟨_,aF,bz⟩:=gI w c A B ha hb j Y nm nk
     exact⟨aF,fun hf=>by rw[zero_add];exact(bz hf).2⟩
    obtain⟨ay,_,bz⟩:=gI w c A B ha hb j ∅ (by simp)
          (by simp;linarith only[c.a8])
    refine⟨ay,fun hf=> ?_⟩
    have h:=(abs_le.mp (bz hf).1).2
    change aV w*(∑y∈af P\B.cD,F j y)-Z≤c.u*Z+E at h
    linarith only[h]
   by_cases hf:B.x∈(A.a4 (B.phase,j)).a4
   ·have hd:d j=2*M:=by simp[d,hk _ hf,hu _ hf]
    unfold M at hd
    linarith only[hd,ht,hh,ui.1,wH]
   exact(ui.2 hf).trans (le_add_of_nonneg_right tZ)
  unfold M
  linarith only[ay,hr,he,mul_nonneg h0 ht]
 have eP:=sum_le_sum (s:=univ) (fun j _=>wI j)
 unfold v7 d at eP
 rw[←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
  sum_ite_eq',if_pos (mem_univ k)]at eP
 rw[Nat.cast_ofNat]at eP
 unfold aS
 change _≤(b+c.u+ga B.x U)*M
 unfold ga
 split<;>rename_i wJ<;>simp only[wJ,↓reduceIte]at eP<;>linarith only[eP]
lemma uE(w:aW S R P)(c:du (Fintype.card V) (N P))
  (x:V)(hx:x∈af P)(B:bA V)(hb:cw c B)(r:ℕ):
  let Z:=bh w.κ (a5 x) B
  let t:=c.cF
  (1-c.u)*(Z-t (r+1))≤aS w*∑j:ep,∑y∈af P\B.cD,
    (bh w.κ (a5 x) (B.next j y)-t r):=by
 intro Z t
 let Y:=af P\B.cD
 let F j y:=bh w.κ (a5 x) (B.next j y)
 let E:=20*N P*bg (Fintype.card V)
 have ha:cw c (a5 x):=qb hx (by linarith only[c.a8])
 have he:=lN w c Y sdiff_subset r
 change E+aV w*t r*Y.card≤c.u*t (r+1)at he
 have u7 (j:ep):
   (1-c.u)*(Z-t (r+1))≤aV w*∑y∈Y,(F j y-t r):=by
  have h:=(gI w c (a5 x) B ha hb j ∅ (by simp)
   (by rw[card_empty,Nat.cast_zero];linarith only[c.a8])).2.2 (by simp[a5,a9.nil])
  have ay:=(abs_le.mp h.1).1
  change -(c.u*Z+E)≤aV w*(∑y∈Y,F j y)-Z at ay
  have aF:2*c.u*t (r+1)≤t (r+1):=by
   linarith only[mul_le_mul_of_nonneg_right c.tj (c.de (r+1)),c.de (r+1)]
  rw[sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only[ay,aF,he]
 have eP:=sum_le_sum (s:=univ) (fun j _=>u7 j)
 rw[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum]at eP
 unfold aS
 change _≤aV w/50000*∑j,∑y∈Y,(F j y-t r)
 linarith only[eP]
lemma sf(w:aW S R P)(c:du (Fintype.card V) (N P))
  (A B:bA V)(ha:cw c A)(hb:cw c B)
  (r:ℕ)(hr:r≤c.r):
  let Z:=bh w.κ A B
  let t:=c.cF
  aS w*(∑j,∑y∈af P\B.cD,
   (c.a r+(if y∈A.cD then c.b r else 0))*(bh w.κ A (B.next j y)+t r))≤
   (c.a (r+1)+(if B.x∈A.cD then c.b (r+1)else 0))*(Z+t (r+1)):=by
 intro Z t
 let U:=af P\B.cD
 let Y:=U.filter (fun y=>y∈A.cD)
 let M:=Z+t (r+1)
 let F j y:=bh w.κ A (B.next j y)+t r
 let d:=ga B.x A.cD
 have hm:0≤M:=add_nonneg (ic _ _ _) (c.de _)
 have hU:U⊆af P:=sdiff_subset
 have hx:B.x∉U:=fun h=>(mem_sdiff.mp h).2 hb.sZ
 have ay:aS w*(∑j,∑y∈U,F j y)≤(1+c.u+d)*M:=
  iS w c A B ha hb _ ha.er r U hU hx 1 (Or.inr ⟨rfl,rfl⟩)
 have hy:Y⊆U:=filter_subset _ _
 have nm:Y⊆A.cD:=fun _ h=>(mem_filter.mp h).2
 have aF:aS w*(∑j,∑y∈Y,F j y)≤(0+c.u+d)*M:=
  iS w c A B ha hb _ ha.er r Y (hy.trans hU) (fun h=>hx (hy h)) 0
   (Or.inl ⟨rfl,(Nat.cast_le.mpr (card_le_card nm)).trans ha.t3⟩)
 have eP:
   (∑j,∑y∈U,(c.a r+(if y∈A.cD then c.b r else 0))*F j y)=
   c.a r*(∑j,∑y∈U,F j y)+c.b r*(∑j,∑y∈Y,F j y):=by
  unfold Y
  simp only[add_mul,ite_mul,zero_mul,sum_add_distrib,←sum_filter,←mul_sum]
 rw[eP]
 obtain⟨hp,hq,_⟩:=c.b4 r
 have p3:c.a r*(1+c.u+d)+c.b r*(0+c.u+d)≤
   c.a (r+1)+(if B.x∈A.cD then c.b (r+1)else 0):=by
  obtain⟨bz,dz,_⟩:=c.es r hr
  unfold d ga
  split<;>linarith only[bz,dz]
 change _≤_*M
 exact le_trans (by linarith only[mul_le_mul_of_nonneg_left ay (zero_le_one.trans hp),
  mul_le_mul_of_nonneg_left aF hq]) (mul_le_mul_of_nonneg_right p3 hm)
end
end ao.cp.bA
end
section
namespace aB
open Real ao
noncomputable section
def iT:ℝ:=1/1000000000000
variable{L T η α A B C D M:ℝ}{i b:ℕ}
lemma contradiction(hL:100000000≤L)
  (ha:0<α)(v8:1000000≤α*L)
  (ht:4*(b:ℝ)+8≤T-i)(hg:4*b*iT*η*T≤T-i)
  (hA:0<A)(hB:0<B)(hC:0<C)(hD:0<D)(hM:0<M)
  (hT:log B=T*L)(hI:log M≤ i*L)
  (bW:D<B^(1+iT*η))
  (uF:α*B≤M*C)(vw:C^(b+1)≤2*A^b)(uG:M*A≤D):
  False:=by
 have hl:0<L:=by linarith only[hL]
 have ay:-L≤log α:=by
  have hi:1/α≤L:=(div_le_iff₀ ha).mpr (by linarith only[v8])
  have hk:=log_le_sub_one_of_pos (by positivity:0<1/α)
  rw[one_div,log_inv]at hk
  rw[one_div]at hi
  linarith only[hi,hk]
 have aF:=log_le_log (mul_pos ha hB) uF
 rw[log_mul ha.ne' hB.ne',log_mul hM.ne' hC.ne',hT]at aF
 have bz:=log_le_log (pow_pos hC (b+1)) vw
 rw[log_pow,log_mul (by norm_num) (pow_pos hA b).ne',log_pow,Nat.cast_succ]at bz
 have dz:=log_le_log (mul_pos hM hA) uG
 rw[log_mul hM.ne' hA.ne']at dz
 rw[rpow_def_of_pos hB,hT]at bW
 have mi:=(log_lt_iff_lt_exp hD).mpr bW
 have hb:0≤(b:ℝ):=Nat.cast_nonneg _
 have hh:=mul_le_mul_of_nonneg_left (dz.trans mi.le) hb
 have hc:=mul_le_mul_of_nonneg_left (le_trans (add_le_add ay le_rfl) aF)
  (add_nonneg hb zero_le_one)
 linarith only[bz,hI,hh,hc,hL,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2),
  mul_le_mul_of_nonneg_right ht hl.le,mul_le_mul_of_nonneg_right hg hl.le,
  mul_nonneg hb hl.le]
end
end aB
end
end ab
end
section
namespace ab
namespace Br
open Finset Real Equiv aq br ai ao.bd aH
open scoped Pointwise
lemma dK{V:Type*}[Fintype V][DecidableEq V](S:Finset (Perm V))(W:ℕ):
  aD S W=(insert 1 S)^W:=by
 ext g
 rw[c6]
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
lemma qX{V:Type*}[Fintype V]{D:ℕ}(g:Perm V)(x y:Fin D↪V):
  ah D g x=y↔∀i,g (x i)=y i:=
 ⟨fun h i=>by rw[←h];rfl,fun h=>by ext i;exact h i⟩
lemma qg{V:Type*}[Fintype V][DecidableEq V]{D:ℕ}(w:Perm V→ℝ)
  (x y:Fin D↪V):(∑g,if ah D g x=y then w g else 0)=
    ∑g,if∀i,g (x i)=y i then w g else 0:=
 Finset.sum_congr rfl fun g _=>by simp only[qX]
lemma c8{V:Type*}[Fintype V][DecidableEq V]{D:ℕ}(w:Perm V→ℝ):
  en.e4 D w↔∀x:Fin D↪V,∑y:Fin D↪V,
   |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fintype.card (Fin D ↪ V)| ≤
     2*exp (-10*D):=by
 unfold en.e4
 refine forall_congr' fun x=> ?_
 simp only[qg,one_div]
 rw[div_le_iff₀ two_pos,mul_comm (exp _)]
lemma qY{V:Type*}[Fintype V][DecidableEq V](S:Finset (Perm V))(W D:ℕ):
  aH.lC S W D↔∃w:Perm V→ℝ,
   (∀g,0≤w g∧w g⁻¹=w g∧(w g≠0→ g∈(insert 1 S)^W))∧∑g,w g=1∧
   ∀x:Fin D↪V,∑y:Fin D↪V,
    |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fintype.card (Fin D ↪ V)| ≤
      2*exp (-10*D):=by
 constructor
 ·rintro⟨p,h1,h2,h3⟩
  exact⟨p.w,fun g=>⟨p.aN g,h2 g,fun h=>dK S W▸h1 g h⟩,p.a6,
   (c8 _).mp h3⟩
 ·rintro⟨w,h1,h2,h3⟩
  exact⟨⟨w,fun g=>(h1 g).1,h2⟩,fun g h=>dK S W▸(h1 g).2.2 h,
   fun g=>(h1 g).2.1,(c8 _).mpr h3⟩
lemma qZ{V:Type}[Fintype V][DecidableEq V](S:Finset (Perm V))(W:ℕ):
  ao.db S W↔
   ∃g∈(insert 1 S)^W,g≠1∧100*#g.support≤51*Fintype.card V:=by
 rw[←dK];rfl
lemma iq{V:Type*}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{W:ℕ}{a:ℝ}
  (h:0<log (Fintype.card V)):
  a≤ax S W↔a*log (Fintype.card V)≤log #((insert 1 S)^W):=by
 rw[←dK,ax,le_div_iff₀ h]
end Br
end ab
end
section
namespace ab
section
namespace ao.cp.bA
open aY Equiv Finset br ai _root_.ab.aC
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i:ℕ}{P:aa V i}{A B:bA V}{c:du (Fintype.card V) (N P)}{j:ℕ}
def mx(c:du (Fintype.card V) (N P))(B:bA V)(j:ℕ):=
 B.Ok (af P) (2*c.L-j)
lemma j6{x:V}(hx:x∈af P)(c:du (Fintype.card V) (N P)):
  mx c (a5 x) c.r:=qb hx (by linarith only[c.t3])
lemma mx.cw(h:mx c B j):bA.cw c B:=
 ⟨h.sZ,h.f8,h.t3.trans (sub_le_self _ (Nat.cast_nonneg _)),h.er,h.cA,h.uv⟩
lemma mx.step(h:mx c B (j+1))(k:ep){y:V}
  (hy:y∈af P\B.cD):mx c (B.next k y) j:=by
 have hh:=h.next k hy
 rwa[Nat.cast_succ,show 2*c.L-((j:ℝ)+1)+1=2*c.L-j by ring]at hh
def ir(w:aW S R P)(A B:bA V)
  (j:ℕ)(f:b9 V→V→ℝ):=
 rB w.κ (af P) (aS w) A B j f
def fl(c:du (Fintype.card V) (N P))(x z:V):ℝ:=
 1+if z=x then c.ig else 0
lemma uH (w : aW S R P) (ha : cw c A) {y : V} (hy : y ∈ A.cD)
  (hb:mx c B j)(hj:j≤c.r):
  ir w A B j (fun _=>fl c y)≤
   (c.a j+(if B.x∈A.cD then c.b j else 0))*(bh w.κ A B+c.cF j):=by
 induction j generalizing B with
 | zero=>
  rw[ir,nv]
  have hm:=ic w.κ A B
  have hv:fl c y B.x≤c.a 0+(if B.x∈A.cD then c.b 0 else 0):=by
   by_cases he:B.x=y
   ·rw[fl,if_pos he,if_pos (show B.x∈A.cD from he.symm▸hy),
          du.b,pow_zero]
    linarith only[(c.b4 0).1]
   rw[fl,if_neg he,add_zero]
   split
   ·linarith only[(c.b4 0).1,(c.b4 0).2.1]
   ·linarith only[(c.b4 0).1]
  have hp:0≤fl c y B.x:=by unfold fl;split<;>linarith only[c.a5]
  rw[mul_comm (bh _ _ _)]
  exact mul_le_mul hv (le_add_of_nonneg_right (c.de _)) hm (hp.trans hv)
 | succ j ih=>
  rw[ir,jZ]
  refine le_trans ?_ (sf w c A B ha hb.cw j (by omega))
  apply mul_le_mul_of_nonneg_left _ (c1 w)
  refine sum_le_sum fun k _=>sum_le_sum fun z hz=> ?_
  exact ih (hb.step k hz) (by omega)
lemma nO (w : aW S R P) {x : V} (hx : x ∈ af P)
  (hb:mx c B j)(hj:j≤c.r)(f:b9 V→V→ℝ){K:ℝ}(hk:0≤K)
  (sg:∀B:bA V,cw c B→ir w (a5 x) B 0 f≤
    K*(bh w.κ (a5 x) B+c.cF c.r)):
  ir w (a5 x) B j f≤K*c.up j*(bh w.κ (a5 x) B+c.cF (c.r+j)):=by
 induction j generalizing B with
 | zero=>simpa[du.up]using sg B hb.cw
 | succ j ih=>
  let M:=bh w.κ (a5 x) B+c.cF (c.r+j.succ)
  have hm:0≤M:=add_nonneg (ic _ _ _) (c.de _)
  have ha:=(j6 hx c).cw
  have dr:=iS w c (a5 x) B ha hb.cw ∅
   (by intro k;simp[a5,a9.nil]) (c.r+j) (af P\B.cD) sdiff_subset
   (fun h=>(mem_sdiff.mp h).2 hb.sZ) 1 (Or.inr ⟨rfl,rfl⟩)
  rw[ga,if_neg (notMem_empty _),add_zero]at dr
  let F k z:=bh w.κ (a5 x) (B.next k z)+c.cF (c.r+j)
  change aS w*(∑k,∑z∈af P\B.cD,F k z)≤(1+c.u)*M at dr
  rw[ir,jZ]
  calc
   _≤aS w*∑k,∑z∈af P\B.cD,K*c.up j*F k z:=by
    apply mul_le_mul_of_nonneg_left _ (c1 w)
    exact sum_le_sum fun k _=>sum_le_sum fun z hz=>ih (hb.step k hz) (by omega)
   _=K*c.up j*(aS w*∑k,∑z∈af P\B.cD,F k z):=by
    simp only[←mul_sum]
    ring
   _≤K*c.up j*((1+c.u)*M):=mul_le_mul_of_nonneg_left dr
    (mul_nonneg hk (c.b4 j).2.2)
   _≤_:=by
    have h:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (c.es j (by omega)).2.2.1 hk) hm
    change _≤K*c.up (j+1)*M
    linarith only[h]
lemma nP (w : aW S R P) {x : V} (hx : x ∈ af P)
  (hb:mx c B j)(hj:j≤c.r):
  c.cR j*(bh w.κ (a5 x) B-c.cF (c.r+j))≤
   ir w (a5 x) B j (fun _ _=>1):=by
 induction j generalizing B with
 | zero=>
  rw[ir,nv,mul_one,du.cR,Nat.cast_zero,zero_mul,sub_zero,one_mul]
  exact sub_le_self _ (c.de _)
 | succ j ih=>
  let M:=bh w.κ (a5 x) B-c.cF (c.r+j.succ)
  have dr:=uE w c x hx B hb.cw (c.r+j)
  let F k z:=bh w.κ (a5 x) (B.next k z)-c.cF (c.r+j)
  change(1-c.u)*M≤aS w*∑k,∑z∈af P\B.cD,F k z at dr
  have fE:0≤c.cR j:=by linarith only[(c.ml j (by omega)).2.2]
  rw[ir,jZ]
  by_cases hm:0≤M
  ·calc
    _≤(1-c.u)*c.cR j*M:=mul_le_mul_of_nonneg_right
          (c.es j (by omega)).2.2.2 hm
    _≤c.cR j*(aS w*∑k,∑z∈af P\B.cD,F k z):=by
          linarith only[mul_le_mul_of_nonneg_left dr fE]
    _=aS w*∑k,∑z∈af P\B.cD,c.cR j*F k z:=by
          simp only[←mul_sum]
          ring
    _≤_:=by
          apply mul_le_mul_of_nonneg_left _ (c1 w)
          exact sum_le_sum fun k _=>sum_le_sum fun z hz=>ih (hb.step k hz) (by omega)
  have ht (l:ℕ) (C:bA V) (b:b9 V):
    0≤cv (af P) (aS w) b (fun _=>1) l C:=by
   induction l generalizing C with
   | zero=>exact zero_le_one
   | succ l h=>
    rw[cv]
    refine mul_nonneg (c1 w) (sum_nonneg fun _ _=>sum_nonneg fun _ _=> ?_)
    split
    ·exact h _
    exact le_rfl
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos
   (by linarith only[(c.ml (j+1) hj).2.2]) (le_of_not_ge hm))
   (mul_nonneg (c1 w) (sum_nonneg fun _ _=>sum_nonneg fun _ _=>
     sum_nonneg fun b _=>mul_nonneg (qc _ _ _ b) (ht _ _ _)))
end
end ao.cp.bA
end
section
namespace aB
open Real Finset Equiv br ai aq
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{k:ℕ}(μ σ:an V)(j:Fin k)
def vx(a:ℝ):=
 (∑X,μ.E (fun b=>fF (Fintype.card V) (dq μ (s3 X j) b (X j))))≤
   dQ V k*(a*log (Fintype.card V))
end
end aB
end
section
namespace aB
open Real Equiv ai Finset br aq aj
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{m i:ℕ}
def uI (V : Type) [Fintype V] [DecidableEq V] {i m : ℕ}
  (hi:i≤ m)(hm:m≤Fintype.card V):ps V where
 d Y q:=if Y.card=i then
    (if q.card=m∧Y⊆q then 1/((Fintype.card V-i).choose (m-i):ℝ)else 0)
  else if Y=q then 1 else 0
 nn _ _:=by split_ifs<;>positivity
 one Y := by
  by_cases hy:Y.card=i
  ·have he:(univ.filter fun q:Finset V=>q.card=m∧Y⊆q)=
         ((univ:Finset V).powersetCard m).filter (fun q=>Y⊆q):=by
        ext q
        simp only[mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
   have hp:0<((Fintype.card V-i).choose (m-i):ℝ):=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
   simp only[hy,↓reduceIte]
   rw[←sum_filter,he,sum_const,nsmul_eq_mul,cE.dV hi
        (⟨Y,hy⟩:aR V i),mul_div_cancel₀ _ hp.ne']
  ·simp[hy]
 f8 Y q h:=by
  by_cases e:Y⊆q
  ·exact e
  have he:Y≠q:=fun h=>e h.subset
  simp[e,he]at h
variable(hi:i≤ m)(hm:m≤Fintype.card V)(D:ps V)(σ:an V)(F:Finset V→V→V→ℝ)
variable(μ:an V)
end
end aB
end
section
namespace aB
open Real Finset Equiv br ai _root_.ab.aC aq cO dW
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{p:an V}{S:Finset (Perm V)}{R i:ℕ}{P:aa V i}{α:ℝ}
lemma nQ{q:Finset V}{g b:Perm V}(hg:p.w g≠0)
  (hb:eR q g b):cA p q g=cA p q b:=by
 have he (u:Perm V):eR q g u↔eR q b u:=
  ⟨fun h x hx=>(hb x hx).symm.trans (h x hx),fun h x hx=>(hb x hx).trans (h x hx)⟩
 have ht:eD p q g=eD p q b:=by simp only[eD,he]
 have hp:0<eD p q g:=ip p q g (lt_of_le_of_ne (p.aN g) hg.symm)
 apply an.ext
 intro u
 simp only[cA,←ht,hp,he,↓reduceIte]
def ca(P:aa V i):=univ.image P
def ba(p:an V)(P:aa V i)(g:Perm V)(x y:V):=
 mf (Fintype.card V) (dq p (ca P) g x y)/log (Fintype.card V)
def nR(p:an V)(P:aa V i)(g:Perm V):=
 ∑x∈af P,ba p P g x (g x)
def dR(p:an V)(P:aa V i):=
 ∑x∈af P,p.E (fun g=>fF (Fintype.card V) (dq p (ca P) g x))
variable(hn:1<(Fintype.card V:ℝ))
include hn in
lemma fm(p:an V)(P:aa V i)(g:Perm V)(x y:V):
  0≤ba p P g x y∧ba p P g x y≤1:=by
 have hl:=log_pos hn
 exact⟨div_nonneg (k1 _ _) hl.le,
  (div_le_one hl).mpr (lE hn (mr _ _ _ _ _) (uB _ _ _ _ _))⟩
include hn in
lemma pw(p:an V)(P:aa V i)(g:Perm V)(x:V):
  ∑y,exp (log (Fintype.card V)*ba p P g x y)≤2*(Fintype.card V:ℝ):=by
 let n:=(Fintype.card V:ℝ)
 have he (y:V):exp (log (Fintype.card V)*ba p P g x y)≤
   1+n*dq p (ca P) g x y:=by
  let a:=n*dq p (ca P) g x y
  have ha:=mul_nonneg (zero_lt_one.trans hn).le (mr p (ca P) g x y)
  unfold ba
  rw[mul_div_cancel₀ _ (log_pos hn).ne']
  change exp (max 0 (log a))≤1+a
  rcases le_total (log a) 0 with h|h
  ·rw[max_eq_left h,exp_zero];exact le_add_of_nonneg_right ha
  ·rw[max_eq_right h]
   rcases ha.eq_or_lt with e|e
   ·change 0=a at e
    rw[←e,log_zero,exp_zero,add_zero]
   ·rw[exp_log e];exact le_add_of_nonneg_left zero_le_one
 refine(sum_le_sum (s:=univ) fun y _=>he y).trans_eq ?_
 unfold n
 rw[sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,mv,mul_one,two_mul]
lemma fy(p:an V)(P:aa V i)(x:V):
  p.E (fun g=>ba p P g x (g x))=
   p.E (fun g=>fF (Fintype.card V) (dq p (ca P) g x))/log (Fintype.card V):=by
 let L:=log (Fintype.card V)
 have he (g:Perm V) (hg:p.w g≠0):
   (cA p (ca P) g).E (fun b=>ba p P b x (b x))=
   fF (Fintype.card V) (dq p (ca P) g x)/L:=by
  calc
   _=(cA p (ca P) g).E (fun b=>ba p P g x (b x)):=by
    apply mw
    intro b hb
    unfold ba dq
    rw[nQ hg (gH p (ca P) g b hb)]
   _=_:=by
    rw[←ie p (ca P) g x (ba p P g x)]
    simp only[fF,xd,ba,L,←mul_div_assoc,←sum_div]
 rw[r8 p (ca P)]
 refine(mw p _ _ he).trans ?_
 simp only[an.E,←mul_div_assoc,←sum_div,L]
lemma k7(p:an V)(P:aa V i):
  p.E (nR p P)=dR p P/log (Fintype.card V):=by
 unfold nR an.E
 simp only[mul_sum]
 rw[sum_comm]
 unfold dR
 rw[sum_div]
 exact sum_congr rfl fun x _=>fy p P x
lemma my(S:Finset (Perm V))(R:ℕ)(f:Perm V→ℝ):
  (bE S R).E f=((aD S R).card:ℝ)⁻¹*∑g∈aD S R,f g:=by
 simp only[an.E,bE,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
include hn in
lemma nS (mo : 0 ≤ α) (hN : 0 < ((af P).card:ℝ)) (H : 2*α*log (Fintype.card V)*(af P).card <
   dR (bE S R) P):
  α*(aD S R).card≤
   (((aD S R).filter fun g=>α*(af P).card≤nR (bE S R) P g).card:ℝ):=by
 let A:=aD S R
 let f:=nR (bE S R) P
 let N:=((af P).card:ℝ)
 have ay:2*α*N<(bE S R).E f:=by
  unfold f
  rw[k7,lt_div_iff₀ (log_pos hn)]
  unfold N
  linarith only[H]
 rw[my]at ay
 have hp:0<((aD S R).card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr ⟨_,aq.bU _ _⟩)
 have aF:=(lt_inv_mul_iff₀ hp).mp ay
 have hh (g : Perm V) : f g ≤ α*N + (if α*N ≤ f g then N else 0) := by
  split
  ·have hu:f g≤N:=
    (sum_le_sum (s:=af P) fun x _=>
          (fm hn (bE S R) P g x (g x)).2).trans_eq
            (by rw[sum_const,nsmul_eq_mul,mul_one])
   exact hu.trans (le_add_of_nonneg_left (by positivity))
  ·rename_i h
   rw[add_zero]
   exact le_of_not_ge h
 have ht:=sum_le_sum (s:=A) fun g _=>hh g
 rw[sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]at ht
 change α*A.card≤((A.filter (fun g=>α*N≤f g)).card:ℝ)
 apply le_of_mul_le_mul_right _ (show 0<N from hN)
 unfold A at*
 linarith only[ht,aF]
lemma px(H:Finset (Perm V))(hs:H⊆aD S R)(hh:α*(aD S R).card≤H.card)
  (P:aa V i)(mo:0<α):
  ∃b∈H,∃F:Finset (Perm V),F⊆H∧
   (∀g∈F,ah i g P=ah i b P)∧
   α*(aD S R).card≤(bx S R P).card*(F.card:ℝ):=by
 let Y:=bx S R P
 let f (g:Perm V):=ah i g P
 let G (y:aa V i):=H.filter (fun g=>f g=y)
 have hY:Y.Nonempty:=⟨_,mem_image.mpr ⟨_,aq.bU S R,rfl⟩⟩
 obtain⟨z,hz,wK⟩:=exists_max_image Y (fun y=>(G y).card) hY
 have he:∑y∈Y,(G y).card=H.card:=by
  unfold G
  rw[sum_card_fiberwise_eq_card_filter H Y f,filter_eq_self.mpr]
  exact fun g hg=>mem_image.mpr ⟨g,hs hg,rfl⟩
 have hb:H.card≤Y.card*(G z).card:=by
  rw[←he,←smul_eq_mul,←sum_const]
  exact sum_le_sum wK
 have ht:α*(aD S R).card≤(Y.card:ℝ)*(G z).card:=hh.trans (by exact_mod_cast hb)
 have hp:0<(aD S R).card:=card_pos.mpr ⟨_,aq.bU _ _⟩
 have hn:0<(G z).card:=by
  have h:=lt_of_lt_of_le (mul_pos mo (Nat.cast_pos.mpr hp)) ht
  exact Nat.cast_pos.mp (pos_of_mul_pos_right h (Nat.cast_nonneg _))
 obtain⟨b,kH⟩:=card_pos.mp hn
 exact⟨b,(mem_filter.mp kH).1,G z,filter_subset _ _,fun g hg=>
  (mem_filter.mp hg).2.trans (mem_filter.mp kH).2.symm,ht⟩
end
end aB
namespace aB
open Real Finset Equiv br ai _root_.ab.aC
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{k i m:ℕ}
def first(X:aa V k)(j:Fin k):aa V j.val:=
 (Fin.castLEEmb j.isLt.le).trans X
omit [Fintype V]in
lemma gb(X:aa V k)(j:Fin k):
  univ.image (first X j)=s3 X j:=by
 ext x
 simp only[s3,mem_image,mem_filter,mem_univ,true_and]
 constructor
 ·rintro⟨i,rfl⟩
  exact⟨Fin.castLE j.isLt.le i,i.isLt,rfl⟩
 ·rintro⟨i,h,rfl⟩
  exact⟨⟨i.val,h⟩,rfl⟩
lemma j7(hk:k≤Fintype.card V):0<dQ V k:=by
 have h:Nonempty (aa V k):=Function.Embedding.nonempty_of_card_le
  (by rw[Fintype.card_fin];exact hk)
 exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)
def av(f:aa V k→ℝ):=(dQ V k)⁻¹*∑X,f X
lemma qh(X:aa V k)(f:aa V k→ℝ):
  (an.bf V).E (fun g=>f (ah k g X))=av f:=by
 rw[an.gD,←mul_sum]
 rfl
lemma py(b:Perm V)(f:Perm V→ℝ):
  (an.bf V).E (fun g=>f (g*b))=(an.bf V).E f:=by
 simp only[an.E,an.bf,aA,←mul_sum]
 exact congrArg (_*·) (Equiv.sum_comp (Equiv.mulRight b) f)
lemma ts (X:aa V k)(j:Fin k)(x:V)(hx:x∈af (first X j))
  (f:aa V j.val→V→ℝ):
  (an.bf V).E (fun g=>f (ah _ g (first X j)) (g x))=
    av (fun Y=>f (first Y j) (Y j)):=by
 have se:X j∈af (first X j):=by
  rw[af,gb,mem_compl]
  exact r9 _ _
 let b:=swap (X j) x
 rw[←qh X,←py b (fun g=>f (first (ah k g X) j) (ah k g X j))]
 apply mw
 intro g _
 have He:ah j.val (g*b) (first X j)=ah j.val g (first X j):=by
  refine Function.Embedding.ext fun i=> ?_
  change g (b (first X j i))=g _
  rw[show b (first X j i)=first X j i from swap_apply_of_ne_of_ne
   (aI.mp se i).symm (aI.mp hx i).symm]
  rfl
 change _=f (ah j.val (g*b) (first X j)) (g (b (X j)))
 rw[He,show b (X j)=x from swap_apply_left _ _]
lemma mz(P:aa V i)(g:Perm V):
  af (ah _ g P)=(af P).image g:=by
 ext x
 rw[mem_image,aI]
 constructor
 ·intro hx
  refine⟨g.symm x,aI.mpr ?_,g.apply_symm_apply _⟩
  intro j he
  exact hx j (show x=g (P j)from g.symm_apply_eq.mp he)
 ·rintro⟨y,hy,rfl⟩ j he
  exact aI.mp hy j (g.injective he)
lemma tu(hk:k≤Fintype.card V)(j:Fin k)(f:aa V j.val→V→ℝ):
  ((Fintype.card V-j.val:ℕ):ℝ) * av (fun X => f (first X j) (X j)) =
    av (fun P=>∑x∈af P,f P x):=by
 obtain⟨X⟩:Nonempty (aa V k):=Function.Embedding.nonempty_of_card_le
  (by rw[Fintype.card_fin];exact hk)
 let P:=first X j
 have he:(af P).card=Fintype.card V-j.val:=by
  rw[←Fintype.card_coe,aC.card]
 rw[←he,←nsmul_eq_mul,←sum_const,←qh P]
 refine Eq.trans (sum_congr rfl fun x hx=>(ts X j x hx f).symm) ?_
 have hm (g:Perm V):
   (∑x∈af (ah j.val g P),f (ah j.val g P) x)=
   ∑x∈af P,f (ah j.val g P) (g x):=by
  rw[mz,sum_image]
  exact fun _ _ _ _ h=>g.injective h
 simp only[hm,an.E,mul_sum]
 rw[sum_comm]
end
end aB
end
end ab
namespace ab
section
namespace ao.cp.bA
open aY Equiv Finset br ai _root_.ab.aC
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i:ℕ}{P:aa V i}
lemma cG(w:aW S R P)(c:du (Fintype.card V) (N P))
  (x:V)(hx:x∈af P):
  ∑b:b9 V,wt w.κ b*
   cZ c.ig (dq (af P) (aS w) b c.r (a5 x))≤1/200:=by
 let F (b:b9 V) (y:V):=cv (af P) (aS w) b (fl c y) c.r (a5 x)
 have hp:=j6 hx c
 let K:=c.a c.r+c.b c.r
 have hk:0≤K:=add_nonneg (zero_le_one.trans (c.b4 _).1) (c.b4 _).2.1
 have sg (A:bA V) (ha:cw c A):
   ir w (a5 x) A 0 F≤K*(bh w.κ (a5 x) A+c.cF c.r):=by
  have ht:=uH w ha ha.sZ hp le_rfl
  have he:bh w.κ A (a5 x)=bh w.κ (a5 x) A:=
   sum_congr rfl fun b _=>lH _ _ _ _
  rw[he]at ht
  rw[ir]
  unfold F fl
  rw[eC]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_
   (add_nonneg (ic _ _ _) (c.de _)))
  split
  ·exact le_rfl
  exact add_le_add le_rfl (c.b4 _).2.1
 have aF:=nO w hx hp le_rfl F hk sg
 have ay:=nP w hx hp le_rfl
 rw[o5,←two_mul]at ay aF
 have hu:=aF.trans c.nx.1
 have hl:=c.nx.2.trans ay
 have he:
   (∑b:b9 V,wt w.κ b*
     cZ c.ig (dq (af P) (aS w) b c.r (a5 x)))=
   ir w (a5 x) (a5 x) c.r F -
    2*ir w (a5 x) (a5 x) c.r (fun _ _=>1)+1:=by
  unfold ir F fl
  rw[o6,rB,mul_sum,←sum_sub_distrib]
  conv_rhs=>arg 2;rw[←j5 w.κ]
  rw[←sum_add_distrib]
  refine sum_congr rfl fun b _=> ?_
  rw[cZ,ie,sb,a6]
  ring
 rw[he]
 linarith only[hu,hl]
end
end ao.cp.bA
end
end ab
namespace ab
section
namespace aB
open Real Finset Equiv br ai _root_.ab.aC aq cO dW ao ao.aY
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i:ℕ}{P:aa V i}{α η T:ℝ}
lemma q0{c:Perm V}(hf:cz P c):
  (af P).image c=af P:=
 eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h=>fW hf h)
  (card_image_of_injective _ c.injective).symm.le
lemma iU(hn:1<(Fintype.card V:ℝ))(hs:∀g∈S,g⁻¹∈S)
  (mo:0<α)(hN:0<((af P).card:ℝ))
  (H:2*α*log (Fintype.card V)*(af P).card<dR (bE S R) P):
  ∃C:Finset (Perm V),C⊆dJ S (2*R) P∧
   α*(aD S R).card≤(bx S R P).card*(C.card:ℝ)∧
   ∃u:V→V→ℝ,qf P C u α:=by
 let p:=bE S R
 let A:=(aD S R).filter (fun g=>α*(af P).card≤nR p P g)
 obtain⟨b,hb,F,hF,hP,hM⟩:=px A (filter_subset _ _)
  (nS hn mo.le hN H) P mo
 have kH:=(mem_filter.mp hb).1
 have xV:p.w b≠0:=by
  have hf:0<((aD S R).card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr ⟨b,kH⟩)
  simp only[p,bE,kH,↓reduceIte]
  exact inv_ne_zero hf.ne'
 let C:=F.image (fun g=>b⁻¹*g)
 let u (x y:V):=ba p P b x (b y)
 have sh (g:Perm V) (hg:g∈F):eR (ca P) b g:=by
  intro x hx
  obtain⟨j,_,rfl⟩:=mem_image.mp hx
  exact congrArg (fun X:aa V i=>X j) (hP g hg).symm
 have hC:C⊆dJ S (2*R) P:=by
  intro c hc
  obtain⟨g,hg,rfl⟩:=mem_image.mp hc
  refine bZ.mpr ⟨cJ hs (mem_filter.mp (hF hg)).1 kH,fun j=> ?_⟩
  change b.symm (g (P j))=P j
  rw[←sh g hg (P j) (mem_image_of_mem _ (mem_univ _)),b.symm_apply_apply]
 refine⟨C,hC,?_,u,fun x y=>(fm hn p P b x (b y)).1,
  fun x y=>(fm hn p P b x (b y)).2,?_,?_⟩
 ·unfold C
  rw[card_image_of_injective _ (mul_right_injective b⁻¹)]
  exact hM
 ·intro x
  refine(sum_le_sum_of_subset_of_nonneg (subset_univ _)
   (fun _ _ _=>(exp_pos _).le)).trans ?_
  exact(Equiv.sum_comp b (fun y=>exp (log (Fintype.card V)*
   ba p P b x y))).trans_le (pw hn p P b x)
 ·intro c hc
  have hf:=(bZ.mp (hC hc)).2
  have xW:(∑v∈af P,u (c⁻¹ v) v)=
    ∑x∈af P,u (c⁻¹ (c x)) (c x):=by
   refine Eq.trans (b:=∑v∈(af P).image c,u (c⁻¹ v) v) (by rw[q0 hf]) ?_
   rw[sum_image (fun _ _ _ _ h=>c.injective h)]
  rw[xW]
  obtain⟨g,hg,rfl⟩:=mem_image.mp hc
  have hw:ba p P b=ba p P g:=by
   funext x y
   unfold ba dq
   rw[nQ xV (sh g hg)]
  refine(mem_filter.mp (hF hg)).2.trans_eq ?_
  refine sum_congr rfl fun x _=> ?_
  change ba p P g x (g x)=ba p P b ((b⁻¹*g)⁻¹ ((b⁻¹*g) x)) (b ((b⁻¹*g) x))
  rw[hw,show(b⁻¹*g)⁻¹ ((b⁻¹*g) x)=x from(b⁻¹*g).symm_apply_apply x,
   ←Perm.mul_apply,mul_inv_cancel_left]
lemma jo(S:Finset (Perm V))(R:ℕ)(P:aa V i):
  (bx S R P).card*(dJ S (8*R) P).card≤(aD S (9*R)).card:=by
 let Y:=bx S R P
 let B:=dJ S (8*R) P
 have hy (y:↥Y):∃g∈aD S R,ah i g P=y.val:=mem_image.mp y.property
 choose g hg he using hy
 let f:↥Y×↥B→↥(aD S (9*R)):=
  fun a=>⟨g a.1*a.2.val,a7 (by omega:R+8*R≤9*R)
   (aq.b7 (hg a.1) (mem_filter.mp a.2.property).1)⟩
 have hf (a:↥Y×↥B):ah i (f a).val P=a.1.val:=by
  change ah i (g a.1*a.2.val) P=_
  rw[bJ,(mem_filter.mp a.2.property).2,he]
 have mR:Function.Injective f:=by
  rintro⟨y,a⟩ ⟨z,b⟩ e
  have hyz:y=z:=Subtype.ext ((hf (y,a)).symm.trans
   ((congrArg (fun t=>ah i t.val P) e).trans (hf (z,b))))
  subst z
  have ua:g y*a.val=g y*b.val:=congrArg Subtype.val e
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel ua))
 have hc:=Fintype.card_le_of_injective f mR
 rw[Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe]at hc
 exact hc
end
end aB
namespace aB
open Real Finset Equiv br ai _root_.ab.aC aq cO dW ao ao.aY
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i:ℕ}{P:aa V i}{α η T:ℝ}
open bd
variable(hi:(i:ℝ)≤(1-η/4)*T)
lemma mA(hn:1<(Fintype.card V:ℝ))(p:an V)(Y:aa V i):
  dR p Y≤log (Fintype.card V)*(Fintype.card V-i:ℕ):=by
 have h (x:V) (_:x∈af Y):
   p.E (fun g=>fF (Fintype.card V) (dq p (ca Y) g x))≤log (Fintype.card V):=
  (sum_le_sum fun g _=>mul_le_mul_of_nonneg_left
    (tn hn (mr p (ca Y) g x) (mv p (ca Y) g x)) (p.aN g)).trans_eq
    (p.d6 _)
 refine(sum_le_sum h).trans_eq ?_
 rw[sum_const,nsmul_eq_mul,←Fintype.card_coe,aC.card,mul_comm]
end
end aB
end
end ab
end
section
namespace ab
section
namespace ag
open Real Equiv aq aH ao ao.bd br
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
def qi:ℝ:=1/10^160
def a1(g:Perm V):ℕ:=(Finset.univ.filter fun x=>g x=x).card
def uJ(S:Finset (Perm V))(R:ℕ):Prop:=
 ∃g∈aD S R,g≠1∧(Fintype.card V:ℝ)^(1-qi)≤(a1 g:ℝ)
def b8(p:an V)(k:ℕ):Prop:=
 ∀j≤k,dW.ja p j ((Fintype.card V:ℝ)^(-100*(k:ℝ)))
def dg(S:Finset (Perm V))(W k:ℕ):Prop:=
 ∃p:an V,p.aK S W∧b8 p k
structure nT (S:Finset (Perm V))(U:ℕ):Prop where
 d1:dt S
 b4:1≤U
 si:4*(dc (Fintype.card V):ℝ)≤ax S U
 b5:aH.lC S U (dc (Fintype.card V))
end
end ag
end
section
namespace ag
open Real Equiv aq aH ao ao.bd br ai
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
variable{n R W U k:ℕ}{p:an V}{δ:ℝ}
lemma dg.c7(h:dg S U k)(hw:U≤W):dg S W k:=by
 obtain⟨q,hq,he⟩:=h
 exact⟨q,fun g hg=>a7 hw (hq g hg),he⟩
end
end ag
end
section
namespace ag
open Real Equiv aq aH ao ao.bd br ai
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
variable{n R W U k:ℕ}{p:an V}{δ:ℝ}
def bu(n:ℕ):=(n:ℝ)^((1:ℝ)/10000)
lemma q1(hn:9≤n)(hL:100000000≤log n):2*bu n≤n:=by
 have hp:(0:ℝ)<n:=Nat.cast_pos.mpr (by omega)
 rw[bu,rpow_def_of_pos hp]
 apply(log_le_log_iff (by positivity) hp).mp
 rw[log_mul (by norm_num) (by positivity),log_exp]
 linarith only[hL,log_two_lt_d9]
lemma eu(h:dt S):100000000≤dc (Fintype.card V):=by
 obtain⟨ha,hb,_⟩:=fS h
 exact_mod_cast(h.a8.trans (ha.trans (Nat.cast_le.mpr hb)))
end
end ag
end
section
namespace ag
open Real Equiv aq aH ao ao.bd br ai
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
variable{n R W U k:ℕ}{p:an V}{δ:ℝ}
variable{r a:ℝ}
lemma j8(h:dt S)
  (hg:((aD S R).card:ℝ)*(Fintype.card V:ℝ)^a≤((aD S W).card:ℝ)):
  ax S R+a≤ax S W:=by
 have ay:0<((aD S R).card:ℝ):=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,bU S R⟩)
 have aF:0<(Fintype.card V:ℝ):=Nat.cast_pos.mpr (le_trans (by decide) h.cd)
 have hh:=log_le_log (mul_pos ay (rpow_pos_of_pos aF a)) hg
 rw[log_mul ay.ne' (by positivity),log_rpow aF]at hh
 unfold ax
 rw[le_div_iff₀ h.b4,add_mul,div_mul_cancel₀ _ h.b4.ne']
 exact hh
lemma q2(hr:(10:ℝ)^20≤r):
  1+⌈r^10⌉₊*11≤⌊r^20⌋₊∧r*(4*r^8)≤(⌈r^10⌉₊:ℝ)∧
  ⌊r^20⌋₊≤⌈r^40⌉₊:=by
 have qe:1≤r:=by linarith only[hr]
 have ay:r≤r^10:=by simpa using pow_le_pow_right₀ qe (by decide:1≤10)
 refine⟨Nat.le_floor ?_,le_trans ?_ (Nat.le_ceil (r^10)),?_⟩
 ·push_cast
  rw[show r^20=(r^10)^2 by ring]
  nlinarith only[hr,ay,Nat.ceil_lt_add_one (by positivity:0≤r^10)]
 ·rw[show r*(4*r^8)=4*r^9 by ring,pow_succ r 9]
  rw[mul_comm (r^9)]
  exact mul_le_mul_of_nonneg_right (by linarith only[hr]) (by positivity)
 ·exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (by positivity:0≤r^20)).trans
   ((pow_le_pow_right₀ qe (by decide:20≤40)).trans (Nat.le_ceil _)))
lemma k8(h:dt S)(hp:0≤ax S W)(hr:(10:ℝ)^20≤r):
  r*ax S W≤ax S (⌈r^40⌉₊*W)∨
  ∃R,W≤R∧(R:ℝ)≤r^20*W∧
   ((aD S (R+11*W)).card:ℝ) ≤
     ((aD S R).card:ℝ)*(Fintype.card V:ℝ)^(ax S W/(4*r^8)):=by
 apply or_iff_not_imp_right.mpr
 intro he
 push Not at he
 have qe:0<r:=by linarith only[hr]
 obtain⟨ay,aF,bz⟩:=q2 hr
 let a:=ax S W/(4*r^8)
 let B (l:ℕ):=(1+l*11)*W
 have hl (l:ℕ) (hm:l≤⌈r^10⌉₊):B l≤⌊r^20⌋₊*W:=
  Nat.mul_le_mul_right _ (le_trans (by omega) ay)
 have hh (l:ℕ) (hm:l≤⌈r^10⌉₊):
   ax S W+l*a≤ax S (B l):=by
  induction l with
  | zero=>simp[B]
  | succ l ih=>
   have rA:=Nat.le_of_succ_le hm
   have hR:(B l:ℝ)≤r^20*W:=by
    have hh:=Nat.cast_le (α:=ℝ) |>.mpr (hl l rA)
    rw[Nat.cast_mul ⌊r^20⌋₊ W]at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity:0≤r^20)) (Nat.cast_nonneg (α:=ℝ) W))
   have hW:W≤B l:=Nat.le_mul_of_pos_left _ (by omega)
   have oC:=j8 h (he _ hW hR).le
   change ax S (B l)+a≤ax S (B l+11*W)at oC
   rw[show B (l+1)=B l+11*W by unfold B;ring,Nat.cast_succ]
   linarith only[ih rA,oC]
 have hz:=(hh _ le_rfl).trans (jS S h.a8
  ((hl _ le_rfl).trans (Nat.mul_le_mul_right W bz)))
 refine le_trans ?_ hz
 have dz:=mul_le_mul_of_nonneg_right aF (show 0≤a by unfold a;positivity)
 rw[show r*(4*r^8)*a=r*ax S W by unfold a;field_simp]at dz
 exact dz.trans (le_add_of_nonneg_left hp)
end
end ag
end
end ab
namespace ab
section
namespace j9
open bY Real Finset dW
open scoped RealInnerProductSpace
noncomputable section
variable{I E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
def iP(U:I→tX E)(Y:I→E):∀j:ℕ,(Fin j→I)→E
 :=Nat.rec (motive:=fun j=>(Fin j→I)→E) (fun _=>0) fun j wL q=>
  Y (q (Fin.last j))+U (q (Fin.last j)) (wL (fun i=>q i.castSucc))
variable(U:I→tX E)(Y:I→E)
variable[Fintype I](w:I→ℝ)
def V(j:ℕ)(Q:E→ₗ[ℝ] E):=∑q,uf w q* ‖Q (iP U Y j q)‖^2
def xj(Q:E→ₗ[ℝ] E)(a:I):=Q.comp (U a).toLinearEquiv.toLinearMap
end
end j9
end
section
namespace j9
open bY Real Finset dW
open scoped RealInnerProductSpace
noncomputable section
variable{I E:Type}[Fintype I][NormedAddCommGroup E][InnerProductSpace ℝ E](U:I→tX E)(Y:I→E)(w:I→ℝ){t:ℕ}{h:ℝ}
def q3(t:ℕ)(Q:E→ₗ[ℝ] E):=
 ∑i∈range t,V U Y w (i+1) Q
def mB(t:ℕ)(Q:E→ₗ[ℝ] E):=
 q3 U Y w t Q/(2*(t:ℝ)^2)
end
end j9
end
end ab
namespace ab
section
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
def eE(i s:ℕ)(p:an V)(v u:aa V i→(Fin s→V)→ℝ):ℝ:=
 p.E fun g=>∑P,∑z,v P z*u (ah i g P) (aG (Fin s) g z)
def au(i:ℕ)(p:an V)(δ:ℝ):Prop:=
 ∀x y:aa V i→ℝ,(∑P,x P^2)≤1→(∑P,y P^2)≤1→
  |p.E (fun g=>∑P,x P*y (ah i g P)) -
   (an.bf V).E (fun g=>∑P,x P*y (ah i g P))| ≤δ
def dh(i s:ℕ)(p:an V)(ε:ℝ):Prop:=
 ∀v u:aa V i→(Fin s→V)→ℝ,
  (∀P,a3 aT P (v P))→
  (∑P,∑z,v P z^2)≤1→(∑P,∑z,u P z^2)≤1→
  |eE i s p v u| ≤ε
variable{i s:ℕ}{p:an V}
lemma sj(x y u:aa V i→(Fin s→V)→ℝ):
  eE i s p (x+y) u=eE i s p x u+eE i s p y u:=by
 simp only[eE,an.E,Pi.add_apply,add_mul,sum_add_distrib,mul_add]
lemma ka(v x y:aa V i→(Fin s→V)→ℝ):
  eE i s p v (x+y)=eE i s p v x+eE i s p v y:=by
 simp only[eE,an.E,Pi.add_apply,mul_add,sum_add_distrib]
omit [DecidableEq V]in
lemma mC (u:aa V i→(Fin s→V)→ℝ)(g:Perm V):
  (∑P,∑z,u (ah i g P) (aG (Fin s) g z)^2)=
    ∑P,∑z,u P z^2:=by
 exact Fintype.sum_equiv (ah i g) _ _ fun P=>
  Fintype.sum_equiv (aG (Fin s) g) _ _ fun z=>rfl
end
end ag.al
end
section
namespace ag.al
open Real Finset Equiv ai br
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
variable{j:ℕ}{p:an V}{δ:ℝ}
abbrev gk (V:Type) (j:ℕ) [Fintype V] [DecidableEq V]:=aO (aa V j)
def tv(p:an V)(g:Perm V):=p.w g-(an.bf V).w g
def op(j:ℕ)(p:an V):gk V j→ₗ[ℝ] gk V j:=
 bm (tv p) (ah j)
def tr(j:ℕ)(p:an V):gk V j→ₗ[ℝ] gk V j:=
 bm (tv p) (fun g=>ah j g⁻¹)
def q4(j:ℕ)(p:an V):=(op j p).comp (tr j p)
lemma d8(x y:gk V j):
  inner ℝ (tr j p x) y=inner ℝ x (op j p y):=by
 rw[PiLp.inner_apply,PiLp.inner_apply]
 simp only[tr,op,Real.inner_apply,bw,sum_mul,mul_sum]
 rw[sum_comm,sum_comm (s:=(univ:Finset (aa V j)))]
 apply sum_congr rfl
 intro g _
 apply Fintype.sum_equiv (ah j g⁻¹)
 intro z
 have he:ah j g (ah j g⁻¹ z)=z:=by
  ext a
  exact g.apply_symm_apply (z a)
 rw[he]
 ring
lemma vy(j:ℕ)(p:an V):(q4 j p).IsSymmetric:=by
 intro x y
 change inner ℝ (op j p (tr j p x)) y=inner ℝ x (op j p (tr j p y))
 rw[real_inner_comm,←d8,real_inner_comm,d8]
lemma fo(x y:gk V j):
  inner ℝ (tr j p x) y=
   p.E (fun g=>∑z,x z*y (ah j g z)) -
   (an.bf V).E (fun g=>∑z,x z*y (ah j g z)):=by
 rw[d8,PiLp.inner_apply]
 simp only[op,Real.inner_apply,bw,mul_sum]
 rw[sum_comm,an.E,an.E,←sum_sub_distrib]
 apply sum_congr rfl
 intro g _
 rw[←sub_mul,mul_sum]
 exact sum_congr rfl fun _ _=>by unfold tv;ring
lemma kb{X:Type}[Fintype X](x:aO X):
  ∑z,x z^2= ‖x‖ ^2:=by
 simp only[EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
lemma di{X:Type}[Fintype X](x:aO X)(hd:0≤δ)
  (h:∀y:aO X, ‖y‖ ≤1→ |inner ℝ x y| ≤δ): ‖x‖ ≤δ:=by
 by_cases hx:x=0
 ·simpa only[hx,norm_zero]using hd
 have hn:=norm_pos_iff.mpr hx
 have hh:=h (‖x‖⁻¹•x) (by
  rw[norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])
 rw[real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hn.ne',
  abs_of_pos hn]at hh
 exact hh
lemma jd{X:Type}[Fintype X]{T:aO X→ₗ[ℝ] aO X}(x:aO X)
  (h:∀c:ℝ, ‖c•x‖ ≤1→ ‖T (c•x)‖ ≤δ):
  ‖T x‖ ≤δ* ‖x‖ :=by
 by_cases hx:x=0
 ·simp[hx]
 have hn:=norm_pos_iff.mpr hx
 have he: ‖(‖x‖⁻¹:ℝ)‖ = ‖x‖⁻¹:=(Real.norm_eq_abs _).trans (abs_of_pos (inv_pos.mpr hn))
 have hh:=h ‖x‖⁻¹ (by rw[norm_smul,he,inv_mul_cancel₀ hn.ne'])
 rw[map_smul,norm_smul,he,inv_mul_le_iff₀ hn,mul_comm]at hh
 exact hh
lemma au.je(h:au j p δ)(hd:0≤δ)
  (x:gk V j): ‖tr j p x‖ ≤δ* ‖x‖ :=by
 apply jd
 intro c hc
 apply di _ hd
 intro y hy
 rw[fo]
 exact h (c•x).ofLp y.ofLp
  (by rw[kb];exact pow_le_one₀ (norm_nonneg _) hc)
  (by rw[kb];exact pow_le_one₀ (norm_nonneg _) hy)
lemma iu(hd:0≤δ)(h:∀x:gk V j, ‖tr j p x‖ ≤δ* ‖x‖):
  au j p δ:=by
 intro x y hx hy
 let a:gk V j:=WithLp.toLp 2 x
 let b:gk V j:=WithLp.toLp 2 y
 have ha: ‖a‖ ≤1:=by
  have hh: ‖a‖ ^2≤1:=(kb a).symm.trans_le hx
  nlinarith
 have hb: ‖b‖ ≤1:=by
  have hh: ‖b‖ ^2≤1:=(kb b).symm.trans_le hy
  nlinarith
 rw[←fo a b]
 exact(abs_real_inner_le_norm _ _).trans
  ((mul_le_of_le_one_right (norm_nonneg _) hb).trans
    ((h a).trans (mul_le_of_le_one_right hd ha)))
lemma au.fY(h:au j p δ)(hd:0≤δ)
  (x:gk V j): ‖op j p x‖ ≤δ* ‖x‖ :=by
 apply di _ (by positivity)
 intro y hy
 rw[real_inner_comm,←d8]
 exact(abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
  ((h.je hd y).trans (mul_le_of_le_one_right hd hy)) (norm_nonneg _))
lemma au.nU(h:au j p δ)(hd:0≤δ)
  (x:gk V j): ‖q4 j p x‖ ≤δ^2* ‖x‖ :=by
 rw[sq,mul_assoc]
 exact(h.fY hd _).trans (mul_le_mul_of_nonneg_left (h.je hd _) hd)
end
end ag.al
end
section
namespace ag.al
open Real Finset Equiv ai br aj ak aL
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
variable{i s j k:ℕ}{p:an V}{δ:ℝ}
def bR(f:gk V j)(x:Fin j→V):ℝ:=
 if h:Function.Injective x then f ⟨x,h⟩else 0
lemma fZ(f:gk V j)(x:aa V j):bR f x=f x:=dif_pos x.injective
lemma tw(f:gk V j)(x:Fin j→V)(hx:bR f x≠0):Function.Injective x:=
 by_contra fun h=>hx (dif_neg h)
lemma q5(w:Perm V→ℝ)(a:Perm V→Perm V)
  (f:gk V j)(x:Fin j→V):
  bR (bm w (fun g=>ah j (a g)) f) x=
  ∑g,w g*bR f (a g∘x):=by
 by_cases hx:Function.Injective x
 ·rw[bR,dif_pos hx,bw]
  exact sum_congr rfl fun g _=>congrArg (w g*·)
   (fZ f (ah j (a g) ⟨x,hx⟩)).symm
 ·rw[bR,dif_neg hx]
  symm
  apply sum_eq_zero
  intro g _
  have hb:¬Function.Injective (a g∘x):=
   fun h=>hx fun _ _ e=>h (congrArg (a g) e)
  rw[bR,dif_neg hb,mul_zero]
def pz(r:Fin (j+1))(z:Fin j→V)(y:V):Fin (j+1)→V:=
 r.insertNth (α:=fun _=>V) y z
omit [DecidableEq V] [Fintype V]in
lemma nV(r:Fin (j+1))(z:Fin j→V)(g:Perm V)(y:V):
  g∘pz r z y=pz r (g∘z) (g y):=by
 symm
 apply Fin.insertNth_eq_iff.mpr
 constructor
 ·simp[pz]
 ·funext a
  simp[pz,Fin.removeNth]
def gJ(r:Fin (j+1)):gk V (j+1)→ₗ[ℝ] gk V j where
 toFun f:=WithLp.toLp 2 fun x=>∑y,bR f (pz r x y)
 map_add' f g:=by
  ext x
  change∑y,bR (f+g) (pz r x y)=
   (∑y,bR f (pz r x y))+∑y,bR g (pz r x y)
  rw[←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  unfold bR
  split<;>simp
 map_smul' c f:=by
  ext x
  change∑y,bR (c•f) (pz r x y)=c*∑y,bR f (pz r x y)
  rw[mul_sum]
  apply sum_congr rfl
  intro y _
  unfold bR
  split<;>simp
lemma jf(r:Fin (j+1))(w:Perm V→ℝ)(a:Perm V→Perm V)
  (f:gk V (j+1)):
  bm w (fun g=>ah j (a g)) (gJ r f)=
  gJ r (bm w (fun g=>ah (j+1) (a g)) f):=by
 ext x
 change(∑g,w g*∑y,bR f (pz r (a g∘x) y))=
  ∑y,bR (bm w (fun g=>ah (j+1) (a g)) f) (pz r x y)
 simp_rw[q5,nV,mul_sum]
 rw[sum_comm (s:=(univ:Finset V))]
 exact sum_congr rfl fun g _=>(Equiv.sum_comp (a g) (fun y=>w g*bR f (pz r (a g∘x) y))).symm
lemma q6(r:Fin (j+1))(f:gk V (j+1)):
  q4 j p (gJ r f)=gJ r (q4 (j+1) p f):=by
 change op j p (tr j p (gJ r f))=gJ r (op (j+1) p (tr (j+1) p f))
 rw[tr,jf r _ (fun g=>g⁻¹)]
 exact jf r _ id _
lemma k9(h:au j p δ)(hd:0≤δ)
  {a:ℝ}{f:gk V (j+1)}(he:q4 (j+1) p f=a•f)
  (ha:δ^2< |a|):aL.bo (bR f):=by
 intro r z
 have jD (y:V):Function.update z r y=pz r (z∘r.succAbove) y:=by
  symm
  apply Fin.insertNth_eq_iff.mpr
  exact⟨by simp,
   (Function.update_comp_eq_of_forall_ne z y r.succAbove_ne).symm⟩
 simp_rw[jD]
 by_cases hn:Function.Injective (z∘r.succAbove)
 ·have hh:=cu (gJ r) (q6 r) (h.nU hd) he ha
  exact congrArg (fun t:gk V j=>t ⟨_,hn⟩) hh
 ·apply sum_eq_zero
  intro y _
  apply dif_neg
  intro xX
  apply hn
  have hh:=xX.comp (Fin.succAbove_right_injective (p:=r))
  simpa only[pz,Function.comp_def,Fin.insertNth_apply_succAbove]using hh
end
end ag.al
end
section
namespace ag.al
open Real Finset Equiv ai br aj ak aL
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
variable{i s j k:ℕ}{p:an V}{δ:ℝ}
def slice(i s:ℕ)(f:gk V (i+s))(P:aa V i):(Fin s→V)→ℝ:=
 aL.dq finSumFinEquiv (bR f) P
lemma kc{f:gk V (i+s)}(hf:aL.bo (bR f))
  (P:aa V i):a3 aT P (slice i s f P):=by
 refine⟨?_,fun z a=>gR hf finSumFinEquiv P a z⟩
 intro z hz
 by_contra he
 have hs:=eN (tw f) finSumFinEquiv P z he
 exact hz ⟨hs.1,fun a b ry=>hs.2 a (mem_image.mpr ⟨b,mem_univ _,ry.symm⟩)⟩
lemma kd(i s:ℕ)(f:(Fin (i+s)→V)→ℝ)
  (hf:∀x,¬Function.Injective x→f x=0):
  (∑P:aa V i,∑z:Fin s→V,aL.dq finSumFinEquiv f P z)=
  ∑x:aa V (i+s),f x:=by
 rw[←g4 f _ (fun _=>rfl) hf,←(aU finSumFinEquiv V).symm.sum_comp f,
   Fintype.sum_prod_type]
 symm
 apply g4 _ _ (fun _=>rfl)
 intro y hy
 apply sum_eq_zero
 intro z _
 apply hf
 intro he
 apply hy
 intro a b ry
 have eq:finSumFinEquiv (Sum.inl a:Fin i⊕Fin s)=
   finSumFinEquiv (Sum.inl b):=he (by simp[aU,ry])
 exact Sum.inl.inj (finSumFinEquiv.injective eq)
lemma nW(i s:ℕ)(f:gk V (i+s)):
  ∑P,∑z,slice i s f P z^2= ‖f‖ ^2:=by
 have h:=kd i s (fun x=>bR f x^2) (by
  intro x hx;simp only[bR,dif_neg hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow])
 simp only[fZ]at h
 exact h.trans (kb f)
omit [Fintype V] [DecidableEq V]in
lemma la(g:Perm V)(P:Fin i→V)(z:Fin s→V):
  g∘((aU finSumFinEquiv V).symm (P,z))=
  (aU finSumFinEquiv V).symm (g∘P,g∘z):=by
 funext j
 obtain⟨a,rfl⟩:=finSumFinEquiv.surjective j
 cases a<;>simp[aU]
lemma pA(i s:ℕ)(f u:gk V (i+s))(p:an V):
  eE i s p (slice i s f) (slice i s u)=
  p.E (fun g=>∑x,f x*u (ah (i+s) g x)):=by
 apply congrArg p.E
 funext g
 have h:=kd i s (fun x=>bR f x*bR u (g∘x)) (by
  intro x hx;rw[bR,dif_neg hx,zero_mul])
 simp only[aL.dq,la,fZ]at h
 simp_rw[show∀x:aa V (i+s),bR u (g∘x)=u (ah (i+s) g x)
  from fun x=>fZ u (ah (i+s) g x)]at h
 exact h
lemma iv{f:gk V j}(hj:1≤j)
  (h:aL.bo (bR f)):∑x,f x=0:=by
 classical
 let i:Fin j:=⟨0,hj⟩
 let e:=Equiv.funSplitAt i V
 rw[←g4 (bR f) _ (fZ f) (fun _ hx=>dif_neg hx),
  ←e.symm.sum_comp (bR f),Fintype.sum_prod_type_right]
 apply sum_eq_zero
 intro y _
 cases isEmpty_or_nonempty V with
 | inl hm=>exact sum_of_isEmpty _
 | inr hn=>
  obtain⟨b⟩:=hn
  have tV (a:V):Function.update (e.symm (b,y)) i a=e.symm (a,y):=by
   funext l
   by_cases hl:l=i
   ·subst l;simp[e,Equiv.funSplitAt]
   ·simp[e,Equiv.funSplitAt,hl]
  simpa only[tV]using h i (e.symm (b,y))
lemma iV{f u:aa V j→ℝ}(h:∑x,f x=0):
  (an.bf V).E (fun g=>∑x,f x*u (ah j g x))=0:=by
 unfold an.E
 simp only[mul_sum]
 rw[sum_comm]
 have hh (x:aa V j):
   ∑g,(an.bf V).w g*(f x*u (ah j g x))=
   f x*∑y,(Fintype.card (aa V j):ℝ)⁻¹*u y:=by
  rw[←an.gD x u,an.E,mul_sum]
  exact sum_congr rfl fun _ _=>mul_left_comm _ _ _
 simp_rw[hh]
 rw[←sum_mul,h,zero_mul]
lemma mD(hr:dh i s p δ)(hd:0≤δ)(hs:1≤ s)
  {f:gk V (i+s)}(hf:aL.bo (bR f)):
  ‖tr (i+s) p f‖ ≤δ* ‖f‖ :=by
 apply jd
 intro c hc
 have u9:aL.bo (bR (c•f)):=by
  have eq:∀x,bR (c•f) x=c*bR f x:=fun x=>by
   unfold bR;split<;>simp
  intro a z
  simp_rw[eq,←mul_sum,hf a z,mul_zero]
 apply di _ hd
 intro u hu
 rw[fo,iV (iv (by omega) u9),sub_zero,←pA]
 exact hr _ _ (kc u9) ((nW _ _ _).trans_le (pow_le_one₀ (norm_nonneg _) hc))
  ((nW _ _ _).trans_le (pow_le_one₀ (norm_nonneg _) hu))
end
end ag.al
end
section
namespace ag.al
open Real Finset Equiv ai br aj ak aL
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
variable{i s j k:ℕ}{p:an V}{δ:ℝ}
lemma pB(hd:0≤δ)(h:au j p δ)
  (hr:∃i s,i+s=j+1∧1≤ s∧dh i s p δ):
  au (j+1) p δ:=by
 have hs:((tr (j+1) p).comp (op (j+1) p)).IsSymmetric:=by
  intro x y
  change inner ℝ (tr (j+1) p (op (j+1) p x)) y=
   inner ℝ x (tr (j+1) p (op (j+1) p y))
  rw[d8,real_inner_comm (tr (j+1) p (op (j+1) p y)),d8,real_inner_comm]
 apply iu hd
 apply ee (vy (j+1) p) hs _ (fun _=>rfl) hd
 intro a x he
 rcases le_or_gt |a| (δ^2)with ha|ha
 ·apply(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw[←real_inner_self_eq_norm_sq,d8]
  change inner ℝ x (q4 (j+1) p x)≤_
  rw[he,real_inner_smul_right,real_inner_self_eq_norm_sq,mul_pow]
  exact mul_le_mul_of_nonneg_right ((le_abs_self a).trans ha) (sq_nonneg _)
 ·have hh:=k9 h hd he ha
  obtain⟨i,s,eq,tp,hr⟩:=hr
  have xY:∀(l:ℕ),i+s=l→∀f:gk V l,aL.bo (bR f)→
    ‖tr l p f‖ ≤δ* ‖f‖ :=by
   rintro _ rfl f hf
   exact mD hr hd tp hf
  exact xY _ eq x hh
lemma ke{m:ℕ}(hd:0≤δ)(h:au k p δ)
  (hr:∀j,k<j→j≤ m→∃i s,i+s=j∧1≤ s∧dh i s p δ)
  (xZ:k≤ m):au m p δ:=by
 induction m,xZ using Nat.le_induction with
 | base=>exact h
 | succ l x0 ih=>
  exact pB hd (ih (fun j hj x1=>hr j hj (Nat.le_succ_of_le x1)))
   (hr _ (Nat.lt_succ_of_le x0) le_rfl)
end
end ag.al
end
section
namespace ag.al
open Real Finset Equiv ai br aj ak aL
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
variable{i s j k:ℕ}{p:an V}{δ:ℝ}
lemma iw(x:aa V j)(y:gk V j):
  op j p y x=p.E (fun g=>y (ah j g x)) -
  (an.bf V).E (fun g=>y (ah j g x)):=by
 simp only[op,bw,tv,an.E,sub_mul,sum_sub_distrib]
lemma kg(x y:aa V j→ℝ):
  p.E (fun g=>∑z,x z*y (ah j g z)) -
  (an.bf V).E (fun g=>∑z,x z*y (ah j g z))=
  ∑z,∑w,(p.aP z w-(Fintype.card (aa V j):ℝ)⁻¹)*(x z*y w):=by
 let a:gk V j:=WithLp.toLp 2 x
 let b:gk V j:=WithLp.toLp 2 y
 rw[←fo a b,d8,PiLp.inner_apply]
 apply sum_congr rfl
 intro z _
 rw[Real.inner_apply,iw,an.oS,mul_sum]
 exact sum_congr rfl fun w _=>by change x z*(_*y w)=_;ring
lemma jq (hd : 0 ≤ δ) (hp : dW.ja p j δ) : au j p δ := by
 intro x y hx hy
 rw[kg]
 let N:=(Fintype.card (aa V j):ℝ)
 cases isEmpty_or_nonempty (aa V j)with
 | inl h=>simpa only[sum_of_isEmpty,abs_zero]using hd
 | inr h=>
  have hn:0<N:=Nat.cast_pos.mpr Fintype.card_pos
  have hl (z w:aa V j): |p.aP z w-N⁻¹| ≤δ/N:=by
   rw[le_div_iff₀ hn,mul_comm]
   have h':=hp z w
   have e: |N*(p.aP z w-N⁻¹)| ≤δ:=by
    rw[mul_sub,mul_inv_cancel₀ hn.ne'];exact h'
   rwa[abs_mul,abs_of_pos hn]at e
  calc
   _≤∑z,∑w,δ/N*((x z)^2+(y w)^2)/2:=by
    refine(abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _=>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _=> ?_))
    rw[abs_mul,mul_div_assoc]
    apply mul_le_mul (hl z w) _ (abs_nonneg _) (by positivity)
    rw[abs_mul]
    nlinarith[sq_nonneg (|x z| - |y w|),sq_abs (x z),sq_abs (y w)]
   _=(δ/N*(N*(∑z,x z^2)+N*(∑w,y w^2)))/2:=by
    simp only[←sum_div,←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,N]
   _≤(δ/N*(N*1+N*1))/2:=by gcongr
   _=δ:=by field_simp;ring
lemma au.np(h:au j p δ):
  dW.ja p j (δ*(Fintype.card V:ℝ)^j):=by
 intro z w
 let a (x y:aa V j):ℝ:=if y=x then 1 else 0
 have ha (x:aa V j):∑y,(a x y)^2≤1:=by
  simp[a,ite_pow]
 have hh:=h _ _ (ha z) (ha w)
 rw[kg]at hh
 simp only[a,mul_ite,mul_one,mul_zero,
  sum_ite_eq',mem_univ,↓reduceIte]at hh
 let N:=(Fintype.card (aa V j):ℝ)
 have hn:0<N:=Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
 have he:N*p.aP z w-1=(p.aP z w-N⁻¹)*N:=by
  rw[sub_mul,inv_mul_cancel₀ hn.ne',mul_comm]
 rw[he,abs_mul,abs_of_pos hn]
 exact mul_le_mul hh (by unfold N;exact_mod_cast dW.nh V j)
  hn.le ((abs_nonneg _).trans hh)
lemma au.mE{ε:ℝ}(h:au j p δ)(he:δ≤ε):au j p ε:=
 fun x y hx hy=>(h x y hx hy).trans he
end
end ag.al
end
section
namespace ag.al
open Real Finset Equiv ai br aj ak aL
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
variable{i s j k:ℕ}{p:an V}{δ:ℝ}
variable{q:an V}{ε:ℝ}{W:ℕ}{S:Finset (Perm V)}
lemma pC (p q:an V)(y:gk V j):
  op j (p.ds q) y=op j p (op j q y):=by
 ext x
 rw[iw,iw]
 simp_rw[iw,an.gD _ (fun t=>y t)]
 rw[an.p7,an.p7,an.d6,an.d6,sub_sub_sub_cancel_right]
 rw[←an.gD x y.ofLp,←an.gC q,an.g8,an.g8]
 simp only[bJ,an.gC]
lemma au.l8(h:au j p δ)(hh:au j q ε)
  (hd:0≤δ)(he:0≤ε):au j (p.ds q) (δ*ε):=by
 apply iu (mul_nonneg hd he)
 intro x
 apply di _ (by positivity)
 intro y hy
 rw[d8,pC]
 have hl: ‖op j q y‖ ≤ε:=(hh.fY he y).trans (mul_le_of_le_one_right he hy)
 exact(abs_real_inner_le_norm _ _).trans (by
  rw[mul_comm (‖x‖)]
  exact mul_le_mul_of_nonneg_right ((h.fY hd _).trans
   (mul_le_mul_of_nonneg_left hl hd)) (norm_nonneg _))
lemma au.uK(h:au j p δ)(hd:0≤δ)(hw:p.aK S W)
  (l:ℕ)(hl:1≤l):
  ∃q:an V,q.aK S (l*W)∧au j q (δ^l):=by
 induction l,hl using Nat.le_induction with
 | base=>rw[one_mul,pow_one];exact⟨p,hw,h⟩
 | succ l _ ih=>
  obtain⟨q,hq,vu⟩:=ih
  rw[pow_succ,Nat.succ_mul]
  exact⟨_,hq.ds hw,vu.l8 h (by positivity) hd⟩
lemma au.tx(h:au j p δ)(hj:j≤Fintype.card V)
  (hc:δ*(Fintype.card V:ℝ)^j≤(Fintype.card V:ℝ)^(-100*(j:ℝ))):
  b8 p j:=fun _ hi=>cO.kW hi hj fun x y=>(h.np x y).trans hc
lemma au.nw(h:au j p δ)(hd:0≤δ)(hw:p.aK S W)
  (hj:j≤Fintype.card V)(l:ℕ)(hl:1≤l)
  (hc:δ^l*(Fintype.card V:ℝ)^j≤(Fintype.card V:ℝ)^(-100*(j:ℝ))):
  dg S (l*W) j:=by
 obtain⟨q,hq,vu⟩:=h.uK hd hw l hl
 exact⟨q,hq,vu.tx hj hc⟩
end
end ag.al
end
end
end ab
end
section
namespace ab
namespace Br
open Finset Real Equiv aq br ai ao.bd aH ag
open scoped Pointwise
lemma sm{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
  (h:exp (exp 100000)≤Fintype.card V)(hs:∀g∈S,g⁻¹∈S)(h9:ue S):dt S:=by
 have h0:(0:ℝ)<Fintype.card V:=(exp_pos _).trans_le h
 have h1:exp 100000≤log (Fintype.card V):=(le_log_iff_exp_le h0).mpr h
 have h2:(100000:ℝ)≤log (log (Fintype.card V)):=
  (le_log_iff_exp_le ((exp_pos _).trans_le h1)).mpr h1
 have h3:(100000000:ℝ)≤exp 100000:=by
  have:=pow_div_factorial_le_exp (100000:ℝ) (by norm_num) 2
  norm_num[Nat.factorial]at this
  linarith
 have h4:(10:ℝ)^16≤Fintype.card V:=by
  have:=pow_div_factorial_le_exp (exp 100000) (exp_pos _).le 2
  have h5:(100000000:ℝ)^2≤exp 100000^2:=pow_le_pow_left₀ (by norm_num) h3 2
  have h6:=pow_div_factorial_le_exp (exp 100000) (exp_pos _).le 3
  have h7:(100000000:ℝ)^3≤exp 100000^3:=pow_le_pow_left₀ (by norm_num) h3 3
  norm_num[Nat.factorial]at h6
  linarith
 exact⟨hs,h9,by exact_mod_cast h4,h3.trans h1,h2⟩
lemma sn{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{U:ℕ}
  (h:exp (exp 100000)≤Fintype.card V)(hU:1≤U)(hs:∀g∈S,g⁻¹∈S)(h9:ue S)
  (hv:4*(⌈log (Fintype.card V)^4⌉₊:ℝ)*log (Fintype.card V)≤log #((insert 1 S)^U))
  (hl:∃w:Perm V→ℝ,(∀g,0≤w g∧w g⁻¹=w g∧(w g≠0→ g∈(insert 1 S)^U))∧
    ∑g,w g=1∧∀x:Fin ⌈log (Fintype.card V)^4⌉₊↪V,
     ∑y:Fin ⌈log (Fintype.card V)^4⌉₊↪V,
     |(∑ g, if ∀ i, g (x i) = y i then w g else 0) -
       1/Fintype.card (Fin ⌈log (Fintype.card V)^4⌉₊↪V)| ≤
       2*exp (-10*⌈log (Fintype.card V)^4⌉₊)):nT S U:=
 have hf:=sm h hs h9
 ⟨hf,hU,(iq hf.b4).mpr hv,(qY _ _ _).mpr hl⟩
lemma jg{V:Type}[Fintype V][DecidableEq V](p:an V)(k:ℕ):
  b8 p k↔∀j≤k,∀x y:Fin j↪V, |Fintype.card (Fin j↪V)*
    (∑g,if∀i,g (x i)=y i then p.w g else 0)-1| ≤
      (Fintype.card V:ℝ)^(-100*k:ℝ):=by
 unfold b8 dW.ja an.aP
 simp only[qg]
lemma lO{V:Type}[Fintype V][DecidableEq V](S:Finset (Perm V))(W k:ℕ):
  dg S W k↔∃w:Perm V→ℝ,(∀g,0≤w g∧(w g≠0→ g∈(insert 1 S)^W))∧
   ∑g,w g=1∧∀j≤k,∀x y:Fin j↪V, |Fintype.card (Fin j↪V)*
    (∑g,if∀i,g (x i)=y i then w g else 0)-1| ≤
      (Fintype.card V:ℝ)^(-100*k:ℝ):=by
 constructor
 ·rintro⟨p,h1,h2⟩
  exact⟨p.w,fun g=>⟨p.aN g,fun h=>dK S W▸h1 g h⟩,p.a6,
   (jg _ _).mp h2⟩
 ·rintro⟨w,h1,h2,h3⟩
  exact⟨⟨w,fun g=>(h1 g).1,h2⟩,fun g h=>dK S W▸(h1 g).2 h,
   (jg _ _).mpr h3⟩
lemma ss{V:Type}[Fintype V][DecidableEq V](S:Finset (Perm V))(R:ℕ):
  uJ S R↔∃g∈(insert 1 S)^R,g≠1∧
   (Fintype.card V:ℝ)^(1-1/10^160:ℝ)≤#{x | g x=x}:=by
 rw[←dK];rfl
lemma q7{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{W:ℕ}
  (h:∀g∈(insert 1 S)^W,g≠1→51*Fintype.card V<100*#g.support):
  ¬ao.db S W:=by
 rw[qZ]
 rintro⟨g,h1,h2,h3⟩
 exact absurd (h g h1 h2) (by omega)
lemma su{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{W:ℕ}
  (h:0<log (Fintype.card V)):ax S W≤bu (Fintype.card V)↔
    log #((insert 1 S)^W)≤(Fintype.card V:ℝ)^(1/10000:ℝ)*log (Fintype.card V):=by
 rw[←dK,ax,div_le_iff₀ h];rfl
end Br
end ab
end
section
namespace ab
section
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
variable{V:Type}[Fintype V]{i s:ℕ}{vz δ ε:ℝ}
lemma q8{X:Type}[Fintype X](x:X→ℝ)
  (h:(∑a,x a^2)≤1)(a:Finset X)(hz:∀u∉a,x u=0):
  (∑u,x u)^2≤(a.card:ℝ):=by
 rw[←sum_subset (subset_univ a) (fun u _ hu=>hz u hu)]
 have ht:=(sum_mul_sq_le_sq_mul_sq a x (fun _=>(1:ℝ))).trans
  (mul_le_mul_of_nonneg_right (le_trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ a) (fun _ _ _=>sq_nonneg _)) h)
    (sum_nonneg (fun _ _=>sq_nonneg _)))
 simpa using ht
lemma gn{X:Type}[Fintype X](x:X→ℝ)
  (h:(∑a,x a^2)≤1)(a:Finset X)(hz:∀u∉a,x u=0)
  (he:0≤ε)(ha:(a.card:ℝ)≤ε^2*Fintype.card X):
  (∑u,x u)≤ε*√(Fintype.card X:ℝ):=by
 refine le_of_sq_le_sq ?_ (by positivity)
 rw[mul_pow,sq_sqrt (by positivity)]
 exact(q8 x h a hz).trans ha
def f0(v:aa V i→(Fin s→V)→ℝ)(P:aa V i):ℝ:=
 √(∑z,v P z^2)
lemma eJ(v:aa V i→(Fin s→V)→ℝ)(P:aa V i):
  0≤f0 v P:=sqrt_nonneg _
lemma gd(v:aa V i→(Fin s→V)→ℝ)(P:aa V i):
  f0 v P^2=∑z,v P z^2:=sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)
lemma pD(v u:aa V i→(Fin s→V)→ℝ)(g:Perm V)
  (P Q:aa V i):
  |∑z,v P z*u Q (aG (Fin s) g z)| ≤f0 v P*f0 u Q:=by
 apply le_of_sq_le_sq _ (mul_nonneg (eJ _ _) (eJ _ _))
 rw[sq_abs,mul_pow,gd,gd]
 have h:=sum_mul_sq_le_sq_mul_sq univ (v P) (fun z=>u Q (aG (Fin s) g z))
 rw[←Equiv.sum_comp (aG (Fin s) g) (fun z=>u Q z^2)]
 exact h
def sv(A:Finset (aa V i))(v:aa V i→(Fin s→V)→ℝ):Prop:=
 ∀P∈A,∀z,v P z=0
section
variable[DecidableEq V]
def lb(A:Finset (aa V i))(v:aa V i→(Fin s→V)→ℝ):=
 fun P z=>if P∈A then 0 else v P z
lemma kh(A:Finset (aa V i))(v:aa V i→(Fin s→V)→ℝ):
  lb A v+lb (univ\A) v=v:=by
 funext P z
 by_cases h:P∈A<;>simp[lb,h]
lemma cH(A:Finset (aa V i))(v:aa V i→(Fin s→V)→ℝ)
  (hv:(∑P,∑z,v P z^2)≤1):
  (∑P,∑z,lb A v P z^2)≤1:=by
 refine le_trans ?_ hv
 refine sum_le_sum fun P _=>sum_le_sum fun z _=> ?_
 unfold lb
 split
 ·simpa using sq_nonneg (v P z)
 ·exact le_rfl
lemma ld(A:Finset (aa V i))(v:aa V i→(Fin s→V)→ℝ)
  (hv:∀P,a3 aT P (v P))(P:aa V i):
  a3 aT P (lb A v P):=by
 by_cases h:P∈A
 ·change a3 aT P (fun z=>if P∈A then 0 else v P z)
  simp only[if_pos h]
  exact kQ _ _
 change a3 aT P (fun z=>if P∈A then 0 else v P z)
 simpa only[if_neg h]using hv P
lemma qj(A:Finset (aa V i))(v:aa V i→(Fin s→V)→ℝ)
  (hv:(∑P,∑z,v P z^2)≤1)(he:0≤ε)
  (ha:(A.card:ℝ)≤ε^2*Fintype.card (aa V i)):
  (∑P,f0 (lb (univ\A) v) P)≤ε*√(Fintype.card (aa V i):ℝ):=by
 refine gn _ ?_ A ?_ he ha
 ·simp only[gd]
  exact cH _ _ hv
 ·intro P hp
  simp[f0,lb,hp]
end
lemma qk(v:aa V i→(Fin s→V)→ℝ)
  (hv:(∑P,∑z,v P z^2)≤1):
  (∑P,f0 v P)≤1*√(Fintype.card (aa V i):ℝ):=
 gn _ (by simpa only[gd]using hv) univ (by simp) zero_le_one (by simp)
variable[DecidableEq V]{p:an V}
lemma mF(x y:aa V i→ℝ):
  (an.bf V).E (fun g=>∑P,x P*y (ah i g P))=
    (∑P,x P)*(∑Q,y Q)/Fintype.card (aa V i):=by
 rw[an.E]
 conv_lhs=>simp only[mul_sum]
 rw[sum_comm]
 have hh (P:aa V i):(an.bf V).E (fun g=>x P*y (ah i g P))=
   x P*((Fintype.card (aa V i):ℝ)⁻¹*∑Q,y Q):=by
  rw[an.nc,an.gD,←mul_sum]
 change(∑P,(an.bf V).E (fun g=>x P*y (ah i g P)))=_
 simp_rw[hh]
 rw[←sum_mul,div_eq_mul_inv]
 ring
lemma ql(hp:au i p δ)(hi:i≤Fintype.card V)
  (v u:aa V i→(Fin s→V)→ℝ)
  (hv:(∑P,∑z,v P z^2)≤1)(hu:(∑P,∑z,u P z^2)≤1)
  {a b:ℝ}
  (ha:(∑P,f0 v P)≤a*√(Fintype.card (aa V i):ℝ))
  (hb:(∑P,f0 u P)≤b*√(Fintype.card (aa V i):ℝ)):
  |eE i s p v u| ≤δ+a*b:=by
 have h:=hp (f0 v) (f0 u) (by simpa only[gd]using hv)
  (by simpa only[gd]using hu)
 rw[mF]at h
 have hn:0<(Fintype.card (aa V i):ℝ):=by
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
   (Function.Embedding.nonempty_of_card_le (by simpa using hi)))
 have ay:0≤∑P,f0 v P:=sum_nonneg (fun _ _=>eJ _ _)
 have aF:0≤∑P,f0 u P:=sum_nonneg (fun _ _=>eJ _ _)
 have x2:(∑P,f0 v P)*(∑P,f0 u P)/Fintype.card (aa V i)≤a*b:=by
  apply(div_le_iff₀ hn).mpr
  refine(mul_le_mul ha hb aF (ay.trans ha)).trans_eq ?_
  rw[mul_mul_mul_comm,←_root_.sq,sq_sqrt hn.le]
 refine le_trans (b:=p.E (fun g=>∑P,f0 v P*f0 u (ah i g P))) ?_
  (by linarith only[(abs_le.mp h).2,x2])
 unfold eE an.E
 refine(abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _=> ?_)
 rw[abs_mul,abs_of_nonneg (p.aN _)]
 exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
  (sum_le_sum fun P _=>pD _ _ _ _ _)) (p.aN _)
lemma mG(hp:au i p δ)(hi:i≤Fintype.card V)
  (he:0≤ε)(A B:Finset (aa V i))
  (ha:(A.card:ℝ)≤ε^2*Fintype.card (aa V i))
  (hb:(B.card:ℝ)≤ε^2*Fintype.card (aa V i))
  (h:∀v u:aa V i→(Fin s→V)→ℝ,
    (∀P,a3 aT P (v P))→
    (∑P,∑z,v P z^2)≤1→(∑P,∑z,u P z^2)≤1→
    sv A v→sv B u→ |eE i s p v u| ≤vz):
  dh i s p (2*δ+2*ε+vz):=by
 intro v u tb hv hu
 have ay:=ql hp hi _ u (cH (univ\A) _ hv) hu
  (qj A _ hv he ha) (qk _ hu)
 have aF:=ql hp hi _ _ (cH A _ hv) (cH (univ\B) _ hu)
  (qk _ (cH A _ hv)) (qj B _ hu he hb)
 have bz:=h _ _ (ld A _ tb) (cH A _ hv) (cH B _ hu)
  (by intro P hP z;simp[lb,hP]) (by intro P hP z;simp[lb,hP])
 rw[←kh A v,sj,←kh B u,ka,kh B u]
 exact(abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
structure ar(X:Type)[Fintype X]where
 w:X→ℝ
 nn:∀x,0≤w x
 a6:∑x,w x=1
namespace ar
variable{X Y:Type}[Fintype X][Fintype Y]
variable(p:ar X)(q:ar Y)
def E(f:X→ℝ):ℝ:=∑x,p.w x*f x
lemma c7{f g:X→ℝ}(h:∀x,f x≤g x):p.E f≤p.E g:=
 sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (h x) (p.nn x)
lemma mH{f g:X→ℝ}(h:∀x,p.w x≠0→f x≤g x):p.E f≤p.E g:=by
 apply sum_le_sum
 intro x _
 by_cases hh:p.w x=0
 ·simp[hh]
 exact mul_le_mul_of_nonneg_left (h x hh) (p.nn x)
lemma congr{f g:X→ℝ}(h:∀x,f x=g x):p.E f=p.E g:=
 congrArg p.E (funext h)
lemma dS(a:ℝ):p.E (fun _=>a)=a:=by
 rw[E,←sum_mul,p.a6,one_mul]
lemma left(a:ℝ)(f:X→ℝ):p.E (fun x=>a*f x)=a*p.E f:=by
 rw[E,E,mul_sum]
 exact sum_congr rfl fun x _=>mul_left_comm _ _ _
lemma right(a:ℝ)(f:X→ℝ):p.E (fun x=>f x*a)=p.E f*a:=by
 simp only[E,sum_mul,mul_assoc]
lemma uL(f g:X→ℝ):p.E (fun x=>f x+g x)=p.E f+p.E g:=by
 simp only[E,mul_add,sum_add_distrib]
lemma f8(f g:X→ℝ):p.E (fun x=>f x-g x)=p.E f-p.E g:=by
 simp only[E,mul_sub,sum_sub_distrib]
lemma swap(f:X→Y→ℝ):
  p.E (fun x=>q.E (fun y=>f x y))=q.E (fun y=>p.E (fun x=>f x y)):=by
 simp only[E,mul_sum]
 rw[sum_comm]
 exact sum_congr rfl fun y _=>sum_congr rfl fun x _=>mul_left_comm _ _ _
lemma b0(f:X→Y→ℝ):
  p.E (fun x=>∑y,f x y)=∑y,p.E (fun x=>f x y):=by
 simp only[E,mul_sum]
 rw[sum_comm]
lemma abs_le(f:X→ℝ): |p.E f| ≤p.E (fun x=> |f x|):=
 (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _=>by
   rw[abs_mul,abs_of_nonneg (p.nn x)])
lemma aN{f:X→ℝ}(h:∀x,0≤f x):0≤p.E f:=
 (p.dS 0).symm.le.trans (p.c7 h)
lemma dL{f:X→ℝ}{a:ℝ}(h:∀x,f x≤a):p.E f≤a:=
 (p.c7 h).trans_eq (p.dS a)
lemma jv(f:X→ℝ):p.E f^2≤p.E (fun x=>f x^2):=by
 have h:p.E (fun x=>2*p.E f*f x-(p.E f)^2)≤p.E (fun x=>f x^2):=
  p.c7 fun x=>by nlinarith only[sq_nonneg (p.E f-f x)]
 rw[f8,left,dS]at h
 linarith only[h]
lemma prod(f g:X→ℝ):
  p.E f*p.E g=p.E (fun x=>p.E fun y=>f x*g y):=by
 simp only[left,right]
def b5{V:Type}[Fintype V][DecidableEq V](σ:an V):ar (Perm V):=
 ⟨σ.w,σ.aN,σ.a6⟩
lemma cG{V:Type}[Fintype V][DecidableEq V](σ:an V)
  (f:Perm V→ℝ):(b5 σ).E f=σ.E f:=rfl
def eK[Nonempty X]:ar X where
 w _:=(Fintype.card X:ℝ)⁻¹
 nn _:=by positivity
 a6:=by
  have hn:0<(Fintype.card X:ℝ):=by exact_mod_cast Fintype.card_pos
  rw[sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
lemma uM[Nonempty X](f:X→ℝ):
  eK.E f=(∑x,f x)/Fintype.card X:=by
 rw[E,div_eq_inv_mul,mul_sum]
 rfl
def oI(t:X→ar Y):ar (X×Y) where
 w xy:=p.w xy.1*(t xy.1).w xy.2
 nn xy:=mul_nonneg (p.nn _) ((t _).nn _)
 a6:=by simp only[Fintype.sum_prod_type,←mul_sum,a6,mul_one]
lemma sw(t:X→ar Y)(f:X×Y→ℝ):
  (p.oI t).E f=p.E fun x=>(t x).E fun y=>f (x,y):=by
 simp only[E,oI,Fintype.sum_prod_type,mul_sum,mul_assoc]
end ar
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
variable{V R X:Type}[Fintype V][Fintype R][Fintype X]{i s:ℕ}
structure ew(V R X:Type)[Fintype R][Fintype X](i:ℕ)where
 dj:ar R
 inner:R→ar X
 f1:R→X→Perm V
 iW:R→Perm V
 aJ:R→X→aa V i→ℝ
 tz:R→aa V i→Prop
 aV:R→ℝ
 b4:∀r,0<aV r
 eR:∀r x P,aJ r x P≠0→tz r P∧ah i (f1 r x) P=ah i (iW r) P
abbrev jh (V:Type) (s:ℕ):=(Fin s→V)→ℝ
abbrev aO (V:Type) (i s:ℕ):=aa V i→jh V s
def aw(v:jh V s):ℝ:=∑z,v z^2
def fp(v u:jh V s)(d:Perm V):ℝ:=
 ∑z,v z*u (aG (Fin s) d z)
lemma ki(v u:jh V s)(γ d:Perm V):
  fp v u (γ*d)=
   ∑z,v (aG (Fin s) d⁻¹ z)*u (aG (Fin s) γ z):=by
 apply Fintype.sum_equiv (aG (Fin s) d)
 intro z
 have h:aG (Fin s) d⁻¹ (aG (Fin s) d z)=z:=
  (aG (Fin s) d).symm_apply_apply z
 rw[h]
 rfl
lemma q9(u:jh V s)(d:Perm V):
  fp (fun _=>0) u d=0:=by simp[fp]
omit [Fintype V]in
lemma v9(a b:Perm V)(P:aa V i):
  ah i (a*b) P=ah i a (ah i b P):=rfl
namespace ew
open scoped Classical
variable(A:ew V R X i)
def kj(r:R)(S:aa V i):ℝ:=
 if A.tz r S then(A.aV r)⁻¹ else 0
def dq(r:R)(g:Perm V)(P:aa V i)(v:jh V s):jh V s:=
 fun z=>(A.inner r).E fun x=>A.aJ r x (ah i g P)*
  v (aG (Fin s) (A.f1 r x*g)⁻¹ z)
def sx(r:R)(g γ:Perm V)(P:aa V i)(v:jh V s)(u:aO V i s):ℝ:=
 (A.inner r).E fun x=>A.aJ r x (ah i g P)*
   fp v (u (ah i (γ*(A.f1 r x*g)) P)) (γ*(A.f1 r x*g))
lemma tA(r:R)(g γ:Perm V)(P:aa V i)(v:jh V s)(u:aO V i s):
  A.sx r g γ P v u=
   fp (A.dq r g P v) (u (ah i (γ*A.iW r*g) P)) γ:=by
 simp only[sx,ki v _ γ,v9]
 simp only[fp,dq,←ar.right,←ar.b0]
 apply ar.congr
 intro x
 rw[mul_sum]
 apply sum_congr rfl
 intro z _
 by_cases he:A.aJ r x (ah i g P)=0
 ·simp[he]
 rw[(A.eR r x _ he).2,mul_assoc]
lemma pE(r:R)(g γ:Perm V)(P:aa V i)
  (v:jh V s)(u:aO V i s)(t:ℝ)(ht:0≤t):
  t* |A.sx r g γ P v u| ≤
   t^2*(A.kj r (ah i g P)*aw (u (ah i (γ*A.iW r*g) P)))+
   A.aV r*aw (A.dq r g P v):=by
 rw[tA]
 let a:=A.dq r g P v
 let b:=u (ah i (γ*A.iW r*g) P)
 have hd:=A.b4 r
 by_cases h:A.tz r (ah i g P)
 ·rw[kj,if_pos h]
  have hb:aw b=∑z,b (aG (Fin s) γ z)^2:=
   (Equiv.sum_comp (aG (Fin s) γ) (fun z=>b z^2)).symm
  change t* |∑z,a z*b (aG (Fin s) γ z)| ≤
   t^2*((A.aV r)⁻¹*aw b)+A.aV r*(∑z,a z^2)
  refine(mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw[hb,mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun z _=> ?_
  let c:=b (aG (Fin s) γ z)
  change t* |a z*c| ≤t^2*((A.aV r)⁻¹*c^2)+A.aV r*a z^2
  apply(mul_le_mul_iff_right₀ hd).mp
  have he:=sq_nonneg (A.aV r* |a z| -t*|c|)
  rw[sub_sq,mul_pow,mul_pow,sq_abs,sq_abs]at he
  rw[abs_mul]
  have ay:A.aV r*(t^2*((A.aV r)⁻¹*c^2))=t^2*c^2:=by
   field_simp
  rw[mul_add,ay]
  nlinarith only[he,sq_nonneg (t*c),sq_nonneg (A.aV r*a z)]
 ·have hv:A.dq r g P v=fun _=>0:=by
   funext z
   have he (x:X):A.aJ r x (ah i g P)=0:=
    by_contra fun b6=>h (A.eR r x _ b6).1
   simp only[dq,he,zero_mul,ar.dS]
  simp[hv,q9,kj,h,aw]
variable[DecidableEq V]
def ey(d:an V)(l:aa V i→ℝ):Prop:=
 ∀(S:aa V i) (f:Perm V→ℝ),
  A.dj.E (fun r=>(A.inner r).E fun x=>A.aJ r x S*f (A.f1 r x))=
     l S*(ar.b5 d).E f
def bL(P:aa V i)(v:jh V s)(σ:an V):ℝ:=
 (ar.b5 σ).E fun g=>A.dj.E fun r=>
   A.aV r*aw (A.dq r g P v)
def dk(Q:aa V i)(σ:an V):ℝ:=
 (ar.b5 σ).E fun γ=>A.dj.E fun r=>
   A.kj r (ah i (A.iW r)⁻¹ (ah i γ⁻¹ Q))
end ew
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{i s:ℕ}
def bS(σ d:an V):=(σ.ds d).ds σ
def cW(σ d:an V)(v u:aO V i s)(l:aa V i→ℝ):ℝ:=
 (ar.b5 σ).E fun g=>(ar.b5 σ).E fun γ=>(ar.b5 d).E fun a=>
   ∑P,l (ah i g P)*
    fp (v P) (u (ah i (γ*(a*g)) P)) (γ*(a*g))
lemma mI(σ d:an V)(v u:aO V i s):
  eE i s (bS σ d) v u=cW σ d v u (fun _=>1):=by
 rw[eE,bS,an.g8,an.g8]
 unfold cW
 simp only[one_mul]
 apply congrArg σ.E
 funext g
 exact ar.swap (ar.b5 d) (ar.b5 σ) _
def e5(l:aa V i→ℝ)(v:aO V i s)(g:Perm V):=
 ∑P,(l (ah i g P)-1)^2*aw (v P)
omit [DecidableEq V]in
lemma kl(v u:aO V i s)(g w:Perm V)(l:aa V i→ℝ)
  (t:ℝ)(ht:0≤t)(hu:(∑P,∑z,u P z^2)≤1):
  t* |∑P,(l (ah i g P)-1)*fp (v P) (u (ah i w P)) w| ≤
   e5 l v g+t^2:=by
 have hh:=mul_le_mul_of_nonneg_left ((mC u w).trans_le hu) (sq_nonneg t)
 rw[mul_one]at hh
 refine le_trans ?_ (add_le_add le_rfl hh)
 unfold e5 fp aw
 simp only[mul_sum,←sum_add_distrib]
 refine(mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
 rw[mul_sum]
 apply sum_le_sum
 intro P _
 refine(mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
 rw[mul_sum]
 apply sum_le_sum
 intro z _
 let a:=(l (ah i g P)-1)*v P z
 let b:=u (ah i w P) (aG (Fin s) w z)
 rw[←mul_assoc,←mul_pow,←mul_pow]
 change t* |a*b| ≤a^2+(t*b)^2
 rw[abs_mul]
 have ay:=sq_nonneg (|a|-t*|b|)
 rw[sub_sq,mul_pow,sq_abs,sq_abs]at ay
 linarith only[ay,
  mul_nonneg ht (mul_nonneg (abs_nonneg a) (abs_nonneg b))]
lemma jr(σ d:an V)(v u:aO V i s)(l:aa V i→ℝ)
  {t:ℝ}(ht:0≤t)(hu:(∑P,∑z,u P z^2)≤1):
  t* |cW σ d v u l-eE i s (bS σ d) v u| ≤
   (ar.b5 σ).E (e5 l v)+t^2:=by
 rw[mI]
 simp only[cW,←ar.f8,←sum_sub_distrib,←sub_mul]
 refine(mul_le_mul_of_nonneg_left (ar.abs_le _ _) ht).trans ?_
 rw[←ar.left,←ar.dS (ar.b5 σ) (t^2),←ar.uL]
 refine ar.c7 _ fun g=> ?_
 refine(mul_le_mul_of_nonneg_left (ar.abs_le _ _) ht).trans ?_
 rw[←ar.left]
 refine ar.dL _ fun γ=> ?_
 refine(mul_le_mul_of_nonneg_left (ar.abs_le _ _) ht).trans ?_
 rw[←ar.left]
 exact ar.dL _ fun a=>kl _ _ _ _ _ _ ht hu
lemma sy(σ d:an V)(v u:aO V i s)(l:aa V i→ℝ)
  {t:ℝ}(ht:0<t)(hu:(∑P,∑z,u P z^2)≤1)
  (he:(ar.b5 σ).E (e5 l v)≤t^2):
  |eE i s (bS σ d) v u| ≤ |cW σ d v u l| +2*t:=by
 have ay:=jr σ d v u l ht.le hu
 have aF: |cW σ d v u l-eE i s (bS σ d) v u| ≤2*t:=by
  apply(mul_le_mul_iff_right₀ ht).mp
  linarith only[ay,he]
 linarith only[aF,abs_sub_abs_le_abs_sub (eE i s (bS σ d) v u) (cW σ d v u l),
  le_abs_self (|eE i s (bS σ d) v u|-|cW σ d v u l|),
  abs_sub_comm (eE i s (bS σ d) v u) (cW σ d v u l)]
lemma lf(σ:an V)(v:aO V i s)(l:aa V i→ℝ)
  {t:ℝ}(hv:(∑P,∑z,v P z^2)≤1)
  (h:∀P,(∀z,v P z=0)∨
    (ar.b5 σ).E (fun g=>(l (ah i g P)-1)^2)≤t^2):
  (ar.b5 σ).E (e5 l v)≤t^2:=by
 unfold e5
 rw[ar.b0]
 refine le_trans (b:=t^2*∑P,aw (v P)) ?_ ?_
 ·rw[mul_sum]
  apply sum_le_sum
  intro P _
  rw[ar.right]
  rcases h P with hz | hp
  ·simp[aw,hz]
  exact mul_le_mul_of_nonneg_right hp (sum_nonneg fun _ _=>sq_nonneg _)
 exact mul_le_of_le_one_right (sq_nonneg _) hv
end
end ag.al
end
section
namespace ag.al
open Real Finset Equiv ai br aj ak aL
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]
variable{i s j k:ℕ}{p:an V}{δ:ℝ}
lemma ez(q p:an V)(f:Perm V→ℝ):
  (p.ds q).E f=q.E fun h=>p.E fun g=>f (h*g):=by
 rw[an.g8]
 simp only[an.E,mul_sum]
 rw[sum_comm]
 exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>mul_left_comm _ _ _
lemma au.ds (h:au i p δ)(q:an V):
  au i (p.ds q) δ:=by
 intro x y hx hy
 rw[←an.gC q,ez,ez,←an.p7]
 apply an.nd
 intro a
 simp only[bJ]
 apply h x (fun z=>y (ah i a z)) hx
 exact(Equiv.sum_comp (ah i a) (fun z=>y z^2)).trans_le hy
lemma km(h:b8 p k)(hi:i≤k)(d:an V):
  au i (bS p d) ((Fintype.card V:ℝ)^(-100*(k:ℝ))):=
 ((jq (by positivity) (h i hi)).ds d).ds p
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace ew
variable{V X R:Type}[Fintype V][Fintype X][Fintype R][DecidableEq V]{i s:ℕ}{l:aa V i→ℝ}{σ d:an V}{A:ew V R X i}
def f2(A:ew V R X i)(σ:an V)(v u:aO V i s):=
 (ar.b5 σ).E fun g=>(ar.b5 σ).E fun γ=>
   A.dj.E fun r=>∑P,A.sx r g γ P (v P) u
lemma nX(ha:A.ey d l)(v u:aO V i s):
  A.f2 σ v u=cW σ d v u l:=by
 apply ar.congr
 intro g
 apply ar.congr
 intro γ
 rw[ar.b0,ar.b0]
 apply sum_congr rfl
 intro P _
 rw[ar.left]
 exact ha _ (fun a=>fp (v P) (u (ah i (γ*(a*g)) P)) (γ*(a*g)))
omit [DecidableEq V]in
lemma ra(r:R)(g γ:Perm V)(u:aO V i s):
  (∑P,A.kj r (ah i g P)*aw (u (ah i (γ*A.iW r*g) P)))=
   ∑Q,A.kj r (ah i (A.iW r)⁻¹ (ah i γ⁻¹ Q))*aw (u Q):=by
 refine Fintype.sum_equiv (ah i (γ*A.iW r*g)) _ _ fun P=> ?_
 rw[←v9,←v9,mul_assoc γ,mul_assoc (A.iW r)⁻¹,inv_mul_cancel_left,inv_mul_cancel_left]
lemma pF(u:aO V i s)(g:Perm V):
  ((ar.b5 σ).E fun γ => A.dj.E fun r => ∑ P,
    A.kj r (ah i g P)*aw (u (ah i (γ*A.iW r*g) P)))=
    ∑Q,A.dk Q σ*aw (u Q):=by
 simp_rw[ra,ar.b0,ar.right]
 rfl
lemma kn(A:ew V R X i)(σ:an V)(v u:aO V i s)
  (t:ℝ)(ht:0≤t):
  t* |A.f2 σ v u| ≤
   t^2*(∑Q,A.dk Q σ*aw (u Q))+∑P,A.bL P (v P) σ:=by
 let f (g:Perm V) (r:R) (P:aa V i):=A.aV r*aw (A.dq r g P (v P))
 let L (g γ:Perm V) (r:R) (P:aa V i):=
  A.kj r (ah i g P)*aw (u (ah i (γ*A.iW r*g) P))
 have hu (g γ:Perm V) (r:R):
   t* |∑P,A.sx r g γ P (v P) u| ≤t^2*(∑P,L g γ r P)+∑P,f g r P:=by
  refine(mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw[mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun P _=>A.pE _ _ _ _ _ _ _ ht
 unfold f2
 refine(mul_le_mul_of_nonneg_left (ar.abs_le _ _) ht).trans ?_
 rw[←ar.left]
 have hm:(∑P,A.bL P (v P) σ)=
   (ar.b5 σ).E (fun g=>A.dj.E (fun r=>∑P,f g r P)):=by
  simp_rw[ar.b0]
  rfl
 rw[hm,←ar.dS (ar.b5 σ) (t^2*∑Q,A.dk Q σ*aw (u Q)),←ar.uL]
 apply ar.c7
 intro g
 refine(mul_le_mul_of_nonneg_left (ar.abs_le _ _) ht).trans ?_
 rw[←ar.left,←pF u g,←ar.left,
  ←ar.dS (ar.b5 σ) (A.dj.E (fun r=>∑P,f g r P)),←ar.uL]
 apply ar.c7
 intro γ
 refine(mul_le_mul_of_nonneg_left (ar.abs_le _ _) ht).trans ?_
 rw[←ar.left,←ar.left,←ar.uL]
 exact ar.c7 _ (hu g γ)
lemma lg(ha:A.ey d l)(v u:aO V i s)
  {t:ℝ}(ht:0<t)
  (hv:(∑P,∑z,v P z^2)≤1)(hu:(∑P,∑z,u P z^2)≤1)
  (hi:∀P,(∀z,v P z=0)∨(ar.b5 σ).E (fun g=>(l (ah i g P)-1)^2)≤t^2)
  (hl:∀Q,(∀z,u Q z=0)∨A.dk Q σ≤2)
  (hr:∀P,A.bL P (v P) σ≤t^2*aw (v P)):
  |eE i s (bS σ d) v u| ≤5*t:=by
 refine(sy σ d v u l ht hu (lf σ v l hv hi)).trans ?_
 rw[←nX ha]
 have ay:(∑Q,A.dk Q σ*aw (u Q))≤2:=by
  refine le_trans (b:=2*∑Q,aw (u Q)) ?_ (mul_le_of_le_one_right (by norm_num) hu)
  rw[mul_sum]
  apply sum_le_sum
  intro Q _
  rcases hl Q with h|h
  ·simp[aw,h]
  exact mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _=>sq_nonneg _)
 have aF:(∑P,A.bL P (v P) σ)≤t^2:=by
  refine le_trans (b:=t^2*∑P,aw (v P)) ?_ (mul_le_of_le_one_right (sq_nonneg _) hv)
  rw[mul_sum]
  exact sum_le_sum fun P _=>hr P
 apply(mul_le_mul_iff_right₀ ht).mp
 linarith only[A.kn σ v u t ht.le,aF,mul_le_mul_of_nonneg_left ay (sq_nonneg t)]
lemma pG(P:aa V i)(v:jh V s)(hv:∀z,v z=0):
  A.bL P v σ=0:=by
 simp[bL,aw,dq,hv,ar.dS]
lemma lh(ha:A.ey d l)
  {t δ:ℝ}(ht:0<t)(hi:i≤Fintype.card V)
  (hp:au i (bS σ d) δ)
  (I O:Finset (aa V i))
  (jt:(I.card:ℝ)≤t^2*Fintype.card (aa V i))
  (x3:(O.card:ℝ)≤t^2*Fintype.card (aa V i))
  (he:∀P∉I,(ar.b5 σ).E (fun g=>(l (ah i g P)-1)^2)≤t^2)
  (hl:∀Q∉O,A.dk Q σ≤2)
  (hr:∀P∉I,∀v:jh V s,a3 aT P v→
    A.bL P v σ≤t^2*aw v):
  dh i s (bS σ d) (2*δ+7*t):=by
 rw[show 2*δ+7*t=2*δ+2*t+5*t by ring]
 refine mG hp hi ht.le I O jt x3 ?_
 intro v u hh hv hu xk x4
 apply lg ha v u ht hv hu
 ·exact fun P=>(em (P∈I)).imp (xk P) (he P)
 ·exact fun Q=>(em (Q∈O)).imp (x4 Q) (hl Q)
 ·intro P
  by_cases h:P∈I
  ·rw[pG _ _ (xk P h)]
   exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _=>sq_nonneg _)
  exact hr _ h _ (hh P)
end ew
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
variable{V X R:Type}[Fintype V][Fintype X][Fintype R][DecidableEq V]{i s:ℕ}
def c2(i:ℕ)(H:Finset V):ℝ:=
 (H.card.descFactorial i:ℝ)/(Fintype.card V).descFactorial i
omit [DecidableEq V]in
lemma gK(H:Finset V):0≤c2 i H:=by
 unfold c2
 positivity
omit [DecidableEq V]in
lemma uN(H:Finset V):c2 i H≤1:=by
 have he:(H.card.descFactorial i:ℝ)≤(Fintype.card V).descFactorial i:=by
  norm_cast
  induction i with
  | zero=>simp
  | succ i ih=>
   rw[Nat.descFactorial_succ,Nat.descFactorial_succ]
   exact Nat.mul_le_mul (Nat.sub_le_sub_right (card_le_univ H) _) ih
 unfold c2
 exact div_le_one_of_le₀ he (by positivity)
omit [DecidableEq V]in
lemma ix(H:Finset V)(h:i≤H.card):0<c2 i H:=
 div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h))
  (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (h.trans (card_le_univ H))))
def bu(H:Finset V)(P:aa V i):ℝ:=if∀j,P j∈H then 1 else 0
omit [Fintype V]in
lemma ko(B C:Finset V)(P:aa V i):
  bu (B∩C) P=bu B P*bu C P:=by
 simp only[bu,mem_inter,forall_and]
 split_ifs<;>simp_all
def iX(H:Finset V)(P:aa V i):=bu H P/c2 i H
structure cP(V R X:Type)[Fintype R][Fintype X](i:ℕ)where
 dj:ar R
 inner:R→ar X
 f1:R→X→Perm V
 iW:R→Perm V
 U:R→Finset V
 F:R→X→Finset V
 sA:∀r x,i≤(F r x).card
 bR:∀r,i≤(U r).card
 f8:∀r x,F r x⊆U r
 mJ:∀r x y,y∈F r x→f1 r x y=iW r y
def test(σ:an V)(H:Finset V)(w:Perm V)(P:aa V i)(v:jh V s):=
 (ar.b5 σ).E fun g=>bu H (ah i g P)*fp v v (g⁻¹*w*g)
namespace cP
variable(A:cP V R X i)
def fq:ew V R X i where
 dj:=A.dj
 inner:=A.inner
 f1:=A.f1
 iW:=A.iW
 tz r P:=∀j,P j∈A.U r
 aJ r x:=iX (A.F r x)
 aV r:=c2 i (A.U r)
 b4 r:=ix _ (A.bR r)
 eR r x P hh:=by
  have h:∀j,P j∈A.F r x:=by
   by_contra h
   exact hh (by simp[iX,bu,h])
  exact⟨fun j=>A.f8 r x (h j),Function.Embedding.ext fun j=>A.mJ r x _ (h j)⟩
def d9(r:R)(x y:X):Finset V:=A.F r x∩A.F r y
def kp(r:R)(x y:X):=(A.f1 r y)⁻¹*A.f1 r x
omit [Fintype V]in
lemma cz(r:R)(x y:X)(z:V)(hz:z∈A.d9 r x y):
  A.kp r x y z=z:=by
 obtain⟨hx,hy⟩:=mem_inter.mp hz
 change(A.f1 r y).symm (A.f1 r x z)=z
 rw[A.mJ _ _ _ hx,←A.mJ _ _ _ hy,Equiv.symm_apply_apply]
def aS(r:R)(x y:X):=
 c2 i (A.U r)/(c2 i (A.F r x)*c2 i (A.F r y))
omit [DecidableEq V]in
lemma c1(r:R)(x y:X):0≤A.aS r x y:=
 div_nonneg (gK _) (mul_nonneg (gK _) (gK _))
lemma tB(r:R)(P:aa V i):A.fq.kj r P=iX (A.U r) P:=by
 by_cases h:∀j,P j∈A.U r<;>simp[fq,ew.kj,iX,bu,h]
def eC (f:R→X→X→ℝ):=
 A.dj.E fun r=>(A.inner r).E fun x=>(A.inner r).E fun y=>f r x y
omit [Fintype V] [DecidableEq V]in
lemma rb{a b:R→X→X→ℝ}(h:∀r x y,a r x y≤b r x y):
  A.eC a≤A.eC b:=
 A.dj.c7 fun r=>(A.inner r).c7 fun x=>(A.inner r).c7 (h r x)
lemma iY (r : R) (g : Perm V) (P : aa V i) (v : jh V s) :
  A.fq.aV r*aw (A.fq.dq r g P v)=
   (A.inner r).E fun x=>(A.inner r).E fun y=>
     A.aS r x y*(bu (A.d9 r x y) (ah i g P)*
          fp v v (g⁻¹*A.kp r x y*g)):=by
 change c2 i (A.U r)*(∑z,((A.inner r).E fun x=>
  iX (A.F r x) (ah i g P)*
   v (aG (Fin s) (A.f1 r x*g)⁻¹ z))^2)=_
 simp only[_root_.sq,ar.prod]
 simp only[←ar.b0,←ar.left]
 apply ar.congr
 intro x
 apply ar.congr
 intro y
 have he:g⁻¹*A.kp r x y*g=(A.f1 r y*g)⁻¹*(A.f1 r x*g):=by
  rw[kp,mul_inv_rev]
  simp only[mul_assoc]
 rw[he,ki,d9,ko]
 simp only[mul_sum,aS,iX,div_eq_mul_inv,mul_inv]
 exact sum_congr rfl fun z _=>by ring
lemma kq(P:aa V i)(v:jh V s)(σ:an V):
  A.fq.bL P v σ=A.eC fun r x y=>
   A.aS r x y*test σ (A.d9 r x y) (A.kp r x y) P v:=by
 change(ar.b5 σ).E (fun g=>A.dj.E (fun r=>
  A.fq.aV r*aw (A.fq.dq r g P v)))=_
 simp_rw[iY]
 rw[ar.swap]
 apply ar.congr
 intro r
 rw[ar.swap]
 apply ar.congr
 intro x
 rw[ar.swap]
 simp only[ar.left,test]
end cP
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
variable{V X R:Type}[Fintype V][Fintype X][Fintype R][DecidableEq V]{i s:ℕ}
def d7(σ:an V)(H:Finset V)(w:Perm V)(P:aa V i)
  (z u:Fin s→V):ℝ:=
 (ar.b5 σ).E fun g=>
   if aG (Fin s) w (aG (Fin s) g z)=aG (Fin s) g u
    then bu H (ah i g P)else 0
open scoped Classical in
def dA(σ:an V)(H:Finset V)(w:Perm V)(P:aa V i)
  (z u:Fin s→V):ℝ:=
 if fJ (aT P) z∧fJ (aT P) u then d7 σ H w P z u else 0
lemma lj(σ:an V)(H:Finset V)(w:Perm V)(P:aa V i)
  (v:jh V s)(hv:a3 aT P v):
  test σ H w P v=∑z,∑u,v z*v u*dA σ H w P z u:=by
 have ay (z u:Fin s→V):
   v z*v u*dA σ H w P z u=v z*v u*d7 σ H w P z u:=by
  by_cases hz:fJ (aT P) z
  ·by_cases hu:fJ (aT P) u
   ·simp[dA,hz,hu]
   simp[hv.1 _ hu]
  simp[hv.1 _ hz]
 simp only[ay,d7,test,←ar.left,←ar.b0]
 apply ar.congr
 intro g
 rw[fp,mul_sum]
 apply sum_congr rfl
 intro z _
 let f:=aG (Fin s) g
 let y:=aG (Fin s) (g⁻¹*w*g) z
 have he (u:Fin s→V):
   aG (Fin s) w (aG (Fin s) g z)=aG (Fin s) g u↔y=u:=
  (f.symm_apply_eq).symm
 simp only[he,mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
 exact mul_comm _ _
def ed(σ:an V)(H:Finset V)(w:Perm V)(P:aa V i)
  (z u:Fin s→V):ℝ:=
 dA σ H w P z u-dA (an.bf V) H w P z u
def iZ(σ:an V)(i s:ℕ)(ε:ℝ):Prop:=
 ∀H:Finset V,∀w:Perm V,∀z u:Fin s→V,
  (∑P:aa V i,ed σ H w P z u^2)≤Fintype.card (aa V i)*ε^2
omit [DecidableEq V]in
lemma mK(v:jh V s)(B:(Fin s→V)→(Fin s→V)→ℝ):
  (∑z,∑u,v z*v u*B z u)^2≤
    aw v^2*∑z,∑u,B z u^2:=by
 have h:=sum_mul_sq_le_sq_mul_sq univ
  (fun p:(Fin s→V)×(Fin s→V)=>v p.1*v p.2)
  (fun p=>B p.1 p.2)
 simp only[Fintype.sum_prod_type,mul_pow,←mul_sum,←sum_mul]at h
 rw[_root_.sq (aw v)]
 exact h
namespace cP
variable(A:cP V R X i)(σ:an V)
def iy(P:aa V i)(z u:Fin s→V):=
 A.eC fun r x y=>A.aS r x y*ed σ (A.d9 r x y) (A.kp r x y) P z u
def fT (s:ℕ)(P:aa V i):=
 ∑z:Fin s→V,∑u:Fin s→V,A.iy σ P z u^2
lemma pH(P:aa V i)(v:jh V s)(hv:a3 aT P v):
  A.fq.bL P v σ-A.fq.bL P v (an.bf V)=
   ∑z,∑u,v z*v u*A.iy σ P z u:=by
 rw[kq,kq]
 simp only[eC,←ar.f8,←mul_sub,lj _ _ _ _ _ hv,←sum_sub_distrib]
 simp only[mul_sum,ar.b0]
 apply sum_congr rfl
 intro z _
 apply sum_congr rfl
 intro u _
 simp only[iy,eC,←ar.left,ed]
 apply ar.congr
 intro r
 apply ar.congr
 intro x
 apply ar.congr
 intro y
 ring
lemma kr(P:aa V i)(v:jh V s)(hv:a3 aT P v)
  {ε:ℝ}(he:0≤ε)(hc:A.fT σ s P≤ε^2):
  A.fq.bL P v σ≤A.fq.bL P v (an.bf V)+ε*aw v:=by
 rw[add_comm,←sub_le_iff_le_add,pH A σ P v hv]
 have hn:0≤aw v:=sum_nonneg fun _ _=>sq_nonneg _
 apply le_of_sq_le_sq _ (mul_nonneg he hn)
 rw[mul_comm,mul_pow]
 exact(mK v (A.iy σ P)).trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
omit [Fintype V] [DecidableEq V]in
lemma tC (f:R→X→X→ℝ):
  A.eC f^2≤A.eC (fun r x y=>f r x y^2):=
 (A.dj.jv _).trans (A.dj.c7 fun r=>
   ((A.inner r).jv _).trans ((A.inner r).c7 fun _=>(A.inner r).jv _))
lemma nY(z u:Fin s→V){ε M:ℝ}(hs:iZ σ i s ε)
  (ha:∀r x y,A.aS r x y≤M):
  (∑P,A.iy σ P z u^2)≤M^2*(Fintype.card (aa V i)*ε^2):=by
 refine(sum_le_sum (s:=univ) fun P _=>A.tC (fun r x y=>
  A.aS r x y*ed σ (A.d9 r x y) (A.kp r x y) P z u)).trans ?_
 simp only[eC,←ar.b0]
 apply ar.dL
 intro r
 apply ar.dL
 intro x
 apply ar.dL
 intro y
 simp only[mul_pow,←mul_sum]
 refine mul_le_mul (pow_le_pow_left₀ (A.c1 _ _ _) (ha _ _ _) 2) (hs _ _ z u)
  (sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _)
lemma pI{ε M:ℝ}(hs:iZ σ i s ε)
  (ha:∀r x y,A.aS r x y≤M):
  (∑P,A.fT σ s P)≤
    Fintype.card (aa V i)*((Fintype.card V:ℝ)^s*M*ε)^2:=by
 unfold fT
 rw[sum_comm]
 let B:=M^2*(Fintype.card (aa V i)*ε^2)
 refine le_trans (b:=∑_:Fin s→V,∑_:Fin s→V,B) ?_ ?_
 ·refine sum_le_sum fun z _=> ?_
  rw[sum_comm]
  exact sum_le_sum fun u _=>A.nY σ z u hs ha
 simp only[sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,B]
 exact le_of_eq (by ring)
end cP
end
end ag.al
end
end
section
section
namespace ag
open Real Equiv aq aH ao ao.bd br ai al
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
variable{n R W U k:ℕ}{p:an V}{δ:ℝ}
def iz(q:an V)(k J s:ℕ)(t:ℝ):Prop:=
 ∀j,k<j→j≤J→∀δ:ℝ,0≤δ→
  au (j-s) q δ→dh (j-s) s q (2*δ+7*t)
def ks (S : Finset (Perm V)) (W k : ℕ) : Prop :=
 let n:=Fintype.card V
 let L:=log n
 ∃r:ℝ,(10:ℝ)^20≤r∧r≤2*L^((1:ℝ)/12)∧
  ∀V':ℕ,W≤V'→(V':ℝ)≤r^20*W→
   ((aD S (V'+11*W)).card:ℝ) ≤
     ((aD S V').card:ℝ)*(n:ℝ)^(ax S W/(4*r^8))→
   ∃σ d:an V,b8 σ k∧σ.aK S W∧d.aK S V'∧
        iz (bS σ d) k ⌊r*k⌋₊ (k/100)
         ((n:ℝ)^(-(1/10^8:ℝ)*(r^12)⁻¹*k))
def sB(mL:ℕ):Prop:=
 ∀{X:Type} [Fintype X] [DecidableEq X] (S:Finset (Perm X)) (U W k:ℕ),
  mL≤Fintype.card X→nT S U→U≤W→uJ S W→
  dc (Fintype.card X)≤k→(k:ℝ)≤bu (Fintype.card X)→
  ax S W≤bu (Fintype.card X)→dg S W k→
  ((aD S (30*W)).card:ℝ)≤((aD S W).card:ℝ)^(1+(1:ℝ)/10^26)→
  ¬db S (30*W)→ks S W k
end
end ag
end
section
namespace ag
open Real Equiv aq aH ao ao.bd br ai al
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
variable{n R W U k:ℕ}{p:an V}{δ:ℝ}
variable{J s:ℕ}{t:ℝ}
lemma nZ(hb:iz p k J s t)(ht:0≤t)
  (b6:∀i,i≤k→au i p t)(hs:1≤ s)(tp:s≤k)(m:ℕ):
  ∀j,j≤J→j≤k+m*s→au j p (9^m*t):=by
 induction m with
 | zero=>
  intro j _ hj
  simpa only[pow_zero,one_mul]using b6 j (by simpa using hj)
 | succ m ih=>
  intro j hj hu
  have hl:t≤9^m*t:=le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))
  have oC:2*(9^m*t)+7*t≤9^(m+1)*t:=by rw[pow_succ];linarith only[hl]
  have hm:t≤9^(m+1)*t:=le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))
  rcases le_or_gt j k with wM|wM
  ·exact(b6 _ wM).mE hm
  refine ke (by positivity) ((b6 k le_rfl).mE hm) ?_ wM.le
  intro l hk x5
  rw[Nat.succ_mul]at hu
  have hh:=hb l hk (x5.trans hj) _ (by positivity:0≤9^m*t)
   (ih (l-s) (by omega) (by omega))
  exact⟨l-s,s,by omega,hs,fun v u hf hv oD=>(hh v u hf hv oD).trans oC⟩
lemma rd{d:an V}(h:b8 p k)(hb:iz (bS p d) k J s t)
  (ht:0≤t)(b6:(Fintype.card V:ℝ)^(-100*(k:ℝ))≤t)
  (hs:1≤ s)(tp:s≤k){m:ℕ}(hm:J≤k+m*s):
  au J (bS p d) (9^m*t):=
 nZ hb ht (fun _ hi=>(km h hi d).mE b6) hs tp m J le_rfl hm
end
end ag
end
section
namespace ag
open Real Equiv aq aH ao ao.bd br ai al
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
variable{n R W U k:ℕ}{p:an V}{δ:ℝ}
variable{r:ℝ}
def iA(r:ℝ):=⌈10^12*r^13⌉₊
lemma kt(hL:100000000≤log n)(hr:(10:ℝ)^20≤r)
  (hl:r≤2*(log n)^((1:ℝ)/12)):
  r≤2*log n∧r^12≤4096*log n:=by
 have hp:1≤log n:=by linarith only[hL]
 refine⟨hl.trans (mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hp (by norm_num))
  (by norm_num)),?_⟩
 have h:=pow_le_pow_left₀ (by linarith only[hr]:0≤r) hl 12
 rw[mul_pow,←rpow_mul_natCast (zero_le_one.trans hp)]at h
 norm_num at h
 exact h
lemma iB(hL:100000000≤log n)(hn:1≤n)
  (hr:(10:ℝ)^20≤r)(hl:r≤2*log n)(hk:100000000≤k)
  (kI:(k:ℝ)≤bu n):
  k≤⌊r*k⌋₊∧⌊r*k⌋₊≤n∧r/2*k≤(⌊r*k⌋₊:ℝ)∧⌊r*k⌋₊≤k+⌈200*r⌉₊*(k/100):=by
 have hp:0<(n:ℝ):=Nat.cast_pos.mpr hn
 have lP:(1:ℝ)≤k:=by exact_mod_cast(by omega:1≤k)
 have ku:1≤r:=by linarith only[hr]
 have gT:r*k≤(n:ℝ):=by
  have oC:log (2*log n)≤log n/2:=by
   have he:=log_le_sub_one_of_pos (show 0<log n/4 by linarith only[hL])
   rw[show 2*log n=8*(log n/4) by ring,log_mul (by norm_num) (by linarith only[hL])]
   linarith only[he,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<8),hL]
  refine(mul_le_mul hl kI (Nat.cast_nonneg _) (by linarith only[hL])).trans ?_
  rw[bu]
  apply(log_le_log_iff (mul_pos (by linarith only[hL]) (rpow_pos_of_pos hp _)) hp).mp
  rw[log_mul (by linarith only[hL]) (by positivity),log_rpow hp]
  linarith only[oC,hL]
 have hu:(⌊r*k⌋₊:ℝ)≤r*k:=Nat.floor_le (by positivity)
 refine⟨Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) ku),
  Nat.cast_le (α:=ℝ) |>.mp (hu.trans gT),?_,?_⟩
 ·have hh:(2:ℝ)≤r*k:=by
   exact le_trans (by linarith only[hr]) (le_mul_of_one_le_right (zero_le_one.trans ku) lP)
  linarith only[hh,Nat.lt_floor_add_one (r*k)]
 ·have hh:(k:ℝ)≤200*↑(k/100:ℕ):=by
   exact_mod_cast(show k≤200*(k/100) by omega)
  have hg:r*k≤↑⌈200*r⌉₊*↑(k/100:ℕ):=by
   linarith only[mul_le_mul_of_nonneg_left hh (zero_le_one.trans ku),
    mul_le_mul_of_nonneg_right (Nat.le_ceil (200*r)) (Nat.cast_nonneg (α:=ℝ) (k/100))]
  exact le_trans (Nat.cast_le (α:=ℝ) |>.mp (by push_cast;exact hu.trans hg):
   ⌊r*k⌋₊≤⌈200*r⌉₊*(k/100)) (Nat.le_add_left _ _)
lemma gL(hL:100000000≤log n)(hk:log n^4≤k)
  (hr:(10:ℝ)^20≤r)(hl:r≤2*log n)(hp:r^12≤4096*log n):
  (⌈200*r⌉₊:ℝ)*log 9≤log n*((1/10^9:ℝ)*(r^12)⁻¹*k):=by
 have lQ:0<r:=by linarith only[hr]
 have hm:(⌈200*r⌉₊:ℝ)≤401*log n:=
  (Nat.ceil_lt_add_one (by positivity:0≤200*r)).le.trans (by linarith only[hl,hL])
 have oC:0<log n:=by linarith only[hL]
 have ha:10^24≤log n^3:=by
  exact le_trans (by norm_num:(10:ℝ)^24≤100000000^3)
   (pow_le_pow_left₀ (by norm_num) hL 3)
 have hb:10^24*log n≤k:=(mul_le_mul_of_nonneg_right ha oC.le).trans
  (by rw[←pow_succ];exact hk)
 have hc:=mul_le_mul hm (log_le_sub_one_of_pos (by norm_num:(0:ℝ)<9))
  (log_nonneg (by norm_num)) (by positivity)
 have hh:(1:ℝ)/4096≤log n*(r^12)⁻¹:=by
  rw[←div_eq_mul_inv,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only[hp]
 linarith only[mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) k),hb,hc,hL]
end
end ag
end
section
namespace ag
open Real Equiv aq aH ao ao.bd br ai al
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
variable{n R W U k:ℕ}{p:an V}{δ:ℝ}
variable{r:ℝ}
def dB(n k:ℕ)(r:ℝ):ℝ:=
 (n:ℝ)^(-(1/10^9:ℝ)*(r^12)⁻¹*k)
lemma n0(hL:100000000≤log n)(hn:1≤n)(hk:log n^4≤k)
  (hr:(10:ℝ)^20≤r)(hl:r≤2*log n)(hp:r^12≤4096*log n):
  (n:ℝ)^(-100*(k:ℝ))≤(n:ℝ)^(-(1/10^8:ℝ)*(r^12)⁻¹*k)∧
  9^⌈200*r⌉₊*(n:ℝ)^(-(1/10^8:ℝ)*(r^12)⁻¹*k)≤dB n k r:=by
 have bC:(1:ℝ)≤n:=by exact_mod_cast hn
 have xl:=zero_lt_one.trans_le bC
 have qe:1≤r:=by linarith only[hr]
 constructor
 ·apply rpow_le_rpow_of_exponent_le bC
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only[inv_le_one_of_one_le₀ (one_le_pow₀ qe (n:=12))]
 ·have hb:=gL hL hk hr hl hp
  unfold dB
  apply(log_le_log_iff (by positivity) (by positivity)).mp
  rw[log_mul (by positivity) (by positivity),log_pow,log_rpow xl,log_rpow xl]
  have ht:0≤log n*((r^12)⁻¹*k):=by have:=log_nonneg bC;positivity
  linarith only[hb,ht]
lemma n1(hn:1≤n)(hr:(10:ℝ)^20≤r)(k:ℕ):
  (dB n k r)^iA r*(n:ℝ)^⌊r*k⌋₊≤(n:ℝ)^(-100*(⌊r*k⌋₊:ℝ)):=by
 have bC:(1:ℝ)≤n:=by exact_mod_cast hn
 have qe:0<r:=by linarith only[hr]
 unfold dB
 rw[←rpow_mul_natCast (zero_le_one.trans bC),←rpow_natCast (n:ℝ) ⌊r*k⌋₊,←rpow_add (zero_lt_one.trans_le bC)]
 apply rpow_le_rpow_of_exponent_le bC
 have he:10^12*r^13≤(iA r:ℝ):=Nat.le_ceil _
 have hm:=mul_le_mul_of_nonneg_right he (show 0≤(r^12)⁻¹*k by positivity)
 rw[show 10^12*r^13*((r^12)⁻¹*k)=10^12*(r*k) by field_simp]at hm
 linarith only[hm,Nat.floor_le (by positivity:0≤r*k),
  mul_nonneg qe.le (Nat.cast_nonneg (α:=ℝ) k)]
lemma mM(hr:(10:ℝ)^20≤r)(hR:(R:ℝ)≤r^20*W):
  iA r*(W+R+W)≤⌈r^40⌉₊*W:=by
 have h1:1≤r:=by linarith only[hr]
 have h3:=one_le_pow₀ h1 (n:=13)
 have h4:(iA r:ℝ)≤r^14:=calc
  _≤10^12*r^13+1:=(Nat.ceil_lt_add_one (by positivity)).le
  _≤r^13*r:=by linarith only[h3,mul_le_mul_of_nonneg_right hr (by positivity:0≤r^13)]
  _=_:=(pow_succ r 13).symm
 have h5:(W:ℝ)+R+W≤r^21*W:=by
  have hh:(1:ℝ)≤r^20:=one_le_pow₀ h1
  have hg:r^20+2≤r^21:=by
   rw[pow_succ]
   linarith only[hh,mul_le_mul_of_nonneg_right hr (by positivity:0≤r^20)]
  linarith only[hR,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) W)]
 have hu:=mul_le_mul h4 h5 (by positivity) (by positivity)
 rw[←mul_assoc,←pow_add]at hu
 exact_mod_cast hu.trans (mul_le_mul_of_nonneg_right
  ((pow_le_pow_right₀ h1 (by decide:14+21≤40)).trans (Nat.le_ceil _)) (Nat.cast_nonneg _))
end
end ag
end
section
namespace ag
open Real Equiv aq aH ao ao.bd br ai al
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}
variable{n R W U k:ℕ}{p:an V}{δ:ℝ}
variable{r:ℝ}{σ d:an V}
lemma rf (h : dt S) (hr : (10:ℝ)^20 ≤ r)
  (hl:r≤2*(log (Fintype.card V))^((1:ℝ)/12))
  (hk:dc (Fintype.card V)≤k)(kI:(k:ℝ)≤bu (Fintype.card V))
  (hR:(R:ℝ)≤r^20*W)
  (jk:b8 σ k)(tD:σ.aK S W)(hd:d.aK S R)
  (hb:iz (bS σ d) k ⌊r*k⌋₊ (k/100)
          ((Fintype.card V:ℝ)^(-(1/10^8:ℝ)*(r^12)⁻¹*k))):
  dg S (⌈r^40⌉₊*W) ⌊r*k⌋₊:=by
 let n:=Fintype.card V
 have hL:=h.a8
 have hn:1≤n:=le_trans (by decide) h.cd
 have hN:=(eu h).trans hk
 have b6:log n^4≤k:=(Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
 obtain⟨ay,aF⟩:=kt hL hr hl
 obtain⟨_,hj,_,hm⟩:=iB hL hn hr ay hN kI
 obtain⟨ht,kH⟩:=n0 hL hn b6 hr ay aF
 have wN:=(rd jk hb (by positivity) ht (by omega) (by omega) hm).mE kH
 have x6:(bS σ d).aK S (W+R+W):=(tD.ds hd).ds tD
 have x7:0≤dB n k r:=by unfold dB;positivity
 have qe:0<r:=by linarith only[hr]
 have x8:1≤ iA r:=Nat.ceil_pos.mpr (by positivity)
 exact(wN.nw x7 x6 hj _ x8 (n1 hn hr k)).c7 (mM hr hR)
end
end ag
end
end
end ab
namespace ab
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
variable{V X R:Type}[Fintype V][Fintype X][Fintype R][DecidableEq V]{i s:ℕ}{σ d:an V}{t δ ε:ℝ}
def pJ(σ:an V)(i:ℕ)(ε:ℝ):Prop:=
 ∀H:Finset V,
  (∑P:aa V i,((ar.b5 σ).E (fun g=>bu H (ah i g⁻¹ P))-c2 i H)^2)≤
    Fintype.card (aa V i)*ε^2
def gM(σ:an V)(H:Finset V)(P:aa V i):=
 (ar.b5 σ).E (fun g=>iX H (ah i g⁻¹ P))
def lk(i:ℕ)(l:aa V i→ℝ)(t:ℝ):=
 (∑P,(l P-1)^2)≤Fintype.card (aa V i)*(t^6/8)
omit [DecidableEq V]in
lemma n2(p:ar X)(f:X→aa V i→ℝ)
  (h:∀x,lk i (f x) t):lk i (fun P=>p.E (fun x=>f x P)) t:=by
 unfold lk
 refine le_trans (b:=∑P,p.E (fun x=>(f x P-1)^2)) ?_ ?_
 ·refine sum_le_sum fun P _=> ?_
  have hp:=p.jv (fun x=>f x P-1)
  rw[ar.f8,ar.dS]at hp
  exact hp
 rw[←ar.b0]
 exact p.dL h
lemma lR(h:pJ σ i ε)(H:Finset V)
  (hp:0<c2 i H)(he:ε^2≤c2 i H^2*(t^6/8)):
  lk i (gM σ H) t:=by
 have ay (P:aa V i):
   (gM σ H P-1)^2=
   ((ar.b5 σ).E (fun g=>bu H (ah i g⁻¹ P))-c2 i H)^2/c2 i H^2:=by
  simp only[gM,iX,div_eq_mul_inv,ar.right]
  rw[←inv_pow,←mul_pow,sub_mul,mul_inv_cancel₀ hp.ne']
 unfold lk
 simp_rw[ay]
 rw[←sum_div]
 apply(div_le_iff₀ (sq_pos_of_pos hp)).mpr
 exact(h H).trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring))
lemma iC{Y:Type}[Fintype Y](f:Y→ℝ)
  (hf:∀y,0≤f y)(ht:0<t)
  (hh:(∑y,f y)≤Fintype.card Y*(t^6/4)):
  ∃B:Finset Y,(B.card:ℝ)≤t^2*Fintype.card Y∧∀y∉B,f y≤t^4/4:=by
 let B:=univ.filter (fun y=>t^4/4<f y)
 refine⟨B,?_,fun y hy=>le_of_not_gt fun h=>hy (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
 apply(mul_le_mul_iff_left₀ (by positivity:0<t^4/4)).mp
 calc
  _=∑_y∈B,t^4/4:=by rw[sum_const,nsmul_eq_mul]
  _≤∑y∈B,f y:=sum_le_sum fun y hy=>(mem_filter.mp hy).2.le
  _≤∑y,f y:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>hf i)
  _≤_:=hh.trans_eq (by ring)
omit [DecidableEq V]in
lemma pK{l:aa V i→ℝ}(h:lk i l t)(ht:0<t)(mh:t≤1):
  ∃O:Finset (aa V i),(O.card:ℝ)≤t^2*Fintype.card (aa V i)∧
   ∀Q∉O,l Q≤2:=by
 obtain⟨O,ho,hb⟩:=iC (fun P=>(l P-1)^2)
  (fun P=>sq_nonneg _) ht (h.trans (mul_le_mul_of_nonneg_left
  (by linarith only[show 0≤t^6 by positivity]) (Nat.cast_nonneg _)))
 refine⟨O,ho,fun Q hQ=> ?_⟩
 have hu:t^4≤1:=pow_le_one₀ ht.le mh
 have ay:=le_of_sq_le_sq (show(l Q-1)^2≤(1:ℝ)^2 by
  linarith only[hb Q hQ,hu]) zero_le_one
 linarith only[ay]
namespace cP
variable(A:cP V R X i)
lemma n3(Q:aa V i):
  A.fq.dk Q σ=A.dj.E fun r=>gM σ ((A.U r).image (A.iW r)) Q:=by
 change(ar.b5 σ).E (fun γ=>A.dj.E (fun r=>
  A.fq.kj r (ah i (A.iW r)⁻¹ (ah i γ⁻¹ Q))))=_
 rw[ar.swap]
 refine A.dj.congr fun r=>(ar.b5 σ).congr fun g=> ?_
 rw[A.tB]
 have he (B:aa V i):
   bu (A.U r) (ah i (A.iW r)⁻¹ B)=bu ((A.U r).image (A.iW r)) B:=by
  have hx (j:Fin i):(ah i (A.iW r)⁻¹ B) j∈A.U r↔
    B j∈(A.U r).image (A.iW r):=by
   rw[Finset.mem_image]
   exact⟨fun h=>⟨_,h,(A.iW r).apply_symm_apply (B j)⟩,
    fun⟨x,h,hx⟩=>by change(A.iW r).symm (B j)∈A.U r;rw[←hx,Equiv.symm_apply_apply];exact h⟩
  simp only[bu,hx]
 simp only[iX,c2,he,card_image_of_injective _ (A.iW r).injective]
lemma rg(h:pJ σ i ε)
  (he:∀r,ε^2≤c2 i (A.U r)^2*(t^6/8)):
  lk i (fun Q=>A.fq.dk Q σ) t:=by
 simp_rw[n3]
 apply n2
 intro r
 apply lR h
 ·apply ix
  rw[card_image_of_injective _ (A.iW r).injective]
  exact A.bR r
 ·simp only[c2,card_image_of_injective _ (A.iW r).injective]
  exact he r
lemma n4(σ:an V){l:aa V i→ℝ}(h:lk i l t)
  (ht:0<t)(mh:t≤1)
  (hc:(∑P,A.fT σ s P)≤Fintype.card (aa V i)*(t^6/8)):
  ∃I:Finset (aa V i),(I.card:ℝ)≤t^2*Fintype.card (aa V i)∧
   ∀P∉I,(ar.b5 σ).E (fun g=>(l (ah i g P)-1)^2)≤t^2∧
    A.fT σ s P≤(t^2/2)^2:=by
 let f (P:aa V i):=(ar.b5 σ).E (fun g=>(l (ah i g P)-1)^2)
 have ay:(∑P,f P)=∑P,(l P-1)^2:=by
  unfold f
  rw[←ar.b0]
  refine Eq.trans ?_ ((ar.b5 σ).dS _)
  exact ar.congr _ fun g=>Equiv.sum_comp (ah i g) (fun P=>(l P-1)^2)
 have hf (P):0≤f P:=ar.aN _ fun g=>sq_nonneg _
 have ha (P):0≤A.fT σ s P:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _
 have aF:(∑P,(f P+A.fT σ s P))≤Fintype.card (aa V i)*(t^6/4):=by
  rw[sum_add_distrib,ay]
  exact(add_le_add h hc).trans_eq (by ring)
 obtain⟨I,hi,hb⟩:=iC _ (fun P=>add_nonneg (hf P) (ha P)) ht aF
 refine⟨I,hi,fun P hp=> ?_⟩
 change f P≤_∧_
 have bz:=hb P hp
 have dz:t^4≤t^2:=pow_le_pow_of_le_one ht.le mh (by decide)
 constructor
 ·linarith only[bz,dz,ha P,sq_nonneg t]
 ·linarith only[bz,hf P]
lemma f2(σ:an V){l:aa V i→ℝ}
  (hi:i≤Fintype.card V)(ht:0<t)(mh:t≤1)
  (hd:A.fq.ey d l)(hp:au i (bS σ d) δ)
  (hl:lk i l t)(hu:lk i (fun Q=>A.fq.dk Q σ) t)
  (hc:(∑P,A.fT σ s P)≤Fintype.card (aa V i)*(t^6/8))
  (hr:∀P,∀v:jh V s,a3 aT P v→
    A.fq.bL P v (an.bf V)≤t^2/2*aw v):
  dh i s (bS σ d) (2*δ+7*t):=by
 obtain⟨I,hI,xm⟩:=A.n4 σ hl ht mh hc
 obtain⟨O,hO,x9⟩:=pK hu ht mh
 refine ew.lh hd ht hi hp I O hI hO (fun P hP=>(xm P hP).1) x9 ?_
 intro P hP v hv
 exact(A.kr σ P v hv (by positivity) (xm P hP).2).trans
  (by linarith only[hr P v hv])
end cP
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
structure qm(X Z:Type)[Fintype X][Fintype Z]where
 cB:ar X
 fA:ar Z
 rh:X→Perm Z
namespace qm
variable{X Z:Type}[Fintype X][Fintype Z](B:qm X Z)
def bh(z:Z)(x:X):=B.fA.w (B.rh x z)
def bD(z:Z):=B.cB.E (B.bh z)
lemma kv(x:X):∑z,B.bh z x=1:=
 (Equiv.sum_comp (B.rh x) _).trans B.fA.a6
def i0:ar Z where
 w:=B.bD
 nn z:=B.cB.aN (fun _=>B.fA.nn _)
 a6:=by simp only[bD,←ar.b0,B.kv,ar.dS]
def iD(z:Z):ar X where
 w x:=if B.bD z=0 then B.cB.w x else B.cB.w x*B.bh z x/B.bD z
 nn x:=by
  split
  ·exact B.cB.nn x
  ·exact div_nonneg (mul_nonneg (B.cB.nn _) (B.fA.nn _)) (B.i0.nn _)
 a6:=by
  by_cases h:B.bD z=0
  ·simp only[h,↓reduceIte,B.cB.a6]
  ·simp only[h,↓reduceIte,←sum_div]
   exact div_self h
lemma d0(z:Z)(x:X):
  B.bD z*(B.iD z).w x=B.cB.w x*B.bh z x:=by
 unfold iD
 dsimp only
 split
 next h=>
  rw[h,zero_mul]
  refine le_antisymm (mul_nonneg (B.cB.nn _) (B.fA.nn _)) ?_
  exact(single_le_sum (f:=fun x=>B.cB.w x*B.bh z x)
   (fun i _=>mul_nonneg (B.cB.nn i) (B.fA.nn _)) (mem_univ x)).trans_eq h
 next h=>field_simp
lemma mG(f:X→Z→ℝ):
  B.i0.E (fun z=>(B.iD z).E (fun x=>f x (B.rh x z)))=
   B.cB.E fun x=>B.fA.E (f x):=by
 change(∑z,B.bD z*(∑x,(B.iD z).w x*f x (B.rh x z)))=_
 simp only[mul_sum,←mul_assoc,B.d0]
 rw[sum_comm]
 exact sum_congr rfl fun x _=>by
  simp only[bh,mul_assoc,←mul_sum]
  exact congrArg (B.cB.w x*·) (Equiv.sum_comp (B.rh x) (fun z=>B.fA.w z*f x z))
def eS(f:X→X→ℝ)(z:Z):=
 (B.iD z).E (fun x=>(B.iD z).E (fun y=>f x y))
lemma tE(f:X→X→ℝ)(z:Z):
  B.bD z^2*B.eS f z=
   B.cB.E fun x=>B.cB.E fun y=>B.bh z x*B.bh z y*f x y:=by
 simp only[eS,ar.E,mul_sum]
 refine sum_congr rfl fun x _=>sum_congr rfl fun y _=> ?_
 calc
  _=B.bD z*(B.iD z).w x*(B.bD z*(B.iD z).w y)*f x y:=by ring
  _=_:=by rw[B.d0,B.d0];ring
lemma ri(f:X→X→ℝ)(h:∀x y,f x y∈Set.Icc (0:ℝ) 1)
  {D:ℝ}(hd:∀z,B.fA.w z≤D):
  (∑z,(B.bD z*B.eS f z)^2)≤
    D*B.cB.E fun x=>B.cB.E (f x):=by
 calc
  _≤∑z,B.bD z^2*B.eS f z:=by
   refine sum_le_sum fun z _=> ?_
   rw[mul_pow]
   have h0:0≤B.eS f z:=(B.iD z).aN
    fun x=>(B.iD z).aN fun y=>(h x y).1
   have h1:B.eS f z≤1:=(B.iD z).dL
    fun x=>(B.iD z).dL fun y=>(h x y).2
   exact mul_le_mul_of_nonneg_left (by nlinarith only[h0,h1]) (sq_nonneg _)
  _≤∑z,B.cB.E fun x=>B.cB.E fun y=>B.bh z x*(D*f x y):=by
   refine sum_le_sum fun z _=> ?_
   rw[B.tE]
   refine B.cB.c7 fun x=>B.cB.c7 fun y=> ?_
   rw[mul_assoc]
   exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd _) (h x y).1)
    (B.fA.nn _)
  _=_:=by simp only[←ar.b0,←sum_mul,B.kv,one_mul,ar.left]
lemma rj(f:X→X→ℝ)(h:∀x y,f x y∈Set.Icc (0:ℝ) 1)
  {D:ℝ}(hd:∀z,B.fA.w z≤D)(S:Finset Z)
  (hs:∀z x,B.bh z x≠0→z∈S):
  B.i0.E (B.eS f)^2≤
   (S.card:ℝ)*D*B.cB.E (fun x=>B.cB.E (f x)):=by
 have hz:B.i0.E (B.eS f)=∑z∈S,B.bD z*B.eS f z:=by
  symm
  refine sum_subset (subset_univ S) (fun z _ hS=> ?_)
  have h0 (x:X):B.bh z x=0:=by_contra fun h'=>hS (hs z x h')
  simp only[bD,funext h0,ar.dS,zero_mul]
 rw[hz,mul_assoc]
 refine le_trans (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun z=>B.bD z*B.eS f z))
  (mul_le_mul_of_nonneg_left (le_trans ?_ (B.ri f h hd)) (Nat.cast_nonneg _))
 exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _=>sq_nonneg _
end qm
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
structure dC (V X:Type)[Fintype X]where
 p:ar X
 c:X→Perm V
 U:Finset V
 F:X→Finset V
 f8:∀x,F x⊆U
 cz:∀x z,z∈F x→c x z=z
namespace dC
variable{V X:Type}[Fintype V][Fintype X][DecidableEq V](A:dC V X)(σ d:an V){i:ℕ}(hi:∀x,i≤(A.F x).card)(hu:i≤A.U.card)
def lS(h:Perm V):qm X (Perm V) where
 cB:=A.p
 fA:=ar.b5 d
 rh x:=Equiv.mulRight (A.c x*h⁻¹)
def cQ:cP V (Perm V×Perm V) X i where
 dj:=(ar.b5 σ).oI fun h=>(A.lS d h).i0
 inner r:=(A.lS d r.1).iD r.2
 f1 r x:=r.2*(A.c x*r.1⁻¹)
 iW r:=r.2*r.1⁻¹
 U r:=A.U.image r.1
 F r x:=(A.F x).image r.1
 sA r x:=by rw[card_image_of_injective _ r.1.injective];exact hi x
 bR r:=by rw[card_image_of_injective _ r.1.injective];exact hu
 f8 r x:=Finset.image_subset_image (A.f8 x)
 mJ r x y hy:=by
  obtain⟨v,hv,rfl⟩:=mem_image.mp hy
  simp only[Perm.mul_apply,show r.1⁻¹ (r.1 v)=v from r.1.symm_apply_apply v,A.cz x v hv]
omit [Fintype V]in
lemma pL(H:Finset V)(h:Perm V)(P:aa V i):
  bu (H.image h) P=bu H (ah i h⁻¹ P):=by
 have he (j:Fin i):P j∈H.image h↔(ah i h⁻¹ P) j∈H:=by
  rw[mem_image]
  exact⟨fun⟨x,hx,e⟩=>by change h.symm (P j)∈H;rw[←e,symm_apply_apply];exact hx,
   fun hy=>⟨_,hy,h.apply_symm_apply _⟩⟩
 simp only[bu,he]
lemma gf(H:Finset V)(h:Perm V):c2 i (H.image h)=c2 i H:=by
 simp only[c2,card_image_of_injective _ h.injective]
def cG(S:aa V i):=A.p.E fun x=>gM σ (A.F x) S
lemma pM:(A.cQ σ d hi hu).fq.ey d (A.cG σ):=by
 intro P f
 simp only[cP.fq,cQ,ar.sw]
 have h (g:Perm V):
   (A.lS d g).i0.E (fun z=>((A.lS d g).iD z).E
     (fun x=>iX ((A.F x).image g) P*f (z*(A.c x*g⁻¹))))=
   A.p.E (fun x=>(ar.b5 d).E (fun w=>
    iX ((A.F x).image g) P*f w)):=
  (A.lS d g).mG (fun x w=>iX ((A.F x).image g) P*f w)
 simp_rw[h,ar.left,ar.right]
 rw[ar.swap]
 simp only[cG,gM,iX,pL,gf]
lemma uO(f:X→X→ℝ)(hf:∀x y,f x y∈Set.Icc (0:ℝ) 1)
  {D:ℝ}(hd:∀z,d.w z≤D)(S:Finset (Perm V))
  (hs:∀h z x,σ.w h≠0→d.w (z*(A.c x*h⁻¹))≠0→z∈S)
  {t:ℝ}(ht:0≤t)
  (h:(S.card:ℝ)*D*A.p.E (fun x=>A.p.E (f x))≤t^2):
  (A.cQ σ d hi hu).eC (fun _=>f)≤t:=by
 simp only[cP.eC,cQ,ar.sw]
 rw[←(ar.b5 σ).dS t]
 refine(ar.b5 σ).mH fun g hg=>le_of_sq_le_sq ?_ ht
 exact((A.lS d g).rj f hf hd S (fun z x=>hs g z x hg)).trans h
end dC
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
variable{V X:Type}[Fintype V][Fintype X][DecidableEq V]{i s:ℕ}
def n5(V:Type)[Fintype V][DecidableEq V](i s:ℕ)(q u:ℝ):=
 ∀(H:Finset V) (w:Perm V),(∀z∈H,w z=z)→
  ∀ (P : aa V i) (v : jh V s), a3 aT P v →
     test (an.bf V) H w P v≤c2 i H*(if(a1 w:ℝ)≤q then u else 1)*aw v
lemma pN(g w:Perm V):a1 (g*w*g⁻¹)=a1 w:=by
 let H:=univ.filter fun z=>w z=z
 have he:univ.filter (fun z=>(g*w*g⁻¹) z=z)=H.image g:=by
  ext z
  obtain⟨x,rfl⟩:=g.surjective z
  rw[mem_filter,mem_image]
  simp[H,g.injective.eq_iff]
 rw[a1,he,card_image_of_injective _ g.injective]
 rfl
namespace dC
variable(A:dC V X)(σ d:an V)(hi:∀x,i≤(A.F x).card)(hu:i≤A.U.card){u q C G D t m:ℝ}
def cx(i:ℕ)(x y:X):=
 c2 i A.U/(c2 i (A.F x)*c2 i (A.F y))*c2 i (A.F x∩A.F y)
def e6(x y:X):ℝ:=a1 ((A.c y)⁻¹*A.c x)
def fail(i:ℕ)(q G:ℝ)(x y:X):=
 if A.e6 x y≤q∧A.cx i x y≤G then(0:ℝ)else 1
lemma gN(q G:ℝ)(x y:X):A.fail i q G x y∈Set.Icc (0:ℝ) 1:=by
 unfold fail
 split<;>simp
lemma iE(r:Perm V×Perm V)(x y:X):
  (A.cQ σ d hi hu).aS r x y=
    c2 i A.U/(c2 i (A.F x)*c2 i (A.F y)):=by
 simp only[cP.aS,cQ,gf]
lemma n6(r:Perm V×Perm V)(x y:X):
  (A.cQ σ d hi hu).aS r x y*
    c2 i ((A.cQ σ d hi hu).d9 r x y)=A.cx i x y:=by
 rw[A.iE,cx]
 congr 1
 simp only[cP.d9,cQ,←Finset.image_inter _ _ r.1.injective,gf]
lemma n7(r:Perm V×Perm V)(x y:X):
  (a1 ((A.cQ σ d hi hu).kp r x y):ℝ)=A.e6 x y:=by
 have h:(A.cQ σ d hi hu).kp r x y=r.1*((A.c y)⁻¹*A.c x)*r.1⁻¹:=by
  simp only[cP.kp,cQ]
  group
 rw[h,pN,e6]
end dC
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace dC
variable{V X:Type}[Fintype V][Fintype X][DecidableEq V]{i s:ℕ}(A:dC V X)(σ d:an V)(hi:∀x,i≤(A.F x).card)(hu:i≤A.U.card){u q C G D t m ε M δ:ℝ}
lemma vA(hs:n5 V i s q u)(hG:0≤G)
  (hU:0≤u)(oD:u≤1)(hc:∀x y,A.cx i x y≤C)
  (P:aa V i)(v:jh V s)(hv:a3 aT P v)
  (r:Perm V×Perm V)(x y:X):
  let B:=A.cQ σ d hi hu
  B.aS r x y*test (an.bf V) (B.d9 r x y) (B.kp r x y) P v≤
   (G*u+C*A.fail i q G x y)*aw v:=by
 let B:=A.cQ σ d hi hu
 refine(mul_le_mul_of_nonneg_left (hs _ _ (B.cz r x y) P v hv) (B.c1 r x y)).trans ?_
 rw[←mul_assoc,←mul_assoc]
 apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _=>sq_nonneg _)
 unfold B
 rw[A.n6,A.n7,fail]
 by_cases h:A.e6 x y≤q∧A.cx i x y≤G
 ·simp only[h,true_and,↓reduceIte,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right h.2 hU
 ·simp only[h,↓reduceIte,mul_one]
  refine le_add_of_nonneg_of_le (mul_nonneg hG hU) ?_
  have b6:0≤A.cx i x y:=mul_nonneg
   (div_nonneg (gK _) (mul_nonneg (gK _) (gK _))) (gK _)
  refine le_trans (mul_le_of_le_one_right b6 ?_) (hc x y)
  split;exact oD;exact le_rfl
include hi hu in
lemma wO
  (hs:n5 V i s q u)(hG:0≤G)(hC:0≤C)
  (hU:0≤u)(oD:u≤1)(hc:∀x y,A.cx i x y≤C)
  (hm:0≤ m)(hd:∀z,d.w z≤D)(S:Finset (Perm V))
  (hz:∀h z x,σ.w h≠0→d.w (z*(A.c x*h⁻¹))≠0→z∈S)
  (hf:(S.card:ℝ)*D*A.p.E (fun x=>A.p.E (A.fail i q G x))≤ m^2)
  (hg:G*u+C*m≤t^2/2)
  (ht:0<t)(mh:t≤1)
  (hL:pJ σ i ε)(hR:iZ σ i s ε)
  (hl:∀x,ε^2≤c2 i (A.F x)^2*(t^6/8))
  (hr:ε^2≤c2 i A.U^2*(t^6/8))
  (hM:∀x y,c2 i A.U/(c2 i (A.F x)*c2 i (A.F y))≤M)
  (he:((Fintype.card V:ℝ)^s*M*ε)^2≤t^6/8)
  (hp:au i (bS σ d) δ):
  dh i s (bS σ d) (2*δ+7*t):=by
 let B:=A.cQ σ d hi hu
 refine B.f2 σ (hu.trans (card_le_univ _)) ht mh (A.pM σ d hi hu) hp
  ?_ ?_ ?_ ?_
 ·exact n2 A.p (fun x=>gM σ (A.F x))
   (fun x=>lR hL _ (ix _ (hi x)) (hl x))
 ·apply B.rg hL
  intro r
  simp only[B,cQ,gf]
  exact hr
 ·exact(B.pI σ hR (fun r x y=>(A.iE σ d hi hu r x y).le.trans
   (hM x y))).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
 intro P v hv
 rw[B.kq]
 refine(B.rb (A.vA σ d hi hu hs hG hU oD hc P v hv)).trans ?_
 have hb:=A.uO σ d hi hu _ (A.gN q G) hd S hz hm hf
 simp only[cP.eC,ar.right,ar.uL,ar.left,ar.dS]
 exact mul_le_mul_of_nonneg_right
  ((add_le_add_right (mul_le_mul_of_nonneg_left hb hC) _).trans hg)
  (sum_nonneg fun _ _=>sq_nonneg _)
end dC
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace kx
lemma rl{a b B:ℝ}(ha: |a| ≤B)(hb: |b| ≤B)(h: |a-b| ≤1)
  (r:ℕ): |a^(r+1)-b^(r+1)| ≤((r:ℝ)+1)*B^r:=by
 have hB:=(abs_nonneg a).trans ha
 induction r with
 | zero=>simpa using h
 | succ r ih=>
  rw[show a^(r+1+1)-b^(r+1+1)=a*(a^(r+1)-b^(r+1))+(a-b)*b^(r+1) by ring]
  refine(abs_add_le _ _).trans ?_
  rw[abs_mul,abs_mul,abs_pow]
  refine(add_le_add (mul_le_mul ha ih (abs_nonneg _) hB)
   (mul_le_mul h (pow_le_pow_left₀ (abs_nonneg _) hb _) (by positivity) zero_le_one)).trans ?_
  push_cast
  exact le_of_eq (by ring)
lemma pO{a b:ℝ}(h: |a-b| ≤1)(r:ℕ)(he:Even r):
  (a-b)*(a^(r+1)-b^(r+1))≤((r:ℝ)+1)*(a^r+b^r):=by
 refine(le_abs_self _).trans ?_
 rw[abs_mul]
 refine le_trans (mul_le_of_le_one_left (abs_nonneg _) h) ?_
 refine(rl (le_max_left _ _) (le_max_right _ _) h r).trans ?_
 refine mul_le_mul_of_nonneg_left ?_ (by positivity)
 rw[←he.pow_abs a,←he.pow_abs b]
 rcases le_total |a| |b| with ry | ry
 ·rw[max_eq_right ry]
  exact le_add_of_nonneg_left (by positivity)
 ·rw[max_eq_left ry]
  exact le_add_of_nonneg_right (by positivity)
variable{V:Type}[Fintype V][DecidableEq V](Z:Perm V→ℝ)
def delta(x y:V)(g:Perm V):=Z g-Z (g*Equiv.swap x y)
lemma qn(x y:V)(f:Perm V→ℝ):
  (ar.b5 (an.bf V)).E (fun g=>f (g*Equiv.swap x y))=(ar.b5 (an.bf V)).E f:=
 Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ fun _=>rfl
lemma o6(x y:V)(h:∀g, |delta Z x y g| ≤1)(r:ℕ)(he:Even r):
  (ar.b5 (an.bf V)).E (fun g=>delta Z x y g*Z g^(r+1))≤
    ((r:ℝ)+1)*(ar.b5 (an.bf V)).E (fun g=>Z g^r):=by
 have hd (g:Perm V):delta Z x y (g*Equiv.swap x y)=-delta Z x y g:=by
  simp[delta,mul_assoc,Equiv.swap_mul_self]
 have ay:=qn x y (fun g=>delta Z x y g*Z g^(r+1))
 simp only[hd,neg_mul]at ay
 have aF:=(ar.b5 (an.bf V)).c7 (fun g=>pO (h g) r he)
 change(ar.b5 (an.bf V)).E (fun g=>delta Z x y g*(Z g^(r+1) -
  Z (g*Equiv.swap x y)^(r+1)))≤_ at aF
 have bz:=qn x y (fun g=>Z g^r)
 simp only[mul_add,mul_neg,sub_eq_add_neg,ar.uL,ar.left,ay,bz]at aF
 linarith only[aF]
lemma mB(hn:0<(Fintype.card V:ℝ))
  (h:∀x y g, |delta Z x y g| ≤1)
  (hz:∀g,(∑x,∑y,delta Z x y g)=2*Fintype.card V*Z g)(t:ℕ):
  (ar.b5 (an.bf V)).E (fun g=>Z g^(2*t))≤((t:ℝ)*Fintype.card V)^t:=by
 induction t with
 | zero=>simp only[mul_zero,pow_zero,ar.dS,le_refl]
 | succ t ih=>
  have ay:=sum_le_sum (s:=univ) fun x _=>
   sum_le_sum (s:=univ) fun y _=>o6 Z x y (h x y) (2*t) (even_two_mul _)
  simp only[←ar.b0,←sum_mul,hz,sum_const,card_univ,nsmul_eq_mul]at ay
  have eq (g:Perm V):2*(Fintype.card V:ℝ)*Z g*Z g^(2*t+1)=
    2*Fintype.card V*Z g^(2*(t+1)):=by ring
  simp only[eq,ar.left]at ay
  have aF:(ar.b5 (an.bf V)).E (fun g=>Z g^(2*t))≤(((t+1:ℕ):ℝ)*Fintype.card V)^t:=by
   refine ih.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right ?_ hn.le) _)
   exact_mod_cast Nat.le_succ t
  apply(mul_le_mul_iff_right₀ (show(0:ℝ)<2*Fintype.card V by positivity)).mp
  refine ay.trans ?_
  have bz:=mul_le_mul_of_nonneg_left aF
   (show 0≤(Fintype.card V:ℝ)^2*((2*t:ℕ)+1:ℝ) by positivity)
  push_cast at bz⊢
  rw[pow_succ]
  linarith only[bz,show 0≤(Fintype.card V:ℝ)^2*(((t:ℝ)+1)*Fintype.card V)^t by positivity]
end kx
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cL
open kx
variable{V:Type}[Fintype V][DecidableEq V](A H:Finset V)
def eT (A:Finset V)(x:V):ℝ:=if x∈A then 1 else 0
def dD(g:Perm V):Finset V:=H.image (g⁻¹:Perm V)
def bq(g:Perm V):ℝ:=(A∩dD H g).card
def i1:=((A.card:ℝ)*H.card)/Fintype.card V
def Z(g:Perm V):=bq A H g-i1 A H
omit [Fintype V]in
lemma ky(g:Perm V)(x:V):x∈dD H g↔g x∈H:=by
 rw[dD,mem_image]
 exact⟨fun⟨z,hz,e⟩=>by rw[←e];simpa using hz,
  fun hx=>⟨_,hx,g.symm_apply_apply _⟩⟩
lemma qo:(∑x,eT A x)=A.card:=by
 simp[eT]
lemma i2(g:Perm V):(∑x,eT A x*eT H (g x))=bq A H g:=by
 have h:(fun x=>eT A x*eT H (g x))=eT (A∩dD H g):=by
  funext x
  simp only[eT,mem_inter,ky]
  split_ifs<;>simp_all
 rw[h,qo,bq]
lemma n8(x y:V)(g:Perm V):
  delta (Z A H) x y g=(eT A x-eT A y)*(eT H (g x)-eT H (g y)):=by
 have e (v:V):eT A v*eT H (g v)-eT A v*eT H ((g*swap x y) v)=
   (if v=x then eT A x*(eT H (g x)-eT H (g y))else 0)+
   (if v=y then eT A y*(eT H (g y)-eT H (g x))else 0):=by
  by_cases hx:v=x
  ·subst v
   by_cases hy:x=y
   ·subst x;simp
   simp[hy,mul_sub]
  by_cases hy:v=y
  ·subst v
   simp[hx,mul_sub]
  simp[swap_apply_of_ne_of_ne hx hy,hx,hy]
 simp only[delta,Z,sub_sub_sub_cancel_right,←i2,←sum_sub_distrib,e,
  sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
 ring
lemma tF(x y:V)(g:Perm V): |delta (Z A H) x y g| ≤1:=by
 rw[n8]
 simp only[eT]
 split_ifs<;>norm_num
lemma tG(hn:0<(Fintype.card V:ℝ))(g:Perm V):
  (∑x,∑y,delta (Z A H) x y g)=2*Fintype.card V*Z A H g:=by
 have h (x y:V):delta (Z A H) x y g=
   eT A x*eT H (g x)+eT A y*eT H (g y) -
   eT A x*eT H (g y)-eT A y*eT H (g x):=by rw[n8];ring
 simp only[h,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
  ←mul_sum,←sum_mul,i2,Equiv.sum_comp g (eT H),qo]
 rw[Z,i1]
 field_simp
 ring
lemma mB(hn:0<(Fintype.card V:ℝ))(t:ℕ):
  (ar.b5 (an.bf V)).E (fun g=>Z A H g^(2*t))≤((t:ℝ)*Fintype.card V)^t:=
 kx.mB _ hn (tF A H) (tG A H hn) t
end cL
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cL
open ni.nj
variable{V:Type}[Fintype V][DecidableEq V](A H:Finset V){σ:an V}{ε:ℝ}{k:ℕ}
def u:=i1 A H/Fintype.card V
def z(g:Perm V):=Z A H g/Fintype.card V
omit [DecidableEq V]in
lemma mN(hn:0<(Fintype.card V:ℝ)):u A H∈Set.Icc (0:ℝ) 1:=by
 unfold u i1
 constructor
 ·positivity
 ·apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  rw[div_le_iff₀' hn]
  exact mul_le_mul (Nat.cast_le.mpr (card_le_univ A)) (Nat.cast_le.mpr (card_le_univ H))
   (Nat.cast_nonneg _) (Nat.cast_nonneg _)
lemma kz(hp:σ.oR k ε)(hn:k≤Fintype.card V)(bC:0<(Fintype.card V:ℝ))
  (r:ℕ){S:Finset V}(hs:S.card+r≤k)
  (F:Perm V→ℝ)(hf:cK S F)(hb:∀g, |F g| ≤1):
  |(ar.b5 σ).E (fun g => F g * z A H g^r) -
    (ar.b5 (an.bf V)).E (fun g=>F g*z A H g^r)| ≤ε:=by
 let f (x:V) (g:Perm V):=eT A x*eT H (g x)-u A H
 have ay (x:V) (g:Perm V): |f x g| ≤1:=by
  have aF:eT A x*eT H (g x)∈Set.Icc (0:ℝ) 1:=by
   unfold eT
   split_ifs<;>norm_num
  unfold f
  exact abs_sub_le_iff.mpr ⟨by linarith[(mN A H bC).1,aF.2],
   by linarith[(mN A H bC).2,aF.1]⟩
 have aF (x:V):cK (insert x S) (f x):=by
  intro g h hh
  unfold f
  rw[hh x (mem_insert_self _ _)]
 have bz (g:Perm V):(∑x,f x g)=Z A H g:=by
  simp only[f,sum_sub_distrib,i2,sum_const,card_univ,nsmul_eq_mul,u,Z,
   mul_div_cancel₀ _ bC.ne']
 have h:=rW hp hn univ f ay r hs aF F hf hb
 simp only[bz,card_univ]at h
 simp only[z,div_pow]
 simp only[div_eq_mul_inv,←mul_assoc,ar.right,←sub_mul,abs_mul,abs_inv,
  abs_of_pos (pow_pos bC r)]
 exact(mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
  (by field_simp)
lemma sC (hn:0<(Fintype.card V:ℝ))(t:ℕ):
  (ar.b5 (an.bf V)).E (fun g=>z A H g^(2*t))≤
    ((t:ℝ)/Fintype.card V)^t:=by
 simp only[z,div_pow]
 simp only[div_eq_mul_inv,ar.right]
 refine(mul_le_mul_of_nonneg_right (mB A H hn t) (by positivity)).trans_eq ?_
 rw[pow_mul,pow_right_comm,mul_pow]
 field_simp
lemma tH(hp:σ.oR k ε)(hn:k≤Fintype.card V)(bC:0<(Fintype.card V:ℝ))
  (t:ℕ)(ht:2*t≤k):
  (ar.b5 σ).E (fun g=>z A H g^(2*t))+
  (ar.b5 (an.bf V)).E (fun g=>z A H g^(2*t))≤
    2*((t:ℝ)/Fintype.card V)^t+ε:=by
 have h:=kz A H hp hn bC (2*t) (S:=∅) (by simpa using ht)
  (fun _=>1) (fun _ _ _=>rfl) (by simp)
 simp only[one_mul]at h
 linarith only[(abs_le.mp h).1,(abs_le.mp h).2,sC A H bC t]
end cL
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
def a2(n m i:ℕ):ℝ:=(m.descFactorial i:ℝ)/(n:ℝ)^i
namespace a2
variable{n m i:ℕ}
lemma nn:0≤a2 n m i:=by unfold a2;positivity
lemma le(hm:m≤n):a2 n m i≤1:=by
 unfold a2
 refine div_le_one_of_le₀ ?_ (by positivity)
 norm_cast
 exact(Nat.descFactorial_le_pow m i).trans (Nat.pow_le_pow_left hm _)
lemma zero(n m:ℕ):a2 n m 0=1:=by simp[a2]
lemma succ(n m i:ℕ):
  a2 n m (i+1)=((m:ℝ)/n-(i:ℝ)/n)*a2 n m i:=by
 rcases le_total i m with h | h
 ·rw[a2,a2,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub h,pow_succ]
  simp only[div_eq_mul_inv,mul_inv]
  ring
 rcases h.eq_or_lt with h | h
 ·subst i
  simp[a2]
 simp[a2,Nat.descFactorial_eq_zero_iff_lt.mpr h]
lemma lT (hn:0<(n:ℝ))(i:ℕ):
  1-(i:ℝ)^2/n≤a2 n n i:=by
 induction i with
 | zero=>simp[a2]
 | succ i ih=>
  rw[succ,div_self hn.ne']
  push_cast
  have ay:=mul_le_mul_of_nonneg_left (le (i:=i) (le_refl n))
   (show 0≤(i:ℝ)/n by positivity)
  have aF:(i:ℝ)^2/n+(i:ℝ)/n≤((i:ℝ)+1)^2/n:=by
   rw[←add_div]
   exact div_le_div_of_nonneg_right (by nlinarith[Nat.cast_nonneg (α:=ℝ) i]) hn.le
  linarith only[ay,aF,ih]
lemma vB(hn:0<(n:ℝ))(hi:4*(i:ℝ)^2≤n):
  3/4≤a2 n n i:=by
 have h:(i:ℝ)^2/n≤1/4:=(div_le_iff₀ hn).mpr (by linarith only[hi])
 linarith only[lT hn i,h]
end a2
variable{V:Type}[Fintype V]{i:ℕ}
lemma n9(H:Finset V)(hn:0<(Fintype.card V:ℝ)):
  c2 i H=a2 (Fintype.card V) H.card i/
   a2 (Fintype.card V) (Fintype.card V) i:=by
 rw[c2,a2,a2,div_div_div_cancel_right₀ (by positivity)]
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cL
open ni.nj
variable{V:Type}[Fintype V][DecidableEq V](σ:an V)(A H:Finset V)(F:Perm V→ℝ){ε:ℝ}{k t:ℕ}
def cT (i r:ℕ)(g:Perm V):=
 F g*z A H g^r*a2 (Fintype.card V) (A∩dD H g).card i
def fF(i r:ℕ):=(ar.b5 σ).E (cT A H F i r)-(ar.b5 (an.bf V)).E (cT A H F i r)
lemma es (i r:ℕ):
  fF σ A H F (i+1) r=(u A H-(i:ℝ)/(Fintype.card V))*fF σ A H F i r+fF σ A H F i (r+1):=by
 have he (g:Perm V):cT A H F (i+1) r g=
   (u A H-(i:ℝ)/(Fintype.card V))*cT A H F i r g+cT A H F i (r+1) g:=by
  have h:((A∩dD H g).card:ℝ)/(Fintype.card V)=u A H+z A H g:=by
   rw[u,z,Z,bq,←add_div,add_sub_cancel]
  simp only[cT,a2.succ,h,pow_succ]
  ring
 simp only[fF,funext he,ar.uL,ar.left]
 ring
lemma oa(hp:σ.oR k ε)(hn:k≤(Fintype.card V))(bC:0<((Fintype.card V):ℝ))
  (hb:∀g, |F g| ≤1)(ht:2*t≤k)(i:ℕ):
  |fF σ A H F i (2*t)| ≤2*((t:ℝ)/(Fintype.card V))^t+ε:=by
 have ay (g:Perm V): |cT A H F i (2*t) g| ≤z A H g^(2*t):=by
  rw[cT,abs_mul,abs_mul,abs_of_nonneg a2.nn]
  refine le_trans (mul_le_of_le_one_right (by positivity)
   (a2.le (card_le_univ _))) ?_
  exact(mul_le_of_le_one_left (abs_nonneg _) (hb g)).trans_eq
   (abs_of_nonneg ((even_two_mul t).pow_nonneg _))
 refine(abs_sub _ _).trans ?_
 exact(add_le_add
  (((ar.b5 σ).abs_le _).trans ((ar.b5 σ).c7 ay))
  (((ar.b5 (an.bf V)).abs_le _).trans ((ar.b5 (an.bf V)).c7 ay))).trans (tH A H hp hn bC t ht)
lemma uP(hp:σ.oR k ε)(hn:k≤(Fintype.card V))(bC:0<((Fintype.card V):ℝ))
  {S:Finset V}(hf:cK S F)(hb:∀g, |F g| ≤1)(ht:S.card+2*t≤k)
  (i r:ℕ)(hi:i≤(Fintype.card V))(hr:r≤2*t):
  |fF σ A H F i r| ≤((i:ℝ)+1)^(2*t-r)*(2*((t:ℝ)/(Fintype.card V))^t+ε):=by
 induction i generalizing r with
 | zero=>
  have h:=kz A H hp hn bC r (by omega:S.card+r≤k) F hf hb
  unfold fF cT
  simp only[a2.zero,mul_one,Nat.cast_zero,zero_add,one_pow,one_mul]
  refine h.trans (le_add_of_nonneg_left ?_)
  positivity
 | succ i ih=>
  rcases hr.eq_or_lt with h|h
  ·subst r
   rw[Nat.sub_self,pow_zero,one_mul]
   exact oa σ A H F hp hn bC hb (by omega) _
  rw[es]
  have b6: |u A H-(i:ℝ)/(Fintype.card V)| ≤1:=by
   have ay:(i:ℝ)/(Fintype.card V)≤1:=div_le_one_of_le₀
    (Nat.cast_le.mpr (by omega)) bC.le
   have aF:0≤(i:ℝ)/(Fintype.card V):=by positivity
   exact abs_sub_le_iff.mpr ⟨by linarith[(mN A H bC).2],
    by linarith[(mN A H bC).1]⟩
  refine(abs_add_le _ _).trans ?_
  rw[abs_mul]
  refine(add_le_add ((mul_le_of_le_one_left (abs_nonneg _) b6).trans
   (ih r (by omega) hr)) (ih (r+1) (by omega) h)).trans ?_
  rw[←add_mul,show 2*t-r=2*t-(r+1)+1 by omega,pow_succ,pow_succ,Nat.cast_succ]
  have hB:0≤2*((t:ℝ)/(Fintype.card V))^t+ε:=(abs_nonneg _).trans
   (oa σ A H F hp hn bC hb (by omega) i)
  apply mul_le_mul_of_nonneg_right _ hB
  rw[←mul_add_one]
  exact mul_le_mul_of_nonneg_right
   (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
lemma cW(hp:σ.oR k ε)(hn:k≤(Fintype.card V))(bC:0<((Fintype.card V):ℝ))
  {S:Finset V}(hf:cK S F)(hb:∀g, |F g| ≤1)(ht:S.card+2*t≤k)
  (i:ℕ)(hi:i≤(Fintype.card V))(jt:4*(i:ℝ)^2≤(Fintype.card V)):
  |(ar.b5 σ).E (fun g => F g * c2 i (A ∩ dD H g)) -
    (ar.b5 (an.bf V)).E (fun g=>F g*c2 i (A∩dD H g))| ≤
    2*(((i:ℝ)+1)^(2*t)*(2*((t:ℝ)/(Fintype.card V))^t+ε)):=by
 have he:(a2 (Fintype.card V) (Fintype.card V) i)⁻¹≤2:=by
  have h:=a2.vB bC jt
  rw[inv_le_iff_one_le_mul₀ (by linarith only[h])]
  linarith only[h]
 have h:=uP σ A H F hp hn bC hf hb ht i 0 hi (by omega)
 unfold fF cT at h
 simp only[pow_zero,mul_one,Nat.sub_zero]at h
 conv_lhs=>simp only[n9 _ bC,div_eq_mul_inv,←mul_assoc,ar.right,←sub_mul,abs_mul,
  abs_of_nonneg (inv_nonneg.mpr a2.nn)]
 rw[mul_comm]
 exact mul_le_mul he h (abs_nonneg _) (by norm_num)
end cL
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
open cL
variable{V:Type}[Fintype V][DecidableEq V]{i:ℕ}
def iY(H:Finset V)(i:ℕ):=univ.filter (fun P:aa V i=>∀j,P j∈H)
lemma ob(H:Finset V)(i:ℕ):(iY H i).card=H.card.descFactorial i:=by
 let f (P:aa (↥H) i):aa V i:=P.trans (Function.Embedding.subtype _)
 have hf:Function.Injective f:=by
  intro P Q h
  exact Function.Embedding.ext fun j=>Subtype.ext (congrArg (fun R:aa V i=>R j) h)
 have he:iY H i=univ.image f:=by
  ext P
  simp only[iY,mem_filter,mem_image,mem_univ,true_and]
  constructor
  ·intro h
   exact⟨⟨fun j=>⟨P j,h j⟩,fun _ _ hh=>P.injective (congrArg Subtype.val hh)⟩,rfl⟩
  rintro⟨Q,rfl⟩ j
  exact(Q j).2
 rw[he,card_image_of_injective _ hf,card_univ,aq.b3,Fintype.card_coe]
lemma oc(H:Finset V)(hi:i≤Fintype.card V):
  (∑P:aa V i,bu H P)=Fintype.card (aa V i)*c2 i H:=by
 have hp:(0:ℝ)<(Fintype.card V).descFactorial i:=
  Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hi)
 simp only[bu,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 rw[←iY,ob,c2,aq.b3,mul_div_cancel₀ _ hp.ne']
lemma lU(H:Finset V)(P:aa V i):
  (ar.b5 (an.bf V)).E (fun g=>bu H (ah i g P))=c2 i H:=by
 have hi:i≤Fintype.card V:=by simpa using Fintype.card_le_of_embedding P
 have hp:(0:ℝ)<Fintype.card (aa V i):=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨P⟩)
 rw[ar.cG,an.gD P (bu H),←mul_sum,oc H hi,
  inv_mul_cancel_left₀ hp.ne']
omit [Fintype V]in
lemma od(H:Finset V)(g:Perm V)(P:aa V i):
  bu H (ah i g P)=bu (dD H g) P:=by
 simp only[bu,ky]
 rfl
omit [Fintype V]in
lemma pP(H:Finset V)(P:aa V i):bu H P∈Set.Icc (0:ℝ) 1:=by
 unfold bu
 split<;>simp
lemma rm(σ:an V)(f:Perm V→ℝ):
  (ar.b5 σ.reverse).E f=(ar.b5 σ).E (fun g=>f g⁻¹):=by
 symm
 exact Fintype.sum_equiv (Equiv.inv _) _ _ fun g=>by
  simp only[ar.b5,an.reverse,Equiv.inv_apply,inv_inv]
lemma oe{σ:an V}{ε:ℝ}(h:dW.ja σ i ε):σ.reverse.oR i ε:=by
 apply ni.nj.ff
 intro P Q
 have he:σ.reverse.aP P Q=σ.aP Q P:=by
  symm
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g=> ?_
  have wP:ah i g⁻¹ P=Q↔ah i g Q=P:=
   ((ah i g).symm_apply_eq).trans eq_comm
  simp only[Equiv.inv_apply,an.reverse,inv_inv,wP]
 rw[he]
 exact h Q P
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cL
open ni.nj
variable{V:Type}[Fintype V][DecidableEq V](σ:an V)(H:Finset V)(F:Perm V→ℝ){ε δ:ℝ}{i k t:ℕ}
def f3(P:aa V i):=
 (ar.b5 σ).E (fun g=>F g*bu H (ah i g P))
def dE(P:aa V i):=f3 σ H F P-f3 (an.bf V) H F P
lemma gO(Y:aa V i→ℝ):
  (∑P,Y P*f3 σ H F P)=(ar.b5 σ).E (fun g=>
    F g*∑P,Y P*bu H (ah i g P)):=by
 simp only[f3,←ar.left,←ar.b0,mul_sum]
 exact ar.congr _ fun g=>sum_congr rfl fun P _=>mul_left_comm _ _ _
lemma sD(g:Perm V)(hi:i≤Fintype.card V):
  (∑P,bu H (ah i g P)*f3 σ H F P)=
    Fintype.card (aa V i)*
    (ar.b5 σ).E (fun h=>F h*c2 i (dD H g∩dD H h)):=by
 rw[gO]
 simp only[od,←ko,oc _ hi,←ar.left]
 exact ar.congr _ fun h=>mul_left_comm _ _ _
lemma uQ(hi:i≤Fintype.card V)(hb:∀g, |F g| ≤1)
  (hc:∀A, |(ar.b5 σ).E (fun g=>F g*c2 i (A∩dD H g)) -
    (ar.b5 (an.bf V)).E (fun g=>F g*c2 i (A∩dD H g))| ≤δ):
  (∑P:aa V i,dE σ H F P^2)≤Fintype.card (aa V i)*(2*δ):=by
 let n:=(Fintype.card (aa V i):ℝ)
 let Y:aa V i→ℝ:=dE σ H F
 let J (g:Perm V):=F g*∑P,Y P*bu H (ah i g P)
 have hJ (g:Perm V): |J g| ≤n*δ:=by
  rw[show J g=F g*∑P,bu H (ah i g P)*Y P from by
   simp only[J];congr 1;exact sum_congr rfl fun _ _=>mul_comm _ _,abs_mul]
  refine(mul_le_of_le_one_left (abs_nonneg _) (hb g)).trans ?_
  simp only[Y,dE,mul_sub,sum_sub_distrib]
  simp only[sD _ H F g hi,←mul_sub,abs_mul,
   Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hc _) (Nat.cast_nonneg _)
 have he:(∑P,Y P^2)=(ar.b5 σ).E J-(ar.b5 (an.bf V)).E J:=by
  unfold J
  rw[←gO,←gO,←sum_sub_distrib]
  exact sum_congr rfl fun P _=>by rw[←mul_sub,_root_.sq];rfl
 rw[he]
 have hl (p:ar (Perm V)): |p.E J| ≤n*δ:=(p.abs_le _).trans (p.dL hJ)
 exact(le_abs_self _).trans ((abs_sub _ _).trans
  ((add_le_add (hl _) (hl _)).trans_eq (by unfold n;ring)))
lemma xo(hp:σ.oR k ε)(hn:k≤Fintype.card V)(bC:0<(Fintype.card V:ℝ))
  {S:Finset V}(hf:cK S F)(hb:∀g, |F g| ≤1)(ht:S.card+2*t≤k)
  (hi:i≤Fintype.card V)(jt:4*(i:ℝ)^2≤Fintype.card V)
  (oA:4*(((i:ℝ)+1)^(2*t)*(2*((t:ℝ)/Fintype.card V)^t+ε))≤δ^2):
  (∑P:aa V i,dE σ H F P^2)≤Fintype.card (aa V i)*δ^2:=by
 refine(uQ σ H F hi hb (fun A=>cW σ A H F hp hn bC hf hb ht i hi jt)).trans ?_
 exact mul_le_mul_of_nonneg_left (by linarith only[oA]) (Nat.cast_nonneg _)
end cL
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
open ni.nj cL
variable{V:Type}[Fintype V][DecidableEq V]{σ:an V}{ε δ:ℝ}{i k s t:ℕ}
lemma wQ(hp:dW.ja σ k ε)(hn:k≤Fintype.card V)
  (bC:0<(Fintype.card V:ℝ))(ht:2*t≤k)
  (hi:i≤Fintype.card V)(jt:4*(i:ℝ)^2≤Fintype.card V)
  (oA:4*(((i:ℝ)+1)^(2*t)*(2*((t:ℝ)/Fintype.card V)^t+ε))≤δ^2):
  pJ σ i δ:=by
 intro H
 have h:=xo σ.reverse H (fun _=>1) (oe hp) hn bC
  (S:=∅) (fun _ _ _=>rfl) (by simp) (by simpa using ht) hi jt oA
 simpa only[dE,f3,one_mul,rm,lU]using h
def dF(w:Perm V)(z u:Fin s→V)(g:Perm V):ℝ:=
 if aG (Fin s) w (aG (Fin s) g z)=aG (Fin s) g u then 1 else 0
omit [Fintype V]in
lemma og(w:Perm V)(z u:Fin s→V):
  cK (univ.image z∪univ.image u) (dF w z u):=by
 intro g h he
 have hz:aG (Fin s) g z=aG (Fin s) h z:=
  funext fun j=>he _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
 have hu:aG (Fin s) g u=aG (Fin s) h u:=
  funext fun j=>he _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
 rw[dF,dF,hz,hu]
lemma sE(p:an V)(H:Finset V)(w:Perm V)(P:aa V i)
  (z u:Fin s→V):d7 p H w P z u=f3 p H (dF w z u) P:=by
 simp only[d7,f3,dF,ite_mul,one_mul,zero_mul]
lemma uR(hp:dW.ja σ k ε)(hn:k≤Fintype.card V)
  (bC:0<(Fintype.card V:ℝ))(ht:2*s+2*t≤k)
  (hi:i≤Fintype.card V)(jt:4*(i:ℝ)^2≤Fintype.card V)
  (oA:4*(((i:ℝ)+1)^(2*t)*(2*((t:ℝ)/Fintype.card V)^t+ε))≤δ^2):
  iZ σ i s δ:=by
 intro H w z u
 have hs:(univ.image z∪univ.image u).card+2*t≤k:=by
  refine le_trans (Nat.add_le_add_right
   ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _) ?_
  simpa only[card_univ,Fintype.card_fin,two_mul]using ht
 refine le_trans ?_ (xo σ H (dF w z u) (ff hp) hn bC
  (og w z u) (fun _=>by unfold dF;split<;>simp) hs hi jt oA)
 refine sum_le_sum fun P _=> ?_
 by_cases hy:fJ (aT P) z∧fJ (aT P) u
 ·simp only[ed,dA,hy,true_and,↓reduceIte,dE,sE,le_refl]
 simp only[ed,dA,hy,↓reduceIte,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
  zero_pow]
 exact sq_nonneg _
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
lemma sF{n:ℝ}{i t k:ℕ}(hn:12≤n)
  (hk:100≤k)(hi:(i:ℝ)+1≤n^((1:ℝ)/100))
  (ht:(t:ℝ)≤n^((1:ℝ)/100))(mh:t≤k)(wR:47*k≤100*t):
  4*(((i:ℝ)+1)^(2*t)*(2*((t:ℝ)/n)^t+n^(-100*(k:ℝ))))≤
   (n^(-(k:ℝ)/5))^2:=by
 have bC:1≤n:=by linarith only[hn]
 have bG:0<n:=by linarith only[hn]
 have sG:(t:ℝ)≤k:=by exact_mod_cast mh
 have vC:47*(k:ℝ)≤100*t:=by exact_mod_cast wR
 have lV:(100:ℝ)≤k:=by exact_mod_cast hk
 have he:n^(-100*(k:ℝ))≤n^((1/100-1)*(t:ℝ)):=
  Real.rpow_le_rpow_of_exponent_le bC (by linarith only[sG,lV])
 have vD:((t:ℝ)/n)^t≤n^((1/100-1)*(t:ℝ)):=by
  rw[Real.rpow_mul_natCast bG.le,Real.rpow_sub bG,Real.rpow_one]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht bG.le) _
 have oh:((i:ℝ)+1)^(2*t)≤n^((1/100)*((2:ℝ)*t)):=by
  rw[show(2:ℝ)*t=((2*t:ℕ):ℝ) by push_cast;rfl,Real.rpow_mul_natCast bG.le]
  exact pow_le_pow_left₀ (by positivity) hi _
 calc
  _≤4*(n^((1/100)*((2:ℝ)*t))*(3*n^((1/100-1)*(t:ℝ)))):=
   mul_le_mul_of_nonneg_left (mul_le_mul oh (by linarith only[vD,he])
    (by positivity) (by positivity)) (by norm_num)
  _=12*(n^((1/100)*((2:ℝ)*t))*n^((1/100-1)*(t:ℝ))):=by ring
  _≤n*(n^((1/100)*((2:ℝ)*t))*n^((1/100-1)*(t:ℝ))):=
   mul_le_mul_of_nonneg_right hn (by positivity)
  _≤_:=by
   conv_lhs=>lhs;rw[←Real.rpow_one n]
   rw[←Real.rpow_add bG,←Real.rpow_add bG,
    ←Real.rpow_mul_natCast bG.le]
   push_cast
   exact Real.rpow_le_rpow_of_exponent_le bC (by linarith only[vC,lV])
variable{V:Type}[Fintype V][DecidableEq V]{σ:an V}{i k:ℕ}
lemma qr(hp:b8 σ k)
  (hn:12≤(Fintype.card V:ℝ))(hk:100≤k)(kI:k≤Fintype.card V)
  (wS:(k:ℝ)≤(Fintype.card V:ℝ)^((1:ℝ)/100))
  (hi:i≤Fintype.card V)(jt:4*(i:ℝ)^2≤Fintype.card V)
  (wT:(i:ℝ)+1≤(Fintype.card V:ℝ)^((1:ℝ)/100)):
  pJ σ i ((Fintype.card V:ℝ)^(-(k:ℝ)/5))∧
  iZ σ i (k/100) ((Fintype.card V:ℝ)^(-(k:ℝ)/5)):=by
 let t:=48*k/100
 have ht:t≤k:=by unfold t;omega
 have h:=sF (t:=t) hn hk wT ((Nat.cast_le.mpr ht).trans wS) ht (by unfold t;omega)
 have bC:0<(Fintype.card V:ℝ):=by linarith only[hn]
 exact⟨wQ (hp k le_rfl) kI bC (by unfold t;omega) hi jt h,
  uR (hp k le_rfl) kI bC (by unfold t;omega) hi jt h⟩
end
end ag.al
end
end ab
end
section
namespace ab
section
namespace ag.al.cq
open Finset Equiv aQ
noncomputable section
variable{α:Type}[DecidableEq α]{θ d:ℝ}
def kJ(θ:ℝ)(w:Perm α)(S:Finset α):=θ^(bF w S).card
lemma sH(rn:0<θ)(w:Perm α)(S:Finset α):0≤kJ θ w S:=by
 unfold kJ
 positivity
lemma tI(rn:0<θ)(uS:θ≤1)(w:Perm α)(S:Finset α)(z:α)(hz:z∉S):
  kJ θ w (insert z S)≤
   (θ+(if w z=z then 1 else 0)+(if z∈jG w S then θ⁻¹ else 0))*
   kJ θ w S:=by
 have hp:=sH rn w S
 by_cases hb:z∈jG w S
 ·simp only[hb,↓reduceIte]
  refine le_trans (b:=θ⁻¹*kJ θ w S) ?_
   (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by split<;>positivity)) hp)
  have f8:bF w S⊆insert z (bF w (insert z S)):=by
   intro y hy
   obtain⟨h,hs⟩:=mem_sdiff.mp hy
   by_cases he:y=z
   ·exact mem_insert.mpr (.inl he)
   exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨image_mono w (subset_insert _ _) h,
    fun hh=>(mem_insert.mp hh).elim he hs⟩))
  have hc:=(card_le_card f8).trans (card_insert_le _ _)
  have h:=pow_le_pow_of_le_one rn.le uS hc
  rw[pow_succ]at h
  exact(le_inv_mul_iff₀ rn).mpr ((mul_comm _ _).le.trans h)
 have hn:w z∉bF w S:=by
  intro h
  obtain⟨x,hx,he⟩:=mem_image.mp (mem_sdiff.mp h).1
  exact hz (w.injective he▸hx)
 unfold kJ
 rw[qw w S z hb]
 by_cases he:w z=z
 ·simp only[hb,he,↓reduceIte]
  unfold kJ at hp
  nlinarith only[rn,hp]
 ·simp only[hb,he,↓reduceIte,card_insert_of_notMem hn,pow_succ]
  exact le_of_eq (by ring)
variable[Fintype α]
structure dY(w:Perm α)(s:ℕ)(θ d:ℝ):Prop where
 b4:0<θ
 tI:θ≤1
 nn:0≤d
 step:(Fintype.card α:ℝ)*θ+ag.a1 w+2*s*θ⁻¹≤((Fintype.card α:ℝ)-s)*d
 dQ:2*s≤Fintype.card α
 uI:(s:ℝ)≤θ*((Fintype.card α:ℝ)-2*s)
variable{w:Perm α}{s:ℕ}
lemma dY.c7(h:dY w s θ d){j:ℕ}(hj:j≤ s):dY w j θ d:=by
 have h':(j:ℝ)≤ s:=by exact_mod_cast hj
 refine⟨h.b4,h.tI,h.nn,?_,by have:=h.dQ;omega,?_⟩
 ·linarith only[h.step,mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr h.b4.le),
   mul_le_mul_of_nonneg_right h' h.nn]
 ·linarith only[h.uI,h',mul_le_mul_of_nonneg_left h' h.b4.le]
lemma sI(S:Finset α)(h:dY w S.card θ d):
  (∑z∈univ\S,kJ θ w (insert z S))≤
    ((univ\S).card:ℝ)*(d*kJ θ w S):=by
 let L:=univ\S
 have hf:(L.filter fun z=>w z=z).card≤ag.a1 w:=
  card_le_card (filter_subset_filter _ (subset_univ L))
 have ht:(L.filter fun z=>z∈jG w S).card≤S.card+S.card:=by
  have hs:(L.filter fun z=>z∈jG w S)⊆jG w S:=
   fun _ h=>(mem_filter.mp h).2
  exact(card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
 have hc:L.card=Fintype.card α-S.card:=by
  unfold L
  rw[card_sdiff_of_subset (subset_univ _),card_univ]
 have hh:(∑z∈L,(θ+(if w z=z then 1 else 0)+
   (if z∈jG w S then θ⁻¹ else 0)))≤L.card*d:=by
  have hL:(L.card:ℝ)=Fintype.card α-(S.card:ℝ):=by
   rw[hc,Nat.cast_sub (card_le_univ _)]
  have ay:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
   (inv_nonneg.mpr h.b4.le)
  push_cast at ay
  simp only[sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,hL]
  linarith only[h.step,ay,(Nat.cast_le (α:=ℝ)).mpr hf,
   mul_nonneg (Nat.cast_nonneg S.card) h.b4.le]
 refine(sum_le_sum (s:=L) fun z hz=>tI h.b4 h.tI w S z (mem_sdiff.mp hz).2).trans ?_
 rw[←sum_mul,←mul_assoc]
 exact mul_le_mul_of_nonneg_right hh (sH h.b4 w S)
lemma nt (h : dY w s θ d) :
  (∑S∈(univ:Finset α).powersetCard s,kJ θ w S)≤
    (((univ:Finset α).powersetCard s).card:ℝ)*d^s:=by
 let U:Finset α:=univ
 induction s with
 | zero=>simp[kJ,bF]
 | succ s ih=>
  specialize ih (h.c7 (Nat.le_succ _))
  have bq:=bH.eF U s
  have fE:0<((s+1:ℕ):ℝ):=by positivity
  apply(mul_le_mul_iff_right₀ fE).mp
  calc
   _=∑S∈U.powersetCard (s+1),∑_z∈S,kJ θ w S:=by
    rw[mul_sum]
    apply sum_congr rfl
    intro S hs
    rw[sum_const,nsmul_eq_mul,(mem_powersetCard.mp hs).2]
   _=∑R∈U.powersetCard s,∑z∈U\R,kJ θ w (insert z R):=
    bH.eU U s (fun S _=>kJ θ w S)
   _≤∑R∈U.powersetCard s,((U.card-s:ℕ):ℝ)*(d*kJ θ w R):=by
    apply sum_le_sum
    intro R hr
    obtain⟨jO,eV⟩:=mem_powersetCard.mp hr
    have h:=sI R (h.c7 (by omega))
    change((∑z∈U\R,kJ θ w (insert z R))≤
          ((U\R).card:ℝ)*(d*kJ θ w R))at h
    rw[card_sdiff_of_subset jO,eV]at h
    exact h
   _≤((U.card-s:ℕ):ℝ)*(d*(((U.powersetCard s).card:ℝ)*d^s)):=by
    rw[←mul_sum,←mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih h.nn) (by positivity)
   _=_:=by
    change _=((s+1:ℕ):ℝ)*(((U.powersetCard (s+1)).card:ℝ)*d^(s+1))
    rw[pow_succ,←mul_assoc ((s+1:ℕ):ℝ),mul_comm ((s+1:ℕ):ℝ),bq]
    ring
end
end ag.al.cq
end
section
namespace ag.al.cq
open Finset Equiv aQ aL bI
noncomputable section
variable{α κ ι J Ω:Type}[DecidableEq α][Fintype α][DecidableEq κ][Fintype κ][DecidableEq ι][Fintype ι][DecidableEq J][Fintype J]{θ:ℝ}
lemma sJ(rn:0<θ)(m k:ℕ)(hm:k≤ m)(hk:(k:ℝ)≤θ*(m-k:ℝ)):
  (k.factorial:ℝ)/m.descFactorial k≤θ^k:=by
 have hp:0<(m.descFactorial k:ℝ):=Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm)
 rw[div_le_iff₀ hp]
 calc
  _≤(k:ℝ)^k:=by exact_mod_cast k.factorial_le_pow
  _≤(θ*(m-k:ℝ))^k:=pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
  _=θ^k*((m-k:ℝ))^k:=mul_pow _ _ _
  _≤_:=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   rw[←Nat.cast_sub hm]
   norm_cast
   exact(Nat.pow_le_pow_left (by omega:m-k≤ m+1-k) k).trans
    (Nat.pow_sub_le_descFactorial m k)
lemma oi{Y:Finset α}{f:(ι→α)→ℝ}
  (hf:bo f)(hs:aK Y f)(rn:0<θ)
  (m:ℕ)(hm:Fintype.card ι≤ m)
  (hk:(Fintype.card ι:ℝ)≤θ*(m-Fintype.card ι:ℝ)):
  ∑x,(af Y f x/(m.descFactorial (Fintype.card ι):ℝ))^2≤
   (θ^Fintype.card ι)^2*∑x,f x^2:=by
 let k:=Fintype.card ι
 let d:ℝ:=m.descFactorial k
 calc
  _=(∑x,af Y f x^2)/d^2:=by simp only[k,d,div_pow,sum_div]
  _≤((k.factorial:ℝ)^2*∑x,f x^2)/d^2:=
    div_le_div_of_nonneg_right (kL hf hs) (sq_nonneg _)
  _=((k.factorial:ℝ)/d)^2*∑x,f x^2:=by rw[div_pow,div_mul_eq_mul_div]
  _≤_:=mul_le_mul_of_nonneg_right
   (pow_le_pow_left₀ (by positivity) (sJ rn m k hm hk) 2)
   (sum_nonneg fun _ _=>sq_nonneg _)
lemma ll{f:(κ→α)→ℝ}(hf:bo f)
  (hz:∀x,f x≠0→Function.Injective x)
  (eO d3:J⊕ι≃κ)
  (rn:0<θ)
  (hm:Fintype.card ι≤Fintype.card α-Fintype.card κ)
  (hk:(Fintype.card ι:ℝ)≤θ*(((Fintype.card α-Fintype.card κ:ℕ):ℝ)-Fintype.card ι)):
  ∑x,cU eO d3 f x^2≤
   (θ^Fintype.card ι)^2*∑x,f x^2:=by
 rw[←(aU eO α).symm.sum_comp (fun x=>cU eO d3 f x^2),
   ←(aU d3 α).symm.sum_comp (fun x=>f x^2),
   Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
 apply sum_le_sum
 intro y _
 simpa only[cU,Equiv.apply_symm_apply,dq]using
  oi (gR hf d3 y) (eN hz d3 y) rn _ hm hk
lemma tJ{f:(κ→α)→ℝ}(hf:bo f)
  (hz:∀x,f x≠0→Function.Injective x)
  (S:Finset Ω)(dn:S.Nonempty)(k:Ω→ℕ)
  (eO d3:∀ω,Fin (Fintype.card κ-k ω)⊕Fin (k ω)≃κ)
  {d:ℝ}{w:Perm α}(h:dY w (Fintype.card κ) θ d)
  (hm:∀ω∈S,k ω≤Fintype.card κ)
  (C:ℝ)(hc:∑ω∈S,θ^k ω≤(S.card:ℝ)*C):
  ∑x,((∑ω∈S,cU (eO ω) (d3 ω) f x)/(S.card:ℝ))^2≤
   C^2*∑x,f x^2:=by
 let g:=fun ω=>cU (eO ω) (d3 ω) f
 let c:=fun ω=>θ^k ω
 have hb (ω:Ω) (ya:ω∈S):
   ∑x,g ω x^2≤c ω^2*∑x,f x^2:=by
  have hs:=h.dQ
  have rA:=hm ω ya
  have ay:Fintype.card (Fin (k ω))≤Fintype.card α-Fintype.card κ:=by
   rw[Fintype.card_fin]
   omega
  have aF:(Fintype.card (Fin (k ω)):ℝ)≤
    θ*(((Fintype.card α-Fintype.card κ:ℕ):ℝ)-Fintype.card (Fin (k ω))):=by
   rw[Fintype.card_fin,Nat.cast_sub (by omega)]
   have b6:(k ω:ℝ)≤Fintype.card κ:=Nat.cast_le.mpr rA
   linarith only[h.uI,b6,mul_le_mul_of_nonneg_left b6 h.b4.le]
  simpa only[Fintype.card_fin]using ll hf hz (eO ω) (d3 ω) h.b4 ay aF
 have xp (ω:Ω) (_:ω∈S):0≤c ω:=pow_nonneg h.b4.le _
 have fE:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr dn
 have hC:(∑ω∈S,c ω)/(S.card:ℝ)≤C:=by
  rw[div_le_iff₀ fE,mul_comm]
  exact hc
 have hR:0≤∑x,f x^2:=sum_nonneg fun _ _=>sq_nonneg _
 calc
  _=(∑x,(∑ω∈S,g ω x)^2)/(S.card:ℝ)^2:=by
   simp only[g,div_pow]
   rw[←sum_div]
  _≤((∑ω∈S,c ω)^2*∑x,f x^2)/(S.card:ℝ)^2:=
   div_le_div_of_nonneg_right (kM S g c _ xp hR hb) (sq_nonneg _)
  _=((∑ω∈S,c ω)/(S.card:ℝ))^2*∑x,f x^2:=by
   rw[div_pow,div_mul_eq_mul_div]
  _≤_:=mul_le_mul_of_nonneg_right
   (pow_le_pow_left₀ (div_nonneg (sum_nonneg xp) fE.le) hC 2) hR
end
end ag.al.cq
end
section
namespace ag.al.cq
open Finset Equiv aQ aL bI cX
noncomputable section
variable{α κ Ω O:Type}[Fintype α][DecidableEq α][Fintype κ][DecidableEq κ][Fintype Ω][Fintype O]{θ d:ℝ}
lemma oj(w:Equiv.Perm α)(s:ℕ)
  (h:dY w s θ d):
  (∑p:aR α s×O,kJ θ w p.1.val)≤
    (Fintype.card (aR α s×O):ℝ)*d^s:=by
 have base:(∑A:aR α s,kJ θ w A.val)≤
   (Fintype.card (aR α s):ℝ)*d^s:=by
  have h:=nt h
  rw[←sum_attach _ (kJ θ w)]at h
  simpa only[aR,Fintype.card_coe,univ_eq_attach]using h
 rw[Fintype.sum_prod_type_right]
 change(∑_:O,∑A:aR α s,kJ θ w A.val)≤_
 rw[sum_const,card_univ,nsmul_eq_mul,
  Fintype.card_prod,Nat.cast_mul,mul_comm (Fintype.card (aR α s):ℝ),mul_assoc]
 exact mul_le_mul_of_nonneg_left base (by positivity)
lemma sK[Nonempty O](w:Equiv.Perm α)
  (h:dY w (Fintype.card κ) θ d)
  (e:Ω≃aR α (Fintype.card κ)×O)(k:Ω→ℕ)
  (hk:∀a,k a=(bF w (e a).1.val).card)
  (eO d3:∀a,ly κ (k a)≃κ)
  {f:(κ→α)→ℝ}(hf:bo f)(hz:∀x,f x≠0→Function.Injective x):
  (∑x:κ↪α,((∑a,cU (eO a) (d3 a) f x)/(Fintype.card Ω:ℝ))^2)≤
    (d^Fintype.card κ)^2*∑x:κ↪α,f x^2:=by
 have hs:Nonempty (aR α (Fintype.card κ)):=jI (by have:=h.dQ;omega)
 have dn:(univ:Finset Ω).Nonempty:=by
  obtain⟨A⟩:=hs
  exact⟨e.symm (A,Classical.arbitrary O),mem_univ _⟩
 have hm (a:Ω) (_:a∈(univ:Finset Ω)):k a≤Fintype.card κ:=by
  rw[hk]
  exact m2 w (e a).1
 have hw:(∑a,θ^k a)≤
   ((univ:Finset Ω).card:ℝ)*d^Fintype.card κ:=by
  rw[card_univ,Fintype.card_congr e]
  refine le_trans ?_ (oj (O:=O) w _ h)
  rw[←e.sum_comp (fun p=>kJ θ w p.1.val)]
  exact le_of_eq (sum_congr rfl (fun a _=>by rw[hk];rfl))
 have bound:=tJ hf hz univ dn k eO d3 h hm _ hw
 rw[card_univ]at bound
 exact jE f (fun x=>(∑a,cU (eO a) (d3 a) f x)/
  (Fintype.card Ω:ℝ)) _ hz bound
lemma tK(w:Equiv.Perm α)
  (h:dY w (Fintype.card κ) θ d)
  {f:(κ→α)→ℝ}(hf:bo f)(hz:∀z,f z≠0→Function.Injective z):
  (∑x:κ↪α,(b2 w f x)^2)≤
    (d^Fintype.card κ)^2*∑x:κ↪α,f x^2:=by
 choose eO d3 s8 using(g3 (κ:=κ) w)
 refine le_trans ?_ (sK w h ej
  (fun X=>(bF w (bn X)).card) (fun X=>by rw[ek]) eO d3 hf hz)
 apply le_of_eq
 apply sum_congr rfl
 intro x _
 rw[s7 w x eO d3 s8 hz]
lemma om(w:Equiv.Perm α)
  (h:dY w (Fintype.card κ) θ d)
  {f:(κ→α)→ℝ}(hf:bo f)(hz:∀z,f z≠0→Function.Injective z):
  (∑x:κ↪α,f x*b2 w f x)≤
    d^Fintype.card κ*∑x:κ↪α,f x^2:=by
 have he:0≤∑x:κ↪α,f x^2:=sum_nonneg fun _ _=>sq_nonneg _
 apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg h.nn _) he)
 exact(sum_mul_sq_le_sq_mul_sq univ (fun x:κ↪α=>f x) (b2 w f)).trans
  ((mul_le_mul_of_nonneg_left (tK w h hf hz) he).trans_eq (by ring))
end
end ag.al.cq
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cq
open _root_.ab.aC dy cb cX
variable{V:Type}[Fintype V][DecidableEq V]{i s:ℕ}(P:aa V i)(g w:Perm V)(v:jh V s)
lemma pQ(x:aa V i)(v:(Fin s→V)→ℝ)
  (hv:ak.a3 aT x v)(F:(Fin s→V)→ℝ)
  (hF:∀z,v z=0→F z=0):
  (∑z,F z)=∑z:Fin s↪↥(af x),F (lift x z):=by
 classical
 let vE:=fun z:Fin s↪↥(af x)=>(lift x z:Fin s→V)
 have he:(∑z∈univ.image vE,F z)=
   ∑z:Fin s↪↥(af x),F (lift x z):=by
  rw[sum_image]
  intro a _ b _ h
  exact Function.Embedding.ext fun k=>Subtype.ext (congrFun h k)
 rw[←he]
 symm
 apply sum_subset (subset_univ _)
 intro z _ hz
 apply hF
 apply hv.1
 intro h
 let w:Fin s↪↥(af x):=
  ⟨fun k=>⟨z k,aI.mpr (h.2 k)⟩,fun _ _ jD=>h.1 (congrArg Subtype.val jD)⟩
 exact hz (mem_image.mpr ⟨w,mem_univ _,rfl⟩)
def ext(h:Perm ↥(af P)):Perm V:=
 Perm.subtypeCongr (p:=fun x=>x∈af P) h (Equiv.refl _)
lemma ro(h:Perm ↥(af P)):ah i (ext P h) P=P:=by
 refine Function.Embedding.ext fun j=> ?_
 have h':P j∉af P:=fun hh=>(aI.mp hh) j rfl
 exact Perm.subtypeCongr.right_apply h (Equiv.refl _) h'
lemma lW(h:Perm ↥(af P))(x:↥(af P)):
  ext P h x.val=(h x).val:=Perm.subtypeCongr.left_apply_subtype h (Equiv.refl _) x
lemma cM(hg:∀j,w (g (P j))=g (P j))(h:Perm ↥(af P))
  (x:Fin s↪↥(af P)):
  v (aG (Fin s) ((g*ext P h)⁻¹*w*(g*ext P h)) (lift P x))=
   cS P v (ec (iN P g w 1) h x):=by
 apply congrArg v
 funext j
 change(g*ext P h).symm (w ((g*ext P h) (x j).val))=
  (h.symm (iN P g w 1 (h (x j)))).val
 rw[Equiv.symm_apply_eq,Perm.mul_apply,Perm.mul_apply,lW,lW,apply_symm_apply]
 exact(ma P g w 1 hg _ _).mp rfl
lemma sL(hg:∀j,w (g (P j))=g (P j))
  (hv:ak.a3 aT P v):
  ar.eK.E (fun h:Perm ↥(af P)=>
   fp v v ((g*ext P h)⁻¹*w*(g*ext P h)))=
  ∑x:Fin s↪↥(af P),cS P v x*
   b2 (iN P g w 1) (cS P v) x:=by
 have h (u:Perm ↥(af P)):
   fp v v ((g*ext P u)⁻¹*w*(g*ext P u))=
   ∑x:Fin s↪↥(af P),cS P v x*
    cS P v (ec (iN P g w 1) u x):=by
  rw[fp,pQ P v hv _ (by intro z hz;rw[hz,zero_mul])]
  exact sum_congr rfl fun x _=>by rw[cM P g w v hg];rfl
 simp only[h,ar.b0,ar.left,ar.uM,b2]
omit [DecidableEq V]in
lemma tL(v:jh V s)(h:Perm V):fp v v h≤aw v:=by
 have he:0≤aw v:=sum_nonneg fun _ _=>sq_nonneg _
 apply le_of_sq_le_sq _ he
 refine(sum_mul_sq_le_sq_mul_sq univ v (fun z=>v (aG (Fin s) h z))).trans_eq ?_
 rw[Equiv.sum_comp (aG (Fin s) h) (fun z=>v z^2),_root_.sq]
 rfl
lemma rp{θ d q:ℝ}(hg:∀j,w (g (P j))=g (P j))
  (hv:ak.a3 aT P v)
  (hh:(a1 w:ℝ)≤q→dY (iN P g w 1) s θ d):
  ar.eK.E (fun h:Perm ↥(af P)=>
   fp v v ((g*ext P h)⁻¹*w*(g*ext P h)))≤
   (if(a1 w:ℝ)≤q then d^s else 1)*aw v:=by
 split
 next h=>
  rw[sL _ _ _ _ hg hv]
  have h':dY (iN P g w 1) (Fintype.card (Fin s)) θ d:=by
   rw[Fintype.card_fin];exact hh h
  simpa only[Fintype.card_fin,aC.vg hv,ak.sq,aw]using
   om _ h' (aC.a3 hv) (aC.support hv)
 next=>
  rw[one_mul]
  exact ar.dL _ fun h=>tL _ _
end cq
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cq
open _root_.ab.aC cb
variable{V:Type}[Fintype V][DecidableEq V]{i s:ℕ}(P:aa V i)(v:jh V s)(w:Perm V)(H:Finset V)
lemma dT:
  test (an.bf V) H w P v=
  (ar.b5 (an.bf V)).E fun g=>bu H (ah i g P)*
    ar.eK.E (fun h:Perm ↥(af P)=>
     fp v v ((g*ext P h)⁻¹*w*(g*ext P h))):=by
 simp only[←ar.left]
 rw[ar.swap]
 symm
 refine Eq.trans ?_ (ar.dS (ar.eK (X:=Perm ↥(af P))) _)
 apply ar.congr
 intro h
 refine Fintype.sum_equiv (Equiv.mulRight (ext P h)) _ _ fun g=> ?_
 change(ar.b5 (an.bf V)).w g*_=
  (ar.b5 (an.bf V)).w (g*ext P h)*(bu H (ah i (g*ext P h) P)*_)
 rw[v9,ro]
 rfl
lemma vF{θ d q:ℝ}(rn:0<θ)(uS:θ≤1)(hd:0≤d)
  (hi:i≤Fintype.card V)(hs:i+2*s≤Fintype.card V)
  (vG:(s:ℝ)≤θ*((Fintype.card V:ℝ)-i-2*s))
  (dr:(Fintype.card V:ℝ)*θ+q+2*s*θ⁻¹≤((Fintype.card V:ℝ)-i-s)*d):
  n5 V i s q (d^s):=by
 intro H w hw P v hv
 rw[dT,←lU H P,←ar.right,←ar.right]
 refine ar.c7 _ fun g=> ?_
 rw[mul_assoc]
 by_cases hg:∀j,g (P j)∈H
 ·have hh:∀j,w (g (P j))=g (P j):=fun j=>hw _ (hg j)
  apply mul_le_mul_of_nonneg_left _ (pP H (ah i g P)).1
  refine rp (θ:=θ) _ _ _ _ hh hv (fun hf=> ?_)
  have h:a1 (iN P g w 1)+i=a1 w:=m9 P g w 1 hh
  have h':(a1 (iN P g w 1):ℝ)≤q:=
   (Nat.cast_le.mpr (by omega:a1 (iN P g w 1)≤a1 w)).trans hf
  refine⟨rn,uS,hd,?_,?_,?_⟩
  ·rw[aC.card,Nat.cast_sub hi]
   linarith only[dr,h',mul_nonneg (Nat.cast_nonneg i) rn.le]
  ·rw[aC.card]
   omega
  ·rw[aC.card,Nat.cast_sub hi]
   exact vG
 have he:bu H (ah i g P)=0:=by
  have h:¬∀j,ah i g P j∈H:=hg
  simp only[bu,h,↓reduceIte]
 simp only[he,zero_mul,le_refl]
end cq
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cq
lemma sM{n b:ℝ}(hn:1≤n)
  (kH:b≤1)(hs:1/2≤b*log n)(bC:(100:ℝ)≤n^((1:ℝ)/10)):
  n^(1-b)≤19/20*n*n^(-b/30)∧100≤n^((1:ℝ)/5)*n^(-b/30):=by
 have bG:0<n:=lt_of_lt_of_le zero_lt_one hn
 constructor
 ·have b6:20/19≤n^(b-b/30):=by
   rw[Real.rpow_def_of_pos bG]
   exact le_trans (by linarith only[hs]) (Real.add_one_le_exp _)
  have h:=mul_le_mul_of_nonneg_left b6 (Real.rpow_nonneg bG.le (1-b))
  rw[←Real.rpow_add bG,show 1-b+(b-b/30)=1+(-b/30) by ring,
   Real.rpow_add bG,Real.rpow_one]at h
  linarith only[h]
 ·rw[←Real.rpow_add bG]
  exact bC.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith only[kH]))
lemma sN{x n d a i s:ℝ}(hx:1≤x)(hN:5*x^3≤n)
  (hd:0<d)(um:d≤1)(hh:100≤x*d)(ha:a≤19/20*n*d)
  (hi:i≤x)(hs:s≤x):
  i+2*s≤n∧s≤x⁻¹*(n-i-2*s)∧
  n*x⁻¹+a+2*s*(x⁻¹)⁻¹≤(n-i-s)*d:=by
 have kA:0<x:=by linarith only[hx]
 have t4:x≤x^2:=by nlinarith only[hx]
 have hn:5*x^2≤n:=by linarith only[hN,pow_le_pow_right₀ hx (by decide:2≤3)]
 have b6:2*x≤n*x⁻¹:=by
  rw[←div_eq_mul_inv,le_div_iff₀ kA]
  linarith only[hn,sq_nonneg x]
 have ay:2*x^2≤n*x⁻¹:=by
  rw[←div_eq_mul_inv,le_div_iff₀ kA]
  linarith only[hN,show 0≤x^3 by positivity]
 have aF:100*(n*x⁻¹)≤n*d:=by
  rw[mul_left_comm,←div_eq_mul_inv]
  have bz:100/x≤d:=(div_le_iff₀ kA).mpr (by linarith only[hh])
  exact mul_le_mul_of_nonneg_left bz (by linarith only[hn,sq_nonneg x])
 refine⟨by linarith only[t4,hn,hi,hs,sq_nonneg x],?_,?_⟩
 ·rw[le_inv_mul_iff₀ kA]
  linarith only[t4,hn,hi,hs,mul_le_mul_of_nonneg_left hs kA.le,sq_nonneg x]
 ·rw[inv_inv]
  have bz:=mul_le_mul_of_nonneg_right (add_le_add hi hs) hd.le
  have dz:=mul_le_mul_of_nonneg_left um kA.le
  linarith only[ha,b6,ay,aF,bz,dz,mul_le_mul_of_nonneg_right hs kA.le,sq_nonneg x]
lemma pR{V:Type}[Fintype V][DecidableEq V]{b:ℝ}{i s:ℕ}
  (hn:1≤(Fintype.card V:ℝ))(hb:0<b)(kH:b≤1)
  (vH:1/2≤b*log (Fintype.card V))
  (bC:(100:ℝ)≤(Fintype.card V:ℝ)^((1:ℝ)/10))
  (hi:(i:ℝ)≤(Fintype.card V:ℝ)^((1:ℝ)/5))
  (hs:(s:ℝ)≤(Fintype.card V:ℝ)^((1:ℝ)/5)):
  n5 V i s ((Fintype.card V:ℝ)^(1-b))
   ((Fintype.card V:ℝ)^(-b/30*s)):=by
 let n:=(Fintype.card V:ℝ)
 have bG:0<n:=lt_of_lt_of_le zero_lt_one hn
 have hx:1≤n^((1:ℝ)/5):=Real.one_le_rpow hn (by norm_num)
 have hN:5*(n^((1:ℝ)/5))^3≤n:=by
  rw[←Real.rpow_mul_natCast bG.le]
  refine le_trans (mul_le_mul_of_nonneg_right
   (le_trans (by norm_num:(5:ℝ)≤100) bC) (by positivity)) ?_
  rw[←Real.rpow_add bG]
  exact(Real.rpow_le_rpow_of_exponent_le hn (by norm_num:
   (1:ℝ)/10+1/5*((3:ℕ):ℝ)≤1)).trans_eq (Real.rpow_one _)
 have hd:0<n^(-b/30):=Real.rpow_pos_of_pos bG _
 have um:n^(-b/30)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith only[hb])
 obtain⟨ha,hh⟩:=sM hn kH vH bC
 obtain⟨b6,ay,aF⟩:=sN hx hN hd um hh ha hi hs
 rw[Real.rpow_mul_natCast bG.le]
 have h:i+2*s≤Fintype.card V:=by unfold n at b6;exact_mod_cast b6
 exact vF (inv_pos.mpr (by positivity)) (inv_le_one_of_one_le₀ hx) hd.le
  (by omega) h ay aF
end cq
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace dM
variable{V X:Type}[Fintype V][DecidableEq V]{n a e T:ℝ}(F:X→Finset V)(D:Finset X)
def va(n e:ℝ)(U:Finset V)(x y:X):Prop:=
 n^e*(U∩F x).card*(U∩F y).card<
  (((U∩F x)∩(U∩F y)).card:ℝ)*U.card
def eA(n e:ℝ)(U:Finset V)(A:Finset X)(x:X):Finset X:=by
 classical
 exact A.filter (va F n e U x)
structure gp(n a e T:ℝ)(j:ℕ)(U:Finset V)(A:Finset X):Prop where
 f8:A⊆D
 bR:n^(1-a*j)≤(U.card:ℝ)
 bh:n^(-a*T*j)*D.card≤(A.card:ℝ)
 ea:∀x∈A,n^(-a+e*j)*U.card≤((U∩F x).card:ℝ)
structure ft(n a e T:ℝ)(U:Finset V)(A:Finset X):Prop where
 f8:A⊆D
 bR:n^(1-a*(a/e))≤(U.card:ℝ)
 bh:n^(-a*T*(a/e))*D.card≤(A.card:ℝ)
 ea:∀x∈A,n^(-a)*U.card≤((U∩F x).card:ℝ)
 tM:(∑x∈A,((eA F n e U A x).card:ℝ))≤
  A.card*(n^(-a*T)*A.card)
variable{F D}{j:ℕ}{U:Finset V}{A:Finset X}
omit [Fintype V]in
lemma gp.lT (h:gp F D n a e T j U A)(hn:1<n)(he:0<e)(x:X)(hx:x∈A):
  n^(-a)*U.card≤((U∩F x).card:ℝ):=
 (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.le
   (le_add_of_nonneg_right (mul_nonneg he.le (Nat.cast_nonneg _))))
   (Nat.cast_nonneg _)).trans (h.ea x hx)
omit [Fintype V]in
lemma gp.b4(h:gp F D n a e T j U A)(hn:1<n)(hd:D.Nonempty):
  A.Nonempty:=by
 refine card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp ?_)
 have hD:0<(D.card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr hd)
 exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by linarith only[hn]) _) hD) h.bh
omit [Fintype V]in
lemma gp.length(h:gp F D n a e T j U A)(hn:1<n)(he:0<e)(hd:D.Nonempty):
  (j:ℝ)≤a/e:=by
 obtain⟨x,hx⟩:=h.b4 hn hd
 have hU:0<(U.card:ℝ):=(Real.rpow_pos_of_pos (by linarith only[hn]) _).trans_le h.bR
 have hh:n^(-a+e*j)≤1:=(mul_le_mul_iff_left₀ hU).mp
  ((h.ea x hx).trans (by rw[one_mul];exact Nat.cast_le.mpr (card_le_card inter_subset_left)))
 rw[le_div_iff₀ he]
 by_contra! pS
 exact(Real.one_lt_rpow hn (by linarith only[pS]:0< -a+e*j)).not_ge hh
omit [Fintype V]in
lemma gp.next(h:gp F D n a e T j U A)(hn:1<n)(he:0<e)(x:X)(hx:x∈A)
  (hm:n^(-a*T)*A.card≤((eA F n e U A x).card:ℝ)):
  gp F D n a e T (j+1) (U∩F x) (eA F n e U A x):=by
 classical
 have bC:0<n:=by linarith only[hn]
 have hU:0<(U.card:ℝ):=(Real.rpow_pos_of_pos bC _).trans_le h.bR
 have rA (y:X) (hy:y∈eA F n e U A x):y∈A∧va F n e U x y:=
  mem_filter.mp hy
 refine⟨fun y hy=>h.f8 (rA y hy).1,?_,?_,?_⟩
 ·rw[Nat.cast_succ,show 1-a*((j:ℝ)+1)=-a+(1-a*j) by ring,Real.rpow_add bC]
  exact(mul_le_mul_of_nonneg_left h.bR (by positivity)).trans (h.lT hn he x hx)
 ·rw[Nat.cast_succ,show -a*T*((j:ℝ)+1)=-a*T+(-a*T*j) by ring,Real.rpow_add bC,mul_assoc]
  exact(mul_le_mul_of_nonneg_left h.bh (by positivity)).trans hm
 ·intro y hy
  obtain⟨nm,gP⟩:=rA y hy
  unfold va at gP
  rw[show(U∩F x)∩F y=(U∩F x)∩(U∩F y) by ext;simp;tauto,
   Nat.cast_succ,show -a+e*((j:ℝ)+1)=e+(-a+e*j) by ring,Real.rpow_add bC]
  apply(mul_le_mul_iff_left₀ hU).mp
  refine le_trans ?_ gP.le
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (h.ea y nm)
   (show 0≤n^e*((U∩F x).card:ℝ) by positivity))
end dM
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace dM
variable{V X:Type}[Fintype V][DecidableEq V]{n a e T:ℝ}(F:X→Finset V)(D:Finset X)
lemma uT (hn : 1 < n) (bC : (Fintype.card V:ℝ) = n)
  (ha:0≤a)(he:0<e)(ht:0≤T)(hd:D.Nonempty)
  (hF:∀x∈D,n^(1-a)≤((F x).card:ℝ)):
  ∃U A,ft F D n a e T U A:=by
 classical
 have bG:0<n:=by linarith only[hn]
 by_contra pS
 have uM (j : ℕ) : ∃ U A, gp F D n a e T j U A := by
  induction j with
  | zero=>
   refine⟨univ,D,Subset.rfl,?_,?_,fun x hx=> ?_⟩
   ·simp[bC]
   ·simp[Real.rpow_zero]
   ·rw[Nat.cast_zero,mul_zero,add_zero,card_univ,bC,univ_inter]
    exact le_trans (le_of_eq (by rw[show 1-a=-a+1 by ring,Real.rpow_add bG,Real.rpow_one]))
          (hF x hx)
  | succ j ih=>
   obtain⟨U,A,h⟩:=ih
   by_cases dr:∃x∈A,n^(-a*T)*A.card≤((eA F n e U A x).card:ℝ)
   ·obtain⟨x,hx,qa⟩:=dr
    exact⟨_,_,h.next hn he x hx qa⟩
   push Not at dr
   have hj:=h.length hn he hd
   exfalso
   refine pS ⟨U,A,h.f8,?_,?_,fun x hx=>h.lT hn he x hx,?_⟩
   ·exact le_trans (Real.rpow_le_rpow_of_exponent_le hn.le
          (sub_le_sub_left (mul_le_mul_of_nonneg_left hj ha) 1)) h.bR
   ·exact le_trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hn.le
            (mul_le_mul_of_nonpos_left hj (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht)))
          (Nat.cast_nonneg _)) h.bh
   ·exact(sum_le_sum (s:=A) fun x hx=>(dr x hx).le).trans_eq
          (by rw[sum_const,nsmul_eq_mul])
 obtain⟨j,hj⟩:=exists_nat_gt (a/e)
 obtain⟨_,_,hh⟩:=uM j
 exact hj.not_ge (hh.length hn he hd)
end dM
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
variable{V:Type}[Fintype V]{i:ℕ}
lemma mO(m:ℕ)(hm:0<(m:ℝ))(hi:4*(i:ℝ)^2≤ m):
  3/4*(m:ℝ)^i≤ m.descFactorial i:=by
 have h:=a2.vB hm hi
 rw[a2,le_div_iff₀ (by positivity)]at h
 exact h
lemma mP(m i:ℕ):(m.descFactorial i:ℝ)≤(m:ℝ)^i:=
 by exact_mod_cast Nat.descFactorial_le_pow m i
lemma sO(F:Finset V)(hf:0<(F.card:ℝ))(hi:i≤F.card)
  (eo:4*(i:ℝ)^2≤F.card):
  3/4*((F.card:ℝ)/Fintype.card V)^i≤c2 i F:=by
 have hn:0<((Fintype.card V).descFactorial i:ℝ):=
  Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hi.trans (card_le_univ _)))
 rw[div_pow,←mul_div_assoc,c2]
 exact div_le_div₀ (Nat.cast_nonneg _) (mO _ hf eo) hn (mP _ _)
lemma oo(U F G H:Finset V){x:ℝ}
  (hf:0<(F.card:ℝ))(hg:0<(G.card:ℝ))(hi:i≤F.card)(jt:i≤G.card)
  (hF:4*(i:ℝ)^2≤F.card)(hG:4*(i:ℝ)^2≤G.card)
  (hx:(H.card:ℝ)*U.card≤x*F.card*G.card):
  c2 i U/(c2 i F*c2 i G)*c2 i H≤2*x^i:=by
 have hn:0<((Fintype.card V).descFactorial i:ℝ):=
  Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hi.trans (card_le_univ _)))
 rw[div_mul_eq_mul_div,div_le_iff₀ (mul_pos (ix _ hi) (ix _ jt))]
 simp only[c2,div_mul_div_comm]
 rw[←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have hxp:0≤x:=by
  have h:=(show 0≤(H.card:ℝ)*U.card by positivity).trans hx
  exact(nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h hg) hf)
 calc
  _≤(U.card:ℝ)^i*(H.card:ℝ)^i:=
   mul_le_mul (mP _ _) (mP _ _) (by positivity) (by positivity)
  _=((H.card:ℝ)*U.card)^i:=by rw[mul_pow,mul_comm]
  _≤(x*F.card*G.card)^i:=pow_le_pow_left₀ (by positivity) hx _
  _≤2*x^i*((3/4*(F.card:ℝ)^i)*(3/4*(G.card:ℝ)^i)):=by
   rw[mul_pow,mul_pow]
   linarith only[show 0≤x^i*(F.card:ℝ)^i*(G.card:ℝ)^i by positivity]
  _≤_:=mul_le_mul_of_nonneg_left
   (mul_le_mul (mO _ hf hF) (mO _ hg hG) (by positivity) (by positivity))
   (by positivity)
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
open scoped Classical
variable{V:Type}[Fintype V][DecidableEq V]
abbrev a0 (c:Perm V):Finset V:=aQ.a1 c
def ji(q:ℝ)(x y:Perm V):Prop:=q<(a1 (y⁻¹*x):ℝ)
def ch(D:Finset (Perm V))(q:ℝ)(x:Perm V):=D.filter (ji q x)
def ln(D:Finset (Perm V))(q τ:ℝ):=
 ∀x∈D,((ch D q x).card:ℝ)≤τ*D.card
def fu(A:Finset (Perm V))[Nonempty (↥A)](U:Finset V):dC V (↥A) where
 p:=ar.eK
 c x:=x.val
 U:=U
 F x:=U∩a0 x.val
 f8 _:=inter_subset_left
 cz _ _ hz:=(mem_filter.mp (mem_inter.mp hz).2).2
namespace dM
variable{A D:Finset (Perm V)}{U:Finset V}{n a e T q:ℝ}{i:ℕ}
lemma ft.b4(h:ft a0 D n a e T U A)(hn:1<n)(hd:D.Nonempty):
  A.Nonempty:=by
 have hD:0<(D.card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr hd)
 exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
  (lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by linarith only[hn]) _) hD) h.bh))
lemma ft.uU(h:ft a0 D n a e T U A)(hn:1<n)
  {p:ℝ}(ht:0≤T)(hp:a+a*(a/e)≤p)(hD:ln D q (n^(-p*T))):
  ln A q (n^(-a*T)):=by
 intro x hx
 calc
  _≤((ch D q x).card:ℝ):=Nat.cast_le.mpr
   (card_le_card (filter_subset_filter _ h.f8))
  _≤n^(-p*T)*D.card:=hD x (h.f8 hx)
  _≤n^(-a*T+(-a*T*(a/e)))*D.card:=by
   apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
   exact Real.rpow_le_rpow_of_exponent_le hn.le
    (by linarith only[mul_le_mul_of_nonneg_right hp ht])
  _≤_:=by
   have bC:0<n:=by linarith only[hn]
   rw[Real.rpow_add bC,mul_assoc]
   exact mul_le_mul_of_nonneg_left h.bh (by positivity)
structure oq(U:Finset V)(A:Finset (Perm V))(i:ℕ):Prop where
 b4:∀x∈A,0<((U∩a0 x).card:ℝ)
 sA:∀x∈A,i≤(U∩a0 x).card
 bQ:∀x∈A,4*(i:ℝ)^2≤(U∩a0 x).card
variable[Nonempty (↥A)]
lemma oq.bound(h:oq U A i)(x y:↥A){c:ℝ}
  (hc:(((U∩a0 x.val)∩(U∩a0 y.val)).card:ℝ)*U.card≤
    c*(U∩a0 x.val).card*(U∩a0 y.val).card):
  (fu A U).cx i x y≤2*c^i:=
 oo _ _ _ _ (h.b4 _ x.property) (h.b4 _ y.property)
  (h.sA _ x.property) (h.sA _ y.property) (h.bQ _ x.property)
    (h.bQ _ y.property) hc
lemma oq.vI(h:oq U A i)(hn:1<n)
  (hr:ft a0 D n a e T U A)(x y:↥A):
  (fu A U).cx i x y≤2*n^(a*(i:ℝ)):=by
 have bC:0<n:=by linarith only[hn]
 rw[Real.rpow_mul_natCast bC.le]
 apply h.bound
 have hu:(U.card:ℝ)≤n^a*(U∩a0 x.val).card:=by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hr.ea _ x.property) (by positivity))
  rw[←mul_assoc,←Real.rpow_add bC,add_neg_cancel,Real.rpow_zero,one_mul]
 rw[mul_comm _ (U.card:ℝ)]
 exact mul_le_mul hu (Nat.cast_le.mpr (card_le_card inter_subset_right))
  (Nat.cast_nonneg _) (by positivity)
lemma oq.tN(h:oq U A i)(hn:1<n)(q e:ℝ)(x y:↥A):
  (fu A U).fail i q (2*n^(e*(i:ℝ))) x y≤
    (if va a0 n e U x.val y.val then 1 else 0)+
    (if ji q x.val y.val then 1 else 0):=by
 by_cases hb:va a0 n e U x.val y.val
 ·refine(dC.gN _ _ _ _ _).2.trans ?_
  simp only[hb,↓reduceIte]
  split<;>norm_num
 by_cases hc:ji q x.val y.val
 ·exact(dC.gN _ _ _ _ _).2.trans_eq (by simp[hb,hc])
 have ay:(fu A U).e6 x y≤q:=le_of_not_gt hc
 have aF:(fu A U).cx i x y≤2*n^(e*(i:ℝ)):=by
  rw[Real.rpow_mul_natCast (by linarith only[hn]:0≤n)]
  exact h.bound _ _ (le_of_not_gt hb)
 simp[dC.fail,ay,aF,hb,hc]
lemma fN(h:oq U A i)(hn:1<n)(hr:ft a0 D n a e T U A)
  (hc:ln A q (n^(-a*T))):
  (fu A U).p.E (fun x=>(fu A U).p.E
    ((fu A U).fail i q (2*n^(e*(i:ℝ))) x))≤2*n^(-a*T):=by
 have h':0<(A.card:ℝ):=by rw[←Fintype.card_coe];positivity
 let f (x:Perm V):=((eA a0 n e U A x).card:ℝ)
 let g (x:Perm V):=((ch A q x).card:ℝ)
 refine le_trans (b:=ar.eK.E fun x:↥A=>
  (f x.val+g x.val)/A.card) (ar.c7 _ fun x=> ?_) ?_
 ·change ar.eK.E _≤_
  rw[ar.uM,Fintype.card_coe]
  refine div_le_div_of_nonneg_right ((sum_le_sum fun y _=>h.tN hn q e x y).trans_eq ?_) h'.le
  rw[sum_add_distrib]
  simp only[f,g,eA,ch]
  rw[univ_eq_attach,sum_attach A (fun y=>
   if va a0 n e U x.val y then(1:ℝ)else 0),
   sum_attach A (fun y=>if ji q x.val y then(1:ℝ)else 0)]
  simp only[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 rw[ar.uM,Fintype.card_coe,←sum_div,univ_eq_attach,
  sum_attach A (fun x=>f x+g x),sum_add_distrib,
  div_le_iff₀ h',div_le_iff₀ h']
 have ay:(∑x∈A,g x)≤A.card*(n^(-a*T)*A.card):=
  (sum_le_sum (s:=A) fun x hx=>hc x hx).trans_eq (by rw[sum_const,nsmul_eq_mul])
 exact(add_le_add hr.tM ay).trans_eq (by ring)
end dM
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
def aZ(r:ℝ):=(r^8)⁻¹
def beta(r:ℝ):=(r^12)⁻¹
def cf(r:ℝ):=(r^2)⁻¹
def dT (r:ℝ):=1/(10^7*r^13)
def d2(r:ℝ):=1/(1000*r)
def cF(n r k:ℝ):=n^(-(1/10^8:ℝ)*beta r*k)
structure e7(n k r T:ℝ):Prop where
 base:12≤n
 wU:100≤n^((1:ℝ)/10)
 f4:1000≤k
 uV:k≤n^((1:ℝ)/10000)
 yb:T≤n^((1:ℝ)/10000)
 uW:10^20≤r
 oB:k/8≤aZ r*T
 uX:1/2≤beta r*log n
 wV:10^8≤beta r*k
namespace e7
variable{n k r T:ℝ}
lemma eB(hr:(10:ℝ)^20≤r):
  aZ r+aZ r*(aZ r/dT r)≤cf r∧
  aZ r+aZ r*(aZ r/dT r)≤d2 r∧
  d2 r≤1/10∧
  800*aZ r*r≤1∧beta r≤1:=by
 have lQ:1≤r:=by linarith only[hr]
 have ku:0<r:=by linarith only[hr]
 have h:aZ r+aZ r*(aZ r/dT r)=(1+10^7*r^5)/r^8:=by
  unfold aZ dT
  field_simp
 rw[h]
 have ay:1+10^7*r^5≤r^6:=by
  have aF:=mul_le_mul_of_nonneg_right hr (pow_nonneg ku.le 5)
  linarith only[aF,one_le_pow₀ lQ (n:=5)]
 have aF:(1+10^7*r^5)/r^8≤cf r:=by
  rw[cf,div_le_iff₀ (by positivity)]
  exact ay.trans_eq (by field_simp)
 refine⟨aF,aF.trans ?_,?_,?_,?_⟩
 ·unfold cf d2
  field_simp
  linarith only[hr]
 ·unfold d2
  field_simp
  linarith only[hr]
 ·unfold aZ
  field_simp
  linarith only[pow_le_pow_right₀ lQ (by decide:1≤7),hr]
 ·exact inv_le_one_of_one_le₀ (one_le_pow₀ lQ)
variable(h:e7 n k r T)
include h
lemma a8:1<n:=lt_of_lt_of_le (by norm_num) h.base
lemma b4:0<n:=zero_lt_one.trans h.a8
lemma rk:0<r:=lt_of_lt_of_le (by norm_num) h.uW
lemma kk:0<k:=lt_of_lt_of_le (by norm_num) h.f4
lemma e8:0<aZ r:=inv_pos.mpr (pow_pos h.rk _)
lemma iF:0<beta r:=inv_pos.mpr (pow_pos h.rk _)
lemma lX:0<dT r:=by have:=h.rk;unfold dT;positivity
lemma tt:0<T:=pos_of_mul_pos_right ((div_pos h.kk (by norm_num)).trans_le h.oB) h.e8.le
lemma vJ:100*(r*k)≤T:=by
 have hr:=h.rk
 have ay:=mul_le_mul_of_nonneg_left h.oB hr.le
 have aF:=mul_le_mul_of_nonneg_right (eB h.uW).2.2.2.1 h.tt.le
 linarith only[ay,aF]
lemma vK:100*(r*k)*aZ r≤T*aZ r:=
 mul_le_mul_of_nonneg_right h.vJ h.e8.le
lemma kB:0<cF n r k∧cF n r k≤1:=by
 refine⟨Real.rpow_pos_of_pos h.b4 _,Real.rpow_le_one_of_one_le_of_nonpos h.a8.le ?_⟩
 have:=mul_pos h.iF h.kk
 linarith only[this]
lemma rr:
  aZ r+aZ r*(aZ r/dT r)≤cf r:=(eB h.uW).1
lemma lY:
  1-d2 r≤1-aZ r*(aZ r/dT r)-aZ r:=by
 linarith only[(eB h.uW).2.1]
lemma tO:9/10≤1-d2 r:=by
 linarith only[(eB h.uW).2.2.1]
lemma bs:beta r≤1:=(eB h.uW).2.2.2.2
lemma up{i:ℝ}(hi:i≤r*k):i≤n^((1:ℝ)/10000):=by
 have ay:=mul_pos h.rk h.kk
 linarith only[h.vJ,ay,h.yb,hi]
lemma uY{i:ℝ}(hi:i≤r*k):i+1≤n^((1:ℝ)/100):=by
 refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h.a8.le
  (by norm_num:(1:ℝ)/10000+1/10000≤1/100))
 rw[Real.rpow_add h.b4]
 have aF:2≤n^((1:ℝ)/10000):=by linarith only[h.uV,h.f4]
 nlinarith only[aF,h.up hi]
end e7
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
lemma kC{x y n c:ℝ}(hn:1≤n)(hc:c≤n)(h:x+1≤y):
  c*n^x≤n^y:=by
 have bC:0<n:=zero_lt_one.trans_le hn
 refine(mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg bC.le x)).trans ?_
 rw[mul_comm,←Real.rpow_add_one bC.ne']
 exact Real.rpow_le_rpow_of_exponent_le hn h
namespace e7
variable{n k r T i s:ℝ}(h:e7 n k r T)
include h
lemma sJ{S D P:ℝ}(hS:0≤S)(hD:0≤D)
  (hK:S*D≤n^(T/(4*r^8)))(hP:P≤2*n^(-aZ r*T)):
  S*D*P≤(n^(-aZ r*T/4))^2:=by
 refine le_trans (mul_le_mul_of_nonneg_left hP (mul_nonneg hS hD)) ?_
 have hn:=h.b4
 refine le_trans (mul_le_mul_of_nonneg_right hK (by positivity)) ?_
 rw[mul_left_comm,←Real.rpow_add hn,←Real.rpow_mul_natCast hn.le]
 refine kC h.a8.le (by linarith only[h.base]) ?_
 push_cast
 rw[show T/(4*r^8)=aZ r*T/4 by unfold aZ;field_simp]
 linarith only[h.oB,h.f4]
lemma bb(hi:i≤r*k)(hs:k≤200*s):
  2*n^(dT r*i)*n^(-beta r/30*s)+
   2*n^(aZ r*i)*n^(-aZ r*T/4)≤cF n r k^2/2:=by
 have b6:8*n^(dT r*i+-beta r/30*s)≤cF n r k^2:=by
  rw[cF,←Real.rpow_mul_natCast h.b4.le]
  apply kC h.a8.le (by linarith only[h.base])
  have ay:=mul_le_mul_of_nonneg_left hi h.lX.le
  have he:dT r*(r*k)=beta r*k/10^7:=by
   have hr:=h.rk
   unfold dT beta
   field_simp
  rw[he]at ay
  have aF:=mul_le_mul_of_nonneg_left hs h.iF.le
  push_cast
  linarith only[ay,aF,h.wV]
 have ay:8*n^(aZ r*i+-aZ r*T/4)≤cF n r k^2:=by
  rw[cF,←Real.rpow_mul_natCast h.b4.le]
  apply kC h.a8.le (by linarith only[h.base])
  have aF:=mul_le_mul_of_nonneg_left hi h.e8.le
  have bz:=mul_le_mul_of_nonneg_right h.bs h.kk.le
  push_cast
  linarith only[aF,bz,h.vK,h.f4,h.oB]
 rw[Real.rpow_add h.b4]at b6 ay
 linarith only[b6,ay]
lemma cW{u:ℝ}(hu:n^(-k/200)≤u):
  (n^(-k/5))^2≤u^2*(cF n r k^6/8):=by
 have hn:=h.b4
 refine le_trans ?_ (mul_le_mul_of_nonneg_right
  (pow_le_pow_left₀ (by positivity) hu 2)
  (show 0≤cF n r k^6/8 by positivity))
 rw[←mul_div_assoc,le_div_iff₀ (by norm_num),mul_comm,cF,
  ←Real.rpow_mul_natCast hn.le,←Real.rpow_mul_natCast hn.le,
  ←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
 apply kC h.a8.le (by linarith only[h.base])
 push_cast
 linarith only[h.f4,mul_le_mul_of_nonneg_right h.bs h.kk.le]
lemma os{s:ℕ}(hs:(s:ℝ)≤k/100):
  ((n:ℝ)^s*n^(k/100)*n^(-k/5))^2≤cF n r k^6/8:=by
 have hn:=h.b4
 rw[le_div_iff₀ (by norm_num),mul_comm,cF,←Real.rpow_natCast n s,←Real.rpow_add hn,
  ←Real.rpow_add hn,←Real.rpow_mul_natCast hn.le,←Real.rpow_mul_natCast hn.le]
 apply kC h.a8.le (by linarith only[h.base])
 push_cast
 linarith only[h.f4,mul_le_mul_of_nonneg_right h.bs h.kk.le,hs]
lemma ot{x y u:ℝ}(hx:n^(-k/200)≤x)(hy:n^(-k/200)≤y)(hu:u≤1):
  u/(x*y)≤n^(k/100):=by
 have hn:=h.b4
 have hh:0<n^(-k/200):=by positivity
 rw[div_le_iff₀ (mul_pos (hh.trans_le hx) (hh.trans_le hy))]
 refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
  (mul_le_mul hx hy hh.le (hh.trans_le hx).le) (by positivity)))
 rw[←Real.rpow_add hn,←Real.rpow_add hn,
  show k/100+(-k/200+-k/200)=0 by ring,Real.rpow_zero]
end e7
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
lemma eL{n m i:ℝ}(hn:1≤n)
  (dP:4≤n^((1:ℝ)/10000))(hi:i≤n^((1:ℝ)/10000))
  (jt:0≤ i)(hm:n^((9:ℝ)/10)≤ m):
  0< m∧i≤ m∧4*i^2≤ m:=by
 have bC:0<n:=zero_lt_one.trans_le hn
 refine⟨(Real.rpow_pos_of_pos bC _).trans_le hm,
  hi.trans ((Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans hm),?_⟩
 refine le_trans (mul_le_mul dP (pow_le_pow_left₀ jt hi 2)
  (sq_nonneg _) (by positivity)) ?_
 rw[←Real.rpow_mul_natCast bC.le,←Real.rpow_add bC]
 exact(Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans hm
namespace e7
variable{n k r T:ℝ}(h:e7 n k r T)
include h
lemma ea{d:ℝ}(hd:n^(1-aZ r*(aZ r/dT r))≤d):
  n^(1-d2 r)≤d∧n^(1-d2 r)≤n^(-aZ r)*d:=by
 constructor
 ·exact(Real.rpow_le_rpow_of_exponent_le h.a8.le
   (by linarith only[h.lY,h.e8])).trans hd
 ·refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg h.b4.le _))
  rw[←Real.rpow_add h.b4]
  exact Real.rpow_le_rpow_of_exponent_le h.a8.le (by linarith only[h.lY])
lemma bQ{i m:ℕ}(hi:(i:ℝ)≤r*k)(hm:n^(1-d2 r)≤(m:ℝ)):
  0<(m:ℝ)∧i≤ m∧4*(i:ℝ)^2≤ m:=by
 obtain⟨ay,aF,bz⟩:=eL h.a8.le (by linarith only[h.uV,h.f4]) (h.up hi)
  (Nat.cast_nonneg _) ((Real.rpow_le_rpow_of_exponent_le h.a8.le h.tO).trans hm)
 exact⟨ay,Nat.cast_le.mp aF,bz⟩
variable{V:Type}[Fintype V]
lemma gq(hn:(Fintype.card V:ℝ)=n){i:ℕ}(hi:(i:ℝ)≤r*k)
  {F:Finset V}(hf:n^(1-d2 r)≤(F.card:ℝ)):
  n^(-k/200)≤c2 i F:=by
 obtain⟨hp,ay,aF⟩:=h.bQ hi hf
 refine le_trans ?_ (sO F hp ay aF)
 rw[hn]
 have he:n^(-d2 r)≤(F.card:ℝ)/n:=by
  rw[le_div_iff₀ h.b4,←Real.rpow_add_one h.b4.ne',neg_add_eq_sub]
  exact hf
 refine le_trans ?_ (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (Real.rpow_nonneg h.b4.le _) he i) (by norm_num:(0:ℝ)≤3/4))
 rw[←Real.rpow_mul_natCast h.b4.le]
 have bz:2*n^(-k/200)≤n^(-d2 r*(i:ℝ)):=by
  apply kC h.a8.le (by linarith only[h.base])
  have hr:=h.rk
  have b6:=mul_le_mul_of_nonneg_left hi (by unfold d2;positivity:0≤d2 r)
  rw[show d2 r*(r*k)=k/1000 by unfold d2;field_simp]at b6
  linarith only[b6,h.f4]
 linarith only[bz,Real.rpow_nonneg h.b4.le (-k/200)]
variable[DecidableEq V]{D A:Finset (Perm V)}{U:Finset V}
lemma uZ(hn:(Fintype.card V:ℝ)=n){i:ℕ}(hi:(i:ℝ)≤r*k)
  (hr:dM.ft a0 D n (aZ r) (dT r) T U A):
  dM.oq U A i∧i≤U.card∧n^(-k/200)≤c2 i U∧
   ∀x∈A,n^(-k/200)≤c2 i (U∩a0 x):=by
 obtain⟨hu,hf⟩:=h.ea hr.bR
 have ay (x) (hx:x∈A):=h.bQ hi (hf.trans (hr.ea x hx))
 exact⟨⟨fun x hx=>(ay x hx).1,fun x hx=>(ay x hx).2.1,fun x hx=>(ay x hx).2.2⟩,
  (h.bQ hi hu).2.1,h.gq hn hi hu,
  fun x hx=>h.gq hn hi (hf.trans (hr.ea x hx))⟩
end e7
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace e7
variable{V:Type}[Fintype V][DecidableEq V]{σ d:an V}{i k:ℕ}{r T:ℝ}(h:e7 (Fintype.card V) k r T)
include h
omit [DecidableEq V]in
lemma lZ{j:ℕ}(hj:(j:ℝ)≤(Fintype.card V:ℝ)^((1:ℝ)/10000)):
  j≤Fintype.card V∧4*(j:ℝ)^2≤Fintype.card V∧
   (j:ℝ)≤(Fintype.card V:ℝ)^((1:ℝ)/100)∧
   (j:ℝ)≤(Fintype.card V:ℝ)^((1:ℝ)/5):=by
 have b6:(Fintype.card V:ℝ)^((9:ℝ)/10)≤(Fintype.card V:ℝ):=
  (Real.rpow_le_rpow_of_exponent_le h.a8.le
    (by norm_num:(9:ℝ)/10≤1)).trans_eq (Real.rpow_one _)
 obtain⟨_,ay,aF⟩:=eL h.a8.le (by linarith only[h.uV,h.f4]) hj
  (Nat.cast_nonneg _) b6
 exact⟨Nat.cast_le.mp ay,aF,hj.trans (Real.rpow_le_rpow_of_exponent_le
  h.a8.le (by norm_num)),hj.trans (Real.rpow_le_rpow_of_exponent_le h.a8.le
  (by norm_num))⟩
lemma u0(hp:b8 σ k)(hi:(i:ℝ)≤r*k):
  let n:=(Fintype.card V:ℝ)
  pJ σ i (n^(-(k:ℝ)/5))∧iZ σ i (k/100) (n^(-(k:ℝ)/5))∧
  n5 V i (k/100) (n^(1-beta r)) (n^(-beta r/30*((k/100:ℕ):ℝ))):=by
 obtain⟨oh,sP,_,sQ⟩:=h.lZ (h.up hi)
 obtain⟨lV,_,vL,sR⟩:=h.lZ h.uV
 have lP:1000≤k:=Nat.cast_le (α:=ℝ) |>.mp (by exact_mod_cast h.f4)
 have hr:=qr hp h.base (by omega) lV vL oh sP (h.uY hi)
 exact⟨hr.1,hr.2,cq.pR h.a8.le h.iF h.bs h.uX h.wU sQ
  ((Nat.cast_le.mpr (Nat.div_le_self k 100)).trans sR)⟩
lemma wW{D A:Finset (Perm V)}[Nonempty (↥A)]{U:Finset V}
  (hp:b8 σ k)(hi:(i:ℝ)≤r*k)
  (hr:dM.ft a0 D (Fintype.card V) (aZ r) (dT r) T U A)
  (hD:ln D ((Fintype.card V:ℝ)^(1-beta r)) ((Fintype.card V:ℝ)^(-cf r*T)))
  {M:ℝ}(hM:0≤M)(hd:∀z,d.w z≤M)(B:Finset (Perm V))
  (hz:∀g z x,x∈D→σ.w g≠0→d.w (z*(x*g⁻¹))≠0→z∈B)
  (hB:(B.card:ℝ)*M≤(Fintype.card V:ℝ)^(T/(4*r^8))){δ:ℝ}
  (oA:au i (bS σ d) δ):
  dh i (k/100) (bS σ d) (2*δ+7*cF (Fintype.card V) r k):=by
 obtain⟨hw,hu,yc,wX⟩:=h.uZ rfl hi hr
 obtain⟨hl,tP,u1⟩:=h.u0 hp hi
 have hf:=dM.fN hw h.a8 hr (hr.uU h.a8 h.tt.le h.rr hD)
 have vM:=h.sJ (Nat.cast_nonneg B.card) hM hB hf
 have hn:=h.b4
 have hk:1000≤k:=by exact_mod_cast h.f4
 have ay:(k:ℝ)≤200*((k/100:ℕ):ℝ):=by
  exact_mod_cast(by omega:k≤200*(k/100))
 have aF:((k/100:ℕ):ℝ)≤(k:ℝ)/100:=by
  rw[le_div_iff₀ (by norm_num)]
  exact_mod_cast(by omega:k/100*100≤k)
 have bz:-beta r/30*((k/100:ℕ):ℝ)≤0:=mul_nonpos_of_nonpos_of_nonneg
  (by linarith only[h.iF]) (Nat.cast_nonneg _)
 exact(fu A U).wO σ d (fun x=>hw.sA _ x.property) hu
  u1 (by positivity) (by positivity) (by positivity)
  (Real.rpow_le_one_of_one_le_of_nonpos h.a8.le bz) (hw.vI h.a8 hr)
  (by positivity) hd B (fun g z x=>hz g z _ (hr.f8 x.property))
  vM (h.bb hi ay) h.kB.1 h.kB.2 hl tP
  (fun x=>h.cW (wX _ x.property)) (h.cW yc)
  (fun x y=>h.ot (wX _ x.property) (wX _ y.property) (uN _))
  (h.os aF) oA
end e7
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
open aq
variable{V:Type}[Fintype V][DecidableEq V]{S D:Finset (Perm V)}{W k:ℕ}{r:ℝ}
structure i3(S:Finset (Perm V))(W:ℕ)(D:Finset (Perm V))(r:ℝ):Prop where
 f8:D⊆aD S (10*W)
 b4:D.Nonempty
 a1:∀x∈D,(Fintype.card V:ℝ)^(1-aZ r)≤(ag.a1 x:ℝ)
 uU:ln D ((Fintype.card V:ℝ)^(1-beta r))
  ((Fintype.card V:ℝ)^(-cf r*ax S W))
lemma eb(S:Finset (Perm V))(R:ℕ):
  (dW.bE S R).aK S R∧
    ∀z,(dW.bE S R).w z≤((aD S R).card:ℝ)⁻¹:=by
 constructor
 ·intro g hg
  by_contra h
  exact hg (by simp[dW.bE,h])
 ·intro z
  change(if _ then _ else _)≤_
  split
  ·exact le_rfl
  positivity
lemma wY(hs:∀g∈S,g⁻¹∈S)(he:dg S W k)
  (h:e7 (Fintype.card V) k r (ax S W))
  (hr:r≤2*(log (Fintype.card V))^((1:ℝ)/12))(hc:i3 S W D r):
  ks S W k:=by
 obtain⟨σ,vN,hp⟩:=he
 obtain⟨U,A,hA⟩:=dM.uT a0 D h.a8 rfl h.e8.le h.lX
  h.tt.le hc.b4 hc.a1
 have:Nonempty (↥A):=by
  obtain⟨x,hx⟩:=hA.b4 h.a8 hc.b4
  exact⟨⟨x,hx⟩⟩
 refine⟨r,h.uW,hr,fun R _ _ hB=>
  ⟨σ,dW.bE S R,hp,vN,(eb S R).1,?_⟩⟩
 intro j _ hj δ _ oA
 have hi:((j-k/100:ℕ):ℝ)≤r*k:=
  (Nat.cast_le.mpr (Nat.sub_le j _)).trans ((Nat.cast_le.mpr hj).trans (Nat.floor_le
    (mul_nonneg h.rk.le (Nat.cast_nonneg _))))
 refine h.wW hp hi hA hc.uU (by positivity) (eb S R).2 (aD S (R+11*W)) ?_ ?_ oA
 ·intro g z x hx hg hz
  have vr:=vN g hg
  have hd:=(eb S R).1 _ hz
  have ay:=b7 (b7 hd vr) (fb hs (hc.f8 hx))
  rw[show z*(x*g⁻¹)*g*x⁻¹=z by group,
   show R+W+10*W=R+11*W by omega]at ay
  exact ay
 ·have hb:0<((aD S R).card:ℝ):=Nat.cast_pos.mpr
   (card_pos.mpr ⟨1,aq.bU _ _⟩)
  rw[←div_eq_mul_inv,div_le_iff₀ hb,mul_comm _ ((aD S R).card:ℝ)]
  exact hB
end
end ag.al
end
end ab
namespace ab
section
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
open aq aH ao ao.bd
variable{V:Type}[Fintype V][DecidableEq V]
def mQ(S:Finset (Perm V))(W:ℕ):=
 ∃B:Finset (Perm V),B⊆aD S (5*W)∧
  (Fintype.card V:ℝ)^(ax S W/200000)≤(B.card:ℝ)∧
  ∀x∈B,(Fintype.card V:ℝ)^(1-qi)≤(a1 x:ℝ)
def t5(S:Finset (Perm V))(W k:ℕ):=
 ∀(D:Finset (Perm V)) (a:ℝ),0<a→a≤qi→
  D⊆aD S (10*W)→
  (Fintype.card V:ℝ)^(ax S W/250000)≤(D.card:ℝ)→
  (∀x∈D,(Fintype.card V:ℝ)^(1-a)≤(a1 x:ℝ))→
  (k:ℝ)/8≤a*ax S W
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
def iG(r:ℝ):=101/100*r
def eM(r:ℝ):=1/250000+100*cf r
lemma qs{r:ℝ}(hr:10^20≤r):
  r+1≤ iG r∧beta r≤aZ (iG r)∧
  5/6*beta r≤beta (iG r)∧
  eM (iG r)≤eM r-cf r:=by
 have ku:0<r:=by linarith only[hr]
 have lQ:1≤r:=by linarith only[hr]
 refine⟨by unfold iG;linarith only[hr],?_,?_,?_⟩
 ·unfold iG aZ beta
  field_simp
  linarith only[hr,pow_le_pow_right₀ lQ (by decide:1≤4)]
 ·unfold iG beta
  field_simp
  norm_num
 ·unfold eM cf iG
  field_simp
  ring_nf
  norm_num
lemma ou(r:ℝ):
  1/250000≤eM r:=le_add_of_nonneg_right (by unfold cf;positivity)
lemma dZ:
  eM (10^20)≤1/200000∧aZ (10^20)=qi:=by
 norm_num[eM,aZ,cf,qi]
lemma bB{n r:ℝ}(hn:1<n)(h:beta r*log n≤3/5):
  49*n/100≤n^(1-beta r):=by
 have bC:=zero_lt_one.trans hn
 rw[Real.rpow_sub bC,Real.rpow_one,div_eq_mul_inv n,←Real.rpow_neg bC.le,
  Real.rpow_def_of_pos bC]
 have ay:7/10≤exp (log n*-beta r/2):=le_trans
  (by linarith only[h]) (Real.add_one_le_exp _)
 have aF:=pow_le_pow_left₀ (by norm_num) ay 2
 rw[←exp_nat_mul]at aF
 push_cast at aF
 rw[show 2*(log n*-beta r/2)=log n*-beta r by ring]at aF
 linarith only[mul_le_mul_of_nonneg_left aF bC.le]
lemma sS{r L:ℝ}(hr:10^20≤r)(hs:1/2≤beta r*L):
  r≤2*L^((1:ℝ)/12):=by
 have ku:0<r:=by linarith only[hr]
 rw[beta,←div_eq_inv_mul,le_div_iff₀ (by positivity)]at hs
 have hL:0<L:=by linarith only[hs,show 0<r^12 by positivity]
 apply le_of_pow_le_pow_left₀ (by decide:12≠0) (by positivity)
 rw[mul_pow,←Real.rpow_mul_natCast hL.le]
 norm_num
 linarith only[hL,hs]
lemma pT{n:ℕ}(hL:(10:ℝ)^240≤log n):
  1/2≤beta (10^20)*log n:=by
 unfold beta
 rw[←div_eq_inv_mul,le_div_iff₀ (by positivity)]
 linarith only[hL]
lemma ov{r L k:ℝ}(hs:1/2≤beta r*L)(hL:10^8≤L)
  (hk:L^4≤k):10^8≤beta r*k:=by
 have ay:(1:ℝ)≤L:=by linarith only[hL]
 have aF:0≤beta r:=by unfold beta;positivity
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hk aF)
 have bz:=mul_le_mul_of_nonneg_right hs (show 0≤L^3 by positivity)
 have dz:2*10^8≤L^3:=by
  have mi:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10^8) hL 3
  linarith only[mi]
 linarith only[bz,dz]
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
open aq aH ao ao.bd
open scoped Classical
variable{V:Type}[Fintype V][DecidableEq V]{S B:Finset (Perm V)}{W:ℕ}{r:ℝ}{c:Perm V}
def ct(B:Finset (Perm V))(c:Perm V):=B.image fun x=>c⁻¹*x
lemma dm(B:Finset (Perm V))(c:Perm V):
  (ct B c).card=B.card:=
 card_image_of_injective _ (mul_right_injective _)
lemma kD{q p:ℝ}(h:ln B q p)(c:Perm V):
  ln (ct B c) q p:=by
 intro y hy
 obtain⟨x,hx,rfl⟩:=mem_image.mp hy
 have he:ch (ct B c) q (c⁻¹*x)=ct (ch B q x) c:=by
  have ay (z:Perm V):ji q (c⁻¹*x) (c⁻¹*z)↔ji q x z:=by
   rw[ji,ji,show(c⁻¹*z)⁻¹*(c⁻¹*x)=z⁻¹*x by group]
  ext a
  simp only[ch,ct,mem_filter,mem_image]
  constructor
  ·rintro⟨⟨z,hz,rfl⟩,ha⟩
   exact⟨z,⟨hz,(ay z).mp ha⟩,rfl⟩
  rintro⟨z,⟨hz,ha⟩,rfl⟩
  exact⟨⟨z,hz,rfl⟩,(ay z).mpr ha⟩
 rw[he,dm,dm]
 exact h x hx
structure ow(S B:Finset (Perm V))(W:ℕ)(r:ℝ)(c:Perm V):Prop where
 f8:B⊆aD S (5*W)
 i1:c∈aD S (5*W)
 dQ:(Fintype.card V:ℝ)^(eM r*ax S W)≤(B.card:ℝ)
 a1:∀x∈B,(Fintype.card V:ℝ)^(1-aZ r)≤(ag.a1 (c⁻¹*x):ℝ)
 ox:10^20≤r
 tQ:1/2≤beta r*log (Fintype.card V)
namespace ow
variable(h:ow S B W r c)
include h
lemma tR(hs:∀g∈S,g⁻¹∈S):ct B c⊆aD S (10*W):=by
 intro x hx
 obtain⟨y,hy,rfl⟩:=mem_image.mp hx
 rw[show 10*W=2*(5*W) by omega]
 exact cJ hs (h.f8 hy) h.i1
lemma u2(x:Perm V)(hx:x∈ct B c):
  (Fintype.card V:ℝ)^(1-aZ r)≤(ag.a1 x:ℝ):=by
 obtain⟨y,hy,rfl⟩:=mem_image.mp hx
 exact h.a1 y hy
lemma enough(hn:1<(Fintype.card V:ℝ))(hT:0≤ax S W):
  (Fintype.card V:ℝ)^(ax S W/250000)≤((ct B c).card:ℝ):=by
 rw[dm]
 exact le_trans (Real.rpow_le_rpow_of_exponent_le hn.le
  (by linarith only[mul_le_mul_of_nonneg_right (ou r) hT])) h.dQ
lemma u3(hn:1<(Fintype.card V:ℝ))(hs:∀g∈S,g⁻¹∈S)
  (vO:ln B ((Fintype.card V:ℝ)^(1-beta r))
    ((Fintype.card V:ℝ)^(-cf r*ax S W))):
  i3 S W (ct B c) r:=by
 refine⟨h.tR hs,?_,h.u2,kD vO c⟩
 rw[←card_pos,dm]
 exact Nat.cast_pos (α:=ℝ) |>.mp
  ((Real.rpow_pos_of_pos (zero_lt_one.trans hn) _).trans_le h.dQ)
lemma rX(hn:1<(Fintype.card V:ℝ))(hT:0≤ax S W):
  (1:ℝ)≤(Fintype.card V:ℝ)^(-cf r*ax S W)*B.card:=by
 have bC:=zero_lt_one.trans hn
 refine le_trans ?_ (mul_le_mul_of_nonneg_left h.dQ (by positivity))
 rw[←Real.rpow_add bC,←add_mul]
 have b6:0≤cf r:=by unfold cf;positivity
 exact Real.one_le_rpow hn.le (mul_nonneg (by unfold eM;linarith only[b6]) hT)
end ow
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
open aq aH ao ao.bd
open scoped Classical
variable{V:Type}[Fintype V][DecidableEq V]{S B:Finset (Perm V)}{W:ℕ}{r:ℝ}{c:Perm V}
lemma rt(hs:∀g∈S,g⁻¹∈S)(bW:¬db S (30*W))
  (hn:1<(Fintype.card V:ℝ))(hr:beta r*log (Fintype.card V)≤3/5)
  (hB:B⊆aD S (5*W))(x:Perm V)(hx:x∈B):
  (ch B ((Fintype.card V:ℝ)^(1-beta r)) x).card≤1:=by
 have bC:p5 S (5*W):=by
  intro g hg vr
  by_contra! h
  refine bW ⟨g,a7 (by omega) hg,vr,?_⟩
  have he:g.support=univ.filter (fun v=>g v≠v):=by ext;simp
  rw[he]
  exact h
 refine le_trans (card_le_card (t:={x}) ?_) (card_singleton x).le
 intro y hy
 rw[mem_singleton]
 by_contra dn
 obtain⟨nm,hb⟩:=mem_filter.mp hy
 have hf:100*(ag.a1 (y⁻¹*x):ℝ)<49*Fintype.card V:=by
  exact_mod_cast(show 100*ag.a1 (y⁻¹*x)<49*Fintype.card V from
   rO hs bC ⟨x,hB hx⟩ ⟨y,hB nm⟩
    (fun he=>dn (congrArg Subtype.val he.symm)))
 change(Fintype.card V:ℝ)^(1-beta r)<(ag.a1 (y⁻¹*x):ℝ)at hb
 linarith only[bB hn hr,hb,hf]
lemma ow.next(h:ow S B W r c)
  (hs:∀g∈S,g⁻¹∈S)(bW:¬db S (30*W))
  (hn:1<(Fintype.card V:ℝ))(hT:0≤ax S W)
  (gP:¬ln B ((Fintype.card V:ℝ)^(1-beta r))
    ((Fintype.card V:ℝ)^(-cf r*ax S W))):
  ∃B' c',ow S B' W (iG r) c':=by
 unfold ln at gP
 push Not at gP
 obtain⟨x,hx,gP⟩:=gP
 have h':3/5≤beta r*log (Fintype.card V):=by
  by_contra! hh
  have hc:=rt hs bW hn hh.le h.f8 x hx
  exact(lt_of_le_of_lt (h.rX hn hT) gP).not_ge (by exact_mod_cast hc)
 obtain⟨ay,aF,bz,dz⟩:=qs h.ox
 let A:=ch B ((Fintype.card V:ℝ)^(1-beta r)) x
 refine⟨A,x,⟨Subset.trans (filter_subset _ _) h.f8,h.f8 hx,?_,?_,
  by linarith only[h.ox,ay],?_⟩⟩
 ·have bC:=zero_lt_one.trans hn
  refine le_trans ?_ gP.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.dQ (by positivity))
  rw[←Real.rpow_add bC]
  exact Real.rpow_le_rpow_of_exponent_le hn.le
   (by linarith only[mul_le_mul_of_nonneg_right dz hT])
 ·intro y hy
  have ha:(Fintype.card V:ℝ)^(1-beta r)<(ag.a1 (y⁻¹*x):ℝ):=(mem_filter.mp hy).2
  have he:ag.a1 (x⁻¹*y)=ag.a1 (y⁻¹*x):=by
   unfold ag.a1
   congr 1
   ext t
   have mi:x⁻¹ (y t)=t↔y t=x t:=x.symm_apply_eq
   have uC:y⁻¹ (x t)=t↔x t=y t:=y.symm_apply_eq
   rw[mem_filter,mem_filter,Perm.mul_apply,Perm.mul_apply,mi,uC]
   exact and_congr_right fun _=>eq_comm
  rw[he]
  exact(Real.rpow_le_rpow_of_exponent_le hn.le (sub_le_sub_left aF 1)).trans ha.le
 ·linarith only[h',mul_le_mul_of_nonneg_right bz (Real.log_nonneg hn.le)]
lemma choose(hs:∀g∈S,g⁻¹∈S)(bW:¬db S (30*W))
  (hn:1<(Fintype.card V:ℝ))(hT:0≤ax S W)
  (hL:(10:ℝ)^240≤log (Fintype.card V))(u4:mQ S W):
  ∃r B c,ow S B W r c∧i3 S W (ct B c) r:=by
 by_contra pS
 have uM (j:ℕ):∃r B c,(j:ℝ)≤r∧ow S B W r c:=by
  induction j with
  | zero=>
   obtain⟨B,hB,hb,hf⟩:=u4
   refine⟨10^20,B,1,by norm_num,⟨hB,aq.bU _ _,?_,?_,le_rfl,pT hL⟩⟩
   ·exact le_trans (Real.rpow_le_rpow_of_exponent_le hn.le
     (by linarith only[mul_le_mul_of_nonneg_right dZ.1 hT])) hb
   ·intro x hx
    rw[dZ.2,inv_one,one_mul]
    exact hf x hx
  | succ j ih=>
   obtain⟨r,B,c,hj,h⟩:=ih
   have gP:=fun ht=>pS ⟨r,B,c,h,h.u3 hn hs ht⟩
   obtain⟨A,x,hA⟩:=h.next hs bW hn hT gP
   exact⟨_,A,x,by rw[Nat.cast_succ];linarith only[hj,(qs h.ox).1],hA⟩
 obtain⟨j,hj⟩:=exists_nat_gt (2*(log (Fintype.card V))^((1:ℝ)/12))
 obtain⟨r,_,_,hr,h⟩:=uM j
 exact hj.not_ge (hr.trans (sS h.ox h.tQ))
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
open aq aH ao ao.bd
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{W k:ℕ}
lemma wZ(h:dt S)(hL:(10:ℝ)^240≤log (Fintype.card V))
  (hk:dc (Fintype.card V)≤k)(kI:(k:ℝ)≤ag.bu (Fintype.card V))
  (ht:ax S W≤ag.bu (Fintype.card V))(he:dg S W k)
  (bW:¬db S (30*W))(u4:mQ S W)(w0:t5 S W k):
  ks S W k:=by
 have hn:(12:ℝ)≤Fintype.card V:=by
  exact_mod_cast(show 12≤Fintype.card V by have:=h.me;omega)
 have bC:1<(Fintype.card V:ℝ):=by linarith only[hn]
 have bG:=zero_lt_one.trans bC
 have hb:1≤((aD S W).card:ℝ):=by
  exact_mod_cast(show 1≤(aD S W).card from card_pos.mpr ⟨1,aq.bU _ _⟩)
 have hT:0≤ax S W:=div_nonneg (Real.log_nonneg hb) (Real.log_nonneg bC.le)
 obtain⟨r,B,c,hp,hc⟩:=choose h.symm bW bC hT hL u4
 have hr:0<r:=by linarith only[hp.ox]
 have mo:aZ r≤qi:=by
  rw[←dZ.2,aZ,aZ,←one_div,←one_div]
  exact one_div_le_one_div_of_le (by norm_num:(0:ℝ)<((10:ℝ)^20)^8)
   (pow_le_pow_left₀ (by norm_num) hp.ox _)
 have ay:=w0 _ _ (by unfold aZ;positivity) mo hc.f8 (hp.enough bC hT) hc.a1
 have aF:log (Fintype.card V)^4≤(k:ℝ):=(Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
 have bz:1000≤(k:ℝ):=by
  exact_mod_cast(show 1000≤k by have:=eu h;omega)
 have dz:(100:ℝ)≤(Fintype.card V:ℝ)^((1:ℝ)/10):=by
  rw[Real.rpow_def_of_pos bG]
  exact le_trans (by linarith only[h.a8]) (Real.add_one_le_exp _)
 exact wY h.symm he ⟨hn,dz,bz,kI,ht,hp.ox,ay,hp.tQ,ov hp.tQ (by linarith only[h.a8]) aF⟩
  (sS hp.ox hp.tQ) hc
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cC
open aq aH ao ao.bd ao.aY aB
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i k:ℕ}{T:ℝ}
structure bV(S:Finset (Perm V))(R:ℕ)(T:ℝ):Prop where
 H:dt S
 hT:T=ax S R
 uV:log (Fintype.card V)^4≤T
 sT:T≤ag.bu (Fintype.card V)
 er:¬db S (12*R)
 hv:((aD S (9*R)).card:ℝ)<((aD S R).card:ℝ)^(1+iT*(1/10^13))
 b5:aH.lC S R (dc (Fintype.card V))
namespace bV
variable(H:bV S R T)
include H
lemma hn:1<(Fintype.card V:ℝ):=by
 exact_mod_cast(show 1<Fintype.card V from lt_of_lt_of_le (by decide) H.H.cd)
lemma ht:10^24≤T:=by
 linarith only[H.uV,pow_le_pow_left₀ (by norm_num) H.H.a8 4]
lemma hp:0<T:=by linarith only[H.ht]
lemma sU(hi:(i:ℝ)≤T):
  Fintype.card V+12≤3*(Fintype.card V-i)∧i≤Fintype.card V:=by
 have hn:100≤Fintype.card V:=le_trans (by decide) H.H.me
 have yd:2*i≤Fintype.card V:=by
  exact_mod_cast le_trans (mul_le_mul_of_nonneg_left (hi.trans H.sT)
   (by norm_num:(0:ℝ)≤2)) (q1 H.H.cd H.H.a8)
 omega
lemma oy(hi:(i:ℝ)≤(1-1/10^8)*T):aY.b5 S R i:=by
 have h:=H.H
 have hr:=H.b5
 have wu:=H.er
 let n:=Fintype.card V
 let L:=log n
 let D:=dc n
 let s:=bQ n
 let m:=⌊T-1⌋₊
 have hn:1<n:=lt_of_lt_of_le (by decide) h.cd
 have hp:0<(n:ℝ):=Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
 have hL:100000000≤L:=h.a8
 have hl:0<L:=h.b4
 have dP:=ib hl h.qJ
 have hs:(s:ℝ)≤11*L:=
  (Nat.ceil_lt_add_one (show 0≤10*L by positivity)).le.trans (by linarith only[hL])
 have h3:L^3≤T:=(pow_le_pow_right₀
   (by linarith only[hL]:1≤L) (by decide:3≤4)).trans H.uV
 have qC:6≤log T:=by
  have oC:=log_le_log hl (show L≤T by
   linarith only[h3,pow_le_pow_right₀ (by linarith only[hL]:1≤L) (by decide:1≤3)])
  exact(by norm_num:(6:ℝ)≤100000).trans (h.qJ.trans oC)
 have jt:(i:ℝ)≤(1-(log T/L)/100000000/4)*T:=by
  have b6:log T/L≤1:=(div_le_one hl).mpr
   (log_le_log H.hp (H.hT.le.trans (lD S R h.cd)))
  linarith only[hi,mul_le_mul_of_nonneg_right b6 H.hp.le,H.hp]
 obtain⟨s6,ye,w1⟩:=oB dP h3 qC (rfl:m=⌊T-1⌋₊) jt
 have w2:(m:ℝ)≤T-1:=Nat.floor_le (by
  linarith only[h3,pow_le_pow_left₀ (by norm_num) hL 3])
 have u5:m≤n:=Nat.cast_le.mp
  ((w2.trans (sub_le_self _ zero_le_one)).trans (H.hT.le.trans (lD S R h.cd)))
 have vZ:D≤n:=(fS h).2.2.1
 obtain⟨yf,w3⟩:=nt dP hs (show L^4≤(D:ℝ)from Nat.le_ceil _) ye w1
 obtain⟨nk,u6⟩:=r3 hp dP hs (by positivity) w3
 obtain⟨σ,jk,gj,gz⟩:=hr
 let μ:=(kernel S R:aR V m→an V)
 let A:=r4 μ s
 have ha (d:ℕ) (e:aM V m s): |A d e| ≤1:=rZ (μ e.1) d e.2.1 e.2.2
 obtain⟨G,hG,he⟩:=k2 s6 u5 yf vZ σ gj gz A ha (bg n)
  (bg n^2) (pow_pos (exp_pos _) _) nk
 refine⟨G,hG,fun P hP=> ?_⟩
 let p:=cM s6 u5 μ σ P
 let q:=cM s6 u5 μ (an.bf V) P
 have yg:p.w 1≤1/2:=by
  rw[H.hT]at w2
  refine(qM (S:=S) (R:=R) s6 u5 σ P hn).trans ?_
  have bC:(2:ℝ)≤n:=by exact_mod_cast hn
  have ay:1≤(n:ℝ):=by linarith only[bC]
  have hx:=rpow_le_rpow_of_exponent_le ay (show(m:ℝ)-ax S R≤-1 by linarith only[w2])
  rw[rpow_neg_one,←one_div]at hx
  exact hx.trans (one_div_le_one_div_of_le (by norm_num) bC)
 refine oI P p q yg hn (by change s≤n;omega) ?_ ?_
  (o4 s6 u5 μ P) wu u6 ?_
 ·intro g hg
  have hx:=lG (R:=R) s6 u5 h.symm σ P g hg
  exact⟨hx.1,hx.2 jk⟩
 ·exact fun g hg=>(lG (R:=R) s6 u5 h.symm (an.bf V) P g hg).1
 ·intro d hd z t
  unfold p q
  rw[jc,jc]
  exact he P hP d hd z t
end bV
end cC
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cC
open aq aH ao ao.bd ao.aY aB
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i k:ℕ}{T:ℝ}
open cO dW _root_.ab.aC
namespace bV
variable(H:bV S R T)
include H
lemma pU{P:aa V i}(hi:(i:ℝ)≤(1-1/10^8)*T)
  (W:aW S R P)(hX:Fintype.card V+12≤3*(af P).card):
  dR (bE S R) P≤2*(1/10^10)*log (Fintype.card V)*(af P).card:=by
 let α:=(1:ℝ)/10^10
 let b:ℕ:=10^13
 have hn:=H.hn
 have hT:=H.hT
 have hv:=H.hv
 have hs:=H.H.symm
 have hL:=H.H.a8
 have bW:=H.er
 have hp:=H.hp
 have dP:=aY.ib H.H.b4 H.H.qJ
 have mo:0<α:=by unfold α;positivity
 have v8:1000000≤α*log (Fintype.card V):=by unfold α;linarith only[dP]
 have hb:100*(b:ℝ)≤log (Fintype.card V):=by
  unfold b;push_cast;linarith only[dP]
 have yh:1000≤b*α:=by norm_num[α,b]
 have kH:4*(b:ℝ)+8≤T-i:=by
  unfold b;push_cast;linarith only[hi,H.ht]
 have hg:4*(b:ℝ)*iT*(1/10^13)*T≤T-i:=by
  unfold b iT;push_cast;linarith only[hi,hp]
 have hN:0<((af P).card:ℝ):=Nat.cast_pos.mpr (by omega)
 have w4:20≤α*(af P).card:=by
  have yi:(Fintype.card V:ℝ)+12≤3*(af P).card:=by exact_mod_cast hX
  have hl:=log_le_sub_one_of_pos (zero_lt_one.trans hn)
  linarith only[mul_le_mul_of_nonneg_left yi mo.le,
   mul_le_mul_of_nonneg_left hl mo.le,v8,mo]
 by_contra! gP
 obtain⟨C,hc,xq,u,hu⟩:=iU hn hs mo hN gP
 have wJ:=nM W hu (zero_lt_one.trans hn) hL hX w4 hs bW hc hb yh
 have sV (r:ℕ):0<((aD S r).card:ℝ):=
  Nat.cast_pos.mpr (card_pos.mpr ⟨_,aq.bU S r⟩)
 have hC:0<(C.card:ℝ):=pos_of_mul_pos_right
  ((mul_pos mo (sV R)).trans_le xq) (Nat.cast_nonneg _)
 have hA:0<((dJ S (8*R) P).card:ℝ):=
  Nat.cast_pos.mpr (card_pos.mpr ⟨1,bZ.mpr ⟨aq.bU _ _,fun _=>rfl⟩⟩)
 have rK:log (aD S R).card=T*log (Fintype.card V):=by
  rw[hT,ax,div_mul_cancel₀ _ (log_pos hn).ne']
 have hI:log (bx S R P).card≤ i*log (Fintype.card V):=
  sub_nonneg.mp (j0 S R P)
 exact aB.contradiction hL mo v8 kH hg hA (sV R) hC (sV (9*R))
  (f9 S R P) rK hI hv xq (by exact_mod_cast wJ)
  (by exact_mod_cast jo S R P)
variable(hi:(i:ℝ)≤(1-1/10^8)*T)
include hi in
lemma uA:
  av (fun P:aa V i=>dR (bE S R) P)≤
   3*(1/10^10)*log (Fintype.card V)*(Fintype.card V-i:ℕ):=by
 let N:=((Fintype.card V-i:ℕ):ℝ)
 let L:=log (Fintype.card V)
 let c:=(1:ℝ)/10^10
 let p:=bE S R
 obtain⟨hX,w5⟩:=H.sU (i:=i) (by linarith only[hi,H.hp])
 obtain⟨G,hG,vP⟩:=H.oy hi
 have hc:0<c:=by unfold c;positivity
 have dP:1000000≤c*log (Fintype.card V):=by
  unfold c
  linarith only[aY.ib H.H.b4 H.H.qJ]
 let B:=univ\G
 have hn:0≤N:=Nat.cast_nonneg _
 have hl:0<L:=H.H.b4
 have hh (P:aa V i):
   dR p P≤2*c*L*N+(if P∈B then L*N else 0):=by
  split
  ·exact(mA H.hn p P).trans (le_add_of_nonneg_left (by positivity))
  ·rename_i hp
   have hP:P∈G:=by simpa[B]using hp
   obtain⟨W⟩:=vP P hP
   have he:(af P).card=Fintype.card V-i:=by
    rw[←Fintype.card_coe,aC.card]
   rw[add_zero]
   unfold N
   rw[←he]
   exact H.pU hi W (by rw[he];exact hX)
 have hb:(B.card:ℝ)≤c*dQ V i:=by
  have he:=fX (zero_lt_one.trans H.hn) H.H.a8
  have rK:bg (Fintype.card V)≤c:=by
   apply le_of_mul_le_mul_right _ (zero_lt_one.trans H.hn)
   linarith only[he,dP,mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (zero_lt_one.trans H.hn)) hc.le,hc]
  exact hG.trans (mul_le_mul_of_nonneg_right rK (Nat.cast_nonneg _))
 unfold av
 apply(inv_mul_le_iff₀ (j7 w5)).mpr
 refine(sum_le_sum (s:=univ) fun P _=>hh P).trans ?_
 rw[sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
  card_univ,nsmul_eq_mul,nsmul_eq_mul]
 change dQ V i*(2*c*L*N)+(B.card:ℝ)*(L*N)≤dQ V i*(3*c*L*N)
 linarith only[mul_le_mul_of_nonneg_right hb (mul_nonneg hl.le hn)]
lemma vQ{k:ℕ}(hk:k≤Fintype.card V)(j:Fin k)
  (hj:(j.val:ℝ)≤(1-1/10^8)*T):vx (bE S R) j ((1/10^9)):=by
 let p:=bE S R
 let f (P:aa V j.val) (x:V):=
  p.E (fun g=>fF (Fintype.card V) (dq p (ca P) g x))
 have hh:=(tu hk j f).trans_le (H.uA hj)
 have hn:0<((Fintype.card V-j.val:ℕ):ℝ):=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt (j.isLt.trans_le hk))
 have hc:(0:ℝ)<1/10^10:=by positivity
 have he:av (fun X=>f (first X j) (X j))≤(1/10^9)*log (Fintype.card V):=by
  apply le_of_mul_le_mul_left _ hn
  refine hh.trans ?_
  have hp:=mul_pos (mul_pos hc H.H.b4) hn
  linarith only[hp]
 unfold av at he
 have h:=(inv_mul_le_iff₀ (j7 hk)).mp he
 simp only[f,ca,gb]at h
 exact h
end bV
end cC
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cC
open aq aH ao ao.bd ao.aY aB
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i k:ℕ}{T:ℝ}
open cO
lemma ru(p:an V)(X:aa V k)(j:Fin k)(g:Perm V)
  (hg:p.w g≠0)(y:V):
  ny p X j g y=dq p (s3 X j) g (X j) y:=by
 have he (b:Perm V):eR (s3 X j) g b↔g7 X j.val g b:=by
  refine⟨fun h i hi=>h _ (tl X j i hi),?_⟩
  intro h z hz
  obtain⟨i,hi,rfl⟩:=mem_image.mp hz
  exact h i (mem_filter.mp hi).2
 have hf:eD p (s3 X j) g=bh p X j.val g:=by
  simp only[eD,he,bh,eH,sum_filter]
 have hp:=ip p (s3 X j) g (lt_of_le_of_ne (p.aN g) hg.symm)
 simp only[dq,cA,hp,↓reduceIte]
 rw[ny,eH,sum_filter,sum_div]
 simp only[hf,he]
 apply sum_congr rfl
 intro b _
 split_ifs<;>simp
lemma pV(hn:1<(Fintype.card V:ℝ))(p:an V)(X:aa V k)(j:Fin k):
  p.E (aB.cZ p X j)≤p.E (fun g=>fF (Fintype.card V) (dq p (s3 X j) g (X j))):=by
 have hl:=log_pos hn
 have hw:=fy p (first X j) (X j)
 simp only[ca,gb]at hw
 rw[←(eq_div_iff hl.ne').mp hw]
 change(ar.b5 p).E _≤(ar.b5 p).E _*_
 rw[←ar.right]
 refine ar.mH _ fun g hg=> ?_
 rw[aB.cZ,ru p X j g hg,ba,div_mul_cancel₀ _ hl.ne',ca,gb]
 exact le_max_right _ _
namespace bV
variable(H:bV S R T)
include H
lemma lq(hk:(k:ℝ)≤(1-1/10^8)*T):
  ∑X:aa V k,eI S R X≤dQ V k*((1/10^9)*k*log (Fintype.card V)):=by
 have w5:=(H.sU (i:=k) (by linarith only[hk,H.hp])).2
 refine(sum_le_sum (s:=univ) fun X _=>k5 (zero_lt_one.trans H.hn)
  (eb S R).1 X).trans ?_
 rw[sum_comm]
 refine le_trans (b:=∑_:Fin k,dQ V k*((1/10^9)*log (Fintype.card V))) ?_ ?_
 ·refine sum_le_sum fun j _=> ?_
  exact(sum_le_sum (s:=univ) fun X _=>pV H.hn (dW.bE S R) X j).trans
   (H.vQ w5 j ((Nat.cast_le.mpr j.isLt.le).trans hk))
 rw[sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
 exact le_of_eq (by ring)
end bV
end cC
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cC
open aq aH ao ao.bd ao.aY aB
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i k:ℕ}{T:ℝ}
open cO
def bB(n T:ℝ):=n^((1-1/10^7)*T)
def jw(S:Finset (Perm V))(R j:ℕ)(T:ℝ):=
 univ.filter fun X:aa V j=>bB (Fintype.card V) T≤((bx S R X).card:ℝ)
namespace bV
variable(H:bV S R T)
include H
lemma pW(hk:(k:ℝ)≤(1-1/10^8)*T)
  (kI:(1-1/10^8)*T<(k:ℝ)+1):
  dQ V k≤2*(jw S R k T).card:=by
 let A:=jw S R k T
 let B:=univ\A
 let n:=(Fintype.card V:ℝ)
 let u:=(1/10^8:ℝ)*T*log n
 have ay:0<n:=zero_lt_one.trans H.hn
 have hL:0<log n:=H.H.b4
 have hu:0<u:=mul_pos (mul_pos (by norm_num) H.hp) hL
 have gP (P:aa V k) (hP:P∈B):u≤eI S R P:=by
  have hh:((bx S R P).card:ℝ)<bB n T:=
   lt_of_not_ge (fun h=>(mem_sdiff.mp hP).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  have he:=log_lt_log (f9 S R P) hh
  rw[bB,Real.log_rpow ay]at he
  have h:(1/10^8)*T≤(k:ℝ)-(1-1/10^7)*T:=by linarith only[kI,H.ht]
  change(1/10^8)*T*log n≤(k:ℝ)*log n-log (bx S R P).card
  linarith only[he,mul_le_mul_of_nonneg_right h hL.le]
 have hs:(B.card:ℝ)*u≤dQ V k*(u/2):=by
  calc
   _=∑_∈B,u:=by rw[sum_const,nsmul_eq_mul]
   _≤∑P∈B,eI S R P:=sum_le_sum gP
   _≤∑P,eI S R P:=sum_le_sum_of_subset_of_nonneg
    (subset_univ _) fun P _ _=>j0 _ _ P
   _≤_:=by
    refine(H.lq hk).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    change 1/10^9*k*log n≤(1/10^8)*T*log n/2
    linarith only[mul_le_mul_of_nonneg_right hk hL.le,mul_pos H.hp hL]
 have he:(A.card:ℝ)+B.card=dQ V k:=by
  unfold B
  rw[←Nat.cast_add,card_sdiff_of_subset (subset_univ _),card_univ,
   Nat.add_sub_of_le (card_le_univ _)]
 change dQ V k≤2*(A.card:ℝ)
 have hb:(B.card:ℝ)≤dQ V k/2:=
  (mul_le_mul_iff_left₀ hu).mp (by linarith only[hs])
 linarith only[he,hb]
end bV
end cC
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cC
open aq aH ao ao.bd ao.aY aB
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i k:ℕ}{T:ℝ}
variable{σ:an V}{δ:ℝ}
def dG(σ:an V)(w:Perm V)(P:aa V i):=
 (ar.b5 σ).E fun g=>bu (a0 w) (ah i g⁻¹ P)
lemma rv(h:pJ σ i δ)(hd:0≤δ)
  (G:Finset (aa V i))(hG:dQ V i≤2*G.card)(w:Perm V):
  (G.card:ℝ)*(c2 i (a0 w)-2*δ)≤∑P∈G,dG σ w P:=by
 let Z (P:aa V i):=c2 i (a0 w)-dG σ w P
 have aF:(∑P∈G,Z P^2)≤2*G.card*δ^2:=by
  refine(sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _=>sq_nonneg _).trans ?_
  simp only[Z,sub_sq_comm (c2 i (a0 w))]
  exact(h (a0 w)).trans (mul_le_mul_of_nonneg_right hG (sq_nonneg _))
 have bz:(∑P∈G,Z P)≤G.card*(2*δ):=by
  apply le_of_sq_le_sq _ (by positivity)
  refine(sq_sum_le_card_mul_sum_sq (s:=G) (f:=Z)).trans ?_
  exact(mul_le_mul_of_nonneg_left aF (Nat.cast_nonneg _)).trans
   (by linarith only[sq_nonneg ((G.card:ℝ)*δ)])
 rw[show(∑P∈G,Z P)=G.card*c2 i (a0 w)-∑P∈G,dG σ w P by
  simp only[Z,sum_sub_distrib,sum_const,nsmul_eq_mul]]at bz
 linarith only[bz]
namespace bV
variable(H:bV S R T)
include H
lemma l0{j:ℕ}(hj:(j:ℝ)≤ag.bu (Fintype.card V)):
  j≤Fintype.card V∧4*(j:ℝ)^2≤Fintype.card V∧
  (j:ℝ)+1≤(Fintype.card V:ℝ)^((1:ℝ)/100):=by
 let n:=(Fintype.card V:ℝ)
 have hn:=H.hn
 have bC:=zero_lt_one.trans hn
 have b6:4≤ag.bu (Fintype.card V):=by linarith only[H.ht,H.sT]
 have ay:n^((9:ℝ)/10)≤n:=
  (Real.rpow_le_rpow_of_exponent_le hn.le
    (by norm_num:(9:ℝ)/10≤1)).trans_eq (Real.rpow_one _)
 obtain⟨_,aF,bz⟩:=eL hn.le b6 hj (Nat.cast_nonneg _) ay
 refine⟨Nat.cast_le.mp aF,bz,?_⟩
 refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hn.le
  (by norm_num:(1:ℝ)/10000+1/10000≤1/100))
 rw[Real.rpow_add bC]
 unfold ag.bu at*
 nlinarith only[b6,hj]
lemma lT (jk:b8 σ k)(hk:1000≤k)(kI:(k:ℝ)≤ag.bu (Fintype.card V))
  (hi:(i:ℝ)≤T)(G:Finset (aa V i))(hG:dQ V i≤2*G.card)
  {a:ℝ}(ha:0<a)(rH:a≤qi)(hc:a*T≤k/8)
  (w:Perm V)(hw:(Fintype.card V:ℝ)^(1-a)≤(a1 w:ℝ)):
  (G.card:ℝ)*((Fintype.card V:ℝ)^(-a*T)/2)≤∑P∈G,dG σ w P:=by
 let n:=(Fintype.card V:ℝ)
 have hn:=H.hn
 have bG:=zero_lt_one.trans hn
 have bC:12≤n:=by
  unfold n
  exact_mod_cast(show 12≤Fintype.card V by have:=H.H.me;omega)
 obtain⟨lV,_,sR⟩:=H.l0 kI
 obtain⟨oh,sP,sQ⟩:=H.l0 (hi.trans H.sT)
 have h:=(qr jk bC (by omega) lV (by linarith only[sR]) oh sP sQ).1
 refine le_trans ?_ (rv h (by positivity) G hG w)
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 have b6:4≤n^((1:ℝ)/10000):=by
  change 4≤ag.bu (Fintype.card V)
  linarith only[H.sT,H.ht]
 obtain⟨hf,wv,w6⟩:=eL hn.le b6 (hi.trans H.sT) (Nat.cast_nonneg _)
  ((Real.rpow_le_rpow_of_exponent_le hn.le
    (by unfold qi at rH;linarith only[rH]:(9:ℝ)/10≤1-a)).trans hw)
 have yj:(3/4)*n^(-a*T)≤c2 i (a0 w):=by
  refine le_trans ?_ (sO _ hf (Nat.cast_le.mp wv) w6)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he:n^(-a)≤(a1 w:ℝ)/n:=by
   rw[le_div_iff₀ bG,←Real.rpow_add_one bG.ne',neg_add_eq_sub]
   exact hw
  refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg bG.le _) he i)
  rw[←Real.rpow_mul_natCast bG.le]
  exact Real.rpow_le_rpow_of_exponent_le hn.le
   (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr ha.le))
 have he:8*n^(-(k:ℝ)/5)≤n^(-a*T):=by
  apply kC hn.le (by linarith only[bC])
  have lP:(1000:ℝ)≤k:=by exact_mod_cast hk
  linarith only[hc,lP]
 change n^(-a*T)/2≤c2 i (a0 w)-2*n^(-(k:ℝ)/5)
 linarith only[yj,he]
end bV
end cC
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cC
open aq aH ao ao.bd ao.aY aB
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i k:ℕ}{T:ℝ}
open cO
variable{D:Finset (Perm V)}{σ:an V}
def tS(D:Finset (Perm V))(g:Perm V)(P:aa V i):=
 D.filter fun w=>∀j,(ah i g⁻¹ P) j∈a0 w
lemma tT (hs:∀g∈S,g⁻¹∈S)(hD:D⊆aD S (10*R))
  (g:Perm V)(hg:g∈aD S R)(P:aa V i):
  (bx S R P).card*(tS D g P).card≤(aD S (30*R)).card:=by
 let Y:=bx S R P
 let A:=tS D g P
 have hy (y:↥Y):∃u∈aD S R,ah i u P=y.val:=mem_image.mp y.property
 choose u hu he using hy
 let f:↥Y×↥A→↥(aD S (30*R)):=
  fun p=>⟨u p.1*g*p.2.val*g⁻¹,a7 (by omega:R+R+10*R+R≤30*R)
   (aq.b7 (aq.b7 (aq.b7 (hu p.1) hg)
     (hD (mem_filter.mp p.2.property).1)) (fb hs hg))⟩
 have hf (p:↥Y×↥A):ah i (f p).val P=p.1.val:=by
  rw[←he]
  refine Function.Embedding.ext fun j=> ?_
  have ay:p.2.val (g.symm (P j))=g.symm (P j):=
   (mem_filter.mp ((mem_filter.mp p.2.property).2 j)).2
  change u p.1 (g (p.2.val (g.symm (P j))))=u p.1 (P j)
  rw[ay,apply_symm_apply]
 have hi:Function.Injective f:=by
  rintro⟨x,a⟩ ⟨y,b⟩ h
  have hxy:x=y:=Subtype.ext ((hf (x,a)).symm.trans
   ((congrArg (fun t=>ah i t.val P) h).trans (hf (y,b))))
  subst y
  have hh:u x*g*a.val*g⁻¹=u x*g*b.val*g⁻¹:=congrArg Subtype.val h
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel (mul_right_cancel hh)))
 simpa only[Fintype.card_prod,Fintype.card_coe]using Fintype.card_le_of_injective f hi
lemma vR(hs:∀g∈S,g⁻¹∈S)(hD:D⊆aD S (10*R))
  (jk:σ.aK S R)(P:aa V i)(hP:P∈jw S R i T):
  bB (Fintype.card V) T*(∑w∈D,dG σ w P)≤(aD S (30*R)).card:=by
 have he (g:Perm V):
   (∑w∈D,bu (a0 w) (ah i g⁻¹ P))=((tS D g P).card:ℝ):=by
  simp only[bu,←sum_filter,tS,sum_const,nsmul_eq_mul,mul_one]
 unfold dG
 simp only[ar.cG]
 rw[←ni.nj.rU σ D (fun w g=>bu (a0 w) (ah i g⁻¹ P))]
 simp only[he]
 change _*(ar.b5 σ).E _≤_
 rw[←ar.left,←(ar.b5 σ).dS (((aD S (30*R)).card:ℝ))]
 refine ar.mH _ fun g hg=> ?_
 exact le_trans (mul_le_mul_of_nonneg_right (mem_filter.mp hP).2 (Nat.cast_nonneg _))
  (by exact_mod_cast tT hs hD g (jk g hg) P)
lemma bV.bq(H:bV S R T)(hD:D⊆aD S (10*R))
  (jk:b8 σ k)(w7:σ.aK S R)
  (hk:1000≤k)(kI:(k:ℝ)≤ag.bu (Fintype.card V))
  {a:ℝ}(ha:0<a)(rH:a≤qi)(hc:a*T≤k/8)
  (hw:∀w∈D,(Fintype.card V:ℝ)^(1-a)≤(a1 w:ℝ)):
  bB (Fintype.card V) T*(D.card*((Fintype.card V:ℝ)^(-a*T)/2))≤
  ((aD S (30*R)).card:ℝ):=by
 let i:=⌊(1-1/10^8)*T⌋₊
 let G:=jw S R i T
 have hi:(i:ℝ)≤(1-1/10^8)*T:=Nat.floor_le (by linarith only[H.hp])
 have jt:(i:ℝ)≤T:=by linarith only[hi,H.hp]
 have hG:=H.pW hi (Nat.lt_floor_add_one _)
 have vS:0<(G.card:ℝ):=by
  have b6:=aB.j7 (H.sU jt).2
  unfold G
  linarith only[hG,b6]
 have hl:=sum_le_sum (s:=D) fun w h=>H.lT jk hk kI jt G hG ha rH hc w (hw w h)
 have hu:=sum_le_sum (s:=G) fun P h=>vR H.H.symm hD w7 P h
 rw[sum_const,nsmul_eq_mul,sum_comm]at hl
 rw[sum_const,nsmul_eq_mul,←mul_sum]at hu
 have ht:0≤bB (Fintype.card V) T:=by unfold bB;positivity
 apply(mul_le_mul_iff_right₀ vS).mp
 exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hl ht).trans hu)
end cC
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
namespace cC
open aq aH ao ao.bd ao.aY aB
variable{V:Type}[Fintype V][DecidableEq V]{S:Finset (Perm V)}{R i k:ℕ}{T:ℝ}
lemma iH(h:dt S)(R:ℕ):
  ((aD S R).card:ℝ)=(Fintype.card V:ℝ)^ax S R:=by
 have hp:0<((aD S R).card:ℝ):=Nat.cast_pos.mpr
  (card_pos.mpr ⟨1,aq.bU _ _⟩)
 have hn:0<(Fintype.card V:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.cd)
 rw[ax,Real.rpow_def_of_pos hn,mul_div_cancel₀ _ h.b4.ne',Real.exp_log hp]
lemma vT{U:ℕ}(h:nT S U)(hu:U≤R)
  (ht:ax S R≤ag.bu (Fintype.card V))
  (hs:¬db S (30*R))
  (hg:((aD S (30*R)).card:ℝ)≤((aD S R).card:ℝ)^(1+(1:ℝ)/10^26)):
  bV S R (ax S R):=by
 have hh:=h.si.trans (jS S h.d1.a8 hu)
 have hl:log (Fintype.card V)^4≤(dc (Fintype.card V):ℝ):=Nat.le_ceil _
 have hp:(0:ℝ)<dc (Fintype.card V):=Nat.cast_pos.mpr
  (lt_of_lt_of_le (by decide) (eu h.d1))
 have hn:1<(Fintype.card V:ℝ):=by
  exact_mod_cast(lt_of_lt_of_le (by decide) h.d1.cd:1<Fintype.card V)
 refine⟨h.d1,rfl,by linarith only[hl,hh,hp],ht,?_,?_,h.b5.c7 hu le_rfl
  (fS h.d1).2.2.1⟩
 ·rintro⟨w,hw,dn,eV⟩
  exact hs ⟨w,a7 (by omega) hw,dn,eV⟩
 have hb:1<((aD S R).card:ℝ):=by
  rw[iH h.d1]
  exact Real.one_lt_rpow hn (by linarith only[hh,hp])
 exact lt_of_le_of_lt ((Nat.cast_le.mpr (card_le_card (a7 (by omega)))).trans hg)
  (Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num[iT]))
lemma sW{n T a C:ℝ}(hn:2≤n)(ht:10^24≤T)
  (ha:a≤qi)(hc:n^(T/250000)≤C):
  n^(T*(1+(1:ℝ)/10^26))<bB n T*(C*(n^(-a*T)/2)):=by
 have bG:0<n:=by linarith only[hn]
 have sG:0<T:=by linarith only[ht]
 have bC:1<n:=by linarith only[hn]
 unfold bB
 refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
 rw[←mul_div_assoc,←mul_div_assoc,lt_div_iff₀ (by norm_num),
  ←Real.rpow_add bG,←Real.rpow_add bG]
 refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (by positivity)) ?_
 rw[←Real.rpow_add_one bG.ne']
 apply Real.rpow_lt_rpow_of_exponent_lt bC
 unfold qi at ha
 linarith only[ht,mul_le_mul_of_nonneg_right ha sG.le]
lemma vU{U:ℕ}(h:nT S U)(hu:U≤R)
  (hk:dc (Fintype.card V)≤k)(kI:(k:ℝ)≤ag.bu (Fintype.card V))
  (ht:ax S R≤ag.bu (Fintype.card V))(he:dg S R k)
  (hs:¬db S (30*R))
  (hg:((aD S (30*R)).card:ℝ)≤((aD S R).card:ℝ)^(1+(1:ℝ)/10^26)):
  t5 S R k:=by
 have H:=vT h hu ht hs hg
 obtain⟨σ,jk,hp⟩:=he
 intro D a ha rH hd hD hf
 by_contra! pS
 have lP:1000≤k:=by have:=eu h.d1;omega
 have hn:2≤(Fintype.card V:ℝ):=by
  exact_mod_cast(show 2≤Fintype.card V from le_trans (by decide) h.d1.cd)
 have ay:=(H.bq hd hp jk lP kI ha rH pS.le hf).trans hg
 rw[iH h.d1,←Real.rpow_mul (Nat.cast_nonneg _)]at ay
 exact(sW hn H.ht rH hD).not_ge ay
end cC
end
end ag.al
end
end
section
section
namespace ag.al.jj
open Equiv Finset br ai ao ao.aY ni.nj
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{k:ℕ}
def bk(p:an V)(a:Perm V):an V where
 w h:=∑g,if g*a*g⁻¹=h then p.w g else 0
 aN h:=sum_nonneg fun g _=>by split;exact p.aN _;exact le_rfl
 a6:=by
  rw[sum_comm]
  simpa only[sum_ite_eq,mem_univ,↓reduceIte]using p.a6
lemma rx(p:an V)(a:Perm V)(f:Perm V→ℝ):
  (bk p a).E f=p.E (fun g=>f (g*a*g⁻¹)):=by
 simp only[an.E,bk,sum_mul,ite_mul,zero_mul]
 rw[sum_comm]
 simp only[sum_ite_eq,mem_univ,↓reduceIte]
lemma fv{p:an V}{a h:Perm V}(hh:(bk p a).w h≠0):
  ∃g,p.w g≠0∧g*a*g⁻¹=h:=by
 obtain⟨g,_,hg⟩:=exists_ne_zero_of_sum_ne_zero hh
 split at hg
 ·exact⟨g,hg,by assumption⟩
 exact(hg rfl).elim
lemma kE(a t h:Perm V):
  (bk (an.bf V) a).w (t*h*t⁻¹)=(bk (an.bf V) a).w h:=by
 symm
 refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g=> ?_
 change(if g*a*g⁻¹=h then(an.bf V).w g else 0)=
  (if t*g*a*(t*g)⁻¹=t*h*t⁻¹ then(an.bf V).w (t*g)else 0)
 simp only[show t*g*a*(t*g)⁻¹=t*(g*a*g⁻¹)*t⁻¹ by rw[mul_inv_rev];simp only[mul_assoc],
  mul_left_inj,mul_right_inj]
 rfl
def gg(U:Finset V)(g:Perm V)(x:↥U):=g⁻¹ x.val
def eD(U:Finset V)(a:Perm V)(f:Perm V→ℝ)(z:↥U→V)(g:Perm V):=
 if gg U g=z then f (g*a*g⁻¹)else 0
lemma l1(U:Finset V)(p:an V)(a:Perm V)(f:Perm V→ℝ):
  (bk p a).E f=∑z,p.E (eD U a f z):=by
 rw[rx,←rU]
 simp only[eD,sum_ite_eq,mem_univ,↓reduceIte]
omit [Fintype V] [DecidableEq V]in
lemma gr(U:Finset V)(g:Perm V)(z:↥U→V):
  gg U g=z↔∀x,x.val=g (z x):=by
 rw[funext_iff]
 exact forall_congr' fun _=>g.symm_apply_eq
omit [Fintype V]in
lemma pX{U:Finset V}{f:Perm V→ℝ}(hf:fh U f)
  (a:Perm V)(z:↥U→V):
  cK (univ.image z∪univ.image (a∘z)) (eD U a f z):=by
 intro g h he
 have hz (x:↥U):g (z x)=h (z x):=
  he _ (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))
 have jD:gg U g=z↔gg U h=z:=by
  rw[gr,gr]
  simp_rw[hz]
 unfold eD
 split
 ·rename_i hg
  have hh:=jD.mp hg
  rw[if_pos hh]
  refine hf _ _ fun x hx=> ?_
  have hp:g⁻¹ x=z ⟨x,hx⟩:=congrFun hg ⟨x,hx⟩
  have uu:h⁻¹ x=z ⟨x,hx⟩:=congrFun hh ⟨x,hx⟩
  simp only[Perm.mul_apply,hp,uu]
  exact he _ (mem_union_right _ (mem_image_of_mem (a∘z) (mem_univ (⟨x,hx⟩:↥U))))
 ·rename_i hg
  exact(if_neg (mt jD.mpr hg)).symm
lemma i4{p:an V}(hp:b8 p k)(a:Perm V)
  (U:Finset V)(hs:2*U.card≤k)(f:Perm V→ℝ)
  (hf:fh U f)(hb:∀g, |f g| ≤1):
  |(bk p a).E f - (bk (an.bf V) a).E f| ≤
    (Fintype.card V:ℝ)^U.card*(Fintype.card V:ℝ)^(-100*(k:ℝ)):=by
 rw[l1 U,l1 U,←sum_sub_distrib]
 have h (z:↥U→V):
   |p.E (eD U a f z)-(an.bf V).E (eD U a f z)| ≤
    (Fintype.card V:ℝ)^(-100*(k:ℝ)):=by
  let T:=univ.image z∪univ.image (a∘z)
  have ht:T.card≤k:=by
   refine((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)).trans ?_
   rw[card_univ,Fintype.card_coe,←two_mul]
   exact hs
  refine fR (ff (hp _ ht)) le_rfl (card_le_univ _)
   _ (pX hf a z) ?_
  intro g
  unfold eD
  split
  ·exact hb _
  simp
 refine(abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun z _=>h z)).trans_eq ?_)
 rw[sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
end
end ag.al.jj
end
section
namespace ag.al.jj
open Equiv Finset Real br ai ao ao.aY ao.bd aq
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{n k t W:ℕ}{S:Finset (Perm V)}{p:an V}{a:Perm V}
lemma l2(hl:100000000≤log n):
  100*log n≤(dc n:ℝ)∧(log n)^2≤(dc n:ℝ):=by
 have ay:100≤log n:=by linarith only[hl]
 have h:(log n)^2≤(dc n:ℝ):=
  (pow_le_pow_right₀ (by linarith only[ay]:1≤log n) (by decide:2≤4)).trans
    (Nat.le_ceil _)
 exact⟨le_trans ((mul_le_mul_of_nonneg_right ay (by linarith only[ay])).trans_eq
  (sq (log n)).symm) h,h⟩
lemma js (hn:0<n)(hl:100000000≤log n)
  (ht:t≤bQ n)(hk:dc n≤k):
  2*t≤k∧(n:ℝ)^t*(n:ℝ)^(-100*(k:ℝ))≤aY.bg n:=by
 have mh:(t:ℝ)≤11*log n:=by
  refine(Nat.cast_le.mpr ht).trans ?_
  unfold bQ
  linarith only[hl,Nat.ceil_lt_add_one (by linarith only[hl]:0≤10*log n)]
 have kI:=(l2 hl).1.trans (Nat.cast_le.mpr hk)
 refine⟨by exact_mod_cast(show 2*(t:ℝ)≤k by linarith only[mh,kI,hl]),?_⟩
 have hp:(0:ℝ)<n:=Nat.cast_pos.mpr hn
 rw[←rpow_natCast,←rpow_add hp,rpow_def_of_pos hp,aY.bg,exp_le_exp]
 have hb:(t:ℝ)+-100*k≤-1000*log n:=by linarith only[mh,kI,hl]
 linarith only[mul_le_mul_of_nonneg_left hb (by linarith only[hl]:0≤log n)]
lemma oz(hs:∀g∈S,g⁻¹∈S)(ha:a∈aD S W)
  {g:Perm V}(hg:g∈aD S W):
  g*a*g⁻¹∈aD S (3*W):=
 a7 (by omega:W+W+W≤3*W) (b7 (b7 hg ha) (fb hs hg))
lemma jU(h:dt S)(ha:a∈aD S W)(hm:a≠1)
  (tP:¬db S (30*W))(hk:dc (Fintype.card V)≤k)
  (hp:b8 p k)(hs:p.aK S W)(P:aa V 0):
  ∃w:aW S W P,w.κ=bk p a:=by
 have hf:51*Fintype.card V<100*a.support.card:=
  lt_of_not_ge fun ht=>tP ⟨a,a7 (by omega) ha,hm,ht⟩
 have ay (σ:an V) (g:Perm V) (hg:(bk σ a).w g≠0):
   cz P g∧g.support.card=a.support.card:=by
  obtain⟨z,_,rfl⟩:=fv hg
  exact⟨fun j=>Fin.elim0 j,dd z a⟩
 have tp:(bk p a).aK S (4*W):=by
  intro g hg
  obtain⟨z,hz,rfl⟩:=fv hg
  exact a7 (by omega) (oz h.symm ha (hs z hz))
 have aF (U:Finset V) (hU:U.card≤bQ (Fintype.card V))
   (f:Perm V→ℝ) (hF:fh U f) (hb:∀g, |f g| ≤1):
   |(bk p a).E f - (bk (an.bf V) a).E f| ≤
     aY.bg (Fintype.card V):=by
  obtain⟨ht,hc⟩:=js ((by decide:0<9).trans_le h.cd)
   h.a8 hU hk
  exact(i4 hp a U ht f hF hb).trans hc
 exact⟨⟨bk p a,bk (an.bf V) a,a.support.card,hf,tp,
  ay _,ay _,fun t _ g=>kE a t g,aF⟩,rfl⟩
end
end ag.al.jj
end
section
namespace ag.al.jj
open Equiv Finset Real br ai aq gF _root_.ab.aC
open ao ao.aY ao.bd ao.cp ao.cp.bA
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{n k W R i:ℕ}{S:Finset (Perm V)}{p:an V}{a:Perm V}{P:aa V i}
def vV (w : aW S R P) :=
 ∃k:ℕ,(k:ℝ)≤(log (Fintype.card V))^2∧
  ∃H:List (Perm V),H.length=100000∧
   (∀g∈H,w.κ.w g≠0)∧
        ∃(r:Fin k→V) (Y:Finset V),99*(Fintype.card V-i)≤100*Y.card∧
         ∀y∈Y,∃j,(fe H).r (r j) y
lemma kF(w:aW S R P)(a B:ℝ)(r:ℕ)(hb:0<B)
  (eo:4*((af P).card:ℝ)≤Real.log (Fintype.card V)^2*B)
  (h:∀x∈af P,
    ∑b:b9 V,wt w.κ b*cp.cZ B (dq (af P) a b r (a5 x))≤1/200):
  vV w:=by
 let p (b:b9 V) x:=dq (af P) a b r (a5 x)
 let F (b:b9 V):=∑x∈af P,cp.cZ B (p b x)
 let M:=((af P).card:ℝ)/200
 have hu:∑b,wt w.κ b*F b≤M:=by
  unfold F
  simp only[mul_sum]
  rw[sum_comm]
  refine(sum_le_sum h).trans_eq ?_
  rw[sum_const,nsmul_eq_mul]
  unfold M
  ring
 obtain⟨b,kH,hf⟩:=wG (wt w.κ) F M (vv w.κ) (j5 w.κ) hu
 obtain⟨k,hk,t,Y,hy,hh⟩:=cp.tf (af P) (fe (fk b)) B _ hb eo (p b)
  (fun x hx=>tq (af P) a b r (a5 x) hx) hf
 rw[←Fintype.card_coe,aC.card]at hy
 refine⟨k,hk,fk b,bA.length b,?_,t,Y,hy,hh⟩
 intro g hg
 obtain⟨j,_,rfl⟩:=List.mem_map.mp hg
 exact fun he=>kH.ne' (prod_eq_zero (mem_univ j) he)
lemma vW(h:dt S)(w:aW S R P):vV w:=by
 have dP:=ib h.b4 h.qJ
 have hn:0<(Fintype.card V:ℝ):=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.cd)
 have hh:=w.rX
 have hd:(Fintype.card V:ℝ)≤2*w.d:=by
  exact_mod_cast(show Fintype.card V≤2*w.d by omega)
 have bC:(Fintype.card V:ℝ)≤2*N P:=by linarith only[hd,(gm w).2.1]
 obtain⟨c⟩:=cp.r3 hn dP bC (Nat.cast_le.mpr (card_le_univ (af P)))
 exact kF w (aS w) c.ig c.r c.a5 c.bq (bA.cG w c)
lemma i5 (h : dt S) (ha : a ∈ aD S W) (hm : a ≠ 1)
  (tP:¬db S (30*W))(hk:dc (Fintype.card V)≤k)
  (hp:b8 p k)(hs:p.aK S W):
  ∃ b : ℕ, (b:ℝ) ≤ log (Fintype.card V)^2 ∧
   ∃H:List (Perm V),H.length=100000∧
    (∀g∈H,∃t∈aD S W,t*a*t⁻¹=g)∧
          ∃(r:Fin b→V) (Y:Finset V),49*Fintype.card V≤100*Y.card∧
           ∀y∈Y,∃j,(fe H).r (r j) y:=by
 let P:aa V 0:=⟨Fin.elim0,fun j=>Fin.elim0 j⟩
 obtain⟨w,hw⟩:=jU h ha hm tP hk hp hs P
 obtain⟨b,hb,H,hH,hg,r,Y,hy,hc⟩:=vW h w
 refine⟨b,hb,H,hH,?_,r,Y,by omega,hc⟩
 intro g h'
 obtain⟨t,ht,mh⟩:=fv (show(bk p a).w g≠0 by rw[←hw];exact hg g h')
 exact⟨t,hs t ht,mh⟩
end
end ag.al.jj
end
section
namespace ag.al.jj
open Equiv Finset Real br ai aq gF
open ao ao.aY ao.bd
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{W b q:ℕ}{S:Finset (Perm V)}{a:Perm V}
lemma gu(a:Perm V):a1 a=Fintype.card V-a.support.card:=by
 have he:univ.filter (fun x=>a x=x)=a.supportᶜ:=by
  ext x;simp[Perm.mem_support]
 rw[a1,he,card_compl]
lemma fB(g a:Perm V):a1 (g*a*g⁻¹)=a1 a:=by
 rw[gu,gu,dd]
def fw(S:Finset (Perm V))(W:ℕ):=
 (aD S (5*W)).filter (fun g=>(Fintype.card V:ℝ)^(1-qi)≤(a1 g:ℝ))
lemma pY(hs:∀g∈S,g⁻¹∈S)(ha:a∈aD S W)
  (hf:(Fintype.card V:ℝ)^(1-qi)≤(a1 a:ℝ))
  {g t:Perm V}(hg:g∈aD S W)(ht:t∈aD S W):
  g*(t*a*t⁻¹)*g⁻¹∈fw S W:=by
 refine mem_filter.mpr ⟨?_,?_⟩
 ·exact a7 (by omega:W+3*W+W≤5*W)
   (b7 (b7 hg (oz hs ha ht)) (fb hs hg))
 rw[fB,fB]
 exact hf
lemma kG(hs:∀g∈S,g⁻¹∈S)(tP:¬db S (30*W))
  (ha:a∈aD S W)(hf:(Fintype.card V:ℝ)^(1-qi)≤(a1 a:ℝ))
  (H:List (Perm V))(hH:∀g∈H,∃t∈aD S W,t*a*t⁻¹=g)
  (r:Fin b→V)(Y:Finset V)(hy:49*Fintype.card V≤100*Y.card)
  (hc:∀y∈Y,∃j,(fe H).r (r j) y):
  (aD S W).card≤Fintype.card V^b*(fw S W).card^H.length:=by
 have qv (g:↥(aD S W)) (h:Perm V) (hh:h∈H):
   g.val*h*g.val⁻¹∈fw S W:=by
  obtain⟨t,ht,rfl⟩:=hH h hh
  exact pY hs ha hf g.property ht
 let o8:↥(aD S W)→(Fin b→V)×(Fin H.length→↥(fw S W)):=
  fun g=>(fun i=>g.val (r i),fun j=>
   ⟨g.val*(H.get j)*g.val⁻¹,qv g _ (H.get_mem j)⟩)
 have hn:¬db S (12*W):=by
  rintro⟨z,hz,rz,he⟩
  exact tP ⟨z,a7 (by omega) hz,rz,he⟩
 have hi:Function.Injective o8:=by
  intro g g' h
  refine Subtype.ext (vk.oY hs hn hy hc
   (a7 (by omega) g.property) (a7 (by omega) g'.property) ?_ ?_)
  ·exact fun i=>congrArg (fun t=>t.1 i) h
  intro v hv
  obtain⟨i,rfl⟩:=List.mem_iff_get.mp hv
  exact congrArg (fun t=>(t.2 i).val) h
 simpa only[Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
  using Fintype.card_le_of_injective o8 hi
lemma sX(h:dt S)(hB:0<(fw S W).card)
  (hq:q=100000)(hb:(b:ℝ)≤ax S W/2)
  (hc:(aD S W).card≤Fintype.card V^b*(fw S W).card^q):
  (Fintype.card V:ℝ)^(ax S W/200000)≤(fw S W).card:=by
 let n:=Fintype.card V
 have hn:0<(n:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.cd)
 have hl:0<log n:=h.b4
 have hp:=Nat.cast_pos (α:=ℝ) |>.mpr hB
 have ha:0<((aD S W).card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr ⟨_,bU S W⟩)
 have hh:=log_le_log ha (Nat.cast_le.mpr hc)
 rw[Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
  log_pow,log_pow,hq,Nat.cast_ofNat]at hh
 have he:log (aD S W).card=ax S W*log n:=
  (div_mul_cancel₀ _ hl.ne').symm
 rw[he]at hh
 apply(log_le_log_iff (rpow_pos_of_pos hn _) hp).mp
 rw[Real.log_rpow hn]
 change ax S W*log n≤(b:ℝ)*log n+_ at hh
 linarith only[hh,mul_le_mul_of_nonneg_right hb hl.le]
end
end ag.al.jj
end
section
namespace ag.al
open Equiv Finset Real br ai aq aH ao ao.bd
open jj
noncomputable section
variable{V:Type}[Fintype V][DecidableEq V]{U W k:ℕ}{S:Finset (Perm V)}
lemma tU(h:nT S U)(hw:U≤W)(hm:uJ S W)
  (hk:dc (Fintype.card V)≤k)(he:dg S W k)
  (hs:¬db S (30*W)):mQ S W:=by
 obtain⟨a,ha,dn,hf⟩:=hm
 obtain⟨p,hp,uu⟩:=he
 obtain⟨b,hb,H,hH,yk,r,Y,hy,hc⟩:=i5 h.d1 ha dn hs hk uu hp
 have hB:0<(fw S W).card:=
  card_pos.mpr ⟨a,mem_filter.mpr ⟨a7 (by omega) ha,hf⟩⟩
 have hl:=h.si.trans (jS S h.d1.a8 hw)
 have kH:(b:ℝ)≤ax S W/2:=by
  have hh:=hb.trans (l2 h.d1.a8).2
  linarith only[hh,hl,Nat.cast_nonneg (α:=ℝ) b]
 have hh:=kG h.d1.symm hs ha hf H yk r Y hy hc
 exact⟨fw S W,filter_subset _ _,sX h.d1 hB hH kH hh,
  fun _ hx=>(mem_filter.mp hx).2⟩
end
end ag.al
end
section
namespace ag.al
open Equiv Finset Real ai ak br aj
noncomputable section
open aq aH ao ao.bd
lemma sY:∃mL:ℕ,sB mL:=by
 obtain⟨mL,bG⟩:=exists_nat_gt (Real.exp (10^240))
 refine⟨mL,?_⟩
 intro V _ _ S U W k hn h hu hm hk kI ht he hg hs
 have hL:(10:ℝ)^240≤log (Fintype.card V):=by
  rw[←Real.log_exp ((10:ℝ)^240)]
  exact Real.log_le_log (Real.exp_pos _) (bG.le.trans (Nat.cast_le.mpr hn))
 exact wZ h.d1 hL hk kI ht he hs
  (tU h hu hm hk he hs) (cC.vU h hu hk kI ht he hs hg)
end
end ag.al
end
end
end ab
end
open Finset Real Equiv ab ab.aq ab.ao.bd
 ab.ag in
theorem OMA.solution:
    OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3_H4_R1.H2:=by
  obtain⟨mL,hv⟩:=al.sY
  refine⟨mL+⌈exp (exp 100000)⌉₊+50, ?_⟩
  intro V _ _ S U W k n m b E hC hU xr hs h9 wB hl w8 hk ht hE hg tP hF
  have h0:exp (exp 100000)≤Fintype.card V:=
    Nat.ceil_le.mp (le_trans (by omega) hC)
  have h:=Br.sn h0 hU hs h9 wB hl
  have hf:=h.d1
  have hW:(1:ℝ)≤W:=by exact_mod_cast hU.trans xr
  have mh:=(Br.su hf.b4).mpr ht
  obtain⟨r,hr,oC,hx⟩:=hv S U W k (le_trans (by omega) hC) h xr ((Br.ss _ _).mpr hF)
    w8 hk mh ((Br.lO _ _ _).mpr hE) (by simpa only[Br.dK]using hg) (Br.q7 tP)
  have xt:1≤r:=by linarith only[hr]
  have hc:(⌈r^40⌉₊:ℝ)≤(r/2)^(mL+⌈exp (exp 100000)⌉₊+50):=by
    have h1:(⌈r^40⌉₊:ℝ)≤2*r^40:=
      (Nat.ceil_lt_add_one (by positivity:0≤r^40)).le.trans
        (by linarith only[one_le_pow₀ xt (n:=40)])
    have h2:(2:ℝ)^51≤r^10:=
      (by norm_num:(2:ℝ)^51≤(10^20)^10).trans (pow_le_pow_left₀ (by norm_num) hr 10)
    have h3:2*r^40≤(r/2)^50:=by
      rw[div_pow,le_div_iff₀ (by norm_num),show r^50=r^40*r^10 from pow_add r 40 10,
        show 2*r^40*2^50=r^40*2^51 by ring]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    exact h1.trans (h3.trans (pow_le_pow_right₀ (by linarith only[hr]) (by omega)))
  have hZ:W≤⌈r^40⌉₊*W:=
    Nat.le_mul_of_pos_left _ (Nat.ceil_pos.mpr (by positivity))
  have ha:0≤ax S W:=by
    unfold aq.ax
    exact div_nonneg (log_natCast_nonneg _) hf.b4.le
  refine⟨r/2,by linarith only[hr],⌈r^40⌉₊*W, ?_⟩
  have xu:((⌈r^40⌉₊*W:ℕ):ℝ)≤(r/2)^(mL+⌈exp (exp 100000)⌉₊+50)*W:=by
    rw[Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg W)
  rcases k8 hf ha hr with vX | ⟨V',hV,xv,he⟩
  · refine ⟨k, hZ, xu, Or.inl ?_⟩
    have h1:=(Br.iq hf.b4).mp vX
    rw[aq.ax,mul_assoc,div_mul_cancel₀ _ hf.b4.ne',Br.dK]at h1
    exact(mul_le_mul_of_nonneg_right (by linarith only[xt]) (log_natCast_nonneg _)).trans h1
  obtain⟨σ,d,jk,tD,hd,hb⟩:=hx V' hV xv he
  obtain⟨_,yl,ym,_⟩:=iB hf.a8 (le_trans (by decide) hf.cd) hr
    (kt hf.a8 hr oC).1 ((eu hf).trans w8) hk
  exact⟨⌊r*k⌋₊,hZ,xu,Or.inr ⟨ym,yl,(Br.lO _ _ _).mp
    (rf hf hr oC w8 hk xv jk tD hd hb)⟩⟩

