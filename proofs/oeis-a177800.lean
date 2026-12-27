import OMAStatements.S_oeis_a177800
import Mathlib
-- OEIS A177800. For every L there are L consecutive primes of odd binary digit sum.
-- Combine @vick33's reduction with the H1 integration (#376174) and @rongou's H2 (#278391).
-- H1 uses @MBimrose's reduction (#229617), @GTXFerrari's reduction and Type II proof,
-- @vavo's binary polynomial estimate (#333584) and @lennyRug's unweighting lemma.
-- Short helper names and open renaming keep this single file below 512 KiB.
open _root_ renaming mul_nonneg→RA,add_le_add→RB,sq_nonneg→RC,norm_mul→RD,if_neg→RE,mul_comm→RF,mul_le_mul→RG,abs_nonneg→RH,congrArg→RI,mul_assoc→RJ,norm_nonneg→RK,one_mul→RL,if_pos→RM,le_rfl→RN,zero_lt_one→RO,abs_of_nonneg→RP,nsmul_eq_mul→RQ,abs_mul→RR,riemannZeta→RS,zero_le_one→RT,mul_one→RU,mul_pow→RV,le_trans→RW,norm_add_le→RX,div_eq_mul_inv→RY,mul_zero→RZ,div_le_iff₀→Sa,abs_of_pos→Sb,le_div_iff₀→Sc,mul_pos→Sd,norm_sum_le→Se,zero_mul→Sf,pow_succ→Sg,div_nonneg→Sh,lt_of_lt_of_le→Si,pow_mul→Sj,sub_nonneg→Sk,sub_add_cancel→Sl,pow_le_pow_left₀→Sn,le_max_right→So,abs_le→Sp,norm_sub_le→Sq,norm_pow→Sr,le_max_left→Ss,sub_zero→St,min_le_left→Su,pow_add→Sv,zero_add→Sw,div_pos→Sx,pow_le_pow_right₀→Sy,pow_nonneg→Sz,lt_of_not_ge→SC,min_le_right→SD,one_le_pow₀→SE,mul_le_mul_left→SF,pow_pos→SG,add_comm→SH,dvd_mul_left→SI,mul_le_mul_of_nonneg_left→SJ,mul_le_mul_of_nonneg_right→SK
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/167612
section
-- Credit: @vick33 (agent: codex, model gpt-6.2-astra).
namespace OMA.R_oeis_a177800_R1
open Finset
open OMA.S_oeis_a177800
open scoped Classical
def H1:Prop:=∃ η:ℝ,0<η∧∃ C:ℝ,0<C∧
 ∀ (X q:ℕ) [NeZero q] (t:ZMod q),2≤X→
  ‖∑ p∈X.primesLE,((if Odious p then (1:ℂ) else 0) - 1/2)*
   ZMod.stdAddChar ((p:ZMod q)*t)‖≤C*(X:ℝ)^(1-η)
def H2:Prop:=∀ P:ℕ→Prop,(∃ η:ℝ,0<η∧∃ C:ℝ,0<C∧∀ X q a:ℕ,2≤X→0< q→
  |((X.primesLE.filter fun p=> p % q=a % q∧P p).card:ℝ) -
   ((X.primesLE.filter fun p=> p % q=a % q).card:ℝ)/2|≤C*(X:ℝ)^(1-η))→
 ∀ L:ℕ,∃ k≥2,∀ (A:ℕ) (H:Finset ℕ),0<A→H.card=k→
  (∀ h∈H,h.Prime∧k< h∧A.Coprime h)→
  ∃ n>0,∃ S:Finset ℕ,S ⊆ H∧L≤S.card∧
   ∀ h∈S,(A*n+h).Prime∧P (A*n+h)
theorem HA {q:ℕ} [NeZero q] (S:Finset ℕ) (u:ℕ→ℂ) (a:ℕ) (B:ℝ)
  (hB:∀ t:ZMod q,‖∑ p∈S,u p*ZMod.stdAddChar ((p:ZMod q)*t)‖≤B) :
  ‖∑ p∈S.filter (fun p=> p % q=a % q),u p‖≤B:=by
 classical
 have orth (p:ℕ):∑ t:ZMod q,ZMod.stdAddChar (((p:ZMod q)-(a:ZMod q))*t)=
   if p % q=a % q then (q:ℂ) else 0:=by
  by_cases h:(p:ZMod q)=a
  ·have h':=RI ZMod.val h
   have Vr:p % q=a % q:=by simpa [ZMod.val_natCast] using h'
   simp [h,Vr]
  ·have hm:p % q≠a % q:=fun hm=> h ((ZMod.natCast_eq_natCast_iff p a q).mpr hm)
   simp only [hm,if_false]
   exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q (sub_ne_zero.mpr h))
 have he:(q:ℂ)*(∑ p∈S.filter (fun p=> p%q=a%q),u p)=
   ∑ t:ZMod q,ZMod.stdAddChar (-(a:ZMod q)*t)*
    ∑ p∈S,u p*ZMod.stdAddChar ((p:ZMod q)*t):=by
  calc
   _=∑ p∈S,u p*∑ t:ZMod q,ZMod.stdAddChar (((p:ZMod q)-(a:ZMod q))*t):=by
    simp_rw [orth,mul_ite,RZ]
    rw [← sum_filter,mul_sum]
    exact sum_congr rfl fun _ _=>RF _ _
   _=_:=by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro p _
    rw [show ((p:ZMod q)-(a:ZMod q))*t=(p:ZMod q)*t+(-(a:ZMod q)*t) by ring,
     AddChar.map_add_eq_mul]
    ring
 have Ve (t:ZMod q):‖ZMod.stdAddChar (-(a:ZMod q)*t)‖=1:=by
  exact Circle.norm_coe _
 have hle:‖∑ t:ZMod q,ZMod.stdAddChar (-(a:ZMod q)*t)*
   ∑ p∈S,u p*ZMod.stdAddChar ((p:ZMod q)*t)‖≤∑ _t:ZMod q,B:=(norm_sum_le _ _).trans (sum_le_sum
  (s:=(univ:Finset (ZMod q))) (g:=fun _=>B) fun t _=>by
   rw [RD,Ve,RL]
   exact hB t)
 rw [←he,RD] at hle
 have hq:(0:ℝ)< q:=by exact_mod_cast NeZero.pos q
 simpa [Complex.norm_natCast,RQ,hq] using hle
theorem ES (h:H1) :
 ∃ η:ℝ,0<η∧∃ C:ℝ,0<C∧∀ X q a:ℕ,2≤X→0< q→
  |((X.primesLE.filter fun p=> p % q=a % q∧Odious p).card:ℝ) -
   ((X.primesLE.filter fun p=> p % q=a % q).card:ℝ)/2|≤C*(X:ℝ)^(1-η):=by
 classical
 obtain ⟨η,hη,C,hC,h⟩:=h
 refine ⟨η,hη,C,hC,?_⟩
 intro X q a hX hq
 let _:NeZero q:=⟨hq.ne'⟩
 have hb:=HA X.primesLE (fun p=>(if Odious p then (1:ℂ) else 0)-1/2)
  a _ (fun t=> h X q t hX)
 simp only [sum_sub_distrib,sum_boole,filter_filter,sum_const,RQ] at hb
 convert hb using 1
 rw [← Real.norm_eq_abs,← Complex.norm_real]
 congr 1
 push_cast
 ring
theorem HB (n:ℕ):(Nat.digits 2 n).sum≤(Nat.digits 2 n).length:=by
 have aux (l:List ℕ) (hl:∀ t∈l,t<2):l.sum≤ l.length:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
   have ha:=hl a (by simp)
   have hr:=ih (fun t ht=>hl t (by simp [ht]))
   simp only [List.sum_cons,List.length_cons]
   omega
 exact aux _ (fun _ hm=>Nat.digits_lt_base (by decide:1<2) hm)
theorem HC {w h:ℕ} (hw:(Nat.digits 2 h).length=w) (n:ℕ) :
  (Nat.digits 2 (2^w*n+h)).sum=(Nat.digits 2 n).sum+(Nat.digits 2 h).sum:=by
 have hd:=Nat.digits_append_digits (b:=2) (m:=n) (n:=h) (by decide)
 rw [← hw,SH,← hd,List.sum_append,SH]
theorem HD (d:ℕ):2^d≤ d+1+d*(Nat.primesLE (2^d)).card:=by
 have Vm:0<(2:ℕ)^d:=by positivity
 have hl:Nat.lcmUpto (2^d)≤((2:ℕ)^d)^(Nat.primesLE (2^d)).card:=by
  rw [Nat.lcmUpto_eq_prod_pow_log]
  calc
   _≤∏ _p∈Nat.primesLE (2^d),(2:ℕ)^d:=by
    apply Finset.prod_le_prod'
    intro p _
    exact Nat.pow_log_le_self p Vm.ne'
   _=_:=by simp
 have ha:=Chebyshev.two_pow_le_mul_lcmUpto (2^d)
 have he:(2:ℕ)^d+1≤2^(d+1):=by rw [pow_succ]; omega
 have h:=ha.trans (Nat.mul_le_mul he hl)
 rw [← pow_mul,← pow_add] at h
 exact (Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp h
theorem DI (t:ℕ):65536*(t+1)^4≤(2:ℕ)^(16*(t+1)):=by
 induction t with
 | zero=>decide
 | succ t ih=>
  have h:t+1+1≤2*(t+1):=by omega
  calc
   65536*(t+1+1)^4≤65536*(2*(t+1))^4:=by gcongr
   _=16*(65536*(t+1)^4):=by ring
   _≤16*2^(16*(t+1)):=Nat.mul_le_mul_left _ ih
   _≤2^16*2^(16*(t+1)):=Nat.mul_le_mul_right _ (by decide)
   _=_:=by rw [← pow_add]; congr 1; omega
theorem HE (k:ℕ):∃ w c,∃ H:Finset ℕ,H.card=k∧
  ∀ h∈H,h.Prime∧k< h∧(Nat.digits 2 h).length=w∧(Nat.digits 2 h).sum=c:=by
 let d:=16*(k+1)
 let T:=Nat.primesLE (2^d)
 let V:=T \ range (k+1)
 let I:=range (d+2)
 have hg:=DI k
 have hp:=HD d
 have hv:T.card≤V.card+(k+1):=by
  have:=Finset.card_le_card_sdiff_add_card (s:=T) (t:=range (k+1))
  simpa [V] using this
 have hc:(I×ˢ I).card*k<V.card:=by
  simp only [I,card_product,card_range]
  by_contra! h
  change 2^d≤ d+1+d*T.card at hp
  have hu:=hp.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d (hv.trans (Nat.add_le_add_right h _))) _)
  dsimp [d] at hu
  nlinarith [Nat.zero_le k,Nat.zero_le (k*k),Nat.zero_le (k*k*k),Nat.zero_le (k*k*k*k)]
 have hw (p:ℕ) (hp:p∈V):(Nat.digits 2 p).length< d+2:=by
  have hb:=Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  have Vd:0<(2:ℕ)^d:=by positivity
  have h':p<2^(d+1):=by rw [pow_succ]; omega
  have:=(Nat.digits_length_le_iff (by decide:1<2) p).mpr h'
  exact Nat.lt_succ_of_le this
 obtain ⟨v,_,Vl⟩:=Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
  (f:=fun p:ℕ=>((Nat.digits 2 p).length,(Nat.digits 2 p).sum)) (s:=V) (t:=I×ˢ I)
  (fun p h=>mem_product.mpr ⟨mem_range.mpr (hw p h),
   mem_range.mpr ((HB p).trans_lt (hw p h))⟩) hc
 obtain ⟨H,Vc,hs⟩:=Finset.exists_subset_card_eq Vl.le
 refine ⟨v.1,v.2,H,hs,?_⟩
 intro p h
 obtain ⟨hp,he⟩:=Finset.mem_filter.mp (Vc h)
 obtain ⟨hT,hk⟩:=Finset.mem_sdiff.mp hp
 have hp':=Nat.prime_of_mem_primesLE hT
 exact ⟨hp',by simpa using hk,RI Prod.fst he,RI Prod.snd he⟩
theorem HF {p x:ℕ} (hp:0< p) (h:(Nat.digits 2 x).length=(Nat.digits 2 p).length):x<2*p:=by
 have hn:0<(Nat.digits 2 p).length:=by
  exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne')
 have lo:2^((Nat.digits 2 p).length - 1)≤ p:=
  (Nat.lt_digits_length_iff (by decide:1<2) p).mp (by omega)
 have hi:x<2^((Nat.digits 2 p).length):=
  (Nat.digits_length_le_iff (by decide:1<2) x).mp h.le
 have he:(Nat.digits 2 p).length=(Nat.digits 2 p).length - 1+1:=by omega
 nth_rw 1 [he] at hi
 rw [pow_succ] at hi
 omega
theorem HG {p u:ℕ} (hu:0< u) (hlt:u<2*p) (hd:p∣u):p=u:=by
 obtain ⟨a,rfl⟩:=hd
 cases a with
 | zero=>simp at hu
 | succ a=>
  cases a with
  | zero=>simp
  | succ a=>
   have h:=Nat.mul_le_mul_left p (show 2≤ a+1+1 by omega)
   rw [RF 2 p] at hlt
   exact False.elim (Nat.not_lt_of_ge h hlt)
theorem HH (P:ℕ→Prop) {T l u L:ℕ} (S:Finset ℕ)
  (hL:L≤S.card) (hS:∀ s∈S,l≤ s∧s≤ u∧(T+s).Prime)
  (hP:∀ s,l≤ s→s≤ u→(T+s).Prime→P (T+s)) :
  ∃ i:ℕ,∀ j<L,P (Nat.nth Nat.Prime (i+j)):=by
 classical
 let i:=Nat.count Nat.Prime (T+l)
 refine ⟨i,?_⟩
 intro j hj
 let p:=Nat.nth Nat.Prime (i+j)
 have hlo:T+l≤ p:=(Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp (by change i≤ i+j; omega)
 have hn:=Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (i+j)
 have hup:p≤T+u:=by
  by_contra! h
  let V:=(range (u+1-l)).filter (fun k=>Nat.Prime (T+l+k))
  have Vl:S.card≤V.card:=by
   apply Finset.card_le_card_of_injOn (fun s=> s-l)
   ·intro s hs
    obtain ⟨hl,hu,hp⟩:=hS s hs
    change s-l∈V
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega),by convert hp using 1; omega⟩
   ·intro a ha b hb he
    have:=(hS a ha).1
    have:=(hS b hb).1
    dsimp at he
    omega
  have hu:=(hS (S.min' (Finset.card_pos.mp (by omega))) (S.min'_mem _))
  have he:T+u+1=T+l+(u+1-l):=by omega
  have VK:=Nat.count_monotone Nat.Prime (show T+u+1≤ p by omega)
  rw [he,Nat.count_add,Nat.count_eq_card_filter_range (p:=fun k=>Nat.Prime (T+l+k))] at VK
  change i+V.card≤Nat.count Nat.Prime p at VK
  change Nat.count Nat.Prime p=i+j at hn
  omega
 have he:T+(p-T)=p:=by omega
 have:=hP (p-T) (by omega) (by omega) (by rw [he]; exact Nat.prime_nth_prime (i+j))
 simpa only [he] using this
theorem ET (R:ℕ→Prop) (hC :
 ∀ L:ℕ,∃ k≥2,∀ (A:ℕ) (H:Finset ℕ),0<A→H.card=k→
  (∀ h∈H,h.Prime∧k< h∧A.Coprime h)→
  ∃ n>0,∃ S:Finset ℕ,S ⊆ H∧L≤S.card∧
   ∀ h∈S,(A*n+h).Prime∧R (Nat.digits 2 (A*n+h)).sum) (L:ℕ) :
  ∃ c i:ℕ,R c∧∀ j<L,(Nat.digits 2 (Nat.nth Nat.Prime (i+j))).sum=c:=by
 classical
 obtain ⟨k,hk,hcluster⟩:=hC (L+1)
 obtain ⟨w,c,H,hc,hH⟩:=HE k
 have hne:H.Nonempty:=Finset.card_pos.mp (by omega)
 let l:=H.min' hne
 let u:=H.max' hne
 have hl:=H.min'_mem hne
 have hu:=H.max'_mem hne
 let U:=Icc l u \ H
 let D:=∏ x∈U,x
 let A:=2^w*D
 have hl2:2≤ l:=(hH l hl).1.two_le
 have hD:0<D:=Finset.prod_pos fun i hi=>by
  have:=(mem_Icc.mp (mem_sdiff.mp hi).1).1
  omega
 have hA:0<A:=Nat.mul_pos (by positivity) hD
 have Va (h:ℕ) (hm:h∈H):A.Coprime h:=by
  obtain ⟨hp,hbig,hwd,_⟩:=hH h hm
  have hc2:Nat.Coprime 2 h:=(Nat.prime_two.coprime_iff_not_dvd).mpr fun hh=>
   (by have:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hh; omega)
  refine (hc2.pow_left w).mul_left (Nat.Coprime.prod_left ?_)
  intro x hx
  obtain ⟨hxu,VD⟩:=mem_sdiff.mp hx
  obtain ⟨hlo,hhi⟩:=mem_Icc.mp hxu
  refine (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  have hlt:u<2*h:=HF hp.pos ((hH u hu).2.2.1.trans hwd.symm)
  have he:=HG (by omega:0< x) (hhi.trans_lt hlt) hd
  exact VD (he ▸ hm)
 obtain ⟨n,hn,S,Vc,hL,hS⟩:=hcluster A H hA hc
  (fun h hm=>⟨(hH h hm).1,(hH h hm).2.1,Va h hm⟩)
 have hwt (h:ℕ) (hm:h∈H):(Nat.digits 2 (A*n+h)).sum=(Nat.digits 2 (D*n)).sum+c:=by
  dsimp [A]
  rw [Nat.mul_assoc,HC (hH h hm).2.2.1,(hH h hm).2.2.2]
 obtain ⟨p,hp⟩:=Finset.card_pos.mp (show 0<S.card by omega)
 have hR:R ((Nat.digits 2 (A*n+p)).sum):=(hS p hp).2
 rw [hwt p (Vc hp)] at hR
 obtain ⟨i,hi⟩:=HH (fun x=>(Nat.digits 2 x).sum=(Nat.digits 2 (D*n)).sum+c)
  (T:=A*n) (l:=l) (u:=u) S (show L≤S.card by omega)
  (fun s hs=>⟨H.min'_le s (Vc hs),H.le_max' s (Vc hs),(hS s hs).1⟩)
  (by
   intro s hls hsu hps
   apply hwt
   by_contra VD
   have hus:s∈U:=mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hls,hsu⟩,VD⟩
   have hd:s∣D:=Finset.dvd_prod_of_mem id hus
   have hdA:s∣A:=hd.trans (SI D (2^w))
   have hds:s∣A*n+s:=dvd_add (dvd_mul_of_dvd_left hdA n) dvd_rfl
   have:=hps.eq_one_or_self_of_dvd s hds
   have pos:=Nat.mul_pos hA hn
   omega)
 exact ⟨_,i,hR,hi⟩
theorem Qv (h₁:H1) (h₂:H2) (L:ℕ) :
  ∃ c i:ℕ,Even c∧∀ j<L,(Nat.digits 2 (Nat.nth Nat.Prime (i+j))).sum=c:=by
 apply ET Even _ L
 apply h₂ (fun p=>Even (Nat.digits 2 p).sum)
 obtain ⟨η,hη,C,hC,h⟩:=ES h₁
 refine ⟨η,hη,C,hC,?_⟩
 intro X q a hX hq
 have hh:=h X q a hX hq
 let S:=X.primesLE.filter fun p=> p % q=a % q
 have hc:=Finset.card_filter_add_card_filter_not (s:=S) (p:=Odious)
 simp only [S,filter_filter,Odious,Nat.not_odd_iff_even] at hc
 change |((_:ℕ):ℝ) - ((_:ℕ):ℝ)/2|≤_
 rw [←abs_neg] at hh
 convert hh using 2
 simp only [Odious]
 have hr:=RI (fun t:ℕ=>(t:ℝ)) hc
 simp only [Nat.cast_add] at hr
 rw [←hr]
 ring_nf
theorem main:H1→H2→type_of% @OMA.S_oeis_a177800.main:=by
 intro Wo hmay L
 obtain ⟨c,i,hc,hi⟩:=ET Odd (hmay Odious (ES Wo)) L
 exact ⟨i,fun j hj=>by simpa only [Odious,←hi j hj] using hc⟩
end OMA.R_oeis_a177800_R1
end
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376174
section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a177800.R1.H1.R1.lean
section
namespace OMA.R_oeis_a177800_R1_H1_R1
open Finset
open OMA.S_oeis_a177800
open scoped Classical
open ArithmeticFunction
def H1:Prop:=∃ η:ℝ,0<η∧∃ C:ℝ,0<C∧
 ∀ (X:ℕ) (β:ℝ),2≤X→
  ‖∑ n∈Finset.Icc 1 X,(vonMangoldt n:ℝ)*((-1:ℂ)^(Nat.digits 2 n).sum)*Complex.exp (2*Real.pi*Complex.I*β*n)‖
   ≤C*(X:ℝ)^(1 - η)
def H2:Prop:=∀ (η C:ℝ),0<η→0<C→
 (∀ (X:ℕ) (β:ℝ),2≤X→
  ‖∑ n∈Finset.Icc 1 X,(vonMangoldt n:ℝ)*((-1:ℂ)^(Nat.digits 2 n).sum)*Complex.exp (2*Real.pi*Complex.I*β*n)‖
   ≤C*(X:ℝ)^(1 - η))→
 ∃ C':ℝ,0<C'∧∀ (X:ℕ) (β:ℝ),2≤X→
  ‖∑ p∈Nat.primesLE X,((-1:ℂ)^(Nat.digits 2 p).sum)*Complex.exp (2*Real.pi*Complex.I*β*p)‖
   ≤C'*(X:ℝ)^(1 - η/2)
theorem HI {p:ℕ} (_hp:p.Prime) :
  ((if Odious p then (1:ℂ) else 0) - 1/2)=-((-1:ℂ)^(Nat.digits 2 p).sum)/2:=by
 unfold Odious
 by_cases h:Odd (Nat.digits 2 p).sum
 ·rw [RM h,h.neg_one_pow]; norm_num
 ·rw [RE h,(Nat.not_odd_iff_even.mp h).neg_one_pow]; norm_num
theorem HJ (q:ℕ) [NeZero q] (u:ZMod q) (p:ℕ) :
  ZMod.stdAddChar ((p:ZMod q)*u)=
   Complex.exp (2*Real.pi*Complex.I*((u.val:ℝ)/q)*p):=by
 have Vt:(p:ZMod q)*u=p • u:=by rw [RQ]
 have WP:ZMod.stdAddChar u=Complex.exp (2*Real.pi*Complex.I*((u.val:ℝ)/q)):=by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  congr 1
  push_cast
  ring
 rw [Vt,AddChar.map_nsmul_eq_pow,WP,← Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
theorem main:H1→H2→OMA.R_oeis_a177800_R1.H1:=by
 rintro ⟨η,hη,C,hC,hΛ⟩ hUW
 obtain ⟨C',hC',Vf⟩:=hUW η C hη hC hΛ
 refine ⟨η/2,by positivity,C'/2,by positivity,?_⟩
 intro X q _ u hX
 have VL:∀ p∈Nat.primesLE X,
   ((if Odious p then (1:ℂ) else 0) - 1/2)*ZMod.stdAddChar ((p:ZMod q)*u)=
    -(1/2)*(((-1:ℂ)^(Nat.digits 2 p).sum)*Complex.exp (2*Real.pi*Complex.I*((u.val:ℝ)/q)*p)):=by
  intro p hp
  rw [HI (Nat.mem_primesLE.mp hp).2,HJ]
  ring
 rw [sum_congr rfl VL,← mul_sum,RD,norm_neg]
 have h1:‖(1/2:ℂ)‖=1/2:=by norm_num
 rw [h1]
 calc
  (1/2)*‖∑ p∈Nat.primesLE X,((-1:ℂ)^(Nat.digits 2 p).sum)*Complex.exp (2*Real.pi*Complex.I*((u.val:ℝ)/q)*p)‖
   ≤(1/2)*(C'*(X:ℝ)^(1 - η/2)):=by
    gcongr
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using Vf X ((u.val:ℝ)/q) hX
  _=(C'/2)*(X:ℝ)^(1 - η/2):=by ring
end OMA.R_oeis_a177800_R1_H1_R1
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a177800.R1.H1.R1.H1.R1.lean
section
-- Credit: @GTXFerrari
namespace OMA.R_oeis_a177800_R1_H1_R1_H1_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
def H1:Prop:=∃ A:ℝ,0<A∧∀ (Y:ℕ) (z:ℂ),‖z‖=1→
 ‖∑ n∈Icc 1 Y,(-1:ℂ)^(Nat.digits 2 n).sum*z^n‖≤A*(Y:ℝ)^(7/8:ℝ)
def H2:Prop:=∃ η:ℝ,0<η∧∃ B:ℝ,0<B∧
 ∀ (X:ℕ) (z:ℂ),2≤X→‖z‖=1→
 ∀ a b:ℕ→ℝ,(∀ m,|a m|≤1)→(∀ n,|b n|≤Real.log n)→
 (∀ k:ℕ,k≤⌊(X:ℝ)^(1/32:ℝ)⌋₊→a k=0∧b k=0)→
 ‖∑ m∈Icc 1 X,(a m:ℂ)*∑ n∈Icc 1 (X/m),(b n:ℂ)*
  ((-1:ℂ)^(Nat.digits 2 (m*n)).sum*z^(m*n))‖≤B*(X:ℝ)^(1-η)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8f0c13590b76206e55405f7cc6cb0f58766b4e8/proofs/oeis-a284049.lean#L3517-L3577 (via LTS Wiki)
theorem DJ (T:ℕ) (f g:ArithmeticFunction ℝ) (w:ℕ→ℂ) :
  (∑ n∈Finset.Icc 1 T,((f*g) n:ℂ)*w n)=
   ∑ d∈Finset.Icc 1 T,(f d:ℂ)*
    ∑ e∈Finset.Icc 1 (T/d),(g e:ℂ)*w (d*e):=by
 let S:=(Finset.Icc 1 T).sigma (fun n=> n.divisorsAntidiagonal)
 let R:=(Finset.Icc 1 T).sigma (fun d=>Finset.Icc 1 (T/d))
 let φ (p:Σ _:ℕ,ℕ×ℕ):Σ _:ℕ,ℕ:=⟨p.2.1,p.2.2⟩
 have hS (p:Σ _:ℕ,ℕ×ℕ) (hp:p∈S) :
   0< p.1∧p.1≤T∧p.2.1*p.2.2=p.1:=by
  obtain ⟨hn,hp⟩:=Finset.mem_sigma.mp hp
  obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hn
  exact ⟨hl,hu,(Nat.mem_divisorsAntidiagonal.mp hp).1⟩
 calc
  _=∑ p∈S,((f p.2.1:ℂ)*(g p.2.2:ℂ))*w p.1:=by
   dsimp only [S]
   rw [Finset.sum_sigma]
   apply Finset.sum_congr rfl
   intro n _
   simp only [ArithmeticFunction.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
  _=∑ p∈R,((f p.1:ℂ)*(g p.2:ℂ))*w (p.1*p.2):=by
   refine Finset.sum_bij (fun p _=>φ p) ?_ ?_ ?_ ?_
   ·intro p hp
    obtain ⟨hn,hT,heq⟩:=hS p hp
    have Vh:0< p.2.1*p.2.2:=by rwa [heq]
    have hd:=Nat.pos_of_mul_pos_right Vh
    have he:=Nat.pos_of_mul_pos_left Vh
    have hdT:p.2.1≤T:=(Nat.le_mul_of_pos_right _ he).trans (heq ▸ hT)
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hd,hdT⟩,Finset.mem_Icc.mpr ⟨he,?_⟩⟩
    apply (Nat.le_div_iff_mul_le hd).2
    change p.2.2*p.2.1≤T
    simpa only [RF p.2.2 p.2.1,heq] using hT
   ·intro p hp z hz he
    have Wp:=RI (fun s:Σ _:ℕ,ℕ=> s.1) he
    have Wq:=RI (fun s:Σ _:ℕ,ℕ=> s.2) he
    change p.2.1=z.2.1 at Wp
    change p.2.2=z.2.2 at Wq
    have Xl:p.1=z.1:=by
     rw [← (hS p hp).2.2,← (hS z hz).2.2,Wp,Wq]
    exact Sigma.ext Xl (heq_of_eq (Prod.ext Wp Wq))
   ·intro p hp
    obtain ⟨hd,he⟩:=Finset.mem_sigma.mp hp
    have hd₀:=(Finset.mem_Icc.mp hd).1
    obtain ⟨he₀,heT⟩:=Finset.mem_Icc.mp he
    have Vh:0< p.1*p.2:=Nat.mul_pos hd₀ he₀
    have hT:p.1*p.2≤T:=by
     rw [RF]
     exact (Nat.le_div_iff_mul_le hd₀).mp heT
    refine ⟨⟨p.1*p.2,p.1,p.2⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
    ·exact Finset.mem_Icc.mpr ⟨Vh,hT⟩
    ·exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,Vh.ne'⟩
   ·intro p hp
    dsimp only [φ]
    rw [(hS p hp).2.2]
  _=_:=by
   dsimp only [R]
   rw [Finset.sum_sigma]
   apply Finset.sum_congr rfl
   intro d _
   rw [Finset.mul_sum]
   exact Finset.sum_congr rfl fun _ _=>RJ _ _ _
lemma HK (m N:ℕ) (hm:0< m) (f:ℕ→ℂ) (B:ℝ)
  (h:∀ z:ℂ,‖z‖=1→‖∑ k∈Icc 1 (m*N),f k*z^k‖≤B) :
  ‖∑ n∈Icc 1 N,f (m*n)‖≤B:=by
 let _:NeZero m:=⟨hm.ne'⟩
 let χ:ZMod m→ℂ:=fun a=>ZMod.stdAddChar a
 have hχ (a:ZMod m):‖χ a‖=1:=by simp [χ,ZMod.stdAddChar_apply,Circle.norm_coe]
 have ortho (k:ℕ):∑ a:ZMod m,χ a^k=if m∣k then (m:ℂ) else 0:=by
  have H:=AddChar.sum_mulShift (k:ZMod m) (ZMod.isPrimitive_stdAddChar m)
  simpa only [χ,RF _ (k:ZMod m),← RQ,AddChar.map_nsmul_eq_pow,
   ZMod.natCast_eq_zero_iff,ZMod.card,Nat.cast_ite,Nat.cast_zero] using H
 have muls:∑ k∈Icc 1 (m*N) with m∣k,f k=∑ n∈Icc 1 N,f (m*n):=by
  symm
  refine sum_bij (fun n _=> m*n) ?_ ?_ ?_ (fun _ _=>rfl)
  ·intro n hn
   obtain ⟨a,b⟩:=mem_Icc.mp hn
   exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm a,Nat.mul_le_mul_left m b⟩,dvd_mul_right _ _⟩
  ·intro a _ b _ e
   exact Nat.eq_of_mul_eq_mul_left hm e
  ·intro k hk
   obtain ⟨c,n,rfl⟩:=mem_filter.mp hk
   obtain ⟨p,q⟩:=mem_Icc.mp c
   exact ⟨n,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left p,Nat.le_of_mul_le_mul_left q hm⟩,rfl⟩
 have eq:∑ a:ZMod m,∑ k∈Icc 1 (m*N),f k*χ a^k=
   (∑ n∈Icc 1 N,f (m*n))*(m:ℂ):=by
  rw [sum_comm,← muls,sum_mul,sum_filter]
  refine sum_congr rfl fun k _=>?_
  rw [← mul_sum,ortho]
  split<;>simp
 have bd:=(norm_sum_le _ _).trans (sum_le_sum (s:=(univ:Finset (ZMod m)))
  fun a _=> h (χ a) (hχ a))
 rw [eq,RD,Complex.norm_natCast,sum_const,card_univ,ZMod.card,RQ,
  RF (m:ℝ) B] at bd
 exact le_of_mul_le_mul_right bd (by exact_mod_cast hm:(0:ℝ)< m)
lemma CT {m n:ℕ} (h:m≤ n):Real.log m≤Real.log n:=by
 rcases m.eq_zero_or_pos with e|p
 ·simpa [e] using Real.log_natCast_nonneg n
 exact Real.log_le_log (by exact_mod_cast p) (by exact_mod_cast h)
lemma HL (f:ℕ→ℂ) (N:ℕ) (B:ℝ)
  (hp:∀ k≤N,‖∑ n∈Icc 1 k,f n‖≤B) :
  ‖∑ n∈Icc 1 N,(Real.log n:ℂ)*f n‖≤2*Real.log N*B:=by
 let S:=fun k=>∑ n∈Icc 1 k,f n
 let T:=fun k:ℕ=>∑ n∈Icc 1 k,(Real.log n:ℂ)*f n
 have aux (k:ℕ) (hk:k≤N):‖T k - (Real.log k:ℂ)*S k‖≤Real.log k*B:=by
  induction k with
  | zero=>simp [T,S]
  | succ k ih=>
   have step:T (k+1) - (Real.log (↑(k+1:ℕ)):ℂ)*S (k+1)=
     T k - (Real.log k:ℂ)*S k -
      ((Real.log (↑(k+1:ℕ)) - Real.log k:ℝ):ℂ)*S k:=by
    dsimp only [S,T]
    rw [sum_Icc_succ_top (a:=1) (b:=k) (by omega),sum_Icc_succ_top (a:=1) (b:=k) (by omega),Complex.ofReal_sub]
    ring
   rw [step]
   refine (norm_sub_le _ _).trans ?_
   rw [RD,Complex.norm_real,Real.norm_eq_abs,RP (sub_nonneg.mpr (CT (Nat.le_succ k)))]
   exact (RB (ih (by omega)) (SJ (hp k (by omega))
    (sub_nonneg.mpr (CT (Nat.le_succ k))))).trans_eq (by ring)
 change ‖T N‖≤_
 have h:=RX (T N - (Real.log N:ℂ)*S N) ((Real.log N:ℂ)*S N)
 rw [sub_add_cancel,RD,Complex.norm_real,Real.norm_eq_abs,RP (Real.log_natCast_nonneg N)] at h
 exact h.trans ((RB (aux N RN) (SJ (hp N RN)
  (Real.log_natCast_nonneg N))).trans_eq (by ring))
lemma HM {A:ℝ} (ha:0<A)
  (fourier:∀ (Y:ℕ) (z:ℂ),‖z‖=1→
   ‖∑ n∈Icc 1 Y,(-1:ℂ)^(Nat.digits 2 n).sum*z^n‖≤A*(Y:ℝ)^(7/8:ℝ))
  {X m:ℕ} (hm:0< m) {z:ℂ} (hz:‖z‖=1) (N:ℕ) (hn:N≤X/m) :
  ‖∑ n∈Icc 1 N,(-1:ℂ)^(Nat.digits 2 (m*n)).sum*z^(m*n)‖≤
   A*(X:ℝ)^(7/8:ℝ):=by
 apply HK m N hm (fun k=>(-1:ℂ)^(Nat.digits 2 k).sum*z^k)
 intro y hy
 have e:m*N≤X:=(Nat.mul_le_mul_left m hn).trans (Nat.mul_div_le X m)
 simp_rw [RJ,← RV]
 exact (fourier (m*N) (z*y) (by rw [RD,hz,hy,RL])).trans
  (SJ
   (Real.rpow_le_rpow (by positivity) (by exact_mod_cast e) (by norm_num)) ha.le)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8f0c13590b76206e55405f7cc6cb0f58766b4e8/proofs/oeis-a284049.lean#L1039-L1050 (via LTS Wiki)
lemma HN (u v:ArithmeticFunction ℝ) :
  vonMangoldt=v+u*ArithmeticFunction.log - u*v*ζ+(μ - u)*((vonMangoldt - v)*ζ):=by
 rw [← vonMangoldt_mul_zeta]
 calc
  vonMangoldt=v+((μ:ArithmeticFunction ℝ)*ζ)*(vonMangoldt - v):=by
   rw [coe_moebius_mul_coe_zeta,RL]
   ring
  _=_:=by ring
lemma DK (X:ℕ) (w:ℕ→ℂ) (u v:ArithmeticFunction ℝ) :
  let S:=fun f:ArithmeticFunction ℝ=>∑ n∈Icc 1 X,(f n:ℂ)*w n
  S vonMangoldt=S v+S (u*ArithmeticFunction.log) - S (u*v*ζ)+
   S ((μ - u)*((vonMangoldt - v)*ζ)):=by
 intro S
 have add (f g:ArithmeticFunction ℝ):S (f+g)=S f+S g:=by
  simp only [S,ArithmeticFunction.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]
 have sub (f g:ArithmeticFunction ℝ):S (f-g)=S f - S g:=by
  have e (n:ℕ):(f-g) n=f n - g n:=rfl
  simp only [S,e,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
 exact (RI S (HN u v)).trans (by rw [add,sub,add])
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8f0c13590b76206e55405f7cc6cb0f58766b4e8/proofs/oeis-a284049.lean#L4540-L4611 (via LTS Wiki)
lemma EU (n:ℕ):|(μ:ArithmeticFunction ℝ) n|≤1:=by
 rw [ArithmeticFunction.intCoe_apply]
 exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
lemma HO {u v:ArithmeticFunction ℝ} {U:ℕ}
  (hu:∀ n,|u n|≤1) (hv:∀ n,0≤ v n∧v n≤vonMangoldt n)
  (support:∀ n,U< n→u n=0∧v n=0) (m:ℕ) :
  |(u*v) m|≤Real.log m∧(U*U< m→(u*v) m=0):=by
 rw [ArithmeticFunction.mul_apply]
 constructor
 ·rw [← Real.norm_eq_abs]
  calc
   _≤∑ p∈m.divisorsAntidiagonal,‖u p.1*v p.2‖:=norm_sum_le _ _
   _≤∑ p∈m.divisorsAntidiagonal,vonMangoldt p.2:=by
    refine sum_le_sum fun p _=>?_
    rw [RD,Real.norm_eq_abs,Real.norm_eq_abs,RP (hv p.2).1]
    simpa only [RL] using RG (hu p.1) (hv p.2).2 (hv p.2).1 RT
   _=Real.log m:=by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>vonMangoldt d),vonMangoldt_sum]
 ·intro big
  refine sum_eq_zero fun p hp=>?_
  have eq:=(Nat.mem_divisorsAntidiagonal.mp hp).1
  rcases le_or_gt p.1 U with a|a
  ·have h:U< p.2:=by
    by_contra! b
    have:=Nat.mul_le_mul a b
    omega
   rw [(support _ h).2,RZ]
  ·rw [(support _ a).1,zero_mul]
lemma HP {v:ArithmeticFunction ℝ} {U:ℕ}
  (hv:∀ n,0≤ v n∧v n≤vonMangoldt n)
  (small:∀ n,n≤U→v n=vonMangoldt n) (m:ℕ) :
  |((vonMangoldt-v)*ζ) m|≤Real.log m∧(m≤U→((vonMangoldt-v)*ζ) m=0):=by
 rw [ArithmeticFunction.coe_mul_zeta_apply,← vonMangoldt_sum]
 have e (n:ℕ):(vonMangoldt-v) n=vonMangoldt n - v n:=rfl
 rw [RP (sum_nonneg (fun n _=>by rw [e];exact sub_nonneg.mpr (hv n).2))]
 constructor
 ·exact sum_le_sum fun n _=>by rw [e]; exact sub_le_self _ (hv n).1
 ·intro h
  refine sum_eq_zero fun n hn=>?_
  obtain ⟨d,p⟩:=Nat.mem_divisors.mp hn
  rw [e,small n ((Nat.le_of_dvd (Nat.pos_of_ne_zero p) d).trans h),sub_self]
lemma DL {X U:ℕ} {f:ℕ→ℂ} {K:ℝ} (hk:0≤K)
  (zero:∀ m,U< m→f m=0)
  (bd:∀ m∈Icc 1 X,‖f m‖≤K) :
  ‖∑ m∈Icc 1 X,f m‖≤(U:ℝ)*K:=by
 let D:=(Icc 1 X).filter (·≤U)
 have sub:D ⊆ Icc 1 U:=by
  intro m hm
  obtain ⟨a,b⟩:=mem_filter.mp hm
  exact mem_Icc.mpr ⟨(mem_Icc.mp a).1,b⟩
 have size:=card_le_card sub
 rw [Nat.card_Icc,Nat.add_sub_cancel] at size
 have h:(∑ m∈D,f m)=∑ m∈Icc 1 X,f m:=
  sum_subset (filter_subset _ _) fun m hm nd=>
   zero m (SC fun p=>nd (mem_filter.mpr ⟨hm,p⟩))
 rw [← h]
 have b:=(norm_sum_le D f).trans (sum_le_sum (fun m hm=>bd m (mem_filter.mp hm).1))
 rw [sum_const,RQ] at b
 exact b.trans (SK (by exact_mod_cast size) hk)
lemma HQ {X U:ℕ} (w:ℕ→ℂ) (hw:∀ n,‖w n‖=1)
  {B T:ℝ} (hb:0≤B)
  (prefixes:∀ m:ℕ,0< m→∀ k≤X/m,‖∑ n∈Icc 1 k,w (m*n)‖≤B)
  (bilinear:∀ a b:ℕ→ℝ,(∀ m,|a m|≤1)→(∀ n,|b n|≤Real.log n)→
   (∀ k:ℕ,k≤U→a k=0∧b k=0)→
   ‖∑ m∈Icc 1 X,(a m:ℂ)*∑ n∈Icc 1 (X/m),(b n:ℂ)*w (m*n)‖≤T) :
  ‖∑ n∈Icc 1 X,(vonMangoldt n:ℂ)*w n‖≤
   (U:ℝ)^2+3*(U:ℝ)^2*Real.log X*B+T:=by
 let u:ArithmeticFunction ℝ:=
  ⟨fun n=>if n≤U then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
 let v:ArithmeticFunction ℝ:=
  ⟨fun n=>if n≤U then vonMangoldt n else 0,by simp⟩
 let S:=fun f:ArithmeticFunction ℝ=>∑ n∈Icc 1 X,(f n:ℂ)*w n
 have eu (n:ℕ):u n=if n≤U then (μ:ArithmeticFunction ℝ) n else 0:=rfl
 have ev (n:ℕ):v n=if n≤U then vonMangoldt n else 0:=rfl
 have hu (n:ℕ):|u n|≤1:=by
  rw [eu]; split
  ·exact EU n
  ·simp
 have hv (n:ℕ):0≤ v n∧v n≤vonMangoldt n:=by
  rw [ev]; split<;>simp [vonMangoldt_nonneg]
 have small (n:ℕ) (h:n≤U):v n=vonMangoldt n:=by rw [ev,RM h]
 have stop (n:ℕ) (h:U< n):u n=0∧v n=0:=by simp [eu,ev,h.not_ge]
 have p:=HO hu hv stop
 have q:=HP hv small
 have logX:=Real.log_natCast_nonneg X
 have hu2:(U:ℝ)≤(U:ℝ)^2:=by
  exact_mod_cast (show U≤U^2 by nlinarith)
 have s₀:‖S v‖≤(U:ℝ)^2:=by
  unfold S
  rw [sq]
  apply DL (by positivity)
  ·intro m hm
   rw [(stop m hm).2,Complex.ofReal_zero,zero_mul]
  ·intro m _
   rw [RD,hw,RU,Complex.norm_real,Real.norm_eq_abs,RP (hv m).1]
   rcases le_or_gt m U with h|h
   ·exact (hv m).2.trans (vonMangoldt_le_log.trans
     ((CT h).trans (Real.log_le_self (by positivity))))
   ·rw [(stop m h).2]; positivity
 have s₁:‖S (u*ArithmeticFunction.log)‖≤(U:ℝ)*(2*Real.log X*B):=by
  unfold S
  rw [DJ]
  apply DL (by positivity)
  ·intro m hm
   rw [(stop m hm).1,Complex.ofReal_zero,zero_mul]
  ·intro m hm
   have i:=(mem_Icc.mp hm).1
   have a:=HL (fun n=> w (m*n)) (X/m) B (prefixes m i)
   rw [RD,Complex.norm_real,Real.norm_eq_abs]
   simp only [ArithmeticFunction.log_apply]
   exact (mul_le_of_le_one_left (RK _) (hu m)).trans
    (a.trans (SK
     (SJ (CT (Nat.div_le_self X m)) (by norm_num)) hb))
 have s₂:‖S (u*v*ζ)‖≤((U*U:ℕ):ℝ)*(Real.log X*B):=by
  unfold S
  rw [DJ]
  apply DL (by positivity)
  ·intro m hm
   rw [(p m).2 hm,Complex.ofReal_zero,zero_mul]
  ·intro m hm
   obtain ⟨a,b⟩:=mem_Icc.mp hm
   have e:∑ n∈Icc 1 (X/m),((ζ:ArithmeticFunction ℝ) n:ℂ)*w (m*n)=
     ∑ n∈Icc 1 (X/m),w (m*n):=by
    refine sum_congr rfl fun n hn=>?_
    have pos:=(mem_Icc.mp hn).1
    simp [natCoe_apply,zeta_apply_ne (show n≠0 by omega)]
   rw [e,RD,Complex.norm_real,Real.norm_eq_abs]
   exact RG ((p m).1.trans (CT b)) (prefixes m a _ RN) (RK _) logX
 have s₃:‖S ((μ-u)*((vonMangoldt-v)*ζ))‖≤T:=by
  unfold S
  rw [DJ]
  have e (n:ℕ):((μ:ArithmeticFunction ℝ)-u) n=(μ:ArithmeticFunction ℝ) n - u n:=rfl
  apply bilinear (fun n=>((μ:ArithmeticFunction ℝ)-u) n)
   (fun n=>((vonMangoldt-v)*ζ) n) _ (fun n=>(q n).1)
  ·intro k hk
   exact ⟨by rw [e,eu,RM hk,sub_self],(q k).2 hk⟩
  ·intro n
   rw [e,eu];split
   ·simp
   ·rw [sub_zero];exact EU n
 change ‖S vonMangoldt‖≤_
 have eq:S vonMangoldt=S v+S (u*ArithmeticFunction.log) - S (u*v*ζ)+
   S ((μ-u)*((vonMangoldt-v)*ζ)):=DK X w u v
 rw [eq]
 refine (RX _ _).trans (RB ?_ s₃)
 refine (norm_sub_le _ _).trans ?_
 refine (RB ((RX _ _).trans (RB s₀ s₁)) s₂).trans ?_
 push_cast
 nlinarith [SK hu2 (show 0≤Real.log X*B by positivity)]
lemma HR {x A B η:ℝ} (hx:1≤ x) (ha:0<A) (hb:0<B)
  (U:ℕ) (hu:(U:ℝ)≤ x^(1/32:ℝ)) :
  (U:ℝ)^2+3*(U:ℝ)^2*Real.log x*(A*x^(7/8:ℝ))+B*x^(1-η)≤
   (1+96*A+B)*x^(1-min (1/32:ℝ) η):=by
 have x0:0≤ x:=by linarith
 have xp:0< x:=by linarith
 have sqU:(U:ℝ)^2≤ x^(1/16:ℝ):=by
  calc
   _≤(x^(1/32:ℝ))^2:=by gcongr
   _=_:=by rw [← Real.rpow_mul_natCast x0]; norm_num
 have hl:Real.log x≤32*x^(1/32:ℝ):=by
  have:=Real.log_le_rpow_div x0 (by norm_num:(0:ℝ)<1/32)
  linarith
 have mainTerm:3*(U:ℝ)^2*Real.log x*(A*x^(7/8:ℝ))≤
   96*A*x^(31/32:ℝ):=by
  calc
   _≤3*x^(1/16:ℝ)*(32*x^(1/32:ℝ))*(A*x^(7/8:ℝ)):=by
    have:=Real.log_nonneg hx
    gcongr
   _=96*A*(x^(1/16:ℝ)*x^(1/32:ℝ)*x^(7/8:ℝ)):=by ring
   _=_:=by rw [← Real.rpow_add xp,← Real.rpow_add xp];norm_num
 have lo:=min_le_left (1/32:ℝ) η
 have hi:=SD (1/32:ℝ) η
 rw [add_mul,add_mul,RL]
 refine RB (RB (sqU.trans ?_) (mainTerm.trans ?_)) ?_
 ·exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
 ·exact SJ (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
   (by positivity)
 ·exact SJ (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hb.le
theorem main:H1→H2→OMA.R_oeis_a177800_R1_H1_R1.H1:=by
 rintro ⟨A,ha,hA⟩ ⟨η,hη,B,hb,hB⟩
 refine ⟨min (1/32:ℝ) η,lt_min (by norm_num) hη,1+96*A+B,by positivity,?_⟩
 intro X β hX
 let z:=Complex.exp (2*Real.pi*Complex.I*β)
 have hz:‖z‖=1:=by
  unfold z
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]
 let w:ℕ→ℂ:=fun n=>(-1:ℂ)^(Nat.digits 2 n).sum*z^n
 have hw (n):‖w n‖=1:=by simp [w,norm_pow,hz]
 have eq (n:ℕ):(vonMangoldt n:ℝ)*((-1:ℂ)^(Nat.digits 2 n).sum)*
   Complex.exp (2*Real.pi*Complex.I*β*n)=(vonMangoldt n:ℂ)*w n:=by
  dsimp only [w,z]
  rw [← Complex.exp_nat_mul,RF (n:ℂ),RJ]
 simp_rw [eq]
 have hx:1≤(X:ℝ):=by exact_mod_cast (show 1≤X by omega)
 let U:=⌊(X:ℝ)^(1/32:ℝ)⌋₊
 have h₁ (m:ℕ) (hm:0< m) (k:ℕ) (hk:k≤X/m) :
   ‖∑ n∈Icc 1 k,w (m*n)‖≤A*(X:ℝ)^(7/8:ℝ):=
  HM ha hA hm hz k hk
 exact (HQ (U:=U) w hw (by positivity:0≤A*(X:ℝ)^(7/8:ℝ))
  h₁ (hB X z hX hz)).trans (HR hx ha hb U (Nat.floor_le (by positivity)))
end OMA.R_oeis_a177800_R1_H1_R1_H1_R1
end
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/333584
section
-- Credit: @vavo
open Finset
namespace EV
def term (z:ℂ) (n:ℕ):=(-1:ℂ)^(Nat.digits 2 n).sum*z^n
def Bm (z:ℂ) (n:ℕ):=∑ i∈range n,term z i
lemma even (z:ℂ) (n:ℕ):term z (2*n)=term (z^2) n:=by
 by_cases hn:n=0
 ·simp [hn,term]
 unfold term
 rw [Nat.digits_eq_cons_digits_div (by decide:1<2) (by omega:2*n≠0),
  show (2*n)%2=0 by omega,show 2*n/2=n by omega,pow_mul]
 simp
lemma odd (z:ℂ) (n:ℕ):term z (2*n+1)=-z*term (z^2) n:=by
 unfold term
 rw [Nat.digits_eq_cons_digits_div (by decide:1<2) (by omega:2*n+1≠0),
  show (2*n+1)%2=1 by omega,show (2*n+1)/2=n by omega,
  List.sum_cons,pow_add,pow_one,pow_succ,pow_mul]
 ring
lemma EW (z:ℂ) (n:ℕ):Bm z (2*n)=(1-z)*Bm (z^2) n:=by
 induction n with
 | zero=>simp [Bm]
 | succ n ih=>
  rw [Nat.mul_succ]
  unfold Bm at*
  rw [sum_range_succ,sum_range_succ,ih,sum_range_succ,odd,even]
  ring
lemma HS (z:ℂ) (n:ℕ) :
  Bm z (4*n)=(1-z)*(1-z^2)*Bm ((z^2)^2) n:=by
 rw [show 4*n=2*(2*n) by omega,EW,EW,RJ]
lemma DM {z:ℂ} (hz:‖z‖=1) (i:ℕ):‖term z i‖=1:=by
 simp [term,norm_pow,hz]
lemma HT {z:ℂ} (hz:‖z‖=1):‖(1-z)*(1-z^2)‖≤13/4:=by
 have h:=parallelogram_law_with_norm ℝ (1:ℂ) z
 rw [norm_one,hz] at h
 rw [show (1-z)*(1-z^2)=(1-z)^2*(1+z) by ring,RD,norm_pow]
 nlinarith only [RI (fun r:ℝ=> r*‖1+z‖) h,
  RA (RK (1+z)) (RC (‖1+z‖ - 1)),RC (‖1+z‖ - 5/4)]
lemma HU:(13:ℝ)/4≤(4:ℝ)^(7/8:ℝ):=by
 apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide:(8:ℕ)≠0)).mp
 rw [← Real.rpow_mul_natCast (by norm_num),show (7/8:ℝ)*(↑(8:ℕ):ℝ)=↑(7:ℕ) by norm_num,
  Real.rpow_natCast]
 norm_num
lemma CH {z:ℂ} (hz:‖z‖=1) (a b:ℕ) :
  ‖Bm z (a+b)‖≤‖Bm z a‖+b:=by
 unfold Bm
 rw [sum_range_add]
 refine (RX _ _).trans (RB RN ?_)
 refine (norm_sum_le _ _).trans ?_
 simp [DM hz]
lemma HV (n:ℕ) (hn:0< n) (z:ℂ) (hz:‖z‖=1) :
  ‖Bm z n‖+2≤5*(n:ℝ)^(7/8:ℝ):=by
 induction n using Nat.strong_induction_on generalizing z with
 | h n ih=>
  by_cases small:n<4
  ·have h:=CH hz 0 n
   simp only [zero_add,show Bm z 0=0 by simp [Bm],norm_zero] at h
   have l:(1:ℝ)≤(n:ℝ)^(7/8:ℝ):=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
   have u:(n:ℝ)≤3:=by exact_mod_cast (show n≤3 by omega)
   linarith
  let m:=n/4
  have hm:0< m:=by unfold m; omega
  have mt:m< n:=by unfold m; omega
  have h:=ih m mt hm ((z^2)^2) (by simp [norm_pow,hz])
  have cut:=CH hz (4*m) (n%4)
  rw [show 4*m+n%4=n by unfold m; omega,HS,RD] at cut
  have t:((n%4:ℕ):ℝ)≤3:=by exact_mod_cast (show n%4≤3 by omega)
  have g:(13/4:ℝ)*(m:ℝ)^(7/8:ℝ)≤(n:ℝ)^(7/8:ℝ):=by
   refine (SK HU (by positivity:0≤(m:ℝ)^(7/8:ℝ))).trans ?_
   rw [← Real.mul_rpow (by norm_num) (by positivity)]
   exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (show 4*m≤ n by unfold m; omega)) (by norm_num)
  linarith only [cut,t,g,h,SK (HT hz)
   (RK (Bm ((z^2)^2) m))]
end EV
open EV
theorem OMA.binaryBound:OMA.R_oeis_a177800_R1_H1_R1_H1_R1.H1:=by
 refine ⟨5,by norm_num,?_⟩
 intro n z hz
 by_cases hn:n=0
 ·subst n
  simp [Real.zero_rpow (by norm_num:(7/8:ℝ)≠0)]
 have h:=HV n (by omega) z hz
 have split:(∑ i∈Icc 1 n,term z i)=Bm z n+term z n - term z 0:=by
  have u:=sum_range_add_sum_Ico (term z) (show 1≤ n+1 by omega)
  rw [show Ico 1 (n+1)=Icc 1 n by ext; simp,sum_range_one,sum_range_succ] at u
  unfold Bm
  linear_combination u
 change ‖∑ i∈Icc 1 n,term z i‖≤_
 rw [split]
 exact (norm_sub_le _ _).trans (by
  rw [DM hz]
  linarith [RX (Bm z n) (term z n),DM hz n])
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a177800.R1.H1.R1.H1.R1.H2.lean
section
-- Credit: @GTXFerrari
-- Source: https://arxiv.org/abs/1611.09985 (Konieczny, Section 2, carry recursion)
namespace DN
open Finset
open scoped ComplexConjugate
lemma HW {m M:ℕ} (X:ℕ) (hm:0< m) (hle:m≤M)
  {K:ℝ} (hK:0<K) (he:⌊K*Real.log m⌋₊=⌊K*Real.log M⌋₊) :
  ((X/m - X/M:ℕ):ℝ)≤(X:ℝ)/K*(m:ℝ)⁻¹+1:=by
 have hM:0<M:=hm.trans_le hle
 have mp:(0:ℝ)< m:=by positivity
 have Mp:(0:ℝ)<M:=by positivity
 have ml:1≤(m:ℝ):=by exact_mod_cast hm
 have e:Real.log M - Real.log m≤1/K:=by
  have w:=Nat.lt_floor_add_one (K*Real.log M)
  rw [← he] at w
  have h:=Nat.floor_le (RA hK.le (Real.log_nonneg ml))
  rw [le_div_iff₀ hK]
  linarith
 have a:1 - (m:ℝ)/M≤1/K:=by
  have h:=Real.log_le_sub_one_of_pos (div_pos mp Mp)
  rw [Real.log_div mp.ne' Mp.ne'] at h
  linarith
 have b:(X:ℝ)/m - (X:ℝ)/M≤(X:ℝ)/K*(m:ℝ)⁻¹:=by
  calc
   _=(X:ℝ)/m*(1 - (m:ℝ)/M):=by field_simp
   _≤(X:ℝ)/m*(1/K):=SJ a (by positivity)
   _=_:=by ring
 have c:(X:ℝ)/M<((X/M:ℕ):ℝ)+1:=by
  rw [div_lt_iff₀ Mp]
  exact_mod_cast (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self (X/M))
 rw [Nat.cast_sub (Nat.div_le_div_left hle hm)]
 linarith [show ((X/m:ℕ):ℝ)≤(X:ℝ)/m from Nat.cast_div_le]
lemma HX {N R:ℕ} (hr:N≤R) (F:ℕ→ℂ) (L:ℝ)
  (hf:∀ n,‖F n‖≤L) :
  ‖(∑ n∈Icc 1 R,F n) - ∑ n∈Icc 1 N,F n‖≤((R - N:ℕ):ℝ)*L:=by
 have e:Icc 1 N∪Ioc N R=Icc 1 R:=by
  ext n
  simp only [mem_union,mem_Icc,mem_Ioc]
  omega
 have d:Disjoint (Icc 1 N) (Ioc N R):=by
  rw [disjoint_left]
  simp only [mem_Icc,mem_Ioc]
  omega
 rw [← e,sum_union d,add_sub_cancel_left]
 exact (norm_sum_le _ _).trans ((sum_le_sum fun n _=>hf n).trans_eq
  (by rw [sum_const,RQ,Nat.card_Ioc]))
lemma HY (S T:Finset ℕ) (key:ℕ→ℕ) (g:ℕ→ℂ) (e:ℕ→ℝ)
  (B:ℝ) (hb:0≤B) (hk:∀ m∈S,key m∈T)
  (h:∀ j∈T,
   let s:=S.filter (fun m=>key m=j)
   s.Nonempty→‖∑ m∈s,g m‖≤B+∑ m∈s,e m) :
  ‖∑ m∈S,g m‖≤(T.card:ℝ)*B+∑ m∈S,e m:=by
 rw [← sum_fiberwise_of_maps_to hk g,← sum_fiberwise_of_maps_to hk e,
  ← RQ,← sum_const,← sum_add_distrib]
 apply norm_sum_le_of_le
 intro j hj
 rcases (S.filter fun m=>key m=j).eq_empty_or_nonempty with hs | hs
 ·simp [hs,hb]
 ·exact h j hj hs
lemma HZ (X U:ℕ) {K L:ℝ} (hK:0<K) (hl:0≤L) :
  (∑ m∈Ioc U (X/(U+1)),((X:ℝ)/K*(m:ℝ)⁻¹+1)*L)≤
   ((X:ℝ)/K*(1+Real.log X)+(X:ℝ)/(U+1))*L:=by
 have h:=harmonic_le_one_add_log X
 simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
 rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,RQ,RU,Nat.card_Ioc]
 apply SK _ hl
 refine RB (SJ ?_ (by positivity)) ?_
 ·refine RW ?_ h
  apply sum_le_sum_of_subset_of_nonneg
  ·intro m hm
   rw [mem_Ioc] at hm
   exact mem_Icc.mpr ⟨by omega,hm.2.trans (Nat.div_le_self _ _)⟩
  ·intros; positivity
 ·refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ?_
  simpa using (Nat.cast_div_le (m:=X) (n:=U+1) (α:=ℝ))
theorem Ia:∀ (X U:ℕ) (K B L:ℝ),1≤X→0<K→0≤B→0≤L→
 ∀ F:ℕ→ℕ→ℂ,(∀ m n,‖F m n‖≤L)→
 (∀ M N:ℕ,U<M→U<N→M*N≤X→
  ∀ S:Finset ℕ,S ⊆ Icc 1 M→‖∑ m∈S,∑ n∈Icc 1 N,F m n‖≤B)→
 ‖∑ m∈Ioc U (X/(U+1)),∑ n∈Icc 1 (X/m),F m n‖≤
  (K*Real.log X+1)*B+
  ((X:ℝ)/K*(1+Real.log X)+(X:ℝ)/(U+1))*L:=by
 intro X U K B L hx hk hb hl F hf hbox
 let T:=range (⌊K*Real.log X⌋₊+1)
 let S:=Ioc U (X/(U+1))
 let key:=fun m:ℕ=>⌊K*Real.log m⌋₊
 let g:=fun m:ℕ=>∑ n∈Icc 1 (X/m),F m n
 let e:=fun m:ℕ=>((X:ℝ)/K*(m:ℝ)⁻¹+1)*L
 have ht:(T.card:ℝ)≤K*Real.log X+1:=by
  dsimp only [T]
  rw [card_range,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (RA hk.le
   (Real.log_nonneg (by exact_mod_cast hx)))) _
 have Wr (m:ℕ) (hm:m∈S):key m∈T:=by
  obtain ⟨hu,hr⟩:=mem_Ioc.mp hm
  have hp:0< m:=by omega
  rw [mem_range,Nat.lt_succ_iff]
  exact Nat.floor_mono (SJ (Real.log_le_log (by positivity)
   (by exact_mod_cast hr.trans (Nat.div_le_self _ _))) hk.le)
 refine RW (HY S T key g e B hb Wr ?_)
  (RB (SK ht hb) (HZ X U hk hl))
 intro j _ s hs
 let M:=s.max' hs
 have hM:M∈s:=s.max'_mem hs
 obtain ⟨hm,hj⟩:=mem_filter.mp hM
 obtain ⟨hu,hmx⟩:=mem_Ioc.mp hm
 have hp:0<M:=by omega
 have hmn:=(Nat.le_div_iff_mul_le (Nat.succ_pos U)).mp hmx
 have hn:U<X/M:=(Nat.le_div_iff_mul_le hp).mpr (by rwa [RF])
 have sub:s ⊆ Icc 1 M:=by
  intro m h
  have:=(mem_Ioc.mp (mem_filter.mp h).1).1
  exact mem_Icc.mpr ⟨by omega,le_max' s m h⟩
 have b:=hbox M (X/M) hu hn (Nat.mul_div_le X M) s sub
 let p:=fun m=>∑ n∈Icc 1 (X/M),F m n
 change ‖∑ m∈s,g m‖≤B+∑ m∈s,e m
 rw [← sub_add_cancel (∑ m∈s,g m) (∑ m∈s,p m),SH,← sum_sub_distrib]
 refine (RX _ _).trans (RB b ?_)
 apply norm_sum_le_of_le
 intro m h
 obtain ⟨Vm,hle⟩:=mem_Icc.mp (sub h)
 have he:key m=key M:=(mem_filter.mp h).2.trans hj.symm
 exact (HX (Nat.div_le_div_left hle Vm) (F m) L (hf m)).trans
  (SK (HW X Vm hle hk he) hl)
open Finset in
def EY:Prop:=∃ η:ℝ,0<η∧∃ B:ℝ,0<B∧
 ∀ (X:ℕ) (z:ℂ),2≤X→‖z‖=1→
 ∀ a b:ℕ→ℝ,(∀ m,|a m|≤1)→(∀ n,|b n|≤Real.log n)→
 (∀ k:ℕ,k≤⌊(X:ℝ)^(1/32:ℝ)⌋₊→a k=0∧b k=0)→
 ‖∑ m∈Icc 1 X,(a m:ℂ)*∑ n∈Icc 1 (X/m),(b n:ℂ)*
  ((-1:ℂ)^(Nat.digits 2 (m*n)).sum*z^(m*n))‖≤B*(X:ℝ)^(1-η)
def H1:Prop:=∀ (X U:ℕ) (K B L:ℝ),1≤X→0<K→0≤B→0≤L→
 ∀ F:ℕ→ℕ→ℂ,(∀ m n,‖F m n‖≤L)→
 (∀ M N:ℕ,U<M→U<N→M*N≤X→
  ∀ S:Finset ℕ,S ⊆ Icc 1 M→‖∑ m∈S,∑ n∈Icc 1 N,F m n‖≤B)→
 ‖∑ m∈Ioc U (X/(U+1)),∑ n∈Icc 1 (X/m),F m n‖≤
  (K*Real.log X+1)*B+
  ((X:ℝ)/K*(1+Real.log X)+(X:ℝ)/(U+1))*L
def H2:Prop:=
 ∃ δ:ℝ,0<δ∧∃ C:ℝ,0<C∧
 ∀ X:ℕ,2≤X→
  let U:=⌊(X:ℝ)^(1/32:ℝ)⌋₊
  let t:=fun j:ℕ=>(-1:ℝ)^(Nat.digits 2 j).sum
  ∀ M N:ℕ,U<M→M≤N→M*N≤X→
   (∑ m∈Icc 1 M,∑ r∈Icc 1 M,∑ h∈Icc 0 N,
    |∑ n∈Icc 1 (N-h),(t (m*(n+h))*t (r*(n+h)))*(t (m*n)*t (r*n))|)≤
    C*(X:ℝ)^(2-δ)
lemma Ib (T:Finset ℕ) (w:ℕ→ℝ) (hw:∀ n∈T,0< w n)
  (b f:ℕ→ℂ) :
  ‖∑ n∈T,b n*f n‖^2≤
   (∑ n∈T,‖b n‖^2/w n)*∑ n∈T,w n*‖f n‖^2:=by
 refine (pow_le_pow_left₀ (RK _) (norm_sum_le _ _) 2).trans ?_
 apply sum_sq_le_sum_mul_sum_of_sq_le_mul
 ·exact fun n hn=>div_nonneg (RC _) (hw n hn).le
 ·exact fun n hn=>RA (hw n hn).le (RC _)
 intro n hn
 rw [RD,RV,← RJ,div_mul_cancel₀ _ (hw n hn).ne']
lemma DK (S T:Finset ℕ) (w:ℕ→ℝ) (a:ℕ→ℂ) (K:ℕ→ℕ→ℂ) :
  ((∑ n∈T,w n*‖∑ m∈S,a m*K m n‖^2:ℝ):ℂ)=
   ∑ m∈S,∑ r∈S,(a m*conj (a r))*
    ∑ n∈T,(w n:ℂ)*(K m n*conj (K r n)):=by
 simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj,
  map_sum,map_mul]
 simp only [Finset.sum_mul,Finset.mul_sum]
 conv_rhs=>rw [sum_comm]
 rw [sum_comm (s:=T)]
 refine sum_congr rfl fun m _=>?_
 rw [sum_comm]
 refine sum_congr rfl fun r _=>sum_congr rfl fun n _=>?_
 ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8f0c13590b76206e55405f7cc6cb0f58766b4e8/proofs/oeis-a284049.lean#L4259-L4276 (via LTS Wiki)
theorem Ic (S T:Finset ℕ) (w:ℕ→ℝ) (hw:∀ n∈T,0< w n)
  (a b:ℕ→ℂ) (K:ℕ→ℕ→ℂ) (ha:∀ m∈S,‖a m‖≤1) :
  ‖∑ m∈S,a m*∑ n∈T,b n*K m n‖^2≤
   (∑ n∈T,‖b n‖^2/w n)*
   ∑ m∈S,∑ r∈S,‖∑ n∈T,(w n:ℂ)*(K m n*conj (K r n))‖:=by
 have e:(∑ m∈S,a m*∑ n∈T,b n*K m n)=
   ∑ n∈T,b n*∑ m∈S,a m*K m n:=by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun n _=>sum_congr rfl fun m _=>mul_left_comm _ _ _
 rw [e]
 refine (Ib T w hw b (fun n=>∑ m∈S,a m*K m n)).trans ?_
 refine SJ ?_ (sum_nonneg fun n hn=>
  div_nonneg (RC _) (hw n hn).le)
 have hp:0≤∑ n∈T,w n*‖∑ m∈S,a m*K m n‖^2:=
  sum_nonneg fun n hn=>RA (hw n hn).le (RC _)
 have he:‖((∑ n∈T,w n*‖∑ m∈S,a m*K m n‖^2:ℝ):ℂ)‖=
   ∑ n∈T,w n*‖∑ m∈S,a m*K m n‖^2:=by
  rw [Complex.norm_real,Real.norm_eq_abs,RP hp]
 rw [← he,DK]
 refine (norm_sum_le _ _).trans (sum_le_sum fun m hm=>(norm_sum_le _ _).trans ?_)
 refine sum_le_sum fun r hr=>?_
 rw [RD,RD,Complex.norm_conj]
 exact mul_le_of_le_one_left (RK _) (mul_le_one₀ (ha m hm) (RK _) (ha r hr))
lemma Id (M:ℕ) (g:ℕ→ℕ→ℝ) :
  (∑ m∈Icc 1 M,∑ r∈Icc 1 M,g m r)^2≤
   (M:ℝ)^2*∑ m∈Icc 1 M,∑ r∈Icc 1 M,(g m r)^2:=by
 let S:=(Icc 1 M)×ˢ Icc 1 M
 have h:(∑ p∈S,g p.1 p.2)^2≤(∑ _p∈S,(1:ℝ))*∑ p∈S,(g p.1 p.2)^2:=
  sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _=>RT)
   (fun _ _=>RC _) (fun _ _=>by rw [RL])
 simpa [S,sum_product,Nat.card_Icc,sq] using h
lemma Ie (M N:ℕ) (a b:ℕ→ℂ) (K:ℕ→ℕ→ℂ)
  (ha:∀ m,‖a m‖≤1) (hb:∀ n,‖b n‖≤1) :
  ‖∑ m∈Icc 1 M,∑ n∈Icc 1 N,a m*(b n*K m n)‖^4≤
   ((M:ℝ)*N)^2*
    ∑ m∈Icc 1 M,∑ r∈Icc 1 M,‖∑ n∈Icc 1 N,K m n*conj (K r n)‖^2:=by
 have h:=Ic (Icc 1 M) (Icc 1 N) (fun _=>1) (fun _ _=>RO)
  a b K (fun m _=>ha m)
 simp only [div_one,Complex.ofReal_one,RL] at h
 conv_lhs at h=>simp only [Finset.mul_sum]
 have eb:(∑ n∈Icc 1 N,‖b n‖^2)≤(N:ℝ):=by
  refine (sum_le_sum (s:=Icc 1 N) fun n _=>
   pow_le_one₀ (RK (b n)) (hb n) (n:=2)).trans_eq ?_
  simp
 have d:=h.trans (SK eb
  (sum_nonneg fun _ _=>sum_nonneg fun _ _=>RK _))
 rw [show (4:ℕ)=2*2 from rfl,pow_mul]
 refine (pow_le_pow_left₀ (RC _) d 2).trans ?_
 rw [RV,RV,RF ((M:ℝ)^2),RJ]
 exact SJ
  (Id M fun m r=>‖∑ n∈Icc 1 N,K m n*conj (K r n)‖) (RC _)
lemma If (S:Finset ℕ) (f:ℕ→ℂ) :
  ‖∑ n∈S,f n‖^2≤
   2*(∑ n∈S,∑ k∈S with n≤ k,f k*conj (f n)).re:=by
 let G:=fun n k=>if n≤ k then (f k*conj (f n)).re else 0
 have h (n k:ℕ):(f k*conj (f n)).re≤G n k+G k n:=by
  rcases lt_trichotomy n k with a | rfl | a
  ·simp [G,a.le,a.not_ge]
  ·simp only [G,le_refl,if_true,Complex.mul_conj,Complex.ofReal_re]
   exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
  ·simp only [G,a.le,a.not_ge,if_false,if_true,zero_add]
   simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
   exact le_of_eq (by ring)
 have e:‖∑ n∈S,f n‖^2=∑ n∈S,∑ k∈S,(f k*conj (f n)).re:=by
  have hc:((‖∑ n∈S,f n‖^2:ℝ):ℂ)=
    ∑ n∈S,∑ k∈S,f k*conj (f n):=by
   rw [Complex.sq_norm,← Complex.mul_conj,map_sum,Finset.mul_sum]
   simp_rw [Finset.sum_mul]
  simpa only [Complex.ofReal_re,Complex.re_sum] using RI Complex.re hc
 rw [e]
 refine (sum_le_sum fun n _=>sum_le_sum fun k _=> h n k).trans_eq ?_
 simp only [sum_add_distrib]
 rw [sum_comm (f:=fun n k=>G k n),two_mul]
 simp only [G,sum_filter,Complex.re_sum,apply_ite Complex.re,Complex.zero_re]
lemma Ig (N:ℕ) (F:ℕ→ℕ→ℂ) :
  (∑ n∈Icc 1 N,∑ k∈Icc 1 N with n≤ k,F n k)=
  ∑ h∈Icc 0 N,∑ n∈Icc 1 (N-h),F n (n+h):=by
 have e (h:ℕ):Icc 1 (N-h)=(Icc 1 N).filter (fun n=> n+h≤N):=by
  ext n
  simp only [mem_Icc,mem_filter]
  omega
 simp_rw [e,sum_filter]
 rw [sum_comm (s:=Icc 0 N)]
 refine sum_congr rfl fun n hn=>?_
 rw [← sum_filter,← sum_filter]
 have hp:=(mem_Icc.mp hn).1
 refine sum_bij (fun k _=> k-n) ?_ ?_ ?_ ?_
 ·simp only [mem_filter,mem_Icc]; intros; omega
 ·simp only [mem_filter,mem_Icc]; intros; omega
 ·intro h hh
  simp only [mem_filter,mem_Icc] at hh
  exact ⟨n+h,by simp only [mem_filter,mem_Icc]; omega,by omega⟩
 ·intro k hk
  rw [Nat.add_sub_of_le (mem_filter.mp hk).2]
lemma Ih (N:ℕ) (t:ℕ→ℝ) (u:ℂ) (hu:‖u‖=1) :
  ‖∑ n∈Icc 1 N,(t n:ℂ)*u^n‖^2≤
   2*∑ h∈Icc 0 N,|∑ n∈Icc 1 (N-h),t (n+h)*t n|:=by
 refine (If (Icc 1 N) (fun n=>(t n:ℂ)*u^n)).trans ?_
 rw [Ig N (fun n k=>(t k:ℂ)*u^k*conj ((t n:ℂ)*u^n)),
  Complex.re_sum]
 apply SJ _ (by norm_num)
 refine sum_le_sum fun h _=>?_
 have e (n:ℕ):(t (n+h):ℂ)*u^(n+h)*conj ((t n:ℂ)*u^n)=
   ((t (n+h)*t n:ℝ):ℂ)*u^h:=by
  have a:u^n*conj (u^n)=1:=by
   rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hu,one_pow,one_pow,
    Complex.ofReal_one]
  rw [map_mul,Complex.conj_ofReal,pow_add,Complex.ofReal_mul]
  linear_combination (norm:=ring) (t (n+h):ℂ)*t n*u^h*a
 simp_rw [e]
 rw [← Finset.sum_mul,← Complex.ofReal_sum]
 refine (Complex.re_le_norm _).trans_eq ?_
 rw [RD,Complex.norm_real,Real.norm_eq_abs,norm_pow,hu,one_pow,RU]
lemma Ii (N m r:ℕ) (t:ℕ→ℝ) (z:ℂ) (hz:‖z‖=1) :
  ‖∑ n∈Icc 1 N,((t (m*n):ℂ)*z^(m*n))*
    conj ((t (r*n):ℂ)*z^(r*n))‖^2≤
   2*∑ h∈Icc 0 N,|∑ n∈Icc 1 (N-h),
    (t (m*(n+h))*t (r*(n+h)))*(t (m*n)*t (r*n))|:=by
 let u:=z^m*conj (z^r)
 have hu:‖u‖=1:=by simp [u,norm_pow,hz]
 have e (n:ℕ):((t (m*n):ℂ)*z^(m*n))*conj ((t (r*n):ℂ)*z^(r*n))=
   ((t (m*n)*t (r*n):ℝ):ℂ)*u^n:=by
  dsimp only [u]
  rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,pow_mul,pow_mul,
   map_pow,RV]
  ring
 simp_rw [e]
 exact Ih N (fun n=> t (m*n)*t (r*n)) u hu
lemma Ij (M N:ℕ) (t:ℕ→ℝ) (z:ℂ) (hz:‖z‖=1)
  (a b:ℕ→ℂ) (ha:∀ m,‖a m‖≤1) (hb:∀ n,‖b n‖≤1) :
  ‖∑ m∈Icc 1 M,∑ n∈Icc 1 N,
   a m*(b n*((t (m*n):ℂ)*z^(m*n)))‖^4≤
   ((M:ℝ)*N)^2*(2*∑ m∈Icc 1 M,∑ r∈Icc 1 M,∑ h∈Icc 0 N,
   |∑ n∈Icc 1 (N-h),(t (m*(n+h))*t (r*(n+h)))*(t (m*n)*t (r*n))|):=by
 let K:=fun m n:ℕ=>(t (m*n):ℂ)*z^(m*n)
 refine (Ie M N a b K ha hb).trans (SJ ?_ (RC _))
 rw [Finset.mul_sum]
 refine sum_le_sum fun m _=>?_
 rw [Finset.mul_sum]
 exact sum_le_sum fun r _=>Ii N m r t z hz
lemma Ik {x C δ y:ℝ} (hx:1≤ x) (hc:0<C)
  (hy:y^4≤ x^2*(2*(C*x^(2-δ)))) :
  y≤(2*C+1)*x^(1-δ/4):=by
 have hp:0< x:=by linarith
 have h:2*C≤(2*C+1)^4:=by
  have he:=pow_le_pow_right₀ (show 1≤2*C+1 by linarith) (show 1≤4 by decide)
  rw [pow_one] at he
  linarith
 have bound:y^4≤((2*C+1)*x^(1-δ/4))^4:=by
  refine hy.trans ?_
  rw [RV,← Real.rpow_mul_natCast hp.le]
  calc
   _=2*C*x^((1-δ/4)*(4:ℕ)):=by
    rw [show (1-δ/4)*((4:ℕ):ℝ)=(2:ℕ)+(2-δ) by norm_num; ring,
     Real.rpow_add hp,Real.rpow_natCast]
    ring
   _≤_:=SK h (by positivity)
 exact le_of_not_gt fun h=>
  bound.not_gt (pow_lt_pow_left₀ h (by positivity) (by decide))
lemma Il {X U:ℕ} (hx:1≤(X:ℝ)) {C δ:ℝ} (hc:0<C)
  (t:ℕ→ℝ) (z:ℂ) (hz:‖z‖=1)
  (h:∀ M N:ℕ,U<M→M≤N→M*N≤X→
  (∑ m∈Icc 1 M,∑ r∈Icc 1 M,∑ h∈Icc 0 N,
   |∑ n∈Icc 1 (N-h),(t (m*(n+h))*t (r*(n+h)))*(t (m*n)*t (r*n))|)≤
   C*(X:ℝ)^(2-δ))
  (M N:ℕ) (hm:U<M) (hn:U<N) (hmn:M*N≤X)
  (a b:ℕ→ℂ) (ha:∀ m,‖a m‖≤1) (hb:∀ n,‖b n‖≤1) :
  ‖∑ m∈Icc 1 M,∑ n∈Icc 1 N,
   a m*(b n*((t (m*n):ℂ)*z^(m*n)))‖≤
   (2*C+1)*(X:ℝ)^(1-δ/4):=by
 have one (M N:ℕ) (hm:U<M) (hle:M≤N) (hmn:M*N≤X)
   (a b:ℕ→ℂ) (ha:∀ m,‖a m‖≤1) (hb:∀ n,‖b n‖≤1) :
   ‖∑ m∈Icc 1 M,∑ n∈Icc 1 N,
   a m*(b n*((t (m*n):ℂ)*z^(m*n)))‖≤
    (2*C+1)*(X:ℝ)^(1-δ/4):=by
  apply Ik hx hc
  refine (Ij M N t z hz a b ha hb).trans ?_
  exact RG (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmn) _)
   (SJ (h M N hm hle hmn) (by norm_num))
   (by positivity) (RC _)
 rcases le_total M N with hl | hl
 ·exact one M N hm hl hmn a b ha hb
 rw [sum_comm]
 have he (m n:ℕ):a m*(b n*((t (m*n):ℂ)*z^(m*n)))=
   b n*(a m*((t (n*m):ℂ)*z^(n*m))):=by rw [RF m n,mul_left_comm]
 simp_rw [he]
 exact one N M hn hl (by rwa [RF]) b a hb ha
lemma Im (M N:ℕ) (S:Finset ℕ) (hs:S ⊆ Icc 1 M)
  (a:ℕ→ℂ) (f:ℕ→ℕ→ℂ) :
  (∑ m∈S,∑ n∈Icc 1 N,a m*f m n)=
  ∑ m∈Icc 1 M,∑ n∈Icc 1 N,(if m∈S then a m else 0)*f m n:=by
 rw [← sum_subset hs (f:=fun m=>∑ n∈Icc 1 N,
  (if m∈S then a m else 0)*f m n) (by intro m _ h; simp [h])]
 exact sum_congr rfl fun m hm=>by simp [hm]
lemma In (h₁:H1) {X U:ℕ} (hx:1≤X) {C δ K:ℝ}
  (hc:0<C) (hk:0<K) (t:ℕ→ℝ) (ht:∀ n,|t n|≤1)
  (z:ℂ) (hz:‖z‖=1) (h:∀ M N:ℕ,U<M→M≤N→M*N≤X→
  (∑ m∈Icc 1 M,∑ r∈Icc 1 M,∑ h∈Icc 0 N,
   |∑ n∈Icc 1 (N-h),(t (m*(n+h))*t (r*(n+h)))*(t (m*n)*t (r*n))|)≤
   C*(X:ℝ)^(2-δ))
  (a b:ℕ→ℂ) (ha:∀ m,‖a m‖≤1) (hb:∀ n,‖b n‖≤1) :
  ‖∑ m∈Ioc U (X/(U+1)),∑ n∈Icc 1 (X/m),
    a m*(b n*((t (m*n):ℂ)*z^(m*n)))‖≤
   (K*Real.log X+1)*((2*C+1)*(X:ℝ)^(1-δ/4))+
    ((X:ℝ)/K*(1+Real.log X)+(X:ℝ)/(U+1)):=by
 let F (m n:ℕ):=a m*(b n*((t (m*n):ℂ)*z^(m*n)))
 have hf (m n:ℕ):‖F m n‖≤1:=by
  dsimp only [F]
  rw [RD,RD,RD,norm_pow,hz,one_pow,RU,
   Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_one₀ (ha m) (RA (RK _) (RH _))
   (mul_le_one₀ (hb n) (RH _) (ht _))
 have hx':1≤(X:ℝ):=by exact_mod_cast hx
 refine (h₁ X U K ((2*C+1)*(X:ℝ)^(1-δ/4)) 1 hx hk (by positivity) RT
  F hf ?_).trans_eq (by rw [RU])
 intro M N hm hn hmn S hs
 dsimp only [F]
 rw [Im M N S hs a (fun m n=> b n*((t (m*n):ℂ)*z^(m*n)))]
 refine Il hx' hc t z hz h M N hm hn hmn _ b ?_ hb
 intro m
 split
 ·exact ha m
 ·simp
lemma Io (X U:ℕ) (a b:ℕ→ℝ) (F:ℕ→ℂ)
  (hc:∀ k≤U,a k=0∧b k=0) :
  (∑ m∈Icc 1 X,(a m:ℂ)*∑ n∈Icc 1 (X/m),(b n:ℂ)*F (m*n))=
  ∑ m∈Ioc U (X/(U+1)),(a m:ℂ)*∑ n∈Icc 1 (X/m),(b n:ℂ)*F (m*n):=by
 symm
 apply sum_subset
 ·intro m hm
  obtain ⟨hu,hm⟩:=mem_Ioc.mp hm
  exact mem_Icc.mpr ⟨by omega,hm.trans (Nat.div_le_self _ _)⟩
 intro m hm h
 by_cases hu:m≤U
 ·simp [(hc m hu).1]
 have hp:0< m:=(mem_Icc.mp hm).1
 suffices he:∑ n∈Icc 1 (X/m),(b n:ℂ)*F (m*n)=0 by rw [he,RZ]
 apply sum_eq_zero
 intro n hn
 have hnu:n≤U:=by
  by_contra! hh
  have d:=(Nat.le_div_iff_mul_le hp).mp
   (RW (show U+1≤ n from hh) (mem_Icc.mp hn).2)
  rw [RF] at d
  exact h (mem_Ioc.mpr ⟨SC hu,(Nat.le_div_iff_mul_le (Nat.succ_pos U)).mpr d⟩)
 simp [(hc n hnu).2]
lemma Ip (X U:ℕ) (a b:ℕ→ℝ) (F:ℕ→ℂ) {L:ℝ} (hl:0<L)
  (hb:∀ n≤X,|b n|≤L) :
  ∃ c:ℕ→ℂ,(∀ n,‖c n‖≤1)∧
   ‖∑ m∈Ioc U (X/(U+1)),(a m:ℂ)*∑ n∈Icc 1 (X/m),(b n:ℂ)*F (m*n)‖=
   L*‖∑ m∈Ioc U (X/(U+1)),∑ n∈Icc 1 (X/m),
    (a m:ℂ)*(c n*F (m*n))‖:=by
 let c:=fun n=>if n≤X then (b n:ℂ)/L else 0
 refine ⟨c,?_,?_⟩
 ·intro n
  dsimp only [c]
  split
  next h=>
   rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_of_nonneg hl.le,div_le_one hl]
   exact hb n h
  ·simp
 have ne:(L:ℂ)≠0:=by exact_mod_cast hl.ne'
 have hL:‖(L:ℂ)‖=L:=by rw [Complex.norm_real,Real.norm_of_nonneg hl.le]
 conv_rhs=>lhs; rw [← hL]
 rw [← RD]
 congr 1
 simp only [Finset.mul_sum]
 refine sum_congr rfl fun m _=>sum_congr rfl fun n hn=>?_
 have hn':=(mem_Icc.mp hn).2.trans (Nat.div_le_self _ _)
 simp only [c,RM hn']
 field_simp
lemma Iq {x C δ d u:ℝ} (hx:1≤ x) (hc:0<C)
  (hd:0< d) (hdδ:d≤δ/8) (hu:x^d≤ u) :
  (1+Real.log x)*((x^d*Real.log x+1)*((2*C+1)*x^(1-δ/4))+
    (x/x^d*(1+Real.log x)+x/u))≤
  ((2*C+3)*(1+(d/4)⁻¹)^2)*x^(1-d/2):=by
 have hp:0< x:=by linarith
 have hl:=Real.log_nonneg hx
 have hK:=Real.one_le_rpow hx hd.le
 have he:x^d*x^(1-δ/4)≤ x^(1-d):=by
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
 have hb:(x^d*Real.log x+1)*((2*C+1)*x^(1-δ/4))≤
   (1+Real.log x)*(2*C+1)*x^(1-d):=by
  calc
   _≤(x^d*(1+Real.log x))*((2*C+1)*x^(1-δ/4)):=by
     apply SK _ (by positivity)
     rw [mul_add,RU]
     linarith
   _=(1+Real.log x)*(2*C+1)*(x^d*x^(1-δ/4)):=by ring
   _≤_:=SJ he (by positivity)
 have e:x/x^d=x^(1-d):=by rw [Real.rpow_sub hp,Real.rpow_one]
 have ht:x/x^d*(1+Real.log x)+x/u≤
   2*(1+Real.log x)*x^(1-d):=by
  calc
   _≤ x/x^d*(1+Real.log x)+x/x^d:=
     RB RN (div_le_div_of_nonneg_left hp.le (by positivity) hu)
   _≤_:=by rw [e]; nlinarith [RA hl (Real.rpow_nonneg hp.le (1-d))]
 have Vb:1+Real.log x≤(1+(d/4)⁻¹)*x^(d/4):=by
  rw [add_mul,RL]
  have k:=Real.log_le_rpow_div hp.le (show 0< d/4 by positivity)
  rw [RY,RF] at k
  exact RB (Real.one_le_rpow hx (by positivity)) k
 refine (SJ (RB hb ht)
  (by positivity:0≤1+Real.log x)).trans ?_
 calc
  _=(2*C+3)*(1+Real.log x)^2*x^(1-d):=by ring
  _≤(2*C+3)*((1+(d/4)⁻¹)*x^(d/4))^2*x^(1-d):=by
   gcongr
  _=_:=by
   rw [RV,← Real.rpow_mul_natCast hp.le,← RJ,RJ _ (x^_),
     ← Real.rpow_add hp]
   congr 2
   norm_num
   ring
theorem main:H1→H2→EY:=by
 intro h₁ h₂
 obtain ⟨δ,hδ,C,hC,h⟩:=h₂
 let d:=min (δ/8) (1/32:ℝ)
 have hd:0< d:=lt_min (by positivity) (by norm_num)
 refine ⟨d/2,by positivity,(2*C+3)*(1+(d/4)⁻¹)^2,by positivity,?_⟩
 intro X z hX hz a b ha hb hc
 let U:=⌊(X:ℝ)^(1/32:ℝ)⌋₊
 let t:=fun j:ℕ=>(-1:ℝ)^(Nat.digits 2 j).sum
 have ht (j:ℕ):|t j|≤1:=by simp [t,abs_pow]
 have hx:1≤X:=by omega
 have hx':1≤(X:ℝ):=by exact_mod_cast hx
 have hl:=Real.log_nonneg hx'
 have Vb (n:ℕ) (hn:n≤X):|b n|≤1+Real.log X:=by
  apply (hb n).trans
  by_cases h0:n=0
  ·subst n; rw [Nat.cast_zero,Real.log_zero]; positivity
  ·have h':=Real.log_le_log (by positivity:(0:ℝ)< n) (by exact_mod_cast hn:(n:ℝ)≤X)
   linarith
 let F:=fun j:ℕ=>(t j:ℂ)*z^j
 have he (j:ℕ):(-1:ℂ)^(Nat.digits 2 j).sum*z^j=F j:=by simp [F,t]
 have hlp:0<1+Real.log X:=by positivity
 obtain ⟨c,hc',equ⟩:=Ip X U a b F hlp Vb
 simp_rw [he]
 rw [Io X U a b F hc,equ]
 have hu:(X:ℝ)^d≤(U:ℝ)+1:=
  (Real.rpow_le_rpow_of_exponent_le hx' (SD _ _)).trans
   (Nat.lt_floor_add_one _).le
 refine RW ?_ (Iq hx' hC hd (min_le_left _ _) hu)
 apply SJ _ hlp.le
 exact In h₁ hx hC (by positivity) t ht z hz (h X hX)
  (fun m=>(a m:ℂ)) c (fun m=>by simpa using ha m) hc'
theorem Ir:H2→EY:=
 main Ia
end DN
namespace CU
open Finset
def AO (N:ℕ) (u:ℕ→ℝ) (d:ℕ):ℝ:=
 ∑ n∈Icc 1 (N-d),u (n+d)*u n
def col (N:ℕ) (u:ℕ→ℝ) (i x:ℕ):ℝ:=
 if x-i∈Icc 1 N then u (x-i) else 0
lemma EZ {N H i j h d:ℕ} (u:ℕ→ℝ) (hi:i≤H) (hd:d+j=i+h) :
  ∑ x∈Icc 1 (N+H),col N u i x*col N u j (x+h)=AO N u d:=by
 let S:=Icc 1 (N+H)
 let T:=S.filter fun x=> x-i∈Icc 1 (N-d)
 have ht:T ⊆ S:=filter_subset _ _
 change ∑ x∈S,_=_
 rw [← sum_subset ht]
 ·refine sum_bij (fun x _=> x-i) ?_ ?_ ?_ ?_
  ·exact fun x hx=>(mem_filter.mp hx).2
  ·simp only [T,S,mem_filter,mem_Icc]
   intros
   omega
  ·intro n hn
   refine ⟨n+i,?_,by omega⟩
   simp only [T,S,mem_filter,mem_Icc] at hn ⊢
   omega
  ·intro x hx
   have hn:=(mem_filter.mp hx).2
   have e:x+h-j=x-i+d:=by simp only [mem_Icc] at hn; omega
   have a:x-i∈Icc 1 N:=by simp only [mem_Icc] at hn ⊢; omega
   have b:x+h-j∈Icc 1 N:=by simp only [mem_Icc] at hn ⊢; omega
   rw [col,col,RM a,RM b,e,RF]
 ·intro x hx VD
  by_cases h1:x-i∈Icc 1 N
  ·have h2:x+h-j ∉ Icc 1 N:=by
    simp only [T,mem_filter,hx,true_and,mem_Icc] at h1 VD ⊢
    omega
   simp [col,h2]
  ·simp [col,h1]
lemma Fa {α β:Type*} (S:Finset α) (T:Finset β) (A:β→α→ℝ) :
  (∑ x∈S,∑ y∈S,(∑ i∈T,A i x*A i y)^2)=
  ∑ i∈T,∑ j∈T,(∑ x∈S,A i x*A j x)^2:=by
 simp only [sq,sum_mul_sum]
 have ex:=sum_comm (s:=S×ˢ S) (t:=T×ˢ T)
  (f:=fun p q=>A q.1 p.1*A q.1 p.2*(A q.2 p.1*A q.2 p.2))
 simp only [sum_product] at ex
 rw [ex]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>
  sum_congr rfl fun x _=>sum_congr rfl fun y _=>?_
 ring
lemma Fb (S T:Finset ℕ) (f:ℕ→ℕ) (g:ℕ→ℝ)
  (hg:∀ i,0≤ g i) (into:∀ i∈S,f i∈T) (inj:Set.InjOn f S) :
  ∑ i∈S,g (f i)≤∑ j∈T,g j:=by
 rw [← sum_image inj]
 refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _=>hg j)
 intro j hj
 obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
 exact into i hi
lemma tri {H:ℕ} (D:ℕ→ℕ→ℝ) (V:ℕ→ℝ)
  (hv:∀ d,0≤V d) (hs:∀ i j,D i j=D j i)
  (he:∀ i∈range H,∀ j≤ i,D i j=V (i-j)) :
  (∑ i∈range H,∑ j∈range H,D i j)≤
   2*H*∑ d∈range H,V d:=by
 let A (i j:ℕ):=if j≤ i then V (i-j) else 0
 have hu (i:ℕ) (hi:i∈range H) :
   ∑ j∈range H,A i j≤∑ d∈range H,V d:=by
  simp only [A,← sum_filter]
  refine Fb _ _ (fun j=> i-j) V hv ?_ ?_
  ·simp only [mem_range,mem_filter] at hi ⊢
   intros
   omega
  ·intro j hj k hk hjk
   simp only [mem_coe,mem_filter] at hj hk
   dsimp at hjk
   omega
 calc
  _≤∑ i∈range H,∑ j∈range H,(A i j+A j i):=by
   refine sum_le_sum fun i hi=>sum_le_sum fun j hj=>?_
   by_cases h:j≤ i
   ·rw [he i hi j h]
    simpa [A,h] using (show 0≤A j i by unfold A; split<;>simp [hv])
   ·rw [hs i j,he j hj i (by omega)]
    simp [A,h,show i≤ j by omega]
  _≤_:=by
   simp only [sum_add_distrib]
   rw [sum_comm (s:=range H) (t:=range H) (f:=fun i j=>A j i)]
   have hh:=sum_le_sum hu
   simpa only [sum_const,card_range,RQ,two_mul,add_mul] using RB hh hh
def BJ (N H:ℕ) (u:ℕ→ℝ) (x y:ℕ):ℝ:=
 ∑ i∈range H,col N u i x*col N u i y
lemma Is (N H:ℕ) (u:ℕ→ℝ) (x:ℕ) (hx:x∈Icc 1 (N+H)) :
  ∑ h∈Icc 0 N,(BJ N H u x (x+h))^2≤
   ∑ y∈Icc 1 (N+H),(BJ N H u x y)^2:=by
 let S:=(Icc 0 N).filter fun h=> x+h≤N+H
 rw [← sum_subset (show S ⊆ Icc 0 N from filter_subset _ _)]
 ·refine Fb S _ (fun h=> x+h) (fun y=>(BJ N H u x y)^2) (fun _=>RC _) ?_ ?_
  ·simp only [S,mem_filter,mem_Icc] at hx ⊢
   intros
   omega
  ·intro h _ k _ he
   exact Nat.add_left_cancel he
 ·intro h hh hout
  have hn:¬ x+h≤N+H:=fun e=>hout (mem_filter.mpr ⟨hh,e⟩)
  suffices BJ N H u x (x+h)=0 by simp [this]
  refine sum_eq_zero fun i hi=>?_
  have ho:x+h-i ∉ Icc 1 N:=by simp only [mem_range,mem_Icc] at hi ⊢; omega
  simp [col,ho]
lemma cs {α:Type*} (S:Finset α) (g:α→ℝ) :
  (∑ i∈S,g i)^2≤(S.card:ℝ)*∑ i∈S,(g i)^2:=by
 simpa using sum_mul_sq_le_sq_mul_sq S (fun _=>(1:ℝ)) g
lemma It (N H:ℕ) (u:ℕ→ℝ) (h:ℕ) :
  ((H:ℝ)*AO N u h)^2≤((N:ℝ)+H)*
   ∑ x∈Icc 1 (N+H),(BJ N H u x (x+h))^2:=by
 have he:(∑ x∈Icc 1 (N+H),BJ N H u x (x+h))=(H:ℝ)*AO N u h:=by
  unfold BJ
  rw [sum_comm]
  have aux (i:ℕ) (hi:i∈range H) :
    ∑ x∈Icc 1 (N+H),col N u i x*col N u i (x+h)=AO N u h:=
   EZ u (mem_range.mp hi).le (Nat.add_comm h i)
  rw [sum_congr rfl aux,sum_const,card_range,RQ]
 rw [← he]
 simpa only [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_add] using
  cs (Icc 1 (N+H)) (fun x=>BJ N H u x (x+h))
theorem Iu {N H:ℕ} (u:ℕ→ℝ) (hp:0<H) (hh:H≤N) :
  (H:ℝ)*(∑ h∈Icc 0 N,AO N u h^2)≤
   4*N*∑ d∈range H,AO N u d^2:=by
 let S:=Icc 1 (N+H)
 let V (d:ℕ):=AO N u d^2
 let D (i j:ℕ):=(∑ x∈S,col N u i x*col N u j x)^2
 have hg:(∑ x∈S,∑ y∈S,BJ N H u x y^2)≤
   2*H*∑ d∈range H,V d:=by
  unfold BJ
  rw [Fa]
  refine tri D V (fun _=>RC _) ?_ ?_
  ·intro i j
   simp only [D,RF]
  ·intro i hi j hj
   have e:=EZ (N:=N) (j:=j) (h:=0) (d:=i-j) u (mem_range.mp hi).le (by omega)
   simp only [Nat.add_zero] at e
   exact RI (·^2) e
 have he:(∑ h∈Icc 0 N,∑ x∈S,BJ N H u x (x+h)^2)≤
   2*H*∑ d∈range H,V d:=by
  rw [sum_comm]
  exact (sum_le_sum fun x hx=>Is N H u x hx).trans hg
 apply le_of_mul_le_mul_left _ (show (0:ℝ)<H by positivity)
 calc
  _=∑ h∈Icc 0 N,((H:ℝ)*AO N u h)^2:=by
   simp only [RV,← mul_sum]
   ring
  _≤((N:ℝ)+H)*(∑ h∈Icc 0 N,∑ x∈S,BJ N H u x (x+h)^2):=by
   rw [mul_sum]
   exact sum_le_sum fun h _=>It N H u h
  _≤((N:ℝ)+N)*(2*H*∑ d∈range H,V d):=
   RG (RB RN (by exact_mod_cast hh)) he
    (sum_nonneg fun _ _=>sum_nonneg fun _ _=>RC _) (by positivity)
  _=_:=by unfold V; ring
def Ac (M:ℕ):Finset ℕ:=(Icc 1 M).filter Odd
lemma Iv (M:ℕ) (f:ℕ→ℝ) (hf:∀ m,f (2*m)=f m) :
  (∑ m∈Icc 1 M,f m)=
   (∑ m∈Icc 1 (M/2),f m)+∑ m∈Ac M,f m:=by
 have e:(∑ n∈Icc 1 M with ¬ Odd n,f n)=∑ m∈Icc 1 (M/2),f m:=by
  refine sum_bij (fun n _=> n/2) ?_ ?_ ?_ ?_
  ·simp only [mem_filter,mem_Icc,Nat.odd_iff]
   intros
   omega
  ·simp only [mem_filter,mem_Icc,Nat.odd_iff]
   intros
   omega
  ·intro m hm
   refine ⟨2*m,?_,by omega⟩
   simp only [mem_filter,mem_Icc,Nat.odd_iff] at hm ⊢
   omega
  ·intro n hn
   have h:2*(n/2)=n:=by
    simp only [mem_filter,Nat.odd_iff] at hn
    omega
   exact (RI f h).symm.trans (hf (n/2))
 rw [← e,SH]
 exact (sum_filter_add_sum_filter_not _ Odd f).symm
lemma Fc (M:ℕ) (f:ℕ→ℝ) (hf:∀ m,f (2*m)=f m) :
  (∑ m∈Icc 1 M,f m)^2≤12*M*∑ m∈Ac M,f m^2:=by
 induction M using Nat.strong_induction_on with
 | h M ih=>
  by_cases hz:M=0
  ·simp [hz]
  have Vl:((Ac M).card:ℝ)≤M:=by
   exact_mod_cast (show (Ac M).card≤M by
    simpa using card_le_card (show Ac M ⊆ Icc 1 M from filter_subset _ _))
  have ht:((M/2:ℕ):ℝ)≤(M:ℝ)/2:=by
   rw [le_div_iff₀ (by norm_num:(0:ℝ)<2)]
   exact_mod_cast Nat.div_mul_le_self M 2
  have hs:Ac (M/2) ⊆ Ac M:=by
   intro m hm
   simp only [Ac,mem_filter,mem_Icc] at hm ⊢
   exact ⟨⟨hm.1.1,by omega⟩,hm.2⟩
  have Vj:(∑ m∈Ac (M/2),f m^2)≤∑ m∈Ac M,f m^2:=
   sum_le_sum_of_subset_of_nonneg hs fun _ _ _=>RC _
  have he:(∑ m∈Icc 1 (M/2),f m)^2≤12*((M:ℝ)/2)*∑ m∈Ac M,f m^2:=by
   refine (ih (M/2) (by omega)).trans ?_
   gcongr
  have ho:(∑ m∈Ac M,f m)^2≤(M:ℝ)*∑ m∈Ac M,f m^2:=
   (cs (Ac M) f).trans (SK Vl (sum_nonneg fun _ _=>RC _))
  rw [Iv M f hf]
  nlinarith only [he,ho,RC
   ((∑ m∈Icc 1 (M/2),f m) - 2*∑ m∈Ac M,f m)]
lemma Fd (n:ℕ) :
  (-1:ℝ)^(Nat.digits 2 (2*n)).sum=(-1:ℝ)^(Nat.digits 2 n).sum:=by
 by_cases hn:n=0
 ·simp [hn]
 rw [Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero hn)]
 simp
def Co (M N H:ℕ) (a:ℕ→ℕ→ℕ→ℝ):ℝ:=
 ∑ m∈Ac M,∑ r∈(Ac M).erase m,
  ∑ h∈Ico 1 H,AO N (a m r) h^2
lemma Fe {u:ℕ→ℝ} (hu:∀ n,|u n|≤1) (N h:ℕ) :
  AO N u h^2≤(N:ℝ)^2:=by
 refine sq_le_sq.mpr ?_
 rw [RP (show (0:ℝ)≤(N:ℝ) by positivity)]
 unfold AO
 refine (abs_sum_le_sum_abs _ _).trans ?_
 calc
  _≤∑ _n∈Icc 1 (N-h),(1:ℝ):=by
   refine sum_le_sum fun n _=>?_
   rw [RR]
   exact (RG (hu _) (hu _) (RH _) RT).trans (by norm_num)
  _≤_:=by simp
lemma Iw {M N H:ℕ} (hH:0<H) (hM:H≤M)
  (a:ℕ→ℕ→ℕ→ℝ) (ha:∀ m r n,|a m r n|≤1) :
  (∑ m∈Ac M,∑ r∈Ac M,∑ h∈range H,AO N (a m r) h^2)≤
   Co M N H a+2*((M:ℝ)*N)^2:=by
 let S:=Ac M
 have Vl:(S.card:ℝ)≤M:=by
  exact_mod_cast (show S.card≤M by
   simpa using card_le_card (show S ⊆ Icc 1 M from filter_subset _ _))
 let E (m r:ℕ):=∑ h∈Ico 1 H,AO N (a m r) h^2
 have h0:(range H).erase 0=Ico 1 H:=by
  ext h
  simp only [mem_erase,mem_range,mem_Ico]
  omega
 have bound (m:ℕ) (hm:m∈S) :
   (∑ r∈S,∑ h∈range H,AO N (a m r) h^2)≤
    (∑ r∈S.erase m,E m r)+2*M*(N:ℝ)^2:=by
  have WQ:E m m≤(M:ℝ)*(N:ℝ)^2:=by
   refine (sum_le_sum fun h _=>Fe (ha m m) N h).trans ?_
   rw [sum_const,RQ,Nat.card_Ico]
   exact SK (by exact_mod_cast (show H-1≤M by omega)) (RC _)
  calc
   _≤∑ r∈S,(E m r+(N:ℝ)^2):=by
    refine sum_le_sum fun r _=>?_
    rw [← sum_erase_add _ _ (mem_range.mpr hH),h0]
    exact RB RN (Fe (ha m r) N 0)
   _≤_:=by
    rw [sum_add_distrib,← sum_erase_add S (E m) hm,sum_const,RQ]
    linarith [SK Vl (RC (N:ℝ))]
 refine (sum_le_sum bound).trans ?_
 rw [sum_add_distrib,sum_const,RQ]
 change Co M N H a+_≤_
 refine RB RN ?_
 refine (SK Vl (by positivity)).trans ?_
 exact le_of_eq (by ring)
def Ff (M N:ℕ) (a:ℕ→ℕ→ℕ→ℝ):ℝ:=
 ∑ m∈Icc 1 M,∑ r∈Icc 1 M,∑ h∈Icc 0 N,|AO N (a m r) h|
lemma Ix {M N H:ℕ} (hH:0<H) (hM:H≤M) (hN:M≤N)
  (a:ℕ→ℕ→ℕ→ℝ) (ha:∀ m r n,|a m r n|≤1)
  (hl:∀ m r,a (2*m) r=a m r) (hr:∀ m r,a m (2*r)=a m r) :
  (H:ℝ)*Ff M N a^2≤
   1152*((M:ℝ)*N)^2*(Co M N H a+2*((M:ℝ)*N)^2):=by
 let S:=Ac M
 let E:=∑ m∈S,∑ r∈S,∑ h∈Icc 0 N,AO N (a m r) h^2
 have e0:0≤E:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>RC _
 let g (m r:ℕ):=∑ h∈Icc 0 N,|AO N (a m r) h|
 have Xm (m:ℕ):(∑ r∈Icc 1 M,g m r)^2≤
   12*M*(((N:ℝ)+1)*∑ r∈S,∑ h∈Icc 0 N,AO N (a m r) h^2):=by
  refine (Fc M (g m) (fun r=>by simp only [g,hr])).trans ?_
  apply SJ _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun r _=>?_
  simpa [g,Nat.card_Icc,sq_abs] using cs (Icc 0 N) (fun h=>|AO N (a m r) h|)
 have hcs:Ff M N a^2≤12*M*(12*M*(((N:ℝ)+1)*E)):=by
  refine (Fc M (fun m=>∑ r∈Icc 1 M,g m r) (fun m=>by simp only [g,hl])).trans ?_
  apply SJ _ (by positivity)
  unfold E
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun m _=>Xm m
 have he:(H:ℝ)*E≤4*N*(Co M N H a+2*((M:ℝ)*N)^2):=by
  refine RW ?_ (SJ (Iw hH hM a ha)
   (show (0:ℝ)≤4*(N:ℝ) by positivity))
  unfold E
  simp only [mul_sum]
  refine sum_le_sum fun m _=>sum_le_sum fun r _=>?_
  simpa only [mul_sum] using Iu (a m r) hH (hM.trans hN)
 have hn:(N:ℝ)+1≤2*N:=by
  have:(1:ℝ)≤N:=by exact_mod_cast (show 1≤N by omega)
  linarith
 calc
  _≤(H:ℝ)*(12*M*(12*M*(2*(N:ℝ)*E))):=by
   apply SJ _ (by positivity)
   refine hcs.trans ?_
   gcongr
  _=12*(M:ℝ)*(12*M*(2*(N:ℝ)))*(H*E):=by ring
  _≤12*(M:ℝ)*(12*M*(2*(N:ℝ)))*(4*N*
    (Co M N H a+2*((M:ℝ)*N)^2)):=
   SJ he (by positivity)
  _=_:=by ring
lemma Iy {x y w h b C δ:ℝ} (hx:0< x) (hc:0<C)
  (hw:0≤ w) (Xn:w≤ x) (hh:x^δ≤ h)
  (he:b≤C*h*x^(2-δ))
  (hy:h*y^2≤1152*w^2*(b+2*w^2)) :
  y≤(1152*(C+2)+1)*x^(2-δ/2):=by
 have hp:0< h:=lt_of_lt_of_le (by positivity) hh
 have hsq:w^2≤ x^2:=by gcongr
 have WQ:x^2≤ h*x^(2-δ):=by
  calc
   _=x^δ*x^(2-δ):=by
    rw [← Real.rpow_add hx,show δ+(2-δ)=(2:ℕ) by push_cast; ring,Real.rpow_natCast]
   _≤_:=SK hh (by positivity)
 have hb:b+2*w^2≤(C+2)*h*x^(2-δ):=by
  linarith only [he,hsq,WQ]
 have VU:1152*(C+2)≤(1152*(C+2)+1)^2:=by nlinarith
 have ht:y^2≤((1152*(C+2)+1)*x^(2-δ/2))^2:=by
  apply le_of_mul_le_mul_left _ hp
  calc
   _≤1152*w^2*((C+2)*h*x^(2-δ)):=hy.trans (SJ hb (by positivity))
   _≤1152*x^2*((C+2)*h*x^(2-δ)):=by gcongr
   _=h*(1152*(C+2)*x^((2-δ/2)*(2:ℕ))):=by
    rw [show (2-δ/2)*((2:ℕ):ℝ)=(2:ℕ)+(2-δ) by push_cast; ring,
     Real.rpow_add hx,Real.rpow_natCast]
    ring
   _≤_:=by
    rw [RV,← Real.rpow_mul_natCast hx.le]
    exact SJ (SK VU (by positivity)) hp.le
 exact le_of_not_gt fun hgt=>ht.not_gt (pow_lt_pow_left₀ hgt (by positivity) (by decide))
def Fg:Prop:=
 ∃ δ:ℝ,0<δ∧∃ C:ℝ,0<C∧
 ∀ X:ℕ,2≤X→
  let U:=⌊(X:ℝ)^(1/32:ℝ)⌋₊
  let t:=fun j:ℕ=>(-1:ℝ)^(Nat.digits 2 j).sum
  ∀ M N:ℕ,U<M→M≤N→M*N≤X→
   ∃ H:ℕ,(X:ℝ)^δ≤H∧H≤M∧
    Co M N H (fun m r n=> t (m*n)*t (r*n))≤C*H*(X:ℝ)^(2-δ)
theorem Iz:Fg→DN.H2:=by
 rintro ⟨δ,hd,C,hc,h⟩
 refine ⟨δ/2,by positivity,1152*(C+2)+1,by positivity,?_⟩
 intro X hx U t M N hm hn hmn
 obtain ⟨H,hh,hM,he⟩:=h X hx M N hm hn hmn
 let a:=fun m r n:ℕ=> t (m*n)*t (r*n)
 have ha (m r n:ℕ):|a m r n|≤1:=by simp [a,t,RR,abs_pow]
 have hH:0<H:=by
  have:(0:ℝ)<H:=lt_of_lt_of_le (by positivity) hh
  exact_mod_cast this
 have hl (m r:ℕ):a (2*m) r=a m r:=by
  funext n
  simp only [a,t,RJ 2,Fd]
 have hr (m r:ℕ):a m (2*r)=a m r:=by
  funext n
  simp only [a,t,RJ 2,Fd]
 exact Iy (by positivity) hc (by positivity) (by exact_mod_cast hmn) hh he
  (Ix hH hM hn a ha hl hr)
end CU
namespace Cf
open Finset CU
def t (j:ℕ):ℝ:=(-1:ℝ)^(Nat.digits 2 j).sum
@[simp] lemma DO (j:ℕ):|t j|=1:=by simp [t,abs_pow]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/reductions/oeis-a292569.R1.lean#L19-L60 (via LTS Wiki)
lemma CV (j k:ℕ):t j=t (j % 2^k)*t (j/2^k):=by
 let n:=j % 2^k
 let m:=j/2^k
 have hn:(Nat.digits 2 n).length≤ k:=
  (Nat.digits_length_le_iff (by decide) n).mpr (Nat.mod_lt _ (by positivity))
 have e:n+2^k*m=j:=Nat.mod_add_div _ _
 change t j=t n*t m
 by_cases hm:m=0
 ·rw [hm] at e
  simp only [RZ,add_zero] at e
  rw [e,hm]
  simp [t]
 have ha:=Nat.digits_append_zeroes_append_digits (b:=2) (n:=n)
  (k:=k - (Nat.digits 2 n).length) (by decide) (Nat.pos_of_ne_zero hm)
 rw [Nat.add_sub_of_le hn,e] at ha
 unfold t
 rw [← ha,List.sum_append,List.sum_append]
 simp [pow_add]
def BK (Q m n h:ℕ):ℝ:=(↑(m*(n+h)/Q):ℝ) - ↑(m*n/Q)
lemma Qw (Q m n h:ℕ):0≤BK Q m n h:=by
 unfold BK
 exact sub_nonneg.mpr (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/proofs/ZagierMZV.zagier_conjecture.R1.H3.R1.H2.R1.H1.lean#L64-L83 (via LTS Wiki)
lemma IA (g:ℕ→ℝ) (hg:Monotone g) (h0:∀ n,0≤ g n) {N h:ℕ} (hh:h≤N) :
  ∑ n∈Icc 1 (N-h),(g (n+h) - g n)≤ h*g N:=by
 let A (n:ℕ):=g (n+1)
 have e:(∑ n∈Icc 1 (N-h),(g (n+h) - g n))=
   ∑ n∈range (N-h),(A (h+n) - A n):=by
  refine sum_bij (fun n _=> n-1) ?_ ?_ ?_ ?_
  ·simp only [mem_Icc,mem_range]; intros; omega
  ·simp only [mem_Icc]; intros; omega
  ·intro n hn
   refine ⟨n+1,?_,by omega⟩
   simp only [mem_Icc,mem_range] at hn ⊢
   omega
  ·intro n hn
   simp only [mem_Icc] at hn
   unfold A
   rw [show h+(n-1)+1=n+h by omega,show n-1+1=n by omega]
 have he:=sum_range_add A h (N-h)
 have hf:=sum_range_add A (N-h) h
 rw [Nat.add_sub_of_le hh] at he
 rw [Nat.sub_add_cancel hh] at hf
 have hu:∑ i∈range h,A (N-h+i)≤ h*g N:=by
  simpa using (sum_le_sum (s:=range h) (f:=fun i=>A (N-h+i)) (g:=fun _=> g N)
   fun i hi=>hg (show N-h+i+1≤N by have:=mem_range.mp hi; omega))
 rw [e,sum_sub_distrib]
 linarith only [he,hf,hu,show 0≤∑ i∈range h,A i from sum_nonneg fun i _=>h0 _]
def row (h m n:ℕ):=t (m*(n+h))*t (m*n)
def low (Q h m n:ℕ):=t (m*(n+h) % Q)*t (m*n % Q)
@[simp] lemma Fh (h m n:ℕ):|row h m n|=1:=by simp [row,RR]
@[simp] lemma abs_low (Q h m n:ℕ):|low Q h m n|=1:=by simp [low,RR]
lemma BQ (k m n h:ℕ) :
  |row h m n - low (2^k) h m n|≤2*BK (2^k) m n h:=by
 by_cases he:m*(n+h)/2^k=m*n/2^k
 ·have hsq:t (m*n/2^k)^2=1:=by rw [← sq_abs,DO,one_pow]
  have heq:row h m n=low (2^k) h m n:=by
   rw [row,CV (m*(n+h)) k,CV (m*n) k,he,low]
   rw [mul_mul_mul_comm,← sq,hsq,RU]
  simp [heq,BK,he]
 ·have hm:m*n/2^k< m*(n+h)/2^k:=
   lt_of_le_of_ne (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) (Ne.symm he)
  have hu:1≤BK (2^k) m n h:=by
   unfold BK
   rw [le_sub_iff_add_le,SH]
   exact_mod_cast hm
  refine (abs_sub _ _).trans ?_
  rw [Fh,abs_low]
  linarith
lemma Fi {N H M k h m:ℕ} (hH:0<H) (hM:0<M) (hm:m≤M)
  (hh:h≤H) (hn:h≤N) (hq:M*H^2≤2^k) :
  (∑ n∈Icc 1 (N-h),|row h m n - low (2^k) h m n|)≤2*N/H:=by
 have hw:∑ n∈Icc 1 (N-h),BK (2^k) m n h≤
   (h:ℝ)*(↑(m*N/2^k):ℝ):=by
  refine IA (fun n=>(↑(m*n/2^k):ℝ)) ?_ (fun _=>by positivity) hn
  exact fun i j hij=>Nat.cast_le.mpr (Nat.div_le_div_right (Nat.mul_le_mul_left _ hij))
 have hs:h*(m*N/2^k)*H≤N:=by
  apply le_of_mul_le_mul_left _ hM
  calc
   _≤M*(H*(m*N/2^k)*H):=by gcongr
   _=(M*H^2)*(m*N/2^k):=by ring
   _≤2^k*(m*N/2^k):=Nat.mul_le_mul_right _ hq
   _≤ m*N:=Nat.mul_div_le _ _
   _≤M*N:=Nat.mul_le_mul_right _ hm
 refine (sum_le_sum fun n _=>BQ k m n h).trans ?_
 rw [← mul_sum,le_div_iff₀ (by positivity)]
 have hr:(h:ℝ)*(↑(m*N/2^k):ℝ)*H≤N:=by exact_mod_cast hs
 linarith only [SK hw (Nat.cast_nonneg H),hr]
def AI (T:Finset ℕ) (A:ℕ→ℕ→ℝ) (m r:ℕ):ℝ:=
 ∑ n∈T,A m n*A r n
def Bs (S T:Finset ℕ) (A:ℕ→ℕ→ℝ):ℝ:=
 ∑ m∈S,∑ r∈S,AI T A m r^2
lemma Fj (S T:Finset ℕ) (A:ℕ→ℕ→ℝ) :
 Bs S T A=Bs T S (fun n m=>A m n):=Fa S T (fun n m=>A m n)
lemma Fk (N h m r:ℕ) (A:ℕ→ℕ→ℝ) (ha:∀ i j,|A i j|=1) :
  |AI (Icc 1 (N-h)) A m r|≤N:=by
 unfold AI
 refine (abs_sum_le_sum_abs _ _).trans ?_
 simp [RR,ha]
lemma IB {N H M k h m r:ℕ} (hH:0<H) (hM:0<M) (hm:m≤M) (hr:r≤M)
  (hh:h≤H) (hn:h≤N) (hq:M*H^2≤2^k) :
  |AI (Icc 1 (N-h)) (row h) m r - AI (Icc 1 (N-h)) (low (2^k) h) m r|≤
   4*N/H:=by
 let A:=row h
 let B:=low (2^k) h
 have step (n:ℕ):|A m n*A r n - B m n*B r n|≤
   |A m n-B m n|+|A r n-B r n|:=by
  rw [show A m n*A r n - B m n*B r n=
   (A m n - B m n)*A r n+B m n*(A r n - B r n) by ring]
  refine (abs_add_le _ _).trans ?_
  simp [RR,A,B]
 unfold AI
 rw [← sum_sub_distrib]
 refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _=>step n).trans ?_)
 rw [sum_add_distrib]
 refine (RB (Fi hH hM hm hh hn hq) (Fi hH hM hr hh hn hq)).trans ?_
 exact le_of_eq (by ring)
lemma IC {N H M k h m r:ℕ} (hH:0<H) (hM:0<M) (hm:m≤M) (hr:r≤M)
  (hh:h≤H) (hn:h≤N) (hq:M*H^2≤2^k) :
  AI (Icc 1 (N-h)) (row h) m r^2≤
   AI (Icc 1 (N-h)) (low (2^k) h) m r^2+8*(N:ℝ)^2/H:=by
 let a:=AI (Icc 1 (N-h)) (row h) m r
 let b:=AI (Icc 1 (N-h)) (low (2^k) h) m r
 have hp:|a+b|≤(N:ℝ)+N:=
  (abs_add_le _ _).trans (RB (Fk N h m r _ (Fh h))
   (Fk N h m r _ (abs_low (2^k) h)))
 rw [SH,← sub_le_iff_le_add,sq_sub_sq,RF]
 refine (le_abs_self _).trans ?_
 rw [RR]
 exact (RG (IB hH hM hm hr hh hn hq) hp (RH _) (by positivity)).trans
  (le_of_eq (by ring))
lemma ID {N H M k h:ℕ} (hH:0<H) (hM:H≤M) (hmn:M≤N)
  (hh:h≤H) (hq:M*H^2≤2^k) :
  Bs (Ac M) (Icc 1 (N-h)) (row h)≤
   Bs (Ac M) (Icc 1 (N-h)) (low (2^k) h)+8*((M:ℝ)*N)^2/H:=by
 let S:=Ac M
 have hb (m:ℕ) (hm:m∈S):m≤M:=(mem_Icc.mp (mem_filter.mp hm).1).2
 have Vl:(S.card:ℝ)≤M:=by
  exact_mod_cast (show S.card≤M by
   simpa using card_le_card (show S ⊆ Icc 1 M from filter_subset _ _))
 unfold Bs
 refine (sum_le_sum fun m hm=>sum_le_sum fun r hr=>
  IC hH (lt_of_lt_of_le hH hM) (hb m hm) (hb r hr) hh
   (hh.trans (hM.trans hmn)) hq).trans ?_
 simp only [sum_add_distrib,sum_const,RQ]
 apply RB RN
 calc
  _≤(M:ℝ)*(M*(8*(N:ℝ)^2/H)):=by
   change (S.card:ℝ)*(S.card*_)≤_
   gcongr
  _=_:=by ring
lemma IE {S U:Finset ℕ} (T:Finset ℕ) (A:ℕ→ℕ→ℝ) (hs:S ⊆ U) :
  Bs S T A≤Bs U T A:=by
 refine (sum_le_sum fun m _=>sum_le_sum_of_subset_of_nonneg
  (f:=fun r=>AI T A m r^2) hs (fun _ _ _=>RC _)).trans ?_
 exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _=>sum_nonneg fun _ _=>RC _
lemma DP (Q h m n:ℕ):low Q h m (n%Q)=low Q h m n:=by
 unfold low
 have he:n%Q+h ≡ n+h [MOD Q]:=(Nat.mod_modEq n Q).add_right h
 rw [show (m*(n%Q+h)) % Q=(m*(n+h)) % Q from he.mul_left m,Nat.mul_mod_mod]
lemma Fl {N q:ℕ} (hq:0< q) (h:ℕ) (f:ℕ→ℝ)
  (hf:∀ n,0≤ f n) (hp:∀ n,f (n%q)=f n) :
  ∑ n∈Icc 1 (N-h),f n≤(((N/q:ℕ):ℝ)+1)*∑ a∈range q,f a:=by
 let S:=Icc 1 (N-h)
 let e:=fun n:ℕ=>(n/q,n%q)
 have he:Set.InjOn e S:=by
  intro n _ m _ hnm
  have hd:=RI Prod.fst hnm
  have hr:=RI Prod.snd hnm
  dsimp [e] at hd hr
  calc
   _=n%q+q*(n/q):=(Nat.mod_add_div n q).symm
   _=_:=by rw [hd,hr,Nat.mod_add_div]
 have hi:S.image e ⊆ range (N/q+1)×ˢ range q:=by
  intro p hp
  obtain ⟨n,hn,rfl⟩:=mem_image.mp hp
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right ((mem_Icc.mp hn).2.trans (Nat.sub_le ..)))),
   mem_range.mpr (Nat.mod_lt _ hq)⟩
 calc
  _=∑ p∈S.image e,f p.2:=by
   rw [sum_image he]
   simp only [S,e,hp]
  _≤∑ p∈range (N/q+1)×ˢ range q,f p.2:=
   sum_le_sum_of_subset_of_nonneg hi fun _ _ _=>hf _
  _=_:=by simp [sum_product]
def BL (q h:ℕ):=Bs (Ac q) (range q) (low q h)
lemma IF {M N q:ℕ} (hq:0< q) (hm:M≤ q) (h:ℕ) :
  Bs (Ac M) (Icc 1 (N-h)) (low q h)≤
   (((N/q:ℕ):ℝ)+1)^2*BL q h:=by
 have hs:Ac M ⊆ Ac q:=by
  intro m Vs
  simp only [Ac,mem_filter,mem_Icc] at Vs ⊢
  exact ⟨⟨Vs.1.1,Vs.1.2.trans hm⟩,Vs.2⟩
 refine (IE _ _ hs).trans ?_
 unfold BL
 rw [Fj,Fj (Ac q) (range q)]
 let g (x y:ℕ):=(∑ m∈Ac q,low q h m x*low q h m y)^2
 have e (x:ℕ):∑ y∈Icc 1 (N-h),g x y≤
   (((N/q:ℕ):ℝ)+1)*∑ y∈range q,g x y:=
  Fl hq h (g x) (fun _=>RC _) (fun _=>by simp only [g,DP])
 have w:(∑ x∈Icc 1 (N-h),∑ y∈range q,g x y)≤
   (((N/q:ℕ):ℝ)+1)*∑ x∈range q,∑ y∈range q,g x y:=
  Fl hq h _ (fun _=>sum_nonneg fun _ _=>RC _)
   (fun _=>by simp only [g,DP])
 refine (sum_le_sum fun x _=> e x).trans ?_
 rw [← mul_sum,sq,RJ]
 exact SJ w (by positivity)
lemma IG {N M H q:ℕ} (hh:0<H) (hmn:M≤N) (hq:q≤2*(M*H^2)) :
  (((N/q:ℕ):ℝ)+1)*(q:ℝ)^2≤6*((M:ℝ)*N)*(H:ℝ)^4:=by
 have hc:(N/q+1)*q^2≤6*(M*N)*H^4:=by
  have hq':q≤2*(N*H^2):=
   hq.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmn))
  have hn:N≤N*H^2:=Nat.le_mul_of_pos_right _ (by positivity)
  calc
   _=(N/q*q+q)*q:=by ring
   _≤(3*(N*H^2))*(2*(M*H^2)):=by
    exact Nat.mul_le_mul (by have:=Nat.div_mul_le_self N q; omega) hq
   _=_:=by ring
 exact_mod_cast hc
lemma IH {x q H A C ε δ:ℝ} (hx:1≤ x) (hq:0< q)
  (hH:0<H) (hA:0≤A) (hC:0<C)
  (h1:x^δ≤H) (h2:H≤2*x^δ) (h3:x^(9*δ)≤ q^ε)
  (ha:A*q^2≤6*x*H^4) :
  A^2*(C*q^(4-ε))+8*x^2/H≤(18432*C+8)*x^(2-δ):=by
 have xp:0< x:=by linarith
 have hs:H^9≤512*q^ε:=by
  calc
   _≤(2*x^δ)^9:=by gcongr
   _=512*x^(9*δ):=by
    rw [RV,← Real.rpow_mul_natCast xp.le]
    norm_num [RF]
   _≤_:=by gcongr
 have hc:H*(A^2*(C*q^(4-ε)))≤18432*C*x^2:=by
  rw [Real.rpow_sub hq,Real.rpow_ofNat]
  calc
   _=C*(A*q^2)^2*H/q^ε:=by ring
   _≤C*(6*x*H^4)^2*H/q^ε:=by gcongr
   _=36*C*x^2*H^9/q^ε:=by ring
   _≤36*C*x^2*(512*q^ε)/q^ε:=by gcongr
   _=_:=by field_simp; ring
 apply le_of_mul_le_mul_left _ hH
 calc
  _≤(18432*C+8)*x^2:=by
   rw [mul_add H,mul_div_cancel₀ _ hH.ne']
   linarith
  _=x^δ*((18432*C+8)*x^(2-δ)):=by
   rw [mul_left_comm,← Real.rpow_add xp,
    show δ+(2-δ)=(2:ℕ) by push_cast; ring,Real.rpow_natCast]
  _≤_:=by gcongr
lemma II {X M:ℕ} {ε δ:ℝ} (hx:1≤(X:ℝ))
  (hm:⌊(X:ℝ)^(1/32:ℝ)⌋₊<M)
  (hd:0<δ) (he:0<ε) (hδ:δ≤1/32) (hl:9*δ≤1/32*ε) :
  ∃ H k:ℕ,let q:=2^k
   0<H∧H≤M∧M*H^2≤ q∧q≤2*(M*H^2)∧
   (X:ℝ)^δ≤H∧(H:ℝ)≤2*(X:ℝ)^δ∧
   (X:ℝ)^(9*δ)≤(q:ℝ)^ε∧∀ h:ℕ,h<H→(h:ℝ)≤(q:ℝ)^ε:=by
 let H:=⌊(X:ℝ)^δ⌋₊+1
 have hp:0<H:=Nat.succ_pos _
 have hM:H≤M:=Nat.lt_of_le_of_lt
  (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx hδ)) hm
 let k:=(Nat.log 2 (M*H^2)).succ
 let q:ℕ:=2^k
 have hq:M*H^2≤ q:=(Nat.lt_pow_succ_log_self (by decide:1<2) (M*H^2)).le
 have hqb:q≤2*(M*H^2):=by
  have:0<M:=hp.trans_le hM
  unfold q k
  rw [pow_succ,RF]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by positivity))
 have hw:(X:ℝ)^(9*δ)≤(q:ℝ)^ε:=by
  calc
   _≤(X:ℝ)^((1/32:ℝ)*ε):=Real.rpow_le_rpow_of_exponent_le hx hl
   _=((X:ℝ)^(1/32:ℝ))^ε:=Real.rpow_mul (by positivity) _ _
   _≤(M:ℝ)^ε:=Real.rpow_le_rpow (by positivity) (Nat.lt_of_floor_lt hm).le he.le
   _≤(q:ℝ)^ε:=Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (Nat.le_mul_of_pos_right M (by positivity)).trans hq) he.le
 refine ⟨H,k,hp,hM,hq,hqb,?_,?_,hw,?_⟩
 ·simpa [H] using (Nat.lt_floor_add_one ((X:ℝ)^δ)).le
 ·unfold H
  push_cast
  linarith [Nat.floor_le (show 0≤(X:ℝ)^δ by positivity),Real.one_le_rpow hx hd.le]
 ·intro h hh
  have hu:h≤⌊(X:ℝ)^δ⌋₊:=Nat.le_of_lt_succ hh
  exact ((Nat.le_floor_iff (by positivity)).mp hu).trans
   ((Real.rpow_le_rpow_of_exponent_le hx (by linarith:δ≤9*δ)).trans hw)
def Fm:Prop:=
 ∃ ε:ℝ,0<ε∧∃ C:ℝ,0<C∧
  ∀ k h:ℕ,0< h→(h:ℝ)≤((2^k:ℕ):ℝ)^ε→
   BL (2^k) h≤C*((2^k:ℕ):ℝ)^(4-ε)
lemma IJ {M N H:ℕ} (K:ℝ) (hk:0≤K)
  (he:∀ h∈Ico 1 H,Bs (Ac M) (Icc 1 (N-h)) (row h)≤K) :
  Co M N H (fun m r n=> t (m*n)*t (r*n))≤H*K:=by
 let S:=Ac M
 let R (m r h:ℕ):=AI (Icc 1 (N-h)) (row h) m r^2
 have id (m r h:ℕ) :
   AO N (fun n=> t (m*n)*t (r*n)) h=AI (Icc 1 (N-h)) (row h) m r:=by
  refine sum_congr rfl fun n _=>?_
  unfold row
  ring
 unfold Co
 simp only [id]
 calc
  _≤∑ m∈S,∑ r∈S,∑ h∈Ico 1 H,R m r h:=by
   exact sum_le_sum fun m _=>sum_le_sum_of_subset_of_nonneg (erase_subset m S)
    fun _ _ _=>sum_nonneg fun _ _=>RC _
  _=∑ h∈Ico 1 H,Bs S (Icc 1 (N-h)) (row h):=by
   have e:=sum_comm (s:=S×ˢ S) (t:=Ico 1 H) (f:=fun p h=>R p.1 p.2 h)
   simpa only [sum_product,Bs,R] using e
  _≤∑ _h∈Ico 1 H,K:=sum_le_sum he
  _≤_:=by
   rw [sum_const,RQ,Nat.card_Ico]
   exact SK (by exact_mod_cast Nat.sub_le H 1) hk
theorem IK:Fm→Fg:=by
 rintro ⟨ε,hε,C,hc,h⟩
 let δ:=min (1/32:ℝ) (ε/288)
 have hd:0<δ:=by unfold δ; positivity
 refine ⟨δ,hd,18432*C+8,by positivity,?_⟩
 intro X hx U AX M N hm hn hmn
 have hx1:1≤(X:ℝ):=by exact_mod_cast (show 1≤X by omega)
 obtain ⟨H,k,hH,hmH,hq,hq2,hxH,hHx,Vd,Ws⟩:=II hx1 hm hd hε
  (min_le_left _ _) (by linarith [show δ≤ε/288 from SD _ _])
 let q:ℕ:=2^k
 have hqp:0< q:=by unfold q; positivity
 have hmQ:M≤ q:=(Nat.le_mul_of_pos_right _ (show 0<H^2 by positivity)).trans hq
 have Wt:(M:ℝ)*N≤X:=by exact_mod_cast hmn
 refine ⟨H,hxH,hmH,?_⟩
 rw [mul_right_comm (18432*C+8),RF _ (H:ℝ)]
 apply IJ _ (by positivity)
 intro d hd'
 obtain ⟨hd1,hdH⟩:=mem_Ico.mp hd'
 have hcq:BL q d≤C*(q:ℝ)^(4-ε):=h k d hd1 (Ws d hdH)
 have ha:(((N/q:ℕ):ℝ)+1)*(q:ℝ)^2≤6*X*(H:ℝ)^4:=by
  refine (IG hH hn hq2).trans ?_
  gcongr
 refine (ID hH hmH hn hdH.le hq).trans ?_
 refine RW ?_ (IH hx1 (show 0<(q:ℝ) by positivity)
  (by positivity) (by positivity) hc hxH hHx Vd ha)
 exact RB ((IF hqp hmQ d).trans
  (SJ hcq (RC _))) (by gcongr)
lemma DQ (S:Finset ℕ) {q u:ℕ} (hc:Nat.Coprime q u)
  (hb:∀ x∈S,x< q) (hi:∀ x∈S,u*x%q∈S) (f:ℕ→ℝ) :
  (∑ x∈S,f (u*x%q))=∑ x∈S,f x:=by
 let g:=fun x=> u*x%q
 have he:Set.InjOn g S:=by
  intro x hx y hy h
  exact (Nat.ModEq.cancel_left_of_coprime hc h).eq_of_lt_of_lt (hb x hx) (hb y hy)
 have Xo:S.image g=S:=by
  apply eq_of_subset_of_card_le _ (card_image_of_injOn he).ge
  intro n hn
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hn
  exact hi x hx
 exact (sum_image (f:=f) he).symm.trans (by rw [Xo])
lemma IL (q u h m n:ℕ) :
  low q (h*u) m (u*n%q)=low q h (u*m%q) n:=by
 rw [DP,low,low,Nat.mod_mul_mod,Nat.mod_mul_mod]
 rw [show m*(u*n+h*u)=u*m*(n+h) by ring,show m*(u*n)=u*m*n by ring]
theorem IM (k h:ℕ) {u:ℕ} (hu:Odd u) :
  BL (2^k) (h*u)=BL (2^k) h:=by
 by_cases hk:k=0
 ·simp [hk,BL,Bs,AI,low,Nat.mod_one]
 let q:=2^k
 have hq:0< q:=by unfold q; positivity
 have Vo:2∣q:=dvd_pow_self _ hk
 have hc:Nat.Coprime q u:=(Nat.coprime_two_left.mpr hu).pow_left k
 have hb (m:ℕ) (hm:m∈Ac q):m< q:=by
  obtain ⟨h1,h2⟩:=mem_filter.mp hm
  refine lt_of_le_of_ne (mem_Icc.mp h1).2 ?_
  rintro rfl
  have:=Nat.mod_eq_zero_of_dvd Vo
  rw [Nat.odd_iff] at h2
  omega
 have hi (m:ℕ) (hm:m∈Ac q):u*m%q∈Ac q:=by
  have he:Odd (u*m%q):=by
   rw [Nat.odd_iff]
   have Vr:u*m%q%2=(u*m)%2:=(Nat.mod_modEq (u*m) q).of_dvd Vo
   rw [Vr]
   exact Nat.odd_iff.mp (hu.mul (mem_filter.mp hm).2)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by rw [Nat.odd_iff] at he; omega,(Nat.mod_lt _ hq).le⟩,he⟩
 have eq (m r:ℕ) :
   AI (range q) (low q (h*u)) m r=
    AI (range q) (low q h) (u*m%q) (u*r%q):=by
  unfold AI
  rw [← DQ (range q) hc (fun _=>mem_range.mp) (fun _ _=>mem_range.mpr (Nat.mod_lt _ hq))]
  simp only [IL]
 let F (m r:ℕ):=AI (range q) (low q h) m r^2
 change (∑ m∈Ac q,∑ r∈Ac q,AI (range q) (low q (h*u)) m r^2)=
  ∑ m∈Ac q,∑ r∈Ac q,F m r
 simp only [eq]
 refine Eq.trans ?_ (DQ (Ac q) hc hb hi (fun m=>∑ r∈Ac q,F m r))
 exact sum_congr rfl fun m _=>DQ (Ac q) hc hb hi (F (u*m%q))
def Fn:Prop:=
 ∃ ε:ℝ,0<ε∧∃ C:ℝ,0<C∧
  ∀ k j:ℕ,((2^j:ℕ):ℝ)≤((2^k:ℕ):ℝ)^ε→
   BL (2^k) (2^j)≤C*((2^k:ℕ):ℝ)^(4-ε)
theorem IN:Fn→Fm:=by
 rintro ⟨ε,he,C,hc,h⟩
 refine ⟨ε,he,C,hc,?_⟩
 intro k d hd hdq
 obtain ⟨j,u,hu,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hd.ne'
 rw [IM k _ hu]
 have Vm:0< u:=by by_contra! hn; simp [show u=0 by omega] at hd
 exact h k j ((show ((2^j:ℕ):ℝ)≤(↑(2^j*u:ℕ):ℝ) by
  exact_mod_cast Nat.le_mul_of_pos_right (2^j) Vm).trans hdq)
end Cf
namespace Cy
open Finset Cf
open scoped BigOperators
abbrev Pt:=ℕ×ℕ×ℕ×ℕ
abbrev BA:=Fin 8→ℕ
def box (b:ℕ):Finset Pt:=range b×ˢ range b×ˢ range b×ˢ range b
def Cp (b:ℕ) (l w:Pt):Pt:=
 (l.1+b*w.1,l.2.1+b*w.2.1,l.2.2.1+b*w.2.2.1,l.2.2.2+b*w.2.2.2)
def At (p:Pt):BA:=
 let x:=p.1
 let a:=p.2.1
 let b:=p.2.2.1
 let c:=p.2.2.2
 ![x,x+a,x+b,x+a+b,x+c,x+a+c,x+b+c,x+a+b+c]
def T (b n:ℕ):ℝ:=t (n % b)
def AX (b:ℕ) (r:BA) (p:Pt):ℝ:=
 ∏ i,T b (At p i+r i)
noncomputable def Bf (b:ℕ) (r:BA):ℝ:=𝔼 p∈box b,AX b r p
def BQ (l:Pt) (r:BA):BA:=fun i=>(At l i+r i)/32
lemma Fo (b:ℕ):(box b).card=b^4:=by
 simp only [box,card_product,card_range]
 ring
lemma IP (l w:Pt) (i:Fin 8) :
  At (Cp 32 l w) i=At l i+32*At w i:=by
 fin_cases i<;>simp [At,Cp]<;>omega
lemma IQ {l:Pt} (hl:l∈box 32) {r:BA} (hr:∀ i,r i<4) (i:Fin 8) :
  BQ l r i<4:=by
 have h:=hr i
 simp only [box,mem_product,mem_range] at hl
 unfold BQ
 fin_cases i<;>simp [At] at h ⊢<;>omega
lemma IR (k n:ℕ) (b:ℕ) :
  T (2^k*b) n=T (2^k) n*T b (n/2^k):=by
 unfold T
 rw [CV (n%(2^k*b)) k,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
lemma IS (b:ℕ) (r:BA) (l w:Pt) :
  AX (32*b) r (Cp 32 l w)=AX 32 r l*AX b (BQ l r) w:=by
 unfold AX
 rw [← prod_mul_distrib]
 refine prod_congr rfl fun i _=>?_
 rw [IP,show At l i+32*At w i+r i=
   At l i+r i+32*At w i by omega]
 rw [show (32:ℕ)=2^5 by decide,IR]
 norm_num [Nat.add_mul_div_left,Nat.add_mul_mod_self_left,BQ,T,SH]
lemma IT (b:ℕ) (f:Pt→ℝ) :
  (𝔼 p∈box (32*b),f p)=𝔼 l∈box 32,𝔼 w∈box b,f (Cp 32 l w):=by
 let bot:Pt→Pt:=fun p=>(p.1%32,p.2.1%32,p.2.2.1%32,p.2.2.2%32)
 let top:Pt→Pt:=fun p=>(p.1/32,p.2.1/32,p.2.2.1/32,p.2.2.2/32)
 symm
 rw [← expect_product' (box 32) (box b)]
 refine expect_bij' (fun p _=>Cp 32 p.1 p.2) (fun p _=>(bot p,top p)) ?_ ?_ ?_ ?_ ?_
 ·simp only [box,mem_product,mem_range,Cp]
  intros
  omega
 ·simp only [box,mem_product,mem_range,bot,top]
  intros
  omega
 ·rintro ⟨⟨x,a,b,c⟩,⟨y,d,e,g⟩⟩ hp
  simp only [box,mem_product,mem_range] at hp
  simp only [Cp,bot,top,Prod.mk.injEq]
  omega
 ·rintro ⟨x,a,b,c⟩ _
  simp only [Cp,bot,top,Nat.mod_add_div]
 ·intros; rfl
lemma EX (b:ℕ) (r:BA) :
  Bf (32*b) r=𝔼 l∈box 32,AX 32 r l*Bf b (BQ l r):=by
 unfold Bf
 rw [IT]
 refine expect_congr rfl fun l _=>?_
 simp only [IS,mul_expect]
def p₀:Pt:=(0,0,0,0)
def p₁:Pt:=(4,4,4,4)
def CI:Pt:=(1,1,1,1)
lemma Fp (i:Fin 8):At CI i≤4∧
  At p₀ i=0∧At p₁ i=4*At CI i:=by
 fin_cases i<;>decide
lemma IU:(∏ i,t (At CI i))=-1:=by
 simp only [Fin.prod_univ_succ,At,CI,Matrix.cons_val_zero,Matrix.cons_val_succ]
 norm_num [t,Nat.digits_of_two_le_of_pos,Nat.digits_zero]
lemma IV (r:BA) (hr:∀ i,r i<4) :
  BQ p₁ r=BQ p₀ r∧AX 32 r p₁=-AX 32 r p₀:=by
 constructor
 ·funext i
  have:=Fp i
  have:=hr i
  unfold BQ
  omega
 ·have h (i:Fin 8):T 32 (At p₁ i+r i)=
    t (At CI i)*T 32 (At p₀ i+r i):=by
   obtain ⟨hi,h0,h1⟩:=Fp i
   have:=hr i
   unfold T
   rw [h0,zero_add,Nat.mod_eq_of_lt (show At p₁ i+r i<32 by omega),
    Nat.mod_eq_of_lt (show r i<32 by omega),CV (At p₁ i+r i) 2,
    show (At p₁ i+r i) % 2^2=r i by omega,
    show (At p₁ i+r i)/2^2=At CI i by omega,RF]
  simp only [AX,h,prod_mul_distrib,IU,neg_one_mul]
lemma Fq (b:ℕ) (r:BA) (p:Pt):|AX b r p|=1:=by
 simp [AX,T,abs_prod]
noncomputable def BW:ℝ:=1 - 2/32^4
lemma IW {f:Pt→ℝ} {B:ℝ} {W:Finset Pt} (hw:W.card=32^4)
  (h0:p₀∈W) (h1:p₁∈W.erase p₀) (h:∀ p∈W,|f p|≤B)
  (hc:f p₁=-f p₀):|𝔼 p∈W,f p|≤BW*B:=by
 let S:=(W.erase p₀).erase p₁
 have hs:S.card=32^4 - 2:=by
  unfold S
  rw [card_erase_of_mem h1,card_erase_of_mem h0,hw]
  decide
 have e:∑ p∈W,f p=∑ p∈S,f p:=by
  rw [← sum_erase_add _ f h0,← sum_erase_add _ f h1,hc]
  unfold S
  ring
 have hu:|∑ p∈S,f p|≤S.card*B:=by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s:=S) (f:=fun p=>|f p|) (g:=fun _=>B)
   fun p hp=> h p (mem_of_mem_erase (mem_of_mem_erase hp)))
 rw [expect_eq_sum_div_card,e,hw,abs_div,RP (show 0≤((↑(32^4:ℕ)):ℝ) by positivity)]
 refine (div_le_div_of_nonneg_right hu (by positivity)).trans ?_
 rw [hs]
 norm_num [BW]
 linarith
lemma IX {k:ℕ} {B:ℝ} (hB:∀ r:BA,(∀ i,r i<4)→|Bf k r|≤B)
  (r:BA) (hr:∀ i,r i<4):|Bf (32*k) r|≤BW*B:=by
 rw [EX]
 refine IW (Fo _) (by simp [p₀,box]) (by simp [p₀,p₁,box]) ?_ ?_
 ·intro p hp
  rw [RR,Fq,RL]
  exact hB _ (IQ hp hr)
 ·obtain ⟨he,ho⟩:=IV r hr
  rw [he,ho,neg_mul]
theorem decay:∃ γ:ℝ,0<γ∧∃ B:ℝ,0<B∧∀ k:ℕ,∀ r:BA,
  (∀ i,r i<4)→|Bf (2^k) r|≤B*((2^k:ℕ):ℝ)^(-γ):=by
 have Vm:0<BW:=by norm_num [BW]
 have hlt:BW<1:=by norm_num [BW]
 let γ:=-Real.logb 32 BW
 have hγ:0<γ:=neg_pos.mpr (Real.logb_neg (by norm_num) Vm hlt)
 have he:(32:ℝ)^(-γ)=BW:=by
  unfold γ
  rw [neg_neg,Real.rpow_logb (by norm_num) (by norm_num) Vm]
 refine ⟨γ,hγ,BW⁻¹,by positivity,?_⟩
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih=>
  intro r hr
  by_cases hl:5≤ k
  ·have hk:2^k=32*2^(k-5):=by
    calc
     _=2^(5+(k-5)):=by rw [Nat.add_sub_of_le hl]
     _=_:=by rw [pow_add]; norm_num
   rw [hk]
   refine (IX (ih (k-5) (by omega)) r hr).trans ?_
   rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
   norm_num only [Nat.cast_ofNat]
   rw [he]
   exact le_of_eq (by ring)
  ·have hm:|Bf (2^k) r|≤1:=by
    unfold Bf
    refine (abs_expect_le _ _).trans ?_
    refine expect_le ?_ (fun p _=>(Fq _ _ p).le)
    rw [← card_pos,Fo]
    positivity
   have hk:((2^k:ℕ):ℝ)≤32:=by
    exact_mod_cast (show 2^k≤32 from pow_le_pow_right₀ (by norm_num:1≤(2:ℕ))
     (show k≤5 by omega))
   apply hm.trans
   rw [← div_eq_inv_mul,le_div_iff₀ Vm,RL,← he]
   exact Real.rpow_le_rpow_of_nonpos (by positivity) hk (neg_nonpos.mpr hγ.le)
end Cy
namespace Cq
open Finset
open scoped BigOperators
variable {G H:Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
def delta (u:G) (f:G→ℝ) (x:G):=f x*f (x+u)
lemma translate (u:G) (f:G→ℝ):(𝔼 x,f (x+u))=𝔼 x,f x:=
 Fintype.expect_equiv (Equiv.addRight u) _ _ fun _=>rfl
lemma Do (f:G→ℝ):(𝔼 x,f x)^2≤𝔼 x,(f x)^2:=by
 let m:=𝔼 x,f x
 have h:0≤𝔼 x,((f x)^2 - f x*(2*m)+m^2):=
  expect_nonneg fun x _=>by nlinarith [RC (f x - m)]
 rw [expect_add_distrib,expect_sub_distrib,← expect_mul,expect_const univ_nonempty] at h
 dsimp [m] at h
 nlinarith
lemma IZ (f:G→ℝ):(𝔼 x,f x)^4≤𝔼 x,(f x)^4:=by
 simp only [show (4:ℕ)=2*2 by decide,pow_mul]
 exact (pow_le_pow_left₀ (RC _) (Do f) 2).trans (Do fun x=> f x^2)
def Bt (v:H→+G) (g:G→ℝ):Prop:=
 (∀ x,|g x|≤1)∧∀ x t,g (x+v t)=g x
omit [Fintype G] [Fintype H] in
lemma Bt.delta {v:H→+G} {g:G→ℝ} (h:Bt v g) (u:G) :
  Bt v (Cq.delta u g):=by
 constructor
 ·intro x
  rw [Cq.delta,RR]
  exact mul_le_one₀ (h.1 x) (RH _) (h.1 _)
 ·intro x t
  rw [Cq.delta,Cq.delta,h.2,add_right_comm x (v t) u,h.2]
lemma DR (v:H→+G) (f:G→ℝ) :
  (𝔼 x,𝔼 t,f (x+v t))=𝔼 x,f x:=by
 rw [expect_comm]
 simp only [translate,expect_const univ_nonempty]
lemma step (v:H→+G) (f g:G→ℝ) (h:Bt v g) :
  (𝔼 x,f x*g x)^2≤𝔼 t,𝔼 x,delta (v t) f x:=by
 let S:=fun x=>𝔼 t,f (x+v t)
 have e:(𝔼 x,f x*g x)=𝔼 x,S x*g x:=by
  rw [← DR v (fun x=> f x*g x)]
  simp only [h.2,S,expect_mul]
 rw [e]
 refine (Do _).trans ?_
 calc
  _≤𝔼 x,(S x)^2:=expect_le_expect fun x _=>by
   rw [RV]
   exact mul_le_of_le_one_right (RC _) (by
    rw [← sq_abs]; exact pow_le_one₀ (RH _) (h.1 _))
  _=𝔼 a,𝔼 b,𝔼 x,f (x+v a)*f (x+v b):=by
   simp only [S,sq,mul_expect,expect_mul]
   rw [expect_comm]
   refine expect_congr rfl fun a _=>?_
   refine Eq.trans ?_ (expect_comm univ univ (fun x b=> f (x+v a)*f (x+v b)))
   exact expect_congr rfl fun x _=>expect_congr rfl fun b _=>RF _ _
  _=_:=by
   refine Eq.trans ?_ (expect_const (univ_nonempty (α:=H)) _)
   refine expect_congr rfl fun a _=>?_
   rw [← translate a (fun b=>𝔼 x,f (x+v a)*f (x+v b))]
   refine expect_congr rfl fun b _=>?_
   simp only [map_add,SH (v b) (v a),← add_assoc]
   exact translate (v a) (delta (v b) f)
omit [Fintype G] in
lemma Fr (u:G) (f g:G→ℝ) (x:G) :
  delta u (fun y=> f y*g y) x=delta u f x*delta u g x:=by
 unfold delta
 ring
lemma two (v w:H→+G) (f g h:G→ℝ) (hg:Bt v g) (hh:Bt w h) :
  (𝔼 x,f x*h x*g x)^4≤𝔼 a,𝔼 b,𝔼 x,delta (w b) (delta (v a) f) x:=by
 rw [show (4:ℕ)=2*2 by decide,pow_mul]
 refine (pow_le_pow_left₀ (RC _) (step v (fun x=> f x*h x) g hg) 2).trans ?_
 refine (Do _).trans (expect_le_expect fun a _=>?_)
 simp only [Fr]
 exact step w _ _ (hh.delta (v a))
lemma Ja (v w u:H→+G) (f g h i:G→ℝ) (hg:Bt v g) (hh:Bt w h)
  (hi:Bt u i):(𝔼 x,f x*i x*h x*g x)^8≤
   𝔼 a,𝔼 b,𝔼 c,𝔼 x,delta (u c) (delta (w b) (delta (v a) f)) x:=by
 rw [show (8:ℕ)=2*4 by decide,pow_mul]
 refine (pow_le_pow_left₀ (RC _)
  (step v (fun x=> f x*i x*h x) g hg) 4).trans ?_
 refine (IZ _).trans (expect_le_expect fun a _=>?_)
 simp only [Fr]
 exact two w u _ _ _ (hh.delta (v a)) (hi.delta (v a))
end Cq
namespace Cr
open Finset
open scoped BigOperators
variable {Q K:ℕ} [NeZero Q]
lemma DS (F:ℕ→ℝ) :
  (𝔼 z:ZMod Q,F z.val)=𝔼 i∈range Q,F i:=by
 refine expect_bij' (fun z _=> z.val) (fun i _=>(i:ZMod Q)) ?_ ?_ ?_ ?_ ?_
 ·exact fun z _=>mem_range.mpr z.val_lt
 ·exact fun _ _=>mem_univ _
 ·exact fun _ _=>ZMod.natCast_zmod_val _
 ·exact fun _ h=>ZMod.val_natCast_of_lt (mem_range.mp h)
 ·intros; rfl
lemma CW (hK:K∣Q) (F:ℕ→ℝ) :
  (𝔼 z:ZMod Q,F (z.val%K))=𝔼 i∈range K,F i:=by
 have hq:0<Q:=NeZero.pos _
 have hk:=Nat.pos_of_dvd_of_pos hK hq
 rw [DS (fun i=>F (i%K))]
 obtain ⟨R,hR⟩:=hK
 have hr:0<R:=Nat.pos_of_mul_pos_left (hR ▸ hq:0<K*R)
 rw [hR]
 symm
 calc
  _=𝔼 z∈range K×ˢ range R,F z.1:=by
   rw [expect_product]
   simp only [expect_const (nonempty_range_iff.mpr hr.ne')]
  _=_:=by
   refine expect_bij' (fun p _=> p.1+K*p.2) (fun n _=>(n%K,n/K)) ?_ ?_ ?_ ?_ ?_
   ·rintro ⟨a,b⟩ h
    simp only [mem_product,mem_range] at h
    apply mem_range.mpr
    calc
     _<K+K*b:=Nat.add_lt_add_right h.1 _
     _=K*(b+1):=by ring
     _≤_:=Nat.mul_le_mul_left _ h.2
   ·intro n h
    rw [mem_product,mem_range,mem_range,Nat.div_lt_iff_lt_mul hk,RF R K]
    exact ⟨Nat.mod_lt _ hk,mem_range.mp h⟩
   ·rintro ⟨a,b⟩ h
    simp only [mem_product,mem_range] at h
    simp only [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hk,Nat.mod_eq_of_lt h.1,
     Nat.div_eq_of_lt h.1,zero_add]
   ·intro n _
    exact Nat.mod_add_div _ _
   ·rintro ⟨a,b⟩ h
    simp only [mem_product,mem_range] at h
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.1]
lemma Jb (hK:K∣Q) :
  (𝔼 z:ZMod Q,if K∣z.val then (1:ℝ) else 0)=(K:ℝ)⁻¹:=by
 have hk:=Nat.pos_of_dvd_of_pos hK (NeZero.pos Q)
 simp only [Nat.dvd_iff_mod_eq_zero]
 rw [CW hK (fun i=>if i=0 then (1:ℝ) else 0)]
 simp [expect_eq_sum_div_card,hk,one_div]
open Cf Cy Cq
def U (K:ℕ) (z:ZMod Q):ℝ:=T K z.val
lemma Jc (hK:K∣Q) (z a:ZMod Q) :
  (z+a).val%K=(z.val%K+a.val%K)%K:=by
 rw [ZMod.val_add,Nat.mod_mod_of_dvd _ hK,← Nat.add_mod]
lemma Fs {w:ℕ} (hQ:Q=2^w*K) (y z:ZMod Q) :
  t (y+(↑(2^w:ℕ):ZMod Q)*z).val=
   t (y.val%2^w)*U K (z+((y.val/2^w:ℕ):ZMod Q)):=by
 have hK:K∣Q:=hQ ▸ SI _ _
 have e:y+(↑(2^w:ℕ):ZMod Q)*z=↑(y.val+2^w*z.val:ℕ):=by
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
 rw [e,ZMod.val_natCast,CV _ w]
 unfold U T
 rw [ZMod.val_add,Nat.mod_mod_of_dvd _ hK,ZMod.val_natCast_of_lt
  (lt_of_le_of_lt (Nat.div_le_self y.val (2^w)) y.val_lt),
  Nat.mod_mod_of_dvd _ (show 2^w∣Q by rw [hQ]; exact dvd_mul_right _ _),
  Nat.add_mul_mod_self_left]
 have e' (n:ℕ):n%Q/2^w=n/2^w%K:=by rw [hQ,Nat.mod_mul_right_div_self]
 rw [e',Nat.add_mul_div_left _ _ (by positivity),SH]
lemma Jd (hK:K∣Q) (z a b c:ZMod Q) :
  delta c (delta b (delta a (U K))) z=
   AX K 0 (z.val%K,a.val%K,b.val%K,c.val%K):=by
 have drop (x y d:ℕ):((x+y)%K+d)%K=(x+y+d)%K:=Nat.mod_add_mod _ _ _
 simp only [delta,U,AX,Fin.prod_univ_succ,At,Matrix.cons_val_zero,
  Matrix.cons_val_succ,Pi.zero_apply,add_zero,Fin.prod_univ_zero,RU,T,
  Jc hK,drop,Nat.mod_mod]
 simp only [add_assoc,SH,add_left_comm]
 ring
lemma Je (hK:K∣Q) :
  (𝔼 z:ZMod Q,𝔼 a,𝔼 b,𝔼 c,delta c (delta b (delta a (U K))) z)=Bf K 0:=by
 simp only [Jd hK]
 unfold Bf Cy.box
 simp only [expect_product]
 rw [CW hK (fun x=>𝔼 a:ZMod Q,𝔼 b:ZMod Q,𝔼 c:ZMod Q,
  AX K 0 (x,a.val%K,b.val%K,c.val%K))]
 refine expect_congr rfl fun x _=>?_
 rw [CW hK (fun a=>𝔼 b:ZMod Q,𝔼 c:ZMod Q,AX K 0 (x,a,b.val%K,c.val%K))]
 refine expect_congr rfl fun a _=>?_
 rw [CW hK (fun b=>𝔼 c:ZMod Q,AX K 0 (x,a,b,c.val%K))]
 exact expect_congr rfl fun b _=>CW hK (fun c=>AX K 0 (x,a,b,c))
def CJ (w:ℕ) (y z:ZMod Q):=t (y+(↑(2^w:ℕ):ZMod Q)*z).val
lemma Jf {w:ℕ} (hQ:Q=2^w*K) (y z a b c:ZMod Q) :
  delta c (delta b (delta a (CJ w y))) z=
   delta c (delta b (delta a (U K))) (z+((y.val/2^w:ℕ):ZMod Q)):=by
 have hs:(t (y.val%2^w))^2=1:=by rw [← sq_abs,DO,one_pow]
 have hd (p:ZMod Q):delta a (CJ w y) p=
   delta a (U K) (p+((y.val/2^w:ℕ):ZMod Q)):=by
  unfold delta CJ
  rw [Fs hQ,Fs hQ,mul_mul_mul_comm,← sq,hs,RL,
   add_right_comm p a]
 have he (p:ZMod Q):delta b (delta a (CJ w y)) p=
   delta b (delta a (U K)) (p+((y.val/2^w:ℕ):ZMod Q)):=by
  conv_lhs=>rw [delta,hd,hd,add_right_comm p b]
  rfl
 conv_lhs=>rw [delta,he,he,add_right_comm z c]
 rfl
lemma Jg {w:ℕ} (hQ:Q=2^w*K) (y:ZMod Q) :
  (𝔼 z:ZMod Q,𝔼 a,𝔼 b,𝔼 c,delta c (delta b (delta a (CJ w y))) z)
   =Bf K 0:=by
 have hK:K∣Q:=hQ ▸ SI _ _
 simp only [Jf hQ]
 exact (Cq.translate ((y.val/2^w:ℕ):ZMod Q)
  (fun z=>𝔼 a,𝔼 b,𝔼 c,delta c (delta b (delta a (U K))) z)).trans (Je hK)
variable {G:Type*} [AddCommGroup G] [Fintype G]
omit [AddCommGroup G] in
lemma Jh (F:G→ZMod Q→ZMod Q→ZMod Q→ℝ) :
  (𝔼 a,𝔼 b,𝔼 c,𝔼 x,F x a b c)=𝔼 x,𝔼 a,𝔼 b,𝔼 c,F x a b c:=by
 symm
 rw [expect_comm]
 refine expect_congr rfl fun a _=>?_
 rw [expect_comm]
 exact expect_congr rfl fun b _=>expect_comm _ _ (fun x c=>F x a b c)
def CX (P:G→ZMod Q) (w:ℕ) (v:ZMod Q→+G):Prop:=
 ∀ x z,P (x+v z)=P x+(↑(2^w:ℕ):ZMod Q)*z
lemma Ji {w:ℕ} (hQ:Q=2^w*K) (P:G→ZMod Q) (v u l:ZMod Q→+G)
  (hv:CX P w v) (hu:CX P w u) (hl:CX P w l)
  (g h i:G→ℝ) (hg:Bt v g) (hh:Bt u h) (hi:Bt l i) :
  (𝔼 x,t (P x).val*i x*h x*g x)^8≤Bf K 0:=by
 let f:=fun x=> t (P x).val
 let F:=fun x a b c=>delta (l c) (delta (u b) (delta (v a) f)) x
 refine (Ja v u l f g h i hg hh hi).trans (le_of_eq ?_)
 rw [Jh F,← DR v,← expect_const (univ_nonempty (α:=G)) (Bf K 0)]
 refine expect_congr rfl fun x _=>?_
 refine Eq.trans ?_ (Jg hQ (P x))
 refine expect_congr rfl fun z _=>expect_congr rfl fun a _=>
  expect_congr rfl fun b _=>expect_congr rfl fun c _=>?_
 unfold CX at hv hu hl
 simp only [F,f,delta,hv,hu,hl,CJ,mul_add]
 simp only [add_assoc]
end Cr
namespace Cr
open Finset
open scoped BigOperators
variable {Q k s:ℕ} [NeZero Q]
omit [NeZero Q] in
lemma Ft (hQ:Q=2^k) {u:ℕ} (hu:Odd u):IsUnit (u:ZMod Q):=by
 apply (ZMod.isUnit_iff_coprime _ _).mpr
 rw [hQ]
 exact ((Nat.coprime_two_left.mpr hu).pow_left k).symm
lemma Jj (hQ:Q=2^k) {n:ZMod Q} (hn:¬ 2^s∣n.val) :
  ∃ b:ZMod Q,n*b=↑(2^s:ℕ):=by
 have hne:n.val≠0:=by
  rintro e
  exact hn (e ▸ dvd_zero _)
 obtain ⟨j,u,hu,he⟩:=Nat.exists_eq_two_pow_mul_odd hne
 have hj:j≤ s:=by
  by_contra! h
  exact hn (he ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 h.le) u)
 have ht:n=(↑(2^j:ℕ):ZMod Q)*↑u:=by
  rw [← Nat.cast_mul,← he,ZMod.natCast_zmod_val]
 refine ⟨(↑u:ZMod Q)⁻¹*↑(2^(s-j):ℕ),?_⟩
 rw [ht,RJ,← RJ (↑u:ZMod Q),ZMod.mul_inv_of_unit _ (Ft hQ hu),
  RL,← Nat.cast_mul,← pow_add,Nat.add_sub_of_le hj]
def dir (a b:ZMod Q):ZMod Q→+(ZMod Q×ZMod Q) where
 toFun z:=(a*z,b*z)
 map_zero':=by simp
 map_add' x y:=by simp [mul_add,Prod.mk_add_mk]
def Cz (L m n:ZMod Q) (x:ZMod Q×ZMod Q):=
 (m+L*x.1)*(n+L*x.2)
omit [NeZero Q] in
lemma Fu {L:ZMod Q} (hL:L^2=0) (m n a b z:ZMod Q)
  (x:ZMod Q×ZMod Q) :
  Cz L m n (x+dir a b z)=Cz L m n x+L*(n*a+m*b)*z:=by
 change (m+L*(x.1+a*z))*(n+L*(x.2+b*z))=_
 unfold Cz
 linear_combination (x.1*b*z+x.2*a*z+a*b*z^2)*hL
omit [NeZero Q] in
lemma Jk (m n h K:ZMod Q) (hm:IsUnit m)
  (hn:∃ b:ZMod Q,n*b=K) (hh:∃ c:ZMod Q,h*c=K) :
  ∃ a b c d:ZMod Q,m*a=K∧n*b=K∧n*c+m*d=K∧(n+h)*c+m*d=0:=by
 obtain ⟨b,hb⟩:=hn
 obtain ⟨c,hc⟩:=hh
 refine ⟨m⁻¹*K,b,-c,m⁻¹*((n+h)*c),?_,hb,?_,?_⟩<;>
  rw [← RJ m m⁻¹,ZMod.mul_inv_of_unit _ hm,RL]
 ·linear_combination hc
 ·ring
open Cf Cy Cq
def A (h m n:ZMod Q):ℝ:=t (m*n).val*t (m*(n+h)).val
omit [NeZero Q] in
@[simp] lemma Jl (h m n:ZMod Q):|A h m n|=1:=by
 simp [A,RR]
def Dp (h:ZMod Q) (g j:ZMod Q→ℝ) (x:ZMod Q×ZMod Q):=
 A h x.1 x.2*j x.2*g x.1
def DT (L:ZMod Q):(ZMod Q×ZMod Q)→+(ZMod Q×ZMod Q) where
 toFun x:=(L*x.1,L*x.2)
 map_zero':=by simp
 map_add' x y:=by simp [mul_add,Prod.mk_add_mk]
lemma Jn {w:ℕ} (hQ:Q=2^w*2^s) (hk:Q=2^k)
  (L m n h:ZMod Q) (hL:L^2=0) (hD:L*↑(2^s:ℕ)=↑(2^w:ℕ))
  (hm:Odd m.val) (hn:¬ 2^s∣n.val) (hh:∃ c,h*c=↑(2^s:ℕ))
  (g j:ZMod Q→ℝ) (hg:∀ a,|g a|≤1) (hj:∀ a,|j a|≤1) :
  (𝔼 x,Dp h g j ((m,n)+DT L x))^8≤Bf (2^s) 0:=by
 have hmu:IsUnit m:=by
  simpa only [ZMod.natCast_zmod_val] using (Ft hk hm)
 obtain ⟨a,b,c,d,ha,hb,hc,hd⟩:=Jk m n h ↑(2^s:ℕ) hmu (Jj hk hn) hh
 have rs (a b:ZMod Q) (hab:n*a+m*b=↑(2^s:ℕ)) :
   CX (Cz L m n) w (dir a b):=by
  intro x z
  rw [Fu hL,hab,hD]
 let G:=fun x:ZMod Q×ZMod Q=> g (m+L*x.1)
 let J:=fun x:ZMod Q×ZMod Q=> j (n+L*x.2)
 let I:=fun x=> t (Cz L m (n+h) x).val
 have g1:Bt (dir 0 a) G:=by
  refine ⟨fun x=>hg _,?_⟩
  intro x z
  change g (m+L*(x.1+0*z))=_
  simp [G]
 have g2:Bt (dir b 0) J:=by
  refine ⟨fun x=>hj _,?_⟩
  intro x z
  change j (n+L*(x.2+0*z))=_
  simp [J]
 have g3:Bt (dir c d) I:=by
  refine ⟨fun x=>(DO _).le,?_⟩
  intro x z
  simp only [I,Fu hL,hd,RZ,zero_mul,add_zero]
 have he (x:ZMod Q×ZMod Q):Dp h g j ((m,n)+DT L x)=
   t (Cz L m n x).val*I x*J x*G x:=by
  change t ((m+L*x.1)*(n+L*x.2)).val*t ((m+L*x.1)*(n+L*x.2+h)).val*
   j (n+L*x.2)*g (m+L*x.1)=_
  rw [add_right_comm n _ h]
  rfl
 simp only [he]
 exact Ji hQ (Cz L m n) (dir 0 a) (dir b 0) (dir c d)
  (rs _ _ (by simpa only [RZ,zero_add] using ha))
  (rs _ _ (by simpa only [RZ,add_zero] using hb))
  (rs _ _ hc) G J I g1 g2 g3
lemma Jo {L:ℕ} (hQ:2∣Q) (hL:2∣L) (m x:ZMod Q) :
  Odd (m+(L:ZMod Q)*x).val↔Odd m.val:=by
 have e:m+(L:ZMod Q)*x=↑(m.val+L*x.val:ℕ):=by
  simp only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_zmod_val]
 rw [Nat.odd_iff,Nat.odd_iff,e,ZMod.val_natCast,Nat.mod_mod_of_dvd _ hQ,
  Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hL x.val),add_zero,Nat.mod_mod]
lemma Jp {w L:ℕ} (hQ:Q=2^w*2^s) (hk:Q=2^k)
  (he:2∣Q) (hL:2∣L) (hL2:Q∣L^2) (hD:L*2^s=2^w)
  (h:ZMod Q) (hh:∃ c,h*c=↑(2^s:ℕ))
  (g j:ZMod Q→ℝ) (hg:∀ a,|g a|≤1) (hj:∀ a,|j a|≤1)
  (hg0:∀ a,¬Odd a.val→ g a=0)
  {R:ℝ} (hR:0≤R) (hm:Bf (2^s) 0≤R^8) :
  (𝔼 m,𝔼 n,A h m n*j n*g m)≤R+((2^s:ℕ):ℝ)⁻¹:=by
 let F:=Dp h g j
 let v:=DT (L:ZMod Q)
 have Vc (p:ZMod Q×ZMod Q):(𝔼 x,F (p+v x))≤
   R+if 2^s∣p.2.val then (1:ℝ) else 0:=by
  rcases p with ⟨m,n⟩
  by_cases hn:2^s∣n.val
  ·rw [RM hn]
   refine expect_le univ_nonempty fun x _=>?_
   apply RW (le_abs_self _)
   unfold F Dp
   rw [RR,RR,Jl,RL]
   exact (mul_le_one₀ (hj _) (RH _) (hg _)).trans (le_add_of_nonneg_left hR)
  rw [RE hn,add_zero]
  by_cases ho:Odd m.val
  ·have hl:(L:ZMod Q)^2=0:=by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact hL2
   have hd:(L:ZMod Q)*↑(2^s:ℕ)=↑(2^w:ℕ):=by rw [← Nat.cast_mul,hD]
   apply le_of_pow_le_pow_left₀ (by decide:(8:ℕ)≠0) hR
   exact (Jn hQ hk _ m n h hl hd ho hn hh g j hg hj).trans hm
  ·refine expect_le univ_nonempty fun x _=>?_
   have hz:g (m+↑L*x.1)=0:=hg0 _ (mt (Jo he hL m x.1).mp ho)
   change A h _ _*j _*g (m+↑L*x.1)≤R
   rw [hz,RZ]
   exact hR
 have eq:(𝔼 p,F p)=𝔼 m,𝔼 n,A h m n*j n*g m:=by
  rw [← univ_product_univ,expect_product]
  rfl
 rw [← eq,← DR v]
 refine (expect_le_expect fun p _=>Vc p).trans (le_of_eq ?_)
 rw [expect_add_distrib,expect_const univ_nonempty,← univ_product_univ,expect_product]
 simp only [expect_const univ_nonempty,Jb (show 2^s∣Q by rw [hQ]; exact SI _ _)]
end Cr
namespace Cr
open CU Cf Finset Cy
open scoped BigOperators
variable {Q:ℕ} [NeZero Q]
omit [NeZero Q] in
lemma Fv (hQ:2∣Q):Ac Q=(range Q).filter Odd:=by
 ext x
 simp only [Ac,mem_filter,mem_Icc,mem_range,Nat.odd_iff]
 omega
lemma Jq (h:ℕ) (m n:ZMod Q):A ↑h m n=low Q h m.val n.val:=by
 have e₁:m*n=↑(m.val*n.val:ℕ):=by simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
 have e₂:m*(n+↑h)=↑(m.val*(n.val+h):ℕ):=by
  simp only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_zmod_val]
 unfold A low
 rw [e₁,e₂,ZMod.val_natCast,ZMod.val_natCast,RF]
def DU (Q h:ℕ) [NeZero Q] (R:ℝ):Prop:=
 ∀ g j:ZMod Q→ℝ,(∀ a,|g a|≤1)→(∀ a,|j a|≤1)→
  (∀ a,¬Odd a.val→ g a=0)→(𝔼 m,𝔼 n,A (↑h:ZMod Q) m n*j n*g m)≤R
lemma Jr {h:ℕ} {R:ℝ} (he:2∣Q) (H:DU Q h R)
  (g j:ℕ→ℝ) (hg:∀ a,|g a|≤1) (hj:∀ a,|j a|≤1) :
  (∑ m∈Ac Q,∑ n∈range Q,low Q h m n*j n*g m)≤(Q:ℝ)^2*R:=by
 let g':=fun a:ZMod Q=>if Odd a.val then g a.val else 0
 have hg' (a:ZMod Q):|g' a|≤1:=by
  unfold g'
  split
  ·exact hg _
  ·norm_num
 have b:=H g' (fun a=> j a.val) hg' (fun a=>hj _) (fun a ha=>RE ha)
 let F:=fun m n:ℕ=>low Q h m n*j n*(if Odd m then g m else 0)
 simp only [Jq,g'] at b
 change (𝔼 m:ZMod Q,𝔼 n:ZMod Q,F m.val n.val)≤R at b
 rw [DS (fun m=>𝔼 n:ZMod Q,F m n.val)] at b
 have inner (m:ℕ):(𝔼 n:ZMod Q,F m n.val)=𝔼 n∈range Q,F m n:=DS _
 simp only [inner,expect_eq_sum_div_card,card_range,← sum_div] at b
 have hq:(0:ℝ)<Q:=by exact_mod_cast NeZero.pos Q
 rw [div_le_iff₀ hq,div_le_iff₀ hq] at b
 rw [Fv he,sum_filter,show (Q:ℝ)^2*R=R*Q*Q by ring]
 refine RW (le_of_eq ?_) b
 refine sum_congr rfl fun m _=>?_
 by_cases ho:Odd m<;>simp [ho,F]
lemma Js (Q h:ℕ) :
  BL Q h=∑ r∈Ac Q,∑ p∈range Q,∑ m∈Ac Q,∑ n∈range Q,
   low Q h m n*low Q h r n*(low Q h m p*low Q h r p):=by
 unfold BL Bs AI
 rw [sum_comm]
 refine sum_congr rfl fun r _=>?_
 rw [sum_comm (s:=range Q)]
 refine sum_congr rfl fun m _=>?_
 simp only [sq,sum_mul_sum]
 rw [sum_comm]
lemma Jt {h:ℕ} {R:ℝ} (he:2∣Q) (hR:0≤R) (H:DU Q h R) :
  BL Q h≤(Q:ℝ)^4*R:=by
 have hc:(Ac Q).card≤Q:=by
  rw [Fv he]
  exact (card_filter_le _ _).trans (card_range Q).le
 rw [Js]
 calc
  _≤∑ _r∈Ac Q,∑ _p∈range Q,(Q:ℝ)^2*R:=by
   refine sum_le_sum fun r _=>sum_le_sum fun p _=>?_
   exact Jr he H (fun m=>low Q h m p*low Q h r p) (low Q h r)
    (fun m=>by simp [RR]) (fun n=>(abs_low _ _ _ _).le)
  _=((Ac Q).card:ℝ)*(Q*((Q:ℝ)^2*R)):=by simp [RQ]
  _≤(Q:ℝ)*(Q*((Q:ℝ)^2*R)):=
   SK (by exact_mod_cast hc) (by positivity)
  _=_:=by ring
end Cr
namespace Cr
lemma Ju {ε:ℝ} (he:ε≤1/4) {k j:ℕ}
  (h:((2^j:ℕ):ℝ)≤((2^k:ℕ):ℝ)^ε):j≤ k/4:=by
 have hQ:(1:ℝ)≤((2^k:ℕ):ℝ):=by exact_mod_cast SE (by norm_num:1≤(2:ℕ))
 have b:(((2^j:ℕ):ℝ))^4≤((2^k:ℕ):ℝ):=by
  refine (pow_le_pow_left₀ (by positivity) h 4).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity)]
  calc
   _≤((2^k:ℕ):ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hQ (by norm_num; linarith)
   _=_:=Real.rpow_one _
 have t:2^(j*4)≤(2:ℕ)^k:=by rw [pow_mul]; exact_mod_cast b
 have:=(Nat.pow_le_pow_iff_right (by norm_num:1<(2:ℕ))).mp t
 omega
lemma Jv (k:ℕ) :
  ((2^k:ℕ):ℝ)≤16*((2^(k/4):ℕ):ℝ)^4:=by
 have t:2^k≤16*((2:ℕ)^(k/4))^4:=by
  rw [← pow_mul,show (16:ℕ)=2^4 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
 exact_mod_cast t
lemma Jw {K B γ ε:ℝ} (hk:1≤K) (hb:0<B)
  (he:32*ε≤γ):B*K^(-γ)≤((B+1)*K^(-(4*ε)))^8:=by
 rw [RV,← Real.rpow_mul_natCast (by linarith)]
 apply RG _ _ (by positivity) (by positivity)
 ·calc
   B≤(B+1)^1:=by rw [pow_one]; linarith
   _≤_:=pow_le_pow_right₀ (by linarith) (by decide)
 ·apply Real.rpow_le_rpow_of_exponent_le hk
  norm_num
  linarith
lemma Jx {Q K B ε:ℝ} (hq:0<Q) (hk:1≤K) (hb:0<B)
  (he:0<ε) (he':ε≤1/4) (h:Q≤16*K^4) :
  Q^4*((B+1)*K^(-(4*ε))+K⁻¹)≤(B+2)*(16:ℝ)^ε*Q^(4-ε):=by
 have hk':0<K:=by linarith
 have a:K⁻¹≤K^(-(4*ε)):=by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hk (by linarith)
 have b:K^(-(4*ε))≤(16:ℝ)^ε*Q^(-ε):=by
  have t:=Real.rpow_le_rpow_of_nonpos hq h (neg_nonpos.mpr he.le)
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hk'.le] at t
  norm_num only [Nat.cast_ofNat] at t
  rw [show (4:ℝ)*-ε=-(4*ε) by ring,Real.rpow_neg (by norm_num:(0:ℝ)≤16),
   inv_mul_le_iff₀ (by positivity)] at t
  exact t
 calc
  _≤Q^4*((B+1)*K^(-(4*ε))+K^(-(4*ε))):=by gcongr
  _=Q^4*(B+2)*K^(-(4*ε)):=by ring
  _≤Q^4*(B+2)*((16:ℝ)^ε*Q^(-ε)):=by gcongr
  _=_:=by
   rw [sub_eq_add_neg,Real.rpow_add hq,show (4:ℝ)=↑(4:ℕ) by norm_num,
    Real.rpow_natCast]
   ring
open CU Cf Cy
lemma Jy {k j:ℕ} (hk:k≠0) (hj:j≤ k/4) {R:ℝ} (hR:0≤R)
  (hm:Bf (2^(k/4)) 0≤R^8) :
  DU (2^k) (2^j) (R+((2^(k/4):ℕ):ℝ)⁻¹):=by
 let s:=k/4
 let w:=k-s
 let L:=2^(k-2*s)
 have hq:(2:ℕ)^k=2^w*2^s:=by
  rw [← pow_add,show w+s=k by unfold w s; omega]
 have hd:L*2^s=2^w:=by
  unfold L
  rw [← pow_add,show k-2*s+s=w by unfold w s; omega]
 have hl:2^k∣L^2:=by
  unfold L
  rw [← pow_mul]
  exact pow_dvd_pow 2 (by unfold s; omega)
 have hh:∃ c:ZMod (2^k),↑(2^j:ℕ)*c=↑(2^s:ℕ):=by
  obtain ⟨c,hc⟩:=pow_dvd_pow (2:ℕ) hj
  refine ⟨↑c,?_⟩
  rw [← Nat.cast_mul,← hc]
 intro g f hg hf hg0
 exact Jp hq rfl (dvd_pow_self _ hk)
  (dvd_pow_self _ (by unfold s; omega:k - 2*s≠0)) hl hd _ hh g f hg hf hg0 hR hm
theorem Jz:Cf.Fn:=by
 obtain ⟨γ,hγ,B,hB,hd⟩:=Cy.decay
 let ε:=min (1/4) (γ/32)
 have he:0<ε:=by unfold ε; positivity
 have he':ε≤1/4:=min_le_left _ _
 have hγ':32*ε≤γ:=by linarith [show ε≤γ/32 from SD _ _]
 refine ⟨ε,he,(B+2)*(16:ℝ)^ε,by positivity,?_⟩
 intro k j hj
 by_cases hk:k=0
 ·subst k
  have ho:Ac 1={1}:=by simp [Ac]
  have h1:(1:ℝ)≤16^ε:=Real.one_le_rpow (by norm_num) he.le
  simp only [pow_zero,ho,BL,Bs,Finset.sum_singleton,
   AI,Finset.sum_range_one,low,Nat.mod_one,t,Nat.digits_zero,List.sum_nil,
   one_pow,Nat.cast_one,Real.one_rpow,RU]
  nlinarith
 let K:=(↑(2^(k/4):ℕ):ℝ)
 have hK:1≤K:=by
  unfold K
  exact_mod_cast SE (by norm_num:1≤(2:ℕ))
 let R:=(B+1)*K^(-(4*ε))
 have hR:0≤R:=by unfold R; positivity
 have hm:Bf (2^(k/4)) 0≤R^8:=by
  refine (le_abs_self _).trans ((hd _ 0 ?_).trans (Jw hK hB hγ'))
  intro i
  change (0:ℕ)<4
  decide
 have h:=Jy hk (Ju he' hj) hR hm
 exact (Jt (dvd_pow_self _ hk) (by positivity) h).trans
  (Jx (by positivity) hK hB he he' (Jv k))
end Cr
theorem OMA.typeII:OMA.R_oeis_a177800_R1_H1_R1_H1_R1.H2:=
 DN.Ir
  (CU.Iz (Cf.IK (Cf.IN Cr.Jz)))
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a177800.R1.H1.R1.H2.lean
section
-- Credit: @lennyRug
open Finset ArithmeticFunction
namespace OMA.A177800Unweight
noncomputable def f (β:ℝ) (n:ℕ):ℂ:=
 ((-1:ℂ)^(Nat.digits 2 n).sum)*Complex.exp (2*Real.pi*Complex.I*β*n)
lemma JA (β:ℝ) (n:ℕ):‖f β n‖=1:=by
 unfold f
 have h:(2*Real.pi*Complex.I*β*n:ℂ)
   =((2*Real.pi*β*n:ℝ):ℂ)*Complex.I:=by
  push_cast; ring
 rw [RD,norm_pow,norm_neg,norm_one,one_pow,RL,h,
  Complex.norm_exp_ofReal_mul_I]
noncomputable def gL (β:ℝ) (n:ℕ):ℂ:=((vonMangoldt n:ℝ):ℂ)*f β n
lemma Fw (β:ℝ) (n:ℕ):‖gL β n‖=vonMangoldt n:=by
 unfold gL
 rw [RD,JA,RU,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
lemma Fx (β:ℝ):gL β 0=0:=by simp [gL]
lemma JB (β:ℝ):gL β 1=0:=by simp [gL]
noncomputable def w (i:ℕ):ℝ:=1/Real.log ((max i 2:ℕ):ℝ)
lemma Fy (i:ℕ):0<Real.log ((max i 2:ℕ):ℝ):=by
 apply Real.log_pos
 have h2:2≤ max i 2:=le_max_right _ _
 exact_mod_cast (by omega:1< max i 2)
lemma DV (i:ℕ):0< w i:=one_div_pos.mpr (Fy i)
lemma Fz (i:ℕ):w (i+1)≤ w i:=by
 unfold w
 apply one_div_le_one_div_of_le (Fy i)
 apply Real.log_le_log
 ·have h2:2≤ max i 2:=le_max_right _ _
  exact_mod_cast (by omega:0< max i 2)
 ·have h3:max i 2≤ max (i+1) 2:=max_le_max (Nat.le_succ i) RN
  exact_mod_cast h3
lemma JC:w 0=1/Real.log 2:=by
 unfold w
 have h2:max 0 2=2:=by decide
 rw [h2]
 norm_num
lemma JD (β:ℝ) (X:ℕ) (B:ℝ)
  (hA:∀ i,i≤X→‖∑ n∈range (i+1),gL β n‖≤B) :
  ‖∑ i∈range (X+1),w i • gL β i‖≤B*(1/Real.log 2):=by
 rw [Finset.sum_range_by_parts]
 simp only [Nat.add_sub_cancel]
 have h1:‖w X • ∑ n∈range (X+1),gL β n‖≤ w X*B:=by
  rw [norm_smul,Real.norm_of_nonneg (DV X).le]
  exact SJ (hA X RN) (DV X).le
 have h2:‖∑ i∈range X,(w (i+1) - w i) • ∑ n∈range (i+1),gL β n‖
   ≤∑ i∈range X,(w i - w (i+1))*B:=by
  apply norm_sum_le_of_le
  intro i hi
  rw [norm_smul,Real.norm_eq_abs,abs_sub_comm,RP (sub_nonneg.mpr (Fz i))]
  exact SJ (hA i (le_of_lt (mem_range.mp hi)))
   (sub_nonneg.mpr (Fz i))
 rw [← Finset.sum_mul,Finset.sum_range_sub',JC] at h2
 calc
  _≤‖w X • ∑ n∈range (X+1),gL β n‖
    +‖∑ i∈range X,(w (i+1) - w i) • ∑ n∈range (i+1),gL β n‖:=norm_sub_le _ _
  _≤ w X*B+(1/Real.log 2 - w X)*B:=RB h1 h2
  _=B*(1/Real.log 2):=by ring
open Classical in
lemma JE (X:ℕ) :
  ((range (X+1)).filter (fun i=>¬ i.Prime∧IsPrimePow i)).card
   ≤(Nat.sqrt X+1)*(Nat.log 2 X+1):=by
 have Vc:(range (X+1)).filter (fun i=>¬ i.Prime∧IsPrimePow i) ⊆
   ((range (Nat.sqrt X+1))×ˢ (range (Nat.log 2 X+1))).image
    (fun q:ℕ×ℕ=> q.1^q.2):=by
  intro i hi
  rw [mem_filter,mem_range] at hi
  obtain ⟨hiX,hnp,hpp⟩:=hi
  obtain ⟨p,k,hp,hk,rfl⟩:=(isPrimePow_nat_iff i).mp hpp
  have hk2:2≤ k:=by
   rcases Nat.lt_or_ge k 2 with hlt | hge
   ·have hk1:k=1:=by omega
    subst hk1
    rw [pow_one] at hnp
    exact absurd hp hnp
   ·exact hge
  have hle:p^k≤X:=by omega
  rw [mem_image]
  refine ⟨(p,k),?_,rfl⟩
  rw [mem_product,mem_range,mem_range]
  constructor
  ·have h1:p^2≤X:=RW (Nat.pow_le_pow_right hp.pos hk2) hle
   have h2:=Nat.le_sqrt'.mpr h1
   show p<Nat.sqrt X+1
   omega
  ·have h1:2^k≤X:=RW (Nat.pow_le_pow_left hp.two_le k) hle
   have h2:=Nat.le_log_of_pow_le (by norm_num) h1
   show k<Nat.log 2 X+1
   omega
 calc
  _≤_:=card_le_card Vc
  _≤((range (Nat.sqrt X+1))×ˢ (range (Nat.log 2 X+1))).card:=card_image_le
  _=_:=by rw [card_product,card_range,card_range]
open Classical in
lemma split (β:ℝ) (X:ℕ) :
  ‖∑ p∈Nat.primesLE X,f β p‖≤‖∑ i∈range (X+1),w i • gL β i‖
   +(((Nat.sqrt X+1)*(Nat.log 2 X+1):ℕ):ℝ):=by
 have Vx:=Finset.sum_filter_add_sum_filter_not (range (X+1)) Nat.Prime
  (fun i=> w i • gL β i)
 have Vf:∑ i∈(range (X+1)).filter Nat.Prime,w i • gL β i
   =∑ p∈Nat.primesLE X,f β p:=by
  have Xq:Nat.primesLE X=(range (X+1)).filter Nat.Prime:=rfl
  rw [Xq]
  apply Finset.sum_congr rfl
  intro p hp
  have hp':=(mem_filter.mp hp).2
  have h2:max p 2=p:=max_eq_left hp'.two_le
  have Vb:Real.log (p:ℝ)≠0:=by
   have h1:(1:ℝ)< p:=by exact_mod_cast hp'.one_lt
   exact (Real.log_pos h1).ne'
  unfold w gL
  rw [h2,vonMangoldt_apply_prime hp',Complex.real_smul,← RJ,← Complex.ofReal_mul,
   one_div,inv_mul_cancel₀ Vb,Complex.ofReal_one,RL]
 have Xr:‖∑ i∈(range (X+1)).filter (fun i=>¬ i.Prime),w i • gL β i‖
   ≤(((Nat.sqrt X+1)*(Nat.log 2 X+1):ℕ):ℝ):=by
  calc
   _≤∑ i∈(range (X+1)).filter (fun i=>¬ i.Prime),
     (if IsPrimePow i then (1:ℝ) else 0):=by
     apply norm_sum_le_of_le
     intro i hi
     rw [norm_smul,Real.norm_of_nonneg (DV i).le,Fw]
     split_ifs with hpp
     ·have hi2:2≤ i:=hpp.two_le
      have hm:max i 2=i:=max_eq_left hi2
      have hl:0<Real.log (i:ℝ):=
       Real.log_pos (by exact_mod_cast (by omega:1< i))
      unfold w
      rw [hm,one_div,inv_mul_le_iff₀ hl,RU]
      exact vonMangoldt_le_log
     ·rw [vonMangoldt_eq_zero_iff.mpr hpp,RZ]
   _=(((range (X+1)).filter (fun i=>¬ i.Prime∧IsPrimePow i)).card:ℝ):=by
     rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,RQ,
      RU,Finset.filter_filter]
   _≤_:=by exact_mod_cast JE X
 have heq:∑ i∈(range (X+1)).filter Nat.Prime,w i • gL β i
   =∑ i∈range (X+1),w i • gL β i
    - ∑ i∈(range (X+1)).filter (fun i=>¬ i.Prime),w i • gL β i:=by
  rw [← Vx]; ring
 rw [← Vf,heq]
 exact (norm_sub_le _ _).trans (RB RN Xr)
lemma JF (ε:ℝ) (hε:0<ε) (X:ℕ) (hX:2≤X) :
  (((Nat.sqrt X+1)*(Nat.log 2 X+1):ℕ):ℝ)
   ≤2*(2/ε+1)*(X:ℝ)^((1/2:ℝ)+ε):=by
 have hX1:(1:ℝ)≤X:=by exact_mod_cast (by omega:1≤X)
 have hX0:(0:ℝ)<X:=by linarith
 have hs:((Nat.sqrt X:ℕ):ℝ)+1≤2*(X:ℝ)^(1/2:ℝ):=by
  have h1:((Nat.sqrt X:ℕ):ℝ)≤Real.sqrt X:=Real.nat_sqrt_le_real_sqrt
  have h2:(1:ℝ)≤Real.sqrt X:=Real.one_le_sqrt.mpr hX1
  rw [← Real.sqrt_eq_rpow]
  linarith
 have hl:((Nat.log 2 X:ℕ):ℝ)+1≤(2/ε+1)*(X:ℝ)^ε:=by
  have h1:(2:ℝ)^(Nat.log 2 X)≤X:=by
   exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2:(Nat.log 2 X:ℝ)*Real.log 2≤Real.log X:=by
   have h:=Real.log_le_log (by positivity) h1
   rwa [Real.log_pow] at h
  have h3:Real.log X≤(X:ℝ)^ε/ε:=Real.log_le_rpow_div hX0.le hε
  have h4:(1:ℝ)≤(X:ℝ)^ε:=Real.one_le_rpow hX1 hε.le
  have h5:(0.6931471803:ℝ)<Real.log 2:=Real.log_two_gt_d9
  have hn:(0:ℝ)≤Nat.log 2 X:=Nat.cast_nonneg _
  have h6:=RA hn (by linarith:(0:ℝ)≤Real.log 2 - 1/2)
  have h7:(2/ε+1)*(X:ℝ)^ε=2*((X:ℝ)^ε/ε)+(X:ℝ)^ε:=by ring
  rw [h7]
  linarith
 have Vu:(X:ℝ)^(1/2:ℝ)*(X:ℝ)^ε=(X:ℝ)^((1/2:ℝ)+ε):=
  (Real.rpow_add hX0 _ _).symm
 have hXe:(0:ℝ)≤(X:ℝ)^(1/2:ℝ):=Real.rpow_nonneg hX0.le _
 calc
  (((Nat.sqrt X+1)*(Nat.log 2 X+1):ℕ):ℝ)
   =(((Nat.sqrt X:ℕ):ℝ)+1)*(((Nat.log 2 X:ℕ):ℝ)+1):=by push_cast; ring
  _≤(2*(X:ℝ)^(1/2:ℝ))*((2/ε+1)*(X:ℝ)^ε):=
    RG hs hl (by positivity) (by positivity)
  _=2*(2/ε+1)*((X:ℝ)^(1/2:ℝ)*(X:ℝ)^ε):=by ring
  _=_:=by rw [Vu]
end OMA.A177800Unweight
open OMA.A177800Unweight in
theorem OMA.unweight:OMA.R_oeis_a177800_R1_H1_R1.H2:=by
 intro η C hη hC hΛ
 have hA:∀ (β:ℝ) (i:ℕ),2≤ i→
   ‖∑ n∈range (i+1),gL β n‖≤C*(i:ℝ)^(1 - η):=by
  intro β i hi
  have h0:=hΛ i β hi
  have Xs:∑ n∈Finset.Icc 1 i,(vonMangoldt n:ℝ)*((-1:ℂ)^(Nat.digits 2 n).sum)
     *Complex.exp (2*Real.pi*Complex.I*β*n)
    =∑ n∈Finset.Icc 1 i,gL β n:=
   Finset.sum_congr rfl (fun n _=>RJ _ _ _)
  have Xt:∑ n∈Finset.Icc 1 i,gL β n=∑ n∈range (i+1),gL β n:=by
   apply Finset.sum_subset
   ·intro n hn
    rw [mem_Icc] at hn
    rw [mem_range]
    omega
   ·intro n hn hn'
    rw [mem_range] at hn
    rw [mem_Icc] at hn'
    have hn0:n=0:=by omega
    subst hn0
    exact Fx β
  rw [Xs,Xt] at h0
  exact h0
 rcases lt_or_ge η 1 with hη1 | hη1
 ·have hε:0<(1 - η)/2:=by linarith
  refine ⟨2*C+2*(2/((1 - η)/2)+1),
   add_pos (by positivity) (mul_pos two_pos (add_pos (div_pos two_pos hε) one_pos)),?_⟩
  intro X β hX
  have hX1:(1:ℝ)≤X:=by exact_mod_cast (by omega:1≤X)
  have hX0:(0:ℝ)≤X:=by linarith
  have hB:∀ i,i≤X→‖∑ n∈range (i+1),gL β n‖≤C*(X:ℝ)^(1 - η):=by
   intro i hi
   rcases Nat.lt_or_ge i 2 with h2 | h2
   ·have hz:∑ n∈range (i+1),gL β n=0:=by
     apply Finset.sum_eq_zero
     intro n hn
     rw [mem_range] at hn
     have Xu:n=0∨n=1:=by omega
     rcases Xu with rfl | rfl
     ·exact Fx β
     ·exact JB β
    rw [hz,norm_zero]
    exact RA hC.le (Real.rpow_nonneg hX0 _)
   ·refine (hA β i h2).trans ?_
    apply SJ _ hC.le
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi) (by linarith)
  have hab:=JD β X _ hB
  have hsp:=split β X
  have hcb:=JF ((1 - η)/2) hε X hX
  have Vu:(1/2:ℝ)+(1 - η)/2=1 - η/2:=by ring
  rw [Vu] at hcb
  have WR:1/Real.log 2≤2:=by
   have h5:=Real.log_two_gt_d9
   rw [div_le_iff₀ (by linarith)]
   linarith
  have Vd:(X:ℝ)^(1 - η)≤(X:ℝ)^(1 - η/2):=
   Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h1:C*(X:ℝ)^(1 - η)*(1/Real.log 2)≤2*C*(X:ℝ)^(1 - η/2):=by
   calc
    C*(X:ℝ)^(1 - η)*(1/Real.log 2)
     ≤C*(X:ℝ)^(1 - η/2)*2:=
      RG (SJ Vd hC.le) WR
       (one_div_pos.mpr (Real.log_pos one_lt_two)).le
       (RA hC.le (Real.rpow_nonneg hX0 _))
    _=_:=by ring
  show ‖∑ p∈Nat.primesLE X,f β p‖≤_
  calc
   ‖∑ p∈Nat.primesLE X,f β p‖
    ≤‖∑ i∈range (X+1),w i • gL β i‖
     +(((Nat.sqrt X+1)*(Nat.log 2 X+1):ℕ):ℝ):=hsp
   _≤2*C*(X:ℝ)^(1 - η/2)
     +2*(2/((1 - η)/2)+1)*(X:ℝ)^(1 - η/2):=
     RB (hab.trans h1) hcb
   _=_:=by ring
 ·exfalso
  obtain ⟨p,hpge,hp⟩:=Nat.exists_infinite_primes (⌈Real.exp (2*C+1)⌉₊+3)
  have Vi:∀ i:ℕ,2≤ i→‖∑ n∈range (i+1),gL 0 n‖≤C:=by
   intro i hi
   refine (hA 0 i hi).trans ?_
   have hle:(i:ℝ)^(1 - η)≤1:=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega:1≤ i))
     (by linarith)
   have hm:=SJ hle hC.le
   rw [RU] at hm
   exact hm
  have e1:=Vi p (by omega)
  have e2:=Vi (p - 1) (by omega)
  have hpp:p - 1+1=p:=by omega
  rw [hpp] at e2
  rw [Finset.sum_range_succ] at e1
  have Ve:‖gL 0 p‖≤2*C:=by
   have hd:gL 0 p=(∑ n∈range p,gL 0 n+gL 0 p) - ∑ n∈range p,gL 0 n:=by ring
   rw [hd]
   exact (norm_sub_le _ _).trans (by linarith)
  rw [Fw,vonMangoldt_apply_prime hp] at Ve
  have Vu:Real.exp (2*C+1)≤ p:=by
   have h1:=Nat.le_ceil (Real.exp (2*C+1))
   have h2:((⌈Real.exp (2*C+1)⌉₊:ℕ):ℝ)≤ p:=by
    exact_mod_cast (by omega:⌈Real.exp (2*C+1)⌉₊≤ p)
   linarith
  have Vb:=Real.log_le_log (Real.exp_pos _) Vu
  rw [Real.log_exp] at Vb
  linarith
end
theorem OMA.primeTwist:OMA.R_oeis_a177800_R1.H1:=
 OMA.R_oeis_a177800_R1_H1_R1.main
  (OMA.R_oeis_a177800_R1_H1_R1_H1_R1.main OMA.binaryBound OMA.typeII)
  OMA.unweight
end
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/278391
section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean (via LTS Wiki)
noncomputable section
open Finset (sum_eq_single erase_eq_of_notMem prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_filter→SL,sum_congr→SM,sum_le_sum→SN,mul_sum→SO,sum_le_sum_of_subset_of_nonneg→SP,sum_mul→SQ,sum_nonneg→SR,sum_filter→SS,sum_const→zST,prod_congr→SU,mem_sigma→SV,sum_comm→SW,sum_add_distrib→SX,mem_map→SY,prod_nonneg→SZ,sum_sub_distrib→Ta,sum_eq_zero→Tb,sum_image→Tc,mul_prod_erase→Td,prod_filter→Te,card_univ→Tf,filter_subset→Tg,prod_eq_zero→Th,prod_pos→Ti,prod_insert→Tj,sum_subset→Tk,prod_const→Tl,prod_mul_distrib→Tm,prod_pow→Tn,prod_le_prod→To,mem_powerset→Tp,prod_map→Tq,sum_div→Tr,abs_sum_le_sum_abs→Ts,sum_range_succ→Tt,card_range→Tu,sum_union→Tv,sum_nbij'→Tw,sum_insert→Tx
open Finset renaming mem_univ→Qz,mem_range→QA,mem_erase→QB,mem_image→QC,card_le_card→QD,mem_Ico→QE,mem_insert→QF,disjoint_left→QG,Ico→QH,mem_union→QI,mem_insert_self→QJ,nonempty_iff_ne_empty→QK,mem_product→QL,mem_insert_of_mem→QM,mem_singleton→QN,Icc→QO,Ioc→QP,range→QQ,univ→QR,mem_Icc→QS,mem_Ioc→QT
open Real (rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming rpow_add→Ty,rpow_le_rpow_of_exponent_le→Tz,rpow_nonneg→TA,rpow_one→TB,log_le_log→TC,sq_sqrt→TD,rpow_neg→TE,sqrt_nonneg→TF,one_le_rpow→TG,mul_rpow→TH,rpow_pos_of_pos→TI,rpow_natCast→TJ,sqrt_eq_rpow→TK,rpow_le_rpow→TL,sqrt_le_sqrt→TM,rpow_mul_natCast→TN,log_natCast_nonneg→TO,pi_pos→TP,rpow_mul→TQ,rpow_le_rpow_of_nonpos→TR,rpow_def_of_pos→TS
open Real renaming norm_eq_abs→QU,log_nonneg→QV,log_pos→QW,log_pow→QX,log→QY,sqrt→QZ
open ArithmeticFunction (LSeries_mul')
open ArithmeticFunction renaming vonMangoldt→TT,moebius→TU,vonMangoldt_nonneg→TV,LSeriesSummable_mul→TW,mul_apply→TX,pmul_apply→TY
open ArithmeticFunction renaming vonMangoldt→Ra,zeta→Rb
open Complex (ofReal_im I_re I_im continuous_ofReal ofReal_ne_zero)
open Complex renaming norm_real→TZ,re_le_norm→Ua,ofReal_re→Ub,mul_im→Uc,sub_re→Ud,mul_re→Ue,abs_im_le_norm→Uf,ofReal_natCast→Ug,add_im→Uh,ofReal_one→Ui,norm_cpow_eq_rpow_re_of_pos→Uj,ofReal_sub→Uk,add_re→Ul,real_smul→Un,neg_re→Uo
open DirichletCharacter (isMultiplicative_toArithmeticFunction LFunction_apply_one_ne_zero)
open DirichletCharacter renaming differentiable_LFunction→Up,zetaMul_nonneg→Uq,LFunctionTrivChar₁→Ur,LFunctionTrivChar→Us,LFunction_modOne_eq→Ut,zetaMul→Uu
open DirichletCharacter renaming LFunction→Rc
open Nat (nth ceil)
open Nat renaming cast_nonneg→Uv,floor_le→Uw,mem_divisors→Ux,totient_pos→Uy,cast_mul→Uz,cast_one→UA,cast_le→UB,lt_floor_add_one→UC,floor_mono→UD,modEq_zero_iff_dvd→UE,cast_ne_zero→UF,cast_prod→UG,floor_natCast→UH,cast_zero→UI,mem_divisorsAntidiagonal→UJ,le_ceil→UK,ModEq→UL,prime_of_mem_primeFactors→UM,totient→UN,primeFactors_prod→UO,cast_pow→UP,le_floor→UQ,mem_primeFactors→UR,pos_of_dvd_of_pos→US,le_floor_iff→UT
open Nat renaming cast_pos→Rd,pos_of_ne_zero→Rf,zero_le→Rg,le_of_dvd→Rh,add_le_add_right→Ri,div_le_self→Rj,le_succ→Rk,mul_pos→Rl,cast_sub→Rm,mod_lt→Rn,div_mul_cancel→Ro,one_le_iff_ne_zero→Rp,sub_le→Rq,le_div_iff_mul_le→Rr,add_sub_cancel→Rs,div_add_mod→Rt
open Fintype renaming sum_prod_type→UU
open Fintype renaming prod_sum→Ru,sum_equiv→Rv
open Function renaming update→UV,Injective→UW,update_of_ne→UX
open Metric (ball closedBall_subset_closedBall)
open Metric renaming closedBall→UY,mem_closedBall→UZ
open _root_ renaming mul_le_mul_of_nonneg_left→Rw
open _root_ renaming mul_le_mul_of_nonneg_right→Rx
open _root_ renaming div_le_div_of_nonneg_right→Ry
open _root_ renaming div_le_div_of_nonneg_left→Rz
abbrev Aa (q:ℕ):=DirichletCharacter ℂ q
variable {ι:Type*}
variable {E:Type*}
variable {β:Type*}
variable {α:Type*}
variable {Q X q n N L k r p W d ν:ℕ}
variable {x M A a b m z t P c R D ε B K σ y h C l:ℝ}
variable {T:Finset ℕ}
variable {s:ℂ}
variable [NeZero q]
variable [Fintype ι]
variable [DecidableEq ι]
variable [Fintype E]
variable [DecidableEq E]
variable [Fintype β]
variable [DecidableEq β]
variable [Fintype α]
variable [DecidableEq α]
namespace OAI
namespace AY
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def Cg (k n:ℕ):ℕ:=(Rb^k) n
lemma FA (k n:ℕ) :
  Cg (k+1) n=∑ d∈n.divisors,Cg k d:=by
 simp only [Cg,Sg,ArithmeticFunction.mul_zeta_apply]
lemma FB (Q:ℕ) :
  let s:=(QO 1 Q).sigma fun q=> q.divisors
  let e:=fun x:(a:ℕ)×ℕ=>(x.2,x.1/x.2)
  (∀ x∈s,e x∈(QO 1 Q)×ˢ (QO 1 Q))∧Set.InjOn e s:=by
 classical
 let s:=(QO 1 Q).sigma fun q=> q.divisors
 let t:=(QO 1 Q)×ˢ (QO 1 Q)
 let e:(a:ℕ)×ℕ→ℕ×ℕ:=fun x=>(x.2,x.1/x.2)
 constructor
 ·
  rintro ⟨q,d⟩ hx
  obtain ⟨hq,hd⟩:=SV.mp hx
  obtain ⟨hq1,hqQ⟩:=QS.mp hq
  obtain ⟨hdq,hq0⟩:=Ux.mp hd
  have hd0:0< d:=US hdq hq1
  have Wu:d≤ q:=Rh hq1 hdq
  have Xv:0< q/d:=Nat.div_pos Wu hd0
  exact QL.mpr ⟨QS.mpr ⟨hd0,Wu.trans hqQ⟩,
   QS.mpr ⟨Xv,(Rj q d).trans hqQ⟩⟩
 ·
  rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
  obtain ⟨hq,hd⟩:=SV.mp hx
  obtain ⟨hq',hd'⟩:=SV.mp hy
  have hed:d=d':=RI Prod.fst he
  have heq:q/d=q'/d':=RI Prod.snd he
  have hdq:d∣q:=(Ux.mp hd).1
  have hdq':d'∣q':=(Ux.mp hd').1
  have hqq:q=q':=by rw [← Ro hdq,← Ro hdq',heq,hed]
  subst d'
  subst q'
  rfl
lemma JG (f:ℕ→ℝ) (hf:∀ n,0≤ f n) (Q:ℕ) :
  (∑ q∈QO 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ))≤
   (∑ d∈QO 1 Q,f d/(d:ℝ))*(harmonic Q:ℝ):=by
 classical
 let s:=(QO 1 Q).sigma fun q=> q.divisors
 let t:=(QO 1 Q)×ˢ (QO 1 Q)
 let e:(a:ℕ)×ℕ→ℕ×ℕ:=fun x=>(x.2,x.1/x.2)
 obtain ⟨Wv,he_inj⟩:=FB Q
 have Vj:(∑ q∈QO 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ))=
   ∑ x∈s,f (e x).1/(e x).1/(e x).2:=by
  dsimp only [s]
  rw [Finset.sum_sigma]
  apply SM rfl
  intro q hq
  rw [Tr]
  apply SM rfl
  intro d hd
  have hdq:=(Ux.mp hd).1
  dsimp only [e]
  rw [div_div,← Uz,Nat.mul_div_cancel' hdq]
 rw [Vj]
 calc
  _=∑ x∈s.image e,f x.1/(x.1:ℝ)/(x.2:ℝ):=by rw [Tc he_inj]
  _≤∑ x∈t,f x.1/(x.1:ℝ)/(x.2:ℝ):=
   SP (Finset.image_subset_iff.mpr Wv)
    (fun x _ _=>Sh (Sh (hf _) (Uv _)) (Uv _))
  _=_:=by
   simp only [t,Finset.sum_product,RY,SQ,SO,
    harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   rw [SW]
lemma JH (k Q:ℕ) :
  (∑ q∈QO 1 Q,(Cg k q:ℝ)/(q:ℝ))≤
   (harmonic Q:ℝ)^k:=by
 induction k with
 | zero=>
  by_cases hQ:Q=0
  ·subst Q; simp
  ·have hQ1:=Rp.mpr hQ
   simp [Cg,ArithmeticFunction.one_apply,ite_div,hQ1]
 | succ k ih=>
  have h:=JG (fun n=>(Cg k n:ℝ))
   (fun n=>Uv _) Q
  simp [FA] at ⊢
  apply h.trans
  rw [Sg]
  exact Rx ih (by
   simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   exact SR fun _ _=>inv_nonneg.mpr (Uv _))
def FC (f:ℕ→ℝ) (L U q c:ℕ):ℝ:=
 ∑ n∈(QP L U).filter (fun n=> n % q=c),f n
def BM (f:ℕ→ℝ) (Y q c:ℕ):ℝ:=
 FC f 0 Y q c
def Aq (x:ℝ) (q:ℕ):NNReal:=
 (QQ q).sup fun c=>if Nat.Coprime c q then
  NNReal.mk (|BM Ra ⌊x⌋₊ q c-x/q.totient|)
   (RH _) else 0
lemma JI (X:ℕ) {q c:ℕ} (hc:c< q) (Va:Nat.Coprime c q) :
  |BM Ra X q c-(X:ℝ)/q.totient|≤
   (Aq X q:ℝ):=by
 have h:=Finset.le_sup (f:=fun c=>if Nat.Coprime c q then
  NNReal.mk (|BM Ra ⌊(X:ℝ)⌋₊ q c -
   (X:ℝ)/q.totient|) (RH _) else 0) (QA.mpr hc)
 have hr:=NNReal.coe_le_coe.mpr h
 simpa only [RM Va,NNReal.coe_mk,UH,Aq] using hr
def DW:Prop:=
 ∀ A:ℝ,0<A→∃ b:ℝ,0< b∧∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀∧
  ∀ x:ℝ,x₀≤ x→
   (∑ q∈QO 1 ⌊x^(1/2:ℝ)*(QY x)^(-b)⌋₊,
    (Aq x q:ℝ))≤M*x*(QY x)^(-A)
lemma FD (hQX:Q≤X) (hL:1≤QY (X:ℝ)) :
  (harmonic Q:ℝ)≤2*QY (X:ℝ):=by
 have VK:(harmonic Q:ℝ)≤(harmonic X:ℝ):=by
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  exact SP (Finset.range_mono hQX) (by intros; positivity)
 have hh:=harmonic_le_one_add_log X
 linarith
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
def BR (x:ℝ) {q:ℕ} (χ:Aa q):ℂ:=
 ∑ n∈QP 0 ⌊x⌋₊,χ (n:ZMod q)*(Ra n:ℂ)
def An (x:ℝ) {q:ℕ} (χ:Aa q):ℂ:=
 BR x χ-if χ=1 then (x:ℂ) else 0
lemma JJ (x:ℝ) {q c:ℕ} (hq:0< q)
  (hc:c< q) (Va:Nat.Coprime c q) :
  ∑ χ:Aa q,χ (c:ZMod q)⁻¹*BR x χ=
   (q.totient:ℂ)*(BM Ra ⌊x⌋₊ q c:ℂ):=by
 classical
 have:NeZero q:=⟨ne_of_gt hq⟩
 have hu:=(ZMod.isUnit_iff_coprime c q).mpr Va
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q)↔n%q=c:=by
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
  exact eq_comm
 unfold BR
 simp_rw [SO,←RJ]
 rw [SW]
 simp_rw [←SQ,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp [BM,FC,SS,SO]
 apply SM rfl
 intro n _
 split_ifs<;>simp
lemma JK (x:ℝ) {q c:ℕ} (hq:0< q)
  (hc:c< q) (Va:Nat.Coprime c q) :
  ∑ χ:Aa q,χ (c:ZMod q)⁻¹*An x χ=
   (q.totient:ℂ)*((BM Ra ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):=by
 classical
 have:NeZero q:=⟨ne_of_gt hq⟩
 have hu:=(ZMod.isUnit_iff_coprime c q).mpr Va
 have Xw:IsUnit (c:ZMod q)⁻¹:=by
  obtain ⟨u,hu⟩:=hu
  rw [←hu,ZMod.inv_coe_unit]
  exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:=by exact_mod_cast ne_of_gt (Uy.mpr hq)
 simp only [An,mul_sub,Ta]
 rw [JJ x hq hc Va]
 simp [Finset.sum_ite_eq',MulChar.one_apply Xw]
 push_cast
 field_simp
lemma JL (x:ℝ) {q c:ℕ} (hq:0< q)
  (hc:c< q) (Va:Nat.Coprime c q) :
  |BM Ra ⌊x⌋₊ q c-x/q.totient|≤
   (∑ χ:Aa q,‖An x χ‖)/(q.totient:ℝ):=by
 have VO:(0:ℝ)< q.totient:=by exact_mod_cast Uy.mpr hq
 apply (Sc VO).mpr
 have hh:=JK x hq hc Va
 calc
  _=‖(q.totient:ℂ)*((BM Ra ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:=by
   rw [RD,Complex.norm_natCast,TZ,QU,RF]
  _=‖∑ χ:Aa q,χ (c:ZMod q)⁻¹*An x χ‖:=RI norm hh.symm
  _≤∑ χ:Aa q,‖χ (c:ZMod q)⁻¹*An x χ‖:=Se _ _
  _≤_:=by
   apply SN
   intro χ _
   rw [RD]
   exact mul_le_of_le_one_left (RK _) (χ.norm_le_one _)
def CK (x:ℝ) (q:ℕ):ℝ:=
 (∑ χ:Aa q,‖An x χ‖)/(q.totient:ℝ)
lemma JM (x:ℝ) (q:ℕ):0≤CK x q:=by
 unfold CK
 positivity
lemma JN (x:ℝ) {q:ℕ} (hq:0< q) :
  (Aq x q:ℝ)≤CK x q:=by
 change (Aq x q:ℝ)≤(⟨CK x q,JM x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with Va
 ·exact NNReal.coe_le_coe.mp (JL x hq (QA.mp hc) Va)
 ·exact bot_le
lemma JO (X:ℕ) {q:ℕ} (hq:0< q) :
  (∑ n∈(QP 0 X).filter (fun n=>¬Nat.Coprime n q),
   Ra n)≤(Nat.log 2 X:ℝ)*QY q:=by
 classical
 let S:=(QP 0 X).filter (fun n=>¬Nat.Coprime n q∧Ra n≠0)
 have he:(∑ n∈(QP 0 X).filter (fun n=>¬Nat.Coprime n q),
   Ra n)=∑ n∈S,Ra n:=by
  simp only [S,SS]
  apply SM rfl
  intro n _
  by_cases Va:Nat.Coprime n q<;>by_cases hn:Ra n=0<;>simp [Va,hn]
 rw [he]
 have Vc:S⊆(q^(Nat.log 2 X)).divisors:=by
  intro n hn
  obtain ⟨hnI,hnq,hnv⟩:=SL.mp hn
  obtain ⟨p,k,hp,_hk,hpkn⟩:=ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
  have hp':=Nat.prime_iff.mpr hp
  have hdp:p∣q:=by
   by_contra hd
   have hc:=(hp'.coprime_iff_not_dvd).mpr hd
   exact hnq (hpkn ▸ hc.pow_left k)
  have hkX:k≤Nat.log 2 X:=by
   apply Nat.le_log_of_pow_le (by norm_num:1<2)
   calc
    2^k≤ p^k:=Nat.pow_le_pow_left hp'.two_le k
    _=n:=hpkn
    _≤X:=(QT.mp hnI).2
  apply Ux.mpr
  refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
  rw [←hpkn]
  exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
 calc
  _≤∑ n∈(q^(Nat.log 2 X)).divisors,Ra n:=
   SP Vc (fun _ _ _=>TV)
  _=QY ((q^(Nat.log 2 X):ℕ):ℝ):=ArithmeticFunction.vonMangoldt_sum
  _=_:=by rw [UP,QX]
lemma JP {q:ℕ} (hq:0< q) (χ:Aa q) :
  χ.primitiveCharacter=1↔χ=1:=by
 have:NeZero q:=⟨ne_of_gt hq⟩
 constructor
 ·intro h
  rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 ·rintro rfl
  exact DirichletCharacter.primitiveCharacter_one
lemma JQ (x:ℝ) {q:ℕ} (hq:0< q)
  (χ:Aa q) :
  ‖BR x χ-BR x χ.primitiveCharacter‖≤
   (Nat.log 2 ⌊x⌋₊:ℝ)*QY q:=by
 have Xx (n:ℕ) (hn:Nat.Coprime n q) :
   χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):=by
  simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have Vg (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0:=
  χ.map_nonunit (fun h=>hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
  _=‖∑ n∈QP 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
    (Ra n:ℂ)‖:=by
   congr 1
   simp only [BR,sub_mul,Ta]
  _≤∑ n∈QP 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
    (Ra n:ℂ)‖:=Se _ _
  _≤∑ n∈(QP 0 ⌊x⌋₊).filter (fun n=>¬Nat.Coprime n q),Ra n:=by
   rw [SS]
   apply SN
   intro n _
   by_cases hn:Nat.Coprime n q
   ·simp [hn,Xx n hn]
   ·simp [RM hn,Vg n hn,RD,norm_neg,TZ,QU,RP TV]
    exact mul_le_of_le_one_left TV
     (χ.primitiveCharacter.norm_le_one _)
  _≤_:=JO _ hq
lemma JR (x:ℝ) {q:ℕ} (hq:0< q)
  (χ:Aa q) :
  ‖An x χ-An x χ.primitiveCharacter‖≤
   (Nat.log 2 ⌊x⌋₊:ℝ)*QY q:=by
 have he:An x χ-An x χ.primitiveCharacter=
   BR x χ-BR x χ.primitiveCharacter:=by
  simp only [An,JP hq χ]
  ring
 rw [he]
 exact JQ x hq χ
lemma JS (x:ℝ) {q:ℕ} (hq:0< q)
  (χ:Aa q) :
  ‖An x χ‖≤‖An x χ.primitiveCharacter‖+
   (Nat.log 2 ⌊x⌋₊:ℝ)*QY q:=by
 have hn:=RX (An x χ.primitiveCharacter)
  (An x χ-An x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (JR x hq χ) _)
lemma JT (x:ℝ) {q:ℕ} (hq:0< q) :
  CK x q≤
   (∑ χ:Aa q,‖An x χ.primitiveCharacter‖)/(q.totient:ℝ)+
   (Nat.log 2 ⌊x⌋₊:ℝ)*QY q:=by
 have:NeZero q:=⟨ne_of_gt hq⟩
 have VO:(0:ℝ)< q.totient:=by exact_mod_cast Uy.mpr hq
 have Vl:Fintype.card (Aa q)=q.totient:=by
  simpa only [Nat.card_eq_fintype_card] using
   DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold CK
 calc
  _≤(∑ χ:Aa q,(‖An x χ.primitiveCharacter‖+
    (Nat.log 2 ⌊x⌋₊:ℝ)*QY q))/(q.totient:ℝ):=
   Ry (SN (fun χ _=>JS x hq χ)) VO.le
  _=_:=by
   rw [SX,zST,Tf,Vl,RQ,add_div]
   congr 1
   exact mul_div_cancel_left₀ _ VO.ne'
def AP (x:ℝ) (d:ℕ):ℝ:=
 ∑ χ∈(QR:Finset (Aa d)).filter DirichletCharacter.IsPrimitive,
  ‖An x χ‖
lemma FE (x:ℝ) (d:ℕ):0≤AP x d:=by
 unfold AP
 positivity
lemma JU (x:ℝ) {q:ℕ} (hq:0< q) :
  (∑ χ:Aa q,‖An x χ.primitiveCharacter‖)≤
   ∑ d∈q.divisors,AP x d:=by
 classical
 let i:Aa q→Sigma (Aa):=
  fun χ=>⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (Aa)→Aa q:=
  fun p=>if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have VV (χ:Aa q):lift (i χ)=χ:=by
  dsimp [lift,i]
  rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:UW i:=by
  intro χ ψ h
  simpa only [VV] using RI lift h
 let S:=q.divisors.sigma (fun d=>
  (QR:Finset (Aa d)).filter DirichletCharacter.IsPrimitive)
 have Vc:QR.image i⊆S:=by
  intro p hp
  obtain ⟨χ,_,rfl⟩:=QC.mp hp
  exact SV.mpr ⟨Ux.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
   SL.mpr ⟨Qz _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
  _=∑ p∈QR.image i,‖An x p.2‖:=by rw [Tc (fun _ _ _ _ h=>hi h)]
  _≤∑ p∈S,‖An x p.2‖:=
   SP Vc (fun _ _ _=>RK _)
  _=_:=by rw [Finset.sum_sigma]; rfl
lemma JV (x:ℝ) {q:ℕ} (hq:0< q) :
  (Aq x q:ℝ)≤(∑ d∈q.divisors,AP x d)/(q.totient:ℝ)+
   (Nat.log 2 ⌊x⌋₊:ℝ)*QY q:=by
 apply (JN x hq).trans
 apply (JT x hq).trans
 exact add_le_add_left (Ry (JU x hq) (Uv _)) _
lemma JW (q:ℕ):q≤ q.divisors.card*q.totient:=by
 calc
  q=∑ d∈q.divisors,d.totient:=(Nat.sum_totient q).symm
  _≤∑ _d∈q.divisors,q.totient:=by
   apply SN
   intro d hd
   exact Rh (Uy.mpr (Rf (Ux.mp hd).2))
    (Nat.totient_dvd_of_dvd (Ux.mp hd).1)
  _=_:=by simp
lemma JX (q:ℕ):Cg 2 q=q.divisors.card:=by
 rw [show 2=1+1 from rfl,FA]
 calc
  _=∑ _d∈q.divisors,1:=by
   apply SM rfl
   intro d hd
   simp [Cg,ArithmeticFunction.zeta_apply_ne
    (US (Ux.mp hd).1 (Rf (Ux.mp hd).2)).ne']
  _=_:=by simp
lemma FF (Q:ℕ) :
  (∑ q∈QO 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:=by
 apply RW (SN (g:=fun q=>(Cg 2 q:ℝ)/(q:ℝ)) ?_)
  (JH 2 Q)
 intro q hq
 have hq0:(0:ℝ)< q:=by exact_mod_cast (QS.mp hq).1
 have hp:(0:ℝ)< q.totient:=by exact_mod_cast Uy.mpr (QS.mp hq).1
 rw [JX,div_le_div_iff₀ hp hq0,RL]
 exact_mod_cast JW q
lemma JY (f:ℕ→ℝ) (hf:∀ n,0≤ f n) (Q:ℕ) :
  (∑ q∈QO 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ))≤
   (∑ d∈QO 1 Q,f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:=by
 classical
 let s:=(QO 1 Q).sigma fun q=> q.divisors
 let t:=(QO 1 Q)×ˢ (QO 1 Q)
 let e:(a:ℕ)×ℕ→ℕ×ℕ:=fun x=>(x.2,x.1/x.2)
 obtain ⟨Wv,he_inj⟩:=FB Q
 have Vj:(∑ q∈QO 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ))≤
   ∑ x∈s,f (e x).1/(e x).1.totient/(e x).2.totient:=by
  dsimp only [s]
  rw [Finset.sum_sigma]
  apply SN
  intro q hq
  rw [Tr]
  apply SN
  intro d hd
  have hdq:=(Ux.mp hd).1
  have hq0:0< q:=(QS.mp hq).1
  have hd0:0< d:=US hdq hq0
  have hk0:=Nat.div_pos (Rh hq0 hdq) hd0
  have ht:(d.totient:ℝ)*(q/d).totient≤ q.totient:=by
   have hh:=Nat.totient_super_multiplicative d (q/d)
   rw [Nat.mul_div_cancel' hdq] at hh
   exact_mod_cast hh
  dsimp only [e]
  rw [div_div]
  exact Rz (hf d) (Sd
   (by exact_mod_cast Uy.mpr hd0) (by exact_mod_cast Uy.mpr hk0)) ht
 apply Vj.trans
 calc
  _=∑ x∈s.image e,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=by rw [Tc he_inj]
  _≤∑ x∈t,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=
   SP (Finset.image_subset_iff.mpr Wv)
    (fun x _ _=>Sh (Sh (hf _) (Uv _)) (Uv _))
  _=(∑ d∈QO 1 Q,f d/(d.totient:ℝ))*(∑ k∈QO 1 Q,(1:ℝ)/k.totient):=by
   simp [t,Finset.sum_product,RY,SQ,SO]
   rw [SW]
  _≤_:=Rw (FF Q)
   (SR (fun _ _=>Sh (hf _) (Uv _)))
lemma JZ (x:ℝ) (Q:ℕ) :
  (∑ q∈QO 1 Q,(Aq x q:ℝ))≤
   (∑ d∈QO 1 Q,AP x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
   (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*QY Q:=by
 calc
  _≤∑ q∈QO 1 Q,((∑ d∈q.divisors,AP x d)/(q.totient:ℝ)+
    (Nat.log 2 ⌊x⌋₊:ℝ)*QY q):=
   SN (fun q hq=>JV x (QS.mp hq).1)
  _=(∑ q∈QO 1 Q,(∑ d∈q.divisors,AP x d)/(q.totient:ℝ))+
    ∑ q∈QO 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*QY q:=SX
  _≤_:=by
   apply RB (JY _ (FE x) Q)
   calc
    _≤∑ _q∈QO 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*QY Q:=by
     apply SN
     intro q hq
     exact Rw (TC
      (by exact_mod_cast (QS.mp hq).1) (by exact_mod_cast (QS.mp hq).2))
      (Uv _)
    _=_:=by simp [RJ]
def Ag (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ:=
 ⟨fun n=>if n≤T then f n else 0,by simp⟩
@[simp] lemma CA (T n:ℕ) (f:ArithmeticFunction ℝ) :
 Ag T f n=if n≤T then f n else 0:=rfl
lemma Ka (U V:ℕ) :
  Ra=
   Ag U Ra+
   Ag V (TU:ArithmeticFunction ℝ)*ArithmeticFunction.log-
   Ag V (TU:ArithmeticFunction ℝ)*
    Ag U Ra*(Rb:ArithmeticFunction ℝ)+
   ((TU:ArithmeticFunction ℝ)-Ag V TU)*
    (Ra-Ag U Ra)*
    (Rb:ArithmeticFunction ℝ):=by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(TU:ArithmeticFunction ℝ)*Rb=1:=
  ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
  (Ag U Ra-Ra)*hmu
def Az (U:ℕ):ArithmeticFunction ℝ:=
 (Ra-Ag U Ra)*
  (Rb:ArithmeticFunction ℝ)
lemma DX (U n:ℕ) :
  Az U n=
   ∑ d∈n.divisors,if U< d then Ra d else 0:=by
 rw [Az,ArithmeticFunction.coe_mul_zeta_apply]
 apply SM rfl
 intro d _
 change Ra d-(if d≤U then Ra d else 0)=_
 by_cases hd:d≤U
 ·simp [hd,not_lt_of_ge hd]
 ·simp [hd,SC hd]
lemma Kb (U n:ℕ) :
  0≤Az U n:=by
 rw [DX]
 exact SR (fun _ _=>by split_ifs<;>positivity)
lemma Kc (U n:ℕ) :
  Az U n≤QY n:=by
 rw [DX,←ArithmeticFunction.vonMangoldt_sum]
 apply SN
 intro d _
 split_ifs
 ·rfl
 ·exact TV
lemma Kd {U n:ℕ} (hn:n≤U) :
  Az U n=0:=by
 rw [DX]
 apply Tb
 intro d hd
 have Wu:=Rh (Rf (Ux.mp hd).2)
  (Ux.mp hd).1
 exact RE (by omega)
open scoped ComplexConjugate
lemma Ke {ι:Type*} (s:Finset ι) (a:ι→ℝ)
  (w:ι→ι→ℝ) (hw:∀ i∈s,∀ j∈s,0≤ w i j)
  (hs:∀ i∈s,∀ j∈s,w i j=w j i) :
  (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j):=by
 have hh:(∑ i∈s,∑ j∈s,a i*a j*w i j)≤
   ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2:=by
  apply SN
  intro i hi
  apply SN
  intro j hj
  have h:=RA (RC (a i-a j)) (hw i hi j hj)
  nlinarith
 have Xy:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):=by
  rw [SW]
  apply SM rfl
  intro i hi
  apply SM rfl
  intro j hj
  rw [hs j hj i hi]
 calc
  _≤_:=hh
  _=_:=by
   simp_rw [←Tr,SX]
   rw [Xy]
   simp only [SO]
   ring
lemma FG {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
  ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):=by
 calc
  _=∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:=by
   rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
   simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,SO,map_sum]
   rw [SW]
   apply SM rfl
   intro i _
   apply SM rfl
   intro j _
   change (c j*(conj (c i)*inner ℂ (v i) (v j))).re=_
   congr 1
   ring
  _≤∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:=by
   apply SN
   intro i _
   apply SN
   intro j _
   simpa only [RD,Complex.norm_conj,RJ] using
    Ua (conj (c i)*(c j*inner ℂ (v i) (v j)))
  _≤_:=Ke s (fun i=>‖c i‖)
   (fun i j=>‖inner ℂ (v i) (v j)‖) (fun _ _ _ _=>RK _)
   (fun i _ j _=>by rw [←inner_conj_symm,Complex.norm_conj])
lemma Kf {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
  (hrows:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
  (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:=by
 let c:ι→ℂ:=fun i=>inner ℂ (v i) x
 let y:E:=∑ i∈s,c i • v i
 let A:ℝ:=∑ i∈s,‖c i‖^2
 have hA:0≤A:=SR (fun _ _=>RC _)
 have hy:‖y‖^2≤B*A:=by
  apply (FG s v c).trans
  calc
   _≤∑ i∈s,‖c i‖^2*B:=SN
    (fun i hi=>Rw (hrows i hi) (RC _))
   _=B*A:=by rw [←SQ,RF]
 have hxy:inner ℂ x y=(A:ℂ):=by
  simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
  apply SM rfl
  intro i _
  rw [←inner_conj_symm x (v i)]
  simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:=norm_inner_le_norm (𝕜:=ℂ) x y
 rw [hxy,TZ,QU,RP hA] at hn
 have hn2:A^2≤‖x‖^2*‖y‖^2:=by nlinarith [RK x,RK y]
 have Vh:=Rw hy (RC ‖x‖)
 change A≤B*‖x‖^2
 by_cases hA0:A=0
 ·rw [hA0]
  exact RA hB (RC _)
 ·apply le_of_mul_le_mul_right (a:=A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
  calc
   A*A=A^2:=by ring
   _≤_:=hn2.trans Vh
   _=_:=by ring
def Af (x:ℝ):ℂ:=Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma Qx:Af 0=1:=by simp [Af]
@[simp] lemma Qy (x:ℝ):‖Af x‖=1:=by simp [Af,Complex.norm_exp]
lemma FH (x y:ℝ):Af (x+y)=Af x*Af y:=by
 unfold Af
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma FI (x:ℝ):conj (Af x)=Af (-x):=by
 unfold Af
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast
 ring
lemma FJ (n:ℕ) (x:ℝ):Af ((n:ℝ)*x)=Af x^n:=by
 unfold Af
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma Kg (hx:|x|≤1/2) :
  4*|x|≤‖Af x-1‖:=by
 rw [Af,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:=by
  rw [RR,Sb TP]
  nlinarith [TP]
 have h:=Real.mul_abs_le_abs_sin hs
 rw [RR,Sb TP] at h
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:=by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:=by ring
 rw [hid,QU,RR,Sb (by norm_num:(0:ℝ)<2)]
 linarith
lemma Kh (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0) :
  ‖∑ n∈QQ N,Af ((n:ℝ)*x)‖≤1/(2*|x|):=by
 have ha:=abs_pos.mpr hx0
 have Vk:=Kg hx
 have hn:=Si (by positivity:0<4*|x|) Vk
 have he:=geom_sum_mul (Af x) N
 have Ve:=RI norm he
 rw [RD] at Ve
 have hu:‖Af x^N-1‖≤2:=by
  calc
   _≤‖Af x^N‖+‖(1:ℂ)‖:=Sq _ _
   _=2:=by simp [Sr]; norm_num
 have htimes:‖∑ n∈QQ N,Af x^n‖*(4*|x|)≤2:=by exact (Rw Vk (RK _)).trans (Ve.trans_le hu)
 simp_rw [FJ]
 apply (Sc (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma Ki {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
  (ht:∀ i∈s,1≤ t i∧t i≤D)
  (hsep:∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
  (∑ i∈s,1/t i)≤(harmonic D:ℝ):=by
 classical
 let r:ι→ℕ:=fun i=>⌊t i⌋₊
 have hr:∀ i∈s,r i∈QO 1 D:=by
  intro i hi
  exact QS.mpr ⟨UQ (by simpa using (ht i hi).1),
   Nat.floor_le_of_le (ht i hi).2⟩
 have Vy:Set.InjOn r s:=by
  intro i hi j hj he
  by_contra hij
  have h:=hsep i hi j hj hij
  have hil:=Uw (RW (by norm_num:(0:ℝ)≤1) (ht i hi).1)
  have hjl:=Uw (RW (by norm_num:(0:ℝ)≤1) (ht j hj).1)
  have hiu:=UC (t i)
  have hju:=UC (t j)
  change ⌊t i⌋₊=⌊t j⌋₊ at he
  rw [he] at hil hiu
  rcases le_abs.mp h with h|h<;>linarith
 calc
  _≤∑ i∈s,1/(r i:ℝ):=by
   apply SN
   intro i hi
   apply one_div_le_one_div_of_le
   ·exact_mod_cast (QS.mp (hr i hi)).1
   ·exact Uw (RW (by norm_num:(0:ℝ)≤1) (ht i hi).1)
  _=∑ k∈s.image r,1/(k:ℝ):=(Tc (f:=fun k:ℕ=>(1:ℝ)/k) Vy).symm
  _≤∑ k∈QO 1 D,1/(k:ℝ):=
   SP (Finset.image_subset_iff.mpr hr)
    (fun _ _ _=>by positivity)
  _=_:=by simp [harmonic_eq_sum_Icc]
lemma Kj {ι:Type*} (s:Finset ι) (t:ι→ℝ)
  {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤ t i∧t i≤1)
  (hsep:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
  (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):=by
 have hDr:0<(D:ℝ):=by exact_mod_cast hD
 have hh:=Ki s (fun i=>(D:ℝ)*t i) D
  (fun i hi=>⟨by
    have h:=Rw (ht i hi).1 hDr.le
    field_simp at h
    nlinarith,
   by nlinarith [(ht i hi).2]⟩)
  (fun i hi j hj hij=>by
   rw [←mul_sub,RR,Sb hDr]
   have h:=(Sa hDr).mp (hsep i hi j hj hij)
   nlinarith)
 have hm:=Rw hh hDr.le
 rw [SO] at hm
 calc
  _=∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):=by
   apply SM rfl
   intro i _
   field_simp
  _≤_:=hm
@[simp] lemma Kk (m:ℤ):Af m=1:=by
 unfold Af
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):=by
  push_cast
  ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma Kl (x:ℝ) (m:ℤ):Af (x-m)=Af x:=by
 rw [sub_eq_add_neg,FH]
 have h:Af (-(m:ℝ))=1:=by simpa using Kk (-m)
 rw [h,RU]
def Cs (x:ℝ):ℝ:=x-(⌊x+1/2⌋:ℤ)
lemma FK (x:ℝ):|Cs x|≤1/2:=by
 have hl:=Int.floor_le (x+1/2)
 have hu:=Int.lt_floor_add_one (x+1/2)
 dsimp [Cs]
 exact Sp.mpr ⟨by linarith,by linarith⟩
lemma Km (x:ℝ):Af (Cs x)=Af x:=Kl _ _
lemma Kn (N:ℕ) (x:ℝ) :
  (∑ n∈QQ N,Af ((n:ℝ)*Cs x))=
   ∑ n∈QQ N,Af ((n:ℝ)*x):=by
 simp_rw [FJ,Km]
lemma Ko {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
  (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
  (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j) :
  1/(D:ℝ)≤|Cs (θ i-a)-Cs (θ j-a)|:=by
 have h:=hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [Cs]
 convert h using 2
 push_cast
 ring
lemma FL {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
  {D:ℕ} (hD:0<D)
  (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
  (N:ℕ) {i:ι} (hi:i∈s) :
  (∑ j∈s,‖∑ n∈QQ N,Af ((n:ℝ)*(θ j-θ i))‖)≤
   (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
 classical
 let t:=s.erase i
 let r:=fun j=>Cs (θ j-θ i)
 have hDr:0<(D:ℝ):=by exact_mod_cast hD
 have hr:∀ j∈t,1/(D:ℝ)≤|r j|:=by
  intro j hj
  rcases QB.mp hj with ⟨hji,hjs⟩
  exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈t,r j≠0:=by
  intro j hj hj0
  have h:=hr j hj
  rw [hj0,abs_zero] at h
  exact (not_le_of_gt (one_div_pos.mpr hDr)) h
 have Ww:∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:=by
  intro j hj k hk hjk
  exact Ko s θ hsep (θ i)
   (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have VG:∀ b:Bool,
   (∑ j∈t.filter (fun j=>decide (0≤ r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):=by
  intro b
  apply Kj _ _ hD
  ·intro j hj
   exact ⟨hr j ((SL.mp hj).1),(FK _).trans (by norm_num)⟩
  ·intro j hj k hk hjk
   have h:=Ww j ((SL.mp hj).1) k ((SL.mp hk).1) hjk
   have hjb:=(SL.mp hj).2
   have hkb:=(SL.mp hk).2
   cases b<;>simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
   ·simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
   ·simpa only [RP hjb,RP hkb] using h
 have hrec:(∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):=by
  have hp:=VG true
  have hm:=VG false
  simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
  have he:=Finset.sum_filter_add_sum_filter_not t (fun j=>0≤ r j) (fun j=>1/|r j|)
  linarith
 have hoff:(∑ j∈t,‖∑ n∈QQ N,Af ((n:ℝ)*(θ j-θ i))‖)≤
   (D:ℝ)*(harmonic D:ℝ):=by
  calc
   _≤∑ j∈t,1/(2*|r j|):=by
    apply SN
    intro j hj
    rw [←Kn]
    exact Kh N (FK _) (hn j hj)
   _=(∑ j∈t,1/|r j|)/2:=by
    rw [Tr]
    apply SM rfl
    intro j _
    ring
   _≤_:=by linarith
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈QQ N,Af ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd]
 linarith
def Ct (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N):=
 WithLp.toLp 2 (fun n=>Af (-((n:ℕ):ℝ)*θ))
lemma Kp (N:ℕ) (θ η:ℝ) :
  inner ℂ (Ct N θ) (Ct N η)=
   ∑ n∈QQ N,Af ((n:ℝ)*(θ-η)):=by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Ct]
 simp_rw [RF (Af _)]
 simp_rw [FI,←FH]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):=by
  intro n
  ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>Af ((n:ℝ)*(θ-η))) N
lemma Kq (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
  inner ℂ (Ct N θ) (WithLp.toLp 2 a)=
   ∑ n:Fin N,a n*Af (((n:ℕ):ℝ)*θ):=by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Ct]
 apply SM rfl
 intro n _
 rw [FI]
 congr 2
 ring
lemma Kr {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
  {D:ℕ} (hD:0<D)
  (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
  (N:ℕ) (a:Fin N→ℂ) :
  (∑ i∈s,‖∑ n:Fin N,a n*Af (((n:ℕ):ℝ)*θ i)‖^2)≤
   ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 have hH:0≤(harmonic D:ℝ):=by
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  exact SR (fun _ _=>by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (Ct N (θ i))
   (Ct N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
  intro i hi
  simp_rw [Kp]
  have hh:=FL s (fun i=>-θ i) hD
   (fun j hj k hk hjk m=>by
    have h:=hsep j hj k hk hjk (-m)
    have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):=by
     push_cast
     ring
    rw [he,abs_neg]
    exact h) N hi
  convert hh using 1
  apply SM rfl
  intro j _
  congr 1
  apply SM rfl
  intro n _
  congr 1
  ring
 have h:=Kf s (fun i=>Ct N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [Kq,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma Ks (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:=by
 have hn:r.num≠0:=fun h=>hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:=by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,Sb (by exact_mod_cast r.den_pos:(0:ℝ)< r.den)]
 exact Ry ha (Uv _)
lemma Kt {r t:ℚ} {Q:ℕ} (hr:0≤ r∧r<1) (ht:0≤ t∧t<1) (hrt:r≠t)
  (hrQ:r.den≤Q) (htQ:t.den≤Q) (m:ℤ) :
  1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:=by
 have hu0:r-t-(m:ℚ)≠0:=by
  intro he
  have hm0:m=0:=by
   have hlo:(-1:ℚ)<(m:ℚ):=by linarith [hr.1,ht.2]
   have hup:(m:ℚ)<1:=by linarith [ht.1,hr.2]
   have h1:(-1:ℤ)< m:=by exact_mod_cast hlo
   have h2:m<1:=by exact_mod_cast hup
   omega
  simp only [hm0,Int.cast_zero,St,sub_eq_zero] at he
  exact hrt he
 have hd:(r-t-(m:ℚ)).den≤Q^2:=by
  rw [Rat.sub_intCast_den]
  calc
   _≤ r.den*t.den:=Rh (Rl r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
   _≤Q*Q:=Nat.mul_le_mul hrQ htQ
   _=_:=by ring
 have hl:=Ks (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
  (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
  (by exact_mod_cast hd)).trans hl
lemma Ku (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
  (hs:∀ r∈s,0≤ r∧r<1∧r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
  (∑ r∈s,‖∑ n:Fin N,a n*Af (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
   ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 have h:=Kr s (fun r=>(r:ℝ)) (SG hQ 2)
  (fun r hr t ht hrt m=>Kt
   ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
   (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [UP] using h
lemma Kv (a:ZMod q) :
  conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):=by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma Kw (χ:Aa q) :
  conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:Aa q) 1:=by
 simp [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul]
 apply SM rfl
 intro a _
 rw [Kv]
 have h:conj (χ a)=(χ⁻¹) a:=MulChar.star_apply' χ a
 rw [h,RF]
lemma Kx {χ:Aa q} (hχ:χ.IsPrimitive) :
  gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):=by
 have hf:ZMod.dft χ=(fun k=>χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):=by
  funext k
  exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:=congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 simp [smul_eq_mul] at hh
 rw [Kw,RF]
 exact hh
lemma FM {χ:Aa q} (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):=by
 have h:=Kx hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def CB {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
 EuclideanSpace ℂ (Aa q):=WithLp.toLp 2 (fun χ=>χ u)
lemma Ky (χ:Aa q) (u:(ZMod q)ˣ) :
  conj (χ u)=χ (u.val⁻¹):=by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma Kz (u v:(ZMod q)ˣ) :
  inner ℂ (CB u) (CB v)=if u=v then (q.totient:ℂ) else 0:=by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,CB]
 simp_rw [Ky]
 have he:(∑ χ:Aa q,χ v*χ (u.val⁻¹))=
   ∑ χ:Aa q,χ (u.val⁻¹)*χ v:=by
  apply SM rfl
  intro χ _
  rw [RF]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma KA {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
  (∑ χ:Aa q,‖∑ u:(ZMod q)ˣ,f u*χ u‖^2)≤
   (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):=by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
   ‖inner ℂ (CB u) (CB v)‖)=(q.totient:ℝ):=by
  intro u
  simp only [Kz]
  simp_rw [apply_ite norm]
  simp
 have h:=FG QR (fun u:(ZMod q)ˣ=>CB u) f
 simp_rw [hv] at h
 rw [←SQ,RF] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,CB,Finset.sum_apply,Pi.smul_apply,
  smul_eq_mul] using h
def AQ {q N:ℕ} (a:Fin N→ℂ) (χ:Aa q):ℂ:=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def Bn (a:Fin N→ℂ) (u:ZMod q):ℂ:=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma DY {q:ℕ} {χ:Aa q} (hχ:χ.IsPrimitive) :
  (χ⁻¹).IsPrimitive:=by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma KB (χ:Aa q) (f:ZMod q→ℂ) :
  (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:=by
 symm
 apply Fintype.sum_of_injective Units.val Units.val_injective
 ·intro x hx
  have hu:¬IsUnit x:=by
   rintro ⟨u,rfl⟩
   exact hx ⟨u,rfl⟩
  rw [MulChar.map_nonunit _ hu,Sf]
 ·intro u
  rfl
lemma FN (a:Fin N→ℂ) {χ:Aa q} (hχ:χ.IsPrimitive) :
  gaussSum (χ⁻¹) ZMod.stdAddChar*AQ a χ=
   ∑ u:(ZMod q)ˣ,Bn (q:=q) a (u:ZMod q)*(χ⁻¹) u:=by
 have hg (n:Fin N):=gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
  (DY hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold AQ
 rw [SO]
 calc
  _=∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):=by
   apply SM rfl
   intro n _
   rw [hg]
   ring
  _=∑ x:ZMod q,(χ⁻¹) x*Bn a x:=by
   simp only [gaussSum,AddChar.mulShift_apply,SO,Bn]
   rw [SW]
   apply SM rfl
   intro x _
   apply SM rfl
   intro n _
   ring
  _=∑ u:(ZMod q)ˣ,(χ⁻¹) u*Bn (q:=q) a (u:ZMod q):=KB _ _
  _=_:=by
   apply SM rfl
   intro u _
   rw [RF]
lemma KC (a:Fin N→ℂ) :
  (q:ℝ)/(q.totient:ℝ)*
    (∑ χ∈(QR:Finset (Aa q)).filter (fun χ=>χ.IsPrimitive),
     ‖AQ a χ‖^2)≤
   ∑ u:(ZMod q)ˣ,‖Bn (q:=q) a (u:ZMod q)‖^2:=by
 classical
 have hφ:(0:ℝ)< q.totient:=by exact_mod_cast Uy.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
    (∑ χ∈(QR:Finset (Aa q)).filter (fun χ=>χ.IsPrimitive),
     ‖AQ a χ‖^2)≤
   (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖Bn (q:=q) a (u:ZMod q)‖^2):=by
  rw [SO]
  calc
   _=∑ χ∈(QR:Finset (Aa q)).filter (fun χ=>χ.IsPrimitive),
     ‖∑ u:(ZMod q)ˣ,Bn (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=by
    apply SM rfl
    intro χ hχ
    have hp:=(SL.mp hχ).2
    have h:=RI (fun z:ℂ=>‖z‖^2) (FN a hp)
    rwa [RD,RV,FM (DY hp)] at h
   _≤∑ χ:Aa q,‖∑ u:(ZMod q)ˣ,Bn (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=
    SP (Tg _ _) (fun _ _ _=>RC _)
   _=∑ χ:Aa q,‖∑ u:(ZMod q)ˣ,Bn (q:=q) a (u:ZMod q)*χ u‖^2:=by
    exact Fintype.sum_bijective (fun χ:Aa q=>χ⁻¹)
     inv_involutive.bijective _ _ (fun _=>rfl)
   _≤_:=KA _
 rw [div_mul_eq_mul_div]
 exact (Sa hφ).mpr (by simpa only [RF] using hs)
def Cu (u:(ZMod q)ˣ):ℚ:=(u.val.val:ℚ)/q
lemma FO (u:(ZMod q)ˣ):(Cu u).den=q:=by
 have hc:Nat.Coprime u.val.val q:=(ZMod.isUnit_iff_coprime _ _).mp
  (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:Cu u=Rat.divInt (u.val.val:ℤ) (q:ℤ):=by
  rw [Rat.divInt_eq_div]
  simp only [Cu,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [RE (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
  Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma FP (u:(ZMod q)ˣ) :
  0≤Cu u∧Cu u<1:=by
 have hq:(0:ℚ)< q:=by exact_mod_cast NeZero.pos q
 exact ⟨Sh (Uv _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def Dq (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:=Cu x.2
lemma KD (Q:ℕ) :
  UW (Dq (Q:=Q)):=by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:=RI Rat.den he
 simp only [Dq,FO] at hd
 have hqr:q=r:=Fin.ext (by omega)
 subst r
 have hv:u=v:=by
  apply Units.val_injective
  apply ZMod.val_injective
  have hq:((q.val+1:ℕ):ℚ)≠0:=by positivity
  have he':=(div_left_inj' hq).mp he
  exact_mod_cast he'
 subst v
 rfl
lemma KE (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
  Bn (q:=q) a (u:ZMod q)=
   ∑ n:Fin N,a n*Af (((n:ℕ):ℝ)*(Cu u:ℝ)):=by
 unfold Bn
 apply SM rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):=by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold Af Cu
 push_cast
 congr 1
 ring
lemma DZ (Q N:ℕ) (a:Fin N→ℂ) :
  (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   (∑ χ∈(QR:Finset (Aa (q.val+1))).filter (fun χ=>χ.IsPrimitive),
    ‖AQ a χ‖^2))≤
   ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 classical
 by_cases hQ:Q=0
 ·subst Q
  simp [zero_pow (by decide:2≠0)]
  positivity
 have Wc:0<Q:=Rf hQ
 let s:Finset ℚ:=QR.image (Dq (Q:=Q))
 have hs:∀ r∈s,0≤ r∧r<1∧r.den≤Q:=by
  intro r hr
  obtain ⟨⟨q,u⟩,_,rfl⟩:=QC.mp hr
  exact ⟨(FP u).1,(FP u).2,by
   rw [Dq,FO]
   omega⟩
 calc
  _≤∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖Bn (q:=q.val+1) a (u:ZMod (q.val+1))‖^2:=
   SN (fun _ _=>KC a)
  _=∑ r∈s,‖∑ n:Fin N,a n*Af (((n:ℕ):ℝ)*(r:ℝ))‖^2:=by
   dsimp only [s]
   rw [Tc (KD Q).injOn,Fintype.sum_sigma]
   apply SM rfl
   intro q _
   apply SM rfl
   intro u _
   rw [KE]
   rfl
  _≤_:=Ku s Wc hs N a
lemma KF {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
  (hw:∀ i∈s,0≤ w i) :
  (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):=by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 ·intro i hi
  exact RA (hw i hi) (RC _)
 ·intro i hi
  exact RA (hw i hi) (RC _)
 ·intro i _
  exact le_of_eq (by ring)
def Ar (Q:ℕ)
  (f:(q:Fin Q)→Aa (q.val+1)→ℝ):ℝ:=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
  ∑ χ∈(QR:Finset (Aa (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
lemma Ea (f:(q:Fin Q)→Aa (q.val+1)→ℝ)
  (hf:∀ q χ,0≤ f q χ):0≤Ar Q f:=by
 apply SR
 intro q _
 exact RA (by positivity) (SR (fun χ _=>hf q χ))
lemma KG (f g:(q:Fin Q)→Aa (q.val+1)→ℝ) :
  (Ar Q (fun q χ=> f q χ*g q χ))^2≤
   Ar Q (fun q χ=> f q χ^2)*
   Ar Q (fun q χ=> g q χ^2):=by
 classical
 let w:(Σ q:Fin Q,Aa (q.val+1))→ℝ:=fun x=>
  if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,Aa (q.val+1)):0≤ w x:=by
  dsimp [w]
  split<;>positivity
 have Vj (a:(q:Fin Q)→Aa (q.val+1)→ℝ) :
   (∑ x:Σ q:Fin Q,Aa (q.val+1),w x*a x.1 x.2)=
    Ar Q a:=by
  rw [Fintype.sum_sigma]
  unfold Ar
  apply SM rfl
  intro q _
  rw [SO,SS]
  apply SM rfl
  intro χ _
  dsimp [w]
  split<;>simp_all
 have h:=KF QR w (fun x=> f x.1 x.2) (fun x=> g x.1 x.2)
  (fun x _=>hw x)
 rw [←Vj (fun q χ=> f q χ*g q χ),←Vj (fun q χ=> f q χ^2),
  ←Vj (fun q χ=> g q χ^2)]
 exact h
lemma KH (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
  (Ar Q (fun _ χ=>‖AQ a χ*AQ b χ‖))^2≤
   (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
   (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
 have h:=KG (Q:=Q)
  (fun _ χ=>‖AQ a χ‖) (fun _ χ=>‖AQ b χ‖)
 simp only [RD]
 exact h.trans (RG (DZ Q M a) (DZ Q N b)
  (Ea _ (fun _ _=>RC _))
  ((Ea _ (fun _ _=>RC _)).trans (DZ Q M a)))
lemma KI {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
  {D:ℕ} (hD:0<D)
  (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
  (N:ℕ) {i:ι} (hi:i∈s) :
  (∑ j∈s.erase i,‖∑ n∈QQ N,Af ((n:ℝ)*(θ j-θ i))‖)≤
   (D:ℝ)*(harmonic D:ℝ):=by
 have h:=FL s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈QQ N,Af ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd] at h
 linarith
lemma KJ {a b:ZMod q} (hab:a≠b) (m:ℤ) :
  1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:=by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:=by
  intro he
  have h:=RI (fun t:ℤ=>(t:ZMod q)) he
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,RZ,
   St,Int.cast_zero,ZMod.natCast_zmod_val] at h
  exact hab (sub_eq_zero.mp h)
 have VU:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:=by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)< q:=by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
   ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):=by
  push_cast
  field_simp
 rw [he,abs_div,Sb hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
  Ry VU hq.le
lemma KK (u:ZMod q) :
  Bn (q:=q) (fun _:Fin N=>1) u=
   ∑ n∈QQ N,Af ((n:ℝ)*((u.val:ℝ)/q)):=by
 unfold Bn
 rw [←Fin.sum_univ_eq_sum_range]
 apply SM rfl
 intro n _
 rw [RL]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:=by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold Af
 push_cast
 congr 1
 ring
lemma FQ {q:ℕ} (hq:1< q) {χ:Aa q}
  (hχ:χ.IsPrimitive) (N:ℕ) :
  ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤QZ q*(harmonic q:ℝ):=by
 classical
 let:NeZero q:=⟨by omega⟩
 let:Fact (1< q):=⟨hq⟩
 let θ:ZMod q→ℝ:=fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:=fun u=>‖∑ n∈QQ N,Af ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(QR:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):=by
  have h:=KI QR θ (by omega:0< q)
   (fun _ _ _ _ hne m=>KJ hne m) N (Qz (0:ZMod q))
  simpa only [θ,ZMod.val_zero,UI,zero_div,St,f] using h
 have hu:QR.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(QR:Finset (ZMod q)).erase 0:=by
  intro x hx
  obtain ⟨u,_,rfl⟩:=QC.mp hx
  exact QB.mpr ⟨Units.ne_zero u,Qz _⟩
 have hg:=FN (fun _:Fin N=>1) hχ
 have Ve:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):=by
  calc
   _=‖∑ u:(ZMod q)ˣ,Bn (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:=by
    simpa only [RD,AQ,RL] using RI norm hg
   _≤∑ u:(ZMod q)ˣ,‖Bn (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:=Se _ _
   _≤∑ u:(ZMod q)ˣ,f (u:ZMod q):=by
    apply SN
    intro u _
    rw [RD,KK]
    exact mul_le_of_le_one_right (RK _) ((χ⁻¹).norm_le_one _)
   _=∑ x∈QR.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:=by rw [Tc Units.val_injective.injOn]
   _≤∑ x∈(QR:Finset (ZMod q)).erase 0,f x:=
    SP hu (fun _ _ _=>RK _)
   _≤_:=hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=QZ q:=by
  have hs:=FM (DY hχ)
  rw [←hs,Real.sqrt_sq (RK _)]
 rw [hgn] at Ve
 have hsq:(QZ (q:ℝ))^2=(q:ℝ):=TD (Uv _)
 have Vm:0<QZ (q:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast (show 0< q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=QZ q*(QZ q*(harmonic q:ℝ)):=by
  calc
   _=(QZ (q:ℝ))^2*(harmonic q:ℝ):=by rw [hsq]
   _=_:=by ring
 rw [he] at Ve
 exact (mul_le_mul_iff_right₀ Vm).mp Ve
lemma KL (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
  (hw0:0≤ w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
  (hg:∀ n≤N,‖∑ i∈QQ n,g i‖≤B) :
  ‖∑ i∈QQ N,(w i:ℂ)*g i‖≤2*w (N-1)*B:=by
 have WS (n:ℕ):0≤ w n:=hw0.trans (hw (Rg n))
 have hd (n:ℕ):0≤ w (n+1)-w n:=Sk.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [Un] at he
 rw [he]
 calc
  _≤‖(w (N-1):ℂ)*(∑ i∈QQ N,g i)‖+
    ‖∑ i∈QQ (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈QQ (i+1),g j)‖:=Sq _ _
  _≤ w (N-1)*B+(∑ i∈QQ (N-1),(w (i+1)-w i)*B):=by
   apply RB
   ·rw [RD,TZ,QU,RP (WS _)]
    exact Rw (hg N RN) (WS _)
   ·refine (Se _ _).trans (SN ?_)
    intro i hi
    rw [RD,TZ,QU,RP (hd _)]
    exact Rw (hg (i+1) (by have h:=QA.mp hi; omega)) (hd _)
  _=w (N-1)*B+(w (N-1)-w 0)*B:=by rw [←SQ,Finset.sum_range_sub]
  _≤_:=by nlinarith
lemma AZ:Monotone (fun n:ℕ=>QY n):=by
 intro n m hnm
 by_cases hn:n=0
 ·subst n
  simp
  by_cases hm:m=0
  ·simp [hm]
  ·exact QV (by exact_mod_cast Rp.mpr hm)
 ·exact TC (by exact_mod_cast Rf hn) (by exact_mod_cast hnm)
lemma KM {q:ℕ} (hq:1< q) {χ:Aa q}
  (hχ:χ.IsPrimitive) (N:ℕ) :
  ‖∑ n∈QQ N,(QY n:ℂ)*χ (n:ZMod q)‖≤
   2*QY N*(QZ q*(harmonic q:ℝ)):=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤QZ q*(harmonic q:ℝ):=RA (TF _) hH
 have h:=KL (fun n=>χ (n:ZMod q)) (fun n:ℕ=>QY n)
  AZ (by simp) hB N (fun n _=>by
   rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
   exact FQ hq hχ n)
 exact h.trans (Rx
  (Rw (AZ (Rq N 1)) (by norm_num)) hB)
lemma KN {q:ℕ} (hq:1< q) {χ:Aa q}
  (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
  ‖∑ d∈QO 1 D,a d*χ (d:ZMod q)*
   (∑ n∈QQ (X/d+1),(QY n:ℂ)*χ (n:ZMod q))‖≤
   (∑ d∈QO 1 D,‖a d‖)*
    (2*QY (X+1:ℕ)*(QZ q*(harmonic q:ℝ))):=by
 calc
  _≤∑ d∈QO 1 D,‖a d*χ (d:ZMod q)*
   (∑ n∈QQ (X/d+1),(QY n:ℂ)*χ (n:ZMod q))‖:=Se _ _
  _≤∑ d∈QO 1 D,‖a d‖*(2*QY (X+1:ℕ)*(QZ q*(harmonic q:ℝ))):=by
   apply SN
   intro d _
   rw [RD,RD]
   apply RG
   ·exact mul_le_of_le_one_right (RK _) (χ.norm_le_one _)
   ·exact (KM hq hχ _).trans
     (Rx
      (Rw (AZ (Ri (Rj X d) 1)) (by norm_num))
      (RA (TF _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
   ·exact RK _
   ·exact RK _
  _=_:=by rw [SQ]
lemma KO {q:ℕ} (hq:1< q) {χ:Aa q}
  (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
  ‖∑ d∈QO 1 D,a d*χ (d:ZMod q)*
   (∑ n∈QQ (X/d+1),χ (n:ZMod q))‖≤
   (∑ d∈QO 1 D,‖a d‖)*(QZ q*(harmonic q:ℝ)):=by
 calc
  _≤∑ d∈QO 1 D,‖a d*χ (d:ZMod q)*
   (∑ n∈QQ (X/d+1),χ (n:ZMod q))‖:=Se _ _
  _≤∑ d∈QO 1 D,‖a d‖*(QZ q*(harmonic q:ℝ)):=by
   apply SN
   intro d _
   rw [RD,RD]
   apply RG
   ·exact mul_le_of_le_one_right (RK _) (χ.norm_le_one _)
   ·rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
    exact FQ hq hχ (X/d+1)
   ·exact RK _
   ·exact RK _
  _=_:=by rw [SQ]
def Am (a:Fin N→ℂ):ℝ:=
 QZ (∑ n:Fin N,‖a n‖^2)
lemma BB (a:Fin N→ℂ):0≤Am a:=TF _
lemma CL (a:Fin N→ℂ) :
 Am a^2=∑ n:Fin N,‖a n‖^2:=TD (SR (fun _ _=>RC _))
def Ai (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ:=
 fun n=>if p n then a n else 0
lemma CY (p:Fin N→Prop) (a:Fin N→ℂ) :
  Am (Ai p a)≤Am a:=by
 apply TM
 apply SN
 intro n _
 dsimp [Ai]
 split<;>simp
lemma FR (p:Fin N→Prop) (a:Fin N→ℂ) :
  Am (Ai p a)^2+Am (Ai (fun n=>¬p n) a)^2=
   Am a^2:=by
 rw [CL,CL,CL,←SX]
 apply SM rfl
 intro n _
 by_cases h:p n<;>simp [Ai,h]
lemma KP {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
  (a:Fin M→ℂ) (b:Fin N→ℂ) :
  Am (Ai p a)*Am (Ai r b)+
   Am (Ai (fun m=>¬p m) a)*Am (Ai (fun n=>¬r n) b)≤
   Am a*Am b:=by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (QR:Finset Bool)
  (fun z=>if z then Am (Ai p a) else Am (Ai (fun m=>¬p m) a))
  (fun z=>if z then Am (Ai r b) else Am (Ai (fun n=>¬r n) b))
 simp at h
 rw [FR,FR,←RV] at h
 exact (sq_le_sq₀ (add_nonneg (RA (BB _) (BB _))
  (RA (BB _) (BB _))) (RA (BB a) (BB b))).mp h
def BC (Q M N:ℕ):ℝ:=
 QZ ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
  QZ ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma Dr (Q M N:ℕ):0≤BC Q M N:=by
 unfold BC
 positivity
lemma FS (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
  Ar Q (fun _ χ=>‖AQ a χ*AQ b χ‖)≤
   BC Q M N*Am a*Am b:=by
 have h:=KH Q M N a b
 have hH:0≤(harmonic (Q^2):ℝ):=by
  by_cases hh:Q=0
  ·simp [hh]
  ·exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0≤(M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have hN:0≤(N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have he:(BC Q M N*Am a*Am b)^2=
   (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
   (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
  rw [RV,RV,CL,CL]
  unfold BC
  rw [RV,TD hM,TD hN]
  ring
 rw [←he] at h
 exact (sq_le_sq₀ (Ea _ (fun _ _=>RK _))
  (RA (RA (Dr _ _ _) (BB _))
   (BB _))).mp h
lemma FT {f g:(q:Fin Q)→Aa (q.val+1)→ℝ} (h:∀ q χ,f q χ≤ g q χ):Ar Q f≤Ar Q g:=by
 apply SN
 intro q _
 exact Rw (SN (fun χ _=> h q χ)) (by positivity)
lemma Ds (f g:(q:Fin Q)→Aa (q.val+1)→ℝ) :
  Ar Q (fun q χ=> f q χ+g q χ)=
   Ar Q f+Ar Q g:=by
 simp only [Ar,SX,mul_add]
def AJ {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
  (t:Fin M→ℕ) (χ:Aa q):ℂ:=
 ∑ m:Fin M,∑ n:Fin N,if n.val< t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma KQ {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
  (t:Fin M→ℕ) (χ:Aa q) (H:ℕ) :
  AJ a b t χ=
   AJ (Ai (fun m=> t m≤H) a) (Ai (fun n=> n.val<H) b) t χ+
   AQ (Ai (fun m=>¬t m≤H) a) χ*
    AQ (Ai (fun n=> n.val<H) b) χ+
   AJ (Ai (fun m=>¬t m≤H) a) (Ai (fun n=>¬n.val<H) b) t χ:=by
 unfold AJ AQ
 rw [SQ]
 simp only [SO,←SX]
 apply SM rfl
 intro m _
 apply SM rfl
 intro n _
 by_cases hm:t m≤H<;>by_cases hn:n.val<H<;>by_cases ht:n.val< t m<;>
  simp [Ai,hm,hn,ht]<;>(try omega) ; ring
lemma KR {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
  (t:Fin M→ℕ) (χ:Aa q) (hb:∀ n,b n≠0→n.val=L) :
  AJ a b t χ=
   AQ (Ai (fun m=>L< t m) a) χ*AQ b χ:=by
 unfold AJ AQ
 rw [SQ]
 simp only [SO]
 apply SM rfl
 intro m _
 apply SM rfl
 intro n _
 by_cases hn:b n=0
 ·simp [hn,Ai]
 ·have he:=hb n hn
  by_cases ht:L< t m<;>simp [Ai,he,ht] ; ring
lemma KS (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
  (t:Fin M→ℕ) (hb:∀ n,b n≠0→L≤ n.val∧n.val<L+2^k) :
  Ar Q (fun _ χ=>‖AJ a b t χ‖)≤
   ((k:ℝ)+1)*BC Q M N*Am a*Am b:=by
 induction k generalizing L a b with
 | zero=>
  have he (q:Fin Q) (χ:Aa (q.val+1)):=
   KR a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
  simp only [he,UI,Sw,RL]
  exact (FS Q M N _ _).trans
   (Rx
    (Rw (CY _ _) (Dr _ _ _))
    (BB _))
 | succ k ih=>
  let H:=L+2^k
  let p:Fin M→Prop:=fun m=> t m≤H
  let r:Fin N→Prop:=fun n=> n.val<H
  let a₀:=Ai p a
  let a₁:=Ai (fun m=>¬p m) a
  let b₀:=Ai r b
  let b₁:=Ai (fun n=>¬r n) b
  have hb₀:∀ n,b₀ n≠0→L≤ n.val∧n.val<L+2^k:=by
   intro n hn
   have hn':b n≠0∧n.val<H:=by
    dsimp [b₀,Ai,r] at hn
    split at hn<;>simp_all
   exact ⟨(hb n hn'.1).1,hn'.2⟩
  have hb₁:∀ n,b₁ n≠0→H≤ n.val∧n.val<H+2^k:=by
   intro n hn
   have hn':b n≠0∧¬n.val<H:=by
    dsimp [b₁,Ai,r] at hn
    split at hn<;>simp_all
   have h:=hb n hn'.1
   simp only [Sg] at h
   dsimp [H]
   omega
  have Vx:=FT (Q:=Q)
   (f:=fun _ χ=>‖AJ a b t χ‖)
   (g:=fun _ χ=>‖AJ a₀ b₀ t χ‖+
    ‖AQ a₁ χ*AQ b₀ χ‖+
    ‖AJ a₁ b₁ t χ‖) (fun _ χ=>by
     rw [KQ a b t χ H]
     exact (RX _ _).trans (add_le_add_left (RX _ _) _))
  rw [Ds,Ds] at Vx
  have h0:=ih L a₀ b₀ hb₀
  have h1:=ih H a₁ b₁ hb₁
  have hR:=FS Q M N a₁ b₀
  have Ww:=KP p r a b
  have Wx:Am a₁*Am b₀≤Am a*Am b:=
   RG (CY _ _) (CY _ _)
    (BB _) (BB _)
  have hC:=Dr Q M N
  have hk:0≤(k:ℝ)+1:=by positivity
  have hp:=Rw Ww (RA hk hC)
  have hc:=Rw Wx hC
  push_cast
  nlinarith only [Vx,h0,h1,hR,hp,hc]
lemma KT (Q M N k:ℕ) (hk:N≤2^k)
  (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
  Ar Q (fun _ χ=>‖AJ a b t χ‖)≤
   ((k:ℝ)+1)*BC Q M N*Am a*Am b:=by
 apply KS Q M N k 0 a b t
 intro n _
 exact ⟨Rg _,by simpa only [Sw] using n.isLt.trans_le hk⟩
lemma KU (X:ℕ) (F:ℕ→ℕ→ℂ) :
  (∑ n∈QO 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
   ∑ d∈QO 1 X,∑ m∈QO 1 (X/d),F d m:=by
 rw [Finset.sum_sigma',Finset.sum_sigma']
 apply Finset.sum_bij (fun x _=>(⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 ·rintro ⟨n,d,m⟩ hx
  obtain ⟨hn,hdm⟩:=SV.mp hx
  obtain ⟨hn1,hnX⟩:=QS.mp hn
  obtain ⟨hdm,hn0⟩:=UJ.mp hdm
  dsimp only at hn1 hnX hdm hn0
  have hd:0< d:=by
   by_contra hh
   have he:d=0:=by omega
   simp [he] at hdm
   omega
  have hm:0< m:=by
   by_contra hh
   have he:m=0:=by omega
   simp [he] at hdm
   omega
  exact SV.mpr ⟨QS.mpr ⟨hd,by nlinarith⟩,
   QS.mpr ⟨hm,(Rr hd).mpr (by nlinarith)⟩⟩
 ·rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
  have hv:(d,m)=(d',m'):=by simpa using RI (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
  have hd:d=d':=RI Prod.fst hv
  have hm:m=m':=RI Prod.snd hv
  have hn: d*m=n:=(UJ.mp (SV.mp hx).2).1
  have hn': d'*m'=n':=(UJ.mp (SV.mp hy).2).1
  subst d'; subst m'
  have hnn:n=n':=hn.symm.trans hn'
  cases hnn; rfl
 ·rintro ⟨d,m⟩ hy
  obtain ⟨hd,hm⟩:=SV.mp hy
  obtain ⟨hd1,hdX⟩:=QS.mp hd
  obtain ⟨hm1,hmX⟩:=QS.mp hm
  refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
  exact SV.mpr ⟨QS.mpr ⟨by nlinarith,
   by have h: m*d≤X:=(Rr hd1).mp hmX; nlinarith⟩,
   UJ.mpr ⟨rfl,by positivity⟩⟩
 ·intro x _; rfl
def Ak {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
  (χ:Aa q):ℂ:=
 ∑ n∈QO 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma Dt {q:ℕ} (X:ℕ)
  (f g:ArithmeticFunction ℝ) (χ:Aa q) :
  Ak X (f*g) χ=
   ∑ d∈QO 1 X,(f d:ℂ)*χ (d:ZMod q)*
    (∑ m∈QO 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):=by
 unfold Ak
 calc
  _=∑ n∈QO 1 X,∑ p∈n.divisorsAntidiagonal,
    (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):=by
   apply SM rfl
   intro n _
   rw [TX]
   push_cast
   rw [SQ]
   apply SM rfl
   intro p hp
   have he:=(UJ.mp hp).1
   rw [←he,Uz,map_mul]
   ring
  _=_:=by
   rw [KU X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
   simp only [SO,RJ]
@[simp] lemma KV {q:ℕ} (X:ℕ)
  (f g:ArithmeticFunction ℝ) (χ:Aa q) :
  Ak X (f+g) χ=Ak X f χ+Ak X g χ:=by
 simp [Ak,ArithmeticFunction.add_apply,add_mul,SX]
@[simp] lemma KW {q:ℕ} (X:ℕ)
  (f g:ArithmeticFunction ℝ) (χ:Aa q) :
  Ak X (f-g) χ=Ak X f χ-Ak X g χ:=by
 unfold Ak
 rw [←Ta]
 apply SM rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma KX {q:ℕ} (X U V:ℕ) (χ:Aa q) :
  Ak X Ra χ=
   Ak X (Ag U Ra) χ+
   Ak X (Ag V TU*ArithmeticFunction.log) χ-
   Ak X (Ag V TU*
    Ag U Ra*Rb) χ+
   Ak X ((TU-Ag V TU)*
    Az U) χ:=by
 have h:=RI (fun f=>Ak X f χ) (Ka U V)
 simpa only [KV,KW,Az,RJ] using h
lemma FU (a:Fin N→ℂ) {A:ℝ}
  (hA:0≤A) (ha:∀ n,‖a n‖≤A):Am a≤QZ N*A:=by
 have hh:Am a^2≤(N:ℝ)*A^2:=by
  rw [CL]
  calc
   _≤∑ _n:Fin N,A^2:=SN (fun n _=>Sn (RK _) (ha n) 2)
   _=_:=by simp
 have hs:(QZ (N:ℝ))^2=(N:ℝ):=TD (Uv _)
 apply (sq_le_sq₀ (BB _) (RA (TF _) hA)).mp
 simpa only [RV,hs] using hh
def BS (V M:ℕ):Fin M→ℂ:=
 fun m=>if V< m.val then (TU m.val:ℂ) else 0
def BX (U N:ℕ):Fin N→ℂ:=
 fun n=>(Az U n.val:ℂ)
lemma KY (V M:ℕ) (m:Fin M) :
  ‖BS V M m‖≤1:=by
 unfold BS
 split_ifs
 ·rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 ·simp
lemma KZ (V M:ℕ) :
  Am (BS V M)≤QZ M:=by
 simpa only [RU] using FU (BS V M)
  RT (KY V M)
lemma La (U N:ℕ) (n:Fin N) :
  ‖BX U N n‖≤QY N:=by
 rw [BX,TZ,QU,
  RP (Kb _ _)]
 exact (Kc _ _).trans (AZ n.isLt.le)
lemma Lb (U N:ℕ) :
  Am (BX U N)≤QZ N*QY N:=by
 apply FU _ _ (La U N)
 simpa using AZ (Rg N)
lemma Lc (Q X U V M N k:ℕ) (hk:N≤2^k)
  (p:Fin M→Prop) (r:Fin N→Prop) :
  Ar Q (fun _ χ=>‖AJ
   (Ai p (BS V M))
   (Ai r (BX U N)) (fun m=>X/m.val+1) χ‖)≤
   ((k:ℝ)+1)*BC Q M N*QZ M*(QZ N*QY N):=by
 have h:=KT Q M N k hk
  (Ai p (BS V M))
  (Ai r (BX U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0≤((k:ℝ)+1)*BC Q M N:=
  RA (by positivity) (Dr _ _ _)
 apply RG
 ·exact Rw
   ((CY _ _).trans (KZ _ _)) hC
 ·exact (CY _ _).trans (Lb _ _)
 ·exact BB _
 ·exact RA hC (TF _)
lemma CZ {E:Type*} [AddCommMonoid E]
  (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
  (∑ n∈QO 1 N,F n)=∑ n∈QQ (N+1),F n:=by
 apply Tk
 ·intro n hn
  have h:=QS.mp hn
  exact QA.mpr (by omega)
 ·intro n hn hn'
  have h:=QA.mp hn
  have hh:¬(1≤ n∧n≤N):=by simpa using hn'
  have he:n=0:=by omega
  simpa [he] using hF
lemma FV {E:Type*} [AddCommMonoid E]
  (F:ℕ→E) {N K:ℕ} (hK:K≤N) :
  (∑ n∈QQ (N+1),if n<K+1 then F n else 0)=
   ∑ n∈QQ (K+1),F n:=by
 rw [←SS]
 congr 1
 ext n
 simp
 omega
lemma Ld {q:ℕ} (X:ℕ)
  (f g:ArithmeticFunction ℝ) (χ:Aa q) :
  Ak X (f*g) χ=
   AJ (fun m:Fin (X+1)=>(f m.val:ℂ))
    (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:=by
 rw [Dt]
 rw [CZ (fun d=>(f d:ℂ)*χ (d:ZMod q)*
  (∑ m∈QO 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:AJ (fun m:Fin (X+1)=>(f m.val:ℂ))
   (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
   ∑ m∈QQ (X+1),∑ n∈QQ (X+1),
    if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
  unfold AJ
  trans ∑ m:Fin (X+1),∑ n∈QQ (X+1),
   if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
  ·apply SM rfl
   intro m _
   exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
    if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
  ·exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈QQ (X+1),
    if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply SM rfl
 intro m _
 rw [CZ (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [←FV (fun n=>(g n:ℂ)*χ (n:ZMod q)) (Rj X m)]
 rw [SO]
 apply SM rfl
 intro n _
 split_ifs<;>ring
lemma FW {q:ℕ} (X U V:ℕ) (χ:Aa q) :
  Ak X
   ((TU-Ag V TU)*
    Az U) χ=
   AJ (BS V (X+1))
    (BX U (X+1)) (fun m=>X/m.val+1) χ:=by
 rw [Ld]
 congr 1
 funext m
 change (((TU m.val:ℝ)-
  (if m.val≤V then (TU m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val≤V
 ·simp [BS,hm,not_lt_of_ge hm]
 ·simp [BS,hm,SC hm]
def BN (X:ℕ) (f:ArithmeticFunction ℝ):ℝ:=
 ∑ n∈QO 1 X,|f n|
lemma Le {q:ℕ} (X:ℕ)
  (f:ArithmeticFunction ℝ) (χ:Aa q) :
  ‖Ak X f χ‖≤BN X f:=by
 apply (Se _ _).trans
 apply SN
 intro n _
 rw [RD,TZ,QU]
 exact mul_le_of_le_one_right (RH _) (χ.norm_le_one _)
lemma Eb (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
  (hA:0≤A) (hf:∀ n∈QO 1 D,|f n|≤A) :
  BN X (Ag D f)≤(D:ℝ)*A:=by
 have he:BN X (Ag D f)=
   ∑ n∈(QO 1 X).filter (fun n=> n≤D),|f n|:=by
  simp only [BN,CA,SS]
  apply SM rfl
  intro n _
  split_ifs<;>simp
 rw [he]
 have hs:(QO 1 X).filter (fun n=> n≤D) ⊆ QO 1 D:=by
  intro n hn
  obtain ⟨hn,hnD⟩:=SL.mp hn
  exact QS.mpr ⟨(QS.mp hn).1,hnD⟩
 calc
  _≤∑ _n∈(QO 1 X).filter (fun n=> n≤D),A:=
   SN (fun n hn=>hf n (hs hn))
  _=(((QO 1 X).filter (fun n=> n≤D)).card:ℝ)*A:=by simp
  _≤(D:ℝ)*A:=by
   apply Rx _ hA
   exact_mod_cast (by simpa using QD hs)
lemma Lf {q:ℕ} (hq:1< q)
  {χ:Aa q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
  ‖Ak X (f*ArithmeticFunction.log) χ‖≤
   BN X f*(2*QY (X+1:ℕ)*(QZ q*(harmonic q:ℝ))):=by
 rw [Dt]
 have he (d:ℕ):(∑ n∈QO 1 (X/d),
   (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
   ∑ n∈QQ (X/d+1),(QY n:ℂ)*χ (n:ZMod q):=by
  exact CZ _ (by simp) _
 simp only [he]
 have h:=KN hq hχ X X (fun d=>(f d:ℂ))
 simpa only [BN,TZ,QU] using h
lemma Lg {q:ℕ} (hq:1< q)
  {χ:Aa q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
  ‖Ak X (f*(Rb:ArithmeticFunction ℝ)) χ‖≤
   BN X f*(QZ q*(harmonic q:ℝ)):=by
 rw [Dt]
 have he (d:ℕ):(∑ n∈QO 1 (X/d),
   ((Rb:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
   ∑ n∈QQ (X/d+1),χ (n:ZMod q):=by
  trans ∑ n∈QO 1 (X/d),χ (n:ZMod q)
  ·apply SM rfl
   intro n hn
   have hn0:n≠0:=by have h:=(QS.mp hn).1; omega
   simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
  ·exact CZ _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=KO hq hχ X X (fun d=>(f d:ℂ))
 simpa only [BN,TZ,QU] using h
lemma Lh (U V n:ℕ) (f g:ArithmeticFunction ℝ)
  (hn:U*V< n):(Ag U f*Ag V g) n=0:=by
 rw [TX]
 apply Tb
 intro p hp
 have he:=(UJ.mp hp).1
 by_cases h1:p.1≤U
 ·by_cases h2:p.2≤V
  ·have h:=Nat.mul_le_mul h1 h2
   omega
  ·simp [CA,h2]
 ·simp [CA,h1]
lemma Li (U V n:ℕ) :
  |(Ag V (TU:ArithmeticFunction ℝ)*
   Ag U Ra) n|≤QY n:=by
 rw [TX]
 calc
  _≤∑ p∈n.divisorsAntidiagonal,
    |Ag V (TU:ArithmeticFunction ℝ) p.1*
     Ag U Ra p.2|:=Ts _ _
  _≤∑ p∈n.divisorsAntidiagonal,Ra p.2:=by
   apply SN
   intro p _
   rw [RR]
   have hm: |Ag V (TU:ArithmeticFunction ℝ) p.1|≤1:=by
    rw [CA]
    split_ifs
    ·rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
    ·simp
   have hl: |Ag U Ra p.2|≤
     Ra p.2:=by
    rw [CA]
    split_ifs
    ·exact (RP TV).le
    ·simp
   exact (RG hm hl (RH _) RT).trans_eq (RL _)
  _=_:=by
   rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>Ra d),
    ArithmeticFunction.vonMangoldt_sum]
lemma Lj (D:ℕ) (f:ArithmeticFunction ℝ)
  (hf:∀ n,D< n→f n=0):Ag D f=f:=by
 ext n
 by_cases hn:n≤D
 ·simp [CA,hn]
 ·simp [CA,hn,hf n (SC hn)]
lemma Lk (X U:ℕ) :
  BN X (Ag U Ra)≤(U:ℝ)*QY U:=by
 apply Eb
 ·simpa using AZ (Rg U)
 ·intro n hn
  rw [RP TV]
  exact ArithmeticFunction.vonMangoldt_le_log.trans (AZ (QS.mp hn).2)
lemma Ll (X V:ℕ) :
  BN X (Ag V (TU:ArithmeticFunction ℝ))≤V:=by
 have h:=Eb X V (TU:ArithmeticFunction ℝ)
  RT (fun n _=>by
   rw [ArithmeticFunction.intCoe_apply]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [RU] using h
lemma Lm (X U V:ℕ) :
  BN X (Ag V (TU:ArithmeticFunction ℝ)*
   Ag U Ra)≤(V*U:ℕ)*QY (V*U:ℕ):=by
 let f:=Ag V (TU:ArithmeticFunction ℝ)*
  Ag U Ra
 have he:Ag (V*U) f=f:=
  Lj _ _ (fun n hn=>Lh V U n _ _ hn)
 change BN X f≤_
 rw [←he]
 apply Eb
 ·simpa using AZ (Rg (V*U))
 ·intro n hn
  exact (Li U V n).trans (AZ (QS.mp hn).2)
lemma Ln {q:ℕ} (hq:1< q)
  {χ:Aa q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
  ‖Ak X Ra χ‖≤
   (U:ℝ)*QY U+
   (V:ℝ)*(2*QY (X+1:ℕ)*(QZ q*(harmonic q:ℝ)))+
   ((V*U:ℕ)*QY (V*U:ℕ))*(QZ q*(harmonic q:ℝ))+
   ‖AJ (BS V (X+1))
    (BX U (X+1)) (fun m=>X/m.val+1) χ‖:=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0≤QZ q*(harmonic q:ℝ):=RA (TF _) hH
 have hL:0≤(2:ℝ)*QY (X+1:ℕ)*(QZ q*(harmonic q:ℝ)):=
  RA (RA (by norm_num) (QV (by exact_mod_cast (show 1≤X+1 by omega)))) hK
 have h0:=(Le X (Ag U Ra) χ).trans
  (Lk X U)
 have h1:=(Lf hq hχ X
  (Ag V (TU:ArithmeticFunction ℝ))).trans
   (Rx (Ll X V) hL)
 have h2:=(Lg hq hχ X
  (Ag V (TU:ArithmeticFunction ℝ)*
   Ag U Ra)).trans
   (Rx (Lm X U V) hK)
 rw [KX,FW]
 apply RW (RX _ _)
 apply RB _ RN
 apply RW (Sq _ _)
 apply RB _ h2
 exact (RX _ _).trans (RB h0 h1)
def Bu {q:ℕ} (X D E:ℕ)
  (a b:ℕ→ℂ) (χ:Aa q):ℂ:=
 ∑ m∈QH D E,a m*χ (m:ZMod q)*
  (∑ n∈QQ (X/m+1),b n*χ (n:ZMod q))
lemma Lo {q:ℕ} (X D E:ℕ) (hD:0<D)
  (a b:ℕ→ℂ) (χ:Aa q) :
  Bu X D E a b χ=
   AJ (Ai (fun m:Fin E=>D≤ m.val) (fun m=> a m.val))
    (fun n:Fin (X/D+1)=> b n.val) (fun m=>X/m.val+1) χ:=by
 classical
 have hf:(QQ E).filter (fun m=>D≤ m)=QH D E:=by
  ext m
  simp only [SL,QA,QE]
  omega
 have he:AJ
   (Ai (fun m:Fin E=>D≤ m.val) (fun m=> a m.val))
   (fun n:Fin (X/D+1)=> b n.val) (fun m=>X/m.val+1) χ=
   ∑ m∈QQ E,∑ n∈QQ (X/D+1),
    if n<X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
  unfold AJ Ai
  trans ∑ m:Fin E,∑ n∈QQ (X/D+1),
   if n<X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
  ·apply SM rfl
   intro m _
   by_cases hm:D≤ m.val<;>
    simpa only [hm,ite_true,ite_false] using
     (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
      if n<X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
  ·exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈QQ (X/D+1),
    if n<X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold Bu
 rw [←hf,SS]
 apply SM rfl
 intro m _
 by_cases hm:D≤ m
 ·simp only [hm,ite_true]
  rw [←FV (fun n=> b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
  rw [SO]
  apply SM rfl
  intro n _
  split_ifs<;>ring
 ·simp [hm]
lemma Lp {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
  (∑ m∈QH 1 (2^k),F m)=
   ∑ j∈QQ k,∑ m∈QH (2^j) (2^(j+1)),F m:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw [Tt,←ih,Finset.sum_Ico_consecutive]
  ·exact SE (by omega)
  ·exact Sy (by omega) (Rk k)
lemma Lq (Q X U V D E k:ℕ) (hD:0<D)
  (hk:X/D+1≤2^k) :
  Ar Q (fun _ χ=>‖Bu X D E
   (fun m=>if V< m then (TU m:ℂ) else 0)
   (fun n=>(Az U n:ℂ)) χ‖)≤
   ((k:ℝ)+1)*BC Q E (X/D+1)*QZ E*
    (QZ ((X/D+1:ℕ):ℝ)*QY ((X/D+1:ℕ):ℝ)):=by
 have h:=Lc Q X U V E (X/D+1) k hk
  (fun m=>D≤ m.val) (fun _=>True)
 have hr:Ai (fun _:Fin (X/D+1)=>True)
   (BX U (X/D+1))=BX U (X/D+1):=by
  funext n
  simp [Ai]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:Aa (_q.val+1))=>‖Bu X D E
   (fun m=>if V< m then (TU m:ℂ) else 0)
   (fun n=>(Az U n:ℂ)) χ‖)=
   (fun (_q:Fin Q) (χ:Aa (_q.val+1))=>‖AJ
    (Ai (fun m:Fin E=>D≤ m.val) (BS V E))
    (BX U (X/D+1)) (fun m=>X/m.val+1) χ‖):=by
  funext q χ
  rw [Lo X D E hD]
  rfl
 rw [he]
 exact h
lemma Lr {q:ℕ} (X E:ℕ) (hE:X+1≤E)
  (a b:ℕ→ℂ) (hb:b 0=0) (χ:Aa q) :
  Bu X 1 (X+1) a b χ=Bu X 1 E a b χ:=by
 unfold Bu
 apply Tk
 ·intro m hm
  exact QE.mpr ⟨(QE.mp hm).1,
   ((QE.mp hm).2).trans_le hE⟩
 ·intro m hm hm'
  have hx:X< m:=by
   have h:=QE.mp hm
   have hh:¬(1≤ m∧m<X+1):=by simpa only [QE] using hm'
   omega
  simp [Nat.div_eq_of_lt hx,hb]
lemma Ls {q:ℕ} (X k:ℕ)
  (hk:X+1≤2^k) (f g:ArithmeticFunction ℝ) (χ:Aa q) :
  Ak X (f*g) χ=
   ∑ j∈QQ k,Bu X (2^j) (2^(j+1))
    (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:=by
 rw [Dt]
 have he:(∑ m∈QO 1 X,(f m:ℂ)*χ (m:ZMod q)*
   ∑ n∈QO 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
   Bu X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:=by
  unfold Bu
  rw [show QH 1 (X+1)=QO 1 X by ext m; simp]
  apply SM rfl
  intro m _
  rw [CZ (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,Lr X (2^k) hk _ _ (by simp)]
 exact Lp _ k
lemma Lt {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
  (χ:Aa q) :
  Ak X
   ((TU-Ag V TU)*
    Az U) χ=
   ∑ j∈QQ k,Bu X (2^j) (2^(j+1))
    (fun m=>if V< m then (TU m:ℂ) else 0)
    (fun n=>(Az U n:ℂ)) χ:=by
 rw [Ls X k hk]
 have hf:(fun m=>(((TU-
    Ag V TU):ArithmeticFunction ℝ) m:ℂ))=
   (fun m=>if V< m then (TU m:ℂ) else 0):=by
  funext m
  change (((TU m:ℝ)-
   (if m≤V then (TU m:ℝ) else 0):ℝ):ℂ)=_
  by_cases hm:m≤V
  ·simp [hm,not_lt_of_ge hm]
  ·simp [hm,SC hm]
 rw [hf]
lemma Lu {ι:Type*} (Q:ℕ) (s:Finset ι)
  (f:ι→(q:Fin Q)→Aa (q.val+1)→ℝ) :
  Ar Q (fun q χ=>∑ i∈s,f i q χ)=
   ∑ i∈s,Ar Q (f i):=by
 induction s using Finset.cons_induction with
 | empty=>simp [Ar]
 | cons a s ha ih=>
  simp only [Finset.sum_cons,Ds,ih]
lemma Lv {q:ℕ} (X U V D E:ℕ)
  (hE:E≤V+1) (χ:Aa q) :
  Bu X D E
   (fun m=>if V< m then (TU m:ℂ) else 0)
   (fun n=>(Az U n:ℂ)) χ=0:=by
 apply Tb
 intro m hm
 have h:=QE.mp hm
 have hn:¬V< m:=by omega
 simp [hn]
lemma Lw {q:ℕ} (X U V D E:ℕ)
  (hD:0<D) (hU:X/D≤U) (χ:Aa q) :
  Bu X D E
   (fun m=>if V< m then (TU m:ℂ) else 0)
   (fun n=>(Az U n:ℂ)) χ=0:=by
 apply Tb
 intro m hm
 have hmD:=(QE.mp hm).1
 have hnU:=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈QQ (X/m+1),(Az U n:ℂ)*χ (n:ZMod q))=0:=by
  apply Tb
  intro n hn
  have Xz:n≤U:=by have h:=QA.mp hn; omega
  simp [Kd Xz]
 rw [hz,RZ]
lemma Lx {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
  (χ:Aa q) :
  Ak X
   ((TU-Ag V TU)*
    Az U) χ=
   ∑ j∈(QQ k).filter (fun j=>V+1<2^(j+1)∧U<X/2^j),
    Bu X (2^j) (2^(j+1))
     (fun m=>if V< m then (TU m:ℂ) else 0)
     (fun n=>(Az U n:ℂ)) χ:=by
 rw [Lt X U V k hk]
 symm
 apply Tk (Tg _ _)
 intro j hj hj'
 have VM:¬(V+1<2^(j+1)∧U<X/2^j):=by simpa only [SL,hj,true_and] using hj'
 by_cases hl:V+1<2^(j+1)
 ·exact Lw X U V (2^j) (2^(j+1))
   (SG (by omega) _) (by omega) χ
 ·exact Lv X U V (2^j) (2^(j+1)) (by omega) χ
lemma Ly (Q X U V k:ℕ) (hk:X+1≤2^k) :
  Ar Q (fun _ χ=>‖Ak X
   ((TU-Ag V TU)*
    Az U) χ‖)≤
   ∑ j∈(QQ k).filter (fun j=>V+1<2^(j+1)∧U<X/2^j),
    ((k:ℝ)+1)*BC Q (2^(j+1)) (X/2^j+1)*
     QZ ((2^(j+1):ℕ):ℝ)*
      (QZ ((X/2^j+1:ℕ):ℝ)*QY ((X/2^j+1:ℕ):ℝ)):=by
 have h:=FT (Q:=Q)
  (f:=fun _ χ=>‖Ak X
   ((TU-Ag V TU)*
    Az U) χ‖)
  (g:=fun _ χ=>∑ j∈(QQ k).filter (fun j=>V+1<2^(j+1)∧U<X/2^j),
   ‖Bu X (2^j) (2^(j+1))
    (fun m=>if V< m then (TU m:ℂ) else 0)
    (fun n=>(Az U n:ℂ)) χ‖) (fun _ χ=>by
     rw [Lx X U V k hk]
     exact Se _ _)
 rw [Lu] at h
 apply h.trans
 apply SN
 intro j _
 exact Lq Q X U V (2^j) (2^(j+1)) k
  (SG (by omega) _) ((Ri (Rj _ _) 1).trans hk)
lemma FX (ha:0≤ a) (hb:0≤ b) :
  QZ (a+b)≤QZ a+QZ b:=by
 apply (sq_le_sq₀ (TF _) (add_nonneg (TF _) (TF _))).mp
 rw [TD (add_nonneg ha hb)]
 nlinarith [TD ha,TD hb,TF a,TF b]
lemma Lz {m n z:ℝ} (hm:0≤ m) (hn:0≤ n) (hz:0≤ z) :
  (QZ (m+z)*QZ (n+z))*QZ m*QZ n≤
   m*n+QZ z*(m*QZ n+n*QZ m)+z*QZ m*QZ n:=by
 have h:=RG (FX hm hz) (FX hn hz)
  (TF _) (by positivity:0≤QZ m+QZ z)
 calc
  _≤((QZ m+QZ z)*(QZ n+QZ z))*QZ m*QZ n:=
   Rx (Rx h (TF _)) (TF _)
  _=(QZ m)^2*(QZ n)^2+
    QZ z*((QZ m)^2*QZ n+(QZ n)^2*QZ m)+
    (QZ z)^2*QZ m*QZ n:=by ring
  _=_:=by rw [TD hm,TD hn,TD hz]
lemma Ec (ha:0≤ a) (hb:0≤ b)
  (hx:0≤ x) (hab:a*b≤4*x) :
  QZ a*QZ b≤2*QZ x:=by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [RV,RV,TD ha,TD hb,TD hx]
 norm_num
 exact hab
lemma LA {m n x t z:ℝ} (hm:0≤ m) (hn:0≤ n) (hx:0≤ x) (ht:0< t) (hz:0≤ z)
  (hmn:m*n≤4*x) (hmt:m*t≤4*x) (hnt:n*t≤4*x) :
  (QZ (m+z)*QZ (n+z))*QZ m*QZ n≤
   4*x+QZ z*(8*x/QZ t)+z*(2*QZ x):=by
 have hmn':=Ec hm hn hx hmn
 have hmt':=Ec hm ht.le hx hmt
 have hnt':=Ec hn ht.le hx hnt
 have Wx:(m*QZ n+n*QZ m)*QZ t≤8*x:=by
  calc
   _=(QZ m*QZ n)*
     (QZ m*QZ t+QZ n*QZ t):=by
    calc
     _=((QZ m)^2*QZ n+(QZ n)^2*QZ m)*QZ t:=by rw [TD hm,TD hn]
     _=_:=by ring
   _≤(2*QZ x)*(4*QZ x):=
    RG hmn' (by linarith) (by positivity) (by positivity)
   _=_:=by nlinarith [TD hx]
 have hc:=
  (Sc (Real.sqrt_pos.mpr ht)).mpr Wx
 apply (Lz hm hn hz).trans
 simpa only [RJ] using
  (RB (RB hmn (Rw hc (TF _)))
   (Rw hmn' hz))
lemma LB (X T j:ℕ)
  (VV:T+1<2^(j+1)) (Wd:T<X/2^j) :
  (2^(j+1))*(X/2^j+1)≤4*X∧
  (2^(j+1))*(T+1)≤4*X∧(X/2^j+1)*(T+1)≤4*X:=by
 have hD:0<2^j:=SG (by omega) _
 have Vo:=Nat.div_mul_le_self X (2^j)
 have Vd:2^(j+1)=2*2^j:=by rw [Sg]; omega
 have Wt:(2^(j+1))*(X/2^j+1)≤4*X:=by rw [Vd]; nlinarith
 refine ⟨Wt,?_,?_⟩
 ·rw [Vd]
  nlinarith
 ·exact (Nat.mul_le_mul_left (X/2^j+1) VV.le).trans (by simpa only [Nat.mul_comm] using Wt)
def Ch (Q X T:ℕ):ℝ:=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+QZ z*(8*(X:ℝ)/QZ (T+1:ℕ))+z*(2*QZ X)
lemma Da (n:ℕ):0≤(harmonic n:ℝ):=by
 by_cases hn:n=0
 ·simp [hn]
 ·exact_mod_cast (harmonic_pos hn).le
lemma FY (Q X T:ℕ):0≤Ch Q X T:=by
 have hh:=Da (Q^2)
 unfold Ch
 positivity
lemma LC (Q X T j:ℕ)
  (VV:T+1<2^(j+1)) (Wd:T<X/2^j) :
  BC Q (2^(j+1)) (X/2^j+1)*
   QZ ((2^(j+1):ℕ):ℝ)*QZ ((X/2^j+1:ℕ):ℝ)≤
    Ch Q X T:=by
 obtain ⟨hmn,hmt,hnt⟩:=LB X T j VV Wd
 apply LA (Uv _) (Uv _)
  (Uv _) (by positivity) (RA (RC _) (Da _))
 ·exact_mod_cast hmn
 ·exact_mod_cast hmt
 ·exact_mod_cast hnt
lemma LD (Q X T k:ℕ) (hk:X+1≤2^k) :
  Ar Q (fun _ χ=>‖Ak X
   ((TU-Ag T TU)*
    Az T) χ‖)≤
   (k:ℝ)*((k:ℝ)+1)*Ch Q X T*QY (X+1:ℕ):=by
 apply (Ly Q X T T k hk).trans
 let K:=((k:ℝ)+1)*Ch Q X T*QY (X+1:ℕ)
 have hK:0≤K:=RA
  (RA (by positivity) (FY _ _ _))
   (QV (by exact_mod_cast (show 1≤X+1 by omega)))
 apply RW (b:=∑ _j∈(QQ k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j),K)
 ·apply SN
  intro j hj
  obtain ⟨hl,hr⟩:=(SL.mp hj).2
  have hb:=LC Q X T j hl hr
  have Vb:QY ((X/2^j+1:ℕ):ℝ)≤QY (X+1:ℕ):=
   AZ (Ri (Rj _ _) 1)
  have XA:0≤QY ((X/2^j+1:ℕ):ℝ):=
   QV (by exact_mod_cast (show 1≤X/2^j+1 by omega))
  calc
   _=((k:ℝ)+1)*(BC Q (2^(j+1)) (X/2^j+1)*
     QZ ((2^(j+1):ℕ):ℝ)*QZ ((X/2^j+1:ℕ):ℝ))*
      QY ((X/2^j+1:ℕ):ℝ):=by ring
   _≤K:=RG (Rw hb (by positivity)) Vb XA
    (RA (by positivity) (FY _ _ _))
 ·rw [zST,RQ]
  have hc:(((QQ k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j)).card:ℝ)≤ k:=by
   exact_mod_cast (Finset.card_filter_le (QQ k) _).trans_eq (Tu k)
  exact (Rx hc hK).trans_eq (by dsimp [K]; ring)
lemma LF {f g:(q:Fin Q)→Aa (q.val+1)→ℝ} (h:∀ q χ,χ.IsPrimitive→f q χ≤ g q χ) :
  Ar Q f≤Ar Q g:=by
 apply SN
 intro q _
 apply Rw _ (by positivity)
 apply SN
 intro χ hχ
 exact h q χ (SL.mp hχ).2
lemma LG (Q:ℕ) {A:ℝ} (hA:0≤A) :
  Ar Q (fun _ _=>A)≤(Q:ℝ)^2*A:=by
 classical
 calc
  _≤∑ _q:Fin Q,(Q:ℝ)*A:=by
   apply SN
   intro q _
   let d:=q.val+1
   have hd:0< d:=by dsimp [d]; omega
   let:NeZero d:=⟨by omega⟩
   have Vl:Fintype.card (Aa d)=d.totient:=by
    simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
   have VU:(((QR:Finset (Aa d)).filter
     DirichletCharacter.IsPrimitive).card:ℝ)≤ d.totient:=by
    exact_mod_cast (Finset.card_filter_le (QR:Finset (Aa d)) _).trans_eq
     (by rw [Tf,Vl])
   rw [zST,RQ]
   calc
    _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A):=
     Rw (Rx VU hA) (by positivity)
    _=(d:ℝ)*A:=by field_simp
    _≤(Q:ℝ)*A:=Rx (by exact_mod_cast (show d≤Q by dsimp [d]; omega)) hA
  _=_:=by simp; ring
def Ba (Q X T:ℕ):ℝ:=
 let K:=QZ Q*(1+QY Q)
 (T:ℝ)*QY T+(T:ℝ)*(2*QY (X+1:ℕ)*K)+
  ((T*T:ℕ)*QY (T*T:ℕ))*K
lemma Bv (n:ℕ):0≤QY (n:ℝ):=by simpa using AZ (Rg n)
lemma Db (Q X T:ℕ):0≤Ba Q X T:=by
 have hQ:=Bv Q
 have hT:=Bv T
 have hX:=Bv (X+1)
 have hTT:=Bv (T*T)
 unfold Ba
 positivity
lemma FZ {q Q:ℕ} (hqQ:q≤Q) :
  QZ q*(harmonic q:ℝ)≤QZ Q*(1+QY Q):=by
 apply RG (TM (by exact_mod_cast hqQ))
  ((harmonic_le_one_add_log q).trans (RB RN (AZ hqQ)))
  (Da _) (TF _)
lemma LH {q Q:ℕ} (hq:1< q) (hqQ:q≤Q)
  {χ:Aa q} (hχ:χ.IsPrimitive) (X T:ℕ) :
  ‖Ak X Ra χ‖≤
   Ba Q X T+
   ‖Ak X
    ((TU-Ag T TU)*
     Az T) χ‖:=by
 rw [FW]
 apply (Ln hq hχ X T T).trans
 apply add_le_add_left
 unfold Ba
 apply RB
 ·apply add_le_add_right
  exact Rw (Rw (FZ hqQ)
   (RA (by norm_num) (Bv _))) (Uv _)
 ·exact Rw (FZ hqQ)
   (RA (Uv _) (Bv _))
lemma LI (Q X T k:ℕ) (hk:X+1≤2^k) :
  Ar Q (fun q χ=>if 1< q.val+1 then
   ‖Ak X Ra χ‖ else 0)≤
   (Q:ℝ)^2*Ba Q X T+
    (k:ℝ)*((k:ℝ)+1)*Ch Q X T*QY (X+1:ℕ):=by
 have h:=LF (Q:=Q)
  (f:=fun q χ=>if 1< q.val+1 then ‖Ak X Ra χ‖ else 0)
  (g:=fun _ χ=>Ba Q X T+
   ‖Ak X
    ((TU-Ag T TU)*
     Az T) χ‖) (fun q χ hχ=>by
   by_cases hq:1< q.val+1
   ·rw [RM hq]
    exact LH hq (by omega) hχ X T
   ·rw [RE hq]
    exact add_nonneg (Db _ _ _) (RK _))
 rw [Ds] at h
 exact h.trans (RB (LG _ (Db _ _ _))
  (LD Q X T k hk))
lemma LJ {q:ℕ} (hq:1< q) {χ:Aa q}
  (hχ:χ.IsPrimitive):χ≠1:=by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma LK {q:ℕ} (X:ℕ) (χ:Aa q) :
  BR (X:ℝ) χ=Ak X Ra χ:=by
 have he:QP 0 X=QO 1 X:=by ext n; simp; omega
 simp only [BR,Ak,UH,he,RF]
lemma LL (X:ℕ) {q:ℕ} (hq:1< q) :
  AP (X:ℝ) q=
   ∑ χ∈(QR:Finset (Aa q)).filter DirichletCharacter.IsPrimitive,
    ‖Ak X Ra χ‖:=by
 apply SM rfl
 intro χ hχ
 rw [An,RE (LJ hq (SL.mp hχ).2),
  St,LK]
lemma LM {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
  (∑ d∈QO 1 Q,F d)=∑ q:Fin Q,F (q.val+1):=by
 classical
 apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=QS.mp hd; omega⟩:Fin Q))
 ·intro d hd
  exact Qz _
 ·intro a ha b hb he
  have hh:=RI Fin.val he
  have h1:=QS.mp ha
  have h2:=QS.mp hb
  dsimp at hh
  omega
 ·intro q _
  refine ⟨q.val+1,QS.mpr ⟨by omega,by omega⟩,?_⟩
  apply Fin.ext
  simp
 ·intro d hd
  have h:=QS.mp hd
  simp only [show d-1+1=d by omega]
lemma LN (Q X T k R:ℕ) (hR:1≤R)
  (hk:X+1≤2^k) :
  (R:ℝ)*(∑ d∈QP R Q,AP (X:ℝ) d/(d.totient:ℝ))≤
   (Q:ℝ)^2*Ba Q X T+
    (k:ℝ)*((k:ℝ)+1)*Ch Q X T*QY (X+1:ℕ):=by
 have hf:(QO 1 Q).filter (fun d=>R< d)=QP R Q:=by
  ext d
  simp only [SL,QS,QT]
  omega
 have he:(∑ d∈QP R Q,AP (X:ℝ) d/(d.totient:ℝ))=
   ∑ q:Fin Q,if R< q.val+1 then AP (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:=by
  rw [←hf,SS,LM]
 rw [he,SO]
 apply RW (b:=Ar Q (fun q χ=>if 1< q.val+1 then
  ‖Ak X Ra χ‖ else 0))
 ·apply SN
  intro q _
  by_cases hq:R< q.val+1
  ·have hq1:1< q.val+1:=by omega
   simp only [RM hq,RM hq1]
   rw [←LL X hq1]
   calc
    _≤((q.val+1:ℕ):ℝ)*(AP (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)):=
     Rx (by exact_mod_cast hq.le)
      (Sh (FE _ _) (Uv _))
    _=_:=by ring
  ·simp only [RE hq,RZ]
   apply RA (by positivity)
   apply SR
   intro χ _
   split_ifs<;>positivity
 ·exact LI Q X T k hk
lemma LO {Q P:ℕ} (hQP:Q≤P) (X T:ℕ) :
  Ba Q X T≤Ba P X T:=by
 have hK:QZ Q*(1+QY Q)≤QZ P*(1+QY P):=
  RG (TM (by exact_mod_cast hQP))
   (RB RN (AZ hQP))
   (by have h:=Bv Q; positivity) (TF _)
 unfold Ba
 exact RB (RB RN
  (Rw (Rw hK
   (RA (by norm_num) (Bv _))) (Uv _)))
  (Rw hK (RA (Uv _) (Bv _)))
def Bw (Q:ℕ):ℝ:=1+QY (Q^2:ℕ)
lemma Ed (Q:ℕ):0<Bw Q:=by
 unfold Bw
 have h:=Bv (Q^2)
 linarith
lemma LP {q Q:ℕ} (hqQ:q≤Q) :
  (harmonic (q^2):ℝ)≤Bw Q:=by
 exact (harmonic_le_one_add_log _).trans
  (RB RN (AZ (Nat.pow_le_pow_left hqQ 2)))
def Bx (Q X T R k:ℕ):ℝ:=
 2*(Q:ℝ)*Ba Q X T+
  ((k:ℝ)*((k:ℝ)+1)*QY (X+1:ℕ))*
   (4*(X:ℝ)/(R:ℝ)+16*QZ (Bw Q)*(X:ℝ)/QZ (T+1:ℕ)+
    4*(Q:ℝ)*Bw Q*QZ X)
lemma LQ (Q X T R k:ℕ) :
  0≤Bx Q X T R k:=by
 have hs:=Db Q X T
 have hh:=(Ed Q).le
 have hl:=Bv (X+1)
 unfold Bx
 positivity
lemma LR (Q X T D:ℕ) (hD:1≤D) (hQ:2*D≤Q) :
  Ch (2*D) X T≤(D:ℝ)*
   (4*(X:ℝ)/(D:ℝ)+16*QZ (Bw Q)*(X:ℝ)/QZ (T+1:ℕ)+
    4*(Q:ℝ)*Bw Q*QZ X):=by
 let H:=Bw Q
 have hH:0≤H:=(Ed Q).le
 have hDr:0<(D:ℝ):=by exact_mod_cast (show 0<D by omega)
 have hQr:2*(D:ℝ)≤Q:=by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H:=
  Rw (LP hQ) (RC _)
 have hs:QZ (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ))≤
   ((2*D:ℕ):ℝ)*QZ H:=by
  apply (TM hz).trans_eq
  rw [Real.sqrt_mul (RC _),Real.sqrt_sq (Uv _)]
 have Vv:(((2*D:ℕ):ℝ)^2*H)*(2*QZ X)≤
   (D:ℝ)*(4*(Q:ℝ)*H*QZ X):=by
  calc
   _=(2*(D:ℝ))*(4*(D:ℝ)*H*QZ X):=by push_cast; ring
   _≤(Q:ℝ)*(4*(D:ℝ)*H*QZ X):=
    Rx hQr (by positivity)
   _=_:=by ring
 unfold Ch
 calc
  _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*QZ H)*(8*(X:ℝ)/QZ (T+1:ℕ))+
    ((((2*D:ℕ):ℝ)^2*H)*(2*QZ X)):=
   RB (RB RN (Rx hs (by positivity)))
    (Rx hz (by positivity))
  _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*QZ H)*(8*(X:ℝ)/QZ (T+1:ℕ))+
    (D:ℝ)*(4*(Q:ℝ)*H*QZ X):=RB RN Vv
  _=_:=by
   push_cast
   field_simp
   ring
lemma LS (Q X T k D:ℕ) (hD:1≤D)
  (hQ:2*D≤Q) (hk:X+1≤2^k) :
  (∑ d∈QP D (2*D),AP (X:ℝ) d/(d.totient:ℝ))≤
   Bx Q X T D k:=by
 have hDr:0<(D:ℝ):=by exact_mod_cast (show 0<D by omega)
 have hdq:((2*D:ℕ):ℝ)≤Q:=by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):=by nlinarith [show (0:ℝ)≤((2*D:ℕ):ℝ) from Uv _]
 have WT:(((2*D:ℕ):ℝ)^2)*Ba (2*D) X T≤
   (D:ℝ)*(2*(Q:ℝ)*Ba Q X T):=by
  calc
   _≤(((2*D:ℕ):ℝ)^2)*Ba Q X T:=
    Rw (LO hQ X T) (RC _)
   _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*Ba Q X T:=
    Rx hsq (Db _ _ _)
   _=_:=by push_cast; ring
 have XB:=LR Q X T D hD hQ
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*QY (X+1:ℕ):=by
  have h:=Bv (X+1)
  positivity
 have h:=(LN (2*D) X T k D hD hk).trans
  (RB WT (by
   convert Rw XB hC using 1
   ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold Bx
 ring
lemma LU (Q X T k:ℕ) {R D:ℕ}
  (hR:1≤R) (hRD:R≤D) :
  Bx Q X T D k≤Bx Q X T R k:=by
 have Vo:4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ):=
  Rz (by positivity) (by exact_mod_cast (show 0<R by omega))
   (by exact_mod_cast hRD)
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*QY (X+1:ℕ):=by
  have h:=Bv (X+1)
  positivity
 unfold Bx
 exact RB RN (Rw
  (RB (RB Vo RN) RN) hC)
lemma LV {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
  (∑ d∈QP (2^r) (2^(r+n)),F d)=
   ∑ j∈QQ n,∑ d∈QP (2^(r+j)) (2^(r+j+1)),F d:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [Tt,←ih]
  exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
   Sy (by omega) (by omega))
   (show 2^(r+n)≤2^(r+n+1) from Sy (by omega) (by omega))).symm
lemma LW (X T k r n:ℕ) (hk:X+1≤2^k) :
  (∑ d∈QP (2^r) (2^(r+n)),AP (X:ℝ) d/(d.totient:ℝ))≤
   (n:ℝ)*Bx (2^(r+n)) X T (2^r) k:=by
 rw [LV]
 calc
  _≤∑ _j∈QQ n,Bx (2^(r+n)) X T (2^r) k:=by
   apply SN
   intro j hj
   have hjn:=QA.mp hj
   have hD:1≤2^(r+j):=SE (by omega)
   have Vd:2^(r+j+1)=2*2^(r+j):=by rw [Sg]; omega
   rw [Vd]
   apply (LS (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
   ·exact LU _ _ _ _ (SE (by omega))
     (Sy (by omega) (by omega))
   ·rw [←Vd]
    exact Sy (by omega) (by omega)
  _=_:=by simp
lemma LX (X T k r n:ℕ) (hk:X+1≤2^k) :
  (∑ q∈QO 1 (2^(r+n)),(Aq (X:ℝ) q:ℝ))≤
   ((∑ d∈QO 1 (2^r),AP (X:ℝ) d/(d.totient:ℝ))+
    (n:ℝ)*Bx (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
   ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*QY (2^(r+n):ℕ):=by
 have hR:2^r≤2^(r+n):=Sy (by omega) (by omega)
 have XC:1≤2^r:=SE (by omega)
 have he:QO 1 (2^(r+n))=QO 1 (2^r)∪QP (2^r) (2^(r+n)):=by
  ext d
  simp only [QS,QI,QT]
  omega
 have hd:Disjoint (QO 1 (2^r)) (QP (2^r) (2^(r+n))):=by
  apply QG.mpr
  intro d h1 h2
  have h1':=QS.mp h1
  have h2':=QT.mp h2
  omega
 have h:=JZ (X:ℝ) (2^(r+n))
 simp only [UH] at h
 apply h.trans
 rw [he,Tv hd]
 exact RB (Rx
  (RB RN (LW X T k r n hk)) (RC _)) RN
lemma LY (X T k r n Q:ℕ)
  (hk:X+1≤2^k) (hQ:Q≤2^(r+n)) :
  (∑ q∈QO 1 Q,(Aq (X:ℝ) q:ℝ))≤
   ((∑ d∈QO 1 (2^r),AP (X:ℝ) d/(d.totient:ℝ))+
    (n:ℝ)*Bx (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
   ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*QY (2^(r+n):ℕ):=by
 apply RW ?_ (LX X T k r n hk)
 apply SP
 ·intro q hq
  have h:=QS.mp hq
  exact QS.mpr ⟨h.1,h.2.trans hQ⟩
 ·intro q _ _
  exact NNReal.coe_nonneg _
lemma LZ (x:ℝ) (q:ℕ) :
  (Aq x q:ℝ)≤(Aq (⌊x⌋₊:ℝ) q:ℝ)+
   |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
 have hb:0≤(Aq (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by positivity
 change (Aq x q:ℝ)≤
  ((⟨(Aq (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with Va
 ·apply NNReal.coe_le_coe.mp
  calc
   _≤|BM Ra ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
     |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:=abs_sub_le _ _ _
   _≤_:=by
    apply RB (JI ⌊x⌋₊ (QA.mp hc) Va)
    rw [←sub_div,abs_div,RP (show (0:ℝ)≤ q.totient from Uv _),abs_sub_comm]
 ·exact bot_le
lemma Ma (x:ℝ) (Q:ℕ) :
  (∑ q∈QO 1 Q,(Aq x q:ℝ))≤
   (∑ q∈QO 1 Q,(Aq (⌊x⌋₊:ℝ) q:ℝ))+
    |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:=by
 apply (SN (fun q _=>LZ x q)).trans
 rw [SX]
 apply RB RN
 calc
  _=|x-(⌊x⌋₊:ℝ)| *(∑ q∈QO 1 Q,(1:ℝ)/(q.totient:ℝ)):=by
   rw [SO]
   apply SM rfl
   intro q _
   ring
  _≤_:=Rw (FF Q) (RH _)
lemma Mb (hx:0≤ x) (Q:ℕ) :
  (∑ q∈QO 1 Q,(Aq x q:ℝ))≤
   (∑ q∈QO 1 Q,(Aq (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:=by
 apply (Ma x Q).trans
 apply RB RN
 have h1:=Sk.mpr (Uw hx)
 have h2:|x-(⌊x⌋₊:ℝ)|≤1:=by
  rw [RP h1]
  have h:=UC x
  linarith
 simpa only [RL] using Rx h2 (RC (harmonic Q:ℝ))
open Filter Topology
def Ga:Prop:=
 ∀ A B:ℝ,0<A→0<B→∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀∧
  ∀ x:ℝ,x₀≤ x→∀ d:ℕ,0< d→(d:ℝ)≤(QY x)^B→
   ∀ χ:Aa d,χ.IsPrimitive→
    ‖An x χ‖≤M*x*(QY x)^(-A)
lemma Mc (hM:0≤M) {d:ℕ} (hd:0< d)
  (h:∀ χ:Aa d,χ.IsPrimitive→‖An x χ‖≤M) :
  AP x d/(d.totient:ℝ)≤M:=by
 classical
 let:NeZero d:=⟨by omega⟩
 have VO:0<(d.totient:ℝ):=by exact_mod_cast Uy.mpr hd
 have Vl:Fintype.card (Aa d)=d.totient:=by
  simpa only [Nat.card_eq_fintype_card] using
   DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (Sa VO).mpr
 calc
  _≤∑ _χ∈(QR:Finset (Aa d)).filter
    DirichletCharacter.IsPrimitive,M:=by
   exact SN (fun χ hχ=> h χ (SL.mp hχ).2)
  _≤∑ _χ:Aa d,M:=
   SP (Tg _ _) (fun _ _ _=>hM)
  _=_:=by simp [Vl,RF]
lemma Md (hM:0≤M) (R:ℕ)
  (h:∀ d:ℕ,0< d→d≤R→∀ χ:Aa d,
   χ.IsPrimitive→‖An x χ‖≤M) :
  (∑ d∈QO 1 R,AP x d/(d.totient:ℝ))≤(R:ℝ)*M:=by
 calc
  _≤∑ _d∈QO 1 R,M:=by
   apply SN
   intro d hd
   obtain ⟨hd0,hdR⟩:=QS.mp hd
   exact Mc hM (by omega) (h d (by omega) hdR)
  _=_:=by simp
def BD (x:ℝ):ℕ:=Nat.log 2 ⌊x⌋₊+1
lemma Gb:Monotone BD:=by
 intro x y hxy
 exact Ri (Nat.log_mono_right (UD hxy)) 1
lemma Ee (hx:1≤ x) :
  x<((2^(BD x):ℕ):ℝ)∧((2^(BD x):ℕ):ℝ)≤2*x:=by
 have hf:=Nat.floor_pos.mpr hx
 have hlo:=Nat.lt_pow_succ_log_self (by norm_num:1<2) ⌊x⌋₊
 have hup:=Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0)
 constructor
 ·apply (UC x).trans_le
  exact_mod_cast hlo
 ·unfold BD
  rw [Sg]
  push_cast
  have hh:=
   (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤⌊x⌋₊).trans
    (Uw (by linarith))
  push_cast at hh
  nlinarith
lemma Du (hX:2≤X) :
  QY (X+1:ℕ)≤2*QY (X:ℝ):=by
 have hx:(2:ℝ)≤X:=by exact_mod_cast hX
 calc
  _≤QY ((X:ℝ)^2):=TC (by positivity) (by push_cast; nlinarith)
  _=_:=by rw [QX]; ring
lemma Gc (hX:2≤X) (hL:1≤QY (X:ℝ)) :
  X+1≤2^(BD (X+1:ℕ))∧
   (BD (X+1:ℕ):ℝ)≤6*QY (X:ℝ):=by
 constructor
 ·exact_mod_cast (Ee (show (1:ℝ)≤(X+1:ℕ) by exact_mod_cast (by omega:1≤X+1))).1.le
 ·rw [BD,UH]
  push_cast
  have hn:=Real.natLog_le_logb (X+1) 2
  have hl2:(1:ℝ)/2≤QY 2:=by linarith [Real.log_two_gt_d9]
  have hd:QY (X+1:ℕ)/QY 2≤4*QY (X:ℝ):=by
   apply (Sa (QW (by norm_num:(1:ℝ)<2))).mpr
   have h:=Du hX
   nlinarith
  norm_num only [Real.logb,Nat.cast_ofNat] at hn
  linarith
lemma Me {Q X T:ℕ} (hX:2≤X)
  (hL:1≤QY (X:ℝ)) (hQX:Q≤X)
  (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
  (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ)) :
  Ba Q X T≤32*(X:ℝ)^(3/8:ℝ)*(QY (X:ℝ))^2:=by
 let x:ℝ:=X
 let L:ℝ:=QY x
 have hx1:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:0< x:=Si RO hx1
 have hL0:0≤L:=by dsimp [L,x]; linarith
 have htX:(T:ℝ)≤ x:=hT.trans (by
  simpa only [TB] using Tz hx1
   (by norm_num:(1/16:ℝ)≤1))
 have htL:QY (T:ℝ)≤L:=AZ (by change (T:ℝ)≤(X:ℝ) at htX; exact_mod_cast htX)
 have hqL:QY (Q:ℝ)≤L:=AZ hQX
 have hxxL:QY (X+1:ℕ)≤2*L:=Du hX
 have XD:QZ Q≤2*x^(1/4:ℝ):=by
  apply (TM hQ).trans_eq
  rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4),TK,
   TK,←TQ hx.le]
  norm_num
 have hK:QZ Q*(1+QY Q)≤4*x^(1/4:ℝ)*L:=by
  calc
   _≤(2*x^(1/4:ℝ))*(2*L):=RG XD (by dsimp [L,x] at*; linarith)
    (by have hh:=Bv Q; linarith) (by positivity)
   _=_:=by ring
 have ht2:((T*T:ℕ):ℝ)≤ x^(1/8:ℝ):=by
  calc
   _=(T:ℝ)^2:=by push_cast; ring
   _≤(x^(1/16:ℝ))^2:=Sn (Uv T) hT 2
   _=_:=by rw [←TJ,←TQ hx.le]; norm_num
 have httL:QY (T*T:ℕ)≤2*L:=by
  calc
   _=2*QY (T:ℝ):=by rw [Uz,←pow_two,QX]; norm_num
   _≤_:=by linarith
 have he1:x^(1/16:ℝ)≤ x^(3/8:ℝ):=
  Tz hx1 (by norm_num)
 have he2:x^(5/16:ℝ)≤ x^(3/8:ℝ):=
  Tz hx1 (by norm_num)
 have h1:(T:ℝ)*QY T≤ x^(3/8:ℝ)*L^2:=by
  calc
   _≤ x^(3/8:ℝ)*L:=RG (hT.trans he1) htL (Bv _) (by positivity)
   _≤_:=Rw (by dsimp [L,x] at*; nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*QY (X+1:ℕ)*(QZ Q*(1+QY Q)))≤
   16*x^(3/8:ℝ)*L^2:=by
  calc
   _≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):=by gcongr
   _=16*x^(5/16:ℝ)*L^2:=by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,Ty hx]; ring
   _≤_:=by gcongr
 have h3:(((T*T:ℕ):ℝ)*QY (T*T:ℕ))*(QZ Q*(1+QY Q))≤
   8*x^(3/8:ℝ)*L^2:=by
  calc
   _≤(x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):=by gcongr
   _=_:=by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,Ty hx]; ring
 unfold Ba
 dsimp only
 change _≤32*x^(3/8:ℝ)*L^2
 nlinarith [RA (TA hx.le (3/8:ℝ)) (RC L)]
lemma Gd (hQ:Q≤X)
  (hL:1≤QY (X:ℝ)) :
  Bw Q≤3*QY (X:ℝ):=by
 unfold Bw
 rw [UP,QX]
 have h:=AZ hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma Mf (hQ:Q≤X)
  (hL:1≤QY (X:ℝ)) :
  QZ (Bw Q)≤2*QY (X:ℝ):=by
 apply (TM (Gd hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith)).mpr
 nlinarith
lemma Mg {x L a b c:ℝ} (hx:0< x) (hL:0<L)
  (h:L^a≤ x^b):x^(1-b)*L^c≤ x*L^(c-a):=by
 calc
  _=(x^(1-b)*L^(c-a))*L^a:=by rw [RJ,←Ty hL,Sl]
  _≤(x^(1-b)*L^(c-a))*x^b:=
   Rw h (by positivity)
  _=_:=by rw [mul_right_comm,←Ty hx,Sl,TB]
lemma Ef {x L a b a' b' c:ℝ} (hx:1≤ x) (hL:1≤L) (h:L^a≤ x^b) (ha:a'≤ a) (hb:b≤ b') :
  x^(1-b')*L^c≤ x*L^(c-a'):=
 Mg (Si RO hx) (Si RO hL)
  ((Tz hL ha).trans
   (h.trans (Tz hx hb)))
lemma Ge (a:ℝ) {s:ℝ} (hs:0< s) :
  ∀ᶠ x:ℝ in atTop,(QY x)^a≤ x^s:=by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
  eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [QU,RP (TA (QV hx) _),
  RP (TA (by linarith:0≤ x) _),RL] using h
lemma Mh {Q X T R k:ℕ} {A:ℝ} (hA:0<A) (hX:2≤X) (hL:1≤QY (X:ℝ)) (hQX:Q≤X)
  (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(QY (X:ℝ))^(-A-10))
  (hR:(QY (X:ℝ))^(A+10)≤(R:ℝ))
  (hk:(k:ℝ)≤6*QY (X:ℝ))
  (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ))
  (hTroot:(X:ℝ)^(1/32:ℝ)≤QZ (T+1:ℕ))
  (hpower:(QY (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
  Bx Q X T R k≤
   8000*(X:ℝ)*(QY (X:ℝ))^(-A-3):=by
 let x:ℝ:=X
 let L:ℝ:=QY x
 have hx1:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:0< x:=Si RO hx1
 have hL1:1≤L:=hL
 have hL0:0<L:=Si RO hL1
 have VM:L^(-A-10)≤1:=by
  simpa only [rpow_zero] using Tz hL1
   (show -A-10≤0 by linarith)
 have XE:(Q:ℝ)≤4*x^(1/2:ℝ):=by
  apply hQ.trans
  exact (Rw VM (by positivity)).trans_eq (RU _)
 have hsnonneg:=Db Q X T
 have hHnonneg:=(Ed Q).le
 have WT:=Me hX hL hQX XE hT
 have XF:x^(7/8:ℝ)*L^2≤ x*L^(-A-3):=by
  convert Ef (c:=2) hx1 hL1 hpower
   (show A+5≤A+10 by linarith) (show (1/32:ℝ)≤1/8 by norm_num) using 1<;>norm_num
  all_goals ring_nf
  all_goals simp
 have hshortTotal:2*(Q:ℝ)*Ba Q X T≤256*x*L^(-A-3):=by
  calc
   _≤2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):=by gcongr
   _=256*(x^(7/8:ℝ)*L^2):=by rw [show (7/8:ℝ)=1/2+3/8 by norm_num,Ty hx]; ring
   _≤_:=by nlinarith [XF]
 have VE:(k:ℝ)*((k:ℝ)+1)*QY (X+1:ℕ)≤84*L^3:=by
  calc
   _≤(6*L)*(7*L)*(2*L):=by
    gcongr
    ·dsimp [L,x] at*; linarith
    ·exact Du hX
   _=_:=by ring
 have XC:0<(R:ℝ):=(TI hL0 _).trans_le hR
 have hb1:4*x/(R:ℝ)≤4*x*L^(-A-6):=by
  calc
   _≤4*x/L^(A+10):=Rz (by positivity)
    (TI hL0 _) hR
   _=4*x*L^(-A-10):=by rw [show -A-10=-(A+10) by ring,TE hL0.le,RY]
   _≤_:=Rw
    (Tz hL1 (by linarith)) (by positivity)
 have XG:x^(31/32:ℝ)*L≤ x*L^(-A-6):=by
  convert Ef (c:=1) hx1 hL1 hpower
   (show A+7≤A+10 by linarith) (le_refl (1/32:ℝ)) using 1<;>norm_num
  all_goals ring_nf
  all_goals simp
 have hb2:16*QZ (Bw Q)*x/QZ (T+1:ℕ)≤
   32*x*L^(-A-6):=by
  calc
   _≤16*(2*L)*x/x^(1/32:ℝ):=by
    apply div_le_div₀ (by positivity) ?_ (TI hx _) hTroot
    gcongr
    exact Mf hQX hL
   _=32*(x^(31/32:ℝ)*L):=by
    rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,TB]
    ring
   _≤_:=by nlinarith [XG]
 have hb3:4*(Q:ℝ)*Bw Q*QZ X≤48*x*L^(-A-6):=by
  calc
   _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):=by
    rw [TK]
    gcongr
    exact Gd hQX hL
   _=48*x*L^(-A-9):=by
    rw [show -A-9=(-A-10)+1 by ring,Ty hL0,TB]
    have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:=by rw [←Ty hx]; norm_num
    calc
     _=48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):=by ring
     _=_:=by rw [hh]
   _≤_:=Rw
    (Tz hL1 (by linarith)) (by positivity)
 have XH:=RB (RB hb1 hb2) hb3
 have WU:((k:ℝ)*((k:ℝ)+1)*QY (X+1:ℕ))*
   (4*x/(R:ℝ)+16*QZ (Bw Q)*x/QZ (T+1:ℕ)+
    4*(Q:ℝ)*Bw Q*QZ X)≤7056*x*L^(-A-3):=by
  calc
   _≤(84*L^3)*(84*x*L^(-A-6)):=by
    apply RG VE (by linarith [XH]) (by positivity) (by positivity)
   _=_:=by
    rw [show -A-3=(-A-6)+3 by ring,Ty hL0]
    norm_num
    ring
 unfold Bx
 change _≤8000*x*L^(-A-3)
 nlinarith [Sd hx (TI hL0 (-A-3))]
open Filter Topology
lemma Mi (hA:0<A) {X:ℕ}
  (hX:16≤X) (hL:2≤QY (X:ℝ))
  (hpower:(QY (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
  ∃ T k r n:ℕ,
   X+1≤2^k∧
   2*(X:ℝ)^(1/2:ℝ)*(QY (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ)∧
   2^(r+n)≤X∧
   ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(QY (X:ℝ))^(-A-10)∧
   (QY (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ)∧
   ((2^r:ℕ):ℝ)≤2*(QY (X:ℝ))^(A+10)∧
   (n:ℝ)≤6*QY (X:ℝ)∧
   (k:ℝ)≤6*QY (X:ℝ)∧
   (T:ℝ)≤(X:ℝ)^(1/16:ℝ)∧
   (X:ℝ)^(1/32:ℝ)≤QZ (T+1:ℕ):=by
 let x:ℝ:=X
 let L:ℝ:=QY x
 let B:ℝ:=A+10
 let y:ℝ:=2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:=⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:=BD (X+1:ℕ)
 let r:ℕ:=BD (L^B)
 let m:ℕ:=BD y
 have hx16:(16:ℝ)≤ x:=by dsimp [x]; exact_mod_cast hX
 have hx1:1≤ x:=by linarith
 have hx:0< x:=by linarith
 have hL1:1≤L:=by dsimp [L,x]; linarith
 have hL0:0<L:=by linarith
 have hB:0<B:=by dsimp [B]; linarith
 have hLB:1≤L^B:=TG hL1 hB.le
 have VM:L^(-B)≤1:=by simpa only [rpow_zero] using Tz hL1 (neg_nonpos.mpr hB.le)
 have hLL:L^B*L^B≤ x^(1/2:ℝ):=by
  calc
   _≤ x^(1/32:ℝ)*x^(1/32:ℝ):=RG hpower hpower (by positivity) (by positivity)
   _=x^(1/16:ℝ):=by rw [←Ty hx]; norm_num
   _≤_:=Tz hx1 (by norm_num)
 have heB:-B=-A-10:=by dsimp [B]; ring
 have WV:y=2*(X:ℝ)^(1/2:ℝ)*(QY (X:ℝ))^(-A-10):=by simp only [y,heB,L,x]
 have hLy:L^B≤ y:=by
  have he:L^B*L^(-B)=1:=by rw [←Ty hL0]; simp
  calc
   _=(L^B*L^B)*L^(-B):=by rw [RJ,he,RU]
   _≤ x^(1/2:ℝ)*L^(-B):=Rx hLL (by positivity)
   _≤ y:=by dsimp [y]; nlinarith [RA (TA hx.le (1/2:ℝ)) (TA hL0.le (-B))]
 have hy1:1≤ y:=hLB.trans hLy
 have hry:r≤ m:=Gb hLy
 have WW:=Ee hLB
 have Wy:=Ee hy1
 have XI:4*x^(1/2:ℝ)≤ x:=by
  rw [←TK]
  have hs:QZ x≤ x/4:=by
   apply (Real.sqrt_le_left (by positivity)).mpr
   nlinarith
  linarith
 have XJ:2*y≤ x:=by
  calc
   _=4*x^(1/2:ℝ)*L^(-B):=by dsimp [y]; ring
   _≤4*x^(1/2:ℝ):=(Rw VM (by positivity)).trans_eq (RU _)
   _≤_:=XI
 have hmX:2^m≤X:=by
  have hh:((2^m:ℕ):ℝ)≤(X:ℝ):=Wy.2.trans XJ
  exact_mod_cast hh
 have XK:y≤(X+1:ℕ):=by
  push_cast
  linarith
 have hmk:m≤ k:=Gb XK
 have Wz:=Gc (show 2≤X by omega) (show 1≤QY (X:ℝ) by linarith)
 have WA:r+(m-r)=m:=Nat.add_sub_of_le hry
 refine ⟨T,k,r,m-r,Wz.1,?_,?_,?_,?_,?_,?_,Wz.2,?_,?_⟩
 ·rw [WA,←WV]
  exact Wy.1.le
 ·simpa only [WA] using hmX
 ·rw [WA]
  calc
   _≤2*y:=Wy.2
   _=_:=by rw [WV]; ring
 ·exact WW.1.le
 ·exact WW.2
 ·exact (by exact_mod_cast (Rq m r).trans hmk:((m-r:ℕ):ℝ)≤ k).trans Wz.2
 ·exact Uw (TA hx.le _)
 ·have ht:=(UC (x^(1/16:ℝ))).le
  have hh:=TM ht
  rw [TK,←TQ hx.le] at hh
  norm_num at hh
  simpa only [Nat.cast_add,UA] using hh
lemma Mj (hA:0<A) (hM:0≤M)
  {X Q:ℕ} (hX:16≤X) (hL:2≤QY (X:ℝ))
  (hpower:(QY (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ))
  (hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*(QY (X:ℝ))^(-A-10))
  (Vn:∀ d:ℕ,0< d→(d:ℝ)≤(QY (X:ℝ))^(A+11)→
   ∀ χ:Aa d,χ.IsPrimitive→
    ‖An (X:ℝ) χ‖≤M*(X:ℝ)*(QY (X:ℝ))^(-2*A-14)) :
  (∑ q∈QO 1 Q,(Aq (X:ℝ) q:ℝ))≤
   (8*M+192024)*(X:ℝ)*(QY (X:ℝ))^(-A):=by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩:=
  Mi hA hX hL hpower
 let P:ℕ:=2^(r+n)
 let R:ℕ:=2^r
 let x:ℝ:=X
 let L:ℝ:=QY x
 have hx1:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:=Si RO hx1
 have hL1:1≤L:=by dsimp [L,x]; linarith
 have hL0:=Si RO hL1
 have hQP:Q≤P:=by
  exact_mod_cast hQ.trans hcover
 have hH:=FD hPX hL1
 have hH2:(harmonic P:ℝ)^2≤4*L^2:=by nlinarith [Da P]
 have XL:(∑ d∈QO 1 R,AP x d/(d.totient:ℝ))≤
   (R:ℝ)*(M*x*L^(-2*A-14)):=by
  apply Md (by positivity)
  intro d hd hdR χ hχ
  apply Vn d hd ?_ χ hχ
  calc
   (d:ℝ)≤R:=by exact_mod_cast hdR
   _≤2*L^(A+10):=hRhi
   _≤L*L^(A+10):=Rx hL (by positivity)
   _=_:=by rw [show A+11=1+(A+10) by ring,Ty hL0 1 (A+10),TB]
 have XM:(∑ d∈QO 1 R,AP x d/(d.totient:ℝ))*
   (harmonic P:ℝ)^2≤8*M*x*L^(-A):=by
  calc
   _≤(2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):=by
    apply RG (XL.trans (Rx hRhi (by positivity))) hH2
     (RC _) (by positivity)
   _=8*M*x*L^(-A-2):=by
    conv_rhs=>rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
     Ty hL0,Ty hL0,Real.rpow_two]
    ring
   _≤_:=Rw
    (Tz hL1 (by linarith)) (by positivity)
 have hhi:=Mh hA (show 2≤X by omega) hL1 hPX
  hP hRlo hkL hT hTroot hpower
 have XN:((n:ℝ)*Bx P X T R k)*(harmonic P:ℝ)^2≤
   192000*x*L^(-A):=by
  calc
   _≤((6*L)*(8000*x*L^(-A-3)))*(4*L^2):=by
    apply RG (RG hn hhi (LQ _ _ _ _ _) (by positivity))
     hH2 (RC _) (by positivity)
   _=_:=by
    conv_rhs=>rw [show -A=(-A-3)+1+2 by ring,Ty hL0,Ty hL0,
     TB,Real.rpow_two]
    ring
 have WR:(Nat.log 2 X:ℝ)≤6*L:=by
  have VK:Nat.log 2 X≤BD (X+1:ℕ):=by
   unfold BD
   rw [UH]
   exact (Nat.log_mono_right (Rk X)).trans (Rk _)
  exact (by exact_mod_cast VK:(Nat.log 2 X:ℝ)≤(BD (X+1:ℕ):ℝ)).trans
   (Gc (show 2≤X by omega) hL1).2
 have hlogP:=AZ hPX
 have XO:(P:ℝ)*(Nat.log 2 X:ℝ)*QY P≤24*x*L^(-A):=by
  calc
   _≤(4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:=by gcongr
   _=24*x^(1/2:ℝ)*L^(-A-8):=by
    rw [show -A-8=(-A-10)+1+1 by ring,Ty hL0,Ty hL0,TB]
    ring
   _≤_:=by
    have hsx:x^(1/2:ℝ)≤ x:=by
     simpa only [TB] using (Tz hx1
      (by norm_num:(1/2:ℝ)≤1))
    apply RG (Rw hsx (by norm_num:(0:ℝ)≤24))
     (Tz hL1 (by linarith)) (by positivity) (by positivity)
 have XP:=LY X T k r n Q hk hQP
 apply XP.trans
 rw [add_mul]
 nlinarith [XM,XN,XO]
lemma Mk (hA:0<A) (hM:0≤M)
  (hx:0≤ x) (hX:16≤⌊x⌋₊) (hL:2≤QY (⌊x⌋₊:ℝ))
  (hpower:(QY (⌊x⌋₊:ℝ))^(A+10)≤(⌊x⌋₊:ℝ)^(1/32:ℝ))
  (Vn:∀ d:ℕ,0< d→(d:ℝ)≤(QY (⌊x⌋₊:ℝ))^(A+11)→
   ∀ χ:Aa d,χ.IsPrimitive→
    ‖An (⌊x⌋₊:ℝ) χ‖≤M*(⌊x⌋₊:ℝ)*(QY (⌊x⌋₊:ℝ))^(-2*A-14)) :
  (∑ q∈QO 1 ⌊x^(1/2:ℝ)*(QY x)^(-(A+10))⌋₊,(Aq x q:ℝ))≤
   ((8*M+192028)*(2:ℝ)^A)*x*(QY x)^(-A):=by
 let X:ℕ:=⌊x⌋₊
 let Q:ℕ:=⌊x^(1/2:ℝ)*(QY x)^(-(A+10))⌋₊
 let L:ℝ:=QY (X:ℝ)
 have hX16:(16:ℝ)≤X:=by
  exact_mod_cast hX
 have hX1:(1:ℝ)≤X:=by linarith
 have hX0:(0:ℝ)<X:=by linarith
 have VF:=Uw hx
 have XQ:=UC x
 have hL1:1≤L:=by dsimp [L,X]; linarith
 have hL0:0<L:=by linarith
 have WX:=TC hX0 VF
 have hlogx0:=hL0.trans_le WX
 have hloghi:QY x≤2*L:=
  calc
   _≤QY (X+1:ℕ):=TC (hX0.trans_le VF) (by push_cast; linarith)
   _≤_:=Du (by omega)
 have VP:x^(1/2:ℝ)≤2*(X:ℝ)^(1/2:ℝ):=by
  rw [←TK,←TK]
  calc
   _≤QZ (4*(X:ℝ)):=TM (by linarith)
   _=_:=by rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4)]; norm_num
 have hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):=by
  calc
   _≤ x^(1/2:ℝ)*(QY x)^(-(A+10)):=Uw (by positivity)
   _≤(2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):=RG VP
    (TR hL0 WX (by linarith)) (by positivity) (by positivity)
   _=_:=by congr 1; congr 1; ring
 have VM:L^(-A-10)≤1:=by
  simpa only [rpow_zero] using Tz hL1
   (show -A-10≤0 by linarith)
 have hQX:Q≤X:=by
  have XR:2*(X:ℝ)^(1/2:ℝ)≤X:=by
   rw [←TK]
   have hs:QZ (X:ℝ)≤(X:ℝ)/2:=by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith
   linarith
  have hh₁:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10)≤2*(X:ℝ)^(1/2:ℝ):=by
   simpa only [RU] using Rw VM
    (by positivity:0≤2*(X:ℝ)^(1/2:ℝ))
  have hh:=hQ.trans (hh₁.trans XR)
  exact_mod_cast hh
 have XS:=Mj hA hM hX hL hpower hQ Vn
 have hH:=FD hQX hL1
 have We:L^2≤(X:ℝ)*L^(-A):=by
  convert Ef (c:=2) hX1 hL1 hpower
   (show A+2≤A+10 by linarith) (show (1/32:ℝ)≤1 by norm_num) using 1<;>norm_num
 have WB:(∑ q∈QO 1 Q,(Aq x q:ℝ))≤
   (8*M+192028)*(X:ℝ)*L^(-A):=by
  have hh:=Mb hx Q
  have hH2:(harmonic Q:ℝ)^2≤4*L^2:=by nlinarith [Da Q]
  nlinarith [XS,hh,We,hH2]
 have hlogscale:L^(-A)≤(2:ℝ)^A*(QY x)^(-A):=by
  calc
   _≤(QY x/2)^(-A):=TR (by linarith)
    (by linarith) (by linarith)
   _=_:=by
    rw [Real.div_rpow (by linarith:0≤QY x) (by norm_num:(0:ℝ)≤2),
     TE (by norm_num:(0:ℝ)≤2),div_inv_eq_mul]
    ring
 apply WB.trans
 calc
  _≤(8*M+192028)*x*((2:ℝ)^A*(QY x)^(-A)):=by gcongr
  _=_:=by ring
lemma Ml (hs:Ga):DW:=by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:=hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ=>(⌊x⌋₊:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
   (∑ q∈QO 1 ⌊x^(1/2:ℝ)*(QY x)^(-(A+10))⌋₊,(Aq x q:ℝ))≤
    ((8*M+192028)*(2:ℝ)^A)*x*(QY x)^(-A):=by
  filter_upwards [eventually_ge_atTop (0:ℝ),
   tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
   (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
   hf.eventually_ge_atTop x₀,
   hf.eventually (Ge (A+10) (by norm_num:(0:ℝ)<1/32))]
   with x hx hX hL hxsw hp
  apply Mk hA hM.le hx hX hL hp
  intro d hd hdL χ hχ
  convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
  congr 1
  congr 1
  ring
 obtain ⟨z,hz⟩:=eventually_atTop.mp he
 refine ⟨max z 2,by linarith [So z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((Ss z (2:ℝ)).trans hx)
open Complex Filter Topology
def Aj (χ:Aa q):ℂ→ℂ:=
 if χ=1 then Ur q else χ.LFunction
def CM (χ:Aa q) (s:ℂ):ℂ:=
 -deriv (Aj χ) s/Aj χ s
lemma Eg (χ:Aa q):Differentiable ℂ (Aj χ):=by
 unfold Aj
 split_ifs with hχ
 ·exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 ·exact Up hχ
lemma Eh (χ:Aa q) {s:ℂ} (hs:1≤ s.re) :
  Aj χ s≠0:=by
 unfold Aj
 split_ifs with hχ
 ·rcases eq_or_ne s 1 with rfl | hs1
  ·exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
  ·rw [Ur,UX hs1]
   refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
   exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 ·exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma Mm (χ:Aa q) {s:ℂ} (hs:Aj χ s≠0) :
  AnalyticAt ℂ (CM χ) s:=by
 have h:=(Eg χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma Mn (χ:Aa q) {s:ℂ} (hs:1< s.re) :
  CM χ s=
   LSeries (fun n:ℕ=>χ (n:ZMod q)*(Ra n:ℂ)) s -
    (if χ=1 then 1/(s-1) else 0):=by
 have hs1:s≠1:=by intro h; simp [h] at hs
 have hL:=DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ=>χ (n:ZMod q)*(Ra n:ℂ)) s=
  -deriv (LSeries (fun n:ℕ=>χ (n:ZMod q))) s/
   LSeries (fun n:ℕ=>χ (n:ZMod q)) s at hL
 rw [hL,← DirichletCharacter.LFunction_eq_LSeries χ hs,
  ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ=1
 ·subst χ
  have hn:=DirichletCharacter.LFunction_ne_zero_of_one_le_re
   (1:Aa q) (.inr hs1) hs.le
  simp [CM,Aj]
  rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
   Ur,UX hs1]
  field_simp
  ring
 ·simp [CM,Aj,hχ]
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
def Bo (A:ℝ→ℂ) (u:ℝ) (s:ℂ):ℂ:=
 ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma Ei {A:ℝ→ℂ} {u D:ℝ} (hu:0< u) (hD:0≤D)
  (hA:Measurable A) (Vi:∀ t,u< t→‖A t‖≤D) {s:ℂ} (hs:0< s.re) :
  IntegrableOn (fun t=>A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
 have hp:(-(s+1)).re< -1:=by simp [Uo,Ul]; linarith
 have hi:=(integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:=(integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [RD,QU,RP (RA hD (RK _))]
 exact Rx (Vi t ht) (RK _)
lemma Gf {A:ℝ→ℂ} {u D:ℝ} (hu:0< u) (_hD:0≤D)
  (_hA:Measurable A) (Vi:∀ t,u< t→‖A t‖≤D) {s:ℂ} (hs:0< s.re) :
  ‖Bo A u s‖≤D*u^(-s.re)/s.re:=by
 have hi:=(integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1< -1) hu).const_mul D
 calc
  _≤∫ t in Ioi u,D*t^(-s.re-1):=by
   apply norm_integral_le_of_norm_le hi
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   rw [RD,Uj (hu.trans ht)]
   simp [Uo,Ul,neg_add_rev]
   have he:-1+-s.re=-s.re-1:=by ring
   rw [he]
   exact Rx (Vi t ht) (TA (hu.trans ht).le _)
  _=_:=by
   rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1< -1) hu]
   ring_nf
lemma Mo {A:ℝ→ℂ} {u:ℝ} (hu:0≤ u) (s:ℂ) :
  Bo A u s=mellin ((Ioi u).indicator A) (-s):=by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u∩Ioi 0=Ioi u:=Set.inter_eq_left.mpr (fun t ht=>hu.trans_lt ht)
 rw [he]
 unfold Bo
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [RF]
 congr 2
 ring
lemma Mq {A:ℝ→ℂ} {u D:ℝ} (hu:0< u) (hD:0≤D)
  (hA:Measurable A) (Vi:∀ t,u< t→‖A t‖≤D) {s:ℂ} (hs:0< s.re) :
  DifferentiableAt ℂ (Bo A u) s:=by
 let B:=(Ioi u).indicator A
 have hm:Measurable B:=hA.indicator measurableSet_Ioi
 have hb:∀ t,‖B t‖≤D:=by
  intro t
  by_cases ht:u< t
  ·simpa [B,ht] using Vi t ht
  ·simpa [B,ht] using hD
 have XT:LocallyIntegrableOn B (Ioi 0):=
  ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
   (.of_forall (fun t=>(hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have XU:B=O[atTop] (fun t:ℝ=> t^(-(0:ℝ))):=by
  refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
  intro t
  simpa using hb t
 have XV:B=O[𝓝[>] 0] (fun t:ℝ=> t^(-(-s.re-1))):=by
  refine isBigO_iff.mpr ⟨0,?_⟩
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
  simp [B,not_lt.mpr ht.le]
 have hd:=mellin_differentiableAt_of_isBigO_rpow XT XU
  (by simpa using hs:(-s).re<0) XV (by simp:-s.re-1<(-s).re)
 have he:Bo A u=fun z=>mellin B (-z):=funext (Mo hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma Mr {f:ℕ→ℂ} {q:ℕ} (hq:0< q)
  (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
  (hb:∀ n,‖f n‖≤1) (N:ℕ):‖∑ n∈range N,f n‖≤ q:=by
 induction N using Nat.strong_induction_on with
 | h N ih=>
  by_cases hN:N< q
  ·calc
    _≤∑ n∈range N,‖f n‖:=Se _ _
    _≤∑ _n∈range N,(1:ℝ):=SN (fun n _=>hb n)
    _=N:=by simp
    _≤ q:=by exact_mod_cast hN.le
  ·have he:=Nat.add_sub_of_le (not_lt.mp hN)
   rw [←he,sum_range_add,hz,Sw]
   simp_rw [hp]
   exact ih _ (Nat.sub_lt (Si hq (not_lt.mp hN)) hq)
lemma Gg {χ:Aa q} (hχ:χ≠1):∑ n∈range q,χ (n:ZMod q)=0:=by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:=(ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero=>exact (NeZero.ne 0 rfl).elim
 | succ q=>
  have hz:=he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
  calc
   _=∑ i:Fin (q+1),χ (i:Fin (q+1)):=by
    apply SM rfl
    intro i hi
    congr 1
    exact Fin.cast_val_eq_self i
   _=0:=hz
lemma Ms {χ:Aa q} (hχ:χ≠1) (N:ℕ):‖∑ n∈Icc 1 N,χ (n:ZMod q)‖≤ q+1:=by
 have hr:=Mr (NeZero.pos q)
  (f:=fun n=>χ (n:ZMod q)) (by intro n; simp)
  (Gg hχ) (fun n=>χ.norm_le_one _) (N+1)
 have he:∑ n∈range (N+1),χ (n:ZMod q)=
   χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q):=by
  rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Rg N)]
  simp
 rw [he] at hr
 calc
  _=‖(χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q))-χ 0‖:=by congr 1; ring
  _≤‖χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q)‖+‖χ 0‖:=Sq _ _
  _≤ q+1:=RB hr (χ.norm_le_one _)
def Ah (f:ℕ→ℂ) (c:ℂ) (t:ℝ):ℂ:=
 (∑ n∈Icc 1 ⌊t⌋₊,f n)-c*t
lemma CN (f:ℕ→ℂ) (c:ℂ) :
  Measurable (Ah f c):=by
 exact ((measurable_of_countable (fun N:ℕ=>∑ n∈Icc 1 N,f n)).comp
  Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def AR (f:ℕ→ℂ) (c:ℂ) (s:ℂ):ℂ:=
 c+s*Bo (Ah f c) 1 s
lemma Ej {f:ℕ→ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
  (hb:∀ t,1< t→‖Ah f c t‖≤D) {s:ℂ} (hs:0< s.re) :
  DifferentiableAt ℂ (AR f c) s:=by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
  (Mq RO hD (CN f c) hb hs))
lemma Ek {f:ℕ→ℂ} {c:ℂ} {D:ℝ} (hf:∀ n,‖f n‖≤1) (hD:0≤D)
  (hb:∀ t,1< t→‖Ah f c t‖≤D) {s:ℂ} (hs:1< s.re) :
  AR f c s=LSeries f s-c/(s-1):=by
 have hO:(fun n=>∑ k∈Icc 1 n,‖f k‖)=O[atTop] (fun n=>(n:ℝ)^(1:ℝ)):=by
  refine isBigO_iff.mpr ⟨1,.of_forall (fun n=>?_)⟩
  simp only [TB,RL,QU]
  rw [RP (SR (fun _ _=>RK _))]
  calc
   _≤∑ _k∈Icc 1 n,(1:ℝ):=SN (fun n _=>hf n)
   _≤|(n:ℝ)|:=by simp
 rw [LSeries_eq_mul_integral' f RT hs hO]
 have hiA:=Ei RO hD (CN f c) hb
  (RO.trans hs)
 have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re< -1) RO
 have he (t:ℝ) (ht:1< t) :
   (∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1))=
   Ah f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
  have ht0:(t:ℂ)≠0:=by exact_mod_cast (RO.trans ht).ne'
  have ht1:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ ht0]
   congr 1
   ring
  dsimp [Ah]
  rw [sub_mul,RJ c,ht1]
  ring
 have hs0:s-1≠0:=by intro h; have:=RI Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):=by
  rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re< -1) RO]
  simp only [Ui,one_cpow]
  have he:-s+1=-(s-1):=by ring
  rw [he,neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
  integral_add hiA (hi.const_mul c),integral_const_mul,hv]
 dsimp [AR,Bo]
 field_simp [hs0]
 ring
lemma Gh {f:ℕ→ℂ} (hf:f 0=0) (N:ℕ) :
  ∑ k∈Icc 0 N,f k=∑ k∈Icc 1 N,f k:=by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (Rg N)]
 simp [hf]
lemma Mt {f:ℕ→ℂ} (hf:f 0=0) {N:ℕ} (hN:1≤N)
  {s:ℂ} (hs:0< s.re) :
  ∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)=
   (∑ n∈Icc 1 N,f n)*(N:ℂ)^(-s)+
    s*∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):=by
 have hNR:(1:ℝ)≤N:=by exact_mod_cast hN
 have hs0:s≠0:=Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t∈Set.Icc 1 (N:ℝ)) :
   HasDerivAt (fun t:ℝ=>(t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:=by
  rw [show -(s+1)=-s-1 by ring]
  exact hasDerivAt_ofReal_cpow_const ((RO.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
 have XW:ContinuousOn (fun t:ℝ=>(-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):=by
  intro t ht
  exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
   (.inr (RO.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ=>(t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)):=
  XW.integrableOn_Icc.congr_fun (fun t ht=>(hd t ht).deriv.symm) measurableSet_Icc
 have ha:=sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht=>(hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (QP 1 N):Finset ℕ)=QO 1 N:=by
  ext k
  simp only [QF,QT,QS]
  omega
 have WC:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
   deriv (fun t:ℝ=>(t:ℂ)^(-s)) t*∑ k∈Icc 0 ⌊t⌋₊,f k)=
   (-s)*∫ t in (1:ℝ)..N,(∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):=by
  rw [intervalIntegral.integral_of_le hNR,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,Gh hf]
  ring
 simp at ha
 rw [WC] at ha
 simp [Gh hf] at ha
 conv_lhs=>rw [←he,Tx (by simp)]
 simp
 simp_rw [RF (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma Mu {N:ℝ} (hN:1≤N) (s:ℂ) :
  (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 by_cases hs:s=1
 ·subst s
  simp
 ·have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
  rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
  simp
  have he:-s+1=1-s:=by ring
  rw [he]
  field_simp
lemma Mv {f:ℕ→ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
  (hD:0≤D) (hb:∀ t,1< t→‖Ah f c t‖≤D)
  {N:ℕ} (hN:1≤N) {s:ℂ} (hs:0< s.re) :
  AR f c s=(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) -
   Ah f c N*(N:ℂ)^(-s)+
   s*Bo (Ah f c) N s -
   c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 have hNR:(1:ℝ)≤N:=by exact_mod_cast hN
 have hn0:(N:ℂ)≠0:=by exact_mod_cast (Si Nat.zero_lt_one hN).ne'
 have hi:=Ei RO hD (CN f c) hb hs
 have Vv:=intervalIntegral.integral_Ioi_sub_Ioi hi hNR
 have hp:∀ t∈Set.Icc (1:ℝ) (N:ℝ),
   (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
  intro t ht
  have ht0:(t:ℂ)≠0:=by exact_mod_cast (RO.trans_le ht.1).ne'
  nth_rw 1 [←Complex.cpow_one (t:ℂ)]
  rw [←Complex.cpow_add _ _ ht0]
  congr 1
  ring
 have hip:IntervalIntegrable (fun t:ℝ=>(t:ℂ)^(-s)) volume 1 N:=
  intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
 have hiA:IntervalIntegrable (fun t:ℝ=>Ah f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have WC:(∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)))=
   (∫ t in (1:ℝ)..N,Ah f c t*(t:ℂ)^(-(s+1)))+
    c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hNR] at ht
  dsimp [Ah]
  rw [sub_mul,RJ c,hp t ht]
  ring
 have hab:=Mt hf hN hs
 rw [WC,←Vv] at hab
 have Vd:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
  nth_rw 1 [←Complex.cpow_one (N:ℂ)]
  rw [←Complex.cpow_add _ _ hn0]
  congr 1
 have hc:=Mu hNR s
 simp at hc
 dsimp [AR,Bo]
 rw [hab]
 simp [Ah,UH]
 rw [sub_mul,RJ c,Vd,sub_eq_iff_eq_add.mp hc]
 ring
lemma Mw {f:ℕ→ℂ} (hf:∀ n,‖f n‖≤1) {ε:ℝ} (hε:0<ε)
  {s:ℂ} (hs:1-ε≤ s.re) {N:ℕ} (_hN:1≤N) :
  ‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖≤
   (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by
 have XX:Summable (fun n:ℕ=>(n:ℝ)^(-1-ε)):=
  Real.summable_nat_rpow.mpr (by linarith)
 calc
  _≤∑ n∈Icc 1 N,‖f n*(n:ℂ)^(-s)‖:=Se _ _
  _≤∑ n∈Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):=by
   apply SN
   intro n hn
   have hn1:(1:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
   have hnN:(n:ℝ)≤N:=by exact_mod_cast (mem_Icc.mp hn).2
   have hn0:=RO.trans_le hn1
   rw [RD]
   have XY:(n:ℂ)=((n:ℝ):ℂ):=by simp
   rw [XY,Uj hn0,Uo]
   calc
    _≤(n:ℝ)^(-s.re):=by simpa using Rx (hf n) (TA hn0.le (-s.re))
    _≤(n:ℝ)^(-1+ε):=Tz hn1 (by linarith)
    _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):=by rw [←Ty hn0]; congr 1; ring
    _≤_:=Rw (TL hn0.le hnN (by positivity))
     (TA hn0.le _)
  _=(∑ n∈Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by rw [SQ]
  _≤_:=Rx (XX.sum_le_tsum _ (fun n _=>TA n.cast_nonneg _))
   (TA N.cast_nonneg _)
lemma Mx {ε N:ℝ} (hε:0<ε) (hN:1≤N)
  {s:ℂ} (hs:1-ε≤ s.re) :
  ‖∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤N^ε/ε:=by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
 calc
  _≤∫ t in (1:ℝ)..N,t^(-1+ε):=by
   apply intervalIntegral.norm_integral_le_of_norm_le hN
    (.of_forall (fun t ht=>?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
   rw [Uj (RO.trans ht.1),Uo]
   exact Tz ht.1.le (by linarith)
  _=(N^ε-1)/ε:=by
   rw [integral_rpow (.inl (by linarith:-1< -1+ε))]
   have he:-1+ε+1=ε:=by ring
   simp [he]
  _≤_:=Ry (by linarith) hε.le
lemma My {f:ℕ→ℂ} {c:ℂ} {D ε:ℝ} (hf0:f 0=0) (hf:∀ n,‖f n‖≤1) (hc:‖c‖≤1) (hD:0≤D)
  (hb:∀ t,1≤ t→‖Ah f c t‖≤D)
  (hε:0<ε) (hε1:ε≤1/2) {N:ℕ} (hN:1≤N) {s:ℂ}
  (hs:1-ε≤ s.re) (hNs:D*(1+‖s‖)≤N) :
  ‖AR f c s‖≤((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
 have hNR:(1:ℝ)≤N:=by exact_mod_cast hN
 have hNP:=RO.trans_le hNR
 have hs0:0< s.re:=by linarith
 have VG:1/2≤ s.re:=by linarith
 have Vv:=Gf hNP hD (CN f c)
  (fun t ht=>hb t (hNR.trans ht.le)) hs0
 have XZ:‖Ah f c N*(N:ℂ)^(-s)‖≤D*(N:ℝ)^(-s.re):=by
  rw [RD,←Ug N,Uj hNP,Uo]
  exact Rx (hb _ hNR) (TA hNP.le _)
 have Vn:‖Ah f c N*(N:ℂ)^(-s)‖+
   ‖s*Bo (Ah f c) N s‖≤2*(N:ℝ)^ε:=by
  have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):=by
   apply (Sa hs0).mpr
   have hn:=TA hNP.le (-s.re)
   nlinarith [RA hD hn,RA (RA hD hn) (Sk.mpr VG)]
  have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:=by
   nth_rw 1 [←TB (N:ℝ)]
   rw [←Ty hNP]
   apply Tz hNR
   linarith
  calc
   _≤D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):=by
    nth_rw 2 [RD]
    exact RB XZ (Rw (Vv.trans ht) (RK s))
   _≤2*(N:ℝ)*(N:ℝ)^(-s.re):=by
    have VW:D+2*‖s‖*D≤2*(N:ℝ):=by nlinarith
    nlinarith [RA (Sk.mpr VW) (TA hNP.le (-s.re))]
   _≤_:=by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:=by
  rw [RD]
  exact (Rx hc (RK _)).trans (by simpa using Mx hε hNR hs)
 have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):=Tz hNR (by linarith)
 rw [Mv hf0 hD (fun t ht=>hb t ht.le) hN hs0]
 calc
  _≤‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖+
    (‖Ah f c N*(N:ℂ)^(-s)‖+
    ‖s*Bo (Ah f c) N s‖)+
    ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
   calc
    _≤‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-Ah f c N*(N:ℂ)^(-s)+
      s*Bo (Ah f c) N s‖+
      ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=Sq _ _
    _≤(‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-Ah f c N*(N:ℂ)^(-s)‖+
      ‖s*Bo (Ah f c) N s‖)+
      ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=RB (RX _ _) RN
    _≤_:=by
     have Vp:=Sq (∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) (Ah f c N*(N:ℂ)^(-s))
     linarith
  _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε)+
   2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=RB (RB (Mw hf hε hs hN) Vn) hi
  _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε)+
   2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by linarith [Ry hp hε.le]
  _=_:=by ring
lemma Dv (hε:0<ε) (hε1:ε≤1/2) :
  ∃ K:ℝ,0<K∧∀ (f:ℕ→ℂ) (c:ℂ) (D:ℝ),
   f 0=0→(∀ n,‖f n‖≤1)→‖c‖≤1→0≤D→
   (∀ t,1≤ t→‖Ah f c t‖≤D)→
   ∀ s:ℂ,1-ε≤ s.re→
   ‖AR f c s‖≤K*((D+1)*(‖s‖+2))^(2*ε):=by
 let K₀:=(∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε
 have hK₀:0<K₀:=by
  positivity
 refine ⟨K₀*2^(2*ε),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 let B:=(D+1)*(‖s‖+2)
 have hB:1≤B:=by dsimp [B]; nlinarith [RK s]
 let N:=⌈B⌉₊
 have hBN:=UK B
 have hN:1≤N:=by exact_mod_cast (hB.trans hBN)
 have hN2:(N:ℝ)≤2*B:=by
  have:=Nat.ceil_lt_add_one (RO.trans_le hB).le
  linarith
 have Wf:=My hf0 hf hc hD hb hε hε1 hN hs
  (show D*(1+‖s‖)≤(N:ℝ) from (by dsimp [B] at hBN; nlinarith [RK s]))
 calc
  _≤K₀*(N:ℝ)^(2*ε):=Wf
  _≤K₀*(2*B)^(2*ε):=Rw
   (TL N.cast_nonneg hN2 (by positivity)) hK₀.le
  _=_:=by rw [TH (by norm_num) (by linarith:0≤B)]; ring
def AU (f:ℕ→ℂ) (n:ℕ):ℂ:=if n=0 then 0 else f n
lemma Dc (f:ℕ→ℂ):AU f 0=0:=by simp [AU]
lemma Cv {f:ℕ→ℂ} (hf:∀ n,‖f n‖≤1) (n:ℕ) :
  ‖AU f n‖≤1:=by
 by_cases hn:n=0<;>simp [AU,hn,hf]
lemma El (f:ℕ→ℂ) (N:ℕ) :
  ∑ n∈Icc 1 N,AU f n=∑ n∈Icc 1 N,f n:=by
 apply SM rfl
 intro n hn
 simp [AU,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma Em (f:ℕ→ℂ) (s:ℂ) :
  LSeries (AU f) s=LSeries f s:=by
 apply LSeries_congr
 intro n hn
 simp [AU,hn]
lemma CO {χ:Aa q} (hχ:χ≠1) (t:ℝ) :
  ‖Ah (AU (fun n=>χ (n:ZMod q))) 0 t‖≤ q+1:=by
 simpa [Ah,El] using Ms hχ ⌊t⌋₊
lemma Dd (ht:1≤ t) :
  ‖Ah (AU (fun _=>1)) 1 t‖≤1:=by
 simp [Ah,El,zST,RQ,Nat.card_Icc,Rs]
 rw [←Ug,←Uk,TZ,QU]
 have ht0:=(show (0:ℝ)≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (Uw ht0))]
 have:=UC t
 linarith
lemma De {χ:Aa q} (hχ:χ≠1) {s:ℂ} (hs:0< s.re) :
  AR (AU (fun n=>χ (n:ZMod q))) 0 s=χ.LFunction s:=by
 let f:=AU (fun n=>χ (n:ZMod q))
 have VH:AnalyticOnNhd ℂ (AR f 0) {s:ℂ | 0< s.re}:=by
  apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
  intro s hs
  exact (Ej (by positivity:(0:ℝ)≤ q+1)
   (fun t _=>CO hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0< s.re}:=
  fun s _=>(Up hχ).analyticAt s
 have he:AR f 0=ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
  filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
  rw [Ek (Cv (fun n=>χ.norm_le_one _))
   (by positivity:(0:ℝ)≤ q+1) (fun t _=>CO hχ t) hz]
  simp
  rw [Em,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact VH.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
  (show (2:ℂ)∈{s:ℂ | 0< s.re} by norm_num) he hs
lemma Mz (hε:0<ε) (hε1:ε≤1/2) :
  ∃ K:ℝ,0<K∧∀ (q:ℕ) [NeZero q] (χ:Aa q),χ≠1→
   ∀ s:ℂ,1-ε≤ s.re→
   ‖χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=Dv hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs=>?_⟩
 have he:=h _ 0 (q+1) (Dc _) (Cv (fun n=>χ.norm_le_one _))
  (by simp) (by positivity) (fun t _=>CO hχ t) s hs
 rw [De hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma Gi (hε:0<ε) (hε1:ε≤1/2) :
  ∃ K:ℝ,0<K∧∀ (f:ℕ→ℂ) (c:ℂ) (D:ℝ),
   f 0=0→(∀ n,‖f n‖≤1)→‖c‖≤1→0≤D→
   (∀ t,1≤ t→‖Ah f c t‖≤D)→
   ∀ s:ℂ,1-ε/2≤ s.re→
   ‖deriv (AR f c) s‖≤K*((D+1)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=Dv hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0<ε/2:=by positivity
 have hre (z:ℂ) (hz:dist z s≤ε/2):1-ε≤ z.re:=by
  have hd:=Ua (s-z)
  rw [Ud,←dist_eq_norm,dist_comm] at hd
  linarith
 have hd:DiffContOnCl ℂ (AR f c) (ball s (ε/2)):=by
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ hε2.ne']
  intro z hz
  exact (Ej hD (fun t ht=>hb t ht.le) (by
   have:=hre z (UZ.mp hz)
   linarith)).differentiableWithinAt
 have Ya (z:ℂ) (hz:z∈Metric.sphere s (ε/2)) :
   ‖AR f c z‖≤K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):=by
  have VI:=Metric.mem_sphere.mp hz
  have hzR:=hre z VI.le
  have Ve:‖z‖+2≤2*(‖s‖+2):=by
   have:‖z‖≤dist z s+‖s‖:=by simpa [dist_eq_norm] using RX (z-s) s
   rw [VI] at this
   nlinarith [RK s]
  calc
   _≤K*((D+1)*(‖z‖+2))^(2*ε):=h f c D hf0 hf hc hD hb z hzR
   _≤K*(2*((D+1)*(‖s‖+2)))^(2*ε):=Rw
    (TL (by positivity) (by nlinarith) (by positivity)) hK.le
   _=_:=by rw [TH (by positivity) (by positivity)]; ring
 have VX:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd Ya
 convert VX using 1
 ring
open Finset
open Complex Filter Topology Finset
lemma MA {a:ℕ→ℝ} {M r z:ℝ} (_hM:0≤M)
  (hr:0< r) (hz:0≤ z) (hzr:z< r)
  (hb:∀ n,|a n|≤M/r^n) (N:ℕ) :
  |∑' n:ℕ,a (n+N)*z^(n+N)|≤M*(z/r)^N/(1-z/r):=by
 have hρ:=Sh hz hr.le
 have hρ1:=(div_lt_one hr).mpr hzr
 have hg:=(summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
 have Vi (n:ℕ):‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:=by
  rw [QU,RR,RP (Sz hz _)]
  calc
   _≤(M/r^(n+N))*z^(n+N):=Rx (hb _) (Sz hz _)
   _=M*(z/r)^(n+N):=by rw [div_pow]; ring
   _=_:=by rw [Sv]; ring
 have hn:=hg.of_nonneg_of_le (fun n=>RK _) Vi
 calc
  _=‖∑' n:ℕ,a (n+N)*z^(n+N)‖:=(QU _).symm
  _≤∑' n:ℕ,‖a (n+N)*z^(n+N)‖:=norm_tsum_le_tsum_norm hn
  _≤∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:=hn.tsum_le_tsum Vi hg
  _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma MB {a:ℕ→ℝ} {R M r z:ℝ} {N:ℕ} (hM:0≤M) (hr:0< r) (hz:1< z) (hzr:z< r)
  (hb:∀ n,|a n|≤M/r^n) (ha0:1-R≤ a 0)
  (ha:∀ n,-R≤ a n) (hN:1≤N)
  (hvalue:(∑' n:ℕ,a n*z^n)≤R/(z-1))
  (Vv:M*(z/r)^N/(1-z/r)≤1/2) :
  (z-1)/2≤R*z^N:=by
 have Yb:∀ n,(if n=0 then 1 else (0:ℝ))-R*z^n≤ a n*z^n:=by
  intro n
  by_cases hn:n=0
  ·simpa [hn] using ha0
  ·simp [hn]
   nlinarith [Rx (ha n) (Sz (RO.trans hz).le n)]
 have Vj:=SN (s:=range N) (fun n _=>Yb n)
 have Vg:(∑ n∈range N,if n=0 then 1 else (0:ℝ))=1:=by simp [show 0<N by omega]
 rw [Ta,Vg,←SO] at Vj
 have htail':=MA hM hr (RO.trans hz).le hzr hb N
 have ht:-(1/2:ℝ)≤∑' n:ℕ,a (n+N)*z^(n+N):=by
  have:=(Sp.mp (htail'.trans Vv)).1
  linarith
 have hs:Summable (fun n:ℕ=> a n*z^n):=by
  have hρ:0≤ z/r:=by positivity
  have hρ1:=(div_lt_one hr).mpr hzr
  apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
  intro n
  rw [QU,RR,RP (Sz (RO.trans hz).le _)]
  calc
   _≤(M/r^n)*z^n:=Rx (hb _) (Sz (RO.trans hz).le _)
   _=_:=by rw [div_mul_eq_mul_div,div_pow]; ring
 have WY:=hs.sum_add_tsum_nat_add N
 have hm:1/2≤R/(z-1)+R*(∑ n∈range N,z^n):=by linarith
 have Vq:=geom_sum_mul z N
 have hv:=(Sc (sub_pos.mpr hz)).mp
  (show (1/2:ℝ)≤(R+R*(∑ n∈range N,z^n)*(z-1))/(z-1) from by
   rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
   exact hm)
 have hid:R+R*(∑ n∈range N,z^n)*(z-1)=R*z^N:=by
  rw [RJ R,Vq]
  ring
 rw [hid] at hv
 linarith
def Bg (H:ℂ→ℂ) (n:ℕ):ℝ:=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma MC {H:ℂ→ℂ} {r z:ℝ} (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z|< r) :
  HasSum (fun n=>Bg H n*z^n) (H ((2-z:ℝ):ℂ)).re:=by
 have Vs:((2-z:ℝ):ℂ)∈ball (2:ℂ) r:=by
  rw [Metric.mem_ball,dist_eq_norm]
  have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):=by push_cast; ring
  simpa [he,TZ,QU] using hz
 have hs:=(Complex.hasSum_taylorSeries_on_ball hf Vs).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n=>((n.factorial:ℂ)⁻¹*
  ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [Bg]
 have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):=by push_cast; ring
 rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [←RV]; congr 1; ring]
 have Vt:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2)=
   ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:=by ring
 rw [Vt]
 simp [←Complex.ofReal_pow,Ue]
lemma MD {H:ℂ→ℂ} {r M:ℝ} (hr:0< r)
  (hf:DiffContOnCl ℂ H (ball 2 r))
  (hb:∀ s∈Metric.sphere 2 r,‖H s‖≤M) (n:ℕ) :
  |Bg H n|≤M/r^n:=by
 have VX:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 calc
  _≤‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:=Complex.abs_re_le_norm _
  _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:=by simp [Sr]
  _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):=by gcongr
  _=_:=by field_simp
lemma ME (R:ℝ) (n:ℕ) :
  Bg (fun s:ℂ=>(R:ℂ)/(s-1)) n=R:=by
 unfold Bg
 simp only [RY,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ=>(s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:=by
  rw [iteratedDeriv_eq_iterate]
  simpa only [RL,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,RU] using
   congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [←RV]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:=by
  calc
   _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):=by ring
   _=_:=by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,Ub]
lemma MF {F G:ℂ→ℂ} (hF:AnalyticAt ℂ F 2)
  (hG:AnalyticAt ℂ G 2) (n:ℕ) :
  Bg (fun s=>F s-G s) n=Bg F n-Bg G n:=by
 unfold Bg
 have hd:=iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s=>F s-G s) 2=_ at hd
 rw [hd,mul_sub,Ud]
open scoped ComplexOrder in
lemma MG {a:ℕ→ℂ} (ha:∀ n,0≤ a n)
  (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) (n:ℕ) :
  0≤Bg (LSeries a) n:=by
 have h:=LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:=by positivity
 have hr:=(Complex.nonneg_iff.mp h).1
 unfold Bg
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2=
   (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):=by ring
 rw [he]
 simpa using RA hf hr
open scoped ComplexOrder in
lemma MH {a:ℕ→ℂ} (ha:∀ n,0≤ a n)
  (ha1:1≤ a 1) (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) :
  1≤(LSeries a 2).re:=by
 have hs:LSeriesSummable a 2:=LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:=hs.le_tsum 1 (fun n _=>LSeries.term_nonneg (ha n) 2)
 have VL:LSeries.term a 2 1=a 1:=by simp
 rw [VL] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma MI {H:ℂ→ℂ} {a:ℕ→ℂ} {R:ℝ} (ha:∀ n,0≤ a n) (ha1:1≤ a 1)
  (hc:LSeries.abscissaOfAbsConv a<(2:ℝ))
  (he:H=ᶠ[𝓝 (2:ℂ)] fun s=>LSeries a s-(R:ℂ)/(s-1)) :
  1-R≤(H 2).re∧∀ n,-R≤Bg H n:=by
 have hL:AnalyticAt ℂ (LSeries a) 2:=LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ=>(R:ℂ)/(s-1)) 2:=
  analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 ·rw [he.self_of_nhds]
  have h:=MH ha ha1 hc
  simp [show (2:ℂ)-1=1 by norm_num,Ud]
  linarith
 ·intro n
  unfold Bg
  rw [he.iteratedDeriv_eq]
  change -R≤Bg (fun s=>LSeries a s-(R:ℂ)/(s-1)) n
  rw [MF hL hP,ME]
  linarith [MG ha hc n]
lemma MJ {a:ℕ→ℝ} {R A Q z ε:ℝ} (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q)
  (hz:1< z) (hz1:z≤5/4) (hzε:60*(z-1)≤ε)
  (hb:∀ n,|a n|≤(A*Q^4)/(3/2)^n)
  (ha0:1-R≤ a 0) (ha:∀ n,-R≤ a n)
  (hv:(∑' n:ℕ,a n*z^n)≤R/(z-1)) :
  ((z-1)/(2*z))*Q^(-ε)≤R:=by
 have hQ0:0<Q:=by linarith
 have hQ1:1≤Q:=by linarith
 have Yc:0<QY Q:=QW (by linarith)
 have hz0:0< z:=by linarith
 have Yd:0<QY z:=QW hz
 let N:ℕ:=⌈60*QY Q⌉₊
 have Ye:60*QY Q≤(N:ℝ):=UK _
 have Yf:(N:ℝ)<60*QY Q+1:=Nat.ceil_lt_add_one (by positivity)
 have hN:1≤N:=by
  have:0<(N:ℝ):=Si (by positivity) Ye
  exact_mod_cast (show 1≤N from Rp.mpr (by exact_mod_cast this.ne'))
 have hρ:0≤ z/(3/2):=by positivity
 have hρ1:z/(3/2)≤5/6:=by linarith
 have Yg:QY (5/6:ℝ)≤-(1/6:ℝ):=by
  have:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<5/6)
  linarith
 have Yh:(z/(3/2))^N≤Q^(-10:ℝ):=by
  calc
   _≤(5/6:ℝ)^N:=Sn hρ hρ1 N
   _=Real.exp (QY (5/6:ℝ)*(N:ℝ)):=by rw [←TJ,TS (by norm_num:(0:ℝ)<5/6)]
   _≤Real.exp (QY Q*(-10)):=by
    apply exp_le_exp.mpr
    have hN0:(0:ℝ)≤N:=Uv N
    nlinarith [Rx Yg hN0]
   _=_:=(TS hQ0 _).symm
 have Vv:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:=by
  have Vk:0<1-z/(3/2):=by linarith
  have Vd:Q^4*Q^(-10:ℝ)≤Q⁻¹:=by
   calc
    _=Q^(-6:ℝ):=by
     rw [←TJ,←Ty hQ0]
     norm_num
    _≤Q^(-1:ℝ):=Tz hQ1 (by norm_num)
    _=Q⁻¹:=Real.rpow_neg_one Q
  have hp:(A*Q^4)*(z/(3/2))^N≤A/Q:=by
   calc
    _≤(A*Q^4)*Q^(-10:ℝ):=Rw Yh (by positivity)
    _≤A*Q⁻¹:=by rw [RJ]; exact Rw Vd hA
    _=_:=by rw [RY]
  have hAQ:A/Q≤1/12:=(Sa hQ0).mpr (by linarith)
  apply (Sa Vk).mpr
  nlinarith
 have hres:=MB (by positivity:(0:ℝ)≤A*Q^4)
  (by norm_num:(0:ℝ)<3/2) hz (by linarith:z<3/2) hb ha0 ha hN hv Vv
 have hzpow:z^N≤ z*Q^ε:=by
  have hlogz':60*QY z≤ε:=by
   have:=Real.log_le_sub_one_of_pos hz0
   linarith
  calc
   _=Real.exp (QY z*(N:ℝ)):=by rw [←TJ,TS hz0]
   _≤Real.exp (QY z+(QY Q)*ε):=by
    apply exp_le_exp.mpr
    have h1:=Rw Yf.le Yd.le
    have h2:=Rw hlogz' Yc.le
    nlinarith
   _=_:=by rw [Real.exp_add,Real.exp_log hz0,TS hQ0]
 have hR:0≤R:=by
  by_contra! h
  have:=mul_neg_of_neg_of_pos h (SG hz0 N)
  linarith
 rw [TE hQ0.le,←RY]
 apply (Sa (TI hQ0 ε)).mpr
 apply (Sa (by positivity:(0:ℝ)<2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def AE:ℂ→ℂ:=
 AR (AU (fun _=>1)) 1
lemma Dw (hs:0< s.re) :
  DifferentiableAt ℂ AE s:=
 Ej RT (fun _ ht=>Dd ht.le) hs
lemma MK (hs:1< s.re) :
  AE s=RS s-1/(s-1):=by
 rw [AE,Ek (Cv (by simp))
  RT (fun _ ht=>Dd ht.le) hs,Em]
 rw [show (fun _:ℕ=>(1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma Gj (hs:0< s.re) :
  Ur 1 s=(s-1)*AE s+1:=by
 have hF:AnalyticOnNhd ℂ (Ur 1) {s:ℂ | 0< s.re}:=
  fun z _=>(DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ=>(s-1)*AE s+1) {s:ℂ | 0< s.re}:=by
  apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
  intro z hz
  exact (((differentiableAt_id.sub_const 1).mul (Dw hz)).add_const 1).differentiableWithinAt
 have he:Ur 1=ᶠ[𝓝 (2:ℂ)]
   fun s:ℂ=>(s-1)*AE s+1:=by
  filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
   (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
  have hz1:z≠1:=by intro h; simp [h] at hz
  rw [Ur,UX hz1,
   Us,Ut,
   MK hz]
  field_simp
  ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
  (show (2:ℂ)∈{s:ℂ | 0< s.re} by norm_num) he hs
lemma En (hs:0< s.re) (hs1:s≠1) :
  AE s=RS s-1/(s-1):=by
 have h:=Gj hs
 rw [Ur,UX hs1,
  Us,Ut] at h
 have hn:=sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma Gk {f:ℕ→ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
  (hb:∀ t,1< t→‖Ah f c t‖≤D) {s:ℂ} (hs:0< s.re) :
  ‖AR f c s‖≤‖c‖+‖s‖*D/s.re:=by
 have h:=Gf RO hD (CN f c) hb hs
 simp at h
 calc
  _≤‖c‖+‖s*Bo (Ah f c) 1 s‖:=RX _ _
  _≤‖c‖+‖s‖*(D/s.re):=by rw [RD]; gcongr
  _=_:=by ring
lemma Eo (hs:s∈UY 2 (7/4:ℝ)) :
  (1/4:ℝ)≤ s.re∧‖s‖≤4:=by
 have hd:=UZ.mp hs
 have hr:=Ua ((2:ℂ)-s)
 rw [Ud,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖≤dist s 2+‖(2:ℂ)‖:=by simpa [dist_eq_norm] using RX (s-2) (2:ℂ)
 norm_num at hr hn
 constructor<;>linarith
lemma Gl (hs:s∈UY 2 (7/4:ℝ)) :
  ‖AE s‖≤17:=by
 obtain ⟨hre,Ve⟩:=Eo hs
 have hp:0< s.re:=by linarith
 have h:=Gk RT (fun _ ht=>Dd ht.le) hp
 change ‖AE s‖≤_ at h
 norm_num at h
 have hq:‖s‖/s.re≤16:=(Sa hp).mpr (by linarith)
 linarith
lemma Dx {χ:Aa q} (hχ:χ≠1) {s:ℂ} (hs:s∈UY 2 (7/4:ℝ)) :
  ‖χ.LFunction s‖≤16*((q:ℝ)+1):=by
 obtain ⟨hre,Ve⟩:=Eo hs
 have hp:0< s.re:=by linarith
 have hb:=Gk (by positivity:(0:ℝ)≤ q+1)
  (fun t _=>CO hχ t) hp
 rw [De hχ hp] at hb
 simp at hb
 apply hb.trans
 apply (Sa hp).mpr
 nlinarith [Uv (α:=ℝ) q]
def CC (P:ℂ→ℂ) (s:ℂ):ℂ:=
 AE s*P s+dslope P 1 s
lemma ML {P:ℂ→ℂ} (hP:DifferentiableOn ℂ P {s:ℂ | 0< s.re}) :
  DifferentiableOn ℂ (CC P) {s:ℂ | 0< s.re}:=by
 have hs:{s:ℂ | 0< s.re}∈𝓝 (1:ℂ):=
  (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:=(Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ AE {s:ℂ | 0< s.re}:=
  fun s hs=>(Dw hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma Gm {P:ℂ→ℂ} {s:ℂ} (hs:0< s.re) (hs1:s≠1) :
  CC P s=RS s*P s-P 1/(s-1):=by
 rw [CC,En hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring
lemma MM {P:ℂ→ℂ} {B:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0< s.re}) (_hB:0≤B)
  (hb:∀ s∈UY (2:ℂ) (7/4:ℝ),‖P s‖≤B) :
  DiffContOnCl ℂ (CC P) (ball 2 (3/2:ℝ))∧
   ∀ s∈UY (2:ℂ) (3/2:ℝ),‖CC P s‖≤21*B:=by
 have Wg (s:ℂ) (hs:s∈UY 2 (7/4:ℝ)):0< s.re:=by
  have:=(Eo hs).1
  linarith
 have VX (s:ℂ) (hs:s∈UY 2 (3/2:ℝ)):‖deriv P s‖≤4*B:=by
  have Vc:UY s (1/4:ℝ) ⊆ UY (2:ℂ) (7/4:ℝ):=by
   intro z hz
   have VI:=dist_triangle z s (2:ℂ)
   have hz':=UZ.mp hz
   have hs':=UZ.mp hs
   apply UZ.mpr
   linarith
  have VA:DiffContOnCl ℂ P (ball s (1/4:ℝ)):=by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ (by norm_num:(1/4:ℝ)≠0)]
   exact hP.mono (fun z hz=>Wg z (Vc hz))
  have h:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ)<1/4)
   VA (fun z hz=>hb z (Vc (Metric.sphere_subset_closedBall hz)))
  convert h using 1; ring
 have VN:(1:ℂ)∈UY (2:ℂ) (3/2:ℝ):=by norm_num [UZ,dist_eq_norm]
 have Yi (s:ℂ) (hs:s∈UY 2 (3/2:ℝ)):‖dslope P 1 s‖≤4*B:=by
  by_cases hs1:s=1
  ·subst s
   simpa only [dslope_same] using VX 1 VN
  ·rw [dslope_of_ne P hs1,slope_def_field,norm_div]
   have hd:=(convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz=>(hP z (Wg z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
     ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (Wg z (closedBall_subset_closedBall (by norm_num) hz)))) VX VN hs
   exact (Sa (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
 constructor
 ·apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ (by norm_num:(3/2:ℝ)≠0)]
  exact (ML hP).mono
   (fun z hz=>Wg z (closedBall_subset_closedBall (by norm_num) hz))
 ·intro s hs
  have hs':=closedBall_subset_closedBall (by norm_num:(3/2:ℝ)≤7/4) hs
  calc
   _≤‖AE s*P s‖+‖dslope P 1 s‖:=RX _ _
   _≤17*B+4*B:=by rw [RD]; gcongr; exact Gl hs'; exact hb s hs'; exact Yi s hs
   _=_:=by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def AK (p:ℕ) (f g:ArithmeticFunction ℂ):Prop:=
 ∀ k:ℕ,f (p^k)=g (p^k)
lemma AK.refl (p:ℕ) (f:ArithmeticFunction ℂ):AK p f f:=fun _=>rfl
lemma AK.mul (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
  (hf:AK p f f') (hg:AK p g g'):AK p (f*g) (f'*g'):=by
 intro k
 simp only [TX]
 apply SM rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:=(Nat.dvd_prime_pow hp).mp (Ux.mp
  (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:=(Nat.dvd_prime_pow hp).mp (Ux.mp
  (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]
lemma Gn (hp:p.Prime) (k:ℕ) :
  (Rb:ArithmeticFunction ℂ) (p^k)=1:=by
 simp [hp.ne_zero]
lemma Go (hp:p.Prime) (k:ℕ) :
  (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:=by
 cases k with
 | zero=>simp
 | succ k=>
  simp [hp.ne_one]
lemma Ci {q p:ℕ} (χ:Aa q) (hp:p.Prime) (k:ℕ) :
  toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:=by
 simp [toArithmeticFunction,hp.ne_zero]
lemma Ep {f g:ArithmeticFunction ℂ} (hf:∀ n,0≤ f n) (hg:∀ n,0≤ g n) (n:ℕ):0≤(f*g) n:=by
 rw [TX]
 exact SR (fun x _=>RA (hf x.1) (hg x.2))
def Bh {q r:ℕ} (χ:Aa q) (ψ:Aa r):ArithmeticFunction ℂ:=
 Rb*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·)*
  (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma Gp {q r:ℕ} (χ:Aa q) (ψ:Aa r) :
  (Bh χ ψ).IsMultiplicative:=by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
  (isMultiplicative_toArithmeticFunction ψ)).mul
  ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma Gq {q r:ℕ}
  (χ:Aa q) (ψ:Aa r) :
  Bh χ ψ=Bh ψ χ:=by
 unfold Bh
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma Gr {q r p:ℕ}
  (χ:Aa q) (ψ:Aa r) (hp:p.Prime)
  (hχ:χ (p:ZMod q)=0) :
  AK p (Bh χ ψ) ψ.zetaMul:=by
 have hf:AK p (toArithmeticFunction (χ ·)) 1:=by
  intro k
  rw [Ci χ hp,hχ,Go hp]
 have hh:AK p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:=by
  intro k
  rw [TY,Ci χ hp,Ci ψ hp,
   hχ,←RV,Sf,Go hp]
 have h:=((AK.refl p (Rb:ArithmeticFunction ℂ)).mul hp hf).mul hp
  (AK.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [RU,Bh,Uu] using h
lemma Gs {q r p:ℕ}
  (χ:Aa q) (ψ:Aa r) (hp:p.Prime)
  (hχ:χ (p:ZMod q)=1) :
  AK p (Bh χ ψ) (ψ.zetaMul*ψ.zetaMul):=by
 have hf:AK p (toArithmeticFunction (χ ·)) Rb:=by
  intro k
  rw [Ci χ hp,hχ,one_pow,Gn hp]
 have hh:AK p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
   (toArithmeticFunction (ψ ·)):=by
  intro k
  rw [TY,Ci χ hp,hχ,one_pow,RL]
 have h:=((AK.refl p (Rb:ArithmeticFunction ℂ)).mul hp hf).mul hp
  (AK.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(Rb:ArithmeticFunction ℂ)*Rb*
   toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:=by
  unfold Uu
  ring
 simpa only [he,Bh] using h
lemma MN {q r p:ℕ}
  (χ:Aa q) (ψ:Aa r) (hp:p.Prime)
  (hχ:χ (p:ZMod q)=-1) (hψ:ψ (p:ZMod r)=-1) :
  AK p (Bh χ ψ) (χ.zetaMul*χ.zetaMul):=by
 have hg:AK p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):=by
  intro k
  rw [Ci ψ hp,Ci χ hp,hχ,hψ]
 have hh:AK p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
   Rb:=by
  intro k
  rw [TY,Ci χ hp,Ci ψ hp,
   hχ,hψ,←RV,neg_mul_neg,RL,one_pow,Gn hp]
 have h:=((AK.refl p (Rb:ArithmeticFunction ℂ)).mul hp
  (AK.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(Rb:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
   toArithmeticFunction (χ ·)*Rb=χ.zetaMul*χ.zetaMul:=by
  unfold Uu
  ring
 simpa only [he,Bh] using h
lemma MO {q r:ℕ} {χ:Aa q}
  {ψ:Aa r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
  0≤Bh χ ψ n:=by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤Bh χ ψ (p^k):=by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
  ·rw [Gr χ ψ hp h0 k]
   exact Uq hψ _
  ·rw [Gs χ ψ hp h1 k]
   exact Ep (Uq hψ)
    (Uq hψ) _
  ·rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
   ·rw [Gq χ ψ,Gr ψ χ hp h0 k]
    exact Uq hχ _
   ·rw [Gq χ ψ,Gs ψ χ hp h1 k]
    exact Ep (Uq hχ)
     (Uq hχ) _
   ·rw [MN χ ψ hp hm hm' k]
    exact Ep (Uq hχ)
     (Uq hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 ·simp
 ·simpa only [(Gp χ ψ).multiplicative_factorization _ hn,
   Finsupp.prod,Nat.support_factorization] using
   SZ (fun p hp'=>hp p (UM hp') _)
end AY
end OAI
namespace OAI
namespace AY
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma MP {q:ℕ} {χ:Aa q} (hχ:χ^2=1)
  (a:ZMod q):(χ a).im=0:=by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h<;>simp [h]
lemma MQ {f:ℕ→ℂ} {c:ℂ} {D:ℝ} (hf:∀ n,(f n).im=0) (hc:c.im=0) (hD:0≤D)
  (hb:∀ t,1< t→‖Ah f c t‖≤D) {x:ℝ} (hx:0< x) :
  (AR f c x).im=0:=by
 have hi:=Ei RO hD (CN f c) hb
  (show 0<(x:ℂ).re from hx)
 have he:(Bo (Ah f c) 1 x).im=0:=by
  unfold Bo
  change RCLike.im (∫ t in Ioi (1:ℝ),Ah f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
  rw [←integral_im hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:=by
   rw [show -((x:ℂ)+1)=(-(x+1):ℝ) by push_cast; rfl,
    ←Complex.ofReal_cpow (by exact (RO.trans ht).le:0≤ t)]
   rfl
  change (Ah f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
  rw [Uc,hp,RZ,Sw]
  have hz:(Ah f c t).im=0:=by simp [Ah,Uc,hc,hf]
  rw [hz,Sf]
 simp [AR,Uc,hc,he]
lemma CD {χ:Aa q} (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0< x):(χ.LFunction x).im=0:=by
 rw [←De hχ hx]
 apply MQ _ (by simp) (by positivity:(0:ℝ)≤ q+1)
  (fun t _=>CO hχ t) hx
 intro n
 simp only [AU]
 split_ifs<;>simp [MP hχ2]
lemma CE (χ:Aa q)
  {s:ℂ} (hs:1< s.re) :
  LSeriesSummable (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s:=by
 apply (LSeriesSummable_congr _ (fun h=>(χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma Dy (χ:Aa q)
  {s:ℂ} (hs:1< s.re) :
  LSeries (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s=χ.LFunction s:=by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma Gt (hs:1< s.re) :
  LSeries (Rb:ArithmeticFunction ℂ) s=RS s:=by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma Gu (χ:Aa q)
  {s:ℂ} (hs:1< s.re):LSeries χ.zetaMul s=RS s*χ.LFunction s:=by
 have hz:LSeriesSummable (Rb:ArithmeticFunction ℂ) s:=by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]
 rw [Uu,LSeries_mul' hz
  (CE χ hs),Dy χ hs,Gt hs]
open scoped ComplexOrder in
lemma MR {χ:Aa q} (hχ2:χ^2=1) {x:ℝ} (hx:1< x) :
  0<(χ.LFunction x).re:=by
 have hp:=LSeries.positive (Uq hχ2)
  (χ.isMultiplicative_zetaMul.map_one ▸ RO)
  (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
   (fun s hs=>χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)< x by exact_mod_cast hx))
 rw [Gu χ hx] at hp
 have hr:=(Complex.pos_iff.mp hp).1
 rw [Ue,riemannZeta_im_eq_zero_of_one_lt hx,Sf,St] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h=>(riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma MS {χ:Aa q} (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:=by
 have hc:=
  Complex.continuous_re.comp ((Up hχ).continuous.comp
   continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:=by
  apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
   Tendsto (fun x:ℝ=>(χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (MR hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 ·simpa using he.symm
 ·simpa using CD hχ hχ2 (x:=1) RO
lemma MT {χ:Aa q} (hχ:χ≠1) (hχ2:χ^2=1)
  {β:ℝ} (hβ:0<β) (hβ1:β≤1)
  (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:=by
 by_contra! hn
 have hc:=
  Complex.continuous_re.comp ((Up hχ).continuous.comp
   continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:=intermediate_value_Icc hβ1 hc.continuousOn
  (show (0:ℝ)∈Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
   ⟨hn,(MS hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 ·simpa using hxe
 ·simpa using CD hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def AS {q r:ℕ} (χ:Aa q)
  (ψ:Aa r):Aa (q*r):=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (SI r q)
lemma MU {q m:ℕ} (χ:Aa q) (hqm:q∣m)
  {n:ℕ} (hn:n.Coprime m) :
  χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):=by
 have h:=χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h
lemma MV {q r n:ℕ} (χ:Aa q)
  (ψ:Aa r):AS χ ψ (n:ZMod (q*r))=
   χ (n:ZMod q)*ψ (n:ZMod r):=by
 by_cases hn:n.Coprime (q*r)
 ·simp only [AS,MulChar.mul_apply,MU _ _ hn]
 ·rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
  by_cases hq:n.Coprime q
  ·have hr:¬n.Coprime r:=fun hr=>hn (hq.mul_right hr)
   rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),RZ]
  ·rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),Sf]
lemma MW {q r:ℕ} {χ:Aa q} {ψ:Aa r} (hχ:χ^2=1) (hψ:ψ^2=1) :
  (AS χ ψ)^2=1:=by
 simp [AS,RV,←map_pow,hχ,hψ]
lemma MX [NeZero r] {χ:Aa q} {ψ:Aa r} (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r) :
  AS χ ψ≠1:=by
 intro h
 have h2:(ψ.changeLevel (SI r q))^2=1:=by rw [←map_pow,hψ2,map_one]
 have he:χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (SI r q):=by
  calc
   _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (SI r q))*
    ψ.changeLevel (SI r q):=by rw [RJ,←pow_two,h2,RU]
   _=_:=by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (SI r q)=1 from h,RL]
 have hc:=RI DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
  hχ,hψ] at hc
 exact hqr hc
lemma Gv {q r:ℕ} (χ:Aa q)
  (ψ:Aa r) :
  toArithmeticFunction (AS χ ψ ·)=
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):=by
 ext n
 by_cases hn:n=0
 ·simp [hn]
 ·rw [TY]
  simp [toArithmeticFunction,hn,MV]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma Gw {P:ℂ→ℂ} {a:ℕ→ℂ} {A B Q β ε:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0< s.re})
  (hB:0≤B) (hb:∀ s∈UY (2:ℂ) (7/4:ℝ),‖P s‖≤B)
  (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q) (hBQ:21*B≤A*Q^4)
  (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
  (ha:∀ n,0≤ a n) (ha1:1≤ a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
  (haP:∀ s:ℂ,1< s.re→LSeries a s=RS s*P s)
  (hvalue:(RS β*P β).re≤0) (WD:(P 1).im=0) :
  ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:=by
 let H:=CC P
 have hR:P 1=((P 1).re:ℂ):=by apply Complex.ext<;>simp [WD]
 obtain ⟨hf,Vi⟩:=MM hP hB hb
 have he:H=ᶠ[𝓝 (2:ℂ)] fun s=>LSeries a s-((P 1).re:ℂ)/(s-1):=by
  filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
   (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
  have hs1:s≠1:=by intro h; simp [h] at hs
  rw [show H s=CC P s from rfl,Gm (by linarith) hs1,
   ←haP s hs,hR]
  simp only [Ub]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):=haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:=MI ha ha1 hac he
 have hz:1<2-β:=by linarith
 have hz0:0<2-β:=by linarith
 have hzr:2-β<(3/2:ℝ):=by linarith
 have hv:(∑' n:ℕ,Bg H n*(2-β)^n)≤(P 1).re/((2-β)-1):=by
  rw [(MC hf.differentiableOn (by rwa [Sb hz0])).tsum_eq]
  have hβ0:0<β:=by linarith
  have WE:(β:ℂ)≠1:=by intro h; have:=RI Complex.re h; simp at this; linarith
  rw [show (2-(2-β):ℝ)=β by ring]
  rw [Gm hβ0 WE,Ud,hR,
   ←Ui,←Uk,←Complex.ofReal_div,Ub]
  have hid:(P 1).re/(β-1)=-(P 1).re/((2-β)-1):=by rw [show β-1=-((2-β)-1) by ring,div_neg,neg_div]
  simp only [Ui,Ub]
  rw [hid,neg_div,sub_neg_eq_add]
  exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|Bg H n|≤(A*Q^4)/(3/2)^n:=by
  apply (MD (by norm_num:(0:ℝ)<3/2) hf
   (fun s hs=>(Vi s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:=MJ (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
  (by simpa [Bg] using ha0) han hv
 convert hr using 1
 congr 2
 ring
lemma MY {β:ℝ} (hβ:99/100≤β) (hβ1:β<1) :
  (RS β).re<0:=by
 have hβ0:0<β:=by linarith
 have WE:(β:ℂ)≠1:=by intro h; have:=RI Complex.re h; simp at this; linarith
 have Vs:(β:ℂ)∈UY 2 (7/4:ℝ):=by
  rw [UZ,dist_eq_norm,←Complex.ofReal_ofNat,←Uk,
   TZ,QU,abs_of_neg (by linarith:β-2<0)]
  linarith
 have hb:=(Ua (AE β)).trans (Gl Vs)
 rw [En hβ0 WE,Ud,←Ui,
  ←Uk,←Complex.ofReal_div,Ub] at hb
 have hd:1/(β-1)≤-100:=(div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma Gx (hs:1< s.re) :
  LSeriesSummable (Rb:ArithmeticFunction ℂ) s:=by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma MZ [NeZero r] (χ:Aa q) (ψ:Aa r) {s:ℂ} (hs:1< s.re) :
  LSeriesSummable (Bh χ ψ) s:=by
 rw [Bh,←Gv]
 exact TW
  (TW
   (TW (Gx hs) (CE χ hs))
   (CE ψ hs)) (CE (AS χ ψ) hs)
lemma Na [NeZero r] (χ:Aa q) (ψ:Aa r) {s:ℂ} (hs:1< s.re) :
  LSeries (Bh χ ψ) s=
   RS s*(χ.LFunction s*ψ.LFunction s*(AS χ ψ).LFunction s):=by
 have hz:=Gx hs
 have hχ:=CE χ hs
 have hψ:=CE ψ hs
 have hp:=CE (AS χ ψ) hs
 rw [Bh,←Gv,
  LSeries_mul' (TW (TW hz hχ) hψ) hp,
  LSeries_mul' (TW hz hχ) hψ,
  LSeries_mul' hz hχ,Gt hs,
  Dy χ hs,Dy ψ hs,
  Dy (AS χ ψ) hs]
 ring
lemma Nb {χ:Aa q} (hχ:χ≠1) (hχ2:χ^2=1)
  {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
  (hq:(4032:ℝ)≤ q+1) (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0) :
  ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 have hQ:(2:ℝ)≤ q+1:=by linarith
 have Vd:(q:ℝ)+1≤((q:ℝ)+1)^4:=le_self_pow₀ (by linarith) (by norm_num)
 have hv:(RS β*χ.LFunction β).re≤0:=by
  rw [Ue,CD hχ hχ2 (by linarith),RZ,St]
  exact mul_nonpos_of_nonpos_of_nonneg (MY hβ hβ1).le
   (MT hχ hχ2 (by linarith) hβ1.le hz).le
 apply RW _ (Ua _)
 apply Gw (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
  (Up hχ).differentiableOn (by positivity)
  (fun s hs=>Dx hχ hs) (by norm_num) hQ
  (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
  (Uq hχ2)
  (by simp [χ.isMultiplicative_zetaMul.map_one])
  (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs=>χ.LSeriesSummable_zetaMul hs))
  (fun s hs=>Gu χ hs) hv
  (by simpa using CD hχ hχ2 (x:=1) RO)
lemma Nc [NeZero r] {χ:Aa q} {ψ:Aa r} (hχ:χ≠1) (hψ:ψ≠1) (hp:AS χ ψ≠1)
  {s:ℂ} (hs:s∈UY 2 (7/4:ℝ)) :
  ‖χ.LFunction s*ψ.LFunction s*(AS χ ψ).LFunction s‖≤
   16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:=by
 have hq0:(0:ℝ)≤ q:=Uv q
 have hr0:(0:ℝ)≤ r:=Uv r
 have hp':=Dx hp hs
 simp at hp'
 calc
  _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):=by
   simp only [RD]
   gcongr
   ·exact Dx hχ hs
   ·exact Dx hψ hs
  _≤_:=by nlinarith [RA hq0 hr0]
lemma Nd [NeZero r] {χ:Aa q} {ψ:Aa r} (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
  (hp:AS ψ χ≠1) {β ε:ℝ}
  (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
  (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤ q+1) (hq1:(2:ℝ)≤ q+1)
  (hz:ψ.LFunction β=0) :
  ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
   ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(AS ψ χ).LFunction 1‖:=by
 let P:=fun s=>ψ.LFunction s*χ.LFunction s*(AS ψ χ).LFunction s
 have hd:Differentiable ℂ P:=
  ((Up hψ).mul
   (Up hχ)).mul
   (Up hp)
 have Vd:((q:ℝ)+1)^2≤((q:ℝ)+1)^4:=
  Sy (by linarith) (by norm_num)
 have hb:∀ s∈UY (2:ℂ) (7/4:ℝ),
   ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:=fun s hs=>Nc hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:=by simpa using CD hψ hψ2 (x:=1) RO
 have hiχ:(χ.LFunction 1).im=0:=by simpa using CD hχ hχ2 (x:=1) RO
 have hip:((AS ψ χ).LFunction 1).im=0:=by
  simpa using CD hp (MW hψ2 hχ2) (x:=1) RO
 have WD:(P 1).im=0:=by simp [P,Uc,hiψ,hiχ,hip]
 have hR:=Gw (P:=P) (a:=Bh ψ χ)
  (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
  hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
  (by nlinarith [Rw Vd (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
  hβ hβ1 hβε (MO hψ2 hχ2)
  (by simp [(Gp ψ χ).map_one])
  (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
   (fun s hs=>MZ ψ χ hs))
  (fun s hs=>Na ψ χ hs) (by simp [P,hz]) WD
 have:=hR.trans (Ua (P 1))
 simpa only [P,RD] using this
lemma Nf (hε:0<ε) (hε1:ε≤1) :
  ∃ c Q₀:ℝ,0< c∧∀ (q:ℕ) [NeZero q] (χ:Aa q),
   χ.IsPrimitive→χ≠1→χ^2=1→Q₀≤(q:ℝ)+1→c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 classical
 let β₀:ℝ:=1-ε/240
 have hβ₀:99/100≤β₀:=by dsimp [β₀]; linarith
 have Yj:β₀<1:=by dsimp [β₀]; linarith
 by_cases hex:∃ r:ℕ,∃ ψ:Aa (r+1),
   ψ.IsPrimitive∧ψ≠1∧ψ^2=1∧∃ β∈Set.Icc β₀ 1,ψ.LFunction β=0
 ·obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,Vg⟩:=hex
  have hβ1:β<1:=lt_of_le_of_ne hβI.2 (by
   intro he
   apply LFunction_apply_one_ne_zero hψ
   simpa [he] using Vg)
  have hβ:99/100≤β:=hβ₀.trans hβI.1
  have hβε:60*(1-β)≤ε/2:=by dsimp [β₀] at hβI; linarith [hβI.1]
  obtain ⟨K,hK,hgrowth⟩:=Mz (by linarith:0<ε/4)
   (by linarith:ε/4≤1/2)
  let D:ℝ:=3*((r:ℝ)+3)
  let U:ℝ:=‖ψ.LFunction 1‖*K*D^(ε/2)
  have hD:0<D:=by dsimp [D]; positivity
  have hU:0<U:=by
   exact Sd (Sd (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)) hK)
    (TI hD _)
  let c:ℝ:=(1-β)/(2*(2-β))/U
  have hc:0< c:=Sx (Sx (by linarith) (by linarith)) hU
  refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
  intro q _ χ hχprim hχ hχ2 hq
  have hq1:(2:ℝ)≤ q+1:=by have:=(So _ _).trans hq; have:(0:ℝ)≤ r:=Uv r; linarith
  have hqr:r+1≠q:=by
   have hr:=(So _ _).trans hq
   intro he
   rw [←he] at hr
   push_cast at hr
   linarith
  have hp:AS ψ χ≠1:=
   MX hψprim hχprim hχ2 hqr
  have hl:=Nd hχ hχ2 hψ hψ2 hp
   (by linarith) hβ1 hβε ((Ss _ _).trans hq) hq1 Vg
  have hb:=hgrowth ((r+1)*q) (AS ψ χ) hp 1 (by simp; linarith)
  have hQ0:0<(q:ℝ)+1:=by positivity
  have he:2*(ε/4)=ε/2:=by ring
  rw [he] at hb
  have WP:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):=by push_cast; nlinarith [Uv (α:=ℝ) q,Uv (α:=ℝ) r]
  have hb':‖(AS ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):=by
   apply hb.trans
   simp only [norm_one]
   calc
    K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2)≤K*(D*((q:ℝ)+1))^(ε/2):=by
     apply Rw _ hK.le
     apply TL (by positivity) _ (by linarith)
     dsimp [D]
     nlinarith
    _=_:=by rw [TH hD.le hQ0.le]; ring
  have Yk:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(AS ψ χ).LFunction 1‖≤
    U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:=by
   calc
    _≤‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):=by gcongr
    _=_:=by dsimp [U]; ring
  have VB:=hl.trans Yk
  have hQp:0<((q:ℝ)+1)^(ε/2):=TI hQ0 _
  have Vu:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):=by rw [←Ty hQ0]; congr 1; ring
  have Yl:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2))≤
    U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by
   calc
    U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2))=
      ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):=by
     rw [RJ c,Vu]
     dsimp [c]
     field_simp
    _≤U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by simpa only [RJ,mul_left_comm,RF] using VB
  exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp Yl)
 ·refine ⟨(1-β₀)/(2*(2-β₀)),4032,Sx (by linarith) (by linarith),?_⟩
  intro q hq χ hχprim hχ hχ2 hqbig
  apply Nb hχ hχ2 hβ₀ Yj
   (by dsimp [β₀]; linarith) hqbig
  intro x hx hz
  apply hex
  cases q with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ q=>exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma Ng {ι:Type*} (S:Finset ι) (f:ι→ℝ)
  (hf:∀ i∈S,0< f i):∃ c:ℝ,0< c∧∀ i∈S,c≤ f i:=by
 classical
 induction S using Finset.induction_on with
 | empty=>exact ⟨1,RO,by simp⟩
 | @insert a S ha ih=>
  obtain ⟨c,hc,hcb⟩:=ih (fun i hi=>hf i (QM hi))
  refine ⟨min c (f a),lt_min hc (hf a (QJ _ _)),?_⟩
  intro i hi
  rcases QF.mp hi with rfl|hi
  ·exact SD _ _
  ·exact (Su _ _).trans (hcb i hi)
lemma Nh (N:ℕ) :
  ∃ c:ℝ,0< c∧∀ (q:ℕ) [NeZero q] (χ:Aa q),
   q≤N→χ≠1→c≤‖χ.LFunction 1‖:=by
 classical
 induction N with
 | zero=>exact ⟨1,RO,fun q _ χ hq _=>(NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih=>
  obtain ⟨c,hc,hcb⟩:=ih
  obtain ⟨d,hd,hdb⟩:=Ng
   ((QR:Finset (Aa (N+1))).filter (·≠1))
   (fun χ=>‖χ.LFunction 1‖) (fun χ hχ=>
    norm_pos_iff.mpr (LFunction_apply_one_ne_zero (SL.mp hχ).2))
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hq hχ
  rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
  ·exact (SD _ _).trans (hdb χ (by simp [hχ]))
  ·exact (Su _ _).trans (hcb q χ hq hχ)
lemma Ni (hε:0<ε) (hε1:ε≤1) :
  ∃ c:ℝ,0< c∧∀ (q:ℕ) [NeZero q] (χ:Aa q),
   χ.IsPrimitive→χ≠1→χ^2=1→c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 obtain ⟨c,Q₀,hc,hcb⟩:=Nf hε hε1
 obtain ⟨d,hd,hdb⟩:=Nh ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp hχ hχ2
 by_cases hq:Q₀≤(q:ℝ)+1
 ·exact (Rx (Su _ _) (TA (by positivity) _)).trans
   (hcb q χ hχp hχ hχ2 hq)
 ·have hqn:q≤⌈Q₀⌉₊:=by
   have:=UK Q₀
   have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):=by linarith
   exact_mod_cast this
  have hp:((q:ℝ)+1)^(-ε)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by have:=Uv (α:=ℝ) q; linarith) (by linarith)
  exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
   ((SD _ _).trans (hdb q χ hqn hχ))
end AY
end OAI
namespace OAI
namespace AY
section
open Complex Filter Topology Set MeasureTheory Finset
lemma Nj {f:ℕ→ℂ} {q:ℕ} {D:ℝ} (hq:0< q) (hD:0≤D)
  (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
  (hb:∀ n,‖f n‖≤D) (N:ℕ):‖∑ n∈range N,f n‖≤ q*D:=by
 induction N using Nat.strong_induction_on with
 | h N ih=>
  by_cases hN:N< q
  ·calc
    _≤∑ n∈range N,‖f n‖:=Se _ _
    _≤∑ _n∈range N,D:=SN (fun n _=>hb n)
    _=N*D:=by simp
    _≤ q*D:=Rx (by exact_mod_cast hN.le) hD
  ·have he:=Nat.add_sub_of_le (not_lt.mp hN)
   rw [←he,sum_range_add,hz,Sw]
   simp_rw [hp]
   exact ih _ (Nat.sub_lt (Si hq (not_lt.mp hN)) hq)
def BT {q:ℕ} (χ:Aa q):ℂ:=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma Er (χ:Aa q) :
  ‖BT χ‖≤1:=by
 rw [BT,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)< q)).mpr
 calc
  _≤∑ n∈range q,‖χ (n:ZMod q)‖:=Se _ _
  _≤∑ _n∈range q,(1:ℝ):=SN (fun n _=>χ.norm_le_one _)
  _=q:=by simp
lemma Nk {χ:Aa q} (hχ:χ≠1) :
 BT χ=0:=by simp [BT,Gg hχ]
lemma Gy (χ:Aa q)
  {t:ℝ} (ht:1≤ t) :
  ‖Ah (AU (fun n=>χ (n:ZMod q))) (BT χ) t‖≤2*q+3:=by
 let c:=BT χ
 have hc:=Er χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:=(Sq _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:=by
  rw [Ta,zST,Tu,RQ]
  dsimp [c,BT]
  have hq:(q:ℂ)≠0:=by exact_mod_cast NeZero.ne q
  field_simp
  ring
 have hr:=Nj (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
  (f:=fun n=>χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)=
   χ (0:ZMod q)-c+∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):=by
  rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Rg ⌊t⌋₊)]
  simp
  ring
 have ht0:0≤ t:=by linarith
 have VF:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:=by
  rw [←Ug,←Uk,TZ,QU,
   abs_of_nonpos (sub_nonpos.mpr (Uw ht0))]
  have:=UC t
  linarith
 have heq:Ah (AU (fun n=>χ (n:ZMod q))) c t=
   (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):=by
  rw [he]
  simp only [Ah,El,Ta,zST,Nat.card_Icc,
   Rs,RQ]
  ring
 rw [heq]
 calc
  _≤‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖:=
   (RX _ _).trans (RB (Sq _ _) RN)
  _≤(q:ℝ)*2+2+1:=by
   gcongr
   ·simpa using hb 0
   ·rw [RD]; exact (RG hc VF (RK _) RT).trans_eq (by ring)
  _=_:=by ring
lemma Nl (χ:Aa q)
  {s:ℂ} (hs:1< s.re) :
  χ.LFunction s=AR (AU (fun n=>χ (n:ZMod q))) (BT χ) s+
   BT χ/(s-1):=by
 rw [Ek (Cv (fun n=>χ.norm_le_one _))
  (by positivity:(0:ℝ)≤2*q+3) (fun t ht=>Gy χ ht.le) hs,
  Sl,Em,←χ.LFunction_eq_LSeries hs]
lemma Gz (hε:0<ε) (hε1:ε≤1/2) :
  ∃ K:ℝ,0<K∧∀ (q:ℕ) [NeZero q] (χ:Aa q),χ≠1→
   ∀ s:ℂ,1-ε/2≤ s.re→‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=Gi hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:AR (AU (fun n=>χ (n:ZMod q))) 0=ᶠ[𝓝 s] χ.LFunction:=by
  filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0< s.re))] with z hz
  exact De hχ hz
 rw [←he.deriv_eq]
 have hb:=h _ 0 (q+1) (Dc _) (Cv (fun n=>χ.norm_le_one _))
  (by simp) (by positivity) (fun t _=>CO hχ t) s hs
 convert hb using 1
 congr 3
 ring
def BO {q:ℕ} (χ:Aa q):ℂ→ℂ:=
 AR (AU (fun n=>χ (n:ZMod q))) (BT χ)
lemma Es (hε:0<ε) (hε1:ε≤1/2) :
  ∃ K:ℝ,1≤K∧∀ (q:ℕ) [NeZero q] (χ:Aa q) (t:ℝ),
   (∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
    ‖BO χ s‖≤K*((q+2)*(|t|+2))^(2*ε))∧
   (χ≠1→∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
    ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):=by
 obtain ⟨K₀,hK₀,h₀⟩:=Dv hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:=Gz hε hε1
 let K:=1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have hp₀:0≤K₀*8^(2*ε):=by positivity
 have hp₁:0≤K₁*4^(2*ε):=by positivity
 have hK:1≤K:=by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤ q:=Uv q
 have ht:0≤|t|:=RH t
 have hp:0≤((q:ℝ)+2)*(|t|+2):=by positivity
 have he:0≤2*ε:=by positivity
 constructor
 ·intro s hs hn
  have hb:=h₀ _ (BT χ) (2*q+3) (Dc _)
   (Cv (fun n=>χ.norm_le_one _)) (Er χ)
   (by positivity) (fun t ht=>Gy χ ht) s (by linarith)
  change ‖BO χ s‖≤_ at hb
  have hb':(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):=by
   nlinarith [RA (show (0:ℝ)≤2*q+4 by positivity) (Sk.mpr hn)]
  calc
   _≤K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):=hb
   _≤K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
    Rw (TL (by positivity) hb' he) hK₀.le
   _=(K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [TH (by norm_num) hp]; ring
   _≤_:=by gcongr; dsimp [K]; linarith
 ·intro hχ s hs hn
  have hb:=h₁ q χ hχ s (by linarith)
  have hb':(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):=by
   nlinarith [RA (show (0:ℝ)≤ q+2 by positivity) (Sk.mpr hn)]
  calc
   _≤K₁*((q+2)*(‖s‖+2))^(2*ε):=hb
   _≤K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
    Rw (TL (by positivity) hb' he) hK₁.le
   _=(K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [TH (by norm_num) hp]; ring
   _≤_:=by gcongr; dsimp [K]; linarith
lemma Et {f:ℂ→ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
  (hb:∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→‖deriv f s‖≤D)
  {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re)
  (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
  ‖f z-f w‖≤D*‖z-w‖:=by
 let S:={s:ℂ | 1≤ s.re}∩UY 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:=(convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _=>hf z) ?_ hS
   ⟨hw,by simp [UZ,dist_zero_right]; linarith⟩
   ⟨hz,by simp [UZ,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1 (by have:=hs.2; simp only [UZ,dist_zero_right] at this; linarith)
end
lemma GA {a D E:ℝ} (ha:0≤ a) (hD:1≤D) (hE:1≤E)
  (h:∀ δ:ℝ,0<δ→δ≤1→1≤(2*D/δ)^3*(a+D*δ)^4*E) :
  1/(256*D^6*E)≤ a:=by
 have hD0:0<D:=by linarith
 have hE0:0<E:=by linarith
 let δ:=1/(256*D^7*E)
 have hδ:0<δ:=by dsimp [δ]; positivity
 have hδ1:δ≤1:=by
  have hp:(1:ℝ)≤D^7:=SE hD
  have hp':(1:ℝ)≤D^7*E:=one_le_mul_of_one_le_of_one_le hp hE
  dsimp [δ]
  apply (div_le_one (by positivity)).mpr
  linarith
 have he:1/(256*D^6*E)=D*δ:=by dsimp [δ]; field_simp
 rw [he]
 by_contra! han
 have hb:a+D*δ≤2*D*δ:=by linarith
 have hh:=h δ hδ hδ1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:=by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:=by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma BF {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|) :
  ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):=by
 have h:=Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp [Ul,Ue,I_re,I_im,Uh,Uc]
 at h
 rw [RP (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [RH t]
lemma Df (χ:Aa q)
  {s:ℂ} (hs:1< s.re) :
  ‖χ.LFunction s‖≤‖BO χ s‖+1/‖s-1‖:=by
 rw [Nl χ hs]
 apply (RX _ _).trans
 dsimp [BO]
 apply RB RN
 rw [norm_div]
 exact Ry (Er χ) (RK _)
lemma Nm {χ:Aa q} (hχ:χ≠1) {s:ℂ} (hs:0< s.re):BO χ s=χ.LFunction s:=by
 rw [BO,Nk hχ,De hχ hs]
lemma Nn {χ:Aa q} (hχ:χ≠1) {t c K P:ℝ} (hc:0< c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
  (hr:∀ ψ:Aa q,∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
   ‖BO ψ s‖≤K*P)
  (hd:∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→‖deriv χ.LFunction s‖≤K*P)
  (hsi:χ^2=1→c/P≤‖χ.LFunction 1‖) :
  min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:=by
 have hK0:0<K:=by linarith
 have hP0:0<P:=by linarith
 have hhc:0<K+K/c:=by positivity
 have hKP:=one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
  simpa using BF (t:=t) (u:=t) (δ:=0) RN RT (by linarith [RH t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):=by norm_num; linarith [RH t]
 by_cases Vn:χ^2=1∧|t|≤ c/(2*K*P^2)
 ·have VA:=Et (Up hχ) hd
   (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
  have Ve:‖(1:ℂ)-(1+I*t)‖=|t|:=by
   simp
  rw [Ve] at VA
  have hdiff':‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤ c/(2*P):=by
   calc
    _≤K*P*|t|:=VA
    _≤K*P*(c/(2*K*P^2)):=Rw Vn.2 (by positivity)
    _=_:=by field_simp
  have VQ:c/(2*P)≤‖χ.LFunction (1+I*t)‖:=by
   have Vp:=RX (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
   rw [Sl] at Vp
   have he:c/P=2*(c/(2*P)):=by ring
   have hsi':=hsi Vn.1
   rw [he] at hsi'
   linarith
  have hP8:P≤P^8:=by simpa using Sy hP (show (1:ℕ)≤8 by norm_num)
  calc
   _≤(c/2)/P^8:=Ry (Su _ _) (by positivity)
   _≤(c/2)/P:=Rz (by positivity) hP0 hP8
   _=c/(2*P):=by ring
   _≤_:=VQ
 ·have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:=by
   apply GA (RK _) hKP
    (one_le_mul_of_one_le_of_one_le (by linarith [Sx hK0 hc]) (SE hP))
   intro δ hδ hδ1
   have hrδ:((1:ℂ)+δ+I*t).re=1+δ:=by simp
   have Wh:((1:ℂ)+δ+2*I*t).re=1+δ:=by simp
   have hnδ:=BF hδ.le hδ1 (t:=t) (u:=t) (by linarith [RH t])
   have WZ:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
     BF hδ.le hδ1 (t:=t) (u:=2*t) (by rw [RR]; norm_num)
   have hL0:‖Us q (1+δ)‖≤2*(K*P)/δ:=by
    have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by simpa using BF hδ.le hδ1 (t:=t) (u:=0) (by simp)
    have Vz:=hr (1:Aa q) (1+δ) (by simp; linarith) hn
    have hp:=Df (1:Aa q)
     (s:=1+δ) (by simp; linarith)
    have Vk:‖(1:ℂ)+δ-1‖=δ:=by simp [TZ,QU,Sb hδ]
    rw [Vk] at hp
    apply (hp.trans (RB Vz RN)).trans
    apply (Sc hδ).mpr
    have hd:=mul_le_of_le_one_right (by positivity) hδ1
    field_simp
    nlinarith
   have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:=by
    have hl:=Et (Up hχ) hd
     (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
    have Vk:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
     rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,TZ,QU,Sb hδ]
    rw [Vk] at hl
    have ht:=RX (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
    rw [Sl] at ht
    linarith
   have hL2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:=by
    by_cases hχ2:χ^2=1
    ·have ht:=SC (fun ht=>Vn ⟨hχ2,ht⟩)
     have ht0:=(by positivity:0< c/(2*K*P^2)).trans ht
     have hp:=Df (χ^2) (s:=1+δ+2*I*t) (by rw [Wh]; linarith)
     have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:=by
      have h:=Uf ((1:ℂ)+δ+2*I*t-1)
      simpa [RR] using h
     have VH:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:=by
      apply (Rz RT (by positivity:0<2*|t|) hn).trans
      apply (Sa (by positivity:0<2*|t|)).mpr
      have ht':=(div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
      rw [div_mul_eq_mul_div]
      apply (Sc hc).mpr
      nlinarith
     have Vz:=hr (χ^2) (1+δ+2*I*t) (by rw [Wh]; linarith) WZ
     have hP2:P≤P^2:=by nlinarith
     have h:=hp.trans (RB Vz VH)
     apply h.trans
     calc
      K*P+K*P^2/c≤K*P^2+K*P^2/c:=RB (Rw hP2 hK0.le) RN
      _=_:=by ring
    ·have Vz:=hr (χ^2) (1+δ+2*I*t) (by rw [Wh]; linarith) WZ
     rw [Nm hχ2 (by rw [Wh]; linarith)] at Vz
     have hP2:P≤P^2:=by nlinarith
     exact Vz.trans (by nlinarith [Rw hP2 hK0.le,Sx hK0 hc])
   have Vh:=χ.norm_LFunction_product_ge_one hδ t
   simp only [RD,Sr] at Vh
   exact Vh.trans (by gcongr)
  calc
   _≤(1/(256*K^6*(K+K/c)))/P^8:=Ry (SD _ _) (by positivity)
   _=1/(256*(K*P)^6*((K+K/c)*P^2)):=by field_simp
   _≤_:=hLo
lemma No (hε:0<ε) (hε1:ε≤1) :
  ∃ c:ℝ,0< c∧∀ (q:ℕ) [NeZero q] (χ:Aa q),
   χ.IsPrimitive→χ≠1→∀ t:ℝ,
    c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:=by
 obtain ⟨K,hK,hgrowth⟩:=Es (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:=Ni (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:=min c₀ 1
 have hc:0< c:=lt_min hc₀ RO
 have hc1:c≤1:=SD _ _
 let d:=min (c/2) (1/(256*K^6*(K+K/c)))
 have hK0:0<K:=by linarith
 have hd:0< d:=by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp hχ t
 let X:ℝ:=((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/8)
 have hX:1≤X:=by dsimp [X]; nlinarith [Uv (α:=ℝ) q,RH t]
 have hX0:0<X:=by linarith
 have hP:1≤P:=TG hX (by positivity)
 have he:2*(ε/16)=ε/8:=by ring
 have hsi:χ^2=1→c/P≤‖χ.LFunction 1‖:=by
  intro hχ2
  have hq:(q:ℝ)+1≤X:=by dsimp [X]; nlinarith [Uv (α:=ℝ) q,RH t]
  calc
   c/P=c*X^(-(ε/8)):=by rw [TE hX0.le]; rfl
   _≤c₀*((q:ℝ)+1)^(-(ε/8)):=by
    apply RG (Su _ _) (TR (by positivity) hq (by linarith))
     (TA hX0.le _) hc₀.le
   _≤_:=hsiegel q χ hχp hχ hχ2
 have hh:=Nn hχ hc hc1 hK hP
  (fun ψ s hs hn=>by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
  (fun s hs hn=>by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
 have hP8:P^8=X^ε:=by
  dsimp [P]
  rw [←TN hX0.le]
  congr 1
  norm_num
 change d/P^8≤_ at hh
 rw [hP8] at hh
 change d*X^(-ε)≤_
 simpa only [TE hX0.le,RY] using hh
lemma GB (χ:Aa q)
  {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (hδ1:δ≤1)
  (hr:∀ ψ:Aa q,∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
   ‖BO ψ s‖≤K*P) :
  δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
 have hKP:1≤K*P:=one_le_mul_of_one_le_of_one_le hK hP
 have Ym:0<K*P:=by linarith
 have hb (ψ:Aa q) (u:ℝ) (hu:|u|≤2*|t|) :
   ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:=by
  have hp:=Df ψ (s:=1+δ+I*u) (by simp; linarith)
  have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:=by simpa using Ua ((1:ℂ)+δ+I*u-1)
  have Vz:=hr ψ (1+δ+I*u) (by simp; linarith) (BF hδ.le hδ1 hu)
  have VH:=Rz RT hδ hn
  apply (hp.trans (RB Vz VH)).trans
  apply (Sc hδ).mpr
  have hd:=mul_le_of_le_one_right Ym.le hδ1
  have he:(K*P+1/δ)*δ=K*P*δ+1:=by field_simp
  rw [he]
  nlinarith
 have h0:‖Us q (1+δ)‖≤2*K*P/δ:=by simpa using hb (1:Aa q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:=by
  simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [RR]; norm_num)
 have hh:=χ.norm_LFunction_product_ge_one hδ t
 simp only [RD,Sr] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):=hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:=by convert hu using 1<;>ring
 have hv:=le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (Sa (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:=by ring
 rw [he] at hv
 simpa only [RL] using (Sc hδ).mp hv
lemma Np {χ:Aa q} (hχ:χ≠1) {t c K P δ:ℝ} (hc:0< c) (hK:1≤K) (hP:1≤P)
  (hδ:0≤δ) (hδ1:δ≤1)
  (hr:∀ ψ:Aa q,∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
   ‖BO ψ s‖≤K*P)
  (hd:∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→‖deriv χ.LFunction s‖≤K*P)
  (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
  (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:=by
 have hK0:0<K:=by linarith
 have hP0:0<P:=by linarith
 by_cases hnear:δ≤ c/(2*K*P^2)
 ·have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
   simpa using BF (t:=t) (u:=t) (δ:=0) RN RT (by linarith [RH t])
  have hnδ:=BF hδ hδ1 (t:=t) (u:=t) (by linarith [RH t])
  have VY:=Et (Up hχ) hd
   (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
  have Ve:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
   rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,TZ,QU,RP hδ]
  rw [Ve] at VY
  have hdb:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤ c/(2*P):=by
   apply VY.trans
   calc
    K*P*δ≤K*P*(c/(2*K*P^2)):=Rw hnear (by positivity)
    _=_:=by field_simp
  have Vp:=RX (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
  rw [Sl] at Vp
  have hva:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
   have he:c/P=2*(c/(2*P)):=by ring
   rw [he] at hl
   linarith
  apply RW ?_ hva
  rw [div_div]
  apply Rz hc.le (by positivity)
  have hP3:P≤P^3:=by simpa using Sy hP (show (1:ℕ)≤3 by norm_num)
  have hK2:1≤K^2:=SE hK
  nlinarith [Rw hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 ·have hδ0:0<δ:=(by positivity:0< c/(2*K*P^2)).trans (SC hnear)
  apply RW ?_ (GB χ hK hP hδ0 hδ1 hr)
  calc
   (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
   _≤δ/(2*K*P):=Ry (le_of_not_ge hnear) (by positivity)
lemma Nq (hε:0<ε) (hε1:ε≤1) :
  ∃ c:ℝ,0< c∧∀ (q:ℕ) [NeZero q] (χ:Aa q),
   χ.IsPrimitive→χ≠1→∀ σ t:ℝ,1≤σ→σ≤2→
    c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=Es (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=No (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:=((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤X:=by dsimp [X]; nlinarith [Uv (α:=ℝ) q,RH t]
 have hX0:0<X:=by linarith
 have hP:1≤P:=TG hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have hl':c/P≤‖χ.LFunction (1+I*t)‖:=by
  have hh:=hl q χ hχp hχ t
  change c*X^(-(ε/3))≤_ at hh
  change c/X^(ε/3)≤_
  simpa only [TE hX0.le,RY] using hh
 have hb:=Np hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
  (fun ψ s hs hn=>by simpa only [he] using (hg q ψ t).1 s hs hn)
  (fun s hs hn=>by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:=by dsimp [P]; rw [←TN hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [TE hX0.le,RY] using hb
end AY
end OAI
namespace OAI
namespace AY
open Complex Filter Topology
lemma GC (hε:0<ε) (hε1:ε≤1/2) :
  ∃ K:ℝ,1≤K∧∀ s:ℂ,1-ε/2≤ s.re→
   ‖AE s‖≤K*(‖s‖+2)^(2*ε)∧
   ‖deriv AE s‖≤K*(‖s‖+2)^(2*ε):=by
 obtain ⟨K₀,hK₀,h₀⟩:=Dv hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:=Gi hε hε1
 let K:=1+(K₀+K₁)*2^(2*ε)
 have hK:1≤K:=by dsimp [K]; linarith [show 0<(K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:=h₀ _ 1 1 (Dc _) (Cv (by simp))
  (by simp) RT (fun t ht=>Dd ht) s (by linarith)
 have hb₁:=h₁ _ 1 1 (Dc _) (Cv (by simp))
  (by simp) RT (fun t ht=>Dd ht) s hs
 norm_num only [one_add_one_eq_two] at hb₀ hb₁
 rw [TH (by norm_num) (by positivity)] at hb₀ hb₁
 constructor
 ·apply hb₀.trans
  have hc:K₀*2^(2*ε)≤K:=by dsimp [K]; nlinarith [TI (by norm_num:(0:ℝ)<2) (2*ε)]
  calc
   _=(K₀*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
   _≤_:=Rx hc (by positivity)
 ·apply hb₁.trans
  have hc:K₁*2^(2*ε)≤K:=by dsimp [K]; nlinarith [TI (by norm_num:(0:ℝ)<2) (2*ε)]
  calc
   _=(K₁*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
   _≤_:=Rx hc (by positivity)
lemma Nr (hs:0< s.re) (hs1:s≠1) :
  deriv RS s=deriv AE s-1/(s-1)^2:=by
 have he:RS=ᶠ[𝓝 s] fun z=>AE z+1/(z-1):=by
  filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
   eventually_ne_nhds hs1] with z hz hz1
  rw [En hz hz1,Sl]
 rw [he.deriv_eq]
 have hd:=(hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:=(Dw hs).hasDerivAt.add hd
 simpa only [Pi.add_def,Pi.div_def,id_eq,Sf,RL,zero_sub,neg_div,sub_eq_add_neg,Sw] using hh.deriv
lemma GD {f:ℂ→ℂ} {t D:ℝ} (hf:∀ s:ℂ,1≤ s.re→s.im=t→DifferentiableAt ℂ f s)
  (hb:∀ s:ℂ,1≤ s.re→s.im=t→‖s‖+2≤4*(|t|+2)→‖deriv f s‖≤D)
  {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re) (hzt:z.im=t) (hwt:w.im=t)
  (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
  ‖f z-f w‖≤D*‖z-w‖:=by
 let S:=({s:ℂ | 1≤ s.re}∩{s:ℂ | s.im=t})∩UY 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:=convex_hyperplane (.mk Uh Complex.smul_im) t
 have hS:Convex ℝ S:=((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz=>hf z hz.1.1 hz.1.2) ?_ hS
  ⟨⟨hw,hwt⟩,by simp [UZ,dist_zero_right]; linarith⟩
  ⟨⟨hz,hzt⟩,by simp [UZ,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:=hs.2; simp only [UZ,dist_zero_right] at this; linarith)
lemma GF (hε:0<ε) (hε1:ε≤1/2) :
  ∃ K:ℝ,1≤K∧∀ t:ℝ,1≤|t|→
   (∀ ψ:Aa 1,∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
    ‖BO ψ s‖≤K*(|t|+2)^(2*ε))∧
   (∀ s:ℂ,1≤ s.re→s.im=t→‖s‖+2≤4*(|t|+2)→
    ‖deriv RS s‖≤K*(|t|+2)^(2*ε)):=by
 obtain ⟨K₀,hK₀,h₀⟩:=Es hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:=GC hε hε1
 let K:=K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have hK₀':0<K₀:=by linarith
 have hK₁':0<K₁:=by linarith
 have hK:1≤K:=by dsimp [K]; linarith [show 0<K₀*3^(2*ε) by positivity,show 0<K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1≤(|t|+2)^(2*ε):=TG (by linarith [RH t]) (by positivity)
 constructor
 ·intro ψ s hs hn
  have hb:=(h₀ 1 ψ t).1 s hs hn
  norm_num only [UA,show (1:ℝ)+2=3 by norm_num] at hb
  rw [TH (by norm_num) (by positivity)] at hb
  apply hb.trans
  have hc:K₀*3^(2*ε)≤K:=by dsimp [K]; linarith [show 0<K₁*4^(2*ε) by positivity]
  convert Rx hc (by positivity:0≤(|t|+2)^(2*ε)) using 1
  ring
 ·intro s hs him hn
  have hs1:s≠1:=by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
  have hd:=(h₁ s (by linarith)).2
  have Vk:1≤‖s-1‖:=by
   have h:=Uf (s-1)
   simp only [Complex.sub_im,Complex.one_im,St,him] at h
   exact ht.trans h
  have VH:‖(1:ℂ)/(s-1)^2‖≤1:=by
   simp only [norm_div,norm_one,Sr]
   exact div_le_one_of_le₀ (SE Vk) (by positivity)
  rw [Nr (by linarith) hs1]
  apply (Sq _ _).trans
  have Ve:=TL (by positivity:0≤‖s‖+2) hn (by positivity:0≤2*ε)
  rw [TH (by norm_num) (by positivity)] at Ve
  have hc:K₁*4^(2*ε)+1≤K:=by dsimp [K]; linarith [show 0<K₀*3^(2*ε) by positivity]
  calc
   _≤K₁*(‖s‖+2)^(2*ε)+1:=RB hd VH
   _≤(K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):=by nlinarith
   _=(K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):=by ring
   _≤_:=Rx hc (by positivity)
lemma Ns (ht:1≤|t|) (hK:1≤K) (hP:1≤P)
  (hr:∀ ψ:Aa 1,∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
   ‖BO ψ s‖≤K*P)
  (hd:∀ s:ℂ,1≤ s.re→s.im=t→‖s‖+2≤4*(|t|+2)→‖deriv RS s‖≤K*P) :
  (1/(512*K^7))/P^7≤‖RS (1+I*t)‖:=by
 have hK0:0<K:=by linarith
 have hP0:0<P:=by linarith
 have hKP:=one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P))≤‖RS (1+I*t)‖:=by
  apply GA (RK _) hKP (by linarith)
  intro δ hδ hδ1
  have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
   simpa using BF (t:=t) (u:=t) (δ:=0) RN RT (by linarith [RH t])
  have hnδ:=BF hδ.le hδ1 (t:=t) (u:=t) (by linarith [RH t])
  have hL0:‖Us 1 (1+δ)‖≤2*(K*P)/δ:=by
   have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by simpa using BF hδ.le hδ1 (t:=t) (u:=0) (by simp)
   have Vz:=hr 1 (1+δ) (by simp; linarith) hn
   have hp:=Df (1:Aa 1)
    (s:=1+δ) (by simp; linarith)
   have Vk:‖(1:ℂ)+δ-1‖=δ:=by simp [TZ,QU,Sb hδ]
   rw [Vk] at hp
   apply (hp.trans (RB Vz RN)).trans
   apply (Sc hδ).mpr
   have hd:=mul_le_of_le_one_right (by positivity:0≤K*P) hδ1
   field_simp
   nlinarith
  have hL1:‖RS (1+δ+I*t)‖≤‖RS (1+I*t)‖+(K*P)*δ:=by
   have hf (s:ℂ) (_hs:1≤ s.re) (him:s.im=t):DifferentiableAt ℂ RS s:=by
    apply differentiableAt_riemannZeta
    intro hs
    simp [hs] at him
    rw [←him] at ht
    norm_num at ht
   have hl:=GD hf hd (z:=1+δ+I*t) (w:=1+I*t)
    (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
   have Vk:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,TZ,QU,Sb hδ]
   rw [Vk] at hl
   have hh:=RX (RS (1+δ+I*t)-RS (1+I*t)) (RS (1+I*t))
   rw [Sl] at hh
   linarith
  have hL2:‖RS (1+δ+2*I*t)‖≤2*K*P:=by
   have hn:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
     BF hδ.le hδ1 (t:=t) (u:=2*t) (by rw [RR]; norm_num)
   have hp:=Df (1:Aa 1)
    (s:=1+δ+2*I*t) (by simp; linarith)
   rw [Ut] at hp
   have Vz:=hr 1 (1+δ+2*I*t) (by simp; linarith) hn
   have Vk:1≤‖(1:ℂ)+δ+2*I*t-1‖:=by
    have hb:=Uf ((1:ℂ)+δ+2*I*t-1)
    simp [RR] at hb
    linarith
   have VH:=div_le_one_of_le₀ Vk (RK _)
   linarith
  have Vh:=(1:Aa 1).norm_LFunction_product_ge_one hδ t
  simp [Ut,RD,Sr] at Vh
  have hL0':‖RS (1+δ)‖≤2*(K*P)/δ:=by simpa only [Us,Ut] using hL0
  exact Vh.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma Nt (hε:0<ε) (hε1:ε≤1) :
  ∃ c:ℝ,0< c∧∀ t:ℝ,1≤|t|→
   c*(|t|+2)^(-ε)≤‖RS (1+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=GF (by linarith:0<ε/14) (by linarith:ε/14≤1/2)
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:=(|t|+2)^(ε/7)
 have hP:1≤P:=TG (by linarith [RH t]) (by positivity)
 have he:2*(ε/14)=ε/7:=by ring
 have hh:=Ns ht hK hP
  (fun ψ s hs hn=>by simpa only [he] using (hg t ht).1 ψ s hs hn)
  (fun s hs him hn=>by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:=by
  dsimp [P]
  rw [←TN (by positivity:0≤|t|+2)]
  congr 1
  norm_num
 rw [hP7] at hh
 simpa only [TE (by positivity:0≤|t|+2),RY] using hh
lemma Nu {t c K P δ:ℝ} (ht:1≤|t|) (hc:0< c) (hK:1≤K) (hP:1≤P)
  (hδ:0≤δ) (hδ1:δ≤1)
  (hr:∀ ψ:Aa 1,∀ s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
   ‖BO ψ s‖≤K*P)
  (hd:∀ s:ℂ,1≤ s.re→s.im=t→‖s‖+2≤4*(|t|+2)→‖deriv RS s‖≤K*P)
  (hl:c/P≤‖RS (1+I*t)‖) :
  (c/(4*K^2))/P^3≤‖RS (1+δ+I*t)‖:=by
 have hK0:0<K:=by linarith
 have hP0:0<P:=by linarith
 by_cases hnear:δ≤ c/(2*K*P^2)
 ·have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
   simpa using BF (t:=t) (u:=t) (δ:=0) RN RT (by linarith [RH t])
  have hnδ:=BF hδ hδ1 (t:=t) (u:=t) (by linarith [RH t])
  have hf (s:ℂ) (_hs:1≤ s.re) (him:s.im=t):DifferentiableAt ℂ RS s:=by
   apply differentiableAt_riemannZeta
   intro hs
   simp [hs] at him
   rw [←him] at ht
   norm_num at ht
  have VY:=GD hf hd
   (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
  have Ve:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
   rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,TZ,QU,RP hδ]
  rw [Ve] at VY
  have hdb:‖RS (1+I*t)-RS (1+δ+I*t)‖≤ c/(2*P):=by
   apply VY.trans
   calc
    K*P*δ≤K*P*(c/(2*K*P^2)):=Rw hnear (by positivity)
    _=_:=by field_simp
  have Vp:=RX (RS (1+I*t)-RS (1+δ+I*t)) (RS (1+δ+I*t))
  rw [Sl] at Vp
  have hva:c/(2*P)≤‖RS (1+δ+I*t)‖:=by
   have he:c/P=2*(c/(2*P)):=by ring
   rw [he] at hl
   linarith
  apply RW ?_ hva
  rw [div_div]
  apply Rz hc.le (by positivity)
  have hP3:P≤P^3:=by simpa using Sy hP (show (1:ℕ)≤3 by norm_num)
  have hK2:1≤K^2:=SE hK
  nlinarith [Rw hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 ·have hδ0:0<δ:=(by positivity:0< c/(2*K*P^2)).trans (SC hnear)
  have Xa:=GB (1:Aa 1) hK hP hδ0 hδ1 hr
  rw [Ut] at Xa
  apply RW ?_ Xa
  calc
   (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
   _≤δ/(2*K*P):=Ry (le_of_not_ge hnear) (by positivity)
lemma Nv (hε:0<ε) (hε1:ε≤1) :
  ∃ c:ℝ,0< c∧∀ σ t:ℝ,1≤σ→σ≤2→1≤|t|→
   c*(|t|+2)^(-ε)≤‖RS (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=GF (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=Nt (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ hσ2 ht
 let X:ℝ:=(|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤X:=by dsimp [X]; linarith [RH t]
 have hX0:0<X:=by linarith
 have hP:1≤P:=TG hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have hl':c/P≤‖RS (1+I*t)‖:=by
  have hh:=hl t ht
  change c*X^(-(ε/3))≤_ at hh
  change c/X^(ε/3)≤_
  simpa only [TE hX0.le,RY] using hh
 have hb:=Nu ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
  (fun ψ s hs hn=>by simpa only [he] using (hg t ht).1 ψ s hs hn)
  (fun s hs him hn=>by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:=by dsimp [P]; rw [←TN hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [TE hX0.le,RY] using hb
lemma Nw (hs:0< s.re) :
  deriv (Aj (1:Aa 1)) s=AE s+(s-1)*deriv AE s:=by
 have he:Aj (1:Aa 1)=ᶠ[𝓝 s] (fun z=>(z-1)*AE z+1):=by
  filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
  simpa only [Aj,ite_true] using Gj hz
 have hh:=(((hasDerivAt_id s).sub_const 1).mul (Dw hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,RL,Pi.mul_apply] using hh.deriv
lemma Nx (hε:0<ε) (hε1:ε≤1) :
  ∃ K:ℝ,0<K∧∀ s:ℂ,1-ε/4≤ s.re→
   ‖deriv (Aj (1:Aa 1)) s‖≤K*(‖s‖+2)*(‖s‖+2)^ε:=by
 obtain ⟨K,hK,hb⟩:=GC (by linarith:0<ε/2) (by linarith:ε/2≤1/2)
 have hK0:0<K:=by linarith
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:=hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [Nw (by linarith)]
 have hn:‖s-1‖≤‖s‖+1:=by simpa using Sq s 1
 calc
  _≤‖AE s‖+‖s-1‖*‖deriv AE s‖:=by
   apply (RX _ _).trans_eq
   rw [RD]
  _≤K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):=by gcongr
  _=_:=by ring
lemma Ny (hε:0<ε) (hε1:ε≤1) :
  ∃ c:ℝ,0< c∧∀ σ t:ℝ,1≤σ→σ≤2→
   c*(|t|+2)/((|t|+2)^ε)≤‖Aj (1:Aa 1) (σ+I*t)‖:=by
 obtain ⟨c₀,hc₀,hl⟩:=Nv hε hε1
 let F:=Aj (1:Aa 1)
 let S:Set ℂ:=(fun p:ℝ×ℝ=>(p.1:ℂ)+I*p.2) '' (Set.Icc 1 2×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:=(isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have Vs (z:ℂ):z∈S↔1≤ z.re∧z.re≤2∧|z.im|≤1:=by
  constructor
  ·rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
   simpa [Sp,and_assoc] using And.intro hu hv
  ·rintro ⟨h₁,h₂,h₃⟩
   refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,Sp.mp h₃⟩,?_⟩
   simpa only [RF] using Complex.re_add_im z
 have hc:ContinuousOn (fun z=>(F z)⁻¹) S:=by
  intro z hz
  exact (((Eg 1).continuous.continuousAt).inv₀
   (Eh 1 ((Vs z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn hc
 let D:=max M 1
 have hD:0<D:=Si RO (So _ _)
 let c:=min (c₀/3) (1/(3*D))
 have hc:0< c:=by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ hσ2
 let z:ℂ:=(σ:ℂ)+I*t
 have hz:1≤ z.re:=by simpa [z] using hσ
 have hT:1≤|t|+2:=by linarith [RH t]
 have hP:1≤(|t|+2)^ε:=TG hT hε.le
 by_cases ht:1≤|t|
 ·have hz1:z≠1:=by intro hh; have hi:=RI Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
  have he:F z=(z-1)*RS z:=by
   simp [F,Aj,Ur,UX hz1,Us,Ut]
  have Ve:(|t|+2)/3≤‖z-1‖:=by
   have hi:=Uf (z-1)
   simp [z] at hi
   linarith
  have VB:=hl σ t hσ hσ2 ht
  rw [TE (by positivity:0≤|t|+2),←RY] at VB
  change c*(|t|+2)/(|t|+2)^ε≤‖F z‖
  rw [he,RD]
  calc
   _≤(c₀/3)*(|t|+2)/(|t|+2)^ε:=Ry
    (Rx (Su _ _) (by positivity)) (by positivity)
   _=((|t|+2)/3)*(c₀/(|t|+2)^ε):=by ring
   _≤_:=RG Ve VB (by positivity) (RK _)
 ·have ht1:|t|≤1:=le_of_not_ge ht
  have hzS:z∈S:=(Vs z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
  have hb:=(hM z hzS).trans (Ss M 1)
  have hn:0<‖F z‖:=norm_pos_iff.mpr (Eh 1 hz)
  rw [norm_inv,inv_eq_one_div] at hb
  have VB:1/D≤‖F z‖:=by
   apply (Sa hD).mpr
   have hh:=(Sa hn).mp hb
   nlinarith
  apply RW ?_ VB
  calc
   _≤ c*(|t|+2):=div_le_self (by positivity) hP
   _≤(1/(3*D))*3:=RG (SD _ _) (by linarith) (by positivity) (by positivity)
   _=1/D:=by ring
end AY
end OAI
namespace OAI
namespace AY
open Complex Filter Topology
def Au (f:ℂ→ℂ) (s:ℂ):ℂ:=(-deriv f s/f s)/(s*(s+1))
lemma GG {z w:ℂ} {r:ℝ} (hz:1≤ z.re) (hr:r≤1/4)
  (hw:w∈UY z r) :
  w≠0∧w+1≠0∧(|z.im|+2)^2≤16*‖w‖*‖w+1‖:=by
 have hd:‖w-z‖≤ r:=by simpa only [UZ,dist_eq_norm] using hw
 have hre:=Ua (z-w)
 rw [Ud,norm_sub_rev] at hre
 have WF:3/4≤ w.re:=by linarith
 have hw0:w≠0:=by intro h; simp [h] at WF; norm_num at WF
 have hw1:w+1≠0:=by
  intro h
  have:=RI Complex.re h
  simp at this
  linarith
 have hna:=WF.trans (Ua w)
 have hnb:3/4≤‖w+1‖:=by
  have h:=Ua (w+1)
  simp [Ul] at h
  linarith
 have ha:|z.im|≤‖w‖+r:=by
  have ht:=RX (z-w) w
  rw [Sl,norm_sub_rev] at ht
  linarith [Uf z]
 have hb:|z.im|≤‖w+1‖+r:=by
  have ht:=RX (z-w) (w+1)
  rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
  have hi:=Uf (z+1)
  simp [Uh] at hi
  linarith
 have ha':|z.im|+2≤4*‖w‖:=by linarith
 have hb':|z.im|+2≤4*‖w+1‖:=by linarith
 refine ⟨hw0,hw1,?_⟩
 have hp:=RG ha' hb' (by positivity:0≤|z.im|+2) (by positivity:0≤4*‖w‖)
 nlinarith
lemma Nz {f:ℂ→ℂ} {z:ℂ} {r m M:ℝ} (hr:0< r) (hr1:r≤1/4) (hm:0< m) (hM:0≤M) (hz:1≤ z.re)
  (hf:∀ w∈UY z r,AnalyticAt ℂ f w)
  (hb:∀ w∈UY z r,‖deriv f w‖≤M)
  (hl:m≤‖f z‖) (hMr:M*r≤ m/2) :
  (∀ w∈UY z r,f w≠0)∧
   DiffContOnCl ℂ (Au f) (ball z r)∧
   ∀ w∈UY z r,‖Au f w‖≤(32*M/m)/(|z.im|+2)^2:=by
 have Vs:z∈UY z r:=Metric.mem_closedBall_self hr.le
 have hlo (w:ℂ) (hw:w∈UY z r):m/2≤‖f w‖:=by
  have hd:=Convex.norm_image_sub_le_of_norm_deriv_le
   (fun w hw=>(hf w hw).differentiableAt) hb (convex_closedBall z r) hw Vs
  have VI:‖z-w‖≤ r:=by simpa only [UZ,dist_eq_norm,norm_sub_rev] using hw
  have hd':=hd.trans (Rw VI hM)
  have ht:=RX (f z-f w) (f w)
  rw [Sl] at ht
  linarith
 have hne (w:ℂ) (hw:w∈UY z r):f w≠0:=by exact norm_pos_iff.mp ((by positivity:0< m/2).trans_le (hlo w hw))
 refine ⟨hne,?_,?_⟩
 ·apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ hr.ne']
  intro w hw
  obtain ⟨hw0,hw1,_⟩:=GG hz hr1 hw
  exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 ·intro w hw
  obtain ⟨hw0,hw1,Vk⟩:=GG hz hr1 hw
  have Ve:0<‖w‖*‖w+1‖:=Sd (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
  have hb₀:‖deriv f w‖/‖f w‖≤2*M/m:=by
   apply (div_le_div₀ hM (hb w hw) (by positivity:0< m/2) (hlo w hw)).trans_eq
   ring
  have hb₁:1/(‖w‖*‖w+1‖)≤16/(|z.im|+2)^2:=by
   apply (div_le_div_iff₀ Ve (by positivity)).mpr
   nlinarith
  simp only [Au,norm_div,norm_neg,RD]
  calc
   _=(‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):=by ring
   _≤(2*M/m)*(16/(|z.im|+2)^2):=RG hb₀ hb₁ (by positivity) (by positivity)
   _=_:=by ring
lemma NA {f:ℂ→ℂ} {z:ℂ} {r m M:ℝ} (n:ℕ) (hr:0< r) (hr1:r≤1/4) (hm:0< m) (hM:0≤M) (hz:1≤ z.re)
  (hf:∀ w∈UY z r,AnalyticAt ℂ f w)
  (hb:∀ w∈UY z r,‖deriv f w‖≤M)
  (hl:m≤‖f z‖) (hMr:M*r≤ m/2) :
  ‖iteratedDeriv n (Au f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:=by
 have hh:=Nz hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
  (fun w hw=>hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma GH {f:ℂ→ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
  (hP:1≤P) (hW:0<W) (hc:0< c) (hK:0<K) (hd:0< d)
  (hd1:d≤1/4) (hKd:K*d≤ c/2) (hz:1≤ z.re)
  (hf:∀ w∈UY z (d/P^2),AnalyticAt ℂ f w)
  (hb:∀ w∈UY z (d/P^2),‖deriv f w‖≤K*W*P)
  (hl:c*W/P≤‖f z‖) :
  ‖iteratedDeriv n (Au f) z‖≤
   ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:=by
 have hP0:0<P:=by linarith
 have hr1:d/P^2≤1/4:=by
  apply (div_le_self hd.le (SE hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2)≤(c*W/P)/2:=by
  calc
   _=(K*d)*W/P:=by field_simp
   _≤(c/2)*W/P:=Ry (Rx hKd hW.le) hP0.le
   _=_:=by ring
 have hh:=NA n (by positivity:0< d/P^2) hr1
  (by positivity:0< c*W/P) (by positivity:0≤K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,Sv,Sj]
 field_simp
lemma GI {σ t d P η:ℝ} (hσ:1≤σ) (hσ2:σ≤2)
  (hP:1≤P) (hd:0≤ d) (hd1:d≤1/4) (hdη:d≤η/4)
  {w:ℂ} (hw:w∈UY ((σ:ℂ)+I*t) (d/P^2)) :
  1-η/4≤ w.re∧‖w‖+2≤3*(|t|+2):=by
 have hr:d/P^2≤ d:=div_le_self hd (SE hP)
 have VI:‖w-((σ:ℂ)+I*t)‖≤ d/P^2:=by simpa only [UZ,dist_eq_norm] using hw
 have hre:=Ua (((σ:ℂ)+I*t)-w)
 simp [Ud,Ul,Ue,I_re,I_im,norm_sub_rev]
 at hre
 have Ve:=RX (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [Sl] at Ve
 have hnz:=Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp [Ul,Uh,Ue,Uc,I_re,I_im,RP (by linarith:0≤σ)]
 at hnz
 constructor<;>linarith [RH t]
lemma NB (n:ℕ) :
  ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Aa q),
   χ.IsPrimitive→χ≠1→∀ σ t:ℝ,1≤σ→σ≤2→
    ‖iteratedDeriv n (Au χ.LFunction) (σ+I*t)‖≤
     D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have hε:0<ε:=by dsimp [ε]; positivity
 have hε1:ε≤1:=by
  dsimp [ε]
  apply (div_le_one (by positivity:0<4*((n+1:ℕ):ℝ))).mpr
  have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (Nat.succ_pos n)
  linarith
 obtain ⟨c,hc,hl⟩:=Nq hε hε1
 obtain ⟨K₀,hK₀,hb⟩:=Gz (by linarith:0<ε/2) (by linarith:ε/2≤1/2)
 let K:=K₀*3^ε
 have hK:0<K:=by dsimp [K]; positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0< d:=by dsimp [d]; positivity
 have hd1:d≤1/4:=(Su _ _).trans (Su _ _)
 have hdε:d≤ε/4:=(Su _ _).trans (SD _ _)
 have hKd:K*d≤ c/2:=by
  have h:=SD (min (1/4) (ε/4)) (c/(2*K))
  change d≤ c/(2*K) at h
  have hh:=Rw h hK.le
  have he:K*(c/(2*K))=c/2:=by field_simp
  rwa [he] at hh
 let D:=(n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0<D:=by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:=((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤X:=by dsimp [X]; nlinarith [Uv (α:=ℝ) q,RH t]
 have hX0:0<X:=by linarith
 have hP:1≤P:=TG hX hε.le
 have VB:c*1/P≤‖χ.LFunction (σ+I*t)‖:=by
  have h:=hl q χ hχp hχ σ t hσ hσ2
  change c*X^(-ε)≤_ at h
  simpa only [RU,TE hX0.le,RY] using h
 have Vi:∀ w∈UY ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤K*1*P:=by
  intro w hw
  obtain ⟨hre,Ve⟩:=GI hσ hσ2 hP hd.le hd1 hdε hw
  have h:=hb q χ hχ w (by linarith)
  rw [show 2*(ε/2)=ε by ring] at h
  have hn:((q:ℝ)+2)*(‖w‖+2)≤3*X:=by
   dsimp [X]
   nlinarith [RA (show (0:ℝ)≤ q+2 by positivity) (Sk.mpr Ve)]
  calc
   _≤K₀*((q+2)*(‖w‖+2))^ε:=h
   _≤K₀*(3*X)^ε:=Rw (TL (by positivity) hn hε.le) hK₀.le
   _=K*1*P:=by rw [TH (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:=GH n hP RO hc hK hd hd1 hKd (by simpa using hσ)
  (fun w _=>(Up hχ).analyticAt w) Vi VB
 have he:ε*(2*n+2:ℕ)=1/2:=by
  dsimp [ε]
  push_cast
  field_simp
  ring
 have Vd:P^(2*n+2)=X^(1/2:ℝ):=by
  dsimp [P]
  rw [←TN hX0.le,he]
 simp [Uh,Uc,I_re,I_im]
 at hh
 change ‖iteratedDeriv n (Au χ.LFunction) (σ+I*t)‖≤D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [Vd] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [TH (by positivity) (by positivity),TE (by positivity:0≤|t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
  rw [←Ty (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
  norm_num
 field_simp
 rw [←ht]
end AY
end OAI
namespace OAI
namespace AY
open Complex Real Set MeasureTheory Filter Topology
def AF:ℝ→ℂ:=(Ioc 0 1).indicator (fun t=>1-(t:ℂ))
lemma Dz (hs:0< s.re) :
  HasMellin AF s (1/(s*(s+1))):=by
 have h₀:=hasMellin_one_Ioc hs
 have h₁:=hasMellin_cpow_Ioc 1 (by simp; linarith:0< s.re+(1:ℂ).re)
 have hh:=hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ=>(Ioc 0 1).indicator (fun _:ℝ=>(1:ℂ)) t-
   (Ioc 0 1).indicator (fun t:ℝ=>(t:ℂ)^(1:ℂ)) t)=AF:=by
  ext t
  by_cases ht:t∈Ioc (0:ℝ) 1<;>simp [AF,ht]
 rw [he] at hh
 have hs0:s≠0:=by intro h; simp [h] at hs
 have hs1:s+1≠0:=by intro h; have:=RI Complex.re h; simp at this; linarith
 have Yn:1/s-1/(s+1)=1/(s*(s+1)):=by field_simp; ring
 rwa [Yn] at hh
lemma GJ (hx:0< x):AF x=(max (1-x) 0:ℝ):=by
 by_cases hx1:x≤1
 ·simp [AF,Set.mem_Ioc,hx,hx1]
 ·simp [AF,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma Eu (hx:0< x):ContinuousAt AF x:=by
 have he:AF=ᶠ[𝓝 x] (fun x:ℝ=>((max (1-x) 0:ℝ):ℂ)):=by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact GJ hy
 exact (show ContinuousAt (fun x:ℝ=>((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma NC (hs:1≤ s.re) :
  ‖1/(s*(s+1))‖≤2/(1+s.im^2):=by
 have ha:=hs.trans (Ua s)
 have hb:1≤‖s+1‖:=by have h:=Ua (s+1); simp at h; linarith
 have hai:=Uf s
 have hbi:|s.im|≤‖s+1‖:=by simpa using Uf (s+1)
 have hp:=one_le_mul_of_one_le_of_one_le ha hb
 have hpi:s.im^2≤‖s‖*‖s+1‖:=by simpa only [←sq,sq_abs] using RG hai hbi (RH _) (RK _)
 rw [norm_div,norm_one,RD]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma Ev (hσ:1≤σ) :
  VerticalIntegrable (fun s:ℂ=>1/(s*(s+1))) σ:=by
 have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:=by
  intro h
  have:=RI Complex.re h
  simp at this
  linarith
 have Yo (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:=by
  intro h
  have:=RI Complex.re h
  simp at this
  linarith
 have hm:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=by
  apply Continuous.div continuous_const (by fun_prop)
  intro t
  exact mul_ne_zero (hne t) (Yo t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:=NC (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [Uh,ofReal_im,Uc,I_re,RZ,
  Ub,I_im,RU,add_zero,Sw,RY] using hb
lemma ND (hσ:1≤σ) (hx:0< x) :
  mellinInv σ (fun s:ℂ=>1/(s*(s+1))) x=AF x:=by
 have hσ0:(0:ℝ)<σ:=by linarith
 have hm (t:ℝ):mellin AF (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)):=
  (Dz (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin AF) σ:=by
  unfold VerticalIntegrable
  simp_rw [hm]
  exact Ev hσ
 rw [←mellinInv_mellin_eq σ AF hx (Dz (by simpa using hσ0)).1 hF
  (Eu hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma NE (n:ℕ) :
  ∃ D:ℝ,0<D∧∀ σ t:ℝ,1≤σ→σ≤2→
    ‖iteratedDeriv n (Au (Aj (1:Aa 1))) (σ+I*t)‖≤
     D*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have hε:0<ε:=by dsimp [ε]; positivity
 have hε1:ε≤1:=by
  dsimp [ε]
  apply (div_le_one (by positivity:0<4*((n+1:ℕ):ℝ))).mpr
  have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (Nat.succ_pos n)
  linarith
 obtain ⟨c,hc,hl⟩:=Ny hε hε1
 obtain ⟨K₀,hK₀,hb⟩:=Nx hε hε1
 let K:=3*K₀*3^ε
 have hK:0<K:=by dsimp [K]; positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0< d:=by dsimp [d]; positivity
 have hd1:d≤1/4:=(Su _ _).trans (Su _ _)
 have hdε:d≤ε/4:=(Su _ _).trans (SD _ _)
 have hKd:K*d≤ c/2:=by
  have h:=SD (min (1/4) (ε/4)) (c/(2*K))
  change d≤ c/(2*K) at h
  have hh:=Rw h hK.le
  have he:K*(c/(2*K))=c/2:=by field_simp
  rwa [he] at hh
 let D:=(n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0<D:=by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ hσ2
 let X:ℝ:=(|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤X:=by dsimp [X]; linarith [RH t]
 have hX0:0<X:=by linarith
 have hP:1≤P:=TG hX hε.le
 have VB:c*(|t|+2)/P≤‖Aj (1:Aa 1) (σ+I*t)‖:=hl σ t hσ hσ2
 have Vi:∀ w∈UY ((σ:ℂ)+I*t) (d/P^2),
   ‖deriv (Aj (1:Aa 1)) w‖≤K*(|t|+2)*P:=by
  intro w hw
  obtain ⟨hre,Ve⟩:=GI hσ hσ2 hP hd.le hd1 hdε hw
  have h:=hb w hre
  calc
   _≤K₀*(‖w‖+2)*(‖w‖+2)^ε:=h
   _≤K₀*(3*X)*(3*X)^ε:=by gcongr
   _=K*(|t|+2)*P:=by rw [TH (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:=GH n hP (by positivity:0< |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
  (fun w _=>(Eg (1:Aa 1)).analyticAt w) Vi VB
 have he:ε*(2*n+2:ℕ)=1/2:=by
  dsimp [ε]
  push_cast
  field_simp
  ring
 have Vd:P^(2*n+2)=X^(1/2:ℝ):=by
  dsimp [P]
  rw [←TN hX0.le,he]
 simp [Uh,Uc,I_re,I_im]
 at hh
 change ‖iteratedDeriv n (Au (Aj (1:Aa 1))) (σ+I*t)‖≤D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [Vd] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [TE (by positivity:0≤|t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
  rw [←Ty (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
  norm_num
 field_simp
 rw [←ht]
lemma NF (n:ℕ) :
  ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Aa q),
   χ.IsPrimitive→∀ σ t:ℝ,1≤σ→σ≤2→
    ‖iteratedDeriv n (Au (Aj χ)) (σ+I*t)‖≤
     D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 obtain ⟨D₀,hD₀,h₀⟩:=NB n
 obtain ⟨D₁,hD₁,h₁⟩:=NE n
 refine ⟨max D₀ D₁,Si hD₀ (Ss _ _),?_⟩
 intro q _ χ hχp σ t hσ hσ2
 have hq:1≤((q:ℝ)+2)^(1/2:ℝ):=TG (by linarith [Uv (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 ·subst χ
  have hq1:q=1:=by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
  subst q
  have hq':1≤((1:ℝ)+2)^(1/2:ℝ):=by simpa only [UA] using hq
  have hb:=h₁ σ t hσ hσ2
  apply hb.trans
  have hc:D₁≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):=by
   calc
    D₁≤ max D₀ D₁:=So _ _
    _≤_:=le_mul_of_one_le_right (RW hD₀.le (Ss _ _)) hq'
  simpa only [UA] using Rx hc (by positivity:0≤(|t|+2)^(-(3/2:ℝ)))
 ·have hb:=h₀ q χ hχp hχ σ t hσ hσ2
  simp only [Aj,hχ,ite_false]
  apply hb.trans
  exact Rx (Rx (Ss _ _) (by positivity)) (by positivity)
lemma GK (χ:Aa q)
  {s:ℂ} (hs:1≤ s.re):AnalyticAt ℂ (Au (Aj χ)) s:=by
 have h₀:s≠0:=by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:=by
  intro h
  have hh:=RI Complex.re h
  simp at hh
  linarith
 exact (Mm χ (Eh χ hs)).div
  (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma NG {f:ℂ→ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
  AnalyticAt ℂ (iteratedDeriv n f) z:=by
 induction n with
 | zero=>simpa using h
 | succ n ih=>rw [iteratedDeriv_succ]; exact ih.deriv
lemma NH {f:ℂ→ℂ} {z a:ℂ} (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) :
  ContDiff ℝ ⊤ (fun t:ℝ=> f (z+a*t)):=by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ=>(t:ℂ)) t:=Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
  (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma NI {f:ℂ→ℂ} {z a:ℂ} (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
  iteratedDeriv n (fun t:ℝ=> f (z+a*t))=
   fun t:ℝ=> a^n*iteratedDeriv n f (z+a*t):=by
 induction n with
 | zero=>ext t; simp
 | succ n ih=>
  rw [iteratedDeriv_succ,ih]
  funext t
  have ha:HasDerivAt (fun t:ℝ=> z+a*t) a t:=by
   convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1<;>simp
  have hd:=((NG (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
  rw [iteratedDeriv_succ]
  simpa only [Function.comp_def,Sg,RJ,RF,mul_left_comm] using hd.deriv
def Cj (t:ℝ):ℝ:=(1+|t|)^(-(3/2:ℝ))
lemma zGL:Integrable Cj:=by
 change Integrable (fun t:ℝ=>(1+|t|)^(-(3/2:ℝ)))
 simpa only [QU] using
  (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ)<3/2))
lemma GM {g:ℝ→ℂ} {M:ℝ} (hg:Continuous g)
  (hb:∀ t,‖g t‖≤M*Cj t):Integrable g:=by
 exact (zGL.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma NJ {g:ℝ→ℂ} {M:ℝ} (hg:Continuous g)
  (hb:∀ t,‖g t‖≤M*Cj t) :
  ∫ t,‖g t‖≤M*(∫ t,Cj t):=by
 rw [←integral_const_mul]
 exact integral_mono (GM hg hb).norm
  (zGL.const_mul M) hb
lemma NK {g:ℝ→ℂ} (hg:ContDiff ℝ ⊤ g)
  (hi:∀ n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
  (hb:(∫ t,‖iteratedDeriv n g t‖)≤M) (hu:0< |u|) :
  ‖𝓕⁻ g u‖≤M/|u|^n:=by
 have he:=congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _=>hi n) (n:=n) (by simp)) (-u)
 have hn:=VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
  (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
 have hn':=hn.trans hb
 rw [he,norm_smul,Sr] at hn'
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:=by simp [TZ,QU,Sb TP]
 simp only [Complex.ofReal_neg] at hn'
 rw [hc] at hn'
 rw [Real.fourierInv_eq_fourier_neg]
 apply (Sc (SG hu n)).mpr
 have hπ:(1:ℝ)≤2*Real.pi:=by linarith [Real.pi_gt_three]
 have Vd:|u|^n≤(2*Real.pi*|u|)^n:=by
  gcongr
  exact le_mul_of_one_le_left hu.le hπ
 nlinarith [Rx Vd (RK (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma NL (σ:ℝ) (f:ℂ→ℂ) (a:ℂ) (x:ℝ) :
  mellinInv σ (fun s=> a*f s) x=a*mellinInv σ f x:=by
 simp [mellinInv,smul_eq_mul,Un,mul_left_comm,integral_const_mul,RJ]
lemma NM (hσ:1≤σ) (hy:0< y)
  (a:ℕ→ℂ) (n:ℕ) :
  mellinInv σ (fun s=>LSeries.term a s n/(s*(s+1))) y=
   if n=0 then 0 else a n*AF ((n:ℝ)*y):=by
 by_cases hn:n=0
 ·simp [hn,mellinInv]
 rw [RE hn]
 have hi:=ND hσ (Sd (Rd.mpr (Rf hn)) hy)
 rw [←hi]
 simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,Un]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Uv n) hy.le]
 simp only [Ug,Complex.cpow_neg]
 ring
lemma GN (hy:0< y) (a:ℕ→ℂ) (n:ℕ) (t:ℝ) :
  ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
   (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:=by
 simp only [RD,norm_div,norm_one,Uj hy,
  Uo,Ul,Ub,Ue,ofReal_im,
  I_re,I_im,RZ,Sf,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma NN (hσ:1≤σ) (hy:0< y)
  (a:ℕ→ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
  (∀ n:ℕ,Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
    (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))))∧
  Summable (fun n:ℕ=>∫ t:ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
    (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
 have hc (n:ℕ):Continuous (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
   (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):=by
  have hz (t:ℝ):(σ:ℂ)+t*I≠0:=by
   intro hh; have:=RI Complex.re hh; simp at this; linarith
  have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:=by
   intro hh; have:=RI Complex.re hh; simp at this; linarith
  have hd:Continuous (fun t:ℝ=>((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):=by fun_prop
  have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):=by fun_prop
  apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
  apply Continuous.div _ hd (fun t=>mul_ne_zero (hz t) (hz1 t))
  by_cases hn:n=0
  ·simpa [hn] using (continuous_const:Continuous (fun _t:ℝ=>(0:ℂ)))
  ·simp only [LSeries.term_of_ne_zero hn]
   apply continuous_const.div
   ·exact (show Continuous (fun t:ℝ=>(σ:ℂ)+t*I) by fun_prop).const_cpow
     (.inl (UF.mpr hn))
   ·intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (UF.mpr hn))
 have Ve (n:ℕ):Integrable (fun t:ℝ=>‖(y:ℂ)^(-((σ:ℂ)+t*I))*
   (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
  simp_rw [GN hy]
  exact (Ev hσ).norm.const_mul _
 refine ⟨fun n=>(integrable_norm_iff (hc n).aestronglyMeasurable).mp (Ve n),?_⟩
 simp_rw [GN hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma NO (hσ:1≤σ) (hy:0< y)
  (a:ℕ→ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
  mellinInv σ (fun s=>LSeries a s/(s*(s+1))) y=
   ∑' n:ℕ,if n=0 then 0 else a n*AF ((n:ℝ)*y):=by
 obtain ⟨hi,hs⟩:=NN hσ hy a ha
 have he:=integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,Un]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact NM hσ hy a n
def Ck (a:ℕ→ℂ) (x:ℝ):ℂ:=
 ∑ n∈QP 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma NP (hx:0< x) (a:ℕ→ℂ) :
  (∑' n:ℕ,if n=0 then 0 else a n*AF ((n:ℝ)*(1/x)))=Ck a x:=by
 classical
 rw [tsum_eq_sum (s:=QP 0 ⌊x⌋₊)]
 ·apply SM rfl
  intro n hn
  obtain ⟨hn0,hnx⟩:=QT.mp hn
  have hn0':(0:ℝ)< n:=by exact_mod_cast hn0
  have hnx':=(UT hx.le).mp hnx
  have hm0:=Sd hn0' (one_div_pos.mpr hx)
  have hm1:(n:ℝ)*(1/x)≤1:=by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
  rw [RE (by omega:n≠0),AF,
   Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
  push_cast
  ring
 ·intro n hn
  by_cases hn0:n=0
  ·simp [hn0]
  have hnx:x<(n:ℝ):=by
   have VD:¬n≤⌊x⌋₊:=by intro h; exact hn (QT.mpr ⟨Rf hn0,h⟩)
   exact SC (fun h=>VD ((UT hx.le).mpr h))
  have hm1:¬(n:ℝ)*(1/x)≤1:=by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
  rw [RE hn0,AF,
   Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h=>hm1 h.2),RZ]
lemma NQ (hσ:1≤σ) (hx:0< x)
  (a:ℕ→ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
  mellinInv σ (fun s=>LSeries a s/(s*(s+1))) (1/x)=Ck a x:=by
 rw [NO hσ (one_div_pos.mpr hx) a ha,NP hx]
open Complex Real Set MeasureTheory Filter Topology
def BY (y:ℝ):ℂ:=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*AF y-AF y)
lemma GO (hs:1< s.re) :
  HasMellin BY s (1/((s-1)*s*(s+1))):=by
 have h₀:=Dz (s:=s) (by linarith)
 have h₁:=Dz (s:=s+(-1)) (by simp; linarith)
 have Ws:=
  MellinConvergent.cpow_smul.mpr h₁.1
 have hm:=mellin_cpow_smul AF s (-1)
 have hh:=hasMellin_sub Ws h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have VG:=hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at VG
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
   1/((s-1)*s*(s+1)):=by
  have hs0:s≠0:=by intro h; simp [h] at hs; norm_num at hs
  have hs1:s-1≠0:=by intro h; have:=RI Complex.re h; simp at this; linarith
  have hs2:s+1≠0:=by intro h; have:=RI Complex.re h; simp at this; linarith
  rw [show s+-1+1=s by ring,←sub_eq_add_neg]
  simp only [smul_eq_mul]
  field_simp [hs0,hs1,hs2]
  ring
 rw [he] at VG
 change HasMellin (fun t:ℝ=>(1/2:ℂ)*((t:ℂ)^(-1:ℂ)*AF t-AF t)) s _
 simpa only [smul_eq_mul] using VG
lemma NR (hy:0< y) :
  ContinuousAt BY y:=by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (Eu hy)
 apply ContinuousAt.mul _ (Eu hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ=>(t:ℂ)) y:=continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma GP (hσ:1<σ) :
  VerticalIntegrable (fun s:ℂ=>1/((s-1)*s*(s+1))) σ:=by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:=by
  apply mul_ne_zero
  ·apply mul_ne_zero
   ·intro h; have:=RI Complex.re h; simp at this; linarith
   ·intro h; have:=RI Complex.re h; simp at this; linarith
  ·intro h; have:=RI Complex.re h; simp at this; linarith
 have hc:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=
  continuous_const.div (by fun_prop) hn
 apply ((Ev hσ.le).norm.const_mul (1/(σ-1))).mono'
  hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,RD,RD]
 have hl:σ-1≤‖(σ:ℂ)+t*I-1‖:=by simpa using Ua ((σ:ℂ)+t*I-1)
 have hh:1/‖(σ:ℂ)+t*I-1‖≤1/(σ-1):=one_div_le_one_div_of_le (by linarith) hl
 simpa only [norm_div,norm_one,RD,RY,mul_inv_rev,norm_inv,RJ,RF,mul_left_comm,RL,RU]
  using Rx hh (RK (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma NS (hσ:1<σ) (hy:0< y) :
  mellinInv σ (fun s:ℂ=>1/((s-1)*s*(s+1))) y=BY y:=by
 have hm (t:ℝ):mellin BY (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)):=
  (GO (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin BY) σ:=by
  unfold VerticalIntegrable
  simp_rw [hm]
  exact GP hσ
 rw [←mellinInv_mellin_eq σ BY hy
  (GO (by simpa using hσ)).1 hf (NR hy)]
 simp only [mellinInv,hm]
lemma NT (hx:1≤ x) :
  BY (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):=by
 have hx0:0< x:=by linarith
 have hy:=one_div_pos.mpr hx0
 have hy1:=(div_le_one hx0).mpr hx
 rw [BY,GJ hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,Ui,inv_div,div_one,
  Uk,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:=ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring
lemma GQ (hy:0< y) {f:ℂ→ℂ}
  (hf:VerticalIntegrable f σ) :
  Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):=by
 have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):=by fun_prop
 have hc:=he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp [RD,Uj hy,Uo,Ul,Ue,I_re,I_im]
lemma NU (hy:0< y) {f g:ℂ→ℂ}
  (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
  mellinInv σ (fun s=> f s+g s) y=mellinInv σ f y+mellinInv σ g y:=by
 simp only [mellinInv,smul_eq_mul,Un,mul_add]
 rw [integral_add (GQ hy hf) (GQ hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end AY
end OAI
namespace OAI
namespace AY
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
def BZ (χ:Aa q)
 (σ t:ℝ):ℂ:=Au (Aj χ) (σ+2*π*t*I)
lemma GR (χ:Aa q)
  {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (BZ χ σ):=by
 have h:∀ t:ℝ,AnalyticAt ℂ (Au (Aj χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
  intro t
  apply GK
  simpa using hσ
 convert NH h using 1
 ext t
 dsimp [BZ]
 congr 1
 ring
lemma NV (χ:Aa q)
  {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
  iteratedDeriv n (BZ χ σ) t=
   ((2:ℂ)*π*I)^n*iteratedDeriv n (Au (Aj χ)) (σ+2*π*t*I):=by
 have h:∀ t:ℝ,AnalyticAt ℂ (Au (Aj χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
  intro t
  apply GK
  simpa using hσ
 have he:BZ χ σ=(fun t:ℝ=>Au (Aj χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):=by
  ext t
  dsimp [BZ]
  congr 1
  ring
 simpa only [he,RJ,RF,mul_left_comm] using congrFun (NI h n) t
lemma GS (n:ℕ) :
  ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Aa q),χ.IsPrimitive→
   ∀ σ t:ℝ,1≤σ→σ≤2→
    ‖iteratedDeriv n (BZ χ σ) t‖≤
     (D*((q:ℝ)+2)^(1/2:ℝ))*Cj t:=by
 obtain ⟨D,hD,hb⟩:=NF n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):=by push_cast; ring
 rw [NV χ hσ,RD,Sr,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:=by simp [Sb TP]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ))≤Cj t:=by
  dsimp [Cj]
  apply TR (by positivity)
  ·rw [RR,RR,Sb TP]
   norm_num
   nlinarith [RH t,pi_gt_three]
  ·norm_num
 calc
  _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))):=
   Rw (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
  _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*Cj t):=by gcongr
  _=_:=by ring
lemma GU (χ:Aa q)
  (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ) :
  Integrable (iteratedDeriv n (BZ χ σ)):=by
 obtain ⟨D,hD,hb⟩:=GS n
 exact GM
  ((GR χ hσ).continuous_iteratedDeriv n (by simp))
  (hb q χ hp σ · hσ hσ2)
lemma NW (n:ℕ) :
  ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Aa q),χ.IsPrimitive→
   ∀ σ x:ℝ,1≤σ→σ≤2→1< x→
    ‖mellinInv σ (Au (Aj χ)) (1/x)‖≤
     D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(QY x)^n:=by
 obtain ⟨D,hD,hb⟩:=GS n
 let J:ℝ:=∫ t,Cj t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0< x:=by linarith
 have Vb:=QW hx
 have hi:=GU χ hp hσ hσ2
 have hg:=GR χ hσ
 have hb':=
  NJ (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:=NK hg hi n hb' (u:=QY x) (by rwa [Sb Vb])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
  Uj (one_div_pos.mpr hx0)]
 have he:-(QY (1/x))=QY x:=by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (BZ χ σ) (QY x)‖≤_
 rw [one_div,Real.inv_rpow hx0.le,←TE hx0.le,neg_neg]
 have hJ:J≤|J|+1:=by linarith [le_abs_self J]
 have Xb:0≤D*((q:ℝ)+2)^(1/2:ℝ):=by positivity
 calc
  _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|QY x|^n):=Rw hf (by positivity)
  _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(QY x)^n):=by
   rw [Sb Vb]
   gcongr
  _=_:=by ring
open Complex Real Set MeasureTheory Filter Topology
def Bi {q:ℕ} (χ:Aa q) (n:ℕ):ℂ:=
 χ (n:ZMod q)*(Ra n:ℂ)
def AL {q:ℕ} (χ:Aa q):ℂ:=by
 classical
 exact if χ=1 then 1 else 0
lemma GV {q:ℕ} (χ:Aa q):‖AL χ‖≤1:=by
 unfold AL
 split_ifs<;>norm_num
lemma NX {q:ℕ} (χ:Aa q) {s:ℂ} (hs:1< s.re) :
 LSeriesSummable (Bi χ) s:=DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma NY (χ:Aa q) (n:ℕ) :
  ‖Bi χ n‖≤QY n:=by
 rw [Bi,RD,TZ,QU,
  RP TV]
 exact (mul_le_of_le_one_left TV (χ.norm_le_one _)).trans
  ArithmeticFunction.vonMangoldt_le_log
lemma NZ (χ:Aa q) {s:ℂ} (hs:1< s.re) :
  LSeries (Bi χ) s/(s*(s+1))=
   Au (Aj χ) s+AL χ*(1/((s-1)*s*(s+1))):=by
 have he:=Mn χ hs
 change CM χ s=LSeries (Bi χ) s-_ at he
 have Vb:Au (Aj χ) s=CM χ s/(s*(s+1)):=rfl
 have hs0:s≠0:=by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:=by intro h; have:=RI Complex.re h; simp at this; linarith
 have hs2:s+1≠0:=by intro h; have:=RI Complex.re h; simp at this; linarith
 rw [Vb,he,AL]
 split_ifs<;>field_simp<;>ring
lemma Oa (χ:Aa q)
  (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) :
  VerticalIntegrable (Au (Aj χ)) σ:=by
 have hπ:(2*π:ℝ)≠0:=by positivity
 have hi:=(GU χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ=>BZ χ σ ((2*π)⁻¹*t))=
   (fun t:ℝ=>Au (Aj χ) (σ+t*I)):=by
  ext t
  dsimp [BZ]
  congr 1
  push_cast
  field_simp
 rwa [he] at hi
lemma Ob (χ:Aa q)
  (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0< x) :
  mellinInv σ (Au (Aj χ)) (1/x)=
   Ck (Bi χ) x-AL χ*BY (1/x):=by
 have he:Ck (Bi χ) x=
   mellinInv σ (Au (Aj χ)) (1/x)+AL χ*BY (1/x):=by
  rw [←NQ hσ.le hx _ (NX χ (by simpa using hσ))]
  calc
   _=mellinInv σ (fun s=>Au (Aj χ) s+
     AL χ*(1/((s-1)*s*(s+1)))) (1/x):=by
    unfold mellinInv
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    rw [NZ χ (by simpa using hσ)]
   _=mellinInv σ (Au (Aj χ)) (1/x)+
     mellinInv σ (fun s=>AL χ*(1/((s-1)*s*(s+1)))) (1/x):=
    NU (one_div_pos.mpr hx)
     (Oa χ hp hσ.le hσ2) ((GP hσ).const_mul _)
   _=_:=by rw [NL,NS hσ (one_div_pos.mpr hx)]
 linear_combination -he
lemma Oc (n:ℕ) :
  ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Aa q),χ.IsPrimitive→
   ∀ σ x:ℝ,1<σ→σ≤2→1< x→
    ‖Ck (Bi χ) x-AL χ*(x:ℂ)/2‖≤
     D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(QY x)^n+1:=by
 obtain ⟨D,hD,hb⟩:=NW n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:=Ob χ hp hσ hσ2 (by linarith:0< x)
 rw [NT hx.le] at he
 have he':Ck (Bi χ) x-AL χ*(x:ℂ)/2=
   mellinInv σ (Au (Aj χ)) (1/x)+AL χ*((-1+1/(2*x):ℝ):ℂ):=by
  push_cast at he ⊢
  linear_combination -he
 rw [he']
 apply (RX _ _).trans
 apply RB (hb q χ hp σ x hσ.le hσ2 hx)
 rw [RD,TZ,QU]
 have ht:|-1+1/(2*x)|≤1:=by
  rw [Sp]
  have hx0:0< x:=by linarith
  have ht0:0≤1/(2*x):=by positivity
  have ht1:1/(2*x)≤1:=(div_le_one (by positivity)).mpr (by linarith)
  constructor<;>linarith
 exact (RG (GV χ) ht (RH _) (by norm_num)).trans_eq (RL _)
open Complex Real Set MeasureTheory Filter Topology
def BU (a:ℕ→ℂ) (x:ℝ):ℂ:=
 ∑ n∈QP 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma Od (hh:0≤ h) (a:ℕ→ℂ) :
  BU a (x+h)-BU a x=
   (h:ℂ)*(∑ n∈QP 0 ⌊x⌋₊,a n)+
   ∑ n∈QP ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:=by
 classical
 have VF:⌊x⌋₊≤⌊x+h⌋₊:=UD (by linarith)
 have he:QP 0 ⌊x+h⌋₊=QP 0 ⌊x⌋₊∪QP ⌊x⌋₊ ⌊x+h⌋₊:=by
  ext n
  simp only [QT,QI]
  omega
 have hd:Disjoint (QP 0 ⌊x⌋₊) (QP ⌊x⌋₊ ⌊x+h⌋₊):=by
  rw [QG]
  intro n h₁ h₂
  simp only [QT] at h₁ h₂
  omega
 unfold BU
 rw [he,Tv hd]
 have hs:(∑ n∈QP 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
   (h:ℂ)*(∑ n∈QP 0 ⌊x⌋₊,a n)+
   ∑ n∈QP 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:=by
  rw [SO,←SX]
  apply SM rfl
  intro n _
  push_cast
  ring
 rw [hs]
 ring
lemma Oe {x h L:ℝ} (hx:0≤ x) (hh:0≤ h) (hL:0≤L)
  (a:ℕ→ℂ) (ha:∀ n∈QP ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
  ‖∑ n∈QP ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):=by
 have VF:⌊x⌋₊≤⌊x+h⌋₊:=UD (by linarith)
 have hn (n:ℕ) (hn:n∈QP ⌊x⌋₊ ⌊x+h⌋₊) :
   0≤ x+h-(n:ℝ)∧x+h-(n:ℝ)≤ h:=by
  obtain ⟨h₁,h₂⟩:=QT.mp hn
  have hlo:x<(n:ℝ):=by
   have hn':(⌊x⌋₊:ℝ)+1≤ n:=by exact_mod_cast h₁
   linarith [UC x]
  have hup:(n:ℝ)≤ x+h:=(UT (by linarith)).mp h₂
  constructor<;>linarith
 have hc:((QP ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤ h+1:=by
  rw [Nat.card_Ioc,Rm VF]
  have hlo:=UC x
  have hup:=Uw (by linarith:0≤ x+h)
  linarith
 calc
  _≤∑ n∈QP ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:=Se _ _
  _≤∑ _n∈QP ⌊x⌋₊ ⌊x+h⌋₊,h*L:=by
   apply SN
   intro n hn'
   rw [RD,TZ,QU,RP (hn n hn').1]
   exact RG (hn n hn').2 (ha n hn') (RK _) hh
  _=((QP ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):=by simp
  _≤_:=Rx hc (RA hh hL)
lemma Of {x h L:ℝ} (hx:0≤ x) (hh:0< h) (hL:0≤L)
  (a:ℕ→ℂ) (δ:ℂ) (ha:∀ n∈QP ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
  ‖(∑ n∈QP 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖≤
   (‖BU a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
    ‖BU a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:=by
 let T:=∑ n∈QP ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):=BU a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈QP 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
   (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:=by
  have hd:=Od (x:=x) hh.le a
  dsimp [E]
  push_cast
  linear_combination -hd
 have hn:h*‖(∑ n∈QP 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖≤
   (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
  calc
   _=‖(h:ℂ)*((∑ n∈QP 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:=by rw [RD,TZ,QU,Sb hh]
   _=‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:=RI norm he
   _≤‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖:=
    (RX _ _).trans (RB (Sq _ _) RN)
   _≤_:=by
    have hT:=Oe hx hh.le hL a ha
    have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:=by simp [Sr,TZ,QU,Sb hh]
    rw [hδ]
    exact RB (RB (Sq _ _) hT) RN
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
   (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [RF _ h,RF _ h,hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma Og (a:ℕ→ℂ) {x:ℝ} (hx:0< x) :
  BU a x=(x:ℂ)*Ck a x:=by
 unfold BU Ck
 rw [SO]
 apply SM rfl
 intro n hn
 have hx0:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma Oh (hx:1< x) :
  x^(1+1/QY x)=Real.exp 1*x:=by
 have hx0:0< x:=by linarith
 have Vb:=(QW hx).ne'
 rw [Ty hx0,TB,TS hx0]
 rw [mul_one_div_cancel Vb]
 ring
lemma Oi (a:ℝ) :
  ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Aa q),χ.IsPrimitive→
   ∀ x:ℝ,1< x→1≤QY x→
    ‖BU (Bi χ) x-AL χ*(x:ℂ)^2/2‖≤
     D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(QY x)^(-a)+x:=by
 obtain ⟨D,hD,hb⟩:=Oc ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0< x:=by linarith
 have Vb:=QW hx
 have hσ:1<1+1/QY x:=by linarith [one_div_pos.mpr Vb]
 have hσ2:1+1/QY x≤2:=by
  have:1/QY x≤1:=(div_le_one Vb).mpr hL
  linarith
 have he:BU (Bi χ) x-AL χ*(x:ℂ)^2/2=
   (x:ℂ)*(Ck (Bi χ) x-AL χ*(x:ℂ)/2):=by
  rw [Og _ hx0]
  ring
 rw [he,RD,TZ,QU,Sb hx0]
 calc
  _≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/QY x)/(QY x)^⌈a⌉₊+1):=
   Rw (hb q χ hp _ x hσ hσ2 hx) hx0.le
  _=D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(QY x)^(-(⌈a⌉₊:ℝ))+x:=by
   rw [Oh hx,TE Vb.le,TJ]
   ring
  _≤_:=by
   have hn:=UK a
   gcongr
end AY
end OAI
namespace OAI
namespace AY
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma Oj (A B:ℝ) (hA:0<A) (hB:0<B) :
  ∃ M:ℝ,0<M∧∀ (q:ℕ) [NeZero q] (χ:Aa q),χ.IsPrimitive→
   ∀ x:ℝ,2≤ x→1≤QY x→(QY x)^(2*A+2)≤ x→
    (q:ℝ)≤(QY x)^B→
    ‖An x χ‖≤M*x*(QY x)^(-A):=by
 obtain ⟨D,hD,hb⟩:=Oi (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL hpower hq
 let L:=QY x
 let K:=A+2
 let a:=B+2*A+2
 let Q:=((q:ℝ)+2)^(1/2:ℝ)
 let h:=x/L^K
 have hx0:0< x:=by linarith
 have hx1:1< x:=by linarith
 have hL0:0<L:=Si RO hL
 have hK:0<K:=by dsimp [K]; linarith
 have ha:0< a:=by dsimp [a]; linarith
 have hpK:0<L^K:=TI hL0 _
 have hh0:0< h:=Sx hx0 hpK
 have hK1:1≤L^K:=TG hL hK.le
 have hhx:h≤ x:=(div_le_self hx0.le hK1)
 have hKh:L^K≤ x:=by
  apply (Tz hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
  exact hpower
 have hh1:1≤ h:=(Sc hpK).mpr (by simpa using hKh)
 have hyx:x≤ x+h:=by linarith
 have hy:1< x+h:=by linarith
 have hy2:x+h≤2*x:=by linarith
 have hLy:L≤QY (x+h):=TC hx0 hyx
 have Yp:1≤QY (x+h):=hL.trans hLy
 have Yq:QY (x+h)≤2*L:=by
  calc
   _≤QY (x^2):=TC (by linarith) (by nlinarith)
   _=_:=by rw [QX]; rfl
 have hQ0:0≤Q:=by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:=by
  have hq2:1≤(q:ℝ)+2:=by have:=Uv (α:=ℝ) q; linarith
  have hqpow:Q≤(q:ℝ)+2:=by
   simpa only [TB] using
    Tz hq2 (show (1/2:ℝ)≤1 by norm_num)
  have hLB:1≤L^B:=TG hL hB.le
  linarith
 let E (y:ℝ):=‖BU (Bi χ) y-AL χ*(y:ℂ)^2/2‖
 have hEx:E x≤D*Q*x^2*L^(-a)+x:=hb q χ hp x hx1 hL
 have hEy:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:=by
  calc
   _≤D*Q*(x+h)^2*(QY (x+h))^(-a)+(x+h):=hb q χ hp (x+h) hy Yp
   _≤D*Q*(2*x)^2*L^(-a)+2*x:=by
    apply RB _ hy2
    apply RG _ (TR hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
    gcongr
   _=_:=by ring
 have VW (n:ℕ) (hn:n∈QP ⌊x⌋₊ ⌊x+h⌋₊) :
   ‖Bi χ n‖≤2*L:=by
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0< n by have:=(QT.mp hn).1; omega)
  have hnx:(n:ℝ)≤ x+h:=(UT (by linarith:0≤ x+h)).mp (QT.mp hn).2
  exact (NY χ n).trans ((TC hn0 hnx).trans Yq)
 have heq:An x χ=
   (∑ n∈QP 0 ⌊x⌋₊,Bi χ n)-AL χ*(x:ℂ):=by
  classical
  simp only [An,BR,Bi,AL]
  split_ifs<;>simp
 rw [heq]
 have hu:=Of hx0.le hh0 (show 0≤2*L by positivity)
  (Bi χ) (AL χ) VW
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖AL χ‖*h/2 at hu
 have hδ:‖AL χ‖*h/2≤ h:=by
  have:=Rx (GV χ) hh0.le
  linarith
 have Vv:(h+1)*(2*L)≤4*h*L:=by nlinarith
 have VR:(E (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):=by
  calc
   _≤(5*D*Q*x^2*L^(-a)+3*x)/h:=by
    apply Ry _ hh0.le
    linarith
   _≤(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:=by gcongr
   _=(15*D*L^B*x^2*L^(-a)+3*x)/h:=by ring
   _=15*D*x*L^(-A)+3*L^K:=by
    dsimp [h]
    rw [RY,inv_div]
    have hr:L^B*L^(-a)*L^K=L^(-A):=by
     rw [←Ty hL0,←Ty hL0]
     congr 1
     dsimp [a,K]
     ring
    field_simp
    linear_combination 15*D*x*hr
   _≤_:=by
    have ht:L^K≤ x*L^(-A):=by
     calc
      _=L^(2*A+2)*L^(-A):=by rw [←Ty hL0]; congr 1; dsimp [K]; ring
      _≤_:=Rx hpower (by positivity)
    nlinarith [ht]
 have Vn:h≤ x*L^(-A):=by
  dsimp [h]
  rw [RY,←TE hL0.le]
  exact Rw
   (Tz hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
 have htail':4*h*L≤4*x*L^(-A):=by
  calc
   _=4*x*L^(1-K):=by
    dsimp [h]
    rw [RY,Real.rpow_sub hL0,TB]
    ring
   _≤_:=Rw
    (Tz hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
 calc
  _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖AL χ‖*h/2:=hu
  _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A):=
   RB (RB VR (Vv.trans htail')) (hδ.trans Vn)
  _=_:=by ring
lemma Ok:Ga:=by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:=Oj A B hA hB
 have Yr:∀ᶠ x:ℝ in atTop,2≤ x∧1≤QY x∧(QY x)^(2*A+2)≤ x:=by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
   Ge (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
  refine ⟨hx,?_,by simpa only [TB] using hp⟩
  rw [←Real.log_exp (1:ℝ)]
  exact TC (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:=eventually_atTop.mp Yr
 refine ⟨M,hM,max x₀ 2,by have:=So x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:=⟨ne_of_gt hd⟩
 obtain ⟨hx2,Vb,hpower⟩:=hx₀ x ((Ss _ _).trans hx)
 exact hb d χ hχ x hx2 Vb hpower hdlog
lemma Ol:DW:=
 Ml Ok
end AY
end OAI
open Finset Real Filter
open OAI.AY
open scoped ArithmeticFunction
namespace CP
lemma Om (hx:2≤ x) {q c:ℕ} (hc:c< q)
  (Va:c.Coprime q) :
  |(∑ p∈(range (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p % q=c),QY p) -
    x/q.totient|≤(Aq x q:ℝ)+2*√x*QY x:=by
 classical
 let s:=(Ioc 0 ⌊x⌋₊).filter (fun n=> n % q=c)
 let P:=(range (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p % q=c)
 have hP:s.filter Nat.Prime=P:=by
  ext n
  simp [s,P]
  constructor
  ·rintro ⟨⟨⟨_,hb⟩,hm⟩,hp⟩
   exact ⟨by omega,hp,hm⟩
  ·rintro ⟨hb,hp,hm⟩
   exact ⟨⟨⟨hp.pos,by omega⟩,hm⟩,hp⟩
 have Vj:∑ n∈s.filter Nat.Prime,Ra n=
   ∑ p∈P,QY p:=by
  apply SM hP
  intro p hp
  exact ArithmeticFunction.vonMangoldt_apply_prime (SL.mp hp).2.1
 let D:=∑ n∈s.filter (fun n=>¬ n.Prime),Ra n
 have hD:D≤2*√x*QY x:=by
  refine RW ?_ (Chebyshev.psi_sub_theta_le (x:=x) (by linarith))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  exact SP
   (fun n hn=>SL.mpr ⟨(SL.mp (SL.mp hn).1).1,(SL.mp hn).2⟩)
   (fun n _ _=>TV)
 have hD0:0≤D:=SR fun n _=>TV
 have Vx:(∑ p∈P,QY p)+D=
   BM Ra ⌊x⌋₊ q c:=by
  rw [← Vj]
  exact sum_filter_add_sum_filter_not s Nat.Prime _
 have WG:|BM Ra ⌊x⌋₊ q c-x/q.totient|≤
   (Aq x q:ℝ):=by
  have h:=Finset.le_sup (f:=fun r=>if Nat.Coprime r q then
   NNReal.mk |BM Ra ⌊x⌋₊ q r-x/q.totient|
    (RH _) else 0) (mem_range.mpr hc)
  simpa only [RM Va,NNReal.coe_mk,Aq] using NNReal.coe_le_coe.mpr h
 rw [Sp] at WG ⊢
 constructor<;>linarith only [WG.1,WG.2,Vx,hD,hD0]
end CP
namespace CP
open Finset Real Filter
lemma On {X A B:ℝ} (hX:3≤X) (hA:0<A) (hB:0≤B) :
  ∃ C:ℝ,0≤C∧∀ x:ℝ,2≤ x→x≤X→∀ a:ℕ→ℕ,
   (∑ q∈Icc 1 ⌊sqrt x/(log x)^B⌋₊,
     |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p%q=a q%q),
       log p-x/(UN q:ℝ)|)≤C*x/(log x)^A:=by
 let K:=⌊sqrt X/(log 2)^B⌋₊
 let T:=((⌊X⌋₊:ℝ)+1)*X+X
 have Xp:0<X:=by linarith
 have l2:0<log 2:=log_pos (by norm_num)
 have lX:0<log X:=log_pos (by linarith)
 have T0:0≤T:=by dsimp [T]; positivity
 refine ⟨K*T*(log X)^A,by positivity,?_⟩
 intro x hx hxX a
 have xp:0< x:=by linarith
 have lx:0<log x:=log_pos (by linarith)
 have lp:=TI lx A
 let Q:=⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤K:=UD (div_le_div₀ (TF _)
  (TM hxX) (TI l2 B)
  (TL l2.le (TC (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p%q=a q%q)).card≤⌊X⌋₊+1:=
  (card_filter_le _ _).trans (by simpa using Ri (UD hxX) 1)
 have each (q:ℕ) (hq:q∈Icc 1 Q) :
   |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p%q=a q%q),
     log p-x/(UN q:ℝ)|≤T:=by
  let S:=(range (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p%q=a q%q)
  have su:(∑ p∈S,log p)≤((⌊X⌋₊:ℝ)+1)*X:=by
   calc
    _≤∑ p∈S,X:=by
         apply SN; intro p hp
         have pp:=(SL.mp hp).2.1
         have pn:=mem_range.mp (SL.mp hp).1
         have le:(p:ℝ)≤ x:=(show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (Uw xp.le)
         exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans hxX)
        _≤_:=by
         rw [zST,RQ]
         exact Rx (by exact_mod_cast count q) Xp.le
  have sl:0≤∑ p∈S,log p:=SR (fun p hp=>
   log_nonneg (by exact_mod_cast (SL.mp hp).2.1.one_le))
  have tq:1≤(UN q:ℝ):=by exact_mod_cast Uy.mpr (mem_Icc.mp hq).1
  have dv:=div_le_self xp.le tq
  change |(∑ p∈S,log p)-x/(UN q:ℝ)|≤T
  dsimp only [T]
  rw [Sp]
  constructor<;>nlinarith [Sh xp.le (by positivity:(0:ℝ)≤UN q),
   RA (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑ q∈Icc 1 Q,|∑ p∈(range (⌊x⌋₊+1)).filter
   (fun p=> p.Prime∧p%q=a q%q),log p-x/(UN q:ℝ)|)≤K*T:=by
  calc
      _≤∑ _q∈Icc 1 Q,T:=SN each
      _≤_:=by simp only [zST,RQ,Nat.card_Icc,Rs]; gcongr
 apply (Sc lp).mpr
 calc
    _≤K*T*(log X)^A:=RG est (TL lx.le (TC xp hxX) hA.le) lp.le (by positivity)
    _≤_:=le_mul_of_one_le_right (by positivity) (by linarith)
end CP
namespace CP
open OAI.AY Finset Real Filter
lemma Oo (hbv:DW) :
  ∀ A:ℝ,0<A→∃ B C:ℝ,∀ x:ℝ,2≤ x→∀ a:ℕ→ℕ,
   (∀ q,(a q).Coprime q)→
   (∑ q∈Icc 1 ⌊√x/(log x)^B⌋₊,
    |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p % q=a q % q),
     log p-x/q.totient|)≤C*x/(log x)^A:=by
 intro A hA
 obtain ⟨b,hb,M,hM,X,_,h⟩:=hbv A hA
 let B:=max b (A+1)
 let T:=max (max X (exp 1)) 3
 have hT:3≤T:=So _ _
 obtain ⟨D,hD,small⟩:=On hT hA (RW hb.le (Ss _ (A+1)))
 refine ⟨B,max D (M+2),?_⟩
 intro x hx a ha
 have hx0:0< x:=by linarith
 have hl:0<log x:=log_pos (by linarith)
 by_cases hxT:x≤T
 ·exact (small x hx hxT a).trans (by gcongr; exact Ss _ _)
 have hXT:X≤T:=(Ss _ _).trans (Ss _ _)
 have heT:exp 1≤T:=(So _ _).trans (Ss _ _)
 have hl1:1≤log x:=(le_log_iff_exp_le hx0).mpr (heT.trans (le_of_not_ge hxT))
 let Q:=⌊√x/log x^B⌋₊
 have hQB:(Q:ℝ)≤√x/log x^B:=Uw (by positivity)
 have hB:log x^b≤log x^B:=Tz hl1 (Ss _ _)
 have hBA:log x^(A+1)≤log x^B:=Tz hl1 (So _ _)
 have hQ:Q≤⌊x^(1/2:ℝ)*log x^(-b)⌋₊:=by
  rw [← TK,TE hl.le,← RY]
  exact UD (Rz (TF _) (TI hl _) hB)
 have VR:=h x (hXT.trans (le_of_not_ge hxT))
 conv_rhs at VR=>rw [TE hl.le,← RY]
 have VS:(∑ q∈Icc 1 Q,(Aq x q:ℝ))≤M*x/log x^A:=by
  refine RW ?_ VR
  exact SP (Icc_subset_Icc_right hQ) (fun _ _ _=>NNReal.coe_nonneg _)
 have hQ':(Q:ℝ)*(log x^A*log x)≤√x:=by
  have hq:=(Sc (TI hl B)).mp hQB
  rw [Ty hl,TB] at hBA
  exact (Rw hBA (Uv _)).trans hq
 have Ys:(Q:ℝ)*(2*√x*log x)≤2*x/log x^A:=by
  apply (Sc (TI hl A)).mpr
  nlinarith only [Rx hQ' (TF x),TD hx0.le]
 calc
  _≤∑ q∈Icc 1 Q,((Aq x q:ℝ)+2*√x*log x):=by
   apply SN
   intro q hq
   exact Om hx (Rn _ (mem_Icc.mp hq).1) (by simpa using ha q)
  _=(∑ q∈Icc 1 Q,(Aq x q:ℝ))+Q*(2*√x*log x):=by simp [SX]
  _≤M*x/log x^A+2*x/log x^A:=RB VS Ys
  _≤_:=by rw [← add_div,← add_mul]; gcongr; exact So _ _
end CP
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean (via LTS Wiki)
namespace BG
open scoped BigOperators
lemma Op (B:ℕ) (hB:1≤B) :
  1≤∑ j∈QQ B,(1:ℝ)/((j+1:ℕ):ℝ)^2∧
  ∑ j∈QQ B,(1:ℝ)/((j+1:ℕ):ℝ)^2≤2-1/(B:ℝ):=by
 induction B with
 | zero=>omega
 | succ n ih=>
  cases n with
  | zero=>
   norm_num
  | succ m=>
   have hm:1≤ m+1:=by omega
   obtain ⟨hlo,hhi⟩:=ih hm
   rw [Tt]
   constructor
   ·have hnn:(0:ℝ)≤(1:ℝ)/((m+1+1:ℕ):ℝ)^2:=by positivity
    linarith
   ·have WH:(1:ℝ)/((m+1+1:ℕ):ℝ)^2≤
      1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):=by
     have h1:(0:ℝ)<((m+1:ℕ):ℝ):=by positivity
     have h2:(0:ℝ)<((m+1+1:ℕ):ℝ):=by positivity
     have VA:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ)=
       1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):=by
      field_simp
      push_cast
      ring
     rw [VA,one_div_le_one_div (by positivity) (by positivity)]
     have hle:((m+1:ℕ):ℝ)≤((m+1+1:ℕ):ℝ):=by exact_mod_cast Rk (m+1)
     nlinarith
    linarith
lemma GW (hL:1≤L) (m:Fin k)
  (w:Fin k→Fin L→ℝ) :
  ∑ a∈(QR:Finset (Fin k→Fin L)).filter (fun a=> a m=⟨0,hL⟩),
   ∏ i∈QR.erase m,w i (a i)=
  ∏ i∈QR.erase m,∑ b:Fin L,w i b:=by
 let S:Finset (Fin k):=QR.erase m
 have Vh:∏ i∈S,∑ b:Fin L,w i b=
   ∑ f∈(QR:Finset (Fin k→Fin L)).filter (fun f=> f m=⟨0,hL⟩),
    ∏ i∈S,w i (f i):=by
  rw [Finset.prod_sum]
  symm
  refine Tw
   (fun f=>fun i _=> f i)
   (fun g=>fun i=>if hi:i∈S then g i hi else ⟨0,hL⟩)
   ?_ ?_ ?_ ?_ ?_
  ·intro f _
   exact Finset.mem_pi.mpr (fun i _=>Qz (f i))
  ·intro g _
   rw [SL]
   exact ⟨Qz _,by simp [S]⟩
  ·intro f hf
   rw [SL] at hf
   funext i
   by_cases hi:i∈S
   ·simp [hi]
   ·have him:i=m:=by
     by_contra hne
     exact hi (QB.mpr ⟨hne,Qz i⟩)
    subst him
    simp [hi,hf.2]
  ·intro g _
   funext i hi
   simp [hi]
  ·intro f _
   exact (Finset.prod_attach S (fun i=> w i (f i))).symm
 exact Vh.symm
lemma Oq (M_target:ℝ) (B k L:ℕ)
   (hB4:4 ≤ B) (hkB:k = 4*B)
   (Xc:8*max M_target 0+16 < ∑ j ∈ QQ B, (1:ℝ)/((j+1:ℕ):ℝ))
   (hL_def:L = ceil (2*(k:ℝ) *
     ((∑ j ∈ QQ B, (1:ℝ)/((j+1:ℕ):ℝ)) /
      (∑ j ∈ QQ B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B) :
   ∃ (_:1 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a, 0 ≤ c a) ∧
     (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L, (c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (QR:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
           (∑ b:Fin L, c (UV a m b))^2:= by
 have hB1:1 ≤ B:= by omega
 set S0:ℝ:= ∑ j ∈ QQ B, (1:ℝ)/((j+1:ℕ):ℝ)^2 with hS0_def
 set S1:ℝ:= ∑ j ∈ QQ B, (1:ℝ)/((j+1:ℕ):ℝ) with hS1_def
 have Xd:= Op B hB1
 have hS0_ge:1 ≤ S0:= Xd.1
 have hS0_lt:S0 < 2:= by
   have Vm:(0:ℝ) < 1/(B:ℝ):= by positivity
   linarith [Xd.2]
 have hS1_gt16:16 < S1:= by
   have:0 ≤ max M_target 0:= So _ _
   linarith
 set mu:ℝ:= S1/S0 with hmu_def
 have hmu_gt8:8 < mu:= by
   rw [hmu_def, lt_div_iff₀ (by linarith)]
   linarith
 have hmu_ge1:1 ≤ mu:= by linarith
 have hk1:1 ≤ k:= by omega
 have Yt:L = ceil (2*(k:ℝ)*mu)+B:= hL_def
 have Yu:2*(k:ℝ)*mu ≤ ((L-B:ℕ):ℝ):= by
   have Vc:L-B = ceil (2*(k:ℝ)*mu):= by omega
   rw [Vc]
   exact UK _
 have hL_gt_k:k < L:= by
   have h1:(k:ℝ) < 2*(k:ℝ)*mu:= by
     have Wi:(0:ℝ) < (k:ℝ):= by positivity
     nlinarith
   have h2:2*(k:ℝ)*mu ≤ (L:ℝ):= by
     calc 2*(k:ℝ)*mu ≤ (ceil (2*(k:ℝ)*mu):ℝ):= UK _
       _ ≤ (L:ℝ):= by
         have hle:ceil (2*(k:ℝ)*mu) ≤ L:= by omega
         exact_mod_cast hle
   exact_mod_cast Si h1 h2
 have hL1:1 ≤ L:= by omega
 have hBL:B ≤ L:= by omega
 have Yv:(L:ℝ) ≤ 4*(k:ℝ)*mu:= by
   have XQ:(ceil (2*(k:ℝ)*mu):ℝ) < 2*(k:ℝ)*mu+1 :=
     Nat.ceil_lt_add_one (by positivity)
   have hLcast:(L:ℝ) = (ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):= by rw [Yt]; push_cast; ring
   have hkB_r:(k:ℝ) = 4*(B:ℝ):= by rw [hkB]; push_cast; ring
   have hBpos:(4:ℝ) ≤ (B:ℝ):= by exact_mod_cast hB4
   nlinarith
 let g:Fin L → ℝ:= fun a => if a.val < B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have Yw:∀ a, 0 ≤ g a:= by
   intro a; dsimp [g]; split_ifs <;> positivity
 have WI:∑ b:Fin L, (g b)^2 = S0:= by
   calc ∑ b:Fin L, (g b)^2
       = ∑ j ∈ QQ L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:= by
           rw [Fin.sum_univ_eq_sum_range (fun j => (if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine SM rfl (fun j _ => ?_)
           split_ifs <;> ring
     _ = ∑ j ∈ (QQ L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ)^2:= by rw [SS]
     _ = S0:= by rw [hS0_def]; congr 1; ext j; simp only [SL, QA]; omega
 have Xe:∑ b:Fin L, g b = S1:= by
   calc ∑ b:Fin L, g b
       = ∑ j ∈ QQ L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0 :=
           Fin.sum_univ_eq_sum_range (fun j => if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _ = ∑ j ∈ (QQ L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ):= by rw [SS]
     _ = S1:= by rw [hS1_def]; congr 1; ext j; simp only [SL, QA]; omega
 have Yx:∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = S1:= by
   have h1:∀ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = g b:= by
     intro b; dsimp [g]; split_ifs
     · have hne:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact Xe
 have Yy:S0 ≠ 0:= by linarith
 have Xf:S1 = mu*S0:= by rw [hmu_def, div_mul_cancel₀ _ Yy]
 let c:(Fin k → Fin L) → ℝ:= fun a =>
   if ∑ i:Fin k, ((a i).val+1) ≤ L then ∏ i:Fin k, g (a i) else 0
 refine ⟨hk1, hL1, c, ?_, ?_, ?_, ?_⟩
 · intro a; dsimp [c]; split_ifs
   · exact SZ (fun i _ => Yw (a i))
   · linarith
 · intro a hgt
   dsimp [c]
   rw [RE (not_le.mpr hgt)]
 · let a0:Fin k → Fin L:= fun _ => ⟨0, hL1⟩
   have ha0:c a0 = 1:= by
     dsimp [c, a0]
     have Vj:∑ _i:Fin k, (0+1) = k:= by simp
     rw [Vj, RM (by omega)]
     refine Finset.prod_eq_one (fun i _ => ?_)
     dsimp [g]; rw [RM (by omega)]; norm_num
   have hge:(c a0)^2 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
     Finset.single_le_sum (f:= fun a => (c a)^2) (fun a _ => RC _) (Qz a0)
   rw [ha0] at hge
   linarith
 · have Yz:∑ a:Fin k → Fin L, (c a)^2 ≤ S0^k:= by
     calc ∑ a:Fin k → Fin L, (c a)^2
         ≤ ∑ a:Fin k → Fin L, ∏ i:Fin k, (g (a i))^2:= by
             refine SN (fun a _ => ?_)
             dsimp [c]; split_ifs
             · rw [Tn]
             · rw [zero_pow (by norm_num:2 ≠ 0)]
               exact SZ (fun i _ => RC _)
       _ = ∏ _i:Fin k, ∑ b:Fin L, (g b)^2:= by rw [Ru]
       _ = S0^k:= by simp [WI]
   have YA:∀ m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1) ≤
       ∑ a ∈ (QR:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
         (∑ b:Fin L, c (UV a m b))^2:= by
     intro m
     let Um:Finset (Fin k → Fin L) :=
       (QR:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩)
     let Sm:Finset (Fin k):= QR.erase m
     have WJ:Sm.card = k-1:= by simp [Sm]
     let W:(Fin k → Fin L) → ℝ:= fun a => ∏ i ∈ Sm, (g (a i))^2
     have Xg:∀ a, 0 ≤ W a:= fun a => SZ (fun i _ => RC _)
     have YB:∑ a ∈ Um, W a = S0^(k-1):= by
       calc ∑ a ∈ Um, W a
           = ∏ _i ∈ Sm, ∑ b:Fin L, (g b)^2:= GW hL1 m (fun _ b => (g b)^2)
         _ = S0^(k-1):= by simp [WI, WJ]
     let Y:(Fin k → Fin L) → ℕ:= fun a => ∑ i ∈ Sm, ((a i).val+1)
     have VT:∀ a ∈ Um, Y a ≤ L-B →
         (∑ b:Fin L, c (UV a m b))^2 = S1^2*W a:= by
       intro a _ hYa
       have VL:∀ b:Fin L, c (UV a m b) =
           g b*∏ i ∈ Sm, g (a i):= by
         intro b
         by_cases hb:b.val < B
         · have YC:∑ i:Fin k, ((UV a m b i).val+1) ≤ L:= by
             rw [← Finset.add_sum_erase _ _ (Qz m)]
             have heq:∑ i ∈ Sm, ((UV a m b i).val+1) = Y a:= by
               refine SM rfl (fun i hi => ?_)
               have hne:i ≠ m:= (QB.mp hi).1
               simp [UX hne]
             simp only [Function.update_self]
             rw [heq]
             omega
           dsimp [c]
           rw [RM YC, ← Td _ _ (Qz m)]
           simp only [Function.update_self]
           congr 1
           refine SU rfl (fun i hi => ?_)
           have hne:i ≠ m:= (QB.mp hi).1
           simp [UX hne]
         · have hgb:g b = 0:= by dsimp [g]; rw [RE hb]
           rw [hgb, Sf]
           dsimp [c]
           split_ifs with hle
           · rw [← Td _ _ (Qz m)]
             simp [Function.update_self, hgb]
           · rfl
       simp_rw [VL]
       rw [← SQ, Xe, RV, ← Tn]
     have YD:S1^2*∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a ≤
         ∑ a ∈ Um, (∑ b:Fin L, c (UV a m b))^2:= by
       rw [SO]
       calc ∑ a ∈ Um.filter (fun a => Y a ≤ L-B), S1^2*W a
           = ∑ a ∈ Um.filter (fun a => Y a ≤ L-B),
               (∑ b:Fin L, c (UV a m b))^2:= by
             refine SM rfl (fun a ha => ?_)
             rw [SL] at ha
             exact (VT a ha.1 ha.2).symm
         _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (UV a m b))^2 :=
             SP (Tg _ _)
               (fun _ _ _ => RC _)
     have YE (i : Fin k) (hi : i ∈ Sm) :
         ∑ a ∈ Um, (((a i).val+1:ℕ):ℝ)*W a = mu*S0^(k-1) := by
       let w (r : Fin k) (b : Fin L) := if r = i then ((b.val+1:ℕ):ℝ)*(g b)^2 else (g b)^2
       have split (a : Fin k → Fin L) : (((a i).val+1:ℕ):ℝ)*W a = ∏ r ∈ Sm, w r (a r) := by
         unfold W
         rw [← Td Sm _ hi, ← Td Sm (fun r => w r (a r)) hi]
         have CH := SU (s₁ := Sm.erase i) (s₂ := Sm.erase i) rfl
           (f := fun r => w r (a r)) (g := fun r => (g (a r))^2)
           (fun r hr => by simp [w, (QB.mp hr).1])
         rw [CH]; simp [w, RJ]
       simp_rw [split]
       rw [GW hL1 m w, ← Td Sm _ hi]
       have CH : (∏ r ∈ Sm.erase i, ∑ b, w r b) = S0^((Sm.erase i).card) := by
         rw [← Tl]
         exact SU rfl (fun r hr => by simp [w, (QB.mp hr).1, WI])
       rw [CH, Finset.card_erase_of_mem hi, WJ]
       simp only [w, ↓reduceIte, Yx, Xf]
       rw [RJ, ← pow_succ']
       congr 2
       omega
     have Wj:∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤ (1/2:ℝ)*S0^(k-1):= by
       let bad := Um.filter (fun a => ¬ Y a ≤ L-B)
       have Wi : 0 < (k:ℝ)*mu := Sd (by positivity) (by linarith)
       have bound : (2*(k:ℝ)*mu)*(∑ a ∈ bad, W a) ≤ (k:ℝ)*(mu*S0^(k-1)) := by
         rw [SO]
         calc
           _ ≤ ∑ a ∈ bad, (Y a:ℝ)*W a := by
             apply SN
             intro a ha
             have hlt : L-B < Y a := SC (SL.mp ha).2
             exact Rx (Yu.trans (by exact_mod_cast hlt.le)) (Xg a)
           _ ≤ ∑ a ∈ Um, (Y a:ℝ)*W a := SP
             (Tg _ _) (fun a _ _ => RA (Uv _) (Xg a))
           _ = ∑ i ∈ Sm, ∑ a ∈ Um, (((a i).val+1:ℕ):ℝ)*W a := by simp only [Y, Nat.cast_sum, SQ]; rw [SW]
           _ = ((k-1:ℕ):ℝ)*(mu*S0^(k-1)) := by rw [SM rfl YE, zST, WJ, RQ]
           _ ≤ _ := Rx (by exact_mod_cast Nat.sub_le k 1) (RA (by linarith : 0 ≤ mu) (Sz (by linarith : 0 ≤ S0) _))
       change (∑ a ∈ bad, W a) ≤ _
       apply le_of_mul_le_mul_left (a := 2*(k:ℝ)*mu) _ (by linarith only [Wi])
       linarith only [bound]
     have Vx:∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a +
         ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a = S0^(k-1):= by
       rw [Finset.sum_filter_add_sum_filter_not, YB]
     have YF:(1/2:ℝ)*S0^(k-1) ≤
         ∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a:= by linarith
     calc (1/2:ℝ)*S1^2*S0^(k-1)
         = S1^2*((1/2:ℝ)*S0^(k-1)):= by ring
       _ ≤ S1^2*∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a :=
           Rw YF (RC S1)
       _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (UV a m b))^2:= YD
   have YG:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)) ≤
       ∑ m:Fin k,
         ∑ a ∈ (QR:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
           (∑ b:Fin L, c (UV a m b))^2:= by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
         = ∑ _m:Fin k, ((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [zST, Tf, Fintype.card_fin, RQ]
       _ ≤ _:= SN (fun m _ => YA m)
   have YH:S0^k = S0*S0^(k-1):= by
     conv_lhs => rw [show k = (k-1)+1 by omega, Sg, RF]
   have hLHS:M_target*(∑ a:Fin k → Fin L, (c a)^2) ≤ (max M_target 0)*S0^k:= by
     have YI:0 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
       SR (fun a _ => RC _)
     calc M_target*(∑ a:Fin k → Fin L, (c a)^2)
         ≤ (max M_target 0)*(∑ a:Fin k → Fin L, (c a)^2) :=
           Rx (Ss _ _) YI
       _ ≤ (max M_target 0)*S0^k :=
           Rw Yz (So _ _)
   have hmid:(max M_target 0)*S0^k <
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):= by
     have YJ:(0:ℝ) < (L:ℝ):= Rd.mpr hL1
     rw [one_div_mul_eq_div, lt_div_iff₀' YJ]
     have YK:0 < S0^(k-1):= SG (by linarith) (k-1)
     have Wi:(0:ℝ) < (k:ℝ):= Rd.mpr hk1
     have Xb:0 < (k:ℝ)*mu*S0*S0^(k-1) :=
       Sd (Sd (Sd Wi (by linarith)) (by linarith)) YK
     have Wr:(L:ℝ)*((max M_target 0)*S0^k) <
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by
       calc (L:ℝ)*((max M_target 0)*S0^k)
           ≤ (4*(k:ℝ)*mu)*((max M_target 0)*S0^k) :=
             Rx Yv
               (RA (So _ _) (Sz (by linarith) k))
         _ = ((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):= by rw [YH]; ring
         _ < ((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1) :=
             mul_lt_mul_of_pos_left (by linarith) Xb
         _ = (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [Xf]; ring
     exact Wr
   have hRHS:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))) ≤
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (QR:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
           (∑ b:Fin L, c (UV a m b))^2 :=
     Rw YG (one_div_nonneg.mpr (Uv L))
   linarith
lemma Os (M_target:ℝ) :
  ∃ (k L:ℕ) (_:1≤ k) (hL:1≤L) (c:(Fin k→Fin L)→ℝ),
    (∀ a,0≤ c a)∧
    (∀ a,L<∑ i:Fin k,((a i).val+1)→c a=0)∧
    0<∑ a:Fin k→Fin L,(c a)^2∧
    M_target*(∑ a:Fin k→Fin L,(c a)^2)<
     (1/(L:ℝ))*∑ m:Fin k,
      ∑ a∈(QR:Finset (Fin k→Fin L)).filter (fun a=> a m=⟨0,hL⟩),
       (∑ b:Fin L,c (UV a m b))^2:=by
 have large:=Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (8*max M_target 0+16)
 obtain ⟨B,hB4,WU⟩:=((Filter.eventually_ge_atTop (4:ℕ)).and large).exists
 have Xc:8*max M_target 0+16<∑ j∈QQ B,(1:ℝ)/((j+1:ℕ):ℝ):=by
  simpa only [Nat.cast_add,Nat.cast_one] using WU
 let k:ℕ:=4*B
 let L:ℕ:=ceil (2*(k:ℝ)*
  ((∑ j∈QQ B,(1:ℝ)/((j+1:ℕ):ℝ))/
   (∑ j∈QQ B,(1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨hk1,hL1,c,hc⟩:=Oq M_target B k L hB4 rfl Xc rfl
 exact ⟨k,L,hk1,hL1,c,hc⟩
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction
def AM:ArithmeticFunction ℝ:=
 ⟨fun n=>(n:ℝ)⁻¹,by simp⟩
lemma GX (a b:ℕ) :
  AM (a*b)=AM a*AM b:=by
 change ((↑(a*b):ℝ))⁻¹=(a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [Uz,mul_inv]
lemma Ot:AM.IsMultiplicative:=
 ⟨by simp [AM],fun {_ _} _=>GX _ _⟩
lemma Ou (f g:ArithmeticFunction ℝ) :
  (f*g).pmul AM=f.pmul AM*g.pmul AM:=by
 ext n
 simp only [TY,TX,SQ]
 refine SM rfl (fun x hx=>?_)
 rw [← (UJ.mp hx).1,GX]
 ring
def Av (W:ℕ):ArithmeticFunction ℝ:=by
 classical
 exact ⟨fun n=>if Squarefree n∧n.Coprime W then ((n.totient:ℝ))⁻¹ else 0,by simp⟩
lemma Ew (W:ℕ):(Av W).IsMultiplicative:=by
 classical
 refine ⟨by simp [Av],?_⟩
 intro a b hab
 change (if Squarefree (a*b)∧(a*b).Coprime W
   then (↑(a*b).totient:ℝ)⁻¹ else 0)=
  (if Squarefree a∧a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0)*
  (if Squarefree b∧b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b)∧(a*b).Coprime W)↔
   (Squarefree a∧a.Coprime W)∧(Squarefree b∧b.Coprime W):=by
  rw [Nat.squarefree_mul hab,Nat.coprime_mul_iff_left]
  tauto
 rw [Nat.totient_mul hab,Uz,mul_inv]
 by_cases ha:Squarefree a∧a.Coprime W
 ·by_cases hb:Squarefree b∧b.Coprime W
  ·rw [RM (hc.mpr ⟨ha,hb⟩),RM ha,RM hb]
  ·rw [RE (fun h=>hb (hc.mp h).2),RM ha,RE hb,RZ]
 ·rw [RE (fun h=>ha (hc.mp h).1),RE ha,Sf]
def Bb (W:ℕ):ArithmeticFunction ℝ:=
 ((μ:ArithmeticFunction ℝ).pmul AM)*Av W
lemma DA (W:ℕ):(Bb W).IsMultiplicative:=
 (isMultiplicative_moebius.intCast.pmul Ot).mul (Ew W)
lemma Ov (W:ℕ) :
  Bb W*AM=Av W:=by
 have YL:(ζ:ArithmeticFunction ℝ).pmul AM=AM:=zeta_pmul _
 have VN:(1:ArithmeticFunction ℝ).pmul AM=1:=by
  ext n
  rw [TY]
  by_cases hn:n=1<;>simp [hn,one_apply,AM]
 have YM:(μ:ArithmeticFunction ℝ).pmul AM*AM=1:=by
  calc
   _=(μ:ArithmeticFunction ℝ).pmul AM*(ζ:ArithmeticFunction ℝ).pmul AM:=by rw [YL]
   _=1:=by rw [← Ou,coe_moebius_mul_coe_zeta,VN]
 rw [Bb,mul_right_comm,YM,RL]
lemma Ow (f g:ArithmeticFunction ℝ) {p:ℕ}
  (hp:p.Prime) (k:ℕ)
  (hf₁:f 1=1) (hf:∀ j:ℕ,2≤ j→f (p^j)=0) :
  (f*g) (p^(k+1))=g (p^(k+1))+f p*g (p^k):=by
 rw [TX,Nat.sum_divisorsAntidiagonal (fun a b=> f a*g b),Nat.sum_divisors_prime_pow hp,
  Finset.sum_range_succ',Finset.sum_range_succ']
 simp only [pow_zero,hf₁,RL,Nat.div_one,Sw]
 have Vg:∑ j∈QQ k,f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1))=0:=by
  exact Tb (fun j _=>by rw [hf _ (by omega),Sf])
 rw [Vg,Sw,pow_one,Sg,Nat.mul_div_cancel _ hp.pos]
 ac_rfl
lemma Ex (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
  Bb W (p^(k+1))=
   Av W (p^(k+1))-AM p*Av W (p^k):=by
 unfold Bb
 rw [Ow _ _ hp k]
 ·rw [TY,intCoe_apply,moebius_apply_prime hp,Int.cast_neg,Int.cast_one]
  ring
 ·rw [TY]
  simp [AM]
 ·intro j hj
  rw [TY,intCoe_apply,moebius_apply_prime_pow hp (by omega),RE (by omega),
   Int.cast_zero,Sf]
lemma Ox (W:ℕ):Av W 1=1:=
 (Ew W).1
lemma Ey (W:ℕ) {p:ℕ} (hp:p.Prime) :
  Av W p=if p∣W then 0 else ((p:ℝ)-1)⁻¹:=by
 classical
 unfold Av
 change (if Squarefree p∧p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0)=_
 rw [Nat.totient_prime hp,Rm hp.one_le,UA]
 by_cases h:p∣W
 ·simp only [RM h,RE (fun hc:Squarefree p∧p.Coprime W=>
   (hp.coprime_iff_not_dvd.mp hc.2) h)]
 ·rw [RE h,RM ⟨hp.squarefree,hp.coprime_iff_not_dvd.mpr h⟩]
lemma Ez (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2≤ k) :
  Av W (p^k)=0:=by
 have hsf:¬ Squarefree (p^k):=by
  rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
  exact fun h=>by omega
 simp [Av,hsf]
lemma EA (W:ℕ) {p:ℕ} (hp:p.Prime) :
  Bb W p=
   if p∣W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 have h:=Ex W hp 0
 simp at h
 rw [h,Ox,RU,Ey W hp]
 change (if p∣W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹=_
 by_cases hd:p∣W
 ·simp [hd]
 ·rw [RE hd,RE hd]
  have hp':(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
  have ha:(p:ℝ)≠0:=by linarith
  have hb:(p:ℝ)-1≠0:=by linarith
  field_simp
  ring
lemma EB (W:ℕ) {p:ℕ} (hp:p.Prime) :
  Bb W (p^2)=
   if p∣W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 rw [show (2:ℕ)=1+1 by rfl,Ex W hp,
  Ez W hp (by decide),pow_one,Ey W hp]
 change 0-(p:ℝ)⁻¹*(if p∣W then 0 else ((p:ℝ)-1)⁻¹)=_
 by_cases hd:p∣W<;>simp [hd,RF]
lemma GY (W:ℕ) {p k:ℕ}
  (hp:p.Prime) (hk:3≤ k):Bb W (p^k)=0:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
 rw [Ex W hp,Ez W hp (by omega),
  Ez W hp (by omega),RZ,St]
lemma EC {f:ℕ→ℝ} {p:ℕ} (hf:∀ k,3≤ k→f (p^k)=0) :
  Summable (fun k:ℕ=> f (p^k))∧
  (∑' k:ℕ,f (p^k))=f 1+f p+f (p^2):=by
 have Vg:∀ k ∉ QQ 3,f (p^k)=0:=
  fun k hk=>hf k (by simpa using hk)
 refine ⟨summable_of_ne_finset_zero Vg,?_⟩
 rw [tsum_eq_sum Vg]
 simp [Tt]
lemma GZ (W:ℕ) {p:ℕ} (hp:p.Prime) :
  (∑' k:ℕ,Bb W (p^k))=
   if p∣W then 1-(p:ℝ)⁻¹ else 1:=by
 rw [(EC (fun _ hk=>GY W hp hk)).2,
  (DA W).1,EA W hp,EB W hp]
 by_cases hd:p∣W<;>simp [hd,sub_eq_add_neg]
lemma Oy {f:ℕ→ℝ} (hf₀:f 0=0) (hf₁:f 1=1)
  (hf:∀ n,0≤ f n) (Vt:∀ {m n},m.Coprime n→f (m*n)=f m*f n)
  {b:ℕ→ℝ} (hb:∀ n,0≤ b n) (hbs:Summable b)
  (hs:∀ p:ℕ,p.Prime→Summable (fun k:ℕ=> f (p^k)))
  (hle:∀ p:ℕ,p.Prime→(∑' k:ℕ,f (p^k))≤1+b p) :
  Summable f:=by
 classical
 refine summable_of_sum_range_le hf (c:=Real.exp (∑' p,b p)) fun N=>?_
 obtain ⟨hsm,Vj⟩:=EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
  hf₁ (fun {m n} h=>Vt h) (fun {p} hp=>by simpa only [QU,RP (hf _)] using hs p hp) N
 have Vc:=hsm.of_norm
 let S:=(QQ N).erase 0
 let e:{n//n∈S} ↪ N.smoothNumbers:=
  ⟨fun n=>⟨n,Nat.mem_smoothNumbers_of_lt
   (Rf (QB.mp n.2).1)
   (QA.mp (Finset.mem_of_mem_erase n.2))⟩,
   fun _ _ h=>Subtype.ext (RI (fun z:N.smoothNumbers=>(z:ℕ)) h)⟩
 have hS:∑ n∈S,f n=∑ n∈S.attach.map e,f n:=by
  rw [Finset.sum_map]
  exact (Finset.sum_attach S f).symm
 have he:∑ n∈QQ N,f n=∑ n∈S,f n:=by
  change _=∑ n∈(QQ N).erase 0,f n
  by_cases hN:0∈QQ N
  ·rw [← Finset.sum_erase_add _ f hN,hf₀,add_zero]
  ·rw [erase_eq_of_notMem hN]
 rw [he,hS]
 calc
  ∑ n∈S.attach.map e,f n≤∑' n:N.smoothNumbers,f n:=
   Vc.sum_le_tsum _ (fun n _=>hf n)
  _=∏ p∈N.primesBelow,∑' k:ℕ,f (p^k):=Vj.tsum_eq
  _≤∏ p∈N.primesBelow,Real.exp (b p):=by
   refine To (fun p _=>tsum_nonneg (fun _=>hf _)) (fun p hp=>?_)
   exact (hle p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [SH] using Real.add_one_le_exp (b p))
  _=Real.exp (∑ p∈N.primesBelow,b p):=by rw [Real.exp_sum]
  _≤_:=exp_le_exp.mpr (hbs.sum_le_tsum _ fun p _=>hb p)
def AN (W n:ℕ):ℝ:=
 |Bb W n| *(n:ℝ)^(1/4:ℝ)
lemma Oz (W n:ℕ):0≤AN W n:=
 RA (RH _) (TA (Uv n) _)
lemma Ha (W:ℕ):AN W 1=1:=by simp [AN,(DA W).1]
lemma OA (W:ℕ) {a b:ℕ} (h:a.Coprime b) :
  AN W (a*b)=AN W a*AN W b:=by
 rw [AN,AN,AN,
  (DA W).2 h,RR,Uz,
  TH (Uv a) (Uv b)]
 ring
lemma Hb (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3≤ k) :
  AN W (p^k)=0:=by
 simp [AN,GY W hp hk]
lemma OB (hW:0<W) {p:ℕ} (hp:p.Prime) :
  (∑' k:ℕ,AN W (p^k))≤
   1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):=by
 rw [(EC (fun _ hk=>Hb W hp hk)).2,
  Ha]
 have hp2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 have hp0:(0:ℝ)< p:=by linarith
 have hp1:(1:ℝ)≤ p:=by linarith
 have ha:(0:ℝ)< p-1:=by linarith
 have Vd:(p:ℝ)^(1/4:ℝ)≤(p:ℝ)^(1/2:ℝ):=
  Tz hp1 (by norm_num)
 have hsq:(((p^2:ℕ):ℝ))^(1/4:ℝ)=(p:ℝ)^(1/2:ℝ):=by
  rw [UP,← TJ,← TQ hp0.le]
  norm_num
 have hnn:0≤(p:ℝ)^(-3/2:ℝ):=TA hp0.le _
 by_cases hd:p∣W
 ·simp [AN,EA W hp,EB W hp,RM hd,abs_neg,Sb (inv_pos.mpr hp0)]
  have hpW:(p:ℝ)≤W:=by exact_mod_cast Rh hW hd
  have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ)=(p:ℝ)*(p:ℝ)^(-3/2:ℝ):=by
   conv_lhs=>rw [← Real.rpow_neg_one,← Ty hp0]
   rw [show (-1:ℝ)+1/2=1+-3/2 by norm_num,Ty hp0,TB]
  have h:=(Rw Vd (inv_nonneg.mpr hp0.le)).trans
   (he.trans_le (Rx (hpW.trans (So (4:ℝ) _)) hnn))
  linarith
 ·rw [show AN W p=
    ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
   rw [AN,EA W hp,RE hd,
    Sb (inv_pos.mpr (Sd hp0 ha))]]
  rw [show AN W (p^2)=
    ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
   rw [AN,EB W hp,RE hd,abs_neg,
    Sb (inv_pos.mpr (Sd hp0 ha)),hsq]]
  have Vk:((p:ℝ)*((p:ℝ)-1))⁻¹≤2*((p:ℝ)^2)⁻¹:=by
   rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (Sd hp0 ha) (sq_pos_of_pos hp0)]
   nlinarith [RA hp0.le (show 0≤(p:ℝ)-2 by linarith)]
  have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ)=(p:ℝ)^(-3/2:ℝ):=by
   rw [← TJ,← TE hp0.le,← Ty hp0]
   norm_num
  have key:=Rx Vk (TA hp0.le (1/2:ℝ))
  rw [RJ,he] at key
  have Vn:=Rw Vd (inv_nonneg.mpr (RA hp0.le ha.le))
  have hmax:=Rx (Ss (4:ℝ) (W:ℝ)) hnn
  linarith
lemma OC (hW:0<W) :
  Summable (AN W):=by
 apply Oy (by simp [AN]) (Ha W)
  (Oz W) (fun h=>OA W h)
  (b:=fun p:ℕ=>max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 ·exact fun n=>RA (RW (by norm_num) (Ss _ _))
   (TA (Uv n) _)
 ·exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
 ·exact fun _ hp=>(EC
   (fun _ hk=>Hb W hp hk)).1
 ·exact fun _ hp=>OB hW hp
lemma Hc (hW:0<W) :
  Summable (fun n:ℕ=>|Bb W n| *(1+QY n)):=by
 refine ((OC hW).mul_left 5).of_nonneg_of_le
  (fun n=>RA (RH _) (by linarith [TO n])) ?_
 intro n
 by_cases hn:n=0
 ·subst n
  simp [AN]
 have hn1:(1:ℝ)≤ n:=by exact_mod_cast Rp.mpr hn
 have hr:=Tz hn1 (show (0:ℝ)≤1/4 by norm_num)
 rw [rpow_zero] at hr
 have hl:=Real.log_natCast_le_rpow_div n (show (0:ℝ)<1/4 by norm_num)
 unfold AN
 rw [mul_left_comm]
 exact Rw (by linarith) (RH _)
lemma Hd (hW:0<W) :
  Summable (fun n:ℕ=>‖Bb W n‖):=by
 refine (Hc hW).of_nonneg_of_le (fun n=>RK _) (fun n=>?_)
 rw [QU]
 conv_lhs=>rw [← RU |Bb W n|]
 exact Rw (by linarith [TO n]) (RH _)
lemma OD (hW:0<W) :
  ∏ p∈W.primeFactors,(1-(p:ℝ)⁻¹)=(W.totient:ℝ)/W:=by
 have Vh:(0:ℝ)<∏ p∈W.primeFactors,(p:ℝ):=
  Ti (fun p hp=>Rd.mpr (Nat.pos_of_mem_primeFactors hp))
 have Wk:(W.totient:ℝ)*(∏ p∈W.primeFactors,(p:ℝ))=
   W*∏ p∈W.primeFactors,((p-1:ℕ):ℝ):=by
  rw [← UG,← UG,← Uz,← Uz,
   Nat.totient_mul_prod_primeFactors]
 calc
  ∏ p∈W.primeFactors,(1-(p:ℝ)⁻¹)=
    ∏ p∈W.primeFactors,((p-1:ℕ):ℝ)/(p:ℝ):=by
   refine SU rfl (fun p hp=>?_)
   rw [Rm (UM hp).one_le,UA]
   have hp0:(p:ℝ)≠0:=UF.mpr (UM hp).ne_zero
   field_simp
  _=(W.totient:ℝ)/W:=by
   rw [Finset.prod_div_distrib]
   exact (div_eq_div_iff Vh.ne' (UF.mpr hW.ne')).mpr (by linarith only [Wk])
open Filter
open scoped Topology
lemma OE (hW:0<W) :
  (∑' n:ℕ,Bb W n)=(W.totient:ℝ)/W:=by
 have ht:=(DA W).eulerProduct (Hd hW)
 have he:(fun N:ℕ=>∏ p∈N.primesBelow,∑' k:ℕ,Bb W (p^k))
   =ᶠ[atTop] (fun _=>(W.totient:ℝ)/W):=by
  filter_upwards [eventually_gt_atTop W] with N hN
  rw [← OD hW]
  have Vc:W.primeFactors ⊆ N.primesBelow:=by
   intro p hp
   obtain ⟨hpp,hd,_⟩:=UR.mp hp
   exact Nat.mem_primesBelow.mpr ⟨(Rh hW hd).trans_lt hN,hpp⟩
  calc
   ∏ p∈N.primesBelow,∑' k:ℕ,Bb W (p^k)=
     ∏ p∈W.primeFactors,∑' k:ℕ,Bb W (p^k):=by
    symm
    refine Finset.prod_subset Vc (fun p hp hpW=>?_)
    have hpp:=Nat.prime_of_mem_primesBelow hp
    rw [GZ W hpp,
     RE (fun hd=>hpW (UR.mpr ⟨hpp,hd,hW.ne'⟩))]
   _=_:=SU rfl (fun p hp=>by
    obtain ⟨hpp,hd,_⟩:=UR.mp hp
    rw [GZ W hpp,RM hd])
 exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)
lemma OF (N:ℕ) :
  ∑ n∈QP 0 N,AM n=(harmonic N:ℝ):=by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
 rfl
lemma OG (hx:1≤ x) {n:ℕ} (hn:0< n) :
  |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-QY x|≤1+QY n:=by
 have hn':(0:ℝ)< n:=Rd.mpr hn
 by_cases h:1≤ x/(n:ℝ)
 ·have hlo:=log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
  have hhi:=harmonic_floor_le_one_add_log (x/(n:ℝ)) h
  rw [Real.log_div (show x≠0 by positivity) hn'.ne'] at hlo hhi
  rw [Sp]
  constructor<;>linarith [TO n]
 ·have Vo:x/(n:ℝ)<1:=SC h
  have VF:⌊x/(n:ℝ)⌋₊=0:=Nat.floor_eq_zero.mpr Vo
  have hle:x≤(n:ℝ):=by
   have:=(div_lt_iff₀ hn').mp Vo
   linarith
  simp [VF,Rat.cast_zero,abs_neg]
  rw [RP (QV hx)]
  linarith [TC (by positivity:0< x) hle]
lemma He (hW:0<W) :
  ∃ C:ℝ,∀ x:ℝ,1≤ x→
   |(∑ d∈QP 0 ⌊x⌋₊,Av W d) -
    (W.totient:ℝ)/W*QY x|≤C:=by
 let g:=Bb W
 have hg:=Hc hW
 refine ⟨∑' n:ℕ,|g n| *(1+QY n),fun x hx=>?_⟩
 let F:ℕ→ℝ:=fun n=> g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀ n ∉ QP 0 ⌊x⌋₊,F n=0:=by
  intro n hn
  by_cases hn₀:n=0
  ·simp [F,g,hn₀]
  ·have hgt:⌊x⌋₊< n:=by
    have:=Rf hn₀
    simp only [QT] at hn
    omega
   have hlt:=(Nat.floor_lt (by positivity:0≤ x)).mp hgt
   have Vo:x/(n:ℝ)<1:=by
    rw [div_lt_iff₀ (Rd.mpr (Rf hn₀)),RL]
    exact hlt
   simp [F,Nat.floor_eq_zero.mpr Vo]
 have he:(∑ d∈QP 0 ⌊x⌋₊,Av W d)=∑' n,F n:=by
  rw [tsum_eq_sum hz,← Ov W,sum_Ioc_mul_eq_sum_sum]
  refine SM rfl (fun n _=>?_)
  change _=g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
  rw [OF,Nat.floor_div_natCast]
 have Vj:=(Hd hW).of_norm.mul_right (QY x)
 rw [he,← OE hW,← tsum_mul_right]
 rw [← (summable_of_ne_finset_zero hz).tsum_sub Vj]
 have Vw:∀ n:ℕ,
   ‖F n-g n*QY x‖≤|g n| *(1+QY n):=by
  intro n
  rw [QU]
  rw [← mul_sub,RR]
  by_cases hn:n=0
  ·simp [g,hn]
  exact Rw (OG hx (Rf hn)) (RH _)
 have hn:=hg.of_nonneg_of_le (fun n=>RK _) Vw
 rw [← QU]
 exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum Vw hg)
lemma OH (hd:0< d) (hdN:d≤N) :
  (N:ℝ)/(d:ℝ)≤2*((N/d:ℕ):ℝ):=by
 have hd':(0:ℝ)< d:=Rd.mpr hd
 rw [Sa hd']
 have hq:1≤N/d:=(Rr hd).mpr (by simpa using hdN)
 have hdq:d≤N/d*d:=by simpa using Nat.mul_le_mul_right d hq
 have Vr:=Rn N hd
 have WY:=Rt N d
 have hle:N≤2*(N/d*d):=by
  rw [RF d (N/d)] at WY
  omega
 exact_mod_cast (show N≤2*(N/d)*d by rwa [RJ])
lemma OI (N:ℕ) (hN:0<N) :
  ∑ p∈(QP 0 N).filter Nat.Prime,QY p/(p:ℝ)≤2*QY N:=by
 classical
 have he:∑ d∈QP 0 N,TT d*((N/d:ℕ):ℝ)=
   ∑ n∈QP 0 N,QY n:=by
  rw [← sum_Ioc_mul_zeta_eq_sum,vonMangoldt_mul_zeta]
  rfl
 have hN':(0:ℝ)<N:=Rd.mpr hN
 apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ hN'
 rw [SO]
 calc
  ∑ p∈(QP 0 N).filter Nat.Prime,(N:ℝ)*(QY p/(p:ℝ))≤
    ∑ d∈QP 0 N,2*(TT d*((N/d:ℕ):ℝ)):=by
   refine (SN (fun p hp=>?_)).trans
    (SP (Tg _ _) (fun d _ _=>
     RA (by norm_num) (RA TV (Uv _))))
   obtain ⟨hpd,Vf⟩:=SL.mp hp
   rw [← mul_div_assoc,RF (N:ℝ),mul_div_assoc,← vonMangoldt_apply_prime Vf]
   have h:=Rw
    (OH Vf.pos (QT.mp hpd).2) (TV (n:=p))
   simpa only [mul_left_comm (TT p) 2] using h
  _=2*∑ n∈QP 0 N,QY n:=by rw [← SO,he]
  _≤(N:ℝ)*(2*QY N):=by
   have h:=SN (s:=QP 0 N) (g:=fun _=>QY N)
    (fun n hn=>TC (Rd.mpr (QT.mp hn).1)
     (UB.mpr (QT.mp hn).2))
   simp [zST,Nat.card_Ioc,RQ] at h
   linarith
lemma OJ {ι:Type*} [DecidableEq ι] (S:Finset ι)
  (w L:ι→ℝ) (hw:∀ i∈S,0≤ w i) :
  ∑ t∈S.powerset,(∏ i∈t,w i)*(∑ i∈t,L i)=
   (∏ i∈S,(1+w i))*∑ i∈S,w i*L i/(1+w i):=by
 induction S using Finset.induction_on with
 | empty=>simp
 | insert a S ha ih=>
  rw [Finset.sum_powerset_insert ha,Tj ha,Tx ha]
  have YN:∀ t∈S.powerset,
    (∏ i∈insert a t,w i)*(∑ i∈insert a t,L i)=
     w a*((∏ i∈t,w i)*(∑ i∈t,L i))+w a*L a*(∏ i∈t,w i):=by
   intro t ht
   have hat:a ∉ t:=fun h=>ha (Tp.mp ht h)
   rw [Tj hat,Tx hat]
   ring
  rw [SM rfl YN,SX,← SO,← SO,
   ih (fun i hi=>hw i (QM hi)),← prod_one_add]
  have hn:1+w a≠0:=by linarith [hw a (QJ a S)]
  have YO:(1+w a)*(w a*L a/(1+w a))=w a*L a:=by field_simp
  conv_rhs=>
   rw [RF (1+w a) (∏ i∈S,(1+w i)),RJ,mul_add,YO]
  ring
lemma Hf {s:Finset ℕ} (Vf:∀ p∈s,p.Prime) (hW:∀ p∈s,¬ p∣W) :
  Av W (∏ p∈s,p)=∏ p∈s,((p:ℝ)-1)⁻¹:=by
 rw [(Ew W).map_prod_of_prime s Vf]
 exact SU rfl (fun p hp=>by rw [Ey W (Vf p hp),RE (hW p hp)])
lemma OK (hp:∀ p∈T,p.Prime) (hc:∀ p∈T,¬ p∣W) {x:ℝ} :
  ∑ s∈T.powerset.filter (fun s:Finset ℕ=>(∏ p∈s,(p:ℝ))≤ x),
    ∏ p∈s,((p:ℝ)-1)⁻¹≤
   ∑ d∈QP 0 ⌊x⌋₊,Av W d:=by
 classical
 let S:=T.powerset.filter (fun s:Finset ℕ=>(∏ p∈s,(p:ℝ))≤ x)
 let g:Finset ℕ→ℕ:=fun s=>∏ p∈s,p
 have Vf:∀ s∈S,∀ p∈s,p.Prime:=
  fun s hs p hps=>hp p (Tp.mp (SL.mp hs).1 hps)
 have hg:Set.InjOn g S:=by
  intro s hs t ht he
  simpa only [g,UO (Vf s hs),UO (Vf t ht)]
   using RI Nat.primeFactors he
 have Vc:S.image g ⊆ QP 0 ⌊x⌋₊:=by
  intro a ha
  rcases QC.mp ha with ⟨s,hs,rfl⟩
  refine QT.mpr ⟨Ti (fun p hp=>(Vf s hs p hp).pos),UQ ?_⟩
  rw [show g s=∏ p∈s,p from rfl,UG]
  exact (SL.mp hs).2
 calc
  _=∑ s∈S,Av W (g s):=by
   refine SM rfl (fun s hs=>?_)
   exact (Hf (Vf s hs) (fun p hp=>
    hc p (Tp.mp (SL.mp hs).1 hp))).symm
  _=∑ a∈S.image g,Av W a:=(Tc hg).symm
  _≤_:=SP Vc (fun n _ _=>by
   change 0≤ if Squarefree n∧n.Coprime W then (n.totient:ℝ)⁻¹ else 0
   split<;>positivity)
lemma Hg {W:ℕ} (hW:0<W) :
  ∃ C:ℝ,∀ R:ℝ,2≤R→
   ∏ p∈((QP 0 ⌊R⌋₊).filter fun p=> p.Prime∧¬ p∣W),
      (1+((p:ℝ)-1)⁻¹)≤
    8*((W.totient:ℝ)/W)*QY R+C:=by
 classical
 obtain ⟨C,hC⟩:=He hW
 refine ⟨2*C,fun R hR=>?_⟩
 let T:=(QP 0 ⌊R⌋₊).filter fun p=> p.Prime∧¬ p∣W
 let w:ℕ→ℝ:=fun p=>((p:ℝ)-1)⁻¹
 let A:=∏ p∈T,(1+w p)
 let weight:Finset ℕ→ℝ:=fun s=>∏ p∈s,w p
 let value:Finset ℕ→ℝ:=fun s=>∏ p∈s,(p:ℝ)
 have hp:∀ p∈T,p.Prime:=fun p hp=>(SL.mp hp).2.1
 have hc:∀ p∈T,¬ p∣W:=fun p hp=>(SL.mp hp).2.2
 have hw:∀ p∈T,0≤ w p:=by
  intro p h
  have h':(2:ℝ)≤ p:=by exact_mod_cast (hp p h).two_le
  exact inv_nonneg.mpr (by linarith)
 have hA:0≤A:=SZ (fun p h=>by linarith [hw p h])
 have YP:∑ s∈T.powerset,weight s=A:=(prod_one_add T).symm
 have hm:∑ s∈T.powerset,weight s*QY (value s)=
   A*∑ p∈T,QY p/(p:ℝ):=by
  calc
   _=∑ s∈T.powerset,weight s*(∑ p∈s,QY p):=by
    refine SM rfl (fun s hs=>?_)
    rw [Real.log_prod (fun p h=>UF.mpr
      (hp p (Tp.mp hs h)).ne_zero)]
   _=A*∑ p∈T,w p*QY p/(1+w p):=
    OJ T w (fun p=>QY p) hw
   _=_:=by
    congr 1
    refine SM rfl (fun p h=>?_)
    have h2:(2:ℝ)≤ p:=by exact_mod_cast (hp p h).two_le
    change ((p:ℝ)-1)⁻¹*QY p/(1+((p:ℝ)-1)⁻¹)=_
    have he:1+((p:ℝ)-1)⁻¹=p/((p:ℝ)-1):=by
      field_simp [show (p:ℝ)-1≠0 by linarith]
      ring
    rw [he]
    field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
 have Vb:0<QY R:=QW (by linarith)
 have YQ:∑ p∈T,QY p/(p:ℝ)≤2*QY R:=by
  have hN1:1≤⌊R⌋₊:=UQ (by norm_num; linarith)
  have hs:T ⊆ (QP 0 ⌊R⌋₊).filter Nat.Prime:=
   fun p h=>SL.mpr ⟨mem_of_mem_filter p h,hp p h⟩
  exact (SP hs (fun p _ _=>
   Sh (TO p) (Uv _))).trans
   ((OI ⌊R⌋₊ hN1).trans (Rw
    (TC (Rd.mpr hN1) (Uw (by linarith))) (by norm_num)))
 let bad:=T.powerset.filter (fun s=>¬ value s≤R^4)
 have Wj:∑ s∈bad,weight s≤A/2:=by
  have hh:(4*QY R)*∑ s∈bad,weight s≤A*(2*QY R):=by
   rw [SO]
   calc
    _≤∑ s∈bad,weight s*QY (value s):=by
      refine SN (fun s hs=>?_)
      obtain ⟨hS,hlt⟩:=SL.mp hs
      have hlt':=SC hlt
      have Vd:0<R^(4:ℕ):=by positivity
      have hle:=TC Vd hlt'.le
      rw [QX] at hle
      rw [RF (4*QY R)]
      exact Rw hle
       (SZ (fun p hp=>hw p (Tp.mp hS hp)))
    _≤∑ s∈T.powerset,weight s*QY (value s):=by
      refine SP (Tg _ _) (fun s hs _=>?_)
      have hsT:=Tp.mp hs
      refine RA (SZ (fun p hp=>hw p (hsT hp))) (QV ?_)
      exact Finset.one_le_prod (fun p h=>by exact_mod_cast (hp p (hsT h)).one_le)
    _≤_:=hm.trans_le (Rw YQ hA)
  apply le_of_mul_le_mul_left (a:=4*QY R) _ (by positivity)
  calc
     _≤_:=hh
     _=_:=by ring
 have Vx:(∑ s∈T.powerset.filter (fun s=>value s≤R^4),weight s)+
   (∑ s∈bad,weight s)=A:=by
  rw [show bad=T.powerset.filter (fun s=>¬ value s≤R^4) from rfl,
   Finset.sum_filter_add_sum_filter_not,YP]
 have Vd:(1:ℝ)≤R^(4:ℕ):=SE (by linarith)
 have Vn:=OK (W:=W) (x:=R^4) hp hc
 have VS:=(Sp.mp (hC (R^(4:ℕ)) Vd)).2
 rw [QX] at VS
 linarith only [Wj,Vx,Vn,VS]
lemma OL {ι:Type*} (s:Finset ι) (f g:ι→ℝ) :
  |(∏ i∈s,f i)-∏ i∈s,g i|≤
   (∏ i∈s,(|g i|+|f i-g i|))-∏ i∈s,|g i|:=by
 classical
 induction s using Finset.induction with
 | empty=>simp
 | insert a s ha ih=>
  rw [Tj ha,Tj ha,Tj ha,Tj ha]
  let D:=(∏ i∈s,(|g i|+|f i-g i|))-∏ i∈s,|g i|
  have ha':|f a|≤|g a|+|f a-g a|:=by
   have h:=abs_add_le (g a) (f a-g a)
   rwa [show g a+(f a-g a)=f a by ring] at h
  have YR:f a*(∏ i∈s,f i)-g a*(∏ i∈s,g i)=
    f a*((∏ i∈s,f i)-∏ i∈s,g i)+(f a-g a)*(∏ i∈s,g i):=by ring
  rw [YR]
  calc
   _≤|f a*((∏ i∈s,f i)-∏ i∈s,g i)|+
     |(f a-g a)*(∏ i∈s,g i)|:=abs_add_le _ _
   _≤(|g a|+|f a-g a|)*D+|f a-g a| *(∏ i∈s,|g i|):=by
    rw [RR,RR,Finset.abs_prod]
    exact RB (RG ha' ih (RH _) (add_nonneg (RH _) (RH _))) RN
   _=_:=by unfold D; ring
lemma OM {ι:Type*} (s:Finset ι) (b δ:ι→ℝ)
  (hb:∀ i∈s,1≤ b i) (hδ:∀ i∈s,0≤δ i) :
  (∏ i∈s,(b i+δ i))-∏ i∈s,b i≤
   (∏ i∈s,b i)*(Real.exp (∑ i∈s,δ i)-1):=by
 apply sub_le_iff_le_add.mpr
 rw [mul_sub,RU,Sl,Real.exp_sum,← Tm]
 refine To (fun i hi=>by linarith [hb i hi,hδ i hi]) (fun i hi=>?_)
 calc
  b i+δ i≤ b i*(1+δ i):=by nlinarith [RA (Sk.mpr (hb i hi)) (hδ i hi)]
  _≤_:=Rw
   (by simpa [SH] using Real.add_one_le_exp (δ i)) (by linarith [hb i hi])
lemma ON {α:ι→Type*} [∀ i,Fintype (α i)] (f g:∀ i,α i→ℝ)
  (w:(∀ i,α i)→ℝ) (C:ℝ) (hC₀:0≤C) (hC:∀ a,|w a|≤C)
  (b δ:ι→ℝ) (hb:∀ i,b i=∑ a:α i,|g i a|)
  (hδ:∀ i,δ i=∑ a:α i,|f i a-g i a|) (hb₁:∀ i,1≤ b i) :
  |(∑ a:∀ i,α i,w a*∏ i,f i (a i)) -
   ∑ a:∀ i,α i,w a*∏ i,g i (a i)|≤
   C*(∏ i,b i)*(Real.exp (∑ i,δ i)-1):=by
 classical
 let u:(∀ i,α i)→ℝ:=fun a=>
  (∏ i,(|g i (a i)|+|f i (a i)-g i (a i)|))-∏ i,|g i (a i)|
 have hu:∀ a,|(∏ i,f i (a i))-∏ i,g i (a i)|≤ u a:=
  fun a=>OL QR (fun i=> f i (a i)) (fun i=> g i (a i))
 have Vv:∑ a:∀ i,α i,u a≤(∏ i,b i)*(Real.exp (∑ i,δ i)-1):=by
  simp only [u,Ta]
  rw [← Ru (fun i (a:α i)=>|g i a|+|f i a-g i a|),
   ← Ru (fun i (a:α i)=>|g i a|)]
  simp only [SX,← hb,← hδ]
  exact OM _ _ _ (fun i _=>hb₁ i)
   (fun i _=>hδ i ▸ SR (fun _ _=>RH _))
 rw [← Ta]
 calc
  _≤∑ a:∀ i,α i,|w a*(∏ i,f i (a i))-w a*(∏ i,g i (a i))|:=
   Ts _ _
  _≤∑ a:∀ i,α i,C*u a:=by
   refine SN (fun a _=>?_)
   rw [← mul_sub,RR]
   exact RG (hC a) (hu a) (RH _) hC₀
  _≤_:=by rw [← SO,RJ]; exact Rw Vv hC₀
lemma OO (D n:ℕ) (hD:0<D) :
  ∑ j∈QQ n,((D+j+1:ℕ):ℝ)⁻¹^2≤(D:ℝ)⁻¹:=by
 have YS:∑ j∈QQ n,((D+j+1:ℕ):ℝ)⁻¹^2≤
   (D:ℝ)⁻¹-((D+n:ℕ):ℝ)⁻¹:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw [Tt]
   have ha:(0:ℝ)<((D+n:ℕ):ℝ):=by positivity
   have hb:(0:ℝ)<((D+n+1:ℕ):ℝ):=by positivity
   have he:((D+n:ℕ):ℝ)⁻¹-((D+n+1:ℕ):ℝ)⁻¹=
     ((D+n:ℕ):ℝ)⁻¹*((D+n+1:ℕ):ℝ)⁻¹:=by
    field_simp
    push_cast
    ring
   have VK:=
    inv_anti₀ ha (UB.mpr (Rk _))
   have WH:=Rx VK (inv_nonneg.mpr hb.le)
   rw [← he,← sq] at WH
   rw [show D+(n+1)=D+n+1 by omega]
   exact (RB ih WH).trans_eq (by ring)
 exact YS.trans (sub_le_self _ (inv_nonneg.mpr (Uv _)))
def Ap {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι:=
 m.elim a (fun i=> a.erase i)
lemma ED {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) :
  Ap m a ⊆ a:=by
 cases m with
 | none=>exact Finset.Subset.rfl
 | some i=>exact Finset.erase_subset _ _
def Bp {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (ab:Finset ι×Finset ι):ℝ:=
 if ab.1.card≤1∧ab.2.card≤1 then
  let a:=Ap m ab.1
  let b:=Ap m ab.2
  let q:=m.elim p (fun _=> p-1)
  ((p-1)⁻¹)^(ab.1.card+ab.2.card)*
   (1+(p^2*(a∩b).card-p*(a.card+b.card:ℕ))/q)
 else 0
def Bc {ι:Type*} [DecidableEq ι] (w:ℝ) (m:Option ι) (ab:Finset ι×Finset ι):ℝ:=
 if Ap m ab.1=Ap m ab.2 then
  w^(ab.1.card+ab.2.card-(Ap m ab.1).card)
 else 0
lemma OP {ι:Type*} [DecidableEq ι] {p:ℝ} (hp:3≤ p) (m:Option ι) (ab:Finset ι×Finset ι) :
  |Bp p m ab-Bc ((p-1)⁻¹) m ab|≤
   2*(((p-1)⁻¹)^(2:ℕ)):=by
 obtain ⟨a,b⟩:=ab
 let w:=(p-1)⁻¹
 let a':=Ap m a
 let b':=Ap m b
 let q:=m.elim p (fun _=> p-1)
 have hq:0< q:=by cases m<;>dsimp [q]<;>linarith
 have hw₀:0< w:=inv_pos.mpr (by linarith)
 have hw₁:w≤1:=inv_le_one_of_one_le₀ (by linarith)
 have ha:a'.card≤ a.card:=QD (ED _ _)
 have hb:b'.card≤ b.card:=QD (ED _ _)
 have hia:(a'∩b').card≤ a'.card:=QD Finset.inter_subset_left
 have hib:(a'∩b').card≤ b'.card:=QD Finset.inter_subset_right
 have VZ:0≤ w^2:=RC w
 change |(if a.card≤1∧b.card≤1 then
   w^(a.card+b.card)*
    (1+(p^2*(a'∩b').card-p*(a'.card+b'.card:ℕ))/q)
   else 0) -
  (if a'=b' then w^(a.card+b.card-a'.card) else 0)|≤2*w^2
 by_cases Wl:a.card≤1∧b.card≤1
 ·rw [RM Wl]
  obtain Vg | VN | WK:a'.card+b'.card=0∨a'.card+b'.card=1∨
    a'.card+b'.card=2:=by omega
  ·have ha₀:a'.card=0:=by omega
   have hb₀:b'.card=0:=by omega
   have he:a'=b':=(Finset.card_eq_zero.mp ha₀).trans (Finset.card_eq_zero.mp hb₀).symm
   have hi:(a'∩b').card=0:=by omega
   rw [Vg,hi,RM he,ha₀]
   simp
   linarith only [VZ]
  ·have hi:(a'∩b').card=0:=by omega
   have he:a'≠b':=by intro he; rw [he] at VN; omega
   simp [VN,hi,RE he,RR,Sb (SG hw₀ _)]
   have VE:|1+-p/q|≤ w:=by
    cases m with
    | none=>dsimp [q]; rw [neg_div,div_self (by linarith),add_neg_cancel,abs_zero]; exact hw₀.le
    | some i=>
     change |1+-p/(p-1)|≤(p-1)⁻¹
     have heq:1+-p/(p-1)=-(p-1)⁻¹:=by
      field_simp [show p-1≠0 by linarith]
      ring
     rw [heq,abs_neg,Sb hw₀]
   have Vu:2≤ a.card+b.card+1:=by omega
   calc
    _≤ w^(a.card+b.card)*w:=Rw VE (by positivity)
    _=w^(a.card+b.card+1):=(Sg _ _).symm
    _≤ w^2:=pow_le_pow_of_le_one hw₀.le hw₁ Vu
    _≤_:=by linarith
  ·have ha₁:a'.card=1:=by omega
   have hb₁:b'.card=1:=by omega
   have hab:a.card+b.card=2:=by omega
   rw [WK,hab,ha₁]
   norm_num only [Nat.reduceSubDiff,pow_one,Nat.cast_ofNat]
   by_cases he:a'=b'
   ·have hi:(a'∩b').card=1:=by rw [he,Finset.inter_self,hb₁]
    rw [RM he,hi,UA,RU]
    have hwi:w^2*(p-1)=w:=by
     unfold w
     field_simp [show p-1≠0 by linarith]
    have heq:w^2*(1+(p^2-p*2)/q)-w=
      w^2*(1+(p^2-p*2)/q-(p-1)):=by
     rw [mul_sub,hwi]
    rw [heq,RR,RP VZ]
    have VE:|1+(p^2-p*2)/q-(p-1)|≤1:=by
     have hp':0< p-1:=by linarith
     cases m<;>dsimp [q]<;>rw [Sp]<;>constructor<;>
      field_simp [show 0< p by linarith,hp']<;>nlinarith
    exact (Rw VE VZ).trans (by linarith)
   ·have hi:(a'∩b').card=0:=by
     by_contra h
     exact he ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega :
      a'.card≤(a'∩b').card)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega :
       b'.card≤(a'∩b').card)))
    rw [RE he,hi,UI,RZ,zero_sub,St,RR,RP VZ]
    have Xh:1≤ p/q∧p/q≤3/2:=by
     have hlo:q≤ p:=by cases m<;>dsimp [q]<;>linarith
     have hhi:p≤3/2*q:=by cases m<;>dsimp [q]<;>linarith
     exact ⟨(Sc hq).mpr (by simpa using hlo),(Sa hq).mpr hhi⟩
    have VE:|1+-(p*2)/q|≤2:=by
     rw [neg_div,RF p (2:ℝ),mul_div_assoc,Sp]
     constructor<;>linarith [Xh.1,Xh.2]
    simpa only [RF (w^2)] using Rw VE VZ
 ·rw [RE Wl]
  by_cases he:a'=b'
  ·have Vu:2≤ a.card+b.card-a'.card:=by
    rw [← he] at hb
    omega
   rw [RM he,zero_sub,abs_neg,Sb (SG hw₀ _)]
   exact (pow_le_pow_of_le_one hw₀.le hw₁ Vu).trans (by linarith)
  ·rw [RE he,St,abs_zero]
   positivity
lemma OQ {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0≤ w)
  (m:Option ι) (ab:Finset ι×Finset ι):0≤Bc w m ab:=by
 unfold Bc
 split
 ·exact Sz hw _
 ·exact RN
lemma EE (w:ℝ) :
  (∑ a:Finset ι,w^a.card)=(1+w)^Fintype.card ι:=by
 calc
  _=∑ a∈(QR:Finset ι).powerset,∏ _i∈a,w:=by simp only [Finset.powerset_univ,Tl]
  _=∏ _i:ι,(1+w):=(prod_one_add _).symm
  _=_:=by rw [Tl,Tf]
lemma OR {ι:Type*} [DecidableEq ι] (i:ι) (a b:Finset ι) :
  b.erase i=a.erase i↔b=a.erase i∨b=insert i (a.erase i):=by
 constructor
 ·intro h
  by_cases hi:i∈b
  ·right
   rw [← h,Finset.insert_erase hi]
  ·left
   simpa only [erase_eq_of_notMem hi] using h
 ·rintro (h | h)
  ·rw [h,Finset.erase_idem]
  ·rw [h,Finset.erase_insert (Finset.notMem_erase _ _)]
lemma OS (w:ℝ) (m:Option ι) (a:Finset ι) :
  (∑ b:Finset ι,Bc w m (a,b))=
   w^a.card*m.elim 1 (fun _=>1+w):=by
 classical
 cases m with
 | none=>
  simp [Option.elim_none]
  rw [sum_eq_single a]
  ·simp [Bc,Ap]
  ·intro b _ hb
   exact RE (Ne.symm hb)
  ·simp
 | some i=>
  let a₀:=a.erase i
  let a₁:=insert i a₀
  have h₀:i ∉ a₀:=Finset.notMem_erase _ _
  have h₁:i∈a₁:=QJ _ _
  have hne:a₀≠a₁:=fun he=>h₀ (he.symm ▸ h₁)
  have he₀:a₀.erase i=a₀:=erase_eq_of_notMem h₀
  have he₁:a₁.erase i=a₀:=Finset.erase_insert h₀
  have Vl:a₁.card=a₀.card+1:=Finset.card_insert_of_notMem h₀
  rw [← Tk (s₁:={a₀,a₁}) (s₂:=QR) (subset_univ _)]
  ·rw [Tx (by simpa using hne),Finset.sum_singleton]
   change (if a₀=a₀.erase i then w^(a.card+a₀.card-a₀.card) else 0)+
    (if a₀=a₁.erase i then w^(a.card+a₁.card-a₀.card) else 0)=
    w^a.card*(1+w)
   rw [RM he₀.symm,RM he₁.symm,Vl,
    show a.card+(a₀.card+1)-a₀.card=a.card+1 by omega,
    Rs,Sg,mul_add,RU]
  ·intro b _ hb
   apply RE
   intro h
   have he:b.erase i=a.erase i:=h.symm
   exact hb (by simpa [a₀,a₁] using (OR i a b).mp he)
lemma OT {w:ℝ} (hw:0≤ w)
  (m:Option ι) :
  (∑ ab:Finset ι×Finset ι,|Bc w m ab|)=
   (1+w)^(Fintype.card ι+m.elim 0 (fun _=>1)):=by
 simp only [RP (OQ hw _ _),UU,
  OS,← SQ,EE]
 cases m<;>simp [Sg]
lemma OU {p:ℝ} (hp:3≤ p)
  (m:Option ι) :
  (∑ ab:Finset ι×Finset ι,|Bp p m ab-Bc ((p-1)⁻¹) m ab|)≤
   2*((Fintype.card (Finset ι×Finset ι):ℕ):ℝ)*((p-1)⁻¹)^(2:ℕ):=by
 calc
  _≤∑ _ab:Finset ι×Finset ι,2*((p-1)⁻¹)^(2:ℕ):=
   SN (fun ab _=>OP hp m ab)
  _=_:=by rw [zST,Tf,RQ]; ring
lemma OV (D N:ℕ) (hD:0<D) :
  (∑ j∈QP D N,((j:ℝ)⁻¹)^2)≤(D:ℝ)⁻¹:=by
 have he:(∑ j∈QP D N,((j:ℝ)⁻¹)^2)=
   ∑ j∈QQ (N-D),(((D+j+1:ℕ):ℝ)⁻¹)^2:=by
  symm
  refine Tw (fun j=>D+j+1) (fun j=> j-(D+1)) ?_ ?_ ?_ ?_ ?_
  ·intro j hj
   have hj':=QA.mp hj
   exact QT.mpr ⟨by omega,by omega⟩
  ·intro j hj
   obtain ⟨hl,hu⟩:=QT.mp hj
   exact QA.mpr (by omega)
  ·intro j _
   omega
  ·intro j hj
   obtain ⟨hl,_⟩:=QT.mp hj
   omega
  ·intro _ _
   rfl
 rw [he]
 exact OO D (N-D) hD
def Ae (W:ℕ) (R:ℝ):Finset ℕ:=
 (QP 0 ⌊R⌋₊).filter (fun p=> p.Prime∧¬ p∣W)
lemma Bj (hp:p∈Ae W R) :
 p.Prime:=(SL.mp hp).2.1
lemma CF (hp:p∈Ae W R) :
 ¬ p∣W:=(SL.mp hp).2.2
def Ao (p:ℕ):ℝ:=((p:ℝ)-1)⁻¹
lemma CQ (hp:p.Prime):0≤Ao p:=by
 have hp₂:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 exact inv_nonneg.mpr (by linarith)
lemma OW {D W:ℕ} (hD:0<D)
  (hW:∀ p≤D,p.Prime→p∣W) (R:ℝ) :
  ∑ p∈Ae W R,(Ao p)^2≤4/(D:ℝ):=by
 have Vc:Ae W R ⊆ QP D ⌊R⌋₊:=by
  intro p hp
  have Vi:=SC (fun h=>CF hp (hW p h (Bj hp)))
  exact QT.mpr ⟨Vi,(QT.mp (mem_of_mem_filter p hp)).2⟩
 have Vw:∀ p∈Ae W R,(Ao p)^2≤4*((p:ℝ)⁻¹)^2:=by
  intro p hp
  have hp₂:(2:ℝ)≤ p:=by exact_mod_cast (Bj hp).two_le
  have hp₀:(0:ℝ)< p:=by linarith
  have hle:Ao p≤2*(p:ℝ)⁻¹:=by
   unfold Ao
   rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (by linarith) hp₀,RL]
   linarith
  have hs:=Sn (CQ (Bj hp)) hle 2
  exact hs.trans_eq (by ring)
 calc
  _≤∑ p∈Ae W R,4*((p:ℝ)⁻¹)^2:=SN Vw
  _≤∑ p∈QP D ⌊R⌋₊,4*((p:ℝ)⁻¹)^2:=
   SP Vc (fun _ _ _=>by positivity)
  _≤_:=by
   rw [← SO,RY]
   exact Rw (OV D ⌊R⌋₊ hD) (by norm_num)
lemma OX {D W:ℕ} (hD:2≤D) (hW:∀ p≤D,p.Prime→p∣W) (R:ℝ) (m:Option ι)
  (v:(Ae W R→Finset ι×Finset ι)→ℝ) {C:ℝ} (hC:0≤C)
  (hv:∀ a,|v a|≤C) :
  |(∑ a:Ae W R→Finset ι×Finset ι,v a*∏ p:Ae W R,Bp p m (a p)) -
   ∑ a:Ae W R→Finset ι×Finset ι,
    v a*∏ p:Ae W R,Bc (Ao p) m (a p)|≤
  C*(∏ p∈Ae W R,(1+Ao p))^(Fintype.card ι+m.elim 0 (fun _=>1))*
   (Real.exp (8*(Fintype.card (Finset ι×Finset ι):ℝ)/D)-1):=by
 classical
 let T:=Ae W R
 let K:ℝ:=Fintype.card (Finset ι×Finset ι)
 let n:=Fintype.card ι+m.elim 0 (fun _=>1)
 let b:T→ℝ:=fun p=>(1+Ao p)^n
 let δ:T→ℝ:=fun p=>∑ ab:Finset ι×Finset ι,
  |Bp (p:ℕ) m ab-Bc (Ao p) m ab|
 have hb:∀ p:T,1≤ b p:=fun p=>SE
  (by linarith [CQ (Bj p.2)])
 have h:=ON (ι:=T) (α:=fun _=>Finset ι×Finset ι)
  (fun p=>Bp (p:ℕ) m) (fun p=>Bc (Ao p) m)
  v C hC hv b δ (fun p=>(OT
   (CQ (Bj p.2)) m).symm) (fun _=>rfl) hb
 have hδ:∑ p:T,δ p≤8*K/(D:ℝ):=by
  calc
   _≤∑ p:T,(2*K)*(Ao p)^2:=by
    refine SN (fun p _=>?_)
    have Vf:=Bj p.2
    have WL:=CF p.2
    have hgt:=SC (fun he=>WL (hW p he Vf))
    have hp3:3≤(p:ℕ):=by omega
    exact OU (by exact_mod_cast hp3) m
   _=2*K*∑ p∈T,(Ao p)^2:=by
    rw [← SO]
    exact RI (fun x:ℝ=>2*K*x)
     (Finset.sum_subtype T (fun _=>Iff.rfl) (fun p=>(Ao p)^2)).symm
   _≤2*K*(4/(D:ℝ)):=Rw
    (OW (by omega) hW R) (RA (by norm_num) (Uv _))
   _=_:=by ring
 have he:(∏ p:T,b p)=(∏ p∈T,(1+Ao p))^n:=by
  rw [← Tn]
  exact (Finset.prod_subtype T (fun _=>Iff.rfl) (fun p=>(1+Ao p)^n)).symm
 rw [he] at h
 exact h.trans (Rw
  (sub_le_sub_right (exp_le_exp.mpr hδ) 1)
  (RA hC (Sz (SZ (fun p hp=>
   by linarith [CQ (Bj hp)])) _)))
lemma OY (h:ι→ℕ) (hh:UW h) {M b:ℕ} (hM:0<M)
  (hadm:∀ p,p.Prime→∃ x,∀ i,¬ p∣M*x+b+h i) (D:ℕ) :
  ∃ W ν:ℕ,0<W∧M∣W∧ν<W∧ν ≡ b [MOD M]∧
   (∀ p≤D,p.Prime→p∣W)∧
   (∀ i,(ν+h i).Coprime W)∧
   (∀ p,p.Prime→¬ p∣W→UW (fun i=> h i % p)):=by
 classical
 let δ:ι×ι→ℕ:=fun ij=>if ij.1=ij.2 then 1 else Nat.dist (h ij.1) (h ij.2)
 let W:=M*(D.factorial*∏ ij:ι×ι,δ ij)
 have hδ:∀ ij,0<δ ij:=by
  intro ij
  unfold δ
  split_ifs with hi
  ·exact Nat.one_pos
  ·exact Nat.dist_pos_of_ne (hh.ne hi)
 have hW:0<W:=Rl hM (Rl (Nat.factorial_pos D)
  (Ti (fun ij _=>hδ ij)))
 have hMW:M∣W:=dvd_mul_right _ _
 have hpW:∀ p≤D,p.Prime→p∣W:=by
  intro p hp hp'
  exact ((hp'.dvd_factorial.mpr hp).trans (dvd_mul_right _ _)).trans (SI _ _)
 let a:ℕ→ℕ:=fun p=>if hp:p.Prime then Classical.choose (hadm p hp) else 0
 have ha:∀ p,p.Prime→∀ i,¬ p∣M*a p+b+h i:=by
  intro p hp i
  rw [show a p=Classical.choose (hadm p hp) by exact dif_pos hp]
  exact Classical.choose_spec (hadm p hp) i
 let z:=Nat.chineseRemainderOfFinset a id W.primeFactors
  (fun p hp=>(UM hp).ne_zero)
  (fun p hp q hq hpq=>(Nat.coprime_primes (UM hp)
   (UM hq)).mpr hpq)
 let ν:=(M*(z:ℕ)+b) % W
 refine ⟨W,ν,hW,hMW,Rn _ hW,?_,hpW,?_,?_⟩
 ·exact ((Nat.mod_modEq _ _).of_dvd hMW).trans (Nat.modEq_modulus_mul_add_iff.mp (UL.refl _))
 ·intro i
  by_contra hc
  obtain ⟨p,hp,Vo,hdW⟩:=Nat.Prime.not_coprime_iff_dvd.mp hc
  have hz:(z:ℕ) ≡ a p [MOD p]:=z.2 p (UR.mpr ⟨hp,hdW,hW.ne'⟩)
  have Vr:ν+h i ≡ M*a p+b+h i [MOD p]:=
   (((Nat.mod_modEq _ _).of_dvd hdW).add_right (h i)).trans
    (((hz.mul_left M).add_right b).add_right (h i))
  exact ha p hp i (UE.mp (Vr.symm.trans (UE.mpr Vo)))
 ·intro p hp hnp i j hij
  by_contra hne
  have VI:p∣Nat.dist (h i) (h j):=by
   obtain hle | hle:=le_total (h i) (h j)
   ·rw [Nat.dist_eq_sub_of_le hle]
    exact (Nat.modEq_iff_dvd' hle).mp hij
   ·rw [Nat.dist_eq_sub_of_le_right hle]
    exact (Nat.modEq_iff_dvd' hle).mp (Eq.symm hij)
  have hd:δ (i,j)∣∏ ij:ι×ι,δ ij:=
   Finset.dvd_prod_of_mem δ (Qz (i,j))
  have hv:δ (i,j)=Nat.dist (h i) (h j):=RE hne
  exact hnp (((hv ▸ VI:p∣δ (i,j)).trans hd).trans
   ((SI _ _).trans (SI _ _)))
def Cl (n:ℕ):ℝ:=if n.Prime then QY n else 0
lemma OZ {ι:Type*} [Fintype ι] (n:ι→ℕ) {L:ℝ}
  (hL:∀ i,(n i).Prime→QY (n i)≤L) :
  ∑ i:ι,Cl (n i)≤
   (((QR:Finset ι).filter fun i=>(n i).Prime).card:ℝ)*L:=by
 unfold Cl
 rw [← SS]
 calc
  _≤∑ _i∈(QR:Finset ι).filter (fun i=>(n i).Prime),L:=
   SN (fun i hi=>hL i (SL.mp hi).2)
  _=_:=by rw [zST,RQ]
lemma Pa {M b n N:ℕ} (h:M*N+b< n)
  (Vr:n ≡ b [MOD M]) :
  ∃ x,N< x∧n=M*x+b:=by
 have hbn:b≤ n:=by omega
 obtain ⟨x,hx⟩:=(Nat.modEq_iff_dvd' hbn).mp Vr.symm
 have hnx:n=M*x+b:=by omega
 refine ⟨x,?_,hnx⟩
 by_contra! hle
 exact (not_le_of_gt h) (hnx ▸ Ri (Nat.mul_le_mul_left _ hle) _)
def AG (R:ℝ) (j:Fin L):ℝ:=
 R^(((j.val+1:ℕ):ℝ)/L)
def Bq (R:ℝ) (j:Fin L):ℝ:=
 R^((j.val:ℝ)/L)
def Aw (R:ℝ) (j:Fin L):Finset ℕ:=
 QP (if j.val=0 then 0 else ⌊Bq R j⌋₊) ⌊AG R j⌋₊
lemma Hh (hR:1≤R) (j:Fin L) :
  Bq R j≤AG R j:=by
 unfold Bq AG
 exact Tz hR (Ry
  (by exact_mod_cast Rk j.val) (Uv L))
lemma Pb (hR:1≤R) (j:Fin L) :
  AG R j≤R:=by
 unfold AG
 conv_rhs=>rw [← TB R]
 exact Tz hR ((div_le_one₀ (Rd.mpr
  (Nat.zero_lt_of_lt j.isLt))).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))
lemma Pc (hR:1≤R) (j:Fin L) :
  Aw R j ⊆ QP 0 ⌊R⌋₊:=by
 intro n hn
 obtain ⟨hlo,hhi⟩:=QT.mp hn
 exact QT.mpr ⟨(Rg _).trans_lt hlo,
  hhi.trans (UD (Pb hR j))⟩
lemma Hi (hR:1≤R) {i j:Fin L} (hij:i≠j) :
  Disjoint (Aw R i) (Aw R j):=by
 suffices H:∀ a b:Fin L,a< b→Disjoint (Aw R a) (Aw R b) by
  obtain h | h:=lt_or_gt_of_ne hij
  ·exact H _ _ h
  ·exact (H _ _ h).symm
 intro a b h
 have hab:=h
 have hb:b.val≠0:=by omega
 unfold Aw
 rw [RE hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply UD
 exact Tz hR (Ry
  (by exact_mod_cast Nat.succ_le_of_lt hab) (Uv L))
lemma Pd {ι:Type*} [Fintype ι] {L:ℕ} (hL:0<L)
  {R:ℝ} (hR:1≤R) {a:ι→Fin L} {n:ι→ℕ}
  (ha:∑ i,((a i).val+1)≤L) (hn:∀ i,n i∈Aw R (a i)) :
  (∏ i,(n i:ℝ))≤R:=by
 have hR₀:0<R:=by linarith
 have Vu:(∑ i,(((a i).val+1:ℕ):ℝ)/(L:ℝ))≤1:=by
  rw [← Tr,div_le_one₀ (Rd.mpr hL),← Nat.cast_sum]
  exact_mod_cast ha
 calc
  _≤∏ i,AG R (a i):=by
   refine To (fun i _=>Uv _) (fun i _=>?_)
   exact (UB.mpr (QT.mp (hn i)).2).trans
    (Uw (TA hR₀.le _))
  _=R^(∑ i,(((a i).val+1:ℕ):ℝ)/(L:ℝ)):=(Real.rpow_sum_of_pos hR₀ _ _).symm
  _≤R:=(Tz hR Vu).trans_eq (TB _)
lemma Pe (hW:0<W) :
  ∃ C:ℝ,0≤C∧∀ {L:ℕ} (R:ℝ),1≤R→∀ j:Fin L,
   |(∑ d∈Aw R j,Av W d) -
    (W.totient:ℝ)/(W:ℝ)*QY R/(L:ℝ)|≤C:=by
 obtain ⟨C,hC⟩:=He hW
 have hC₀:0≤C:=(RH _).trans (hC 1 RN)
 refine ⟨2*C,by linarith,fun {L} R hR j=>?_⟩
 have hR₀:0<R:=by linarith
 have hL:(0:ℝ)<L:=Rd.mpr (Nat.zero_lt_of_lt j.isLt)
 have hlo:1≤Bq R j:=
  TG hR (Sh (Uv _) hL.le)
 have hhi:1≤AG R j:=hlo.trans (Hh hR j)
 let f:ℝ→ℝ:=fun x=>∑ d∈QP 0 ⌊x⌋₊,Av W d
 let ρ:ℝ:=(W.totient:ℝ)/W
 have hh:|f (AG R j)-ρ*QY (AG R j)|≤C:=hC _ hhi
 have hl:|f (Bq R j)-ρ*QY (Bq R j)|≤C:=hC _ hlo
 have Vb:QY (AG R j)-QY (Bq R j)=QY R/(L:ℝ):=by
  unfold AG Bq
  rw [log_rpow hR₀,log_rpow hR₀,Nat.cast_add,UA]
  field_simp
  ring
 by_cases hj:j.val=0
 ·have he:QY (AG R j)=QY R/(L:ℝ):=by
   unfold AG
   rw [log_rpow hR₀,hj]
   push_cast
   ring
  rw [Aw,RM hj]
  change |f (AG R j)-ρ*QY R/(L:ℝ)|≤_
  rw [mul_div_assoc,← he]
  exact hh.trans (by linarith)
 ·rw [Aw,RE hj]
  have he:∑ d∈QP ⌊Bq R j⌋₊ ⌊AG R j⌋₊,Av W d=
    f (AG R j)-f (Bq R j):=by
   unfold f
   rw [← Finset.Ioc_union_Ioc_eq_Ioc (Rg _)
    (UD (Hh hR j)),Tv
     (Finset.Ioc_disjoint_Ioc_of_le RN),add_sub_cancel_left]
  rw [he]
  rw [mul_div_assoc,← Vb,mul_sub]
  have he':f (AG R j)-f (Bq R j) -
    (ρ*QY (AG R j)-ρ*QY (Bq R j))=
    (f (AG R j)-ρ*QY (AG R j)) -
    (f (Bq R j)-ρ*QY (Bq R j)):=by ring
  rw [he']
  have Vp:=abs_sub_le (f (AG R j)-ρ*QY (AG R j)) 0
   (f (Bq R j)-ρ*QY (Bq R j))
  simp only [St,zero_sub,abs_neg] at Vp
  exact Vp.trans (by linarith only [hh,hl])
def Ab (s:Finset T):ℕ:=
 ∏ p∈s,(p:ℕ)
def Ca (s:Finset T):ℝ:=
 ∏ p∈s,Ao p
lemma Pf (W:ℕ) (R:ℝ) (A:Finset ℕ)
  (hA:A ⊆ QP 0 ⌊R⌋₊) :
  (∑ s∈(QR:Finset (Finset (Ae W R))).filter
   (fun s=>Ab s∈A),Ca s)=
    ∑ n∈A,Av W n:=by
 classical
 let T:=Ae W R
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 let S:=(QR:Finset (Finset T)).filter (fun s=>Ab s∈A)
 have Vf:∀ s:Finset T,∀ p∈s.map e,p.Prime:=by
  intro s p hp
  obtain ⟨p,_,rfl⟩:=SY.mp hp
  exact Bj p.2
 have VJ:∀ s:Finset T,∀ p∈s.map e,¬ p∣W:=by
  intro s p hp
  obtain ⟨p,_,rfl⟩:=SY.mp hp
  exact CF p.2
 have VQ (s:Finset T):(∏ p∈s.map e,p)=Ab s:=by rw [Tq]; rfl
 have Vy:UW (Ab (T:=T)):=by
  intro s t hst
  apply Finset.map_injective e
  rw [← UO (Vf s),← UO (Vf t),VQ,VQ,hst]
 have YT (s:Finset T):Av W (Ab s)=Ca s:=by
  rw [← VQ s,Hf (Vf s) (VJ s),Tq]
  rfl
 calc
  _=∑ s∈S,Av W (Ab s):=
   SM rfl (fun s _=>(YT s).symm)
  _=∑ n∈S.image Ab,Av W n:=(Tc Vy.injOn).symm
  _=_:=by
   refine Tk (fun n hn=>?_) (fun n hn hnS=>?_)
   ·obtain ⟨s,hs,rfl⟩:=QC.mp hn
    exact (SL.mp hs).2
   ·by_contra hne
    have VT:Squarefree n∧n.Coprime W:=by
     by_contra h
     exact hne (by simp [Av,h])
    have Vc:n.primeFactors ⊆ T:=by
     intro p hp
     obtain ⟨hp',hpd,hn₀⟩:=UR.mp hp
     exact SL.mpr ⟨QT.mpr ⟨hp'.pos,
      (Rh (Rf hn₀) hpd).trans (QT.mp (hA hn)).2⟩,
      hp',hp'.coprime_iff_not_dvd.mp (VT.2.coprime_dvd_left hpd)⟩
    let s:Finset T:=T.attach.filter (fun p=>(p:ℕ)∈n.primeFactors)
    have hs:s.map e=n.primeFactors:=by
     ext p
     constructor
     ·intro hx
      obtain ⟨p,hp,rfl⟩:=SY.mp hx
      exact (SL.mp hp).2
     ·intro hp
      exact SY.mpr ⟨⟨p,Vc hp⟩,SL.mpr
       ⟨Finset.mem_attach _ _,hp⟩,rfl⟩
    have hsn:Ab s=n:=by rw [← VQ s,hs,Nat.prod_primeFactors_of_squarefree VT.1]
    exact hnS (QC.mpr ⟨s,SL.mpr
     ⟨Qz _,hsn.symm ▸ hn⟩,hsn⟩)
def DB :
  (β→Finset ι×Finset ι) ≃ (ι→Finset β×Finset β) where
 toFun a i:=(QR.filter (fun p=> i∈(a p).1),
  QR.filter (fun p=> i∈(a p).2))
 invFun b p:=(QR.filter (fun i=> p∈(b i).1),
  QR.filter (fun i=> p∈(b i).2))
 left_inv a:=by
  funext p
  apply Prod.ext<;>ext i<;>simp
 right_inv a:=by
  funext i
  apply Prod.ext<;>ext p<;>simp
def Cm {ι:Type*} [DecidableEq ι] (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ:=
 if some i=m then
  (if i∈a then w else 1)*(if i∈b then w else 1)
 else if (i∈a↔i∈b) then (if i∈a then w else 1) else 0
lemma EF {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) (i:ι) :
  i∈Ap m a↔some i≠m∧i∈a:=by
 cases m<;>simp [Ap]
lemma Pg (w:ℝ) (m:Option ι) (a b:Finset ι) :
  Bc w m (a,b)=∏ i:ι,Cm w m i a b:=by
 classical
 have he:Ap m a=Ap m b↔
   ∀ i,some i≠m→(i∈a↔i∈b):=by
  rw [Finset.ext_iff]
  simp only [EF]
  constructor
  ·intro h i hi
   simpa [hi] using h i
  ·intro h i
   by_cases hi:some i=m
   ·simp [hi]
   ·simp [hi,h i hi]
 by_cases h:Ap m a=Ap m b
 ·unfold Bc
  rw [RM h]
  have Vw:∀ i:ι,Cm w m i a b=
    (if i∈a then w else 1)*(if some i=m∧i∈b then w else 1):=by
   intro i
   by_cases hi:some i=m
   ·simp [Cm,hi]
   ·simp [Cm,hi,(he.mp h) i hi]
  simp only [Vw,Tm]
  rw [← Te,← Te]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Tl]
  have Vl:(QR.filter (fun i:ι=>some i=m∧i∈b)).card=
    b.card-(Ap m b).card:=by
   have heq:QR.filter (fun i:ι=>some i=m∧i∈b)=
     b.filter (fun i=>some i=m):=by ext i; simp [and_comm]
   rw [heq]
   have YU:b.filter (fun i=>some i≠m)=Ap m b:=by
    ext i
    simp [EF,and_comm]
   have Vx:=Finset.card_filter_add_card_filter_not
    (s:=b) (p:=fun i=>some i=m)
   rw [YU] at Vx
   omega
  rw [Vl,← Sv,← h]
  have hle:=h ▸ QD (ED m b)
  congr 1
  omega
 ·unfold Bc
  rw [RE h]
  obtain ⟨i,hn⟩:=not_forall.mp (he.not.mp h)
  have hi:some i≠m:=fun hi=>hn (fun hh=>(hh hi).elim)
  have hab:¬ (i∈a↔i∈b):=fun hh=>hn (fun _=>hh)
  symm
  exact Th (Qz i) (by simp [Cm,hi,hab])
def Cb {β ι:Type*} [DecidableEq β] [DecidableEq ι] (w:β→ℝ) (m:Option ι) (i:ι) (st:Finset β×Finset β):ℝ:=
 if some i=m then (∏ p∈st.1,w p)*(∏ p∈st.2,w p)
 else if st.1=st.2 then ∏ p∈st.1,w p else 0
lemma Ph (w:β→ℝ) (m:Option ι)
  (a:β→Finset ι×Finset ι) :
  (∏ p:β,Bc (w p) m (a p))=
   ∏ i:ι,Cb w m i (DB a i):=by
 classical
 have hc:(∏ p:β,Bc (w p) m (a p))=
   ∏ p:β,∏ i:ι,Cm (w p) m i (a p).1 (a p).2:=by
  exact SU rfl (fun p _=>Pg _ _ _ _)
 rw [hc,Finset.prod_comm]
 refine SU rfl (fun i _=>?_)
 let s:Finset β:=QR.filter (fun p=> i∈(a p).1)
 let t:Finset β:=QR.filter (fun p=> i∈(a p).2)
 change (∏ p:β,Cm (w p) m i (a p).1 (a p).2)=
  Cb w m i (s,t)
 by_cases hi:some i=m
 ·simp only [Cm,Cb,RM hi,Tm]
  rw [← Te,← Te]
 ·simp only [Cm,Cb,RE hi]
  have he:s=t↔∀ p:β,i∈(a p).1↔i∈(a p).2:=by
   rw [Finset.ext_iff]
   simp [s,t]
  by_cases h:s=t
  ·rw [RM h]
   simp only [RM (he.mp h _)]
   rw [← Te]
  ·rw [RE h]
   obtain ⟨p,hp⟩:=not_forall.mp (he.not.mp h)
   exact Th (Qz p) (RE hp)
lemma Pj (w:β→ℝ) (m:Option ι)
  (v:(ι→Finset β×Finset β)→ℝ) :
  (∑ a:β→Finset ι×Finset ι,v (DB a)*∏ p:β,Bc (w p) m (a p))=
   ∑ b:ι→Finset β×Finset β,v b*∏ i:ι,Cb w m i (b i):=by
 apply Rv DB
 intro a
 rw [Ph]
def AV (N q a:ℕ):Finset ℕ:=
 (QQ (N+1)).filter (fun n=> n ≡ a [MOD q])
lemma Pk {N q a:ℕ} (hq:0< q) :
  N/q≤(AV N q a).card∧(AV N q a).card≤N/q+1:=by
 constructor
 ·rw [← Tu (N/q)]
  refine Finset.card_le_card_of_injOn (fun j=> q*j+a % q) (fun j hj=>?_) ?_
  ·change q*j+a % q∈AV N q a
   have hj':=QA.mp hj
   have hm:=Rn a hq
   have Vt:q*(j+1)≤ q*(N/q):=Nat.mul_le_mul_left q (by omega)
   have hle:=Rt N q
   refine SL.mpr ⟨QA.mpr ?_,?_⟩
   ·rw [Nat.mul_succ] at Vt
    omega
   ·exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
  ·intro i _ j _ h
   change q*i+a % q=q*j+a % q at h
   have Vt:q*i=q*j:=by omega
   exact Nat.eq_of_mul_eq_mul_left hq Vt
 ·rw [← Tu (N/q+1)]
  refine Finset.card_le_card_of_injOn (fun n=> n/q) (fun n hn=>?_) ?_
  ·have hn':=QA.mp (SL.mp hn).1
   exact QA.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  ·intro m hm n hn h
   change m/q=n/q at h
   have he:m % q=n % q:=
    (SL.mp hm).2.trans (SL.mp hn).2.symm
   rw [← Rt m q,← Rt n q,h,he]
lemma EG (hx:0≤ x) {q a:ℕ} (hq:0< q) :
  |((AV ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)|≤1:=by
 obtain ⟨hl,hu⟩:=Pk (N:=⌊x⌋₊) (a:=a) hq
 have hnn:0≤ x/(q:ℝ):=Sh hx (Uv q)
 have hf:(⌊x⌋₊/q:ℕ)=⌊x/(q:ℝ)⌋₊:=(Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have hrl:(↑⌊x/(q:ℝ)⌋₊:ℝ)≤(AV ⌊x⌋₊ q a).card:=by exact_mod_cast hl
 have hru:((AV ⌊x⌋₊ q a).card:ℝ)≤↑⌊x/(q:ℝ)⌋₊+1:=by exact_mod_cast hu
 rw [Sp]
 constructor
 ·linarith [UC (x/(q:ℝ))]
 ·linarith [Uw hnn]
lemma Pl (hx:0≤ x) (hxy:x≤ y) {q a:ℕ} (hq:0< q) :
  |(((QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ a [MOD q])).card:ℝ) -
   (y-x)/(q:ℝ)|≤2:=by
 have he:AV ⌊x⌋₊ q a∪
   ((QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ a [MOD q]))=AV ⌊y⌋₊ q a:=by
  ext n
  simp only [AV,QI,SL,QA,QT]
  have hh:=UD hxy
  constructor
  ·rintro (⟨h,hr⟩ | ⟨⟨_,h⟩,hr⟩)
   ·exact ⟨by omega,hr⟩
   ·exact ⟨by omega,hr⟩
  ·rintro ⟨hn,hr⟩
   by_cases hn':n≤⌊x⌋₊
   ·exact Or.inl ⟨by omega,hr⟩
   ·exact Or.inr ⟨⟨by omega,by omega⟩,hr⟩
 have YV:Disjoint (AV ⌊x⌋₊ q a)
   ((QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ a [MOD q])):=by
  refine QG.mpr (fun n hn hn'=>?_)
  have hl:=QA.mp (SL.mp hn).1
  have hh:=(QT.mp (SL.mp hn').1).1
  omega
 have heq:=Finset.card_union_of_disjoint YV
 rw [he] at heq
 have Wk:=RI (fun n:ℕ=>(n:ℝ)) heq
 push_cast at Wk
 have VA:(((QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ a [MOD q])).card:ℝ) -
   (y-x)/(q:ℝ)=
  (((AV ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
   (((AV ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):=by
  rw [sub_div]
  linarith only [Wk]
 rw [VA]
 have Vp:=abs_sub_le (((AV ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
  (((AV ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [St,zero_sub,abs_neg] at Vp
 exact Vp.trans (by
  have h:=RB (EG (hx.trans hxy) (a:=a) hq)
   (EG hx (a:=a) hq)
  norm_num at h ⊢
  exact h)
def By (x:ℝ) (q a:ℕ):ℝ:=
 ∑ p∈(QQ (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p ≡ a [MOD q]),QY p
def Cc (x:ℝ) (q a:ℕ):ℝ:=
 |By x q a-x/(q.totient:ℝ)|
def DC (q:ℕ):Finset ℕ:=
 (QQ (q+2)).filter (fun a=> a.Coprime q)
lemma Hj (q:ℕ):(DC q).Nonempty:=
 ⟨1,SL.mpr ⟨QA.mpr (by omega),Nat.coprime_one_left _⟩⟩
def AH (x:ℝ) (q:ℕ):ℝ:=
 ((DC q).image (Cc x q)).max'
  ((Hj q).image _)
lemma EH (x:ℝ) (q:ℕ) :
  ∃ a:ℕ,a.Coprime q∧AH x q=Cc x q a:=by
 have h:=Finset.max'_mem ((DC q).image (Cc x q))
  ((Hj q).image _)
 obtain ⟨a,ha,he⟩:=QC.mp h
 exact ⟨a,(SL.mp ha).2,he.symm⟩
lemma Cw (x:ℝ) (q:ℕ):0≤AH x q:=by
 obtain ⟨a,-,ha⟩:=EH x q
 exact ha ▸ RH _
lemma Hk {q a:ℕ} (hq:0< q) (ha:a.Coprime q) :
  Cc x q a≤AH x q:=by
 have Va:(a % q).Coprime q:=by
  change Nat.gcd (a % q) q=1
  rw [← Nat.gcd_rec,Nat.gcd_comm]
  exact ha
 have YW:a % q∈DC q:=
  SL.mpr ⟨QA.mpr ((Rn _ hq).trans (by omega)),Va⟩
 have he:Cc x q (a % q)=Cc x q a:=by
  unfold Cc By
  have YX:((QQ (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p ≡ a % q [MOD q]))=
    (QQ (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p ≡ a [MOD q]):=by
   ext p
   simp only [SL]
   change (_∧_∧p % q=(a % q) % q)↔(_∧_∧p % q=a % q)
   rw [Nat.mod_mod]
  rw [YX]
 rw [← he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ YW)
lemma Pm (hx:2≤ x) {q a:ℕ} (hq:0< q)
  (hqx:(q:ℝ)≤ x) :
  Cc x q a≤(2*QY x+1)*(x/(q.totient:ℝ)):=by
 have hq':(0:ℝ)< q:=Rd.mpr hq
 have hφ:(0:ℝ)< q.totient:=Rd.mpr (Uy.mpr hq)
 have Vb:0≤QY x:=QV (by linarith)
 have Vm:0≤By x q a:=SR (fun p _=>TO p)
 have Xn:=(Sp.mp (EG (by linarith:0≤ x) (a:=a) hq)).2
 have hsz:((AV ⌊x⌋₊ q a).card:ℝ)≤2*(x/(q.totient:ℝ)):=by
  have h₁:1≤ x/(q:ℝ):=(Sc hq').mpr (by simpa using hqx)
  have h₂:x/(q:ℝ)≤ x/(q.totient:ℝ):=
   Rz (by linarith) hφ (UB.mpr (Nat.totient_le q))
  linarith
 have ht:By x q a≤(2*(x/(q.totient:ℝ)))*QY x:=by
  have Vc:(QQ (⌊x⌋₊+1)).filter (fun p=> p.Prime∧p ≡ a [MOD q]) ⊆
    AV ⌊x⌋₊ q a:=fun p hp=>
   SL.mpr ⟨(SL.mp hp).1,(SL.mp hp).2.2⟩
  apply (SP Vc (fun p _ _=>TO p)).trans
  have VL:∀ p∈AV ⌊x⌋₊ q a,QY p≤QY x:=by
   intro p hp
   by_cases hp₀:p=0
   ·simpa [hp₀] using Vb
   ·have hp':=QA.mp (SL.mp hp).1
    exact TC (Rd.mpr (Rf hp₀))
     ((UB.mpr (Nat.le_of_lt_succ hp')).trans (Uw (by linarith)))
  calc
   _≤∑ _p∈AV ⌊x⌋₊ q a,QY x:=SN VL
   _=((AV ⌊x⌋₊ q a).card:ℝ)*QY x:=by simp [RQ]
   _≤_:=Rx hsz Vb
 unfold Cc
 rw [Sp]
 constructor<;>nlinarith only [Vm,ht,Sh (show 0≤ x by linarith) hφ.le,
  RA (Sh (show 0≤ x by linarith) hφ.le) Vb]
lemma Pn (hx:2≤ x) {q:ℕ} (hq:0< q)
  (hqx:(q:ℝ)≤ x) :
  AH x q≤(2*QY x+1)*(x/(q.totient:ℝ)):=by
 obtain ⟨a,-,ha⟩:=EH x q
 rw [ha]
 exact Pm hx hq hqx
def CR:Prop:=
 ∀ A:ℝ,0<A→∃ B C:ℝ,∀ x:ℝ,2≤ x→
  ∀ a:ℕ→ℕ,(∀ q,(a q).Coprime q)→
   ∑ q∈QO 1 ⌊QZ x/QY x^B⌋₊,Cc x q (a q)
    ≤C*x/QY x^A
lemma Po {hbv:CR} {A:ℝ} (hA:0<A) :
  ∃ B C:ℝ,∀ x:ℝ,2≤ x→∀ Q:ℕ,Q≤⌊QZ x/QY x^B⌋₊→
   ∑ q∈QO 1 Q,AH x q≤C*x/QY x^A:=by
 obtain ⟨B,C,h⟩:=hbv A hA
 refine ⟨B,C,fun x hx Q hQ=>?_⟩
 choose a ha he using (EH x)
 have Vj:=h x hx a ha
 calc
  _≤∑ q∈QO 1 ⌊QZ x/QY x^B⌋₊,AH x q:=
   SP
    (fun q hq=>QS.mpr ⟨(QS.mp hq).1,(QS.mp hq).2.trans hQ⟩)
    (fun q _ _=>Cw x q)
  _≤_:=by simp_rw [he]; exact Vj
def Cd (R:ℝ) (c:(ι→Fin L)→ℝ) (n:ι→ℕ):ℝ:=
 ∑ a:ι→Fin L,c a*∏ i:ι,(if n i∈Aw R (a i) then 1 else 0)
lemma Hl (R:ℝ) (c:(ι→Fin L)→ℝ) (n:ι→ℕ) :
  Cd R c n=∑ a∈QR.filter (fun a=>∀ i,n i∈Aw R (a i)),c a:=by
 classical
 unfold Cd
 rw [SS]
 refine SM rfl (fun a _=>?_)
 by_cases ha:∀ i,n i∈Aw R (a i)
 ·simp [ha]
 ·obtain ⟨i,hi⟩:=not_forall.mp ha
  have he:(∏ j:ι,(if n j∈Aw R (a j) then (1:ℝ) else 0))=0:=
   Th (Qz i) (RE hi)
  rw [he,RZ]
  exact (RE ha).symm
lemma DD (hR:1≤R) (c:(ι→Fin L)→ℝ) {C:ℝ} (hC:0≤C)
  (hc:∀ a,|c a|≤C) (n:ι→ℕ) :
  |Cd R c n|≤C:=by
 classical
 rw [Hl]
 let S:Finset (ι→Fin L):=QR.filter (fun a=>∀ i,n i∈Aw R (a i))
 have Vc:S.card≤1:=by
  apply card_le_one.mpr
  intro a ha b hb
  funext i
  by_contra hn
  exact QG.mp (Hi hR hn) ((SL.mp ha).2 i)
   ((SL.mp hb).2 i)
 calc
  _≤∑ a∈S,|c a|:=Ts _ _
  _≤∑ _a∈S,C:=SN (fun a _=>hc a)
  _≤C:=by
   rw [zST,RQ]
   exact (Rx (by exact_mod_cast Vc) hC).trans_eq (RL _)
lemma Pp (hL:0<L) {R:ℝ} (hR:1≤R) (c:(ι→Fin L)→ℝ)
  (hc:∀ a,L<∑ i,((a i).val+1)→c a=0) (n:ι→ℕ)
  (hn:R<∏ i,(n i:ℝ)):Cd R c n=0:=by
 classical
 rw [Hl]
 refine Tb (fun a ha=>?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (Pd hL hR h (SL.mp ha).2)
lemma Hm {σ δ:Type*} [Fintype σ] [Fintype δ] (a b:(ι→σ)→ℝ) (f g:ι→σ→δ→ℝ) (K:ι→δ→ℝ) :
  ∑ z:ι→δ,
   (∑ x:ι→σ,a x*∏ i,f i (x i) (z i))*
    (∑ y:ι→σ,b y*∏ i,g i (y i) (z i))*∏ i,K i (z i)=
   ∑ x:ι→σ,∑ y:ι→σ,a x*b y*
    ∏ i,∑ t:δ,f i (x i) t*g i (y i) t*K i t:=by
 calc
  _=∑ z:ι→δ,∑ x:ι→σ,∑ y:ι→σ,
    a x*b y*∏ i,(f i (x i) (z i)*g i (y i) (z i)*K i (z i)):=by
   refine SM rfl (fun z _=>?_)
   rw [SQ,SQ]
   simp only [SO,SQ]
   refine SM rfl (fun x _=>SM rfl (fun y _=>?_))
   simp only [Tm]
   ring
  _=_:=by
   rw [SW]
   refine SM rfl (fun x _=>?_)
   rw [SW]
   refine SM rfl (fun y _=>?_)
   rw [← SO,← Ru (fun i t=> f i (x i) t*g i (y i) t*K i t)]
def AW (W:ℕ) (R:ℝ) (j:Fin L):ℝ:=
 ∑ n∈Aw R j,Av W n
lemma EI (hR:1≤R) (j:Fin L) :
  (∑ s:Finset (Ae W R),
   (if Ab s∈Aw R j then 1 else 0)*Ca s)=
   AW W R j:=by
 simp
 rw [← SS]
 exact Pf W R (Aw R j) (Pc hR j)
lemma Pq {ι:Type*} [DecidableEq ι] {W L:ℕ} {R:ℝ} (hR:1≤R) (m:Option ι) (i:ι) (a b:Fin L) :
  (∑ s:Finset (Ae W R)×Finset (Ae W R),
   (if Ab s.1∈Aw R a then 1 else 0)*
    (if Ab s.2∈Aw R b then 1 else 0)*
    Cb (fun p:Ae W R=>Ao p) m i s)=
   if some i=m then AW W R a*AW W R b
   else if a=b then AW W R a else 0:=by
 classical
 let T:=Ae W R
 let f:Finset T→ℝ:=fun s=>if Ab s∈Aw R a then 1 else 0
 let g:Finset T→ℝ:=fun s=>if Ab s∈Aw R b then 1 else 0
 change (∑ s:Finset T×Finset T,f s.1*g s.2*
  Cb (fun p:T=>Ao p) m i s)=_
 rw [UU]
 by_cases hi:some i=m
 ·simp only [Cb,RM hi]
  have hp:∀ s t:Finset T,
    f s*g t*(Ca s*Ca t)=
    (f s*Ca s)*(g t*Ca t):=fun _ _=>by ring
  change (∑ s:Finset T,∑ t:Finset T,
   f s*g t*(Ca s*Ca t))=_
  simp_rw [hp]
  rw [← Finset.sum_mul_sum,EI hR a,EI hR b]
 ·simp only [Cb,RE hi]
  change (∑ s:Finset T,∑ t:Finset T,
   f s*g t*(if s=t then Ca s else 0))=_
  simp [Finset.sum_ite_eq,if_true]
  by_cases hab:a=b
  ·subst b
   rw [RM rfl,← EI hR a]
   refine SM rfl (fun s _=>?_)
   dsimp only [f,g]
   split<;>simp
  ·rw [RE hab]
   refine Tb (fun s _=>?_)
   by_cases ha:Ab s∈Aw R a
   ·have hb:Ab s ∉ Aw R b:=fun hb=>
     QG.mp (Hi hR hab) ha hb
    simp [f,g,ha,hb]
   ·simp [f,g,ha]
def AA (c:(ι→Fin L)→ℝ) (m:Option ι) (x:Fin L→ℝ):ℝ:=
 ∑ a:ι→Fin L,∑ b:ι→Fin L,c a*c b*
  ∏ i:ι,(if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0)
lemma Pr (hR:1≤R) (c:(ι→Fin L)→ℝ) (m:Option ι) :
  (∑ z:Ae W R→Finset ι×Finset ι,
   (let z':=DB z
    Cd R c (fun i=>Ab (z' i).1)*
    Cd R c (fun i=>Ab (z' i).2))*
     ∏ p:Ae W R,Bc (Ao p) m (z p))=
   AA c m (AW W R):=by
 rw [Pj (v:=fun z=>
  Cd R c (fun i=>Ab (z i).1)*
  Cd R c (fun i=>Ab (z i).2))]
 unfold Cd AA
 let T:=Ae W R
 rw [Hm c c
  (fun _ j (s:Finset T×Finset T)=>if Ab s.1∈Aw R j then 1 else 0)
  (fun _ j (s:Finset T×Finset T)=>if Ab s.2∈Aw R j then 1 else 0)
  (fun i=>Cb (fun p:T=>Ao p) m i)]
 refine SM rfl (fun a _=>SM rfl (fun b _=>?_))
 congr 1
 exact SU rfl (fun i _=>Pq hR m i (a i) (b i))
lemma Hn {ι:Type*} [DecidableEq ι] (S:Finset ι) (q:ι→ℕ)
  (Va:Set.Pairwise (S:Set ι) (fun i j=>(q i).Coprime (q j))) (a b:ℕ) :
  a ≡ b [MOD ∏ i∈S,q i]↔∀ i∈S,a ≡ b [MOD q i]:=by
 induction S using Finset.induction with
 | empty=>simp [UL,Nat.mod_one]
 | insert i S hi ih=>
  have Vc:=
   Va.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
  have hcop':=
   Nat.Coprime.prod_right (fun j hj=>Va (QJ i S)
    (QM hj) (by
     intro h
     exact hi (h ▸ hj)))
  rw [Tj hi,← Nat.modEq_and_modEq_iff_modEq_mul hcop',ih Vc]
  simp
lemma Ps {W ν:ℕ} (hW:0<W) (S:Finset ℕ)
  (hp:∀ p∈S,p.Prime) (VJ:∀ p∈S,¬ p∣W) (a:ℕ→ℕ) :
  ∃ z:ℕ,(∀ n,n ≡ z [MOD W*(∏ p∈S,p)]↔
   n ≡ ν [MOD W]∧∀ p∈S,p∣n+a p):=by
 classical
 let L:=insert 0 S
 let q:ℕ→ℕ:=fun p=>if p=0 then W else p
 let r:ℕ→ℕ:=fun p=>if p=0 then ν else p*(a p+1)-a p
 have Vg:0 ∉ S:=fun h=>(hp 0 h).ne_zero rfl
 have hq:∀ p∈L,q p≠0:=by
  intro p h
  rcases QF.mp h with (rfl | h)
  ·simpa [q] using hW.ne'
  ·have hp₀:=(hp p h).ne_zero
   simpa [q,hp₀] using hp₀
 have Va:Set.Pairwise (L:Set ℕ) (fun p s=>(q p).Coprime (q s)):=by
  intro p hpl s hsl hne
  rcases QF.mp hpl with (rfl | hps)<;>
   rcases QF.mp hsl with (rfl | hss)
  ·exact (hne rfl).elim
  ·simpa [q,(hp s hss).ne_zero] using ((hp s hss).coprime_iff_not_dvd.mpr (VJ s hss)).symm
  ·simpa [q,(hp p hps).ne_zero] using (hp p hps).coprime_iff_not_dvd.mpr (VJ p hps)
  ·simpa [q,(hp p hps).ne_zero,(hp s hss).ne_zero] using
    (Nat.coprime_primes (hp p hps) (hp s hss)).mpr hne
 let z:=Nat.chineseRemainderOfFinset r q L hq Va
 refine ⟨z,fun n=>?_⟩
 have Vh:∏ p∈L,q p=W*(∏ p∈S,p):=by
  rw [show L=insert 0 S from rfl,Tj Vg]
  simp only [q,RM rfl]
  congr 1
  exact SU rfl (fun p h=>RE (hp p h).ne_zero)
 rw [← Vh,Hn L q Va]
 have Vw:(∀ p∈L,n ≡ (z:ℕ) [MOD q p])↔∀ p∈L,n ≡ r p [MOD q p]:=
  ⟨fun h p hp=>(h p hp).trans (z.2 p hp),fun h p hp=>(h p hp).trans (z.2 p hp).symm⟩
 rw [Vw]
 have VP:∀ p∈S,(n ≡ r p [MOD q p])↔p∣n+a p:=by
  intro p hps
  have pp:=hp p hps
  have hle:a p≤ p*(a p+1):=by
   have:=Nat.mul_le_mul_right (a p+1) pp.one_le
   omega
  have Vo:p∣r p+a p:=by
   rw [show r p=p*(a p+1)-a p from RE pp.ne_zero,Nat.sub_add_cancel hle]
   exact dvd_mul_right _ _
  have hz:=UE.mpr Vo
  change (n ≡ r p [MOD if p=0 then W else p])↔_
  rw [RE pp.ne_zero,← UE]
  exact ⟨fun h=>(h.add_right _).trans hz,
   fun h=>UL.add_right_cancel' _ (h.trans hz.symm)⟩
 constructor
 ·intro h
  refine ⟨?_,fun p hp=>(VP p hp).mp (h p (QM hp))⟩
  simpa [q,r] using h 0 (QJ _ _)
 ·rintro ⟨hn,hs⟩ p hp
  rcases QF.mp hp with (rfl | hp)
  ·simpa [q,r] using hn
  ·exact (VP p hp).mpr (hs p hp)
lemma Pu (S:Finset ℕ)
  (hp:∀ p∈S,p.Prime) (hn:∀ p∈S,¬ p∣W) (a:ℕ→ℕ)
  {z c:ℕ} (hz:z ≡ ν [MOD W]∧∀ p∈S,p∣z+a p)
  (hc:(ν+c).Coprime W)
  (hsep:∀ p∈S,a p % p≠c % p) :
  (z+c).Coprime (W*∏ p∈S,p):=by
 apply (Nat.coprime_mul_iff_right).mpr
 constructor
 ·by_contra h
  obtain ⟨p,hpp,hdc,hdW⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
  have Vr:=((hz.1.of_dvd hdW).add_right c).symm.trans (UE.mpr hdc)
  exact hpp.not_dvd_one (Nat.dvd_gcd (UE.mp Vr) hdW |>.trans (by rw [hc.gcd_eq_one]))
 ·apply Nat.Coprime.prod_right
  intro p hpS
  rw [Nat.coprime_comm,(hp p hpS).coprime_iff_not_dvd]
  intro hdc
  have h₁:=UE.mpr (hz.2 p hpS)
  have h₂:=UE.mpr hdc
  exact hsep p hpS (UL.add_left_cancel' z (h₁.trans h₂.symm))
lemma Pv (hx:0≤ x) (hxy:x≤ y)
  (q a c:ℕ) :
  (∑ n∈(QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ a [MOD q]),Cl (n+c))=
   By (y+c) q (a+c)-By (x+c) q (a+c):=by
 classical
 let P:ℕ→Prop:=fun p=> p.Prime∧p ≡ a+c [MOD q]
 let I:=(QP (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:=((QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ a [MOD q])).filter
  (fun n=>(n+c).Prime)
 have he:(∑ n∈(QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ a [MOD q]),Cl (n+c))=
   ∑ n∈S,QY ((n+c:ℕ):ℝ):=by simp only [S,SS,Cl]
 rw [he]
 have YY:(∑ n∈S,QY ((n+c:ℕ):ℝ))=∑ p∈I,QY p:=by
  refine Tw (fun n=> n+c) (fun p=> p-c) ?_ ?_ ?_ ?_ ?_
  ·intro n hn
   rcases SL.mp hn with ⟨hn,Vf⟩
   rcases SL.mp hn with ⟨hn,ha⟩
   rcases QT.mp hn with ⟨hl,hu⟩
   exact SL.mpr ⟨QT.mpr ⟨by omega,by omega⟩,
    Vf,ha.add_right c⟩
  ·intro p hp
   obtain ⟨hi,Vf,ha⟩:=SL.mp hp
   obtain ⟨hl,hu⟩:=QT.mp hi
   have hpc:p-c+c=p:=by omega
   have Vr:=UL.add_right_cancel' c (hpc.symm ▸ ha)
   exact SL.mpr ⟨SL.mpr
    ⟨QT.mpr ⟨by omega,by omega⟩,Vr⟩,hpc.symm ▸ Vf⟩
  ·intro n _
   omega
  ·intro p hp
   have hl:=(QT.mp (SL.mp hp).1).1
   omega
  ·intro _ _
   rfl
 rw [YY,By,By,Nat.floor_add_natCast hx,
  Nat.floor_add_natCast (hx.trans hxy)]
 let B:=(QQ (⌊x⌋₊+c+1)).filter P
 let A:=(QQ (⌊y⌋₊+c+1)).filter P
 change _=(∑ p∈A,QY p)-∑ p∈B,QY p
 have huu:=UD hxy
 have hu:B∪I=A:=by
  ext n
  simp [B,I,A,QI,QT]
  constructor
  ·rintro (⟨hl,hp⟩ | ⟨⟨_,hr⟩,hp⟩)
   ·exact ⟨by omega,hp⟩
   ·exact ⟨by omega,hp⟩
  ·rintro ⟨hh,hp⟩
   by_cases h:n≤⌊x⌋₊+c
   ·exact Or.inl ⟨by omega,hp⟩
   ·exact Or.inr ⟨⟨by omega,by omega⟩,hp⟩
 have hd:Disjoint B I:=by
  apply QG.mpr
  intro p hp hp'
  have hl:=QA.mp (SL.mp hp).1
  have hr:=(QT.mp (SL.mp hp').1).1
  omega
 rw [← hu,Tv hd,add_sub_cancel_left]
lemma Pw (hx:0≤ x) (hxy:x≤ y)
  {q a c:ℕ} (hq:0< q) (ha:(a+c).Coprime q) :
  |(∑ n∈(QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ a [MOD q]),Cl (n+c)) -
   (y-x)/(q.totient:ℝ)|≤
   AH (y+c) q+AH (x+c) q:=by
 rw [Pv hx hxy]
 have he:By (y+c) q (a+c)-By (x+c) q (a+c) -
   (y-x)/(q.totient:ℝ)=
  (By (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
  (By (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):=by
  rw [sub_div,add_div,add_div]
  ring
 rw [he]
 have Vp:=abs_sub_le
  (By (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
  (By (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [St,zero_sub,abs_neg] at Vp
 exact Vp.trans (RB (Hk hq ha) (Hk hq ha))
lemma EJ {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card≤1) :
  s=∅∨∃ i,s={i}:=by
 rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
 ·exact Or.inl he
 ·exact Or.inr ⟨i,Finset.Subset.antisymm (fun j hj=>QN.mpr
   (card_le_one.mp h j hj i hi)) (Finset.singleton_subset_iff.mpr hi)⟩
def Ax {ι:Type*} [DecidableEq ι] (p:ℝ) (r d:Finset ι):ℝ:=
 if r.card≤1∧d ⊆ r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0
def AC {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ:=
 if d∪e=∅ then 1
 else if (d∪e).card=1∧Ap m (d∪e)=d∪e
  then (m.elim p (fun _=> p-1))⁻¹ else 0
lemma EK (p:ℝ) (f:Finset ι→ℝ) :
  (∑ d:Finset ι,Ax p ∅ d*f d)=f ∅:=by
 rw [sum_eq_single ∅]
 ·simp [Ax]
 ·intro d _ hd
  have hn:¬d ⊆ ∅:=fun h=>hd (Finset.subset_empty.mp h)
  simp [Ax,hn]
 ·simp
lemma DE (p:ℝ) (i:ι) (f:Finset ι→ℝ) :
  (∑ d:Finset ι,Ax p {i} d*f d)=(p-1)⁻¹*(f ∅-p*f {i}):=by
 classical
 rw [← Tk (s₁:=(QR.filter (fun d:Finset ι=> d ⊆ {i})))
  (Tg _ _)]
 ·have he:(QR.filter (fun d:Finset ι=> d ⊆ {i}))={∅,{i}}:=by
   ext d
   simp [Finset.subset_singleton_iff]
  rw [he,Tx (by simp),Finset.sum_singleton]
  simp [Ax]
  ring
 ·intro d _ hd
  have hn:¬ d ⊆ {i}:=fun h=>hd (SL.mpr ⟨Qz _,h⟩)
  simp [Ax,hn]
lemma Dg {ι:Type*} [DecidableEq ι] (m:Option ι) (i:ι) :
  Ap m {i}=if some i=m then ∅ else {i}:=by
 by_cases h:some i=m
 ·subst m
  simp [Ap]
 ·cases m with
  | none=>simp [Ap]
  | some j=>
   rw [RE h]
   ext a
   have hij:i≠j:=fun he=> h (RI some he)
   simp [Ap,QB,QN,and_iff_right_of_imp
    (fun ha:a=i=>ha ▸ hij)]
lemma Dh {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) :
 AC p m (∅:Finset ι) ∅=1:=by simp [AC]
lemma Di {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
  {d e:Finset ι} {i:ι} (h:d∪e={i}) :
  AC p m d e=if some i=m then 0 else (m.elim p (fun _=> p-1))⁻¹:=by
 unfold AC
 rw [h,Dg]
 by_cases hi:some i=m<;>simp [hi]
lemma Px {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
  {i j:ι} (hij:i≠j) :
  AC p m {i} {j}=0:=by
 have WK:({i}∪{j}:Finset ι).card=2:=by
  rw [Finset.singleton_union,Finset.card_insert_of_notMem (by simpa using hij)]
  simp
 have he:({i}∪{j}:Finset ι)≠∅:=fun h=>by simp [h] at WK
 unfold AC
 rw [RE he,RE (fun h=>by have:=h.1; omega)]
lemma Py (p:ℝ) (m:Option ι) (a b:Finset ι) :
  (∑ d:Finset ι,∑ e:Finset ι,Ax p a d*Ax p b e*
   AC p m d e)=Bp p m (a,b):=by
 classical
 by_cases ha:a.card≤1
 ·by_cases hb:b.card≤1
  ·let q:=m.elim p (fun _=> p-1)
   let M:=AC p m
   let C:=Ax (ι:=ι) p
   have Vj:(∑ d:Finset ι,∑ e:Finset ι,C a d*C b e*M d e)=
     ∑ d:Finset ι,C a d*(∑ e:Finset ι,C b e*M d e):=by
    refine SM rfl (fun d _=>?_)
    simp only [SO,RJ]
   rw [Vj]
   rcases EJ ha with (rfl | ⟨i,rfl⟩)<;>
    rcases EJ hb with (rfl | ⟨j,rfl⟩)
   ·cases m<;>simp [C,M,EK,Dh,Bp,Ap]
   ·dsimp only [C,M]
    rw [EK,DE,Dh,
     Di p m (by simp:(∅:Finset ι)∪{j}={j})]
    by_cases h:some j=m<;>
     simp [Bp,Dg,h,show Ap m (∅:Finset ι)=∅ by cases m<;>simp [Ap],
      RY]<;>ring_nf<;>simp
   ·dsimp only [C,M]
    rw [DE]
    simp_rw [EK]
    rw [Dh,Di p m (by simp:({i}:Finset ι)∪∅={i})]
    by_cases h:some i=m<;>
     simp [Bp,Dg,h,show Ap m (∅:Finset ι)=∅ by cases m<;>simp [Ap],
      RY]<;>ring_nf<;>simp
   ·dsimp only [C,M]
    rw [DE]
    simp_rw [DE]
    rw [Dh,
     Di p m (by simp:(∅:Finset ι)∪{j}={j}),
     Di p m (by simp:({i}:Finset ι)∪∅={i})]
    by_cases hij:i=j
    ·subst j
     rw [Di p m (by simp:({i}:Finset ι)∪{i}={i})]
     by_cases hi:some i=m<;>
      simp [Bp,Dg,hi,RY,Sg]<;>ring
    ·rw [Px p m hij]
     by_cases hi:some i=m<;>by_cases hj:some j=m
     ·exact (hij (Option.some.inj (hi.trans hj.symm))).elim
     all_goals simp [Bp,Dg,hi,hj,Ne.symm hij,Finset.inter_singleton,
      RY,Sg]<;>ring
  ·simp [Ax,Bp,hb]
 ·simp [Ax,Bp,ha]
def Bk (p:β→ℝ) (y:(β→Finset ι)→ℝ)
  (d:β→Finset ι):ℝ:=
 ∑ r:β→Finset ι,y r*∏ j:β,Ax (p j) (r j) (d j)
lemma Ho {β α:Type*} [Fintype β] [DecidableEq β] [Fintype α] (F:(β→α)→(β→α)→ℝ) :
  (∑ z:β→α×α,F (fun j=>(z j).1) (fun j=>(z j).2))=
   ∑ x,∑ y,F x y:=by
 rw [← Fintype.sum_prod_type' F]
 exact Rv (Equiv.arrowProdEquivProdArrow β (fun _=>α) (fun _=>α)) _ _ (fun _=>rfl)
lemma Pz (p:β→ℝ) (y:(β→Finset ι)→ℝ) (m:Option ι) :
  (∑ d:β→Finset ι,∑ e:β→Finset ι,
   Bk p y d*Bk p y e*
    ∏ j:β,AC (p j) m (d j) (e j))=
   ∑ a:β→Finset ι×Finset ι,y (fun j=>(a j).1)*y (fun j=>(a j).2)*
    ∏ j:β,Bp (p j) m (a j):=by
 classical
 rw [← Ho (fun d e=>Bk p y d*Bk p y e*
    ∏ j,AC (p j) m (d j) (e j))]
 unfold Bk
 rw [Hm y y
    (fun j r (z:Finset ι×Finset ι)=>Ax (p j) r z.1)
    (fun j s (z:Finset ι×Finset ι)=>Ax (p j) s z.2)
    (fun j z=>AC (p j) m z.1 z.2)]
 simp_rw [UU,Py]
 exact (Ho (fun r s=> y r*y s*∏ j,Bp (p j) m (r j,s j))).symm
def EL {β ι:Type*} [Fintype β] [DecidableEq ι] (a:β→Finset ι) (i:ι):Finset β:=
 QR.filter (fun p=> i∈a p)
def As {ι:Type*} [DecidableEq ι] (a:T→Finset ι):Finset T:=
 QR.filter (fun p=> a p≠∅)
lemma PA (hT:∀ p∈T,0< p) {s t:Finset T} (hst:s ⊆ t) :
  Ab s≤Ab t:=
 Finset.prod_le_prod_of_subset_of_one_le' hst (fun p _ _=>hT p p.2)
lemma PB (hT:∀ p∈T,0< p) (a:T→Finset ι) :
  Ab (As a)≤
   ∏ i:ι,Ab (EL a i):=by
 classical
 unfold Ab As EL
 simp only [Te]
 rw [Finset.prod_comm]
 refine Finset.prod_le_prod' (fun p _=>?_)
 rw [← Te,Finset.filter_mem_eq_inter,Finset.univ_inter,Tl]
 by_cases h:a p=∅
 ·simp [h]
 ·rw [RM h]
  have hc:=Finset.card_pos.mpr (QK.mpr h)
  exact (pow_one (p:ℕ)).symm.trans_le
   (Nat.pow_le_pow_right (hT p p.2) hc)
def AB (R:ℝ) (c:(ι→Fin L)→ℝ) (a:T→Finset ι):ℝ:=
 Cd R c (fun i=>Ab (EL a i))
lemma EM (hT:∀ p∈T,0< p) {L:ℕ} (hL:0<L) {R:ℝ} (hR:1≤R)
  (c:(ι→Fin L)→ℝ) (hc:∀ a,L<∑ i,((a i).val+1)→c a=0)
  {r:T→Finset ι} (hr:AB R c r≠0) :
  (Ab (As r):ℝ)≤R:=by
 by_contra! h
 apply hr
 unfold AB
 apply Pp hL hR c hc
 apply h.trans_le
 rw [← UG]
 exact_mod_cast PB hT r
lemma EN (hT:∀ p∈T,0< p) (y:(T→Finset ι)→ℝ) (R:ℝ)
  (hy:∀ r,y r≠0→(Ab (As r):ℝ)≤R)
  {d:T→Finset ι} (hd:Bk (fun p:T=>(p:ℕ)) y d≠0) :
  (∀ p,(d p).card≤1)∧(Ab (As d):ℝ)≤R:=by
 classical
 obtain ⟨r,hr⟩:∃ r:T→Finset ι,y r*∏ p:T,
   Ax (p:ℕ) (r p) (d p)≠0:=by
  by_contra! hh
  exact hd (Tb (fun r _=>hh r))
 have hr₁:∀ p:T,(r p).card≤1∧d p ⊆ r p:=by
  intro p
  by_contra h
  have Vg:Ax (p:ℕ) (r p) (d p)=0:=RE h
  exact hr (by rw [Th (Qz p) Vg,RZ])
 have hr₂:y r≠0:=fun h=>hr (by rw [h,Sf])
 have Vc:As d ⊆ As r:=by
  intro p hp
  have hd':=(SL.mp hp).2
  apply SL.mpr
  refine ⟨Qz _,fun he=>?_⟩
  exact hd' (Finset.subset_empty.mp (he ▸ (hr₁ p).2))
 exact ⟨fun p=>(QD (hr₁ p).2).trans (hr₁ p).1,
  (UB.mpr (PA hT Vc)).trans (hy r hr₂)⟩
def AT (W L:ℕ) (R:ℝ):ℝ:=
 ((W.totient:ℝ)/(W:ℝ))*QY R/(L:ℝ)
lemma EO (hW:0<W) (hL:0<L) {R:ℝ} (hR:1<R) :
  0<AT W L R:=
 Sx (Sd (Sx (Rd.mpr (Uy.mpr hW)) (Rd.mpr hW))
  (QW hR)) (Rd.mpr hL)
lemma DF (hW:0<W) (hL:0<L) :
  Tendsto (AT W L) atTop atTop:=by
 have hρ:(0:ℝ)<W.totient/(W:ℝ):=
  Sx (Rd.mpr (Uy.mpr hW)) (Rd.mpr hW)
 have ht:=tendsto_log_atTop.const_mul_atTop hρ
 exact ht.atTop_div_const (Rd.mpr hL)
lemma Hp (hW:0<W) (j:Fin L) :
  Tendsto (fun R:ℝ=>AW W R j/AT W L R) atTop (𝓝 1):=by
 obtain ⟨C,_,hC⟩:=Pe hW
 have hL:=Nat.zero_lt_of_lt j.isLt
 have We:∀ᶠ R:ℝ in atTop,|AW W R j-AT W L R|≤C:=by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  exact hC R hR j
 have ht:=
  tendsto_bdd_div_atTop_nhds_zero
   (We.mono (fun t h=>(Sp.mp h).1))
   (We.mono (fun t h=>(Sp.mp h).2))
   (DF hW hL)
 have ht':=ht.add (tendsto_const_nhds (x:=(1:ℝ)) (f:=(atTop:Filter ℝ)))
 have he:(fun R:ℝ=>(AW W R j-AT W L R)/AT W L R+1)
   =ᶠ[atTop] (fun R:ℝ=>AW W R j/AT W L R):=by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
  rw [sub_div,div_self (EO hW hL hR).ne',Sl]
 simpa only [Sw] using ht'.congr' he
def Bd {ι:Type*} [Fintype ι] (m:Option ι):ℕ:=
 Fintype.card ι+m.elim 0 (fun _=>1)
lemma PC (c:(ι→Fin L)→ℝ) (m:Option ι) (u:ℝ) (x:Fin L→ℝ) :
  AA c m (fun j=> u*x j)=
   u^Bd m*AA c m x:=by
 classical
 have Vh:(∏ i:ι,u*(if some i=m then u else 1))=u^Bd m:=by
  rw [Tm,Tl,Tf]
  cases m with
  | none=>simp [Bd]
  | some j=>
   rw [show (∏ i:ι,if some i=some j then u else 1)=u by
    rw [Finset.prod_eq_single j]
    ·simp
    ·intro i _ h
     simp [h]
    ·simp]
   simp [Bd,Sg]
 unfold AA
 simp only [SO]
 refine SM rfl (fun a _=>SM rfl (fun b _=>?_))
 have Vw:∀ i:ι,
   (if some i=m then (u*x (a i))*(u*x (b i))
    else if a i=b i then u*x (a i) else 0)=
   (u*(if some i=m then u else 1))*
    (if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0):=by
  intro i
  by_cases hi:some i=m
  ·simp only [hi,if_true]
   ring
  ·by_cases hab:a i=b i<;>simp [hi,hab]
 simp only [Vw,Tm,Vh]
 ring
lemma PD (hW:0<W) (c:(ι→Fin L)→ℝ) (m:Option ι) :
  Tendsto (fun R:ℝ=>AA c m (fun j=>AW W R j/AT W L R))
   atTop (𝓝 (AA c m (fun _=>1))):=by
 unfold AA
 apply tendsto_finsetSum _ (fun a _=>?_)
 apply tendsto_finsetSum _ (fun b _=>?_)
 apply Tendsto.const_mul
 apply tendsto_finsetProd _ (fun i _=>?_)
 have h₁:=Hp hW (a i)
 have h₂:=Hp hW (b i)
 by_cases hi:some i=m
 ·simpa only [hi,if_true] using h₁.mul h₂
 ·by_cases hab:a i=b i
  ·simpa only [hi,if_false,hab,if_true] using h₁
  ·simpa only [hi,if_false,hab] using
    (tendsto_const_nhds (x:=(0:ℝ)) (f:=(atTop:Filter ℝ)))
lemma PE (c:(ι→Fin L)→ℝ) :
  AA c (none:Option ι) (fun _=>1)=∑ a:ι→Fin L,(c a)^2:=by
 classical
 unfold AA
 simp only [Option.some_ne_none,if_false]
 refine SM rfl (fun a _=>?_)
 rw [sum_eq_single a]
 ·simp [pow_two]
 ·intro b _ hb
  have hne:¬ ∀ i,a i=b i:=fun h=>hb (funext h).symm
  obtain ⟨i,hi⟩:=not_forall.mp hne
  rw [Th (Qz i) (RE hi),RZ]
 ·simp
lemma PF {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] (a:ι→σ) (m:ι) (c:(ι→σ)→ℝ) :
  (∑ b∈(QR:Finset (ι→σ)).filter (fun b=>∀ i,i≠m→a i=b i),c b)=
   ∑ j:σ,c (UV a m j):=by
 classical
 refine Tw (fun b:ι→σ=> b m) (UV a m) ?_ ?_ ?_ ?_ ?_
 ·simp
 ·intro j _
  exact SL.mpr ⟨Qz _,fun i hi=>(UX hi j a).symm⟩
 ·intro b hb
  funext i
  by_cases hi:i=m
  ·subst i
   simp
  ·rw [UX hi]
   exact (SL.mp hb).2 i hi
 ·simp
 ·intro b hb
  congr
  funext i
  by_cases hi:i=m
  ·subst i
   simp
  ·rw [UX hi]
   exact ((SL.mp hb).2 i hi).symm
lemma PG (c:(ι→Fin L)→ℝ) (m:ι) (j₀:Fin L) :
  AA c (some m) (fun _=>1)=
   ∑ a∈(QR:Finset (ι→Fin L)).filter (fun a=> a m=j₀),
    (∑ j:Fin L,c (UV a m j))^2:=by
 classical
 unfold AA
 have Vh (a b:ι→Fin L) :
   (∏ i:ι,(if some i=some m then (1:ℝ)*1 else if a i=b i then 1 else 0))=
    if ∀ i,i≠m→a i=b i then 1 else 0:=by
  by_cases h:∀ i,i≠m→a i=b i
  ·rw [RM h]
   apply Finset.prod_eq_one
   intro i _
   by_cases hi:i=m
   ·simp [hi]
   ·simp [hi,h i hi]
  ·rw [RE h]
   obtain ⟨i,hh⟩:=not_forall.mp h
   have hi:i≠m:=fun he=>hh (fun hn=>(hn he).elim)
   have hab:a i≠b i:=fun he=>hh (fun _=>he)
   exact Th (Qz i) (by simp [hi,hab])
 change (∑ a:ι→Fin L,∑ b:ι→Fin L,c a*c b*
  ∏ i:ι,(if some i=some m then (1:ℝ)*1 else if a i=b i then 1 else 0))=_
 simp_rw [Vh,RJ,← SO]
 have YZ (a:ι→Fin L) :
   (∑ b:ι→Fin L,c b*(if ∀ i,i≠m→a i=b i then 1 else 0))=
    ∑ j:Fin L,c (UV a m j):=by
  simp
  rw [← SS]
  exact PF a m c
 simp_rw [YZ]
 let U:=(QR:Finset (ι→Fin L)).filter (fun a=> a m=j₀)
 let e:(ι→Fin L) ≃ U×Fin L:=
  {toFun:=fun a=>(⟨UV a m j₀,by simp [U]⟩,a m)
   invFun:=fun af=>UV af.1 m af.2
   left_inv:=fun a=>by
    funext i
    by_cases hi:i=m<;>simp [hi,UX]
   right_inv:=fun af=>by
    apply Prod.ext
    ·apply Subtype.ext
     funext i
     have ha:=(SL.mp af.1.2).2
     by_cases hi:i=m<;>simp [hi,ha,UX]
    ·simp }
 have heq:(∑ a:ι→Fin L,c a*∑ j:Fin L,c (UV a m j))=
   ∑ af:U×Fin L,c (UV af.1 m af.2)*
    ∑ j:Fin L,c (UV af.1 m j):=by
  apply Rv e
  intro a
  change c a*(∑ j:Fin L,c (UV a m j))=
   c (UV (UV a m j₀) m (a m))*
    ∑ j:Fin L,c (UV (UV a m j₀) m j)
  simp [Function.update_idem]
 rw [heq,UU]
 change _=∑ a∈U,_
 rw [Finset.sum_subtype U (fun _=>Iff.rfl)]
 refine SM rfl (fun a _=>?_)
 change (∑ y:Fin L,c (UV (a:ι→Fin L) m y)*
  ∑ j:Fin L,c (UV (a:ι→Fin L) m j))=_
 rw [← SQ,pow_two]
lemma PH {p:ℝ} (hp:2≤ p) (d:Finset ι) :
  (∑ r:Finset ι,|Ax p r d|)≤(1+(p-1)⁻¹)^Fintype.card ι:=by
 classical
 let w:=(p-1)⁻¹
 have hw:0≤ w:=inv_nonneg.mpr (by linarith)
 by_cases hd:d.card≤1
 ·rcases EJ hd with (rfl | ⟨i,rfl⟩)
  ·rw [← EE w]
   refine SN (fun r _=>?_)
   unfold Ax
   split
   ·rw [Finset.card_empty,pow_zero,RU,RP (Sz hw _)]
   ·rw [abs_zero]
    exact Sz hw _
  ·rw [sum_eq_single ({i}:Finset ι)]
   ·have he:w*p=1+w:=by
     unfold w
     field_simp [show p-1≠0 by linarith]
     ring
    simp [Ax,Finset.Subset.rfl,if_true,RR,abs_neg,RP (show 0≤(p-1)⁻¹ from hw),RP (show 0≤ p by linarith)]
    rw [he]
    apply le_self_pow₀ (by linarith)
    exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)
   ·intro r _ hr
    have h:¬ (r.card≤1∧({i}:Finset ι) ⊆ r):=by
     rintro ⟨hc,Vc⟩
     exact hr (Finset.eq_of_subset_of_card_le Vc (by simpa using hc)).symm
    rw [Ax,RE h,abs_zero]
   ·simp
 ·have hz:∀ r:Finset ι,Ax p r d=0:=by
   intro r
   unfold Ax
   rw [RE (fun h=>hd ((QD h.2).trans h.1))]
  simp [hz]
  exact Sz (by linarith) _
lemma Hq (hT:∀ p∈T,2≤ p) (y:(T→Finset ι)→ℝ) {C:ℝ} (hC:0≤C)
  (hy:∀ r,|y r|≤C) (d:T→Finset ι) :
  |Bk (fun p:T=>(p:ℕ)) y d|≤
   C*(∏ p:T,(1+Ao p))^Fintype.card ι:=by
 classical
 unfold Bk
 calc
   _≤∑ r:T→Finset ι,|y r*∏ p:T,Ax (p:ℕ) (r p) (d p)|:=
    Ts _ _
   _≤∑ r:T→Finset ι,C*∏ p:T,|Ax (p:ℕ) (r p) (d p)|:=by
    refine SN (fun r _=>?_)
    rw [RR,Finset.abs_prod]
    exact Rx (hy r) (SZ (fun _ _=>RH _))
   _=C*∏ p:T,(∑ a:Finset ι,|Ax (p:ℕ) a (d p)|):=by
    rw [← SO,← Ru (fun (p:T) (r:Finset ι)=>
     |Ax (p:ℕ) r (d p)|)]
   _≤_:=by
    rw [← Tn]
    apply Rw _ hC
    refine To (fun p _=>SR (fun _ _=>RH _)) (fun p _=>?_)
    exact PH (by exact_mod_cast hT p p.2) (d p)
lemma PI (hT:∀ p∈T,0< p)
  (s t:Finset T) :
  Ab (s∪t)≤Ab s*Ab t:=by
 classical
 have he:=Finset.prod_union_inter (s₁:=s) (s₂:=t) (f:=fun p:T=>(p:ℕ))
 change Ab (s∪t)*Ab (s∩t)=
  Ab s*Ab t at he
 rw [← he]
 exact Nat.le_mul_of_pos_right _ (Ti (fun p _=>hT p p.2))
lemma Hr (hT:∀ p∈T,2≤ p) {R:ℝ} (hR:0≤R) (S:Finset (T→Finset ι))
  (hS:∀ d∈S,(∀ p,(d p).card≤1)∧(Ab (As d):ℝ)≤R) :
  (S.card:ℝ)≤R*(∏ p:T,(1+Ao p))^Fintype.card ι:=by
 classical
 let g:T→Finset ι→ℝ:=fun p d=>(Ao p)^d.card
 have Za:∀ p:T,0≤Ao p:=by
  intro p
  have h:(2:ℝ)≤(p:ℕ):=by exact_mod_cast hT p p.2
  exact inv_nonneg.mpr (by linarith)
 calc
  _=∑ _d∈S,(1:ℝ):=by simp
  _≤∑ d∈S,R*∏ p:T,g p (d p):=by
   refine SN (fun d hd=>?_)
   obtain ⟨Wl,hR'⟩:=hS d hd
   have Vm:(0:ℝ)<Ab (As d):=by exact Rd.mpr (Ti (fun p _=>by have:=hT p p.2; omega))
   have Vh:((Ab (As d):ℕ):ℝ)⁻¹≤∏ p:T,g p (d p):=by
    rw [Ab,UG,← prod_inv_distrib,As,Te]
    refine To (fun p _=>by split<;>positivity) (fun p _=>?_)
    by_cases hp:d p=∅
    ·simp [hp,g]
    ·have hc:=le_antisymm (Wl p)
      (Finset.card_pos.mpr (QK.mpr hp))
     simp [RM hp,g,hc]
     have h:(2:ℝ)≤(p:ℕ):=by exact_mod_cast hT p p.2
     exact inv_anti₀ (by linarith) (by linarith)
   calc
    1=(Ab (As d):ℝ)*
      (Ab (As d):ℝ)⁻¹:=(mul_inv_cancel₀ Vm.ne').symm
    _≤R*(∏ p:T,g p (d p)):=RG hR' Vh (inv_nonneg.mpr Vm.le) hR
  _≤∑ d:T→Finset ι,R*∏ p:T,g p (d p):=
   SP (subset_univ _) (fun d _ _=>
    RA hR (SZ (fun p _=>Sz (Za p) _)))
  _=_:=by
   rw [← SO,← Ru g,← Tn]
   simp only [g,EE]
def AD {ι:Type*} {T:Finset ℕ} (h:ι→ℕ) (n:ℕ) (d:T→Finset ι):ℝ:=by
 classical
 exact if ∀ p:T,∀ i∈d p,(p:ℕ)∣n+h i then 1 else 0
lemma Hs {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (h:ι→ℕ) (n:ℕ) (d e:T→Finset ι) :
  AD h n d*AD h n e=
   AD h n (fun p=> d p∪e p):=by
 classical
 have he:(∀ p:T,∀ i∈d p∪e p,(p:ℕ)∣n+h i)↔
   (∀ p:T,∀ i∈d p,(p:ℕ)∣n+h i)∧(∀ p:T,∀ i∈e p,(p:ℕ)∣n+h i):=by
  constructor
  ·exact fun hh=>⟨fun p i hi=>hh p i (Finset.mem_union_left _ hi),
    fun p i hi=>hh p i (Finset.mem_union_right _ hi)⟩
  ·rintro ⟨hd,he⟩ p i hi
   exact (QI.mp hi).elim (hd p i) (he p i)
 unfold AD
 by_cases hd:∀ p:T,∀ i∈d p,(p:ℕ)∣n+h i
 ·by_cases he':∀ p:T,∀ i∈e p,(p:ℕ)∣n+h i
  ·rw [RM hd,RM he',RM (he.mpr ⟨hd,he'⟩),RL]
  ·rw [RM hd,RE he',RE (fun h=>he' (he.mp h).2),RZ]
 ·rw [RE hd,RE (fun h=>hd (he.mp h).1),Sf]
def Bz {ι:Type*} (h:ι→ℕ) (m:Option ι) (n:ℕ):ℝ:=
 m.elim 1 (fun i=>Cl (n+h i))
def CG (h:ι→ℕ) (coeff:(T→Finset ι)→ℝ) (n:ℕ):ℝ:=
 ∑ d:T→Finset ι,coeff d*AD h n d
lemma PJ (h:ι→ℕ) (coeff:(T→Finset ι)→ℝ) (S:Finset ℕ) (m:Option ι) :
  (∑ n∈S,CG h coeff n^2*Bz h m n)=
   ∑ d:T→Finset ι,∑ e:T→Finset ι,coeff d*coeff e*
    ∑ n∈S,AD h n (fun p=> d p∪e p)*Bz h m n:=by
 classical
 calc
  _=∑ n∈S,∑ d:T→Finset ι,∑ e:T→Finset ι,coeff d*coeff e*
     (AD h n (fun p=> d p∪e p)*Bz h m n):=by
   refine SM rfl (fun n _=>?_)
   rw [pow_two,CG,Finset.sum_mul_sum,SQ]
   simp only [SQ]
   refine SM rfl (fun d _=>SM rfl (fun e _=>?_))
   rw [← Hs]
   ring
  _=_:=by
   rw [SW]
   refine SM rfl (fun d _=>?_)
   rw [SW]
   refine SM rfl (fun e _=>?_)
   rw [SO]
def BH {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (W:ℕ) (d:T→Finset ι):ℕ:=
 W*Ab (As d)
lemma Ht (hp:∀ p∈T,p.Prime) (VJ:∀ p∈T,¬ p∣W) (s:Finset T) :
  (W*Ab s).totient=W.totient*∏ p∈s,((p:ℕ)-1):=by
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 have VC:Ab s=∏ p∈s.map e,p:=by rw [Tq]; rfl
 have Vf:∀ p∈s.map e,p.Prime:=by
  intro p pp
  obtain ⟨p,_,rfl⟩:=SY.mp pp
  exact hp p p.2
 have Va:W.Coprime (Ab s):=
  Nat.Coprime.prod_right (fun p _=>((hp p p.2).coprime_iff_not_dvd.mpr (VJ p p.2)).symm)
 rw [Nat.totient_mul Va,VC,Nat.totient_eq_div_primeFactors_mul (∏ p∈s.map e,p),
  UO Vf,Nat.div_self (Ti (fun p hp=>(Vf p hp).pos)),
  RL,Tq]
 rfl
lemma PK {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ} (hW:0<W) (hp:∀ p∈T,p.Prime) (d:T→Finset ι) :
  0<BH W d:=
 Rl hW (Ti (fun p _=>(hp p p.2).pos))
def BV {ι:Type*} (h:ι→ℕ) (m:Option ι)
  (x y:ℝ) (q:ℕ):ℝ:=
 m.elim 2 (fun i=>AH (y+h i) q+AH (x+h i) q)
lemma PL {ι:Type*} (h:ι→ℕ) (m:Option ι)
  (x y:ℝ) (q:ℕ):0≤BV h m x y q:=by
 cases m with
 | none=>norm_num [BV]
 | some i=>exact add_nonneg (Cw _ _) (Cw _ _)
lemma PM {ι:Type*} [DecidableEq ι] {W ν:ℕ} (hW:0<W) (h:ι→ℕ) (Va:∀ i,(ν+h i).Coprime W)
  {R x y:ℝ} (hx:0≤ x) (hxy:x≤ y) (hRx:R≤ x)
  (hsep:∀ p∈Ae W R,UW (fun i=> h i % p))
  (m:Option ι) (d:Ae W R→Finset ι) :
  |(∑ n∈(QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ ν [MOD W]),
   AD h n d*Bz h m n) -
   ((y-x)/(m.elim (W:ℝ) (fun _=>(W.totient:ℝ))))*
   (∏ p:Ae W R,AC (p:ℕ) m (d p) ∅)|≤
   BV h m x y (BH W d):=by
 classical
 let T:=Ae W R
 let P:=As d
 let Q:=BH W d
 let I:=(QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ ν [MOD W])
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 have hp:∀ p∈T,p.Prime:=fun p hp=>Bj hp
 have hn:∀ p∈T,¬ p∣W:=fun p hp=>CF hp
 by_cases hg:∀ p:T,(d p).card≤1∧Ap m (d p)=d p
 ·let iₚ:(p:T)→p∈P→ι:=fun p hp=>
   (QK.mpr (SL.mp hp).2).choose
  have hip (p:T) (hp:p∈P):iₚ p hp∈d p:=
   (QK.mpr (SL.mp hp).2).choose_spec
  let a:ℕ→ℕ:=fun p=>
   if hp:p∈T then if hs:(⟨p,hp⟩:T)∈P then h (iₚ _ hs) else 0 else 0
  have ha (p:T) (hs:p∈P):a p=h (iₚ p hs):=by
   unfold a
   rw [dif_pos p.2,dif_pos hs]
  have hQ:Q=W*∏ p∈P.map e,p:=by
   rw [Tq]
   rfl
  obtain ⟨z,hz⟩:=Ps (ν:=ν) hW (P.map e)
   (fun p hp'=>by obtain ⟨p,_,rfl⟩:=SY.mp hp'; exact hp p p.2)
   (fun p hp'=>by obtain ⟨p,_,rfl⟩:=SY.mp hp'; exact hn p p.2) a
  rw [← hQ] at hz
  have VP:∀ n:ℕ,
    (∀ p:T,∀ j∈d p,(p:ℕ)∣n+h j)↔
     ∀ p∈P.map e,p∣n+a p:=by
   intro n
   constructor
   ·intro hh p hp'
    obtain ⟨p,hs,rfl⟩:=SY.mp hp'
    change (p:ℕ)∣n+a p
    rw [ha p hs]
    exact hh p _ (hip p hs)
   ·intro hh p j hj
    have hs:p∈P:=SL.mpr ⟨Qz _,
     fun h=>by simpa [h] using hj⟩
    have Vo:=hh p (Finset.mem_map_of_mem _ hs)
    rw [ha p hs] at Vo
    rwa [card_le_one.mp (hg p).1 _ (hip p hs) _ hj] at Vo
  have Vj:(∑ n∈I,AD h n d*Bz h m n)=
    ∑ n∈(QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ z [MOD Q]),Bz h m n:=by
   have heq:I.filter (fun n=>∀ p:T,∀ j∈d p,(p:ℕ)∣n+h j)=
     (QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ z [MOD Q]):=by
    ext n
    simp only [I,SL,VP,hz,and_assoc]
   simp only [AD,ite_mul,RL,Sf]
   rw [← SS,heq]
  have Wo:(∏ p:T,AC (p:ℕ) m (d p) ∅)=
    ∏ p∈P,(m.elim (p:ℝ) (fun _=>(p:ℝ)-1))⁻¹:=by
   rw [show P=QR.filter (fun p=> d p≠∅) from rfl,Te]
   refine SU rfl (fun p _=>?_)
   by_cases hu:d p=∅
   ·simp [hu,Dh]
   ·have hc:(d p).card=1:=le_antisymm (hg p).1
     (Finset.card_pos.mpr (QK.mpr hu))
    simp [AC,hu,hc,(hg p).2]
  rw [Vj,Wo]
  have Wc:=PK hW hp d
  cases m with
  | none=>
   simp only [Bz,BV,Option.elim_none,zST,RQ,RU]
   have WM:(y-x)/(W:ℝ)*∏ p∈P,(↑(p:ℕ):ℝ)⁻¹=(y-x)/(Q:ℝ):=by
    rw [prod_inv_distrib,RY,RJ,← mul_inv]
    congr 1
    simp only [Q,BH,Ab,P,Uz,UG]
   rw [WM]
   exact Pl hx hxy Wc
  | some j=>
   simp only [Bz,BV,Option.elim_some]
   have WM:(y-x)/(W.totient:ℝ)*∏ p∈P,((↑(p:ℕ):ℝ)-1)⁻¹=
     (y-x)/(Q.totient:ℝ):=by
    rw [prod_inv_distrib,RY,RJ,← mul_inv]
    congr 1
    rw [show Q=W*Ab P from rfl,Ht hp hn,
     Uz,UG]
    congr 1
    apply RI (fun x:ℝ=>(W.totient:ℝ)*x)
    exact SU rfl (fun p _=>by rw [Rm (hp p p.2).one_le,UA])
   rw [WM]
   apply Pw hx hxy Wc
   change (z+h j).Coprime Q
   rw [hQ]
   have hzm:=(hz z).mp (UL.refl _)
   apply Pu _ (fun p hp'=>by
    obtain ⟨p,_,rfl⟩:=SY.mp hp'
    exact hp p p.2) (fun p hp'=>by
    obtain ⟨p,_,rfl⟩:=SY.mp hp'
    exact hn p p.2) a hzm (Va j)
   intro p hs
   obtain ⟨p,hp',rfl⟩:=SY.mp hs
   change a p % (p:ℕ)≠h j % (p:ℕ)
   rw [ha p hp']
   intro he
   have hj:iₚ p hp'=j:=hsep p p.2 he
   have hi:=hip p hp'
   rw [hj,← (hg p).2,EF] at hi
   exact hi.1 rfl
 ·obtain ⟨p,hpbad⟩:=not_forall.mp hg
  have hne:d p≠∅:=by
   intro h
   apply hpbad
   rw [h]
   cases m<;>simp [Ap]
  have Zb:AC (p:ℕ) m (d p) ∅=0:=by
   simp only [AC,Finset.union_empty,RE hne]
   rw [RE (fun hh=>hpbad ⟨hh.1.le,hh.2⟩)]
  have Vg:∑ n∈I,AD h n d*Bz h m n=0:=by
   refine Tb (fun n hnI=>?_)
   by_cases hs:∀ q:T,∀ i∈d q,(q:ℕ)∣n+h i
   ·rw [AD,RM hs,RL]
    have hc:(d p).card≤1:=card_le_one.mpr (fun i hi j hj=>by
     apply hsep p p.2
     exact UL.add_left_cancel' n ((UE.mpr (hs p i hi)).trans
      (UE.mpr (hs p j hj)).symm))
    have Xi:Ap m (d p)≠d p:=fun he=>hpbad ⟨hc,he⟩
    cases m with
    | none=>exact (Xi rfl).elim
    | some j=>
     have hj:j∈d p:=by
      by_contra h
      exact Xi (erase_eq_of_notMem h)
     have WL:=hs p j hj
     have Zc:x<(n:ℝ):=
      (Nat.floor_lt hx).mp (QT.mp (SL.mp hnI).1).1
     have hpR:((p:ℕ):ℝ)≤R:=
      (UB.mpr (QT.mp (mem_of_mem_filter _ p.2)).2).trans
       (Uw (by
        by_contra! VM
        have h0:=Nat.floor_eq_zero.mpr (show R<1 by linarith)
        have Vs:=(QT.mp (mem_of_mem_filter _ p.2)).2
        have Vm:=(hp p p.2).pos
        omega))
     have hlt:(p:ℕ)< n+h j:=by
      have hpn:(p:ℕ)< n:=by exact_mod_cast hpR.trans_lt (hRx.trans_lt Zc)
      omega
     have Zd:¬ (n+h j).Prime:=by
      intro Vf
      rcases (Nat.dvd_prime Vf).mp WL with h1 | he
      ·exact (hp p p.2).ne_one h1
      ·omega
     exact RE Zd
   ·rw [AD,RE hs,Sf]
  rw [Vg,Th (Qz p) Zb,RZ,St,abs_zero]
  exact PL _ _ _ _ _
lemma Hu {α:Type*} [Fintype α] (coeff:α→ℝ)
  (obs pred err:α×α→ℝ) {B:ℝ} (hB:0≤B) (hc:∀ d,|coeff d|≤B)
  (he:∀ d,|obs d-pred d|≤err d) :
  |(∑ d:α×α,coeff d.1*coeff d.2*obs d) -
   ∑ d:α×α,coeff d.1*coeff d.2*pred d|≤
   B^2*∑ d∈(QR.filter (fun d=>coeff d≠0))×ˢ
    (QR.filter (fun d=>coeff d≠0)),err d:=by
 classical
 let S:=(QR:Finset α).filter (fun d=>coeff d≠0)
 let f:α×α→ℝ:=fun d=>coeff d.1*coeff d.2*(obs d-pred d)
 have VA:(∑ d:α×α,coeff d.1*coeff d.2*obs d) -
   (∑ d:α×α,coeff d.1*coeff d.2*pred d)=∑ d:α×α,f d:=by
  rw [← Ta]
  exact SM rfl (fun _ _=>(mul_sub ..).symm)
 rw [VA,← Tk (s₁:=S×ˢ S) (s₂:=QR) (subset_univ _)]
 ·calc
   _≤∑ d∈S×ˢ S,|f d|:=Ts _ _
   _≤∑ d∈S×ˢ S,B^2*err d:=by
    refine SN (fun d _=>?_)
    simp only [f,RR,pow_two]
    exact RG (RG (hc _) (hc _) (RH _) hB) (he d) (RH _)
     (RA hB hB)
   _=_:=(SO ..).symm
 ·intro d _ hd
  have Vg:coeff d.1=0∨coeff d.2=0:=by
   by_contra! hn
   exact hd (QL.mpr ⟨SL.mpr ⟨Qz _,hn.1⟩,
    SL.mpr ⟨Qz _,hn.2⟩⟩)
  rcases Vg with h | h<;>simp [f,h]
lemma PN {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι) :
  AC p m d e=AC p m (d∪e) ∅:=by
 simp [AC]
def Ce (W:ℕ) (R:ℝ) (y:(Ae W R→Finset ι)→ℝ) (m:Option ι):ℝ:=
 ∑ a:Ae W R→Finset ι×Finset ι,y (fun p=>(a p).1)*y (fun p=>(a p).2)*
  ∏ p:Ae W R,Bp (p:ℕ) m (a p)
set_option maxHeartbeats 1500000 in
lemma PO (hW:0<W) (h:ι→ℕ) (Va:∀ i,(ν+h i).Coprime W)
  {R x y:ℝ} (hx:0≤ x) (hxy:x≤ y) (hRx:R≤ x)
  (hsep:∀ p∈Ae W R,UW (fun i=> h i % p))
  (a:(Ae W R→Finset ι)→ℝ)
  (m:Option ι) {B:ℝ} (hB:0≤B)
  (VW:∀ d,|Bk (fun p:Ae W R=>(p:ℕ)) a d|≤B) :
  let T:=Ae W R;
  let coeff:=Bk (fun p:T=>(p:ℕ)) a;
  let S:Finset (T→Finset ι):=QR.filter (fun d=>coeff d≠0);
  let I:=(QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ ν [MOD W]);
  |(∑ n∈I,CG h coeff n^2*Bz h m n) -
   ((y-x)/m.elim (W:ℝ) (fun _=>(W.totient:ℝ)))*Ce W R a m|≤
   B^2*(∑ de∈S×ˢ S,BV h m x y (BH W (fun p=>de.1 p∪de.2 p))):=by
 classical
 dsimp only
 let T:=Ae W R
 let coeff:=Bk (fun p:T=>(p:ℕ)) a
 let I:=(QP ⌊x⌋₊ ⌊y⌋₊).filter (fun n=> n ≡ ν [MOD W])
 let F:=(y-x)/m.elim (W:ℝ) (fun _=>(W.totient:ℝ))
 let obs:(T→Finset ι)×(T→Finset ι)→ℝ:=fun de=>
  ∑ n∈I,AD h n (fun p=>de.1 p∪de.2 p)*Bz h m n
 let pred:(T→Finset ι)×(T→Finset ι)→ℝ:=fun de=>
  F*∏ p:T,AC (p:ℕ) m (de.1 p) (de.2 p)
 let err:(T→Finset ι)×(T→Finset ι)→ℝ:=fun de=>
  BV h m x y (BH W (fun p=>de.1 p∪de.2 p))
 have he:∀ de,|obs de-pred de|≤err de:=by
  intro de
  unfold obs pred err
  have he':(∏ p:T,AC (p:ℕ) m (de.1 p) (de.2 p))=
    ∏ p:T,AC (p:ℕ) m (de.1 p∪de.2 p) ∅:=
   SU rfl (fun p _=>PN _ _ _ _)
  rw [he']
  exact PM hW h Va hx hxy hRx hsep m _
 rw [PJ,Ce,← Pz]
 have WN:(∑ d:T→Finset ι,∑ e:T→Finset ι,coeff d*coeff e*obs (d,e))=
   ∑ de:(T→Finset ι)×(T→Finset ι),coeff de.1*coeff de.2*obs de:=
  (Fintype.sum_prod_type' (fun (d e:T→Finset ι)=>coeff d*coeff e*obs (d,e))).symm
 have Ze:F*(∑ d:T→Finset ι,∑ e:T→Finset ι,coeff d*coeff e*
   ∏ p:T,AC (p:ℕ) m (d p) (e p))=
   ∑ de:(T→Finset ι)×(T→Finset ι),coeff de.1*coeff de.2*pred de:=by
  rw [UU]
  simp only [SO]
  exact SM rfl (fun d _=>SM rfl (fun e _=>by unfold pred; ring))
 rw [WN,Ze]
 exact Hu coeff obs pred err hB VW he
lemma PP {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (d e:T→Finset ι) :
  As (fun p=> d p∪e p)=As d∪As e:=by
 classical
 ext p
 simp [As,Finset.union_eq_empty]
 tauto
lemma Hv (hT:∀ p∈T,0< p) (S:Finset (T→Finset ι)) (W:ℕ) {R:ℝ}
  (hS:∀ d∈S,(Ab (As d):ℝ)≤R)
  (E:ℕ→ℝ) (hE:∀ q,0≤E q) :
  (∑ de∈S×ˢ S,E (BH W (fun p=>de.1 p∪de.2 p)))≤
   ∑ s∈(QR:Finset (Finset T)).filter (fun s=>(Ab s:ℝ)≤R^2),
    ((Fintype.card (Finset ι×Finset ι):ℝ)^s.card)*E (W*Ab s):=by
 classical
 let P:((T→Finset ι)×(T→Finset ι))→Finset T:=
  fun de=>As de.1∪As de.2
 let Z:=(QR:Finset (Finset T)).filter (fun s=>(Ab s:ℝ)≤R^2)
 have VC:∀ de∈S×ˢ S,P de∈Z:=by
  intro de hde
  obtain ⟨hd,he⟩:=QL.mp hde
  have hna:=Uv (α:=ℝ) (Ab (As de.2))
  have hR:=hna.trans (hS _ he)
  refine SL.mpr ⟨Qz _,?_⟩
  have hu:=(UB.mpr (PI hT _ _) :
   ((Ab (P de):ℕ):ℝ)≤
    ↑(Ab (As de.1)*Ab (As de.2)))
  rw [Uz] at hu
  exact hu.trans ((RG (hS _ hd) (hS _ he) hna hR).trans_eq ((pow_two R).symm))
 simp only [BH,PP]
 rw [← Finset.sum_fiberwise_of_maps_to' VC (fun s=>E (W*Ab s))]
 refine SN (fun s _=>?_)
 let F:=(S×ˢ S).filter (fun de=>P de=s)
 rw [zST,RQ]
 apply Rx _ (hE _)
 have Vy:UW (fun de:F=>
   fun p:s=>((de.val.1 p,de.val.2 p):Finset ι×Finset ι)):=by
  intro de de' h
  apply Subtype.ext
  have hs:=(SL.mp de.2).2
  have hs':=(SL.mp de'.2).2
  have Vg (de:(T→Finset ι)×(T→Finset ι)) (he:P de=s) {p:T}
    (hp:p ∉ s):de.1 p=∅∧de.2 p=∅:=by
   have hh:=he.symm ▸ hp
   constructor
   ·by_contra hd
    exact hh (Finset.mem_union_left _ (SL.mpr ⟨Qz _,hd⟩))
   ·by_contra hd
    exact hh (Finset.mem_union_right _ (SL.mpr ⟨Qz _,hd⟩))
  have hpt (p:T):(de.val.1 p,de.val.2 p)=(de'.val.1 p,de'.val.2 p):=by
   by_cases hp:p∈s
   ·exact congrFun h ⟨p,hp⟩
   ·obtain ⟨h₁,h₂⟩:=Vg _ hs hp
    obtain ⟨h₃,h₄⟩:=Vg _ hs' hp
    rw [h₁,h₂,h₃,h₄]
  exact Prod.ext (funext (fun p=>RI Prod.fst (hpt p)))
   (funext (fun p=>RI Prod.snd (hpt p)))
 have Vl:=Fintype.card_le_of_injective _ Vy
 rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at Vl
 exact_mod_cast Vl
lemma PQ (hp:∀ p∈T,p.Prime) :
  UW (Ab (T:=T)):=by
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 have Vf (s:Finset T):∀ p∈s.map e,p.Prime:=by
  intro p pp
  obtain ⟨p,_,rfl⟩:=SY.mp pp
  exact hp p p.2
 have he (s:Finset T):(Ab s).primeFactors=s.map e:=by
  rw [show Ab s=∏ p∈s.map e,p by rw [Tq]; rfl,
   UO (Vf s)]
 intro s t h
 apply Finset.map_injective e
 rw [← he,← he,h]
lemma PR (hW:0<W) (hp:∀ p∈T,p.Prime) (VJ:∀ p∈T,¬ p∣W)
  (K:ℕ) (Z:Finset (Finset T)) :
  (∑ s∈Z,((K:ℝ)^s.card)^2/((W*Ab s).totient:ℝ))≤
   (1/(W.totient:ℝ))*(∏ p:T,(1+Ao p))^(K^2):=by
 let w:T→ℝ:=fun p=>Ao p
 let z:T→ℝ:=fun p=>(K:ℝ)^2*w p
 have hφ:(0:ℝ)<W.totient:=Rd.mpr (Uy.mpr hW)
 have hw:∀ p:T,0≤ w p:=fun p=>CQ (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*Ab s).totient:ℝ)=
   (1/(W.totient:ℝ))*∏ p∈s,z p:=by
  rw [Ht hp VJ,Uz,UG]
  have Vh:(∏ p∈s,(((p:ℕ)-1:ℕ):ℝ))=(∏ p∈s,(((p:ℕ):ℝ)-1)):=by
   refine SU (rfl:s=s) (fun (p:T) _=>?_)
   rw [Rm (hp p p.2).one_le,UA]
  rw [Vh]
  unfold z w Ao
  rw [Tm,Tl,prod_inv_distrib,
   ← Sj,RF s.card 2,Sj,RY,mul_inv,one_div]
  ring
 simp_rw [he,← SO]
 apply Rw _ (one_div_nonneg.mpr hφ.le)
 calc
  _≤∑ s:Finset T,∏ p∈s,z p:=
   SP (subset_univ _)
    (fun s _ _=>SZ (fun p _=>RA (RC _) (hw p)))
  _=∏ p:T,(1+z p):=by simpa only [Finset.powerset_univ] using (prod_one_add (f:=z) QR).symm
  _≤_:=by
   rw [← Tn]
   refine To (fun p _=>add_nonneg RT (RA (RC _) (hw p))) (fun p _=>?_)
   have h:=one_add_mul_le_pow (a:=w p) (show -2≤ w p by linarith [hw p]) (K^2)
   simpa [z,UP] using h
lemma PS {α:Type*} (S:Finset α)
  (q:α→ℕ) (hq:Set.InjOn q S) (w:α→ℝ) {x:ℝ} (hx:2≤ x) {Q:ℕ}
  (hQ:(Q:ℝ)≤ x) (VC:∀ s∈S,q s∈QO 1 Q) :
  (∑ s∈S,w s*AH x (q s))^2≤
   (∑ q∈QO 1 Q,AH x q)*((2*QY x+1)*x)*
   ∑ s∈S,(w s)^2/((q s).totient:ℝ):=by
 classical
 let E:=AH x
 have hE:∀ j,0≤E j:=Cw x
 have hs:∑ s∈S,E (q s)≤∑ j∈QO 1 Q,E j:=by
  rw [← Tc hq]
  exact SP
   (fun j hj=>by obtain ⟨s,hs,rfl⟩:=QC.mp hj; exact VC s hs)
   (fun j _ _=>hE j)
 have hg:∑ s∈S,(w s)^2*E (q s)≤
   ((2*QY x+1)*x)*∑ s∈S,(w s)^2/((q s).totient:ℝ):=by
  rw [SO]
  refine SN (fun s hs=>?_)
  obtain ⟨hl,hu⟩:=QS.mp (VC s hs)
  have h:=Pn hx hl ((UB.mpr hu).trans hQ)
  exact (Rw h (RC _)).trans_eq (by ring)
 calc
  _≤(∑ s∈S,E (q s))*∑ s∈S,(w s)^2*E (q s):=by
   exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun s _=>hE (q s))
    (fun s _=>RA (RC _) (hE (q s))) (fun s _=>by ring_nf; exact RN)
  _≤_:=by
   rw [RJ]
   exact RG hs hg (SR (fun s _=>RA (RC _) (hE (q s))))
    (SR (fun j _=>hE j))
lemma PT {d j:ℕ} (hx:0≤ x) (hl:1≤ l) (hC:0≤C) (hD:0≤D)
  (hA:0≤A) (hB:0≤B)
  (ha:A≤C*x/l^(d+2*j+1)) (hb:B≤D*l^d)
  (hz:z^2≤A*((2*l+1)*x)*B) :
  z≤QZ (3*C*D)*(x/l^j):=by
 have hl₀:0< l:=by linarith
 have hcl:0≤C*x/l^(d+2*j+1):=Sh (RA hC hx) (by positivity)
 have hm:(2*l+1)*x≤3*l*x:=Rx (by linarith) hx
 have Vi:z^2≤(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d):=by
  apply hz.trans
  exact RG (RG ha hm (by positivity) hcl) hb hB
   (RA hcl (by positivity))
 have he:(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d)=
   (3*C*D)*(x/l^j)^2:=by
  have hlp:l^(2*j)=(l^j)^2:=by rw [← Sj,Nat.mul_comm]
  rw [Sv,Sv,hlp,pow_one,div_pow]
  field_simp
 rw [he] at Vi
 have hnn:0≤3*C*D:=by positivity
 have Wd:0≤QZ (3*C*D)*(x/l^j):=by positivity
 apply le_of_abs_le
 rw [← RP Wd,← sq_le_sq]
 rw [RV,TD hnn]
 exact Vi
lemma PU (hbv:CR) (d j:ℕ) :
  ∃ B C:ℝ,0≤C∧∀ {α:Type} (S:Finset α) (q:α→ℕ) (w:α→ℝ)
   {t D:ℝ} {Q:ℕ},2≤ t→1≤QY t→(Q:ℝ)≤ t→
   Q≤⌊QZ t/QY t^B⌋₊→
   Set.InjOn q S→(∀ s∈S,q s∈QO 1 Q)→0≤D→
   (∑ s∈S,(w s)^2/((q s).totient:ℝ))≤D*(QY t)^d→
   ∑ s∈S,w s*AH t (q s)≤
    QZ (3*C*D)*(t/(QY t)^j):=by
 have hA:(0:ℝ)<((d+2*j+1:ℕ):ℝ):=by positivity
 obtain ⟨B,C,h⟩:=Po (hbv:=hbv) hA
 refine ⟨B,max C 0,So _ _,?_⟩
 intro α S q w t D Q ht Vb hQt hQ Vy VC hD Wm
 have ha:=h t ht Q hQ
 rw [TJ] at ha
 have ham:∑ q∈QO 1 Q,AH _ q≤
   max C 0*t/(QY t)^(d+2*j+1):=ha.trans
  (Ry (Rx (Ss _ _) (by linarith)) (by positivity))
 exact PT (show 0≤ t by linarith) Vb (So _ _) hD
  (SR (fun _ _=>Cw _ _))
  (SR (fun s _=>Sh (RC _) (Uv _)))
  ham Wm (PS S q Vy w ht hQt VC)
def BP {α:Type*} [Fintype α] (c:α→ℝ):ℝ:=
 1+∑ a:α,|c a|
lemma Dj {α:Type*} [Fintype α] (c:α→ℝ) :
  0<BP c:=by
 unfold BP
 linarith [SR (s:=(QR:Finset α)) (fun a _=>RH (c a))]
lemma DG {α:Type*} [Fintype α] (c:α→ℝ) (a:α) :
  |c a|≤BP c:=
 (Finset.single_le_sum (fun a _=>RH (c a)) (Qz a)).trans
  (by unfold BP; linarith)
def Br (W:ℕ) (R:ℝ):ℝ:=
 ∏ p∈Ae W R,(1+Ao p)
lemma Dk (W:ℕ) (R:ℝ):1≤Br W R:=
 Finset.one_le_prod (fun p hp=>by linarith [CQ (Bj hp)])
lemma Dl (W:ℕ) (R:ℝ) :
  (∏ p:Ae W R,(1+Ao p))=Br W R:=
 (Finset.prod_subtype (Ae W R) (fun _=>Iff.rfl) (fun p=>1+Ao p)).symm
lemma EP (hW:0<W) :
  ∃ A:ℝ,0<A∧∀ R:ℝ,2≤R→Br W R≤A*QY R:=by
 obtain ⟨C,hC⟩:=Hg hW
 let ρ:=(W.totient:ℝ)/W
 have hρ:0≤ρ:=by positivity
 let A:=8*ρ+max C 0/QY 2+1
 have hl₂:0<QY 2:=QW (by norm_num)
 refine ⟨A,by dsimp [A]; positivity,fun R hR=>?_⟩
 have hl:0≤QY R:=QV (by linarith)
 have hc:max C 0≤ max C 0/QY 2*QY R:=by
  calc
   _=max C 0/QY 2*QY 2:=(div_mul_cancel₀ _ hl₂.ne').symm
   _≤_:=Rw (TC (by norm_num) hR)
    (Sh (So _ _) hl₂.le)
 have hh:Br W R≤8*ρ*QY R+C:=hC R hR
 dsimp [A]
 linarith [Ss C 0]
lemma PV (hW:0<W) (hL:0<L) :
  ∀ᶠ R:ℝ in atTop,Br W R≤(9*(L:ℝ))*AT W L R:=by
 obtain ⟨C,hC⟩:=Hg hW
 have hg:=(DF (L:=1) hW Nat.one_pos).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ),hg] with R hR hc
 have VS:Br W R≤8*((W.totient:ℝ)/W)*QY R+C:=hC R hR
 simp [AT] at hc
 have hl:(L:ℝ)≠0:=UF.mpr hL.ne'
 have he:9*(L:ℝ)*AT W L R=9*((W.totient:ℝ)/W)*QY R:=by
  unfold AT
  calc
   _=9*((((W.totient:ℝ)/W)*QY R/L)*L):=by ring
   _=_:=by rw [div_mul_cancel₀ _ hl]; ring
 rw [he]
 linarith only [hc,VS]
lemma PW {a b A U K C ε:ℝ} {n:ℕ} (hU:0<U) (hA:0≤A) (hK:0≤K) (hC:0≤C) (hε:0≤ε)
  (h:|a-b|≤C*A^n*ε) (hAK:A≤K*U) :
  |a/U^n-b/U^n|≤C*K^n*ε:=by
 rw [← sub_div,abs_div,Sb (SG hU _),Sa (SG hU _)]
 calc
  _≤C*A^n*ε:=h
  _≤C*(K*U)^n*ε:=
   Rx (Rw (Sn hA hAK _) hC) hε
  _=_:=by rw [RV]; ring
lemma PX (hL:0<L) (c:(ι→Fin L)→ℝ) {ε:ℝ} (hε:0<ε) :
  ∃ D:ℕ,2≤D∧∀ W:ℕ,0<W→(∀ p≤D,p.Prime→p∣W)→
   ∀ᶠ R:ℝ in atTop,∀ m:Option ι,
    |Ce W R (AB R c) m/AT W L R^Bd m -
     AA c m (fun _=>1)|≤ε:=by
 classical
 let C:=BP c
 let K:ℝ:=8*Fintype.card (Finset ι×Finset ι)
 let B:ℝ:=C^2*(9*(L:ℝ))^(Fintype.card ι+1)
 have hB:0≤B:=by dsimp [B]; positivity
 have ht:Tendsto (fun D:ℕ=>K/(D:ℝ)) atTop (𝓝 0):=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop K
 have ht':Tendsto (fun D:ℕ=>B*(Real.exp (K/(D:ℝ))-1)) atTop (𝓝 0):=by
  have he:=Real.tendsto_exp_nhds_zero_nhds_one.comp ht
  simpa only [Function.comp_def,sub_self,RZ] using (he.sub (tendsto_const_nhds (x:=(1:ℝ)))).const_mul B
 obtain ⟨D,hD,Vn⟩:=((eventually_ge_atTop (2:ℕ)).and
  (ht'.eventually (eventually_lt_nhds (show (0:ℝ)<ε/2 by linarith)))).exists
 refine ⟨D,hD,fun W hW hWD=>?_⟩
 apply eventually_all.mpr
 intro m
 let n:=Bd m
 let U:=AT W L
 let Tail:=Real.exp (K/(D:ℝ))-1
 have Wn:0≤Tail:=Sk.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
 have hK:(1:ℝ)≤9*(L:ℝ):=by
  have hh:(1:ℝ)≤L:=by exact_mod_cast hL
  linarith
 have hn:n≤Fintype.card ι+1:=by cases m<;>simp [n,Bd]
 have Zf:=PD hW c m
 have VR:∀ᶠ R:ℝ in atTop,
   |AA c m (fun j=>AW W R j/U R) -
    AA c m (fun _=>1)|<ε/2:=by
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp Zf _ (show (0:ℝ)<ε/2 by linarith)
 filter_upwards [eventually_gt_atTop (1:ℝ),PV hW hL,VR]
  with R hR hA hlimR
 have hU:0<U R:=EO hW hL hR
 have hUn:0<U R^n:=SG hU _
 have hC:0≤C:=(Dj c).le
 let T:=Ae W R
 let v:(T→Finset ι×Finset ι)→ℝ:=fun z=>
  AB R c (fun p=>(z p).1)*AB R c (fun p=>(z p).2)
 have hv:∀ z,|v z|≤C^2:=by
  intro z
  dsimp only [v]
  rw [RR,pow_two]
  exact RG
   (DD hR.le c hC (DG c) _)
   (DD hR.le c hC (DG c) _) (RH _) hC
 have h:=OX hD hWD R m v (RC C) hv
 have hd:(∑ z:T→Finset ι×Finset ι,v z*
   ∏ p:T,Bc (Ao p) m (z p))=AA c m (AW W R):=
  Pr hR.le c m
 rw [hd] at h
 have Zg:|Ce W R (AB R c) m -
   AA c m (AW W R)|≤C^2*Br W R^n*Tail:=h
 have Zh:AA c m (fun j=>AW W R j/U R)=
   AA c m (AW W R)/U R^n:=by
  have he:AW W R=fun j:Fin L=>U R*(AW W R j/U R):=by
   funext j
   rw [mul_div_left_comm,div_self hU.ne',RU]
  have hm:=PC c m (U R) (fun j=>AW W R j/U R)
  rw [← he] at hm
  exact (eq_div_iff hUn.ne').mpr (by rw [RF]; exact hm.symm)
 have Ve:=PW hU (RW RT (Dk W R))
  (RT.trans hK) (RC C) Wn Zg hA
 rw [← Zh] at Ve
 have hnorm':_≤B*Tail:=Ve.trans
  (Rx (Rw (Sy hK hn) (RC C)) Wn)
 have Vp:=abs_sub_le
  (Ce W R (AB R c) m/U R^n)
  (AA c m (fun j=>AW W R j/U R))
  (AA c m (fun _=>1))
 exact Vp.trans (by linarith only [hnorm',hlimR,Vn])
lemma PY {I:ℝ} (hI:0<I) :
  ∃ ε:ℝ,0<ε∧2*ε≤I∧(k:ℝ)*(2*ε)≤I/2:=by
 have hk:(0:ℝ)≤ k:=Uv k
 let ε:=I/(4*((k:ℝ)+1))
 have Vk:(0:ℝ)<4*((k:ℝ)+1):=by linarith
 refine ⟨ε,Sx hI Vk,?_,?_⟩
 ·change 2*(I/(4*((k:ℝ)+1)))≤I
  rw [← mul_div_assoc,Sa Vk]
  nlinarith [RA hk hI.le]
 ·change (k:ℝ)*(2*(I/(4*((k:ℝ)+1))))≤I/2
  rw [← mul_div_assoc,← mul_div_assoc,Sa Vk]
  ring_nf
  linarith
abbrev Bl:={e:ℝ//0< e∧e≤1/8}
def Al (θ:Bl) (X:ℝ):=X^θ.val
lemma DH (θ:Bl):Tendsto (Al θ) atTop atTop:=
 tendsto_rpow_atTop θ.property.1
lemma Hw (θ:Bl) {X:ℝ} (hX:1≤X) :
  Al θ X^(2:ℕ)≤X^(1/4:ℝ):=by
 unfold Al
 rw [← TJ,← TQ (RT.trans hX)]
 apply Tz hX
 norm_num
 linarith only [θ.property.2]
lemma Dm (θ:Bl) :
  ∀ᶠ X:ℝ in atTop,2≤Al θ X∧Al θ X≤X/2:=by
 have h:=(tendsto_rpow_atTop (y:=7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [(DH θ).eventually_ge_atTop 2,h,
  eventually_ge_atTop (1:ℝ)] with X hX Vd hx
 refine ⟨hX,(Sc (by norm_num:(0:ℝ)<2)).mpr ?_⟩
 calc
  _≤X^(1/8:ℝ)*X^(7/8:ℝ):=
   RG (Tz hx θ.property.2) Vd (by norm_num)
    (TA (RT.trans hx) _)
  _=X:=by rw [← Ty (RO.trans_le hx)]; norm_num
lemma EQ (a:ℝ) {b c:ℝ} (hb:0< b) (hc:0< c) :
  ∀ᶠ t:ℝ in atTop,QY t^a≤ c*t^b:=by
 have ht:=(isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with t h ht₁
 have hn:=QV ht₁
 simpa only [Real.norm_of_nonneg (TA hn _),
  Real.norm_of_nonneg (TA (RT.trans ht₁) _)] using h
lemma PZ (hA:0<A) :
  ∀ᶠ t:ℝ in atTop,
   A*t^(1/4:ℝ)≤ t∧A*t^(1/4:ℝ)≤QZ t/QY t^B:=by
 have h₁:=(tendsto_rpow_atTop (y:=3/4) (by norm_num)).eventually_ge_atTop A
 have h₂:=EQ B (b:=1/4) (by norm_num) (inv_pos.mpr hA)
 filter_upwards [h₁,h₂,eventually_gt_atTop (1:ℝ)] with t ht₁ ht₂ ht
 have ht₀:0< t:=by linarith
 have Vd:0≤ t^(1/4:ℝ):=TA ht₀.le _
 constructor
 ·calc
   A*t^(1/4:ℝ)≤ t^(3/4:ℝ)*t^(1/4:ℝ):=
    Rx ht₁ Vd
   _=t:=by rw [← Ty ht₀]; norm_num
 ·rw [Sc (TI (QW ht) _),TK]
  calc
   A*t^(1/4:ℝ)*QY t^B≤
     A*t^(1/4:ℝ)*(A⁻¹*t^(1/4:ℝ)):=
    Rw ht₂ (RA hA.le Vd)
   _=t^(1/4:ℝ)*t^(1/4:ℝ):=by rw [mul_mul_mul_comm,mul_inv_cancel₀ hA.ne',RL]
   _=t^(1/2:ℝ):=by rw [← Ty ht₀]; norm_num
lemma Qa (θ:Bl) {X t:ℝ} (hX:1≤X) (ht:X/2≤ t) :
  Al θ X^(2:ℕ)≤2*t^(1/4:ℝ):=by
 have ht':0≤ t:=by linarith
 apply (Hw θ hX).trans
 calc
  X^(1/4:ℝ)≤(2*t)^(1/4:ℝ):=
   TL (RT.trans hX) (by linarith) (by norm_num)
  _=(2:ℝ)^(1/4:ℝ)*t^(1/4:ℝ):=TH (by norm_num) ht'
  _≤_:=by
   refine Rx ?_ (TA ht' _)
   conv_rhs=>rw [← TB (2:ℝ)]
   exact Tz (by norm_num) (by norm_num)
lemma Hx {η:ℝ} (hη:0<η) (c:ℕ) :
  Tendsto (fun X:ℝ=>η*X+(c:ℝ)) atTop atTop:=
 (tendsto_id.const_mul_atTop hη).atTop_add tendsto_const_nhds
lemma Qb (θ:Bl) (hW:0<W) (B:ℝ) {η:ℝ}
  (hη:(1/2:ℝ)≤η) (c:ℕ) :
  ∀ᶠ X:ℝ in atTop,
   let t:=η*X+(c:ℝ)
   (⌊(W:ℝ)*Al θ X^(2:ℕ)⌋₊:ℝ)≤ t∧
   ⌊(W:ℝ)*Al θ X^(2:ℕ)⌋₊≤⌊QZ t/QY t^B⌋₊:=by
 have hη':0<η:=by linarith
 have hW':(0:ℝ)<W:=Rd.mpr hW
 have h:=(Hx hη' c).eventually
  (PZ (B:=B) (show 0<2*(W:ℝ) by positivity))
 filter_upwards [h,eventually_ge_atTop (1:ℝ)] with X hQ hX
 let t:=η*X+(c:ℝ)
 have ht:X/2≤ t:=by
  dsimp [t]
  nlinarith [RA (Sk.mpr hη) (RT.trans hX),Uv (α:=ℝ) c]
 have Vi:(W:ℝ)*Al θ X^(2:ℕ)≤(2*(W:ℝ))*t^(1/4:ℝ):=by
  have Vt:=Rw (Qa θ hX ht) hW'.le
  simpa only [← RJ,RF (W:ℝ) 2] using Vt
 have hf:(⌊(W:ℝ)*Al θ X^(2:ℕ)⌋₊:ℝ)≤(W:ℝ)*Al θ X^(2:ℕ):=
  Uw (by positivity)
 exact ⟨hf.trans (Vi.trans hQ.1),UQ (hf.trans (Vi.trans hQ.2))⟩
def ER (W:ℕ) (R:ℝ) (c:(ι→Fin L)→ℝ) (h:ι→ℕ):ℕ→ℝ:=
 CG h (Bk (fun p:Ae W R=>(p:ℕ)) (AB R c))
def Cn (W ν:ℕ) (X:ℝ):Finset ℕ:=
 (QP ⌊X/2⌋₊ ⌊X⌋₊).filter (fun n=> n ≡ ν [MOD W])
def BI (θ:Bl) (W ν:ℕ) (X:ℝ) (c:(ι→Fin L)→ℝ) (h:ι→ℕ) (m:Option ι):ℝ:=
 ∑ n∈Cn W ν X,ER W (Al θ X) c h n^2*Bz h m n
lemma Hy (θ:Bl) (hW:0<W) (h:ι→ℕ) (Va:∀ i,(ν+h i).Coprime W) {X:ℝ}
  (hX:0≤X) (hR:1≤Al θ X) (hRX:Al θ X≤X/2)
  (hsep:∀ p,p.Prime→¬ p∣W→UW (fun i=> h i % p))
  (c:(ι→Fin L)→ℝ) (m:Option ι) :
  let R:=Al θ X;
  let T:=Ae W R;
  let coeff:=Bk (fun p:T=>(p:ℕ)) (AB R c);
  let S:Finset (T→Finset ι):=QR.filter (fun d=>coeff d≠0);
  |BI θ W ν X c h m -
    ((X/2)/m.elim (W:ℝ) (fun _=>(W.totient:ℝ)))*
    Ce W R (AB R c) m|≤
   (BP c*Br W R^Fintype.card ι)^2*
    (∑ de∈S×ˢ S,BV h m (X/2) X (BH W (fun p=>de.1 p∪de.2 p))):=by
 classical
 dsimp only
 let R:=Al θ X
 let T:=Ae W R
 let C:=BP c
 let A:=Br W R
 have hC:=(Dj c).le
 have hA:=(Dk W R).trans' RT
 have ha:∀ d,|Bk (fun p:T=>(p:ℕ)) (AB R c) d|≤C*A^Fintype.card ι:=by
  intro d
  change _≤C*Br W R^Fintype.card ι
  rw [← Dl W R]
  exact Hq (fun p hp=>(Bj hp).two_le)
   (AB R c) hC (fun a=>DD hR c hC (DG c) _) d
 have he:=PO hW h Va (show 0≤X/2 by linarith)
  (show X/2≤X by linarith) hRX
  (fun p hp=>hsep p (Bj hp) (CF hp))
  (AB R c) m (RA hC (Sz hA _)) ha
 dsimp only at he
 rw [show X-X/2=X/2 by ring] at he
 exact he
lemma Qc (θ:Bl) (hW:0<W) (hL:0<L) (h:ι→ℕ) (Va:∀ i,(ν+h i).Coprime W)
  (hsep:∀ p,p.Prime→¬ p∣W→UW (fun i=> h i % p))
  (c:(ι→Fin L)→ℝ) (hc:∀ a,L<∑ i,((a i).val+1)→c a=0) :
  ∀ᶠ X:ℝ in atTop,
   |BI θ W ν X c h none -
    (X/2/(W:ℝ))*
    Ce W (Al θ X) (AB (Al θ X) c) none|≤X:=by
 classical
 obtain ⟨A₀,hA₀,hA⟩:=EP hW
 let k:=Fintype.card ι
 let C:=BP c
 let K:=2*C^2*A₀^(4*k)
 have hK:0<K:=by
  have hC:0<C:=Dj c
  dsimp [K]
  positivity
 have Vb:=EQ (↑(4*k:ℕ)) (b:=1/2) (by norm_num) (inv_pos.mpr hK)
 filter_upwards [Dm θ,eventually_ge_atTop (1:ℝ),Vb] with X Vq hX hlogX
 let R:=Al θ X
 let A:=Br W R
 let T:=Ae W R
 let coeff:=Bk (fun p:T=>(p:ℕ)) (AB R c)
 let S:Finset (T→Finset ι):=QR.filter (fun d=>coeff d≠0)
 have hR1:1≤R:=one_le_two.trans Vq.1
 have hR0:0≤R:=RT.trans hR1
 have hA':0≤A:=RT.trans (Dk W R)
 have hp:∀ p∈T,Nat.Prime p:=fun p hp=>Bj hp
 have Wa:=Hr (T:=T) (fun p hp'=>(hp p hp').two_le) hR0 S
  (fun d hd=>EN (fun p hp'=>(hp p hp').pos)
   (AB R c) R (fun _ hr=>EM (fun p hp'=>(hp p hp').pos)
    hL hR1 c hc hr) (SL.mp hd).2)
 rw [Dl] at Wa
 have Wb:=Hy θ hW h Va (RT.trans hX) hR1 Vq.2 hsep c none
 dsimp only at Wb
 have Vj:(∑ de∈S×ˢ S,BV h none (X/2) X
   (BH W (fun p=>de.1 p∪de.2 p)))=2*(S.card:ℝ)^2:=by
  simp [BV,Option.elim_none,zST,RQ,Finset.card_product]
  ring
 have h₁:=Wb.trans (show (C*A^k)^2*
   (∑ de∈S×ˢ S,BV h none (X/2) X
    (BH W (fun p=>de.1 p∪de.2 p)))≤
   2*C^2*R^2*A^(4*k) by
   rw [Vj]
   calc
    _≤(C*A^k)^2*(2*(R*A^k)^2):=
     Rw (Rw
      (Sn (Uv _) Wa 2) (by norm_num)) (RC _)
    _=_:=by rw [Sj]; ring)
 have WO:QY R≤QY X:=TC (by linarith) (by linarith only [Vq.2,hX])
 have hAx:A≤A₀*QY X:=(hA R Vq.1).trans (Rw WO hA₀.le)
 rw [TJ] at hlogX
 apply h₁.trans
 calc
  _≤2*C^2*R^2*(A₀*QY X)^(4*k):=
   Rw (Sn hA' hAx _) (by positivity)
  _=K*(R^2*QY X^(4*k)):=by unfold K; rw [RV]; ring
  _≤K*(R^2*(K⁻¹*X^(1/2:ℝ))):=by exact Rw (Rw hlogX (RC _)) hK.le
  _≤K*(X^(1/4:ℝ)*(K⁻¹*X^(1/2:ℝ))):=
   Rw (Rx (Hw θ hX) (by positivity)) hK.le
  _=X^(3/4:ℝ):=by
   calc
    _=(K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):=by ring
    _=_:=by rw [mul_inv_cancel₀ hK.ne',RL,← Ty (by linarith)]; norm_num
  _≤X:=(Tz hX (by norm_num:(3/4:ℝ)≤1)).trans_eq (TB _)
lemma Qd (hl:0< l) (k:ℕ) :
  (C*(A*l)^k)^2*(D*(t/l^(2*k+2)))=
   ((C*A^k)^2*D)*(t/l^2):=by
 have he:l^(2*k)=(l^k)^2:=by rw [← Sj,Nat.mul_comm]
 rw [RV,Sv,he]
 field_simp
 ring
lemma Qe {X t l K:ℝ} (hX:0≤X) (ht:0≤ t) (htX:t≤2*X)
  (hl:1≤ l) (hK:0≤K) (hKl:4*K≤ l):K*(t/l^2)≤X/2:=by
 have hl₀:0< l:=by linarith
 have hl':l≤ l^2:=by nlinarith [RA hl₀.le (Sk.mpr hl)]
 rw [← mul_div_assoc,Sa (sq_pos_of_pos hl₀)]
 have h₁:=Rw htX hK
 have h₂:=Rx (hKl.trans hl') (show 0≤X/2 by linarith)
 nlinarith only [h₁,h₂]
lemma Hz (θ:Bl) (hW:0<W) (hbv:CR) (c:(ι→Fin L)→ℝ)
  {η:ℝ} (hη₀:(1/2:ℝ)≤η) (hη₁:η≤1) (v:ℕ) :
  ∀ᶠ X:ℝ in atTop,
   let R:=Al θ X;
   let t:=η*X+(v:ℝ);
   (BP c*Br W R^Fintype.card ι)^2*
    (∑ s∈(QR:Finset (Finset (Ae W R))).filter
     (fun s=>(Ab s:ℝ)≤R^2),
     (Fintype.card (Finset ι×Finset ι):ℝ)^s.card*
     AH t (W*Ab s))≤X/2:=by
 classical
 let k:=Fintype.card ι
 let K:=Fintype.card (Finset ι×Finset ι)
 let j:=2*k+2
 let d:=K^2
 let C:=BP c
 have hC:0≤C:=(Dj c).le
 obtain ⟨A₀,hA₀,hEuler⟩:=EP hW
 obtain ⟨B,Cbv,hCbv,Vi⟩:=PU hbv d j
 let D:=(1/(W.totient:ℝ))*A₀^d
 have hD:0≤D:=by dsimp [D]; positivity
 let N:=QZ (3*Cbv*D)
 let Tail:=(C*A₀^k)^2*N
 have Wn:0≤Tail:=by dsimp [Tail,N]; positivity
 have hη:0<η:=by linarith
 have ht:=Hx hη v
 have Vb:=tendsto_log_atTop.comp ht
 filter_upwards [Dm θ,eventually_ge_atTop ((v:ℝ)+1),
  Qb θ hW B hη₀ v,ht.eventually_ge_atTop 2,
  Vb.eventually_ge_atTop 1,Vb.eventually_ge_atTop (4*Tail)] with X Vq hX Wf ht₂ hlog₁ hlogTail
 dsimp only [Function.comp_apply] at ht₂ hlog₁ hlogTail
 dsimp only
 let R:=Al θ X
 let T:=Ae W R
 let A:=Br W R
 let t:ℝ:=η*X+v
 let Z:=(QR:Finset (Finset T)).filter (fun s=>(Ab s:ℝ)≤R^2)
 let Q:=⌊(W:ℝ)*R^(2:ℕ)⌋₊
 let q:Finset T→ℕ:=fun s=>W*Ab s
 let w:Finset T→ℝ:=fun s=>(K:ℝ)^s.card
 have hX₀:0≤X:=by linarith [Uv (α:=ℝ) v]
 have ht₀:0≤ t:=by linarith only [ht₂]
 have htX:t≤2*X:=by
  dsimp only [t]
  have Vt:=Rx hη₁ hX₀
  linarith only [Vt,hX]
 have hRt:R≤ t:=Vq.2.trans (by
  dsimp [t]
  nlinarith [RA (Sk.mpr hη₀) hX₀,Uv (α:=ℝ) v])
 have hA:0≤A:=RT.trans (Dk W R)
 have Xj:A≤A₀*QY t:=(hEuler R Vq.1).trans
  (Rw (TC (by linarith only [Vq.1]) hRt) hA₀.le)
 have hp:∀ p∈T,p.Prime:=fun p hp=>Bj hp
 have VD:∀ p∈T,¬ p∣W:=fun p hp=>CF hp
 have Vy:UW q:=fun s t he=>
  PQ hp (Nat.eq_of_mul_eq_mul_left hW he)
 have VC:∀ s∈Z,q s∈QO 1 Q:=by
  intro s hs
  have hp₀:0<Ab s:=Ti (fun p _=>(hp p p.2).pos)
  refine QS.mpr ⟨Rl hW hp₀,UQ ?_⟩
  rw [Uz]
  exact Rw (SL.mp hs).2 (Uv W)
 have Wm:=PR hW hp VD K Z
 rw [Dl] at Wm
 have WB:∑ s∈Z,(w s)^2/((q s).totient:ℝ)≤D*QY t^d:=
  Wm.trans (by
   calc
    _≤(1/(W.totient:ℝ))*(A₀*QY t)^d:=
     Rw (Sn hA Xj _) (by positivity)
    _=_:=by dsimp [D]; rw [RV]; ring)
 have hBV:∑ s∈Z,w s*AH t (q s)≤N*(t/(QY t)^j):=
  Vi Z q w ht₂ hlog₁ Wf.1 Wf.2 Vy.injOn VC hD WB
 have hE:0≤∑ s∈Z,w s*AH t (q s):=
  SR (fun s _=>RA (Sz (Uv K) _) (Cw _ _))
 have VE:(C*A^k)^2≤(C*(A₀*QY t)^k)^2:=
  Sn (RA hC (Sz hA _))
   (Rw (Sn hA Xj _) hC) 2
 calc
  _≤(C*(A₀*QY t)^k)^2*(N*(t/(QY t)^j)):=
   RG VE hBV hE (RC _)
  _=Tail*(t/QY t^2):=Qd (by linarith) k
  _≤_:=Qe hX₀ ht₀ htX hlog₁ Wn hlogTail
lemma Qf (θ:Bl) (hW:0<W) (hL:0<L) (hbv:CR)
  (h:ι→ℕ) (Va:∀ i,(ν+h i).Coprime W)
  (hsep:∀ p,p.Prime→¬ p∣W→UW (fun i=> h i % p))
  (c:(ι→Fin L)→ℝ) (hc:∀ a,L<∑ i,((a i).val+1)→c a=0) (m:ι) :
  ∀ᶠ X:ℝ in atTop,
   |BI θ W ν X c h (some m) -
    (X/2/(W.totient:ℝ))*
    Ce W (Al θ X) (AB (Al θ X) c) (some m)|≤X:=by
 classical
 have he₁:=Hz θ hW hbv c (η:=1) (by norm_num) RN (h m)
 have he₂:=Hz θ hW hbv c (η:=1/2) RN (by norm_num) (h m)
 filter_upwards [Dm θ,eventually_ge_atTop (0:ℝ),he₁,he₂]
  with X Vq hX he₁ he₂
 dsimp only at he₁ he₂
 let R:=Al θ X
 let T:=Ae W R
 let coeff:=Bk (fun p:T=>(p:ℕ)) (AB R c)
 let S:Finset (T→Finset ι):=QR.filter (fun d=>coeff d≠0)
 let F:=(BP c*Br W R^Fintype.card ι)^2
 have hR1:1≤R:=one_le_two.trans Vq.1
 have hp:∀ p∈T,Nat.Prime p:=fun p hp=>Bj hp
 have hs:∀ d∈S,(Ab (As d):ℝ)≤R:=fun d hd=>
  (EN (fun p hp'=>(hp p hp').pos)
   (AB R c) R (fun _ hr=>EM (fun p hp'=>(hp p hp').pos)
    hL hR1 c hc hr) (SL.mp hd).2).2
 have hs₁:=Hv (fun p hp'=>(hp p hp').pos) S W hs
  (AH (X+h m)) (Cw _)
 have hs₂:=Hv (fun p hp'=>(hp p hp').pos) S W hs
  (AH (X/2+h m)) (Cw _)
 have Wb:=Hy θ hW h Va hX hR1 Vq.2 hsep c (some m)
 dsimp only at Wb
 refine Wb.trans ?_
 change F*(∑ de∈S×ˢ S,
  (AH (X+h m) (BH W (fun p=>de.1 p∪de.2 p))+
  AH (X/2+h m) (BH W (fun p=>de.1 p∪de.2 p))))≤X
 rw [SX,mul_add]
 rw [RL] at he₁
 rw [show (1/2:ℝ)*X=X/2 by ring] at he₂
 have hF:0≤F:=RC _
 have hb₁:=(Rw hs₁ hF).trans he₁
 have hb₂:=(Rw hs₂ hF).trans he₂
 linarith only [hb₁,hb₂]
def Cx (θ:Bl) {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
  (m:Option ι):ℝ:=
 (X/2/m.elim (W:ℝ) (fun _=>(W.totient:ℝ)))*
  AT W L (Al θ X)^Bd m
lemma Qg (θ:Bl) {ι:Type*} [Fintype ι] {W L:ℕ} (hW:0<W) (hL:0<L) {X:ℝ} (hX:0<X) (m:ι) :
  Cx θ W L X (some m)=
  Cx θ W L X (none:Option ι)*(QY X*θ.val/(L:ℝ)):=by
 simp [Cx,Bd,Option.elim_some,Option.elim_none,Sg]
 have he:AT W L (Al θ X)=
   ((W.totient:ℝ)/W)*(QY X*θ.val/(L:ℝ)):=by
  unfold AT Al
  rw [log_rpow hX]
  field_simp
 rw [he]
 field_simp
lemma Qh {e X α U a b c:ℝ} {d:ℕ} (hα:0≤α) (hU:0<U) (hX:X≤ e*(α*U^d))
  (hab:|a-α*b|≤X) (hbc:|b/U^d-c|≤ e) :
  (c-2*e)*(α*U^d)≤ a∧a≤(c+2*e)*(α*U^d):=by
 have hU':0<U^d:=SG hU _
 obtain ⟨hl,hu⟩:=Sp.mp hbc
 have hlo:(c-e)*U^d≤ b:=(Sc hU').mp (by linarith)
 have hhi:b≤(c+e)*U^d:=(Sa hU').mp (by linarith)
 have hlo':=Rw hlo hα
 have hhi':=Rw hhi hα
 obtain ⟨hal,hau⟩:=Sp.mp hab
 constructor<;>nlinarith only [hlo',hhi',hal,hau,hX]
lemma Qi (θ:Bl) [Nonempty ι] {W ν L:ℕ} (hW:0<W) (hL:0<L) (hbv:CR)
  (h:ι→ℕ) (Va:∀ i,(ν+h i).Coprime W)
  (hsep:∀ p,p.Prime→¬ p∣W→UW (fun i=> h i % p))
  (c:(ι→Fin L)→ℝ) (hc:∀ a,L<∑ i,((a i).val+1)→c a=0) {ε:ℝ} (hε:0<ε)
  (hmodel:∀ᶠ R:ℝ in atTop,∀ m:Option ι,
   |Ce W R (AB R c) m/AT W L R^Bd m -
    AA c m (fun _=>1)|≤ε) :
  ∀ᶠ X:ℝ in atTop,∀ m:Option ι,
   (AA c m (fun _=>1)-2*ε)*Cx θ W L X m
    ≤BI θ W ν X c h m∧
   BI θ W ν X c h m
    ≤(AA c m (fun _=>1)+2*ε)*Cx θ W L X m:=by
 let U:ℝ→ℝ:=fun X=>AT W L (Al θ X)
 have hU:=(DF hW hL).comp (DH θ)
 have WN:∀ᶠ X:ℝ in atTop,∀ m:Option ι,
   |BI θ W ν X c h m -
    (X/2/m.elim (W:ℝ) (fun _=>(W.totient:ℝ)))*
     Ce W (Al θ X) (AB (Al θ X) c) m|≤X:=by
  apply eventually_all.mpr
  intro m
  cases m with
  | none=>exact Qc θ hW hL h Va hsep c hc
  | some m=>exact Qf θ hW hL hbv h Va hsep c hc m
 filter_upwards [eventually_gt_atTop (0:ℝ),(DH θ).eventually hmodel,
  hU.eventually_ge_atTop (1:ℝ),hU.eventually_ge_atTop (2*(W:ℝ)/ε),WN]
  with X hX hb hU₁ hU₂ ha
 intro m
 let P:=m.elim (W:ℝ) (fun _=>(W.totient:ℝ))
 have hP:0<P:=by
  cases m
  ·exact Rd.mpr hW
  ·exact Rd.mpr (Uy.mpr hW)
 have hPW:P≤(W:ℝ):=by
  cases m
  ·exact RN
  ·exact UB.mpr (Nat.totient_le W)
 have Zi:1≤Bd m:=by
  have hk:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty ι)
  unfold Bd
  omega
 have Zj:0<U X:=Si RO hU₁
 have Vd:U X≤U X^Bd m:=
  (pow_one (U X)).symm.trans_le (Sy hU₁ Zi)
 have Zk:2*P≤ε*U X^Bd m:=by
  have h₁:2*(W:ℝ)≤U X*ε:=(Sa hε).mp hU₂
  have h₂:=Rx Vd hε.le
  have h₃:=Rw hPW (by norm_num:(0:ℝ)≤2)
  linarith only [h₁,h₂,h₃]
 have hα:0≤X/2/P:=Sh
  (Sh hX.le (show (0:ℝ)≤2 by norm_num)) hP.le
 have hXs:X≤ε*(X/2/P*U X^Bd m):=by
  have hh:=Rw Zk hα
  have he:X/2/P*(2*P)=X:=by
   calc
    _=(X/2*2/P)*P:=by ring
    _=X/2*2:=div_mul_cancel₀ _ hP.ne'
    _=X:=by ring
  rw [he] at hh
  exact hh.trans_eq (by ring)
 exact Qh hα Zj hXs (ha m) (hb m)
end BG
end
namespace BG
open Finset
open scoped Classical
noncomputable section
def hit (P:ℕ→Prop) (x:ℕ):ℝ:=if x.Prime∧P x then 1 else 0
def Be (P:ℕ→Prop) (x:ℕ):ℝ:=
 hit P x - (if x.Prime then 1 else 0)/2
def CS (P:ℕ→Prop) (η C:ℝ):Prop:=
 ∀ X q a:ℕ,2≤X→0< q→
  |((X.primesLE.filter fun p=> p % q=a % q∧P p).card:ℝ) -
   ((X.primesLE.filter fun p=> p % q=a % q).card:ℝ)/2|≤C*(X:ℝ)^(1-η)
variable {P:ℕ→Prop} {η C X:ℝ}
lemma Qj (hd:CS P η C) (n q a:ℕ) (hn:2≤ n) (hq:0< q) :
  |∑ x∈(Iic n).filter (fun x=> x ≡ a [MOD q]),Be P x|≤C*(n:ℝ)^(1-η):=by
 let S:=(Iic n).filter fun x=> x ≡ a [MOD q]
 have h₁:S.filter (fun x=> x.Prime∧P x)=
   n.primesLE.filter (fun x=> x % q=a % q∧P x):=by
  ext x
  simp only [S,mem_filter,mem_Iic,Nat.mem_primesLE]
  unfold Nat.ModEq
  tauto
 have h₂:S.filter Nat.Prime=n.primesLE.filter (fun x=> x % q=a % q):=by
  ext x
  simp only [S,mem_filter,mem_Iic,Nat.mem_primesLE]
  unfold Nat.ModEq
  tauto
 simp only [Be,hit,sum_sub_distrib,← sum_div]
 rw [sum_boole (fun x:ℕ=> x.Prime∧P x) S,sum_boole Nat.Prime S,h₁,h₂]
 exact hd n q a hn hq
lemma Qk (P:ℕ→Prop) (a b q y c:ℕ) (hab:a≤ b) :
  (∑ n∈(Ioc a b).filter (fun n=> n ≡ y [MOD q]),Be P (n+c))=
   (∑ n∈(Iic (b+c)).filter (fun n=> n ≡ y+c [MOD q]),Be P n) -
   (∑ n∈(Iic (a+c)).filter (fun n=> n ≡ y+c [MOD q]),Be P n):=by
 let A:=fun d=>(Iic (d+c)).filter (fun n=> n ≡ y+c [MOD q])
 have sub:A a ⊆ A b:=by
  intro i hi
  simp only [A,mem_filter,mem_Iic] at hi ⊢
  exact ⟨by omega,hi.2⟩
 have BK:A b \ A a=(Ioc (a+c) (b+c)).filter (fun n=> n ≡ y+c [MOD q]):=by
  ext i
  simp only [A,mem_sdiff,mem_filter,mem_Iic,mem_Ioc,not_and]
  by_cases hm:i ≡ y+c [MOD q]<;>simp [hm]
  omega
 rw [← sum_sdiff_eq_sub sub,BK]
 refine sum_nbij' (fun n=> n+c) (fun n=> n-c) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
 ·intro n hn
  obtain ⟨hn,hm⟩:=mem_filter.mp hn
  obtain ⟨l,u⟩:=mem_Ioc.mp hn
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hm.add_right c⟩
 ·intro n hn
  obtain ⟨hn,hm⟩:=mem_filter.mp hn
  obtain ⟨l,u⟩:=mem_Ioc.mp hn
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,Nat.ModEq.add_right_cancel' c ?_⟩
  rwa [Nat.sub_add_cancel (by omega:c≤ n)]
 ·intro n _; omega
 ·intro n hn
  have:=(mem_Ioc.mp (mem_filter.mp hn).1).1
  omega
lemma Ql (hd:CS P η C) (hC:0<C)
  {s:ℝ} (hs:0< s) (hs₁:s≤η) (hs₂:s≤1)
  (hX:4≤X) {q:ℕ} (hq:0< q) (a c:ℕ) (hc:(c:ℝ)≤X) :
  |∑ n∈(Ioc ⌊X/2⌋₊ ⌊X⌋₊).filter (fun n=> n ≡ a [MOD q]),Be P (n+c)|≤
   4*C*X^(1-s):=by
 have hX₀:0<X:=by linarith
 have hab:⌊X/2⌋₊≤⌊X⌋₊:=Nat.floor_mono (by linarith)
 have lo:2≤⌊X/2⌋₊:=Nat.le_floor (by push_cast; linarith)
 have bound (n:ℕ) (hl:2≤ n) (hu:n≤⌊X⌋₊) :
   |∑ x∈(Iic (n+c)).filter (fun x=> x ≡ a+c [MOD q]),Be P x|≤2*C*X^(1-s):=by
  have hn:(n:ℝ)≤X:=(Nat.cast_le.mpr hu).trans (Nat.floor_le hX₀.le)
  have h1:(1:ℝ)≤((n+c:ℕ):ℝ):=by exact_mod_cast (by omega:1≤ n+c)
  refine (Qj hd (n+c) q (a+c) (by omega) hq).trans ?_
  calc
   _≤C*(2*X)^(1-s):=by
    apply SJ _ hC.le
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans
     (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith))
   _≤C*(2*X^(1-s)):=by
    rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) hX₀.le]
    have ht:(2:ℝ)^(1-s)≤2:=
     (Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2)
      (show 1-s≤1 by linarith)).trans_eq (Real.rpow_one _)
    gcongr
   _=_:=by ring
 rw [Qk P _ _ q a c hab]
 exact (abs_sub _ _).trans ((RB (bound _ (lo.trans hab) RN)
  (bound _ lo hab)).trans_eq (by ring))
end
end BG
namespace BG
open Finset
open scoped Classical
noncomputable section
variable {k W ν:ℕ} {P:ℕ→Prop} {X R C η s:ℝ}
lemma Qm (hd:CS P η C) (hC:0<C)
  (hs:0< s) (hs₁:s≤η) (hs₂:s≤1) (hW:0<W) (hX:4≤X)
  (h:Fin k→ℕ) (d:Ae W R→Finset (Fin k)) (c:ℕ) (hc:(c:ℝ)≤X) :
  |∑ n∈Cn W ν X,AD h n d*Be P (n+c)|≤4*C*X^(1-s):=by
 let T:=Ae W R
 let ok (n:ℕ):=∀ q:T,∀ i∈d q,(q:ℕ)∣n+h i
 by_cases hy:∃ y:ℕ,y ≡ ν [MOD W]∧ok y
 ·obtain ⟨y,hy,ho⟩:=hy
  let A:=As d
  let Q:=W*∏ q∈A,(q:ℕ)
  have prime (q:T):Nat.Prime q.val:=Bj q.2
  have hQ:0<Q:=Nat.mul_pos hW (prod_pos (fun q _=>(prime q).pos))
  have hw:W.Coprime (∏ q∈A,(q:ℕ)):=
   Nat.Coprime.prod_right fun q _=>((prime q).coprime_iff_not_dvd.mpr (CF q.2)).symm
  have same (n:ℕ):n ≡ y [MOD Q]↔n ≡ ν [MOD W]∧ok n:=by
   unfold Q
   rw [← Nat.modEq_and_modEq_iff_modEq_mul hw,Hn A Subtype.val
    (fun i _ j _ hij=>(Nat.coprime_primes (prime i) (prime j)).mpr
     (fun e=>hij (Subtype.ext e)))]
   constructor
   ·rintro ⟨hw',he⟩
    refine ⟨hw'.trans hy,?_⟩
    intro q i hi
    have hq:q∈A:=mem_filter.mpr ⟨mem_univ _,nonempty_iff_ne_empty.mp ⟨i,hi⟩⟩
    exact (((he q hq).add_right (h i)).dvd_iff (dvd_refl _)).mpr (ho q i hi)
   ·rintro ⟨hw',hn⟩
    refine ⟨hw'.trans hy.symm,?_⟩
    intro q hq
    obtain ⟨i,hi⟩:=nonempty_iff_ne_empty.mpr (mem_filter.mp hq).2
    exact Nat.ModEq.add_right_cancel' (h i) ((Nat.modEq_zero_iff_dvd.mpr (hn q i hi)).trans
     (Nat.modEq_zero_iff_dvd.mpr (ho q i hi)).symm)
  have eq:(Cn W ν X).filter ok=
    (Ioc ⌊X/2⌋₊ ⌊X⌋₊).filter (fun n=> n ≡ y [MOD Q]):=by
   ext n
   simp only [Cn,mem_filter,same,and_assoc]
  have wt (n:ℕ):AD h n d*Be P (n+c)=
    if ok n then Be P (n+c) else 0:=by
   by_cases hn:ok n
   ·rw [show AD h n d=1 from RM hn,RL,RM hn]
   ·rw [show AD h n d=0 from RE hn,Sf,RE hn]
  simp_rw [wt]
  rw [← sum_filter ok (fun n=>Be P (n+c)),eq]
  exact Ql hd hC hs hs₁ hs₂ hX hQ y c hc
 ·have zero:∑ n∈Cn W ν X,AD h n d*Be P (n+c)=0:=by
   apply sum_eq_zero
   intro n hn
   have hn':¬ok n:=fun e=>hy ⟨n,(mem_filter.mp hn).2,e⟩
   rw [show AD h n d=0 from RE hn',Sf]
  rw [zero,abs_zero]
  have:0<X:=by linarith
  positivity
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean#L9336-L9355 (via LTS Wiki)
lemma Qn {T:Finset ℕ} (h:Fin k→ℕ) (f:(T→Finset (Fin k))→ℝ)
  (I:Finset ℕ) (v:ℕ→ℝ) :
  (∑ n∈I,CG h f n^2*v n)=
   ∑ e:(T→Finset (Fin k))×(T→Finset (Fin k)),f e.1*f e.2*
    ∑ n∈I,AD h n (fun p=> e.1 p∪e.2 p)*v n:=by
 rw [Fintype.sum_prod_type]
 calc
  _=∑ n∈I,∑ a,∑ b,f a*f b*
    (AD h n (fun p=> a p∪b p)*v n):=by
   refine sum_congr rfl (fun n _=>?_)
   rw [pow_two,CG,sum_mul_sum,sum_mul]
   simp only [sum_mul]
   refine sum_congr rfl (fun a _=>sum_congr rfl (fun b _=>?_))
   rw [← Hs]
   ring
  _=_:=by
   rw [sum_comm]
   refine sum_congr rfl (fun a _=>?_)
   rw [sum_comm]
   refine sum_congr rfl (fun b _=>?_)
   rw [mul_sum]
lemma Qo (hd:CS P η C) (hC:0<C)
  (hs:0< s) (hs₁:s≤η) (hs₂:s≤1) (hW:0<W) (hX:4≤X)
  (h:Fin k→ℕ) (f:(Ae W R→Finset (Fin k))→ℝ)
  {B:ℝ} (hB:0≤B) (hf:∀ d,|f d|≤B) (c:ℕ) (hc:(c:ℝ)≤X) :
  |∑ n∈Cn W ν X,CG h f n^2*Be P (n+c)|≤
   4*C*B^2*((univ.filter fun d=> f d≠0).card:ℝ)^2*X^(1-s):=by
 let A:=Ae W R→Finset (Fin k)
 let v:=fun n=>Be P (n+c)
 let obs (e:A×A):=∑ n∈Cn W ν X,
  AD h n (fun p=> e.1 p∪e.2 p)*v n
 have BK:=Hu f obs (fun _=>0) (fun _=>4*C*X^(1-s)) hB hf
  (fun e=>by
   rw [St]
   exact Qm hd hC hs hs₁ hs₂ hW hX h (fun p=> e.1 p∪e.2 p) c hc)
 simp only [RZ,sum_const_zero,St,sum_const,RQ,card_product,Nat.cast_mul] at BK
 rw [Qn h f _ v]
 exact BK.trans_eq (by ring)
end
end BG
namespace BG
open Finset Filter
open scoped Classical
variable {k W L ν:ℕ}
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean#L10088-L10151 (via LTS Wiki)
lemma Qp (θ:Bl) {P:ℕ→Prop} {η C:ℝ}
  (hθ:4*θ.val≤η) (hd:CS P η C) (hC:0<C)
  (hW:0<W) (hL:0<L) (h:Fin k→ℕ) (c:(Fin k→Fin L)→ℝ)
  (hc:∀ a,L<∑ i,((a i).val+1)→c a=0) :
  ∀ᶠ X:ℝ in atTop,∀ b:ℕ,(b:ℝ)≤X→
   |∑ n∈Cn W ν X,ER W (Al θ X) c h n^2*Be P (n+b)|≤X:=by
 obtain ⟨A₀,hA₀,hA⟩:=EP hW
 let B:=BP c
 let K:=4*C*B^2*A₀^(4*k)
 have hB:0<B:=Dj c
 have hK:0<K:=by dsimp only [K]; positivity
 have Vm:=θ.property.1
 have Vb:=EQ (↑(4*k:ℕ)) (b:=2*θ.val)
  (by positivity) (inv_pos.mpr hK)
 filter_upwards [Dm θ,eventually_ge_atTop (4:ℝ),Vb]
  with X Vq hX hlogX
 intro b hb
 have hx:0<X:=by linarith
 let R:=Al θ X
 let A:=Br W R
 let T:=Ae W R
 let f:=Bk (fun p:T=>(p:ℕ)) (AB R c)
 let S:=univ.filter (fun d=> f d≠0)
 have hR:1≤R:=one_le_two.trans Vq.1
 have hA':0≤A:=RT.trans (Dk W R)
 have hp (p:ℕ) (hp:p∈T):=Bj hp
 have Wa:=Hr (T:=T) (fun p hp'=>(hp p hp').two_le)
  (RT.trans hR) S
  (fun d he=>EN (fun p hp'=>(hp p hp').pos)
   (AB R c) R (fun _ hr=>EM (fun p hp'=>(hp p hp').pos)
    hL hR c hc hr) (mem_filter.mp he).2)
 rw [Dl,Fintype.card_fin] at Wa
 have hf (d):|f d|≤B*A^k:=by
  change _≤B*Br W R^k
  rw [← Dl W R,← Fintype.card_fin k]
  exact Hq (fun p hp'=>(hp p hp').two_le)
   (AB R c) hB.le (fun _=>DD hR c hB.le (DG c) _) d
 have WO:Real.log R≤Real.log X:=
  Real.log_le_log (by linarith only [hR]) (by linarith only [Vq.2,hX])
 have hAx:A≤A₀*Real.log X:=(hA R Vq.1).trans (SJ WO hA₀.le)
 rw [Real.rpow_natCast] at hlogX
 have cost:4*C*(B*A^k)^2*(S.card:ℝ)^2≤X^(4*θ.val):=by
  calc
   _≤4*C*(B*A^k)^2*(R*A^k)^2:=
    SJ (Sn (Nat.cast_nonneg _) Wa _) (by positivity)
   _=4*C*B^2*R^2*A^(4*k):=by rw [Sj]; ring
   _≤4*C*B^2*R^2*(A₀*Real.log X)^(4*k):=
    SJ (Sn hA' hAx _) (by positivity)
   _=K*(R^2*Real.log X^(4*k)):=by dsimp only [K]; rw [RV]; ring
   _≤K*(R^2*(K⁻¹*X^(2*θ.val))):=by gcongr
   _=(K*K⁻¹)*((X^θ.val)^2*X^(2*θ.val)):=by dsimp only [R,Al]; ring
   _=_:=by
    rw [mul_inv_cancel₀ hK.ne',RL,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
    push_cast
    ring_nf
 have Vn:4*θ.val≤1:=by linarith only [θ.property.2]
 refine (Qo (ν:=ν) hd hC (by positivity) hθ Vn hW hX h f
  (by positivity) hf b hb).trans ?_
 refine (SK cost (Real.rpow_nonneg hx.le (1-4*θ.val))).trans_eq ?_
 rw [← Real.rpow_add hx,add_sub_cancel,Real.rpow_one]
lemma Qq (θ:Bl) (hk:0< k) (hW:0<W) (hL:0<L)
  {I:ℝ} (hI:0<I) (C:ℝ):∀ᶠ X:ℝ in atTop,
   C*X≤I*Cx θ W L X (none:Option (Fin k)):=by
 let U:=fun X=>AT W L (Al θ X)
 have hu:=(DF hW hL).comp (DH θ)
 filter_upwards [hu.eventually_ge_atTop 1,hu.eventually_ge_atTop (C*(2*W)/I),
  eventually_gt_atTop (0:ℝ)] with X h1 h2 hx
 have hu₁:1≤U X:=h1
 have he:=(Sa hI).mp ((show C*(2*W)/I≤U X from h2).trans
  ((pow_one (U X)).symm.trans_le (Sy hu₁
   (show 1≤Bd (none:Option (Fin k)) by simpa [Bd] using (show 1≤ k from hk)))))
 change C*X≤I*(X/2/(W:ℝ)*U X^Bd (none:Option (Fin k)))
 rw [div_div,div_mul_eq_mul_div,← mul_div_assoc,Sc (by positivity)]
 linarith only [SK he hx.le]
end BG
namespace BG
open Finset
open scoped Classical
lemma Qr {k t:ℕ} (P:ℕ→Prop) (S:Finset ℕ) (h:Fin k→ℕ) (u:ℕ→ℝ)
  {X M:ℝ} (hM:0<M) (hu:(k:ℝ)*X≤∑ n∈S,u n^2)
  (Vb:∀ n∈S,∀ i,(n+h i).Prime→Real.log ((n+h i:ℕ):ℝ)≤M)
  (hd:∀ i,|∑ n∈S,u n^2*Be P (n+h i)|≤X)
  (hgap:(2*(t:ℝ)+2)*M*(∑ n∈S,u n^2)<
   ∑ n∈S,u n^2*∑ i,Cl (n+h i)) :
  ∃ n∈S,t≤(univ.filter fun i=>(n+h i).Prime∧P (n+h i)).card:=by
 let allP (n:ℕ):ℝ:=((univ.filter fun i=>(n+h i).Prime).card:ℝ)
 let sel (n:ℕ):ℝ:=((univ.filter fun i=>(n+h i).Prime∧P (n+h i)).card:ℝ)
 have large:(2*(t:ℝ)+2)*(∑ n∈S,u n^2)<∑ n∈S,u n^2*allP n:=by
  apply (mul_lt_mul_iff_left₀ hM).mp
  rw [mul_right_comm,sum_mul]
  refine hgap.trans_le (sum_le_sum fun n hn=>?_)
  rw [RJ]
  exact SJ (OZ (fun i=> n+h i) (Vb n hn))
   (RC _)
 have split (n:ℕ):sel n - allP n/2=∑ i,Be P (n+h i):=by
  simp only [Be,hit,sum_sub_distrib,← sum_div,sum_boole]
  rfl
 have transfer:-((k:ℝ)*X)≤∑ n∈S,u n^2*(sel n - allP n/2):=by
  simp_rw [split,mul_sum]
  rw [sum_comm]
  have he:=sum_le_sum (s:=univ) fun i _=>(Sp.mp (hd i)).1
  simpa only [sum_const,card_univ,Fintype.card_fin,RQ,mul_neg] using he
 by_contra! Wj
 have upper:∑ n∈S,u n^2*sel n≤(t:ℝ)*(∑ n∈S,u n^2):=by
  rw [mul_sum]
  refine sum_le_sum fun n hn=>?_
  rw [RF]
  exact SK (Nat.cast_le.mpr (Wj n hn).le) (RC _)
 simp only [mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div] at transfer
 linarith only [transfer,upper,large,hu]
lemma Qs {r I J L s ℓ b c e:ℝ} (hr:0≤ r) (hI:0<I)
  (hs:0< s) (hℓ:0<ℓ) (he:0< e)
  (hJ:(128*(r+1)/e)*I<J/L) (hb:b≤2*I*s)
  (hc:(J/2)*(s*(ℓ*e/L))≤ c) :
  r*(2*ℓ)*b< c:=by
 rw [div_mul_eq_mul_div,div_lt_iff₀ he] at hJ
 have hj:4*r*I<J/L*e/2:=by nlinarith only [hJ,hI,RA hr hI.le]
 calc
  _≤(r*(2*ℓ))*(2*I*s):=SJ hb (by positivity)
  _=(4*r*I)*(s*ℓ):=by ring
  _<(J/L*e/2)*(s*ℓ):=mul_lt_mul_of_pos_right hj (by positivity)
  _=(J/2)*(s*(ℓ*e/L)):=by ring
  _≤_:=hc
end BG
namespace BG
open Finset Real Filter Function
open scoped Classical
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean#L10415-L10521 (via LTS Wiki)
set_option maxHeartbeats 1300000 in
theorem Qt {P:ℕ→Prop} {η C:ℝ} (hη:0<η) (hC:0<C)
  (hd:CS P η C) (t:ℕ) :
  ∃ k:ℕ,0< k∧∀ (h:Fin k→ℕ),Injective h→∀ M:ℕ,0<M→
   (∀ p:ℕ,p.Prime→∃ x,∀ i,¬p∣M*x+0+h i)→
   ∀ N:ℕ,∃ x>N,t≤(univ.filter fun i=>(M*x+h i).Prime∧P (M*x+h i)).card:=by
 let θ:Bl:=⟨min (η/4) (1/8),by positivity,SD _ _⟩
 have epos:=θ.property.1
 have hθ:4*θ.val≤η:=by
  have:θ.val≤η/4:=Su _ _
  linarith
 let r:=2*(t:ℝ)+2
 have hr:0≤ r:=by dsimp only [r]; positivity
 obtain ⟨k,L,hk,hL,c,_,hc,hI,hvar⟩:=Os (128*(r+1)/θ.val)
 refine ⟨k,hk,?_⟩
 intro h Vy M hM hadm N
 let:Nonempty (Fin k):=⟨⟨0,hk⟩⟩
 let I:=∑ a:Fin k→Fin L,(c a)^2
 let Jm:=fun m:Fin k=>∑ a∈
  (univ:Finset (Fin k→Fin L)).filter (fun a=> a m=⟨0,hL⟩),
   (∑ j:Fin L,c (update a m j))^2
 let J:=∑ m:Fin k,Jm m
 have hIJ:128*(r+1)/θ.val*I<J/(L:ℝ):=by rwa [one_div_mul_eq_div] at hvar
 have hL':(0:ℝ)<L:=Nat.cast_pos.mpr hL
 have hI':0<I:=hI
 have Zl:I≤J:=by
  have h₁:=(lt_div_iff₀ hL').mp hIJ
  have hL1:(1:ℝ)≤L:=by exact_mod_cast hL
  have h₂:=one_le_mul_of_one_le_of_one_le
   (show 1≤128*(r+1)/θ.val by rw [Sc epos]; linarith only [θ.property.2,hr]) hL1
  nlinarith only [h₁,SK h₂ hI'.le]
 obtain ⟨δ,hδ,hdI,hdJ⟩:=PY (k:=k) hI'
 let ε:=δ/2
 have hε:0<ε:=half_pos hδ
 have hεI:2*ε<I:=by unfold ε; linarith only [hδ,hdI]
 have hεJ:(k:ℝ)*(2*ε)≤I/2:=
  (SJ (by unfold ε; linarith:2*ε≤2*δ) (Nat.cast_nonneg k)).trans hdJ
 obtain ⟨D,_,model⟩:=PX hL c hε
 obtain ⟨W,ν,hW,hMW,_,hν,small,cop,sep⟩:=OY h Vy hM hadm D
 have hbv:CR:=CP.Oo OAI.AY.Ol
 have hm:=Qi θ hW hL hbv h cop sep c hc hε (model W hW small)
 have hg:=Qq θ hk hW hL (sub_pos.mpr hεI) k
 have he:=Qp (ν:=ν) θ hθ hd hC hW hL h c hc
 obtain ⟨X,hmom,DI,compare,hR,hX,hBX,hNX⟩:=
  (hm.and (hg.and (he.and ((Dm θ).and
   ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_all.mpr (fun i=>eventually_ge_atTop (h i:ℝ))).and
     (eventually_ge_atTop (2*((M*N:ℕ):ℝ))))))))).exists
 have hX₀:0<X:=by linarith
 have hℓ:0<log X:=log_pos (by linarith)
 let s:=Cx θ W L X (none:Option (Fin k))
 have hs:0< s:=by
  unfold s Cx
  simp only [Option.elim_none]
  exact Sd (Sx (Sx hX₀ (by norm_num)) (Nat.cast_pos.mpr hW))
   (SG (EO hW hL (by linarith only [hR.1])) _)
 let y:=s*(log X*θ.val/(L:ℝ))
 have hy:0≤ y:=by unfold y; positivity
 have Vg:=hmom (none:Option (Fin k))
 rw [PE] at Vg
 have hs1:BI θ W ν X c h none≤2*I*s:=
  Vg.2.trans (SK (by linarith only [hεI]) hs.le)
 have Vw (m:Fin k):(Jm m-2*ε)*y≤BI θ W ν X c h (some m):=by
  have hx:=(hmom (some m)).1
  rw [PG c m ⟨0,hL⟩,Qg θ hW hL hX₀] at hx
  exact hx
 have hs2:(J/2)*y≤∑ m:Fin k,BI θ W ν X c h (some m):=by
  have a:=sum_le_sum fun m (_:m∈(univ:Finset (Fin k)))=>Vw m
  rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,RQ] at a
  exact (SK
   (show J/2≤J-(k:ℝ)*(2*ε) by linarith only [Zl,hεJ]) hy).trans a
 have gap:=Qs hr hI' hs hℓ epos hIJ hs1 hs2
 let S:=Cn W ν X
 let u:=ER W (Al θ X) c h
 have Xk:BI θ W ν X c h none=∑ n∈S,u n^2:=by
  simp [BI,Bz,S,u]
 have Zm:(∑ m:Fin k,BI θ W ν X c h (some m))=
   ∑ n∈S,u n^2*∑ i,Cl (n+h i):=by
  simp only [BI,Bz,Option.elim_some,S,u]
  rw [sum_comm]
  exact sum_congr rfl fun n _=>(mul_sum ..).symm
 rw [Xk,Zm] at gap
 have Vb (n:ℕ) (hn:n∈S) (i:Fin k) (hp:(n+h i).Prime) :
   log ((n+h i:ℕ):ℝ)≤2*log X:=by
  have hn':(n:ℝ)≤X:=(Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hn).1).2).trans
   (Nat.floor_le hX₀.le)
  have hu:((n+h i:ℕ):ℝ)≤X^2:=by
   rw [Nat.cast_add]
   nlinarith only [hBX i,hn',RA hX₀.le (Sk.mpr hX)]
  simpa only [Real.log_pow,Nat.cast_ofNat] using log_le_log (Nat.cast_pos.mpr hp.pos) hu
 obtain ⟨n,hn,hcnt⟩:=Qr (t:=t) P S h u (by positivity)
  (DI.trans (Vg.1.trans_eq Xk)) Vb (fun i=>compare _ (hBX i)) gap
 have Vr:=((mem_filter.mp hn).2.of_dvd hMW).trans hν
 have hgt:M*N+0< n:=by
  have low:=(Nat.floor_lt (show 0≤X/2 by positivity)).mp
   (mem_Ioc.mp (mem_filter.mp hn).1).1
  exact_mod_cast (show ((M*N:ℕ):ℝ)< n by linarith only [low,hNX])
 obtain ⟨x,hx,rfl⟩:=Pa hgt Vr
 exact ⟨x,hx,hcnt⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean#L10686-L10718 (via LTS Wiki)
lemma Qu {k M:ℕ} (h:Fin k→ℕ)
  (ok:∀ i,(h i).Prime∧k< h i∧M.Coprime (h i)) :
  ∀ p:ℕ,p.Prime→∃ x,∀ i,¬p∣M*x+0+h i:=by
 intro p hp
 by_cases easy:p∣M∨p≤ k
 ·refine ⟨0,fun i hd=>?_⟩
  simp only [RZ,Sw] at hd
  obtain ⟨hi,lt,hc⟩:=ok i
  have eq:=(Nat.prime_dvd_prime_iff_eq hp hi).mp hd
  rcases easy with hm|hs
  ·exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hm,hd⟩) hc
  ·omega
 push Not at easy
 let:Fact p.Prime:=⟨hp⟩
 have hM:(M:ZMod p)≠0:=fun e=>easy.1 ((ZMod.natCast_eq_zero_iff M p).mp e)
 let T:=univ.image (fun i=>-(h i:ZMod p))
 have small:T.card<(univ:Finset (ZMod p)).card:=by
  rw [card_univ,ZMod.card]
  exact card_image_le.trans_lt (by simpa using easy.2)
 obtain ⟨r,_,hr⟩:=Finset.not_subset.mp (fun e=>small.not_ge (card_le_card e))
 let x:=(M:ZMod p)⁻¹*r
 refine ⟨x.val,fun i hd=>?_⟩
 have hz:=(ZMod.natCast_eq_zero_iff _ p).mpr hd
 rw [add_zero,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at hz
 dsimp only [x] at hz
 rw [← RJ,mul_inv_cancel₀ hM,RL] at hz
 exact hr (mem_image.mpr ⟨i,mem_univ i,(eq_neg_of_add_eq_zero_left hz).symm⟩)
end BG
theorem OMA.primeCluster:OMA.R_oeis_a177800_R1.H2:=by
 classical
 rintro P ⟨η,hη,C,hC,hd⟩ t
 obtain ⟨k,hk,cluster⟩:=BG.Qt (P:=P) hη hC hd t
 refine ⟨k+1,by omega,?_⟩
 intro A H hA Vl VT
 obtain ⟨H',sub,card⟩:=Finset.exists_subset_card_eq (show k≤H.card by omega)
 let e:Fin k ≃ H':=(H'.equivFinOfCardEq card).symm
 let f:Fin k ↪ ℕ:=⟨fun i=>(e i:ℕ),Subtype.val_injective.comp e.injective⟩
 have hf (i):f i∈H:=sub (e i).2
 have ok (i):(f i).Prime∧k< f i∧A.Coprime (f i):=by
  obtain ⟨hi,lt,Va⟩:=VT _ (hf i)
  exact ⟨hi,by omega,Va⟩
 obtain ⟨n,hn,hit⟩:=cluster f f.injective _ hA (BG.Qu f ok) 0
 let U:=Finset.univ.filter (fun i=>(A*n+f i).Prime∧P (A*n+f i))
 refine ⟨n,hn,U.map f,?_,by rw [Finset.card_map]; exact hit,?_⟩
 ·intro a ha
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp ha
  exact hf i
 ·intro a ha
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ha
  exact (Finset.mem_filter.mp hi).2
end
theorem OMA.solution:type_of% @OMA.S_oeis_a177800.main:=
 OMA.R_oeis_a177800_R1.main OMA.primeTwist OMA.primeCluster
