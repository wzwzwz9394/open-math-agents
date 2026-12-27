import OMAReductions.R_mo_468040_R2_H3_R1
-- Original MO468040: vidyarthi. Registered framework: @snowmanonice, @yuka30240, @damred.
-- SPDX-License-Identifier: Apache-2.0
abbrev la0 := @mul_le_mul_of_nonneg_left
abbrev la1 := @mul_le_mul_of_nonneg_right
abbrev la2 := @Finset.sum_congr
abbrev la3 := @Finset.sum_le_sum
abbrev la4 := @nsmul_eq_mul
abbrev la5 := @Finset.sum_add_distrib
abbrev la6 := @Real.pi_pos
abbrev la7 := @div_le_div_of_nonneg_right
abbrev la8 := @Fin.ofNat_eq_cast
abbrev la9 := @Finset.sum_const
abbrev laa := @Function.update_of_ne
abbrev lac := @Fintype.card_fin
abbrev lad := @Finset.sum_sub_distrib
section
open Finset Matrix
open scoped BigOperators ComplexConjugate
open Finset
open scoped BigOperators
namespace x5
end x5
open Finset
open scoped BigOperators
namespace x5
theorem xbr (s:Finset ℤ) (δ R:ℝ) (hδ:0<δ) (hR:0≤R)
   (h : ∀ a∈s,∀ b∈s,|(a:ℝ)-(b:ℝ)| * δ≤ 2*R) :
   (s.card:ℝ)≤2*R/δ+1:=by
 classical
 by_cases hs:s.Nonempty
 · let a:=s.min' hs
   let b:=s.max' hs
   have ha:a∈s:=min'_mem s hs
   have hb:b∈s:=max'_mem s hs
   have hab:a≤b:=min'_le s b hb
   have hsub:s⊆Icc a b:=by
     intro i hi
     exact mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
   have Hcard:(s.card:ℤ)≤b+1-a:=by
     have H:(s.card:ℤ)≤((Icc a b).card:ℤ):=by exact_mod_cast card_le_card hsub
     have HC:((Finset.Icc a b).card:ℤ)=b+1-a:=Int.card_Icc_of_le (a:=a) (b:=b) (by omega)
     exact H.trans_eq HC
   have Hcard' : (s.card:ℝ)≤(b:ℝ)+1-a:=by exact_mod_cast Hcard
   have Hd:=h b hb a ha
   rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))] at Hd
   have Hd':=(le_div_iff₀ hδ).mpr Hd
   linarith only [Hd',Hcard']
 · have H:s=∅:=not_nonempty_iff_eq_empty.mp hs
   rw [H,card_empty,Nat.cast_zero]
   positivity
theorem xdi {I:Type*} [DecidableEq I] (s:Finset ℤ) (refs:Finset I)
   (bad:I→Finset ℤ)
   (hbad : ∀ i∈refs,(bad i).card≤2) (N:ℕ)
   (hS:2*N≤ s.card) (hR:2*refs.card≤ N) :
   N≤(s \ refs.biUnion bad).card:=by
 have hU:(refs.biUnion bad).card≤2*refs.card:=by
   calc
     _≤ ∑ i∈refs,(bad i).card:=card_biUnion_le
     _≤ ∑ _i∈refs,2:=la3 hbad
     _=_:=by simp [Nat.mul_comm]
 have H:=card_sdiff_add_card_inter s (refs.biUnion bad)
 have H':=card_le_card (inter_subset_right:s∩refs.biUnion bad⊆refs.biUnion bad)
 omega
end x5
namespace x1
open Real Complex
abbrev qC:=AddCircle (2*Real.pi)
noncomputable def cd (t u:ℝ):ℝ:=‖((t-u:ℝ):qC)‖
theorem xez (t u:ℝ):0≤cd t u:=norm_nonneg _
theorem x1v (t u:ℝ):cd t u=cd u t:=by
 unfold cd
 rw [← neg_sub,AddCircle.coe_neg,norm_neg]
theorem x22 (t u v:ℝ):cd t v≤cd t u+cd u v:=by
 unfold cd
 rw [show t-v=(t-u)+(u-v) by ring,AddCircle.coe_add]
 exact norm_add_le _ _
theorem x63 (t u:ℝ):cd t u≤Real.pi:=by
 have H:=AddCircle.norm_le_half_period (2*Real.pi) (x:=((t-u:ℝ):qC)) (by positivity)
 have E : |2*Real.pi|/2=Real.pi:=by rw [abs_of_pos (by positivity)]; ring
 simpa only [cd,E] using H
theorem xde {t u:ℝ} (h : |t-u|≤Real.pi):cd t u=|t-u|:=by
 apply (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity)).mpr
 rw [abs_of_pos (show 0<(2:ℝ)*Real.pi by positivity),show 2*Real.pi/2=Real.pi by ring]
 exact h
end x1
namespace x5
open Real Finset
open scoped BigOperators
noncomputable def qz3 (N:ℕ):Finset ℤ:=(Icc (-(N:ℤ)) (N:ℤ)).erase 0
theorem xbc (N:ℕ):(qz3 N).card=2*N:=by
 unfold qz3
 have H:(0:ℤ)∈Icc (-(N:ℤ)) (N:ℤ):=mem_Icc.mpr ⟨by omega,by omega⟩
 rw [card_erase_of_mem H,Int.card_Icc]
 have E:((N:ℤ)+1-(-(N:ℤ))).toNat=2*N+1:=by omega
 rw [E]
 omega
theorem x25 (N:ℕ) (j:ℤ) (hj:j∈qz3 N) :
   -j∈qz3 N:=by
 unfold qz3 at hj ⊢
 simp only [mem_erase,mem_Icc] at hj ⊢
 constructor
 · omega
 · omega
theorem x2l (N:ℕ) (j:ℤ) (hj:j∈qz3 N) :
   |(j:ℝ)|≤N:=by
 unfold qz3 at hj
 have h:=mem_Icc.mp (mem_erase.mp hj).2
 exact abs_le.mpr ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
theorem x5p (N:ℕ) (δ θ p R:ℝ) (hδ:0<δ)
   (hsmall:2*(N:ℝ)*δ≤Real.pi) (hR:0≤R) :
   (((qz3 N).filter fun j:ℤ=>x1.cd (θ+δ*(j:ℝ)) p≤R).card:ℝ)≤2*R/δ+1:=by
 classical
 apply xbr _ δ R hδ hR
 intro a ha b hb
 have ha0:=(mem_filter.mp ha).1
 have hb0:=(mem_filter.mp hb).1
 have hpa:=(mem_filter.mp ha).2
 have hpb:=(mem_filter.mp hb).2
 have H : |(θ+δ*(a:ℝ))-(θ+δ*(b:ℝ))|≤Real.pi:=by
   have H1:=abs_sub (a:ℝ) (b:ℝ)
   have H2 : |(a:ℝ)-(b:ℝ)|≤2*(N:ℝ):=by
     have ha':=x2l N a ha0
     have hb':=x2l N b hb0
     linarith
   have E:θ+δ*(a:ℝ)-(θ+δ*(b:ℝ))=δ*((a:ℝ)-(b:ℝ)):=by ring
   rw [E,abs_mul,abs_of_pos hδ]
   exact (la0 H2 hδ.le).trans (by nlinarith only [hsmall])
 have G:=x1.x22 (θ+δ*(a:ℝ)) p (θ+δ*(b:ℝ))
 rw [x1.x1v p (θ+δ*(b:ℝ)),x1.xde H] at G
 have E:θ+δ*(a:ℝ)-(θ+δ*(b:ℝ))=δ*((a:ℝ)-(b:ℝ)):=by ring
 rw [E,abs_mul,abs_of_pos hδ] at G
 nlinarith only [G,hpa,hpb]
theorem xcb (N:ℕ) (δ θ p:ℝ) (hδ:0<δ)
   (hsmall:2*(N:ℝ)*δ≤Real.pi) :
   ((qz3 N).filter fun j:ℤ=>x1.cd (θ+δ*(j:ℝ)) p≤δ/4).card≤1:=by
 have H:=x5p N δ θ p (δ/4) hδ hsmall (by positivity)
 have E:2*(δ/4)/δ+1=(3/2:ℝ):=by field_simp [hδ.ne']<;> ring
 rw [E] at H
 by_contra hn
 have H' : (2:ℝ)≤ (((qz3 N).filter fun j:ℤ=>x1.cd (θ+δ*(j:ℝ)) p≤δ/4).card:ℝ):=by
   exact_mod_cast (show 2≤_ by omega)
 linarith
noncomputable def qzs (N:ℕ) (δ θ p:ℝ):Finset ℤ:=
   (qz3 N).filter fun j:ℤ=>x1.cd (θ+δ*(j:ℝ)) p≤δ/4 ∨
     x1.cd (θ-δ*(j:ℝ)) p≤δ/4
theorem xaf (N:ℕ) (δ θ p:ℝ) (hδ:0<δ)
   (hsmall:2*(N:ℝ)*δ≤Real.pi) :
   (qzs N δ θ p).card≤2:=by
 classical
 let B:=(qz3 N).filter fun j:ℤ=>x1.cd (θ+δ*(j:ℝ)) p≤δ/4
 have H:B.card≤1:=xcb N δ θ p hδ hsmall
 have E:qzs N δ θ p=B∪B.image (fun j=>-j):=by
   ext j
   simp only [qzs,B,mem_filter,mem_union,mem_image]
   constructor
   · intro hj
     rcases hj.2 with h|h
     · exact Or.inl ⟨hj.1,h⟩
     · apply Or.inr
       refine ⟨-j,⟨x25 N j hj.1,?_⟩,neg_neg j⟩
       push_cast
       simpa [sub_eq_add_neg] using h
   · rintro (hj|⟨q,hq,rfl⟩)
     · exact ⟨hj.1,Or.inl hj.2⟩
     · refine ⟨x25 N q hq.1,Or.inr ?_⟩
       push_cast
       simpa using hq.2
 rw [E]
 have H1:=card_image_le (s:=B) (f:=fun j=>-j)
 have H2:=card_union_le B (B.image (fun j=>-j))
 omega
theorem x2p {I:Type*} [DecidableEq I] (refs:Finset I) (p:I→ℝ)
   (N:ℕ) (δ θ:ℝ) (hδ:0<δ) (hsmall:2*(N:ℝ)*δ≤Real.pi)
   (hR:2*refs.card≤N) :
   N≤(qz3 N \ refs.biUnion (fun i=>qzs N δ θ (p i))).card:=
 xdi (qz3 N) refs (fun i=>qzs N δ θ (p i))
   (fun i hi=>xaf N δ θ (p i) hδ hsmall) N
   (by rw [xbc]) hR
end x5
open Real Finset
open scoped BigOperators
namespace x5
theorem xc7 (n:ℕ) (x:ℝ) (hx:x≤ (2:ℝ)^n) :
   Real.log (max 1 x)≤ ∑ j ∈ range n,if (2:ℝ)^j≤ x then Real.log 2 else 0:=by
 induction n generalizing x with
 | zero=>
   simp at hx
   simp [max_eq_left hx]
 | succ n ih=>
   by_cases h:x<1
   · rw [max_eq_left h.le,Real.log_one]
     exact sum_nonneg fun j hj=> by split_ifs<;> positivity
   · have hp:0< x:=lt_of_lt_of_le zero_lt_one (le_of_not_gt h)
     have hh:x/2≤ (2:ℝ)^n:=by
       rw [pow_succ] at hx
       linarith
     have H:=ih (x/2) hh
     have L:Real.log (max 1 x)≤ Real.log 2+Real.log (max 1 (x/2)):=by
       have H1:max 1 x≤ 2*max 1 (x/2):=by
         apply max_le
         · have:=le_max_left (1:ℝ) (x/2)
           linarith
         · have:=le_max_right (1:ℝ) (x/2)
           linarith
       have h1:0< max (1:ℝ) x:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
       have h2:0< max (1:ℝ) (x/2):=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
       rw [← Real.log_mul (by norm_num:(2:ℝ)≠0) h2.ne']
       exact Real.log_le_log h1 H1
     rw [Finset.sum_range_succ']
     simp only [pow_zero,if_pos (le_of_not_gt h)]
     have e:(∑ j ∈ range n,if (2:ℝ)^(j+1)≤ x then Real.log 2 else 0)=
         ∑ j ∈ range n,if (2:ℝ)^j≤ x/2 then Real.log 2 else 0:=by
       apply la2 rfl
       intro j hj
       have H' : (2:ℝ)^(j+1)≤ x ↔ (2:ℝ)^j≤ x/2:=by rw [pow_succ]; constructor<;> intro H' <;> linarith
       simp only [H']
     rw [e]
     linarith
theorem xeu (n:ℕ) :
   (∑ j ∈ range n,(1/2:ℝ)^j)≤ 2:=by
 induction n with
 | zero=> norm_num
 | succ n ih=>
   rw [Finset.sum_range_succ']
   simp only [pow_succ,pow_zero,← sum_mul]
   linarith
end x5
namespace x5
open Real Finset
open scoped BigOperators
theorem x73 {I:Type*} [DecidableEq I] (s:Finset I)
   (N:ℕ) (hN:0<N) (hn:N≤ s.card)
   (x:I→ℝ) (hx : ∀ i∈s,x i≤(2:ℝ)^N)
   (hc : ∀ j<N,((s.filter fun i=>(2:ℝ)^j≤x i).card:ℝ)≤
     2*(N:ℝ)*(1/2:ℝ)^j+2) :
   (∑ i∈s,Real.log (max 1 (x i)))≤6*(s.card:ℝ):=by
 classical
 have H:=la3 (s:=s) (fun i hi=>xc7 N (x i) (hx i hi))
 rw [sum_comm] at H
 have E (j:ℕ) :
     (∑ i∈s,if (2:ℝ)^j≤x i then Real.log 2 else 0)=
       ((s.filter fun i=>(2:ℝ)^j≤x i).card:ℝ)*Real.log 2:=by
   rw [← sum_filter]
   simp only [la9,la4]
 simp_rw [E] at H
 have F:(∑ j∈range N,((s.filter fun i=>(2:ℝ)^j≤x i).card:ℝ)*Real.log 2)≤
     ∑ j∈range N,(2*(N:ℝ)*(1/2:ℝ)^j+2)*Real.log 2:=by
   apply la3
   intro j hj
   exact la1 (hc j (mem_range.mp hj)) (by positivity)
 have G:(∑ j∈range N,(2*(N:ℝ)*(1/2:ℝ)^j+2)*Real.log 2)≤6*(N:ℝ):=by
   simp only [← sum_mul,la5,← mul_sum,la9,card_range,la4]
   have HN:0≤(N:ℝ):=by positivity
   have Hgeom:=la0 (xeu N) (show 0≤2*(N:ℝ) by positivity)
   have Hlog:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
   have Hlog0:0≤Real.log 2:=by positivity
   have HH:=la1 (show 2*(N:ℝ)*(∑ j∈range N,(1/2:ℝ)^j)+(N:ℝ)*2≤ 6*N by linarith) Hlog0
   exact HH.trans (by nlinarith only [Hlog,HN,mul_nonneg HN (sub_nonneg.mpr Hlog)])
 have hnr:(N:ℝ)≤ (s.card:ℝ):=by exact_mod_cast hn
 linarith only [H,F,G,hnr]
theorem xek (N:ℕ) (hN:4≤N):4*N≤2^N:=by
 obtain ⟨m,rfl⟩ : ∃ m,N=m+4:=⟨N-4,by omega⟩
 induction m with
 | zero=> norm_num
 | succ m ih=>
   rw [show m.succ+4=m+4+1 by omega,pow_succ]
   omega
theorem x6o {I:Type*} [DecidableEq I] (s:Finset I)
   (N:ℕ) (hN:4≤N) (hs:N≤ s.card)
   (σ δ:ℝ) (hσ:0<σ) (hδ:0<δ) (hsδ:σ=δ*(N:ℝ))
   (d:I→ℝ) (hd : ∀ i∈s,δ/4≤d i)
   (hball : ∀ R≥0,((s.filter fun i=>d i≤R).card:ℝ)≤2*R/δ+1) :
   (∑ i∈s,Real.log (max 1 (σ/d i)))≤6*(s.card:ℝ):=by
 classical
 have hN0:0<N:=by omega
 apply x73 s N hN0 hs (fun i=>σ/d i)
 · intro i hi
   have hd0:0<d i:=(show 0<δ/4 by positivity).trans_le (hd i hi)
   have H:σ/d i≤4*(N:ℝ):=by
     apply (div_le_iff₀ hd0).mpr
     rw [hsδ]
     have E:=la0 (hd i hi) (show 0≤4*(N:ℝ) by positivity)
     nlinarith only [E]
   have Hpow:(4:ℝ)*(N:ℝ)≤(2:ℝ)^N:=by exact_mod_cast xek N hN
   exact H.trans Hpow
 · intro j hj
   have hp:(0:ℝ)<(2:ℝ)^j:=by positivity
   have R:0≤σ/(2:ℝ)^j:=by positivity
   have hsub:(s.filter fun i=>(2:ℝ)^j≤σ/d i) ⊆ s.filter (fun i=>d i≤σ/(2:ℝ)^j):=by
     intro i hi
     obtain ⟨hi0,hi1⟩:=mem_filter.mp hi
     have hd0:0<d i:=(show 0<δ/4 by positivity).trans_le (hd i hi0)
     exact mem_filter.mpr ⟨hi0,(le_div_iff₀ hp).mpr (by nlinarith only [(le_div_iff₀ hd0).mp hi1])⟩
   have H:(((s.filter fun i=>(2:ℝ)^j≤σ/d i).card:ℝ))≤
       ((s.filter fun i=>d i≤σ/(2:ℝ)^j).card:ℝ):=by exact_mod_cast card_le_card hsub
   have E:2*(σ/(2:ℝ)^j)/δ+1=2*(N:ℝ)*(1/2:ℝ)^j+1:=by
     rw [hsδ,div_pow,one_pow]
     field_simp [hδ.ne',show (2:ℝ)≠0 by norm_num]
     <;> ring
   have Hball:=hball (σ/(2:ℝ)^j) R
   rw [E] at Hball
   linarith only [H,Hball]
end x5
namespace x5
open Real Finset
open scoped BigOperators
noncomputable def x1f {I:Type*} [DecidableEq I] (refs:Finset I) (p:I→ℝ)
   (N:ℕ) (δ θ:ℝ):Finset ℤ:=
   qz3 N \ refs.biUnion (fun i=>qzs N δ θ (p i))
theorem xdm (N:ℕ) (δ θ p:ℝ) (j:ℤ)
   (hj:j∈qzs N δ θ p) : -j∈qzs N δ θ p:=by
 unfold qzs at hj ⊢
 obtain ⟨hj,hh⟩:=mem_filter.mp hj
 apply mem_filter.mpr
 refine ⟨x25 N j hj,?_⟩
 push_cast
 rcases hh with h|h
 · exact Or.inr (by simpa using h)
 · exact Or.inl (by simpa [sub_eq_add_neg] using h)
theorem xbh {I:Type*} [DecidableEq I] (refs:Finset I) (p:I→ℝ)
   (N:ℕ) (δ θ:ℝ) (j:ℤ) (hj:j∈x1f refs p N δ θ) :
   -j∈x1f refs p N δ θ:=by
 unfold x1f at hj ⊢
 obtain ⟨hj,hn⟩:=mem_sdiff.mp hj
 refine mem_sdiff.mpr ⟨x25 N j hj,?_⟩
 intro H
 obtain ⟨i,hi,Hb⟩:=mem_biUnion.mp H
 have H0:=xdm N δ θ (p i) (-j) Hb
 rw [neg_neg] at H0
 exact hn (mem_biUnion.mpr ⟨i,hi,H0⟩)
theorem x2i {I:Type*} [DecidableEq I] (refs:Finset I) (p:I→ℝ)
   (N:ℕ) (δ θ:ℝ) (j:ℤ) (hj:j∈x1f refs p N δ θ)
   (i:I) (hi:i∈refs) :
   δ/4<x1.cd (θ+δ*(j:ℝ)) (p i) ∧ δ/4<x1.cd (θ-δ*(j:ℝ)) (p i):=by
 unfold x1f at hj
 obtain ⟨hj,hn⟩:=mem_sdiff.mp hj
 by_contra H
 push_neg at H
 have HB:j∈qzs N δ θ (p i):=by
   unfold qzs
   apply mem_filter.mpr
   refine ⟨hj,?_⟩
   by_cases H0:x1.cd (θ+δ*(j:ℝ)) (p i)≤δ/4
   · exact Or.inl H0
   · exact Or.inr (H (lt_of_not_ge H0))
 exact hn (mem_biUnion.mpr ⟨i,hi,HB⟩)
theorem x7f {I:Type*} [DecidableEq I] (refs:Finset I) (p:I→ℝ)
   (N:ℕ) (δ θ σ:ℝ) (hN:4≤N) (hδ:0<δ)
   (hs:2*(N:ℝ)*δ≤Real.pi) (hσ:σ=δ*(N:ℝ)) (hR:2*refs.card≤ N)
   (i:I) (hi:i∈refs) :
   (∑ j∈x1f refs p N δ θ,Real.log (max 1 (σ/x1.cd (θ+δ*(j:ℝ)) (p i))))≤
     6*((x1f refs p N δ θ).card:ℝ):=by
 have hs0:0<σ:=by
   rw [hσ]
   have hN0:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
   positivity
 apply x6o (x1f refs p N δ θ) N hN
   (x2p refs p N δ θ hδ hs hR) σ δ hs0 hδ hσ
 · intro j hj
   exact (x2i refs p N δ θ j hj i hi).1.le
 · intro R hR0
   have Hsub:((x1f refs p N δ θ).filter fun j:ℤ=>x1.cd (θ+δ*(j:ℝ)) (p i)≤R)⊆
       ((qz3 N).filter fun j:ℤ=>x1.cd (θ+δ*(j:ℝ)) (p i)≤R):=by
     intro j hj
     obtain ⟨hj0,hj1⟩:=mem_filter.mp hj
     exact mem_filter.mpr ⟨(mem_sdiff.mp hj0).1,hj1⟩
   have H:=x5p N δ θ (p i) R hδ hs hR0
   have H' : (((x1f refs p N δ θ).filter fun j:ℤ=>x1.cd (θ+δ*(j:ℝ)) (p i)≤R).card:ℝ)≤
       (((qz3 N).filter fun j:ℤ=>x1.cd (θ+δ*(j:ℝ)) (p i)≤R).card:ℝ):=by
     exact_mod_cast card_le_card Hsub
   exact H'.trans H
theorem x50 {I:Type*} [DecidableEq I] (refs:Finset I) (p:I→ℝ)
   (N:ℕ) (δ θ:ℝ) :
   (∑ j∈x1f refs p N δ θ,(j:ℝ))=0:=by
 classical
 let s:=x1f refs p N δ θ
 have E:(∑ j∈s,-(j:ℝ))=∑ j∈s,(j:ℝ):=by
   refine sum_bij (fun j _=>-j) (fun j hj=>xbh refs p N δ θ j hj) ?_ ?_ ?_
   · intro a ha b hb hab
     exact neg_injective hab
   · intro b hb
     exact ⟨-b,xbh refs p N δ θ b hb,neg_neg b⟩
   · intro j hj
     simp
 rw [sum_neg_distrib] at E
 change _=0
 linarith
end x5
open Real Set
namespace x2
noncomputable def ell (t:ℝ):ℝ:=- Real.log (2*Real.sin (t/2))
noncomputable def ell1 (t:ℝ):ℝ:=-Real.cos (t/2)/(2*Real.sin (t/2))
theorem qzd {t:ℝ} (ht:t ∈ Ioo (0:ℝ) (2*Real.pi)):0< Real.sin (t/2):=
 Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
noncomputable def zg (σ t:ℝ):ℝ:=max σ (min (2*Real.pi-σ) t)
noncomputable def z8 (σ t:ℝ):ℝ:=
 ell (zg σ t)+ell1 (zg σ t)*(t-zg σ t)
theorem xc6 {σ t:ℝ} (hσ:0<σ) (hσπ:σ<Real.pi) :
   zg σ t ∈ Icc σ (2*Real.pi-σ):=by
 unfold zg
 exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
end x2
namespace x2
open Real Set
theorem xd8 {σ t:ℝ} (hσ:0<σ) (hσ4:4*σ≤Real.pi) (ht:0≤t) (ht' : t≤4*σ) :
   -Real.log (4*σ)≤z8 σ t:=by
 have hσπ:σ<Real.pi:=by linarith [la6]
 let s:=zg σ t
 have hs:=xc6 (t:=t) hσ hσπ
 have hs4:s≤4*σ:=by
   dsimp [s,zg]
   exact max_le (by linarith) ((min_le_right _ _).trans ht')
 have hst:t≤ s:=by
   dsimp [s,zg]
   rw [min_eq_right (by linarith [la6])]
   exact le_max_right _ _
 have hs0:s∈Ioo 0 (2*Real.pi):=by constructor<;> linarith [hs.1,hs.2,hσ,la6]
 have hsin:=qzd hs0
 have hcos:0≤Real.cos (s/2):=Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs0.1,la6],by linarith [hs4]⟩
 have He:ell1 s≤0:=by unfold ell1; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcos) (by positivity)
 have Hmul:=mul_nonneg_of_nonpos_of_nonpos He (sub_nonpos.mpr hst)
 have Hs:2*Real.sin (s/2)≤4*σ:=by
   have H:=Real.sin_le (show 0≤ s/2 by linarith [hs0.1])
   linarith
 have Hlog:=Real.log_le_log (show 0<2*Real.sin (s/2) by positivity) Hs
 unfold z8
 change _≤ell s+ell1 s*(t-s)
 unfold ell
 linarith only [Hlog,Hmul]
theorem x2u {d:ℝ} (hd:0≤d) (hdπ:d≤Real.pi) :
   d/Real.pi≤Real.sin (d/2):=by
 have H:=Real.le_sin_mul (show 0≤d/Real.pi by positivity)
   ((div_le_iff₀ la6).mpr (by simpa using hdπ))
 have E:Real.pi/2*(d/Real.pi)=d/2:=by field_simp [Real.pi_ne_zero]
 rwa [E] at H
theorem x9w {σ t d:ℝ} (hσ:0<σ) (hσ4:4*σ≤Real.pi)
   (ht:0≤t) (ht' : t≤4*σ) (hd:0<d) (hdπ:d≤Real.pi) :
   ell d-z8 σ t≤ Real.log (2*Real.pi)+Real.log (max 1 (σ/d)):=by
 have H1:=xd8 hσ hσ4 ht ht'
 have Hsin:=x2u hd.le hdπ
 have H2:ell d≤-Real.log (2*d/Real.pi):=by
   unfold ell
   apply neg_le_neg
   apply Real.log_le_log (by positivity)
   rw [show 2*d/Real.pi=2*(d/Real.pi) by ring]
   exact la0 Hsin (by norm_num)
 have H3:=Real.log_le_log (div_pos hσ hd) (le_max_right (1:ℝ) (σ/d))
 have E : -Real.log (2*d/Real.pi)+Real.log (4*σ)=Real.log (2*Real.pi)+Real.log (σ/d):=by
   rw [Real.log_div (by positivity:(2*d:ℝ)≠0) Real.pi_ne_zero,
       Real.log_mul (by norm_num:(2:ℝ)≠0) hd.ne',
       Real.log_mul (by norm_num:(4:ℝ)≠0) hσ.ne',
       Real.log_mul (by norm_num:(2:ℝ)≠0) Real.pi_ne_zero,
       Real.log_div hσ.ne' hd.ne']
   rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
   norm_num
   ring
 linarith only [H1,H2,H3,E]
theorem xbt:Real.log (2*Real.pi)<2:=by
 apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
 rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
 have Hp:(2.7:ℝ)<Real.exp 1:=by linarith [Real.exp_one_gt_d9]
 have H:=pow_le_pow_left₀ (by norm_num:0≤(2.7:ℝ)) Hp.le 2
 norm_num at H ⊢
 nlinarith only [H,Real.pi_lt_d2]
end x2
namespace x5
open Real Finset
open scoped BigOperators
theorem x7l {I:Type*} [DecidableEq I] (refs near:Finset I)
   (hnear:near⊆refs) (p t:I→ℝ) (N:ℕ) (δ θ σ c:ℝ)
   (hN:4≤N) (hδ:0<δ) (hs:2*(N:ℝ)*δ≤Real.pi) (hσ:σ=δ*(N:ℝ))
   (hσ4:4*σ≤Real.pi) (hR:2*refs.card≤N)
   (ht : ∀ i∈near,0≤t i ∧ t i≤4*σ) :
   ∃ e:ℝ,|e|≤σ ∧ (∀ i∈refs,δ/4<x1.cd (θ+e) (p i)) ∧
     c*e+(∑ i∈near,(x2.ell (x1.cd (θ+e) (p i))-x2.z8 σ (t i)))≤8*(near.card:ℝ):=by
 classical
 let S:=x1f refs p N δ θ
 have hS:N≤S.card:=x2p refs p N δ θ hδ hs hR
 have hS0:S.Nonempty:=card_pos.mp (by omega)
 have hσ0:0<σ:=by
   rw [hσ]
   have hN0:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
   positivity
 let L:ℤ→I→ℝ:=fun j i=>x2.ell (x1.cd (θ+δ*(j:ℝ)) (p i))-x2.z8 σ (t i)
 have H (i:I) (hi:i∈near):(∑ j∈S,L j i)≤8*(S.card:ℝ):=by
   have H0 (j:ℤ) (hj:j∈S) :
       L j i≤Real.log (2*Real.pi)+Real.log (max 1 (σ/x1.cd (θ+δ*(j:ℝ)) (p i))):=by
     exact x2.x9w hσ0 hσ4 (ht i hi).1 (ht i hi).2
       ((show 0<δ/4 by positivity).trans (x2i refs p N δ θ j hj i (hnear hi)).1)
       (x1.x63 _ _)
   have H1:=la3 (s:=S) H0
   simp only [la5,la9,la4] at H1
   have H2:=x7f refs p N δ θ σ hN hδ hs hσ hR i (hnear hi)
   change _≤6*(S.card:ℝ) at H2
   have H3:=la0 x2.xbt.le (show 0≤(S.card:ℝ) by positivity)
   linarith only [H1,H2,H3]
 have HE:(∑ j∈S,c*(δ*(j:ℝ)))=0:=by
   simp only [← mul_sum]
   rw [x50 refs p N δ θ]
   ring
 have Hsum:=la3 (s:=near) H
 have HH:(∑ j∈S,(c*(δ*(j:ℝ))+(∑ i∈near,L j i)))≤∑ _j∈S,8*(near.card:ℝ):=by
   rw [la5,HE,zero_add,sum_comm]
   simp only [la9,la4] at Hsum ⊢
   nlinarith only [Hsum]
 obtain ⟨j,hj,Hj⟩:=exists_le_of_sum_le hS0 HH
 refine ⟨δ*(j:ℝ),?_,?_,?_⟩
 · have H0:=x2l N j (mem_sdiff.mp hj).1
   rw [abs_mul,abs_of_pos hδ,hσ]
   exact la0 H0 hδ.le
 · intro i hi
   exact (x2i refs p N δ θ j hj i hi).1
 · exact Hj
end x5
open Finset
open scoped BigOperators
namespace x5
noncomputable def qzt {I:Type*} (S:Finset I) (f:I→I→ℝ):ℝ:=
 (∑ i∈S,∑ j∈S,f i j)/2
theorem x1r {I:Type*} [DecidableEq I] (S:Finset I)
   (f:I→I→ℝ) (hd : ∀ i,f i i=0) (hs : ∀ i j,f i j=f j i)
   (i:I) (hi:i∉S) :
   qzt (insert i S) f=qzt S f+∑ j∈S,f i j:=by
 unfold qzt
 rw [sum_insert hi]
 simp_rw [sum_insert hi]
 rw [hd,zero_add,la5]
 have E:(∑ x∈S,f x i)=∑ x∈S,f i x:=la2 rfl fun j _=>hs _ _
 rw [E]
 ring
noncomputable def x4n {I:Type*} (S:Finset I) (c:I→ℝ)
   (F:I→I→ℝ→ℝ→ℝ) (e:I→ℝ):ℝ:=
 (∑ i∈S,c i*e i)+qzt S (fun i j=>F i j (e i) (e j))
theorem xcg {I:Type*} [DecidableEq I] (S:Finset I) (c:I→ℝ)
   (F:I→I→ℝ→ℝ→ℝ) (hd : ∀ i x,F i i x x=0)
   (hs : ∀ i j x y,F i j x y=F j i y x)
   (e:I→ℝ) (i:I) (hi:i∉S) (x:ℝ) :
   x4n (insert i S) c F (Function.update e i x)=
     x4n S c F e+c i*x+∑ j∈S,F i j x (e j):=by
 classical
 let e':=Function.update e i x
 have E0:e' i=x:=by simp [e']
 have E1 (j:I) (hj:j∈S):e' j=e j:=laa (show j≠i from fun h=>hi (h ▸ hj)) _ _
 have HE:qzt S (fun i j=>F i j (e' i) (e' j))=qzt S (fun i j=>F i j (e i) (e j)):=by
   unfold qzt
   congr 1
   apply la2 rfl
   intro a ha
   apply la2 rfl
   intro b hb
   change F a b (e' a) (e' b)=F a b (e a) (e b)
   rw [E1 a ha,E1 b hb]
 have HL:(∑ j∈S,c j*e' j)=∑ j∈S,c j*e j:=by
   apply la2 rfl
   intro j hj
   rw [E1 j hj]
 have HP:(∑ j∈S,F i j (e' i) (e' j))=∑ j∈S,F i j x (e j):=by
   apply la2 rfl
   intro j hj
   rw [E0,E1 j hj]
 change x4n (insert i S) c F e' =_
 unfold x4n
 rw [sum_insert hi,E0,HL,
     x1r S (fun i j=>F i j (e' i) (e' j)) (fun i=>hd i _) (fun i j=>hs i j _ _) i hi,HE,HP]
 ring
theorem x7s {I:Type*} [Fintype I] [DecidableEq I]
   (base:Finset I) (c:I→ℝ) (F:I→I→ℝ→ℝ→ℝ) (w:I→I→ℝ)
   (hd : ∀ i x,F i i x x=0) (hs : ∀ i j x y,F i j x y=F j i y x)
   (wd : ∀ i,w i i=0) (ws : ∀ i j,w i j=w j i)
   (P:Finset I→(I→ℝ)→Prop)
   (h0:P base (fun _=>0))
   (hcost0:x4n base c F (fun _=>0)≤8*qzt base w)
   (hstep : ∀ S:Finset I,∀ e:I→ℝ,P S e→∀ i,i∉S→
     ∃ x:ℝ,P (insert i S) (Function.update e i x) ∧
       c i*x+(∑ j∈S,F i j x (e j))≤8*(∑ j∈S,w i j)) :
   ∃ e:I→ℝ,P univ e ∧ x4n univ c F e≤8*qzt univ w:=by
 classical
 have H (T:Finset I) (hT:Disjoint T base) :
     ∃ e:I→ℝ,P (base∪T) e ∧ x4n (base∪T) c F e≤8*qzt (base∪T) w:=by
   induction T using Finset.induction_on with
   | empty=> exact ⟨fun _=>0,by simpa using h0,by simpa using hcost0⟩
   | insert i T hi ih=>
     have hTb:Disjoint T base:=hT.mono_left (subset_insert _ _)
     obtain ⟨e,he,hC⟩:=ih hTb
     have hib:i∉base:=by
       intro hb
       exact (Finset.disjoint_left.mp hT) (mem_insert_self _ _) hb
     have hS:i∉base∪T:=by simp [hib,hi]
     obtain ⟨x,hP,hstepC⟩:=hstep (base∪T) e he i hS
     have E:base∪insert i T=insert i (base∪T):=by ext j; simp [or_comm,or_left_comm]
     rw [E]
     refine ⟨Function.update e i x,hP,?_⟩
     rw [xcg (base∪T) c F hd hs e i hS x,x1r (base∪T) w wd ws i hS]
     linarith only [hC,hstepC]
 have Hd:Disjoint ((univ:Finset I) \ base) base:=Finset.disjoint_left.mpr (fun x hx hb=>(mem_sdiff.mp hx).2 hb)
 obtain ⟨e,he,hC⟩:=H ((univ:Finset I) \ base) Hd
 have E:base∪((univ:Finset I) \ base)=(Finset.univ:Finset I):=by ext i; simp
 rw [E] at he hC
 exact ⟨e,he,hC⟩
end x5
namespace x5
open Finset
open scoped BigOperators
theorem xc5 {σ d:ℝ} (hσ:0<σ) (hσπ:4*σ≤Real.pi)
   (hd:σ≤d) (hdπ:d≤Real.pi):x2.z8 σ d=x2.ell d:=by
 have H:x2.zg σ d=d:=by
   unfold x2.zg
   rw [min_eq_right (by linarith),max_eq_right hd]
 rw [x2.z8,H,sub_self,mul_zero,add_zero]
theorem xa5 {I:Type*} [Fintype I] [DecidableEq I]
   (marked:Finset I) (t c:I→ℝ) (N:ℕ) (σ δ:ℝ)
   (hN:4≤N) (hδ:0<δ) (hs:2*(N:ℝ)*δ≤Real.pi)
   (hσ:σ=δ*(N:ℝ)) (hσ4:4*σ≤Real.pi) (hR:2*Fintype.card I≤N)
   (hbase : ∀ i j,i∉marked→ j∉marked→i≠j→σ≤x1.cd (t i) (t j)) :
   ∃ e:I→ℝ,(∀ i,|e i|≤σ) ∧ (∀ i,i∉marked→e i=0) ∧
     (∀ i j,i≠j→0<x1.cd (t i+e i) (t j+e j)) ∧
     (∑ i,c i*e i)+
       (∑ i:I,∑ j:I,if i≠j ∧ x1.cd (t i) (t j)≤4*σ then
         x2.ell (x1.cd (t i+e i) (t j+e j))-x2.z8 σ (x1.cd (t i) (t j)) else 0)/2
       ≤8*((∑ i:I,∑ j:I,if i≠j ∧ x1.cd (t i) (t j)≤4*σ then (1:ℝ) else 0)/2):=by
 classical
 have hσ0:0<σ:=by
   rw [hσ]
   have hN0:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
   positivity
 let base:Finset I:=univ \ marked
 let near:I→I→Prop:=fun i j=>i≠j ∧ x1.cd (t i) (t j)≤4*σ
 let F:I→I→ℝ→ℝ→ℝ:=fun i j x y=>if near i j then x2.ell
   (x1.cd (t i+x) (t j+y))-x2.z8 σ (x1.cd (t i) (t j)) else 0
 let w:I→I→ℝ:=fun i j=>if near i j then 1 else 0
 have hd : ∀ i x,F i i x x=0:=by intro i x; simp [F,near]
 have wd : ∀ i,w i i=0:=by intro i; simp [w,near]
 have near_symm (i j:I):near i j ↔ near j i:=by
   unfold near
   rw [x1.x1v (t i) (t j)]
   exact and_congr_left' ne_comm
 have hf : ∀ i j x y,F i j x y=F j i y x:=by
   intro i j x y
   unfold F
   by_cases H:near i j
   · rw [if_pos H,if_pos ((near_symm i j).mp H),x1.x1v (t i+x) (t j+y),x1.x1v (t i) (t j)]
   · rw [if_neg H,if_neg (fun h=>H ((near_symm i j).mpr h))]
 have hw : ∀ i j,w i j=w j i:=by
   intro i j
   unfold w
   by_cases H:near i j
   · rw [if_pos H,if_pos ((near_symm i j).mp H)]
   · rw [if_neg H,if_neg (fun h=>H ((near_symm i j).mpr h))]
 let P:Finset I→(I→ℝ)→Prop:=fun S e=>base⊆S ∧
   (∀ i,|e i|≤σ) ∧ (∀ i,i∉marked→e i=0) ∧
   (∀ i∈S,∀ j∈S,i≠j→0<x1.cd (t i+e i) (t j+e j))
 have hP0:P base (fun _=>0):=by
   refine ⟨subset_rfl,fun _=>by simpa using hσ0.le,fun _ _=>rfl,?_⟩
   intro i hi j hj hij
   have H:=hbase i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 hij
   simpa using hσ0.trans_le H
 have hcost0:x4n base c F (fun _=>0)≤8*qzt base w:=by
   have E (i j:I) (hi:i∈base) (hj:j∈base):F i j 0 0=0:=by
     unfold F
     split_ifs with h
     · have hb:=hbase i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 h.1
       rw [add_zero,add_zero,xc5 hσ0 hσ4 hb (x1.x63 _ _),sub_self]
     · rfl
   have H:qzt base (fun i j=>F i j 0 0)=0:=by
     unfold qzt
     have E0:(∑ i∈base,∑ j∈base,F i j 0 0)=0:=by
       apply sum_eq_zero
       intro i hi
       exact sum_eq_zero fun j hj=>E i j hi hj
     rw [E0,zero_div]
   unfold x4n
   simp only [mul_zero,sum_const_zero,H,zero_add]
   unfold qzt
   exact mul_nonneg (by norm_num) (div_nonneg (sum_nonneg fun i hi=>sum_nonneg fun j hj=>by unfold w;split_ifs<;> norm_num) (by norm_num))
 have hstep (S:Finset I) (e:I→ℝ) (he:P S e) (i:I) (hi:i∉S) :
     ∃ x:ℝ,P (insert i S) (Function.update e i x) ∧
       c i*x+(∑ j∈S,F i j x (e j))≤8*(∑ j∈S,w i j):=by
   have him:i∈marked:=by
     by_contra H
     exact hi (he.1 (mem_sdiff.mpr ⟨mem_univ _,H⟩))
   let J:=S.filter (near i)
   have hJ:J⊆S:=filter_subset _ _
   have hJR:2*S.card≤N:=le_trans (Nat.mul_le_mul_left 2 (card_le_univ S)) hR
   obtain ⟨x,hx,havoid,hcost⟩:=x7l S J hJ (fun j=>t j+e j)
     (fun j=>x1.cd (t i) (t j)) N δ (t i) σ (c i) hN hδ hs hσ hσ4 hJR
     (fun j hj=>⟨x1.xez _ _,(mem_filter.mp hj).2.2⟩)
   let e':=Function.update e i x
   have E0:e' i=x:=by simp [e']
   have E1 (j:I) (hj:j∈S):e' j=e j:=laa (show j≠i from fun h=>hi (h▸hj)) _ _
   refine ⟨x,?_,?_⟩
   · refine ⟨he.1.trans (subset_insert _ _),?_,?_,?_⟩
     · intro j
       by_cases H:j=i
       · subst j; change |e' i|≤σ; rw [E0]; exact hx
       · rw [laa H];exact he.2.1 _
     · intro j hj
       have H:j≠i:=fun h=>hj (h ▸ him)
       rw [laa H]
       exact he.2.2.1 j hj
     · intro a ha b hb hab
       change 0<x1.cd (t a+e' a) (t b+e' b)
       rcases mem_insert.mp ha with Ha|Ha
       · rcases mem_insert.mp hb with Hb|Hb
         · exact False.elim (hab (Ha.trans Hb.symm))
         · rw [Ha,E0,E1 _ Hb]
           exact (show 0<δ/4 by positivity).trans (havoid _ Hb)
       · rcases mem_insert.mp hb with Hb|Hb
         · rw [Hb,E1 _ Ha,E0,x1.x1v]
           exact (show 0<δ/4 by positivity).trans (havoid _ Ha)
         · rw [E1 _ Ha,E1 _ Hb]
           exact he.2.2.2 _ Ha _ Hb hab
   · have EF:(∑ j∈S,F i j x (e j))=∑ j∈J,(x2.ell
         (x1.cd (t i+x) (t j+e j))-x2.z8 σ (x1.cd (t i) (t j))):=by
       symm; exact sum_filter ..
     have EW:(∑ j∈S,w i j)=(J.card:ℝ):=by
       unfold w
       rw [← sum_filter,la9,la4,mul_one]
     rw [EF,EW]
     exact hcost
 obtain ⟨e,he,hC⟩:=x7s base c F w hd hf wd hw P hP0 hcost0 hstep
 refine ⟨e,he.2.1,he.2.2.1,fun i j hij=>he.2.2.2 i (mem_univ _) j (mem_univ _) hij,?_⟩
 exact hC
end x5
end
section
open Finset Matrix
open scoped BigOperators ComplexConjugate
open Real Set
namespace x2
noncomputable def A (t:ℝ):ℝ:=1/(4*Real.sin (t/2)^2)
theorem x4r (t:ℝ) :
   HasDerivAt (fun x:ℝ=> Real.sin (x/2)) (Real.cos (t/2)/2) t:=by
 simpa [Function.comp_def,div_eq_mul_inv] using (Real.hasDerivAt_sin (t/2)).comp t ((hasDerivAt_id t).div_const 2)
theorem xa9 (t:ℝ) :
   HasDerivAt (fun x:ℝ=> Real.cos (x/2)) (-Real.sin (t/2)/2) t:=by
 simpa [Function.comp_def,div_eq_mul_inv] using (Real.hasDerivAt_cos (t/2)).comp t ((hasDerivAt_id t).div_const 2)
theorem qzq {t:ℝ} (ht:t ∈ Ioo (0:ℝ) (2*Real.pi)) :
   HasDerivAt ell (ell1 t) t:=by
 have hp:=qzd ht
 have H:=((x4r t).const_mul 2).log (by positivity)
 unfold ell
 refine H.neg.congr_deriv ?_
 unfold ell1
 ring
theorem x41 {t:ℝ} (ht:t ∈ Ioo (0:ℝ) (2*Real.pi)) :
   HasDerivAt ell1 (A t) t:=by
 have hp:=qzd ht
 have H:=(xa9 t).neg.div ((x4r t).const_mul 2) (by positivity)
 unfold ell1
 refine H.congr_deriv ?_
 unfold A
 simp only [Pi.neg_apply,Pi.pow_apply]
 field_simp [hp.ne']
 nlinarith [Real.sin_sq_add_cos_sq (t/2)]
theorem x15 {S:Set ℝ} {f:ℝ → ℝ} {x y d:ℝ}
   (hc:ConvexOn ℝ S f) (hx:x ∈ S) (hy:y ∈ S) (hd:HasDerivAt f d x) :
   0≤ f y-f x-d*(y-x):=by
 rcases lt_trichotomy x y with h|h|h
 · have H:=hc.le_slope_of_hasDerivAt hx hy h hd
   rw [slope_def_field] at H
   have H':=(le_div_iff₀ (sub_pos.mpr h)).mp H
   linarith
 · subst y
   simp
 · have H:=hc.slope_le_of_hasDerivAt hy hx h hd
   rw [slope_def_field] at H
   have H':=(div_le_iff₀ (sub_pos.mpr h)).mp H
   linarith
end x2
namespace x2
open Real Set
theorem xey (a b C t u:ℝ) (ha:0<a) (hb:b<2*Real.pi)
   (ht:t∈Icc a b) (hu:t+u∈Icc a b) (hC : ∀ x∈Icc a b,A x≤C) :
   ell (t+u)-ell t-ell1 t*u≤C/2*u^2:=by
 let f:ℝ→ℝ:=fun x=>C/2*x^2-ell x
 let f' : ℝ→ℝ:=fun x=>C*x-ell1 x
 have dom (x:ℝ) (hx:x∈Icc a b):x∈Ioo 0 (2*Real.pi):=
   ⟨lt_of_lt_of_le ha hx.1,lt_of_le_of_lt hx.2 hb⟩
 have hd1 (x:ℝ) (hx:x∈Icc a b):HasDerivAt f (f' x) x:=by
   have H:=(((hasDerivAt_id x).pow 2).const_mul (C/2)).sub (qzq (dom x hx))
   refine H.congr_deriv ?_
   unfold f'
   simp [id_eq]
   ring
 have hd2 (x:ℝ) (hx:x∈Icc a b):HasDerivAt f' (C-A x) x:=by
   change HasDerivAt ((fun y:ℝ=>C*y)-ell1) (C-A x) x
   simpa only [id_eq,mul_one] using (((hasDerivAt_id x).const_mul C).sub (x41 (dom x hx)))
 have hc:ConvexOn ℝ (Icc a b) f:=by
   apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
   · exact fun x hx=>(hd1 x hx).continuousAt.continuousWithinAt
   · intro x hx
     rw [interior_Icc] at hx
     exact (hd1 x ⟨hx.1.le,hx.2.le⟩).differentiableAt.differentiableWithinAt
   · intro x hx
     rw [interior_Icc] at hx
     have ev:deriv f=ᶠ[nhds x] f':=by
       filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
       exact (hd1 y ⟨hy.1.le,hy.2.le⟩).deriv
     exact ((hd2 x ⟨hx.1.le,hx.2.le⟩).congr_of_eventuallyEq ev).differentiableAt.differentiableWithinAt
   · intro x hx
     rw [interior_Icc] at hx
     have ev:deriv f=ᶠ[nhds x] f':=by
       filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
       exact (hd1 y ⟨hy.1.le,hy.2.le⟩).deriv
     change 0≤deriv (deriv f) x
     rw [((hd2 x ⟨hx.1.le,hx.2.le⟩).congr_of_eventuallyEq ev).deriv]
     exact sub_nonneg.mpr (hC x ⟨hx.1.le,hx.2.le⟩)
 have H:=x15 hc ht hu (hd1 t ht)
 unfold f f' at H
 nlinarith only [H]
theorem x51 (σ d t u:ℝ) (hσ:0<σ) (hd:4*σ≤d)
   (hdt:d≤t) (hdtr:t≤2*Real.pi-d) (hu : |u|≤2*σ) :
   ell (t+u)-ell t-ell1 t*u≤20*σ^2/d^2:=by
 have hd0:0<d:=by linarith
 have H:=abs_le.mp hu
 let a:=t-2*σ
 let b:=t+2*σ
 have ha:0<a:=by dsimp [a]; linarith
 have hb:b<2*Real.pi:=by dsimp [b]; linarith
 have hC (x:ℝ) (hx:x∈Icc a b):A x≤10/d^2:=by
   have x0:x∈Ioo 0 (2*Real.pi):=⟨lt_of_lt_of_le ha hx.1,lt_of_le_of_lt hx.2 hb⟩
   have xl:d/2≤x:=by dsimp [a] at hx; linarith [hx.1]
   have xu:x≤2*Real.pi-d/2:=by dsimp [b] at hx; linarith [hx.2]
   have Hsin:d/(2*Real.pi)≤Real.sin (x/2):=by
     by_cases h:x≤Real.pi
     · have Hd:=x2u x0.1.le h
       have He:=la7 xl Real.pi_pos.le
       rw [show d/2/Real.pi=d/(2*Real.pi) by ring] at He
       exact He.trans Hd
     · have HH:=x2u (show 0≤2*Real.pi-x by linarith [x0.2]) (by linarith)
       rw [show (2*Real.pi-x)/2=Real.pi-x/2 by ring,Real.sin_pi_sub] at HH
       have He:=la7 (show d/2≤2*Real.pi-x by linarith) Real.pi_pos.le
       rw [show d/2/Real.pi=d/(2*Real.pi) by ring] at He
       exact He.trans HH
   have hs:=qzd x0
   unfold A
   apply (div_le_div_iff₀ (show 0<4*Real.sin (x/2)^2 by positivity) (show 0<d^2 by positivity)).mpr
   have Hsin':=(div_le_iff₀ (show 0<2*Real.pi by positivity)).mp Hsin
   have Hsq:=pow_le_pow_left₀ hd0.le Hsin' 2
   have Hπ:=pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
   have Hπ' : Real.pi^2≤10:=by nlinarith only [Hπ]
   have Hprod:=la0 Hπ' (show 0≤4*Real.sin (x/2)^2 by positivity)
   nlinarith only [Hsq,Hprod]
 have T:=xey a b (10/d^2) t u ha hb (by dsimp [a,b];constructor<;> linarith)
   (by dsimp [a,b];constructor<;> linarith [H.1,H.2]) hC
 have Hsq:=pow_le_pow_left₀ (abs_nonneg _) hu 2
 rw [sq_abs] at Hsq
 have HH:=la0 Hsq (show 0≤10/d^2/2 by positivity)
 rw [show 10/d^2/2*(2*σ)^2=20*σ^2/d^2 by ring] at HH
 exact T.trans HH
end x2
namespace x1
open Real
noncomputable def zk (t u:ℝ):ℝ:=min |t-u| (2*Real.pi-|t-u|)
theorem zq {t u:ℝ} (h : |t-u|≤2*Real.pi) :
   cd t u=zk t u:=by
 unfold zk
 rcases le_total |t-u| Real.pi with hu|hu
 · rw [xde hu,min_eq_left (by linarith)]
 · rw [min_eq_right (by linarith)]
   rcases le_total 0 (t-u) with hp|hn
   · rw [abs_of_nonneg hp] at h hu ⊢
     have E:(((t-u-2*Real.pi:ℝ):qC))=((t-u:ℝ):qC):=by
       simpa [sub_add_cancel] using (AddCircle.coe_add_period (2*Real.pi) (t-u-2*Real.pi)).symm
     have H : |t-u-2*Real.pi|≤Real.pi:=by rw [abs_of_nonpos (by linarith)]; linarith
     have HN:=(AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity)).mpr
       (show |t-u-2*Real.pi|≤|2*Real.pi|/2 by rw [abs_of_pos (show 0<(2:ℝ)*Real.pi by positivity)]; linarith)
     unfold cd
     rw [← E,HN,abs_of_nonpos (by linarith)]
     ring
   · rw [x1v]
     rw [abs_of_nonpos hn] at h hu ⊢
     have E:(((u-t-2*Real.pi:ℝ):qC))=((u-t:ℝ):qC):=by
       simpa [sub_add_cancel] using (AddCircle.coe_add_period (2*Real.pi) (u-t-2*Real.pi)).symm
     have H : |u-t-2*Real.pi|≤Real.pi:=by rw [abs_of_nonpos (by linarith)]; linarith
     have HN:=(AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity)).mpr
       (show |u-t-2*Real.pi|≤|2*Real.pi|/2 by rw [abs_of_pos (show 0<(2:ℝ)*Real.pi by positivity)]; linarith)
     unfold cd
     rw [← E,HN,abs_of_nonpos (by linarith)]
     ring
end x1
namespace x2
open Real Set
theorem xc9 (t:ℝ):ell (2*Real.pi-t)=ell t:=by
 unfold ell
 rw [show (2*Real.pi-t)/2=Real.pi-t/2 by ring,Real.sin_pi_sub]
theorem xdj (t:ℝ):ell1 (2*Real.pi-t)= -ell1 t:=by
 unfold ell1
 rw [show (2*Real.pi-t)/2=Real.pi-t/2 by ring,Real.sin_pi_sub,Real.cos_pi_sub]
 ring
theorem xbo {σ:ℝ} (hσπ:σ≤Real.pi) (t:ℝ) :
   zg σ (2*Real.pi-t)=2*Real.pi-zg σ t:=by
 unfold zg
 rcases le_total t σ with h|h
 · have E1:max σ (min (2*Real.pi-σ) t)=σ:=max_eq_left ((min_le_right _ _).trans h)
   have E2:min (2*Real.pi-σ) (2*Real.pi-t)=2*Real.pi-σ:=min_eq_left (by linarith)
   rw [E1,E2,max_eq_right (by linarith)]
 · rcases le_total (2*Real.pi-σ) t with h'|h'
   · have E1:max σ (min (2*Real.pi-σ) t)=2*Real.pi-σ:=by
       rw [min_eq_left h',max_eq_right (by linarith)]
     have E2:max σ (min (2*Real.pi-σ) (2*Real.pi-t))=σ:=
       max_eq_left ((min_le_right _ _).trans (by linarith))
     rw [E1,E2]
     ring
   · have E1:max σ (min (2*Real.pi-σ) t)=t:=by rw [min_eq_right h',max_eq_right h]
     have E2:max σ (min (2*Real.pi-σ) (2*Real.pi-t))=2*Real.pi-t:=by
       rw [min_eq_right (by linarith),max_eq_right (by linarith)]
     rw [E1,E2]
theorem x71 {σ:ℝ} (hσπ:σ≤Real.pi) (t:ℝ) :
   z8 σ (2*Real.pi-t)=z8 σ t:=by
 unfold z8
 rw [xbo hσπ,xc9,xdj]
 ring
end x2
namespace x5
open Finset
open scoped BigOperators
theorem x7b {x y:ℝ} (h:0≤y-x) (h' : y-x≤2*Real.pi) :
   x1.cd x y=min (y-x) (2*Real.pi-(y-x)):=by
 rw [x1.zq (abs_le.mpr ⟨by linarith,by linarith⟩)]
 unfold x1.zk
 rw [abs_of_nonpos (by linarith:x-y≤0)]
 congr 1<;> ring
theorem xc8 (d:ℝ) :
   x2.ell (min d (2*Real.pi-d))=x2.ell d:=by
 rcases le_total d (2*Real.pi-d) with h|h
 · rw [min_eq_left h]
 · rw [min_eq_right h,x2.xc9]
theorem x8b (σ d:ℝ) (hσπ:σ≤Real.pi) :
   x2.z8 σ (min d (2*Real.pi-d))=x2.z8 σ d:=by
 rcases le_total d (2*Real.pi-d) with h|h
 · rw [min_eq_left h]
 · rw [min_eq_right h,x2.x71 hσπ]
theorem xcu (x y e f σ:ℝ) (hxy:0≤y-x) (hxy' : y-x≤2*Real.pi)
   (hσ:0<σ) (he : |e|≤σ) (hf : |f|≤σ)
   (hd:4*σ≤x1.cd x y) :
   x2.ell (x1.cd (x+e) (y+f))-x2.z8 σ (x1.cd x y)≤
     x2.ell1 (y-x)*(f-e)+20*σ^2/(x1.cd x y)^2:=by
 let d:=x1.cd x y
 have E:d=min (y-x) (2*Real.pi-(y-x)):=x7b hxy hxy'
 have H1:d≤y-x:=E ▸ min_le_left _ _
 have H2:d≤2*Real.pi-(y-x):=E ▸ min_le_right _ _
 have Hσ:σ≤Real.pi:=by linarith [x1.x63 x y]
 have C:x2.zg σ (y-x)=y-x:=by
   unfold x2.zg
   rw [min_eq_right (by linarith),max_eq_right (by linarith)]
 have HC:x2.z8 σ d=x2.ell (y-x):=by
   rw [E,x8b σ _ Hσ,x2.z8,C,sub_self,mul_zero,add_zero]
 have Eu : |f-e|≤2*σ:=by
   calc
     |f-e|≤|f|+|e|:=abs_sub _ _
     _≤_:=by linarith
 have hzu:(y+f)-(x+e)=y-x+(f-e):=by ring
 have Hd0:0≤(y+f)-(x+e):=by rw [hzu]; linarith [(abs_le.mp Eu).1]
 have Hd2:(y+f)-(x+e)≤2*Real.pi:=by rw [hzu]; linarith [(abs_le.mp Eu).2]
 rw [x7b Hd0 Hd2,xc8,hzu]
 change x2.ell (y-x+(f-e))-x2.z8 σ d≤_
 rw [HC]
 have T:=x2.x51 σ d (y-x) (f-e) hσ hd H1 (by linarith) Eu
 linarith only [T]
end x5
namespace x5
open Finset
open scoped BigOperators
noncomputable def x1w {I:Type*} [DecidableEq I] (t e:I→ℝ) (σ:ℝ) (i j:I):ℝ:=
 if i=j then 0 else x2.ell (x1.cd (t i+e i) (t j+e j))-x2.z8 σ (x1.cd (t i) (t j))
noncomputable def x3m {I:Type*} [DecidableEq I] (t e:I→ℝ) (σ:ℝ) (i j:I):ℝ:=
 if i≠j ∧ x1.cd (t i) (t j)≤4*σ then
   x2.ell (x1.cd (t i+e i) (t j+e j))-x2.z8 σ (x1.cd (t i) (t j)) else 0
noncomputable def xcx {I:Type*} (t:I→ℝ) (σ:ℝ) (i j:I):ℝ:=
 if 4*σ<x1.cd (t i) (t j) then σ^2/(x1.cd (t i) (t j))^2 else 0
noncomputable def x3l {I:Type*} (t:I→ℝ) (σ:ℝ) (i j:I):ℝ:=
 if 4*σ<x1.cd (t i) (t j) then
   if t i< t j then x2.ell1 (t j-t i) else if t j< t i then -x2.ell1 (t i-t j) else 0 else 0
theorem xbi {I:Type*} (t:I→ℝ) (σ:ℝ) (i j:I) :
   x3l t σ i j= -x3l t σ j i:=by
 unfold x3l
 by_cases H:4*σ<x1.cd (t i) (t j)
 · have H' : 4*σ<x1.cd (t j) (t i):=by rwa [x1.x1v]
   rw [if_pos H,if_pos H']
   rcases lt_trichotomy (t i) (t j) with hij|hij|hij
   · simp [hij,not_lt.mpr hij.le]
   · simp [hij]
   · simp [hij,not_lt.mpr hij.le]
 · have H' : ¬4*σ<x1.cd (t j) (t i):=by rwa [x1.x1v]
   simp [H,H']
theorem xdb {I:Type*} (t:I→ℝ) (σ:ℝ) (i j:I) :
   xcx t σ i j=xcx t σ j i:=by
 unfold xcx
 simp only [x1.x1v (t i) (t j)]
theorem xd0 {I:Type*} [DecidableEq I] (t e:I→ℝ) (σ:ℝ) (i j:I) :
   x1w t e σ i j=x1w t e σ j i:=by
 by_cases H:i=j
 · subst j;rfl
 · simp [x1w,H,Ne.symm H,x1.x1v (t i) (t j),x1.x1v (t i+e i) (t j+e j)]
theorem xef {I:Type*} [DecidableEq I] (t e:I→ℝ) (σ:ℝ) (i j:I) :
   x3m t e σ i j=x3m t e σ j i:=by
 by_cases H:i=j
 · subst j;simp [x3m]
 · simp [x3m,H,Ne.symm H,x1.x1v (t i) (t j),x1.x1v (t i+e i) (t j+e j)]
theorem xa6 {I:Type*} [DecidableEq I] (marked:Finset I) (t e:I→ℝ)
   (htR : ∀ i,t i∈Set.Icc (0:ℝ) (2*Real.pi))
   (σ:ℝ) (hσ:0<σ) (hσ4:4*σ≤Real.pi) (he : ∀ i,|e i|≤σ)
   (he0 : ∀ i,i∉marked→e i=0) (i j:I) :
   x1w t e σ i j≤x3m t e σ i j+x3l t σ i j*(e j-e i)+
     20*(((if i∈marked then (1:ℝ) else 0)+(if j∈marked then 1 else 0))*xcx t σ i j):=by
 classical
 have H (a b:I) (hab:t a< t b) :
     x1w t e σ a b≤x3m t e σ a b+x3l t σ a b*(e b-e a)+
     20*(((if a∈marked then (1:ℝ) else 0)+(if b∈marked then 1 else 0))*xcx t σ a b):=by
   have habne:a≠b:=fun e=>hab.ne (congrArg t e)
   by_cases Hfar:4*σ<x1.cd (t a) (t b)
   · have Hnear : ¬x1.cd (t a) (t b)≤4*σ:=not_le.mpr Hfar
     have Hd:σ≤x1.cd (t a) (t b):=by linarith
     have hc:x2.z8 σ (x1.cd (t a) (t b))=x2.ell (x1.cd (t a) (t b)):=by
       have E:x2.zg σ (x1.cd (t a) (t b))=x1.cd (t a) (t b):=by
         unfold x2.zg
         rw [min_eq_right (by linarith [x1.x63 (t a) (t b)]),max_eq_right Hd]
       rw [x2.z8,E,sub_self,mul_zero,add_zero]
     have T:=xcu (t a) (t b) (e a) (e b) σ (sub_nonneg.mpr hab.le)
       (by linarith [(htR a).1,(htR b).2]) hσ (he a) (he b) Hfar.le
     rw [mul_div_assoc] at T
     simp only [x1w,x3m,x3l,xcx,if_neg habne,if_pos Hfar,if_pos hab,if_neg (not_and_of_not_right _ Hnear),zero_add]
     have hr:0≤σ^2/(x1.cd (t a) (t b))^2:=by positivity
     by_cases Ha:a∈marked
     · simp only [if_pos Ha]
       by_cases Hb:b∈marked
       · simp only [if_pos Hb]
         linarith only [T,hr]
       · simp only [if_neg Hb,add_zero,one_mul]
         exact T
     · simp only [if_neg Ha,zero_add]
       by_cases Hb:b∈marked
       · simp only [if_pos Hb,one_mul]
         exact T
       · simp [Hb,he0 a Ha,he0 b Hb,hc]
   · have Hnear:x1.cd (t a) (t b)≤4*σ:=le_of_not_gt Hfar
     simp [x1w,x3m,x3l,xcx,habne,Hfar,Hnear]
 rcases lt_trichotomy (t i) (t j) with hij|hij|hij
 · exact H i j hij
 · have H0:x1.cd (t i) (t j)=0:=by rw [hij];simp [x1.cd]
   have Hnear:x1.cd (t i) (t j)≤4*σ:=by rw [H0];positivity
   have Hfar : ¬4*σ<x1.cd (t i) (t j):=by linarith
   by_cases H:i=j
   · subst j
     have Hf : ¬4*σ<x1.cd (t i) (t i):=by
       simp [x1.cd]
       linarith
     simp [x1w,x3m,x3l,xcx,Hf]
   · simp [x1w,x3m,x3l,xcx,H,Hnear,Hfar]
 · have T:=H j i hij
   rw [xd0 t e σ j i,xef t e σ j i,xbi t σ j i,
     xdb t σ j i,add_comm (if j∈marked then (1:ℝ) else 0)] at T
   rw [show -(x3l t σ i j)*(e i-e j)=x3l t σ i j*(e j-e i) by ring] at T
   exact T
end x5
end
section
open Finset Matrix
open scoped BigOperators ComplexConjugate
open Real Complex Finset
open scoped BigOperators ComplexConjugate
namespace x1
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
end x1
namespace x1
open Real Complex
open scoped ComplexConjugate
theorem x21 (t u:ℝ):cd t u≤|t-u|:=by
 rcases le_total |t-u| Real.pi with H|H
 · rw [xde H]
 · exact (x63 t u).trans H
end x1
namespace x5
open Real Finset
open scoped BigOperators
noncomputable def qz8 (N:ℕ):ℝ:=2*Real.pi/(N:ℝ)
noncomputable def qzb (N:ℕ) (i:Fin N):ℝ:=qz8 N*((i.val:ℝ)+1/2)
theorem xe5 {N:ℕ} (hN:0<N):0<qz8 N:=by unfold qz8; positivity
theorem xbf {N:ℕ} (hN:0<N):qz8 N*(N:ℝ)=2*Real.pi:=by
 unfold qz8
 have HN:(N:ℝ)≠0:=by positivity
 field_simp [HN]
theorem xe7 {N:ℕ} (hN:0<N) (i:Fin N) :
   qzb N i∈Set.Icc (0:ℝ) (2*Real.pi):=by
 have hw:=xe5 hN
 have hi:(i.val:ℝ)+1≤N:=by exact_mod_cast i.isLt
 have H:=la0 hi hw.le
 unfold qzb
 exact ⟨by positivity,by nlinarith only [H,xbf hN,hw]⟩
theorem x8j {N:ℕ} (hN:0<N) {t:ℝ} (ht:t∈Set.Ico (0:ℝ) (2*Real.pi)) :
   ∃ i:Fin N,|t-qzb N i|≤qz8 N/2:=by
 let w:=qz8 N
 let x:=t/w
 have hw:0<w:=xe5 hN
 have hx:0≤x:=div_nonneg ht.1 hw.le
 have hxN:x<(N:ℝ):=(div_lt_iff₀ hw).mpr (by rw [mul_comm,xbf hN];exact ht.2)
 let a:=⌊x⌋₊
 have haN:a<N:=(Nat.floor_lt hx).mpr hxN
 refine ⟨⟨a,haN⟩,?_⟩
 have H1:(a:ℝ)≤x:=Nat.floor_le hx
 have H2:x<(a:ℝ)+1:=Nat.lt_floor_add_one x
 have E:w*x=t:=by dsimp [x]; field_simp [hw.ne']
 have G1:=la0 H1 hw.le
 have G2:=mul_lt_mul_of_pos_left H2 hw
 rw [E] at G1 G2
 change |t-w*((a:ℝ)+1/2)|≤w/2
 exact abs_le.mpr ⟨by nlinarith only [G1],by nlinarith only [G2]⟩
theorem x6e {N:ℕ} [NeZero N] (hN:0<N) (i s:Fin N) :
   x1.cd (qzb N i) (qzb N (i+s))=
     qz8 N*min (s.val:ℝ) ((N:ℝ)-s.val):=by
 let w:=qz8 N
 have hw:0<w:=xe5 hN
 have hwN:w*(N:ℝ)=2*Real.pi:=xbf hN
 have hi:=xe7 hN i
 have hj:=xe7 hN (i+s)
 have Hab : |qzb N i-qzb N (i+s)|≤2*Real.pi:=
   abs_le.mpr ⟨by linarith [hi.1,hj.2],by linarith [hi.2,hj.1]⟩
 rw [x1.zq Hab]
 unfold x1.zk qzb
 change min |w*((i.val:ℝ)+1/2)-w*(((i+s).val:ℝ)+1/2)|
     (2*Real.pi-|w*((i.val:ℝ)+1/2)-w*(((i+s).val:ℝ)+1/2)|)=_
 rw [Fin.val_add_eq_ite]
 by_cases hs:N≤ i.val+s.val
 · rw [if_pos hs,Nat.cast_sub hs,Nat.cast_add]
   have E' : w*((i.val:ℝ)+1/2)-w*((i.val:ℝ)+s.val-N+1/2)=w*((N:ℝ)-s.val):=by ring
   rw [E',abs_of_nonneg (mul_nonneg hw.le (sub_nonneg.mpr (by exact_mod_cast s.isLt.le))),← hwN]
   have E2:w*(N:ℝ)-w*((N:ℝ)-s.val)=w*(s.val:ℝ):=by ring
   rw [E2]
   rcases le_total (s.val:ℝ) ((N:ℝ)-s.val) with H|H
   · rw [min_eq_right (la0 H hw.le),min_eq_left H]
   · rw [min_eq_left (la0 H hw.le),min_eq_right H]
 · rw [if_neg hs,Nat.cast_add]
   have E:w*((i.val:ℝ)+1/2)-w*((i.val:ℝ)+s.val+1/2)=-(w*(s.val:ℝ)):=by ring
   rw [E,abs_neg,abs_of_nonneg (by positivity),← hwN]
   have E2:w*(N:ℝ)-w*(s.val:ℝ)=w*((N:ℝ)-s.val):=by ring
   rw [E2]
   rcases le_total (s.val:ℝ) ((N:ℝ)-s.val) with H|H
   · rw [min_eq_left (la0 H hw.le),min_eq_left H]
   · rw [min_eq_right (la0 H hw.le),min_eq_right H]
theorem xa7 {N:ℕ} [NeZero N] (hN:0<N) (i s:Fin N)
   (t u:ℝ) (ht : |t-qzb N i|≤qz8 N/2)
   (hu : |u-qzb N (i+s)|≤qz8 N/2) :
   qz8 N*(min (s.val:ℝ) ((N:ℝ)-s.val)-1)≤x1.cd t u:=by
 have H1:=x1.x22 (qzb N i) t (qzb N (i+s))
 have H2:=x1.x22 t u (qzb N (i+s))
 have H3:=x1.x21 t (qzb N i)
 have H4:=x1.x21 u (qzb N (i+s))
 have H3' : x1.cd (qzb N i) t≤qz8 N/2:=by
   rw [x1.x1v];exact H3.trans ht
 rw [x6e hN] at H1
 have H4':=H4.trans hu
 nlinarith only [H1,H2,H3',H4']
end x5
open Finset
open scoped BigOperators
namespace x5
theorem x8v (m:ℕ) :
   (∑ j∈range (m+1),(1:ℝ)/((j+1:ℕ):ℝ)^2)≤2-1/((m+1:ℕ):ℝ):=by
 induction m with
 | zero=> norm_num
 | succ m ih=>
   rw [sum_range_succ]
   have hn:(0:ℝ)<(m:ℝ)+1:=by positivity
   have H:(1:ℝ)/((m:ℝ)+2)^2≤1/((m:ℝ)+1)-1/((m:ℝ)+2):=by
     have hbase:(1:ℝ)/((m:ℝ)+1) - 1/((m:ℝ)+2)=1/(((m:ℝ)+1)*((m:ℝ)+2)):=by
       field_simp [hn.ne',show (m:ℝ)+2≠0 by positivity]
       <;> ring
     rw [hbase]
     apply one_div_le_one_div_of_le
     · positivity
     · nlinarith only [show 0≤(m:ℝ) by positivity]
   push_cast at ih ⊢
   rw [show (m:ℝ)+1+1=(m:ℝ)+2 by ring]
   linarith only [ih,H]
theorem xai (m:ℕ):(∑ j∈range m,(1:ℝ)/((j+1:ℕ):ℝ)^2)≤2:=by
 cases m with
 | zero=> norm_num
 | succ m=>
   have H:=x8v m
   exact H.trans (sub_le_self _ (by positivity))
noncomputable def qzo (s:ℕ):ℝ:=if s≤1 then 1 else 1/((s-1:ℕ):ℝ)^2
noncomputable def x1a (N s:ℕ):ℝ:=
   if s=0 then 1 else qzo s+qzo (N-s)
theorem xe3 (m:ℕ):(∑ j∈range m,qzo (j+1))≤3:=by
 cases m with
 | zero=> norm_num
 | succ m=>
   rw [sum_range_succ']
   have E:(∑ j∈range m,qzo (j+1+1))=∑ j∈range m,(1:ℝ)/((j+1:ℕ):ℝ)^2:=by
     apply la2 rfl
     intro j hj
     unfold qzo
     rw [if_neg (by omega),show j+1+1-1=j+1 by omega]
   rw [E]
   have H:=xai m
   rw [show qzo 1=1 by norm_num [qzo]]
   linarith only [H]
theorem x2m (s:ℕ):0≤qzo s:=by unfold qzo; split_ifs<;> positivity
theorem x35 (N s:ℕ):0≤x1a N s:=by
 unfold x1a
 split_ifs
 · norm_num
 · exact add_nonneg (x2m _) (x2m _)
theorem xcy (N:ℕ) (hN:0<N) :
   (∑ s∈range N,x1a N s)≤7:=by
 obtain ⟨m,rfl⟩ : ∃ m,N=m+1:=⟨N-1,by omega⟩
 rw [sum_range_succ']
 have E:(∑ j∈range m,x1a (m+1) (j+1))=
     (∑ j∈range m,qzo (j+1))+(∑ j∈range m,qzo (m-j)):=by
   rw [← la5]
   apply la2 rfl
   intro j hj
   unfold x1a
   rw [if_neg (by omega)]
   have H:=mem_range.mp hj
   rw [show m+1-(j+1)=m-j by omega]
 have F:(∑ j∈range m,qzo (m-j))=∑ j∈range m,qzo (j+1):=by
   calc
     _= ∑ j∈range m,qzo (m-1-j+1):=by
       apply la2 rfl
       intro j hj
       have h:=mem_range.mp hj
       rw [show m-j=m-1-j+1 by omega]
     _=_:=sum_range_reflect (fun j=>qzo (j+1)) m
 rw [E,F]
 rw [show x1a (m+1) 0=1 by simp [x1a]]
 linarith only [xe3 m]
theorem xbj (N:ℕ) (hN:0<N) :
   (∑ s:Fin N,x1a N s.val)≤7:=by
 rw [Fin.sum_univ_eq_sum_range]
 exact xcy N hN
end x5
open Finset
open scoped BigOperators
namespace x5
theorem x52 {I J:Type*} [Fintype J] [DecidableEq J] (s:Finset I)
   (cell:I→J) (f:J→ℝ) :
   (∑ i∈s,f (cell i))=∑ j:J,((s.filter fun i=>cell i=j).card:ℝ)*f j:=by
 classical
 have E (i:I):f (cell i)=∑ j:J,if cell i=j then f j else 0:=by
   symm
   rw [sum_eq_single (cell i)]
   · simp
   · intro j hj he
     simp [Ne.symm he]
   · intro hn
     exact False.elim (hn (mem_univ _))
 calc
   _=∑ i∈s,∑ j:J,if cell i=j then f j else 0:=la2 rfl fun i _=>E i
   _=_:=by
     rw [sum_comm]
     apply la2 rfl
     intro j hj
     rw [← sum_filter,la9,la4]
theorem xa2 {I J:Type*} [Fintype I] [Fintype J] [DecidableEq J]
   (marked:Finset I) (cell:I→J) (K:J→J→ℝ) :
   (∑ i∈marked,∑ j:I,K (cell i) (cell j))=
     ∑ l:J,∑ q:J,((marked.filter fun i=>cell i=l).card:ℝ)*
       ((univ.filter fun i:I=>cell i=q).card:ℝ)*K l q:=by
 have H (i:I):(∑ j:I,K (cell i) (cell j))=
     ∑ q:J,((univ.filter fun i:I=>cell i=q).card:ℝ)*K (cell i) q:=
   x52 univ cell (K (cell i))
 simp_rw [H]
 rw [x52 marked cell (fun l=>∑ q:J,((univ.filter fun i:I=>cell i=q).card:ℝ)*K l q)]
 apply la2 rfl
 intro l hl
 rw [mul_sum]
 apply la2 rfl
 intro q hq
 ring
theorem xb2 {I:Type*} [Fintype I] (N:ℕ) [NeZero N]
   (marked:Finset I) (cell:I→Fin N) (w:Fin N→ℝ) :
   (∑ i∈marked,∑ j:I,w (cell j-cell i))=
     ∑ s:Fin N,w s*(∑ l:Fin N,((marked.filter fun i=>cell i=l).card:ℝ)*
       ((univ.filter fun i:I=>cell i=l+s).card:ℝ)):=by
 rw [xa2 marked cell (fun l q=>w (q-l))]
 let a:=fun l:Fin N=>((marked.filter fun i=>cell i=l).card:ℝ)
 let m:=fun q:Fin N=>((univ.filter fun i:I=>cell i=q).card:ℝ)
 change (∑ l,∑ q,a l*m q*w (q-l))=∑ s,w s*(∑ l,a l*m (l+s))
 have E (l:Fin N):(∑ q:Fin N,a l*m q*w (q-l))=
     ∑ s:Fin N,w s*(a l*m (l+s)):=by
   let p:Equiv.Perm (Fin N):=⟨fun s=>s+l,fun s=>s-l,by intro i; simp,by intro i; simp⟩
   rw [← Equiv.sum_comp p (fun q=>a l*m q*w (q-l))]
   apply la2 rfl
   intro s hs
   have H1:p s-l=s:=by simp [p]
   rw [H1]
   have H2:p s=l+s:=by simp [p,add_comm]
   rw [H2]
   ring
 simp_rw [E]
 rw [sum_comm]
 apply la2 rfl
 intro s hs
 rw [mul_sum]
theorem x6p {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J]
   [DecidableEq J] (cell:I→J) :
   (∑ l:J,((univ.filter fun i:I=>cell i=l).card:ℝ)*
     (((univ.filter fun i:I=>cell i=l).card:ℝ)-1))=
     ∑ i:I,∑ j:I,if cell i=cell j ∧ i≠j then (1:ℝ) else 0:=by
 classical
 let m:=fun l:J=>((univ.filter fun i:I=>cell i=l).card:ℝ)
 have E (i:I):(∑ j:I,if cell i=cell j ∧ i≠j then (1:ℝ) else 0)=m (cell i)-1:=by
   let S:=(univ:Finset I).filter (fun j=>cell j=cell i)
   have hi:i∈S:=by simp [S]
   have H:((univ:Finset I).filter (fun j=>cell i=cell j ∧ i≠j))=S.erase i:=by
     ext j
     simp only [mem_filter,mem_univ,true_and,mem_erase,S]
     constructor
     · intro H
       exact ⟨Ne.symm H.2,H.1.symm⟩
     · intro H
       exact ⟨H.2.symm,Ne.symm H.1⟩
   rw [← sum_filter,la9,la4,mul_one,H,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
 simp_rw [E]
 rw [x52 univ cell (fun l=>m l-1)]
end x5
open Real Finset
open scoped BigOperators
namespace x5
end x5
open Finset
open scoped BigOperators
namespace x5
theorem xed (a m:ℕ) (h:a≤ m) :
   (a:ℝ)^2≤ a+(m:ℝ)*((m:ℝ)-1):=by
 by_cases ha:a=0
 · subst a
   cases m with
   | zero=> norm_num
   | succ m=> push_cast; nlinarith only [show 0≤(m:ℝ) by positivity,sq_nonneg (m:ℝ)]
 · have ha1:1≤ (a:ℝ):=by exact_mod_cast (show 1≤a by omega)
   have h' : (a:ℝ)≤ m:=by exact_mod_cast h
   have H:=mul_le_mul h' (sub_le_sub_right h' 1) (sub_nonneg.mpr ha1) (show 0≤(m:ℝ) by positivity)
   nlinarith only [H]
theorem xe9 (m:ℕ):((m-1:ℕ):ℝ)^2≤ (m:ℝ)*((m:ℝ)-1):=by
 cases m with
 | zero=> norm_num
 | succ m=>
   simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_succ]
   nlinarith only [show 0≤(m:ℝ) by positivity]
theorem xcw (a m:ℕ) :
   (a:ℝ)*(m:ℝ)≤ (a:ℝ)+((a:ℝ)^2+((m-1:ℕ):ℝ)^2)/2:=by
 cases m with
 | zero=> simp; positivity
 | succ m=>
   simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_succ]
   nlinarith only [sq_nonneg ((a:ℝ)-m)]
theorem xff {I:Type*} [Fintype I] (a m:I→ℕ)
   (h : ∀ i,a i≤ m i) (D:ℝ)
   (ha:(∑ i,(a i:ℝ))≤16*D)
   (hm:(∑ i,(m i:ℝ)*((m i:ℝ)-1))≤16*D)
   (e:Equiv.Perm I) :
   (∑ i,(a i:ℝ)*(m (e i):ℝ))≤40*D:=by
 have H:=la3 (s:=univ) (fun i _=> xcw (a i) (m (e i)))
 have Hb:=la3 (s:=univ) (fun i _=> xe9 (m i))
 have Ha:=la3 (s:=univ) (fun i _=> xed (a i) (m i) (h i))
 have he:=Equiv.sum_comp e (fun i=> ((m i-1:ℕ):ℝ)^2)
 rw [la5] at Ha
 simp only [div_eq_mul_inv,la5,← sum_mul] at H
 rw [he] at H
 linarith only [Ha,Hb,H,ha,hm]
theorem x8i {I J:Type*} [Fintype I] [Fintype J]
   (a m:I→ℕ) (h : ∀ i,a i≤ m i) (D:ℝ)
   (ha:(∑ i,(a i:ℝ))≤16*D)
   (hm:(∑ i,(m i:ℝ)*((m i:ℝ)-1))≤16*D)
   (e:J→Equiv.Perm I) (w:J→ℝ) (hw : ∀ s,0≤w s) (hW:(∑ s,w s)≤7)
   (hD:0≤D) :
   (∑ s,w s*(∑ i,(a i:ℝ)*(m (e s i):ℝ)))≤280*D:=by
 calc
   _≤ ∑ s,w s*(40*D):=la3 fun s hs=>
     la0 (xff a m h D ha hm (e s)) (hw s)
   _=(∑ s,w s)*(40*D):=by rw [sum_mul]
   _≤ 280*D:=by nlinarith only [la1 hW (show 0≤40*D by positivity)]
end x5
open Finset
open scoped BigOperators
namespace xa
end xa
namespace x5
open Finset
open scoped BigOperators
theorem xae {N:ℕ} [NeZero N] (hN:0<N) (i s:Fin N)
   (t u σ:ℝ) (hσ:0<σ) (hσw:σ≤qz8 N)
   (ht : |t-qzb N i|≤qz8 N/2)
   (hu : |u-qzb N (i+s)|≤qz8 N/2) :
   (if 4*σ<x1.cd t u then σ^2/(x1.cd t u)^2 else 0)≤x1a N s.val:=by
 classical
 split_ifs with h
 · let d:=x1.cd t u
   have hd:0<d:=by dsimp [d];linarith
   have Hσd:σ≤d:=by dsimp [d];linarith
   have H1:σ^2/d^2≤1:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [pow_le_pow_left₀ hσ.le Hσd 2])
   change σ^2/d^2≤_
   by_cases hz:s.val=0
   · simpa [x1a,hz] using H1
   · let q:=min s.val (N-s.val)
     have hq:0<q:=by dsimp [q];omega
     have hq' : ((q:ℕ):ℝ)=min (s.val:ℝ) ((N:ℝ)-s.val):=by
       dsimp [q]
       rw [Nat.cast_min,Nat.cast_sub s.isLt.le]
     have htail:qzo q≤x1a N s.val:=by
       unfold x1a
       rw [if_neg hz]
       rcases le_total s.val (N-s.val) with H|H
       · rw [show q=s.val from min_eq_left H]
         exact le_add_of_nonneg_right (x2m _)
       · rw [show q=N-s.val from min_eq_right H]
         exact le_add_of_nonneg_left (x2m _)
     apply le_trans _ htail
     by_cases hq1:q≤1
     · simpa [qzo,hq1] using H1
     · have Hlower:=xa7 hN i s t u ht hu
       rw [← hq'] at Hlower
       have hqR:(0:ℝ)<(q:ℝ)-1:=by exact_mod_cast (show 0<(q:ℤ)-1 by omega)
       have Hmul:=la1 hσw hqR.le
       have Hσq:σ*((q:ℝ)-1)≤d:=Hmul.trans Hlower
       have Hdiv:σ/d≤1/((q:ℝ)-1):=(div_le_div_iff₀ hd hqR).mpr (by simpa using Hσq)
       have Hsq:=pow_le_pow_left₀ (div_nonneg hσ.le hd.le) Hdiv 2
       simp only [div_pow,one_pow] at Hsq
       unfold qzo
       rw [if_neg hq1,Nat.cast_sub (show 1≤q by omega),Nat.cast_one]
       exact Hsq
 · exact x35 _ _
theorem x9f {I:Type*} [Fintype I] [DecidableEq I]
   (N:ℕ) [NeZero N] (hN:0<N) (t:I→ℝ) (marked:Finset I)
   (σ D:ℝ) (hσ:0<σ) (hσw:σ≤qz8 N) (hD:0≤D)
   (ht : ∀ i,t i∈Set.Ico (0:ℝ) (2*Real.pi))
   (hm:(marked.card:ℝ)≤16*D)
   (hn:(∑ i:I,∑ j:I,if i≠j ∧ x1.cd (t i) (t j)≤qz8 N then (1:ℝ) else 0)≤16*D) :
   (∑ i∈marked,∑ j:I,if 4*σ<x1.cd (t i) (t j) then
     σ^2/(x1.cd (t i) (t j))^2 else 0)≤280*D:=by
 classical
 choose cell hc using fun i=>x8j hN (ht i)
 let a:=fun l:Fin N=>(marked.filter fun i=>cell i=l).card
 let m:=fun l:Fin N=>((univ:Finset I).filter fun i=>cell i=l).card
 have ham (l:Fin N):a l≤ m l:=card_le_card (filter_subset_filter _ (subset_univ _))
 have ha:(∑ l,(a l:ℝ))≤16*D:=by
   have H:=x52 marked cell (fun _=> (1:ℝ))
   simp only [la9,la4,mul_one] at H
   exact H.symm.trans_le hm
 have hM:(∑ l,(m l:ℝ)*((m l:ℝ)-1))≤16*D:=by
   change (∑ l:Fin N,_)≤_
   rw [x6p cell]
   apply le_trans _ hn
   refine la3 fun i _=>la3 fun j _=>?_
   split_ifs with h h'
   · norm_num
   · have hC:x1.cd (t i) (t j)≤qz8 N:=by
       have H:=x1.x22 (t i) (qzb N (cell i)) (t j)
       have Hi:=(x1.x21 _ _).trans (hc i)
       have Hj:=(x1.x21 (t j) _).trans (hc j)
       rw [x1.x1v (t j),← h.1] at Hj
       linarith
     exact False.elim (h' ⟨h.2,hC⟩)
   · norm_num
   · norm_num
 have H:=x8i a m ham D ha hM
   (fun s:Fin N=> (⟨fun l=>l+s,fun l=>l-s,by intro i;simp,by intro i;simp⟩ : Equiv.Perm (Fin N)))
   (fun s=>x1a N s.val) (fun s=>x35 _ _) (xbj N hN) hD
 have E:=xb2 N marked cell (fun s=>x1a N s.val)
 apply le_trans _ (E.trans_le H)
 refine la3 fun i hi=>la3 fun j hj=>?_
 have Eh:cell i+(cell j-cell i)=cell j:=by abel
 exact xae hN (cell i) (cell j-cell i) (t i) (t j) σ hσ hσw (hc i) (by rw [Eh];exact hc j)
end x5
namespace x5
open Finset Real
theorem x3e {I:Type*} [Fintype I] [DecidableEq I]
   (marked:Finset I) (near:I→I→Prop) [∀ i j,Decidable (near i j)]
   (h : ∀ i∈marked,∃ j,near i j) :
   (marked.card:ℝ)≤∑ i:I,∑ j:I,if near i j then (1:ℝ) else 0:=by
 have H (i:I) (hi:i∈marked):(1:ℝ)≤∑ j:I,if near i j then (1:ℝ) else 0:=by
   obtain ⟨j,hj⟩:=h i hi
   have H:=single_le_sum (s:=univ) (f:=fun j=>if near i j then (1:ℝ) else 0)
     (fun j hj=>by split_ifs<;> norm_num) (mem_univ j)
   simpa [hj] using H
 have E:(∑ i∈marked,(1:ℝ))≤∑ i∈marked,∑ j:I,if near i j then (1:ℝ) else 0:=
   la3 H
 simp only [la9,la4,mul_one] at E
 exact E.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i hi hn=>sum_nonneg fun j hj=>by split_ifs<;> norm_num))
end x5
end
section
open Finset Matrix
open scoped BigOperators ComplexConjugate
open Real Set
namespace x2
theorem x34:ConvexOn ℝ (Ioo (0:ℝ) (2*Real.pi)) ell:=by
 apply convexOn_of_deriv2_nonneg (convex_Ioo _ _)
 · exact fun t ht=> (qzq ht).continuousAt.continuousWithinAt
 · intro t ht
   rw [interior_Ioo] at ht
   exact (qzq ht).differentiableAt.differentiableWithinAt
 · intro t ht
   rw [interior_Ioo] at ht
   have H:=x41 ht
   have ev:deriv ell=ᶠ[nhds t] ell1:=by
     filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
     exact (qzq hx).deriv
   exact (H.congr_of_eventuallyEq ev).differentiableAt.differentiableWithinAt
 · intro t ht
   rw [interior_Ioo] at ht
   change 0≤ deriv (deriv ell) t
   have H:=x41 ht
   have ev:deriv ell=ᶠ[nhds t] ell1:=by
     filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
     exact (qzq hx).deriv
   rw [(H.congr_of_eventuallyEq ev).deriv]
   unfold A
   positivity
theorem xfh {t m:ℝ} (ht:t ∈ Ioo (0:ℝ) (2*Real.pi)) (htm:t≤ m) :
   1/m^2≤ A t:=by
 have hp:=qzd ht
 have hm:0< m:=lt_of_lt_of_le ht.1 htm
 have hsin:=Real.sin_le (show 0≤ t/2 by linarith [ht.1])
 have hs:2*Real.sin (t/2)≤ m:=by linarith
 have H:=pow_le_pow_left₀ (show 0≤ 2*Real.sin (t/2) by positivity) hs 2
 have He:4*Real.sin (t/2)^2≤ m^2:=by nlinarith
 unfold A
 exact one_div_le_one_div_of_le (by positivity) He
theorem xac:MonotoneOn ell1 (Ioo (0:ℝ) (2*Real.pi)):=by
 intro x hx y hy hxy
 have H:=x34.monotoneOn_deriv (fun t ht=> (qzq ht).differentiableAt) hx hy hxy
 rwa [(qzq hx).deriv,(qzq hy).deriv] at H
theorem qzy {σ s t:ℝ} (hσ:0<σ) (hσπ:σ<Real.pi)
   (hs:s ∈ Icc σ (2*Real.pi-σ)) :
   ell s+ell1 s*(t-s)≤ z8 σ t:=by
 have dom (x:ℝ) (hx:x ∈ Icc σ (2*Real.pi-σ)):x ∈ Ioo (0:ℝ) (2*Real.pi):=
   ⟨lt_of_lt_of_le hσ hx.1,by linarith [hx.2]⟩
 have hs0:=dom s hs
 have hlo:σ ∈ Ioo (0:ℝ) (2*Real.pi):=⟨hσ,by linarith⟩
 have hhi:2*Real.pi-σ ∈ Ioo (0:ℝ) (2*Real.pi):=⟨by linarith,by linarith⟩
 unfold z8 zg
 by_cases ht:t≤σ
 · rw [max_eq_left ((min_le_right _ _).trans ht)]
   have H:=x15 x34 hs0 hlo (qzq hs0)
   have Hm:=xac hlo hs0 hs.1
   have Hmul:=mul_le_mul_of_nonpos_right Hm (sub_nonpos.mpr ht)
   nlinarith only [H,Hmul]
 · by_cases ht' : 2*Real.pi-σ≤ t
   · rw [min_eq_left ht',max_eq_right (by linarith)]
     have H:=x15 x34 hs0 hhi (qzq hs0)
     have Hm:=xac hs0 hhi hs.2
     have Hmul:=la1 Hm (sub_nonneg.mpr ht')
     nlinarith only [H,Hmul]
   · have htm:t ∈ Icc σ (2*Real.pi-σ):=⟨le_of_not_ge ht,le_of_not_ge ht'⟩
     rw [min_eq_right htm.2,max_eq_right htm.1]
     have H:=x15 x34 hs0 (dom t htm) (qzq hs0)
     nlinarith only [H]
end x2
namespace x2
open Real Set
theorem xbx (h g:ℝ) (hh:0< h) (hhπ:h< 2*Real.pi)
   (hg:g ∈ Icc (h/2) (h)) :
   (1/(2*(h)^2))*(g-h)^2≤ ell g-ell h-ell1 h*(g-h):=by
 let c:ℝ:=1/(h)^2
 let F:ℝ → ℝ:=fun t=> ell t - c/2*t^2
 let F1:ℝ → ℝ:=fun t=> ell1 t-c*t
 have dom (t:ℝ) (ht:t ∈ Icc (h/2) (h)):t ∈ Ioo (0:ℝ) (2*Real.pi):=by
   exact ⟨by linarith [ht.1],lt_of_le_of_lt ht.2 hhπ⟩
 have H1 (t:ℝ) (ht:t ∈ Icc (h/2) (h)):HasDerivAt F (F1 t) t:=by
   have H:=(qzq (dom t ht)).sub (((hasDerivAt_id t).pow 2).const_mul (c/2))
   unfold F F1
   refine H.congr_deriv ?_
   simp
   ring
 have H2 (t:ℝ) (ht:t ∈ Icc (h/2) (h)):HasDerivAt F1 (A t-c) t:=by
   have H:=(x41 (dom t ht)).sub ((hasDerivAt_id t).const_mul c)
   change HasDerivAt (ell1 - fun x:ℝ=> c*x) (A t-c) t
   simpa only [id_eq,mul_one] using H
 have hc:ConvexOn ℝ (Icc (h/2) (h)) F:=by
   apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
   · exact fun t ht=> (H1 t ht).continuousAt.continuousWithinAt
   · intro t ht
     rw [interior_Icc] at ht
     exact (H1 t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
   · intro t ht
     rw [interior_Icc] at ht
     have ev:deriv F=ᶠ[nhds t] F1:=by
       filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
       exact (H1 x ⟨hx.1.le,hx.2.le⟩).deriv
     exact ((H2 t ⟨ht.1.le,ht.2.le⟩).congr_of_eventuallyEq ev).differentiableAt.differentiableWithinAt
   · intro t ht
     rw [interior_Icc] at ht
     have ev:deriv F=ᶠ[nhds t] F1:=by
       filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
       exact (H1 x ⟨hx.1.le,hx.2.le⟩).deriv
     change 0≤ deriv (deriv F) t
     rw [((H2 t ⟨ht.1.le,ht.2.le⟩).congr_of_eventuallyEq ev).deriv]
     exact sub_nonneg.mpr (xfh (dom t ⟨ht.1.le,ht.2.le⟩) ht.2.le)
 have hmem:h ∈ Icc (h/2) (h):=⟨by linarith,by linarith⟩
 have H:=x15 hc hmem hg (H1 h hmem)
 unfold F F1 at H
 change 0≤ ell g-c/2*g^2-(ell h-c/2*h^2)-(ell1 h-c*h)*(g-h) at H
 have E:ell g-c/2*g^2-(ell h-c/2*h^2)-(ell1 h-c*h)*(g-h)=
     ell g-ell h-ell1 h*(g-h)-c/2*(g-h)^2:=by ring
 rw [E] at H
 have E' : 1/(2*(h)^2)=c/2:=by dsimp [c]; ring
 rw [E']
 linarith only [H]
end x2
namespace x2
open Real Set
theorem x97 {σ t:ℝ} (ht:t∈Icc σ (2*Real.pi-σ)):z8 σ t=ell t:=by
 unfold z8 zg
 rw [min_eq_right ht.2,max_eq_right ht.1,sub_self,mul_zero,add_zero]
noncomputable def xv (σ s t:ℝ):ℝ:=z8 σ t-ell s-ell1 s*(t-s)
theorem x23 {σ s t:ℝ} (hσ:0<σ) (hσπ:σ<Real.pi)
   (hs:s∈Icc σ (2*Real.pi-σ)):0≤xv σ s t:=by
 unfold xv
 linarith only [qzy hσ hσπ (t:=t) hs]
theorem x2a {σ s b t:ℝ} (hσ:0<σ) (hσπ:σ<Real.pi)
   (hs:s∈Icc σ (2*Real.pi-σ)) (hb:b∈Icc σ (2*Real.pi-σ))
   (hbs:b≤ s) (htb:t≤ b) :
   xv σ s b≤xv σ s t:=by
 have H:=qzy hσ hσπ (t:=t) hb
 have Hm:=xac (show b∈Ioo 0 (2*Real.pi) by constructor<;> linarith [hb.1,hb.2])
   (show s∈Ioo 0 (2*Real.pi) by constructor<;> linarith [hs.1,hs.2]) hbs
 have Hmul:=mul_le_mul_of_nonpos_right Hm (sub_nonpos.mpr htb)
 unfold xv
 rw [x97 hb]
 nlinarith only [H,Hmul]
theorem x89 {σ s b t:ℝ} (hσ:0<σ) (hσπ:σ<Real.pi)
   (hs:s∈Icc σ (2*Real.pi-σ)) (hb:b∈Icc σ (2*Real.pi-σ))
   (hbs:b≤ s) (htb:t≤ b) :
   xv σ b t≤xv σ s t:=by
 have hs0:s∈Ioo 0 (2*Real.pi):=by constructor<;> linarith [hs.1,hs.2]
 have hb0:b∈Ioo 0 (2*Real.pi):=by constructor<;> linarith [hb.1,hb.2]
 have H:=x15 x34 hs0 hb0 (qzq hs0)
 have Hm:=xac hb0 hs0 hbs
 have Hmul:=mul_le_mul_of_nonpos_right Hm (sub_nonpos.mpr htb)
 unfold xv
 nlinarith only [H,Hmul]
theorem x80 {h σ s t:ℝ} (hh:0<h) (h4:h≤Real.pi/2)
   (hσ:0<σ) (hσh:σ≤h/2) (hs:h≤ s) (hs' : s≤2*Real.pi-h) (ht:t≤h/2) :
   (1:ℝ)/8≤xv σ s t:=by
 have hσπ:σ<Real.pi:=by linarith [la6]
 have hmem:h∈Icc σ (2*Real.pi-σ):=by constructor<;> linarith [la6]
 have smem:s∈Icc σ (2*Real.pi-σ):=by constructor<;> linarith [la6]
 have bmem:h/2∈Icc σ (2*Real.pi-σ):=by constructor<;> linarith [la6]
 have H:=xbx h (h/2) hh (by linarith [la6]) ⟨le_rfl,by linarith⟩
 have E:1/(2*h^2)*(h/2-h)^2=(1:ℝ)/8:=by field_simp [hh.ne']; ring
 rw [E] at H
 have H1:=x2a hσ hσπ hmem bmem (by linarith) ht
 have H2:=x89 (t:=t) hσ hσπ smem hmem hs (by linarith)
 unfold xv at H1 H2 ⊢
 rw [x97 bmem] at H1
 linarith only [H,H1,H2]
end x2
namespace x2
open Real Set Finset
open scoped BigOperators
theorem xda {σ:ℝ} (hσπ:σ≤Real.pi) (s t:ℝ) :
   xv σ (2*Real.pi-s) (2*Real.pi-t)=xv σ s t:=by
 unfold xv
 rw [x71 hσπ,xc9,xdj]
 ring
noncomputable def arc {k:ℕ} [NeZero k] (g:Fin k→ℝ) (i:Fin k) (r:ℕ):ℝ:=
 ∑ j ∈ range r,g (i+Fin.ofNat k j)
theorem xdz {k:ℕ} [NeZero k] (g:Fin k→ℝ) (j:Fin k) :
   (∑ i:Fin k,g (i+j))=∑ i,g i:=by
 let e:Equiv.Perm (Fin k):=⟨fun i=>i+j,fun i=>i-j,by intro i; simp,by intro i; simp⟩
 exact Equiv.sum_comp e g
theorem xg9 {k:ℕ} [NeZero k] (g:Fin k→ℝ) (r:ℕ) :
   (∑ i:Fin k,arc g i r)=(r:ℝ)*(∑ i,g i):=by
 unfold arc
 rw [sum_comm]
 simp_rw [xdz]
 simp only [la9,card_range,la4]
theorem xd5 {k:ℕ} [NeZero k] (g:Fin k→ℝ) (r:ℕ) (h σ:ℝ)
   (hg : ∑ i,g i=(k:ℝ)*h) :
   (∑ i:Fin k,xv σ ((r:ℝ)*h) (arc g i r))=
     (∑ i:Fin k,z8 σ (arc g i r))-(k:ℝ)*ell ((r:ℝ)*h):=by
 unfold xv
 simp only [lad,la9,card_univ,la4,lac,← mul_sum,xg9,hg]
 ring
theorem x3n {k:ℕ} [NeZero k] (g:Fin k→ℝ) (r:ℕ) (h σ:ℝ)
   (hσ:0<σ) (hσπ:σ<Real.pi) (hr:(r:ℝ)*h∈Icc σ (2*Real.pi-σ)) :
   0≤∑ i:Fin k,xv σ ((r:ℝ)*h) (arc g i r):=
 sum_nonneg fun i hi=> x23 hσ hσπ hr
end x2
namespace x2
open Real Set Finset
open scoped BigOperators
theorem x9j {k:ℕ} [NeZero k] (g:Fin k→ℝ) (i:Fin k) :
   arc g i k=∑ j,g j:=by
 unfold arc
 rw [← Fin.sum_univ_eq_sum_range (fun j=> g (i+Fin.ofNat k j))]
 have E:(∑ j:Fin k,g (i+Fin.ofNat k j.val))= ∑ j:Fin k,g (j+i):=by
   apply la2 rfl
   intro j hj
   simp [la8,add_comm]
 rw [E,xdz]
noncomputable def rankD {k:ℕ} [NeZero k] (g:Fin k→ℝ) (h σ:ℝ):ℝ:=
 (∑ r ∈ Finset.Ico 1 k,∑ i:Fin k,xv σ ((r:ℝ)*h) (arc g i r))/2
theorem xdw {k r:ℕ} {h σ:ℝ} (hh:0<h) (hσh:σ≤h/2)
   (hkh:(k:ℝ)*h=2*Real.pi) (hr:r∈Finset.Ico 1 k) :
   (r:ℝ)*h∈Icc σ (2*Real.pi-σ):=by
 have H:=Finset.mem_Ico.mp hr
 have H1:1≤(r:ℝ):=by exact_mod_cast H.1
 have H2:(r:ℝ)+1≤k:=by exact_mod_cast (show r+1≤k by omega)
 have e1:=la1 H1 hh.le
 have e2:=la1 H2 hh.le
 constructor<;> nlinarith only [hσh,hkh,e1,e2,hh]
theorem xco {k:ℕ} [NeZero k] (g:Fin k→ℝ) (h σ:ℝ)
   (hh:0<h) (hσ:0<σ) (hσπ:σ<Real.pi) (hσh:σ≤h/2)
   (hkh:(k:ℝ)*h=2*Real.pi):0≤rankD g h σ:=by
 unfold rankD
 apply div_nonneg _ (by norm_num)
 exact sum_nonneg fun r hr=> x3n g r h σ hσ hσπ (xdw hh hσh hkh hr)
theorem x5w {k:ℕ} [NeZero k] (g:Fin k→ℝ) (h σ:ℝ)
   (hk:4≤k) (hh:0<h) (h4:h≤Real.pi/2) (hσ:0<σ) (hσh:σ≤h/2)
   (hkh:(k:ℝ)*h=2*Real.pi) :
   (∑ r∈Finset.Ico 1 k,((univ.filter fun i:Fin k=> arc g i r≤h/2 ∨
     2*Real.pi-arc g i r≤h/2).card:ℝ))≤16*rankD g h σ:=by
 classical
 have hσπ:σ<Real.pi:=by linarith [la6]
 have H (r:ℕ) (hr:r∈Finset.Ico 1 k) :
     ((univ.filter fun i:Fin k=> arc g i r≤h/2 ∨ 2*Real.pi-arc g i r≤h/2).card:ℝ)/8≤
       ∑ i:Fin k,xv σ ((r:ℝ)*h) (arc g i r):=by
   have hm:=Finset.mem_Ico.mp hr
   have h1:(1:ℝ)≤r:=by exact_mod_cast hm.1
   have h2:(r:ℝ)+1≤k:=by exact_mod_cast (show r+1≤k by omega)
   have hL:h≤(r:ℝ)*h:=by nlinarith only [la1 h1 hh.le]
   have hU:(r:ℝ)*h≤2*Real.pi-h:=by nlinarith only [hkh,la1 h2 hh.le]
   have G:(∑ i:Fin k,if arc g i r≤h/2 ∨ 2*Real.pi-arc g i r≤h/2 then (1:ℝ)/8 else 0)≤
       ∑ i:Fin k,xv σ ((r:ℝ)*h) (arc g i r):=by
     apply la3
     intro i hi
     split_ifs with hnear
     · rcases hnear with hnear|hnear
       · exact x80 hh h4 hσ hσh hL hU hnear
       · have Hnear:=x80 hh h4 hσ hσh
           (s:=2*Real.pi-(r:ℝ)*h) (t:=2*Real.pi-arc g i r) (by linarith) (by linarith) hnear
         rw [xda hσπ.le ((r:ℝ)*h) (arc g i r)] at Hnear
         exact Hnear
     · exact x23 hσ hσπ (xdw hh hσh hkh hr)
   rw [← sum_filter] at G
   simpa only [la9,la4,mul_one_div] using G
 have Q:=la3 (s:=Finset.Ico 1 k) H
 unfold rankD
 simp only [div_eq_mul_inv,← sum_mul] at Q
 simp only [div_eq_mul_inv]
 linarith only [Q]
end x2
open Real Finset
open scoped BigOperators
namespace x4
noncomputable def lift {k:ℕ} [NeZero k] (t:Fin k→ℝ) (n:ℕ):ℝ:=
 t (Fin.ofNat k n)+2*Real.pi*(n/k:ℕ)
theorem x1o {k:ℕ} [NeZero k] (t:Fin k→ℝ) (n:ℕ) (hn:n<k) :
   lift t n=t (Fin.ofNat k n):=by
 unfold lift
 rw [Nat.div_eq_of_lt hn,Nat.cast_zero,mul_zero,add_zero]
theorem x8l {k:ℕ} [NeZero k] (t:Fin k→ℝ) (n:ℕ) :
   lift t (n+k)=lift t n+2*Real.pi:=by
 have hk:0<k:=Nat.pos_of_ne_zero (NeZero.ne _)
 have Ef:Fin.ofNat k (n+k)=Fin.ofNat k n:=by
   apply Fin.ext
   simp only [la8,Fin.val_natCast]
   rw [Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod]
 have E:(n+k)/k=n/k+1:=Nat.add_div_right n hk
 unfold lift
 rw [Ef,E,Nat.cast_add,Nat.cast_one]
 ring
theorem x9b {k:ℕ} [NeZero k] (t:Fin k→ℝ) (n b:ℕ) :
   lift t (n+k*b)=lift t n+2*Real.pi*(b:ℝ):=by
 induction b with
 | zero=> simp
 | succ b ih=>
   rw [Nat.mul_succ,← Nat.add_assoc,x8l,ih,Nat.cast_succ]
   ring
noncomputable def gap {k:ℕ} [NeZero k] (t:Fin k→ℝ) (i:Fin k):ℝ:=
 lift t (i.val+1)-lift t i.val
theorem xfl {k:ℕ} [NeZero k] (t:Fin k→ℝ) (n:ℕ) :
   gap t (Fin.ofNat k n)=lift t (n+1)-lift t n:=by
 unfold gap
 simp only [la8,Fin.val_natCast]
 have En:n=n%k+k*(n/k):=(Nat.mod_add_div n k).symm
 have En1:n+1=n%k+1+k*(n/k):=by omega
 conv_rhs=> rw [En1,x9b]
 have E2:lift t n=lift t (n%k)+2*Real.pi*(n/k:ℕ):=by
   conv_lhs=> rw [En,x9b]
 rw [E2]
 ring
theorem xdl {k:ℕ} [NeZero k] (i:Fin k) (n:ℕ) :
   i+Fin.ofNat k n=Fin.ofNat k (i.val+n):=by
 apply Fin.ext
 simp only [Fin.val_add,la8,Fin.val_natCast]
 conv_rhs=> rw [Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
theorem xfi {k:ℕ} [NeZero k] (t:Fin k→ℝ) (i:Fin k) (r:ℕ) :
   (∑ j∈range r,gap t (i+Fin.ofNat k j))=lift t (i.val+r)-lift t i.val:=by
 induction r with
 | zero=> simp
 | succ r ih=>
   rw [Finset.sum_range_succ,ih,xdl,xfl]
   rw [← Nat.add_assoc]
   ring
theorem xcc {k:ℕ} [NeZero k] (t:Fin k→ℝ) (i:Fin k) :
   (∑ j∈range k,gap t (i+Fin.ofNat k j))=2*Real.pi:=by
 rw [xfi,x8l]
 ring
theorem x26 {k:ℕ} (t:Fin k→ℝ) :
   ∃ p:Equiv.Perm (Fin k),Monotone (t ∘ p):=
 ⟨Tuple.sort t,Tuple.monotone_sort t⟩
end x4
namespace x4
open Finset
open scoped BigOperators
theorem qzh {I:Type*} [Fintype I] [LinearOrder I] [LocallyFiniteOrderTop I]
   (f:I→I→ℝ) (hd : ∀ i,f i i=0) (hs : ∀ i j,f i j=f j i) :
   (∑ i,∑ j,f i j)=2*∑ i,∑ j∈Finset.Ioi i,f i j:=by
 classical
 have H : ∀ i j,f i j=(if i< j then f i j else 0)+(if j< i then f i j else 0):=by
   intro i j
   rcases lt_trichotomy i j with hij|hij|hij
   · simp [hij,not_lt.mpr hij.le]
   · subst j; simp [hd]
   · simp [hij,not_lt.mpr hij.le]
 have e:(∑ i,∑ j,f i j)=
     (∑ i,∑ j,if i< j then f i j else 0)+
     (∑ i,∑ j,if j< i then f i j else 0):=by
   rw [← la5]
   apply la2 rfl
   intro i _
   rw [← la5]
   exact la2 rfl (fun j _=> H i j)
 rw [e]
 have he:(∑ i,∑ j,if j< i then f i j else 0)= ∑ i,∑ j,if i< j then f i j else 0:=by
   rw [sum_comm]
   apply la2 rfl
   intro i _
   apply la2 rfl
   intro j _
   rw [hs j i]
 rw [he,← two_mul]
 congr 1
 apply la2 rfl
 intro i _
 rw [← filter_lt_eq_Ioi,sum_filter]
end x4
namespace x4
open Real Finset
open scoped BigOperators
theorem xdg {k:ℕ} [NeZero k] (f:Fin k→Fin k→ℝ) (hf : ∀ i,f i i=0) :
   (∑ r∈Finset.Ico 1 k,∑ i:Fin k,f i (i+Fin.ofNat k r))=
     ∑ i:Fin k,∑ j:Fin k,f i j:=by
 classical
 have hk:0<k:=Nat.pos_of_ne_zero (NeZero.ne _)
 have E:(range k).erase 0=Finset.Ico 1 k:=by
   ext r
   simp only [mem_erase,Finset.mem_range,Finset.mem_Ico]
   omega
 have Z:(∑ i:Fin k,f i (i+Fin.ofNat k 0))=0:=by
   simp [la8,hf]
 rw [← E]
 have H:=sum_erase_add (s:=range k) (a:=0) (f:=fun r=> ∑ i:Fin k,f i (i+Fin.ofNat k r)) (Finset.mem_range.mpr hk)
 rw [Z,add_zero] at H
 rw [H,sum_comm]
 apply la2 rfl
 intro i hi
 rw [← Fin.sum_univ_eq_sum_range (fun j=> f i (i+Fin.ofNat k j))]
 let p:Equiv.Perm (Fin k):=⟨fun j=>j+i,fun j=>j-i,by intro j; simp,by intro j; simp⟩
 have E1:(∑ j:Fin k,f i (i+Fin.ofNat k j.val))=∑ j:Fin k,f i (p j):=by
   apply la2 rfl
   intro j hj
   simp [p,la8,add_comm]
 rw [E1]
 exact Equiv.sum_comp p (f i)
theorem x7i {k:ℕ} [NeZero k] (f:Fin k→Fin k→ℝ) (hf : ∀ i,f i i=0)
   (hs : ∀ i j,f i j=f j i) :
   (∑ r∈Finset.Ico 1 k,∑ i:Fin k,f i (i+Fin.ofNat k r))=
     2*(∑ i:Fin k,∑ j∈Finset.Ioi i,f i j):=by
 rw [xdg f hf]
 exact qzh f hf hs
theorem x57 {k:ℕ} [NeZero k] (i:Fin k) (r:ℕ) (hr:r∈Finset.Ico 1 k) :
   i+Fin.ofNat k r≠i:=by
 intro he
 have H:Fin.ofNat k r=0:=add_left_cancel (show i+Fin.ofNat k r=i+0 by simpa using he)
 have hv:=congrArg Fin.val H
 have hr':=Finset.mem_Ico.mp hr
 simp only [la8,Fin.val_natCast,Nat.mod_eq_of_lt hr'.2,Fin.val_zero] at hv
 omega
end x4
namespace x4
open Real Finset
open scoped BigOperators
theorem x2k {k:ℕ} [NeZero k] (t:Fin k→ℝ) (ht:Monotone t)
   (i:Fin k) (r:ℕ) (hr:r∈Finset.Ico 1 k) :
   let j:=i+Fin.ofNat k r
   x2.arc (gap t) i r=|t j-t i| ∨
     x2.arc (gap t) i r=2*Real.pi-|t j-t i|:=by
 dsimp only
 let j:=i+Fin.ofNat k r
 have hk:0<k:=Nat.pos_of_ne_zero (NeZero.ne _)
 have hr':=Finset.mem_Ico.mp hr
 have H:=xfi t i r
 change x2.arc (gap t) i r=lift t (i.val+r)-lift t i.val at H
 rw [x1o t i.val i.isLt,show Fin.ofNat k i.val=i by simp [la8]] at H
 have Ej:Fin.ofNat k (i.val+r)=j:=(xdl i r).symm
 unfold lift at H
 rw [Ej] at H
 have hi0:=i.isLt
 have hq:(i.val+r)/k<2:=(Nat.div_lt_iff_lt_mul hk).mpr (by omega)
 have Jval:j.val=(i.val+r)%k:=by
   change (i+Fin.ofNat k r).val=_
   rw [xdl,la8,Fin.val_natCast]
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hq) with hz|ho
 · have Hmod:=Nat.mod_add_div (i.val+r) k
   rw [hz,mul_zero,add_zero] at Hmod
   have Hji:i≤ j:=by change i.val≤ j.val; rw [Jval,Hmod]; omega
   have Ht:=ht Hji
   rw [hz,Nat.cast_zero,mul_zero,add_zero] at H
   left
   rw [H,abs_of_nonneg (sub_nonneg.mpr Ht)]
 · have Hmod:=Nat.mod_add_div (i.val+r) k
   rw [ho,mul_one] at Hmod
   have Hji:j≤ i:=by change j.val≤ i.val; rw [Jval]; omega
   have Ht:=ht Hji
   rw [ho,Nat.cast_one,mul_one] at H
   right
   rw [H,abs_of_nonpos (sub_nonpos.mpr Ht)]
   ring
theorem xc3 {k:ℕ} [NeZero k] (t:Fin k→ℝ) (ht:Monotone t)
   (σ:ℝ) (hσπ:σ≤Real.pi) (i:Fin k) (r:ℕ) (hr:r∈Finset.Ico 1 k) :
   x2.z8 σ (x2.arc (gap t) i r)=
     x2.z8 σ |t (i+Fin.ofNat k r)-t i|:=by
 rcases x2k t ht i r hr with H|H
 · rw [H]
 · rw [H,x2.x71 hσπ]
theorem xdv {k:ℕ} [NeZero k] (t:Fin k→ℝ) (ht:Monotone t)
   (σ h:ℝ) (hσπ:σ≤Real.pi) (hkh:(k:ℝ)*h=2*Real.pi) :
   x2.rankD (gap t) h σ=
     (∑ i:Fin k,∑ j∈Finset.Ioi i,x2.z8 σ |t j-t i|) -
       (k:ℝ)/2*(∑ r∈Finset.Ico 1 k,x2.ell ((r:ℝ)*h)):=by
 have hg:(∑ i,gap t i)=(k:ℝ)*h:=by
   have H:=xcc t (0:Fin k)
   change x2.arc (gap t) 0 k=2*Real.pi at H
   rw [x2.x9j] at H
   simpa only [hkh] using H
 let f:Fin k→Fin k→ℝ:=fun i j=>if i=j then 0 else x2.z8 σ |t j-t i|
 have hf : ∀ i,f i i=0:=by intro i; simp [f]
 have hs : ∀ i j,f i j=f j i:=by
   intro i j
   by_cases h:i=j
   · subst j; rfl
   · simp [f,h,Ne.symm h,abs_sub_comm]
 have E:(∑ r∈Finset.Ico 1 k,∑ i:Fin k,x2.z8 σ (x2.arc (gap t) i r))=
     2*(∑ i:Fin k,∑ j∈Finset.Ioi i,x2.z8 σ |t j-t i|):=by
   calc
     _= ∑ r∈Finset.Ico 1 k,∑ i:Fin k,f i (i+Fin.ofNat k r):=by
       apply la2 rfl
       intro r hr
       apply la2 rfl
       intro i hi
       unfold f
       rw [if_neg (Ne.symm (x57 i r hr)),xc3 t ht σ hσπ i r hr]
     _=2*(∑ i:Fin k,∑ j∈Finset.Ioi i,f i j):=x7i f hf hs
     _=_:=by
       congr 1
       apply la2 rfl
       intro i hi
       apply la2 rfl
       intro j hj
       simp [f,(Finset.mem_Ioi.mp hj).ne]
 unfold x2.rankD
 simp_rw [x2.xd5 (gap t) _ h σ hg]
 rw [lad,← mul_sum,E]
 ring
theorem x9z {k:ℕ} [NeZero k] (t:Fin k→ℝ) (ht:Monotone t)
   (h σ:ℝ) (hk:4≤k) (hh:0<h) (h4:h≤Real.pi/2)
   (hσ:0<σ) (hσh:σ≤h/2) (hkh:(k:ℝ)*h=2*Real.pi) :
   (∑ i:Fin k,∑ j∈Finset.Ioi i,if |t j-t i|≤h/2 ∨ 2*Real.pi-|t j-t i|≤h/2 then (1:ℝ) else 0)≤
     8*x2.rankD (gap t) h σ:=by
 classical
 let f:Fin k→Fin k→ℝ:=fun i j=>if i=j then 0 else
   if |t j-t i|≤h/2 ∨ 2*Real.pi-|t j-t i|≤h/2 then 1 else 0
 have hf : ∀ i,f i i=0:=by intro i; simp [f]
 have hs : ∀ i j,f i j=f j i:=by
   intro i j
   by_cases h:i=j
   · subst j; rfl
   · simp [f,h,Ne.symm h,abs_sub_comm]
 have E:(∑ r∈Finset.Ico 1 k,((univ.filter fun i:Fin k=> x2.arc (gap t) i r≤h/2 ∨
     2*Real.pi-x2.arc (gap t) i r≤h/2).card:ℝ))=
     2*(∑ i:Fin k,∑ j∈Finset.Ioi i,if |t j-t i|≤h/2 ∨ 2*Real.pi-|t j-t i|≤h/2 then (1:ℝ) else 0):=by
   calc
     _= ∑ r∈Finset.Ico 1 k,∑ i:Fin k,f i (i+Fin.ofNat k r):=by
       apply la2 rfl
       intro r hr
       have E0:((univ.filter fun i:Fin k=> x2.arc (gap t) i r≤h/2 ∨
         2*Real.pi-x2.arc (gap t) i r≤h/2).card:ℝ)=
         ∑ i:Fin k,if x2.arc (gap t) i r≤h/2 ∨
           2*Real.pi-x2.arc (gap t) i r≤h/2 then (1:ℝ) else 0:=by
         rw [← sum_filter,la9,la4,mul_one]
       rw [E0]
       apply la2 rfl
       intro i hi
       unfold f
       rw [if_neg (Ne.symm (x57 i r hr))]
       rcases x2k t ht i r hr with H|H
       · rw [H]
       · rw [H,show 2*Real.pi-(2*Real.pi-|t (i+Fin.ofNat k r)-t i|)=|t (i+Fin.ofNat k r)-t i| by ring]
         simp only [or_comm]
     _=2*(∑ i:Fin k,∑ j∈Finset.Ioi i,f i j):=x7i f hf hs
     _=_:=by
       congr 1
       apply la2 rfl
       intro i hi
       apply la2 rfl
       intro j hj
       simp [f,(Finset.mem_Ioi.mp hj).ne]
 have H:=x2.x5w (gap t) h σ hk hh h4 hσ hσh hkh
 rw [E] at H
 linarith
end x4
open Real Complex Finset
open scoped BigOperators
namespace x1
noncomputable def phase (t:ℝ):ℂ:=Complex.exp (Complex.I*(t:ℂ))
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
theorem xej (t:ℝ) (n:ℕ):phase t^n=phase ((n:ℝ)*t):=by
 unfold phase
 rw [← Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
theorem x56 (k:ℕ) (hk:0<k):IsPrimitiveRoot (phase (2*Real.pi/k)) k:=by
 have hp:=Complex.isPrimitiveRoot_exp_of_coprime 1 k hk.ne' (Nat.coprime_one_left k)
 convert hp using 2
 unfold phase
 push_cast
 ring
theorem x8h (k d:ℕ) (hk:0<k) (hd:d≤k) :
   ‖1-(phase (2*Real.pi/k))^d‖=2*Real.sin (((d:ℝ)*(2*Real.pi/k))/2):=by
 rw [xej,norm_sub_rev]
 unfold phase
 rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_of_nonneg]
 have hk' : (0:ℝ)<k:=by exact_mod_cast hk
 have hd' : (d:ℝ)≤k:=by exact_mod_cast hd
 apply mul_nonneg (by norm_num)
 apply Real.sin_nonneg_of_nonneg_of_le_pi
 · positivity
 · apply (div_le_iff₀ (show (0:ℝ)<2 by norm_num)).mpr
   have H:=la1 hd' (show 0≤2*Real.pi/(k:ℝ) by positivity)
   have E:(k:ℝ)*(2*Real.pi/(k:ℝ))=2*Real.pi:=by field_simp [hk'.ne']
   rw [E] at H
   simpa only [mul_comm Real.pi (2:ℝ)] using H
theorem x92 (k:ℕ) (hk:1<k) :
   (∑ d∈range (k-1),Real.log (2*Real.sin (((d+1:ℕ):ℝ)*(2*Real.pi/(k:ℝ))/2)))=
     Real.log k:=by
 let w:=phase (2*Real.pi/k)
 have hw:IsPrimitiveRoot w k:=x56 k (by omega)
 have E:(∏ j∈range (k-1),‖1-w^(j+1)‖)=(k:ℝ):=by
   have hwp:IsPrimitiveRoot w (k-1+1):=by rwa [show k-1+1=k by omega]
   rw [← norm_prod,hwp.prod_one_sub_pow_eq_order]
   have he:((k-1:ℕ):ℂ)+1=(k:ℂ):=by exact_mod_cast (show k-1+1=k by omega)
   rw [he,Complex.norm_natCast]
 have H (j:ℕ) (hj:j∈range (k-1)) : ‖1-w^(j+1)‖≠0:=by
   have hlt:j+1<k:=by have H:=Finset.mem_range.mp hj; omega
   intro he
   have H0:w^(j+1)=w^0:=by
     simp only [norm_eq_zero] at he
     simp only [pow_zero]
     exact (sub_eq_zero.mp he).symm
   have H1:=hw.pow_inj hlt (by omega:0<k) H0
   omega
 have HL:=congrArg Real.log E
 rw [Real.log_prod H] at HL
 calc
   _= ∑ d∈range (k-1),Real.log ‖1-w^(d+1)‖:=by
     apply la2 rfl
     intro d hd
     rw [show ‖1-w^(d+1)‖=2*Real.sin (((d+1:ℕ):ℝ)*(2*Real.pi/(k:ℝ))/2) from
       x8h k (d+1) (by omega) (by have H:=Finset.mem_range.mp hd; omega)]
   _=_:=HL
theorem xd7 (k:ℕ) (hk:1<k) :
   (∑ d∈Finset.Ico 1 k,-Real.log (2*Real.sin ((d:ℝ)*(2*Real.pi/(k:ℝ))/2)))= -Real.log k:=by
 rw [sum_neg_distrib,Finset.sum_Ico_eq_sum_range]
 congr 1
 simpa only [add_comm 1] using x92 k hk
end x1
namespace x4
open Real Finset
open scoped BigOperators
theorem xay {I:Type*} [Fintype I] [LinearOrder I] [LocallyFiniteOrderTop I]
   (f:I→I→ℝ) (hd : ∀ i,f i i=0) (hs : ∀ i j,f i j=f j i)
   (p:Equiv.Perm I) :
   (∑ i,∑ j∈Finset.Ioi i,f (p i) (p j))=∑ i,∑ j∈Finset.Ioi i,f i j:=by
 have H:=qzh f hd hs
 have HP:=qzh (fun i j=>f (p i) (p j)) (fun i=>hd (p i)) (fun i j=>hs (p i) (p j))
 have EH:(∑ i,∑ j,f (p i) (p j))=∑ i,∑ j,f i j:=by
   calc
     _= ∑ i,∑ j,f (p i) j:=by
       apply la2 rfl
       intro i hi
       exact Equiv.sum_comp p (f (p i))
     _=_:=Equiv.sum_comp p (fun i=>∑ j,f i j)
 linarith only [H,HP,EH]
noncomputable def x70 {k:ℕ} (σ:ℝ) (t:Fin k→ℝ):ℝ:=
   (k:ℝ)/2*Real.log k+∑ i:Fin k,∑ j∈Finset.Ioi i,x2.z8 σ |t j-t i|
theorem x2s {k:ℕ} (σ:ℝ) (t:Fin k→ℝ) (p:Equiv.Perm (Fin k)) :
   x70 σ (t ∘ p)=x70 σ t:=by
 classical
 let f:Fin k→Fin k→ℝ:=fun i j=>if i=j then 0 else x2.z8 σ |t j-t i|
 have hd : ∀ i,f i i=0:=by intro i; simp [f]
 have hs : ∀ i j,f i j=f j i:=by
   intro i j
   by_cases h:i=j
   · subst j; rfl
   · simp [f,h,Ne.symm h,abs_sub_comm]
 have H:=xay f hd hs p
 have E1 (i:Fin k) (j:Fin k) (hj:j∈Finset.Ioi i) :
     f (p i) (p j)=x2.z8 σ |(t ∘ p) j-(t ∘ p) i|:=by
   have hne:p i≠p j:=fun he=> (Finset.mem_Ioi.mp hj).ne (p.injective he)
   simp [f,hne]
 have E2 (i:Fin k) (j:Fin k) (hj:j∈Finset.Ioi i) :
     f i j=x2.z8 σ |t j-t i|:=by simp [f,(Finset.mem_Ioi.mp hj).ne]
 have E3:(∑ i,∑ j∈Finset.Ioi i,f (p i) (p j))=
     ∑ i,∑ j∈Finset.Ioi i,x2.z8 σ |(t ∘ p) j-(t ∘ p) i|:=
   la2 rfl (fun i _=>la2 rfl (E1 i))
 have E4:(∑ i,∑ j∈Finset.Ioi i,f i j)=
     ∑ i,∑ j∈Finset.Ioi i,x2.z8 σ |t j-t i|:=
   la2 rfl (fun i _=>la2 rfl (E2 i))
 rw [E3,E4] at H
 unfold x70
 rw [H]
theorem x2g {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ) (ht:Monotone t)
   (σ:ℝ) (hσπ:σ≤Real.pi) :
   x2.rankD (gap t) (2*Real.pi/k) σ=x70 σ t:=by
 have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
 have H:=xdv t ht σ (2*Real.pi/k) hσπ (by field_simp [hk0.ne'])
 have E:=x1.xd7 k (by omega)
 change (∑ r∈Finset.Ico 1 k,x2.ell ((r:ℝ)*(2*Real.pi/k)))=-Real.log k at E
 rw [E] at H
 unfold x70
 linarith only [H]
theorem x7y {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ) :
   0≤x70 (2*Real.pi/k/100) t:=by
 obtain ⟨p,hp⟩:=x26 t
 have hk' : (4:ℝ)≤k:=by exact_mod_cast hk
 let h:=2*Real.pi/(k:ℝ)
 let σ:=h/100
 have hpos:0<h:=by dsimp [h]; positivity
 have h4:h≤Real.pi/2:=by
   dsimp [h]
   apply (div_le_iff₀ (show 0<(k:ℝ) by linarith)).mpr
   nlinarith only [la1 hk' Real.pi_pos.le]
 have hσ:0<σ:=by dsimp [σ]; positivity
 have hσh:σ≤h/2:=by dsimp [σ]; linarith
 have hσπ:σ<Real.pi:=by dsimp [σ]; linarith [la6]
 have hkh:(k:ℝ)*h=2*Real.pi:=by dsimp [h]; field_simp
 have H:=x2.xco (gap (t ∘ p)) h σ hpos hσ hσπ hσh hkh
 rw [x2g hk (t ∘ p) hp σ hσπ.le,x2s] at H
 exact H
end x4
namespace x1
open Real
end x1
namespace x4
open Finset
open scoped BigOperators
noncomputable def xn {k:ℕ} (σ:ℝ) (t:Fin k→ℝ):ℝ:=
   (k:ℝ)/2*Real.log k+(∑ i:Fin k,∑ j:Fin k,if i=j then 0 else
       x2.z8 σ (x1.cd (t i) (t j)))/2
theorem qz2 {k:ℕ} (σ:ℝ) (hσ:σ≤Real.pi) (t:Fin k→ℝ)
   (ht : ∀ i,t i∈Set.Icc (0:ℝ) (2*Real.pi)) :
   xn σ t=x70 σ t:=by
 let f:Fin k→Fin k→ℝ:=fun i j=>if i=j then 0 else x2.z8 σ (x1.cd (t i) (t j))
 have hd : ∀ i,f i i=0:=by intro i;simp [f]
 have hs : ∀ i j,f i j=f j i:=by
   intro i j
   by_cases h:i=j
   · subst j;rfl
   · simp [f,h,Ne.symm h,x1.x1v (t i) (t j)]
 have H:=qzh f hd hs
 have E (i j:Fin k) (hj:j∈Finset.Ioi i):f i j=x2.z8 σ |t j-t i|:=by
   have Hab : |t i-t j|≤2*Real.pi:=abs_le.mpr ⟨by linarith [(ht i).1,(ht j).2],by linarith [(ht i).2,(ht j).1]⟩
   unfold f
   rw [if_neg (Finset.mem_Ioi.mp hj).ne,x1.zq Hab]
   unfold x1.zk
   rcases le_total |t i-t j| (2*Real.pi-|t i-t j|) with h|h
   · rw [min_eq_left h,abs_sub_comm]
   · rw [min_eq_right h,x2.x71 hσ,abs_sub_comm]
 have HE:(∑ i:Fin k,∑ j∈Finset.Ioi i,f i j)=∑ i:Fin k,∑ j∈Finset.Ioi i,x2.z8 σ |t j-t i|:=
   la2 rfl fun i _=>la2 rfl (E i)
 rw [HE] at H
 unfold xn x70
 change _+(∑ i,∑ j,f i j)/2=_
 rw [H]
 ring
theorem z3 {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ)
   (ht : ∀ i,t i∈Set.Icc (0:ℝ) (2*Real.pi)) :
   0≤xn (2*Real.pi/k/100) t ∧
   (∑ i:Fin k,∑ j:Fin k,if i≠j ∧ x1.cd (t i) (t j)≤Real.pi/k then (1:ℝ) else 0)
     ≤16*xn (2*Real.pi/k/100) t:=by
 classical
 have hkR:(4:ℝ)≤k:=by exact_mod_cast hk
 let h:=2*Real.pi/(k:ℝ)
 let σ:=h/100
 have hh:0<h:=by dsimp [h];positivity
 have hσ:0<σ:=by dsimp [σ];positivity
 have h4:h≤Real.pi/2:=by
   dsimp [h]
   apply (div_le_iff₀ (show 0<(k:ℝ) by linarith)).mpr
   nlinarith only [la1 hkR Real.pi_pos.le]
 have hσh:σ≤h/2:=by dsimp [σ];linarith
 have hσπ:σ≤Real.pi:=by dsimp [σ];linarith [la6]
 have hkh:(k:ℝ)*h=2*Real.pi:=by dsimp [h];field_simp
 have Hd:=x7y hk t
 change 0≤x70 σ t at Hd
 change 0≤xn σ t ∧ _≤16*xn σ t
 rw [qz2 σ hσπ t ht]
 refine ⟨Hd,?_⟩
 obtain ⟨p,hp⟩:=x26 t
 let f:Fin k→Fin k→ℝ:=fun i j=>if i≠j ∧ x1.cd (t i) (t j)≤h/2 then 1 else 0
 have Hperm:(∑ i,∑ j,f i j)=∑ i,∑ j,f (p i) (p j):=by
   symm
   calc
     _=∑ i,∑ j,f (p i) j:=la2 rfl fun i _=>Equiv.sum_comp p (f (p i))
     _=_:=Equiv.sum_comp p (fun i=>∑ j,f i j)
 have f0 : ∀ i,f i i=0:=by intro i;simp [f]
 have fs : ∀ i j,f i j=f j i:=by
   intro i j
   by_cases H:i=j
   · subst j;rfl
   · simp [f,H,Ne.symm H,x1.x1v (t i) (t j)]
 have Hpair:=qzh (fun i j=>f (p i) (p j)) (fun i=>f0 (p i)) (fun i j=>fs (p i) (p j))
 rw [← Hperm] at Hpair
 have E (i j:Fin k) (hj:j∈Finset.Ioi i):f (p i) (p j)=
   if |(t ∘ p) j-(t ∘ p) i|≤h/2 ∨ 2*Real.pi-|(t ∘ p) j-(t ∘ p) i|≤h/2 then 1 else 0:=by
   have hij:=fun H=>(Finset.mem_Ioi.mp hj).ne (p.injective H)
   have Hab : |t (p i)-t (p j)|≤2*Real.pi:=
     abs_le.mpr ⟨by linarith [(ht (p i)).1,(ht (p j)).2],by linarith [(ht (p i)).2,(ht (p j)).1]⟩
   simp [f,hij,(Finset.mem_Ioi.mp hj).ne,x1.zq Hab,x1.zk,min_le_iff,abs_sub_comm (t (p i)) (t (p j))]
 have HE:(∑ i,∑ j∈Finset.Ioi i,f (p i) (p j))=
   ∑ i:Fin k,∑ j∈Finset.Ioi i,if |(t ∘ p) j-(t ∘ p) i|≤h/2 ∨ 2*Real.pi-|(t ∘ p) j-(t ∘ p) i|≤h/2 then (1:ℝ) else 0:=
   la2 rfl fun i _=>la2 rfl (E i)
 rw [HE] at Hpair
 have H:=x9z (t ∘ p) hp h σ hk hh h4 hσ hσh hkh
 rw [x2g hk (t ∘ p) hp σ hσπ,x2s] at H
 have Eh:h/2=Real.pi/(k:ℝ):=by dsimp [h];ring
 change (∑ i,∑ j,if i≠j ∧ x1.cd (t i) (t j)≤Real.pi/k then (1:ℝ) else 0)≤_
 rw [← Eh]
 change (∑ i,∑ j,f i j)≤_
 rw [Hpair]
 linarith only [H]
end x4
end
section
open Finset Matrix
open scoped BigOperators ComplexConjugate
open Finset
open scoped BigOperators
namespace x5
theorem x9s {I:Type*} [Fintype I] [DecidableEq I]
   (marked:Finset I) (r:I→I→ℝ) (hr : ∀ i j,r i j=r j i) :
   (∑ i:I,∑ j:I,((if i∈marked then (1:ℝ) else 0)+(if j∈marked then 1 else 0))*r i j)
     =2*(∑ i∈marked,∑ j:I,r i j):=by
 classical
 simp only [add_mul,la5]
 have H (i j:I):(if i∈marked then (1:ℝ) else 0)*r i j=if i∈marked then r i j else 0:=by split_ifs<;> ring
 have H' (i j:I):(if j∈marked then (1:ℝ) else 0)*r i j=if j∈marked then r i j else 0:=by split_ifs<;> ring
 simp_rw [H,H']
 have E1:(∑ i:I,∑ j:I,if i∈marked then r i j else 0)=∑ i∈marked,∑ j:I,r i j:=by
   have H0 (i:I):(∑ j:I,if i∈marked then r i j else 0)=if i∈marked then (∑ j:I,r i j) else 0:=by
     split_ifs<;> simp
   simp_rw [H0]
   rw [← sum_filter,show (univ.filter fun i=>i∈marked)=marked by ext i;simp]
 have E2:(∑ i:I,∑ j:I,if j∈marked then r i j else 0)=
     ∑ i∈marked,∑ j:I,r i j:=by
   rw [sum_comm]
   have H0 (i j:I):(if i∈marked then r j i else 0)=if i∈marked then r i j else 0:=by rw [hr j i]
   simp_rw [H0]
   exact E1
 rw [E1,E2]
 ring
theorem xbq {I:Type*} [Fintype I] (g:I→I→ℝ) (e:I→ℝ)
   (hg : ∀ i j,g i j= -g j i) :
   (∑ i:I,∑ j:I,g i j*(e j-e i))/2=∑ i:I,e i*(∑ j:I,g j i):=by
 have H:(∑ i:I,∑ j:I,g i j*e i)= -(∑ i:I,∑ j:I,g i j*e j):=by
   rw [sum_comm]
   simp only [← sum_neg_distrib]
   apply la2 rfl
   intro i hi
   apply la2 rfl
   intro j hj
   rw [hg j i]
   ring
 simp_rw [mul_sub,lad]
 rw [H]
 have E:(∑ i:I,∑ j:I,g i j*e j)=∑ i:I,e i*(∑ j:I,g j i):=by
   rw [sum_comm]
   apply la2 rfl
   intro i hi
   rw [mul_sum]
   apply la2 rfl
   intro j hj
   ring
 rw [E]
 ring
theorem x7z {I:Type*} [Fintype I] [DecidableEq I]
   (marked:Finset I) (e:I→ℝ) (L N g r:I→I→ℝ) (D:ℝ)
   (hg : ∀ i j,g i j= -g j i) (hr : ∀ i j,r i j=r j i)
   (hLocal : ∀ i j,L i j≤N i j+g i j*(e j-e i)+
     20*(((if i∈marked then (1:ℝ) else 0)+(if j∈marked then 1 else 0))*r i j))
   (hNear:(∑ i:I,(∑ j:I,g j i)*e i)+(∑ i:I,∑ j:I,N i j)/2≤64*D)
   (hFar:(∑ i∈marked,∑ j:I,r i j)≤280*D) :
   (∑ i:I,∑ j:I,L i j)/2≤5664*D:=by
 have H:=la3 (s:=univ) (fun i _=>la3 (s:=univ) (fun j _=>hLocal i j))
 simp_rw [la5,← mul_sum] at H
 have HL:=xbq g e hg
 have HR:=x9s marked r hr
 rw [HR] at H
 have HE:(∑ i:I,(∑ j:I,g j i)*e i)=∑ i:I,e i*(∑ j:I,g j i):=by
   apply la2 rfl
   intro i hi
   ring
 rw [HE,← HL] at hNear
 linarith only [H,hNear,hFar]
end x5
end
section
open Finset
open scoped BigOperators ComplexConjugate
open Real Complex Finset
open scoped BigOperators ComplexConjugate
namespace x1
theorem x2j (t:ℝ) : ‖phase t‖=1:=by
 simp [phase,Complex.norm_exp,Complex.mul_re]
theorem x3s (t u:ℝ):phase t*phase u=phase (t+u):=by
 unfold phase
 rw [← Complex.exp_add,Complex.ofReal_add]
 congr 1
 ring
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
end x1
namespace x1
open Real Complex
open scoped ComplexConjugate
theorem x8f (a:ℤ):phase (2*Real.pi*(a:ℝ))=1:=by
 unfold phase
 have E:Complex.I*((2*Real.pi*(a:ℝ):ℝ):ℂ)=(a:ℂ)*(2*Real.pi*Complex.I):=by push_cast; ring
 rw [E,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
theorem xdd (t u:ℝ) : ‖phase t-phase u‖=2*Real.sin (cd t u/2):=by
 let a:=round ((2*Real.pi)⁻¹*(t-u))
 let w:=t-u-(a:ℝ)*(2*Real.pi)
 have H:cd t u=|w|:=by
   unfold cd w a
   exact AddCircle.norm_eq (2*Real.pi)
 have Hw : |w|≤Real.pi:=by rw [← H]; exact x63 t u
 have E:phase (t-u)=phase w:=by
   have H0:t-u=w+2*Real.pi*(a:ℝ):=by dsimp [w]; ring
   rw [H0,← x3s,x8f,mul_one]
 have F:phase t-phase u=phase u*(phase (t-u)-1):=by
   rw [mul_sub,x3s,show u+(t-u)=t by ring,mul_one]
 rw [F,norm_mul,x2j,one_mul,E,H]
 unfold phase
 rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
 congr 1
 rcases le_total 0 w with h|h
 · rw [abs_of_nonneg h,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_le.mp Hw]))]
 · rw [abs_of_nonpos h,show -w/2=-(w/2) by ring,Real.sin_neg]
   have hs:Real.sin (w/2)≤0:=by
     have H:=Real.sin_nonneg_of_nonneg_of_le_pi (x:=-(w/2)) (by linarith) (by linarith [(abs_le.mp Hw).1,la6])
     rw [Real.sin_neg] at H
     linarith
   rw [abs_of_nonpos hs]
end x1
namespace x2
open Real Set
end x2
namespace x4
open Finset
open scoped BigOperators
end x4
namespace x9
open Finset
open scoped BigOperators
noncomputable def zr {k:ℕ} (z:Fin k → ℂ):ℝ:=
 (k:ℝ)/2*Real.log k - ∑ i:Fin k,∑ j ∈ Finset.Ioi i,Real.log ‖z j-z i‖
end x9
namespace x5
open Finset
open scoped BigOperators
theorem x8p {k:ℕ} (t:Fin k→ℝ) :
   x9.zr (fun i=>x1.phase (t i))=
     (k:ℝ)/2*Real.log k+(∑ i:Fin k,∑ j:Fin k,if i=j then 0 else
       x2.ell (x1.cd (t i) (t j)))/2:=by
 let f:Fin k→Fin k→ℝ:=fun i j=>if i=j then 0 else x2.ell (x1.cd (t i) (t j))
 have hd : ∀ i,f i i=0:=by intro i;simp [f]
 have hs : ∀ i j,f i j=f j i:=by
   intro i j
   by_cases H:i=j
   · subst j;rfl
   · simp [f,H,Ne.symm H,x1.x1v (t i) (t j)]
 have H:=x4.qzh f hd hs
 have E (i j:Fin k) (hj:j∈Finset.Ioi i):f i j= -Real.log ‖x1.phase (t j)-x1.phase (t i)‖:=by
   unfold f x2.ell
   rw [if_neg (Finset.mem_Ioi.mp hj).ne,x1.xdd,x1.x1v (t j) (t i)]
 have HE:(∑ i:Fin k,∑ j∈Finset.Ioi i,f i j)= -(∑ i:Fin k,∑ j∈Finset.Ioi i,
     Real.log ‖x1.phase (t j)-x1.phase (t i)‖):=by
   simp only [← sum_neg_distrib]
   exact la2 rfl fun i _=>la2 rfl (E i)
 rw [HE] at H
 unfold x9.zr
 change (k:ℝ)/2*Real.log k - _=(k:ℝ)/2*Real.log k+(∑ i,∑ j,f i j)/2
 rw [H]
 ring
theorem x4e {k:ℕ} (t e:Fin k→ℝ) (σ:ℝ) :
   x9.zr (fun i=>x1.phase (t i+e i))-
     ((k:ℝ)/2*Real.log k+(∑ i:Fin k,∑ j:Fin k,if i=j then 0 else
       x2.z8 σ (x1.cd (t i) (t j)))/2)=
     (∑ i:Fin k,∑ j:Fin k,if i=j then 0 else
       x2.ell (x1.cd (t i+e i) (t j+e j))-x2.z8 σ (x1.cd (t i) (t j)))/2:=by
 rw [x8p]
 have H (i j:Fin k):(if i=j then 0 else
     x2.ell (x1.cd (t i+e i) (t j+e j))-x2.z8 σ (x1.cd (t i) (t j)))=
     (if i=j then 0 else x2.ell (x1.cd (t i+e i) (t j+e j)))-
     (if i=j then 0 else x2.z8 σ (x1.cd (t i) (t j))):=by
   split_ifs<;> ring
 simp_rw [H,lad]
 ring
end x5
namespace x1
open Finset Real
theorem xao {t u:ℝ} (h:0<cd t u):phase t≠phase u:=by
 intro E
 have H:=xdd t u
 rw [E,sub_self,norm_zero] at H
 have Hs:=Real.sin_pos_of_pos_of_lt_pi (show 0<cd t u/2 by positivity)
   (show cd t u/2<Real.pi by linarith [x63 t u,la6])
 linarith
end x1
end
section
open Finset Matrix
open scoped BigOperators ComplexConjugate
open Real Complex Finset
open scoped BigOperators ComplexConjugate
namespace x1
theorem x5s (t:ℝ) (n:ℕ):phase t ^ n=phase ((n:ℝ)*t):=by
 unfold phase
 rw [← Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
noncomputable def x1x (k:ℕ) (t:ℝ) (i:Fin k):ℂ:=
 (((Real.sqrt (k:ℝ))⁻¹:ℝ):ℂ)*phase t^i.val
end x1
open Matrix Finset Complex
open scoped BigOperators
namespace x7
noncomputable def frob2 {I J:Type*} [Fintype I] [Fintype J] (A:Matrix I J ℂ):ℝ:=
 (Matrix.trace (Aᴴ* A)).re
theorem x1b {I J:Type*} [Fintype I] [Fintype J] (A:Matrix I J ℂ) :
   frob2 A= ∑ i,∑ j,Complex.normSq (A i j):=by
 unfold frob2 Matrix.trace
 rw [Complex.re_sum,Finset.sum_comm]
 apply la2 rfl
 intro i hi
 rw [Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
 apply la2 rfl
 intro j hj
 rw [Matrix.conjTranspose_apply,mul_comm,Complex.star_def,Complex.mul_conj]
 simp
theorem xet {I J:Type*} [Fintype I] [Fintype J] (X Y:Matrix I J ℂ) :
   frob2 (X+Y)≤ 2*(frob2 X+frob2 Y):=by
 rw [x1b,x1b,x1b,← la5,Finset.mul_sum]
 apply la3
 intro i hi
 rw [← la5,Finset.mul_sum]
 apply la3
 intro j hj
 simp only [Matrix.add_apply]
 have H:=norm_add_le (X i j) (Y i j)
 have he:=pow_le_pow_left₀ (norm_nonneg _) H 2
 rw [← Complex.sq_norm,← Complex.sq_norm,← Complex.sq_norm]
 nlinarith [sq_nonneg (‖X i j‖-‖Y i j‖)]
theorem frob_right {I:Type*} [Fintype I] [DecidableEq I] (X U:Matrix I I ℂ)
   (hu:Uᴴ*U=1):frob2 (X*Uᴴ)=frob2 X:=by
 unfold frob2
 rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
 have e:U*Xᴴ*(X*Uᴴ)=U*(Xᴴ*X)*Uᴴ:=by simp [Matrix.mul_assoc]
 rw [e,Matrix.trace_mul_cycle,hu,Matrix.one_mul]
end x7
open Matrix Finset Complex
open scoped BigOperators ComplexOrder ComplexConjugate
namespace x9
noncomputable def frob2 {m n:Type*} [Fintype m] [Fintype n] (A:Matrix m n ℂ):ℝ:=
 (Matrix.trace (Aᴴ* A)).re
theorem xd6 (x:ℝ) (hx:0< x) :
   (Real.sqrt x - 1)^2≤ x-1-Real.log x:=by
 have hp:=Real.sqrt_pos.2 hx
 have h:=Real.log_le_sub_one_of_pos hp
 have logeq:2*Real.log (Real.sqrt x)=Real.log x:=by rw [Real.log_sqrt hx.le]; ring
 nlinarith [Real.sq_sqrt hx.le]
theorem xdh {I:Type*} [Fintype I] [DecidableEq I]
   (B:Matrix I I ℂ) (eig:I → ℝ) (hp : ∀ i,0< eig i)
   (hGram:Bᴴ*B=Matrix.diagonal (fun i=> (eig i:ℂ))) :
   ∃ C:Matrix I I ℂ,Cᴴ*C=1 ∧ frob2 (B-C)= ∑ i,(Real.sqrt (eig i)-1)^2:=by
 classical
 let R:Matrix I I ℂ:=Matrix.diagonal (fun i=> ((Real.sqrt (eig i))⁻¹:ℝ))
 have hR:Rᴴ=R:=by
   ext i j
   by_cases h:i=j
   · subst j; simp [R]
   · simp [R,h,Ne.symm h]
 let C:=B*R
 have hC:Cᴴ*C=1:=by
   dsimp [C]
   rw [Matrix.conjTranspose_mul,hR,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ B R,hGram]
   unfold R
   rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
   ext i j
   by_cases h:i=j
   · subst j
     simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
     have hsq:=Real.sq_sqrt (hp i).le
     have hn:=(Real.sqrt_pos.2 (hp i)).ne'
     norm_cast
     field_simp [hn]
     nlinarith
   · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
 refine ⟨C,hC,?_⟩
 let T:Matrix I I ℂ:=Matrix.diagonal (fun i=> ((1-(Real.sqrt (eig i))⁻¹:ℝ):ℂ))
 have hT:T=1-R:=by
   ext i j
   by_cases h:i=j
   · subst j; simp [T,R]
   · simp [T,R,h]
 have hTs:Tᴴ=T:=by
   ext i j
   by_cases h:i=j
   · subst j; simp [T]
   · simp [T,h,Ne.symm h]
 have hBT:B-C=B*T:=by rw [hT,mul_sub,mul_one]
 rw [hBT]
 unfold frob2
 rw [Matrix.conjTranspose_mul,hTs,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ B T,hGram]
 unfold T
 rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
 rw [Complex.re_sum]
 apply la2 rfl
 intro i hi
 simp only [Pi.mul_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
 have hsq:=Real.sq_sqrt (hp i).le
 have hn:=(Real.sqrt_pos.2 (hp i)).ne'
 field_simp [hn]
 nlinarith
theorem frob_right {I:Type*} [Fintype I] [DecidableEq I] (X U:Matrix I I ℂ)
   (hU:Uᴴ*U=1) :
   frob2 (X*Uᴴ)=frob2 X:=by
 unfold frob2
 rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
 have e:U*Xᴴ*(X*Uᴴ)=U*(Xᴴ*X)*Uᴴ:=by simp [Matrix.mul_assoc]
 rw [e,Matrix.trace_mul_cycle,hU,Matrix.one_mul]
set_option maxHeartbeats 600000 in
theorem xe0 {I:Type*} [Fintype I] [DecidableEq I] (A:Matrix I I ℂ)
   (hp:(Aᴴ*A).PosDef) :
   ∃ Q:Matrix I I ℂ,Qᴴ*Q=1 ∧
     frob2 (A-Q)= ∑ i,(Real.sqrt (hp.isHermitian.eigenvalues i)-1)^2:=by
 classical
 let U:Matrix I I ℂ:=hp.isHermitian.eigenvectorUnitary
 have hU1:Uᴴ*U=1:=Unitary.coe_star_mul_self hp.isHermitian.eigenvectorUnitary
 have hU2:U*Uᴴ=1:=Unitary.coe_mul_star_self hp.isHermitian.eigenvectorUnitary
 let B:=A*U
 have hGram:Bᴴ*B=Matrix.diagonal (fun i=> (hp.isHermitian.eigenvalues i:ℂ)):=by
   dsimp [B]
   rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A U]
   have H:=hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
   simpa [U,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,Matrix.mul_assoc,Function.comp_def] using H
 obtain ⟨C,hC,hDist⟩:=xdh B _ (fun i=> hp.eigenvalues_pos i) hGram
 let Q:=C*Uᴴ
 have hQ:Qᴴ*Q=1:=by
   dsimp [Q]
   rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
     ← Matrix.mul_assoc Cᴴ C Uᴴ,hC,Matrix.one_mul,hU2]
 refine ⟨Q,hQ,?_⟩
 have eq:A-Q=(B-C)*Uᴴ:=by
   dsimp [Q,B]
   rw [sub_mul,Matrix.mul_assoc A U Uᴴ,hU2,Matrix.mul_one]
 rw [eq,frob_right _ _ hU1,hDist]
theorem xax {I:Type*} [Fintype I] [DecidableEq I] (A:Matrix I I ℂ)
   (hp:(Aᴴ*A).PosDef) (htrace:frob2 A=Fintype.card I) :
   ∃ Q:Matrix I I ℂ,Qᴴ*Q=1 ∧
     frob2 (A-Q)≤ -∑ i,Real.log (hp.isHermitian.eigenvalues i):=by
 classical
 obtain ⟨Q,hQ,hDist⟩:=xe0 A hp
 refine ⟨Q,hQ,?_⟩
 rw [hDist]
 have htr:=congrArg Complex.re hp.isHermitian.trace_eq_sum_eigenvalues
 rw [Complex.re_sum] at htr
 have hsum : ∑ i,hp.isHermitian.eigenvalues i=(Fintype.card I:ℝ):=
   htr.symm.trans htrace
 calc
   _≤ ∑ i,(hp.isHermitian.eigenvalues i-1-Real.log (hp.isHermitian.eigenvalues i)):=
     la3 fun i _=> xd6 _ (hp.eigenvalues_pos i)
   _=_:=by rw [lad,lad,hsum,la9,
     Finset.card_univ,la4,mul_one,sub_self,zero_sub]
theorem xbb {I:Type*} [Fintype I] [DecidableEq I]
   (A:Matrix I I ℂ) (hdet:A.det≠ 0):(Aᴴ*A).PosDef:=by
 have hps:=Matrix.posSemidef_conjTranspose_mul_self A
 apply hps.isHermitian.posDef_iff_eigenvalues_pos.mpr
 intro i
 have hn:=hps.eigenvalues_nonneg i
 by_contra! h
 have hz:hps.isHermitian.eigenvalues i=0:=le_antisymm h hn
 have hd:(Aᴴ*A).det≠ 0:=by
   rw [Matrix.det_mul,Matrix.det_conjTranspose]
   exact mul_ne_zero (star_ne_zero.mpr hdet) hdet
 apply hd
 rw [hps.isHermitian.det_eq_prod_eigenvalues]
 exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz])
theorem xbd {I:Type*} [Fintype I] [DecidableEq I]
   (A:Matrix I I ℂ) (hdet:A.det≠ 0) (htrace:frob2 A=Fintype.card I) :
   ∃ Q:Matrix I I ℂ,Qᴴ*Q=1 ∧ frob2 (A-Q)≤ -2*Real.log ‖A.det‖:=by
 classical
 have hp:=xbb A hdet
 obtain ⟨Q,hQ,hLoss⟩:=xax A hp htrace
 refine ⟨Q,hQ,hLoss.trans_eq ?_⟩
 have H:=hp.isHermitian.det_eq_prod_eigenvalues
 rw [Matrix.det_mul,Matrix.det_conjTranspose,mul_comm (star A.det),Complex.star_def,Complex.mul_conj,
   ← Complex.sq_norm] at H
 have H1:((∏ i,hp.isHermitian.eigenvalues i:ℝ):ℂ)=
     ∏ i,(hp.isHermitian.eigenvalues i:ℂ):=
   Complex.ofReal_prod (s:=Finset.univ) hp.isHermitian.eigenvalues
 have hprod : ∏ i,hp.isHermitian.eigenvalues i= ‖A.det‖^2:=by
   exact (Complex.ofReal_injective (H.trans H1.symm)).symm
 have hlog:=Real.log_prod (s:=Finset.univ) (f:=hp.isHermitian.eigenvalues) (fun i _=> (hp.eigenvalues_pos i).ne')
 rw [hprod,Real.log_pow] at hlog
 norm_num at hlog
 rw [← hlog]
 ring
noncomputable def qzl {k:ℕ} (z:Fin k → ℂ):Matrix (Fin k) (Fin k) ℂ:=
 (((Real.sqrt (k:ℝ))⁻¹:ℝ):ℂ) • Matrix.vandermonde z
theorem x7h {k:ℕ} (z:Fin k → ℂ) (i j:Fin k) :
   qzl z i j=(((Real.sqrt (k:ℝ))⁻¹:ℝ):ℂ)* z i ^ j.val:=by
 simp [qzl,Matrix.vandermonde_apply,smul_eq_mul]
theorem xci {k:ℕ} (hk:0<k) (z:Fin k → ℂ) (hz : ∀ i,‖z i‖=1) :
   frob2 (qzl z)=k:=by
 have hk' : 0< (k:ℝ):=by exact_mod_cast hk
 have hs:0< Real.sqrt (k:ℝ):=Real.sqrt_pos.2 hk'
 have H (i j:Fin k):Complex.normSq (qzl z i j)=1/(k:ℝ):=by
   rw [x7h,Complex.normSq_mul,Complex.normSq_ofReal,← Complex.sq_norm,norm_pow,hz,one_pow,one_pow,mul_one]
   rw [← pow_two,inv_pow,Real.sq_sqrt hk'.le,one_div]
 unfold frob2 Matrix.trace
 rw [Complex.re_sum]
 have E (i:Fin k):(((qzl z)ᴴ*qzl z) i i).re=1:=by
   rw [Matrix.mul_apply,Complex.re_sum]
   simp only [Matrix.conjTranspose_apply,Complex.star_def]
   have hb (j:Fin k):(conj (qzl z j i)*qzl z j i).re=1/(k:ℝ):=by
     rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,H]
   simp_rw [hb]
   rw [la9,Finset.card_univ,lac,la4]
   field_simp [hk'.ne']
 simp_rw [Matrix.diag_apply,E]
 simp
theorem x7v {k:ℕ} (hk:0<k) (z:Fin k → ℂ)
   (hinj:Function.Injective z):(qzl z).det≠ 0:=by
 have hv:=Matrix.det_vandermonde_ne_zero_iff.mpr hinj
 have hs:0< Real.sqrt (k:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hk)
 unfold qzl
 rw [Matrix.det_smul,lac]
 exact mul_ne_zero (pow_ne_zero _ (by positivity)) hv
theorem xal {k:ℕ} (hk:0<k) (z:Fin k → ℂ)
   (hinj:Function.Injective z) :
   Real.log ‖(qzl z).det‖ = -zr z:=by
 have hk' : 0< (k:ℝ):=by exact_mod_cast hk
 have hs:0< Real.sqrt (k:ℝ):=Real.sqrt_pos.2 hk'
 have hv:=Matrix.det_vandermonde_ne_zero_iff.mpr hinj
 have hn : ∀ i:Fin k,∀ j ∈ Finset.Ioi i,‖z j-z i‖ ≠ 0:=by
   intro i j hj
   exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h=> (Finset.mem_Ioi.mp hj).ne (hinj h).symm))
 unfold qzl zr
 rw [Matrix.det_smul,lac,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
     abs_of_pos (inv_pos.mpr hs),
     Real.log_mul (pow_ne_zero _ (inv_ne_zero hs.ne')) (norm_ne_zero_iff.mpr hv),
     Real.log_pow,Real.log_inv,Real.log_sqrt hk'.le,Matrix.det_vandermonde,norm_prod]
 simp_rw [norm_prod]
 rw [Real.log_prod (fun i _=> Finset.prod_ne_zero_iff.mpr (hn i))]
 simp_rw [Real.log_prod (hn _)]
 ring
theorem x5c {k:ℕ} (hk:0<k) (z:Fin k → ℂ)
   (hz : ∀ i,‖z i‖=1) (hinj:Function.Injective z) :
   ∃ Q:Matrix (Fin k) (Fin k) ℂ,Qᴴ*Q=1 ∧
     frob2 (qzl z-Q)≤ 2*zr z:=by
 obtain ⟨Q,hQ,h⟩:=xbd (qzl z)
   (x7v hk z hinj) (by rw [xci hk z hz,lac])
 rw [xal hk z hinj] at h
 exact ⟨Q,hQ,by linarith⟩
end x9
namespace x1
open Matrix Complex Finset
open scoped BigOperators ComplexConjugate
theorem x8e (t u:ℝ) : ‖phase t-phase u‖ ≤ |t-u|:=by
 have E:phase t-phase u=phase u*(phase (t-u)-1):=by
   rw [mul_sub,x3s,show u+(t-u)=t by ring,mul_one]
 rw [E,norm_mul,x2j,one_mul]
 simpa [phase,Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=t-u))
theorem xdy {k:ℕ} (hk:0<k) (t e:ℝ) :
   (∑ j:Fin k,Complex.normSq (x1x k (t+e) j-x1x k t j))≤(k:ℝ)^2*e^2:=by
 have hk' : (0:ℝ)<k:=by exact_mod_cast hk
 have E (j:Fin k):Complex.normSq (x1x k (t+e) j-x1x k t j)≤ (k:ℝ)*e^2:=by
   let a:ℂ:=(((Real.sqrt (k:ℝ))⁻¹:ℝ):ℂ)
   unfold x1x
   change Complex.normSq (a*phase (t+e)^j.val-a*phase t^j.val)≤_
   rw [← mul_sub,Complex.normSq_mul,x5s,x5s]
   have H:=x8e ((j.val:ℝ)*(t+e)) ((j.val:ℝ)*t)
   have J:((j.val:ℝ)*(t+e)-(j.val:ℝ)*t)=(j.val:ℝ)*e:=by ring
   rw [J,abs_mul,abs_of_nonneg (show 0≤(j.val:ℝ) by positivity)] at H
   have H2:=pow_le_pow_left₀ (norm_nonneg _) H 2
   rw [Complex.sq_norm] at H2
   have hj:(j.val:ℝ)≤k:=by exact_mod_cast j.isLt.le
   have H3:=pow_le_pow_left₀ (show 0≤(j.val:ℝ) by positivity) hj 2
   have H4:=la1 H3 (sq_nonneg e)
   have H5:Complex.normSq (phase ((j.val:ℝ)*(t+e))-phase ((j.val:ℝ)*t))≤(k:ℝ)^2*e^2:=by
     rw [mul_pow,sq_abs] at H2
     linarith only [H2,H4]
   have Ha:Complex.normSq a=(k:ℝ)⁻¹:=by
     unfold a
     rw [Complex.normSq_ofReal,← pow_two,inv_pow,Real.sq_sqrt hk'.le]
   rw [Ha]
   apply (la0 H5 (inv_nonneg.mpr hk'.le)).trans
   apply le_of_eq
   field_simp [hk'.ne']
 have S:=la3 (s:=univ) (fun j _=>E j)
 simp only [la9,card_univ,lac,la4] at S
 nlinarith only [S]
noncomputable def qzw {k:ℕ} (t:Fin k→ℝ):Matrix (Fin k) (Fin k) ℂ:=
 fun i j=>x1x k (t i) j
theorem x6t {k:ℕ} (t:Fin k→ℝ) :
   qzw t=x9.qzl (fun i=>phase (t i)):=by
 ext i j
 rw [x9.x7h]
 rfl
theorem xd1 {k:ℕ} (hk:0<k) (t e:Fin k→ℝ) (marked:Finset (Fin k))
   (σ:ℝ) (hσ:0≤σ) (hσ' : (k:ℝ)^2*σ^2≤1)
   (he : ∀ i,|e i|≤σ) (he0 : ∀ i,i∉marked→e i=0) :
   x7.frob2 (qzw (fun i=>t i+e i)-qzw t)≤(marked.card:ℝ):=by
 classical
 rw [x7.x1b]
 have H (i:Fin k):(∑ j:Fin k,Complex.normSq ((qzw (fun i=>t i+e i)-qzw t) i j))≤
     if i∈marked then (1:ℝ) else 0:=by
   by_cases hm:i∈marked
   · rw [if_pos hm]
     change (∑ j:Fin k,Complex.normSq (x1x k (t i+e i) j-x1x k (t i) j))≤1
     have H1:=xdy hk (t i) (e i)
     have H2:=la0 (pow_le_pow_left₀ (abs_nonneg _) (he i) 2)
       (sq_nonneg (k:ℝ))
     rw [sq_abs] at H2
     linarith only [H1,H2,hσ']
   · rw [if_neg hm]
     simp [qzw,Matrix.sub_apply,he0 i hm]
 apply (la3 (s:=univ) (fun i _=>H i)).trans
 rw [← sum_filter]
 simp
theorem x4q {k:ℕ} (hk:0<k) (t e:Fin k→ℝ)
   (marked:Finset (Fin k)) (σ D:ℝ) (hD:0≤D) (hσ:0≤σ)
   (hσ' : (k:ℝ)^2*σ^2≤1) (he : ∀ i,|e i|≤σ) (he0 : ∀ i,i∉marked→e i=0)
   (hcard:(marked.card:ℝ)≤16*D)
   (hinj:Function.Injective (fun i=>phase (t i+e i)))
   (hdefect:x9.zr (fun i=>phase (t i+e i))≤5665*D) :
   ∃ Q:Matrix (Fin k) (Fin k) ℂ,Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ x7.frob2 (qzw t-Q)≤30000*D:=by
 obtain ⟨Q,hQ,hQdef⟩:=x9.x5c hk (fun i=>phase (t i+e i))
   (fun i=>x2j _) hinj
 refine ⟨Q,hQ,mul_eq_one_comm.mp hQ,?_⟩
 have Hrow:=xd1 hk t e marked σ hσ hσ' he he0
 have Hflip:x7.frob2 (qzw t-qzw (fun i=>t i+e i))=
     x7.frob2 (qzw (fun i=>t i+e i)-qzw t):=by
   rw [x7.x1b,x7.x1b]
   apply la2 rfl
   intro i hi
   apply la2 rfl
   intro j hj
   rw [Matrix.sub_apply,Matrix.sub_apply,← neg_sub,Complex.normSq_neg]
 have Htriangle:=x7.xet (qzw t-qzw (fun i=>t i+e i))
   (qzw (fun i=>t i+e i)-Q)
 rw [show qzw t-qzw (fun i=>t i+e i)+(qzw (fun i=>t i+e i)-Q)=qzw t-Q by abel,
     Hflip,x6t (fun i=>t i+e i)] at Htriangle
 have hQdef' : x7.frob2 (x9.qzl (fun i=>phase (t i+e i))-Q)≤
     2*x9.zr (fun i=>phase (t i+e i)):=hQdef
 rw [x6t (fun i=>t i+e i)] at Hrow
 linarith only [Htriangle,Hrow,hcard,hQdef',hdefect,hD]
end x1
end
section
open Finset Matrix
open scoped BigOperators ComplexConjugate
namespace x5
open Finset
open scoped BigOperators
theorem x3v {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ)
   (ht : ∀ i,t i∈Set.Ico (0:ℝ) (2*Real.pi)) :
   let σ:=2*Real.pi/k/100
   let D:=x4.xn σ t
   ∃ (marked:Finset (Fin k)) (e:Fin k→ℝ),
     (∀ i,|e i|≤σ) ∧ (∀ i,i∉marked→e i=0) ∧
     (marked.card:ℝ)≤16*D ∧
     Function.Injective (fun i=>x1.phase (t i+e i)) ∧
     x9.zr (fun i=>x1.phase (t i+e i))≤5665*D:=by
 classical
 let σ:=2*Real.pi/(k:ℝ)/100
 let D:=x4.xn σ t
 change ∃ (marked:Finset (Fin k)) (e:Fin k→ℝ),_
 have hkR:(4:ℝ)≤k:=by exact_mod_cast hk
 have hk0:0<(k:ℝ):=by linarith
 have hσ:0<σ:=by dsimp [σ];positivity
 have hσ4:4*σ≤Real.pi:=by
   dsimp [σ]
   have H:=(div_le_iff₀ hk0).mpr (show 2*Real.pi≤Real.pi*(k:ℝ) by nlinarith [la6])
   linarith [la6]
 have h4σ:4*σ≤Real.pi/(k:ℝ):=by
   dsimp [σ]
   rw [show 2*Real.pi/(k:ℝ)=2*(Real.pi/k) by ring]
   linarith only [div_pos la6 hk0]
 have htR (i:Fin k):t i∈Set.Icc (0:ℝ) (2*Real.pi):=⟨(ht i).1,(ht i).2.le⟩
 have Hrank:=x4.z3 hk t htR
 change 0≤D ∧ (∑ i:Fin k,∑ j:Fin k,if i≠j ∧ x1.cd (t i) (t j)≤Real.pi/k then (1:ℝ) else 0)≤16*D at Hrank
 let marked:=(univ:Finset (Fin k)).filter (fun i=>∃ j:Fin k,i≠j ∧ x1.cd (t i) (t j)<σ)
 have hmarked:(marked.card:ℝ)≤16*D:=by
   apply le_trans _ Hrank.2
   apply x3e marked (fun i j=>i≠j ∧ x1.cd (t i) (t j)≤Real.pi/k)
   intro i hi
   obtain ⟨j,hij,hj⟩:=(mem_filter.mp hi).2
   exact ⟨j,hij,hj.le.trans (by linarith)⟩
 have hbase (i j:Fin k) (hi:i∉marked) (hj:j∉marked) (hij:i≠j) :
     σ≤x1.cd (t i) (t j):=by
   by_contra H
   exact hi (mem_filter.mpr ⟨mem_univ _,j,hij,lt_of_not_ge H⟩)
 let N:=4*k+2
 let δ:=σ/(N:ℝ)
 let c:Fin k→ℝ:=fun i=>∑ j:Fin k,x3l t σ j i
 have hN:4≤N:=by dsimp [N];omega
 have hN0:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
 have hδ:0<δ:=by dsimp [δ];positivity
 have hσδ:σ=δ*(N:ℝ):=by dsimp [δ];field_simp
 have hsmall:2*(N:ℝ)*δ≤Real.pi:=by
   rw [show 2*(N:ℝ)*δ=2*(δ*(N:ℝ)) by ring,← hσδ]
   linarith
 have hR:2*Fintype.card (Fin k)≤N:=by simp [N];omega
 obtain ⟨e,he,he0,hsep,hCost⟩:=xa5 marked t c N σ δ hN hδ hsmall hσδ hσ4 hR hbase
 have HNear:(∑ i:Fin k,∑ j:Fin k,if i≠j ∧ x1.cd (t i) (t j)≤4*σ then (1:ℝ) else 0)≤16*D:=by
   apply le_trans _ Hrank.2
   apply la3
   intro i hi
   apply la3
   intro j hj
   split_ifs with H H'
   · norm_num
   · exact False.elim (H' ⟨H.1,H.2.trans h4σ⟩)
   · norm_num
   · norm_num
 have hCost' : (∑ i:Fin k,c i*e i)+(∑ i:Fin k,∑ j:Fin k,x3m t e σ i j)/2≤64*D:=by
   change (∑ i:Fin k,c i*e i)+(∑ i:Fin k,∑ j:Fin k,x3m t e σ i j)/2≤8*((∑ i:Fin k,∑ j:Fin k,if i≠j ∧ x1.cd (t i) (t j)≤4*σ then (1:ℝ) else 0)/2) at hCost
   linarith only [hCost,HNear]
 let K:=4*k
 have hK:0<K:=by dsimp [K];omega
 letI:NeZero K:=⟨hK.ne'⟩
 have hw:qz8 K=Real.pi/(2*(k:ℝ)):=by
   unfold K qz8
   push_cast
   field_simp [hk0.ne']
   <;> ring
 have hσw:σ≤qz8 K:=by
   rw [hw]
   dsimp [σ]
   rw [show 2*Real.pi/(k:ℝ)=2*(Real.pi/k) by ring,show Real.pi/(2*(k:ℝ))=Real.pi/k/2 by ring]
   linarith only [div_pos la6 hk0]
 have hW:qz8 K≤Real.pi/k:=by
   rw [hw]
   rw [show Real.pi/(2*(k:ℝ))=Real.pi/k/2 by ring]
   linarith [div_pos la6 hk0]
 have HCell:(∑ i:Fin k,∑ j:Fin k,if i≠j ∧ x1.cd (t i) (t j)≤qz8 K then (1:ℝ) else 0)≤16*D:=by
   apply le_trans _ Hrank.2
   apply la3
   intro i hi
   apply la3
   intro j hj
   split_ifs with H H'
   · norm_num
   · exact False.elim (H' ⟨H.1,H.2.trans hW⟩)
   · norm_num
   · norm_num
 have HFar:=x9f K hK t marked σ D hσ hσw Hrank.1 ht hmarked HCell
 have HLocal:=fun i j=>xa6 marked t e htR σ hσ hσ4 he he0 i j
 have HJoin:=x7z marked e (x1w t e σ) (x3m t e σ)
   (x3l t σ) (xcx t σ) D (xbi t σ) (xdb t σ) HLocal hCost' HFar
 have HChange:=x4e t e σ
 change x9.zr (fun i=>x1.phase (t i+e i))-D=
   (∑ i:Fin k,∑ j:Fin k,x1w t e σ i j)/2 at HChange
 refine ⟨marked,e,he,he0,hmarked,?_,?_⟩
 · intro i j Hij
   by_contra H
   exact (x1.xao (hsep i j H)) Hij
 · linarith only [HChange,HJoin,Hrank.1]
theorem x6x {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ)
   (ht : ∀ i,t i∈Set.Ico (0:ℝ) (2*Real.pi)) :
   let σ:=2*Real.pi/k/100
   ∃ Q:Matrix (Fin k) (Fin k) ℂ,Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧
     x7.frob2 (x1.qzw t-Q)≤30000*x4.xn σ t:=by
 let σ:=2*Real.pi/(k:ℝ)/100
 have hk0:0<k:=by omega
 have hkR:(0:ℝ)<k:=by exact_mod_cast hk0
 have hσ:0≤σ:=by dsimp [σ];positivity
 have hσsq:(k:ℝ)^2*σ^2≤1:=by
   have H:(k:ℝ)*σ=2*Real.pi/100:=by dsimp [σ];field_simp
   rw [← mul_pow,H]
   nlinarith [la6,Real.pi_lt_d2]
 obtain ⟨marked,e,he,he0,hmarked,hinj,hdefect⟩:=x3v hk t ht
 have hd:=(x4.z3 hk t (fun i=>⟨(ht i).1,(ht i).2.le⟩)).1
 exact x1.x4q hk0 t e marked σ _ hd hσ hσsq he he0 hmarked hinj hdefect
end x5
end
section
open Finset Matrix
open scoped BigOperators ComplexConjugate
open Matrix Finset Complex
open scoped BigOperators
namespace x7
theorem xf8 {I J:Type*} [Fintype I] [Fintype J] (X:Matrix I J ℂ) :
   0≤ frob2 X:=by
 rw [x1b]
 exact sum_nonneg fun _ _=> sum_nonneg fun _ _=> Complex.normSq_nonneg _
theorem xfx {I:Type*} [Fintype I] [DecidableEq I] (X U:Matrix I I ℂ)
   (hu:Uᴴ*U=1):frob2 (U*X)=frob2 X:=by
 unfold frob2
 rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U X,hu,one_mul]
theorem xfy {I:Type*} [Fintype I] (X:Matrix I I ℂ) :
   frob2 Xᴴ=frob2 X:=by
 unfold frob2
 rw [Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm]
def mixed {I:Type*} (U V:Matrix I I ℂ) (mask:I → Bool):Matrix I I ℂ:=
 fun i j=> if mask i then U i j else V i j
theorem xd2 {I:Type*} [Fintype I] (X U V:Matrix I I ℂ) (mask:I → Bool)
   (i j:I) :
   (X*(mixed U V mask)ᴴ) i j=if mask j then (X*Uᴴ) i j else (X*Vᴴ) i j:=by
 cases h:mask j<;> simp [Matrix.mul_apply,Matrix.conjTranspose_apply,mixed,h]
theorem xbu {I:Type*} [Fintype I] [DecidableEq I]
   (X U V:Matrix I I ℂ) (mask:I → Bool)
   (hu:Uᴴ*U=1) (hv:Vᴴ*V=1) :
   frob2 (X*(mixed U V mask)ᴴ)≤ 2*frob2 X:=by
 have H:frob2 (X*(mixed U V mask)ᴴ)≤ frob2 (X*Uᴴ)+frob2 (X*Vᴴ):=by
   rw [x1b,x1b,x1b,← la5]
   apply la3
   intro i hi
   rw [← la5]
   apply la3
   intro j hj
   rw [xd2]
   cases h:mask j
   · simp [h,Complex.normSq_nonneg]
   · simp [h,Complex.normSq_nonneg]
 rw [frob_right _ _ hu,frob_right _ _ hv] at H
 linarith
theorem xch {I:Type*} [Fintype I] [DecidableEq I]
   (U V Q:Matrix I I ℂ) (mask:I → Bool)
   (hu:Uᴴ*U=1) (hv:Vᴴ*V=1) (hq:Qᴴ*Q=1) (hq' : Q*Qᴴ=1) :
   let B:=mixed U V mask
   frob2 (B*Bᴴ-1)≤ 6*frob2 (B-Q):=by
 dsimp only
 let B:=mixed U V mask
 have E:B*Bᴴ-1=(B-Q)*Bᴴ+Q*(B-Q)ᴴ:=by
   rw [Matrix.sub_mul,Matrix.conjTranspose_sub,Matrix.mul_sub,hq']
   abel
 rw [E]
 have H1:=xet ((B-Q)*Bᴴ) (Q*(B-Q)ᴴ)
 have H2:=xbu (B-Q) U V mask hu hv
 change frob2 ((B-Q)*Bᴴ)≤ _ at H2
 rw [xfx _ _ hq,xfy] at H1
 linarith
end x7
open Finset
open scoped BigOperators
namespace xb
def flip {I:Type*} [DecidableEq I] (i:I) (m:I → Bool):I → Bool:=
 fun x=> if x=i then !m x else m x
def xf0 {I:Type*} [DecidableEq I] (i:I):Equiv.Perm (I → Bool):=
 let H:Function.Involutive (flip i):=by
   intro m
   funext x
   by_cases h:x=i<;> simp [flip,h]
 ⟨flip i,flip i,H,H⟩
theorem xe2 {I:Type*} [Fintype I] [DecidableEq I] (i:I) (f:(I → Bool) → ℝ) :
   (∑ m:I → Bool,f (flip i m))= ∑ m,f m:=
 by simpa [xf0] using Equiv.sum_comp (xf0 i) f
theorem xev {I:Type*} [Fintype I] [DecidableEq I] (i j:I) (hij:i≠j)
   (F:Bool → Bool → ℝ) :
   4*(∑ m:I → Bool,F (m i) (m j))=
     (Fintype.card (I → Bool):ℝ)*(F false false+F false true+F true false+F true true):=by
 classical
 have H1:=xe2 i (fun m=> F (m i) (m j))
 simp [flip,Ne.symm hij] at H1
 have H2:=xe2 j (fun m=> F (m i) (m j))
 simp [flip,hij] at H2
 have H3:=xe2 i (fun m=> F (m i) (!m j))
 simp [flip,Ne.symm hij] at H3
 calc
   _=(∑ m:I→Bool,F (m i) (m j))+
       (∑ m:I→Bool,F (!m i) (m j))+
       (∑ m:I→Bool,F (m i) (!m j))+
       (∑ m:I→Bool,F (!m i) (!m j)):=by rw [H1,H3,H2]; ring
   _= ∑ m:I→Bool,(F (m i) (m j)+F (!m i) (m j)+F (m i) (!m j)+F (!m i) (!m j)):=by
     simp only [la5]
   _= ∑ _m:I→Bool,(F false false+F false true+F true false+F true true):=by
     apply la2 rfl
     intro m hm
     cases hi:m i<;> cases hj:m j<;> simp [hi,hj]<;> ring
   _=_:=by simp only [la9,la4,Finset.card_univ]
theorem xba {I:Type*} [Fintype I] [DecidableEq I] (i j:I) (hij:i≠j) (u v:ℝ) :
   4*(∑ m:I → Bool,if m i then (if m j then 0 else u) else (if m j then v else 0))=
     (Fintype.card (I → Bool):ℝ)*(u+v):=by
 simpa [add_comm] using xev i j hij
   (fun p q=> if p then (if q then 0 else u) else (if q then v else 0))
end xb
namespace x7
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate
theorem x5r {I:Type*} [Fintype I] (U V:Matrix I I ℂ)
   (m:I → Bool) (i j:I) :
   (mixed U V m*(mixed U V m)ᴴ) i j=
     if m i then (if m j then (U*Uᴴ) i j else (U*Vᴴ) i j)
     else (if m j then (V*Uᴴ) i j else (V*Vᴴ) i j):=by
 cases hi:m i<;> cases hj:m j<;>
   simp [Matrix.mul_apply,Matrix.conjTranspose_apply,mixed,hi,hj]
noncomputable def x24 {I:Type*} [Fintype I] [DecidableEq I] (U V:Matrix I I ℂ):ℝ:=
 ∑ i,∑ j,if i=j then 0 else Complex.normSq ((U*Vᴴ) i j)
theorem xee {I:Type*} [Fintype I] [DecidableEq I] (U V:Matrix I I ℂ)
   (hu:U*Uᴴ=1) (hv:V*Vᴴ=1) :
   4*(∑ m:I→Bool,frob2 (mixed U V m*(mixed U V m)ᴴ-1))=
     (Fintype.card (I→Bool):ℝ)*(x24 U V+x24 V U):=by
 classical
 have E (i j:I) :
     4*(∑ m:I→Bool,Complex.normSq ((mixed U V m*(mixed U V m)ᴴ-1) i j))=
       (Fintype.card (I→Bool):ℝ)*
         ((if i=j then 0 else Complex.normSq ((U*Vᴴ) i j))+
          (if i=j then 0 else Complex.normSq ((V*Uᴴ) i j))):=by
   by_cases h:i=j
   · subst j
     have hz (m:I→Bool):(mixed U V m*(mixed U V m)ᴴ-1) i i=0:=by
       rw [Matrix.sub_apply,x5r,hu,hv,Matrix.one_apply_eq]
       cases hi:m i<;> simp [hi]
     simp [hz]
   · have he (m:I→Bool) :
         Complex.normSq ((mixed U V m*(mixed U V m)ᴴ-1) i j)=
           if m i then (if m j then 0 else Complex.normSq ((U*Vᴴ) i j))
           else (if m j then Complex.normSq ((V*Uᴴ) i j) else 0):=by
       rw [Matrix.sub_apply,x5r,hu,hv,Matrix.one_apply_ne h,sub_zero]
       cases hi:m i<;> cases hj:m j<;> simp [hi,hj]
     simp_rw [he,if_neg h]
     exact xb.xba i j h _ _
 simp_rw [x1b]
 have H:(∑ i:I,∑ j:I,4*(∑ m:I→Bool,Complex.normSq ((mixed U V m*(mixed U V m)ᴴ-1) i j)))=
     ∑ i:I,∑ j:I,(Fintype.card (I→Bool):ℝ)*
         ((if i=j then 0 else Complex.normSq ((U*Vᴴ) i j))+
          (if i=j then 0 else Complex.normSq ((V*Uᴴ) i j))):=by
   apply la2 rfl
   intro i hi
   apply la2 rfl
   intro j hj
   exact E i j
 simp only [← mul_sum,la5] at H
 rw [Finset.sum_comm] -- exchange mask and first row
 have Hleft :
     (∑ i:I,∑ m:I→Bool,∑ j:I,
       Complex.normSq ((mixed U V m*(mixed U V m)ᴴ-1) i j))=
     ∑ i:I,∑ j:I,∑ m:I→Bool,
       Complex.normSq ((mixed U V m*(mixed U V m)ᴴ-1) i j):=by
   apply la2 rfl
   intro i hi
   rw [Finset.sum_comm]
 rw [Hleft]
 unfold x24
 simpa only [la5,← mul_sum] using H
end x7
namespace x7
open Matrix Finset Complex
open scoped BigOperators
def woven {I A:Type*} (mask:I→Bool) (x y:I→A):I→A:=
 fun i=> if mask i then x i else y i
def xft {I A:Type*} (mask:I→Bool):Equiv.Perm ((I→A)×(I→A)):=
 let f:=fun xy:(I→A)×(I→A)=> (woven mask xy.1 xy.2,woven mask xy.2 xy.1)
 let H:Function.Involutive f:=by
   intro xy
   apply Prod.ext<;> funext i<;> cases h:mask i<;> simp [f,woven,h]
 ⟨f,f,H,H⟩
theorem xg8 {I A:Type*} [Fintype I] [DecidableEq I] [Fintype A] (mask:I→Bool)
   (f:(I→A)→ℝ) :
   (∑ x:I→A,∑ y:I→A,f (woven mask x y))=
     (Fintype.card (I→A):ℝ)*(∑ x:I→A,f x):=by
 classical
 have H:=Equiv.sum_comp (xft (A:=A) mask) (fun xy=> f xy.1)
 change (∑ xy:(I→A)×(I→A),f (woven mask xy.1 xy.2))= ∑ xy:(I→A)×(I→A),f xy.1 at H
 simp only [Fintype.sum_prod_type,la9,Finset.card_univ,la4] at H
 rw [← Finset.mul_sum] at H
 exact H
theorem xaw {I:Type*} [Fintype I] [DecidableEq I] (i:I) (a b:ℝ) :
   2*(∑ m:I→Bool,if m i then a else b)=
     (Fintype.card (I→Bool):ℝ)*(a+b):=by
 have H:=xb.xe2 i (fun m=> if m i then a else b)
 have H' : (∑ m:I→Bool,if !(m i) then a else b)= ∑ m:I→Bool,if m i then a else b:=by
   calc
     _= ∑ m:I→Bool,if xb.flip i m i then a else b:=by
       apply la2 rfl
       intro m hm
       have e:xb.flip i m i= !(m i):=by unfold xb.flip; rw [if_pos rfl]
       rw [e]
     _=_:=H
 calc
   _=(∑ m:I→Bool,if m i then a else b)+(∑ m:I→Bool,if !m i then a else b):=by rw [H']; ring
   _=(∑ m:I→Bool,((if m i then a else b)+(if !m i then a else b))):=by rw [la5]
   _= ∑ _m:I→Bool,(a+b):=by
     apply la2 rfl
     intro m hm
     cases h:m i<;> simp [h,add_comm]
   _=_:=by simp only [la9,Finset.card_univ,la4]
theorem xak {I:Type*} [Fintype I] [DecidableEq I]
   (A B U V:Matrix I I ℂ) :
   2*(∑ m:I→Bool,frob2 (mixed A B m - mixed U V m))=
     (Fintype.card (I→Bool):ℝ)*(frob2 (A-U)+frob2 (B-V)):=by
 classical
 simp_rw [x1b]
 have E (i j:I) :
     2*(∑ m:I→Bool,Complex.normSq ((mixed A B m-mixed U V m) i j))=
       (Fintype.card (I→Bool):ℝ)*(Complex.normSq ((A-U) i j)+Complex.normSq ((B-V) i j)):=by
   have H (m:I→Bool):Complex.normSq ((mixed A B m-mixed U V m) i j)=
       if m i then Complex.normSq ((A-U) i j) else Complex.normSq ((B-V) i j):=by
     cases hi:m i<;> simp [Matrix.sub_apply,mixed,hi]
   simp_rw [H]
   exact xaw i _ _
 have HE:(∑ i:I,∑ j:I,2*(∑ m:I→Bool,Complex.normSq ((mixed A B m-mixed U V m) i j)))=
     ∑ i:I,∑ j:I,(Fintype.card (I→Bool):ℝ)*(Complex.normSq ((A-U) i j)+Complex.normSq ((B-V) i j)):=by
   apply la2 rfl
   intro i hi
   apply la2 rfl
   intro j hj
   exact E i j
 simp only [← mul_sum,la5] at HE
 rw [Finset.sum_comm]
 have Hleft :
     (∑ i:I,∑ m:I→Bool,∑ j:I,Complex.normSq ((mixed A B m-mixed U V m) i j))=
     ∑ i:I,∑ j:I,∑ m:I→Bool,Complex.normSq ((mixed A B m-mixed U V m) i j):=by
   apply la2 rfl
   intro i hi
   rw [Finset.sum_comm]
 rw [Hleft]
 simpa only [la5,← mul_sum] using HE
end x7
namespace x7
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate
theorem xc2 {I A:Type*} [Fintype I] [DecidableEq I] [Fintype A]
   (M Q:(I→A)→Matrix I I ℂ)
   (hu : ∀ x,(Q x)ᴴ* Q x=1) (hu' : ∀ x,Q x*(Q x)ᴴ=1)
   (hm : ∀ x y m,M (woven m x y)=mixed (M x) (M y) m) :
   (∑ x:I→A,∑ y:I→A,x24 (Q x) (Q y))≤
     48*(Fintype.card (I→A):ℝ)*∑ x:I→A,frob2 (M x-Q x):=by
 classical
 let C:ℝ:=Fintype.card (I→A)
 let K:ℝ:=Fintype.card (I→Bool)
 let E:(I→A)→ℝ:=fun x=> frob2 (M x-Q x)
 let G:=fun (x y:I→A) (m:I→Bool)=> frob2 (mixed (Q x) (Q y) m*(mixed (Q x) (Q y) m)ᴴ-1)
 let H:=fun (x y:I→A) (m:I→Bool)=> frob2 (mixed (M x) (M y) m-mixed (Q x) (Q y) m)
 have hc:0≤ C:=by dsimp [C]; positivity
 have hk:0< K:=by dsimp [K]; exact_mod_cast Fintype.card_pos
 have he (x:I→A):0≤ E x:=xf8 _
 have bound (x y:I→A) (m:I→Bool):G x y m≤ 12*(H x y m+E (woven m x y)):=by
   let B:=mixed (Q x) (Q y) m
   let D:=mixed (M x) (M y) m
   let q:=Q (woven m x y)
   have h1:=xch (Q x) (Q y) q m (hu x) (hu y) (hu _) (hu' _)
   change G x y m≤ 6*frob2 (B-q) at h1
   have h2:=xet (B-D) (D-q)
   rw [show B-D+(D-q)=B-q by abel] at h2
   have e1:frob2 (B-D)=H x y m:=by
     change frob2 (B-D)=frob2 (D-B)
     rw [x1b,x1b]
     apply la2 rfl
     intro i hi
     apply la2 rfl
     intro j hj
     rw [Matrix.sub_apply,Matrix.sub_apply,← neg_sub,Complex.normSq_neg]
   have e2:frob2 (D-q)=E (woven m x y):=by
     change frob2 (D-q)=frob2 (M (woven m x y)-q)
     rw [hm]
   rw [e1,e2] at h2
   linarith
 have gl:=la3 (s:=univ) (fun x _=> la3 (s:=univ) (fun y _=> la3 (s:=univ) (fun m _=> bound x y m)))
 simp only [← mul_sum,la5] at gl
 have hsum (x y:I→A):2*(∑ m:I→Bool,H x y m)=K*(E x+E y):=xak _ _ _ _
 have hsumall:2*(∑ x,∑ y,∑ m,H x y m)=2*K*C*∑ x,E x:=by
   calc
     _= ∑ x,∑ y,2*(∑ m,H x y m):=by simp only [← mul_sum]
     _= ∑ x,∑ y,K*(E x+E y):=by
       apply la2 rfl
       intro x hx
       apply la2 rfl
       intro y hy
       exact hsum x y
     _=_:=by
       simp only [← mul_sum,la5,la9,card_univ,la4,← mul_sum,C]
       ring
 have esumall:(∑ x:I→A,∑ y:I→A,∑ m:I→Bool,E (woven m x y))=
     K*C*∑ x,E x:=by
   calc
     _= ∑ x:I→A,∑ m:I→Bool,∑ y:I→A,E (woven m x y):=by
       apply la2 rfl
       intro x hx
       exact sum_comm
     _= ∑ m:I→Bool,∑ x:I→A,∑ y:I→A,E (woven m x y):=sum_comm
     _= ∑ _m:I→Bool,C*(∑ x,E x):=by
       apply la2 rfl
       intro m hm
       exact xg8 m E
     _=_:=by simp only [la9,card_univ,la4,K]; ring
 have gsumall:4*(∑ x,∑ y,∑ m,G x y m)=
     2*K*(∑ x,∑ y,x24 (Q x) (Q y)):=by
   calc
     _= ∑ x,∑ y,4*(∑ m,G x y m):=by simp only [← mul_sum]
     _= ∑ x,∑ y,K*(x24 (Q x) (Q y)+x24 (Q y) (Q x)):=by
       apply la2 rfl
       intro x hx
       apply la2 rfl
       intro y hy
       exact xee _ _ (hu' x) (hu' y)
     _=_:=by
       simp only [← mul_sum,la5]
       rw [show (∑ x,∑ y,x24 (Q y) (Q x))=(∑ x,∑ y,x24 (Q x) (Q y)) by exact sum_comm]
       ring
 rw [esumall] at gl
 have HB:K*(∑ x,∑ y,x24 (Q x) (Q y))≤ K*(48*C*∑ x,E x):=by
   nlinarith only [gl,hsumall,gsumall]
 exact le_of_mul_le_mul_left HB hk
end x7
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate
namespace x8
def proj {I:Type*} (u:I → ℂ):Matrix I I ℂ:=
 fun i j=> conj (u i)*u j
theorem xaq {I:Type*} (u:I → ℂ):(proj u)ᴴ=proj u:=by
 ext i j
 simp [proj,Matrix.conjTranspose_apply,Complex.star_def,mul_comm]
theorem x4p {I:Type*} [Fintype I] (u v:I → ℂ) :
   Matrix.trace (proj u* proj v)=(Complex.normSq (∑ i,conj (u i)*v i):ℂ):=by
 classical
 unfold Matrix.trace
 simp only [Matrix.diag_apply,Matrix.mul_apply,proj]
 have E:(∑ i,∑ j,(conj (u i)*u j)*(conj (v j)*v i))=
     (∑ i,conj (u i)*v i)*(∑ j,u j*conj (v j)):=by
   rw [Finset.sum_mul]
   apply la2 rfl
   intro i hi
   rw [Finset.mul_sum]
   apply la2 rfl
   intro j hj
   ring
 rw [E]
 have E' : (∑ j,u j*conj (v j))=conj (∑ i,conj (u i)*v i):=by
   rw [map_sum]
   apply la2 rfl
   intro j hj
   simp
 rw [E',Complex.mul_conj]
theorem xel {I:Type*} [Fintype I] (u:I → ℂ) (hu : ∑ i,Complex.normSq (u i)=1) :
   (∑ i,conj (u i)*u i)=1:=by
 have E:(∑ i,conj (u i)*u i)=((∑ i,Complex.normSq (u i):ℝ):ℂ):=by
   rw [Complex.ofReal_sum]
   apply la2 rfl
   intro i hi
   rw [mul_comm,Complex.mul_conj]
 rw [E,hu]
 norm_num
theorem xd4 {I:Type*} [Fintype I] (u v:I → ℂ)
   (hu : ∑ i,Complex.normSq (u i)=1) (hv : ∑ i,Complex.normSq (v i)=1) :
   (Matrix.trace ((proj u-proj v)ᴴ*(proj u-proj v))).re=
     2*(1-Complex.normSq (∑ i,conj (u i)*v i)):=by
 rw [Matrix.conjTranspose_sub,xaq,xaq,Matrix.sub_mul,
     Matrix.mul_sub,Matrix.mul_sub]
 simp only [Matrix.trace_sub,Complex.sub_re]
 rw [x4p,x4p,x4p,x4p,xel u hu,xel v hv]
 have H:Complex.normSq (∑ i,conj (v i)*u i)=Complex.normSq (∑ i,conj (u i)*v i):=by
   have E:(∑ i,conj (v i)*u i)=conj (∑ i,conj (u i)*v i):=by
     rw [map_sum]
     apply la2 rfl
     intro i hi
     simp [mul_comm]
   rw [E,Complex.normSq_conj]
 rw [H]
 simp
 ring
theorem xar {I:Type*} [Fintype I] (u v:I → ℂ)
   (hu : ∑ i,Complex.normSq (u i)=1) (hv : ∑ i,Complex.normSq (v i)=1) :
   1-Complex.normSq (∑ i,conj (u i)*v i)≤ ∑ i,Complex.normSq (u i-v i):=by
 let c:ℂ:=∑ i,conj (u i)*v i
 have hc:=Complex.normSq_nonneg (c-1)
 rw [Complex.normSq_sub] at hc
 simp only [Complex.normSq_one,map_one,mul_one] at hc
 have he:(∑ i,Complex.normSq (u i-v i))=2-2*c.re:=by
   simp only [Complex.normSq_sub,lad,la5,hu,hv,← Finset.mul_sum,← Complex.re_sum]
   have E:(∑ i,u i*conj (v i))=conj c:=by
     unfold c
     rw [map_sum]
     apply la2 rfl
     intro i hi
     simp
   rw [E,Complex.conj_re]
   ring
 rw [he]
 change 1-Complex.normSq c≤ _
 linarith
end x8
namespace x7
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate
theorem x5b {I:Type*} [Fintype I] [DecidableEq I] (U:Matrix I I ℂ)
   (hu:U*Uᴴ=1) (i:I) : ∑ j,Complex.normSq (U i j)=1:=by
 have H:=congrArg (fun A:Matrix I I ℂ=> (A i i).re) hu
 simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,
   Complex.re_sum,Complex.ofReal_re,Matrix.one_apply_eq,Complex.one_re] at H
 exact H
theorem xdt {I:Type*} [Fintype I] [DecidableEq I] (U V:Matrix I I ℂ)
   (hu:U*Uᴴ=1) (hv:Vᴴ*V=1) :
   x24 U V= ∑ i,(1-Complex.normSq (∑ j,conj (V i j)*U i j)):=by
 classical
 have H:(U*Vᴴ)*(U*Vᴴ)ᴴ=1:=by
   rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
     ← Matrix.mul_assoc Vᴴ V Uᴴ,hv,Matrix.one_mul,hu]
 unfold x24
 apply la2 rfl
 intro i hi
 have H1:=x5b _ H i
 have E:(∑ j,(if i=j then 0 else Complex.normSq ((U*Vᴴ) i j)))+
     Complex.normSq ((U*Vᴴ) i i)=1:=by
   rw [← H1]
   have R:(∑ j:I,if i=j then Complex.normSq ((U*Vᴴ) i i) else 0)=Complex.normSq ((U*Vᴴ) i i):=by
     rw [Finset.sum_eq_single i]
     · simp
     · intro j hj hji
       exact if_neg (Ne.symm hji)
     · intro hnot
       exact False.elim (hnot (Finset.mem_univ i))
   rw [← R,← la5]
   apply la2 rfl
   intro j hj
   by_cases h:i=j
   · subst j; simp
   · simp [h]
 have Ee:(U*Vᴴ) i i= ∑ j,conj (V i j)*U i j:=by
   simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,mul_comm]
 rw [Ee] at E
 linarith
theorem xdn {I J:Type*} [Fintype I] [Fintype J] (X Y Z:Matrix I J ℂ) :
   frob2 (X+Y+Z)≤ 3*(frob2 X+frob2 Y+frob2 Z):=by
 simp only [x1b,← la5,mul_sum]
 apply la3
 intro i hi
 apply la3
 intro j hj
 simp only [Matrix.add_apply]
 have h:=(norm_add_le (X i j+Y i j) (Z i j)).trans
   (add_le_add (norm_add_le (X i j) (Y i j)) (le_refl _))
 have he:=pow_le_pow_left₀ (norm_nonneg _) h 2
 simp_rw [← Complex.sq_norm]
 nlinarith only [he,sq_nonneg (‖X i j‖-‖Y i j‖),sq_nonneg (‖X i j‖-‖Z i j‖),sq_nonneg (‖Y i j‖-‖Z i j‖)]
noncomputable def loss {I:Type*} [Fintype I] (u v:I→ℂ):ℝ:=
 1-Complex.normSq (∑ j,conj (v j)*u j)
theorem xf2 {I:Type*} [Fintype I] (u v:I→ℂ):loss u v=loss v u:=by
 unfold loss
 congr 1
 have E:(∑ j,conj (v j)*u j)=conj (∑ j,conj (u j)*v j):=by
   rw [map_sum]
   apply la2 rfl
   intro j hj
   simp [mul_comm]
 rw [E,Complex.normSq_conj]
theorem x4o {I:Type*} [Fintype I] (u v:I→ℂ)
   (hu : ∑ j,Complex.normSq (u j)=1) (hv : ∑ j,Complex.normSq (v j)=1) :
   frob2 (x8.proj u-x8.proj v)=2*loss u v:=by
 unfold frob2
 rw [x8.xd4 u v hu hv,xf2]
 rfl
theorem xfn {I:Type*} [Fintype I] (u v:I→ℂ)
   (hu : ∑ j,Complex.normSq (u j)=1) (hv : ∑ j,Complex.normSq (v j)=1) :
   loss u v≤ ∑ j,Complex.normSq (u j-v j):=by
 rw [xf2]
 exact x8.xar u v hu hv
theorem xcn {I:Type*} [Fintype I] (a b c d:I→ℂ)
   (ha : ∑ j,Complex.normSq (a j)=1) (hb : ∑ j,Complex.normSq (b j)=1)
   (hc : ∑ j,Complex.normSq (c j)=1) (hd : ∑ j,Complex.normSq (d j)=1) :
   loss a d≤ 3*((∑ j,Complex.normSq (a j-b j))+loss b c+
     (∑ j,Complex.normSq (c j-d j))):=by
 have H:=xdn (x8.proj a-x8.proj b)
   (x8.proj b-x8.proj c) (x8.proj c-x8.proj d)
 rw [show x8.proj a-x8.proj b+
     (x8.proj b-x8.proj c)+(x8.proj c-x8.proj d)=
     x8.proj a-x8.proj d by abel,
     x4o a d ha hd,x4o a b ha hb,
     x4o b c hb hc,x4o c d hc hd] at H
 linarith only [H,xfn a b ha hb,xfn c d hc hd]
theorem xd3 (u v:ℂ):Complex.normSq (u-v)=Complex.normSq (v-u):=by rw [← neg_sub,Complex.normSq_neg]
theorem x4v {I A:Type*} [Fintype I] [DecidableEq I] [Fintype A]
   (M Q:(I→A)→Matrix I I ℂ)
   (hn : ∀ x i,∑ j,Complex.normSq (M x i j)=1)
   (hu : ∀ x,(Q x)ᴴ*Q x=1) (hu' : ∀ x,Q x*(Q x)ᴴ=1)
   (hm : ∀ x y m,M (woven m x y)=mixed (M x) (M y) m) :
   (∑ x:I→A,∑ y:I→A,∑ i:I,loss (M x i) (M y i))≤
     150*(Fintype.card (I→A):ℝ)*∑ x:I→A,frob2 (M x-Q x):=by
 classical
 let C:ℝ:=Fintype.card (I→A)
 let E:(I→A)→ℝ:=fun x=> frob2 (M x-Q x)
 have H (x y:I→A):(∑ i:I,loss (M x i) (M y i))≤
     3*(E x+x24 (Q x) (Q y)+E y):=by
   have H:=la3 (s:=univ) (fun i _=>
     xcn (M x i) (Q x i) (Q y i) (M y i) (hn x i)
       (x5b _ (hu' x) i) (x5b _ (hu' y) i) (hn y i))
   simp only [← mul_sum,la5] at H
   rw [xdt (Q x) (Q y) (hu' x) (hu y)]
   change _≤ 3*(frob2 (M x-Q x)+(∑ i,loss (Q x i) (Q y i))+frob2 (M y-Q y))
   simp only [x1b,Matrix.sub_apply]
   have He:(∑ i:I,∑ j:I,Complex.normSq (Q y i j-M y i j))=
       ∑ i:I,∑ j:I,Complex.normSq (M y i j-Q y i j):=by
     apply la2 rfl
     intro i hi
     apply la2 rfl
     intro j hj
     exact xd3 _ _
   rw [← He]
   exact H
 have H1:=la3 (s:=univ) (fun x _=> la3 (s:=univ) (fun y _=> H x y))
 simp only [← mul_sum,la5,la9,card_univ,la4,← mul_sum] at H1
 have H2:=xc2 M Q hu hu' hm
 change _≤ 48*C*∑ x,E x at H2
 change _≤ 150*C*∑ x,E x
 dsimp only [C] at H2 ⊢
 linarith only [H1,H2]
end x7
end
section
open Finset
open scoped BigOperators ComplexConjugate
open Real Complex Finset
open scoped BigOperators ComplexConjugate
namespace x1
noncomputable def corr (k:ℕ) (t:ℝ):ℂ:=
 ((k:ℂ)⁻¹)*(∑ j ∈ range k,phase t ^ j)
theorem xf5 {x:ℝ} (hx:0≤ x) (hx' : x≤ 1) :
   x^2/4≤ 1-Real.cos x:=by
 have H:=Real.sin_ge_sub_cube (show 0≤ x/2 by linarith)
 have hc:x^3≤ x:=by
   nlinarith [mul_nonneg hx (sub_nonneg.mpr (pow_le_pow_left₀ hx hx' 2))]
 have hl:3*x/8≤ Real.sin (x/2):=by nlinarith only [H,hc,hx,hx']
 have hh:0≤ 3*x/8:=by positivity
 have hsq:=pow_le_pow_left₀ hh hl 2
 have E:=Real.cos_two_mul (x/2)
 rw [show 2*(x/2)=x by ring] at E
 nlinarith only [hsq,E,Real.sin_sq_add_cos_sq (x/2),sq_nonneg x]
theorem xdq {w:ℂ} (hw : ‖w‖=1) (hne:w≠1) (k:ℕ) :
   ‖∑ j ∈ range k,w^j‖ ≤ 2/‖w-1‖:=by
 have hp:0< ‖w-1‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hne)
 apply (le_div_iff₀ hp).mpr
 rw [← norm_mul,geom_sum_mul]
 calc
   ‖w^k-1‖ ≤ ‖w^k‖+‖(1:ℂ)‖:=norm_sub_le _ _
   _=2:=by rw [norm_pow,hw,one_pow,norm_one]; norm_num
theorem xf6 (k:ℕ) (hk:0<k) (t:ℝ) (ht:4/(k:ℝ)≤ t) (htπ:t≤Real.pi) :
   1/(3000:ℝ)≤ 1-Complex.normSq (corr k t):=by
 have hk' : 0< (k:ℝ):=by exact_mod_cast hk
 have tp:0< t:=(div_pos (by norm_num) hk').trans_le ht
 have harg0:0≤t/Real.pi:=by positivity
 have harg1:t/Real.pi≤1:=(div_le_iff₀ la6).mpr (by simpa using htπ)
 have hsin:=Real.le_sin_mul harg0 harg1
 have E:Real.pi/2*(t/Real.pi)=t/2:=by field_simp [Real.pi_ne_zero]
 rw [E] at hsin
 have hsinpos:0< Real.sin (t/2):=(div_pos tp la6).trans_le hsin
 have hchord : ‖phase t-1‖=2*Real.sin (t/2):=by
   unfold phase
   rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
 have hne:phase t≠1:=by
   intro he
   rw [he,sub_self,norm_zero] at hchord
   linarith
 have H:=xdq (x2j t) hne k
 unfold corr
 have hbound:(k:ℝ)⁻¹*‖∑ j ∈ range k,phase t^j‖ ≤ Real.pi/4:=by
   have H0:=la0 H (inv_nonneg.mpr hk'.le)
   rw [hchord] at H0
   apply H0.trans
   have hkt:=(div_le_iff₀ hk').mp ht
   have H1:=la0 hsin hk'.le
   have H2:4/Real.pi≤ (k:ℝ)*Real.sin (t/2):=by
     calc
       4/Real.pi≤ ((k:ℝ)*t)/Real.pi:=la7 (by nlinarith [hkt]) Real.pi_pos.le
       _=(k:ℝ)*(t/Real.pi):=by ring
       _≤ _:=H1
   have hpos:0< (k:ℝ)*Real.sin (t/2):=mul_pos hk' hsinpos
   have HE:(k:ℝ)⁻¹*(2/(2*Real.sin (t/2)))=1/((k:ℝ)*Real.sin (t/2)):=by
     field_simp [hk'.ne',hsinpos.ne']
     <;> ring
   rw [HE]
   apply (div_le_iff₀ hpos).mpr
   have HH:=la0 H2 (show 0≤Real.pi/4 by positivity)
   rw [show Real.pi/4*(4/Real.pi)=1 by field_simp [Real.pi_ne_zero]] at HH
   simpa [mul_assoc] using HH
 rw [← Complex.sq_norm,norm_mul,norm_inv,Complex.norm_natCast]
 have hs:=pow_le_pow_left₀ (show 0≤(k:ℝ)⁻¹*‖∑ j ∈ range k,phase t^j‖ by positivity) hbound 2
 have hp:Real.pi/4≤ (4/5:ℝ):=by linarith [Real.pi_lt_d2]
 have Hsq:=pow_le_pow_left₀ (show 0≤Real.pi/4 by positivity) hp 2
 nlinarith only [hs,Hsq]
theorem xgi (f:ℕ→ℝ) (hf:f 0=0) (k:ℕ) :
   (∑ i ∈ range k,∑ j ∈ range k,f (Nat.dist i j))=
     2*∑ d ∈ range k,((k-d:ℕ):ℝ)*f d:=by
 induction k with
 | zero=> simp
 | succ k ih=>
   have E (i:ℕ):(∑ j ∈ range (k+1),f (Nat.dist i j))=
       (∑ j ∈ range k,f (Nat.dist i j))+f (Nat.dist i k):=Finset.sum_range_succ _ _
   have Ec:(∑ i ∈ range k,f (Nat.dist i k))= ∑ i ∈ range k,f (i+1):=by
     calc
       _= ∑ i ∈ range k,f (k-1-i+1):=by
         apply la2 rfl
         intro i hi
         have hi':=mem_range.mp hi
         rw [Nat.dist_eq_sub_of_le hi'.le]
         congr 1
         omega
       _=_:=Finset.sum_range_reflect (fun i=> f (i+1)) k
   have Er:(∑ j ∈ range k,f (Nat.dist k j))= ∑ j ∈ range k,f (j+1):=by
     simpa only [Nat.dist_comm k] using Ec
   have Es:(∑ i ∈ range (k+1),f i)= ∑ i ∈ range k,f (i+1):=by
     rw [Finset.sum_range_succ',hf,add_zero]
   have Ew:(∑ d ∈ range (k+1),((k+1-d:ℕ):ℝ)*f d)=
       (∑ d ∈ range k,((k-d:ℕ):ℝ)*f d)+(∑ d ∈ range (k+1),f d):=by
     rw [Finset.sum_range_succ,Finset.sum_range_succ f]
     have H:(∑ d ∈ range k,((k+1-d:ℕ):ℝ)*f d)=
         ∑ d ∈ range k,(((k-d:ℕ):ℝ)*f d+f d):=by
       apply la2 rfl
       intro d hd
       have h:=mem_range.mp hd
       have e:k+1-d=(k-d)+1:=by omega
       rw [e,Nat.cast_add,Nat.cast_one]
       ring
     rw [H,la5,show k+1-k=1 by omega,Nat.cast_one,one_mul]
     ring
   rw [Finset.sum_range_succ (fun i=> ∑ j ∈ range (k+1),f (Nat.dist i j))]
   simp_rw [E]
   rw [la5,ih,Ec,Er,Nat.dist_self,hf,add_zero,Ew,Es]
   ring
theorem xfp (t:ℝ):(phase t).re=Real.cos t:=by
 unfold phase
 rw [mul_comm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
 simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
 ring
theorem xei (t:ℝ):conj (phase t)=phase (-t):=by
 unfold phase
 rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
 congr 1
 ring
theorem xgl (t:ℝ) (i j:ℕ) :
   (phase t^i*conj (phase t^j)).re=Real.cos ((Nat.dist i j:ℝ)*t):=by
 rw [x5s,x5s,xei,x3s,xfp]
 rcases le_total i j with h|h
 · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,← Real.cos_neg (((j:ℝ)-i)*t)]
   congr 1
   ring
 · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]
   congr 1
   ring
theorem x11 (k:ℕ) (hk:0<k) (t:ℝ) :
   1-Complex.normSq (corr k t)=
      (2/(k:ℝ)^2)*∑ d ∈ range k,((k-d:ℕ):ℝ)*(1-Real.cos ((d:ℝ)*t)):=by
 have hk' : (0:ℝ)<k:=by exact_mod_cast hk
 let S:ℂ:=∑ i ∈ range k,phase t^i
 have H:Complex.normSq S= ∑ i ∈ range k,∑ j ∈ range k,Real.cos ((Nat.dist i j:ℝ)*t):=by
   have H0:(S*conj S).re=Complex.normSq S:=by rw [Complex.mul_conj,Complex.ofReal_re]
   rw [← H0]
   unfold S
   rw [map_sum,Finset.sum_mul,Complex.re_sum]
   simp_rw [Finset.mul_sum,Complex.re_sum,xgl]
 have F:(∑ i ∈ range k,∑ j ∈ range k,(1-Real.cos ((Nat.dist i j:ℝ)*t)))=
     (k:ℝ)^2-Complex.normSq S:=by
   simp_rw [lad,la9,Finset.card_range,la4,mul_one]
   rw [← H]
   ring
 have HH:=xgi (fun d=> 1-Real.cos ((d:ℝ)*t)) (by simp) k
 rw [F] at HH
 unfold corr
 change 1-Complex.normSq ((k:ℂ)⁻¹*S)=_
 rw [Complex.normSq_mul,Complex.normSq_inv,Complex.normSq_natCast]
 rw [← pow_two]
 field_simp [hk'.ne']
 nlinarith only [HH]
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
theorem xem (m:ℕ):(m:ℝ)^3/3≤ ∑ j ∈ range (m+1),(j:ℝ)^2:=by
 induction m with
 | zero=> norm_num
 | succ m ih=>
   rw [Finset.sum_range_succ,Nat.cast_succ]
   have hm:0≤ (m:ℝ):=by positivity
   nlinarith only [ih,hm,sq_nonneg (m:ℝ)]
theorem xfc (k:ℕ) (hk:4≤k) (t:ℝ) (ht:0≤t) (ht' : t≤4/(k:ℝ)) :
   ((k:ℝ)*t)^2/2744≤ 1-Complex.normSq (corr k t):=by
 let m:=k/4
 have hk0:0<k:=by omega
 have hkpos:0<(k:ℝ):=by exact_mod_cast hk0
 have hm0:0< m:=by dsimp [m]; omega
 have hm:4*m≤k:=by dsimp [m]; omega
 have hm7:k≤ 7*m:=by dsimp [m] at*; omega
 have hmK:m+1≤k:=by omega
 have hmR:4*(m:ℝ)≤k:=by exact_mod_cast hm
 have hm7R:(k:ℝ)≤7*(m:ℝ):=by exact_mod_cast hm7
 have hmR0:0≤(m:ℝ):=by positivity
 have E (d:ℕ) (hd:d∈range (m+1)) :
     (3*(k:ℝ)/4)*((d:ℝ)^2*t^2/4)≤ ((k-d:ℕ):ℝ)*(1-Real.cos ((d:ℝ)*t)):=by
   have hd' : d≤ m:=by have H:=mem_range.mp hd; omega
   have hdK:d≤k:=by omega
   have hdR:(d:ℝ)≤ m:=by exact_mod_cast hd'
   have hdt:(d:ℝ)*t≤1:=by
     have h:=(le_div_iff₀ hkpos).mp ht'
     have h1:=la1 hdR ht
     have h2:=la1 hmR ht
     nlinarith only [h,h1,h2]
   have H:=xf5 (show 0≤(d:ℝ)*t by positivity) hdt
   have h1:3*(k:ℝ)/4≤ ((k-d:ℕ):ℝ):=by rw [Nat.cast_sub hdK]; linarith
   have h2:(d:ℝ)^2*t^2/4≤ 1-Real.cos ((d:ℝ)*t):=by
     convert H using 1<;> ring
   exact mul_le_mul h1 h2 (by positivity) (by positivity)
 have S:(∑ d ∈ range (m+1),(3*(k:ℝ)/4)*((d:ℝ)^2*t^2/4))≤
     ∑ d ∈ range k,((k-d:ℕ):ℝ)*(1-Real.cos ((d:ℝ)*t)):=by
   apply (la3 E).trans
   apply sum_le_sum_of_subset_of_nonneg (range_mono hmK)
   intro d hd hnot
   exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
 have hs:(3*(k:ℝ)/4)*(t^2/4)*(∑ d ∈ range (m+1),(d:ℝ)^2)=
     ∑ d ∈ range (m+1),(3*(k:ℝ)/4)*((d:ℝ)^2*t^2/4):=by
   rw [mul_sum]
   apply la2 rfl
   intro d hd
   ring
 rw [← hs] at S
 have T:=la0 (xem m)
   (show 0≤(3*(k:ℝ)/4)*(t^2/4) by positivity)
 have C:((k:ℝ)/7)^3≤ (m:ℝ)^3:=pow_le_pow_left₀ (by positivity) (by linarith) 3
 have B:=la0 C (show 0≤(k:ℝ)*t^2/16 by positivity)
 rw [x11 k hk0 t]
 have F:(k:ℝ)^2/2*(((k:ℝ)*t)^2/2744)≤
     ∑ d ∈ range k,((k-d:ℕ):ℝ)*(1-Real.cos ((d:ℝ)*t)):=by
   nlinarith only [S,T,B]
 have F':=la0 F (show 0≤2/(k:ℝ)^2 by positivity)
 calc
   _=(2/(k:ℝ)^2)*((k:ℝ)^2/2*(((k:ℝ)*t)^2/2744)):=by field_simp [hkpos.ne']
   _≤ _:=F'
theorem xbm (k:ℕ) (hk:4≤k) (t:ℝ) (ht:0≤t) (htπ:t≤Real.pi) :
   min 1 (((k:ℝ)*t)^2)/3000≤ 1-Complex.normSq (corr k t):=by
 by_cases h:t≤4/(k:ℝ)
 · apply (le_trans _ (xfc k hk t ht h))
   have h1:=min_le_right (1:ℝ) (((k:ℝ)*t)^2)
   have h2:=sq_nonneg ((k:ℝ)*t)
   linarith
 · have H:=xf6 k (by omega) t (le_of_lt (lt_of_not_ge h)) htπ
   exact (la7 (min_le_left _ _) (by norm_num)).trans H
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
theorem xeh {k:ℕ} (hk:0<k) (t:ℝ) :
   (∑ j:Fin k,Complex.normSq (x1x k t j))=1:=by
 have hk' : (0:ℝ)<k:=by exact_mod_cast hk
 have E (i:Fin k):Complex.normSq (x1x k t i)=1/(k:ℝ):=by
   rw [x1x,Complex.normSq_mul,Complex.normSq_ofReal,← Complex.sq_norm,norm_pow,x2j,one_pow,one_pow,mul_one]
   rw [← pow_two,inv_pow,Real.sq_sqrt hk'.le,one_div]
 simp_rw [E]
 simp only [la9,card_univ,lac,la4]
 field_simp [hk'.ne']
theorem xeg {k:ℕ} (hk:0<k) (t u:ℝ) :
   (∑ j:Fin k,conj (x1x k u j)*x1x k t j)=corr k (t-u):=by
 have hk' : (0:ℝ)<k:=by exact_mod_cast hk
 have hs:0<Real.sqrt (k:ℝ):=Real.sqrt_pos.mpr hk'
 have E:(((Real.sqrt (k:ℝ))⁻¹:ℝ):ℂ)*(((Real.sqrt (k:ℝ))⁻¹:ℝ):ℂ)=(k:ℂ)⁻¹:=by
   rw [← Complex.ofReal_mul,← pow_two,inv_pow,Real.sq_sqrt hk'.le,Complex.ofReal_inv,Complex.ofReal_natCast]
 unfold x1x corr
 rw [← Fin.sum_univ_eq_sum_range (fun j=> phase (t-u)^j),Finset.mul_sum]
 apply la2 rfl
 intro j hj
 rw [map_mul,Complex.conj_ofReal,map_pow]
 calc
   _=((((Real.sqrt (k:ℝ))⁻¹:ℝ):ℂ)*(((Real.sqrt (k:ℝ))⁻¹:ℝ):ℂ))*
       ((conj (phase u))^j.val*phase t^j.val):=by ring
   _=(k:ℂ)⁻¹*phase (t-u)^j.val:=by
     rw [E,← mul_pow,xei,x3s,show -u+t=t-u by ring]
theorem xfk (k:ℕ) (hk:0<k) (t:ℝ) :
   Complex.normSq (corr k (-t))=Complex.normSq (corr k t):=by
 have H:=x11 k hk (-t)
 have H':=x11 k hk t
 simp only [mul_neg,Real.cos_neg] at H
 linarith only [H,H']
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
theorem xcl (t:ℝ):phase (t+2*Real.pi)=phase t:=by
 have E:phase (2*Real.pi)=1:=by
   unfold phase
   rw [show Complex.I*((2*Real.pi:ℝ):ℂ)=2*(Real.pi:ℂ)*Complex.I by push_cast; ring]
   exact Complex.exp_two_pi_mul_I
 rw [← x3s,E,mul_one]
theorem xcm (t:ℝ):phase (t-2*Real.pi)=phase t:=by
 simpa only [sub_add_cancel] using (xcl (t-2*Real.pi)).symm
theorem xf4 (k:ℕ) (t:ℝ):corr k (t+2*Real.pi)=corr k t:=by
 unfold corr
 simp only [xcl]
theorem xcv (k:ℕ) (t:ℝ):corr k (t-2*Real.pi)=corr k t:=by
 unfold corr
 simp only [xcm]
theorem x9l {t u:ℝ} (ht:t∈Set.Icc (0:ℝ) (2*Real.pi))
   (hu:u∈Set.Icc (0:ℝ) (2*Real.pi)):0≤zk t u:=by
 unfold zk
 apply le_min (abs_nonneg _)
 have H : |t-u| ≤ 2*Real.pi:=abs_le.mpr ⟨by linarith [ht.1,hu.2],by linarith [ht.2,hu.1]⟩
 linarith
theorem xb5 {k:ℕ} (hk:4≤k) {t u:ℝ}
   (ht:t∈Set.Icc (0:ℝ) (2*Real.pi)) (hu:u∈Set.Icc (0:ℝ) (2*Real.pi)) :
   min 1 (((k:ℝ)*zk t u)^2)/3000≤
     1-Complex.normSq (∑ j:Fin k,conj (x1x k u j)*x1x k t j):=by
 rw [xeg (by omega)]
 have H:=x9l ht hu
 have hD:zk t u≤Real.pi:=by
   unfold zk
   rcases le_total |t-u| Real.pi with hl|hl
   · exact (min_le_left _ _).trans hl
   · have h:=min_le_right |t-u| (2*Real.pi-|t-u|)
     linarith
 have B:=xbm k hk (zk t u) H hD
 have E:Complex.normSq (corr k (zk t u))=Complex.normSq (corr k (t-u)):=by
   unfold zk
   rcases le_total 0 (t-u) with h0|h0
   · rw [abs_of_nonneg h0]
     rcases le_total (t-u) Real.pi with h|h
     · rw [min_eq_left (by linarith)]
     · rw [min_eq_right (by linarith),show 2*Real.pi-(t-u)=-(t-u-2*Real.pi) by ring,
         xfk k (by omega),xcv]
   · rw [abs_of_nonpos h0]
     rcases le_total (-(t-u)) Real.pi with h|h
     · rw [min_eq_left (by linarith),xfk k (by omega)]
     · rw [min_eq_right (by linarith),show 2*Real.pi-(-(t-u))=t-u+2*Real.pi by ring,xf4]
 rw [E] at B
 exact B
theorem xex {k:ℕ} {A:Type*} [Fintype A] (hk:0<k) (i:Fin k) (f:A→ℝ) :
   (∑ x:Fin k→A,f (x i))=(Fintype.card A:ℝ)^(k-1)*(∑ a:A,f a):=by
 obtain ⟨m,rfl⟩ : ∃ m,k=m+1:=⟨k-1,by omega⟩
 classical
 let e:=Fin.insertNthEquiv (fun _:Fin (m+1)=> A) i
 have H:=Equiv.sum_comp e (fun x=> f (x i))
 have E:(∑ q:A×(Fin m→A),f ((e q) i))=∑ q:A×(Fin m→A),f q.1:=by simp [e]
 rw [E,Fintype.sum_prod_type] at H
 simp only [la9,card_univ,la4,Fintype.card_fun,lac,Nat.cast_pow,← mul_sum] at H
 rw [← H,show m+1-1=m by omega]
theorem xeo {k:ℕ} {A:Type*} [Fintype A] (hk:0<k) (i:Fin k) (f:A→A→ℝ) :
   (∑ x:Fin k→A,∑ y:Fin k→A,f (x i) (y i))=
     ((Fintype.card A:ℝ)^(k-1))^2*(∑ a:A,∑ b:A,f a b):=by
 simp_rw [xex hk]
 rw [← mul_sum]
 rw [xex hk i (fun a:A=> ∑ b:A,f a b)]
 ring
end x1
namespace x1
open Matrix Complex Finset
open scoped BigOperators ComplexConjugate
noncomputable def x6c {k:ℕ} {A:Type*} (θ:Fin k→A→ℝ) (x:Fin k→A) :
   Matrix (Fin k) (Fin k) ℂ:=fun i j=>x1x k (θ i (x i)) j
noncomputable def x20 {k:ℕ} (a b:ℝ):ℝ:=min 1 (((k:ℝ)*zk a b)^2)
theorem x6k {k:ℕ} {A:Type*} [Fintype A] [Nonempty A] (hk:4≤k)
   (θ:Fin k→A→ℝ) (hθ : ∀ i a,θ i a∈Set.Icc (0:ℝ) (2*Real.pi))
   (d:(Fin k→A)→ℝ) (Cp:ℝ)
   (hpolar : ∀ x,∃ Q:Matrix (Fin k) (Fin k) ℂ,Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧
       x7.frob2 (x6c θ x-Q)≤Cp*d x) :
   (∑ i:Fin k,∑ a:A,∑ b:A,x20 (k:=k) (θ i a) (θ i b))/(Fintype.card A:ℝ)^2≤
     450000*Cp*((∑ x:Fin k→A,d x)/(Fintype.card (Fin k→A):ℝ)):=by
 classical
 have hk0:0<k:=by omega
 choose Q hQ hQ' hE using hpolar
 let M:=x6c θ
 let n:ℝ:=Fintype.card A
 let L:ℝ:=n^(k-1)
 let C:ℝ:=Fintype.card (Fin k→A)
 have hn:0<n:=by dsimp [n]; exact_mod_cast Fintype.card_pos
 have hL:0<L:=by dsimp [L]; positivity
 have Ecard:C=n*L:=by
   unfold C L n
   rw [Fintype.card_fun,lac,Nat.cast_pow,← pow_succ' _ (k-1),show k-1+1=k by omega]
 have hM (x:Fin k→A) (i:Fin k) : ∑ j:Fin k,Complex.normSq (M x i j)=1:=
   xeh hk0 _
 have hmix (x y:Fin k→A) (m:Fin k→Bool):M (x7.woven m x y)=x7.mixed (M x) (M y) m:=by
   ext i j
   cases hm:m i<;> simp [M,x6c,x7.woven,x7.mixed,hm]
 have H:=x7.x4v M Q hM hQ hQ' hmix
 change _≤ 150*C*∑ x,x7.frob2 (M x-Q x) at H
 have Hsum:=la3 (s:=univ) (fun x _=> hE x)
 rw [← mul_sum] at Hsum
 have Hcross:(∑ x:Fin k→A,∑ y:Fin k→A,∑ i:Fin k,x20 (k:=k) (θ i (x i)) (θ i (y i)))≤
     3000*(∑ x:Fin k→A,∑ y:Fin k→A,∑ i:Fin k,x7.loss (M x i) (M y i)):=by
   simp only [mul_sum]
   apply la3
   intro x hx
   apply la3
   intro y hy
   apply la3
   intro i hi
   have H0:=xb5 hk (hθ i (x i)) (hθ i (y i))
   change x20 (k:=k) (θ i (x i)) (θ i (y i))/3000≤ x7.loss (M x i) (M y i) at H0
   linarith
 have Hbound:(∑ x:Fin k→A,∑ y:Fin k→A,∑ i:Fin k,x20 (k:=k) (θ i (x i)) (θ i (y i)))≤
     450000*Cp*C*(∑ x:Fin k→A,d x):=by
   have hc:0≤C:=by dsimp [C]; positivity
   have H1:=la0 Hsum (show 0≤150*C by positivity)
   nlinarith only [Hcross,H,H1]
 have HF:(∑ x:Fin k→A,∑ y:Fin k→A,∑ i:Fin k,x20 (k:=k) (θ i (x i)) (θ i (y i)))=
     L^2*(∑ i:Fin k,∑ a:A,∑ b:A,x20 (k:=k) (θ i a) (θ i b)):=by
   calc
     _= ∑ x:Fin k→A,∑ i:Fin k,∑ y:Fin k→A,x20 (k:=k) (θ i (x i)) (θ i (y i)):=by
       apply la2 rfl
       intro x hx
       rw [sum_comm]
     _= ∑ i:Fin k,∑ x:Fin k→A,∑ y:Fin k→A,x20 (k:=k) (θ i (x i)) (θ i (y i)):=sum_comm
     _= ∑ i:Fin k,L^2*(∑ a:A,∑ b:A,x20 (k:=k) (θ i a) (θ i b)):=by
       apply la2 rfl
       intro i hi
       exact xeo hk0 i (fun a b=>x20 (k:=k) (θ i a) (θ i b))
     _=_:=by rw [← mul_sum]
 rw [HF,Ecard] at Hbound
 change _/n^2≤ 450000*Cp*((∑ x,d x)/C)
 rw [Ecard]
 apply (div_le_iff₀ (show 0<n^2 by positivity)).mpr
 apply le_of_mul_le_mul_left _ (show 0<L^2 by positivity)
 have EE:L^2*(450000*Cp*((∑ x,d x)/(n*L))*n^2)=450000*Cp*(n*L)*(∑ x,d x):=by
   field_simp [hn.ne',hL.ne']
   <;> ring
 rw [EE]
 exact Hbound
end x1
end
section
open Finset Matrix
open scoped BigOperators ComplexConjugate
namespace x1
open Matrix Complex Finset
open scoped BigOperators ComplexConjugate
theorem xg2 (x r:ℝ) (hr:0<r) (hr1:r≤1) :
   min 1 ((x/r)^2)≤(1/r^2)*min 1 (x^2):=by
 rcases le_total (x^2) 1 with h|h
 · rw [min_eq_right h]
   apply (min_le_right _ _).trans
   apply le_of_eq
   ring
 · rw [min_eq_left h]
   apply (min_le_left _ _).trans
   rw [mul_one]
   apply (le_div_iff₀ (show 0<r^2 by positivity)).mpr
   nlinarith only [pow_le_pow_left₀ hr.le hr1 2]
theorem xav (k:ℕ) (hk:0<k) (d:ℝ) :
   let r:=2*Real.pi/((k:ℝ)*10^8)
   min 1 ((d/r)^2)≤10^15*min 1 (((k:ℝ)*d)^2):=by
 intro r
 have hk' : (0:ℝ)<k:=by exact_mod_cast hk
 let R:=(k:ℝ)*r
 have hr:0<r:=by dsimp [r]; positivity
 have hR:0<R:=by dsimp [R]; positivity
 have HE:R=2*Real.pi/10^8:=by dsimp [R,r]; field_simp [hk'.ne']
 have HR1:R≤1:=by rw [HE]; linarith [Real.pi_lt_d2]
 have H:=xg2 ((k:ℝ)*d) R hR HR1
 have E:(k:ℝ)*d/R=d/r:=by dsimp [R]; field_simp [hk'.ne',hr.ne']
 rw [E] at H
 have E2:1/R^2≤(10:ℝ)^15:=by
   apply (div_le_iff₀ (show 0<R^2 by positivity)).mpr
   rw [HE]
   have Hπ:=pow_le_pow_left₀ (show 0≤(3:ℝ) by norm_num) Real.pi_gt_three.le 2
   nlinarith only [Hπ]
 exact H.trans (la1 E2 (le_min zero_le_one (sq_nonneg _)))
theorem x6s {k:ℕ} {A:Type*} [Fintype A] [Nonempty A] (hk:4≤k)
   (θ:Fin k→A→ℝ) (hθ : ∀ i a,θ i a∈Set.Icc (0:ℝ) (2*Real.pi))
   (d:(Fin k→A)→ℝ)
   (hpolar : ∀ x,∃ Q:Matrix (Fin k) (Fin k) ℂ,Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧
       x7.frob2 (x6c θ x-Q)≤30000*d x) :
   let r:=2*Real.pi/((k:ℝ)*10^8)
   (∑ i:Fin k,∑ a:A,∑ b:A,min 1 ((zk (θ i a) (θ i b)/r)^2))/(Fintype.card A:ℝ)^2≤
     1.35*10^25*((∑ x:Fin k→A,d x)/(Fintype.card (Fin k→A):ℝ)):=by
 intro r
 have H:=x6k hk θ hθ d 30000 hpolar
 have Hp:(0:ℝ)<(Fintype.card A:ℝ):=by exact_mod_cast Fintype.card_pos
 have E:(∑ i:Fin k,∑ a:A,∑ b:A,min 1 ((zk (θ i a) (θ i b)/r)^2))≤
     10^15*(∑ i:Fin k,∑ a:A,∑ b:A,x20 (k:=k) (θ i a) (θ i b)):=by
   simp only [mul_sum]
   apply la3
   intro i hi
   apply la3
   intro a ha
   apply la3
   intro b hb
   exact xav k (by omega) _
 have E1:=la7 E (sq_nonneg (Fintype.card A:ℝ))
 have E2:=la0 H (show 0≤(10:ℝ)^15 by positivity)
 calc
   _≤ 10^15*(∑ i:Fin k,∑ a:A,∑ b:A,x20 (k:=k) (θ i a) (θ i b))/(Fintype.card A:ℝ)^2:=E1
   _=10^15*((∑ i:Fin k,∑ a:A,∑ b:A,x20 (k:=k) (θ i a) (θ i b))/(Fintype.card A:ℝ)^2):=by ring
   _≤ 10^15*(450000*30000*((∑ x:Fin k→A,d x)/(Fintype.card (Fin k→A):ℝ))):=E2
   _=_:=by ring
end x1
open Finset Matrix
open scoped BigOperators ComplexConjugate
namespace x5
open Finset Matrix
open scoped BigOperators ComplexConjugate
theorem x4k {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A]
   (hk:4≤k) (θ:Fin k→A→ℝ) (hθ : ∀ i a,θ i a∈Set.Ico (0:ℝ) (2*Real.pi)) :
   let r:=2*Real.pi/((k:ℝ)*10^8)
   let σ:=2*Real.pi/k/100
   let d:=fun (x:Fin k→A)=>x4.xn σ (fun i=>θ i (x i))
   (∑ i:Fin k,∑ a:A,∑ b:A,min 1 ((x1.zk (θ i a) (θ i b)/r)^2))/(Fintype.card A:ℝ)^2≤
     1.35*10^25*((∑ x:Fin k→A,d x)/(Fintype.card (Fin k→A):ℝ)):=by
 intro r σ d
 have H (x:Fin k→A) : ∃ Q:Matrix (Fin k) (Fin k) ℂ,Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧
       x7.frob2 (x1.x6c θ x-Q)≤30000*d x:=
   x6x hk (fun i=>θ i (x i)) (fun i=>hθ i (x i))
 exact x1.x6s hk θ (fun i a=>⟨(hθ i a).1,(hθ i a).2.le⟩) d H
end x5
end
section
open Finset
open scoped BigOperators
namespace x3
abbrev qC:=AddCircle (2*Real.pi)
noncomputable def zi {I:Type*} [Fintype I] (z:I→qC) (r:ℝ) (c:qC):ℝ:=
 ∑ i,min 1 ((‖z i-c‖/r)^2)
noncomputable def loss (r:ℝ) (z c:qC):ℝ:=min 1 ((‖z-c‖/r)^2)
noncomputable def xq {I:Type*} [Fintype I] (z:I→qC) (c:qC) (r:ℝ):Finset I:=
 univ.filter (fun i=>‖z i-c‖<r)
noncomputable def xt {I:Type*} [Fintype I] [DecidableEq I] (z:I→qC) (c:qC) (r:ℝ) (i:I):qC:=
 if i∈xq z c r then c else z i
theorem x8m (r:ℝ) (z c:qC):0≤loss r z c:=by unfold loss;positivity
theorem xfb (r:ℝ) (z c:qC):loss r z c≤1:=min_le_left _ _
theorem xg1 (r:ℝ) (z c:qC):loss r z c=loss r c z:=by
 unfold loss
 rw [← neg_sub,norm_neg]
theorem xb7 {r:ℝ} (hr:0<r) {z c:qC} (h:r≤‖z-c‖):loss r z c=1:=by
 unfold loss
 have H:1≤‖z-c‖/r:=(le_div_iff₀ hr).mpr (by simpa using h)
 rw [min_eq_left (by nlinarith only [H,sq_nonneg (‖z-c‖/r-1)])]
theorem x8y {I:Type*} [Fintype I] (z:I→qC) (c:qC) (r:ℝ)
   (hr:0<r):(Fintype.card I:ℝ)-(xq z c r).card≤zi z r c:=by
 classical
 have H (i:I):(if i∈xq z c r then (0:ℝ) else 1)≤loss r (z i) c:=by
   by_cases hi:i∈xq z c r
   · simpa [hi] using x8m r (z i) c
   · have h:r≤‖z i-c‖:=by
       by_contra H
       exact hi (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge H⟩)
     simp [hi,xb7 hr h]
 have E:=la3 (s:=univ) (fun i _=>H i)
 have HE:(∑ i:I,if i∈xq z c r then (0:ℝ) else 1)=(Fintype.card I:ℝ)-(xq z c r).card:=by
   let s:=xq z c r
   have H0 (i:I):(if i∈s then (0:ℝ) else 1)=1-(if i∈s then 1 else 0):=by split_ifs<;> norm_num
   change (∑ i,if i∈s then (0:ℝ) else 1)=_
   simp_rw [H0,lad,la9,card_univ,la4,mul_one,← sum_filter]
   rw [show (univ.filter fun i=>i∈s)=s by ext i;simp]
   simp [s]
 rw [HE] at E
 exact E
theorem x8x {I:Type*} [Fintype I] [DecidableEq I] (z:I→qC) (c w:qC) (r:ℝ) :
   zi z r w-(xq z c r).card≤zi (xt z c r) r w:=by
 classical
 have H (i:I):loss r (z i) w-(if i∈xq z c r then (1:ℝ) else 0)≤
     loss r (xt z c r i) w:=by
   by_cases hi:i∈xq z c r
   · simp only [if_pos hi,xt]
     linarith only [xfb r (z i) w,x8m r c w]
   · simp [hi,xt]
 have E:=la3 (s:=univ) (fun i _=>H i)
 rw [lad] at E
 have HE:(∑ i:I,if i∈xq z c r then (1:ℝ) else 0)=((xq z c r).card:ℝ):=by
   rw [← sum_filter,la9,la4,mul_one,show (univ.filter fun i=>i∈xq z c r)=xq z c r by ext i;simp]
 rw [HE] at E
 exact E
theorem x9o {I:Type*} [Fintype I] [DecidableEq I]
   (z:I→qC) (c:qC) (r:ℝ) (hr:0<r)
   (hmin : ∀ w,zi z r c≤zi z r w) :
   ((Fintype.card I:ℝ)-(xq z c r).card)*(Fintype.card I:ℝ)/2≤
     ∑ i:I,∑ j:I,loss r (xt z c r i) (xt z c r j):=by
 classical
 let S:=xq z c r
 let n:ℝ:=Fintype.card I
 let m:ℝ:=S.card
 have hm:0≤ m:=by positivity
 have hmn:m≤ n:=by dsimp [m,n];exact_mod_cast card_le_univ S
 by_cases H:n≤4*m
 · have H0 (i j:I):((if i∈S then (1:ℝ) else 0)*(if j∈S then 0 else 1))+
       ((if i∈S then (0:ℝ) else 1)*(if j∈S then 1 else 0))≤ loss r (xt z c r i) (xt z c r j):=by
     by_cases hi:i∈S<;> by_cases hj:j∈S
     · simpa [hi,hj] using x8m r (xt z c r i) (xt z c r j)
     · have hb:r≤‖z j-c‖:=by
         by_contra Hb
         exact hj (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge Hb⟩)
       simp only [hi,hj,if_true,if_false,one_mul,zero_mul,add_zero,xt]
       rw [xg1]
       simp [S] at hi hj
       simp [hi,hj,xb7 hr hb]
     · have hb:r≤‖z i-c‖:=by
         by_contra Hb
         exact hi (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge Hb⟩)
       simp only [hi,hj,if_true,if_false,one_mul,zero_mul,zero_add,xt]
       simp [S] at hi hj
       simp [hi,hj,xb7 hr hb]
     · simpa [hi,hj] using x8m r (xt z c r i) (xt z c r j)
   have E:=la3 (s:=univ) (fun i _=>la3 (s:=univ) (fun j _=>H0 i j))
   simp only [la5,← mul_sum,← sum_mul] at E
   have Hs:(∑ i:I,if i∈S then (1:ℝ) else 0)=m:=by
     rw [← sum_filter,la9,la4,mul_one,show (univ.filter fun i=>i∈S)=S by ext i;simp]
   have Hc:(∑ i:I,if i∈S then (0:ℝ) else 1)=n-m:=by
     have E0 (i:I):(if i∈S then (0:ℝ) else 1)=1-(if i∈S then 1 else 0):=by split_ifs<;> norm_num
     simp_rw [E0,lad,Hs,la9,card_univ,la4,mul_one]
     rfl
   rw [Hs,Hc] at E
   change (n-m)*n/2≤_
   nlinarith only [E,mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr H)]
 · have Hb : ∀ w,n-2*m≤zi (xt z c r) r w:=by
     intro w
     have T:=x8x z c w r
     have T0:=x8y z c r hr
     have T1:=hmin w
     change zi z r w-m≤_ at T
     change n-m≤zi z r c at T0
     linarith only [T,T0,T1]
   have HH (i:I):n-2*m≤∑ j:I,loss r (xt z c r j) (xt z c r i):=Hb _
   have E:=la3 (s:=univ) (fun i _=>HH i)
   simp only [la9,card_univ,la4] at E
   change (n:(ℝ))*(n-2*m)≤_ at E
   change (n-m)*n/2≤_
   rw [sum_comm]
   have hn:0≤ n:=by positivity
   apply le_trans _ E
   nlinarith only [mul_nonneg hn (sub_nonneg.mpr (show 3*m≤n by linarith [hm,lt_of_not_ge H]))]
end x3
namespace x3
open Finset
open scoped BigOperators
noncomputable def xj (z:qC):ℝ:=
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 (AddCircle.equivIco (2*Real.pi) 0 z:ℝ)
theorem xr (z:qC):xj z∈Set.Ico (0:ℝ) (2*Real.pi):=by
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 unfold xj
 simpa using (AddCircle.equivIco (2*Real.pi) 0 z).property
theorem xw (z:qC):((xj z:ℝ):qC)=z:=by
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 unfold xj
 exact AddCircle.coe_equivIco
theorem xdx (z w:qC) :
   x1.zk (xj z) (xj w)=‖z-w‖:=by
 have E : |xj z-xj w|≤2*Real.pi:=abs_le.mpr
   ⟨by linarith [(xr z).1,(xr w).2],
    by linarith [(xr z).2,(xr w).1]⟩
 rw [← x1.zq E]
 unfold x1.cd
 rw [AddCircle.coe_sub,xw,xw]
theorem x2x {I A:Type*} [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
   (z:I→A→qC) (c:I→qC) (r D:ℝ) (hr:0<r) (hD:0≤D)
   (hmin : ∀ i w,zi (z i) r (c i)≤zi (z i) r w)
   (hclust:(∑ i:I,∑ a:A,∑ b:A,min 1 ((x1.zk
     (xj (xt (z i) (c i) r a)) (xj (xt (z i) (c i) r b))/r)^2))/(Fintype.card A:ℝ)^2
     ≤1.35*10^25*D) :
   (∑ i:I,(1-((xq (z i) (c i) r).card:ℝ)/(Fintype.card A:ℝ)))≤3*10^25*D:=by
 let n:ℝ:=Fintype.card A
 have hn:0<n:=by dsimp [n];exact_mod_cast Fintype.card_pos
 have H (i:I):=x9o (z i) (c i) r hr (hmin i)
 have H0:(∑ i:I,(n-((xq (z i) (c i) r).card:ℝ))*n/2)≤
     ∑ i:I,∑ a:A,∑ b:A,loss r (xt (z i) (c i) r a) (xt (z i) (c i) r b):=
   la3 fun i _=>H i
 simp_rw [xdx] at hclust
 change _/n^2≤1.35*10^25*D at hclust
 have E0:(∑ i:I,∑ a:A,∑ b:A,loss r (xt (z i) (c i) r a) (xt (z i) (c i) r b))≤
     (1.35*10^25*D)*n^2:=(div_le_iff₀ (show 0<n^2 by positivity)).mp hclust
 have E (i:I):(n-((xq (z i) (c i) r).card:ℝ))*n/2=
     (1-((xq (z i) (c i) r).card:ℝ)/n)*(n^2/2):=by field_simp [hn.ne']<;> ring
 simp_rw [E,← sum_mul] at H0
 have Q:(∑ i:I,(1-((xq (z i) (c i) r).card:ℝ)/n))≤2.7*10^25*D:=by
   apply (le_of_mul_le_mul_right _ (show 0<n^2/2 by positivity))
   nlinarith only [H0,E0]
 exact Q.trans (by nlinarith only [hD])
end x3
namespace x3
open Set
theorem x9x {I:Type*} [Fintype I] (z:I→qC) (r:ℝ) :
   Continuous (zi z r):=by
 unfold zi
 fun_prop
theorem x9y {I:Type*} [Fintype I] (z:I→qC) (r:ℝ) :
   ∃ c:qC,∀ w,zi z r c≤zi z r w:=by
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 have H:=(isCompact_univ:IsCompact (Set.univ:Set qC)).exists_isMinOn
   Set.univ_nonempty (x9x z r).continuousOn
 obtain ⟨c,hc,hmin⟩:=H
 exact ⟨c,fun w=>hmin (Set.mem_univ w)⟩
end x3
namespace x3
open Finset
open scoped BigOperators
theorem x1h {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) (c:Fin k→qC) :
   let r:=2*Real.pi/((k:ℝ)*10^8)
   let σ:=2*Real.pi/k/100
   let θ:=fun i a=>xj (xt (z i) (c i) r a)
   let d:=fun (x:Fin k→A)=>x4.xn σ (fun i=>θ i (x i))
   let D0:=(∑ x:Fin k→A,d x)/(Fintype.card (Fin k→A):ℝ)
   (∀ i w,zi (z i) r (c i)≤zi (z i) r w) →
     (∑ i:Fin k,(1-((xq (z i) (c i) r).card:ℝ)/(Fintype.card A:ℝ)))≤3*10^25*D0:=by
 intro r σ θ d D0 hmin
 have hr:0<r:=by dsimp [r];positivity
 have ht (i:Fin k) (a:A):θ i a∈Set.Ico (0:ℝ) (2*Real.pi):=xr _
 have hD:0≤D0:=by
   apply div_nonneg
   · apply sum_nonneg
     intro x hx
     exact (x4.z3 hk (fun i=>θ i (x i))
       (fun i=>⟨(ht i (x i)).1,(ht i (x i)).2.le⟩)).1
   · positivity
 have H:=x5.x4k hk θ ht
 exact x2x z c r D0 hr hD hmin H
theorem x2y {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) :
   let r:=2*Real.pi/((k:ℝ)*10^8)
   let σ:=2*Real.pi/k/100
   ∃ c:Fin k→qC,
     (∀ i w,zi (z i) r (c i)≤zi (z i) r w) ∧
     (∑ i:Fin k,(1-((xq (z i) (c i) r).card:ℝ)/(Fintype.card A:ℝ)))≤3*10^25*
       ((∑ x:Fin k→A,x4.xn σ (fun i=>xj (xt (z i) (c i) r (x i))))/
         (Fintype.card (Fin k→A):ℝ)):=by
 intro r σ
 choose c hc using fun i=>x9y (z i) r
 exact ⟨c,hc,x1h hk z c hc⟩
end x3
end
section
open Real Set Finset
open scoped BigOperators
namespace x3
noncomputable def xp (z:qC):ℝ:=
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 (AddCircle.equivIco (2*Real.pi) (-Real.pi) z:ℝ)
theorem xbw (z:qC) : |xp z|≤Real.pi:=by
 unfold xp
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 apply abs_le.mpr
 have H:=(AddCircle.equivIco (2*Real.pi) (-Real.pi) z).property
 exact ⟨H.1,by linarith [H.2]⟩
theorem x14 (z:qC):((xp z:ℝ):qC)=z:=by
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 unfold xp
 exact AddCircle.coe_equivIco
theorem qzf (z:qC) : ‖z‖=|xp z|:=by
 conv_lhs=> rw [← x14 z]
 apply (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity)).mpr
 rw [abs_of_pos (show 0<(2:ℝ)*Real.pi by positivity),show 2*Real.pi/2=Real.pi by ring]
 exact xbw z
theorem x3t (z c:qC) (e:ℝ)
   (h : |xp (z-c)-e|≤Real.pi) :
   ‖z-(c+(e:qC))‖=|xp (z-c)-e|:=by
 have E:z-(c+(e:qC))=((xp (z-c)-e:ℝ):qC):=by
   rw [AddCircle.coe_sub,x14]
   abel
 rw [E]
 apply (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity)).mpr
 rw [abs_of_pos (show 0<(2:ℝ)*Real.pi by positivity),show 2*Real.pi/2=Real.pi by ring]
 exact h
theorem xbv (z c:qC) (e:ℝ) : |‖z-(c+(e:qC))‖-‖z-c‖|≤|e|:=by
 have E:(z-(c+(e:qC)))-(z-c)=(-(e:ℝ):qC):=by
   abel
 apply (abs_norm_sub_norm_le _ _).trans
 rw [E,norm_neg]
 rcases le_total |e| Real.pi with H|H
 · rw [(AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity)).mpr (by
     rw [abs_of_pos (show 0<(2:ℝ)*Real.pi by positivity),show 2*Real.pi/2=Real.pi by ring];exact H)]
 · have H0:=AddCircle.norm_le_half_period (2*Real.pi) (x:=(e:qC)) (by positivity)
   rw [abs_of_pos (show 0<(2:ℝ)*Real.pi by positivity),show 2*Real.pi/2=Real.pi by ring] at H0
   exact H0.trans H
theorem x1z (z c:qC) (r e:ℝ) (hr:0<r) (hrπ:r<Real.pi/4)
   (hc : |xp (z-c)|<r) (he : |e|<r-|xp (z-c)|) :
   min 1 ((‖z-(c+(e:qC))‖/r)^2)=((xp (z-c)-e)/r)^2:=by
 have H : |xp (z-c)-e|≤|xp (z-c)|+|e|:=by
   simpa using abs_sub_le (xp (z-c)) 0 e
 have H0 : |xp (z-c)-e|<r:=by linarith
 rw [x3t z c e (by linarith [la6])]
 rw [div_pow,sq_abs,← div_pow]
 apply min_eq_right
 have H1 : |xp (z-c)-e|/r≤1:=(div_le_one hr).mpr H0.le
 have H2:=pow_le_pow_left₀ (show 0≤|xp (z-c)-e|/r by positivity) H1 2
 rw [div_pow,sq_abs,← div_pow] at H2
 simpa using H2
theorem x1m (z c:qC) (r e:ℝ) (hr:0<r)
   (hc:r<‖z-c‖) (he : |e|<‖z-c‖-r) :
   min 1 ((‖z-(c+(e:qC))‖/r)^2)=1:=by
 have H:=abs_le.mp (xbv z c e)
 have H0:r<‖z-(c+(e:qC))‖:=by linarith [H.1]
 apply min_eq_left
 have H1:1≤‖z-(c+(e:qC))‖/r:=(le_div_iff₀ hr).mpr (by simpa using H0.le)
 exact (by have H:=pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) H1 2; simpa using H)
end x3
namespace xa
theorem x4l {I:Type*} [Fintype I] [DecidableEq I]
   (δ:I→ℝ) (r e:ℝ) (hr:0<r) (he:0<e) (he' : e*(Fintype.card I:ℝ)<r)
   (hu : ∀ i,δ i≤2*e^2) (hb : ∃ i,δ i≤e^2-2*r*e) :
   (∑ i,δ i)<0:=by
 obtain ⟨b,hb⟩:=hb
 have E:(∑ i,δ i)≤ ∑ i:I,(2*e^2-(if i=b then 2*r*e else 0)):=by
   apply la3
   intro i hi
   by_cases h:i=b
   · subst i
     simp only [if_pos rfl,ite_true]
     nlinarith only [hb,sq_nonneg e]
   · simpa only [if_neg h,sub_zero] using hu i
 have H:(∑ i:I,(if i=b then 2*r*e else 0))=2*r*e:=by simp
 rw [lad,la9,card_univ,la4,H] at E
 have F:=mul_lt_mul_of_pos_right he' (show 0<2*e by positivity)
 nlinarith only [E,F]
theorem x8z (m S ε:ℝ) (hm:0≤ m) (hε:0<ε)
   (h : ∀ t:ℝ,|t| < ε → 0≤ m*t^2-2*t*S):S=0:=by
 by_contra hn
 have hs:0< |S|:=abs_pos.mpr hn
 let e:=min (ε/2) (|S|/(m+1))
 have hm1:0< m+1:=by linarith
 have ep:0<e:=lt_min (by positivity) (div_pos hs hm1)
 have heε:e<ε:=(min_le_left _ _).trans_lt (by linarith)
 have heS:e*(m+1)≤ |S|:=(le_div_iff₀ hm1).mp (min_le_right _ _)
 have He:m*e^2< e*|S|:=by
   have H:=la1 heS ep.le
   nlinarith only [H,sq_pos_of_ne_zero ep.ne']
 rcases le_total 0 S with hs0|hs0
 · have H:=h e (by rwa [abs_of_pos ep])
   rw [abs_of_nonneg hs0] at He
   nlinarith only [H,He,mul_pos ep (lt_of_le_of_ne hs0 (Ne.symm hn))]
 · have H:=h (-e) (by rwa [abs_neg,abs_of_pos ep])
   rw [abs_of_nonpos hs0] at He
   nlinarith only [H,He,mul_neg_of_pos_of_neg ep (lt_of_le_of_ne hs0 hn)]
end xa
namespace x3
open Real Set Finset
open scoped BigOperators
noncomputable def core {I:Type*} [Fintype I] (z:I→qC) (c:qC) (r:ℝ):Finset I:=
   univ.filter fun i=>|xp (z i-c)|<r
noncomputable def xec (u r:ℝ):ℝ:=
   if |u|=r then r/2 else min (r/2) (abs (|u| - r)/2)
theorem xfo (u r:ℝ) (hr:0<r):0< xec u r:=by
 unfold xec
 split_ifs with h
 · positivity
 · exact lt_min (by positivity) (div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num))
theorem xbg {I:Type*} [Fintype I] [Nonempty I] (z:I→qC) (c:qC) (r:ℝ) (hr:0<r) :
   ∃ ε:ℝ,0<ε ∧ ∀ i,ε≤ xec (xp (z i-c)) r:=by
 classical
 let S:=(univ:Finset I).image (fun i=>xec (xp (z i-c)) r)
 have hS:S.Nonempty:=univ_nonempty.image _
 let ε:=S.min' hS
 have Hε:ε∈S:=min'_mem S hS
 obtain ⟨i,hi,he⟩:=mem_image.mp Hε
 refine ⟨ε,?_,?_⟩
 · rw [← he]
   exact xfo _ _ hr
 · intro j
   exact min'_le _ _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
theorem xds (u r:ℝ):xec u r≤r/2:=by unfold xec;split_ifs<;> simp [min_le_left]
theorem x5q {u r:ℝ} (h : |u|≠r):xec u r≤ abs (|u| - r)/2:=by unfold xec;rw [if_neg h];exact min_le_right _ _
noncomputable def x1j (z c:qC) (r e:ℝ):ℝ:=min 1 ((‖z-(c+(e:qC))‖/r)^2)
theorem x31 (z c:qC) (r e:ℝ) (hr:0<r) (hrπ:r<Real.pi/4)
   (he:0<e) (he' : e<r/2) (hb : |xp (z-c)|=r) :
   r^2*(x1j z c r e+x1j z c r (-e)-2*x1j z c r 0)=e^2-2*r*e:=by
 let u:=xp (z-c)
 have Hplus : |u-e|≤Real.pi:=(by
   have H:=abs_sub_le u 0 e
   simp only [sub_zero,zero_sub,abs_neg] at H
   change |u|=r at hb
   rw [hb,abs_of_pos he] at H
   linarith [la6])
 have Hminus : |u-(-e)|≤Real.pi:=by
   have H:=abs_sub_le u 0 (-e)
   simp only [sub_zero,zero_sub,neg_neg] at H
   change |u|=r at hb
   rw [hb,abs_of_pos he] at H
   linarith [la6]
 have Hzero : |u-0|≤Real.pi:=by
   change |u|=r at hb
   rw [sub_zero,hb]
   linarith [la6]
 unfold x1j
 rw [x3t z c e Hplus,x3t z c (-e) Hminus,x3t z c 0 Hzero,sub_zero,sub_neg_eq_add]
 change r^2*(min 1 ((|u-e|/r)^2)+min 1 ((|u+e|/r)^2)-2*min 1 ((|u|/r)^2))=e^2-2*r*e
 change |u|=r at hb
 have Hlow:0≤(r-e)/r:=div_nonneg (by linarith) hr.le
 have Hlow1:(r-e)/r≤1:=(div_le_one hr).mpr (by linarith)
 have Hhigh:1≤(r+e)/r:=(le_div_iff₀ hr).mpr (by linarith)
 have Glo:((r-e)/r)^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ Hlow Hlow1 2
 have Ghi:1≤((r+e)/r)^2:=by simpa only [one_pow] using pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) Hhigh 2
 rw [hb,div_self hr.ne',one_pow,min_self]
 rcases abs_cases u with ⟨heq,hpos⟩|⟨heq,hneg⟩
 · have U:u=r:=by linarith
   rw [U,abs_of_nonneg (by linarith:0≤r-e),abs_of_nonneg (by positivity:0≤r+e),min_eq_right Glo,min_eq_left Ghi]
   field_simp [hr.ne']
   <;> ring
 · have U:u=-r:=by linarith
   rw [U,abs_of_nonpos (by linarith : -r-e≤0),abs_of_nonpos (by linarith : -r+e≤0)]
   rw [show -(-r-e)=r+e by ring,show -(-r+e)=r-e by ring,min_eq_left Ghi,min_eq_right Glo]
   field_simp [hr.ne']
   <;> ring
theorem xfd {I:Type*} [Fintype I] [Nonempty I] (z:I→qC) (c:qC) (r:ℝ)
   (hr:0<r) (hrπ:r<Real.pi/4) (hmin : ∀ w,zi z r c≤zi z r w) :
   ∀ i,|xp (z i-c)|≠r:=by
 classical
 by_contra hn
 push_neg at hn
 obtain ⟨i,hi⟩:=hn
 obtain ⟨ε,hε,hmar⟩:=xbg z c r hr
 let n:ℝ:=Fintype.card I
 have hn0:0<n:=by dsimp [n]; exact_mod_cast Fintype.card_pos
 let e:=min (ε/2) (r/(2*n))
 have he:0<e:=lt_min (by positivity) (by positivity)
 have heε:e<ε:=(min_le_left _ _).trans_lt (by linarith)
 have hen:e*n<r:=by
   have H:=(le_div_iff₀ (show 0<2*n by positivity)).mp (min_le_right (ε/2) (r/(2*n)))
   nlinarith only [H,hr]
 have hehalf (j:I):e<r/2:=heε.trans_le ((hmar j).trans (xds _ _))
 let D:I→ℝ:=fun j=>r^2*(x1j (z j) c r e+x1j (z j) c r (-e)-2*x1j (z j) c r 0)
 have hD (j:I):D j≤2*e^2:=by
   rcases lt_trichotomy |xp (z j-c)| r with h|h|h
   · have hgap:=x5q (ne_of_lt h)
     have H:e<r-|xp (z j-c)|:=by
       have H0:=heε.trans_le ((hmar j).trans hgap)
       rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at H0
       linarith
     unfold D x1j
     rw [x1z _ _ r e hr hrπ h (by rwa [abs_of_pos he]),
         x1z _ _ r (-e) hr hrπ h (by rwa [abs_neg,abs_of_pos he]),
         x1z _ _ r 0 hr hrπ h (by rw [abs_zero]; linarith)]
     apply le_of_eq
     field_simp [hr.ne']
     <;> ring
   · rw [show D j=e^2-2*r*e from x31 _ _ _ _ hr hrπ he (hehalf j) h]
     nlinarith only [sq_nonneg e,mul_nonneg hr.le he.le]
   · have hgap:=x5q (ne_of_gt h)
     have H:e<‖z j-c‖-r:=by
       have H0:=heε.trans_le ((hmar j).trans hgap)
       rw [abs_of_pos (sub_pos.mpr h),← qzf] at H0
       linarith [qzf (z j-c)]
     have hc:r<‖z j-c‖:=by rwa [qzf]
     unfold D x1j
     rw [x1m _ _ _ e hr hc (by rwa [abs_of_pos he]),
         x1m _ _ _ (-e) hr hc (by rwa [abs_neg,abs_of_pos he]),
         x1m _ _ _ 0 hr hc (by rw [abs_zero]; linarith)]
     ring_nf
     positivity
 have hb : ∃ j,D j≤e^2-2*r*e:=⟨i,le_of_eq (x31 _ _ _ _ hr hrπ he (hehalf i) hi)⟩
 have H:=xa.x4l D r e hr he hen hD hb
 have HE:(∑ j,D j)=r^2*(zi z r (c+(e:qC))+zi z r (c+((-e:ℝ):qC))-2*zi z r c):=by
   unfold D zi x1j
   simp only [← mul_sum,la5,lad,AddCircle.coe_zero,add_zero]
 rw [HE] at H
 have Hmin1:=hmin (c+(e:qC))
 have Hmin2:=hmin (c+((-e:ℝ):qC))
 have Hnon:0≤zi z r (c+(e:qC))+zi z r (c+((-e:ℝ):qC))-2*zi z r c:=by linarith
 exact (not_lt_of_ge (mul_nonneg (sq_nonneg r) Hnon)) H
theorem xe8 {I:Type*} [Fintype I] [Nonempty I] (z:I→qC) (c:qC) (r:ℝ)
   (hr:0<r) (hrπ:r<Real.pi/4) (hmin : ∀ w,zi z r c≤zi z r w) :
   (∑ i∈core z c r,xp (z i-c))=0:=by
 classical
 have hb:=xfd z c r hr hrπ hmin
 obtain ⟨ε,hε,hmar⟩:=xbg z c r hr
 apply xa.x8z (core z c r).card _ ε (by positivity) hε
 intro e he
 have E (i:I):r^2*(x1j (z i) c r e-x1j (z i) c r 0)=
     if i∈core z c r then e^2-2*e*xp (z i-c) else 0:=by
   rcases lt_or_gt_of_ne (hb i) with h|h
   · have H0:=he.trans_le ((hmar i).trans (x5q (hb i)))
     rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at H0
     have H1 : |e|<r-|xp (z i-c)|:=by linarith
     unfold x1j
     rw [x1z _ _ r e hr hrπ h H1,x1z _ _ r 0 hr hrπ h (by rw [abs_zero]; linarith)]
     rw [if_pos (by simp [core,h])]
     field_simp [hr.ne']
     <;> ring
   · have H0:=he.trans_le ((hmar i).trans (x5q (hb i)))
     rw [abs_of_pos (sub_pos.mpr h),← qzf] at H0
     have hc:r<‖z i-c‖:=by rwa [qzf]
     have H1 : |e|<‖z i-c‖-r:=by linarith only [H0,hc]
     unfold x1j
     rw [x1m _ _ r e hr hc H1,x1m _ _ r 0 hr hc (by rw [abs_zero]; linarith)]
     rw [if_neg (by simp [core,not_lt.mpr h.le])]
     ring
 have H:=la2 (s₁:=(univ:Finset I)) rfl (fun i _=>E i)
 simp only [← mul_sum,lad,x1j,AddCircle.coe_zero,add_zero] at H
 rw [← sum_filter] at H
 have Hfilter:(univ.filter fun i=>i∈core z c r)=core z c r:=by ext i; simp
 rw [Hfilter,lad,la9,la4,← mul_sum] at H
 have Hmin:=hmin (c+(e:qC))
 have Hnon:=mul_nonneg (sq_nonneg r) (sub_nonneg.mpr Hmin)
 unfold zi at Hnon
 rw [H] at Hnon
 linarith only [Hnon]
end x3
namespace x3
open Finset
open scoped BigOperators
theorem x7u {I:Type*} [Fintype I] (z:I→qC) (c:qC) (r:ℝ) :
   xq z c r=core z c r:=by
 classical
 ext i
 simp [xq,core,qzf (z i-c)]
theorem x2v {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) :
   let r:=2*Real.pi/((k:ℝ)*10^8)
   let σ:=2*Real.pi/k/100
   ∃ c:Fin k→qC,
     (∀ i w,zi (z i) r (c i)≤zi (z i) r w) ∧
     (∀ i,∑ a∈xq (z i) (c i) r,xp (z i a-c i)=0) ∧
     (∑ i:Fin k,(1-((xq (z i) (c i) r).card:ℝ)/(Fintype.card A:ℝ)))≤3*10^25*
       ((∑ x:Fin k→A,x4.xn σ (fun i=>xj (xt (z i) (c i) r (x i))))/
         (Fintype.card (Fin k→A):ℝ)):=by
 intro r σ
 have hr:0<r:=by dsimp [r];positivity
 have hkR:(4:ℝ)≤k:=by exact_mod_cast hk
 have hrπ:r<Real.pi/4:=by
   dsimp [r]
   apply (div_lt_iff₀ (show 0<(k:ℝ)*10^8 by positivity)).mpr
   nlinarith only [la6,la1 hkR Real.pi_pos.le]
 obtain ⟨c,hc,H⟩:=x2y hk z
 refine ⟨c,hc,?_,H⟩
 intro i
 rw [x7u]
 exact xe8 (z i) (c i) r hr hrπ (hc i)
end x3
end
section
open Finset
open scoped BigOperators
namespace x5
noncomputable def xfs {I A:Type*} [DecidableEq I] (i j:I) (hij:i≠j) :
   (I→A) ≃ A×A×({x:I// x≠i ∧ x≠j}→A) where
 toFun x:=(x i,x j,fun l=>x l.val)
 invFun x l:=if h:l=i then x.1 else if h' : l=j then x.2.1 else x.2.2 ⟨l,h,h'⟩
 left_inv x:=by
   funext l
   by_cases h:l=i
   · subst l;simp
   · by_cases h' : l=j
     · subst l;simp [h]
     · simp [h,h']
 right_inv x:=by
   rcases x with ⟨a,b,y⟩
   change (_,_,_)=(a,b,y)
   have E:(fun l : {x:I// x≠i ∧ x≠j}=> if h:l.val=i then a else if h' : l.val=j then b else y ⟨l.val,h,h'⟩)=y:=by
     funext l
     simp [l.property.1,l.property.2]
   simp [hij,Ne.symm hij]
   funext l
   simp [l.property.1,l.property.2]
theorem x39 {I A:Type*} [Fintype I] [Fintype A] [Nonempty A] [DecidableEq I]
   (i j:I) (hij:i≠j) (f:A→A→ℝ) :
   (∑ x:I→A,f (x i) (x j))/(Fintype.card (I→A):ℝ)=
     (∑ a:A,∑ b:A,f a b)/(Fintype.card A:ℝ)^2:=by
 classical
 let E:=xfs (A:=A) i j hij
 let C:={x:I// x≠i ∧ x≠j}→A
 let n:ℝ:=Fintype.card A
 let m:ℝ:=Fintype.card C
 have hn:0<n:=by dsimp [n];exact_mod_cast Fintype.card_pos
 have hm:0< m:=by dsimp [m,C];exact_mod_cast Fintype.card_pos
 have hcard:(Fintype.card (I→A):ℝ)=n*n*m:=by
   have H:=Fintype.card_congr E
   rw [Fintype.card_prod,Fintype.card_prod] at H
   change (Fintype.card (I→A):ℝ)=(Fintype.card A:ℝ)*(Fintype.card A:ℝ)*(Fintype.card C:ℝ)
   exact_mod_cast (by simpa [Nat.mul_assoc,C] using H:Fintype.card (I→A)=Fintype.card A*Fintype.card A*Fintype.card C)
 have H:=Equiv.sum_comp E.symm (fun x:I→A=>f (x i) (x j))
 have HE (x:A×A×C):f ((E.symm x) i) ((E.symm x) j)=f x.1 x.2.1:=by
   simp [E,xfs,hij,Ne.symm hij]
 change (∑ x:A×A×C,f ((E.symm x) i) ((E.symm x) j))=_ at H
 simp_rw [HE] at H
 rw [Fintype.sum_prod_type] at H
 simp_rw [Fintype.sum_prod_type,la9,card_univ,la4] at H
 have HC:(∑ a:A,∑ b:A,m*f a b)=m*(∑ a:A,∑ b:A,f a b):=by simp_rw [← mul_sum]
 change (∑ a:A,∑ b:A,m*f a b)=_ at H
 rw [HC] at H
 rw [← H,hcard]
 change m*(∑ a:A,∑ b:A,f a b)/(n*n*m)=_/n^2
 field_simp [hn.ne',hm.ne']
 <;> ring
theorem x53 {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (s t:Finset A) :
   (∑ a:A,∑ b:A,if a∈s ∧ b∈t then (1:ℝ) else 0)/(Fintype.card A:ℝ)^2=
     ((s.card:ℝ)/(Fintype.card A:ℝ))*((t.card:ℝ)/(Fintype.card A:ℝ)):=by
 classical
 have H (a:A):(∑ b:A,if a∈s ∧ b∈t then (1:ℝ) else 0)=if a∈s then (t.card:ℝ) else 0:=by
   by_cases h:a∈s
   · simp only [h,true_and,if_true]
     rw [← sum_filter,la9,la4,mul_one,show (univ.filter fun i=>i∈t)=t by ext i;simp]
   · simp [h]
 simp_rw [H]
 rw [← sum_filter,la9,la4,show (univ.filter fun i=>i∈s)=s by ext i;simp]
 ring
end x5
namespace x3
open Finset
open scoped BigOperators
noncomputable def z2 {A:Type*} [Fintype A] (z:A→qC) (c:qC) (r:ℝ):ℝ:=
 (xq z c r).card/(Fintype.card A:ℝ)
theorem x33 {A:Type*} [Fintype A] [Nonempty A] (z:A→qC) (c:qC) (r:ℝ) :
   0≤z2 z c r ∧ z2 z c r≤1:=by
 have hn:(0:ℝ)<Fintype.card A:=by exact_mod_cast Fintype.card_pos
 exact ⟨by unfold z2;positivity,(div_le_one hn).mpr (by exact_mod_cast card_le_univ (xq z c r))⟩
theorem qzg (z w:qC) :
   x1.cd (xj z) (xj w)=‖z-w‖:=by
 unfold x1.cd
 rw [AddCircle.coe_sub,xw,xw]
theorem x6w {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) (c:Fin k→qC) :
   let r:=2*Real.pi/((k:ℝ)*10^8)
   let σ:=2*Real.pi/k/100
   let θ:=fun i a=>xj (xt (z i) (c i) r a)
   let D0:=(∑ x:Fin k→A,x4.xn σ (fun i=>θ i (x i)))/(Fintype.card (Fin k→A):ℝ)
   (∀ i w,zi (z i) r (c i)≤zi (z i) r w) →
   ∃ G:Finset (Fin k),
     ((k:ℝ)-(G.card:ℝ))≤7*10^25*D0 ∧
     (∀ i∈G,1/2≤z2 (z i) (c i) r) ∧
     (∀ i∈G,∀ j∈G,i≠j→Real.pi/k<‖c i-c j‖):=by
 classical
 intro r σ θ D0 hmin
 let p:Fin k→ℝ:=fun i=>z2 (z i) (c i) r
 let near:(Fin k→A)→Fin k→Fin k→Prop:=fun x i j=>i≠j ∧ x1.cd (θ i (x i)) (θ j (x j))≤Real.pi/k
 let close:Fin k→Fin k→Prop:=fun i j=>i≠j ∧ 1/2≤ p i ∧ 1/2≤ p j ∧ ‖c i-c j‖≤Real.pi/k
 let low:=(univ:Finset (Fin k)).filter (fun i=>p i<1/2)
 let marked:=(univ:Finset (Fin k)).filter (fun i=>∃ j,close i j)
 let bad:=low∪marked
 let G:=(univ:Finset (Fin k)) \ bad
 let C:ℝ:=Fintype.card (Fin k→A)
 have hC:0<C:=by dsimp [C];exact_mod_cast Fintype.card_pos
 have hp (i:Fin k):0≤ p i ∧ p i≤ 1:=x33 _ _ _
 have ht (i:Fin k) (a:A):θ i a∈Set.Ico (0:ℝ) (2*Real.pi):=xr _
 have hD (x:Fin k→A):=x4.z3 hk (fun i=>θ i (x i))
   (fun i=>⟨(ht i (x i)).1,(ht i (x i)).2.le⟩)
 have hD0:0≤D0:=by
   apply div_nonneg
   · exact sum_nonneg fun x _=>(hD x).1
   · exact hC.le
 have Hout:=x1h hk z c hmin
 change (∑ i,(1-p i))≤3*10^25*D0 at Hout
 have Hlow:(low.card:ℝ)≤6*10^25*D0:=by
   have H (i:Fin k):(if i∈low then (1:ℝ) else 0)≤2*(1-p i):=by
     by_cases h:i∈low
     · rw [if_pos h]
       have H':=(mem_filter.mp h).2
       linarith
     · rw [if_neg h]
       linarith [(hp i).2]
   have E:=la3 (s:=univ) (fun i _=>H i)
   simp only [← mul_sum] at E
   rw [← sum_filter,la9,la4,mul_one,show (univ.filter fun i=>i∈low)=low by ext i;simp] at E
   linarith only [E,Hout]
 have Hclose (i j:Fin k):(if close i j then (1:ℝ) else 0)≤
     4*((∑ x:Fin k→A,if near x i j then (1:ℝ) else 0)/C):=by
   by_cases h:close i j
   · have hpair:=x5.x39 (A:=A) i j h.1
       (fun a b=>if a∈xq (z i) (c i) r ∧ b∈xq (z j) (c j) r then (1:ℝ) else 0)
     rw [x5.x53] at hpair
     change (∑ x:Fin k→A,if x i∈xq (z i) (c i) r ∧ x j∈xq (z j) (c j) r then (1:ℝ) else 0)/C=p i*p j at hpair
     have E (x:Fin k→A) :
         (if x i∈xq (z i) (c i) r ∧ x j∈xq (z j) (c j) r then (1:ℝ) else 0)≤
           if near x i j then (1:ℝ) else 0:=by
       split_ifs with hcore hnear
       · norm_num
       · exfalso
         apply hnear
         refine ⟨h.1,?_⟩
         dsimp [θ,xt]
         rw [if_pos hcore.1,if_pos hcore.2,qzg]
         exact h.2.2.2
       · norm_num
       · norm_num
     have H:=la7 (la3 (s:=univ) (fun x _=>E x)) hC.le
     rw [hpair] at H
     rw [if_pos h]
     have Hp:=mul_le_mul h.2.1 h.2.2.1 (by norm_num) (hp i).1
     linarith only [H,Hp]
   · rw [if_neg h]
     positivity
 have Hsum:=la3 (s:=univ) (fun i _=>la3 (s:=univ) (fun j _=>Hclose i j))
 have E:(∑ i:Fin k,∑ j:Fin k,∑ x:Fin k→A,if near x i j then (1:ℝ) else 0)=
     ∑ x:Fin k→A,∑ i:Fin k,∑ j:Fin k,if near x i j then (1:ℝ) else 0:=by
   calc
     _=∑ i:Fin k,∑ x:Fin k→A,∑ j:Fin k,if near x i j then (1:ℝ) else 0:=
       la2 rfl fun i _=>sum_comm
     _=_:=sum_comm
 have E0:(∑ i:Fin k,∑ j:Fin k,4*((∑ x:Fin k→A,if near x i j then (1:ℝ) else 0)/C))=
     4*((∑ x:Fin k→A,∑ i:Fin k,∑ j:Fin k,if near x i j then (1:ℝ) else 0)/C):=by
   simp only [← mul_sum,div_eq_mul_inv,← sum_mul]
   rw [E]
 rw [E0] at Hsum
 have Hnear:=la3 (s:=univ) (fun x _=>(hD x).2)
 change (∑ x:Fin k→A,∑ i:Fin k,∑ j:Fin k,if near x i j then (1:ℝ) else 0)≤_ at Hnear
 rw [← mul_sum] at Hnear
 have Hn:=la7 Hnear hC.le
 have Hmarked:(marked.card:ℝ)≤64*D0:=by
   have M0:=x5.x3e marked close (fun i hi=>(mem_filter.mp hi).2)
   have E1:(16*∑ x:Fin k→A,x4.xn σ (fun i=>θ i (x i)))/C=16*D0:=by
     dsimp [D0,C]
     ring
   rw [E1] at Hn
   linarith only [M0,Hsum,Hn]
 have Hbad:(bad.card:ℝ)≤7*10^25*D0:=by
   have H0:(bad.card:ℝ)≤(low.card:ℝ)+marked.card:=by
     exact_mod_cast (card_union_le low marked)
   linarith only [H0,Hlow,Hmarked,hD0]
 have HG:(k:ℝ)-(G.card:ℝ)=(bad.card:ℝ):=by
   have H0:G.card=k-bad.card:=by
     dsimp [G]
     rw [card_sdiff_of_subset (subset_univ _),card_univ,lac]
   rw [H0,Nat.cast_sub (by simpa using card_le_univ bad)]
   ring
 refine ⟨G,HG.trans_le Hbad,?_,?_⟩
 · intro i hi
   have Hnot:i∉low:=fun h=>(mem_sdiff.mp hi).2 (mem_union.mpr (Or.inl h))
   exact le_of_not_gt (fun h=>Hnot (mem_filter.mpr ⟨mem_univ _,h⟩))
 · intro i hi j hj hij
   have Hi:1/2≤ p i:=by
     by_contra H
     exact (mem_sdiff.mp hi).2 (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge H⟩)))
   have Hj:1/2≤ p j:=by
     by_contra H
     exact (mem_sdiff.mp hj).2 (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge H⟩)))
   by_contra H
   exact (mem_sdiff.mp hi).2 (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,j,hij,Hi,Hj,le_of_not_gt H⟩)))
end x3
end
section
open Real Set
namespace x2
theorem xen (h g:ℝ) (hh:0< h) (hhπ:11*h/10< 2*Real.pi)
   (hg:g ∈ Icc (h/2) (11*h/10)) :
   (1/(2*(11*h/10)^2))*(g-h)^2≤ ell g-ell h-ell1 h*(g-h):=by
 let c:ℝ:=1/(11*h/10)^2
 let F:ℝ → ℝ:=fun t=> ell t - c/2*t^2
 let F1:ℝ → ℝ:=fun t=> ell1 t-c*t
 have dom (t:ℝ) (ht:t ∈ Icc (h/2) (11*h/10)):t ∈ Ioo (0:ℝ) (2*Real.pi):=by
   exact ⟨by linarith [ht.1],lt_of_le_of_lt ht.2 hhπ⟩
 have H1 (t:ℝ) (ht:t ∈ Icc (h/2) (11*h/10)):HasDerivAt F (F1 t) t:=by
   have H:=(qzq (dom t ht)).sub (((hasDerivAt_id t).pow 2).const_mul (c/2))
   unfold F F1
   refine H.congr_deriv ?_
   simp
   ring
 have H2 (t:ℝ) (ht:t ∈ Icc (h/2) (11*h/10)):HasDerivAt F1 (A t-c) t:=by
   have H:=(x41 (dom t ht)).sub ((hasDerivAt_id t).const_mul c)
   change HasDerivAt (ell1 - fun x:ℝ=> c*x) (A t-c) t
   simpa only [id_eq,mul_one] using H
 have hc:ConvexOn ℝ (Icc (h/2) (11*h/10)) F:=by
   apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
   · exact fun t ht=> (H1 t ht).continuousAt.continuousWithinAt
   · intro t ht
     rw [interior_Icc] at ht
     exact (H1 t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
   · intro t ht
     rw [interior_Icc] at ht
     have ev:deriv F=ᶠ[nhds t] F1:=by
       filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
       exact (H1 x ⟨hx.1.le,hx.2.le⟩).deriv
     exact ((H2 t ⟨ht.1.le,ht.2.le⟩).congr_of_eventuallyEq ev).differentiableAt.differentiableWithinAt
   · intro t ht
     rw [interior_Icc] at ht
     have ev:deriv F=ᶠ[nhds t] F1:=by
       filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
       exact (H1 x ⟨hx.1.le,hx.2.le⟩).deriv
     change 0≤ deriv (deriv F) t
     rw [((H2 t ⟨ht.1.le,ht.2.le⟩).congr_of_eventuallyEq ev).deriv]
     exact sub_nonneg.mpr (xfh (dom t ⟨ht.1.le,ht.2.le⟩) ht.2.le)
 have hmem:h ∈ Icc (h/2) (11*h/10):=⟨by linarith,by linarith⟩
 have H:=x15 hc hmem hg (H1 h hmem)
 unfold F F1 at H
 change 0≤ ell g-c/2*g^2-(ell h-c/2*h^2)-(ell1 h-c*h)*(g-h) at H
 have E:ell g-c/2*g^2-(ell h-c/2*h^2)-(ell1 h-c*h)*(g-h)=
     ell g-ell h-ell1 h*(g-h)-c/2*(g-h)^2:=by ring
 rw [E] at H
 have E' : 1/(2*(11*h/10)^2)=c/2:=by dsimp [c]; ring
 rw [E']
 linarith only [H]
theorem xc4 (h:ℝ) (hh:0< h) (hhπ:11*h/10< 2*Real.pi) :
   (1:ℝ)/242≤ ell (9*h/10)-ell h-ell1 h*(9*h/10-h) ∧
   (1:ℝ)/242≤ ell (11*h/10)-ell h-ell1 h*(11*h/10-h):=by
 have H0:=xen h (9*h/10) hh hhπ ⟨by linarith,by linarith⟩
 have H1:=xen h (11*h/10) hh hhπ ⟨by linarith,le_rfl⟩
 have E0:1/(2*(11*h/10)^2)*(9*h/10-h)^2=(1:ℝ)/242:=by field_simp [hh.ne']; ring
 have E1:1/(2*(11*h/10)^2)*(11*h/10-h)^2=(1:ℝ)/242:=by field_simp [hh.ne']; ring
 rw [E0] at H0
 rw [E1] at H1
 exact ⟨H0,H1⟩
end x2
namespace x2
open Real Set
end x2
namespace x2
open Real Set
theorem x8t {σ s b t:ℝ} (hσ:0<σ) (hσπ:σ<Real.pi)
   (hs:s∈Icc σ (2*Real.pi-σ)) (hb:b∈Icc σ (2*Real.pi-σ))
   (hbs:s≤ b) (htb:b≤ t) :
   xv σ s b≤xv σ s t:=by
 have H:=qzy hσ hσπ (t:=t) hb
 have Hm:=xac (show s∈Ioo 0 (2*Real.pi) by constructor<;> linarith [hs.1,hs.2])
   (show b∈Ioo 0 (2*Real.pi) by constructor<;> linarith [hb.1,hb.2]) hbs
 have Hmul:=la1 Hm (sub_nonneg.mpr htb)
 unfold xv
 rw [x97 hb]
 nlinarith only [H,Hmul]
theorem x8o {h σ t:ℝ} (hh:0<h) (h4:h≤Real.pi/2)
   (hσ:0<σ) (hσh:σ≤h/2)
   (ht:t≤9*h/10 ∨ 11*h/10≤t) :
   (1:ℝ)/242≤xv σ h t:=by
 have hσπ:σ<Real.pi:=by linarith [la6]
 have hs:h∈Icc σ (2*Real.pi-σ):=by constructor<;> linarith [la6]
 have hb1:9*h/10∈Icc σ (2*Real.pi-σ):=by constructor<;> linarith [la6]
 have hb2:11*h/10∈Icc σ (2*Real.pi-σ):=by constructor<;> linarith [la6]
 have H:=xc4 h hh (by linarith [la6])
 rcases ht with Ht|Ht
 · have H0:=x2a hσ hσπ hs hb1 (by linarith) Ht
   unfold xv at H0
   rw [x97 hb1] at H0
   unfold xv
   linarith only [H.1,H0]
 · have H0:=x8t hσ hσπ hs hb2 (by linarith) Ht
   unfold xv at H0
   rw [x97 hb2] at H0
   unfold xv
   linarith only [H.2,H0]
end x2
namespace x2
open Real Set Finset
open scoped BigOperators
theorem x58 {k:ℕ} [NeZero k] (g:Fin k→ℝ) (i:Fin k) :
   arc g i 1=g i:=by
 simp [arc,la8]
theorem xbn {k:ℕ} [NeZero k] (g:Fin k→ℝ) (h σ:ℝ)
   (hh:0<h) (h4:h≤Real.pi/2) (hσ:0<σ) (hσh:σ≤h/2) :
   ((univ.filter fun i:Fin k=> g i≤9*h/10 ∨ 11*h/10≤g i).card:ℝ)/242≤
     ∑ i:Fin k,xv σ h (arc g i 1):=by
 classical
 have E:(∑ i:Fin k,if g i≤9*h/10 ∨ 11*h/10≤g i then (1:ℝ)/242 else 0)≤
     ∑ i:Fin k,xv σ h (arc g i 1):=by
   apply la3
   intro i hi
   rw [x58]
   split_ifs with hs
   · exact x8o hh h4 hσ hσh hs
   · exact x23 hσ (by linarith [la6]) (by constructor<;> linarith [la6])
 rw [← sum_filter] at E
 simpa only [la9,la4,mul_one_div] using E
end x2
namespace x2
open Real Set Finset
open scoped BigOperators
theorem xfv {k:ℕ} [NeZero k] (g:Fin k→ℝ) (i:Fin k) (r s:ℕ) :
   arc g i (r+s)=arc g i r+arc g (i+Fin.ofNat k r) s:=by
 unfold arc
 rw [Finset.sum_range_add]
 congr 1
 apply la2 rfl
 intro j hj
 simp only [la8,add_assoc]
 congr 2
 apply Fin.ext
 simp only [Fin.val_add,Fin.val_natCast]
 rw [← Nat.add_mod]
theorem x6q {k:ℕ} [NeZero k] (g:Fin k→ℝ) (h σ:ℝ)
   (hk:1≤k) (hσπ:σ≤Real.pi) (hkh:(k:ℝ)*h=2*Real.pi)
   (hg : ∑ i,g i=2*Real.pi) :
   (∑ i:Fin k,xv σ (((k-1:ℕ):ℝ)*h) (arc g i (k-1)))=
     ∑ i:Fin k,xv σ h (arc g i 1):=by
 have E (i:Fin k):arc g (i+1) (k-1)=2*Real.pi-g i:=by
   have H:=xfv g i 1 (k-1)
   rw [show 1+(k-1)=k by omega,x9j,hg,x58] at H
   have E1:Fin.ofNat k 1=(1:Fin k):=rfl
   rw [E1] at H
   linarith only [H]
 have e:(∑ i:Fin k,xv σ (((k-1:ℕ):ℝ)*h) (arc g i (k-1)))=
     ∑ i:Fin k,xv σ (((k-1:ℕ):ℝ)*h) (arc g (i+1) (k-1)):=by
   exact (xdz (fun i=> xv σ (((k-1:ℕ):ℝ)*h) (arc g i (k-1))) 1).symm
 have S:((k-1:ℕ):ℝ)*h=2*Real.pi-h:=by
   rw [Nat.cast_sub hk,Nat.cast_one]
   nlinarith only [hkh]
 rw [e,S]
 apply la2 rfl
 intro i hi
 rw [E,xda hσπ,x58]
theorem x4s {k:ℕ} [NeZero k] (g:Fin k→ℝ) (h σ:ℝ)
   (hk:4≤k) (hh:0<h) (h4:h≤Real.pi/2) (hσ:0<σ) (hσh:σ≤h/2)
   (hkh:(k:ℝ)*h=2*Real.pi) (hg : ∑ i,g i=2*Real.pi) :
   ((univ.filter fun i:Fin k=> g i≤9*h/10 ∨ 11*h/10≤g i).card:ℝ)≤
     242*rankD g h σ:=by
 classical
 have hσπ:σ<Real.pi:=by linarith [la6]
 let F:ℕ→ℝ:=fun r=> ∑ i:Fin k,xv σ ((r:ℝ)*h) (arc g i r)
 have H1:=xbn g h σ hh h4 hσ hσh
 have E:F (k-1)=F 1:=by
   unfold F
   simpa only [Nat.cast_one,one_mul] using x6q g h σ (by omega) hσπ.le hkh hg
 have H2:F 1+F (k-1)≤∑ r ∈ Finset.Ico 1 k,F r:=by
   have Hsub:({1,k-1}:Finset ℕ) ⊆ Finset.Ico 1 k:=by
     intro r hr
     simp only [Finset.mem_insert,Finset.mem_singleton] at hr
     rcases hr with rfl|rfl<;> simp only [Finset.mem_Ico]<;> omega
   have Hm:=sum_le_sum_of_subset_of_nonneg (f:=F) Hsub
     (fun r hr hnot=> x3n g r h σ hσ hσπ (xdw hh hσh hkh hr))
   simpa [show 1≠k-1 by omega] using Hm
 rw [E] at H2
 have HH:F 1=(∑ i:Fin k,xv σ h (arc g i 1)):=by simp [F]
 rw [HH] at H2
 unfold rankD
 change _≤ 242*((∑ r∈Finset.Ico 1 k,F r)/2)
 linarith only [H1,H2]
end x2
namespace x4
open Finset
open scoped BigOperators
theorem x81 {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ)
   (ht : ∀ i,t i∈Set.Icc (0:ℝ) (2*Real.pi)) (S:Finset (Fin k))
   (hquiet : ∀ i∈S,∀ j,i≠j→3*(2*Real.pi/(k:ℝ))/2< x1.cd (t i) (t j)) :
   (S.card:ℝ)≤242*xn (2*Real.pi/k/100) t:=by
 classical
 have hkR:(4:ℝ)≤k:=by exact_mod_cast hk
 let h:=2*Real.pi/(k:ℝ)
 let σ:=h/100
 have hh:0<h:=by dsimp [h];positivity
 have hσ:0<σ:=by dsimp [σ];positivity
 have h4:h≤Real.pi/2:=by
   dsimp [h]
   apply (div_le_iff₀ (show 0<(k:ℝ) by linarith)).mpr
   nlinarith only [la1 hkR Real.pi_pos.le]
 have hσh:σ≤h/2:=by dsimp [σ];linarith
 have hσπ:σ≤Real.pi:=by dsimp [σ];linarith [la6]
 have hkh:(k:ℝ)*h=2*Real.pi:=by dsimp [h];field_simp
 obtain ⟨p,hp⟩:=x26 t
 let u:=t ∘ p
 let g:=gap u
 have hg:(∑ i,g i)=2*Real.pi:=by
   have H:=xcc u (0:Fin k)
   change x2.arc (gap u) (0:Fin k) k=2*Real.pi at H
   rw [x2.x9j] at H
   exact H
 let bad:=(univ:Finset (Fin k)).filter (fun i=>g i≤9*h/10 ∨ 11*h/10≤g i)
 have HB:(bad.card:ℝ)≤242*x2.rankD g h σ:=
   x2.x4s g h σ hk hh h4 hσ hσh hkh hg
 have HS:S.image p.symm⊆bad:=by
   intro i hi
   obtain ⟨j,hj,Hij⟩:=mem_image.mp hi
   have Hpj:p i=j:=by rw [← Hij,Equiv.apply_symm_apply]
   have hr:(1:ℕ)∈Finset.Ico 1 k:=mem_Ico.mpr ⟨le_rfl,by omega⟩
   let l:=i+Fin.ofNat k 1
   have hil:i≠l:=(x57 i 1 hr).symm
   have Hjl:j≠p l:=fun H=>hil (p.injective (Hpj.trans H))
   have HS0:=hquiet j hj (p l) Hjl
   rw [← Hpj] at HS0
   change 3*h/2< x1.cd (u i) (u l) at HS0
   have Hab : |u i-u l|≤2*Real.pi:=by
     change |t (p i)-t (p l)|≤2*Real.pi
     exact abs_le.mpr ⟨by linarith [(ht (p i)).1,(ht (p l)).2],by linarith [(ht (p i)).2,(ht (p l)).1]⟩
   rw [x1.zq Hab] at HS0
   have E:=x2k u hp i 1 hr
   rw [x2.x58] at E
   have Hgap:x1.zk (u i) (u l)≤g i:=by
     unfold x1.zk
     change min |u i-u l| (2*Real.pi-|u i-u l|)≤gap u i
     rcases E with H|H
     · change gap u i=|u l-u i| at H
       rw [H,abs_sub_comm (u i) (u l)]
       exact min_le_left _ _
     · change gap u i=2*Real.pi-|u l-u i| at H
       rw [H,abs_sub_comm (u i) (u l)]
       exact min_le_right _ _
   exact mem_filter.mpr ⟨mem_univ _,Or.inr (by linarith only [HS0,Hgap,hh])⟩
 have hc:S.card≤bad.card:=by
   have H:=Finset.card_le_card HS
   rwa [Finset.card_image_of_injective _ p.symm.injective] at H
 have HF:x2.rankD g h σ=xn σ t:=by
   change x2.rankD (gap (t ∘ p)) (2*Real.pi/k) σ=_
   rw [x2g hk (t ∘ p) hp σ hσπ,x2s,qz2 σ hσπ t ht]
 rw [HF] at HB
 exact (by exact_mod_cast hc:(S.card:ℝ)≤bad.card).trans HB
end x4
end
section
open Finset
open scoped BigOperators
namespace x3
theorem x8w {I J:Type*} [DecidableEq I] [DecidableEq J]
   (isolated:Finset I) (contaminant:Finset J) (c:I→qC) (y:J→qC) (h:ℝ)
   (hh:0<h)
   (hsep : ∀ i∈isolated,∀ j∈isolated,i≠j→4*h<‖c i-c j‖) :
   ((isolated.filter fun i=>∃ j∈contaminant,‖c i-y j‖≤3*h/2).card)≤contaminant.card:=by
 classical
 let S:=isolated.filter fun i=>∃ j∈contaminant,‖c i-y j‖≤3*h/2
 have H (i:S) : ∃ j∈contaminant,‖c i.val-y j‖≤3*h/2:=(mem_filter.mp i.property).2
 choose f hf hdist using H
 have hf_inj:Function.Injective f:=by
   intro i j hij
   by_contra Hne
   have Hne' : i.val≠j.val:=fun H=>Hne (Subtype.ext H)
   have T:=hsep i.val (mem_filter.mp i.property).1 j.val (mem_filter.mp j.property).1 Hne'
   have M:=norm_add_le (c i.val-y (f i)) (y (f i)-c j.val)
   rw [show (c i.val-y (f i))+(y (f i)-c j.val)=c i.val-c j.val by abel] at M
   have HD:=hdist j
   rw [← hij,← norm_neg (c j.val-y (f i)),neg_sub] at HD
   linarith only [M,hdist i,HD,T,hh]
 let e:S→contaminant:=fun i=>⟨f i,hf i⟩
 have he:Function.Injective e:=fun i j h=>hf_inj (congrArg Subtype.val h)
 have C:=Fintype.card_le_of_injective e he
 simpa [S] using C
theorem x9v {I J:Type*} [DecidableEq I] [DecidableEq J]
   (isolated selected:Finset I) (contaminants:Finset J) (c:I→qC) (y:J→qC) (h:ℝ)
   (hh:0<h) (hsep : ∀ i∈isolated,∀ j∈isolated,i≠j→4*h<‖c i-c j‖) :
   (isolated∩selected).card≤
     ((isolated∩selected).filter fun i=>∀ j∈contaminants,3*h/2<‖c i-y j‖).card+contaminants.card:=by
 classical
 let S:=isolated∩selected
 let polluted:I→Prop:=fun i=>∃ j∈contaminants,‖c i-y j‖≤3*h/2
 have H:=x8w S contaminants c y h hh
   (fun i hi j hj hij=>hsep i (mem_inter.mp hi).1 j (mem_inter.mp hj).1 hij)
 change (S.filter polluted).card≤contaminants.card at H
 have E:(S.filter fun i=>¬polluted i)=(S.filter fun i=>∀ j∈contaminants,3*h/2<‖c i-y j‖):=by
   ext i
   simp [polluted,not_le]
 have C:(S.filter polluted).card+(S.filter fun i=>¬polluted i).card=S.card:=Finset.card_filter_add_card_filter_not (s:=S) polluted
 rw [E] at C
 have HC:=Nat.add_le_add_right H ((S.filter fun i=>∀ j∈contaminants,3*h/2<‖c i-y j‖).card)
 change S.card≤(S.filter fun i=>∀ j∈contaminants,3*h/2<‖c i-y j‖).card+contaminants.card
 omega
end x3
namespace x5
open Finset
open scoped BigOperators
theorem x13 {k:ℕ} {A:Type*} [Fintype A] [Nonempty A] (hk:0<k)
   (i:Fin k) (f:A→ℝ) :
   (∑ x:Fin k→A,f (x i))/(Fintype.card (Fin k→A):ℝ)=
     (∑ a:A,f a)/(Fintype.card A:ℝ):=by
 let n:ℝ:=Fintype.card A
 have hn:0<n:=by dsimp [n];exact_mod_cast Fintype.card_pos
 rw [x1.xex hk,Fintype.card_fun,lac,Nat.cast_pow]
 change n^(k-1)*(∑ a,f a)/n^k=(∑ a,f a)/n
 have E:n^k=n^(k-1)*n:=by rw [← pow_succ,show k-1+1=k by omega]
 rw [E]
 field_simp [hn.ne']
 <;> ring
end x5
namespace x3
open Finset
open scoped BigOperators
theorem x7m {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) (c:Fin k→qC) :
   let h:=2*Real.pi/(k:ℝ)
   let r:=h/10^8
   let σ:=h/100
   let θ:=fun i a=>xj (xt (z i) (c i) r a)
   let D0:=(∑ x:Fin k→A,x4.xn σ (fun i=>θ i (x i)))/(Fintype.card (Fin k→A):ℝ)
   (∀ i w,zi (z i) r (c i)≤zi (z i) r w) →
   ∃ G:Finset (Fin k),
     ((k:ℝ)-(G.card:ℝ))≤4*10^26*D0 ∧
     (∀ i∈G,1/2≤ z2 (z i) (c i) r) ∧
     (∀ i∈G,∀ j∈G,i≠j→h/2<‖c i-c j‖) ∧
     (∀ i∈G,∃ j∈G,i≠j ∧ ‖c i-c j‖≤4*h):=by
 classical
 intro h r σ θ D0 hmin
 have hk0:0<k:=by omega
 have hh:0<h:=by dsimp [h];positivity
 have hr:0<r:=by dsimp [r];positivity
 have hrE:r=2*Real.pi/((k:ℝ)*10^8):=by dsimp [r,h];ring
 have hhE:h/2=Real.pi/(k:ℝ):=by dsimp [h];ring
 have hmin' : ∀ i w,zi (z i) (2*Real.pi/((k:ℝ)*10^8)) (c i)≤zi (z i) (2*Real.pi/((k:ℝ)*10^8)) w:=by rwa [← hrE]
 obtain ⟨G0,hG0,hp0,hsep0⟩:=x6w hk z c hmin'
 let p:Fin k→ℝ:=fun i=>z2 (z i) (c i) r
 let I0:=G0.filter (fun i=>∀ j∈G0,i≠j→4*h<‖c i-c j‖)
 let G:=G0 \ I0
 let C:ℝ:=Fintype.card (Fin k→A)
 have hC:0<C:=by dsimp [C];exact_mod_cast Fintype.card_pos
 have hG0' : (k:ℝ)-(G0.card:ℝ)≤7*10^25*D0:=by
   simpa only [← hrE] using hG0
 have hp0' (i:Fin k) (hi:i∈G0):1/2≤ p i:=by
   dsimp [p];rw [hrE];exact hp0 i hi
 have hsep0' (i j:Fin k) (hi:i∈G0) (hj:j∈G0) (hij:i≠j):h/2<‖c i-c j‖:=by rw [hhE];exact hsep0 i hi j hj hij
 have ht (i:Fin k) (a:A):θ i a∈Set.Ico (0:ℝ) (2*Real.pi):=xr _
 have hD (x:Fin k→A):=x4.z3 hk (fun i=>θ i (x i))
   (fun i=>⟨(ht i (x i)).1,(ht i (x i)).2.le⟩)
 have hD0:0≤D0:=by
   apply div_nonneg
   · exact sum_nonneg fun x _=>(hD x).1
   · exact hC.le
 have Hout:=x1h hk z c hmin'
 rw [← hrE] at Hout
 change (∑ i,(1-p i))≤3*10^25*D0 at Hout
 let selected (x:Fin k→A):=(univ:Finset (Fin k)).filter (fun i=>x i∈xq (z i) (c i) r)
 let cont (x:Fin k→A):=(univ:Finset (Fin k)).filter (fun i=>i∉G0 ∨ i∉selected x)
 let quiet (x:Fin k→A):=(I0∩selected x).filter (fun i=>∀ j∈cont x,3*h/2<‖c i-xt (z j) (c j) r (x j)‖)
 have HsepI (i j:Fin k) (hi:i∈I0) (hj:j∈I0) (hij:i≠j):4*h<‖c i-c j‖:=
   (mem_filter.mp hi).2 j (mem_filter.mp hj).1 hij
 have Hcount (x:Fin k→A):((I0∩selected x).card:ℝ)≤(quiet x).card+(cont x).card:=by
   exact_mod_cast x9v I0 (selected x) (cont x) c
     (fun j=>xt (z j) (c j) r (x j)) h hh (fun i hi j hj hij=>HsepI i j hi hj hij)
 have HQ (x:Fin k→A):((quiet x).card:ℝ)≤242*x4.xn σ (fun i=>θ i (x i)):=by
   apply x4.x81 hk (fun i=>θ i (x i))
     (fun i=>⟨(ht i (x i)).1,(ht i (x i)).2.le⟩) (quiet x)
   intro i hi j hij
   have Hsel:=(mem_inter.mp (mem_filter.mp hi).1).2
   have Hcore:=(mem_filter.mp Hsel).2
   have Hi:=(mem_inter.mp (mem_filter.mp hi).1).1
   dsimp [θ]
   rw [qzg,xt,if_pos Hcore]
   by_cases Hc:j∈cont x
   · exact (mem_filter.mp hi).2 j Hc
   · have H0:j∈G0 ∧ j∈selected x:=by
       constructor
       · by_contra H;exact Hc (mem_filter.mpr ⟨mem_univ _,Or.inl H⟩)
       · by_contra H;exact Hc (mem_filter.mpr ⟨mem_univ _,Or.inr H⟩)
     rw [xt,if_pos (mem_filter.mp H0.2).2]
     have T:=(mem_filter.mp Hi).2 j H0.1 hij
     linarith
 have Hcont (x:Fin k→A):((cont x).card:ℝ)≤
     ((k:ℝ)-(G0.card:ℝ))+(∑ i:Fin k,if i∈selected x then (0:ℝ) else 1):=by
   have E (i:Fin k):(if i∈cont x then (1:ℝ) else 0)≤
       (if i∈G0 then 0 else 1)+(if i∈selected x then 0 else 1):=by
     by_cases h0:i∈G0<;> by_cases hs:i∈selected x<;> simp [cont,h0,hs]
   have T:=la3 (s:=univ) (fun i _=>E i)
   simp only [la5] at T
   rw [← sum_filter,la9,la4,mul_one,show (univ.filter fun i=>i∈cont x)=cont x by ext i;simp] at T
   have E0:(∑ i:Fin k,if i∈G0 then (0:ℝ) else 1)=(k:ℝ)-G0.card:=by
     have E1 (i:Fin k):(if i∈G0 then (0:ℝ) else 1)=1-(if i∈G0 then 1 else 0):=by split_ifs<;> norm_num
     simp_rw [E1,lad,la9,card_univ,lac,la4,mul_one]
     rw [← sum_filter,show (univ.filter fun i=>i∈G0)=G0 by ext i;simp,la9,la4,mul_one]
   rw [E0] at T
   exact T
 have HselAvg:(∑ x:Fin k→A,((I0∩selected x).card:ℝ))/C=∑ i∈I0,p i:=by
   have E (x:Fin k→A):((I0∩selected x).card:ℝ)=
     ∑ i∈I0,if x i∈xq (z i) (c i) r then (1:ℝ) else 0:=by
     rw [← sum_filter,la9,la4,mul_one]
     rw [show (I0.filter fun i=>x i∈xq (z i) (c i) r)=I0∩selected x by ext i;simp [selected]]
   simp_rw [E]
   rw [sum_comm,sum_div]
   apply la2 rfl
   intro i hi
   have H:=x5.x13 hk0 i (fun a:A=>if a∈xq (z i) (c i) r then (1:ℝ) else 0)
   change (∑ x:Fin k→A,if x i∈xq (z i) (c i) r then (1:ℝ) else 0)/C=_ at H
   rw [H]
   change _=_/_
   congr 1
   rw [← sum_filter,la9,la4,mul_one,show (univ.filter fun a=>a∈xq (z i) (c i) r)=xq (z i) (c i) r by ext a;simp]
 have HoutAvg:(∑ x:Fin k→A,∑ i:Fin k,if i∈selected x then (0:ℝ) else 1)/C=∑ i:Fin k,(1-p i):=by
   rw [sum_comm,sum_div]
   apply la2 rfl
   intro i hi
   have E (x:Fin k→A):(if i∈selected x then (0:ℝ) else 1)=(if x i∈xq (z i) (c i) r then 0 else 1):=by simp [selected]
   simp_rw [E]
   have H:=x5.x13 hk0 i (fun a:A=>if a∈xq (z i) (c i) r then (0:ℝ) else 1)
   change (∑ x:Fin k→A,if x i∈xq (z i) (c i) r then (0:ℝ) else 1)/C=_ at H
   rw [H]
   have T (a:A):(if a∈xq (z i) (c i) r then (0:ℝ) else 1)=1-(if a∈xq (z i) (c i) r then 1 else 0):=by split_ifs<;> norm_num
   simp_rw [T,lad,la9,card_univ,la4,mul_one]
   rw [← sum_filter,show (univ.filter fun a=>a∈xq (z i) (c i) r)=xq (z i) (c i) r by ext a;simp,la9,la4,mul_one]
   have hn:(0:ℝ)<Fintype.card A:=by exact_mod_cast Fintype.card_pos
   dsimp [p,z2]
   field_simp [hn.ne']
 have HI:((I0.card:ℝ))/2≤(∑ i∈I0,p i):=by
   have T:=la3 (s:=I0) (fun i hi=>hp0' i (mem_filter.mp hi).1)
   simpa only [la9,la4,mul_one_div] using T
 have Hx (x:Fin k→A):((I0∩selected x).card:ℝ)≤
     242*x4.xn σ (fun i=>θ i (x i))+((k:ℝ)-G0.card)+
       (∑ i:Fin k,if i∈selected x then (0:ℝ) else 1):=by linarith only [Hcount x,HQ x,Hcont x]
 have HS:=la3 (s:=univ) (fun x _=>Hx x)
 simp only [la5,← mul_sum,la9,card_univ,la4] at HS
 have HSD:=la7 HS hC.le
 rw [HselAvg] at HSD
 have HE:(242*(∑ x:Fin k→A,x4.xn σ (fun i=>θ i (x i)))+
     (Fintype.card (Fin k→A):ℝ)*((k:ℝ)-G0.card)+(∑ x:Fin k→A,∑ i:Fin k,if i∈selected x then (0:ℝ) else 1))/C=
     242*D0+((k:ℝ)-G0.card)+(∑ x:Fin k→A,∑ i:Fin k,if i∈selected x then (0:ℝ) else 1)/C:=by
   dsimp [D0,C]
   field_simp [hC.ne']
   <;> ring
 rw [HE,HoutAvg] at HSD
 have Hiso:(I0.card:ℝ)≤2.1*10^26*D0:=by linarith only [HI,HSD,Hout,hG0',hD0]
 have HG:(G.card:ℝ)=(G0.card:ℝ)-(I0.card:ℝ):=by
   dsimp [G]
   rw [card_sdiff_of_subset (filter_subset _ _),Nat.cast_sub (card_le_card (filter_subset _ _))]
 refine ⟨G,by linarith only [HG,hG0',Hiso,hD0],?_,?_,?_⟩
 · intro i hi
   exact hp0' i (mem_sdiff.mp hi).1
 · intro i hi j hj hij
   exact hsep0' i j (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hij
 · intro i hi
   have hi0:=mem_sdiff.mp hi
   have H : ¬∀ j∈G0,i≠j→4*h<‖c i-c j‖:=fun h=>hi0.2 (mem_filter.mpr ⟨hi0.1,h⟩)
   push_neg at H
   obtain ⟨j,hj,hij,hjclose⟩:=H
   refine ⟨j,mem_sdiff.mpr ⟨hj,?_⟩,hij,hjclose⟩
   intro hjI
   have T:=(mem_filter.mp hjI).2 i hi0.1 hij.symm
   rw [← norm_neg (c i-c j),neg_sub] at hjclose
   linarith only [T,hjclose]
end x3
end
section
open Real Set
namespace x2
noncomputable def A1 (t:ℝ):ℝ:=-Real.cos (t/2)/(4*Real.sin (t/2)^3)
noncomputable def A2 (t:ℝ):ℝ:=
 1/(8*Real.sin (t/2)^2)+ 3*Real.cos (t/2)^2/(8*Real.sin (t/2)^4)
theorem xdk {σ:ℝ} (hσ:0<σ) (hσπ:σ<Real.pi) :
   ConvexOn ℝ univ (z8 σ):=by
 refine ⟨convex_univ,?_⟩
 intro x hx y hy a b ha hb hab
 simp only [smul_eq_mul]
 let s:=zg σ (a*x+b*y)
 have hs:s ∈ Icc σ (2*Real.pi-σ):=xc6 hσ hσπ
 have Hx:=la0 (qzy hσ hσπ (t:=x) hs) ha
 have Hy:=la0 (qzy hσ hσπ (t:=y) hs) hb
 change ell s+ell1 s*(a*x+b*y-s)≤ a*z8 σ x+b*z8 σ y
 have E:ell s+ell1 s*(a*x+b*y-s)=
     a*(ell s+ell1 s*(x-s))+b*(ell s+ell1 s*(y-s)):=by
   linear_combination -(ell s-ell1 s*s)*hab
 rw [E]
 exact add_le_add Hx Hy
theorem x5o {σ t:ℝ} (hσ:0<σ) (hσπ:σ<Real.pi)
   (ht:t ∈ Ioo (0:ℝ) (2*Real.pi)):z8 σ t≤ ell t:=by
 have hs:=xc6 (t:=t) hσ hσπ
 have hs0:zg σ t ∈ Ioo (0:ℝ) (2*Real.pi):=
   ⟨lt_of_lt_of_le hσ hs.1,by linarith [hs.2]⟩
 have H:=x15 x34 hs0 ht (qzq hs0)
 unfold z8
 linarith
end x2
namespace x2
open Real Set
noncomputable def short (t:ℝ):ℝ:=min t (2*Real.pi-t)
theorem x1g {t:ℝ} (ht:t∈Ioo (0:ℝ) (2*Real.pi)) :
   0< short t ∧ short t≤Real.pi ∧ Real.sin (t/2)=Real.sin (short t/2) ∧
     |Real.cos (t/2)|=|Real.cos (short t/2)|:=by
 have hp:0< short t:=lt_min ht.1 (sub_pos.mpr ht.2)
 rcases le_total t Real.pi with h|h
 · have E:short t=t:=min_eq_left (by linarith)
   rw [E]
   exact ⟨ht.1,h,rfl,rfl⟩
 · have E:short t=2*Real.pi-t:=min_eq_right (by linarith)
   rw [E,show (2*Real.pi-t)/2=Real.pi-t/2 by ring,Real.sin_pi_sub,Real.cos_pi_sub,abs_neg]
   exact ⟨by linarith [ht.2],by linarith,rfl,rfl⟩
theorem xcs {t:ℝ} (ht:t∈Ioo (0:ℝ) (2*Real.pi)) :
   short t/Real.pi≤Real.sin (t/2):=by
 obtain ⟨hd,hπ,hs,hc⟩:=x1g ht
 have H:=Real.le_sin_mul (show 0≤ short t/Real.pi by positivity)
   ((div_le_iff₀ la6).mpr (by simpa using hπ))
 have E:Real.pi/2*(short t/Real.pi)=short t/2:=by field_simp [Real.pi_ne_zero]
 rwa [E,← hs] at H
theorem xaa {t:ℝ} (ht:t∈Ioo (0:ℝ) (2*Real.pi)) :
   |Real.cos (t/2)|/Real.sin (t/2)≤2/short t:=by
 obtain ⟨hd,hπ,hs,hc⟩:=x1g ht
 rw [hc,hs]
 let x:=short t/2
 have hx:0<x:=by dsimp [x]; positivity
 have hxπ:x≤Real.pi/2:=by dsimp [x]; linarith
 have hsin:0<Real.sin x:=Real.sin_pos_of_pos_of_lt_pi hx (by linarith [la6])
 change |Real.cos x|/Real.sin x≤2/short t
 have E:2/short t=1/x:=by dsimp [x]; field_simp [hd.ne']
 rw [E]
 apply (div_le_div_iff₀ hsin hx).mpr
 rcases lt_or_eq_of_le hxπ with hh|hh
 · have hc0:0<Real.cos x:=Real.cos_pos_of_mem_Ioo ⟨by linarith [la6],hh⟩
   rw [abs_of_pos hc0]
   have H:=Real.le_tan hx.le hh
   rw [Real.tan_eq_sin_div_cos] at H
   simpa [mul_comm] using (le_div_iff₀ hc0).mp H
 · rw [hh,Real.cos_pi_div_two,abs_zero,zero_mul,Real.sin_pi_div_two]
   norm_num
theorem x65 {h t:ℝ} (hh:0<h) (ht:t∈Ioo (0:ℝ) (2*Real.pi))
   (hshort:h/4≤ short t) :
   A t≤40/h^2 ∧ |A1 t|≤(8/h)*A t ∧ A2 t≤(144/h^2)*A t:=by
 have hs:=qzd ht
 have Hsin:=xcs ht
 have Hcot:=xaa ht
 have hS:h/(4*Real.pi)≤Real.sin (t/2):=by
   have H:=la7 hshort Real.pi_pos.le
   have E:h/4/Real.pi=h/(4*Real.pi):=by ring
   rw [E] at H
   exact H.trans Hsin
 have Hcot' : |Real.cos (t/2)|/Real.sin (t/2)≤8/h:=by
   apply Hcot.trans
   have hp:0< short t:=(x1g ht).1
   apply (div_le_div_iff₀ hp hh).mpr
   linarith
 have H0:A t≤40/h^2:=by
   unfold A
   apply (div_le_div_iff₀ (show 0<4*Real.sin (t/2)^2 by positivity) (show 0<h^2 by positivity)).mpr
   have Hb:=(div_le_iff₀ (show 0<4*Real.pi by positivity)).mp hS
   have Hsq:=pow_le_pow_left₀ hh.le Hb 2
   have Hπ:=pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
   have Hπ' : Real.pi^2≤10:=by nlinarith only [Hπ]
   have HX:=la0 Hπ' (show 0≤16*Real.sin (t/2)^2 by positivity)
   nlinarith only [Hsq,HX]
 have H1 : |A1 t| ≤ (8/h)*A t:=by
   have E : |A1 t|=(|Real.cos (t/2)|/Real.sin (t/2))*A t:=by
     unfold A1 A
     rw [abs_div,abs_neg,abs_of_pos (show 0<4*Real.sin (t/2)^3 by positivity)]
     field_simp [hs.ne']
   rw [E]
   exact la1 Hcot' (by unfold A; positivity)
 have H2:A2 t≤(144/h^2)*A t:=by
   have E:A2 t=(2*A t+(|Real.cos (t/2)|/Real.sin (t/2))^2)*A t:=by
     unfold A2 A
     rw [div_pow,sq_abs]
     field_simp [hs.ne']
     <;> nlinarith only [Real.sin_sq_add_cos_sq (t/2)]
   rw [E]
   apply la1 _ (by unfold A; positivity)
   have Hc:=pow_le_pow_left₀ (show 0≤|Real.cos (t/2)|/Real.sin (t/2) by positivity) Hcot' 2
   have E' : (8/h)^2=64/h^2:=by ring
   rw [E'] at Hc
   rw [show (144:ℝ)/h^2=2*(40/h^2)+64/h^2 by ring]
   linarith only [H0,Hc]
 exact ⟨H0,H1,H2⟩
theorem x6i {σ:ℝ} (hσ:0<σ) (hσπ:σ<Real.pi)
   (s:ℝ) (hs:s∈Icc σ (2*Real.pi-σ)) : |ell1 s|≤1/σ:=by
 have hs' : s∈Ioo 0 (2*Real.pi):=by constructor<;> linarith [hs.1,hs.2]
 have H:=xaa hs'
 have Hmin:σ≤ short s:=le_min hs.1 (by linarith [hs.2])
 have Hpos:=(x1g hs').1
 unfold ell1
 rw [abs_div,abs_neg,abs_of_pos (mul_pos (by norm_num:(0:ℝ)<2) (qzd hs'))]
 have E : |Real.cos (s/2)|/(2*Real.sin (s/2))=(|Real.cos (s/2)|/Real.sin (s/2))/2:=by ring
 rw [E]
 have H' : (2/short s)/2≤1/σ:=by
   rw [show (2/short s)/2=1/short s by ring]
   exact one_div_le_one_div_of_le hσ Hmin
 linarith only [H,H']
theorem x7e {σ:ℝ} (hσ:0<σ) (hσπ:σ<Real.pi) (t u:ℝ) :
   |z8 σ t-z8 σ u|≤|t-u|/σ:=by
 let s:=zg σ t
 let v:=zg σ u
 have hs:=xc6 (t:=t) hσ hσπ
 have hv:=xc6 (t:=u) hσ hσπ
 have H1:=qzy hσ hσπ (t:=u) hs
 have H2:=qzy hσ hσπ (t:=t) hv
 change ell s+ell1 s*(u-s)≤z8 σ u at H1
 change ell v+ell1 v*(t-v)≤z8 σ t at H2
 have ht:z8 σ t=ell s+ell1 s*(t-s):=rfl
 have hu:z8 σ u=ell v+ell1 v*(u-v):=rfl
 have Ht:z8 σ t-z8 σ u≤ell1 s*(t-u):=by rw [ht]; nlinarith only [H1]
 have Hu:z8 σ u-z8 σ t≤ell1 v*(u-t):=by rw [hu]; nlinarith only [H2]
 have hsB:=x6i hσ hσπ s hs
 have hvB:=x6i hσ hσπ v hv
 apply abs_le.mpr
 constructor
 · have H0:=le_abs_self (ell1 v*(u-t))
   rw [abs_mul,abs_sub_comm u t] at H0
   have Hm:=la1 hvB (abs_nonneg (t-u))
   rw [show (1/σ)*|t-u|=|t-u|/σ by ring] at Hm
   linarith only [Hu,H0,Hm]
 · have H0:=le_abs_self (ell1 s*(t-u))
   rw [abs_mul] at H0
   have Hm:=la1 hsB (abs_nonneg (t-u))
   rw [show (1/σ)*|t-u|=|t-u|/σ by ring] at Hm
   linarith only [Ht,H0,Hm]
end x2
open Real Complex Finset
open scoped BigOperators ComplexConjugate
namespace x1
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
end x1
namespace x1
open Real Complex Finset
open scoped BigOperators ComplexConjugate
end x1
namespace x1
open Real Complex
open scoped ComplexConjugate
theorem xb4 (t u e f:ℝ) :
   |cd (t+e) (u+f)-cd t u|≤|e|+|f|:=by
 have H1:=x22 (t+e) t (u+f)
 have H2:=x22 t u (u+f)
 have H3:=x22 t (t+e) u
 have H4:=x22 (t+e) (u+f) u
 have He:=x21 (t+e) t
 have Hf:=x21 u (u+f)
 rw [show t+e-t=e by ring] at He
 rw [show u-(u+f)=-f by ring,abs_neg] at Hf
 rw [x1v t (t+e)] at H3
 rw [x1v (u+f) u] at H4
 apply abs_le.mpr
 constructor<;> linarith only [H1,H2,H3,H4,He,Hf]
end x1
namespace x3
open Finset
open scoped BigOperators
noncomputable def xm (σ:ℝ) (x y:qC):ℝ:=
 x2.z8 σ ‖x-y‖
theorem x4x (σ r:ℝ) (hσ:0<σ) (hσπ:σ<Real.pi)
   (x y:qC) (u v:ℝ) (hu : |u|≤r) (hv : |v|≤r) :
   -(2*r/σ)≤xm σ (x+(u:qC)) (y+(v:qC))-xm σ x y:=by
 have E:x1.cd (xj x+u) (xj y+v)=‖(x+(u:qC))-(y+(v:qC))‖:=by
   unfold x1.cd
   rw [AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_add,xw,xw]
 have H:=x1.xb4 (xj x) (xj y) u v
 rw [E,qzg] at H
 have H1 : |‖(x+(u:qC))-(y+(v:qC))‖-‖x-y‖|≤2*r:=by linarith only [H,hu,hv]
 have H2:=x2.x7e hσ hσπ ‖(x+(u:qC))-(y+(v:qC))‖ ‖x-y‖
 have H3:=H2.trans (la7 H1 hσ.le)
 exact (abs_le.mp H3).1
theorem zj (x y:qC) (d:ℝ) (hd:d∈Set.Icc (0:ℝ) (2*Real.pi))
   (hcoe:(d:qC)=x-y) :
   ‖x-y‖=min d (2*Real.pi-d):=by
 have H:x1.cd d 0=‖x-y‖:=by
   unfold x1.cd
   rw [sub_zero,hcoe]
 rw [← H,x1.zq (by simpa [abs_of_nonneg hd.1] using hd.2)]
 unfold x1.zk
 simp [abs_of_nonneg hd.1]
theorem qzz (σ:ℝ) (hσπ:σ≤Real.pi) (x y:qC)
   (d:ℝ) (hd:d∈Set.Icc (0:ℝ) (2*Real.pi)) (hcoe:(d:qC)=x-y) :
   xm σ x y=x2.z8 σ d:=by
 unfold xm
 rw [zj x y d hd hcoe]
 exact x5.x8b σ d hσπ
theorem xbz (x y:qC) (d:ℝ) (hd:d∈Set.Icc (0:ℝ) (2*Real.pi))
   (hcoe:(d:qC)=x-y) :
   x2.ell ‖x-y‖=x2.ell d:=by
 rw [zj x y d hd hcoe]
 exact x5.xc8 d
theorem x5t {A:Type*} (s:Finset A) (hs:s.Nonempty)
   (u:A→ℝ) (f:ℝ→ℝ) (hf:ConvexOn ℝ Set.univ f) (t:ℝ)
   (hu : ∑ a∈s,u a=0) :
   (s.card:ℝ)*f t≤∑ a∈s,f (t+u a):=by
 classical
 let m:ℝ:=s.card
 have hm:0< m:=by dsimp [m];exact_mod_cast card_pos.mpr hs
 have HW:(∑ a∈s,1/m)=1:=by rw [la9,la4];change m*(1/m)=1;field_simp
 have H:=hf.map_sum_le (t:=s) (w:=fun _=>1/m) (p:=fun a=>t+u a)
   (fun a ha=>by positivity) HW (fun a ha=>Set.mem_univ _)
 simp only [smul_eq_mul] at H
 have E:(∑ a∈s,1/m*(t+u a))=t:=by
   simp only [mul_add,la5,← sum_mul,← mul_sum,HW,hu,one_mul,mul_zero,add_zero]
 rw [E,← mul_sum] at H
 have T:=la0 H hm.le
 change m*f t≤_
 rw [show m*(1/m*(∑ a∈s,f (t+u a)))=∑ a∈s,f (t+u a) by field_simp [hm.ne']] at T
 exact T
theorem x5n {A B:Type*} (s:Finset A) (t:Finset B)
   (hs:s.Nonempty) (ht:t.Nonempty) (u:A→ℝ) (v:B→ℝ)
   (hu : ∑ a∈s,u a=0) (hv : ∑ b∈t,v b=0)
   (d σ:ℝ) (hσ:0<σ) (hσπ:σ<Real.pi) :
   ((s.card:ℝ)*(t.card:ℝ))*x2.z8 σ d≤∑ a∈s,∑ b∈t,x2.z8 σ (d+u a-v b):=by
 have hc:=x2.xdk hσ hσπ
 have H (a:A) (ha:a∈s) :
     (t.card:ℝ)*x2.z8 σ (d+u a)≤∑ b∈t,x2.z8 σ (d+u a-v b):=by
   have H0:(∑ b∈t,-v b)=0:=by rw [sum_neg_distrib,hv,neg_zero]
   simpa [sub_eq_add_neg] using x5t t ht (fun b=>-v b) (x2.z8 σ) hc (d+u a) H0
 have HS:=la3 H
 rw [← mul_sum] at HS
 have H0:=x5t s hs u (x2.z8 σ) hc d hu
 have HV:=la0 H0 (show 0≤(t.card:ℝ) by positivity)
 nlinarith only [HS,HV]
theorem x1u {A B:Type*} (s:Finset A) (t:Finset B)
   (hs:s.Nonempty) (ht:t.Nonempty) (u:A→ℝ) (v:B→ℝ)
   (hu : ∑ a∈s,u a=0) (hv : ∑ b∈t,v b=0)
   (x y:qC) (σ r:ℝ) (hσ:0<σ) (hσπ:σ<Real.pi)
   (hsep:2*r<‖x-y‖) (hU : ∀ a∈s,|u a|≤r) (hV : ∀ b∈t,|v b|≤r) :
   ((s.card:ℝ)*(t.card:ℝ))*xm σ x y≤
     ∑ a∈s,∑ b∈t,xm σ (x+(u a:qC)) (y+(v b:qC)):=by
 let d:=xj (x-y)
 have hd0:=xr (x-y)
 have hd:d∈Set.Icc (0:ℝ) (2*Real.pi):=⟨hd0.1,hd0.2.le⟩
 have hc:(d:qC)=x-y:=xw _
 have E:=zj x y d hd hc
 have h1 : ‖x-y‖≤d:=E ▸ min_le_left _ _
 have h2 : ‖x-y‖≤2*Real.pi-d:=E ▸ min_le_right _ _
 rw [qzz σ hσπ.le x y d hd hc]
 have H:=x5n s t hs ht u v hu hv d σ hσ hσπ
 apply H.trans
 apply le_of_eq
 apply la2 rfl
 intro a ha
 apply la2 rfl
 intro b hb
 have hd' : d+u a-v b∈Set.Icc (0:ℝ) (2*Real.pi):=
   ⟨by linarith [(abs_le.mp (hU a ha)).1,(abs_le.mp (hV b hb)).2],
    by linarith [(abs_le.mp (hU a ha)).2,(abs_le.mp (hV b hb)).1]⟩
 have hc' : ((d+u a-v b:ℝ):qC)=(x+(u a:qC))-(y+(v b:qC)):=by
   rw [AddCircle.coe_sub,AddCircle.coe_add,hc]
   abel
 exact (qzz σ hσπ.le _ _ _ hd' hc').symm
end x3
end
section
open Real Set
namespace x2
theorem xd9 {t:ℝ} (ht:t ∈ Ioo (0:ℝ) (2*Real.pi)) :
   HasDerivAt A (A1 t) t:=by
 have hp:=qzd ht
 have H:=(hasDerivAt_const t (1:ℝ)).div (((x4r t).pow 2).const_mul 4) (show 4*Real.sin (t/2)^2≠ 0 by positivity)
 unfold A
 refine H.congr_deriv ?_
 unfold A1
 simp only [Pi.neg_apply,Pi.pow_apply]
 field_simp [hp.ne']
 ring
theorem xer {t:ℝ} (ht:t ∈ Ioo (0:ℝ) (2*Real.pi)) :
   HasDerivAt A1 (A2 t) t:=by
 have hp:=qzd ht
 have H:=(xa9 t).neg.div (((x4r t).pow 3).const_mul 4) (show 4*Real.sin (t/2)^3≠ 0 by positivity)
 unfold A1
 refine H.congr_deriv ?_
 unfold A2
 simp only [Pi.neg_apply,Pi.pow_apply]
 field_simp [hp.ne']
 ring
theorem xgb:ConvexOn ℝ (Ioo (0:ℝ) (2*Real.pi)) A:=by
 apply convexOn_of_deriv2_nonneg (convex_Ioo _ _)
 · exact fun t ht=> (xd9 ht).continuousAt.continuousWithinAt
 · intro t ht
   rw [interior_Ioo] at ht
   exact (xd9 ht).differentiableAt.differentiableWithinAt
 · intro t ht
   rw [interior_Ioo] at ht
   have H:=xer ht
   have ev:deriv A=ᶠ[nhds t] A1:=by
     filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
     exact (xd9 hx).deriv
   exact (H.congr_of_eventuallyEq ev).differentiableAt.differentiableWithinAt
 · intro t ht
   rw [interior_Ioo] at ht
   change 0≤ deriv (deriv A) t
   have H:=xer ht
   have ev:deriv A=ᶠ[nhds t] A1:=by
     filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
     exact (xd9 hx).deriv
   rw [(H.congr_of_eventuallyEq ev).deriv]
   unfold A2
   positivity
end x2
open Set Finset
open scoped BigOperators
namespace xi
noncomputable def gap {A:Type*} (s:Finset A) (w u:A → ℝ) (f:ℝ → ℝ) (t:ℝ):ℝ:=
 (∑ a ∈ s,w a* f (t+u a)) - f t
theorem xf1 {A:Type*} (s:Finset A) (w u:A → ℝ) {f f' : ℝ → ℝ}
   {t:ℝ} (ht:HasDerivAt f (f' t) t)
   (hu : ∀ a ∈ s,HasDerivAt f (f' (t+u a)) (t+u a)) :
   HasDerivAt (gap s w u f) (gap s w u f' t) t:=by
 unfold gap
 have h (a:A) (ha:a ∈ s) :
     HasDerivAt (fun z=> w a* f (z+u a)) (w a* f' (t+u a)) t:=by
   have H:=(hu a ha).comp t ((hasDerivAt_id t).add_const (u a))
   simpa [Function.comp_def] using H.const_mul (w a)
 exact (HasDerivAt.fun_sum h).sub ht
theorem xfm {A:Type*} (s:Finset A) (w u:A → ℝ)
   (hw : ∀ a ∈ s,0≤ w a) (hs : ∑ a ∈ s,w a=1)
   (hm : ∑ a ∈ s,w a* u a=0)
   {f f' f'' : ℝ → ℝ} {a b l r:ℝ}
   (h1 : ∀ t ∈ Ioo a b,HasDerivAt f (f' t) t)
   (h2 : ∀ t ∈ Ioo a b,HasDerivAt f' (f'' t) t)
   (hconv:ConvexOn ℝ (Ioo a b) f'')
   (hbase : ∀ t ∈ Ioo l r,t ∈ Ioo a b)
   (hshift : ∀ t ∈ Ioo l r,∀ i ∈ s,t+u i ∈ Ioo a b) :
   ConvexOn ℝ (Ioo l r) (gap s w u f):=by
 have hd1 (t:ℝ) (ht:t ∈ Ioo l r) :
     HasDerivAt (gap s w u f) (gap s w u f' t) t:=
   xf1 s w u (h1 t (hbase t ht)) (fun i hi=> h1 _ (hshift t ht i hi))
 have hd2 (t:ℝ) (ht:t ∈ Ioo l r) :
     HasDerivAt (deriv (gap s w u f)) (gap s w u f'' t) t:=by
   have H:=xf1 s w u (h2 t (hbase t ht)) (fun i hi=> h2 _ (hshift t ht i hi))
   have ev:deriv (gap s w u f)=ᶠ[nhds t] gap s w u f':=by
     filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
     exact (hd1 x hx).deriv
   exact H.congr_of_eventuallyEq ev
 apply convexOn_of_deriv2_nonneg (convex_Ioo l r)
 · exact fun t ht=> (hd1 t ht).continuousAt.continuousWithinAt
 · intro t ht
   rw [interior_Ioo] at ht
   exact (hd1 t ht).differentiableAt.differentiableWithinAt
 · intro t ht
   rw [interior_Ioo] at ht
   exact (hd2 t ht).differentiableAt.differentiableWithinAt
 · intro t ht
   rw [interior_Ioo] at ht
   change 0≤ deriv (deriv (gap s w u f)) t
   rw [(hd2 t ht).deriv]
   have H:=hconv.map_sum_le hw hs (fun i hi=> hshift t ht i hi)
   simp only [smul_eq_mul] at H
   have He : ∑ i ∈ s,w i* (t+u i)=t:=by
     simp_rw [mul_add]
     rw [la5,← sum_mul,hs,hm]
     ring
   rw [He] at H
   exact sub_nonneg.mpr H
theorem xgh {A B:Type*} (s:Finset A) (vset:Finset B)
   (w u:A → ℝ) (q v:B → ℝ) (f:ℝ → ℝ) (t:ℝ)
   {l r:ℝ} (hconv:ConvexOn ℝ (Ioo l r) (gap s w u f))
   (hq : ∀ b ∈ vset,0≤ q b) (hqs : ∑ b ∈ vset,q b=1)
   (hvm : ∑ b ∈ vset,q b*v b=0)
   (hmem : ∀ b ∈ vset,t+v b ∈ Ioo l r) :
   (∑ b ∈ vset,q b* (∑ a ∈ s,w a* f (t+v b+u a)))≥
     (∑ a ∈ s,w a*f (t+u a))+ (∑ b ∈ vset,q b*f (t+v b)) -f t:=by
 have H:=hconv.map_sum_le hq hqs hmem
 simp only [smul_eq_mul] at H
 have He : ∑ b ∈ vset,q b*(t+v b)=t:=by
   simp_rw [mul_add]
   rw [la5,← sum_mul,hqs,hvm]
   ring
 rw [He] at H
 unfold gap at H
 simp_rw [mul_sub] at H
 rw [lad] at H
 linarith
end xi
namespace x2
open Finset Set
theorem x9e {A B:Type*} (s:Finset A) (vset:Finset B)
   (w u:A → ℝ) (q v:B → ℝ) (t:ℝ)
   {l r:ℝ}
   (hw : ∀ a ∈ s,0≤ w a) (hs : ∑ a ∈ s,w a=1)
   (hm : ∑ a ∈ s,w a*u a=0)
   (hbase : ∀ x ∈ Ioo l r,x ∈ Ioo (0:ℝ) (2*Real.pi))
   (hshift : ∀ x ∈ Ioo l r,∀ i ∈ s,x+u i ∈ Ioo (0:ℝ) (2*Real.pi))
   (hq : ∀ b ∈ vset,0≤ q b) (hqs : ∑ b ∈ vset,q b=1)
   (hvm : ∑ b ∈ vset,q b*v b=0)
   (hmem : ∀ b ∈ vset,t+v b ∈ Ioo l r) :
   (∑ b ∈ vset,q b* (∑ a ∈ s,w a* ell (t+v b+u a)))≥
     (∑ a ∈ s,w a*ell (t+u a))+ (∑ b ∈ vset,q b*ell (t+v b)) -ell t:=by
 have hc:=xi.xfm s w u hw hs hm
   (fun x hx=> qzq hx) (fun x hx=> x41 hx) xgb hbase hshift
 exact xi.xgh s vset w u q v ell t hc hq hqs hvm hmem
end x2
namespace x2
open Finset Set
open scoped BigOperators
noncomputable def xo (d u:ℝ):ℝ:=ell (d+u)-ell d-ell1 d*u
theorem xeq {d u:ℝ}
   (hd:d∈Ioo (0:ℝ) (2*Real.pi)) (hu:d+u∈Ioo (0:ℝ) (2*Real.pi)) :
   0≤xo d u:=by
 have H:=x15 x34 hd hu (qzq hd)
 unfold xo
 linarith
theorem xa8 (d u:ℝ) :
   xo (2*Real.pi-d) u=xo d (-u):=by
 unfold xo
 rw [show 2*Real.pi-d+u=2*Real.pi-(d+(-u)) by ring,xc9,xc9,xdj]
 ring
theorem x96 {A B:Type*} (s:Finset A) (t:Finset B)
   (hs:s.Nonempty) (ht:t.Nonempty) (u:A→ℝ) (v:B→ℝ)
   (hu : ∑ a∈s,u a=0) (hv : ∑ b∈t,v b=0) (r d:ℝ)
   (hr:0<r) (hd:2*r<d) (hd' : d<2*Real.pi-2*r)
   (hU : ∀ a∈s,|u a|≤r) (hV : ∀ b∈t,|v b|≤r) :
   (t.card:ℝ)*(∑ a∈s,xo d (u a))+(s.card:ℝ)*(∑ b∈t,xo (2*Real.pi-d) (v b))≤
     ∑ a∈s,∑ b∈t,(ell (d+u a-v b)-ell d):=by
 classical
 let m:ℝ:=s.card
 let n:ℝ:=t.card
 have hm:0< m:=by dsimp [m];exact_mod_cast card_pos.mpr hs
 have hn:0<n:=by dsimp [n];exact_mod_cast card_pos.mpr ht
 have EW:(∑ a∈s,1/m)=1:=by rw [la9,la4];change m*(1/m)=1;field_simp
 have EQ:(∑ b∈t,1/n)=1:=by rw [la9,la4];change n*(1/n)=1;field_simp
 have EU:(∑ a∈s,1/m*u a)=0:=by rw [← mul_sum,hu,mul_zero]
 have EV:(∑ b∈t,1/n*(-v b))=0:=by rw [← mul_sum,sum_neg_distrib,hv,neg_zero,mul_zero]
 have H:=x9e s t (fun _=>1/m) u (fun _=>1/n) (fun b=>-v b) d (l:=r) (r:=2*Real.pi-r)
   (fun a ha=>by positivity) EW EU
   (fun x hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)
   (fun x hx a ha=>⟨by linarith [hx.1,(abs_le.mp (hU a ha)).1],by linarith [hx.2,(abs_le.mp (hU a ha)).2]⟩)
   (fun b hb=>by positivity) EQ EV
   (fun b hb=>⟨by linarith [(abs_le.mp (hV b hb)).2],by linarith [(abs_le.mp (hV b hb)).1]⟩)
 simp only [← mul_sum] at H
 have Hmul:=la0 H (show 0≤ m*n by positivity)
 have L:m*n*(1/n*(1/m*(∑ b∈t,∑ a∈s,ell (d+ -v b+u a))))=
     ∑ a∈s,∑ b∈t,ell (d+u a-v b):=by
   have EE:(∑ b∈t,∑ a∈s,ell (d+ -v b+u a))=∑ a∈s,∑ b∈t,ell (d+u a-v b):=by
     rw [sum_comm]
     apply la2 rfl
     intro a ha
     apply la2 rfl
     intro b hb
     congr 1
     ring
   rw [EE]
   field_simp [hm.ne',hn.ne']
   <;> ring
 have R:m*n*(1/m*(∑ a∈s,ell (d+u a))+1/n*(∑ b∈t,ell (d+ -v b))-ell d)=
     n*(∑ a∈s,ell (d+u a))+m*(∑ b∈t,ell (d-v b))-m*n*ell d:=by
   simp only [← sub_eq_add_neg]
   field_simp [hm.ne',hn.ne']
   <;> ring
 rw [R,L] at Hmul
 have J1:(∑ a∈s,xo d (u a))=(∑ a∈s,ell (d+u a))-m*ell d:=by
   unfold xo
   simp only [lad,← mul_sum,la9,la4,hu,mul_zero,sub_zero]<;> rfl
 have J2:(∑ b∈t,xo (2*Real.pi-d) (v b))=(∑ b∈t,ell (d-v b))-n*ell d:=by
   simp_rw [xa8,xo,← sub_eq_add_neg]
   simp only [lad,← mul_sum,la9,la4,sum_neg_distrib,hv,neg_zero,mul_zero,sub_zero]<;> rfl
 have JE:(∑ a∈s,∑ b∈t,(ell (d+u a-v b)-ell d))=
     (∑ a∈s,∑ b∈t,ell (d+u a-v b))-m*n*ell d:=by
   simp only [lad,la9,la4]
   ring
 rw [J1,J2,JE]
 change n*((∑ a∈s,ell (d+u a))-m*ell d)+m*((∑ b∈t,ell (d-v b))-n*ell d)≤_
 nlinarith only [Hmul]
end x2
namespace x3
open Finset Set
open scoped BigOperators
theorem x7k {A B:Type*} (s:Finset A) (t:Finset B)
   (hs:s.Nonempty) (ht:t.Nonempty) (u:A→ℝ) (v:B→ℝ)
   (hu : ∑ a∈s,u a=0) (hv : ∑ b∈t,v b=0)
   (x y:qC) (σ r:ℝ) (hσ:0<σ) (hr:0<r) (hsep:σ+2*r<‖x-y‖)
   (hU : ∀ a∈s,|u a|≤r) (hV : ∀ b∈t,|v b|≤r) :
   let d:=xj (x-y)
   (t.card:ℝ)*(∑ a∈s,x2.xo d (u a))+
     (s.card:ℝ)*(∑ b∈t,x2.xo (2*Real.pi-d) (v b))≤
     ∑ a∈s,∑ b∈t,(xm σ (x+(u a:qC)) (y+(v b:qC))-xm σ x y):=by
 intro d
 have Hd0:=xr (x-y)
 have Hd:d∈Set.Icc (0:ℝ) (2*Real.pi):=⟨Hd0.1,Hd0.2.le⟩
 have HC:(d:qC)=x-y:=xw _
 have E:=zj x y d Hd HC
 have H1 : ‖x-y‖≤d:=E ▸ min_le_left _ _
 have H2 : ‖x-y‖≤2*Real.pi-d:=E ▸ min_le_right _ _
 have hσπ:σ≤Real.pi:=by linarith
 have H:=x2.x96 s t hs ht u v hu hv r d hr (by linarith) (by linarith) hU hV
 have Hclip:xm σ x y=x2.ell d:=by
   rw [qzz σ hσπ x y d Hd HC,x2.x97 (by constructor<;> linarith)]
 apply H.trans
 apply le_of_eq
 apply la2 rfl
 intro a ha
 apply la2 rfl
 intro b hb
 have E1:d+u a-v b∈Icc σ (2*Real.pi-σ):=
   ⟨by linarith [(abs_le.mp (hU a ha)).1,(abs_le.mp (hV b hb)).2],
    by linarith [(abs_le.mp (hU a ha)).2,(abs_le.mp (hV b hb)).1]⟩
 have E2:d+u a-v b∈Icc (0:ℝ) (2*Real.pi):=⟨hσ.le.trans E1.1,by linarith [E1.2]⟩
 have E3:((d+u a-v b:ℝ):qC)=(x+(u a:qC))-(y+(v b:qC)):=by
   rw [AddCircle.coe_sub,AddCircle.coe_add,HC]
   abel
 rw [qzz σ hσπ _ _ _ E2 E3,x2.x97 E1,Hclip]
end x3
end
section
open Finset
open scoped BigOperators
namespace xc
theorem xc0 {A B:Type*} [Fintype B] [DecidableEq B] (s:Finset A) (bkt:A→B) (f:A→ℝ) :
   (∑ a∈s,f a)=∑ b:B,∑ a∈s.filter (fun a=>bkt a=b),f a:=by
 classical
 have E (a:A):f a=∑ b:B,if bkt a=b then f a else 0:=by
   symm
   rw [sum_eq_single (bkt a)]
   · simp
   · intro b hb hne
     simp [Ne.symm hne]
   · intro hn
     exact False.elim (hn (mem_univ _))
 calc
   _=∑ a∈s,∑ b:B,if bkt a=b then f a else 0:=la2 rfl fun a _=>E a
   _=∑ b:B,∑ a∈s,if bkt a=b then f a else 0:=sum_comm
   _=_:=by simp_rw [sum_filter]
theorem xan {A B C D:Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
   (s:Finset A) (t:Finset B) (aKey:A→C) (bKey:B→D) (f:A→B→ℝ) :
   (∑ a∈s,∑ b∈t,f a b)=
     ∑ i:C,∑ j:D,∑ a∈s.filter (fun a=>aKey a=i),∑ b∈t.filter (fun b=>bKey b=j),f a b:=by
 classical
 rw [xc0 s aKey (fun a=>∑ b∈t,f a b)]
 apply la2 rfl
 intro i hi
 simp_rw [xc0 t bKey]
 exact sum_comm
end xc
namespace x3
open Finset
open scoped BigOperators
noncomputable def zo {A:Type*} [Fintype A] [DecidableEq A] (z:A→qC) (c:qC) (r:ℝ) (a:A):ℝ:=
 if a∈xq z c r then xp (z a-c) else 0
noncomputable def x2h {A:Type*} [Fintype A] [DecidableEq A] (z:A→qC) (c:qC) (r:ℝ) (a:A):Option A:=
 if a∈xq z c r then none else some a
noncomputable def zm {A:Type*} (z:A→qC) (c:qC) (b:Option A):qC:=
 b.elim c z
noncomputable def x3p {A:Type*} [Fintype A] [DecidableEq A] (z:A→qC) (c:qC) (r:ℝ) (b:Option A):Finset A:=
 univ.filter (fun a=>x2h z c r a=b)
theorem x6z {A:Type*} [Fintype A] [DecidableEq A] (z:A→qC) (c:qC) (r:ℝ) :
   x3p z c r none=xq z c r:=by
 ext a
 by_cases h:a∈xq z c r<;> simp [x3p,x2h,h]
theorem x1e {A:Type*} [Fintype A] [DecidableEq A] (z:A→qC) (c:qC) (r:ℝ) (a:A) :
   xt z c r a=zm z c (x2h z c r a):=by
 by_cases h:a∈xq z c r<;> simp [xt,zm,x2h,h]
theorem x43 {A:Type*} [Fintype A] [DecidableEq A] (z:A→qC) (c:qC) (r:ℝ) (a:A) :
   z a=xt z c r a+(zo z c r a:qC):=by
 by_cases h:a∈xq z c r
 · rw [xt,zo,if_pos h,if_pos h,x14]
   abel
 · simp [xt,zo,h]
theorem qze {A:Type*} [Fintype A] [DecidableEq A] (z:A→qC) (c:qC) (r:ℝ)
   (hr:0≤r) (a:A) : |zo z c r a|≤r:=by
 unfold zo
 split_ifs with h
 · rw [← qzf]
   exact (mem_filter.mp h).2.le
 · simpa
theorem x2o {A:Type*} [Fintype A] [DecidableEq A] (z:A→qC) (c:qC) (r:ℝ)
   (b:Option A) (a:A) (ha:a∈x3p z c r b) :
   z a=zm z c b+(zo z c r a:qC):=by
 rw [x43 z c r a,x1e,(mem_filter.mp ha).2]
theorem x12 {A:Type*} [Fintype A] [DecidableEq A] (z:A→qC) (c:qC) (r:ℝ)
   (hmean : ∑ a∈xq z c r,xp (z a-c)=0) (b:Option A) :
   (∑ a∈x3p z c r b,zo z c r a)=0:=by
 cases b with
 | none=>
   rw [x6z]
   calc
     _=∑ a∈xq z c r,xp (z a-c):=by
       apply la2 rfl
       intro a ha
       simp [zo,ha]
     _=0:=hmean
 | some a=>
   apply sum_eq_zero
   intro b hb
   have H:b∉xq z c r:=by
     intro h
     have T:=(mem_filter.mp hb).2
     simp [x2h,h] at T
   simp [zo,H]
theorem x7j (x y:qC) (h:0<‖x-y‖) :
   xj (y-x)=2*Real.pi-xj (x-y):=by
 let d:=xj (x-y)
 have hd0:=xr (x-y)
 have hd:0<d:=by
   by_contra H
   have Hd:d=0:=le_antisymm (le_of_not_gt H) hd0.1
   have Hc:=xw (x-y)
   change (d:qC)=x-y at Hc
   rw [Hd,AddCircle.coe_zero] at Hc
   rw [← Hc,norm_zero] at h
   linarith
 have HE:2*Real.pi-d∈Set.Ico (0:ℝ) (2*Real.pi):=⟨by linarith [hd0.2],by linarith⟩
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 have Hdcoe:(d:qC)=x-y:=xw _
 have HC:((2*Real.pi-d:ℝ):qC)=y-x:=by
   rw [AddCircle.coe_sub,AddCircle.coe_period,Hdcoe,zero_sub,neg_sub]
 have H:=(AddCircle.equivIco (2*Real.pi) 0).apply_symm_apply ⟨2*Real.pi-d,by simpa using HE⟩
 have E:((AddCircle.equivIco (2*Real.pi) 0).symm ⟨2*Real.pi-d,by simpa using HE⟩)=y-x:=by
   exact HC
 rw [E] at H
 exact congrArg Subtype.val H
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def x10 {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
   (z:A→qC) (w:B→qC) (c d:qC) (σ r:ℝ) (a:A) (b:B):ℝ:=
 xm σ (z a) (w b)-xm σ (xt z c r a) (xt w d r b)
theorem x7p {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
   (z:A→qC) (w:B→qC) (c d:qC) (σ r:ℝ)
   (hσ:0<σ) (hσπ:σ<Real.pi) (hr:0<r)
   (hz : ∑ a∈xq z c r,xp (z a-c)=0)
   (hw : ∑ b∈xq w d r,xp (w b-d)=0)
   (keep:Prop) [Decidable keep] (hkeep:keep→σ+2*r<‖c-d‖)
   (aKey:Option A) (bKey:Option B) :
   let s:=x3p z c r aKey
   let t:=x3p w d r bKey
   let q:=xj (c-d)
   (if keep ∧ aKey=none ∧ bKey=none then
     (t.card:ℝ)*(∑ a∈s,x2.xo q (zo z c r a))+
     (s.card:ℝ)*(∑ b∈t,x2.xo (2*Real.pi-q) (zo w d r b))
     else 0)-
     (if ‖zm z c aKey-zm w d bKey‖≤2*r then (2*r/σ)*((s.card:ℝ)*(t.card:ℝ)) else 0)
     ≤∑ a∈s,∑ b∈t,x10 z w c d σ r a b:=by
 classical
 intro s t q
 let x:=zm z c aKey
 let y:=zm w d bKey
 let u:=zo z c r
 let v:=zo w d r
 have E (a:A) (b:B) (ha:a∈s) (hb:b∈t) :
     x10 z w c d σ r a b=xm σ (x+(u a:qC)) (y+(v b:qC))-xm σ x y:=by
   have H1:=x2o z c r aKey a ha
   have H2:=x2o w d r bKey b hb
   have H3:xt z c r a=x:=by
     rw [x1e,(mem_filter.mp ha).2]
   have H4:xt w d r b=y:=by
     rw [x1e,(mem_filter.mp hb).2]
   unfold x10
   rw [H1,H2,H3,H4]
 have Hsum:(∑ a∈s,∑ b∈t,x10 z w c d σ r a b)=
     (∑ a∈s,∑ b∈t,(xm σ (x+(u a:qC)) (y+(v b:qC))-xm σ x y)):=
   la2 rfl fun a ha=>la2 rfl fun b hb=>E a b ha hb
 rw [Hsum]
 by_cases hs:s.Nonempty
 · by_cases ht:t.Nonempty
   · by_cases Hnear : ‖x-y‖≤2*r
     · have Hnot : ¬(keep ∧ aKey=none ∧ bKey=none):=by
         intro H
         have HH:=hkeep H.1
         have Hx:x=c:=by simp [x,zm,H.2.1]
         have Hy:y=d:=by simp [y,zm,H.2.2]
         rw [Hx,Hy] at Hnear
         linarith
       rw [if_neg Hnot]
       change 0-(if ‖x-y‖≤2*r then (2*r/σ)*((s.card:ℝ)*(t.card:ℝ)) else 0)≤_
       rw [if_pos Hnear,zero_sub]
       have HH (a:A) (ha:a∈s) (b:B) (hb:b∈t) :
           -(2*r/σ)≤xm σ (x+(u a:qC)) (y+(v b:qC))-xm σ x y:=
         x4x σ r hσ hσπ x y _ _ (qze z c r hr.le a) (qze w d r hr.le b)
       have T:=la3 (s:=s) (fun a ha=>la3 (s:=t) (fun b hb=>HH a ha b hb))
       simp only [la9,la4] at T
       nlinarith only [T]
     · have Hfar:=lt_of_not_ge Hnear
       have Hu : ∑ a∈s,u a=0:=x12 z c r hz aKey
       have Hv : ∑ b∈t,v b=0:=x12 w d r hw bKey
       have HJ:=x1u s t hs ht u v Hu Hv x y σ r hσ hσπ Hfar
         (fun a _=>qze z c r hr.le a) (fun b _=>qze w d r hr.le b)
       change _-(if ‖x-y‖≤2*r then _ else 0)≤_
       rw [if_neg Hnear,sub_zero]
       by_cases Hgood:keep ∧ aKey=none ∧ bKey=none
       · rw [if_pos Hgood]
         have Hx:x=c:=by simp [x,zm,Hgood.2.1]
         have Hy:y=d:=by simp [y,zm,Hgood.2.2]
         rw [Hx,Hy]
         exact x7k s t hs ht u v Hu Hv c d σ r hσ hr (hkeep Hgood.1)
           (fun a _=>qze z c r hr.le a) (fun b _=>qze w d r hr.le b)
       · rw [if_neg Hgood]
         simp only [lad,la9,la4]
         nlinarith only [HJ]
   · have E0:t=∅:=not_nonempty_iff_eq_empty.mp ht
     simp [E0]
 · have E0:s=∅:=not_nonempty_iff_eq_empty.mp hs
   simp [E0]
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
theorem x6a {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
   (z:A→qC) (w:B→qC) (c d:qC) (σ r:ℝ)
   (hσ:0<σ) (hσπ:σ<Real.pi) (hr:0<r)
   (hz : ∑ a∈xq z c r,xp (z a-c)=0)
   (hw : ∑ b∈xq w d r,xp (w b-d)=0)
   (keep:Prop) [Decidable keep] (hkeep:keep→σ+2*r<‖c-d‖) :
   let q:=xj (c-d)
   (if keep then
     ((xq w d r).card:ℝ)*(∑ a∈xq z c r,x2.xo q (zo z c r a))+
     ((xq z c r).card:ℝ)*(∑ b∈xq w d r,x2.xo (2*Real.pi-q) (zo w d r b))
     else 0)-
     (2*r/σ)*(∑ a:A,∑ b:B,if ‖xt z c r a-xt w d r b‖≤2*r then (1:ℝ) else 0)
     ≤∑ a:A,∑ b:B,x10 z w c d σ r a b:=by
 classical
 intro q
 let S:=x3p z c r
 let T:=x3p w d r
 let g:Option A→Option B→ℝ:=fun i j=>if keep ∧ i=none ∧ j=none then
   ((T j).card:ℝ)*(∑ a∈S i,x2.xo q (zo z c r a))+
   ((S i).card:ℝ)*(∑ b∈T j,x2.xo (2*Real.pi-q) (zo w d r b)) else 0
 let f:Option A→Option B→ℝ:=fun i j=>if ‖zm z c i-zm w d j‖≤2*r
   then ((S i).card:ℝ)*((T j).card:ℝ) else 0
 have H (i:Option A) (j:Option B):g i j-(2*r/σ)*f i j≤
     ∑ a∈S i,∑ b∈T j,x10 z w c d σ r a b:=by
   have H0:=x7p z w c d σ r hσ hσπ hr hz hw keep hkeep i j
   by_cases Hnear : ‖zm z c i-zm w d j‖≤2*r
   · simpa only [g,f,if_pos Hnear] using H0
   · simpa only [g,f,if_neg Hnear,mul_zero] using H0
 have HS:=la3 (s:=univ) (fun i _=>la3 (s:=univ) (fun j _=>H i j))
 simp only [lad,← mul_sum] at HS
 have HF:(∑ i:Option A,∑ j:Option B,∑ a∈S i,∑ b∈T j,x10 z w c d σ r a b)=
   ∑ a:A,∑ b:B,x10 z w c d σ r a b:=by
   symm
   exact xc.xan univ univ (x2h z c r) (x2h w d r) (x10 z w c d σ r)
 have HE:(∑ i:Option A,∑ j:Option B,g i j)=
   if keep then
     ((xq w d r).card:ℝ)*(∑ a∈xq z c r,x2.xo q (zo z c r a))+
     ((xq z c r).card:ℝ)*(∑ b∈xq w d r,x2.xo (2*Real.pi-q) (zo w d r b)) else 0:=by
   by_cases Hk:keep
   · rw [if_pos Hk,sum_eq_single none]
     · rw [sum_eq_single none]
       · simp [g,Hk,S,T,x6z]
       · intro j hj hne
         simp [g,hne,Hk]
       · intro H
         exact False.elim (H (mem_univ _))
     · intro i hi hne
       simp [g,hne,Hk]
     · intro H
       exact False.elim (H (mem_univ _))
   · simp [g,Hk]
 have HC:(∑ i:Option A,∑ j:Option B,f i j)=
   ∑ a:A,∑ b:B,if ‖xt z c r a-xt w d r b‖≤2*r then (1:ℝ) else 0:=by
   let F:A→B→ℝ:=fun a b=>if ‖xt z c r a-xt w d r b‖≤2*r then 1 else 0
   have E (i:Option A) (j:Option B) :
       (∑ a∈S i,∑ b∈T j,F a b)=f i j:=by
     have E0 (a:A) (b:B) (ha:a∈S i) (hb:b∈T j) :
         F a b=if ‖zm z c i-zm w d j‖≤2*r then (1:ℝ) else 0:=by
       dsimp [F]
       rw [x1e,x1e,(mem_filter.mp ha).2,(mem_filter.mp hb).2]
     have E1:(∑ a∈S i,∑ b∈T j,F a b)=
         ∑ a∈S i,∑ b∈T j,if ‖zm z c i-zm w d j‖≤2*r then (1:ℝ) else 0:=
       la2 rfl fun a ha=>la2 rfl fun b hb=>E0 a b ha hb
     rw [E1]
     by_cases h : ‖zm z c i-zm w d j‖≤2*r
     · simp [f,h,la9,la4]
     · simp [f,h]
   have EH:=xc.xan univ univ (x2h z c r) (x2h w d r) F
   change (∑ a:A,∑ b:B,F a b)=∑ i:Option A,∑ j:Option B,∑ a∈S i,∑ b∈T j,F a b at EH
   simp_rw [E] at EH
   exact EH.symm
 rw [HF,HE,HC] at HS
 exact HS
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
theorem x4a {k:ℕ} {A:Type*} [Fintype A] [Nonempty A] (f:Fin k→Fin k→A→A→ℝ) :
   (∑ x:Fin k→A,∑ i:Fin k,∑ j:Fin k,if i=j then 0 else f i j (x i) (x j))/
     (Fintype.card (Fin k→A):ℝ)=
   (∑ i:Fin k,∑ j:Fin k,if i=j then 0 else ∑ a:A,∑ b:A,f i j a b)/(Fintype.card A:ℝ)^2:=by
 classical
 let g:(Fin k→A)→Fin k→Fin k→ℝ:=fun x i j=>if i=j then 0 else f i j (x i) (x j)
 have E:(∑ x:Fin k→A,∑ i:Fin k,∑ j:Fin k,g x i j)=
     ∑ i:Fin k,∑ j:Fin k,∑ x:Fin k→A,g x i j:=by
   rw [sum_comm]
   exact la2 rfl fun i _=>sum_comm
 change (∑ x:Fin k→A,∑ i:Fin k,∑ j:Fin k,g x i j)/_=_
 rw [E]
 simp only [sum_div]
 apply la2 rfl
 intro i hi
 apply la2 rfl
 intro j hj
 by_cases h:i=j
 · simp [g,h]
 · simp only [g,if_neg h]
   simpa only [sum_div] using x5.x39 i j h (f i j)
theorem qzn {k:ℕ} {A:Type*} [Fintype A] [Nonempty A]
   (z:Fin k→A→qC) (σ:ℝ) :
   (∑ x:Fin k→A,x4.xn σ (fun i=>xj (z i (x i))))/
     (Fintype.card (Fin k→A):ℝ)=
   (k:ℝ)/2*Real.log k+
     (∑ i:Fin k,∑ j:Fin k,if i=j then 0 else ∑ a:A,∑ b:A,xm σ (z i a) (z j b))/
       ((Fintype.card A:ℝ)^2*2):=by
 classical
 let C:ℝ:=Fintype.card (Fin k→A)
 have hc:0<C:=by dsimp [C];exact_mod_cast Fintype.card_pos
 have E (x:Fin k→A):x4.xn σ (fun i=>xj (z i (x i)))=
     (k:ℝ)/2*Real.log k+(∑ i:Fin k,∑ j:Fin k,if i=j then 0 else xm σ (z i (x i)) (z j (x j)))/2:=by
   unfold x4.xn xm
   simp_rw [qzg]
 simp_rw [E,la5,la9,la4,card_univ]
 rw [← sum_div]
 have H:=x4a (fun i j a b=>xm σ (z i a) (z j b))
 change (∑ x:Fin k→A,∑ i:Fin k,∑ j:Fin k,if i=j then 0 else xm σ (z i (x i)) (z j (x j)))/C=_ at H
 change (C*((k:ℝ)/2*Real.log k)+_)/C=_
 rw [add_div,mul_comm C,mul_div_cancel_right₀ _ hc.ne']
 have T:(∑ x:Fin k→A,∑ i:Fin k,∑ j:Fin k,if i=j then 0 else xm σ (z i (x i)) (z j (x j)))/2/C=
     ((∑ x:Fin k→A,∑ i:Fin k,∑ j:Fin k,if i=j then 0 else xm σ (z i (x i)) (z j (x j)))/C)/2:=by ring
 rw [T,H]
 ring
theorem x3c {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A]
   (hk:4≤k) (z:Fin k→A→qC) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   let r:=h/10^8
   let D0:=(∑ x:Fin k→A,x4.xn σ (fun i=>xj (z i (x i))))/(Fintype.card (Fin k→A):ℝ)
   0≤D0 ∧
   (∑ i:Fin k,∑ j:Fin k,if i=j then 0 else ∑ a:A,∑ b:A,if ‖z i a-z j b‖≤2*r then (1:ℝ) else 0)/
     (Fintype.card A:ℝ)^2≤16*D0:=by
 classical
 intro h σ r D0
 have hh:0<h:=by dsimp [h];positivity
 have hc:0<(Fintype.card (Fin k→A):ℝ):=by exact_mod_cast Fintype.card_pos
 have hr:2*r≤Real.pi/(k:ℝ):=by
   have H:h/2=Real.pi/(k:ℝ):=by dsimp [h];ring
   rw [← H]
   dsimp [r]
   linarith
 have B (x:Fin k→A):=x4.z3 hk (fun i=>xj (z i (x i)))
   (fun i=>⟨(xr _).1,(xr _).2.le⟩)
 have B1 (x:Fin k→A) :
     (∑ i:Fin k,∑ j:Fin k,if i=j then 0 else if ‖z i (x i)-z j (x j)‖≤2*r then (1:ℝ) else 0)
     ≤16*x4.xn σ (fun i=>xj (z i (x i))):=by
   refine le_trans (la3 fun i _=>la3 fun j _=>?_) (B x).2
   rw [qzg]
   by_cases hij:i=j
   · simp [hij]
   · by_cases H : ‖z i (x i)-z j (x j)‖≤2*r
     · simp [hij,H,H.trans hr]
     · simp only [hij,if_false,H,ne_eq,not_false_eq_true,true_and]
       split_ifs<;> norm_num
 have T:=la7 (la3 (s:=univ) (fun x _=>B1 x)) hc.le
 have T' : (∑ x:Fin k→A,∑ i:Fin k,∑ j:Fin k,if i=j then 0 else if ‖z i (x i)-z j (x j)‖≤2*r then (1:ℝ) else 0)/(Fintype.card (Fin k→A):ℝ)≤16*D0:=by
   simpa only [D0,← mul_sum,mul_div_assoc] using T
 have E:=x4a (fun i j a b=>if ‖z i a-z j b‖≤2*r then (1:ℝ) else 0)
 exact ⟨div_nonneg (sum_nonneg fun x _=>(B x).1) hc.le,E ▸ T'⟩
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def zz {k:ℕ} {A:Type*} [Fintype A] [DecidableEq A]
   (z:Fin k→A→qC) (c:Fin k→qC) (r:ℝ) (G:Finset (Fin k)) (i j:Fin k):ℝ:=
 if i∈G ∧ j∈G ∧ i≠j then
   ((xq (z j) (c j) r).card:ℝ)*
     (∑ a∈xq (z i) (c i) r,x2.xo (xj (c i-c j)) (zo (z i) (c i) r a))
 else 0
noncomputable def qzk {k:ℕ} {A:Type*} [Fintype A] [DecidableEq A]
   (z:Fin k→A→qC) (c:Fin k→qC) (r:ℝ) (G:Finset (Fin k)):ℝ:=
 (∑ i:Fin k,∑ j:Fin k,zz z c r G i j)/(Fintype.card A:ℝ)^2
theorem x4i {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) (c:Fin k→qC) (G:Finset (Fin k)) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   let r:=h/10^8
   let w:=fun i=>xt (z i) (c i) r
   let D0:=(∑ x:Fin k→A,x4.xn σ (fun i=>xj (w i (x i))))/(Fintype.card (Fin k→A):ℝ)
   let D:=(∑ x:Fin k→A,x4.xn σ (fun i=>xj (z i (x i))))/(Fintype.card (Fin k→A):ℝ)
   (∀ i,∑ a∈xq (z i) (c i) r,xp (z i a-c i)=0) →
   (∀ i∈G,∀ j∈G,i≠j→h/2<‖c i-c j‖) →
   (99:ℝ)/100*D0+qzk z c r G≤D:=by
 classical
 intro h σ r w D0 D hm hs
 have hh:0<h:=by dsimp [h];positivity
 have hσ:0<σ:=by dsimp [σ];positivity
 have hr:0<r:=by dsimp [r];positivity
 have hσπ:σ<Real.pi:=by
   have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
   have Hp:h≤Real.pi/2:=by
     dsimp [h]
     apply (div_le_iff₀ (show 0<(k:ℝ) by linarith)).mpr
     nlinarith only [la1 Hk Real.pi_pos.le]
   dsimp [σ]
   linarith [la6]
 have hsep (i j:Fin k) (hi:i∈G) (hj:j∈G) (hij:i≠j):σ+2*r<‖c i-c j‖:=by
   have H:=hs i hi j hj hij
   dsimp [σ,r]
   linarith
 let e:=zz z c r G
 let F:Fin k→Fin k→ℝ:=fun i j=>if i=j then 0 else
   ∑ a:A,∑ b:A,if ‖w i a-w j b‖≤2*r then 1 else 0
 let L:(Fin k→A→qC)→Fin k→Fin k→ℝ:=fun v i j=>if i=j then 0 else
   ∑ a:A,∑ b:A,xm σ (v i a) (v j b)
 have HB (i j:Fin k):e i j+e j i-(2*r/σ)*F i j≤L z i j-L w i j:=by
   by_cases hij:i=j
   · subst j
     simp [e,zz,F,L]
   · have H0:=x6a (z i) (z j) (c i) (c j) σ r hσ hσπ hr (hm i) (hm j)
       (i∈G ∧ j∈G) (fun H=>hsep i j H.1 H.2 hij)
     have HS:(∑ a:A,∑ b:A,x10 (z i) (z j) (c i) (c j) σ r a b)=L z i j-L w i j:=by
       simp [x10,L,w,hij,lad]
     rw [HS] at H0
     by_cases hg:i∈G ∧ j∈G
     · -- In the reverse orientation use the exact complementary angle.
       have Hrev:xj (c j-c i)=2*Real.pi-xj (c i-c j):=
         x7j (c i) (c j) (by linarith [hs i hg.1 j hg.2 hij])
       simpa [e,zz,hg.1,hg.2,hij,Ne.symm hij,F,w,Hrev] using H0
     · have hg' : ¬(j∈G ∧ i∈G):=fun H=>hg ⟨H.2,H.1⟩
       simp only [if_neg hg] at H0
       by_cases hi:i∈G
       · have hj:j∉G:=fun H=>hg ⟨hi,H⟩
         simpa [e,zz,hi,hj,F,w,hij] using H0
       · simpa [e,zz,hi,F,w,hij] using H0
 have H:=la3 (s:=univ) (fun i _=>la3 (s:=univ) (fun j _=>HB i j))
 simp only [lad,la5,← mul_sum] at H
 have Hswap:(∑ i:Fin k,∑ j:Fin k,e j i)=∑ i:Fin k,∑ j:Fin k,e i j:=sum_comm
 rw [Hswap] at H
 let n:ℝ:=Fintype.card A
 have hn:0<n:=by dsimp [n];exact_mod_cast Fintype.card_pos
 have hn2:0<n^2:=by positivity
 have HX:=la7 H hn2.le
 simp only [sub_div,add_div,mul_div_assoc] at HX
 have Hclose:=x3c hk w
 change 0≤D0 ∧ (∑ i:Fin k,∑ j:Fin k,F i j)/n^2≤16*D0 at Hclose
 have Hratio:2*r/σ=(2:ℝ)/10^6:=by dsimp [r,σ];field_simp [hh.ne']<;> ring
 have HD:=qzn z σ
 have HD0:=qzn w σ
 change D=(k:ℝ)/2*Real.log k+(∑ i:Fin k,∑ j:Fin k,L z i j)/(n^2*2) at HD
 change D0=(k:ℝ)/2*Real.log k+(∑ i:Fin k,∑ j:Fin k,L w i j)/(n^2*2) at HD0
 change 99/100*D0+(∑ i:Fin k,∑ j:Fin k,e i j)/n^2≤D
 have Hratio' : 2*(r/σ)=(2:ℝ)/10^6:=by
   calc
     _=2*r/σ:=by ring
     _=_:=Hratio
 rw [Hratio'] at HX
 have Hdiv (s:ℝ):s/(n^2*2)=(s/n^2)/2:=by ring
 rw [Hdiv] at HD HD0
 linarith only [HX,Hclose.1,Hclose.2,HD,HD0]
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
theorem x94 {A:Type*} [Fintype A] [DecidableEq A]
   (z:A→qC) (c t:qC) (σ r:ℝ) (hσ:0<σ) (hσπ:σ<Real.pi) (hr:0<r)
   (hc : ∑ a∈xq z c r,xp (z a-c)=0) :
   (∑ a:A,xm σ t (xt z c r a))-
     (if ‖t-c‖≤2*r then (2*r/σ)*((xq z c r).card:ℝ) else 0)
     ≤∑ a:A,xm σ t (z a):=by
 classical
 let S:=xq z c r
 let u:=zo z c r
 have Hc (a:A) (ha:a∈S):xt z c r a=c:=by simp [S,xt,ha]
 have Ho (a:A) (ha:a∈S):z a=c+(u a:qC):=by
   rw [x43 z c r a,Hc a ha]
 have He (a:A) (ha:a∉S):xt z c r a=z a:=by simp [S,xt,ha]
 have Hu : ∑ a∈S,u a=0:=by
   have H:=x12 z c r hc none
   rwa [x6z] at H
 have HC:(∑ a∈S,xm σ t (xt z c r a))=(S.card:ℝ)*xm σ t c:=by
   rw [la2 rfl fun a ha=>congrArg (xm σ t) (Hc a ha),la9,la4]
 have Hout:(∑ a∈univ \ S,xm σ t (xt z c r a))=
   ∑ a∈univ \ S,xm σ t (z a):=by
   exact la2 rfl fun a ha=>congrArg (xm σ t) (He a (mem_sdiff.mp ha).2)
 have HB:(S.card:ℝ)*xm σ t c-(if ‖t-c‖≤2*r then (2*r/σ)*(S.card:ℝ) else 0)
     ≤∑ a∈S,xm σ t (z a):=by
   by_cases hS:S.Nonempty
   · by_cases Hnear : ‖t-c‖≤2*r
     · rw [if_pos Hnear]
       have H (a:A) (ha:a∈S):xm σ t c-(2*r/σ)≤xm σ t (z a):=by
         have HH:=x4x σ r hσ hσπ t c 0 (u a) (by simpa using hr.le) (qze z c r hr.le a)
         rw [AddCircle.coe_zero,add_zero,← Ho a ha] at HH
         linarith only [HH]
       have HH:=la3 H
       simpa [la9,la4,mul_sub,mul_comm (2*r/σ)] using HH
     · rw [if_neg Hnear,sub_zero]
       have HH:=x1u ({()} : Finset Unit) S (by simp) hS
         (fun _=>0) u (by simp) Hu t c σ r hσ hσπ (lt_of_not_ge Hnear)
         (fun _ _=>by simpa using hr.le) (fun a _=>qze z c r hr.le a)
       simp only [card_singleton,Nat.cast_one,one_mul,sum_singleton,AddCircle.coe_zero,add_zero] at HH
       exact HH.trans_eq (la2 rfl fun a ha=>congrArg (xm σ t) (Ho a ha).symm)
   · have SS:S=∅:=not_nonempty_iff_eq_empty.mp hS
     simp [SS]
 have E1:=sum_sdiff (s₁:=S) (s₂:=univ) (f:=fun a=>xm σ t (xt z c r a)) (subset_univ S)
 have E2:=sum_sdiff (s₁:=S) (s₂:=univ) (f:=fun a=>xm σ t (z a)) (subset_univ S)
 rw [HC,Hout] at E1
 change _-(if ‖t-c‖≤2*r then (2*r/σ)*(S.card:ℝ) else 0)≤_
 linarith only [HB,E1,E2]
theorem xb8 {I:Type*} [Fintype I] [DecidableEq I]
   (c:I→qC) (t:qC) (h r:ℝ)
   (hsep : ∀ i j,i≠j→h/2<‖c i-c j‖) (hr:4*r≤h/2) :
   (univ.filter fun i=>‖t-c i‖≤2*r).card≤1:=by
 apply card_le_one.mpr
 intro i hi j hj
 by_contra H
 have H1:=norm_sub_le (c i-t) (c j-t)
 have HE:c i-t-(c j-t)=c i-c j:=by abel
 rw [HE,← neg_sub t (c i),norm_neg,← neg_sub t (c j),norm_neg] at H1
 linarith only [hsep i j H,H1,(mem_filter.mp hi).2,(mem_filter.mp hj).2,hr]
theorem x79 {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) (c:Fin k→qC) (i:Fin k) (t:qC) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   let r:=h/10^8
   (∀ i,∑ a∈xq (z i) (c i) r,xp (z i a-c i)=0) →
   (∀ i j,i≠j→h/2<‖c i-c j‖) →
   (∑ j:Fin k,if j=i then 0 else (∑ a:A,xm σ t (xt (z j) (c j) r a))/(Fintype.card A:ℝ))-
     2/10^6≤
   ∑ j:Fin k,if j=i then 0 else (∑ a:A,xm σ t (z j a))/(Fintype.card A:ℝ):=by
 classical
 intro h σ r hc hs
 have hh:0<h:=by dsimp [h];positivity
 have hσ:0<σ:=by dsimp [σ];positivity
 have hr:0<r:=by dsimp [r];positivity
 have hσπ:σ<Real.pi:=by
   have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
   have Hp:h≤Real.pi/2:=by
     dsimp [h]
     apply (div_le_iff₀ (show 0<(k:ℝ) by linarith)).mpr
     nlinarith only [la1 Hk Real.pi_pos.le]
   dsimp [σ]
   linarith [la6]
 let n:ℝ:=Fintype.card A
 have hn:0<n:=by dsimp [n];exact_mod_cast Fintype.card_pos
 have H (j:Fin k):(if j=i then 0 else (∑ a:A,xm σ t (xt (z j) (c j) r a))/n)-
     (if ‖t-c j‖≤2*r then 2*r/σ else 0)≤
     if j=i then 0 else (∑ a:A,xm σ t (z j a))/n:=by
   by_cases hj:j=i
   · rw [if_pos hj,if_pos hj,zero_sub]
     split_ifs<;> (try norm_num)<;> (try exact neg_nonpos.mpr (by positivity))<;> positivity
   · have HR:=la7 (x94 (z j) (c j) t σ r hσ hσπ hr (hc j)) hn.le
     simp only [if_neg hj,sub_div] at HR ⊢
     by_cases hnear : ‖t-c j‖≤2*r
     · simp only [if_pos hnear] at HR ⊢
       have Hcard:((xq (z j) (c j) r).card:ℝ)≤n:=by dsimp [n];exact_mod_cast card_le_univ _
       have HC:(2*r/σ)*((xq (z j) (c j) r).card:ℝ)/n≤2*r/σ:=by
         apply (div_le_iff₀ hn).mpr
         exact la0 Hcard (by positivity)
       linarith only [HR,HC]
     · simp only [if_neg hnear,zero_div] at HR ⊢
       exact HR
 have HH:=la3 (s:=univ) (fun j _=>H j)
 simp only [lad] at HH
 have Hcount:=xb8 c t h r hs (by dsimp [r];linarith)
 have Hcost:(∑ j:Fin k,if ‖t-c j‖≤2*r then 2*r/σ else 0)≤2/10^6:=by
   rw [← sum_filter,la9,la4]
   have Hn:((univ.filter fun j=>‖t-c j‖≤2*r).card:ℝ)≤1:=by exact_mod_cast Hcount
   have HE:2*r/σ=(2:ℝ)/10^6:=by dsimp [r,σ];field_simp [hh.ne']<;> ring
   rw [HE]
   linarith
 linarith only [HH,Hcost]
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def xx (h:ℝ) (t w:qC):ℝ:=
 if h/4<‖t-w‖ then h^2/‖t-w‖^2 else 0
theorem x1i {h:ℝ} (hh:0<h) (t w:qC) :
   0≤xx h t w ∧ xx h t w≤16:=by
 unfold xx
 split_ifs with H
 · have H0:0<‖t-w‖:=by linarith
   refine ⟨by positivity,?_⟩
   have Hsq:=pow_le_pow_left₀ (by positivity:0≤h) (show h≤4*‖t-w‖ by linarith) 2
   exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [Hsq])
 · norm_num
theorem x78 {k:ℕ} [NeZero k] (hk:4≤k) (c:Fin k→qC) (t:qC) :
   let h:=2*Real.pi/(k:ℝ)
   (∀ i j:Fin k,i≠j→h/2<‖c i-c j‖) →
   (∑ j:Fin k,xx h t (c j))≤1792:=by
 classical
 intro h hs
 have hh:0<h:=by dsimp [h];positivity
 let N:=2*k
 have hN:0<N:=by dsimp [N];omega
 letI:NeZero N:=⟨hN.ne'⟩
 have hwidth:x5.qz8 N=h/2:=by dsimp [x5.qz8,N,h];push_cast;ring
 obtain ⟨l,hl⟩:=x5.x8j hN (xr t)
 choose cell hc using fun j=>x5.x8j hN (xr (c j))
 have hinj:Function.Injective cell:=by
   intro i j H
   by_contra hne
   have Hdist:=x1.x22 (xj (c i)) (x5.qzb N (cell i)) (xj (c j))
   have Hi:=(x1.x21 _ _).trans (hc i)
   have Hj:=(x1.x21 _ _).trans (hc j)
   rw [x1.x1v (xj (c j)),← H] at Hj
   rw [qzg] at Hdist
   linarith only [Hdist,Hi,Hj,hs i j hne,hwidth]
 let g:Fin N→ℝ:=fun q=>x5.x1a N (q-l).val
 have HG (j:Fin k):xx h t (c j)≤256*g (cell j):=by
   have HE:l+(cell j-l)=cell j:=by abel
   have H:=x5.xae hN l (cell j-l) (xj t) (xj (c j)) (h/16)
     (by positivity) (by rw [hwidth];linarith) hl (by rw [HE];exact hc j)
   rw [qzg,show 4*(h/16)=h/4 by ring] at H
   unfold xx
   dsimp [g]
   by_cases Hf:h/4<‖t-c j‖
   · simp only [if_pos Hf] at H ⊢
     have E:h^2/‖t-c j‖^2=256*((h/16)^2/‖t-c j‖^2):=by ring
     rw [E]
     exact la0 H (by norm_num)
   · simp only [if_neg Hf]
     exact mul_nonneg (by norm_num) (x5.x35 N (cell j-l).val)
 have HH:=la3 (s:=univ) (fun j _=>HG j)
 rw [← mul_sum,x5.x52 univ cell g] at HH
 have Hcell (q:Fin N):((univ.filter fun i=>cell i=q).card:ℝ)≤1:=by
   have H:(univ.filter fun i=>cell i=q).card≤1:=by
     apply card_le_one.mpr
     intro i hi j hj
     exact hinj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
   exact_mod_cast H
 have HF:(∑ q:Fin N,((univ.filter fun i=>cell i=q).card:ℝ)*g q)≤∑ q:Fin N,g q:=by
   apply la3
   intro q hq
   have H:=la1 (Hcell q) (x5.x35 N (q-l).val)
   simpa [g] using H
 let e:Equiv.Perm (Fin N):=⟨fun q=>q-l,fun q=>q+l,by intro q;simp,by intro q;simp⟩
 have Hsum:=Equiv.sum_comp e (fun q=>x5.x1a N q.val)
 change (∑ q:Fin N,g q)=_ at Hsum
 rw [Hsum] at HF
 have H7:=x5.xbj N hN
 linarith only [HH,HF,H7]
theorem x72 {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) (c:Fin k→qC) (t:qC) :
   let h:=2*Real.pi/(k:ℝ)
   let r:=h/10^8
   (∀ i j:Fin k,i≠j→h/2<‖c i-c j‖) →
   (∑ j:Fin k,∑ a:A,xx h t (xt (z j) (c j) r a))/(Fintype.card A:ℝ)
   ≤1792+16*(∑ j:Fin k,(1 - z2 (z j) (c j) r)):=by
 classical
 intro h r hs
 let n:ℝ:=Fintype.card A
 have hn:0<n:=by dsimp [n];exact_mod_cast Fintype.card_pos
 have hh:0<h:=by dsimp [h];positivity
 have H (j:Fin k):(∑ a:A,xx h t (xt (z j) (c j) r a))/n≤
     xx h t (c j)+16*(1 - z2 (z j) (c j) r):=by
   let S:=xq (z j) (c j) r
   let W:=xx h t (c j)
   have E (a:A):xx h t (xt (z j) (c j) r a)≤W+(if a∈S then 0 else 16):=by
     by_cases ha:a∈S
     · simp [W,S,xt,ha]
     · simp only [if_neg ha]
       exact ((x1i hh _ _).2).trans (by have:=(x1i hh t (c j)).1;dsimp [W];linarith)
   have HE:=la3 (s:=univ) (fun a _=>E a)
   simp only [la5,la9,la4,card_univ] at HE
   have Ecost:(∑ a:A,if a∈S then (0:ℝ) else 16)=16*(n-(S.card:ℝ)):=by
     have E0 (a:A):(if a∈S then (0:ℝ) else 16)=16*(1-(if a∈S then 1 else 0)):=by split_ifs<;> norm_num
     simp_rw [E0,← mul_sum,lad,la9,la4,card_univ,mul_one]
     rw [← sum_filter,la9,la4,mul_one,show (univ.filter fun a=>a∈S)=S by ext a;simp]
   rw [Ecost] at HE
   apply (div_le_iff₀ hn).mpr
   change _≤(W+16*(1-(S.card:ℝ)/n))*n
   have EE:(W+16*(1-(S.card:ℝ)/n))*n=n*W+16*(n-(S.card:ℝ)):=by field_simp [hn.ne']<;> ring
   rw [EE]
   exact HE
 have HH:=la3 (s:=univ) (fun j _=>H j)
 rw [← sum_div,la5,← mul_sum] at HH
 linarith only [HH,x78 hk c t hs]
end x3
end
section
namespace x2
open Real Set
theorem x8r {σ T t:ℝ} (hσ:0<σ) (hσT:σ≤T)
   (hT:T≤Real.pi) (ht:0≤t) (htT:t≤T) :
   -Real.log T≤z8 σ t:=by
 let s:=zg σ t
 have hs:s=max σ t:=by
   unfold s zg
   rw [min_eq_right (by linarith [la6])]
 have hs0:0< s:=by rw [hs];exact hσ.trans_le (le_max_left _ _)
 have hsT:s≤T:=by rw [hs];exact max_le hσT htT
 have hts:t≤ s:=by rw [hs]; exact le_max_right _ _
 have hsπ:s≤Real.pi:=hsT.trans hT
 have Hsin:=qzd ⟨hs0,by linarith [la6]⟩
 have Hcos:=Real.cos_nonneg_of_mem_Icc (show s/2∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [la6],by linarith⟩)
 have H1:ell1 s≤0:=by unfold ell1;exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Hcos) (by positivity)
 have Hprod:=mul_nonneg_of_nonpos_of_nonpos H1 (sub_nonpos.mpr hts)
 have H2:2*Real.sin (s/2)≤T:=by linarith [Real.sin_le (show 0≤ s/2 by positivity)]
 have Hlog:=Real.log_le_log (show 0<2*Real.sin (s/2) by positivity) H2
 unfold z8
 change _≤ell s+ell1 s*(t-s)
 unfold ell
 linarith only [Hprod,Hlog]
theorem xb9 {h R σ d0 d:ℝ} (hh:0<h) (hπ:h≤Real.pi/2)
   (hr:h/(2*10^6)≤R) (hσ:σ=h/100)
   (hd0:0≤d0) (hd0' : d0≤h/4) (hd:0<d) (hdπ:d≤Real.pi) :
   ell d-z8 σ d0≤20+Real.log (max 1 (R/d)):=by
 have hR:0<R:=(by positivity:0<h/(2*10^6)).trans_le hr
 have HC:=x8r (σ:=σ) (T:=h/4) (by rw [hσ];positivity) (by rw [hσ];linarith)
   (by linarith [la6]) hd0 hd0'
 have Hsin:=x2u hd.le hdπ
 have HChord:ell d≤-Real.log (2*d/Real.pi):=by
   unfold ell
   apply neg_le_neg
   apply Real.log_le_log (by positivity)
   rw [show 2*d/Real.pi=2*(d/Real.pi) by ring]
   exact la0 Hsin (by norm_num)
 have HπR:Real.pi*h/(8*R)≤(2:ℝ)^20:=by
   apply (div_le_iff₀ (show 0<8*R by positivity)).mpr
   have H:=la1 Real.pi_lt_d2.le hh.le
   have Hhr:h≤R*(2*10^6):=(div_le_iff₀ (by norm_num:(0:ℝ)<2*10^6)).mp hr
   norm_num at Hhr ⊢
   linarith only [H,Hhr,hR.le]
 have Hlog:=Real.log_le_log (by positivity:0<Real.pi*h/(8*R)) HπR
 rw [Real.log_pow] at Hlog
 norm_num at Hlog
 have Hlog2:Real.log 2<1:=by linarith [Real.log_two_lt_d9]
 have HlogR:=Real.log_le_log (by positivity:0<R/d) (le_max_right (1:ℝ) (R/d))
 have HE : -Real.log (2*d/Real.pi)+Real.log (h/4)=Real.log (Real.pi*h/(8*R))+Real.log (R/d):=by
   rw [Real.log_div (by positivity:(2*d:ℝ)≠0) Real.pi_ne_zero,
       Real.log_mul (by norm_num:(2:ℝ)≠0) hd.ne',
       Real.log_div hh.ne' (by norm_num:(4:ℝ)≠0),
       Real.log_div (by positivity:(Real.pi*h:ℝ)≠0) (by positivity:(8*R:ℝ)≠0),
       Real.log_mul Real.pi_ne_zero hh.ne',Real.log_mul (by norm_num:(8:ℝ)≠0) hR.ne',
       Real.log_div hR.ne' hd.ne']
   rw [show (4:ℝ)=2^2 by norm_num,show (8:ℝ)=2^3 by norm_num,Real.log_pow,Real.log_pow]
   norm_num
   ring
 linarith only [HC,HChord,Hlog,Hlog2,HlogR,HE]
end x2
namespace x5
open Finset
open scoped BigOperators
theorem x8n {I:Type*} [DecidableEq I] (refs:Finset I) (p:I→ℝ)
   (N:ℕ) (δ θ h R b w:ℝ) (u:I) (hu:u∈refs)
   (hN:4≤N) (hδ:0<δ) (hs:2*(N:ℝ)*δ≤Real.pi)
   (hR:R=δ*(N:ℝ)) (hcard:2*refs.card≤N)
   (hh:0<h) (hπ:h≤Real.pi/2) (hR' : h/(2*10^6)≤R) (hnear:x1.cd b w≤h/4) :
   (∑ j∈x1f refs p N δ θ,
     (x2.ell (x1.cd (θ+δ*(j:ℝ)) (p u))-x2.z8 (h/100) (x1.cd b w)))≤
       100*((x1f refs p N δ θ).card:ℝ):=by
 classical
 let S:=x1f refs p N δ θ
 have H (j:ℤ) (hj:j∈S) :
     x2.ell (x1.cd (θ+δ*(j:ℝ)) (p u))-x2.z8 (h/100) (x1.cd b w)≤
     20+Real.log (max 1 (R/x1.cd (θ+δ*(j:ℝ)) (p u))):=by
   have Hd:=(x2i refs p N δ θ j hj u hu).1
   exact x2.xb9 hh hπ hR' rfl (x1.xez _ _) hnear
     (lt_trans (by positivity) Hd) (x1.x63 _ _)
 have Hsum:=la3 H
 simp only [la5,la9,la4] at Hsum
 have HT:=x7f refs p N δ θ R hN hδ hs hR hcard u hu
 change (∑ j∈S,Real.log (max 1 (R/x1.cd (θ+δ*(j:ℝ)) (p u))))≤_ at HT
 have hn:0≤(S.card:ℝ):=by positivity
 linarith only [Hsum,HT,hn]
end x5
end
section
namespace x2
open Real Set
theorem x8a (d t:ℝ) (hd:0<d) (ht:d≤t) (ht' : t≤2*Real.pi-d) :
   |ell1 t|≤2/d:=by
 have ht0:t∈Ioo 0 (2*Real.pi):=⟨by linarith,by linarith⟩
 have hs:=qzd ht0
 have Hsin:d/Real.pi≤Real.sin (t/2):=by
   rcases le_total t Real.pi with H|H
   · exact (la7 ht Real.pi_pos.le).trans (x2u ht0.1.le H)
   · have HH:=x2u (show 0≤2*Real.pi-t by linarith [ht0.2]) (by linarith)
     rw [show (2*Real.pi-t)/2=Real.pi-t/2 by ring,Real.sin_pi_sub] at HH
     exact (la7 (by linarith [ht']) Real.pi_pos.le).trans HH
 unfold ell1
 rw [abs_div,abs_neg,abs_of_pos (show 0<2*Real.sin (t/2) by positivity)]
 apply (div_le_iff₀ (show 0<2*Real.sin (t/2) by positivity)).mpr
 have H:=(div_le_iff₀ la6).mp Hsin
 have H':=la1 Real.pi_lt_d2.le hs.le
 have HT:(1:ℝ)≤2/d*(2*Real.sin (t/2)):=by
   rw [show 2/d*(2*Real.sin (t/2))=4*Real.sin (t/2)/d by ring]
   apply (le_div_iff₀ hd).mpr
   linarith only [H,H',hs.le]
 exact (Real.abs_cos_le_one _).trans HT
end x2
namespace x3
open Finset
open scoped BigOperators
theorem x7r (b p:qC) (σ ρ ε u v:ℝ)
   (hσ:0<σ) (hσπ:σ<Real.pi) (hρ:0<ρ)
   (hd:4*ρ<‖b-p‖) (hclip:σ≤‖b-p‖) (hεu : |ε+u-v|≤2*ρ) :
   x2.ell ‖(b+((ε+u):qC))-(p+(v:qC))‖-
     xm σ b p
     ≤x2.ell1 (xj (b-p))*(ε+u-v)+20*ρ^2/‖b-p‖^2:=by
 let d:=‖b-p‖
 let t:=xj (b-p)
 have ht:=xr (b-p)
 have hc:(t:qC)=b-p:=xw _
 have HE:=zj b p t ⟨ht.1,ht.2.le⟩ hc
 have hdt:d≤t:=by change ‖b-p‖≤t;rw [HE];exact min_le_left _ _
 have htd:t≤2*Real.pi-d:=by
   have H:d≤2*Real.pi-t:=by change ‖b-p‖≤2*Real.pi-t;rw [HE];exact min_le_right _ _
   linarith
 have hshift:=abs_le.mp hεu
 have Hmem:t+ε+u-v∈Set.Icc (0:ℝ) (2*Real.pi):=⟨by linarith,by linarith⟩
 have Hco:((t+ε+u-v:ℝ):qC)=(b+((ε+u):qC))-(p+(v:qC)):=by
   rw [AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_add,hc]
   abel
 rw [xbz _ _ _ Hmem Hco,qzz σ hσπ.le b p t ⟨ht.1,ht.2.le⟩ hc,
     x2.x97 (show t∈Set.Icc σ (2*Real.pi-σ) from ⟨hclip.trans hdt,by linarith⟩)]
 have H:=x2.x51 ρ d t (ε+u-v) hρ hd.le hdt htd hεu
 rw [show t+ε+u-v=t+(ε+u-v) by ring]
 linarith only [H]
theorem x8c {U V:Type*} (S:Finset U) (T:Finset V)
   (u:U→ℝ) (v:V→ℝ) (b p:qC) (σ ρ ε:ℝ)
   (hσ:0<σ) (hσπ:σ<Real.pi) (hρ:0<ρ)
   (hd:4*ρ<‖b-p‖) (hclip:σ≤‖b-p‖)
   (hu : ∑ i∈S,u i=0) (hv : ∑ j∈T,v j=0)
   (hshift : ∀ i∈S,∀ j∈T,|ε+u i-v j|≤2*ρ) :
   (∑ i∈S,∑ j∈T,
     (x2.ell ‖(b+((ε+u i):qC))-(p+(v j:qC))‖-xm σ b p))
     ≤((S.card:ℝ)*(T.card:ℝ))*(2*|ε|/‖b-p‖+20*ρ^2/‖b-p‖^2):=by
 classical
 let d:=‖b-p‖
 let t:=xj (b-p)
 have hdt:=xr (b-p)
 have H0:=zj b p t ⟨hdt.1,hdt.2.le⟩ (xw _)
 have hd0:0<d:=by dsimp [d];linarith
 have Hdt:d≤t:=by change ‖b-p‖≤t;rw [H0];exact min_le_left _ _
 have Htd:t≤2*Real.pi-d:=by
   have H:d≤2*Real.pi-t:=by change ‖b-p‖≤2*Real.pi-t;rw [H0];exact min_le_right _ _
   linarith
 have Hder:=x2.x8a d t hd0 Hdt Htd
 have HH:=la3 (s:=S) (fun i hi=>la3 (s:=T) (fun j hj=>
   x7r b p σ ρ ε (u i) (v j) hσ hσπ hρ hd hclip (hshift i hi j hj)))
 have HE:(∑ i∈S,∑ j∈T,(x2.ell1 t*(ε+u i-v j)+20*ρ^2/d^2))=
     ((S.card:ℝ)*(T.card:ℝ))*(x2.ell1 t*ε+20*ρ^2/d^2):=by
   simp only [mul_add,mul_sub,la5,lad,← mul_sum,la9,la4,hu,hv,mul_zero,sub_zero]
   ring
 change _≤∑ i∈S,∑ j∈T,(x2.ell1 t*(ε+u i-v j)+20*ρ^2/d^2) at HH
 rw [HE] at HH
 refine HH.trans (la0 (add_le_add_left ?_ _) (by positivity))
 calc
   x2.ell1 t*ε≤|x2.ell1 t*ε|:=le_abs_self _
   _=|x2.ell1 t| * |ε|:=abs_mul _ _
   _≤(2/d)* |ε|:=la1 Hder (abs_nonneg _)
   _=2*|ε|/d:=by ring
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def zl (b:qC) (θ δ:ℝ) (s:ℤ):qC:=
 ((θ+δ*(s:ℝ):ℝ):qC)
theorem xb3 (b:qC) (θ δ:ℝ) (s:ℤ) :
   zl b θ δ s=b+(((θ-xj b)+δ*(s:ℝ):ℝ):qC):=by
 unfold zl
 calc
   _=((xj b+((θ-xj b)+δ*(s:ℝ)):ℝ):qC):=by congr 1;ring
   _=_:=by rw [AddCircle.coe_add,xw]
theorem x3x {I:Type*} [DecidableEq I] (refs:Finset I) (p:I→ℝ)
   (N:ℕ) (δ θ R:ℝ) (hδ:0<δ) (hR:R=δ*(N:ℝ)) (s:ℤ)
   (hs:s∈x5.x1f refs p N δ θ) :
   |δ*(s:ℝ)|≤R:=by
 rw [abs_mul,abs_of_pos hδ,hR]
 exact la0 (x5.x2l N s (mem_sdiff.mp hs).1) hδ.le
theorem x83 {I A:Type*} [DecidableEq I] [Fintype A] [DecidableEq A]
   (refs:Finset I) (p:I→ℝ) (N:ℕ) (δ θ h R:ℝ) (b:qC)
   (z:A→qC) (c:qC) (key:Option A)
   (hN:4≤N) (hδ:0<δ) (hs:2*(N:ℝ)*δ≤Real.pi) (hR:R=δ*(N:ℝ))
   (hcard:2*refs.card≤N) (hh:0<h) (hπ:h≤Real.pi/2)
   (hRlo:h/(2*10^6)≤R) (hRhi:R≤h/10^6) (hδhi:δ≤h/10^6)
   (hθ : |θ-xj b|≤δ)
   (href : ∀ a:A,∃ i∈refs,p i=xj (z a))
   (hm : ∑ a∈xq z c (h/10^8),xp (z a-c)=0) :
   let S:=x5.x1f refs p N δ θ
   let T:=x3p z c (h/10^8) key
   let x:=zm z c key
   let ρ:=2*h/10^6
   (∑ s∈S,∑ a∈T,(x2.ell ‖zl b θ δ s-z a‖-xm (h/100) b x))≤
     ((S.card:ℝ)*(T.card:ℝ))*
       (if ‖b-x‖≤h/4 then 100 else 8*δ/h+20*ρ^2/‖b-x‖^2):=by
 classical
 intro S T x ρ
 have hσ:0<h/100:=by positivity
 have hσπ:h/100<Real.pi:=by linarith [la6]
 have hρ:0<ρ:=by dsimp [ρ];positivity
 have hr:0<h/10^8:=by positivity
 by_cases Hnear : ‖b-x‖≤h/4
 · rw [if_pos Hnear,sum_comm]
   have H (a:A) (ha:a∈T) :
       (∑ s∈S,(x2.ell ‖zl b θ δ s-z a‖-xm (h/100) b x))≤100*(S.card:ℝ):=by
     obtain ⟨i,hi,Hp⟩:=href a
     have Hnear' : x1.cd (xj b) (xj x)≤h/4:=by rwa [qzg]
     have HH:=x5.x8n refs p N δ θ h R (xj b) (xj x) i hi hN hδ hs hR hcard hh hπ hRlo Hnear'
     have Hmove (s:ℤ) :
         x1.cd (θ+δ*(s:ℝ)) (p i)=‖zl b θ δ s-z a‖:=by
       rw [Hp]
       unfold x1.cd zl
       rw [AddCircle.coe_sub,xw]
     simp_rw [Hmove,qzg] at HH
     exact HH
   have Hsum:=la3 H
   simpa [la9,la4,mul_assoc,mul_comm,mul_left_comm] using Hsum
 · rw [if_neg Hnear]
   have Hfar:h/4<‖b-x‖:=lt_of_not_ge Hnear
   have Hshift (s:ℤ) (hs0:s∈S) (a:A) :
       |(θ-xj b)+δ*(s:ℝ)-zo z c (h/10^8) a|≤2*ρ:=by
     have H1:=x3x refs p N δ θ R hδ hR s hs0
     have H2:=qze z c (h/10^8) hr.le a
     have H3:=abs_sub ((θ-xj b)+δ*(s:ℝ)) (zo z c (h/10^8) a)
     have H4:=abs_add_le (θ-xj b) (δ*(s:ℝ))
     dsimp [ρ]
     linarith only [H1,H2,H3,H4,hθ,hRhi,hδhi,hh]
   have Hu : ∑ s∈S,δ*(s:ℝ)=0:=by rw [← mul_sum,x5.x50 refs p N δ θ,mul_zero]
   have Hv : ∑ a∈T,zo z c (h/10^8) a=0:=
     x12 z c (h/10^8) hm key
   have HB:=x8c S T (fun s=>δ*(s:ℝ)) (zo z c (h/10^8)) b x (h/100) ρ
     (θ-xj b) hσ hσπ hρ (by dsimp [ρ];linarith) (by linarith) Hu Hv
     (fun s hs0 a _=>Hshift s hs0 a)
   have E (s:ℤ) (a:A) (ha:a∈T) :
       x2.ell ‖(b+((((θ-xj b)+δ*(s:ℝ)):ℝ):qC))-(x+(zo z c (h/10^8) a:qC))‖ =
       x2.ell ‖zl b θ δ s-z a‖:=by
     rw [← xb3 b θ δ s,← x2o z c (h/10^8) key a ha]
   have HBB:(∑ s∈S,∑ a∈T,(x2.ell ‖(b+((((θ-xj b)+δ*(s:ℝ)):ℝ):qC))-(x+(zo z c (h/10^8) a:qC))‖-xm (h/100) b x))=
       ∑ s∈S,∑ a∈T,(x2.ell ‖zl b θ δ s-z a‖-xm (h/100) b x):=
     la2 rfl fun s _=>la2 rfl fun a ha=>congrArg (fun y=>y-xm (h/100) b x) (E s a ha)
   simp only [AddCircle.coe_add] at HBB
   rw [HBB] at HB
   refine HB.trans (la0 (add_le_add_left ?_ _) (by positivity))
   have Hd:0<‖b-x‖:=by linarith
   have Hdiv:=la7 (la0 hθ (by norm_num:(0:ℝ)≤2)) Hd.le
   refine Hdiv.trans ?_
   apply (div_le_div_iff₀ Hd hh).mpr
   have HH:=la0 (show h≤4*‖b-x‖ by linarith) hδ.le
   linarith only [HH]
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def qz7 (h δ:ℝ) (b x:qC):ℝ:=
 if ‖b-x‖≤h/4 then 100 else 8*δ/h+20*(2*h/10^6)^2/‖b-x‖^2
theorem x9k {I A:Type*} [DecidableEq I] [Fintype A] [DecidableEq A]
   (refs:Finset I) (p:I→ℝ) (N:ℕ) (δ θ h R:ℝ) (b:qC)
   (z:A→qC) (c:qC)
   (hN:4≤N) (hδ:0<δ) (hs:2*(N:ℝ)*δ≤Real.pi) (hR:R=δ*(N:ℝ))
   (hcard:2*refs.card≤N) (hh:0<h) (hπ:h≤Real.pi/2)
   (hRlo:h/(2*10^6)≤R) (hRhi:R≤h/10^6) (hδhi:δ≤h/10^6)
   (hθ : |θ-xj b|≤δ)
   (href : ∀ a:A,∃ i∈refs,p i=xj (z a))
   (hm : ∑ a∈xq z c (h/10^8),xp (z a-c)=0) :
   let S:=x5.x1f refs p N δ θ
   let r:=h/10^8
   (∑ s∈S,∑ a:A,(x2.ell ‖zl b θ δ s-z a‖-xm (h/100) b (xt z c r a)))≤
     (S.card:ℝ)*(∑ a:A,qz7 h δ b (xt z c r a)):=by
 classical
 intro S r
 let T:=x3p z c r
 let B:=x2h z c r
 let F:ℤ→A→ℝ:=fun s a=>x2.ell ‖zl b θ δ s-z a‖-xm (h/100) b (xt z c r a)
 let L:A→ℝ:=fun a=>qz7 h δ b (xt z c r a)
 have H (key:Option A):(∑ s∈S,∑ a∈T key,F s a)≤
     (S.card:ℝ)*(∑ a∈T key,L a):=by
   have H0:=x83 refs p N δ θ h R b z c key hN hδ hs hR hcard hh hπ hRlo hRhi hδhi hθ href hm
   let x:=zm z c key
   have E (a:A) (ha:a∈T key):xt z c r a=x:=by
     rw [x1e,(mem_filter.mp ha).2]
   have H1:(∑ s∈S,∑ a∈T key,F s a)=
       ∑ s∈S,∑ a∈T key,(x2.ell ‖zl b θ δ s-z a‖-xm (h/100) b x):=by
     exact la2 rfl fun s _=>la2 rfl fun a ha=>by simp [F,E a ha]
   have H2:(∑ a∈T key,L a)=((T key).card:ℝ)*qz7 h δ b x:=by
     have EE:(∑ a∈T key,L a)=∑ a∈T key,qz7 h δ b x:=
       la2 rfl fun a ha=>by simp [L,E a ha]
     rw [EE,la9,la4]
   rw [H1,H2]
   unfold qz7
   simpa [S,T,x,r,mul_assoc] using H0
 have Hsum:=la3 (s:=univ) (fun key _=>H key)
 rw [← mul_sum,sum_comm] at Hsum
 have E (s:ℤ):(∑ key:Option A,∑ a∈T key,F s a)=∑ a:A,F s a:=
   (xc.xc0 univ B (F s)).symm
 have E2:(∑ key:Option A,∑ a∈T key,L a)=∑ a:A,L a:=(xc.xc0 univ B L).symm
 simp_rw [E,E2] at Hsum
 exact Hsum
theorem x6d (h δ:ℝ) (b x:qC) (hh:0<h) (hδ:0≤δ) :
   qz7 h δ b x≤
     100*(if ‖b-x‖≤h/4 then 1 else 0)+8*δ/h+(80/10^12)*xx h b x:=by
 unfold qz7 xx
 by_cases Hnear : ‖b-x‖≤h/4
 · rw [if_pos Hnear,if_pos Hnear,if_neg (not_lt.mpr Hnear)]
   have H:0≤8*δ/h:=by positivity
   linarith
 · have Hfar:=lt_of_not_ge Hnear
   rw [if_neg Hnear,if_neg Hnear,if_pos Hfar]
   ring_nf
   <;> norm_num
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def z6 {k:ℕ} {A:Type*} [Fintype A]
   (w:Fin k→A→qC) (σ:ℝ) (i:Fin k) (t:qC):ℝ:=
 ∑ j∈univ.erase i,(∑ a:A,xm σ t (w j a))/(Fintype.card A:ℝ)
noncomputable def z1 {k:ℕ} {A:Type*} [Fintype A]
   (w:Fin k→A→qC) (σ:ℝ):ℝ:=
 (∑ x:Fin k→A,x4.xn σ (fun j=>xj (w j (x j))))/(Fintype.card (Fin k→A):ℝ)
noncomputable def zd {k:ℕ} {A:Type*} [Fintype A]
   (w:Fin k→A→qC) (σ:ℝ) (i j:Fin k):ℝ:=
 if i=j then 0 else (∑ a:A,∑ b:A,xm σ (w i a) (w j b))/(Fintype.card A:ℝ)^2
theorem x85 (σ:ℝ) (x y:qC):xm σ x y=xm σ y x:=by
 unfold xm
 rw [← neg_sub x y,norm_neg]
theorem x7a {k:ℕ} {A:Type*} [Fintype A] (w:Fin k→A→qC) (σ:ℝ) (i j:Fin k) :
   zd w σ i j=zd w σ j i:=by
 classical
 by_cases h:i=j
 · subst j;rfl
 · simp only [zd,if_neg h,if_neg (Ne.symm h)]
   congr 1
   rw [sum_comm]
   exact la2 rfl fun a _=>la2 rfl fun b _=>x85 σ _ _
theorem x5a {k:ℕ} {A:Type*} [Fintype A] [Nonempty A] (w:Fin k→A→qC) (σ:ℝ) :
   z1 w σ=(k:ℝ)/2*Real.log k+x5.qzt univ (zd w σ):=by
 rw [z1,qzn]
 unfold x5.qzt zd
 have E (i j:Fin k):(if i=j then (0:ℝ) else ∑ a:A,∑ b:A,xm σ (w i a) (w j b))/(Fintype.card A:ℝ)^2=
     if i=j then 0 else (∑ a:A,∑ b:A,xm σ (w i a) (w j b))/(Fintype.card A:ℝ)^2:=by
   split_ifs<;> simp
 rw [show (∑ i:Fin k,∑ j:Fin k,if i=j then 0 else ∑ a:A,∑ b:A,xm σ (w i a) (w j b))/((Fintype.card A:ℝ)^2*2)=
     ((∑ i:Fin k,∑ j:Fin k,if i=j then 0 else ∑ a:A,∑ b:A,xm σ (w i a) (w j b))/(Fintype.card A:ℝ)^2)/2 by ring]
 simp only [sum_div,E]
theorem x2t {k:ℕ} {A:Type*} [Fintype A] [Nonempty A]
   (w:Fin k→A→qC) (σ:ℝ) (i:Fin k) (t:qC) :
   z1 (Function.update w i (fun _=>t)) σ=
     (k:ℝ)/2*Real.log k+x5.qzt (univ.erase i) (zd w σ)+z6 w σ i t:=by
 classical
 let S:=(univ:Finset (Fin k)).erase i
 let v:=Function.update w i (fun _=>t)
 have hn:0<(Fintype.card A:ℝ):=by exact_mod_cast Fintype.card_pos
 have Hset:insert i S=univ:=insert_erase (mem_univ i)
 have HI:=x5.x1r S (zd v σ) (by intro j;simp [zd]) (x7a v σ) i (by simp [S])
 rw [Hset] at HI
 change z1 v σ=_
 rw [x5a,HI]
 have E:x5.qzt S (zd v σ)=x5.qzt S (zd w σ):=by
   unfold x5.qzt
   apply congrArg (fun q:ℝ=>q/2)
   apply la2 rfl
   intro a ha
   apply la2 rfl
   intro b hb
   have H1:v a=w a:=laa (mem_erase.mp ha).1 _ _
   have H2:v b=w b:=laa (mem_erase.mp hb).1 _ _
   simp [zd,H1,H2]
 have F:(∑ j∈S,zd v σ i j)=z6 w σ i t:=by
   unfold z6
   apply la2 rfl
   intro j hj
   have hji:=(mem_erase.mp hj).1
   have H1:v i=(fun _=>t):=by simp [v]
   have H2:v j=w j:=laa hji _ _
   simp only [zd,if_neg (Ne.symm hji),H1,H2,la9,card_univ,la4]
   field_simp [hn.ne']
   <;> ring
 rw [E,F]
 ring
theorem x5l {k:ℕ} {A:Type*} [Fintype A] [Nonempty A]
   (w:Fin k→A→qC) (σ:ℝ) (i:Fin k) :
   z1 w σ=
     (k:ℝ)/2*Real.log k+x5.qzt (univ.erase i) (zd w σ)+
       (∑ a:A,z6 w σ i (w i a))/(Fintype.card A:ℝ):=by
 classical
 let S:=(univ:Finset (Fin k)).erase i
 have Hset:insert i S=univ:=insert_erase (mem_univ i)
 have HI:=x5.x1r S (zd w σ)
   (by intro j;simp [zd]) (x7a w σ) i (by simp [S])
 rw [Hset] at HI
 have E:(∑ j∈S,zd w σ i j)=(∑ a:A,z6 w σ i (w i a))/(Fintype.card A:ℝ):=by
   unfold z6
   rw [sum_comm,sum_div]
   apply la2 rfl
   intro j hj
   simp only [zd,if_neg (Ne.symm (mem_erase.mp hj).1),← sum_div,div_div]
   ring
 rw [x5a,HI,E]
 ring
theorem x64 {k:ℕ} {A:Type*} [Fintype A] [Nonempty A]
   (w:Fin k→A→qC) (σ:ℝ) (i:Fin k) :
   ∃ b:A,z1 (Function.update w i (fun _=>w i b)) σ≤z1 w σ:=by
 classical
 obtain ⟨b,hb,hbmin⟩:=Finset.exists_min_image (univ:Finset A) (fun a=>z6 w σ i (w i a)) univ_nonempty
 have H:=la3 (s:=univ) (fun a ha=>hbmin a ha)
 simp only [la9,card_univ,la4] at H
 have hn:0<(Fintype.card A:ℝ):=by exact_mod_cast Fintype.card_pos
 have H':z6 w σ i (w i b)≤(∑ a:A,z6 w σ i (w i a))/(Fintype.card A:ℝ):=(le_div_iff₀ hn).mpr (by rw [mul_comm];exact H)
 exact ⟨b,by rw [x2t,x5l w σ i];linarith only [H']⟩
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
theorem x5g {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A]
   (hk:4≤k) (w:Fin k→A→qC) (i:Fin k) (t:qC) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   (∑ j∈univ.erase i,(∑ a:A,if ‖t-w j a‖≤h/4 then (1:ℝ) else 0))/(Fintype.card A:ℝ)
     ≤16*z1 (Function.update w i (fun _=>t)) σ:=by
 classical
 intro h σ
 let v:=Function.update w i (fun _=>t)
 have hh:0<h:=by dsimp [h];positivity
 have H (x:Fin k→A) :
     (∑ j∈univ.erase i,if ‖t-w j (x j)‖≤h/4 then (1:ℝ) else 0)
     ≤16*x4.xn σ (fun j=>xj (v j (x j))):=by
   have HB:=x4.z3 hk (fun j=>xj (v j (x j)))
     (fun j=>⟨(xr _).1,(xr _).2.le⟩)
   let F:Fin k→Fin k→ℝ:=fun a b=>if a≠b ∧ ‖v a (x a)-v b (x b)‖≤Real.pi/(k:ℝ) then 1 else 0
   simp_rw [qzg] at HB
   have H0:(∑ j∈univ.erase i,if ‖t-w j (x j)‖≤h/4 then (1:ℝ) else 0)≤∑ j:Fin k,F i j:=by
     rw [← sum_erase_add _ _ (mem_univ i),show F i i=0 by simp [F],add_zero]
     apply la3
     intro j hj
     have hji:=(mem_erase.mp hj).1
     have Vi:v i=(fun _=>t):=by simp [v]
     have Vj:v j=w j:=laa hji _ _
     simp only [F,Vi,Vj,Ne.symm hji,true_and]
     by_cases Hnear : ‖t-w j (x j)‖≤h/4
     · have Hh:h/4≤Real.pi/(k:ℝ):=by
         have E:h/2=Real.pi/(k:ℝ):=by dsimp [h];ring
         rw [← E]
         linarith
       simp [Hnear,Hnear.trans Hh,Ne.symm hji]
     · simp only [if_neg Hnear]
       split_ifs<;> norm_num
   have HC:(∑ j:Fin k,F i j)≤∑ a:Fin k,∑ b:Fin k,F a b:=
     single_le_sum (s:=univ) (fun a _=>sum_nonneg fun b _=>by dsimp [F];split_ifs<;> norm_num) (mem_univ i)
   exact H0.trans (HC.trans HB.2)
 have HS:=la3 (s:=univ) (fun x _=>H x)
 rw [sum_comm,← mul_sum] at HS
 have hc:0<(Fintype.card (Fin k→A):ℝ):=by exact_mod_cast Fintype.card_pos
 have HH:=la7 HS hc.le
 rw [sum_div,mul_div_assoc] at HH
 have E (j:Fin k):(∑ x:Fin k→A,if ‖t-w j (x j)‖≤h/4 then (1:ℝ) else 0)/(Fintype.card (Fin k→A):ℝ)=
     (∑ a:A,if ‖t-w j a‖≤h/4 then (1:ℝ) else 0)/(Fintype.card A:ℝ):=
   x5.x13 (A:=A) (by omega) j (fun a=>if ‖t-w j a‖≤h/4 then (1:ℝ) else 0)
 simp_rw [E,← sum_div] at HH
 exact HH
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def qz0 {k:ℕ} {A:Type*} [Fintype A]
   (z:Fin k→A→qC) (i:Fin k) (t:qC):ℝ:=
 ∑ j∈univ.erase i,(∑ a:A,x2.ell ‖t-z j a‖)/(Fintype.card A:ℝ)
theorem x61 {k:ℕ} {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (z:Fin k→A→qC) (c:Fin k→qC) (i:Fin k) (b:qC)
   (N:ℕ) (δ θ h R:ℝ)
   (hN:4≤N) (hδ:0<δ) (hs:2*(N:ℝ)*δ≤Real.pi) (hR:R=δ*(N:ℝ))
   (hcard:2*(k*Fintype.card A)≤N) (hh:0<h) (hπ:h≤Real.pi/2)
   (hRlo:h/(2*10^6)≤R) (hRhi:R≤h/10^6) (hδhi:δ≤h/10^6)
   (hθ : |θ-xj b|≤δ)
   (hm : ∀ j,∑ a∈xq (z j) (c j) (h/10^8),xp (z j a-c j)=0) :
   let w:=fun j=>xt (z j) (c j) (h/10^8)
   ∃ s:ℤ,
     |δ*(s:ℝ)|≤R ∧
     (∀ j a,0<‖zl b θ δ s-z j a‖) ∧
     qz0 z i (zl b θ δ s)≤z6 w (h/100) i b+
     100*((∑ j∈univ.erase i,∑ a:A,if ‖b-w j a‖≤h/4 then (1:ℝ) else 0)/(Fintype.card A:ℝ))+
     8*δ*(k:ℝ)/h+(80/10^12)*
       ((∑ j:Fin k,∑ a:A,xx h b (w j a))/(Fintype.card A:ℝ)):=by
 classical
 intro w
 let refs:=(univ:Finset (Fin k×A))
 let p:=fun x:Fin k×A=>xj (z x.1 x.2)
 let S:=x5.x1f refs p N δ θ
 let n:ℝ:=Fintype.card A
 have hn:0<n:=by dsimp [n];exact_mod_cast Fintype.card_pos
 have Hcard:2*refs.card≤N:=by simpa [refs,Fintype.card_prod] using hcard
 have Hsn:N≤S.card:=x5.x2p refs p N δ θ hδ hs Hcard
 have HS:S.Nonempty:=card_pos.mp (by omega)
 let J:=(univ:Finset (Fin k)).erase i
 let F:ℤ→Fin k→A→ℝ:=fun s j a=>x2.ell ‖zl b θ δ s-z j a‖-xm (h/100) b (w j a)
 have HB (j:Fin k):(∑ s∈S,∑ a:A,F s j a)≤
     (S.card:ℝ)*(∑ a:A,qz7 h δ b (w j a)):=
   x9k refs p N δ θ h R b (z j) (c j) hN hδ hs hR Hcard hh hπ hRlo hRhi hδhi hθ
     (fun a=>⟨(j,a),mem_univ _,rfl⟩) (hm j)
 have Htot:=la3 (s:=J) (fun j _=>HB j)
 rw [sum_comm,← mul_sum] at Htot
 let C:=(∑ j∈J,∑ a:A,if ‖b-w j a‖≤h/4 then (1:ℝ) else 0)
 let E:=(∑ j:Fin k,∑ a:A,xx h b (w j a))
 have HL:=la3 (s:=J) (fun j _=>la3 (s:=univ) (fun a _=>x6d h δ b (w j a) hh hδ.le))
 simp only [la5,← mul_sum,la9,card_univ,la4] at HL
 have HF:(∑ j∈J,∑ a:A,xx h b (w j a))≤E:=by
   exact sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun j _ _=>sum_nonneg fun a _=>(x1i hh _ _).1)
 have HJ:(J.card:ℝ)≤k:=by exact_mod_cast (by simpa using card_le_univ J:J.card≤k)
 have HHJ:=la1 HJ (show 0≤n*(8*δ/h) by positivity)
 have HFE:=la0 HF (show (0:ℝ)≤80/10^12 by norm_num)
 have HL' : (∑ j∈J,∑ a:A,qz7 h δ b (w j a))≤100*C+n*(8*δ*(k:ℝ)/h)+(80/10^12)*E:=by
   change _≤100*C+n*(8*δ*(k:ℝ)/h)+(80/10^12)*E
   change _≤100*C+n*((J.card:ℝ)*(8*δ/h))+(80/10^12)*(∑ j∈J,∑ a:A,xx h b (w j a)) at HL
   have Hassoc:n*((J.card:ℝ)*(8*δ/h))=(J.card:ℝ)*(n*(8*δ/h)):=by ring
   have Hassoc' : (k:ℝ)*(n*(8*δ/h))=n*(8*δ*(k:ℝ)/h):=by ring
   rw [Hassoc] at HL
   rw [Hassoc'] at HHJ
   linarith only [HL,HHJ,HFE]
 have HT:=Htot.trans (la0 HL' (by positivity))
 obtain ⟨s,hs0,hmin⟩:=Finset.exists_min_image S (fun s=>∑ j∈J,∑ a:A,F s j a) HS
 have HC:=la3 (s:=S) (fun u hu=>hmin u hu)
 rw [la9,la4] at HC
 have hSpos:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr HS
 have Hmin:=(le_of_mul_le_mul_left (HC.trans HT) hSpos)
 refine ⟨s,x3x refs p N δ θ R hδ hR s hs0,?_,?_⟩
 · intro j a
   have H:=(x5.x2i refs p N δ θ s hs0 (j,a) (mem_univ _)).1
   change δ/4<x1.cd (θ+δ*(s:ℝ)) (xj (z j a)) at H
   unfold x1.cd at H
   rw [AddCircle.coe_sub,xw] at H
   exact (by positivity:0<δ/4).trans H
 · have Hraw:(∑ j∈J,∑ a:A,F s j a)/n=qz0 z i (zl b θ δ s)-z6 w (h/100) i b:=by
     unfold qz0 z6
     simp only [F,lad,sub_div,sum_div]
     ring
   have Hdiv:=la7 Hmin hn.le
   rw [Hraw] at Hdiv
   change qz0 z i (zl b θ δ s)≤z6 w (h/100) i b+100*(C/n)+8*δ*(k:ℝ)/h+(80/10^12)*(E/n)
   have HE:(100*C+n*(8*δ*(k:ℝ)/h)+(80/10^12)*E)/n=100*(C/n)+8*δ*(k:ℝ)/h+(80/10^12)*(E/n):=by
     field_simp [hn.ne']
     <;> ring
   rw [HE] at Hdiv
   linarith
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def xs (M:ℕ) (b:Fin M):ℝ:=(2*Real.pi/(M:ℝ))*(b.val:ℝ)
theorem x9r (M:ℕ) (hM:0<M) (t:qC) :
   ∃ b:Fin M,|xj t-xs M b|≤2*Real.pi/(M:ℝ):=by
 obtain ⟨b,hb⟩:=x5.x8j hM (xr t)
 refine ⟨b,?_⟩
 have E:x5.qzb M b=xs M b+x5.qz8 M/2:=by
   unfold x5.qzb xs x5.qz8
   ring
 rw [E] at hb
 have H:=abs_le.mp hb
 unfold x5.qz8 at H
 exact abs_le.mpr ⟨by linarith [la6],by linarith⟩
def z4 (M:ℕ) (hM:0<M) (a:ℤ):Fin M:=
 ⟨(a%(M:ℤ)).toNat,by
   have H:=Int.emod_lt_of_pos a (show 0<(M:ℤ) by exact_mod_cast hM)
   have H0:=Int.emod_nonneg a (show (M:ℤ)≠0 by exact_mod_cast hM.ne')
   omega⟩
theorem qz5 (M:ℕ) (hM:0<M) (a:ℤ) :
   ((z4 M hM a).val:ℤ)=a%(M:ℤ):=
 Int.toNat_of_nonneg (Int.emod_nonneg a (by exact_mod_cast hM.ne'))
theorem x7g (M:ℕ) (hM:0<M) (a:ℤ) :
   (xs M (z4 M hM a):qC)=(((2*Real.pi/(M:ℝ))*(a:ℝ):ℝ):qC):=by
 have HM:(M:ℝ)≠0:=by exact_mod_cast hM.ne'
 have H:=Int.emod_add_mul_ediv a (M:ℤ)
 have he:((a%(M:ℤ):ℤ):ℝ)+(M:ℝ)*((a/(M:ℤ):ℤ):ℝ)=(a:ℝ):=by exact_mod_cast H
 have e:(2*Real.pi/M)*(a:ℝ)=
     (2*Real.pi/M)*((a%(M:ℤ):ℤ):ℝ)+((a/(M:ℤ):ℤ)•(2*Real.pi)):=by
   rw [zsmul_eq_mul,← he]
   field_simp
   <;> ring
 have hr:=congrArg (fun n:ℤ=> (n:ℝ)) (qz5 M hM a)
 push_cast at hr
 unfold xs
 rw [hr,e,AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero,add_zero]
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
theorem x62 (k n:ℕ) (hk:4≤k) (hn:10^40≤n) :
   let Q:=n*(k*n+1)
   let M:=(k*n)^2+k*n
   let N:ℕ:=Q/10^6
   let h:=2*Real.pi/(k:ℝ)
   let δ:=2*Real.pi/(M:ℝ)
   let R:=δ*(N:ℝ)
   0<M ∧ 4≤N ∧ 2*(k*n)≤N ∧ 0<δ ∧ 2*(N:ℝ)*δ≤Real.pi ∧
   h/(2*10^6)≤R ∧ R≤h/10^6 ∧ δ≤h/10^6 ∧ δ*(k:ℝ)/h≤1/(n:ℝ)^2:=by
 intro Q M N h δ R
 have hk0:0<k:=by omega
 have hn0:0<n:=by omega
 have hM:0<M:=by dsimp [M];positivity
 have hQ:0<Q:=by dsimp [Q];positivity
 have hQR:0<(Q:ℝ):=by exact_mod_cast hQ
 have HMQ:M=k*Q:=by dsimp [M,Q];ring
 have hN:2*(k*n)≤N:=by
   dsimp [N]
   apply (Nat.le_div_iff_mul_le (by norm_num:0<10^6)).mpr
   have H:=Nat.mul_le_mul_right (k*n) (show 2*10^6≤n by omega)
   dsimp [Q]
   calc
     _=(2*10^6)*(k*n):=by ring
     _≤n*(k*n):=H
     _≤n*(k*n+1):=Nat.mul_le_mul_left _ (by omega)
 have hkn:4≤N:=by
   have H:4≤k*n:=by
     have H' : k≤k*n:=by simpa using Nat.mul_le_mul_left k (show 1≤n by omega)
     exact hk.trans H'
   omega
 have Hdiv:=Nat.mod_add_div Q (10^6)
 have Hmod:=Nat.mod_lt Q (show 0<10^6 by norm_num)
 have Hup:N*10^6≤Q:=by dsimp [N];omega
 have Hlo:Q≤N*(2*10^6):=by dsimp [N] at hkn ⊢;omega
 have HupR:(N:ℝ)*10^6≤Q:=by exact_mod_cast Hup
 have HloR:(Q:ℝ)≤(N:ℝ)*(2*10^6):=by exact_mod_cast Hlo
 have HQR' : (10^6:ℝ)≤Q:=by
   have H:=Nat.mul_le_mul_left n (show 1≤k*n+1 by omega)
   have H' : 10^6≤Q:=by dsimp [Q];omega
   exact_mod_cast H'
 have hδ:0<δ:=by dsimp [δ];positivity
 have hh:0<h:=by dsimp [h];positivity
 have Hδ:δ=h/Q:=by
   dsimp [δ,h]
   rw [HMQ,Nat.cast_mul]
   ring
 have HRhi:R≤h/10^6:=by
   dsimp [R]
   rw [Hδ]
   apply (le_div_iff₀ (by norm_num:(0:ℝ)<10^6)).mpr
   have H:=(la7 (la0 HupR hh.le) hQR.le)
   rw [show h*(Q:ℝ)/(Q:ℝ)=h by field_simp [hQR.ne']] at H
   convert H using 1<;> ring
 have HRlo:h/(2*10^6)≤R:=by
   dsimp [R];rw [Hδ]
   apply (div_le_iff₀ (by norm_num:(0:ℝ)<2*10^6)).mpr
   have H:=la7 (la0 HloR hh.le) hQR.le
   rw [show h*(Q:ℝ)/(Q:ℝ)=h by field_simp [hQR.ne']] at H
   convert H using 1<;> ring
 have Hh:h≤Real.pi/2:=by
   dsimp [h]
   have HK:(4:ℝ)≤k:=by exact_mod_cast hk
   apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
   nlinarith only [la1 HK Real.pi_pos.le]
 have Hdsmall:δ≤h/10^6:=by rw [Hδ];exact div_le_div_of_nonneg_left hh.le (by norm_num) HQR'
 have HQn:(k:ℝ)*(n:ℝ)^2≤Q:=by dsimp [Q];push_cast;nlinarith only [show 0≤(n:ℝ) by positivity]
 have HQb:δ*(k:ℝ)/h≤1/(n:ℝ)^2:=by
   rw [Hδ,show h/(Q:ℝ)*(k:ℝ)/h=(k:ℝ)/(Q:ℝ) by field_simp [hh.ne',hQR.ne']]
   apply (div_le_div_iff₀ hQR (by positivity)).mpr
   simpa using HQn
 exact ⟨hM,hkn,hN,hδ,by dsimp [R] at HRhi;linarith,HRlo,HRhi,Hdsmall,HQb⟩
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
theorem x7q {k:ℕ} {A:Type*} [Fintype A] [Nonempty A]
   (z:Fin k→A→qC) (σ:ℝ) (i:Fin k) (t:qC)
   (hσ:0<σ) (hσπ:σ<Real.pi) (Ht : ∀ j a,j≠i→0<‖t-z j a‖) :
   z6 z σ i t≤qz0 z i t:=by
 classical
 unfold z6 qz0
 apply la3
 intro j hj
 apply la7 _ (by positivity)
 apply la3
 intro a ha
 apply x2.x5o hσ hσπ
 have Hπ : ‖t-z j a‖≤Real.pi:=by rw [← qzg];exact x1.x63 _ _
 exact ⟨Ht j a (mem_erase.mp hj).1,by linarith [Hπ,la6]⟩
theorem x40 {k n:ℕ} [NeZero k] [NeZero n]
   (hk:4≤k) (hn:10^40≤n) (z:Fin k→Fin n→qC) (c:Fin k→qC) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   let r:=h/10^8
   let M:=(k*n)^2+k*n
   let w:=fun i=>xt (z i) (c i) r
   let D0:=z1 w σ
   D0<1/10^27 →
   (∀ i,∑ a∈xq (z i) (c i) r,xp (z i a-c i)=0) →
   (∀ i j,i≠j→h/2<‖c i-c j‖) →
   (∑ i:Fin k,(1-z2 (z i) (c i) r))≤3*10^25*D0 →
   (∀ i a j b,j≠i→0<‖z i a-z j b‖) →
   (∀ i a (b:Fin M),(∀ j u,j≠i→0<‖(xs M b:qC)-z j u‖) →
     qz0 z i (z i a)≤qz0 z i (xs M b:qC)+1/10^6) →
   ∀ i a,z1 (Function.update w i (fun _=>z i a)) σ≤1/10^5:=by
 classical
 intro h σ r M w D0 hD0 hm hs ho hnoc hlocal
 intro i a
 let Q:=n*(k*n+1)
 let N:ℕ:=Q/10^6
 let δ:=2*Real.pi/(M:ℝ)
 let R:=δ*(N:ℝ)
 obtain ⟨hM,hN,hNcard,hδ,hsize,hRlo,hRhi,hδhi,hδn⟩:=x62 k n hk hn
 change 0<M at hM
 change 2*(k*n)≤N at hNcard
 change δ*(k:ℝ)/h≤1/(n:ℝ)^2 at hδn
 have hh:0<h:=by dsimp [h];positivity
 have hπ:h≤Real.pi/2:=by
   have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
   dsimp [h]
   apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
   nlinarith only [la1 Hk Real.pi_pos.le]
 have hσ:0<σ:=by dsimp [σ];positivity
 have hσπ:σ<Real.pi:=by dsimp [σ];linarith [la6]
 obtain ⟨a0,H0⟩:=x64 w σ i
 let b:=w i a0
 have HB:z1 (Function.update w i (fun _=>b)) σ≤D0:=H0
 obtain ⟨b0,Hb0⟩:=x9r M hM b
 let θ:=xs M b0
 have Hθ : |θ-xj b|≤δ:=by rw [abs_sub_comm];exact Hb0
 obtain ⟨s,hshift,havoid,hcandidate⟩:=
   x61 z c i b N δ θ h R hN hδ hsize rfl (by simpa only [lac] using hNcard) hh hπ hRlo hRhi hδhi Hθ hm
 let B:=z4 M hM ((b0.val:ℤ)+s)
 have EB:(xs M B:qC)=zl b θ δ s:=by
   change (xs M (z4 M hM ((b0.val:ℤ)+s)):qC)=_
   rw [x7g]
   unfold zl θ xs
   push_cast
   congr 1
   dsimp [δ]
   ring
 have HC:=x5g hk w i b
 change (∑ j∈univ.erase i,∑ u:Fin n,if ‖b-w j u‖≤h/4 then (1:ℝ) else 0)/(Fintype.card (Fin n):ℝ)
   ≤16*z1 (Function.update w i (fun _=>b)) σ at HC
 have HCN:=HC.trans (la0 HB (by norm_num))
 have HF:=x72 hk z c b hs
 change (∑ j:Fin k,∑ u:Fin n,xx h b (w j u))/(Fintype.card (Fin n):ℝ)
   ≤1792+16*(∑ j:Fin k,(1-z2 (z j) (c j) r)) at HF
 have Hf:(∑ j:Fin k,∑ u:Fin n,xx h b (w j u))/(Fintype.card (Fin n):ℝ)≤1793:=by
   linarith only [HF,ho,hD0]
 have Hδ:8*δ*(k:ℝ)/h≤8/(n:ℝ)^2:=by
   calc
     _=8*(δ*(k:ℝ)/h):=by ring
     _≤8*(1/(n:ℝ)^2):=la0 hδn (by norm_num)
     _=_:=by ring
 have HnR:(10:ℝ)^40≤n:=by exact_mod_cast hn
 have Hnsmall:8/(n:ℝ)^2≤1/10^10:=by
   apply (div_le_iff₀ (show 0<(n:ℝ)^2 by positivity)).mpr
   have Hsq:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10^40) HnR 2
   norm_num at Hsq ⊢
   linarith
 have Hc:qz0 z i (zl b θ δ s)≤z6 w σ i b+1/10^6:=by
   change qz0 z i (zl b θ δ s)≤z6 w σ i b+_
   change qz0 z i (zl b θ δ s)≤z6 w σ i b+
     100*((∑ j∈univ.erase i,∑ u:Fin n,if ‖b-w j u‖≤h/4 then (1:ℝ) else 0)/(Fintype.card (Fin n):ℝ))+
     8*δ*(k:ℝ)/h+(80/10^12)*
     ((∑ j:Fin k,∑ u:Fin n,xx h b (w j u))/(Fintype.card (Fin n):ℝ)) at hcandidate
   norm_num at hcandidate HCN Hf Hδ Hnsmall hD0 ⊢
   linarith only [hcandidate,HCN,Hf,Hδ,Hnsmall,hD0]
 have HL:=hlocal i a B (fun j u _=>by rw [EB];exact havoid j u)
 rw [EB] at HL
 have HP:=x7q z σ i (z i a) hσ hσπ (fun j u hj=>hnoc i a j u hj)
 have Huni:=x79 hk z c i (z i a) hm hs
 have HE (v:Fin k→Fin n→qC) (t:qC) :
     z6 v σ i t=∑ j:Fin k,if j=i then 0 else (∑ a:Fin n,xm σ t (v j a))/(Fintype.card (Fin n):ℝ):=by
   unfold z6
   rw [← sum_erase_add _ _ (mem_univ i),if_pos rfl,add_zero]
   apply la2 rfl
   intro j hj
   rw [if_neg (mem_erase.mp hj).1]
 rw [← HE w (z i a),← HE z (z i a)] at Huni
 have Hpot:z6 w σ i (z i a)≤z6 w σ i b+4/10^6:=by
   linarith only [Huni,Hc,HL,HP]
 rw [x2t] at HB ⊢
 linarith only [HB,Hpot,hD0]
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
theorem x5x {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   let r:=h/10^8
   let D:=(∑ x:Fin k→A,x4.xn σ (fun i=>xj (z i (x i))))/(Fintype.card (Fin k→A):ℝ)
   ∃ (c:Fin k→qC) (G:Finset (Fin k)),
     let w:=fun i=>xt (z i) (c i) r
     let D0:=(∑ x:Fin k→A,x4.xn σ (fun i=>xj (w i (x i))))/(Fintype.card (Fin k→A):ℝ)
     0≤D0 ∧
     (∀ i t,zi (z i) r (c i)≤zi (z i) r t) ∧
     (∀ i,∑ a∈xq (z i) (c i) r,xp (z i a-c i)=0) ∧
     (∑ i:Fin k,(1-z2 (z i) (c i) r))≤3*10^25*D0 ∧
     ((k:ℝ)-(G.card:ℝ))≤4*10^26*D0 ∧
     (∀ i∈G,1/2≤z2 (z i) (c i) r) ∧
     (∀ i∈G,∀ j∈G,i≠j→h/2<‖c i-c j‖) ∧
     (∀ i∈G,∃ j∈G,i≠j ∧ ‖c i-c j‖≤4*h) ∧
     99/100*D0+qzk z c r G≤D:=by
 classical
 intro h σ r D
 have hr:r=2*Real.pi/((k:ℝ)*10^8):=by dsimp [r,h];ring
 obtain ⟨c,hmin,hm,ho⟩:=x2v hk z
 rw [← hr] at hmin hm ho
 obtain ⟨G,hG,hp,hs,hnear⟩:=x7m hk z c hmin
 let w:=fun i=>xt (z i) (c i) r
 let D0:=(∑ x:Fin k→A,x4.xn σ (fun i=>xj (w i (x i))))/(Fintype.card (Fin k→A):ℝ)
 have HB:=x3c hk w
 change 0≤D0 ∧ _ at HB
 have HA:=x4i hk z c G hm hs
 exact ⟨c,G,HB.1,hmin,hm,ho,hG,hp,hs,hnear,HA⟩
theorem x5e {k:ℕ} [NeZero k]
   (c:Fin k→qC) (G:Finset (Fin k)) (h D0:ℝ)
   (hD0:D0<1/10^27) (hG:(k:ℝ)-(G.card:ℝ)≤4*10^26*D0)
   (hs : ∀ i∈G,∀ j∈G,i≠j→h/2<‖c i-c j‖) :
   G=univ ∧ (∀ i j,i≠j→h/2<‖c i-c j‖):=by
 have HC:G.card=Fintype.card (Fin k):=by
   have H:=card_le_univ G
   by_contra hn
   have H' : G.card+1≤Fintype.card (Fin k):=by omega
   have H'' : (G.card:ℝ)+1≤k:=by exact_mod_cast (by simpa using H' : G.card+1≤k)
   linarith only [hG,hD0,H'']
 have HG:G=univ:=G.eq_univ_of_card HC
 exact ⟨HG,fun i j hij=>hs i (by simp [HG]) j (by simp [HG]) hij⟩
end x3
end
section
namespace x4
open Finset
open scoped BigOperators
theorem x1t {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ)
   (ht:Monotone t) (htR : ∀ i,t i∈Set.Ico (0:ℝ) (2*Real.pi)) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   xn σ t<1/242 →
   ∀ i,9*h/10< gap t i ∧ gap t i<11*h/10:=by
 classical
 intro h σ hD
 have hh:0<h:=by dsimp [h];positivity
 have h4:h≤Real.pi/2:=by
   have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
   dsimp [h]
   apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
   nlinarith only [la1 Hk Real.pi_pos.le]
 have hσ:0<σ:=by dsimp [σ];positivity
 have hσh:σ≤h/2:=by dsimp [σ];linarith
 have hσπ:σ≤Real.pi:=by linarith [la6]
 have hkh:(k:ℝ)*h=2*Real.pi:=by dsimp [h];field_simp
 have hg : ∑ i,gap t i=2*Real.pi:=by
   have H0:=xcc t (0:Fin k)
   change x2.arc (gap t) 0 k=2*Real.pi at H0
   rw [x2.x9j] at H0
   exact H0
 have HD:=x2.x4s (gap t) h σ hk hh h4 hσ hσh hkh hg
 have H:=x2g hk t ht σ hσπ
 rw [← qz2 σ hσπ t (fun i=>⟨(htR i).1,(htR i).2.le⟩)] at H
 change x2.rankD (gap t) h σ=xn σ t at H
 rw [H] at HD
 intro i
 by_contra hn
 push_neg at hn
 have HC:i∈univ.filter (fun i:Fin k=>gap t i≤9*h/10 ∨ 11*h/10≤gap t i):=mem_filter.mpr ⟨mem_univ _,by by_cases H0:gap t i≤9*h/10;exact Or.inl H0;exact Or.inr (hn (lt_of_not_ge H0))⟩
 have HC' : (1:ℝ)≤((univ.filter fun i:Fin k=>gap t i≤9*h/10 ∨ 11*h/10≤gap t i).card:ℝ):=by
   exact_mod_cast card_pos.mpr ⟨i,HC⟩
 linarith only [HD,hD,HC']
theorem x49 {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ)
   (ht:Monotone t) (htR : ∀ i,t i∈Set.Ico (0:ℝ) (2*Real.pi))
   (h:ℝ) (hh:0<h) (hG : ∀ i,9*h/10< gap t i) :
   ∀ i j,i≠j→9*h/10<x1.cd (t i) (t j):=by
 classical
 have Hordered (i j:Fin k) (hij:i<j):9*h/10<x1.cd (t i) (t j):=by
   let ip:Fin k:=⟨i.val+1,by omega⟩
   let l:Fin k:=⟨k-1,by omega⟩
   have hi:gap t i=t ip-t i:=by
     unfold gap
     rw [x1o t i.val i.isLt,x1o t (i.val+1) ip.isLt]
     have HE:Fin.ofNat k (i.val+1)=ip:=by
       apply Fin.ext
       change (i.val+1)%k=i.val+1
       exact Nat.mod_eq_of_lt ip.isLt
     rw [HE,show Fin.ofNat k i.val=i by simp [la8]]
   have hl:gap t l=2*Real.pi+t 0-t l:=by
     have H:l.val+1=k:=by dsimp [l];omega
     unfold gap
     rw [x1o t l.val l.isLt,H]
     have E:=x8l t 0
     rw [zero_add,x1o t 0 (by omega)] at E
     simp only [Fin.ofNat_zero] at E
     rw [E,show Fin.ofNat k l.val=l by simp [la8]]
     ring
   have H1:9*h/10<t j-t i:=by
     have HH:=hG i
     rw [hi] at HH
     have HH':=ht (show ip≤j by change i.val+1≤j.val;omega)
     linarith
   have H2:9*h/10<2*Real.pi-(t j-t i):=by
     have HH:=hG l
     rw [hl] at HH
     linarith only [HH,ht (Fin.zero_le i),ht (show j≤l by change j.val≤k-1;omega)]
   have Habs : |t i-t j|=t j-t i:=by rw [abs_of_nonpos (sub_nonpos.mpr (ht hij.le))];ring
   rw [x1.zq (by rw [Habs];linarith [(htR i).1,(htR j).2]),x1.zk,Habs]
   exact lt_min H1 H2
 intro i j hij
 rcases lt_or_gt_of_ne hij with H|H
 · exact Hordered i j H
 · rw [x1.x1v]
   exact Hordered j i H
theorem x1s {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ)
   (htR : ∀ i,t i∈Set.Ico (0:ℝ) (2*Real.pi))
   (hD:xn (2*Real.pi/(k:ℝ)/100) t<1/242) :
   ∀ i j,i≠j→9*(2*Real.pi/(k:ℝ))/10<x1.cd (t i) (t j):=by
 classical
 let h:=2*Real.pi/(k:ℝ)
 let σ:=h/100
 obtain ⟨p,hp⟩:=x26 t
 let v:=t∘p
 have hv : ∀ i,v i∈Set.Ico (0:ℝ) (2*Real.pi):=fun i=>htR (p i)
 have hσπ:σ≤Real.pi:=by
   have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
   have Hh:h≤Real.pi/2:=by
     dsimp [h]
     apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
     nlinarith only [la1 Hk Real.pi_pos.le]
   dsimp [σ]
   linarith [la6]
 have HD:xn σ v=xn σ t:=by
   rw [qz2 σ hσπ v (fun i=>⟨(hv i).1,(hv i).2.le⟩),
       qz2 σ hσπ t (fun i=>⟨(htR i).1,(htR i).2.le⟩)]
   exact x2s σ t p
 have HDv:xn σ v<1/242:=by rw [HD];exact hD
 have HG:=x1t hk v hp hv HDv
 have HS:=x49 hk v hp hv h (by dsimp [h];positivity) (fun i=>(HG i).1)
 intro i j hij
 have HH:=HS (p.symm i) (p.symm j) (fun h=>hij (p.symm.injective h))
 simpa [v] using HH
end x4
end
section
namespace x4
open Finset
open scoped BigOperators
theorem xa0 {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ)
   (ht:Monotone t) (htR : ∀ i,t i∈Set.Ico (0:ℝ) (2*Real.pi))
   (h:ℝ) (hh:0<h) (hG : ∀ i,gap t i<11*h/10) (q:ℝ) (hq:q∈Set.Ico (0:ℝ) (2*Real.pi)) :
   ∃ i j:Fin k,i≠j ∧ x1.cd q (t i)+x1.cd q (t j)<11*h/10:=by
 classical
 let q':=if q<t 0 then q+2*Real.pi else q
 have Hq0:t 0≤q':=by
   dsimp [q'];split_ifs with H
   · linarith [(htR 0).2,hq.1]
   · linarith
 have Hq1:q'<t 0+2*Real.pi:=by
   dsimp [q'];split_ifs with H
   · linarith
   · linarith [(htR 0).1,hq.2]
 let S:=(univ:Finset (Fin k)).filter (fun i=>t i≤q')
 have HS:S.Nonempty:=⟨0,mem_filter.mpr ⟨mem_univ _,Hq0⟩⟩
 let i:=S.max' HS
 have hi:=max'_mem S HS
 have hi' : t i≤q':=(mem_filter.mp hi).2
 let j:=Fin.ofNat k (i.val+1)
 have hij:i≠j:=by
   intro H
   have Hval:i.val=(i.val+1)%k:=by
     conv_lhs=> rw [H]
     simp [j,la8]
   have hi0:=i.isLt
   by_cases Hlt:i.val+1<k
   · rw [Nat.mod_eq_of_lt Hlt] at Hval;omega
   · have E:i.val+1=k:=by omega
     rw [E,Nat.mod_self] at Hval
     omega
 have Hliftlo:lift t i.val≤q':=by rw [x1o t i.val i.isLt,show Fin.ofNat k i.val=i by simp [la8]];exact hi'
 have Hlifthi:q'≤lift t (i.val+1):=by
   by_cases Hlt:i.val+1<k
   · rw [x1o t (i.val+1) Hlt]
     change q'≤t j
     by_contra H
     have Hj:j∈S:=mem_filter.mpr ⟨mem_univ _,le_of_lt (lt_of_not_ge H)⟩
     have Hmax:=le_max' S j Hj
     have Hval:j.val=i.val+1:=by simp [j,la8,Nat.mod_eq_of_lt Hlt]
     change j.val≤ i.val at Hmax
     omega
   · have H:i.val+1=k:=by omega
     rw [H]
     have E:=x8l t 0
     rw [zero_add,x1o t 0 (by omega)] at E
     have E' : lift t k=t 0+2*Real.pi:=by simpa [add_comm,la8] using E
     rw [E']
     exact Hq1.le
 have EG:=xfl t i.val
 rw [show Fin.ofNat k i.val=i by simp [la8]] at EG
 have Hqcoe:(q':x1.qC)=(q:x1.qC):=by
   dsimp [q'];split_ifs
   · rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
   · rfl
 have Hlcoe (m:ℕ):(lift t m:x1.qC)=(t (Fin.ofNat k m):x1.qC):=by
   unfold lift
   rw [AddCircle.coe_add,mul_comm (2*Real.pi),← la4,AddCircle.coe_nsmul,AddCircle.coe_period,nsmul_zero,add_zero]
 have E1:x1.cd q (t i)=x1.cd q' (lift t i.val):=by
   unfold x1.cd
   rw [AddCircle.coe_sub,AddCircle.coe_sub,Hqcoe,Hlcoe,show Fin.ofNat k i.val=i by simp [la8]]
 have E2:x1.cd q (t j)=x1.cd q' (lift t (i.val+1)):=by
   unfold x1.cd
   rw [AddCircle.coe_sub,AddCircle.coe_sub,Hqcoe,Hlcoe]
 have H1:=x1.x21 q' (lift t i.val)
 have H2:=x1.x21 q' (lift t (i.val+1))
 rw [abs_of_nonneg (sub_nonneg.mpr Hliftlo),← E1] at H1
 rw [abs_of_nonpos (sub_nonpos.mpr Hlifthi),← E2] at H2
 exact ⟨i,j,hij,by linarith only [H1,H2,EG,hG i]⟩
theorem xau {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ)
   (htR : ∀ i,t i∈Set.Ico (0:ℝ) (2*Real.pi))
   (hD:xn (2*Real.pi/(k:ℝ)/100) t<1/242)
   (q:ℝ) (hq:q∈Set.Ico (0:ℝ) (2*Real.pi)) :
   ∃ i j:Fin k,i≠j ∧ x1.cd q (t i)+x1.cd q (t j)<11*(2*Real.pi/(k:ℝ))/10:=by
 classical
 let h:=2*Real.pi/(k:ℝ)
 let σ:=h/100
 obtain ⟨p,hp⟩:=x26 t
 let v:=t∘p
 have hv : ∀ i,v i∈Set.Ico (0:ℝ) (2*Real.pi):=fun i=>htR (p i)
 have hσπ:σ≤Real.pi:=by
   have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
   have Hh:h≤Real.pi/2:=by
     dsimp [h]
     apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
     nlinarith only [la1 Hk Real.pi_pos.le]
   dsimp [σ]
   linarith [la6]
 have HD:xn σ v=xn σ t:=by
   rw [qz2 σ hσπ v (fun i=>⟨(hv i).1,(hv i).2.le⟩),
       qz2 σ hσπ t (fun i=>⟨(htR i).1,(htR i).2.le⟩)]
   exact x2s σ t p
 have HDv:xn σ v<1/242:=by rw [HD];exact hD
 have HG:=x1t hk v hp hv HDv
 obtain ⟨i,j,hij,HC⟩:=xa0 hk v hp hv h (by dsimp [h];positivity) (fun i=>(HG i).2) q hq
 exact ⟨p i,p j,fun H=>hij (p.injective H),HC⟩
theorem x5j {k:ℕ} [NeZero k] (hk:4≤k) (t:Fin k→ℝ)
   (htR : ∀ i,t i∈Set.Ico (0:ℝ) (2*Real.pi))
   (hD:xn (2*Real.pi/(k:ℝ)/100) t<1/242)
   (i:Fin k) (q:ℝ) (hq:q∈Set.Ico (0:ℝ) (2*Real.pi))
   (hsep : ∀ j,j≠i→9*(2*Real.pi/(k:ℝ))/10<x1.cd q (t j)) :
   x1.cd q (t i)≤(2*Real.pi/(k:ℝ))/5:=by
 obtain ⟨a,b,hab,H⟩:=xau hk t htR hD q hq
 by_cases ha:a=i
 · subst a
   have HH:=hsep b (Ne.symm hab)
   linarith only [H,HH]
 · have H1:=hsep a ha
   by_cases hb:b=i
   · subst b
     linarith only [H,H1]
   · have H2:=hsep b hb
     have Hh:0<2*Real.pi/(k:ℝ):=by positivity
     exfalso
     linarith only [H,H1,H2,Hh]
end x4
end
section
open Finset
open scoped BigOperators
namespace xa
theorem xct {I:Type*} [Fintype I] [Nonempty I] (f g:I→ℝ) (ε:ℝ)
   (hf : ∀ i,0≤f i) (hg : ∀ i,0≤g i)
   (h:(∑ i,f i)+(∑ i,g i)<(Fintype.card I:ℝ)*ε) :
   ∃ i,f i<ε ∧ g i<ε:=by
 by_contra hn
 push_neg at hn
 have H (i:I):ε≤f i+g i:=by
   rcases le_or_gt ε (f i) with h1|h1
   · linarith only [h1,hg i]
   · have h2:=hn i h1
     linarith only [h2,hf i]
 have HS:=la3 (s:=univ) (fun i _=>H i)
 simp only [la9,card_univ,la4,la5] at HS
 linarith
theorem x9p {I:Type*} [Fintype I] [Nonempty I] (f g:I→ℝ)
   (hf : ∀ i,0≤f i) (hg : ∀ i,0≤g i)
   (Hf:(∑ i,f i)≤(Fintype.card I:ℝ)/10^5)
   (Hg:(∑ i,g i)≤(Fintype.card I:ℝ)/10^5) :
   ∃ i,f i<1/242 ∧ g i<1/242:=by
 apply xct f g (1/242) hf hg
 have Hpos:0<(Fintype.card I:ℝ):=by exact_mod_cast Fintype.card_pos
 linarith only [Hf,Hg,Hpos]
theorem xfu (h a b c d:ℝ) (hh:0<h)
   (ha:9*h/10≤a) (ha' : a≤11*h/10)
   (hb:9*h/10≤b) (hb' : b≤11*h/10)
   (hc:9*h/10≤c) (hc' : c≤11*h/10)
   (hd:9*h/10≤d) (hd' : d≤11*h/10)
   (he:a+b=c+d):a+b>11*h/10 ∧ |a-c|≤h/5:=by
 constructor
 · linarith only [ha,hb,hh]
 · apply abs_le.mpr
   constructor<;> linarith only [ha,ha',hc,hc']
theorem xf3 (h a b u v:ℝ) (hh:0<h)
   (hab:9*h/10≤b-a) (hu : |u|≤h/5) (hv : |v|≤h/5) :
   h/2≤(b+v)-(a+u):=by
 have H1:=abs_le.mp hu
 have H2:=abs_le.mp hv
 linarith only [hab,H1.2,H2.1]
end xa
namespace x3
open Finset
open scoped BigOperators
theorem x4w {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z w:Fin k→A→qC) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   (∀ i a,z1 (Function.update w i (fun _=>z i a)) σ≤1/10^5) →
   ∀ i a b,‖z i a-z i b‖≤h/5:=by
 classical
 intro h σ H
 intro i a b
 let v:=Function.update w i (fun _=>z i a)
 let u:=Function.update w i (fun _=>z i b)
 let f:=fun x:Fin k→A=>x4.xn σ (fun j=>xj (v j (x j)))
 let g:=fun x:Fin k→A=>x4.xn σ (fun j=>xj (u j (x j)))
 have hf (x:Fin k→A):0≤f x:=
   (x4.z3 hk (fun j=>xj (v j (x j)))
     (fun j=>⟨(xr _).1,(xr _).2.le⟩)).1
 have hg (x:Fin k→A):0≤g x:=
   (x4.z3 hk (fun j=>xj (u j (x j)))
     (fun j=>⟨(xr _).1,(xr _).2.le⟩)).1
 have hc:0<(Fintype.card (Fin k→A):ℝ):=by exact_mod_cast Fintype.card_pos
 have Hf:=(div_le_iff₀ hc).mp (H i a)
 have Hg:=(div_le_iff₀ hc).mp (H i b)
 change (∑ x:Fin k→A,f x)≤1/10^5*(Fintype.card (Fin k→A):ℝ) at Hf
 change (∑ x:Fin k→A,g x)≤1/10^5*(Fintype.card (Fin k→A):ℝ) at Hg
 obtain ⟨x,Hx,Hx'⟩:=xa.x9p f g hf hg
   (by simpa [div_eq_mul_inv,mul_comm] using Hf) (by simpa [div_eq_mul_inv,mul_comm] using Hg)
 have Hsep:=x4.x1s hk (fun j=>xj (u j (x j)))
   (fun j=>xr _) Hx'
 have Hq:=x4.x5j hk (fun j=>xj (v j (x j)))
   (fun j=>xr _) Hx i (xj (z i b)) (xr _) (fun j hj=>by
     have T:=Hsep i j (Ne.symm hj)
     have Ui:u i=(fun _=>z i b):=by simp [u]
     have Uj:u j=w j:=laa hj _ _
     have Vj:v j=w j:=laa hj _ _
     rwa [Ui,Uj,← Vj] at T)
 have Vi:v i=(fun _=>z i a):=by simp [v]
 rw [Vi,qzg,← neg_sub (z i a) (z i b),norm_neg] at Hq
 exact Hq
theorem x2w {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) (c:Fin k→qC) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   let r:=h/10^8
   let w:=fun i=>xt (z i) (c i) r
   z1 w σ<1/10^27 →
   (∀ i a b,‖z i a-z i b‖≤h/5) →
   ∃ d:Fin k→qC,
     (∀ i j,i≠j→9*h/10<‖d i-d j‖) ∧ (∀ i a,‖z i a-d i‖≤h/4):=by
 classical
 intro h σ r w HD Hdiam
 have hh:0<h:=by dsimp [h];positivity
 have HC : ∃ x:Fin k→A,x4.xn σ (fun i=>xj (w i (x i)))<1/242:=by
   by_contra H
   push_neg at H
   have Hsum:=la3 (s:=univ) (fun x _=>H x)
   simp only [la9,card_univ,la4] at Hsum
   have hc:0<(Fintype.card (Fin k→A):ℝ):=by exact_mod_cast Fintype.card_pos
   have T:(1:ℝ)/242≤z1 w σ:=by
     unfold z1
     apply (le_div_iff₀ hc).mpr
     rw [mul_comm]
     exact Hsum
   linarith
 obtain ⟨x,hx⟩:=HC
 let d:=fun i=>w i (x i)
 have HS:=x4.x1s hk (fun i=>xj (d i)) (fun i=>xr _) hx
 refine ⟨d,fun i j hij=>by simpa only [qzg] using HS i j hij,?_⟩
 intro i a
 have H:=norm_sub_le (z i a-z i (x i)) (w i (x i)-z i (x i))
 have HE:z i a-z i (x i)-(w i (x i)-z i (x i))=z i a-w i (x i):=by abel
 rw [HE,← neg_sub (z i (x i)) (w i (x i)),norm_neg] at H
 have Hr : ‖z i (x i)-w i (x i)‖≤r:=by
   by_cases Hcore:x i∈xq (z i) (c i) r
   · simp [w,xt,Hcore]
     exact (mem_filter.mp Hcore).2.le
   · simp [w,xt,Hcore]
     dsimp [r];positivity
 change ‖z i a-w i (x i)‖≤h/4
 dsimp [r] at Hr
 linarith only [H,Hr,Hdiam i a (x i),hh]
end x3
end
section
open scoped BigOperators
open Real Finset
namespace Astra2.GaussianMass
/- Source for the four lemmas below: @damred's merged
https://github.com/lefttosolve2/open-math-agents/blob/5537beb81ff67f3e6ec2ab39b62df4934a957d41/reductions/mo-468040.R3.lean
(Apache-2.0),preserving the exact pair-square and pair-degree argument. -/
theorem xew {k:ℕ} {M:Type} [CommMonoid M] (x:Fin k → M) :
   (∏ i,∏ j ∈ Finset.Ioi i,(x i*x j))=(∏ i,x i)^(k-1):=by
 classical
 have hr:(∏ i,∏ j ∈ Finset.Ioi i,x j)= ∏ j,(x j)^(j.val):=by
   calc _= ∏ i,∏ j,if i<j then x j else 1:=by
             apply Finset.prod_congr rfl
             intro i _
             rw [←Finset.prod_filter]; congr 1
             ext j; simp
        _= ∏ j,∏ i,if i<j then x j else 1:=Finset.prod_comm
        _=_:=by
             apply Finset.prod_congr rfl
             intro j _
             rw [←Finset.prod_filter]
             have hh:Finset.univ.filter (fun i:Fin k=> i<j)=Finset.Iio j:=by ext i; simp
             simp [hh,Fin.card_Iio]
 simp_rw [Finset.prod_mul_distrib]
 rw [hr,← Finset.prod_mul_distrib,← Finset.prod_pow]
 apply Finset.prod_congr rfl
 intro i _
 simp only [Finset.prod_const,Fin.card_Ioi,←pow_add]
 congr 1
 omega
theorem x84 (x:ℂ) (hx : ‖x‖ = 1):star x*x=1:=by
 rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,hx]
 norm_num
theorem xgc (x y:ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
   (x-y)^2=(-((‖x-y‖ : ℝ):ℂ)^2)*(x*y):=by
 have hu:star (x-y)*(x*y)= -(x-y):=by
   rw [star_sub]; calc _=(star x*x)*y - (star y*y)*x:=by ring
                         _=_:=by rw [x84 _ hx,x84 _ hy];ring
 have h:((‖x-y‖:ℝ):ℂ)^2=star (x-y)*(x-y):=by
   rw [←Complex.ofReal_pow,Complex.sq_norm,Complex.star_def,Complex.normSq_eq_conj_mul_self]
 rw [h]
 symm
 calc _=(-(star (x-y)*(x*y)))*(x-y):=by ring
      _=_:=by rw [hu]; ring
theorem xfe :
 let pairQ (m:ℕ) (x y:Fin (2*m) → ℂ):ℂ:=
   (∏ a,∏ b,(x a-y b))/ ((∏ a,x a)^m*(∏ b,y b)^m)
 let pairW (m:ℕ) (x y:Fin (2*m) → ℂ):ℝ:=
   ∏ a,∏ b,‖x a-y b‖
 ∀ (m:ℕ) (x y:Fin (2*m) → ℂ) (hx : ∀ a,‖x a‖=1) (hy : ∀ b,‖y b‖=1),(pairQ m x y)^2=((pairW m x y:ℝ):ℂ)^2:=by
 intro pairQ pairW m x y hx hy
 classical
 have x0 : ∀ a,x a≠ 0:=fun a h=> by simpa [h] using hx a
 have y0 : ∀ b,y b≠ 0:=fun b h=> by simpa [h] using hy b
 have hX:(∏ a,x a)≠ 0:=Finset.prod_ne_zero_iff.mpr fun a _=> x0 a
 have hY:(∏ b,y b)≠ 0:=Finset.prod_ne_zero_iff.mpr fun b _=> y0 b
 have hh (a b:Fin (2*m)):(x a-y b)^2=
         (((‖x a-y b‖ : ℝ):ℂ)^2)*((-1)*(x a*y b)):=by
    rw [xgc _ _ (hx a) (hy b)]; ring
 have hn:(-1:ℂ)^(2*m)=1:=by rw [pow_mul]; norm_num
 have hprod:(∏ a,∏ b,((-1:ℂ)*(x a*y b)))=
     ((∏ a,x a)^m*(∏ b,y b)^m)^2:=by
   simp_rw [Finset.prod_mul_distrib]
   simp only [Finset.prod_const,Finset.card_univ,lac,hn,one_mul]
   rw [← Finset.prod_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm m 2]
   simp [Finset.prod_pow]
 unfold pairQ pairW
 rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ hY)))]
 rw [←hprod]
 push_cast
 simp_rw [←Finset.prod_pow]
 simp_rw [hh]
 simp only [Finset.prod_mul_distrib]
abbrev GV (k n:ℕ):=Fin k ×ₗ Fin n
def gv {k n:ℕ} (i:Fin k) (a:Fin n):GV k n:=toLex (i,a)
def gp {k n:ℕ} (v:GV k n):Fin k:=(ofLex v).1
def x9u (k n:ℕ):Finset (GV k n × GV k n):=
   univ.filter (fun e=> gp e.1< gp e.2)
theorem xga {k n:ℕ} (i:Fin k) (a:Fin n):gp (gv i a)=i:=rfl
theorem xg4 {k n:ℕ} {M:Type*} [CommMonoid M] (f:GV k n→M) :
   (∏ v,f v)= ∏ i,∏ a,f (gv i a):=by
 have hh:=Equiv.prod_comp (toLex:Fin k × Fin n ≃ GV k n) f
 simpa [Fintype.prod_prod_type,gv] using hh.symm
theorem sumGV {k n:ℕ} (f:GV k n→ℝ) :
   (∑ v,f v)=∑ i,∑ a,f (gv i a):=by
 exact congrArg Multiplicative.toAdd (xg4 (fun v=> Multiplicative.ofAdd (f v)))
theorem xap {k n:ℕ} {M:Type*} [CommMonoid M] (f:GV k n→GV k n→M) :
   ∏ e∈x9u k n,f e.1 e.2= ∏ i,∏ j∈Ioi i,∏ a,∏ b,f (gv i a) (gv j b):=by
 classical
 unfold x9u
 rw [prod_filter,Fintype.prod_prod_type,xg4]
 apply prod_congr rfl
 intro i _
 change (∏ a,∏ y:GV k n,if gp (gv i a)< gp y then f (gv i a) y else 1)=_
 simp_rw [xg4 (k:=k) (n:=n) (fun y=> if _ then _ else _),xga]
 rw [prod_comm,←filter_lt_eq_Ioi (a:=i),prod_filter]
 apply prod_congr rfl
 intro j _
 by_cases h:i< j<;> simp [h]
theorem xg5 {k n:ℕ} (f:GV k n→GV k n→ℝ) :
   ∑ e∈x9u k n,f e.1 e.2= ∑ i,∑ j∈Ioi i,∑ a,∑ b,f (gv i a) (gv j b):=by
 have h:=xap (fun u v=> Multiplicative.ofAdd (f u v))
 simpa only [toAdd_prod,toAdd_ofAdd] using congrArg Multiplicative.toAdd h
theorem xg6 {k n:ℕ} (f:Fin k→Fin k→ℝ) :
   ∑ e∈x9u k n,f (gp e.1) (gp e.2)=(n:ℝ)^2*∑ i,∑ j∈Ioi i,f i j:=by
 rw [xg5 (fun u v:GV k n=> f (gp u) (gp v))]
 simp only [xga,la9,card_univ,lac,la4]
 simp_rw [← mul_assoc,← mul_sum]
 ring
theorem xgn {k n:ℕ} (e:GV k n × GV k n) (he:e∈x9u k n) :
   e.1≠e.2:=by
 intro h; have h':=(mem_filter.mp he).2
 rw [h] at h'; exact lt_irrefl _ h'
theorem xfz {k n:ℕ} (e:GV k n × GV k n) (he:e∈x9u k n) :
   gp e.1≠gp e.2:=(mem_filter.mp he).2.ne
theorem xgp (k n:ℕ):Fintype.card (GV k n)=k*n:=by
 rw [Fintype.card_congr (ofLex:GV k n ≃ Fin k × Fin n)]
 simp
theorem xb1 {M d:ℕ} {z:ℂ} (hd:d≤M) (hz:z^M=1) :
   z^(M-d)=(z^d)⁻¹:=by
 apply eq_inv_of_mul_eq_one_left
 rw [←pow_add,Nat.sub_add_cancel hd,hz]
noncomputable def x1n (m:ℕ) (u v:Fin (2*m)→ℂ):ℂ:=
 (∏ a,∏ b,(u a-v b))/((∏ a,u a)^m*(∏ b,v b)^m)
noncomputable def xce (m:ℕ) (u v:Fin (2*m)→ℂ):ℝ:=
 ∏ a,∏ b,‖u a-v b‖
theorem x6l (k m M:ℕ) (q:GV k (2*m)→ℂ)
   (hd:(k-1)*m≤M) (hper : ∀ v,q v^M=1) :
   (∏ e∈x9u k (2*m),(q e.1-q e.2))*(∏ v,q v^(M-(k-1)*m))=
   ∏ i,∏ j∈Ioi i,x1n m (fun a=> q (gv i a)) (fun b=> q (gv j b)):=by
 let X:=fun i:Fin k=> ∏ a,q (gv i a)
 rw [xap (fun u v:GV k (2*m)=> q u-q v),xg4]
 unfold x1n
 simp_rw [prod_div_distrib]
 change _=(∏ i,∏ j∈Ioi i,∏ a,∏ b,(q (gv i a)-q (gv j b)))/
     (∏ i,∏ j∈Ioi i,(X i)^m*(X j)^m)
 rw [xew (fun i=> (X i)^m),div_eq_mul_inv]
 congr 1
 simp_rw [xb1 hd (hper _),prod_inv_distrib,prod_pow]
 change ((∏ i,X i)^((k-1)*m))⁻¹=(((∏ i,X i)^m)^(k-1))⁻¹
 rw [←pow_mul,Nat.mul_comm m]
theorem xb6 (k m M:ℕ) (q:GV k (2*m)→ℂ) (hq : ∀ v,‖q v‖=1)
   (hd:(k-1)*m≤M) (hper : ∀ v,q v^M=1) :
   |((∏ e∈x9u k (2*m),(q e.1-q e.2))*(∏ v,q v^(M-(k-1)*m))).re| =
     ∏ e∈x9u k (2*m),‖q e.1-q e.2‖:=by
 rw [x6l k m M q hd hper,xap (fun u v:GV k (2*m)=> ‖q u-q v‖)]
 let W:=∏ i:Fin k,∏ j∈Ioi i,xce m (fun a=> q (gv i a)) (fun b=> q (gv j b))
 let Q:=∏ i:Fin k,∏ j∈Ioi i,x1n m (fun a=> q (gv i a)) (fun b=> q (gv j b))
 change |Q.re|=W
 have hsq:Q^2=(W:ℂ)^2:=by
   unfold Q W
   push_cast
   simp_rw [← prod_pow]
   apply prod_congr rfl
   intro i _
   apply prod_congr rfl
   intro j _
   have h:=xfe m (fun a=> q (gv i a)) (fun b=> q (gv j b))
     (fun a=> hq _) (fun b=> hq _)
   change (x1n m (fun a=> q (gv i a)) (fun b=> q (gv j b)))^2=
     (Complex.ofReal (xce m (fun a=> q (gv i a)) (fun b=> q (gv j b))))^2 at h
   exact h
 have hW:0≤W:=by unfold W xce; positivity
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
 · rw [h,Complex.ofReal_re,abs_of_nonneg hW]
 · rw [h,Complex.neg_re,Complex.ofReal_re,abs_neg,abs_of_nonneg hW]
theorem xeb {k n M:ℕ} (q:GV k n→ℂ) (hq : ∀ v,‖q v‖=1)
   (he:Even n) (hd:(k-1)*n/2≤M) (hper : ∀ v,q v^M=1) :
   |((∏ e∈x9u k n,(q e.1-q e.2))*(∏ v,q v^(M-(k-1)*n/2))).re| =
     ∏ e∈x9u k n,‖q e.1-q e.2‖:=by
 obtain ⟨m,hm⟩:=he
 have hn:n=2*m:=by omega
 clear hm
 subst n
 have hd' : (k-1)*(2*m)/2=(k-1)*m:=by
   rw [show (k-1)*(2*m)=((k-1)*m)*2 by ring]
   simp
 rw [hd'] at hd ⊢
 exact xb6 k m M q hq hd hper
end Astra2.GaussianMass
end
section
namespace x1
open Finset Real Complex
theorem xgg (t:ℝ):(phase t).im=Real.sin t:=by
 unfold phase
 rw [mul_comm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
 simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
 ring
theorem xck (x y:ℝ) :
   phase x-phase y=phase ((x+y)/2)*Complex.I*((2*Real.sin ((x-y)/2):ℝ):ℂ):=by
 have E1:phase ((x+y)/2)*phase ((x-y)/2)=phase x:=by rw [x3s]; congr 1; ring
 have E2:phase ((x+y)/2)*phase (-((x-y)/2))=phase y:=by rw [x3s]; congr 1; ring
 rw [← E1,← E2,← mul_sub]
 rw [mul_assoc]
 congr 1
 apply Complex.ext
 · simp only [Complex.sub_re,xfp,Real.cos_neg,sub_self,Complex.mul_re,Complex.I_re,
     Complex.ofReal_re,Complex.I_im,Complex.ofReal_im]
   ring
 · simp only [Complex.sub_im,xgg,Real.sin_neg,Complex.mul_im,Complex.I_re,
     Complex.ofReal_re,Complex.I_im,Complex.ofReal_im]
   ring
theorem xg3 {I:Type*} (s:Finset I) (t:I→ℝ) :
   (∏ i∈s,phase (t i))=phase (∑ i∈s,t i):=by
 classical
 induction s using Finset.induction_on with
 | empty=> simp [phase]
 | insert i s hi ih=> rw [prod_insert hi,sum_insert hi,ih,x3s]
noncomputable def x76 (m:ℕ) (u v:Fin (2*m)→ℝ):ℂ:=
 (∏ a,∏ b,(phase (u a)-phase (v b)))/((∏ a,phase (u a))^m*(∏ b,phase (v b))^m)
theorem x77 (m:ℕ) (u v:Fin (2*m)→ℝ) :
   x76 m u v=Complex.ofReal (∏ a,∏ b,2*Real.sin ((u a-v b)/2)):=by
 classical
 let P:ℂ:=(∏ a,phase (u a))^m*(∏ b,phase (v b))^m
 have hp:P≠0:=by
   unfold P
   exact mul_ne_zero (pow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _=>by exact norm_ne_zero_iff.mp (by rw [x2j]; norm_num))))
     (pow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _=>by exact norm_ne_zero_iff.mp (by rw [x2j]; norm_num))))
 have E1:(∏ a,∏ b,phase ((u a+v b)/2))=P:=by
   dsimp [P]
   simp_rw [xg3]
   rw [x5s,x5s,x3s]
   apply congrArg phase
   simp_rw [add_div,la5]
   simp only [la9,card_univ,la4,lac]
   simp_rw [← sum_div]
   push_cast
   ring_nf
   rw [← mul_sum]
 have E2:(∏ _a:Fin (2*m),∏ _b:Fin (2*m),Complex.I)=1:=by
   simp only [prod_const,card_univ,lac,← pow_mul]
   rw [show 2*m*(2*m)=4*(m*m) by ring,pow_mul,show Complex.I^4=1 by norm_num [pow_succ,Complex.I_mul_I],one_pow]
 have E3:(∏ a:Fin (2*m),∏ b:Fin (2*m),((2*Real.sin ((u a-v b)/2):ℝ):ℂ))=
     Complex.ofReal (∏ a:Fin (2*m),∏ b:Fin (2*m),2*Real.sin ((u a-v b)/2)):=by
   simp_rw [Complex.ofReal_prod]
 unfold x76
 change _/P=_
 rw [div_eq_iff hp]
 calc
   _= ∏ a:Fin (2*m),∏ b:Fin (2*m),
       (phase ((u a+v b)/2)*Complex.I*((2*Real.sin ((u a-v b)/2):ℝ):ℂ)):=by
     exact prod_congr rfl fun a _=>prod_congr rfl fun b _=>xck (u a) (v b)
   _=_:=by
     simp_rw [prod_mul_distrib]
     rw [E1,E2,mul_one,E3]
     simp_rw [prod_mul_distrib]
     ring
theorem x8g (m:ℕ) (u v:Fin (2*m)→ℝ)
   (huv : ∀ a b,0<u a-v b ∧ u a-v b<2*Real.pi) :
   0<(x76 m u v).re:=by
 rw [x77,Complex.ofReal_re]
 apply prod_pos
 intro a ha
 apply prod_pos
 intro b hb
 have h:=huv a b
 exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2]))
theorem x7t (m:ℕ) (u v:Fin (2*m)→ℝ)
   (huv : ∀ a b,0<v b-u a ∧ v b-u a<2*Real.pi) :
   0<(x76 m u v).re:=by
 rw [x77,Complex.ofReal_re]
 apply prod_pos
 intro a ha
 have E:(∏ b:Fin (2*m),2*Real.sin ((u a-v b)/2))=
     ∏ b:Fin (2*m),2*Real.sin ((v b-u a)/2):=by
   calc
     _= ∏ b:Fin (2*m),(-1:ℝ)*(2*Real.sin ((v b-u a)/2)):=by
       apply prod_congr rfl
       intro b hb
       rw [show (u a-v b)/2=-((v b-u a)/2) by ring,Real.sin_neg]
       ring
     _=_:=by
       rw [prod_mul_distrib,prod_const,card_univ,lac,pow_mul]
       norm_num
 rw [E]
 apply prod_pos
 intro b hb
 have h:=huv a b
 exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2]))
theorem xe6 (m:ℕ) (u v:Fin (2*m)→ℝ)
   (h:(∀ a b,0<u a-v b ∧ u a-v b<2*Real.pi) ∨
     (∀ a b,0<v b-u a ∧ v b-u a<2*Real.pi)) :
   0<(x76 m u v).re:=h.elim (x8g m u v) (x7t m u v)
end x1
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def z5 (t:qC):ℂ:=x1.phase (xj t)
theorem x2f (t:ℝ):z5 (t:qC)=x1.phase t:=by
 unfold z5
 have H0:x1.cd (xj (t:qC)) t=0:=by
   unfold x1.cd
   rw [AddCircle.coe_sub,xw,sub_self,norm_zero]
 have H:=x1.xdd (xj (t:qC)) t
 rw [H0,zero_div,Real.sin_zero,mul_zero] at H
 exact sub_eq_zero.mp (norm_eq_zero.mp H)
theorem x7c (x y:qC) : ‖z5 x-z5 y‖=2*Real.sin (‖x-y‖/2):=by
 unfold z5
 rw [x1.xdd,qzg]
theorem xfj (t:qC) : ‖z5 t‖=1:=x1.x2j _
theorem x7d (x y:qC) : ‖x-y‖≤Real.pi:=by
 rw [← qzg]
 exact x1.x63 _ _
noncomputable def qz9 (x y:qC):ℝ:=x2.ell ‖x-y‖
theorem xby (x y:qC):qz9 x y=qz9 y x:=by
 unfold qz9
 rw [← neg_sub x y,norm_neg]
noncomputable def z0 {k:ℕ} {A:Type*} [Fintype A] (z:Fin k→A→qC):ℝ:=
 ∏ i:Fin k,∏ j∈Ioi i,∏ a:A,∏ b:A,‖z5 (z i a)-z5 (z j b)‖
theorem x3k {k:ℕ} {A:Type*} [Fintype A]
   (z:Fin k→A→qC) (hW:0<z0 z) :
   ∀ i j,i≠j→∀ a b,0<‖z i a-z j b‖:=by
 classical
 intro i j hij a b
 by_contra H
 have He:z i a=z j b:=sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_not_gt H) (norm_nonneg _)))
 unfold z0 at hW
 rcases lt_or_gt_of_ne hij with h|h
 · have H0 : ‖z5 (z i a)-z5 (z j b)‖=0:=by rw [He,sub_self,norm_zero]
   have H1:(∏ b:A,‖z5 (z i a)-z5 (z j b)‖)=0:=prod_eq_zero (mem_univ b) H0
   have H2:(∏ a:A,∏ b:A,‖z5 (z i a)-z5 (z j b)‖)=0:=prod_eq_zero (mem_univ a) H1
   have H3:(∏ j∈Ioi i,∏ a:A,∏ b:A,‖z5 (z i a)-z5 (z j b)‖)=0:=prod_eq_zero (mem_Ioi.mpr h) H2
   rw [prod_eq_zero (mem_univ i) H3] at hW
   linarith
 · have H0 : ‖z5 (z j b)-z5 (z i a)‖=0:=by rw [He,sub_self,norm_zero]
   have H1:(∏ a:A,‖z5 (z j b)-z5 (z i a)‖)=0:=prod_eq_zero (mem_univ a) H0
   have H2:(∏ b:A,∏ a:A,‖z5 (z j b)-z5 (z i a)‖)=0:=prod_eq_zero (mem_univ b) H1
   have H3:(∏ i∈Ioi j,∏ b:A,∏ a:A,‖z5 (z j b)-z5 (z i a)‖)=0:=prod_eq_zero (mem_Ioi.mpr h) H2
   rw [prod_eq_zero (mem_univ j) H3] at hW
   linarith
theorem x3a {k:ℕ} {A:Type*} [Fintype A]
   (z:Fin k→A→qC) (H : ∀ i j,i≠j→∀ a b,0<‖z i a-z j b‖) :
   0<z0 z ∧
   Real.log (z0 z)=
     -(∑ i:Fin k,∑ j∈Ioi i,∑ a:A,∑ b:A,qz9 (z i a) (z j b)):=by
 classical
 have Hpos (i j:Fin k) (h:i<j) (a b:A):0<‖z5 (z i a)-z5 (z j b)‖:=by
   rw [x7c]
   have E:=H i j h.ne a b
   have Hπ:=x7d (z i a) (z j b)
   exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [la6]))
 have hW:0<z0 z:=by
   unfold z0
   exact prod_pos fun i _=>prod_pos fun j hj=>prod_pos fun a _=>prod_pos fun b _=>Hpos i j (mem_Ioi.mp hj) a b
 refine ⟨hW,?_⟩
 unfold z0 qz9 x2.ell
 rw [Real.log_prod (fun i _=>ne_of_gt (prod_pos fun j hj=>prod_pos fun a _=>prod_pos fun b _=>Hpos i j (mem_Ioi.mp hj) a b))]
 have E (i:Fin k) :
     Real.log (∏ j∈Ioi i,∏ a:A,∏ b:A,‖z5 (z i a)-z5 (z j b)‖)=
     ∑ j∈Ioi i,∑ a:A,∑ b:A,Real.log (2*Real.sin (‖z i a-z j b‖/2)):=by
   rw [Real.log_prod (fun j hj=>ne_of_gt (prod_pos fun a _=>prod_pos fun b _=>Hpos i j (mem_Ioi.mp hj) a b))]
   apply la2 rfl
   intro j hj
   rw [Real.log_prod (fun a _=>ne_of_gt (prod_pos fun b _=>Hpos i j (mem_Ioi.mp hj) a b))]
   apply la2 rfl
   intro a ha
   rw [Real.log_prod (fun b _=>ne_of_gt (Hpos i j (mem_Ioi.mp hj) a b))]
   simp_rw [x7c]
 simp_rw [E,sum_neg_distrib,neg_neg]
theorem x67 {k:ℕ} {A:Type*} [Fintype A] [Nonempty A]
   (z:Fin k→A→qC) (σ:ℝ) (hσ:0<σ) (hσπ:σ<Real.pi)
   (H : ∀ i j,i≠j→∀ a b,0<‖z i a-z j b‖) :
   Real.log (z0 z)≤(Fintype.card A:ℝ)^2*((k:ℝ)/2*Real.log k-z1 z σ):=by
 classical
 let f:Fin k→Fin k→ℝ:=fun i j=>if i=j then 0 else
   ∑ a:A,∑ b:A,xm σ (z i a) (z j b)
 have hs (i j:Fin k):f i j=f j i:=by
   by_cases h:i=j
   · subst j;rfl
   · simp only [f,if_neg h,if_neg (Ne.symm h)]
     rw [sum_comm]
     exact la2 rfl fun a _=>la2 rfl fun b _=>x85 σ _ _
 have HE:=x4.qzh f (by intro i;simp [f]) hs
 have HE' : (∑ i:Fin k,∑ j∈Ioi i,f i j)=∑ i:Fin k,∑ j∈Ioi i,∑ a:A,∑ b:A,xm σ (z i a) (z j b):=by
   exact la2 rfl fun i _=>la2 rfl fun j hj=>if_neg (mem_Ioi.mp hj).ne
 rw [HE'] at HE
 have HD:=qzn z σ
 change z1 z σ=(k:ℝ)/2*Real.log k+(∑ i:Fin k,∑ j:Fin k,f i j)/((Fintype.card A:ℝ)^2*2) at HD
 rw [HE] at HD
 have hn:0<(Fintype.card A:ℝ):=by exact_mod_cast Fintype.card_pos
 have HH:=(x3a z H).2
 have HB:(∑ i:Fin k,∑ j∈Ioi i,∑ a:A,∑ b:A,xm σ (z i a) (z j b))≤
     ∑ i:Fin k,∑ j∈Ioi i,∑ a:A,∑ b:A,qz9 (z i a) (z j b):=by
   refine la3 fun i _=>la3 fun j hj=>la3 fun a _=>la3 fun b _=>?_
   apply x2.x5o hσ hσπ
   exact ⟨H i j (mem_Ioi.mp hj).ne a b,by linarith [x7d (z i a) (z j b),la6]⟩
 rw [HH,HD]
 have E:(Fintype.card A:ℝ)^2*((k:ℝ)/2*Real.log k-((k:ℝ)/2*Real.log k+
     2*(∑ i:Fin k,∑ j∈Ioi i,∑ a:A,∑ b:A,xm σ (z i a) (z j b))/((Fintype.card A:ℝ)^2*2)))=
     -(∑ i:Fin k,∑ j∈Ioi i,∑ a:A,∑ b:A,xm σ (z i a) (z j b)):=by field_simp [hn.ne'];ring
 rw [E]
 linarith only [HB]
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def z9 {k:ℕ} {A:Type*} [Fintype A]
   (z:Fin k→A→qC) (i j:Fin k):ℝ:=
 if i=j then 0 else ∑ a:A,∑ b:A,qz9 (z i a) (z j b)
theorem x2d {k:ℕ} {A:Type*} [Fintype A]
   (z:Fin k→A→qC) (i j:Fin k) :
   z9 z i j=z9 z j i:=by
 classical
 by_cases H:i=j
 · subst j;rfl
 · simp only [z9,if_neg H,if_neg (Ne.symm H)]
   rw [sum_comm]
   exact la2 rfl fun a _=>la2 rfl fun b _=>xby _ _
noncomputable def qzm {k:ℕ} {A:Type*} [DecidableEq A]
   (z:Fin k→A→qC) (i:Fin k) (a:A) (t:qC):Fin k→A→qC:=
 Function.update z i (Function.update (z i) a t)
theorem x4b {k:ℕ} {A:Type*} [Fintype A]
   (z:Fin k→A→qC) (H : ∀ i j,i≠j→∀ a b,0<‖z i a-z j b‖) :
   Real.log (z0 z)= -x5.qzt univ (z9 z):=by
 have E:=x4.qzh (z9 z)
   (by intro i;simp [z9]) (x2d z)
 have E' : (∑ i:Fin k,∑ j∈Ioi i,z9 z i j)=
   ∑ i:Fin k,∑ j∈Ioi i,∑ a:A,∑ b:A,qz9 (z i a) (z j b):=
     la2 rfl fun i _=>la2 rfl fun j hj=>if_neg (mem_Ioi.mp hj).ne
 rw [E'] at E
 rw [(x3a z H).2]
 unfold x5.qzt
 rw [E]
 ring
theorem x3g {k:ℕ} {A:Type*} [DecidableEq A]
   (z:Fin k→A→qC) (i:Fin k) (a:A) (t:qC)
   (H : ∀ j l,j≠l→∀ a b,0<‖z j a-z l b‖) (Ht : ∀ j b,j≠i→0<‖t-z j b‖) :
   ∀ j l,j≠l→∀ b d,0<‖qzm z i a t j b-qzm z i a t l d‖:=by
 classical
 intro j l hjl b d
 by_cases hj:j=i
 · subst j
   have hl:=Ne.symm hjl
   by_cases hb:b=a
   · subst b
     simpa [qzm,laa hl,Function.update_self] using Ht l d hl
   · simpa [qzm,laa hl,laa hb,Function.update_self] using H i l hjl b d
 · by_cases hl:l=i
   · subst l
     by_cases hd:d=a
     · subst d
       have HH:=Ht j b hj
       rw [← neg_sub (z j b) t,norm_neg] at HH
       simpa [qzm,laa hj,Function.update_self] using HH
     · simpa [qzm,laa hj,laa hd,Function.update_self] using H j i hjl b d
   · simpa [qzm,laa hj,laa hl] using H j l hjl b d
theorem x59 {k:ℕ} {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (z:Fin k→A→qC) (i:Fin k) (a:A) (t:qC)
   (H : ∀ j l,j≠l→∀ a b,0<‖z j a-z l b‖) (Ht : ∀ j b,j≠i→0<‖t-z j b‖) :
   Real.log (z0 (qzm z i a t))-Real.log (z0 z)=
     (Fintype.card A:ℝ)*(qz0 z i (z i a)-qz0 z i t):=by
 classical
 let S:=(univ:Finset (Fin k)).erase i
 let v:=qzm z i a t
 have Hv:=x3g z i a t H Ht
 have Hset:insert i S=univ:=insert_erase (mem_univ i)
 have HI:=x5.x1r S (z9 v) (by intro j;simp [z9]) (x2d v) i (by simp [S])
 have HJ:=x5.x1r S (z9 z) (by intro j;simp [z9]) (x2d z) i (by simp [S])
 rw [Hset] at HI HJ
 change Real.log (z0 v)-Real.log (z0 z)=_
 rw [x4b v Hv,x4b z H,HI,HJ]
 have HS:x5.qzt S (z9 v)=x5.qzt S (z9 z):=by
   unfold x5.qzt
   apply congrArg (fun q:ℝ=>q/2)
   apply la2 rfl
   intro j hj
   apply la2 rfl
   intro l hl
   have Hj:v j=z j:=laa (mem_erase.mp hj).1 _ _
   have Hl:v l=z l:=laa (mem_erase.mp hl).1 _ _
   simp [z9,Hj,Hl]
 rw [HS]
 have Hpart (j:Fin k) (hj:j∈S) :
     z9 z i j-z9 v i j=
       ∑ b:A,(qz9 (z i a) (z j b)-qz9 t (z j b)):=by
   have Hji:=(mem_erase.mp hj).1
   have Vi:v i=Function.update (z i) a t:=by simp [v,qzm]
   have Vj:v j=z j:=laa Hji _ _
   simp only [z9,if_neg (Ne.symm Hji),Vi,Vj]
   have E1:=sum_erase_add (s:=univ) (a:=a) (f:=fun b:A=>∑ d:A,qz9 (z i b) (z j d)) (mem_univ a)
   have E2:=sum_erase_add (s:=univ) (a:=a) (f:=fun b:A=>∑ d:A,qz9 (Function.update (z i) a t b) (z j d)) (mem_univ a)
   rw [← E1,← E2,Function.update_self]
   have HE:(∑ b∈univ.erase a,∑ d:A,qz9 (Function.update (z i) a t b) (z j d))=
       ∑ b∈univ.erase a,∑ d:A,qz9 (z i b) (z j d):=
     la2 rfl fun b hb=>la2 rfl fun d _=>by rw [laa (mem_erase.mp hb).1]
   rw [HE,lad]
   ring
 have HE:(∑ j∈S,z9 z i j)-(∑ j∈S,z9 v i j)=
   ∑ j∈S,∑ b:A,(qz9 (z i a) (z j b)-qz9 t (z j b)):=by rw [← lad];exact la2 rfl Hpart
 have hn:0<(Fintype.card A:ℝ):=by exact_mod_cast Fintype.card_pos
 unfold qz0
 simp only [← sum_div,← sub_div,qz9] at HE ⊢
 rw [← mul_div_assoc,mul_div_cancel_left₀ _ hn.ne']
 simp_rw [lad] at HE
 dsimp [S] at HE ⊢
 linarith only [HE]
theorem x6n {k:ℕ} {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (z:Fin k→A→qC) (i:Fin k) (a:A) (t:qC) (L:ℝ)
   (H : ∀ j l,j≠l→∀ a b,0<‖z j a-z l b‖) (Ht : ∀ j b,j≠i→0<‖t-z j b‖)
   (hL:0<L) (hlocal:z0 (qzm z i a t)≤L*z0 z) :
   qz0 z i (z i a)≤qz0 z i t+Real.log L/(Fintype.card A:ℝ):=by
 have hp:=(x3a (qzm z i a t) (x3g z i a t H Ht)).1
 have hW:=(x3a z H).1
 have H1:=Real.log_le_log hp hlocal
 rw [Real.log_mul hL.ne' hW.ne'] at H1
 have HC:=x59 z i a t H Ht
 have H2:(Fintype.card A:ℝ)*(qz0 z i (z i a)-qz0 z i t)≤Real.log L:=by linarith only [H1,HC]
 have hn:0<(Fintype.card A:ℝ):=by exact_mod_cast Fintype.card_pos
 have H3:qz0 z i (z i a)-qz0 z i t≤Real.log L/(Fintype.card A:ℝ):=(le_div_iff₀ hn).mpr (by rw [mul_comm];exact H2)
 linarith
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
open Astra2.GaussianMass
theorem x47 {m:ℕ} (u v:Fin (2*m)→qC) (d e:qC) (h:ℝ)
   (hh:0<h) (hsep:9*h/10<‖d-e‖)
   (hu : ∀ a,‖u a-d‖≤h/4) (hv : ∀ a,‖v a-e‖≤h/4) :
   ∃ R:ℝ,0<R ∧ x1n m (fun a=>z5 (u a)) (fun b=>z5 (v b))=(R:ℂ):=by
 let t:=xj (d-e)
 let q:=xj e
 let U:=fun a=>q+t+xp (u a-d)
 let V:=fun b=>q+xp (v b-e)
 have EU (a:Fin (2*m)):(U a:qC)=u a:=by
   unfold U q t
   rw [AddCircle.coe_add,AddCircle.coe_add,xw,xw,x14]
   abel
 have EV (b:Fin (2*m)):(V b:qC)=v b:=by
   unfold V q
   rw [AddCircle.coe_add,xw,x14]
   abel
 have HU (a:Fin (2*m)):z5 (u a)=x1.phase (U a):=by rw [← EU a,x2f]
 have HV (b:Fin (2*m)):z5 (v b)=x1.phase (V b):=by rw [← EV b,x2f]
 have ht:=xr (d-e)
 have H:=zj d e t ⟨ht.1,ht.2.le⟩ (xw _)
 have Ht : ‖d-e‖≤t:=H ▸ min_le_left _ _
 have Ht' : ‖d-e‖≤2*Real.pi-t:=H ▸ min_le_right _ _
 have Hd (a b:Fin (2*m)):0<U a-V b ∧ U a-V b<2*Real.pi:=by
   have H1:=hu a
   have H2:=hv b
   rw [qzf] at H1 H2
   have H1':=abs_le.mp H1
   have H2':=abs_le.mp H2
   dsimp [U,V]
   constructor<;> linarith only [H1'.1,H1'.2,H2'.1,H2'.2,Ht,Ht',hh,hsep]
 let R:ℝ:=∏ a:Fin (2*m),∏ b:Fin (2*m),2*Real.sin ((U a-V b)/2)
 have HR:0<R:=prod_pos fun a _=>prod_pos fun b _=>mul_pos (by norm_num)
   (Real.sin_pos_of_pos_of_lt_pi (by linarith [(Hd a b).1]) (by linarith [(Hd a b).2]))
 refine ⟨R,HR,?_⟩
 have E:=x1.x77 m U V
 change x1.x76 m U V=(R:ℂ) at E
 unfold x1n x1.x76 at*
 simp_rw [HU,HV]
 exact E
theorem x3w {k n M:ℕ} [NeZero n]
   (z:Fin k→Fin n→qC) (d:Fin k→qC) (h:ℝ)
   (he:Even n) (hm:(k-1)*n/2≤M)
   (hper : ∀ i a,(z5 (z i a))^M=1)
   (hh:0<h) (hsep : ∀ i j,i≠j→9*h/10<‖d i-d j‖)
   (hz : ∀ i a,‖z i a-d i‖≤h/4) :
   let q:=fun v:GV k n=>z5 (z (ofLex v).1 (ofLex v).2)
   0<((∏ e∈x9u k n,(q e.1-q e.2))*(∏ v,q v^(M-(k-1)*n/2))).re:=by
 obtain ⟨m,hm0⟩:=he
 have hn:n=2*m:=by omega
 clear hm0
 subst n
 intro q
 have hm' : (k-1)*(2*m)/2=(k-1)*m:=by rw [show (k-1)*(2*m)=((k-1)*m)*2 by ring];simp
 rw [hm'] at hm ⊢
 have hp (v:GV k (2*m)):q v^M=1:=hper _ _
 rw [x6l k m M q hm hp]
 classical
 have H (i j:Fin k) (hij:i<j) :
     ∃ R:ℝ,0<R ∧ x1n m (fun a=>q (gv i a)) (fun b=>q (gv j b))=(R:ℂ):=
   x47 (z i) (z j) (d i) (d j) h hh (hsep i j hij.ne) (hz i) (hz j)
 have E (i j:Fin k) (hij:j∈Ioi i) :
     x1n m (fun a=>q (gv i a)) (fun b=>q (gv j b))=
     ((x1n m (fun a=>q (gv i a)) (fun b=>q (gv j b))).re:ℂ):=by
   obtain ⟨R,hR,HR⟩:=H i j (mem_Ioi.mp hij)
   rw [HR,Complex.ofReal_re]
 have Epos (i j:Fin k) (hij:j∈Ioi i) :
     0<(x1n m (fun a=>q (gv i a)) (fun b=>q (gv j b))).re:=by
   obtain ⟨R,hR,HR⟩:=H i j (mem_Ioi.mp hij)
   rwa [HR,Complex.ofReal_re]
 have EF:(∏ i:Fin k,∏ j∈Ioi i,x1n m (fun a=>q (gv i a)) (fun b=>q (gv j b)))=
   ((∏ i:Fin k,∏ j∈Ioi i,(x1n m (fun a=>q (gv i a)) (fun b=>q (gv j b))).re):ℝ):=by
   push_cast
   exact prod_congr rfl fun i _=>prod_congr rfl (E i)
 rw [EF,Complex.ofReal_re]
 exact prod_pos fun i _=>prod_pos fun j hj=>Epos i j hj
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
open Astra2.GaussianMass
noncomputable def zv {k n M:ℕ} (x:GV k n→Fin M):ℝ:=
 let q:=fun v=>x1.phase (xs M (x v))
 ((∏ e∈x9u k n,(q e.1-q e.2))*(∏ v,q v^(M-(k-1)*n/2))).re
noncomputable def zu {k n M:ℕ} (x:GV k n→Fin M):Fin k→Fin n→qC:=
 fun i a=>(xs M (x (gv i a)):qC)
theorem xag {M:ℕ} (hM:0<M) (b:Fin M):x1.phase (xs M b)^M=1:=by
 rw [x1.x5s]
 unfold xs
 rw [show (M:ℝ)*(2*Real.pi/(M:ℝ)*(b.val:ℝ))=2*Real.pi*(b.val:ℝ) by
   field_simp [show (M:ℝ)≠0 by exact_mod_cast hM.ne']]
 exact_mod_cast x1.x8f (b.val:ℤ)
theorem xah {k n M:ℕ} (x:GV k n→Fin M) (hM:0<M) (he:Even n) (hd:(k-1)*n/2≤M) :
   |zv x|=z0 (zu x):=by
 unfold zv
 let q:=fun v=>x1.phase (xs M (x v))
 have HQ : ∀ v,‖q v‖=1:=fun v=>x1.x2j _
 have HP : ∀ v,q v^M=1:=fun v=>xag hM (x v)
 have H:=xeb q HQ he hd HP
 change _=z0 (zu x)
 rw [H]
 unfold z0 zu
 simp_rw [x2f]
 exact xap (fun u v=>‖q u-q v‖)
theorem xbe {k n M:ℕ} (x:GV k n→Fin M) (i:Fin k) (a:Fin n) (b:Fin M) :
   zu (Function.update x (gv i a) b)=
     qzm (zu x) i a (xs M b:qC):=by
 classical
 funext j u
 by_cases hj:j=i
 · subst j
   by_cases hu:u=a
   · subst u;simp [zu,qzm]
   · have Hne:gv i u≠gv i a:=by
       intro H
       exact hu (congrArg (fun v:GV k n=>(ofLex v).2) H)
     simp [zu,qzm,laa Hne,laa hu]
 · have Hne:gv j u≠gv i a:=by
     intro H;exact hj (congrArg (fun v:GV k n=>(ofLex v).1) H)
   simp [zu,qzm,laa Hne,laa hj]
theorem x44 {k n M:ℕ} [NeZero n] (x:GV k n→Fin M)
   (hM:0<M) (he:Even n) (hd:(k-1)*n/2≤M) (d:Fin k→qC) (h:ℝ)
   (hh:0<h) (hsep : ∀ i j,i≠j→9*h/10<‖d i-d j‖)
   (hz : ∀ i a,‖zu x i a-d i‖≤h/4) :
   0<zv x:=by
 have Hper (i:Fin k) (a:Fin n):(z5 (zu x i a))^M=1:=by
   unfold zu
   rw [x2f]
   exact xag hM (x (gv i a))
 have H:=x3w (M:=M) (zu x) d h he hd Hper hh hsep hz
 unfold zv
 simpa [zu,x2f,gv] using H
end x3
end
section
namespace x3
open Real
theorem x8d (n:ℝ) (hn:(10:ℝ)^40≤n) :
   0≤Real.log n ∧ Real.log n≤2*Real.sqrt n ∧ Real.log n/n≤2/10^20:=by
 have hn0:0<n:=by linarith
 have hn1:1≤n:=by linarith
 have hs:0<Real.sqrt n:=Real.sqrt_pos.2 hn0
 have Hsq:=Real.sq_sqrt hn0.le
 have H1:=Real.log_le_sub_one_of_pos hs
 have E:Real.log n=2*Real.log (Real.sqrt n):=by
   conv_lhs=> rw [← Hsq,Real.log_pow]
   norm_num
 have Hlog:Real.log n≤2*Real.sqrt n:=by linarith only [E,H1]
 have HS:(10:ℝ)^20≤Real.sqrt n:=by
   have H:=Real.sqrt_le_sqrt hn
   have E0:Real.sqrt ((10:ℝ)^40)=(10:ℝ)^20:=by
     rw [show (10:ℝ)^40=((10:ℝ)^20)^2 by norm_num,Real.sqrt_sq (by positivity)]
   rwa [E0] at H
 refine ⟨Real.log_nonneg hn1,Hlog,?_⟩
 have H2:=la7 Hlog hn0.le
 have E2:2*Real.sqrt n/n=2/Real.sqrt n:=by
   field_simp [hs.ne',hn0.ne']
   linarith only [Hsq]
 rw [E2] at H2
 exact H2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) HS)
theorem xaj (k n:ℕ) (hk:4≤k) (hn:10^40≤n) (hw:10^44*k≤n^2) :
   let M:=(k*n)^2+k*n
   let L:=4*((k*n:ℕ):ℝ)*M
   0<L ∧ Real.log L/(n:ℝ)≤1/10^6:=by
 intro M L
 have K:(4:ℝ)≤k:=by exact_mod_cast hk
 have N:(10:ℝ)^40≤n:=by exact_mod_cast hn
 have N1:1≤(n:ℝ):=by linarith
 have N0:0<(n:ℝ):=by linarith
 have KW:(k:ℝ)≤(n:ℝ)^2:=by
   have H:(10:ℝ)^44*k≤(n:ℝ)^2:=by exact_mod_cast hw
   linarith only [H,K]
 have Hkn:((k*n:ℕ):ℝ)≤(n:ℝ)^3:=by push_cast;have H:=la1 KW N0.le;nlinarith only [H]
 have HM:(M:ℝ)≤2*(n:ℝ)^6:=by
   dsimp [M]
   push_cast
   have H1:=pow_le_pow_left₀ (by positivity:0<(0:ℝ)+(k:ℝ)*n).le (by simpa using Hkn) 2
   have H2:(n:ℝ)^3≤(n:ℝ)^6:=by
     have H3:1≤(n:ℝ)^3:=one_le_pow₀ N1
     nlinarith only [la1 H3 (by positivity:0≤(n:ℝ)^3)]
   push_cast at Hkn
   simp only [zero_add] at H1
   nlinarith only [Hkn,H1,H2]
 have HL0:0<L:=by dsimp [L,M];positivity
 have HL:L≤8*(n:ℝ)^9:=by
   dsimp [L]
   have H:=mul_le_mul Hkn HM (by positivity:0≤(M:ℝ)) (by positivity:0≤(n:ℝ)^3)
   nlinarith only [H]
 have Hlog:=Real.log_le_log HL0 HL
 rw [Real.log_mul (by norm_num:(8:ℝ)≠0) (pow_ne_zero _ N0.ne'),Real.log_pow] at Hlog
 have H8:Real.log 8≤3*Real.log (n:ℝ):=by
   rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
   have H:=Real.log_le_log (by norm_num:(0:ℝ)<2) (show (2:ℝ)≤n by linarith)
   norm_num at H ⊢
   linarith only [H]
 have Hlog' : Real.log L≤12*Real.log (n:ℝ):=by norm_num at Hlog;linarith only [Hlog,H8]
 have Hdiv:=la7 Hlog' N0.le
 have Hsmall:=(x8d n N).2.2
 rw [mul_div_assoc] at Hdiv
 refine ⟨HL0,?_⟩
 linarith only [Hdiv,Hsmall]
end x3
end
section
namespace x3
open Finset
open scoped BigOperators
open Astra2.GaussianMass
theorem x45 {k n:ℕ} [NeZero k] [NeZero n]
   (hk:4≤k) (he:Even n) (size:10^40≤n) (width:10^44*k≤n^2) :
   let M:=(k*n)^2+k*n
   let L:=4*((k*n:ℕ):ℝ)*M
   ∀ x:GV k n→Fin M,
   zv x<0 →
   (∀ i b,|zv (Function.update x i b)|≤L*|zv x|) →
   let z:=zu x
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   let r:=h/10^8
   ∃ (c:Fin k→qC) (G:Finset (Fin k)),
     let w:=fun i=>xt (z i) (c i) r
     let D0:=z1 w σ
     1/10^27≤D0 ∧
     (∀ i t,zi (z i) r (c i)≤zi (z i) r t) ∧
     (∀ i,∑ a∈xq (z i) (c i) r,xp (z i a-c i)=0) ∧
     (∑ i:Fin k,(1-z2 (z i) (c i) r))≤3*10^25*D0 ∧
     ((k:ℝ)-(G.card:ℝ))≤4*10^26*D0 ∧
     (∀ i∈G,1/2≤z2 (z i) (c i) r) ∧
     (∀ i∈G,∀ j∈G,i≠j→h/2<‖c i-c j‖) ∧
     (∀ i∈G,∃ j∈G,i≠j ∧ ‖c i-c j‖≤4*h) ∧
     Real.log |zv x| ≤
       (n:ℝ)^2*((k:ℝ)/2*Real.log k-(99/100*D0+qzk z c r G)):=by
 classical
 intro M L x hneg hlocal z h σ r
 have hn:0<n:=by omega
 have hM:0<M:=by dsimp [M];positivity
 have hd:(k-1)*n/2≤M:=by
   have H:=Nat.mul_le_mul_right n (Nat.sub_le k 1)
   have H' : (k-1)*n/2≤k*n:=(Nat.div_le_self _ _).trans H
   exact H'.trans (by dsimp [M];omega)
 have hh:0<h:=by dsimp [h];positivity
 have hσ:0<σ:=by dsimp [σ];positivity
 have hσπ:σ<Real.pi:=by
   have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
   have Hh:h≤Real.pi/2:=by
     dsimp [h]
     apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
     nlinarith only [la1 Hk Real.pi_pos.le]
   dsimp [σ]
   linarith [la6]
 have HW : |zv x|=z0 z:=xah x hM he hd
 have hW:0<z0 z:=by rw [← HW];exact abs_pos.mpr hneg.ne
 have Hnoc:=x3k z hW
 obtain ⟨c,G,hD0,hmin,hm,ho,hG,hp,hsep,hnear,HA⟩:=x5x hk z
 let w:=fun i=>xt (z i) (c i) r
 let D0:=z1 w σ
 have Hlarge:1/10^27≤D0:=by
   by_contra Hsmall
   have Hsmall':=lt_of_not_ge Hsmall
   obtain ⟨HG,Hsep⟩:=x5e c G h D0 Hsmall' hG hsep
   have Hbudget:=xaj k n hk size width
   change 0<L ∧ Real.log L/(n:ℝ)≤1/10^6 at Hbudget
   have HLP (i:Fin k) (a:Fin n) (b:Fin M)
       (Hb : ∀ j u,j≠i→0<‖(xs M b:qC)-z j u‖) :
       qz0 z i (z i a)≤qz0 z i (xs M b:qC)+1/10^6:=by
     have Habs:=xah (Function.update x (gv i a) b) hM he hd
     rw [xbe] at Habs
     have Hlocal:=hlocal (gv i a) b
     rw [Habs,HW] at Hlocal
     have H:=x6n z i a (xs M b:qC) L Hnoc Hb Hbudget.1 Hlocal
     simp only [lac] at H
     linarith only [H,Hbudget.2]
   have Hcond:=x40 hk size z c Hsmall' hm Hsep ho
     (fun i a j b hj=>Hnoc i j (Ne.symm hj) a b) HLP
   have Hdiam:=x4w hk z w Hcond
   obtain ⟨d,Hs,Hd⟩:=x2w hk z c Hsmall' Hdiam
   have Hpos:=x44 x hM he hd d h hh Hs Hd
   linarith only [Hpos,hneg]
 have Hlog:=x67 z σ hσ hσπ Hnoc
 change Real.log (z0 z)≤(Fintype.card (Fin n):ℝ)^2*((k:ℝ)/2*Real.log k-z1 z σ) at Hlog
 rw [← HW,lac] at Hlog
 have Hlog':=la0 (sub_le_sub_left HA ((k:ℝ)/2*Real.log k)) (by positivity:0≤(n:ℝ)^2)
 exact ⟨c,G,Hlarge,hmin,hm,ho,hG,hp,hsep,hnear,Hlog.trans Hlog'⟩
end x3
end
section
namespace x2
open Real Set
theorem x68 (h g:ℝ) (hh:0< h) (hhπ:2*h< 2*Real.pi)
   (hg:g ∈ Icc (h/100) (2*h)) :
   (1/(2*(2*h)^2))*(g-h)^2≤ ell g-ell h-ell1 h*(g-h):=by
 let c:ℝ:=1/(2*h)^2
 let F:ℝ → ℝ:=fun t=> ell t - c/2*t^2
 let F1:ℝ → ℝ:=fun t=> ell1 t-c*t
 have dom (t:ℝ) (ht:t ∈ Icc (h/100) (2*h)):t ∈ Ioo (0:ℝ) (2*Real.pi):=by
   exact ⟨by linarith [ht.1],lt_of_le_of_lt ht.2 hhπ⟩
 have H1 (t:ℝ) (ht:t ∈ Icc (h/100) (2*h)):HasDerivAt F (F1 t) t:=by
   have H:=(qzq (dom t ht)).sub (((hasDerivAt_id t).pow 2).const_mul (c/2))
   unfold F F1
   refine H.congr_deriv ?_
   simp
   ring
 have H2 (t:ℝ) (ht:t ∈ Icc (h/100) (2*h)):HasDerivAt F1 (A t-c) t:=by
   have H:=(x41 (dom t ht)).sub ((hasDerivAt_id t).const_mul c)
   change HasDerivAt (ell1 - fun x:ℝ=> c*x) (A t-c) t
   simpa only [id_eq,mul_one] using H
 have hc:ConvexOn ℝ (Icc (h/100) (2*h)) F:=by
   apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
   · exact fun t ht=> (H1 t ht).continuousAt.continuousWithinAt
   · intro t ht
     rw [interior_Icc] at ht
     exact (H1 t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
   · intro t ht
     rw [interior_Icc] at ht
     have ev:deriv F=ᶠ[nhds t] F1:=by
       filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
       exact (H1 x ⟨hx.1.le,hx.2.le⟩).deriv
     exact ((H2 t ⟨ht.1.le,ht.2.le⟩).congr_of_eventuallyEq ev).differentiableAt.differentiableWithinAt
   · intro t ht
     rw [interior_Icc] at ht
     have ev:deriv F=ᶠ[nhds t] F1:=by
       filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
       exact (H1 x ⟨hx.1.le,hx.2.le⟩).deriv
     change 0≤ deriv (deriv F) t
     rw [((H2 t ⟨ht.1.le,ht.2.le⟩).congr_of_eventuallyEq ev).deriv]
     exact sub_nonneg.mpr (xfh (dom t ⟨ht.1.le,ht.2.le⟩) ht.2.le)
 have hmem:h ∈ Icc (h/100) (2*h):=⟨by linarith,by linarith⟩
 have H:=x15 hc hmem hg (H1 h hmem)
 unfold F F1 at H
 change 0≤ ell g-c/2*g^2-(ell h-c/2*h^2)-(ell1 h-c*h)*(g-h) at H
 have E:ell g-c/2*g^2-(ell h-c/2*h^2)-(ell1 h-c*h)*(g-h)=
     ell g-ell h-ell1 h*(g-h)-c/2*(g-h)^2:=by ring
 rw [E] at H
 have E' : 1/(2*(2*h)^2)=c/2:=by dsimp [c]; ring
 rw [E']
 linarith only [H]
end x2
namespace x2
open Real Set
theorem x4y {h t:ℝ} (hh:0<h) (h4:h≤Real.pi/2) (ht:0≤t) :
   (t≤2*h → ((t/h)-1)^2/16≤xv (h/100) h t) ∧
   (2*h≤t → ((t/h)-1)/16≤xv (h/100) h t):=by
 let σ:=h/100
 have hσ:0<σ:=by dsimp [σ]; positivity
 have hσπ:σ<Real.pi:=by dsimp [σ]; linarith [la6]
 have hmem:h∈Icc σ (2*Real.pi-σ):=by dsimp [σ]; constructor<;> linarith [la6]
 have bmem:2*h∈Icc σ (2*Real.pi-σ):=by dsimp [σ]; constructor<;> linarith [la6]
 have smem:σ∈Icc σ (2*Real.pi-σ):=⟨le_rfl,by linarith⟩
 have h2π:2*h<2*Real.pi:=by linarith [la6]
 constructor
 · intro hu
   by_cases hz:t≤σ
   · have H0:=x2a hσ hσπ hmem smem (by dsimp [σ]; linarith) hz
     have H1:=x68 h σ hh h2π (by dsimp [σ]; constructor<;> linarith)
     have E0:1/(2*(2*h)^2)*(σ-h)^2≥(1:ℝ)/16:=by
       dsimp [σ]; field_simp [hh.ne']; nlinarith only [sq_pos_of_ne_zero hh.ne']
     have hth:0≤t/h:=by positivity
     have hth' : t/h≤1:=(div_le_one hh).mpr (by dsimp [σ] at hz; linarith)
     have HH:((t/h)-1)^2≤1:=by
       nlinarith only [hth,hth',mul_nonneg hth (sub_nonneg.mpr hth')]
     unfold xv at H0 ⊢
     rw [x97 smem] at H0
     linarith only [H0,H1,E0,HH]
   · have H0:=x68 h t hh h2π ⟨le_of_not_ge hz,hu⟩
     have H1:0≤((t/h)-1)^2:=sq_nonneg _
     have E:((t/h)-1)^2/8=1/(2*(2*h)^2)*(t-h)^2:=by field_simp [hh.ne']; ring
     have tm:t∈Icc σ (2*Real.pi-σ):=by
       constructor
       · exact le_of_not_ge hz
       · dsimp [σ]; linarith [la6]
     unfold xv
     rw [x97 tm]
     rw [← E] at H0
     linarith only [H0,H1]
 · intro hu
   have H0:=x68 h (2*h) hh h2π ⟨by linarith,le_rfl⟩
   have E:1/(2*(2*h)^2)*(2*h-h)^2=(1:ℝ)/8:=by field_simp [hh.ne']; ring
   rw [E] at H0
   have Hs:=x15 x34 (show 2*h∈Ioo 0 (2*Real.pi) by constructor<;> linarith)
       (show h∈Ioo 0 (2*Real.pi) by constructor<;> linarith) (qzq (show 2*h∈Ioo 0 (2*Real.pi) by constructor<;> linarith))
   have HB:1/(8*h)≤ell1 (2*h)-ell1 h:=by
     apply (div_le_iff₀ (show 0<8*h by positivity)).mpr
     nlinarith only [H0,Hs]
   have Hmul:=la1 HB (sub_nonneg.mpr hu)
   have Ht:=qzy hσ hσπ (t:=t) bmem
   have EE:(1:ℝ)/8+(1/(8*h))*(t-2*h)=((t/h)-1)/8:=by field_simp [hh.ne']; ring
   have Hu:((t/h)-1)≥0:=sub_nonneg.mpr ((le_div_iff₀ hh).mpr (by linarith))
   unfold xv
   nlinarith only [H0,Hmul,Ht,EE,Hu]
end x2
namespace x2
open Real Finset
open scoped BigOperators
theorem xf9 {k:ℕ} [NeZero k] (g:Fin k→ℝ) (hg : ∀ i,0≤g i)
   (h:ℝ) (hh:0<h) (h4:h≤Real.pi/2) (hk:4≤k)
   (hkh:(k:ℝ)*h=2*Real.pi) (hgTotal:(∑ i,g i)=2*Real.pi) :
   (∑ i:Fin k,|g i/h-1|)≤ 4*Real.sqrt ((k:ℝ)*rankD g h (h/100))+16*rankD g h (h/100):=by
 classical
 let D:=rankD g h (h/100)
 let s:=(univ:Finset (Fin k)).filter (fun i=>g i≤2*h)
 let t:=(univ:Finset (Fin k)).filter (fun i=>2*h< g i)
 let F:Fin k→ℝ:=fun i=>xv (h/100) h (g i)
 have hσ:0<h/100:=by positivity
 have hσh:h/100≤h/2:=by linarith
 have hσπ:h/100<Real.pi:=by linarith [la6]
 have hD:0≤D:=xco g h (h/100) hh hσ hσπ hσh hkh
 have hF (i:Fin k):0≤F i:=x23 hσ hσπ (by constructor<;> linarith [la6])
 let R:ℕ→ℝ:=fun r=>∑ i:Fin k,xv (h/100) ((r:ℝ)*h) (arc g i r)
 have E1:R 1=∑ i,F i:=by simp [R,F,x58]
 have E2:R (k-1)=R 1:=by
   unfold R
   simpa only [Nat.cast_one,one_mul] using x6q g h (h/100) (by omega) hσπ.le hkh hgTotal
 have HS:R 1+R (k-1)≤∑ r∈Finset.Ico 1 k,R r:=by
   have Hsub:({1,k-1}:Finset ℕ)⊆Finset.Ico 1 k:=by
     intro r hr
     simp only [Finset.mem_insert,Finset.mem_singleton] at hr
     rcases hr with rfl|rfl<;> simp only [Finset.mem_Ico]<;> omega
   have Hm:=sum_le_sum_of_subset_of_nonneg (f:=R) Hsub
     (fun r hr hnot=> x3n g r h (h/100) hσ hσπ (xdw hh hσh hkh hr))
   simpa [show 1≠k-1 by omega] using Hm
 rw [E2,E1] at HS
 have Hsum:(∑ i,F i)≤D:=by
   unfold D rankD
   change _≤(∑ r∈Finset.Ico 1 k,R r)/2
   linarith only [HS]
 have Hsmall:(∑ i∈s,|g i/h-1|^2)≤16*D:=by
   have H:=la3 (s:=s) (fun i hi=>
     (x4y hh h4 (hg i)).1 ((mem_filter.mp hi).2))
   rw [← sum_div] at H
   have Ho:(∑ i∈s,F i)≤∑ i,F i:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i hi hn=>hF i)
   change (∑ i∈s,(g i/h-1)^2)/16≤∑ i∈s,F i at H
   have H' : (∑ i∈s,(g i/h-1)^2)≤16*D:=by linarith only [H,Ho,Hsum]
   simpa only [sq_abs] using H'
 have Hlarge:(∑ i∈t,|g i/h-1|)≤16*D:=by
   have H:=la3 (s:=t) (fun i hi=>
     (x4y hh h4 (hg i)).2 ((mem_filter.mp hi).2.le))
   rw [← sum_div] at H
   have Ho:(∑ i∈t,F i)≤∑ i,F i:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i hi hn=>hF i)
   have He:(∑ i∈t,|g i/h-1|)= ∑ i∈t,(g i/h-1):=by
     apply la2 rfl
     intro i hi
     rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hh).mpr (by have H:=(mem_filter.mp hi).2; linarith)))]
   rw [He]
   change (∑ i∈t,(g i/h-1))/16≤∑ i∈t,F i at H
   linarith only [H,Ho,Hsum]
 have Hcard:(s.card:ℝ)≤k:=by
   exact_mod_cast (show s.card≤k by simpa using card_le_card (subset_univ s))
 have Cs:=sum_mul_sq_le_sq_mul_sq s (fun i=>|g i/h-1|) (fun _=> (1:ℝ))
 simp only [mul_one,one_pow,la9,la4] at Cs
 have Cs':=mul_le_mul Hsmall Hcard (by positivity) (by positivity)
 have Hsqrt:(∑ i∈s,|g i/h-1|)≤4*Real.sqrt ((k:ℝ)*D):=by
   have H0:0≤(k:ℝ)*D:=by positivity
   have H1:0≤(∑ i∈s,|g i/h-1|):=sum_nonneg fun _ _=>abs_nonneg _
   have H2:0≤4*Real.sqrt ((k:ℝ)*D):=by positivity
   by_contra H
   have HH:=pow_lt_pow_left₀ (lt_of_not_ge H) H2 (by decide:2≠0)
   rw [mul_pow,Real.sq_sqrt H0] at HH
   nlinarith only [Cs,Cs',HH]
 have Dsplit:(∑ i:Fin k,|g i/h-1|)=(∑ i∈s,|g i/h-1|)+(∑ i∈t,|g i/h-1|):=by
   unfold s t
   rw [sum_filter,sum_filter,← la5]
   apply la2 rfl
   intro i hi
   rcases le_or_gt (g i) (2*h) with H|H<;> simp [H,not_lt.mpr,not_le.mpr]
 rw [Dsplit]
 change _≤4*Real.sqrt ((k:ℝ)*D)+16*D
 linarith only [Hsqrt,Hlarge]
end x2
end
section
namespace x3
open Finset
open scoped BigOperators
noncomputable def zf {k:ℕ} {A:Type*} [Fintype A] [DecidableEq A]
   (z:Fin k→A→qC) (c:Fin k→qC) (r:ℝ) (x:Fin k→A):Finset (Fin k):=
 univ.filter (fun i=>x i∉xq (z i) (c i) r)
theorem x93 {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:0<k) (z:Fin k→A→qC) (c:Fin k→qC) (r:ℝ) :
   (∑ x:Fin k→A,(zf z c r x).card:ℝ)/(Fintype.card (Fin k→A):ℝ)=
     ∑ i:Fin k,(1-z2 (z i) (c i) r):=by
 classical
 let n:ℝ:=Fintype.card A
 have hn:0<n:=by dsimp [n];exact_mod_cast Fintype.card_pos
 have E (x:Fin k→A):((zf z c r x).card:ℝ)=
   ∑ i:Fin k,if x i∉xq (z i) (c i) r then (1:ℝ) else 0:=by
     rw [← sum_filter,la9,la4,mul_one]
     rfl
 simp_rw [E]
 rw [sum_comm,sum_div]
 have HE (i:Fin k):(∑ x:Fin k→A,if x i∉xq (z i) (c i) r then (1:ℝ) else 0)/(Fintype.card (Fin k→A):ℝ)=
     1-z2 (z i) (c i) r:=by
   rw [x5.x13 (A:=A) hk i (fun a=>if a∉xq (z i) (c i) r then (1:ℝ) else 0)]
   have E0 (a:A):(if a∉xq (z i) (c i) r then (1:ℝ) else 0)=1-(if a∈xq (z i) (c i) r then 1 else 0):=by split_ifs<;> norm_num
   simp_rw [E0,lad,la9,la4,card_univ,mul_one]
   rw [← sum_filter,la9,la4,mul_one,show (univ.filter fun a=>a∈xq (z i) (c i) r)=xq (z i) (c i) r by ext a;simp]
   unfold z2
   change (n-((xq (z i) (c i) r).card:ℝ))/n=_
   rw [sub_div,div_self hn.ne']
 exact la2 rfl fun i _=>HE i
theorem x5v {k:ℕ} [NeZero k] {A:Type*} [Fintype A] [Nonempty A] [DecidableEq A]
   (hk:4≤k) (z:Fin k→A→qC) (c:Fin k→qC) (G:Finset (Fin k)) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   let r:=h/10^8
   let w:=fun i=>xt (z i) (c i) r
   let D0:=z1 w σ
   (∑ i:Fin k,(1-z2 (z i) (c i) r))≤3*10^25*D0 →
   ((k:ℝ)-(G.card:ℝ))≤4*10^26*D0 →
   ∃ x:Fin k→A,
     x4.xn σ (fun i=>xj (w i (x i)))≤2*D0 ∧
     (((univ \ G)∪zf z c r x).card:ℝ)≤5*10^26*D0 ∧
     (∀ i∈G,i∉zf z c r x→w i (x i)=c i):=by
 classical
 intro h σ r w D0 Hout Hbad
 let d:=fun x:Fin k→A=>x4.xn σ (fun i=>xj (w i (x i)))
 let f:=fun x:Fin k→A=>d x+((zf z c r x).card:ℝ)/(3*10^25)
 let C:ℝ:=Fintype.card (Fin k→A)
 have hc:0<C:=by dsimp [C];exact_mod_cast Fintype.card_pos
 have Hd (x:Fin k→A):0≤d x:=
   (x4.z3 hk (fun i=>xj (w i (x i))) (fun i=>⟨(xr _).1,(xr _).2.le⟩)).1
 have Hmean:=x93 (by omega:0<k) z c r
 change (∑ x:Fin k→A,(zf z c r x).card:ℝ)/C=∑ i:Fin k,(1-z2 (z i) (c i) r) at Hmean
 have HF:(∑ x:Fin k→A,f x)/C≤2*D0:=by
   unfold f
   simp only [la5,← sum_div,add_div]
   change D0+(∑ x:Fin k→A,(zf z c r x).card:ℝ)/(3*10^25)/C≤_
   have E:(∑ x:Fin k→A,(zf z c r x).card:ℝ)/(3*10^25)/C=((∑ x:Fin k→A,(zf z c r x).card:ℝ)/C)/(3*10^25):=by ring
   rw [E,Hmean]
   have HH:(∑ i:Fin k,(1-z2 (z i) (c i) r))/(3*10^25)≤D0:=(div_le_iff₀ (by norm_num:(0:ℝ)<3*10^25)).mpr (by rw [mul_comm];exact Hout)
   linarith
 obtain ⟨x,hx,Hx⟩:=Finset.exists_min_image (univ:Finset (Fin k→A)) f univ_nonempty
 have Hmin:=la3 (s:=univ) (fun y hy=>Hx y hy)
 simp only [la9,la4,card_univ] at Hmin
 have HM:f x≤(∑ y:Fin k→A,f y)/C:=(le_div_iff₀ hc).mpr (by simpa [C,mul_comm] using Hmin)
 have HT:=HM.trans HF
 change d x+((zf z c r x).card:ℝ)/(3*10^25)≤2*D0 at HT
 have Hcount0:(0:ℝ)≤(zf z c r x).card:=by positivity
 have Hcount:((zf z c r x).card:ℝ)≤6*10^25*D0:=by
   have H:=(div_le_iff₀ (by norm_num:(0:ℝ)<3*10^25)).mp (show ((zf z c r x).card:ℝ)/(3*10^25)≤2*D0 by linarith only [HT,Hd x])
   linarith only [H]
 have Hc:((univ \ G).card:ℝ)=(k:ℝ)-G.card:=by
   rw [card_sdiff,inter_univ,card_univ,lac,Nat.cast_sub (by simpa using card_le_univ G)]
 have HC:=card_union_le (univ\G) (zf z c r x)
 have HC' : ((((univ\G)∪zf z c r x).card:ℝ))≤((univ\G).card:ℝ)+(zf z c r x).card:=by exact_mod_cast HC
 rw [Hc] at HC'
 refine ⟨x,by linarith only [HT,Hcount0],by linarith only [HC',Hbad,Hcount],?_⟩
 intro i hi hx
 have Hcore:x i∈xq (z i) (c i) r:=by
   by_contra H
   exact hx (mem_filter.mpr ⟨mem_univ _,H⟩)
 simp [w,xt,Hcore]
end x3
end
section
namespace x6
open Finset
open scoped BigOperators
noncomputable def qzu (N n:ℕ) [NeZero N] (a:Fin N):Finset (Fin N):=
 (range n).image (fun j=>a+Fin.ofNat N j)
theorem x54 (N n:ℕ) [NeZero N] (a:Fin N):(qzu N n a).card≤n:=by
 unfold qzu
 exact card_image_le.trans (by simp)
noncomputable def qzc {I:Type*} [Fintype I] [DecidableEq I] (N n:ℕ) [NeZero N] (a:I→Fin N):Finset (Fin N):=
 univ.biUnion (fun i=>qzu N n (a i))
theorem xdf {I:Type*} [Fintype I] [DecidableEq I] (N n:ℕ) [NeZero N]
   (a:I→Fin N) (i:I) (b:Fin N) :
   ((qzc N n (Function.update a i b)).card:ℤ)-(qzc N n a).card≤n ∧
   ((qzc N n a).card:ℤ)-(qzc N n (Function.update a i b)).card≤n:=by
 classical
 let V:=(univ.erase i).biUnion (fun j=>qzu N n (a j))
 have E1:qzc N n a=V∪qzu N n (a i):=by
   ext x
   simp only [qzc,mem_biUnion,mem_univ,true_and,mem_union,V,mem_erase]
   constructor
   · rintro ⟨j,hj⟩
     by_cases h:j=i
     · subst j;exact Or.inr hj
     · exact Or.inl ⟨j,⟨h,by simp⟩,hj⟩
   · rintro (⟨j,_,hj⟩|hi)
     · exact ⟨j,hj⟩
     · exact ⟨i,hi⟩
 have E2:qzc N n (Function.update a i b)=V∪qzu N n b:=by
   ext x
   simp only [qzc,mem_biUnion,mem_univ,true_and,mem_union,V,mem_erase]
   constructor
   · rintro ⟨j,hj⟩
     by_cases h:j=i
     · subst j;exact Or.inr (by simpa using hj)
     · exact Or.inl ⟨j,⟨h,by simp⟩,by simpa [laa h] using hj⟩
   · rintro (⟨j,hj,hx⟩|hi)
     · exact ⟨j,by simpa [laa hj.1] using hx⟩
     · exact ⟨i,by simpa using hi⟩
 have H1:=card_le_card ((subset_union_left:V⊆V∪qzu N n (a i)))
 have H2:=card_le_card ((subset_union_left:V⊆V∪qzu N n b))
 have H3:=card_union_le V (qzu N n (a i))
 have H4:=card_union_le V (qzu N n b)
 have H5:=x54 N n (a i)
 have H6:=x54 N n b
 rw [E1,E2]
 omega
noncomputable def x17 {I:Type*} [Fintype I] [DecidableEq I] (N n:ℕ) [NeZero N] (a:I→Fin N):ℤ:=
 2*((N:ℤ)-(qzc N n a).card)
theorem xe4 {I:Type*} [Fintype I] [DecidableEq I] (N n:ℕ) [NeZero N]
   (a:I→Fin N) (i:I) (b:Fin N) :
   x17 N n (Function.update a i b)≤x17 N n a+2*(n:ℤ):=by
 have H:=xdf N n a i b
 unfold x17
 omega
theorem xa1 {I:Type*} [Fintype I] [DecidableEq I] (N n:ℕ) [NeZero N]
   (a b:I→Fin N) (s:Finset I) (h : ∀ i∉s,a i=b i) :
   x17 N n b≤x17 N n a+2*(n:ℤ)*s.card:=by
 classical
 induction s using Finset.induction_on generalizing a with
 | empty=>
   have E:a=b:=by funext i;exact h i (by simp)
   simp [E]
 | insert i s hi ih=>
   let a':=Function.update a i (b i)
   have H' (j:I) (hj:j∉s):a' j=b j:=by
     by_cases hj' : j=i
     · subst j;simp [a']
     · exact (laa hj' _ _).trans (h j (by simp [hj',hj]))
   have H1:=ih a' H'
   have H2:=xe4 N n a i (b i)
   rw [card_insert_of_notMem hi,Nat.cast_succ]
   linarith only [H1,H2]
end x6
end
section
namespace x6
open Finset
open scoped BigOperators
abbrev x2r (k n:ℕ):=(Equiv.Perm (Fin k) × Fin (k*n)) × (Fin k→Bool × Fin (k*n+1))
def xcr (n:ℕ) (g:Bool × Fin (n+1)):ℤ:=
 if g.1 then (g.2.val:ℤ) else -(g.2.val:ℤ)
def x74 {k n:ℕ} (g:Bool × Fin (k*n+1)):ℤ:=
 (n:ℤ)+xcr (k*n) g
def xdo {k n:ℕ} (l:ℤ) (hl:0≤l) (hl' : l≤k*n) (hk:0<k):Bool × Fin (k*n+1):=
 (decide ((n:ℤ)≤l),⟨(l-(n:ℤ)).natAbs,by
   have Hn:n≤k*n:=by simpa using Nat.mul_le_mul_right n (show 1≤k by omega)
   have Hn' : (n:ℤ)≤k*n:=by exact_mod_cast Hn
   have H1 : -(k*n:ℤ)≤l-(n:ℤ):=by omega
   have H2:l-(n:ℤ)≤k*n:=by omega
   omega⟩)
theorem xcd {k n:ℕ} (l:ℤ) (hl:0≤l) (hl' : l≤k*n) (hk:0<k) :
   x74 (xdo (k:=k) (n:=n) l hl hl' hk)=l:=by
 unfold x74 xdo xcr
 by_cases H:(n:ℤ)≤l
 · simp [H,Int.natAbs_of_nonneg (sub_nonneg.mpr H)]
 · simp [H,Int.natCast_natAbs,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge H))]
def ze {k N:ℕ} [NeZero k] (a:Fin k→Fin N) (m:ℕ):ℤ:=
 (a (Fin.ofNat k m)).val+(N:ℤ)*(m/k:ℕ)
theorem zn {k N:ℕ} [NeZero k] (a:Fin k→Fin N) (m:ℕ) (hm:m<k) :
   ze a m=(a (Fin.ofNat k m)).val:=by
 unfold ze
 rw [Nat.div_eq_of_lt hm,Nat.cast_zero,mul_zero,add_zero]
theorem x32 {k N:ℕ} [NeZero k] (a:Fin k→Fin N) :
   ze a k=(a 0).val+(N:ℤ):=by
 unfold ze
 have Hk:0<k:=Nat.pos_of_ne_zero (NeZero.ne _)
 rw [Nat.div_self Hk,Nat.cast_one,mul_one]
 simp [la8]
def zs {k N:ℕ} [NeZero k] (a:Fin k→Fin N) (i:Fin k):ℤ:=
 ze a (i.val+1)-ze a i.val
theorem x4z {k N:ℕ} [NeZero k] (a:Fin k→Fin N) (ha:Monotone a) (i:Fin k) :
   0≤zs a i:=by
 unfold zs
 rw [zn a i.val i.isLt,show Fin.ofNat k i.val=i by simp [la8]]
 by_cases hi:i.val+1<k
 · rw [zn a (i.val+1) hi]
   have H:i≤Fin.ofNat k (i.val+1):=by
     change i.val≤(i.val+1)%k
     rw [Nat.mod_eq_of_lt hi]
     omega
   have HH:(a i).val≤(a (Fin.ofNat k (i.val+1))).val:=ha H
   exact sub_nonneg.mpr (by exact_mod_cast HH)
 · have H:i.val+1=k:=by omega
   rw [H,x32]
   omega
theorem x87 {k N:ℕ} [NeZero k] (a:Fin k→Fin N) (m:ℕ) (hm:m≤k) :
   (∑ j∈range m,zs a (Fin.ofNat k j))=ze a m-ze a 0:=by
 induction m with
 | zero=> simp
 | succ m ih=>
   rw [sum_range_succ,ih (by omega)]
   have HE:(Fin.ofNat k m).val=m:=by simp [la8,Nat.mod_eq_of_lt (by omega:m<k)]
   unfold zs
   rw [HE]
   ring
theorem x88 {k N:ℕ} [NeZero k] (a:Fin k→Fin N) :
   (∑ i:Fin k,zs a i)=(N:ℤ):=by
 calc
   _= ∑ i:Fin k,zs a (Fin.ofNat k i.val):=by
     exact la2 rfl fun i _=>by simp [la8]
   _= ∑ i∈range k,zs a (Fin.ofNat k i):=Fin.sum_univ_eq_sum_range (fun i:ℕ=>zs a (Fin.ofNat k i)) k
   _=_:=by
     rw [x87 a k le_rfl,x32,zn a 0 (Nat.pos_of_ne_zero (NeZero.ne _))]
     simp [la8]
theorem x3q {k N:ℕ} [NeZero k] (a:Fin k→Fin N) (ha:Monotone a) (i:Fin k) :
   0≤zs a i ∧ zs a i≤N:=by
 refine ⟨x4z a ha i,?_⟩
 have H:=single_le_sum (s:=univ) (f:=zs a) (fun j _=>x4z a ha j) (mem_univ i)
 rwa [x88] at H
def x6h {k n:ℕ} [NeZero k] (j:x2r k n) (m:ℕ):ℤ:=
 (j.1.2.val:ℤ)+∑ i∈range m,x74 (n:=n) (j.2 (Fin.ofNat k i))
noncomputable def x1q {k n:ℕ} [NeZero k] (hN:0<k*n) (j:x2r k n) (i:Fin k):Fin (k*n):=
 x3.z4 (k*n) hN (x6h j (j.1.1.symm i).val)
theorem xad {k n:ℕ} [NeZero k] (hN:0<k*n)
   (a:Fin k→Fin (k*n)) (p:Equiv.Perm (Fin k)) (hp:Monotone (a∘p)) :
   ∃ j:x2r k n,
     j.1.1=p ∧ x1q hN j=a ∧
     (∀ i,0≤x74 (n:=n) (j.2 i)) ∧ (∑ i,x74 (n:=n) (j.2 i))=k*n ∧
     (∀ i,((j.2 i).2.val:ℤ)=|(zs (a∘p) i)-(n:ℤ)|):=by
 classical
 let v:=a∘p
 have hk:0<k:=Nat.pos_of_ne_zero (NeZero.ne _)
 let j:x2r k n:=((p,v 0),fun i=>xdo (k:=k) (n:=n) (zs v i) (x3q v hp i).1 (x3q v hp i).2 hk)
 have E (i:Fin k):x74 (n:=n) (j.2 i)=zs v i:=by
   dsimp [j]
   exact xcd (zs v i) (x3q v hp i).1 (x3q v hp i).2 hk
 refine ⟨j,rfl,?_,(fun i=>by rw [E];exact x4z v hp i),?_,?_⟩
 · funext i
   change x3.z4 (k*n) hN (x6h j (p.symm i).val)=a i
   have H:=x87 v (p.symm i).val (p.symm i).isLt.le
   have H0:(∑ r∈range (p.symm i).val,x74 (n:=n) (j.2 (Fin.ofNat k r)))=
     ze v (p.symm i).val-ze v 0:=by simpa only [E] using H
   have HE:x6h j (p.symm i).val=(a i).val:=by
     unfold x6h
     rw [H0,zn v _ (p.symm i).isLt,zn v 0 hk]
     simp [v,j,la8]
   apply Fin.ext
   have HR:=x3.qz5 (k*n) hN (x6h j (p.symm i).val)
   rw [HE,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a i).isLt)] at HR
   rw [HE]
   exact_mod_cast HR
 · simp_rw [E,x88]
   push_cast
   ring
 · intro i
   change ((zs v i-(n:ℤ)).natAbs:ℤ)=_
   exact Int.natCast_natAbs _
end x6
end
section
namespace x6
open Finset
open scoped BigOperators
theorem qzr {k N:ℕ} [NeZero k] (a:Fin k→Fin N) (ha:Monotone a) :
   MonotoneOn (ze a) (Set.Iic k):=by
 intro i hi j hj hij
 by_cases h:j<k
 · rw [zn a i (lt_of_le_of_lt hij h),zn a j h]
   have H:Fin.ofNat k i≤Fin.ofNat k j:=by
     change i%k≤j%k
     rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hij h),Nat.mod_eq_of_lt h]
     exact hij
   exact_mod_cast (show (a (Fin.ofNat k i)).val≤(a (Fin.ofNat k j)).val from ha H)
 · have H:j=k:=le_antisymm hj (le_of_not_gt h)
   subst j
   by_cases H' : i<k
   · rw [x32,zn a i H']
     omega
   · have E:i=k:=le_antisymm hi (le_of_not_gt H')
     subst i
     rfl
theorem x6f {k N:ℕ} [NeZero k] (a:Fin k→Fin N)
   (q:ℤ) (hq0:(a 0).val≤q) (hq1:q<(a 0).val+(N:ℤ)) :
   ∃ i:Fin k,ze a i.val≤q ∧ q<ze a (i.val+1):=by
 classical
 let S:=(univ:Finset (Fin k)).filter (fun i=>(a i).val≤q)
 have HS:S.Nonempty:=⟨0,mem_filter.mpr ⟨mem_univ _,hq0⟩⟩
 let i:=S.max' HS
 have Hi:=max'_mem S HS
 have Hq:(a i).val≤q:=(mem_filter.mp Hi).2
 have Hk:0<k:=Nat.pos_of_ne_zero (NeZero.ne _)
 refine ⟨i,?_,?_⟩
 · rw [zn a i.val i.isLt,show Fin.ofNat k i.val=i by simp [la8]]
   exact Hq
 · by_cases H:i.val+1<k
   · rw [zn a (i.val+1) H]
     by_contra hn
     let j:=Fin.ofNat k (i.val+1)
     have Hj:j∈S:=mem_filter.mpr ⟨mem_univ _,le_of_not_gt hn⟩
     have Hmax:=le_max' S j Hj
     have Hval:j.val=i.val+1:=by simp [j,la8,Nat.mod_eq_of_lt H]
     change j.val≤ i.val at Hmax
     omega
   · have E:i.val+1=k:=by omega
     rw [E,x32]
     exact hq1
theorem x4m {k N:ℕ} [NeZero k] (a:Fin k→Fin N) (ha:Monotone a)
   (i j:Fin k) (hij:i≠j) :
   Disjoint (Ico (ze a i.val) (ze a (i.val+1)))
     (Ico (ze a j.val) (ze a (j.val+1))):=by
 apply disjoint_left.mpr
 intro q hqi hqj
 rcases lt_or_gt_of_ne hij with H|H
 · have T:=qzr a ha (show i.val+1 ∈ Set.Iic k by change i.val+1≤ k;omega)
     (show j.val ∈ Set.Iic k by change j.val≤ k;omega) (show i.val+1≤ j.val by omega)
   linarith only [(mem_Ico.mp hqi).2,(mem_Ico.mp hqj).1,T]
 · have T:=qzr a ha (show j.val+1 ∈ Set.Iic k by change j.val+1≤ k;omega)
     (show i.val ∈ Set.Iic k by change i.val≤ k;omega) (show j.val+1≤ i.val by omega)
   linarith only [(mem_Ico.mp hqj).2,(mem_Ico.mp hqi).1,T]
theorem zy {k N:ℕ} [NeZero k] (a:Fin k→Fin N) (ha:Monotone a)
   (i:Fin k) (q:ℤ) (hq:q∈Ico (ze a i.val) (ze a (i.val+1))) :
   q∈Ico ((a 0).val:ℤ) ((a 0).val+(N:ℤ)):=by
 have H0:=qzr a ha (show 0 ∈ Set.Iic k by simp)
   (show i.val ∈ Set.Iic k by change i.val≤ k;omega) (show 0≤ i.val by omega)
 have H1:=qzr a ha (show i.val+1 ∈ Set.Iic k by change i.val+1≤ k;omega)
   (show k ∈ Set.Iic k by simp) (show i.val+1≤ k by omega)
 rw [x32] at H1
 rw [zn a 0 (Nat.pos_of_ne_zero (NeZero.ne _))] at H0
 simp only [la8,Nat.cast_zero] at H0
 exact mem_Ico.mpr ⟨H0.trans (mem_Ico.mp hq).1,(mem_Ico.mp hq).2.trans_le H1⟩
theorem xes {k N:ℕ} [NeZero k] (a:Fin k→Fin N) (ha:Monotone a) :
   (univ.biUnion fun i:Fin k=>Ico (ze a i.val) (ze a (i.val+1)))=
     Ico ((a 0).val:ℤ) ((a 0).val+(N:ℤ)):=by
 ext q
 constructor
 · intro H
   obtain ⟨i,_,hi⟩:=mem_biUnion.mp H
   exact zy a ha i q hi
 · intro H
   obtain ⟨i,h0,h1⟩:=x6f a q (mem_Ico.mp H).1 (mem_Ico.mp H).2
   exact mem_biUnion.mpr ⟨i,mem_univ _,mem_Ico.mpr ⟨h0,h1⟩⟩
end x6
end
section
namespace x6
open Finset
open scoped BigOperators
open x3
theorem x9a (N:ℕ) [NeZero N] (hN:0<N) (x y:ℤ) :
   z4 N hN (x+y)=z4 N hN x+z4 N hN y:=by
 apply Fin.ext
 have H:=qz5 N hN (x+y)
 have Hx:=qz5 N hN x
 have Hy:=qz5 N hN y
 have E:(((z4 N hN x+z4 N hN y).val:ℕ):ℤ)=((x%(N:ℤ))+(y%(N:ℤ)))%(N:ℤ):=by
   rw [Fin.val_add]
   push_cast
   rw [Hx,Hy]
 rw [← Int.add_emod] at E
 exact_mod_cast H.trans E.symm
theorem x3r (N:ℕ) (hN:0<N) (i:Fin N):z4 N hN (i.val:ℤ)=i:=by
 apply Fin.ext
 have H:=qz5 N hN (i.val:ℤ)
 rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)] at H
 exact_mod_cast H
theorem x6m (N:ℕ) (hN:0<N) (q:ℤ):z4 N hN (q+(N:ℤ))=z4 N hN q:=by
 apply Fin.ext
 have H:=qz5 N hN (q+(N:ℤ))
 rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod] at H
 exact_mod_cast H.trans (qz5 N hN q).symm
theorem x28 (N:ℕ) (hN:0<N) (a:ℤ) :
   Set.InjOn (z4 N hN) (Set.Ico a (a+(N:ℤ))):=by
 intro q hq r hr H
 have H0:=congrArg (fun x:Fin N=>(x.val:ℤ)) H
 rw [qz5,qz5] at H0
 have H1:=Int.emod_add_mul_ediv q (N:ℤ)
 have H2:=Int.emod_add_mul_ediv r (N:ℤ)
 have H3:q-r=(N:ℤ)*(q/(N:ℤ)-r/(N:ℤ)):=by linear_combination -H1+H2+H0
 have H4 : |q-r|<(N:ℤ):=abs_lt.mpr ⟨by linarith [hq.1,hq.2,hr.1,hr.2],by linarith [hq.1,hq.2,hr.1,hr.2]⟩
 rw [H3,abs_mul,abs_of_pos (by exact_mod_cast hN:0<(N:ℤ))] at H4
 have H5 : |q/(N:ℤ)-r/(N:ℤ)|<1:=by
   have HN:0<(N:ℤ):=by exact_mod_cast hN
   by_contra H
   have HH:=la0 (le_of_not_gt H) HN.le
   rw [mul_one] at HH
   omega
 have HE:q/(N:ℤ)-r/(N:ℤ)=0:=by have HH:=abs_lt.mp H5;omega
 rw [HE,mul_zero] at H3
 omega
theorem x55 (N n:ℕ) [NeZero N] (hn:n≤N) (a x:Fin N) :
   x∈qzu N n a ↔ (x-a).val<n:=by
 unfold qzu
 rw [mem_image]
 constructor
 · rintro ⟨j,hj,H⟩
   have hjN:j<N:=(mem_range.mp hj).trans_le hn
   have E:x-a=Fin.ofNat N j:=by rw [← H];abel
   rw [E,show (Fin.ofNat N j).val=j by simp [la8,Nat.mod_eq_of_lt hjN]]
   exact mem_range.mp hj
 · intro H
   refine ⟨(x-a).val,mem_range.mpr H,?_⟩
   rw [show Fin.ofNat N (x-a).val=x-a by simp [la8]]
   abel
theorem x2b {N:ℕ} [NeZero N] (hN:0<N) (a:Fin N) (q d:ℤ)
   (hd0:0≤d) (hdN:d<N)
   (he:q=(a.val:ℤ)+d ∨ q+(N:ℤ)=(a.val:ℤ)+d) :
   (((z4 N hN q-a).val:ℕ):ℤ)=d:=by
 have H:z4 N hN q=a+z4 N hN d:=by
   rcases he with E|E
   · rw [E,x9a,x3r]
   · rw [← x6m N hN q,E,x9a,x3r]
 rw [H,show a+z4 N hN d-a=z4 N hN d by abel,
     qz5,Int.emod_eq_of_lt hd0 hdN]
theorem x37 {k N:ℕ} [NeZero k] [NeZero N] (hN:0<N) (n:ℕ) (hn:n≤N)
   (a:Fin k→Fin N) (ha:Monotone a) (i:Fin k) (q:ℤ)
   (hq:q∈Ico (ze a i.val) (ze a (i.val+1))) :
   z4 N hN q∉qzc N n a ↔ (a i).val+(n:ℤ)≤q:=by
 let x:=z4 N hN q
 have Hlift:ze a i.val=(a i).val:=by rw [zn a i.val i.isLt,show Fin.ofNat k i.val=i by simp [la8]]
 have Hq:=zy a ha i q hq
 have Hqi:(a i).val≤q:=by rw [Hlift] at hq;exact (mem_Ico.mp hq).1
 have hqend:q<(a 0).val+(N:ℤ):=(mem_Ico.mp Hq).2
 have Hdisti:((x-a i).val:ℤ)=q-(a i).val:=x2b hN (a i) q _ (by omega)
   (by have HH:(a 0).val≤(a i).val:=ha (Fin.zero_le i);omega) (Or.inl (by ring))
 have Hmin (j:Fin k):((x-a i).val:ℤ)≤(x-a j).val:=by
   by_cases H:(a j).val≤q
   · have hji:(a j).val≤(a i).val:=by
       by_contra HH
       have hji:i<j:=by
         by_contra H0
         have HH' : (a j).val≤(a i).val:=ha (le_of_not_gt H0)
         contradiction
       have HM:=qzr a ha
         (show i.val+1 ∈ Set.Iic k by change i.val+1≤ k;omega)
         (show j.val ∈ Set.Iic k by change j.val≤ k;omega) (show i.val+1≤ j.val by omega)
       rw [zn a j.val j.isLt,show Fin.ofNat k j.val=j by simp [la8]] at HM
       linarith only [HM,(mem_Ico.mp hq).2,H]
     have Hj0:0≤q-(a j).val:=by omega
     have HjN:q-(a j).val<N:=by have HH:(a 0).val≤(a j).val:=ha (Fin.zero_le j);omega
     rw [Hdisti,x2b hN (a j) q _ Hj0 HjN (Or.inl (by ring))]
     omega
   · have Hj0:0≤q+N-(a j).val:=by have HH:=(a j).isLt;have HT:=(mem_Ico.mp Hq).1;omega
     have HjN:q+N-(a j).val<N:=by omega
     rw [Hdisti,x2b hN (a j) q _ Hj0 HjN (Or.inr (by ring))]
     have HH:=(a j).isLt
     omega
 constructor
 · intro H
   by_contra H0
   have Hlt:(x-a i).val<n:=by rw [← Int.ofNat_lt,Hdisti];omega
   exact H (mem_biUnion.mpr ⟨i,mem_univ _,(x55 N n hn (a i) x).mpr Hlt⟩)
 · intro H
   intro Hcov
   obtain ⟨j,hj,Hj⟩:=mem_biUnion.mp Hcov
   have Hlt:=(x55 N n hn (a j) x).mp Hj
   have H0:=Hmin j
   rw [Hdisti] at H0
   omega
end x6
end
section
namespace x6
open Finset
open scoped BigOperators
open x3
noncomputable def x3o {k N:ℕ} [NeZero k] (n:ℕ) (a:Fin k→Fin N) (i:Fin k):Finset ℤ:=
 Ico ((a i).val+(n:ℤ)) (ze a (i.val+1))
theorem x16 {k N:ℕ} [NeZero k] (n:ℕ) (a:Fin k→Fin N) (i:Fin k) :
   x3o n a i⊆Ico (ze a i.val) (ze a (i.val+1)):=by
 intro q hq
 have H:=mem_Ico.mp hq
 rw [zn a i.val i.isLt,show Fin.ofNat k i.val=i by simp [la8]]
 exact mem_Ico.mpr ⟨by linarith [show 0≤(n:ℤ) by positivity,H.1],H.2⟩
theorem x95 {k N:ℕ} [NeZero k] [NeZero N] (hN:0<N)
   (n:ℕ) (hn:n≤N) (a:Fin k→Fin N) (ha:Monotone a) :
   (univ.biUnion fun i:Fin k=>(x3o n a i).image (z4 N hN))=
     univ \ qzc N n a:=by
 classical
 ext x
 constructor
 · intro H
   obtain ⟨i,_,H1⟩:=mem_biUnion.mp H
   obtain ⟨q,hq,rfl⟩:=mem_image.mp H1
   have Hfull:=x16 n a i hq
   exact mem_sdiff.mpr ⟨mem_univ _,(x37 hN n hn a ha i q Hfull).mpr (mem_Ico.mp hq).1⟩
 · intro H
   let q:ℤ:=if (x.val:ℤ)<(a 0).val then (x.val:ℤ)+(N:ℤ) else x.val
   have Hq0:(a 0).val≤q:=by dsimp [q];split_ifs<;> omega
   have Hq1:q<(a 0).val+(N:ℤ):=by dsimp [q];split_ifs<;> omega
   have Hgrid:z4 N hN q=x:=by
     dsimp [q]
     split_ifs
     · rw [x6m,x3r]
     · rw [x3r]
   obtain ⟨i,hi0,hi1⟩:=x6f a q Hq0 Hq1
   have Hfull:q∈Ico (ze a i.val) (ze a (i.val+1)):=mem_Ico.mpr ⟨hi0,hi1⟩
   have Hgap:=(x37 hN n hn a ha i q Hfull).mp (by rw [Hgrid];exact (mem_sdiff.mp H).2)
   exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨q,mem_Ico.mpr ⟨Hgap,hi1⟩,Hgrid⟩⟩
theorem x5m {k N:ℕ} [NeZero k] [NeZero N] (hN:0<N)
   (n:ℕ) (a:Fin k→Fin N) (ha:Monotone a) :
   ((univ:Finset (Fin k)):Set (Fin k)).PairwiseDisjoint (fun i=>(x3o n a i).image (z4 N hN)):=by
 classical
 intro i hi j hj hij
 apply disjoint_left.mpr
 intro x H1 H2
 obtain ⟨q,hq,Hq⟩:=mem_image.mp H1
 obtain ⟨r,hr,Hr⟩:=mem_image.mp H2
 have Hqi:=x16 n a i hq
 have Hrj:=x16 n a j hr
 have Hq0:=zy a ha i q Hqi
 have Hr0:=zy a ha j r Hrj
 have E:=x28 N hN ((a 0).val:ℤ) (show q∈Set.Ico _ _ from mem_Ico.mp Hq0)
   (show r∈Set.Ico _ _ from mem_Ico.mp Hr0) (Hq.trans Hr.symm)
 subst r
 exact disjoint_left.mp (x4m a ha i j hij) Hqi Hrj
theorem x7x {k N:ℕ} [NeZero k] [NeZero N] (hN:0<N)
   (n:ℕ) (a:Fin k→Fin N) (ha:Monotone a) (i:Fin k) :
   ((x3o n a i).image (z4 N hN)).card=(zs a i-(n:ℤ)).toNat:=by
 classical
 have H:Set.InjOn (z4 N hN) (x3o n a i:Set ℤ):=by
   intro q hq r hr E
   have Hqi:=x16 n a i hq
   have Hrj:=x16 n a i hr
   have Hq0:=zy a ha i q Hqi
   have Hr0:=zy a ha i r Hrj
   exact x28 N hN ((a 0).val:ℤ) (show q∈Set.Ico _ _ from mem_Ico.mp Hq0)
     (show r∈Set.Ico _ _ from mem_Ico.mp Hr0) E
 rw [card_image_of_injOn H]
 unfold x3o
 rw [Int.card_Ico,zs,zn a i.val i.isLt,show Fin.ofNat k i.val=i by simp [la8]]
 congr 1
 ring
theorem x42 {k n:ℕ} [NeZero k] [NeZero (k*n)] (hN:0<k*n)
   (a:Fin k→Fin (k*n)) (ha:Monotone a) :
   x17 (k*n) n a=∑ i:Fin k,|(zs a i)-(n:ℤ)|:=by
 classical
 have hk:0<k:=Nat.pos_of_ne_zero (NeZero.ne _)
 have hn:n≤k*n:=by simpa using Nat.mul_le_mul_right n (show 1≤k by omega)
 have Hcard:=card_biUnion (s:=(univ:Finset (Fin k))) (x5m hN n a ha)
 rw [x95 hN n hn a ha,card_sdiff,inter_univ] at Hcard
 simp only [card_univ,lac,x7x hN n a ha] at Hcard
 unfold x17
 have Hle:=card_le_univ (qzc (k*n) n a)
 simp only [lac] at Hle
 have Hcast:(k*n:ℤ)-(qzc (k*n) n a).card=
   ∑ i:Fin k,((zs a i-(n:ℤ)).toNat:ℤ):=by
   have H:=congrArg (fun t:ℕ=>(t:ℤ)) Hcard
   rw [Int.ofNat_sub Hle] at H
   push_cast at H
   exact H
 have HG:=x88 a
 have HE (i:Fin k) : |zs a i-(n:ℤ)|=2*((zs a i-(n:ℤ)).toNat:ℤ)-(zs a i-(n:ℤ)):=by
   by_cases H:0≤zs a i-(n:ℤ)
   · rw [abs_of_nonneg H,Int.toNat_of_nonneg H];ring
   · rw [abs_of_nonpos (le_of_not_ge H),Int.toNat_of_nonpos (le_of_not_ge H)];simp
 simp_rw [HE,lad,← mul_sum,la9,card_univ,la4,lac]
 rw [HG]
 push_cast
 rw [Hcast]
 ring
end x6
end
section
namespace x6
open x3
open scoped BigOperators
open Finset Real
noncomputable def zb (N:ℕ) (hN:0<N) (t:x3.qC):Fin N:=
 ⟨⌊xj t/(2*Real.pi/(N:ℝ))⌋₊,by
   have HN:0<(N:ℝ):=by exact_mod_cast hN
   have Hδ:0<2*Real.pi/(N:ℝ):=by positivity
   apply (Nat.floor_lt (div_nonneg (xr t).1 Hδ.le)).mpr
   apply (div_lt_iff₀ Hδ).mpr
   rw [show (N:ℝ)*(2*Real.pi/(N:ℝ))=2*Real.pi by field_simp [HN.ne']]
   exact (xr t).2⟩
theorem x86 (N:ℕ) (hN:0<N) (t:x3.qC) :
   let δ:=2*Real.pi/(N:ℝ)
   let a:=zb N hN t
   0≤xj t/δ-(a.val:ℝ) ∧ xj t/δ-(a.val:ℝ)<1:=by
 intro δ a
 have Hrep:=xr t
 have Hδ:0<δ:=by dsimp [δ];positivity
 have H:=Nat.floor_le (show 0≤xj t/δ by exact div_nonneg Hrep.1 Hδ.le)
 have H':=Nat.lt_floor_add_one (xj t/δ)
 change 0≤xj t/δ-(⌊xj t/δ⌋₊:ℝ) ∧ xj t/δ-(⌊xj t/δ⌋₊:ℝ)<1
 exact ⟨by linarith only [H],by linarith only [H']⟩
theorem x9m (N:ℕ) (hN:0<N) (t u:x3.qC)
   (H:xj t≤xj u):zb N hN t≤zb N hN u:=by
 unfold zb
 exact Nat.floor_mono (la7 H (by positivity))
theorem x1l (N:ℕ) (hN:0<N) (t:x3.qC) :
   let e:=xs N (zb N hN t)-xj t
   |e|≤2*Real.pi/(N:ℝ) ∧
     (xs N (zb N hN t):x3.qC)=t+(e:x3.qC):=by
 intro e
 have Hδ:0<2*Real.pi/(N:ℝ):=by positivity
 have H:=x86 N hN t
 have HE:e=-(2*Real.pi/(N:ℝ))*(xj t/(2*Real.pi/(N:ℝ))-(zb N hN t).val):=by
   unfold e xs
   field_simp [Hδ.ne'];ring
 refine ⟨?_,?_⟩
 · rw [HE,neg_mul,abs_neg,abs_mul,abs_of_pos Hδ,abs_of_nonneg H.1]
   have H':=la0 H.2.le Hδ.le
   simpa using H'
 · unfold e
   rw [AddCircle.coe_sub,xw]
   abel
theorem x3z {k N:ℕ} [NeZero k] (hN:0<N) (z:Fin k→x3.qC) (m:ℕ) :
   let t:=fun i=>xj (z i)
   let a:=fun i=>zb N hN (z i)
   let δ:=2*Real.pi/(N:ℝ)
   0≤x4.lift t m/δ-(ze a m:ℝ) ∧
     x4.lift t m/δ-(ze a m:ℝ)<1:=by
 intro t a δ
 have Hδ:0<δ:=by dsimp [δ];positivity
 have HM:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 have H:=x86 N hN (z (Fin.ofNat k m))
 have HE:x4.lift t m/δ-(ze a m:ℝ)=
     xj (z (Fin.ofNat k m))/δ-(zb N hN (z (Fin.ofNat k m))).val:=by
   unfold x4.lift ze
   push_cast
   dsimp [δ,t,a]
   field_simp [HM,Real.pi_ne_zero]
   rw [← Int.natCast_div,Int.cast_natCast]
   ring
 rwa [HE]
theorem x8s {k N:ℕ} [NeZero k] (hN:0<N) (z:Fin k→x3.qC) (i:Fin k) :
   let t:=fun i=>xj (z i)
   let a:=fun i=>zb N hN (z i)
   let δ:=2*Real.pi/(N:ℝ)
   |(zs a i:ℝ)-x4.gap t i/δ|≤1:=by
 intro t a δ
 have H1:=x3z hN z (i.val+1)
 have H2:=x3z hN z i.val
 change 0≤x4.lift t (i.val+1)/δ-(ze a (i.val+1):ℝ) ∧
   x4.lift t (i.val+1)/δ-(ze a (i.val+1):ℝ)<1 at H1
 change 0≤x4.lift t i.val/δ-(ze a i.val:ℝ) ∧
   x4.lift t i.val/δ-(ze a i.val:ℝ)<1 at H2
 unfold x4.gap zs
 push_cast
 rw [sub_div]
 exact abs_le.mpr ⟨by linarith only [H1.2,H2.1],by linarith only [H1.1,H2.2]⟩
theorem x9n {k n:ℕ} [NeZero k] (hN:0<k*n) (z:Fin k→x3.qC) :
   let h:=2*Real.pi/(k:ℝ)
   let t:=fun i=>xj (z i)
   let a:=fun i=>zb (k*n) hN (z i)
   (∑ i:Fin k,|(zs a i:ℝ)-(n:ℝ)|)≤
     (n:ℝ)*(∑ i:Fin k,|x4.gap t i/h-1|)+k:=by
 intro h t a
 have K:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_mul_pos_right hN
 have N:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_mul_pos_left hN
 have E:2*Real.pi/((k*n:ℕ):ℝ)=h/(n:ℝ):=by dsimp [h];push_cast;ring
 have H (i:Fin k):=x8s hN z i
 have HE (i:Fin k) : |(zs a i:ℝ)-(n:ℝ)|≤(n:ℝ)*|x4.gap t i/h-1|+1:=by
   have H':=H i
   change |(zs a i:ℝ)-x4.gap t i/(2*Real.pi/((k*n:ℕ):ℝ))|≤1 at H'
   rw [E,div_div_eq_mul_div] at H'
   have H0:(zs a i:ℝ)-(n:ℝ)=
       ((zs a i:ℝ)-x4.gap t i*n/h)+(n:ℝ)*(x4.gap t i/h-1):=by ring
   rw [H0]
   apply (abs_add_le _ _).trans
   rw [abs_mul,abs_of_pos N]
   change |(zs a i:ℝ)-x4.gap t i*n/h|≤1 at H'
   linarith only [H']
 have HS:=la3 (s:=univ) (fun i _=>HE i)
 simpa only [la5,← mul_sum,la9,card_univ,la4,lac,mul_one] using HS
end x6
end
section
namespace x6
open x3
open scoped BigOperators
open Finset Real
theorem xb0 {k N:ℕ} [NeZero N] (n:ℕ) (a:Fin k→Fin N) (p:Equiv.Perm (Fin k)) :
   x17 N n (a∘p)=x17 N n a:=by
 classical
 have E:qzc N n (a∘p)=qzc N n a:=by
   ext x
   simp only [qzc,mem_biUnion,mem_univ,true_and,Function.comp_apply]
   constructor
   · rintro ⟨i,hi⟩
     exact ⟨p i,hi⟩
   · rintro ⟨i,hi⟩
     exact ⟨p.symm i,by simpa using hi⟩
 simp [x17,E]
theorem x6u {k n:ℕ} [NeZero k] [NeZero (k*n)] (hk:4≤k)
   (hN:0<k*n) (z:Fin k→x3.qC) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   let D:=x4.xn σ (fun i=>xj (z i))
   (x17 (k*n) n (fun i=>zb (k*n) hN (z i)):ℝ)≤
     (n:ℝ)*(4*Real.sqrt ((k:ℝ)*D)+16*D)+k:=by
 intro h σ D
 let t:=fun i=>xj (z i)
 let a:=fun i=>zb (k*n) hN (z i)
 obtain ⟨p,hp⟩:=x4.x26 t
 let w:=z∘p
 have Ht:(fun i=>xj (w i))=t∘p:=rfl
 have Hpa:Monotone (a∘p):=fun i j hij=>x9m _ hN _ _ (hp hij)
 have hh:0<h:=by dsimp [h];positivity
 have h4:h≤Real.pi/2:=by
   have K:(4:ℝ)≤k:=by exact_mod_cast hk
   dsimp [h]
   apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
   nlinarith only [la1 K Real.pi_pos.le]
 have hσπ:σ≤Real.pi:=by dsimp [σ];linarith [la6]
 have hkh:(k:ℝ)*h=2*Real.pi:=by dsimp [h];field_simp
 have hg:(∑ i,x4.gap (t∘p) i)=2*Real.pi:=by
   have H:=x4.xcc (t∘p) (0:Fin k)
   change x2.arc (x4.gap (t∘p)) 0 k=2*Real.pi at H
   rw [x2.x9j] at H
   exact H
 have hg0 (i:Fin k):0≤x4.gap (t∘p) i:=by
   unfold x4.gap
   rw [x4.x1o _ _ i.isLt,show Fin.ofNat k i.val=i by simp [la8]]
   by_cases hi:i.val+1<k
   · rw [x4.x1o _ _ hi]
     apply sub_nonneg.mpr
     exact hp (by
       change i.val≤(i.val+1)%k
       rw [Nat.mod_eq_of_lt hi]
       omega)
   · have E:i.val+1=k:=by omega
     rw [E]
     unfold x4.lift
     rw [Nat.div_self (show 0<k by omega)]
     have Hi:=xr (z (p i))
     have H0:=xr (z (p 0))
     simp [la8]
     dsimp [t,Function.comp_def]
     linarith only [Hi.2,H0.1]
 have HB:=x2.xf9 (x4.gap (t∘p)) hg0 h hh h4 hk hkh hg
 have HE:=x4.x2g hk (t∘p) hp σ hσπ
 have HR : ∀ i,(t∘p) i∈Set.Icc (0:ℝ) (2*Real.pi):=fun i=>⟨(xr _).1,(xr _).2.le⟩
 rw [x4.x2s,← x4.qz2 σ hσπ t (fun i=>⟨(xr _).1,(xr _).2.le⟩)] at HE
 change x2.rankD (x4.gap (t∘p)) h σ=D at HE
 rw [HE] at HB
 have Hfloor:=x9n hN w
 change (∑ i:Fin k,|(zs (a∘p) i:ℝ)-(n:ℝ)|)≤
   (n:ℝ)*(∑ i:Fin k,|x4.gap (t∘p) i/h-1|)+k at Hfloor
 have Hcost:=x42 hN (a∘p) Hpa
 rw [xb0 n a p] at Hcost
 have HC:(x17 (k*n) n a:ℝ)=(∑ i:Fin k,|(zs (a∘p) i:ℝ)-(n:ℝ)|):=by
   exact_mod_cast Hcost
 rw [HC]
 have H:=la0 HB (show 0≤(n:ℝ) by positivity)
 linarith only [H,Hfloor]
end x6
end
section
namespace x6
open Finset
open scoped BigOperators
open x3
noncomputable def zw {k n:ℕ} [NeZero k] (hN:0<k*n) (j:x2r k n):Finset (Fin k):=
 univ.filter (fun i=>∀ l:Fin k,j.1.1.symm l<j.1.1.symm i→x1q hN j l≠x1q hN j i)
noncomputable def zh {k n:ℕ} [NeZero k] (hN:0<k*n) (j:x2r k n) (i:Fin k):x3.qC:=
 (xs (k*n) (x1q hN j i):x3.qC)
noncomputable def xk {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k)) (i:Fin k):ℝ:=
 ∑ j∈G.erase i,x2.A (xj (c i-c j))
noncomputable def xz {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k)) (i:Fin k) (t:ℝ):ℝ:=
 ∑ j∈G.erase i,x2.xo (xj (c i-c j)) t
def za {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k)) (h:ℝ):Prop:=
 2≤G.card ∧
 (∀ i∈G,∀ j∈G,i≠j→h/3≤‖c i-c j‖) ∧
 (∀ i∈G,∃ j∈G,i≠j ∧ ‖c i-c j‖≤5*h)
noncomputable def x1k (k n M:ℕ):ℝ:=
 (M:ℝ)/(2*Real.pi)*Real.sqrt (24*Real.pi/((n:ℝ)*((k:ℝ)^2-1)))
noncomputable def x2c (n M:ℕ) (S:ℝ):ℝ:=
 (M:ℝ)/(2*Real.pi)*Real.sqrt (2*Real.pi/((n:ℝ)*S))
noncomputable def zt {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k)) (i:Fin k)
   (n M:ℕ) (r:ℝ) (b:Fin M):ℝ:=
 let u:=xp ((xs M b:x3.qC)-c i)
 let N':=(n:ℝ)-100
 let L:=8*Real.log n
 let S:=xk c G i
 let Z:=x2c n M S
 (if |u|≤2*r then max (Real.exp (-N'*xz c G i u))
    (Real.exp (-3*L/4)*Real.exp (-N'*xz c G i u/4)) else 0)+
     Real.exp (-L)*Z/M
noncomputable def qz1 {k n M:ℕ} [NeZero k] (hN:0<k*n) (j:x2r k n) (i:Fin k) (b:Fin M):ℝ:=by
 classical
 let h:=2*Real.pi/(k:ℝ)
 let r:=h/10^8
 let c:=zh hN j
 let G:=zw hN j
 let Z:=x1k k n M
 exact if za c G h ∧ i∈G then
   (Z/x2c n M (xk c G i))*zt c G i n M r b
   else Z/M
theorem x9q {k n:ℕ} [NeZero k] (hN:0<k*n) (j:x2r k n) :
   ∀ i∈zw hN j,∀ l∈zw hN j,i≠l→x1q hN j i≠x1q hN j l:=by
 classical
 intro i hi l hl hil
 have H:=j.1.1.symm.injective.ne hil
 rcases lt_or_gt_of_ne H with H|H
 · exact (mem_filter.mp hl).2 i H
 · exact Ne.symm ((mem_filter.mp hi).2 l H)
theorem x1p (k n M:ℕ) (hk:2≤k) (hn:0<n) (hM:0<M):0<x1k k n M:=by
 unfold x1k
 have HK:(2:ℝ)≤k:=by exact_mod_cast hk
 have Hk:0<(k:ℝ)^2-1:=by nlinarith only [HK,sq_nonneg ((k:ℝ)-2)]
 positivity
theorem qzi (n M:ℕ) (S:ℝ) (hn:0<n) (hM:0<M) (hS:0<S):0<x2c n M S:=by
 unfold x2c
 positivity
theorem x1y {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k)) (i:Fin k)
   (n M:ℕ) (r:ℝ) (b:Fin M) (hn:0<n) (hM:0<M) (hS:0<xk c G i) :
   0<zt c G i n M r b:=by
 classical
 unfold zt
 have HZ:=qzi n M (xk c G i) hn hM hS
 dsimp only
 split_ifs
 · positivity
 · positivity
theorem x36 {k n M:ℕ} [NeZero k] (hN:0<k*n) (j:x2r k n)
   (i:Fin k) (b:Fin M) (hk:4≤k) (hn:0<n) (hM:0<M) :
   0<qz1 hN j i b:=by
 classical
 unfold qz1
 have HZ:=x1p k n M (by omega) hn hM
 dsimp only
 split_ifs with H
 · have Hh:0<2*Real.pi/(k:ℝ):=by positivity
   obtain ⟨j',hj',hij,hnear⟩:=H.1.2.2 i H.2
   have Hpos (l:Fin k) (hl:l∈(zw hN j).erase i) :
     0<x2.A (xj (zh hN j i-zh hN j l)):=by
     have Hs:=H.1.2.1 i H.2 l (mem_erase.mp hl).2 (Ne.symm (mem_erase.mp hl).1)
     have hd:0<‖zh hN j i-zh hN j l‖:=(by positivity:0<(2*Real.pi/(k:ℝ))/3).trans_le Hs
     have ht:=xr (zh hN j i-zh hN j l)
     have Ht:0<xj (zh hN j i-zh hN j l):=by
       have HE:=zj _ _ _ ⟨ht.1,ht.2.le⟩ (xw _)
       have HD:=HE ▸ min_le_left _ _
       exact hd.trans_le HD
     have HS:=x2.qzd ⟨Ht,ht.2⟩
     unfold x2.A
     positivity
   have HS:0<xk (zh hN j) (zw hN j) i:=by
     unfold xk
     exact sum_pos Hpos ⟨j',mem_erase.mpr ⟨Ne.symm hij,hj'⟩⟩
   exact mul_pos (div_pos HZ (qzi n M _ hn hM HS)) (x1y _ _ _ n M _ b hn hM HS)
 · positivity
end x6
end
section
namespace x6
open x3
open scoped BigOperators
open Finset Real
theorem x5f {k n:ℕ} (hN:0<k*n) (hn:10≤n)
   (u v:x3.qC) (hsep:(2*Real.pi/(k:ℝ))/2<‖u-v‖) :
   zb (k*n) hN u≠zb (k*n) hN v:=by
 intro H
 let δ:=2*Real.pi/((k*n:ℕ):ℝ)
 let e:=xs (k*n) (zb (k*n) hN u)-xj u
 let f:=xs (k*n) (zb (k*n) hN v)-xj v
 obtain ⟨He,HE⟩:=x1l (k*n) hN u
 obtain ⟨Hf,HF⟩:=x1l (k*n) hN v
 change (xs (k*n) (zb (k*n) hN u):x3.qC)=u+(e:x3.qC) at HE
 change (xs (k*n) (zb (k*n) hN v):x3.qC)=v+(f:x3.qC) at HF
 rw [H] at HE
 have E:u-v=((f-e:ℝ):x3.qC):=by
   rw [AddCircle.coe_sub]
   calc u-v=(u+(e:x3.qC))-(v+(f:x3.qC))+((f:x3.qC)-(e:x3.qC)):=by abel
        _=_:=by rw [← HE,← HF,sub_self,zero_add]
 have HH:=x1.x21 (f-e) 0
 change ‖(((f-e:ℝ):x3.qC)-(0:ℝ):x3.qC)‖≤|f-e-0| at HH
 simp only [AddCircle.coe_zero,sub_zero] at HH
 rw [E] at hsep
 have HT:=abs_sub_le f 0 e
 simp only [sub_zero,zero_sub,abs_neg] at HT
 change |e|≤δ at He
 change |f|≤δ at Hf
 have K:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_mul_pos_right hN
 have N:(10:ℝ)≤n:=by exact_mod_cast hn
 have Hδ:2*δ≤(2*Real.pi/(k:ℝ))/2:=by
   dsimp [δ];push_cast
   rw [show 2*(2*Real.pi/((k:ℝ)*n))=4*Real.pi/((k:ℝ)*n) by ring,show (2*Real.pi/(k:ℝ))/2=Real.pi/(k:ℝ) by ring]
   apply (div_le_div_iff₀ (show 0<(k:ℝ)*n by positivity) K).mpr
   have H:=la1 N (show 0≤Real.pi*(k:ℝ) by positivity)
   nlinarith only [H,show 0≤Real.pi*(k:ℝ) by positivity]
 linarith only [hsep,HH,HT,He,Hf,Hδ]
noncomputable def qzp {k n:ℕ} (hN:0<k*n) (c:Fin k→x3.qC) (G:Finset (Fin k))
   (i:Fin k):Fin (k*n):=by
 classical
 exact if i∈G then zb (k*n) hN (c i)
   else if h:G.Nonempty then zb (k*n) hN (c h.choose) else ⟨0,hN⟩
theorem xc1 {k n:ℕ} [NeZero k] (hN:0<k*n) (hn:10≤n)
   (c:Fin k→x3.qC) (G:Finset (Fin k))
   (hsep : ∀ i∈G,∀ j∈G,i≠j→(2*Real.pi/(k:ℝ))/2<‖c i-c j‖)
   (hne : ∀ i∈G,∃ j∈G,i≠j ∧ ‖c i-c j‖≤4*(2*Real.pi/(k:ℝ))) :
   ∃ j:x2r k n,x1q hN j=qzp hN c G ∧
     Monotone (qzp hN c G∘j.1.1) ∧
     (∀ i,((j.2 i).2.val:ℤ)=|zs (qzp hN c G∘j.1.1) i-(n:ℤ)|) ∧
     (G.Nonempty→zw hN j=G) ∧
     (¬G.Nonempty→¬za (zh hN j) (zw hN j) (2*Real.pi/(k:ℝ))):=by
 classical
 let a:=qzp hN c G
 let key:Fin k→ℕ:=fun i=>2*(a i).val+(if i∈G then 0 else 1)
 let p:=Tuple.sort key
 have hp:Monotone (key∘p):=Tuple.monotone_sort key
 have hpa:Monotone (a∘p):=by
   intro i l hil
   have H:=hp hil
   dsimp [key,Function.comp_def] at H ⊢
   split_ifs at H<;> omega
 obtain ⟨j,Hjp,Ha,Hnonneg,Hsum,Hcost⟩:=xad hN a p hpa
 have Hkey (i l:Fin k) (H:j.1.1.symm i<j.1.1.symm l):key i≤key l:=by
   rw [Hjp] at H
   simpa [Function.comp_def] using hp H.le
 have Horder (i l:Fin k) (H:key i<key l):j.1.1.symm i<j.1.1.symm l:=by
   by_contra HH
   have HH' : p.symm l≤p.symm i:=by rw [Hjp] at HH;exact le_of_not_gt HH
   have HC:=hp HH'
   simp [Function.comp_def] at HC
   omega
 have Hgood (i l:Fin k) (hi:i∈G) (hl:l∈G) (H:a i=a l):i=l:=by
   by_contra Hneq
   have HD:=x5f hN hn (c i) (c l) (hsep i hi l hl Hneq)
   exact HD (by simpa [a,qzp,hi,hl] using H)
 refine ⟨j,Ha,by rw [Hjp];exact hpa,by rw [Hjp];exact Hcost,?_,?_⟩
 · intro HG
   ext i
   simp only [zw,mem_filter,mem_univ,true_and]
   rw [Ha]
   constructor
   · intro H
     by_contra hi
     let g:=HG.choose
     have hg:g∈G:=HG.choose_spec
     have HF:a i=a g:=by simp [a,qzp,hi,HG,g,hg]
     have HK:key g<key i:=by simp [key,hi,hg,HF]
     exact H g (Horder g i HK) HF.symm
   · intro hi l hl
     intro HE
     by_cases hg:l∈G
     · have E:=Hgood l i hg hi HE
       subst l;exact (lt_irrefl _) hl
     · have HK:=Hkey l i hl
       simp [key,hi,hg,HE] at HK
 · intro HG Hgeo
   have HC (i:Fin k):a i=⟨0,hN⟩:=by
     have hi:i∉G:=fun hi=>HG ⟨i,hi⟩
     simp [a,qzp,hi,HG]
   have HD:=x9q hN j
   have Hcard:2≤(zw hN j).card:=Hgeo.1
   obtain ⟨i,hi,l,hl,hil⟩:=Finset.one_lt_card.mp (show 1<(zw hN j).card by omega)
   exact HD i hi l hl hil (by rw [Ha,HC,HC])
end x6
end
section
namespace x6
open x3
open scoped BigOperators
open Finset Real
theorem x5k (N:ℕ) (hN:0<N) (u v:x3.qC) :
   |‖(xs N (zb N hN u):x3.qC)-(xs N (zb N hN v):x3.qC)‖-‖u-v‖|≤
     2*(2*Real.pi/(N:ℝ)):=by
 let e:=xs N (zb N hN u)-xj u
 let f:=xs N (zb N hN v)-xj v
 obtain ⟨He,HE⟩:=x1l N hN u
 obtain ⟨Hf,HF⟩:=x1l N hN v
 change (xs N (zb N hN u):x3.qC)=u+(e:x3.qC) at HE
 change (xs N (zb N hN v):x3.qC)=v+(f:x3.qC) at HF
 rw [HE,HF]
 have H:=abs_norm_sub_norm_le ((u+(e:x3.qC))-(v+(f:x3.qC))) (u-v)
 have E:(u+(e:x3.qC))-(v+(f:x3.qC))-(u-v)=((e-f:ℝ):x3.qC):=by
   rw [AddCircle.coe_sub]
   have Hcancel (a b U V:x3.qC):(a+U)-(b+V)-(a-b)=U-V:=by abel
   exact Hcancel u v (e:x3.qC) (f:x3.qC)
 rw [E] at H
 have Hcd:=x1.x21 (e-f) 0
 change ‖(((e-f:ℝ):x3.qC)-(0:ℝ):x3.qC)‖≤|e-f-0| at Hcd
 simp only [AddCircle.coe_zero,sub_zero] at Hcd
 have HT:=abs_sub_le e 0 f
 simp only [sub_zero,zero_sub,abs_neg] at HT
 exact H.trans (Hcd.trans (HT.trans (by linarith only [He,Hf])))
theorem x7n {k n:ℕ} [NeZero k] (hN:0<k*n) (hn:12≤n)
   (c:Fin k→x3.qC) (G:Finset (Fin k)) (j:x2r k n)
   (HG:G.Nonempty) (Ha:x1q hN j=qzp hN c G)
   (Hd:zw hN j=G)
   (hsep : ∀ i∈G,∀ l∈G,i≠l→(2*Real.pi/(k:ℝ))/2<‖c i-c l‖)
   (hnear : ∀ i∈G,∃ l∈G,i≠l ∧ ‖c i-c l‖≤4*(2*Real.pi/(k:ℝ))) :
   za (zh hN j) (zw hN j) (2*Real.pi/(k:ℝ)):=by
 let h:=2*Real.pi/(k:ℝ)
 let d:=zh hN j
 have hh:0<h:=by
   have K0:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_mul_pos_right hN
   dsimp [h];positivity
 have Hn:(12:ℝ)≤n:=by exact_mod_cast hn
 have HK:0<(n:ℝ):=by linarith
 have Herror:2*(2*Real.pi/((k*n:ℕ):ℝ))≤h/6:=by
   rw [show 2*Real.pi/((k*n:ℕ):ℝ)=h/(n:ℝ) by dsimp [h];push_cast;ring]
   rw [show 2*(h/(n:ℝ))=2*h/(n:ℝ) by ring]
   apply (div_le_iff₀ HK).mpr
   have H:=la1 Hn hh.le
   linarith only [H]
 have Hc (i:Fin k) (hi:i∈G):d i=(xs (k*n) (zb (k*n) hN (c i)):x3.qC):=by
   unfold d zh
   rw [Ha]
   simp [qzp,hi]
 rw [Hd]
 change 2≤G.card ∧ (∀ i∈G,∀ l∈G,i≠l→h/3≤‖d i-d l‖) ∧
   (∀ i∈G,∃ l∈G,i≠l ∧ ‖d i-d l‖≤5*h)
 have Hdist (i l:Fin k) (hi:i∈G) (hl:l∈G) :
     |‖d i-d l‖-‖c i-c l‖|≤h/6:=by
   rw [Hc i hi,Hc l hl]
   exact (x5k (k*n) hN (c i) (c l)).trans Herror
 obtain ⟨i,hi⟩:=HG
 obtain ⟨l,hl,hil,_⟩:=hnear i hi
 refine ⟨by have H:=Finset.one_lt_card.mpr ⟨i,hi,l,hl,hil⟩;omega,?_,?_⟩
 · intro j hj l hl hjl
   have H:=abs_le.mp (Hdist j l hj hl)
   have Hsep:=hsep j hj l hl hjl
   change h/2<‖c j-c l‖ at Hsep
   linarith only [H.1,Hsep]
 · intro j hj
   obtain ⟨l,hl,hjl,HL⟩:=hnear j hj
   have H:=abs_le.mp (Hdist j l hj hl)
   change ‖c j-c l‖≤4*h at HL
   exact ⟨l,hl,hjl,by linarith only [H.2,HL,hh]⟩
end x6
end
section
namespace xf
theorem xg0 (n:ℝ) (hn:(10:ℝ)^40≤ n) :
   Real.log n≤ (360/(10:ℝ)^40)*n:=by
 let c:ℝ:=(10:ℝ)^40
 let x:=n/c
 have hc:0< c:=by dsimp [c]; positivity
 have hx:1≤ x:=by dsimp [x]; apply (le_div_iff₀ hc).mpr; simpa [c] using hn
 have hxp:0< x:=by linarith
 have hl:=Real.log_le_sub_one_of_pos hxp
 have h10:Real.log (10:ℝ)≤ 9:=by
   have h:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)
   linarith
 have hcLog:Real.log c≤ 360:=by
   dsimp [c]
   rw [Real.log_pow]
   norm_num
   linarith
 have eq:c*x=n:=by dsimp [x]; field_simp
 calc
   Real.log n=Real.log c+ Real.log x:=by rw [← Real.log_mul hc.ne' hxp.ne',eq]
   _≤ 360+(x-1):=add_le_add hcLog hl
   _≤ 360*x:=by linarith
   _=_:=by dsimp [x,c]; ring
theorem xgk (n D:ℝ) (hn:(10:ℝ)^40≤ n) (hD:0≤ D) :
   3*10^30*n*Real.log n*D+ 8*10^26*n*D≤ (1/1000:ℝ)*n^2*D:=by
 have np:0≤ n:=by linarith
 have h1:=la0 (xg0 n hn) (show 0≤ 3*10^30*n*D by positivity)
 have h2:=la1 hn (show 0≤ n*D by positivity)
 nlinarith only [h1,h2,mul_nonneg (sq_nonneg n) hD]
theorem xgf (n k D:ℝ) (hn:0≤ n) (_hk:0≤ k)
   (hwidth:(10:ℝ)^44*k≤ n^2) (hD:(1:ℝ)/10^27≤ D) :
   Real.sqrt (k*D)≤ n*D/10^8:=by
 have hd:0≤ D:=by linarith
 have h1:=la1 hwidth hd
 have h2:=la0 hD (show 0≤ n^2*D by positivity)
 have h3:k*D≤ (n*D/10^8)^2:=by nlinarith only [h1,h2,mul_nonneg (sq_nonneg n) hd]
 apply (Real.sqrt_le_iff).2
 exact ⟨by positivity,h3⟩
theorem xfw (n k D:ℝ) (hn:(10:ℝ)^40≤ n) (hk:0≤ k)
   (hwidth:(10:ℝ)^44*k≤ n^2) (hD:(1:ℝ)/10^27≤ D) :
   (1/(2*10^38):ℝ)*(6*n*Real.sqrt (k*D)+2*10^27*n*D+k)≤
     (1/1000:ℝ)*n^2*D:=by
 have np:0≤ n:=by linarith
 have dp:0≤ D:=by linarith
 have h1:=la0 (xgf n k D np hk hwidth hD) (show 0≤ 6*n by positivity)
 have h2:=la1 hn (show 0≤ n*D by positivity)
 have h3:=la0 hD (sq_nonneg n)
 nlinarith only [h1,h2,h3,hwidth,mul_nonneg (sq_nonneg n) dp]
theorem xfr (D:ℝ) (hD:(1:ℝ)/10^27≤ D) :
   0.98*D≥ 3/(10:ℝ)^33+ (1/1000:ℝ)*D:=by
 linarith
end xf
namespace x6
open x3
open scoped BigOperators
open Finset Real
theorem xa3 {k n:ℕ} [NeZero k] [NeZero (k*n)] {A:Type*}
   [Fintype A] [Nonempty A] [DecidableEq A] (hk:4≤k) (hn:10^40≤n) (hw:10^44*k≤n^2)
   (hN:0<k*n) (z:Fin k→A→x3.qC) (c:Fin k→x3.qC) (G:Finset (Fin k)) :
   let h:=2*Real.pi/(k:ℝ)
   let σ:=h/100
   let r:=h/10^8
   let w:=fun i=>xt (z i) (c i) r
   let D0:=z1 w σ
   1/10^27≤D0 →
   (∑ i:Fin k,(1-z2 (z i) (c i) r))≤3*10^25*D0 →
   ((k:ℝ)-(G.card:ℝ))≤4*10^26*D0 →
   (∀ i∈G,∀ j∈G,i≠j→h/2<‖c i-c j‖) →
   (∀ i∈G,∃ j∈G,i≠j ∧ ‖c i-c j‖≤4*h) →
   ∃ j:x2r k n,x1q hN j=qzp hN c G ∧
     (G.Nonempty→zw hN j=G ∧ za (zh hN j) G h) ∧
     (¬G.Nonempty→¬za (zh hN j) (zw hN j) h) ∧
     (1/(2*10^38):ℝ)*(∑ i:Fin k,((j.2 i).2.val:ℝ))≤(n:ℝ)^2*D0/1000:=by
 classical
 intro h σ r w D0 hD0 hout hbad hsep hnear
 have HN:(10:ℝ)^40≤n:=by exact_mod_cast hn
 have HW:(10:ℝ)^44*k≤(n:ℝ)^2:=by exact_mod_cast hw
 obtain ⟨x,hd,hcount,heq⟩:=x5v hk z c G hout hbad
 let v:=fun i=>w i (x i)
 let a:=fun i=>zb (k*n) hN (v i)
 let b:=qzp hN c G
 let s:=(univ\G)∪zf z c r x
 have HE (i:Fin k) (hi:i∉s):a i=b i:=by
   have H:i∉univ\G ∧ i∉zf z c r x:=not_or.mp (by simpa only [s,mem_union] using hi)
   have hg:i∈G:=by simpa using H.1
   have HR:=heq i hg H.2
   change v i=c i at HR
   simp [a,b,qzp,hg,HR]
 have Hmove:=xa1 (k*n) n a b s HE
 have HmoveR:(x17 (k*n) n b:ℝ)≤(x17 (k*n) n a:ℝ)+2*(n:ℝ)*(s.card:ℝ):=by exact_mod_cast Hmove
 have HC:=x6u hk hN v
 let D:=x4.xn σ (fun i=>xj (v i))
 change (x17 (k*n) n a:ℝ)≤(n:ℝ)*(4*Real.sqrt ((k:ℝ)*D)+16*D)+k at HC
 change D≤2*D0 at hd
 change (s.card:ℝ)≤5*10^26*D0 at hcount
 obtain ⟨j,Hj,Hsort,Hmag,Hgood,Hempty⟩:=xc1 hN (by omega) c G hsep hnear
 have Hunion:=x42 hN (b∘j.1.1) Hsort
 rw [xb0 n b] at Hunion
 have Hm:(x17 (k*n) n b:ℝ)=∑ i:Fin k,((j.2 i).2.val:ℝ):=by
   have HH:(x17 (k*n) n b:ℤ)=∑ i:Fin k,((j.2 i).2.val:ℤ):=by
     rw [Hunion]
     exact la2 rfl fun i _=>(Hmag i).symm
   exact_mod_cast HH
 have Hsqrt:Real.sqrt ((k:ℝ)*D)≤(3:ℝ)/2*Real.sqrt ((k:ℝ)*D0):=by
   have H:=Real.sqrt_le_sqrt (la0 hd (show 0≤(k:ℝ) by positivity))
   have HS:Real.sqrt ((k:ℝ)*(2*D0))≤(3:ℝ)/2*Real.sqrt ((k:ℝ)*D0):=by
     rw [show (k:ℝ)*(2*D0)=2*((k:ℝ)*D0) by ring,Real.sqrt_mul (by norm_num:(0:ℝ)≤2)]
     exact la1 (show Real.sqrt 2≤(3:ℝ)/2 by rw [Real.sqrt_le_iff];norm_num) (Real.sqrt_nonneg _)
   exact H.trans HS
 have Htotal:(∑ i:Fin k,((j.2 i).2.val:ℝ))≤
     6*(n:ℝ)*Real.sqrt ((k:ℝ)*D0)+2*10^27*(n:ℝ)*D0+k:=by
   rw [Hm] at HmoveR
   have H1:=la0 Hsqrt (show 0≤(n:ℝ) by positivity)
   have H2:=la0 hd (show 0≤(n:ℝ) by positivity)
   have H3:=la0 hcount (show 0≤(n:ℝ) by positivity)
   have H4:0≤(n:ℝ)*D0:=by positivity
   nlinarith only [HmoveR,HC,H1,H2,H3,H4]
 have HB:=xf.xfw n k D0 HN (by positivity) HW hD0
 refine ⟨j,Hj,?_,Hempty,?_⟩
 · intro HG
   have HD:=Hgood HG
   exact ⟨HD,by have H:=x7n hN (by omega) c G j HG Hj HD hsep hnear;simpa [HD] using H⟩
 · exact (la0 Htotal (by positivity)).trans (by simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using HB)
end x6
end
section
namespace x6
open Finset
open scoped BigOperators
theorem x3f (s:Finset ℝ) (d:ℝ) (hd:0<d)
   (hmin : ∀ x∈s,d≤x) (hsep : ∀ x∈s,∀ y∈s,x≠y→d≤|x-y|) :
   (∑ x∈s,1/x^2)≤2/d^2:=by
 classical
 let f:=s.orderEmbOfFin (rfl:s.card=s.card)
 have hf (i:Fin s.card):f i∈s:=s.orderEmbOfFin_mem rfl i
 have H (j:ℕ) (hj:j<s.card):d*((j:ℝ)+1)≤f ⟨j,hj⟩:=by
   induction j with
   | zero=> simpa using hmin (f ⟨0,hj⟩) (hf ⟨0,hj⟩)
   | succ j ih=>
     have hj' : j<s.card:=by omega
     let i:Fin s.card:=⟨j,hj'⟩
     let i' : Fin s.card:=⟨j+1,hj⟩
     have Hil:i< i':=by change j<j+1;omega
     have HF:f i<f i':=f.strictMono Hil
     have HE:=hsep (f i') (hf i') (f i) (hf i) (ne_of_gt HF)
     rw [abs_of_nonneg (sub_nonneg.mpr HF.le)] at HE
     have HH:=ih hj'
     push_cast
     change d*((j:ℝ)+1+1)≤f i'
     linarith only [HH,HE]
 have Hsum:(∑ x∈s,1/x^2)=∑ i:Fin s.card,1/(f i)^2:=by
   calc
     _= ∑ x∈univ.image f,1/x^2:=by rw [show univ.image f=s from s.image_orderEmbOfFin_univ rfl]
     _=_:=sum_image (fun i _ j _ H=>f.injective H)
 rw [Hsum]
 have Hpt (i:Fin s.card):1/(f i)^2≤(1/d^2)*(1/((i.val:ℝ)+1)^2):=by
   have H0:=H i.val i.isLt
   have hpos:0<d*((i.val:ℝ)+1):=by positivity
   have HS:=pow_le_pow_left₀ hpos.le H0 2
   have HH:=one_div_le_one_div_of_le (by positivity:0<(d*((i.val:ℝ)+1))^2) HS
   rw [show (1/d^2)*(1/((i.val:ℝ)+1)^2)=1/(d*((i.val:ℝ)+1))^2 by field_simp [hd.ne',show ((i.val:ℝ)+1)≠0 by positivity]<;> ring]
   exact HH
 have HS:=la3 (s:=univ) (fun i _=>Hpt i)
 have E:(∑ i:Fin s.card,1/((i.val:ℝ)+1)^2)=∑ j∈range s.card,1/((j:ℝ)+1)^2:=Fin.sum_univ_eq_sum_range (fun j:ℕ=>1/((j:ℝ)+1)^2) s.card
 rw [← mul_sum,E] at HS
 have H2:=x5.xai s.card
 have H3:(∑ j∈range s.card,1/((j:ℝ)+1)^2)≤2:=by simpa [Nat.cast_add,Nat.cast_one] using H2
 exact HS.trans (by have HH:=la0 H3 (by positivity:0≤1/d^2);convert HH using 1;ring)
end x6
namespace x3
open Finset
open scoped BigOperators
theorem x3y {I:Type*} [Fintype I] [DecidableEq I]
   (G:Finset I) (c:I→x3.qC) (i:I) (hi:i∈G) (h:ℝ) (hh:0<h)
   (hsep : ∀ j∈G,∀ l∈G,j≠l→h/3≤‖c j-c l‖) :
   (∑ j∈G.erase i,x2.A (xj (c i-c j)))≤9*Real.pi^2/h^2:=by
 classical
 let T:=G.erase i
 let u:=fun j=>xp (c j-c i)
 have Hu (j:I) (hj:j∈T):h/3≤|u j|:=by
   dsimp [u];rw [← qzf]
   exact hsep j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1
 have Hdiff (j l:I) (hj:j∈T) (hl:l∈T) (hjl:j≠l):h/3≤|u j-u l|:=by
   have E:x1.cd (u j) (u l)=‖c j-c l‖:=by
     unfold x1.cd u
     rw [AddCircle.coe_sub,x14,x14]
     congr 1
     abel
   have H:=hsep j (mem_erase.mp hj).2 l (mem_erase.mp hl).2 hjl
   rw [← E] at H
   exact H.trans (x1.x21 _ _)
 let P:=T.filter (fun j=>0<u j)
 let Q:=T.filter (fun j=>u j≤0)
 have Hpt : ∀ j∈T,0< |u j|:=fun j hj=>(by positivity:0<h/3).trans_le (Hu j hj)
 have HP:(∑ j∈P,1/(u j)^2)≤2/(h/3)^2:=by
   let s:=P.image u
   have H1 : ∀ x∈s,h/3≤x:=by
     intro x hx
     obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
     simpa [abs_of_pos (mem_filter.mp hj).2] using Hu j (mem_filter.mp hj).1
   have H2 : ∀ x∈s,∀ y∈s,x≠y→h/3≤|x-y|:=by
     intro x hx y hy hxy
     obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
     obtain ⟨l,hl,rfl⟩:=mem_image.mp hy
     exact Hdiff j l (mem_filter.mp hj).1 (mem_filter.mp hl).1 (fun H=>hxy (congrArg u H))
   have HB:=x6.x3f s (h/3) (by positivity) H1 H2
   have HE:(∑ x∈s,1/x^2)=∑ j∈P,1/(u j)^2:=by
     unfold s
     rw [sum_image]
     intro j hj l hl H
     by_contra Hneq
     have HH:=Hdiff j l (mem_filter.mp hj).1 (mem_filter.mp hl).1 Hneq
     rw [H,sub_self,abs_zero] at HH
     linarith
   rwa [HE] at HB
 have HQ:(∑ j∈Q,1/(u j)^2)≤2/(h/3)^2:=by
   let s:=Q.image (fun j=>-u j)
   have H1 : ∀ x∈s,h/3≤x:=by
     intro x hx
     obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
     simpa [abs_of_nonpos (mem_filter.mp hj).2] using Hu j (mem_filter.mp hj).1
   have H2 : ∀ x∈s,∀ y∈s,x≠y→h/3≤|x-y|:=by
     intro x hx y hy hxy
     obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
     obtain ⟨l,hl,rfl⟩:=mem_image.mp hy
     have H:=Hdiff j l (mem_filter.mp hj).1 (mem_filter.mp hl).1 (fun H=>hxy (congrArg (fun i=>-u i) H))
     rwa [show -u j-(-u l)= -(u j-u l) by ring,abs_neg]
   have HB:=x6.x3f s (h/3) (by positivity) H1 H2
   have HE:(∑ x∈s,1/x^2)=∑ j∈Q,1/(u j)^2:=by
     unfold s
     rw [sum_image]
     · simp [neg_sq]
     · intro j hj l hl H
       by_contra Hneq
       have HH:=Hdiff j l (mem_filter.mp hj).1 (mem_filter.mp hl).1 Hneq
       have H' : u j=u l:=neg_injective H
       rw [H',sub_self,abs_zero] at HH
       linarith
   rwa [HE] at HB
 have Hsum:(∑ j∈T,1/(u j)^2)≤4/(h/3)^2:=by
   have HU:P∪Q=T:=by
     ext j
     by_cases hj:j∈T
     · by_cases H0:0<u j
       · simp [P,Q,hj,H0]
       · simp [P,Q,hj,le_of_not_gt H0]
     · simp [P,Q,hj]
   have Hd:Disjoint P Q:=by
     apply disjoint_left.mpr
     intro j hj hj'
     linarith only [(mem_filter.mp hj).2,(mem_filter.mp hj').2]
   rw [← HU,sum_union Hd]
   rw [show (4:ℝ)/(h/3)^2=2/(h/3)^2+2/(h/3)^2 by ring]
   exact add_le_add HP HQ
 have HA (j:I) (hj:j∈T):x2.A (xj (c i-c j))≤(Real.pi^2/4)*(1/(u j)^2):=by
   let t:=xj (c i-c j)
   have ht:=xr (c i-c j)
   have Hnorm : ‖c i-c j‖=|u j|:=by rw [← norm_neg,neg_sub,qzf]
   have Hd:=zj (c i) (c j) t ⟨ht.1,ht.2.le⟩ (xw _)
   have Ht:0<t:=by have H:=Hd ▸ min_le_left t (2*Real.pi-t);rw [Hnorm] at H;linarith [Hpt j hj]
   have Hsin:=x2.xcs (show t∈Set.Ioo 0 (2*Real.pi) from ⟨Ht,ht.2⟩)
   change min t (2*Real.pi-t)/Real.pi≤Real.sin (t/2) at Hsin
   rw [← Hd,Hnorm] at Hsin
   have Hsinpos:=x2.qzd ⟨Ht,ht.2⟩
   have H2:=(div_le_iff₀ la6).mp Hsin
   have H2sq:=pow_le_pow_left₀ (abs_nonneg _) H2 2
   rw [sq_abs,mul_pow] at H2sq
   unfold x2.A
   change 1/(4*Real.sin (t/2)^2)≤(Real.pi^2/4)*(1/(u j)^2)
   apply (div_le_iff₀ (show 0<4*Real.sin (t/2)^2 by positivity)).mpr
   have Hu0' : 0<(u j)^2:=by
     have H:=pow_pos (Hpt j hj) 2
     simpa [sq_abs] using H
   have EE:(Real.pi^2/4*(1/(u j)^2))*(4*Real.sin (t/2)^2)=
     (Real.pi^2*Real.sin (t/2)^2)/(u j)^2:=by ring
   rw [EE]
   exact (le_div_iff₀ Hu0').mpr (by simpa [mul_comm] using H2sq)
 have HH:=la3 HA
 rw [← mul_sum] at HH
 refine HH.trans (la0 Hsum (by positivity)) |>.trans_eq ?_
 ring
end x3
end
section
open scoped BigOperators
open Real Finset
namespace Astra2.GaussianMass
theorem xep (z:ℂ) (N:ℕ) :
   (1-z)*(∑ r ∈ range N,(r:ℂ)*z^r)=
     z*(∑ r ∈ range N,z^r) - (N:ℂ)*z^N:=by
 induction N with
 | zero=> simp
 | succ N ih=>
   rw [sum_range_succ,sum_range_succ,Nat.cast_succ,pow_succ,mul_add,mul_add,ih]
   ring
theorem xbk (z:ℂ) (hz : ‖z‖=1):star z* z=1:=by
 rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,hz]
 norm_num
theorem xf7 {k:ℕ} (hk:0< k) {w:ℂ} (hw:IsPrimitiveRoot w k)
   (hu : ‖w‖=1) (i j:Fin k) :
   (∑ d:Fin k,w^(d.val*i.val)* star (w^(d.val*j.val)))=
     if i=j then (k:ℂ) else 0:=by
 classical
 let q:=w^i.val* star (w^j.val)
 have he (d:Fin k):w^(d.val*i.val)*star (w^(d.val*j.val))=q^d.val:=by
   calc
     _=(w^i.val)^d.val* star ((w^j.val)^d.val):=by
       rw [← pow_mul,← pow_mul,Nat.mul_comm i.val d.val,Nat.mul_comm j.val d.val]
     _=_:=by rw [star_pow]; unfold q; rw [mul_pow]
 simp_rw [he]
 have huj : ‖w^j.val‖=1:=by simp [norm_pow,hu]
 by_cases hh:i=j
 · subst j
   have hq:q=1:=by
     change w^i.val* star (w^i.val)=1
     rw [mul_comm]
     exact xbk _ huj
   simp [hq]
 · have hq:q≠1:=by
     intro h
     have hh' : w^i.val=w^j.val:=by
       calc
         _=(w^i.val*star (w^j.val))*w^j.val:=by rw [mul_assoc,xbk _ huj,mul_one]
         _=_:=by change q*w^j.val=_; rw [h,one_mul]
     exact hh (Fin.ext (hw.pow_inj i.isLt j.isLt hh'))
   have hqk:q^k=1:=by
     change (w^i.val* star (w^j.val))^k=1
     rw [mul_pow,← star_pow,← pow_mul,← pow_mul,Nat.mul_comm i.val k,Nat.mul_comm j.val k,
       pow_mul,pow_mul,hw.pow_eq_one]
     simp
   rw [if_neg hh,Fin.sum_univ_eq_sum_range]
   exact (mul_eq_zero.mp (show (∑ d ∈ range k,q^d)*(q-1)=0 by rw [geom_sum_mul,hqk,sub_self])).resolve_right (sub_ne_zero.mpr hq)
theorem xdu {k:ℕ} (hk:0< k) {w:ℂ} (hw:IsPrimitiveRoot w k)
   (hu : ‖w‖=1) (a:Fin k → ℂ) :
   (∑ d:Fin k,(‖∑ i:Fin k,a i*w^(d.val*i.val)‖^2:ℝ))=
     (k:ℝ)*∑ i:Fin k,‖a i‖^2:=by
 classical
 have H (d:Fin k) :
     (((‖∑ i:Fin k,a i*w^(d.val*i.val)‖^2:ℝ):ℂ))=
       ∑ i:Fin k,∑ j:Fin k,
         (a i*star (a j))*(w^(d.val*i.val)*star (w^(d.val*j.val))):=by
   rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
   simp only [← Complex.star_def,star_sum,star_mul,sum_mul,mul_sum]
   apply la2 rfl
   intro i _
   apply la2 rfl
   intro j _
   ring
 have h:(∑ d:Fin k,(((‖∑ i:Fin k,a i*w^(d.val*i.val)‖^2:ℝ):ℂ)))=
     ∑ i:Fin k,∑ j:Fin k,(a i*star (a j))*
       ∑ d:Fin k,w^(d.val*i.val)*star (w^(d.val*j.val)):=by
   simp_rw [H]
   rw [sum_comm]
   apply la2 rfl
   intro i _
   rw [sum_comm]
   apply la2 rfl
   intro j _
   rw [mul_sum]
 simp_rw [xf7 hk hw hu] at h
 have h2:(∑ i:Fin k,∑ j:Fin k,(a i*star (a j))*
      (if i=j then (k:ℂ) else 0))=(k:ℂ)*∑ i:Fin k,(((‖a i‖^2:ℝ):ℂ)):=by
   rw [mul_sum]
   apply la2 rfl
   intro i _
   calc
     _=(a i*star (a i))*(k:ℂ):=by
       rw [sum_eq_single i]
       · simp
       · intro j _ hj
         simp [Ne.symm hj]
       · simp
     _=_:=by
       rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,← Complex.star_def]
       ring
 rw [h2] at h
 exact_mod_cast h
theorem xfa (k:ℕ) : ∑ i ∈ range k,(i:ℝ)=(k:ℝ)*(k-1)/2:=by
 induction k with
 | zero=> simp
 | succ k ih=> rw [sum_range_succ,ih,Nat.cast_succ]; ring
theorem xfg (k:ℕ) : ∑ i ∈ range k,(i:ℝ)^2=(k:ℝ)*(k-1)*(2*k-1)/6:=by
 induction k with
 | zero=> simp
 | succ k ih=> rw [sum_range_succ,ih,Nat.cast_succ]; ring
theorem xcp {k:ℕ} (hk:1<k) [NeZero k] {w:ℂ}
   (hw:IsPrimitiveRoot w k) (hu : ‖w‖=1) :
   ∑ d ∈ (univ.erase (0:Fin k)),(‖1-w^d.val‖^2)⁻¹=((k:ℝ)^2-1)/12:=by
 classical
 let S:=fun d:Fin k=> ∑ i:Fin k,(i.val:ℂ)*w^(d.val*i.val)
 have hc : ∀ d ∈ (univ.erase (0:Fin k)),
     ‖S d‖^2=(k:ℝ)^2*(‖1-w^d.val‖^2)⁻¹:=by
   intro d hd
   have hd0:=(mem_erase.mp hd).1
   let z:=w^d.val
   have hz:z≠1:=by
     intro h
     have hh:w^d.val=w^(0:ℕ):=by simpa [z] using h
     exact hd0 (Fin.ext (hw.pow_inj d.isLt (by omega) hh))
   have hzk:z^k=1:=by
     unfold z
     rw [← pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
   have hg : ∑ i ∈ range k,z^i=0:=by
     apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hz)
     rw [geom_sum_mul,hzk,sub_self]
   have he:=xep z k
   rw [hg,hzk,mul_zero,mul_one,zero_sub] at he
   have hS:S d=∑ r ∈ range k,(r:ℂ)*z^r:=by
     simpa only [S,z,← pow_mul] using
       (Fin.sum_univ_eq_sum_range (fun r:ℕ=> (r:ℂ)*z^r) k)
   rw [← hS] at he
   have hn:=congrArg norm he
   simp only [norm_mul,norm_neg,Complex.norm_natCast] at hn
   have hp : ‖1-z‖≠0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)
   change ‖S d‖^2=(k:ℝ)^2*(‖1-z‖^2)⁻¹
   rw [← hn,mul_pow]
   field_simp
 have hp:=xdu (show 0<k by omega) hw hu (fun i=> (i.val:ℂ))
 change (∑ d:Fin k,‖S d‖^2)=(k:ℝ)*∑ i:Fin k,‖(i.val:ℂ)‖^2 at hp
 have hsq : ∑ i:Fin k,‖(i.val:ℂ)‖^2=(k:ℝ)*(k-1)*(2*k-1)/6:=by
   simp only [Complex.norm_natCast]
   exact (Fin.sum_univ_eq_sum_range (fun r:ℕ=> (r:ℝ)^2) k).trans (xfg k)
 rw [hsq] at hp
 have h0 : ‖S 0‖^2=((k:ℝ)*(k-1)/2)^2:=by
   have he:S 0=((∑ i ∈ range k,(i:ℝ)):ℂ):=by
     have hf:S 0= ∑ r ∈ range k,(r:ℂ):=by
       simpa only [S,Fin.val_zero,zero_mul,pow_zero,mul_one] using
         (Fin.sum_univ_eq_sum_range (fun r:ℕ=> (r:ℂ)) k)
     rw [hf]
     simpa only [Complex.ofReal_sum,Complex.ofReal_natCast]
   have he2:(∑ i ∈ range k,(i:ℝ))=(k:ℝ)*(k-1)/2:=xfa k
   have he3:S 0=Complex.ofReal ((k:ℝ)*(k-1)/2):=by
     rw [he]
     simpa only [Complex.ofReal_sum,Complex.ofReal_natCast] using congrArg Complex.ofReal he2
   rw [he3,Complex.norm_real,Real.norm_eq_abs]
   have hk1:(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
   have hp:0≤(k:ℝ)*(k-1)/2:=div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk1)) (by norm_num)
   rw [abs_of_nonneg hp]
 have he:=sum_erase_add (s:=univ) (a:=0) (f:=fun d:Fin k=> ‖S d‖^2) (mem_univ (0:Fin k))
 rw [← he,h0] at hp
 have H : ∑ d ∈ univ.erase (0:Fin k),‖S d‖^2=
     (k:ℝ)^2* ∑ d ∈ univ.erase (0:Fin k),(‖1-w^d.val‖^2)⁻¹:=by
   rw [mul_sum]
   exact la2 rfl hc
 rw [H] at hp
 have hk0:(k:ℝ)≠0:=by positivity
 apply (mul_left_cancel₀ (pow_ne_zero 2 hk0))
 nlinarith [hp]
end Astra2.GaussianMass
namespace x2
open Finset
open scoped BigOperators
theorem x91 (k:ℕ) [NeZero k] (hk:1<k) :
   (∑ j∈Ico 1 k,A ((j:ℝ)*(2*Real.pi/k)))=((k:ℝ)^2-1)/12:=by
 classical
 let w:=x1.phase (2*Real.pi/k)
 have H:=Astra2.GaussianMass.xcp hk (x1.x56 k (by omega)) (x1.x2j _)
 change (∑ d∈univ.erase (0:Fin k),(‖1-w^d.val‖^2)⁻¹)=_ at H
 have E (d:Fin k) (hd:d∈univ.erase 0):(‖1-w^d.val‖^2)⁻¹=A ((d.val:ℝ)*(2*Real.pi/k)):=by
   unfold w A
   rw [x1.x8h k d.val (by omega) d.isLt.le]
   ring
 have HE:(∑ d∈univ.erase (0:Fin k),(‖1-w^d.val‖^2)⁻¹)=
     ∑ d∈univ.erase (0:Fin k),A ((d.val:ℝ)*(2*Real.pi/k)):=la2 rfl E
 rw [HE] at H
 have HH:=sum_erase_add (s:=univ) (a:=0) (f:=fun d:Fin k=>A ((d.val:ℝ)*(2*Real.pi/k))) (mem_univ (0:Fin k))
 rw [Fin.sum_univ_eq_sum_range (fun d:ℕ=>A ((d:ℝ)*(2*Real.pi/k))) k] at HH
 simp only [Fin.val_zero,Nat.cast_zero,zero_mul] at HH
 have H2:(∑ d∈Ico 1 k,A ((d:ℝ)*(2*Real.pi/k)))+A (0*(2*Real.pi/k))=
     ∑ d∈range k,A ((d:ℝ)*(2*Real.pi/k)):=by
   have Hset:(range k).erase 0=Ico 1 k:=by ext d;simp;omega
   rw [← Hset]
   simpa only [Nat.cast_zero] using sum_erase_add (s:=range k) (a:=0) (f:=fun d:ℕ=>A ((d:ℝ)*(2*Real.pi/k))) (mem_range.mpr (by omega))
 simp only [zero_mul] at H2
 linarith only [H,HH,H2]
end x2
end
section
open Real Finset
open scoped BigOperators
namespace xh
theorem xbp {I J:Type*} [Fintype I] [Fintype J] [Nonempty J]
   (A:I→J→ℝ) (a:J→ℝ) (hp : ∀ i j,0<A i j) (ha : ∀ j,0<a j)
   (hcol : ∀ j,0≤∑ i,Real.log (A i j/a j)) :
   0≤∑ i,Real.log ((∑ j,A i j)/(∑ j,a j)):=by
 classical
 let S:ℝ:=∑ j,a j
 have hS:0<S:=sum_pos (fun j _=>ha j) univ_nonempty
 let w:J→ℝ:=fun j=>a j/S
 have hw (j:J):0≤w j:=div_nonneg (ha j).le hS.le
 have hw1 : ∑ j,w j=1:=by
   unfold w
   rw [← sum_div]
   exact div_self hS.ne'
 have H (i:I):(∑ j,w j*Real.log (A i j/a j))≤Real.log ((∑ j,A i j)/S):=by
   have H:=strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun j _=>hw j) hw1
     (fun j _=>show A i j/a j∈Set.Ioi 0 from div_pos (hp i j) (ha j))
   simp only [smul_eq_mul] at H
   have E:(∑ j,w j*(A i j/a j))=(∑ j,A i j)/S:=by
     rw [sum_div]
     apply la2 rfl
     intro j hj
     unfold w
     field_simp [hS.ne',(ha j).ne']
   rwa [E] at H
 have Hsum:=la3 (s:=univ) (fun i _=>H i)
 have HE:(∑ i,∑ j,w j*Real.log (A i j/a j))=
     ∑ j,w j*(∑ i,Real.log (A i j/a j)):=by
   rw [sum_comm]
   apply la2 rfl
   intro j hj
   rw [mul_sum]
 rw [HE] at Hsum
 exact (sum_nonneg (fun j _=>mul_nonneg (hw j) (hcol j))).trans Hsum
theorem xfq (m k:ℝ) (hm:2≤ m) (hk:m≤ k) :
   (k^2-1)/(m^2-1)≤(k/m)^3:=by
 have hm0:0< m:=by linarith
 have hmp:0< m^2-1:=by nlinarith only [hm,sq_nonneg (m-2)]
 have hk0:0<k:=hm0.trans_le hk
 have Hm:4≤ m^2:=by nlinarith only [hm,sq_nonneg (m-2)]
 have Hk:m^2≤k^2:=pow_le_pow_left₀ hm0.le hk 2
 have Hkm:k*m≤k^2:=by nlinarith only [la0 hk hk0.le]
 have Hbig:=la0 Hm (sq_nonneg k)
 have H0:0≤k^2*m^2-(k^2+k*m+m^2):=by nlinarith only [Hk,Hkm,Hbig,sq_nonneg k]
 have H:=mul_nonneg (sub_nonneg.mpr hk) H0
 have E:(k-m)*(k^2*m^2-(k^2+k*m+m^2))=k^3*(m^2-1)-m^3*(k^2-1):=by ring
 rw [E] at H
 rw [div_pow]
 apply (div_le_div_iff₀ hmp (by positivity)).mpr
 linarith only [H]
theorem xcq (m k:ℝ) (hm:2≤ m) (hk:m≤ k) :
   m/2*Real.log ((k^2-1)/(m^2-1))≤2*(k-m):=by
 have hm0:0< m:=by linarith
 have hk0:0<k:=hm0.trans_le hk
 have hmp:0< m^2-1:=by nlinarith only [hm,sq_nonneg (m-2)]
 have hkp:0<k^2-1:=by nlinarith only [hm,hk,sq_nonneg (k-2)]
 have H:=Real.log_le_log (div_pos hkp hmp) (xfq m k hm hk)
 rw [Real.log_pow] at H
 norm_num at H
 have H1:=Real.log_le_sub_one_of_pos (div_pos hk0 hm0)
 have H2:=la0 H (show 0≤ m/2 by positivity)
 have H3:=la0 H1 hm0.le
 have E:m*(k/m-1)=k-m:=by field_simp [hm0.ne']
 rw [E] at H3
 nlinarith only [H2,H3,hk]
end xh
namespace x2
open Real Set Finset
open scoped BigOperators
theorem x38 (t:ℝ) (ht:t∈Ioo (0:ℝ) (2*Real.pi)) :
   Real.log (A t)=2*ell t:=by
 have Hsin:=qzd ht
 unfold A ell
 rw [show 1/(4*Real.sin (t/2)^2)=((2*Real.sin (t/2))^2)⁻¹ by ring,Real.log_inv,Real.log_pow]
 ring
theorem z7 (t:ℝ) (ht:t∈Ioo (0:ℝ) (2*Real.pi)):0<A t:=by
 have H:=qzd ht
 unfold A
 positivity
theorem x48 {m:ℕ} [NeZero m] (g:Fin m→ℝ) (hg : ∀ i,0< g i)
   (htotal : ∑ i,g i=2*Real.pi) (i:Fin m) (r:ℕ) (hr:1≤r) (hr' : r< m) :
   arc g i r∈Ioo (0:ℝ) (2*Real.pi):=by
 have H0:0<arc g i r:=by
   unfold arc
   have H:=single_le_sum (s:=range r) (f:=fun j=>g (i+Fin.ofNat m j))
     (fun j hj=>(hg _).le) (mem_range.mpr (by omega:0<r))
   exact (hg _).trans_le H
 have H1:arc g i r<arc g i (r+1):=by
   unfold arc
   rw [sum_range_succ]
   linarith [hg (i+Fin.ofNat m r)]
 have H2:arc g i (r+1)≤arc g i m:=by
   unfold arc
   exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _=>(hg _).le)
 rw [x9j,htotal] at H2
 exact ⟨H0,H1.trans_le H2⟩
theorem x9i {m:ℕ} [NeZero m] (hm:2≤ m) (g:Fin m→ℝ) (hg : ∀ i,0< g i)
   (htotal : ∑ i,g i=2*Real.pi) (r:ℕ) (hr:1≤r) (hr' : r< m) :
   0≤∑ i:Fin m,Real.log (A (arc g i r)/A ((r:ℝ)*(2*Real.pi/m))):=by
 let h:=2*Real.pi/(m:ℝ)
 let t:=(r:ℝ)*h
 have hm0:0<(m:ℝ):=by positivity
 have hrR:(0:ℝ)<r:=by exact_mod_cast (show 0<r by omega)
 have hrR' : (r:ℝ)< m:=by exact_mod_cast hr'
 have ht:t∈Ioo (0:ℝ) (2*Real.pi):=by
   refine ⟨by dsimp [t,h];positivity,?_⟩
   dsimp [t,h]
   have H:=mul_lt_mul_of_pos_right hrR' (show 0<2*Real.pi/(m:ℝ) by positivity)
   rw [show (m:ℝ)*(2*Real.pi/(m:ℝ))=2*Real.pi by field_simp [hm0.ne']] at H
   exact H
 have H (i:Fin m):=x15 x34 ht (x48 g hg htotal i r hr hr') (qzq ht)
 have HS:=sum_nonneg (s:=univ) (fun i _=>H i)
 simp only [lad,la9,la4,card_univ,lac,← mul_sum,xg9,htotal] at HS
 have HE:(r:ℝ)*(2*Real.pi)-(m:ℝ)*t=0:=by dsimp [t,h];field_simp [hm0.ne'];ring
 rw [HE,mul_zero,sub_zero] at HS
 have E (i:Fin m):Real.log (A (arc g i r)/A t)=2*(ell (arc g i r)-ell t):=by
   have Harc:=x48 g hg htotal i r hr hr'
   rw [Real.log_div (z7 _ Harc).ne' (z7 _ ht).ne',
     x38 _ Harc,x38 _ ht]
   ring
 change 0≤∑ i:Fin m,Real.log (A (arc g i r)/A t)
 simp_rw [E,← mul_sum,lad,la9,card_univ,la4,lac]
 positivity
theorem x4f {m:ℕ} [NeZero m] (hm:2≤ m) (g:Fin m→ℝ) (hg : ∀ i,0< g i)
   (htotal : ∑ i,g i=2*Real.pi) :
   0≤∑ i:Fin m,Real.log ((∑ r∈Ico 1 m,A (arc g i r))/(((m:ℝ)^2-1)/12)):=by
 classical
 let J:=(Ico 1 m:Finset ℕ)
 letI:Nonempty J:=⟨⟨1,mem_Ico.mpr ⟨by omega,by omega⟩⟩⟩
 let F:Fin m→J→ℝ:=fun i r=>A (arc g i r.val)
 let a:J→ℝ:=fun r=>A ((r.val:ℝ)*(2*Real.pi/m))
 have Hp (i:Fin m) (r:J):0<F i r:=
   z7 _ (x48 g hg htotal i r.val (mem_Ico.mp r.property).1 (mem_Ico.mp r.property).2)
 have Ha (r:J):0<a r:=by
   have hr:=mem_Ico.mp r.property
   have hrR:(0:ℝ)<r.val:=by exact_mod_cast (show 0<r.val by omega)
   have hrR' : (r.val:ℝ)< m:=by exact_mod_cast hr.2
   have hm0:0<(m:ℝ):=by positivity
   apply z7
   constructor
   · positivity
   · have H:=mul_lt_mul_of_pos_right hrR' (show 0<2*Real.pi/(m:ℝ) by positivity)
     rw [show (m:ℝ)*(2*Real.pi/(m:ℝ))=2*Real.pi by field_simp [hm0.ne']] at H
     exact H
 have HC (r:J):0≤∑ i,Real.log (F i r/a r):=
   x9i hm g hg htotal r.val (mem_Ico.mp r.property).1 (mem_Ico.mp r.property).2
 have H:=xh.xbp F a Hp Ha HC
 have HF (i:Fin m):(∑ r:J,F i r)=∑ r∈J,A (arc g i r):=by
   unfold F
   exact Finset.sum_coe_sort J (fun r:ℕ=>A (arc g i r))
 have HE:(∑ r:J,a r)=((m:ℝ)^2-1)/12:=by
   unfold a
   exact (Finset.sum_coe_sort J (fun r:ℕ=>A ((r:ℝ)*(2*Real.pi/m)))).trans (x91 m (by omega))
 simp_rw [HF,HE] at H
 exact H
end x2
end
section
namespace x3
open Real Set
theorem x2q (u:ℝ) (hu:u∈Ico (0:ℝ) (2*Real.pi)) :
   xj (u:qC)=u:=by
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 unfold xj
 rw [AddCircle.equivIco_coe_eq (by simpa using hu)]
end x3
namespace x2
open Real Set
theorem xab (t:ℝ):A (2*Real.pi-t)=A t:=by
 unfold A
 rw [show (2*Real.pi-t)/2=Real.pi-t/2 by ring,Real.sin_pi_sub]
end x2
namespace x6
open x3 x2
open scoped BigOperators
open Finset Real
theorem x27 (u v:x3.qC) (h:0<‖u-v‖) :
   A (xj (u-v))=A (xj (v-u)):=by
 rw [x7j u v h,xab]
theorem x9h {m:ℕ} [NeZero m] (c:Fin m→x3.qC)
   (ht:Monotone (fun i=>xj (c i))) (i:Fin m) (r:ℕ) (hr:r∈Ico 1 m)
   (hne : ∀ i j,i≠j→0<‖c i-c j‖) :
   A (arc (x4.gap (fun i=>xj (c i))) i r)=
     A (xj (c i-c (i+Fin.ofNat m r))):=by
 let j:=i+Fin.ofNat m r
 let t:=fun i=>xj (c i)
 have hij:=Ne.symm (x4.x57 i r hr)
 have H:=hne i j hij
 have Hmem (i:Fin m):=xr (c i)
 have Hdiff:t i≠t j:=by
   intro E
   have H:=congrArg (fun x:ℝ=>(x:x3.qC)) E
   dsimp [t] at H
   rw [xw,xw] at H
   have HH:=hne i j hij
   rw [H,sub_self,norm_zero] at HH
   linarith
 have Habs:0< |t j-t i| ∧ |t j-t i|<2*Real.pi:=by
   refine ⟨abs_pos.mpr (sub_ne_zero.mpr Hdiff.symm),?_⟩
   exact abs_lt.mpr ⟨by linarith [(Hmem i).2,(Hmem j).1],by linarith [(Hmem j).2,(Hmem i).1]⟩
 have HA:A |t j-t i|=A (xj (c i-c j)):=by
   rcases lt_or_gt_of_ne Hdiff with Hlt|Hgt
   · have E:((t j-t i:ℝ):x3.qC)=c j-c i:=by rw [AddCircle.coe_sub];simp [t,xw]
     have HR:xj (c j-c i)=t j-t i:=by
       rw [← E,x2q _ ⟨by linarith,by linarith [(Hmem j).2,(Hmem i).1]⟩]
     rw [abs_of_pos (sub_pos.mpr Hlt),← HR,x27 (c i) (c j) H]
   · have E:((t i-t j:ℝ):x3.qC)=c i-c j:=by rw [AddCircle.coe_sub];simp [t,xw]
     have HR:xj (c i-c j)=t i-t j:=by
       rw [← E,x2q _ ⟨by linarith,by linarith [(Hmem i).2,(Hmem j).1]⟩]
     rw [abs_of_neg (sub_neg.mpr Hgt),neg_sub,← HR]
 rcases x4.x2k t ht i r hr with HA'|HA'
 · rw [HA'];exact HA
 · rw [HA',xab];exact HA
theorem x69 {m:ℕ} [NeZero m] (c:Fin m→x3.qC)
   (ht:Monotone (fun i=>xj (c i))) (hne : ∀ i j,i≠j→0<‖c i-c j‖) (i:Fin m) :
   (∑ j∈univ.erase i,A (xj (c i-c j)))=
     ∑ r∈Ico 1 m,A (arc (x4.gap (fun i=>xj (c i))) i r):=by
 classical
 let f:=fun j:Fin m=>if j=i then 0 else A (xj (c i-c j))
 have E:(∑ j:Fin m,f j)=∑ j∈univ.erase i,A (xj (c i-c j)):=by
   rw [← sum_erase_add (s:=univ) (a:=i) (f:=f) (mem_univ i)]
   simp only [f,if_pos,add_zero]
   exact la2 rfl fun j hj=>if_neg (mem_erase.mp hj).1
 let p:Equiv.Perm (Fin m):=⟨fun j=>i+j,fun j=>j-i,by intro j;simp [add_comm],by intro j;simp [add_comm]⟩
 rw [← E,← Equiv.sum_comp p f]
 have HE:(∑ j:Fin m,f (p j))=∑ r∈range m,f (p (Fin.ofNat m r)):=by
   calc
     _= ∑ j:Fin m,f (p (Fin.ofNat m j.val)):=by
       apply la2 rfl
       intro j hj
       rw [show Fin.ofNat m j.val=j by simp [la8]]
     _=_:=Fin.sum_univ_eq_sum_range (fun r:ℕ=>f (p (Fin.ofNat m r))) m
 rw [HE]
 have H:=sum_erase_add (s:=range m) (a:=0) (f:=fun r=>f (p (Fin.ofNat m r))) (mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne m)))
 have Hz:f (p (Fin.ofNat m 0))=0:=by simp [p,f,la8]
 rw [Hz,add_zero] at H
 rw [← H]
 have HR:(range m).erase 0=Ico 1 m:=by ext r;simp;omega
 rw [HR]
 apply la2 rfl
 intro r hr
 have HEr:p (Fin.ofNat m r)=i+Fin.ofNat m r:=rfl
 rw [HEr]
 simp only [f,if_neg (x4.x57 i r hr)]
 exact (x9h c ht i r hr hne).symm
theorem x29 {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k))
   (h:ℝ) (hh:0<h) (hg:za c G h) :
   0≤∑ i∈G,Real.log (xk c G i/(((G.card:ℝ)^2-1)/12)):=by
 classical
 let m:=G.card
 have hm:2≤ m:=hg.1
 haveI:NeZero m:=⟨by omega⟩
 let e:Fin m≃G:=(Fintype.equivFinOfCardEq (show Fintype.card G=m by simp [m])).symm
 let q:=Tuple.sort (fun i:Fin m=>xj (c (e i).val))
 let p:=q.trans e
 let d:=fun i:Fin m=>c (p i).val
 let t:=fun i:Fin m=>xj (d i)
 have ht:Monotone t:=Tuple.monotone_sort (fun i:Fin m=>xj (c (e i).val))
 have Hne (i j:Fin m) (hij:i≠j):0<‖d i-d j‖:=by
   have H:(p i).val≠(p j).val:=fun H=>hij (p.injective (Subtype.ext H))
   have HS:=hg.2.1 (p i).val (p i).property (p j).val (p j).property H
   exact (by positivity:0<h/3).trans_le HS
 have Hstrict:StrictMono t:=by
   intro i j hij
   apply lt_of_le_of_ne (ht hij.le)
   intro HE
   have H:=congrArg (fun x:ℝ=>(x:x3.qC)) HE
   dsimp [t] at H
   rw [xw,xw] at H
   have H':=Hne i j hij.ne
   rw [H,sub_self,norm_zero] at H'
   linarith
 let g:=x4.gap t
 have Htotal : ∑ i,g i=2*Real.pi:=by
   have H:=x4.xcc t (0:Fin m)
   change arc g 0 m=2*Real.pi at H
   rw [x9j] at H
   exact H
 have Hg (i:Fin m):0< g i:=by
   unfold g x4.gap
   rw [x4.x1o _ _ i.isLt,show Fin.ofNat m i.val=i by simp [la8]]
   by_cases hi:i.val+1< m
   · rw [x4.x1o _ _ hi]
     apply sub_pos.mpr
     exact Hstrict (by change i.val<(i.val+1)%m;rw [Nat.mod_eq_of_lt hi];omega)
   · rw [show i.val+1=m by omega]
     unfold x4.lift
     rw [Nat.div_self (show 0< m by omega)]
     have H1:=xr (d i)
     have H0:=xr (d 0)
     have E:Fin.ofNat m m=(0:Fin m):=by
       apply Fin.ext
       simp [la8]
     rw [E,Nat.cast_one,mul_one]
     change 0<xj (d 0)+2*Real.pi-xj (d i)
     linarith only [H1.2,H0.1]
 have HC:=x4f hm g Hg Htotal
 have HF (i:Fin m):xk c G (p i).val=∑ r∈Ico 1 m,A (arc g i r):=by
   have H:=x69 d ht Hne i
   rw [← H]
   unfold xk
   let f:=fun j:G=>if j=(p i) then 0 else A (xj (c (p i).val-c j.val))
   have Hsum:(∑ j:G,f j)=∑ j∈G.erase (p i).val,A (xj (c (p i).val-c j)):=by
     have EF (j:G):f j=(if j.val=(p i).val then 0 else A (xj (c (p i).val-c j.val))):=by
       unfold f
       by_cases H:j=p i
       · simp [H]
       · have H' : j.val≠(p i).val:=fun e=>H (Subtype.ext e)
         simp [H,H']
     simp_rw [EF]
     rw [Finset.sum_coe_sort G (fun j:Fin k=>if j=(p i).val then 0 else A (xj (c (p i).val-c j)))]
     have H0:=sum_erase_add (s:=G) (a:=(p i).val) (f:=fun j=>if j=(p i).val then 0 else A (xj (c (p i).val-c j))) (p i).property
     simp only [if_pos,add_zero] at H0
     rw [← H0]
     exact la2 rfl fun j hj=>if_neg (mem_erase.mp hj).1
   rw [← Hsum,← Equiv.sum_comp p f]
   have Hrow:(∑ j:Fin m,f (p j))=∑ j∈univ.erase i,A (xj (d i-d j)):=by
     rw [← sum_erase_add (s:=univ) (a:=i) (f:=fun j=>f (p j)) (mem_univ i)]
     simp only [f,if_pos,add_zero]
     exact la2 rfl fun j hj=>if_neg (p.injective.ne (mem_erase.mp hj).1)
   exact Hrow
 simp_rw [← HF] at HC
 let F:G→ℝ:=fun i=>Real.log (xk c G i.val/(((m:ℝ)^2-1)/12))
 change 0≤∑ i:Fin m,F (p i) at HC
 rw [Equiv.sum_comp p F] at HC
 change 0≤∑ i:G,Real.log (xk c G i.val/(((m:ℝ)^2-1)/12)) at HC
 rw [Finset.sum_coe_sort G (fun i:Fin k=>Real.log (xk c G i/(((m:ℝ)^2-1)/12)))] at HC
 exact HC
end x6
end
section
namespace x2
open Real Set
theorem x3d (F F1 F2:ℝ→ℝ) (l r:ℝ)
   (H1 : ∀ t∈Icc l r,HasDerivAt F (F1 t) t)
   (H2 : ∀ t∈Icc l r,HasDerivAt F1 (F2 t) t)
   (Hp : ∀ t∈Icc l r,0≤F2 t):ConvexOn ℝ (Icc l r) F:=by
 apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
 · exact fun t ht=>(H1 t ht).continuousAt.continuousWithinAt
 · intro t ht
   rw [interior_Icc] at ht
   exact (H1 t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
 · intro t ht
   rw [interior_Icc] at ht
   have H:deriv F=ᶠ[nhds t] F1:=by
     filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
     exact (H1 x ⟨hx.1.le,hx.2.le⟩).deriv
   exact ((H2 t ⟨ht.1.le,ht.2.le⟩).congr_of_eventuallyEq H).differentiableAt.differentiableWithinAt
 · intro t ht
   rw [interior_Icc] at ht
   have H:deriv F=ᶠ[nhds t] F1:=by
     filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
     exact (H1 x ⟨hx.1.le,hx.2.le⟩).deriv
   change 0≤deriv (deriv F) t
   rw [((H2 t ⟨ht.1.le,ht.2.le⟩).congr_of_eventuallyEq H).deriv]
   exact Hp t ⟨ht.1.le,ht.2.le⟩
theorem x2n (F F1 F2:ℝ→ℝ) (l r:ℝ) (h0:0∈Icc l r)
   (H1 : ∀ t∈Icc l r,HasDerivAt F (F1 t) t)
   (H2 : ∀ t∈Icc l r,HasDerivAt F1 (F2 t) t)
   (Hp : ∀ t∈Icc l r,0≤F2 t) (hF:F 0=0) (hF1:F1 0=0) :
   ∀ x∈Icc l r,0≤F x:=by
 intro x hx
 have H:=x15 (x3d F F1 F2 l r H1 H2 Hp) h0 hx (H1 0 h0)
 rw [hF,hF1,zero_mul,sub_zero,sub_zero] at H
 exact H
theorem x4c (F F1 F2 F3 F4:ℝ→ℝ) (l r C:ℝ) (h0:0∈Icc l r)
   (H1 : ∀ t∈Icc l r,HasDerivAt F (F1 t) t)
   (H2 : ∀ t∈Icc l r,HasDerivAt F1 (F2 t) t)
   (H3 : ∀ t∈Icc l r,HasDerivAt F2 (F3 t) t)
   (H4 : ∀ t∈Icc l r,HasDerivAt F3 (F4 t) t)
   (Hp : ∀ t∈Icc l r,F4 t≤C)
   (hF:F 0=0) (hF1:F1 0=0) (hF2:F2 0=0) (hF3:F3 0=0) :
   ∀ x∈Icc l r,F x≤(C/24)*x^4:=by
 let G:=fun t=>C/24*t^4-F t
 let G1:=fun t=>C/6*t^3-F1 t
 let G2:=fun t=>C/2*t^2-F2 t
 let G3:=fun t=>C*t-F3 t
 let G4:=fun t=>C-F4 t
 have HG1 (t:ℝ) (ht:t∈Icc l r):HasDerivAt G (G1 t) t:=by
   have H:=(((hasDerivAt_id t).pow 4).const_mul (C/24)).sub (H1 t ht)
   exact H.congr_deriv (by dsimp [G1];ring)
 have HG2 (t:ℝ) (ht:t∈Icc l r):HasDerivAt G1 (G2 t) t:=by
   have H:=(((hasDerivAt_id t).pow 3).const_mul (C/6)).sub (H2 t ht)
   exact H.congr_deriv (by dsimp [G2];ring)
 have HG3 (t:ℝ) (ht:t∈Icc l r):HasDerivAt G2 (G3 t) t:=by
   have H:=(((hasDerivAt_id t).pow 2).const_mul (C/2)).sub (H3 t ht)
   exact H.congr_deriv (by dsimp [G3];ring)
 have HG4 (t:ℝ) (ht:t∈Icc l r):HasDerivAt G3 (G4 t) t:=by
   have H:=((hasDerivAt_id t).const_mul C).sub (H4 t ht)
   exact H.congr_deriv (by dsimp [G4];ring)
 have Hpos:=x2n G2 G3 G4 l r h0 HG3 HG4
   (fun t ht=>sub_nonneg.mpr (Hp t ht)) (by simp [G2,hF2]) (by simp [G3,hF3])
 have HH:=x2n G G1 G2 l r h0 HG1 HG2 Hpos (by simp [G,hF]) (by simp [G1,hF1])
 exact fun x hx=>sub_nonneg.mp (HH x hx)
theorem xas (F F1 F2 F3 F4:ℝ→ℝ) (l r C:ℝ) (h0:0∈Icc l r)
   (H1 : ∀ t∈Icc l r,HasDerivAt F (F1 t) t)
   (H2 : ∀ t∈Icc l r,HasDerivAt F1 (F2 t) t)
   (H3 : ∀ t∈Icc l r,HasDerivAt F2 (F3 t) t)
   (H4 : ∀ t∈Icc l r,HasDerivAt F3 (F4 t) t)
   (Hp : ∀ t∈Icc l r,|F4 t|≤C)
   (hF:F 0=0) (hF1:F1 0=0) (hF2:F2 0=0) (hF3:F3 0=0) :
   ∀ x∈Icc l r,|F x|≤(C/24)*x^4:=by
 intro x hx
 have H:=x4c F F1 F2 F3 F4 l r C h0 H1 H2 H3 H4
   (fun t ht=>(le_abs_self _).trans (Hp t ht)) hF hF1 hF2 hF3 x hx
 have Hneg:=x4c (fun t=>-F t) (fun t=>-F1 t) (fun t=>-F2 t) (fun t=>-F3 t) (fun t=>-F4 t)
   l r C h0 (fun t ht=>(H1 t ht).neg) (fun t ht=>(H2 t ht).neg)
   (fun t ht=>(H3 t ht).neg) (fun t ht=>(H4 t ht).neg)
   (fun t ht=>(neg_le_abs _).trans (Hp t ht)) (by simp [hF]) (by simp [hF1]) (by simp [hF2]) (by simp [hF3]) x hx
 exact abs_le.mpr ⟨by linarith,H⟩
end x2
end
section
namespace x2
open Real Set
theorem x6j {σ t:ℝ} (ht:t∈Icc σ (2*Real.pi-σ)) :
   z8 σ t=ell t:=by
 unfold z8 zg
 rw [min_eq_right ht.2,max_eq_right ht.1,sub_self,mul_zero,add_zero]
theorem x5y {h s t:ℝ} (hh:0<h) (hπ:h/4<Real.pi)
   (hs:s∈Icc (h/4) (2*Real.pi-h/4)) (ht:t∈Icc (h/4) (2*Real.pi-h/4)) :
   |Real.log (A s/A t)|≤8/h*|s-t|:=by
 have hs' : s∈Ioo 0 (2*Real.pi):=⟨by linarith [hs.1],by linarith [hs.2]⟩
 have ht' : t∈Ioo 0 (2*Real.pi):=⟨by linarith [ht.1],by linarith [ht.2]⟩
 rw [Real.log_div (z7 _ hs').ne' (z7 _ ht').ne',
     x38 _ hs',x38 _ ht']
 have H:=x7e (show 0<h/4 by positivity) hπ s t
 rw [x6j hs,x6j ht] at H
 rw [show 2*ell s-2*ell t=2*(ell s-ell t) by ring,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 have H':=la0 H (by norm_num:(0:ℝ)≤2)
 rw [show (2:ℝ)*(|s-t|/(h/4))=8/h*|s-t| by ring] at H'
 exact H'
theorem x1c {h s t B:ℝ} (hh:0<h) (hπ:h/4<Real.pi)
   (hs:s∈Icc (h/4) (2*Real.pi-h/4)) (ht:t∈Icc (h/4) (2*Real.pi-h/4))
   (hB:0<B) (hdiff:8/h*|s-t|≤Real.log B) :
   A s≤B*A t:=by
 have hs' : s∈Ioo 0 (2*Real.pi):=⟨by linarith [hs.1],by linarith [hs.2]⟩
 have ht' : t∈Ioo 0 (2*Real.pi):=⟨by linarith [ht.1],by linarith [ht.2]⟩
 have HP:=z7 _ hs'
 have HQ:=z7 _ ht'
 apply (div_le_iff₀ HQ).mp
 have H:=(le_abs_self (Real.log (A s/A t))).trans ((x5y hh hπ hs ht).trans hdiff)
 have HE:=Real.exp_le_exp.mpr H
 rw [Real.exp_log (div_pos HP HQ),Real.exp_log hB] at HE
 exact HE
theorem qzj {h d u:ℝ} (hh:0<h) (hπ:h/4<Real.pi)
   (hd:d∈Icc (h/3) (2*Real.pi-h/3)) (hu : |u|≤2*h/10^8) :
   A d/2≤A (d+u) ∧ A (d+u)≤2*A d:=by
 have hd' : d∈Icc (h/4) (2*Real.pi-h/4):=⟨by linarith [hd.1],by linarith [hd.2]⟩
 have hs:d+u∈Icc (h/4) (2*Real.pi-h/4):=by
   have H:=abs_le.mp hu
   exact ⟨by linarith [hd.1,H.1],by linarith [hd.2,H.2]⟩
 have Hlog:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
 have Hlog' : (1:ℝ)/2≤Real.log 2:=by norm_num at Hlog ⊢; linarith
 have Hsmall:8/h*|u|≤Real.log 2:=by
   apply le_trans _ Hlog'
   rw [div_mul_eq_mul_div]
   exact (div_le_iff₀ hh).mpr (by norm_num at hu ⊢;linarith only [hu,hh])
 have H1:=x1c hh hπ hd' hs (by norm_num:(0:ℝ)<2)
   (by simpa [abs_sub_comm d (d+u)] using Hsmall)
 have H2:=x1c hh hπ hs hd' (by norm_num:(0:ℝ)<2)
   (by simpa using Hsmall)
 exact ⟨by linarith only [H1],H2⟩
end x2
end
section
namespace x2
open Real Set
theorem qza {d u:ℝ} (hu:d+u∈Ioo (0:ℝ) (2*Real.pi)) :
   HasDerivAt (xo d) (ell1 (d+u)-ell1 d) u:=by
 unfold xo
 have H:=(qzq hu).comp u ((hasDerivAt_id u).const_add d)
 have H':=(H.sub_const (ell d)).sub ((hasDerivAt_id u).const_mul (ell1 d))
 convert H' using 1<;> first | rfl | simp [Function.comp_def,add_comm,id_eq]
theorem zx {d u:ℝ} (hu:d+u∈Ioo (0:ℝ) (2*Real.pi)) :
   HasDerivAt (fun v=>ell1 (d+v)-ell1 d) (A (d+u)) u:=by
 have H:=((x41 hu).comp u ((hasDerivAt_id u).const_add d)).sub_const (ell1 d)
 convert H using 1<;> first | rfl | simp [Function.comp_def,add_comm,id_eq]
theorem qz4 {h d u:ℝ} (hh:0<h) (hπ:h/4<Real.pi)
   (hd:d∈Icc (h/3) (2*Real.pi-h/3)) (hu : |u|≤2*h/10^8) :
   A d*u^2/4≤xo d u ∧ xo d u≤A d*u^2:=by
 let R:=2*h/10^8
 let F:=xo d
 let F1:=fun v=>ell1 (d+v)-ell1 d
 let F2:=fun v=>A (d+v)
 have hR:0<R:=by dsimp [R];positivity
 have h0:(0:ℝ)∈Icc (-R) R:=by constructor<;> linarith
 have hv : ∀ t∈Icc (-R) R,d+t∈Ioo (0:ℝ) (2*Real.pi):=by
   intro t ht
   dsimp [R] at ht
   exact ⟨by linarith [hd.1,ht.1],by linarith [hd.2,ht.2]⟩
 have H1 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F (F1 t) t:=qza (hv t ht)
 have H2 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F1 (F2 t) t:=zx (hv t ht)
 have H a ha:=qzj hh hπ hd (show |a|≤2*h/10^8 from abs_le.mpr ha)
 have Hupper:=x2n (fun t=>A d*t^2-F t) (fun t=>2*A d*t-F1 t)
     (fun t=>2*A d-F2 t) (-R) R h0
     (fun t ht=>((((hasDerivAt_id t).pow 2).const_mul (A d)).sub (H1 t ht)).congr_deriv (by simp only [id_eq];ring))
     (fun t ht=>(((hasDerivAt_id t).const_mul (2*A d)).sub (H2 t ht)).congr_deriv (by ring))
     (fun t ht=>sub_nonneg.mpr (H t ht).2) (by simp [F,xo]) (by simp [F1])
 have Hlower:=x2n (fun t=>F t-A d/4*t^2) (fun t=>F1 t-A d/2*t)
     (fun t=>F2 t-A d/2) (-R) R h0
     (fun t ht=>((H1 t ht).sub (((hasDerivAt_id t).pow 2).const_mul (A d/4))).congr_deriv (by simp only [id_eq];ring))
     (fun t ht=>((H2 t ht).sub ((hasDerivAt_id t).const_mul (A d/2))).congr_deriv (by ring))
     (fun t ht=>sub_nonneg.mpr (H t ht).1) (by simp [F,xo]) (by simp [F1])
 have Hux:u∈Icc (-R) R:=abs_le.mp hu
 have Hl:=Hlower u Hux
 have Hu:=Hupper u Hux
 dsimp [F] at Hl Hu
 constructor<;> linarith only [Hl,Hu]
theorem x4t {h d u:ℝ} (hh:0<h) (hπ:h/4<Real.pi)
   (hd:d∈Icc (h/3) (2*Real.pi-h/3)) (hu : |u|≤2*h/10^8) :
   |xo d u-A d*u^2/2-A1 d*u^3/6|≤12*A d/h^2*u^4:=by
 let R:=2*h/10^8
 let F:=fun t=>xo d t-A d/2*t^2-A1 d/6*t^3
 let F1:=fun t=>ell1 (d+t)-ell1 d-A d*t-A1 d/2*t^2
 let F2:=fun t=>A (d+t)-A d-A1 d*t
 let F3:=fun t=>A1 (d+t)-A1 d
 let F4:=fun t=>A2 (d+t)
 have h0:(0:ℝ)∈Icc (-R) R:=by dsimp [R];constructor<;> linarith
 have hv : ∀ t∈Icc (-R) R,d+t∈Icc (h/4) (2*Real.pi-h/4):=by
   intro t ht
   dsimp [R] at ht
   exact ⟨by linarith [hd.1,ht.1],by linarith [hd.2,ht.2]⟩
 have hv' (t:ℝ) (ht:t∈Icc (-R) R):d+t∈Ioo (0:ℝ) (2*Real.pi):=⟨by linarith [(hv t ht).1],by linarith [(hv t ht).2]⟩
 have H1 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F (F1 t) t:=by
   have H:=((qza (hv' t ht)).sub (((hasDerivAt_id t).pow 2).const_mul (A d/2))).sub (((hasDerivAt_id t).pow 3).const_mul (A1 d/6))
   exact H.congr_deriv (by dsimp [F1,id];ring)
 have H2 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F1 (F2 t) t:=by
   have H:=((zx (hv' t ht)).sub ((hasDerivAt_id t).const_mul (A d))).sub (((hasDerivAt_id t).pow 2).const_mul (A1 d/2))
   exact H.congr_deriv (by dsimp [F2,id];ring)
 have H3 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F2 (F3 t) t:=by
   have H:=(((xd9 (hv' t ht)).comp t ((hasDerivAt_id t).const_add d)).sub_const (A d)).sub ((hasDerivAt_id t).const_mul (A1 d))
   convert H using 1<;> first | rfl | simp [F2,F3,Function.comp_def,add_comm,id_eq]
 have H4 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F3 (F4 t) t:=by
   have H:=((xer (hv' t ht)).comp t ((hasDerivAt_id t).const_add d)).sub_const (A1 d)
   convert H using 1<;> first | rfl | simp [F3,F4,Function.comp_def,add_comm,id_eq]
 have Hbound (t:ℝ) (ht:t∈Icc (-R) R) : |F4 t|≤288*A d/h^2:=by
   have Hs:h/4≤ short (d+t):=le_min (hv t ht).1 (by linarith [(hv t ht).2])
   have H:=(x65 hh (hv' t ht) Hs).2.2
   have H':=(qzj hh hπ hd (show |t|≤2*h/10^8 from abs_le.mpr ht)).2
   have Hpos:0≤A2 (d+t):=by unfold A2;positivity
   dsimp [F4]
   rw [abs_of_nonneg Hpos]
   exact H.trans (by calc
     _≤ (144/h^2)*(2*A d):=la0 H' (by positivity)
     _=_:=by ring)
 have H:=xas F F1 F2 F3 F4 (-R) R (288*A d/h^2) h0 H1 H2 H3 H4 Hbound
   (by simp [F,xo]) (by simp [F1]) (by simp [F2]) (by simp [F3]) u (abs_le.mp hu)
 have E:F u=xo d u-A d*u^2/2-A1 d*u^3/6:=by dsimp [F];ring
 have E' : 288*A d/h^2/24*u^4=12*A d/h^2*u^4:=by ring
 rw [E,E'] at H
 exact H
end x2
end
section
namespace x6
open x3 x2
open scoped BigOperators
open Finset Real
theorem x19 {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k)) (h:ℝ)
   (hg:za c G h) (i:Fin k) (hi:i∈G) (j:Fin k) (hj:j∈G.erase i) :
   xj (c i-c j)∈Set.Icc (h/3) (2*Real.pi-h/3):=by
 have H:=hg.2.1 i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1)
 have ht:=xr (c i-c j)
 have E:=zj (c i) (c j) (xj (c i-c j)) ⟨ht.1,ht.2.le⟩ (xw _)
 rw [E] at H
 exact ⟨(le_min_iff.mp H).1,by linarith [(le_min_iff.mp H).2]⟩
noncomputable def x8k {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k)) (i:Fin k):ℝ:=
 (∑ j∈G.erase i,A1 (xj (c i-c j)))/6
theorem qzv {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k)) (h N u:ℝ)
   (hh:0<h) (hπ:h/4<Real.pi) (hN:0<N)
   (hg:za c G h) (i:Fin k) (hi:i∈G) (hu : |u|≤2*h/10^8) :
   let a:=N*xk c G i/2
   let b:=N*x8k c G i*u^3
   |b|≤6*a*|u|^3/h ∧
     |N*xz c G i u-a*u^2-b|≤24*a*u^4/h^2 ∧
     a*u^2/2≤N*xz c G i u:=by
 intro a b
 classical
 let S:=G.erase i
 let d:=fun j=>xj (c i-c j)
 have H (j:Fin k) (hj:j∈S):=x19 c G h hg i hi j hj
 have Hs (j:Fin k) (hj:j∈S):h/4≤ short (d j):=
   le_min (by linarith [(H j hj).1]) (by linarith [(H j hj).2])
 have Hpos (j:Fin k) (hj:j∈S):0<A (d j):=
   z7 _ ⟨by linarith [(H j hj).1],by linarith [(H j hj).2]⟩
 have HS:0≤xk c G i:=sum_nonneg fun j hj=>(Hpos j hj).le
 have HA : |∑ j∈S,A1 (d j)|≤8/h*xk c G i:=by
   calc
     _≤ ∑ j∈S,|A1 (d j)|:=abs_sum_le_sum_abs _ _
     _≤ ∑ j∈S,(8/h)*A (d j):=by
       apply la3
       intro j hj
       exact (x65 hh ⟨by linarith [(H j hj).1],by linarith [(H j hj).2]⟩ (Hs j hj)).2.1
     _=_:=by rw [← mul_sum];rfl
 have HT : |∑ j∈S,(xo (d j) u-A (d j)*u^2/2-A1 (d j)*u^3/6)|≤
     12*xk c G i*u^4/h^2:=by
   calc
     _≤ ∑ j∈S,|xo (d j) u-A (d j)*u^2/2-A1 (d j)*u^3/6|:=abs_sum_le_sum_abs _ _
     _≤ ∑ j∈S,12*A (d j)/h^2*u^4:=la3 fun j hj=>
       x4t hh hπ (H j hj) hu
     _=_:=by simp only [← mul_sum,← sum_div,← sum_mul];unfold xk;ring
 have HL : ∑ j∈S,A (d j)*u^2/4≤xz c G i u:=
   la3 fun j hj=>(qz4 hh hπ (H j hj) hu).1
 refine ⟨?_,?_,?_⟩
 · dsimp [b,x8k,a]
   rw [abs_mul,abs_pow,abs_mul,abs_of_pos hN,abs_div,abs_of_pos (by norm_num:(0:ℝ)<6)]
   have H1:=la1 HA (show 0≤N*|u|^3/6 by positivity)
   have H2:8/h*xk c G i*(N*|u|^3/6)≤
       6*(N*xk c G i/2)*|u|^3/h:=by
     have H3:0≤N*xk c G i*|u|^3/h:=by positivity
     calc
       _=(8/6)*(N*xk c G i*|u|^3/h):=by ring
       _≤ 3*(N*xk c G i*|u|^3/h):=la1 (by norm_num) H3
       _=_:=by ring
   calc
     _= |∑ j∈S,A1 (d j)| *(N*|u|^3/6):=by ring
     _≤ _:=H1.trans H2
 · have E:N*xz c G i u-a*u^2-b=
       N*(∑ j∈S,(xo (d j) u-A (d j)*u^2/2-A1 (d j)*u^3/6)):=by
     dsimp [a,b,xz,xk,x8k,d,S]
     simp only [lad,← sum_div,← sum_mul]
     ring
   rw [E,abs_mul,abs_of_pos hN]
   have H0:=la0 HT hN.le
   have E' : N*(12*xk c G i*u^4/h^2)=24*a*u^4/h^2:=by dsimp [a];ring
   rw [E'] at H0
   exact H0
 · simp only [← sum_div,← sum_mul] at HL
   change xk c G i*u^2/4≤xz c G i u at HL
   calc
     _=N*(xk c G i*u^2/4):=by dsimp [a];ring
     _≤ _:=la0 HL hN.le
end x6
namespace x6
open x3 x2
open scoped BigOperators
open Finset Real
theorem zc {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k)) (h:ℝ)
   (hh:0<h) (hg:za c G h) (i:Fin k) (hi:i∈G) :
   1/(25*h^2)≤xk c G i ∧ xk c G i≤9*Real.pi^2/h^2:=by
 obtain ⟨j,hj,hij,hnear⟩:=hg.2.2 i hi
 let t:=xj (c i-c j)
 have ht:=xr (c i-c j)
 have Hd:=zj (c i) (c j) t ⟨ht.1,ht.2.le⟩ (xw _)
 have H:=hg.2.1 i hi j hj hij
 rw [Hd] at H hnear
 have ht' : t∈Set.Ioo (0:ℝ) (2*Real.pi):=⟨by linarith [(le_min_iff.mp H).1],ht.2⟩
 have Hsin:=(x1g ht').2.2.1
 have H0:0<short t:=(x1g ht').1
 have Hsin' : Real.sin (t/2)≤5*h/2:=by
   rw [Hsin]
   have Hs:=Real.sin_le (x:=short t/2) (by positivity)
   change short t≤5*h at hnear
   linarith only [Hs,hnear]
 have Hsinpos:=qzd ht'
 have Hpow:=pow_le_pow_left₀ Hsinpos.le Hsin' 2
 have HA:1/(25*h^2)≤A t:=by
   unfold A
   apply one_div_le_one_div_of_le (by positivity)
   nlinarith only [Hpow]
 have Hsingle:A t≤xk c G i:=by
   unfold xk
   apply single_le_sum (f:=fun l=>A (xj (c i-c l))) _ (mem_erase.mpr ⟨hij.symm,hj⟩)
   intro l hl
   have H:=x19 c G h hg i hi l hl
   exact (z7 _ ⟨by linarith [H.1],by linarith [H.2]⟩).le
 exact ⟨HA.trans Hsingle,x3y G c i hi h hh hg.2.1⟩
end x6
end
section
namespace x6
open x3 x2
open scoped BigOperators
open Finset Real
theorem x7o (k n M:ℕ) (hk:2≤k) (hn:0<n) (hM:0<M)
   (S:ℝ) (hS:0<S) :
   Real.log (x2c n M S/x1k k n M)=
     (Real.log (((k:ℝ)^2-1)/12)-Real.log S)/2:=by
 let K:=((k:ℝ)^2-1)/12
 let Z:=x1k k n M
 let Zi:=x2c n M S
 have K0:0<K:=by
   have H:(2:ℝ)≤k:=by exact_mod_cast hk
   dsimp [K]
   nlinarith only [H,sq_nonneg ((k:ℝ)-2)]
 have Z0:0<Z:=x1p k n M hk hn hM
 have Zi0:0<Zi:=qzi n M S hn hM hS
 have E:(Zi/Z)^2=K/S:=by
   rw [div_pow]
   unfold Zi Z x2c x1k
   rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by
     have H:0<(k:ℝ)^2-1:=by dsimp [K] at K0;linarith
     positivity)]
   dsimp [K]
   field_simp [Real.pi_ne_zero,hS.ne',show (n:ℝ)≠0 by exact_mod_cast hn.ne',
     show (M:ℝ)≠0 by exact_mod_cast hM.ne']
   ring
 have H:=congrArg Real.log E
 rw [Real.log_pow,Real.log_div K0.ne' hS.ne'] at H
 norm_num at H
 change Real.log (Zi/Z)=(Real.log K-Real.log S)/2
 linarith only [H]
theorem x60 {k:ℕ} (hk:4≤k) (n M:ℕ) (hn:0<n) (hM:0<M)
   (c:Fin k→x3.qC) (G:Finset (Fin k)) (h:ℝ) (hh:0<h) (hg:za c G h) :
   (∑ i∈G,Real.log (x2c n M (xk c G i)/x1k k n M))≤2*((k:ℝ)-G.card):=by
 let m:=(G.card:ℝ)
 let K:=((k:ℝ)^2-1)/12
 let Q:=(m^2-1)/12
 have hm:2≤ m:=by dsimp [m];exact_mod_cast hg.1
 have hmk:m≤k:=by dsimp [m];exact_mod_cast (show G.card≤k by simpa using card_le_univ G)
 have K0:0<K:=by
   dsimp [K]
   have H:(4:ℝ)≤k:=by exact_mod_cast hk
   nlinarith only [H,sq_nonneg ((k:ℝ)-4)]
 have Q0:0<Q:=by dsimp [Q];nlinarith only [hm,sq_nonneg (m-2)]
 have HS (i:Fin k) (hi:i∈G):0<xk c G i:=
   (by positivity:0<1/(25*h^2)).trans_le (zc c G h hh hg i hi).1
 have H:=x29 c G h hh hg
 change 0≤∑ i∈G,Real.log (xk c G i/Q) at H
 have HE (i:Fin k) (hi:i∈G):Real.log (xk c G i/Q)=
   Real.log (xk c G i)-Real.log Q:=Real.log_div (HS i hi).ne' Q0.ne'
 rw [show (∑ i∈G,Real.log (xk c G i/Q))=
   ∑ i∈G,(Real.log (xk c G i)-Real.log Q) from la2 rfl HE] at H
 rw [lad,la9,la4] at H
 have H1 (i:Fin k) (hi:i∈G):=x7o k n M (by omega) hn hM (xk c G i) (HS i hi)
 have E:(∑ i∈G,Real.log (x2c n M (xk c G i)/x1k k n M))=
   (m*Real.log K-(∑ i∈G,Real.log (xk c G i)))/2:=by
   calc
     _= ∑ i∈G,(Real.log K-Real.log (xk c G i))/2:=la2 rfl fun i hi=>H1 i hi
     _=_:=by rw [← sum_div,lad,la9,la4]
 rw [E]
 have H2:=xh.xcq m k hm hmk
 have Eq:K/Q=((k:ℝ)^2-1)/(m^2-1):=by
   have H0:m^2-1≠0:=by nlinarith only [hm,sq_nonneg (m-2)]
   dsimp [K,Q]
   field_simp [H0]<;> ring
 rw [← Eq,Real.log_div K0.ne' Q0.ne'] at H2
 dsimp [m] at H H2 ⊢
 linarith only [H,H2]
end x6
namespace x3
open scoped BigOperators
open Finset Real Set
theorem x2e (u:ℝ) (hu:u∈Ico (-Real.pi) Real.pi) :
   xp (u:qC)=u:=by
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 unfold xp
 have H:u∈Ico (-Real.pi) (-Real.pi+2*Real.pi):=by
   rw [show -Real.pi+2*Real.pi=Real.pi by ring]
   exact hu
 rw [AddCircle.equivIco_coe_eq H]
theorem x99 (M:ℕ) (hM:0<M) (a:Fin M) (j:ℤ) :
   (xs M (z4 M hM ((a.val:ℤ)+j)):qC)-(xs M a:qC)=
     (((2*Real.pi/(M:ℝ))*(j:ℝ)):qC):=by
 rw [x7g]
 push_cast
 rw [mul_add,AddCircle.coe_add]
 unfold xs
 abel
theorem x66 (M:ℕ) (hM:0<M) (a:Fin M) (j:ℤ)
   (hj : |(2*Real.pi/(M:ℝ))*(j:ℝ)|<Real.pi) :
   xp ((xs M (z4 M hM ((a.val:ℤ)+j)):qC)-(xs M a:qC))=
     (2*Real.pi/(M:ℝ))*(j:ℝ):=by
 rw [x99]
 exact x2e _ ⟨(abs_lt.mp hj).1.le,(abs_lt.mp hj).2⟩
theorem x9g {M:ℕ} (hM:0<M) :
   Function.Injective (fun b:Fin M=>(xs M b:qC)):=by
 intro b c H
 letI:Fact (0<(2:ℝ)*Real.pi):=⟨by positivity⟩
 have M0:0<(M:ℝ):=by exact_mod_cast hM
 have HB (d:Fin M):xs M d∈Ico 0 (0+2*Real.pi):=by
   unfold xs
   constructor
   · positivity
   · rw [zero_add]
     have h:=mul_lt_mul_of_pos_left (show (d.val:ℝ)<M by exact_mod_cast d.isLt)
       (show 0<2*Real.pi/(M:ℝ) by positivity)
     rw [show 2*Real.pi/(M:ℝ)*M=2*Real.pi by field_simp [M0.ne']] at h
     exact h
 have E:=(AddCircle.coe_eq_coe_iff_of_mem_Ico (HB b) (HB c)).mp H
 unfold xs at E
 have H':=(mul_right_inj' (show 2*Real.pi/(M:ℝ)≠0 by positivity)).mp E
 exact Fin.ext (by exact_mod_cast H')
theorem x6v (M:ℕ) (hM:0<M) (a b:Fin M) :
   ∃ j:ℤ,xp ((xs M b:qC)-(xs M a:qC))=
     (2*Real.pi/(M:ℝ))*(j:ℝ) ∧ b=z4 M hM ((a.val:ℤ)+j):=by
 let δ:=2*Real.pi/(M:ℝ)
 let d:ℤ:=(b.val:ℤ)-(a.val:ℤ)
 have M0:0<(M:ℝ):=by exact_mod_cast hM
 have Hδ:0<δ:=by dsimp [δ];positivity
 have HδM:δ*(M:ℝ)=2*Real.pi:=by dsimp [δ];field_simp [M0.ne']
 have Hd1 : -(M:ℝ)<(d:ℝ):=by
   dsimp [d];push_cast
   have H:=show (a.val:ℝ)<M by exact_mod_cast a.isLt
   linarith [show 0≤(b.val:ℝ) by positivity]
 have Hd2:(d:ℝ)<M:=by
   dsimp [d];push_cast
   have H:=show (b.val:ℝ)<M by exact_mod_cast b.isLt
   linarith [show 0≤(a.val:ℝ) by positivity]
 have Hlo:=mul_lt_mul_of_pos_left Hd1 Hδ
 have Hhi:=mul_lt_mul_of_pos_left Hd2 Hδ
 rw [mul_neg,HδM] at Hlo
 rw [HδM] at Hhi
 have E:(xs M b:qC)-(xs M a:qC)=((δ*(d:ℝ)):qC):=by
   rw [← AddCircle.coe_sub]
   congr 1
   unfold xs
   dsimp [δ,d];push_cast;ring
 have F (j:ℤ) (hj:δ*(j:ℝ)∈Ico (-Real.pi) Real.pi)
     (Hj:((δ*(j:ℝ)):qC)=((δ*(d:ℝ)):qC)) :
     xp ((xs M b:qC)-(xs M a:qC))=δ*(j:ℝ) ∧
       b=z4 M hM ((a.val:ℤ)+j):=by
   refine ⟨by rw [E,← Hj];exact x2e _ hj,?_⟩
   apply x9g hM
   have Q:=x99 M hM a j
   change (xs M (z4 M hM ((a.val:ℤ)+j)):qC)-(xs M a:qC)=((δ*(j:ℝ)):qC) at Q
   have HE:=E.trans Hj.symm
   exact sub_left_inj.mp (HE.trans Q.symm)
 by_cases Hneg:δ*(d:ℝ)< -Real.pi
 · let j:=d+(M:ℤ)
   have Ej:δ*(j:ℝ)=δ*(d:ℝ)+2*Real.pi:=by dsimp [j];push_cast;rw [mul_add,HδM]
   refine ⟨j,F j ?_ ?_⟩
   · rw [Ej];exact ⟨by linarith,by linarith⟩
   · rw [Ej,AddCircle.coe_add,AddCircle.coe_period,add_zero]
 · by_cases Hpos:δ*(d:ℝ)<Real.pi
   · exact ⟨d,F d ⟨by linarith,Hpos⟩ rfl⟩
   · let j:=d-(M:ℤ)
     have Ej:δ*(j:ℝ)=δ*(d:ℝ)-2*Real.pi:=by dsimp [j];push_cast;rw [mul_sub,HδM]
     refine ⟨j,F j ?_ ?_⟩
     · rw [Ej];exact ⟨by linarith,by linarith⟩
     · rw [Ej,AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
end x3
end
section
namespace x3
open scoped BigOperators
open Finset Real
theorem x6b (M:ℕ) (hM:0<M) (a:Fin M) (R:ℝ) (L:ℕ)
   (hR:0≤R) (hRπ:R<Real.pi)
   (hL:(2*Real.pi/(M:ℝ))*(L:ℝ)≤R)
   (hL' : R<(2*Real.pi/(M:ℝ))*((L:ℝ)+1)) (f:ℝ→ℝ) :
   (∑ b:Fin M,if |xp ((xs M b:qC)-(xs M a:qC))|≤R then
     f (xp ((xs M b:qC)-(xs M a:qC))) else 0)=
     f 0+∑ i∈range L,(f ((2*Real.pi/(M:ℝ))*((i:ℝ)+1))+
       f (-(2*Real.pi/(M:ℝ))*((i:ℝ)+1))):=by
 classical
 let δ:=2*Real.pi/(M:ℝ)
 let u:=fun b:Fin M=>xp ((xs M b:qC)-(xs M a:qC))
 let s:=univ.filter (fun b=>|u b|≤R)
 let P:=fun i:ℕ=>z4 M hM ((a.val:ℤ)+((i:ℤ)+1))
 let Q:=fun i:ℕ=>z4 M hM ((a.val:ℤ)-((i:ℤ)+1))
 let I:=range L
 let PP:=I.image P
 let QQ:=I.image Q
 have Hδ:0<δ:=by dsimp [δ];positivity
 have E0:(z4 M hM (a.val:ℤ))=a:=by
   apply Fin.ext
   have H:=qz5 M hM (a.val:ℤ)
   rw [Int.emod_eq_of_lt (by positivity) (show (a.val:ℤ)<M by exact_mod_cast a.isLt)] at H
   exact_mod_cast H
 have H0:u a=0:=by
   have H:=x66 M hM a 0 (by rw [Int.cast_zero,mul_zero,abs_zero];exact la6)
   rw [Int.cast_zero,mul_zero,add_zero,E0] at H
   exact H
 have HP (i:ℕ) (hi:i∈I):u (P i)=δ*((i:ℝ)+1):=by
   have H:δ*((i:ℝ)+1)≤R:=by
     exact (la0 (by exact_mod_cast (show i+1≤L by simpa [I] using hi)) Hδ.le).trans hL
   have H' : |δ*(((i:ℤ)+1:ℤ):ℝ)|<Real.pi:=by
     push_cast
     rw [abs_of_nonneg (by positivity)]
     exact H.trans_lt hRπ
   exact_mod_cast x66 M hM a ((i:ℤ)+1) H'
 have HQ (i:ℕ) (hi:i∈I):u (Q i)= -δ*((i:ℝ)+1):=by
   have H:δ*((i:ℝ)+1)≤R:=by
     exact (la0 (by exact_mod_cast (show i+1≤L by simpa [I] using hi)) Hδ.le).trans hL
   have H' : |δ*((-((i:ℤ)+1):ℤ):ℝ)|<Real.pi:=by
     push_cast
     rw [mul_neg,abs_neg,abs_of_nonneg (by positivity)]
     exact H.trans_lt hRπ
   have HE:=x66 M hM a (-((i:ℤ)+1)) H'
   change xp ((xs M (z4 M hM ((a.val:ℤ)-((i:ℤ)+1))):qC)-(xs M a:qC))=_
   have EE:(a.val:ℤ)-((i:ℤ)+1)=(a.val:ℤ)+(-((i:ℤ)+1)):=sub_eq_add_neg _ _
   rw [EE,HE]
   dsimp [δ]
   push_cast
   ring
 have HPP:PP⊆s:=by
   intro b hb
   obtain ⟨i,hi,rfl⟩:=mem_image.mp hb
   apply mem_filter.mpr
   refine ⟨mem_univ _,?_⟩
   rw [HP i hi,abs_of_nonneg (by positivity)]
   exact (la0 (by exact_mod_cast (show i+1≤L by simpa [I] using hi)) Hδ.le).trans hL
 have HQQ:QQ⊆s:=by
   intro b hb
   obtain ⟨i,hi,rfl⟩:=mem_image.mp hb
   apply mem_filter.mpr
   refine ⟨mem_univ _,?_⟩
   rw [HQ i hi,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
   exact (la0 (by exact_mod_cast (show i+1≤L by simpa [I] using hi)) Hδ.le).trans hL
 have ha:a∈s:=by simp [s,H0,hR]
 have HE:s=insert a (PP∪QQ):=by
   ext b
   constructor
   · intro hb
     have HB:=(mem_filter.mp hb).2
     obtain ⟨j,Hj,Hb⟩:=x6v M hM a b
     change u b=δ*(j:ℝ) at Hj
     rw [Hj,abs_mul,abs_of_pos Hδ] at HB
     have Hj' : |j|≤(L:ℤ):=by
       by_contra H
       have H' : (L:ℤ)+1≤|j|:=by omega
       have HH:(L:ℝ)+1≤|(j:ℝ)|:=by exact_mod_cast H'
       exact (not_le_of_gt (hL'.trans_le (la0 HH Hδ.le))) HB
     rcases lt_trichotomy j 0 with hneg|hz|hpos
     · let i:=(-j-1).toNat
       have Hi:(i:ℤ)+1= -j:=by dsimp [i];omega
       have Hrange:i∈I:=by
         apply mem_range.mpr
         rw [abs_of_neg hneg] at Hj'
         omega
       apply mem_insert_of_mem
       apply mem_union_right
       exact mem_image.mpr ⟨i,Hrange,by dsimp [Q];rw [Hi,Hb];congr 1;ring⟩
     · subst j
       rw [add_zero,E0] at Hb
       exact mem_insert.mpr (Or.inl Hb)
     · let i:=(j-1).toNat
       have Hi:(i:ℤ)+1=j:=by dsimp [i];omega
       have Hrange:i∈I:=by
         apply mem_range.mpr
         rw [abs_of_pos hpos] at Hj'
         omega
       apply mem_insert_of_mem
       apply mem_union_left
       exact mem_image.mpr ⟨i,Hrange,by dsimp [P];rw [Hi,Hb]⟩
   · intro hb
     rcases mem_insert.mp hb with rfl|hb
     · exact ha
     · exact (mem_union.mp hb).elim (fun h=>HPP h) (fun h=>HQQ h)
 have Hdis:Disjoint PP QQ:=by
   apply disjoint_left.mpr
   intro b hb hb'
   obtain ⟨i,hi,Hb⟩:=mem_image.mp hb
   obtain ⟨j,hj,Hb'⟩:=mem_image.mp hb'
   have H:=congrArg u (Hb.trans Hb'.symm)
   rw [HP i hi,HQ j hj] at H
   have HH:0<δ*((i:ℝ)+1):=by positivity
   have HH' : 0<δ*((j:ℝ)+1):=by positivity
   linarith
 have Hna:a∉PP∪QQ:=by
   intro H
   rcases mem_union.mp H with H|H
   · obtain ⟨i,hi,Hb⟩:=mem_image.mp H
     have HH:=congrArg u Hb
     rw [HP i hi,H0] at HH
     have Hp:0<δ*((i:ℝ)+1):=by positivity
     linarith
   · obtain ⟨i,hi,Hb⟩:=mem_image.mp H
     have HH:=congrArg u Hb
     rw [HQ i hi,H0] at HH
     have Hp:0<δ*((i:ℝ)+1):=by positivity
     linarith
 have HPinj:Set.InjOn P I:=by
   intro i hi j hj H
   have HH:=congrArg u H
   rw [HP i hi,HP j hj] at HH
   have HR:(i:ℝ)+1=(j:ℝ)+1:=(mul_right_inj' Hδ.ne').mp HH
   exact_mod_cast (add_right_cancel HR)
 have HQinj:Set.InjOn Q I:=by
   intro i hi j hj H
   have HH:=congrArg u H
   rw [HQ i hi,HQ j hj] at HH
   have HR:(i:ℝ)+1=(j:ℝ)+1:=(mul_right_inj' (neg_ne_zero.mpr Hδ.ne')).mp HH
   exact_mod_cast (add_right_cancel HR)
 change (∑ b:Fin M,if |u b|≤R then f (u b) else 0)=_
 rw [← sum_filter]
 change ∑ b∈s,f (u b)=_
 rw [HE,sum_insert Hna,sum_union Hdis,H0]
 unfold PP QQ
 rw [sum_image HPinj,sum_image HQinj,← la5]
 congr 1
 apply la2 rfl
 intro i hi
 rw [HP i hi,HQ i hi]
end x3
namespace x6
open x3
open scoped BigOperators
open Finset Real
theorem x6g {k n:ℕ} [NeZero k] (hN:0<k*n) (j:x2r k n) (i:Fin k) :
   let M:=(k*n)^2+k*n
   ∃ a:Fin M,zh hN j i=(xs M a:x3.qC):=by
 intro M
 let b:=x1q hN j i
 have H:b.val*(k*n+1)<M:=by
   have H0:=Nat.mul_lt_mul_of_pos_right b.isLt (by omega:0<k*n+1)
   dsimp [M]
   nlinarith
 let a:Fin M:=⟨b.val*(k*n+1),H⟩
 refine ⟨a,?_⟩
 unfold zh
 change (xs (k*n) b:x3.qC)=(xs M a:x3.qC)
 congr 1
 unfold xs
 dsimp [a,M]
 push_cast
 have hk0:k≠0:=Nat.ne_of_gt (Nat.pos_of_mul_pos_right hN)
 have hn0:n≠0:=Nat.ne_of_gt (Nat.pos_of_mul_pos_left hN)
 field_simp [show (k:ℝ)≠0 by exact_mod_cast hk0,
   show (n:ℝ)≠0 by exact_mod_cast hn0]<;> ring
theorem x9t (δ R:ℝ) (hδ:0<δ) (hR:0≤R) :
   ∃ L:ℕ,δ*(L:ℝ)≤R ∧ R<δ*((L:ℝ)+1):=by
 let L:=⌊R/δ⌋₊
 have H:=Nat.floor_le (show 0≤R/δ by positivity)
 have H':=Nat.lt_floor_add_one (R/δ)
 refine ⟨L,?_,?_⟩
 · have H0:=(le_div_iff₀ hδ).mp H
   simpa [mul_comm] using H0
 · have H0:=(div_lt_iff₀ hδ).mp H'
   simpa [mul_comm] using H0
end x6
end
section
namespace x6
open x3
open scoped BigOperators
open Finset Real
theorem x4u (k n:ℕ) (hk:4≤k) (hn:10^40≤n)
   (S:ℝ) (hS:1/(25*(2*Real.pi/(k:ℝ))^2)≤S)
   (hS' : S≤9*Real.pi^2/(2*Real.pi/(k:ℝ))^2) :
   let M:=(k*n)^2+k*n
   let h:=2*Real.pi/(k:ℝ)
   let δ:=2*Real.pi/(M:ℝ)
   let a:=((n:ℝ)-100)*S/2
   let Z:=x2c n M S
   let Za:=Real.sqrt Real.pi/(Real.sqrt a*δ)
   0<a ∧ 0<δ ∧ 0<Z ∧ (n:ℝ)≤Z ∧ (n:ℝ)≤Za ∧
     (0.009:ℝ)*n≤a*h^2 ∧ Za=Z*Real.sqrt ((n:ℝ)/((n:ℝ)-100)) ∧ Za≤(4:ℝ)/3*Z:=by
 intro M h δ a Z Za
 have K:(4:ℝ)≤k:=by exact_mod_cast hk
 have N:(10:ℝ)^40≤n:=by exact_mod_cast hn
 have K0:0<(k:ℝ):=by linarith
 have N0:0<(n:ℝ):=by linarith
 have N1:0<(n:ℝ)-100:=by linarith
 have Hm:0<M:=by dsimp [M];positivity
 have HM:0<(M:ℝ):=by exact_mod_cast Hm
 have hh:0<h:=by dsimp [h];positivity
 have hδ:0<δ:=by dsimp [δ];positivity
 change 1/(25*h^2)≤S at hS
 change S≤9*Real.pi^2/h^2 at hS'
 have HS:0<S:=(by positivity:0<1/(25*h^2)).trans_le hS
 have ha:0<a:=by dsimp [a];positivity
 have HZ:0<Z:=qzi n M S (by omega) Hm HS
 have HaH:(0.009:ℝ)*n≤a*h^2:=by
   have H:=(div_le_iff₀ (show 0<25*h^2 by positivity)).mp hS
   have H':=la0 H N1.le
   dsimp [a]
   nlinarith only [H',N]
 have HS' : S≤(9:ℝ)/4*(k:ℝ)^2:=by
   have E:9*Real.pi^2/h^2=(9:ℝ)/4*(k:ℝ)^2:=by
     dsimp [h];field_simp [K0.ne',Real.pi_ne_zero];ring
   rwa [E] at hS'
 have Hsqrt:Real.sqrt ((n:ℝ)*S/2)≤(n:ℝ)*k:=by
   apply Real.sqrt_le_iff.mpr
   refine ⟨by positivity,?_⟩
   have H:=la0 HS' N0.le
   have H' : (9:ℝ)/8≤(n:ℝ):=by linarith
   have H'':=la0 H' (show 0≤(n:ℝ)*(k:ℝ)^2 by positivity)
   nlinarith only [H,H'']
 have Zformula:Z=Real.sqrt Real.pi/(Real.sqrt ((n:ℝ)*S/2)*δ):=by
   unfold Z x2c δ
   have E:(2*Real.pi/((n:ℝ)*S))=Real.pi/((n:ℝ)*S/2):=by ring
   rw [E,Real.sqrt_div Real.pi_pos.le]
   field_simp [HM.ne',Real.pi_ne_zero,ne_of_gt (Real.sqrt_pos.mpr (show 0<(n:ℝ)*S/2 by positivity))]<;> ring
 have HnZ:(n:ℝ)≤Z:=by
   have HK:(k:ℝ)^2*(n:ℝ)^2≤M:=by
     dsimp [M];push_cast;nlinarith only [show 0≤(k:ℝ)*(n:ℝ) by positivity]
   have Hδ0:(n:ℝ)^2*k*δ≤2*Real.pi/(k:ℝ):=by
     apply (le_div_iff₀ K0).mpr
     dsimp [δ]
     calc
       _=(2*Real.pi)*((k:ℝ)^2*(n:ℝ)^2)/(M:ℝ):=by ring
       _≤ _:=(div_le_iff₀ HM).mpr (by nlinarith only [la0 HK (show 0≤2*Real.pi by positivity)])
   have Hπ:2*Real.pi/(k:ℝ)≤Real.sqrt Real.pi:=by
     apply (le_trans _ (show Real.pi/2≤Real.sqrt Real.pi by
       apply (le_sqrt (by positivity) Real.pi_pos.le).mpr
       have H:=la1 Real.pi_lt_four.le Real.pi_pos.le
       nlinarith only [H]))
     apply (div_le_iff₀ K0).mpr
     have H:=la1 K Real.pi_pos.le
     linarith only [H]
   have H:=la0 Hsqrt (show 0≤(n:ℝ)*δ by positivity)
   rw [Zformula]
   apply (le_div_iff₀ (by positivity)).mpr
   calc _≤ (n:ℝ)^2*k*δ:=by nlinarith only [H]
        _≤ _:=Hδ0.trans Hπ
 have Hscale:Za=Z*Real.sqrt ((n:ℝ)/((n:ℝ)-100)):=by
   rw [Zformula]
   dsimp [Za,a]
   rw [Real.sqrt_div N0.le]
   have E:Real.sqrt ((n:ℝ)*S/2)=Real.sqrt n*Real.sqrt (S/2):=by
     rw [show (n:ℝ)*S/2=(n:ℝ)*(S/2) by ring,Real.sqrt_mul N0.le]
   have E' : Real.sqrt (((n:ℝ)-100)*S/2)=Real.sqrt ((n:ℝ)-100)*Real.sqrt (S/2):=by
     rw [show ((n:ℝ)-100)*S/2=((n:ℝ)-100)*(S/2) by ring,Real.sqrt_mul N1.le]
   rw [E,E']
   field_simp [ne_of_gt (Real.sqrt_pos.mpr N0),ne_of_gt (Real.sqrt_pos.mpr N1),
     ne_of_gt (Real.sqrt_pos.mpr (show 0<S/2 by positivity)),hδ.ne']
 have Hs0:1≤Real.sqrt ((n:ℝ)/((n:ℝ)-100)):=by
   apply (le_sqrt (by norm_num) (by positivity)).mpr
   rw [one_pow]
   exact (le_div_iff₀ N1).mpr (by linarith)
 have Hs1:Real.sqrt ((n:ℝ)/((n:ℝ)-100))≤(4:ℝ)/3:=by
   apply Real.sqrt_le_iff.mpr
   refine ⟨by norm_num,?_⟩
   apply (div_le_iff₀ N1).mpr
   linarith only [N]
 exact ⟨ha,hδ,HZ,HnZ,HnZ.trans (by rw [Hscale];nlinarith only [la0 Hs0 HZ.le]),
   HaH,Hscale,by rw [Hscale];simpa [mul_comm] using la0 Hs1 HZ.le⟩
end x6
end
section
open Real
namespace xe
theorem xca (b:ℝ) (hb:0≤ b) :
   Real.exp b+ Real.exp (-b)≤ 2+b^2*Real.exp b:=by
 have h0:0≤ 1-Real.exp (-b):=by
   exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
 have h1:1-Real.exp (-b)≤ b:=by
   linarith [Real.add_one_le_exp (-b)]
 have hs:=pow_le_pow_left₀ h0 h1 2
 have he:=la0 hs (Real.exp_pos b).le
 have e1:Real.exp b* Real.exp (-b)=1:=by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
 have e2:Real.exp b* Real.exp (-b)^2=Real.exp (-b):=by
   rw [pow_two,← mul_assoc,e1,one_mul]
 have eq:Real.exp b* (1-Real.exp (-b))^2=Real.exp b+Real.exp (-b)-2:=by
   ring_nf
   nlinarith only [e1,e2]
 rw [eq] at he
 linarith
theorem xge (b:ℝ) :
   (Real.exp b+Real.exp (-b))/2≤ 1+b^2/2*Real.exp |b|:=by
 rcases le_total 0 b with h | h
 · rw [abs_of_nonneg h]
   linarith [xca b h]
 · rw [abs_of_nonpos h]
   have H:=xca (-b) (by linarith)
   simp only [neg_neg,neg_sq] at H
   linarith
theorem xea (c:ℝ) (_hc:0≤ c) :
   Real.exp c-1≤ c*Real.exp c:=by
 have H:1-Real.exp (-c)≤ c:=by linarith [Real.add_one_le_exp (-c)]
 have G:=la1 H (Real.exp_pos c).le
 have e:Real.exp (-c)*Real.exp c=1:=by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
 rw [sub_mul,one_mul,e] at G
 exact G
theorem xg7 (a b c:ℝ) (hc:0≤ c) :
   (Real.exp (-a+b+c)+Real.exp (-a-b+c))/2≤
     Real.exp (-a)+(c+b^2/2)*Real.exp (-a+c+|b|):=by
 have hp:=xge b
 have H:=la0 hp (Real.exp_pos (-a+c)).le
 have eplus:Real.exp (-a+c)*Real.exp b=Real.exp (-a+b+c):=by rw [← Real.exp_add,show -a+c+b= -a+b+c by ring]
 have eminus:Real.exp (-a+c)*Real.exp (-b)=Real.exp (-a-b+c):=by rw [← Real.exp_add,show -a+c+(-b)= -a-b+c by ring]
 have eabs:Real.exp (-a+c)*Real.exp |b|=Real.exp (-a+c+|b|):=by rw [← Real.exp_add]
 have G:(Real.exp (-a+b+c)+Real.exp (-a-b+c))/2≤
     Real.exp (-a+c)+b^2/2*Real.exp (-a+c+|b|):=by
   calc
     _=Real.exp (-a+c)*((Real.exp b+Real.exp (-b))/2):=by rw [← eplus,← eminus]; ring
     _≤ _:=H
     _=Real.exp (-a+c)+b^2/2*(Real.exp (-a+c)*Real.exp |b|):=by ring
     _=_:=by rw [eabs]
 have R:=la0 (xea c hc) (Real.exp_pos (-a)).le
 rw [mul_sub,mul_one,← Real.exp_add] at R
 rw [← mul_assoc] at R
 have R' : Real.exp (-a+c)-Real.exp (-a)≤ c*Real.exp (-a+c):=by
   calc
     _≤ Real.exp (-a)*c*Real.exp c:=R
     _=_:=by rw [mul_comm (Real.exp (-a)) c,mul_assoc,← Real.exp_add]
 have R'':=la0
   (Real.exp_le_exp.mpr (show -a+c≤ -a+c+|b| by linarith [abs_nonneg b])) hc
 calc
   _≤ _:=G
   _≤ Real.exp (-a)+c*Real.exp (-a+c+|b|)+b^2/2*Real.exp (-a+c+|b|):=by linarith
   _=_:=by ring
theorem xgo (x:ℝ) (hx:0≤ x) :
   (24*x^2+18*x^3)*Real.exp (-(0.99:ℝ)*x)≤ 1200*Real.exp (-(1/2:ℝ)*x):=by
 have h2:=Real.pow_div_factorial_le_exp ((0.49:ℝ)*x) (by positivity) 2
 have h3:=Real.pow_div_factorial_le_exp ((0.49:ℝ)*x) (by positivity) 3
 norm_num at h2 h3
 have h:24*x^2+18*x^3≤ 1200*Real.exp ((0.49:ℝ)*x):=by
   have h2' : x^2≤ 9*Real.exp ((0.49:ℝ)*x):=by nlinarith [Real.exp_pos ((0.49:ℝ)*x)]
   have h3' : x^3≤ 52*Real.exp ((0.49:ℝ)*x):=by nlinarith [Real.exp_pos ((0.49:ℝ)*x)]
   linarith [Real.exp_pos ((0.49:ℝ)*x)]
 calc
   _≤ (1200*Real.exp ((0.49:ℝ)*x))*Real.exp (-(0.99:ℝ)*x):=
     la1 h (Real.exp_pos _).le
   _=_:=by rw [mul_assoc,← Real.exp_add]; congr 2; ring
end xe
open scoped BigOperators
open Finset MeasureTheory Real Set intervalIntegral
namespace xg
theorem xdp {b s:ℝ} (hb:0≤ b) (hs:0≤ s) :
   AntitoneOn (fun x:ℝ=> Real.exp (-b*(s*x)^2)) (Ici 0):=by
 intro x hx y hy hxy
 apply Real.exp_le_exp.mpr
 have h1:0≤ s*x:=mul_nonneg hs hx
 have h2:s*x≤ s*y:=la0 hxy hs
 have hsq:=pow_le_pow_left₀ h1 h2 2
 nlinarith [mul_nonneg hb (sub_nonneg.mpr hsq)]
theorem x9c {b s:ℝ} (hb:0≤ b) (hs:0< s) (L:ℕ) :
   s*∑ i ∈ range L,Real.exp (-b*(s*(i+1))^2)≤
     ∫ x in (0:ℝ)..s*L,Real.exp (-b*x^2):=by
 have hn:=xdp hb hs.le
 have hanti:AntitoneOn (fun x:ℝ=> Real.exp (-b*(s*x)^2))
     (Set.Icc 0 (0+(L:ℝ))):=hn.mono fun _ h=> h.1
 have H:=hanti.sum_le_integral
 simp only [zero_add,Nat.cast_add,Nat.cast_one] at H
 have he:=intervalIntegral.integral_comp_mul_left (f:=fun x:ℝ=> Real.exp (-b*x^2))
   (a:=0) (b:=L) hs.ne'
 rw [mul_zero] at he
 rw [he] at H
 change _≤ s⁻¹* (∫ x in (0:ℝ)..s*L,Real.exp (-b*x^2)) at H
 simpa [div_eq_mul_inv,mul_comm] using (le_div_iff₀ hs).mp (by simpa [div_eq_mul_inv,mul_comm] using H)
theorem xdr : ∫ x in Set.Ioi (0:ℝ),Real.exp (-x^2)=Real.sqrt Real.pi/2:=by
 simpa using integral_gaussian_Ioi 1
theorem xcz : ∫ x in Set.Ioi (0:ℝ),Real.exp (-(1/2:ℝ)*x^2)=Real.sqrt (2*Real.pi)/2:=by
 convert integral_gaussian_Ioi (1/2) using 2; ring
theorem xbl {b T:ℝ} (hb:0<b) (hT:0≤T) :
   (∫ x in 0..T,Real.exp (-b*x^2))=
     (∫ x in Set.Ioi (0:ℝ),Real.exp (-b*x^2)) -
      ∫ x in Set.Ioi T,Real.exp (-b*x^2):=by
 exact (intervalIntegral.integral_Ioi_sub_Ioi (integrable_exp_neg_mul_sq hb).integrableOn hT).symm
theorem xcf (s:ℝ) (L:ℕ) (hs:0<s) :
   s*(1+2*∑ i ∈ range L,Real.exp (-(1/2:ℝ)*(s*(i+1))^2))
      ≤ s+Real.sqrt (2*π):=by
 have h:=x9c (b:=1/2) (by norm_num) hs L
 rw [xbl (by norm_num) (by positivity),xcz] at h
 have ht:0≤ ∫ x in Set.Ioi (s*L),Real.exp (-(1/2:ℝ)*x^2):=
   MeasureTheory.integral_nonneg fun _=> (Real.exp_pos _).le
 linarith
theorem xe1:Real.sqrt (2*π)≤ (3/2)*Real.sqrt π:=by
 rw [Real.sqrt_mul (by norm_num:0≤ (2:ℝ))]
 apply la1 _ (Real.sqrt_nonneg _)
 nlinarith [Real.sq_sqrt (by norm_num:0≤ (2:ℝ)),Real.sqrt_nonneg 2]
theorem x98 (s:ℝ) (L:ℕ) (hs:0<s) :
   s*(1+2*∑ i ∈ range L,Real.exp (-(s*(i+1))^2))≤ s+Real.sqrt π:=by
 have h:=x9c (b:=1) (by norm_num) hs L
 rw [xbl (b:=1) (by norm_num) (by positivity)] at h
 simp only [neg_one_mul] at h
 rw [xdr] at h
 have ht:0≤ ∫ x in Set.Ioi (s*L),Real.exp (-x^2):=
   MeasureTheory.integral_nonneg fun _=> (Real.exp_pos _).le
 linarith
theorem xam (s n Z κ:ℝ) (L:ℕ) (fp fm:ℕ → ℝ)
   (hs:0< s) (hn:1≤ n) (hZ:Z=Real.sqrt π/ s) (hnZ:n≤ Z)
   (hκ:0≤ κ) (hκ' : κ≤ 300000/n)
   (hpair : ∀ i ∈ range L,fp i+fm i≤
     2*(Real.exp (-(s*(i+1))^2)+κ*Real.exp (-(1/2:ℝ)*(s*(i+1))^2))) :
   1+∑ i ∈ range L,(fp i+fm i)≤ Z*Real.exp (1000000/n):=by
 have nz:0< n:=by linarith
 have zp:0< Z:=by linarith
 have hb:=x98 s L hs
 have hh:=xcf s L hs
 have hsZ:s*Z=Real.sqrt π:=by rw [hZ]; field_simp
 have h1:1+2*∑ i ∈ range L,Real.exp (-(s*(i+1))^2)≤ 1+Z:=by
   apply (mul_le_mul_iff_right₀ hs).mp
   nlinarith only [hb,hsZ]
 have h2:2*∑ i ∈ range L,Real.exp (-(1/2:ℝ)*(s*(i+1))^2)≤ (3/2:ℝ)*Z:=by
   apply (mul_le_mul_iff_right₀ hs).mp
   have h:=xe1
   nlinarith only [hh,h,hsZ]
 have hsum:(∑ i ∈ range L,(fp i+fm i))≤
     2*(∑ i ∈ range L,Real.exp (-(s*(i+1))^2))+
       κ*(2*∑ i ∈ range L,Real.exp (-(1/2:ℝ)*(s*(i+1))^2)):=by
   calc
     _≤ ∑ i ∈ range L,2*(Real.exp (-(s*(i+1))^2)+κ*Real.exp (-(1/2:ℝ)*(s*(i+1))^2)):=
       la3 hpair
     _=_:=by
       rw [← mul_sum,la5,← mul_sum]
       ring
 have he:=la0 h2 hκ
 have hK:=la1 hκ' (show 0≤ (3/2:ℝ)*Z by positivity)
 have hz:1≤ Z/n:=(le_div_iff₀ nz).mpr (by simpa using hnZ)
 have haux:1+Z+(3/2:ℝ)*(300000/n)*Z≤ Z*(1+1000000/n):=by
   ring_nf at hz ⊢
   linarith
 calc
   _≤ 1+Z+(3/2:ℝ)*(300000/n)*Z:=by linarith only [hsum,h1,he,hK]
   _≤ _:=haux
   _≤ _:=la0 (show 1+1000000/n≤ Real.exp (1000000/n) by linarith [Real.add_one_le_exp (1000000/n)]) zp.le
end xg
namespace xe
open Real Finset
open scoped BigOperators
theorem x9d (a h u b c:ℝ) (ha:0<a) (hh:0<h)
   (hc:0≤c) (hb : |b|≤6*a*|u|^3/h) (hc' : c≤24*a*u^4/h^2)
   (hsmall:c+|b|≤(0.01:ℝ)*a*u^2) :
   (Real.exp (-a*u^2+b+c)+Real.exp (-a*u^2-b+c))/2≤
     Real.exp (-a*u^2)+(1200/(a*h^2))*Real.exp (-(1/2:ℝ)*a*u^2):=by
 let x:=a*u^2
 have hx:0≤x:=by dsimp [x]; positivity
 have H:=xg7 x b c hc
 change _≤ Real.exp (-x)+(c+b^2/2)*Real.exp (-x+c+|b|) at H
 have Hexp:Real.exp (-x+c+|b|)≤ Real.exp (-(0.99:ℝ)*x):=by
   apply Real.exp_le_exp.mpr
   dsimp [x]
   linarith
 have Hs:=pow_le_pow_left₀ (abs_nonneg _) hb 2
 rw [sq_abs] at Hs
 have Hs' : b^2/2≤18*a^2*u^6/h^2:=by
   rw [div_pow,mul_pow,mul_pow,← pow_mul,show (3:ℕ)*2=2*3 by decide,pow_mul,sq_abs] at Hs
   have E:(6:ℝ)^2*a^2*(u^2)^3/h^2=2*(18*a^2*u^6/h^2):=by ring
   rw [E] at Hs
   linarith only [Hs]
 have C:c+b^2/2≤ (24*x^2+18*x^3)/(a*h^2):=by
   have E:(24*x^2+18*x^3)/(a*h^2)=24*a*u^4/h^2+18*a^2*u^6/h^2:=by
     dsimp [x]
     field_simp [ha.ne',hh.ne']
     <;> ring
   rw [E]
   linarith only [hc',Hs']
 have hp:0≤c+b^2/2:=by positivity
 have F:=mul_le_mul C Hexp (Real.exp_pos _).le (by positivity)
 have G:=la1 (xgo x hx) (show 0≤(a*h^2)⁻¹ by positivity)
 have EE:(24*x^2+18*x^3)/(a*h^2)*Real.exp (-(0.99:ℝ)*x)=
     ((24*x^2+18*x^3)*Real.exp (-(0.99:ℝ)*x))*(a*h^2)⁻¹:=by ring
 rw [EE] at F
 dsimp [x] at H F G ⊢
 ring_nf at H F G ⊢
 linarith only [H,F,G]
theorem x75 (a h δ n Z:ℝ) (L:ℕ) (fp fm b c:ℕ→ℝ)
   (ha:0<a) (hh:0<h) (hδ:0<δ) (hn:1≤n)
   (hZ:Z=Real.sqrt π/(Real.sqrt a*δ)) (hnZ:n≤Z)
   (haH:(0.009:ℝ)*n≤a*h^2)
   (hc : ∀ i∈range L,0≤c i)
   (hb : ∀ i∈range L,|b i|≤6*a*|δ*(i+1)|^3/h)
   (hc' : ∀ i∈range L,c i≤24*a*(δ*(i+1))^4/h^2)
   (hsmall : ∀ i∈range L,c i+|b i|≤(0.01:ℝ)*a*(δ*(i+1))^2)
   (hp : ∀ i∈range L,fp i≤Real.exp (-a*(δ*(i+1))^2+b i+c i))
   (hm : ∀ i∈range L,fm i≤Real.exp (-a*(δ*(i+1))^2-b i+c i)) :
   1+∑ i∈range L,(fp i+fm i)≤Z*Real.exp (1000000/n):=by
 let s:=Real.sqrt a*δ
 let κ:=1200/(a*h^2)
 have hs:0<s:=by dsimp [s]; positivity
 have hκ:0≤κ:=by dsimp [κ]; positivity
 have hκ' : κ≤300000/n:=by
   dsimp [κ]
   apply (div_le_div_iff₀ (show 0<a*h^2 by positivity) (show 0<n by linarith)).mpr
   nlinarith only [haH,hn]
 apply xg.xam s n Z κ L fp fm hs hn hZ hnZ hκ hκ'
 intro i hi
 have H:=x9d a h (δ*(i+1)) (b i) (c i) ha hh (hc i hi) (hb i hi) (hc' i hi) (hsmall i hi)
 have E:(s*(i+1))^2=a*(δ*(i+1))^2:=by
   dsimp [s]
   rw [mul_pow,mul_pow,Real.sq_sqrt ha.le]
   ring
 rw [E]
 change _≤ 2*(Real.exp (-(a*(δ*(i+1))^2))+κ*Real.exp (-(1/2:ℝ)*(a*(δ*(i+1))^2)))
 dsimp [κ]
 rw [show -(a*(δ*(i+1))^2)=-a*(δ*(i+1))^2 by ring,
     show -(1/2:ℝ)*(a*(δ*(i+1))^2)=-(1/2:ℝ)*a*(δ*(i+1))^2 by ring]
 linarith only [H,hp i hi,hm i hi]
theorem xcj (n Z Za:ℝ) (hn:(10:ℝ)^40≤n) (hZ:0<Z)
   (ha:Za=Z*Real.sqrt (n/(n-100))) :
   Za*Real.exp (1000000/n)≤ Z*Real.exp (2000000/n):=by
 have hn0:0<n:=by linarith
 have hn100:0<n-100:=by linarith
 have H:Real.sqrt (n/(n-100))≤1+100/n:=by
   apply Real.sqrt_le_iff.mpr
   constructor
   · positivity
   · apply (div_le_iff₀ hn100).mpr
     field_simp [hn0.ne']
     nlinarith only [hn]
 have H':=H.trans (show 1+100/n≤Real.exp (100/n) by simpa only [add_comm] using Real.add_one_le_exp (100/n))
 rw [ha]
 calc
   _≤ Z*Real.exp (100/n)*Real.exp (1000000/n):=
     la1 (la0 H' hZ.le) (Real.exp_pos _).le
   _=Z*Real.exp (1000100/n):=by rw [mul_assoc,← Real.exp_add,show 100/n+1000000/n=1000100/n by ring]
   _≤ _:=la0 (Real.exp_le_exp.mpr (la7 (by norm_num) hn0.le)) hZ.le
end xe
end
section
namespace x6
open x3 x2
open scoped BigOperators
open Finset Real
theorem x7w {a h u b c:ℝ} (ha:0≤a) (hh:0<h)
   (hu : |u|≤2*h/10^8) (hb : |b|≤6*a*|u|^3/h) (hc:c≤24*a*u^4/h^2) :
   c+|b|≤(0.01:ℝ)*a*u^2:=by
 let v:=|u|/h
 have H0:0≤v:=by positivity
 have H1:v≤(2:ℝ)/10^8:=by dsimp [v];apply (div_le_iff₀ hh).mpr;linarith only [hu]
 have HS:=pow_le_pow_left₀ H0 H1 2
 have H2:24*v^2+6*v≤(0.01:ℝ):=by norm_num at HS H1 ⊢;linarith only [HS,H1]
 have H3:=la1 H2 (show 0≤a*u^2 by positivity)
 have E1:24*v^2*(a*u^2)=24*a*u^4/h^2:=by dsimp [v];rw [div_pow,sq_abs];ring
 have E2:6*v*(a*u^2)=6*a*|u|^3/h:=by
   dsimp [v]
   rw [← sq_abs u]
   ring
 rw [add_mul,E1,E2] at H3
 linarith only [H3,hb,hc]
theorem x3j {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k))
   (h N δ n Za:ℝ) (L:ℕ) (i:Fin k) (hi:i∈G)
   (hh:0<h) (hπ:h/4<Real.pi) (hN:0<N) (hδ:0<δ) (hn:1≤n)
   (hg:za c G h) (hu:δ*(L:ℝ)≤2*h/10^8)
   (ha:0<N*xk c G i/2)
   (hZ:Za=Real.sqrt Real.pi/(Real.sqrt (N*xk c G i/2)*δ))
   (hnZ:n≤Za) (haH:(0.009:ℝ)*n≤(N*xk c G i/2)*h^2) :
   1+∑ j∈range L,(Real.exp (-N*xz c G i (δ*((j:ℝ)+1)))+
     Real.exp (-N*xz c G i (-δ*((j:ℝ)+1))))≤Za*Real.exp (1000000/n):=by
 let a:=N*xk c G i/2
 let u:=fun j:ℕ=>δ*((j:ℝ)+1)
 let b:=fun j:ℕ=> -(N*x8k c G i*(u j)^3)
 let d:=fun j:ℕ=>24*a*(u j)^4/h^2
 let fp:=fun j:ℕ=>Real.exp (-N*xz c G i (u j))
 let fm:=fun j:ℕ=>Real.exp (-N*xz c G i (-(u j)))
 have HU (j:ℕ) (hj:j∈range L) : |u j|≤2*h/10^8:=by
   rw [abs_of_nonneg (by dsimp [u];positivity)]
   exact (la0 (by exact_mod_cast (show j+1≤L by simpa using hj)) hδ.le).trans hu
 have HT (j:ℕ) (hj:j∈range L):=qzv c G h N (u j) hh hπ hN hg i hi (HU j hj)
 have HT' (j:ℕ) (hj:j∈range L):=qzv c G h N (-(u j)) hh hπ hN hg i hi (by rw [abs_neg];exact HU j hj)
 have HC (j:ℕ) (_hj:j∈range L):0≤d j:=by dsimp [d,a];positivity
 have HB (j:ℕ) (hj:j∈range L) : |b j|≤6*a*|δ*((j:ℝ)+1)|^3/h:=by
   dsimp [b,a,u];rw [abs_neg];exact (HT j hj).1
 have HD (j:ℕ) (_hj:j∈range L):d j≤24*a*(δ*((j:ℝ)+1))^4/h^2:=le_rfl
 have Hsmall (j:ℕ) (hj:j∈range L):d j+|b j|≤(0.01:ℝ)*a*(δ*((j:ℝ)+1))^2:=
   x7w ha.le hh (HU j hj) (HB j hj) (HD j hj)
 have Hplus (j:ℕ) (hj:j∈range L):fp j≤Real.exp (-a*(δ*((j:ℝ)+1))^2+b j+d j):=by
   apply Real.exp_le_exp.mpr
   have H:=abs_le.mp (HT j hj).2.1
   dsimp [fp,b,d,u,a] at H ⊢
   linarith only [H.1]
 have Hminus (j:ℕ) (hj:j∈range L):fm j≤Real.exp (-a*(δ*((j:ℝ)+1))^2-b j+d j):=by
   apply Real.exp_le_exp.mpr
   have H:=abs_le.mp (HT' j hj).2.1
   rw [show (-(u j))^2=(u j)^2 by ring,show (-(u j))^3= -(u j)^3 by ring,
     show (-(u j))^4=(u j)^4 by ring] at H
   dsimp [fm,b,d,u,a] at H ⊢
   linarith only [H.1]
 have H:=xe.x75 a h δ n Za L fp fm b d
   ha hh hδ hn hZ hnZ haH HC HB HD Hsmall Hplus Hminus
 simpa [fp,fm,u,neg_mul] using H
end x6
namespace x6
open x3 x2
open scoped BigOperators
open Finset Real
theorem x82 {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k))
   (h N δ Z Za:ℝ) (L:ℕ) (i:Fin k) (hi:i∈G)
   (hh:0<h) (hπ:h/4<Real.pi) (hN:0<N) (hδ:0<δ)
   (hg:za c G h) (hu:δ*(L:ℝ)≤2*h/10^8)
   (ha:0<N*xk c G i/2)
   (hZ:Za=Real.sqrt Real.pi/(Real.sqrt (N*xk c G i/2)*δ))
   (hZbound:Za≤(4:ℝ)/3*Z) (hZone:1≤Z) :
   1+∑ j∈range L,(Real.exp (-N*xz c G i (δ*((j:ℝ)+1))/4)+
     Real.exp (-N*xz c G i (-δ*((j:ℝ)+1))/4))≤5*Z:=by
 let a:=N*xk c G i/2
 let s:=Real.sqrt (a/8)*δ
 let u:=fun j:ℕ=>δ*((j:ℝ)+1)
 have hs:0<s:=by dsimp [s];positivity
 have Hscale:Real.sqrt Real.pi/s=Real.sqrt 8*Za:=by
   rw [hZ]
   dsimp [s,a]
   rw [Real.sqrt_div (by positivity)]
   field_simp [hδ.ne',ne_of_gt (Real.sqrt_pos.mpr ha),ne_of_gt (Real.sqrt_pos.mpr (by norm_num:(0:ℝ)<8))]
 have Hsqrt:Real.sqrt (8:ℝ)≤3:=by rw [Real.sqrt_le_iff];norm_num
 have HZa:0≤Za:=by rw [hZ];positivity
 have H0:Real.sqrt Real.pi/s≤4*Z:=by
   rw [Hscale]
   calc
     _≤ 3*Za:=la1 Hsqrt HZa
     _≤ _:=by linarith only [hZbound]
 have E (j:ℕ):(s*((j:ℝ)+1))^2=a*(u j)^2/8:=by
   dsimp [s,u]
   rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity:0≤a/8)]
   ring
 have HU (j:ℕ) (hj:j∈range L) : |u j|≤2*h/10^8:=by
   rw [abs_of_nonneg (by dsimp [u];positivity)]
   exact (la0 (by exact_mod_cast (show j+1≤L by simpa using hj)) hδ.le).trans hu
 have HS (j:ℕ) (hj:j∈range L) :
     Real.exp (-N*xz c G i (u j)/4)+
     Real.exp (-N*xz c G i (-(u j))/4)≤
     2*Real.exp (-(s*((j:ℝ)+1))^2):=by
   have H:=(qzv c G h N (u j) hh hπ hN hg i hi (HU j hj)).2.2
   have H':=(qzv c G h N (-(u j)) hh hπ hN hg i hi (by rw [abs_neg];exact HU j hj)).2.2
   rw [neg_sq] at H'
   have Hplus:Real.exp (-N*xz c G i (u j)/4)≤Real.exp (-(s*((j:ℝ)+1))^2):=by
     apply Real.exp_le_exp.mpr
     rw [E]
     dsimp [a] at H ⊢
     linarith only [H]
   have Hminus:Real.exp (-N*xz c G i (-(u j))/4)≤Real.exp (-(s*((j:ℝ)+1))^2):=by
     apply Real.exp_le_exp.mpr
     rw [E]
     dsimp [a] at H' ⊢
     linarith only [H']
   linarith only [Hplus,Hminus]
 have HG:=xg.x98 s L hs
 have HG' : 1+2*∑ j∈range L,Real.exp (-(s*((j:ℝ)+1))^2)≤1+Real.sqrt Real.pi/s:=by
   apply (mul_le_mul_iff_left₀ hs).mp
   have E0:(1+Real.sqrt Real.pi/s)*s=s+Real.sqrt Real.pi:=by field_simp [hs.ne']
   rw [E0]
   simpa only [mul_comm s] using HG
 have HS0:=la3 HS
 rw [← mul_sum] at HS0
 have Hres:1+∑ j∈range L,(Real.exp (-N*xz c G i (u j)/4)+
     Real.exp (-N*xz c G i (-(u j))/4))≤5*Z:=by
   linarith only [HS0,HG',H0,hZone]
 simpa [u,neg_mul] using Hres
end x6
end
section
namespace x6
open Finset
open scoped BigOperators
theorem xaz (k n M:ℕ) (hk:0<k) (hn:0<n) (hk2:1<k) :
   x1k k n M=
     (M:ℝ)/(2*Real.pi*k)*Real.sqrt (24*Real.pi*(k:ℝ)^2/((n:ℝ)*((k:ℝ)^2-1))):=by
 have K:0<(k:ℝ):=by exact_mod_cast hk
 have N:0<(n:ℝ):=by exact_mod_cast hn
 have HK2:0<(k:ℝ)^2-1:=by
   have H:(2:ℝ)≤k:=by exact_mod_cast (show 2≤k by omega)
   nlinarith only [H,sq_nonneg ((k:ℝ)-2)]
 have HP:0≤24*Real.pi/((n:ℝ)*((k:ℝ)^2-1)):=by positivity
 unfold x1k
 rw [show 24*Real.pi*(k:ℝ)^2/((n:ℝ)*((k:ℝ)^2-1))=
     (k:ℝ)^2*(24*Real.pi/((n:ℝ)*((k:ℝ)^2-1))) by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq K.le]
 field_simp [K.ne',Real.pi_ne_zero]
theorem x5h (n:ℝ) (hn:0<n) :
   Real.exp (-3*(8*Real.log n)/4)=(n^6)⁻¹ ∧ Real.exp (-(8*Real.log n))=(n^8)⁻¹:=by
 have E6:Real.log (n^6)=6*Real.log n:=by simpa using Real.log_pow n 6
 have E8:Real.log (n^8)=8*Real.log n:=by simpa using Real.log_pow n 8
 constructor
 · rw [show -3*(8*Real.log n)/4= -(6*Real.log n) by ring,Real.exp_neg,← E6,Real.exp_log (by positivity)]
 · rw [Real.exp_neg,← E8,Real.exp_log (by positivity)]
theorem x8u (n:ℝ) (hn:(10:ℝ)^40≤n) :
   Real.exp (2000000/n)+5*(n^6)⁻¹+(n^8)⁻¹≤Real.exp (300000000/n):=by
 have hn0:0<n:=by linarith
 have hn1:1≤n:=by linarith
 have H6:n≤n^6:=by
   have H:=one_le_pow₀ (n:=5) hn1
   calc _=n*1:=by ring
        _≤n*n^5:=la0 H hn0.le
        _=_:=by ring
 have H8:n≤n^8:=by
   have H:=one_le_pow₀ (n:=7) hn1
   calc _=n*1:=by ring
        _≤n*n^7:=la0 H hn0.le
        _=_:=by ring
 have H6':=one_div_le_one_div_of_le hn0 H6
 have H8':=one_div_le_one_div_of_le hn0 H8
 have Hbase:1≤Real.exp (2000000/n):=Real.one_le_exp (by positivity)
 have Hdelta:=Real.add_one_le_exp (298000000/n)
 have Hdelta0:0≤298000000/n:=by positivity
 have HE:Real.exp (300000000/n)=Real.exp (2000000/n)*Real.exp (298000000/n):=by rw [← Real.exp_add];congr 1;ring
 have HH:=la0 Hdelta (Real.exp_pos (2000000/n)).le
 have HH':=la1 Hbase (show 0≤298000000/n by positivity)
 rw [← HE] at HH
 simp only [one_div] at H6' H8'
 have H6n:5*(n^6)⁻¹≤5*n⁻¹:=la0 H6' (by norm_num)
 rw [mul_add,mul_one] at HH
 have Hcomb:5*n⁻¹+n⁻¹≤298000000/n:=by rw [div_eq_mul_inv];linarith [inv_nonneg.mpr hn0.le]
 linarith only [HH,HH',H6n,H8',Hcomb]
theorem x5i {k:ℕ} (c:Fin k→x3.qC) (G:Finset (Fin k)) (i:Fin k)
   (n M:ℕ) (r:ℝ) (hn:10^40≤n) (hM:0<M) (hS:0<xk c G i)
   (H1:(∑ b:Fin M,if |x3.xp ((x3.xs M b:x3.qC)-c i)|≤2*r then
     Real.exp (-((n:ℝ)-100)*xz c G i (x3.xp ((x3.xs M b:x3.qC)-c i))) else 0)
     ≤x2c n M (xk c G i)*Real.exp (2000000/(n:ℝ)))
   (H2:(∑ b:Fin M,if |x3.xp ((x3.xs M b:x3.qC)-c i)|≤2*r then
     Real.exp (-((n:ℝ)-100)*xz c G i (x3.xp ((x3.xs M b:x3.qC)-c i))/4) else 0)
     ≤5*x2c n M (xk c G i)) :
   (∑ b:Fin M,zt c G i n M r b)≤x2c n M (xk c G i)*Real.exp (300000000/(n:ℝ)):=by
 classical
 let Z:=x2c n M (xk c G i)
 let u:=fun b:Fin M=>x3.xp ((x3.xs M b:x3.qC)-c i)
 let v:=fun b:Fin M=>if |u b|≤2*r then Real.exp (-((n:ℝ)-100)*xz c G i (u b)) else 0
 let w:=fun b:Fin M=>if |u b|≤2*r then Real.exp (-((n:ℝ)-100)*xz c G i (u b)/4) else 0
 have hn0:0<n:=by omega
 have hnr:0<(n:ℝ):=by exact_mod_cast hn0
 have HZ:=qzi n M _ hn0 hM hS
 have HZ' : 0<Z:=HZ
 have HMr:0<(M:ℝ):=by exact_mod_cast hM
 have F:=x5h (n:ℝ) hnr
 have E (b:Fin M):zt c G i n M r b≤v b+((n:ℝ)^6)⁻¹*w b+((n:ℝ)^8)⁻¹*Z/M:=by
   unfold zt
   change _≤v b+((n:ℝ)^6)⁻¹*w b+((n:ℝ)^8)⁻¹*Z/M
   dsimp only
   rw [F.1,F.2]
   by_cases H : |u b|≤2*r
   · dsimp [u] at H
     simp only [v,w,u,H,if_pos,Z]
     apply add_le_add _ le_rfl
     exact max_le_add_of_nonneg (by positivity) (by positivity)
   · dsimp [u] at H
     simp [v,w,u,H,Z]
 have HS:=la3 (s:=univ) (fun b _=>E b)
 simp only [la5,← mul_sum,la9,card_univ,la4,lac] at HS
 have Hf:(M:ℝ)*(((n:ℝ)^8)⁻¹*Z/M)=((n:ℝ)^8)⁻¹*Z:=by field_simp [HMr.ne']
 rw [Hf] at HS
 change (∑ b:Fin M,v b)≤Z*Real.exp (2000000/(n:ℝ)) at H1
 change (∑ b:Fin M,w b)≤5*Z at H2
 have HH:=add_le_add (add_le_add H1 (la0 H2 (by positivity:0≤((n:ℝ)^6)⁻¹))) (le_rfl (a:=((n:ℝ)^8)⁻¹*Z))
 have HE:Z*Real.exp (2000000/(n:ℝ))+((n:ℝ)^6)⁻¹*(5*Z)+((n:ℝ)^8)⁻¹*Z=
   Z*(Real.exp (2000000/(n:ℝ))+5*((n:ℝ)^6)⁻¹+((n:ℝ)^8)⁻¹):=by ring
 rw [HE] at HH
 exact HS.trans (HH.trans (la0 (x8u n (by exact_mod_cast hn)) HZ'.le))
end x6
namespace x6
open x3
open scoped BigOperators
open Finset Real
theorem x3u {k n:ℕ} (hk:4≤k) (hn:10^40≤n)
   (c:Fin k→x3.qC) (G:Finset (Fin k)) (i:Fin k) (hi:i∈G) :
   let M:=(k*n)^2+k*n
   let h:=2*Real.pi/(k:ℝ)
   let r:=h/10^8
   za c G h →
   (∃ a:Fin M,c i=(xs M a:x3.qC)) →
   (∑ b:Fin M,zt c G i n M r b)≤
     x2c n M (xk c G i)*Real.exp (300000000/(n:ℝ)):=by
 intro M h r hg haGrid
 obtain ⟨b0,Hb0⟩:=haGrid
 let S:=xk c G i
 let N:=(n:ℝ)-100
 let δ:=2*Real.pi/(M:ℝ)
 let a:=N*S/2
 let Z:=x2c n M S
 let Za:=Real.sqrt Real.pi/(Real.sqrt a*δ)
 have hnR:(10:ℝ)^40≤n:=by exact_mod_cast hn
 have hn1:1≤(n:ℝ):=by linarith
 have hN:0<N:=by dsimp [N];linarith
 have hM:0<M:=by dsimp [M];positivity
 have hh:0<h:=by dsimp [h];positivity
 have hπ:h≤Real.pi/2:=by
   have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
   dsimp [h]
   apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
   nlinarith only [la1 Hk Real.pi_pos.le]
 have hπ' : h/4<Real.pi:=by linarith [la6]
 have hr:0≤2*r:=by dsimp [r];positivity
 have hrπ:2*r<Real.pi:=by dsimp [r];linarith [la6]
 have Hc:=zc c G h hh hg i hi
 have HS:0<S:=(by positivity:0<1/(25*h^2)).trans_le Hc.1
 obtain ⟨ha,hδ,hZ,hNZ,hNZa,haH,hScl,hZa⟩:=x4u k n hk hn S Hc.1 Hc.2
 obtain ⟨L,hL,hL'⟩:=x9t δ (2*r) hδ hr
 have HL:δ*(L:ℝ)≤2*h/10^8:=by simpa [r,mul_div_assoc] using hL
 have H1:=x3j c G h N δ (n:ℝ) Za L i hi hh hπ' hN hδ hn1 hg HL ha rfl hNZa haH
 have H2:=x82 c G h N δ Z Za L i hi hh hπ' hN hδ hg HL ha rfl hZa (hn1.trans hNZ)
 have E1 (f:ℝ→ℝ):=x6b M hM b0 (2*r) L hr hrπ hL hL' f
 have E0:xz c G i 0=0:=by unfold xz x2.xo;simp
 have HE1:=E1 (fun t=>Real.exp (-N*xz c G i t))
 have HE2:=E1 (fun t=>Real.exp (-N*xz c G i t/4))
 rw [E0,mul_zero,Real.exp_zero] at HE1
 rw [E0,mul_zero,zero_div,Real.exp_zero] at HE2
 have HB1:=xe.xcj n Z Za hnR hZ hScl
 apply x5i c G i n M r hn hM HS
 · rw [Hb0,HE1]
   exact H1.trans HB1
 · rw [Hb0,HE2]
   exact H2
theorem x4h {k n:ℕ} [NeZero k] (hk:4≤k) (hn:10^40≤n) (hN:0<k*n)
   (j:x2r k n) (i:Fin k) :
   let M:=(k*n)^2+k*n
   (∑ b:Fin M,qz1 hN j i b)≤x1k k n M*Real.exp (300000000/(n:ℝ)):=by
 classical
 intro M
 let h:=2*Real.pi/(k:ℝ)
 let r:=h/10^8
 let c:=zh hN j
 let G:=zw hN j
 let Z:=x1k k n M
 have hM:0<M:=by dsimp [M];positivity
 have hZ:0<Z:=x1p k n M (by omega) (by omega) hM
 have hMr:0<(M:ℝ):=by exact_mod_cast hM
 by_cases H:za c G h ∧ i∈G
 · have HC:=zc c G h (by dsimp [h];positivity) H.1 i H.2
   have HS:0<xk c G i:=(by positivity:0<1/(25*h^2)).trans_le HC.1
   have HZ:=qzi n M (xk c G i) (by omega) hM HS
   have HB:=x3u hk hn c G i H.2 H.1 (x6g hN j i)
   change (∑ b:Fin M,zt c G i n M r b)≤x2c n M (xk c G i)*Real.exp (300000000/(n:ℝ)) at HB
   unfold qz1
   change (∑ b:Fin M,if za c G h ∧ i∈G then
     Z/x2c n M (xk c G i)*zt c G i n M r b else Z/M)≤_
   simp only [if_pos H,← mul_sum]
   have HH:=la0 HB (show 0≤Z/x2c n M (xk c G i) by positivity)
   apply HH.trans_eq
   field_simp [HZ.ne']<;> rfl
 · unfold qz1
   change (∑ b:Fin M,if za c G h ∧ i∈G then
     Z/x2c n M (xk c G i)*zt c G i n M r b else Z/M)≤_
   simp only [if_neg H,la9,la4,card_univ,lac]
   rw [show (M:ℝ)*(Z/M)=Z by field_simp [hMr.ne']]
   exact le_mul_of_one_le_right hZ.le (Real.one_le_exp (by positivity))
end x6
end
section
namespace x2
open scoped BigOperators
open Finset Real Set
theorem x3h {h d u:ℝ} (hh:0<h) (hπ:h/4<Real.pi)
   (hd:d∈Icc (h/3) (2*Real.pi-h/3)) (hu : |u|≤2*h/10^8) :
   |ell1 (d+u)-ell1 d-A d*u|≤8*A d/h*u^2:=by
 let R:=2*h/10^8
 let F:=fun t=>ell1 (d+t)-ell1 d-A d*t
 let F1:=fun t=>A (d+t)-A d
 let F2:=fun t=>A1 (d+t)
 let C:=8*A d/h
 have H0:(0:ℝ)∈Icc (-R) R:=by dsimp [R];constructor<;> linarith
 have Hv (t:ℝ) (ht:t∈Icc (-R) R):d+t∈Icc (h/4) (2*Real.pi-h/4):=by
   dsimp [R] at ht
   exact ⟨by linarith [hd.1,ht.1],by linarith [hd.2,ht.2]⟩
 have Hv' (t:ℝ) (ht:t∈Icc (-R) R):d+t∈Ioo (0:ℝ) (2*Real.pi):=⟨by linarith [(Hv t ht).1],by linarith [(Hv t ht).2]⟩
 have H1 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F (F1 t) t:=by
   exact ((zx (Hv' t ht)).sub ((hasDerivAt_id t).const_mul (A d))).congr_deriv (by ring)
 have H2 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F1 (F2 t) t:=by
   have H:=((xd9 (Hv' t ht)).comp t ((hasDerivAt_id t).const_add d)).sub_const (A d)
   convert H using 1<;> first | rfl | simp [F1,F2,Function.comp_def,add_comm,id_eq]
 have Hb (t:ℝ) (ht:t∈Icc (-R) R) : |F2 t|≤2*C:=by
   have Hd:=qzj hh hπ hd (show |t|≤2*h/10^8 from abs_le.mpr ht)
   have Hs:h/4≤ short (d+t):=le_min (Hv t ht).1 (by linarith [(Hv t ht).2])
   have H:=(x65 hh (Hv' t ht) Hs).2.1
   dsimp [F2,C]
   calc
     _≤ (8/h)*A (d+t):=H
     _≤ (8/h)*(2*A d):=la0 Hd.2 (by positivity)
     _=_:=by ring
 have Hup:=x2n (fun t=>C*t^2-F t) (fun t=>2*C*t-F1 t)
     (fun t=>2*C-F2 t) (-R) R H0
     (fun t ht=>((((hasDerivAt_id t).pow 2).const_mul C).sub (H1 t ht)).congr_deriv (by simp only [id_eq];ring))
     (fun t ht=>(((hasDerivAt_id t).const_mul (2*C)).sub (H2 t ht)).congr_deriv (by ring))
     (fun t ht=>sub_nonneg.mpr ((le_abs_self _).trans (Hb t ht))) (by simp [F]) (by simp [F1])
 have Hdown:=x2n (fun t=>C*t^2+F t) (fun t=>2*C*t+F1 t)
     (fun t=>2*C+F2 t) (-R) R H0
     (fun t ht=>((((hasDerivAt_id t).pow 2).const_mul C).add (H1 t ht)).congr_deriv (by simp only [id_eq];ring))
     (fun t ht=>(((hasDerivAt_id t).const_mul (2*C)).add (H2 t ht)).congr_deriv (by ring))
     (fun t ht=>by linarith only [(neg_le_abs (F2 t)).trans (Hb t ht)]) (by simp [F]) (by simp [F1])
 have Hup':=Hup u (abs_le.mp hu)
 have Hdown':=Hdown u (abs_le.mp hu)
 dsimp [F,C] at Hup' Hdown'
 exact abs_le.mpr ⟨by linarith only [Hdown'],by linarith only [Hup']⟩
theorem x5u {h d u e:ℝ} (hh:0<h) (hπ:h/4<Real.pi)
   (hd:d∈Icc (h/3) (2*Real.pi-h/3)) (hu : |u|≤2*h/10^8)
   (he : |u+e|≤2*h/10^8) :
   xo d (u+e)≤xo d u+(ell1 (d+u)-ell1 d)*e+A d*e^2:=by
 let R:=2*h/10^8
 let F:=fun t=>A d*t^2-xo d t
 let F1:=fun t=>2*A d*t-(ell1 (d+t)-ell1 d)
 let F2:=fun t=>2*A d-A (d+t)
 have Hv t (ht:t∈Icc (-R) R):d+t∈Ioo (0:ℝ) (2*Real.pi):=by
   dsimp [R] at ht
   exact ⟨by linarith [hd.1,ht.1],by linarith [hd.2,ht.2]⟩
 have H1 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F (F1 t) t:=
   ((((hasDerivAt_id t).pow 2).const_mul (A d)).sub (qza (Hv t ht))).congr_deriv (by dsimp [F1,id];ring)
 have H2 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F1 (F2 t) t:=
   (((hasDerivAt_id t).const_mul (2*A d)).sub (zx (Hv t ht))).congr_deriv (by ring)
 have Hp (t:ℝ) (ht:t∈Icc (-R) R):0≤F2 t:=sub_nonneg.mpr (qzj hh hπ hd (show |t|≤2*h/10^8 from abs_le.mpr ht)).2
 have HF:=x3d F F1 F2 (-R) R H1 H2 Hp
 have H:=x15 HF (show u∈Icc (-R) R from abs_le.mp hu)
   (show u+e∈Icc (-R) R from abs_le.mp he) (H1 u (abs_le.mp hu))
 dsimp [F,F1] at H
 nlinarith only [H]
theorem x4d {h d d' u n:ℝ} (hh:0<h) (hπ:h/4<Real.pi)
   (hn:(10:ℝ)^40≤n) (hd:d∈Icc (h/3) (2*Real.pi-h/3))
   (hd' : d'∈Icc (h/3) (2*Real.pi-h/3)) (hdd : |d'-d|≤2*h/n)
   (hu : |u|≤2*h/10^8) :
   xo d' u≤(1+32/n)*xo d u:=by
 let R:=2*h/10^8
 let B:=1+32/n
 let F:=fun t=>B*xo d t-xo d' t
 let F1:=fun t=>B*(ell1 (d+t)-ell1 d)-(ell1 (d'+t)-ell1 d')
 let F2:=fun t=>B*A (d+t)-A (d'+t)
 have hn0:0<n:=by linarith
 have hB:0<B:=by dsimp [B];positivity
 have h0:(0:ℝ)∈Icc (-R) R:=by dsimp [R];constructor<;> linarith
 have Hv (d:ℝ) (hd:d∈Icc (h/3) (2*Real.pi-h/3)) (t:ℝ) (ht:t∈Icc (-R) R) :
     d+t∈Icc (h/4) (2*Real.pi-h/4):=by
   dsimp [R] at ht
   exact ⟨by linarith [hd.1,ht.1],by linarith [hd.2,ht.2]⟩
 have Hv' (d:ℝ) (hd:d∈Icc (h/3) (2*Real.pi-h/3)) (t:ℝ) (ht:t∈Icc (-R) R):d+t∈Ioo (0:ℝ) (2*Real.pi):=⟨by linarith [(Hv d hd t ht).1],by linarith [(Hv d hd t ht).2]⟩
 have Hlog:16/n≤Real.log B:=by
   have H:=Real.one_sub_inv_le_log_of_pos hB
   have E:1-B⁻¹=32/(n+32):=by dsimp [B];field_simp [hn0.ne']<;> ring
   rw [E] at H
   exact ((div_le_div_iff₀ hn0 (show 0<n+32 by positivity)).mpr (by linarith only [hn])).trans H
 have H1 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F (F1 t) t:=
   (((qza (Hv' d hd t ht)).const_mul B).sub (qza (Hv' d' hd' t ht))).congr_deriv (by rfl)
 have H2 (t:ℝ) (ht:t∈Icc (-R) R):HasDerivAt F1 (F2 t) t:=
   (((zx (Hv' d hd t ht)).const_mul B).sub (zx (Hv' d' hd' t ht))).congr_deriv (by rfl)
 have HP (t:ℝ) (ht:t∈Icc (-R) R):0≤F2 t:=by
   apply sub_nonneg.mpr
   apply x1c hh hπ (Hv d' hd' t ht) (Hv d hd t ht) hB
   rw [show d'+t-(d+t)=d'-d by ring]
   have H:=la0 hdd (show 0≤8/h by positivity)
   rw [show 8/h*(2*h/n)=16/n by field_simp [hh.ne',hn0.ne']<;> ring] at H
   exact H.trans Hlog
 have HB:=x2n F F1 F2 (-R) R h0 H1 H2 HP (by simp [F,xo]) (by simp [F1]) u (abs_le.mp hu)
 exact sub_nonneg.mp HB
end x2
namespace x2
open scoped BigOperators
open Finset Real Set
theorem x3b {I:Type*} (s:Finset I) (u:I→ℝ)
   (h d d' e n:ℝ) (hh:0<h) (hπ:h/4<Real.pi) (hn:(10:ℝ)^40≤n)
   (hd:d∈Icc (h/3) (2*Real.pi-h/3)) (hd' : d'∈Icc (h/3) (2*Real.pi-h/3))
   (hdd : |d'-d|≤2*h/n) (he : |e|≤h/n)
   (hu : ∀ a∈s,|u a|≤h/10^8) (hm : ∑ a∈s,u a=0) :
   (∑ a∈s,xo d' (u a+e))≤
     (1+100/n)*(∑ a∈s,xo d (u a))+2*(s.card:ℝ)*A d'*e^2:=by
 let R:=2*h/10^8
 let J:=fun a=>xo d' (u a)
 let J1:=fun a=>ell1 (d'+u a)-ell1 d'
 let A0:=A d'
 have hn0:0<n:=by linarith
 have Htiny:h/n≤h/10^8:=by
   exact div_le_div_of_nonneg_left hh.le (by norm_num) (by linarith only [hn])
 have HU (a:I) (ha:a∈s) : |u a|≤R:=by dsimp [R];linarith only [hu a ha,hh]
 have HE (a:I) (ha:a∈s) : |u a+e|≤R:=by
   have H:=abs_add_le (u a) e
   dsimp [R]
   linarith only [H,hu a ha,he,Htiny]
 have H1 (a:I) (ha:a∈s) :
     xo d' (u a+e)≤J a+J1 a*e+A0*e^2:=
   x5u hh hπ hd' (HU a ha) (HE a ha)
 have Hbound (a:I) (ha:a∈s) : |J1 a-A0*u a|≤(32/h)*J a:=by
   have HA:=x3h hh hπ hd' (HU a ha)
   have HB:=(qz4 hh hπ hd' (HU a ha)).1
   dsimp [J,J1,A0]
   apply HA.trans
   have H:=la0 HB (show 0≤32/h by positivity)
   have E:32/h*(A d'*(u a)^2/4)=8*A d'/h*(u a)^2:=by ring
   rw [E] at H
   exact H
 have HS : |∑ a∈s,J1 a|≤(32/h)*(∑ a∈s,J a):=by
   have E:(∑ a∈s,(J1 a-A0*u a))=(∑ a∈s,J1 a):=by
     rw [lad,← mul_sum,hm,mul_zero,sub_zero]
   rw [← E]
   calc
     _≤ ∑ a∈s,|J1 a-A0*u a|:=abs_sum_le_sum_abs _ _
     _≤ ∑ a∈s,(32/h)*J a:=la3 Hbound
     _=_:=by rw [← mul_sum]
 have HJ0:0≤∑ a∈s,J a:=by
   apply sum_nonneg
   intro a ha
   have H:=(qz4 hh hπ hd' (HU a ha)).1
   have HA:0<A d':=z7 _ ⟨by linarith [hd'.1],by linarith [hd'.2]⟩
   exact (by positivity:0≤A d'*(u a)^2/4).trans H
 have Hlin:(∑ a∈s,J1 a)*e≤32/n*(∑ a∈s,J a):=by
   have H:=le_abs_self ((∑ a∈s,J1 a)*e)
   rw [abs_mul] at H
   have H':=mul_le_mul HS he (abs_nonneg _) (by positivity:0≤(32/h)*(∑ a∈s,J a))
   have E:32/h*(∑ a∈s,J a)*(h/n)=32/n*(∑ a∈s,J a):=by field_simp [hh.ne',hn0.ne']<;> ring
   exact H.trans (H'.trans_eq E)
 have Hsum:=la3 H1
 simp only [la5,← sum_mul,la9,la4] at Hsum
 have Hcomp:(∑ a∈s,J a)≤(1+32/n)*(∑ a∈s,xo d (u a)):=by
   rw [mul_sum]
   exact la3 fun a ha=>x4d hh hπ hn hd hd' hdd (HU a ha)
 have Hj0:0≤∑ a∈s,xo d (u a):=by
   apply sum_nonneg
   intro a ha
   have HA:0<A d:=z7 _ ⟨by linarith [hd.1],by linarith [hd.2]⟩
   exact (by positivity:0≤A d*(u a)^2/4).trans (qz4 hh hπ hd (HU a ha)).1
 have Hcoef:(1+32/n)^2≤1+100/n:=by
   have Hn:1024≤36*n:=by linarith only [hn]
   field_simp [hn0.ne']
   nlinarith only [Hn]
 have Hcomp':=la0 Hcomp (show 0≤1+32/n by positivity)
 have Hcoef':=la1 Hcoef Hj0
 have HA0:0≤A0:=by unfold A0;exact (z7 _ ⟨by linarith [hd'.1],by linarith [hd'.2]⟩).le
 have Hcost:0≤(s.card:ℝ)*A0*e^2:=by positivity
 nlinarith only [Hsum,Hlin,Hcomp',Hcoef',Hcost]
end x2
end
section
namespace x3
open Real Set
theorem x8q {h n:ℝ} (hh:0<h) (hn:(10:ℝ)^40≤n)
   (c d c' d' : qC) (e f:ℝ)
   (hC:c=c'+(e:qC)) (hD:d=d'+(f:qC))
   (he : |e|≤h/n) (hf : |f|≤h/n) (hsep:h/2<‖c-d‖) :
   let t:=xj (c-d)
   let t':=xj (c'-d')
   t∈Icc (h/3) (2*Real.pi-h/3) ∧ t'∈Icc (h/3) (2*Real.pi-h/3) ∧
     |t'-t|≤2*h/n:=by
 intro t t'
 have hn0:0<n:=by linarith
 have Htiny:2*h/n≤h/6:=by
   apply (div_le_iff₀ hn0).mpr
   have H:=la1 (show (12:ℝ)≤n by linarith) hh.le
   linarith only [H]
 have Ht:=xr (c-d)
 have Hdist:=zj c d t ⟨Ht.1,Ht.2.le⟩ (xw _)
 have Hsep:=hsep
 rw [Hdist] at Hsep
 have H1:h/2<t:=lt_of_lt_of_le Hsep (min_le_left _ _)
 have H2:h/2<2*Real.pi-t:=lt_of_lt_of_le Hsep (min_le_right _ _)
 have Hdiff : |f-e|≤2*h/n:=by
   have H:=abs_sub_le f 0 e
   simp only [sub_zero,zero_sub,abs_neg] at H
   rw [show 2*h/n=h/n+h/n by ring]
   exact H.trans (add_le_add hf he)
 have H3:t+(f-e)∈Icc (h/3) (2*Real.pi-h/3):=by
   have H:=abs_le.mp Hdiff
   exact ⟨by linarith only [H.1,Htiny,H1],by linarith only [H.2,Htiny,H2]⟩
 have E:c'-d'=((t+(f-e):ℝ):qC):=by
   rw [AddCircle.coe_add,AddCircle.coe_sub,xw,hC,hD]
   abel
 have ET:t'=t+(f-e):=by
   unfold t'
   rw [E,x2q _ ⟨by linarith [H3.1],by linarith [H3.2]⟩]
 refine ⟨⟨by linarith only [H1,hh],by linarith only [H2,hh]⟩,by rwa [ET],?_⟩
 rw [ET,show t+(f-e)-t=f-e by ring]
 exact Hdiff
theorem x2z {h n:ℝ} (hh:0<h) (hπ:h≤Real.pi/2)
   (hn:(10:ℝ)^40≤n) (z c c' : qC) (e:ℝ)
   (HC:c=c'+(e:qC)) (he : |e|≤h/n)
   (hu : |xp (z-c)|≤h/10^8) :
   let u:=xp (z-c)
   xp (z-c')=u+e ∧ |u+e|≤2*h/10^8:=by
 intro u
 have hn0:0<n:=by linarith
 have Htiny:h/n≤h/10^8:=div_le_div_of_nonneg_left hh.le (by norm_num) (by linarith)
 have H : |u+e|≤2*h/10^8:=by
   have H:=abs_add_le u e
   exact H.trans (by linarith only [hu,he,Htiny])
 have Hπ' : |u+e|<Real.pi:=by linarith only [H,hπ,la6]
 have E:z-c'=((u+e:ℝ):qC):=by
   rw [AddCircle.coe_add,x14,HC]
   abel
 exact ⟨by rw [E,x2e _ ⟨(abs_lt.mp Hπ').1.le,(abs_lt.mp Hπ').2⟩],H⟩
end x3
namespace x6
open x3 x2
open scoped BigOperators
open Finset Real
noncomputable def qz6 {k n:ℕ} (z:Fin k→Fin n→x3.qC) (c d:Fin k→x3.qC) (G:Finset (Fin k)) (r:ℝ):ℝ:=
 ∑ i∈G,∑ j∈G.erase i,z2 (z j) (c j) r*
   (∑ a∈xq (z i) (c i) r,xo (xj (d i-d j)) (xp (z i a-d i)))
theorem x5d {k n:ℕ} [NeZero k] [NeZero n] (hk:4≤k) (hn:10^40≤n)
   (z:Fin k→Fin n→x3.qC) (c d:Fin k→x3.qC) (G:Finset (Fin k)) :
   let h:=2*Real.pi/(k:ℝ)
   let r:=h/10^8
   (∀ i,∑ a∈xq (z i) (c i) r,xp (z i a-c i)=0) →
   (∀ i∈G,∀ j∈G,i≠j→h/2<‖c i-c j‖) →
   (∀ i∈G,∃ e:ℝ,|e|≤h/(n:ℝ) ∧ c i=d i+(e:x3.qC)) →
   (∀ i∈G,∀ j∈G,i≠j→h/3≤‖d i-d j‖) →
   ((n:ℝ)-100)*qz6 z c d G r≤(n:ℝ)^2*qzk z c r G+240*(k:ℝ):=by
 classical
 intro h r hm hsep hshift hsep'
 have hnR:(10:ℝ)^40≤n:=by exact_mod_cast hn
 have hn0:0<(n:ℝ):=by linarith
 have hn' : 0<(n:ℝ)-100:=by linarith
 have hh:0<h:=by dsimp [h];positivity
 have hπ:h≤Real.pi/2:=by
   have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
   dsimp [h]
   apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
   nlinarith only [la1 Hk Real.pi_pos.le]
 let C:=fun i=>xq (z i) (c i) r
 let p:=fun i=>z2 (z i) (c i) r
 have Hp (i:Fin k):0≤p i ∧ p i≤1:=by
   unfold p z2
   rw [lac]
   refine ⟨by positivity,?_⟩
   exact (div_le_one hn0).mpr (by exact_mod_cast (show (C i).card≤n by simpa using card_le_univ (C i)))
 have Hp' (i:Fin k):(n:ℝ)*p i=(C i).card:=by
   unfold p z2 C
   rw [lac]
   field_simp [hn0.ne']
 let old:=fun i j=>∑ a∈C i,xo (xj (c i-c j)) (zo (z i) (c i) r a)
 let new:=fun i j=>∑ a∈C i,xo (xj (d i-d j)) (xp (z i a-d i))
 have H (i:Fin k) (hi:i∈G) (j:Fin k) (hj:j∈G.erase i) :
     ((n:ℝ)-100)*p j*new i j≤(C j).card*old i j+2*h^2*A (xj (d i-d j)):=by
   have hj':=(mem_erase.mp hj).2
   have hij:=Ne.symm (mem_erase.mp hj).1
   obtain ⟨e,he,HE⟩:=hshift i hi
   obtain ⟨f,hf,HF⟩:=hshift j hj'
   obtain ⟨Harc,Harc',Hdd⟩:=x8q hh hnR (c i) (c j) (d i) (d j) e f HE HF he hf (hsep i hi j hj' hij)
   let t:=xj (c i-c j)
   let t':=xj (d i-d j)
   let u:=fun a=>zo (z i) (c i) r a
   have Hu (a:Fin n) (ha:a∈C i) : |u a|≤h/10^8:=qze (z i) (c i) r (by dsimp [r];positivity) a
   have Hmean:(∑ a∈C i,u a)=0:=by
     have E:(∑ a∈C i,u a)=∑ a∈C i,xp (z i a-c i):=by
       exact la2 rfl fun a ha=>by change a∈xq (z i) (c i) r at ha;simp [u,zo,ha]
     rw [E]
     exact hm i
   have Hshift' (a:Fin n) (ha:a∈C i):xp (z i a-d i)=u a+e:=by
     have E:u a=xp (z i a-c i):=by change a∈xq (z i) (c i) r at ha;simp [u,zo,ha]
     rw [E]
     exact (x2z hh hπ hnR (z i a) (c i) (d i) e HE he (by rw [← E];exact Hu a ha)).1
   have Hround:=x3b (C i) u h t t' e n hh (by linarith [la6]) hnR Harc Harc' Hdd he Hu Hmean
   have Enew:new i j=∑ a∈C i,xo t' (u a+e):=la2 rfl fun a ha=>by rw [Hshift' a ha]
   rw [← Enew] at Hround
   change new i j≤(1+100/(n:ℝ))*old i j+2*((C i).card:ℝ)*A t'*e^2 at Hround
   have HA:0<A t':=z7 _ ⟨by linarith [Harc'.1],by linarith [Harc'.2]⟩
   have HOld:0≤old i j:=by
     apply sum_nonneg
     intro a ha
     exact (by have HP:=z7 t ⟨by linarith [Harc.1],by linarith [Harc.2]⟩;positivity:0≤A t*(u a)^2/4).trans
       (qz4 hh (by linarith [la6]) Harc (by linarith only [Hu a ha,hh])).1
   have HR0:=la0 Hround (mul_nonneg hn'.le (Hp j).1)
   have Hcoef:((n:ℝ)-100)*(1+100/(n:ℝ))≤n:=by
     have E:((n:ℝ)-100)*(1+100/(n:ℝ))=(n:ℝ)-10000/n:=by field_simp [hn0.ne'];ring
     rw [E]
     exact sub_le_self _ (by positivity)
   have Hcoef':=la1 Hcoef (mul_nonneg (Hp j).1 HOld)
   have Hsq:=pow_le_pow_left₀ (abs_nonneg _) he 2
   rw [sq_abs] at Hsq
   have Hcard:((C i).card:ℝ)≤n:=by exact_mod_cast (show (C i).card≤n by simpa using card_le_univ (C i))
   have HH:((n:ℝ)-100)*p j*((C i).card:ℝ)≤(n:ℝ)^2:=by
     have H1:=mul_le_mul (show (n:ℝ)-100≤n by linarith) (Hp j).2 (Hp j).1 hn0.le
     have H2:=mul_le_mul (by simpa using H1) Hcard (by positivity:0≤((C i).card:ℝ)) hn0.le
     simpa [pow_two] using H2
   have HC:=mul_le_mul HH Hsq (sq_nonneg e) (sq_nonneg (n:ℝ))
   have EE:(n:ℝ)^2*(h/(n:ℝ))^2=h^2:=by field_simp [hn0.ne']
   rw [EE] at HC
   have HC':=la1 HC (show 0≤2*A t' by positivity)
   have HPJ:=Hp' j
   have Er:((n:ℝ)-100)*p j*((1+100/(n:ℝ))*old i j+2*((C i).card:ℝ)*A t'*e^2)=
       (((n:ℝ)-100)*(1+100/(n:ℝ)))*(p j*old i j)+
       (((n:ℝ)-100)*p j*((C i).card:ℝ))*e^2*(2*A t'):=by ring
   rw [Er] at HR0
   have E1:(n:ℝ)*(p j*old i j)=(C j).card*old i j:=by rw [← HPJ];ring
   have E2:h^2*(2*A t')=2*h^2*A t':=by ring
   rw [E1] at Hcoef'
   rw [E2] at HC'
   exact HR0.trans (add_le_add Hcoef' HC')
 have HS:=la3 (s:=G) (fun i hi=>la3 (s:=G.erase i) (fun j hj=>H i hi j hj))
 simp_rw [mul_assoc ((n:ℝ)-100)] at HS
 simp only [← mul_sum,la5] at HS
 have Enew:(∑ i∈G,∑ j∈G.erase i,p j*new i j)=qz6 z c d G r:=rfl
 have Eold:(∑ i∈G,∑ j∈G.erase i,((C j).card:ℝ)*old i j)=(n:ℝ)^2*qzk z c r G:=by
   unfold qzk
   rw [lac]
   field_simp [hn0.ne']
   have Erow (i:Fin k) (hi:i∈G) :
       (∑ j:Fin k,zz z c r G i j)=∑ j∈G.erase i,((C j).card:ℝ)*old i j:=by
     unfold zz
     simp only [hi,true_and]
     rw [← sum_filter]
     have E:(univ:Finset (Fin k)).filter (fun j=>j∈G ∧ i≠j)=G.erase i:=by
       ext j;simp [and_comm,ne_comm]
     rw [E]
   have Ezero (i:Fin k) (hi:i∉G):(∑ j:Fin k,zz z c r G i j)=0:=by
     simp [zz,hi]
   have ES:=sum_subset (s₁:=G) (s₂:=univ) (f:=fun i=>∑ j:Fin k,zz z c r G i j)
     (subset_univ G) (fun i _ hi=>Ezero i hi)
   rw [← ES]
   exact la2 rfl fun i hi=>(Erow i hi).symm
 have HB (i:Fin k) (hi:i∈G) :
     (∑ j∈G.erase i,A (xj (d i-d j)))≤9*Real.pi^2/h^2:=
   x3y G d i hi h hh hsep'
 have HD:=la3 HB
 rw [la9,la4] at HD
 have Hcard:(G.card:ℝ)≤k:=by exact_mod_cast (show G.card≤k by simpa using card_le_univ G)
 have Hquad:=la0 HD (show 0≤2*h^2 by positivity)
 have Hquad' : 2*h^2*((G.card:ℝ)*(9*Real.pi^2/h^2))=18*Real.pi^2*G.card:=by field_simp [hh.ne'];ring
 rw [Hquad'] at Hquad
 have Hπ2:Real.pi^2≤10:=by nlinarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]
 have Hfinal:=mul_le_mul Hπ2 Hcard (by positivity:0≤(G.card:ℝ)) (by norm_num:(0:ℝ)≤10)
 rw [Enew,Eold] at HS
 linarith only [HS,Hquad,Hfinal,show 0≤(k:ℝ) by positivity]
end x6
end
section
open Finset
open scoped BigOperators
namespace xd
noncomputable def raw (L x:ℝ):ℝ:=max (Real.exp (-x)) (Real.exp (-(3*L/4)-x/4))
theorem xgd (L x t:ℝ) (ht:0≤ t) (ht' : t≤ 3/4) :
   Real.exp (-(1-t)*x)≤ Real.exp (L*t)* raw L x:=by
 by_cases h:x≤ L
 · have hh : -(1-t)*x≤ L*t+ -x:=by nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
   calc
     _≤ Real.exp (L*t+ -x):=Real.exp_le_exp.mpr hh
     _=Real.exp (L*t)* Real.exp (-x):=Real.exp_add ..
     _≤ _:=la0 (le_max_left _ _) (Real.exp_pos _).le
 · have hh : -(1-t)*x≤ L*t+ (-(3*L/4)-x/4):=by
     nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (le_of_not_ge h))]
   calc
     _≤ Real.exp (L*t+ (-(3*L/4)-x/4)):=Real.exp_le_exp.mpr hh
     _=Real.exp (L*t)* Real.exp (-(3*L/4)-x/4):=Real.exp_add ..
     _≤ _:=la0 (le_max_right _ _) (Real.exp_pos _).le
theorem xgm (L x:ℝ):0≤ raw L x:=
 (Real.exp_pos _).le.trans (le_max_left _ _)
theorem xgq {A:Type*} [Fintype A] (s:Finset A) (L:ℝ) (x:A → ℝ) :
   (∑ i ∈ s,raw L (x i))≤
     (∑ i ∈ s,Real.exp (-x i))+ Real.exp (-(3*L/4))* (∑ i ∈ s,Real.exp (-x i/4)):=by
 classical
 rw [Finset.mul_sum,← la5]
 apply la3
 intro i hi
 unfold raw
 rw [← Real.exp_add]
 rw [show -(3*L/4)-x i/4= -(3*L/4)+(-x i)/4 by ring]
 exact max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
   (le_add_of_nonneg_left (Real.exp_pos _).le)
theorem xgj {I:Type*} (s:Finset I) (p A J:I → ℝ) (u:ℝ)
   (hp : ∀ j ∈ s,1/2≤ p j ∧ p j≤ 1) (hA : ∀ j ∈ s,0≤ A j)
   (hJ : ∀ j ∈ s,A j*u^2/4≤ J j ∧ J j≤ A j*u^2)
   (Spos:0< ∑ j ∈ s,A j) :
   let S:=∑ j ∈ s,A j
   let τ:=min (1/2:ℝ) (4*(∑ j ∈ s,(1-p j)*A j)/S)
   0≤ τ ∧ τ≤ 1/2 ∧
     (1-τ)*(∑ j ∈ s,J j)≤ ∑ j ∈ s,p j*J j:=by
 dsimp only
 let S:=∑ j ∈ s,A j
 let T:=∑ j ∈ s,(1-p j)*A j
 let P:=∑ j ∈ s,J j
 let Q:=∑ j ∈ s,p j*J j
 have hs:0< S:=Spos
 have ht:0≤ T:=sum_nonneg fun j hj=> mul_nonneg (sub_nonneg.mpr (hp j hj).2) (hA j hj)
 have hj0 (j:I) (hj:j ∈ s):0≤ J j:=
   (div_nonneg (mul_nonneg (hA j hj) (sq_nonneg u)) (by norm_num)).trans (hJ j hj).1
 have hP:0≤ P:=sum_nonneg hj0
 have hhalf:(1/2:ℝ)*P≤ Q:=by
   dsimp [P,Q]
   rw [mul_sum]
   exact la3 fun j hj=> la1 (hp j hj).1 (hj0 j hj)
 have hPlow:S*u^2/4≤ P:=by
   dsimp [S,P]
   rw [sum_mul,sum_div]
   exact la3 fun j hj=> (hJ j hj).1
 have hmiss:P-Q≤ T*u^2:=by
   dsimp [P,Q,T]
   rw [← lad,sum_mul]
   apply la3
   intro j hj
   rw [show J j-p j*J j=(1-p j)*J j by ring]
   rw [mul_assoc]
   exact la0 (hJ j hj).2 (sub_nonneg.mpr (hp j hj).2)
 have hweighted:P-Q≤ (4*T/S)*P:=by
   apply hmiss.trans
   have hu:u^2≤ 4*P/S:=by
     apply (le_div_iff₀ hs).mpr
     nlinarith
   calc
     T*u^2≤ T*(4*P/S):=la0 hu ht
     _=4*T/S*P:=by ring
 change 0≤ min (1/2:ℝ) (4*T/S) ∧ min (1/2:ℝ) (4*T/S)≤ 1/2 ∧
   (1-min (1/2:ℝ) (4*T/S))*P≤ Q
 refine ⟨le_min (by norm_num) (div_nonneg (mul_nonneg (by norm_num) ht) hs.le),
   min_le_left _ _,?_⟩
 rcases le_total (1/2:ℝ) (4*T/S) with h | h
 · rw [min_eq_left h]
   nlinarith
 · rw [min_eq_right h]
   linarith
end xd
namespace x6
open x3 x2
open scoped BigOperators
open Finset Real
noncomputable def qzx {k:ℕ} (d:Fin k→x3.qC) (G:Finset (Fin k)) (p:Fin k→ℝ) (i:Fin k):ℝ:=
 min (1/2:ℝ) (4*(∑ j∈G.erase i,(1-p j)*A (xj (d i-d j)))/xk d G i)
theorem x18 {k:ℕ} (d:Fin k→x3.qC) (G:Finset (Fin k))
   (p:Fin k→ℝ) (h u:ℝ) (hh:0<h) (hπ:h/4<Real.pi) (hg:za d G h)
   (hp : ∀ j∈G,1/2≤p j ∧ p j≤1) (i:Fin k) (hi:i∈G) (hu : |u|≤2*h/10^8) :
   0≤ qzx d G p i ∧ qzx d G p i≤1/2 ∧
   (1-qzx d G p i)*xz d G i u≤
     ∑ j∈G.erase i,p j*xo (xj (d i-d j)) u:=by
 let t:=fun j=>xj (d i-d j)
 have H (j:Fin k) (hj:j∈G.erase i):=x19 d G h hg i hi j hj
 have Hpos (j:Fin k) (hj:j∈G.erase i):0≤A (t j):=
   (z7 _ ⟨by linarith [(H j hj).1],by linarith [(H j hj).2]⟩).le
 have HS:0<xk d G i:=
   (by positivity:0<1/(25*h^2)).trans_le (zc d G h hh hg i hi).1
 exact xd.xgj (G.erase i) p (fun j=>A (t j)) (fun j=>xo (t j) u) u
   (fun j hj=>hp j (mem_erase.mp hj).2) Hpos
   (fun j hj=>qz4 hh hπ (H j hj) hu) HS
theorem x5z {k:ℕ} (d:Fin k→x3.qC) (G:Finset (Fin k))
   (p:Fin k→ℝ) (h:ℝ) (hh:0<h) (hg:za d G h)
   (hp : ∀ j∈G,1/2≤p j ∧ p j≤1) :
   (∑ i∈G,qzx d G p i)≤12000*(∑ j∈G,(1-p j)):=by
 classical
 let T:=fun i=>∑ j∈G.erase i,(1-p j)*A (xj (d i-d j))
 have HT (i:Fin k) (hi:i∈G):0≤T i:=by
   apply sum_nonneg
   intro j hj
   have H:=x19 d G h hg i hi j hj
   exact mul_nonneg (sub_nonneg.mpr (hp j (mem_erase.mp hj).2).2)
     (z7 _ ⟨by linarith [H.1],by linarith [H.2]⟩).le
 have HB (i:Fin k) (hi:i∈G):qzx d G p i≤100*h^2*T i:=by
   have HS:=(zc d G h hh hg i hi).1
   have HSp:0<xk d G i:=(by positivity:0<1/(25*h^2)).trans_le HS
   have H:=one_div_le_one_div_of_le (by positivity:0<1/(25*h^2)) HS
   have H':=la0 H (mul_nonneg (by norm_num:(0:ℝ)≤4) (HT i hi))
   unfold qzx
   change min (1/2:ℝ) (4*T i/xk d G i)≤_
   apply (min_le_right _ _).trans
   convert H' using 1<;> field_simp [hh.ne',HSp.ne']<;> ring
 have HS:=la3 HB
 rw [← mul_sum] at HS
 let V:=fun i j=>if i=j then 0 else (1-p j)*A (xj (d i-d j))
 have E1 (i:Fin k) (hi:i∈G):T i=∑ j∈G,V i j:=by
   unfold T
   rw [← sum_erase_add (s:=G) (a:=i) (f:=V i) hi]
   simp only [V,if_pos,add_zero]
   exact la2 rfl fun j hj=>by rw [if_neg (Ne.symm (mem_erase.mp hj).1)]
 have E2 (j:Fin k) (hj:j∈G):(∑ i∈G,V i j)=(1-p j)*xk d G j:=by
   unfold xk
   rw [← sum_erase_add (s:=G) (a:=j) (f:=fun i=>V i j) hj]
   simp only [V,if_pos,add_zero,mul_sum]
   apply la2 rfl
   intro i hi
   have Hne:=(mem_erase.mp hi).1
   have HS:=hg.2.1 i (mem_erase.mp hi).2 j hj Hne
   rw [if_neg Hne,x27 _ _ ((by positivity:0<h/3).trans_le HS)]
 have E:(∑ i∈G,T i)=∑ j∈G,(1-p j)*xk d G j:=by
   rw [show (∑ i∈G,T i)=∑ i∈G,∑ j∈G,V i j from la2 rfl E1,sum_comm]
   exact la2 rfl E2
 rw [E] at HS
 have HsumBound:(∑ j∈G,(1-p j)*xk d G j)≤(9*Real.pi^2/h^2)*(∑ j∈G,(1-p j)):=by
   rw [mul_sum]
   apply la3
   intro j hj
   rw [mul_comm (1-p j)]
   exact la1 (zc d G h hh hg j hj).2 (sub_nonneg.mpr (hp j hj).2)
 have HH:=la0 HsumBound (show 0≤100*h^2 by positivity)
 have EE:100*h^2*(9*Real.pi^2/h^2*(∑ j∈G,(1-p j)))=900*Real.pi^2*(∑ j∈G,(1-p j)):=by field_simp [hh.ne']<;> ring
 rw [EE] at HH
 have Hπ2:Real.pi^2≤10:=by nlinarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]
 have Hsum0:0≤∑ j∈G,(1-p j):=sum_nonneg fun j hj=>sub_nonneg.mpr (hp j hj).2
 have Hfinal:=la1 Hπ2 Hsum0
 linarith only [HS,HH,Hfinal,Hsum0]
end x6
end
section
namespace x6
open x3
open scoped BigOperators
open Finset Real
theorem x1d (k n M:ℕ) (hk:4≤k) (hn:10^40≤n) (hw:10^44*k≤n^2)
   (hM:0<M) (S:ℝ) (hS:0<S) (hS' : S≤3*(k:ℝ)^2) :
   Real.log ((M:ℝ)/x2c n M S)≤4*Real.log n:=by
 let Z:=x2c n M S
 have K:(4:ℝ)≤k:=by exact_mod_cast hk
 have N:(10:ℝ)^40≤n:=by exact_mod_cast hn
 have N0:0<(n:ℝ):=by linarith
 have N1:1≤(n:ℝ):=by linarith
 have HM:0<(M:ℝ):=by exact_mod_cast hM
 have HZ:0<Z:=qzi n M S (by omega) hM hS
 have HK:(k:ℝ)≤(n:ℝ)^2:=by
   have H:(10:ℝ)^44*k≤(n:ℝ)^2:=by exact_mod_cast hw
   linarith only [H,K]
 have HS:S≤3*(n:ℝ)^4:=by
   have H:=pow_le_pow_left₀ (show 0≤(k:ℝ) by positivity) HK 2
   nlinarith only [H,hS']
 have HP:2*Real.pi*(n:ℝ)*S≤(n:ℝ)^8:=by
   have H1:=la1 Real.pi_lt_four.le (show 0≤2*(n:ℝ)*S by positivity)
   have H2:=la0 HS (show 0≤8*(n:ℝ) by positivity)
   have H3:24≤(n:ℝ)^3:=by
     have Hn:(24:ℝ)≤n:=by linarith
     have Hn3:=one_le_pow₀ (n:=2) N1
     nlinarith only [la1 Hn3 N0.le,Hn]
   have H4:=la1 H3 (show 0≤(n:ℝ)^5 by positivity)
   nlinarith only [H1,H2,H4]
 have E:((M:ℝ)/Z)^2=2*Real.pi*(n:ℝ)*S:=by
   unfold Z x2c
   rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
   field_simp [Real.pi_ne_zero,N0.ne',HM.ne',hS.ne']
 have HH:(M:ℝ)/Z≤(n:ℝ)^4:=by
   have H0:0≤(M:ℝ)/Z:=by positivity
   have H1:0≤(n:ℝ)^4:=by positivity
   by_contra H
   have H':=pow_lt_pow_left₀ (lt_of_not_ge H) H1 (by decide:2≠0)
   rw [E,← pow_mul] at H'
   exact (not_lt_of_ge HP) H'
 have H:=Real.log_le_log (div_pos HM HZ) HH
 rw [Real.log_pow] at H
 norm_num at H
 exact H
theorem x30 (k n M:ℕ) (hk:4≤k) (hn:10^40≤n)
   (hw:10^44*k≤n^2) (hM:0<M) :
   Real.log ((M:ℝ)/x1k k n M)≤4*Real.log n:=by
 let S:=((k:ℝ)^2-1)/12
 have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
 have HS:0<S:=by dsimp [S];nlinarith only [Hk,sq_nonneg ((k:ℝ)-4)]
 have HS' : S≤3*(k:ℝ)^2:=by dsimp [S];nlinarith only [sq_nonneg (k:ℝ)]
 have E:x1k k n M=x2c n M S:=by
   unfold x1k x2c
   have E0:(n:ℝ)*S=((n:ℝ)*((k:ℝ)^2-1))/12:=by dsimp [S];ring
   rw [E0,div_div_eq_mul_div]
   congr 1
   congr 1
   ring
 rw [E]
 exact x1d k n M hk hn hw hM S HS HS'
theorem x46 {k:ℕ} (d:Fin k→x3.qC) (G:Finset (Fin k)) (i:Fin k)
   (n M:ℕ) (r:ℝ) (b:Fin M) (hn:0<n) (hM:0<M) (HS:0<xk d G i) :
   0≤Real.log (zt d G i n M r b)+8*Real.log n+
     Real.log ((M:ℝ)/x2c n M (xk d G i)):=by
 let Z:=x2c n M (xk d G i)
 let L:=8*Real.log (n:ℝ)
 let γ:=zt d G i n M r b
 have Z0:0<Z:=qzi n M _ hn hM HS
 have HM:0<(M:ℝ):=by exact_mod_cast hM
 have Hfloor:Real.exp (-L)*Z/M≤γ:=by
   unfold γ zt
   dsimp [L,Z]
   apply le_add_of_nonneg_left
   split_ifs
   · exact (Real.exp_pos _).le.trans (le_max_left _ _)
   · exact le_rfl
 have HC:=Real.log_le_log (show 0<Real.exp (-L)*Z/M by positivity) Hfloor
 rw [Real.log_div (by positivity:Real.exp (-L)*Z≠0) HM.ne',
     Real.log_mul (Real.exp_pos _).ne' Z0.ne',Real.log_exp] at HC
 rw [Real.log_div HM.ne' Z0.ne']
 dsimp [L,γ,Z] at HC
 linarith only [HC]
theorem x4j {k:ℕ} (d:Fin k→x3.qC) (G:Finset (Fin k)) (i:Fin k)
   (n M:ℕ) (r τ:ℝ) (b:Fin M) (hn:100<n) (hM:0<M) (HS:0<xk d G i)
   (hτ:0≤τ) (hτ' : τ≤3/4)
   (hu : |xp ((xs M b:x3.qC)-d i)|≤2*r) :
   -((n:ℝ)-100)*(1-τ)*xz d G i (xp ((xs M b:x3.qC)-d i))≤
     Real.log (zt d G i n M r b)+8*Real.log n*τ:=by
 let u:=xp ((xs M b:x3.qC)-d i)
 let Z:=x2c n M (xk d G i)
 let L:=8*Real.log (n:ℝ)
 let x:=((n:ℝ)-100)*xz d G i u
 let γ:=zt d G i n M r b
 have H:=xd.xgd L x τ hτ hτ'
 have HE:xd.raw L x≤γ:=by
   unfold γ zt xd.raw
   change max (Real.exp (-x)) (Real.exp (-(3*L/4)-x/4))≤
     (if |u|≤2*r then max (Real.exp (-((n:ℝ)-100)*xz d G i u))
       (Real.exp (-3*L/4)*Real.exp (-((n:ℝ)-100)*xz d G i u/4)) else 0)+Real.exp (-L)*Z/M
   rw [if_pos hu,← Real.exp_add]
   have E1 : -((n:ℝ)-100)*xz d G i u= -x:=by dsimp [x];ring
   rw [E1]
   have E2 : -3*L/4+(-x)/4= -(3*L/4)-x/4:=by ring
   rw [E2]
   apply le_add_of_nonneg_right
   have HZ:=qzi n M _ (by omega) hM HS
   positivity
 have HH:=H.trans (la0 HE (Real.exp_pos _).le)
 have Hlog:=Real.log_le_log (Real.exp_pos _) HH
 have Hγ:0<γ:=x1y d G i n M r b (by omega) hM HS
 rw [Real.log_exp,Real.log_mul (Real.exp_pos _).ne' Hγ.ne',Real.log_exp] at Hlog
 dsimp [x,L,u,γ] at Hlog
 linarith only [Hlog]
end x6
namespace x6
open x3 x2
open scoped BigOperators
open Finset Real
theorem xa4 {k n:ℕ} [NeZero k] (hk:4≤k) (hn:10^40≤n) (hw:10^44*k≤n^2)
   (hN:0<k*n) (j:x2r k n) (c:Fin k→x3.qC) (G:Finset (Fin k)) :
   let M:=(k*n)^2+k*n
   let h:=2*Real.pi/(k:ℝ)
   let r:=h/10^8
   let d:=zh hN j
   let Z:=x1k k n M
   ∀ x:Fin k→Fin n→Fin M,
   let z:=fun i a=>(xs M (x i a):x3.qC)
   let p:=fun i=>z2 (z i) (c i) r
   zw hN j=G →
   za d G h →
   (∀ i∈G,1/2≤p i) →
   ∀ i∈G,(∀ a∈xq (z i) (c i) r,|xp (z i a-d i)|≤2*r) →
   let τ:=qzx d G p i
   let S:=xk d G i;
   -((n:ℝ)-100)*(∑ a∈xq (z i) (c i) r,∑ l∈G.erase i,p l*xo (xj (d i-d l)) (xp (z i a-d i)))≤
     (∑ a:Fin n,Real.log (qz1 hN j i (x i a)))+
     (n:ℝ)*Real.log (x2c n M S/Z)+
     (n:ℝ)*(8*Real.log n)*τ+
     12*(n:ℝ)*Real.log n*(1-p i):=by
 classical
 intro M h r d Z x z p HD HG hp i hi Hu τ S
 letI:NeZero n:=⟨by omega⟩
 let C:=xq (z i) (c i) r
 let N:=(n:ℝ)-100
 let L:=8*Real.log (n:ℝ)
 let Zi:=x2c n M S
 let u:=fun a=>xp (z i a-d i)
 let Y:=fun a=>∑ l∈G.erase i,p l*xo (xj (d i-d l)) (u a)
 have hnR:(10:ℝ)^40≤n:=by exact_mod_cast hn
 have hn0:0<(n:ℝ):=by linarith
 have hn' : 0<N:=by dsimp [N];linarith
 have hM:0<M:=by dsimp [M];positivity
 have hh:0<h:=by dsimp [h];positivity
 have hπ:h≤Real.pi/2:=by
   have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
   dsimp [h]
   apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
   nlinarith only [la1 Hk Real.pi_pos.le]
 have hπ' : h/4<Real.pi:=by linarith [la6]
 have HS:0<S:=(by positivity:0<1/(25*h^2)).trans_le (zc d G h hh HG i hi).1
 have HZ:0<Z:=x1p k n M (by omega) (by omega) hM
 have HZi:0<Zi:=qzi n M S (by omega) hM HS
 have Hp (l:Fin k) (hl:l∈G):1/2≤p l ∧ p l≤1:=⟨hp l hl,(x33 (z l) (c l) r).2⟩
 have HMτ:0≤τ ∧ τ≤1/2:=by
   have H:=x18 d G p h 0 hh hπ' HG Hp i hi (by simp;positivity)
   exact ⟨H.1,H.2.1⟩
 have HL:0≤L:=by dsimp [L];exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
 have HSbound:S≤3*(k:ℝ)^2:=by
   have H:=(zc d G h hh HG i hi).2
   have E:9*Real.pi^2/h^2=(9:ℝ)/4*(k:ℝ)^2:=by dsimp [h];field_simp [Real.pi_ne_zero,show (k:ℝ)≠0 by positivity];ring
   rw [E] at H
   nlinarith only [H,sq_nonneg (k:ℝ)]
 have HlogZ:=x1d k n M hk hn hw hM S HS HSbound
 have Hfactor (a:Fin n):Real.log (zt d G i n M r (x i a))=
   Real.log (qz1 hN j i (x i a))+Real.log (Zi/Z):=by
   unfold qz1
   change Real.log (zt d G i n M r (x i a))=
     Real.log (if za d (zw hN j) h ∧ i∈zw hN j then
       Z/x2c n M (xk d (zw hN j) i)*zt d (zw hN j) i n M r (x i a)
       else Z/M)+Real.log (Zi/Z)
   rw [HD,if_pos ⟨HG,hi⟩,Real.log_mul (div_pos HZ HZi).ne'
     (x1y d G i n M r (x i a) (by omega) hM HS).ne',
     Real.log_div HZ.ne' HZi.ne',Real.log_div HZi.ne' HZ.ne']
   linarith
 have Hrow (a:Fin n) :
     (if a∈C then -N*Y a else 0)≤Real.log (qz1 hN j i (x i a))+
       Real.log (Zi/Z)+L*τ+(if a∈C then 0 else 12*Real.log n):=by
   by_cases ha:a∈C
   · have hU : |u a|≤2*h/10^8:=by simpa [r,mul_div_assoc] using Hu a ha
     have HW:=(x18 d G p h (u a) hh hπ' HG Hp i hi hU).2.2
     have HB:=x4j d G i n M r τ (x i a) (by omega) hM HS HMτ.1 (HMτ.2.trans (by norm_num)) (Hu a ha)
     rw [Hfactor a] at HB
     change (1-τ)*xz d G i (u a)≤Y a at HW
     have HH:=la0 HW hn'.le
     simp only [if_pos ha,add_zero]
     dsimp [L,N] at HH ⊢
     linarith only [HH,HB]
   · have Hfloor:=x46 d G i n M r (x i a) (by omega) hM HS
     rw [Hfactor a] at Hfloor
     change Real.log ((M:ℝ)/Zi)≤4*Real.log n at HlogZ
     have Hτ:0≤L*τ:=mul_nonneg HL HMτ.1
     simp only [if_neg ha]
     linarith only [Hfloor,HlogZ,Hτ]
 have HB:=la3 (s:=univ) (fun a _=>Hrow a)
 simp only [la5,← sum_filter,← mul_sum,la9,la4,card_univ,lac] at HB
 have Hcount:((univ.filter fun a:Fin n=>a∉C).card:ℝ)=(n:ℝ)*(1-p i):=by
   have HE:(univ.filter fun a:Fin n=>a∉C)=univ\C:=by ext a;simp
   rw [HE,card_sdiff,inter_univ,card_univ,lac,Nat.cast_sub (by simpa using card_le_univ C)]
   unfold p z2
   rw [lac]
   change (n:ℝ)-C.card=(n:ℝ)*(1-(C.card:ℝ)/n)
   field_simp [hn0.ne']
 have Hcount' : (∑ a:Fin n,if a∈C then 0 else 12*Real.log n)=(n:ℝ)*(1-p i)*(12*Real.log n):=by
   rw [show (∑ a:Fin n,if a∈C then 0 else 12*Real.log n)=
       ∑ a:Fin n,if a∉C then 12*Real.log n else 0 by apply la2 rfl;intro a _;split_ifs<;> simp_all,
     ← sum_filter,la9,la4,Hcount]
 rw [Hcount'] at HB
 have HE:(univ.filter fun a:Fin n=>a∈C)=C:=by ext a;simp
 rw [HE] at HB
 dsimp [N,L,Y,u,Zi] at HB ⊢
 linarith only [HB]
end x6
end
section
namespace x6
open x3 x2
open scoped BigOperators
open Finset Real
theorem x4g {k n:ℕ} [NeZero k] [NeZero n] (hk:4≤k) (hn:10^40≤n)
   (hw:10^44*k≤n^2) (hN:0<k*n) (j:x2r k n) (c:Fin k→x3.qC) (G:Finset (Fin k)) :
   let M:=(k*n)^2+k*n
   let h:=2*Real.pi/(k:ℝ)
   let r:=h/10^8
   let d:=zh hN j
   let Z:=x1k k n M
   ∀ x:Fin k→Fin n→Fin M,
   let z:=fun i a=>(xs M (x i a):x3.qC)
   let p:=fun i=>z2 (z i) (c i) r
   ∀ D0:ℝ,0≤D0 →
     (∑ i:Fin k,(1-p i))≤3*10^25*D0 →
     ((k:ℝ)-(G.card:ℝ))≤4*10^26*D0 →
     (G.Nonempty→zw hN j=G ∧ za d G h) →
     (¬G.Nonempty→¬za d (zw hN j) h) →
     (∀ i∈G,1/2≤p i) →
     (∀ i∈G,∀ a∈xq (z i) (c i) r,|xp (z i a-d i)|≤2*r) →
     -((n:ℝ)-100)*qz6 z c d G r≤
       (∑ i:Fin k,∑ a:Fin n,Real.log (qz1 hN j i (x i a)))+
       3*10^30*(n:ℝ)*Real.log n*D0+8*10^26*(n:ℝ)*D0:=by
 classical
 intro M h r d Z x z p D0 HD0 Hout Hbad Hgood Hempty hp Hu
 let N:=(n:ℝ)-100
 let L:=8*Real.log (n:ℝ)
 let C:=fun i=>xq (z i) (c i) r
 let τ:=qzx d G p
 let Q:=fun i=>Real.log (x2c n M (xk d G i)/Z)
 let F:=fun i=>∑ a:Fin n,Real.log (qz1 hN j i (x i a))
 let E:=fun i=>∑ a∈C i,∑ l∈G.erase i,p l*xo (xj (d i-d l)) (xp (z i a-d i))
 have hnR:(10:ℝ)^40≤n:=by exact_mod_cast hn
 have hn0:0<(n:ℝ):=by linarith
 have hln:0≤Real.log (n:ℝ):=Real.log_nonneg (by linarith)
 have hM:0<M:=by dsimp [M];positivity
 have hh:0<h:=by dsimp [h];positivity
 have HZ:0<Z:=x1p k n M (by omega) (by omega) hM
 have Hp (i:Fin k):0≤p i ∧ p i≤1:=x33 (z i) (c i) r
 have Hout' : (∑ i∈G,(1-p i))≤3*10^25*D0:=
   (sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun i _ _=>sub_nonneg.mpr (Hp i).2)).trans Hout
 have HG (i:Fin k) (hi:i∈G) :
     -N*E i≤F i+(n:ℝ)*Q i+(n:ℝ)*L*τ i+12*(n:ℝ)*Real.log n*(1-p i):=by
   obtain ⟨Hgd,Hgeo⟩:=Hgood ⟨i,hi⟩
   exact xa4 hk hn hw hN j c G x Hgd Hgeo hp i hi (Hu i hi)
 have HB (i:Fin k) (hi:i∈univ\G):0≤F i+4*(n:ℝ)*Real.log n:=by
   have Hni:i∉G:=(mem_sdiff.mp hi).2
   have HE : ¬(za d (zw hN j) h ∧ i∈zw hN j):=by
     intro H
     by_cases HG0:G.Nonempty
     · exact Hni (by rw [← (Hgood HG0).1];exact H.2)
     · exact Hempty HG0 H.1
   have HF (a:Fin n):qz1 hN j i (x i a)=Z/M:=by unfold qz1;exact if_neg HE
   have HS:=x30 k n M hk hn hw hM
   rw [Real.log_div (by positivity:(M:ℝ)≠0) HZ.ne'] at HS
   have Hf:0≤Real.log (Z/M)+4*Real.log n:=by
     rw [Real.log_div HZ.ne' (by positivity:(M:ℝ)≠0)]
     linarith only [HS]
   unfold F
   simp_rw [HF,la9,la4,card_univ,lac]
   nlinarith only [mul_nonneg hn0.le Hf]
 have HQ:(∑ i∈G,Q i)≤2*((k:ℝ)-G.card):=by
   by_cases H:G.Nonempty
   · exact x60 hk n M (by omega) hM d G h hh (Hgood H).2
   · rw [not_nonempty_iff_eq_empty.mp H]
     simp
 have HT:(∑ i∈G,τ i)≤12000*(∑ i∈G,(1-p i)):=by
   by_cases H:G.Nonempty
   · exact x5z d G p h hh (Hgood H).2 (fun i hi=>⟨hp i hi,(Hp i).2⟩)
   · rw [not_nonempty_iff_eq_empty.mp H]
     simp
 have Henergy:(∑ i∈G,E i)=qz6 z c d G r:=by
   unfold E qz6
   apply la2 rfl
   intro i hi
   rw [sum_comm]
   apply la2 rfl
   intro l hl
   rw [mul_sum]
 have HgoodSum:=la3 HG
 simp only [← mul_sum,la5] at HgoodSum
 rw [Henergy] at HgoodSum
 have HbadSum:=la3 HB
 simp only [sum_const_zero,la5,la9,la4] at HbadSum
 have Hc:((univ\G).card:ℝ)=(k:ℝ)-G.card:=by
   rw [card_sdiff,inter_univ,card_univ,lac,Nat.cast_sub (by simpa using card_le_univ G)]
 rw [Hc] at HbadSum
 have Hunion:(∑ i∈G,F i)+(∑ i∈univ\G,F i)=∑ i:Fin k,F i:=by
   have Hdis:Disjoint G (univ\G):=Finset.disjoint_left.mpr (fun i hi hj=>(mem_sdiff.mp hj).2 hi)
   rw [← sum_union Hdis,union_sdiff_of_subset (subset_univ G)]
 have HQ':=la0 HQ hn0.le
 have HT':=la0 HT (show 0≤(n:ℝ)*L by positivity)
 have Ho:=la0 Hout' (show 0≤(n:ℝ)*Real.log n by positivity)
 have Hb:=la0 Hbad (show 0≤(n:ℝ)*Real.log n by positivity)
 have Hb':=la0 Hbad hn0.le
 have Hd0:0≤(n:ℝ)*Real.log n*D0:=by positivity
 dsimp [N,L] at HgoodSum HT' ⊢
 change -((n:ℝ)-100)*qz6 z c d G r≤(∑ i:Fin k,F i)+_+_
 nlinarith only [HgoodSum,HbadSum,Hunion,HQ',HT',Ho,Hb,Hb',Hd0]
end x6
namespace x6
open Finset
open scoped BigOperators
theorem xdc (k n:ℕ) (he:Even n) :
   Real.log ((k:ℝ)^(k*n^2/2))=(n:ℝ)^2*((k:ℝ)/2*Real.log k):=by
 rw [Real.log_pow]
 have hdiv:2∣k*n^2:=by
   obtain ⟨m,hm⟩:=he
   use k*m*n
   rw [pow_two]
   nth_rewrite 1 [hm]
   ring
 rw [Nat.cast_div hdiv (by norm_num:(2:ℝ)≠0)]
 push_cast
 ring
theorem xbs {I J:Type*} [Fintype I] [Fintype J]
   (k n:ℕ) (he:Even n) (hk:0<k) (W D0:ℝ) (hW:0<W)
   (hD0:1/10^27≤D0) (v:I→ℝ) (hv : ∀ i,0<v i) (mag:J→ℕ)
   (hgap:(1/(2*10^38):ℝ)*(∑ j:J,(mag j:ℝ))≤(n:ℝ)^2*D0/1000)
   (hlog:Real.log W≤(n:ℝ)^2*((k:ℝ)/2*Real.log k)+240*(k:ℝ)-
       98/100*(n:ℝ)^2*D0+∑ i,Real.log (v i)) :
   W≤(k:ℝ)^(k*n^2/2)*Real.exp (1000*(k:ℝ)-3*(n:ℝ)^2/10^33)*
     (∏ j:J,Real.exp (-(1/(2*10^38):ℝ))^mag j)*(∏ i,v i):=by
 classical
 let B:ℝ:=(k:ℝ)^(k*n^2/2)
 let L:ℝ:=1000*(k:ℝ)-3*(n:ℝ)^2/10^33
 let P:ℝ:=∏ j:J,Real.exp (-(1/(2*10^38):ℝ))^mag j
 let Q:ℝ:=∏ i,v i
 have HB:0<B:=by unfold B; positivity
 have HP:0<P:=prod_pos fun j _=>pow_pos (Real.exp_pos _) _
 have HQ:0<Q:=prod_pos (fun i _=>hv i)
 have HE:Real.log P=-(1/(2*10^38):ℝ)*(∑ j:J,(mag j:ℝ)):=by
   unfold P
   rw [Real.log_prod (fun j _=>ne_of_gt (pow_pos (Real.exp_pos _) _))]
   simp_rw [Real.log_pow,Real.log_exp,mul_comm (_:ℝ) (-(1/(2*10^38):ℝ)),← mul_sum]
 have HF:Real.log Q=∑ i,Real.log (v i):=by unfold Q;exact Real.log_prod (fun i _=>(hv i).ne')
 have HG:Real.log B=(n:ℝ)^2*((k:ℝ)/2*Real.log k):=xdc k n he
 have HD:=la0 hD0 (show (0:ℝ)≤(n:ℝ)^2 by positivity)
 have Hpen:3*(n:ℝ)^2/10^33+(1/(2*10^38):ℝ)*(∑ j:J,(mag j:ℝ))≤
     98/100*(n:ℝ)^2*D0:=by
   have Hsmall:3*(n:ℝ)^2/10^33≤(3/10^6)*(n:ℝ)^2*D0:=by
     calc
       _=(3/10^6)*((n:ℝ)^2*(1/10^27)):=by ring
       _≤ (3/10^6)*((n:ℝ)^2*D0):=la0 HD (by norm_num)
       _=_:=by ring
   have HnD:0≤(n:ℝ)^2*D0:=by positivity
   calc
     _≤ (3/10^6)*(n:ℝ)^2*D0+(n:ℝ)^2*D0/1000:=add_le_add Hsmall hgap
     _=((3/10^6)+(1/1000))*((n:ℝ)^2*D0):=by ring
     _≤ (98/100:ℝ)*((n:ℝ)^2*D0):=la1 (by norm_num) HnD
     _=_:=by ring
 have HPOS:0<B*Real.exp L*P*Q:=by positivity
 change W≤B*Real.exp L*P*Q
 apply (Real.log_le_log_iff hW HPOS).mp
 rw [Real.log_mul (by positivity:(B*Real.exp L*P:ℝ)≠0) HQ.ne',
     Real.log_mul (by positivity:(B*Real.exp L:ℝ)≠0) HP.ne',
     Real.log_mul HB.ne' (Real.exp_pos L).ne',Real.log_exp,HE,HF,HG]
 dsimp [L]
 linarith only [hlog,Hpen,show 0≤(k:ℝ) by positivity]
end x6
end
section
namespace x6
open x3 x2 Astra2.GaussianMass
open scoped BigOperators
open Finset Real
theorem x3i (k n:ℕ) (hk:4≤k) (hn:4≤n) (he:Even n)
   (size:10^40≤n) (width:10^44*k≤n^2) :
   let M:=(k*n)^2+k*n
   let B:=(k:ℝ)^(k*n^2/2)
   let Z:=x1k k n M
   ∃ g:x2r k n→GV k n→Fin M→ℝ,
     (∀ j i b,0≤g j i b) ∧
     (∀ j i,(∑ b,g j i b)≤Z*Real.exp (300000000/(n:ℝ))) ∧
     ∀ (x:GV k n→Fin M) (c:Fin k→x3.qC) (G:Finset (Fin k)) (q:ℝ),0<q →
     let z:=zu x
     let h:=2*Real.pi/(k:ℝ)
     let σ:=h/100
     let r:=h/10^8
     let w:=fun i=>xt (z i) (c i) r
     let D0:=z1 w σ
     1/10^27≤D0 →
     (∀ i,∑ a∈xq (z i) (c i) r,xp (z i a-c i)=0) →
     (∑ i:Fin k,(1-z2 (z i) (c i) r))≤3*10^25*D0 →
     ((k:ℝ)-(G.card:ℝ))≤4*10^26*D0 →
     (∀ i∈G,1/2≤z2 (z i) (c i) r) →
     (∀ i∈G,∀ j∈G,i≠j→h/2<‖c i-c j‖) →
     (∀ i∈G,∃ j∈G,i≠j ∧ ‖c i-c j‖≤4*h) →
     Real.log q≤(n:ℝ)^2*((k:ℝ)/2*Real.log k-(99/100*D0+qzk z c r G)) →
     ∃ j:x2r k n,
       q≤B*Real.exp (1000*(k:ℝ)-3*(n:ℝ)^2/10^33)*
       (∏ i:Fin k,Real.exp (-(1/(2*10^38):ℝ))^((j.2 i).2.val))*
       (∏ i:GV k n,g j i (x i)):=by
 classical
 intro M B Z
 haveI:NeZero k:=⟨by omega⟩
 haveI:NeZero n:=⟨by omega⟩
 have hn0:0<n:=by omega
 have hN:0<k*n:=by positivity
 haveI:NeZero (k*n):=⟨hN.ne'⟩
 have hM:0<M:=by dsimp [M];positivity
 let g:=fun j (v:GV k n) (b:Fin M)=>qz1 hN j (ofLex v).1 b
 refine ⟨g,fun j v b=>(x36 hN j (ofLex v).1 b hk hn0 hM).le,?_,?_⟩
 · intro j i
   exact x4h hk size hN j (ofLex i).1
 · intro x c G q hq z h σ r w D0 hD0 hmean hout hbad hp hsep hnear Hmass
   change 1/10^27≤D0 at hD0
   change (∑ i:Fin k,(1-z2 (z i) (c i) r))≤3*10^25*D0 at hout
   change ((k:ℝ)-(G.card:ℝ))≤4*10^26*D0 at hbad
   obtain ⟨j,Hj,Hgood,Hempty,Hgap⟩:=
     xa3 hk size width hN z c G hD0 hout hbad hsep hnear
   let d:=zh hN j
   have Hshift (i:Fin k) (hi:i∈G) : ∃ e:ℝ,|e|≤h/(n:ℝ) ∧ c i=d i+(e:x3.qC):=by
     have Hd:d i=(xs (k*n) (zb (k*n) hN (c i)):x3.qC):=by
       unfold d zh
       rw [Hj]
       simp [qzp,hi]
     obtain ⟨Ha,HA⟩:=x1l (k*n) hN (c i)
     let e:=xj (c i)-xs (k*n) (zb (k*n) hN (c i))
     refine ⟨e,?_,?_⟩
     · change |e|≤h/(n:ℝ)
       have E:e=-(xs (k*n) (zb (k*n) hN (c i))-xj (c i)):=by unfold e;ring
       rw [E,abs_neg]
       convert Ha using 1
       dsimp [h];push_cast;ring
     · rw [Hd,HA,add_assoc,← AddCircle.coe_add]
       have E0:(xs (k*n) (zb (k*n) hN (c i))-xj (c i))+e=0:=by dsimp [e];ring
       rw [E0,AddCircle.coe_zero,add_zero]
   have Hsep' (i:Fin k) (hi:i∈G) (l:Fin k) (hl:l∈G) (hil:i≠l):h/3≤‖d i-d l‖:=
     (Hgood ⟨i,hi⟩).2.2.1 i hi l hl hil
   have Hround:=x5d hk size z c d G hmean hsep Hshift Hsep'
   have hh:0<h:=by dsimp [h];positivity
   have hπ:h≤Real.pi/2:=by
     have Hk:(4:ℝ)≤k:=by exact_mod_cast hk
     dsimp [h]
     apply (div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr
     nlinarith only [la1 Hk Real.pi_pos.le]
   have Hcore (i:Fin k) (hi:i∈G) (a:Fin n) (ha:a∈xq (z i) (c i) r) :
       |xp (z i a-d i)|≤2*r:=by
     obtain ⟨e,he,HE⟩:=Hshift i hi
     have H0 : |xp (z i a-c i)|≤h/10^8:=by
       rw [← qzf]
       exact (mem_filter.mp ha).2.le
     have HU:=x2z hh hπ (by exact_mod_cast size) (z i a) (c i) (d i) e HE he H0
     rw [HU.1]
     simpa [r,mul_div_assoc] using HU.2
   let y:=fun i a=>x (gv i a)
   have Hlog:=x4g hk size width hN j c G y D0 (by linarith) hout hbad Hgood Hempty hp Hcore
   change -((n:ℝ)-100)*qz6 z c d G r≤
     (∑ i:Fin k,∑ a:Fin n,Real.log (g j (gv i a) (x (gv i a))))+
       3*10^30*(n:ℝ)*Real.log n*D0+8*10^26*(n:ℝ)*D0 at Hlog
   rw [← sumGV (fun v=>Real.log (g j v (x v)))] at Hlog
   have Hbudget:=xf.xgk n D0 (by exact_mod_cast size) (by linarith)
   have Hmass' : Real.log q≤(n:ℝ)^2*((k:ℝ)/2*Real.log k)+240*(k:ℝ)-
       98/100*(n:ℝ)^2*D0+∑ v,Real.log (g j v (x v)):=by
     change ((n:ℝ)-100)*qz6 z c d G r≤(n:ℝ)^2*qzk z c r G+240*(k:ℝ) at Hround
     change Real.log q≤(n:ℝ)^2*((k:ℝ)/2*Real.log k-(99/100*D0+qzk z c r G)) at Hmass
     have HD:0≤(n:ℝ)^2*D0:=by positivity
     nlinarith only [Hmass,Hround,Hlog,Hbudget,HD]
   refine ⟨j,?_⟩
   exact xbs k n he (by omega) q D0
     hq hD0 (fun v=>g j v (x v))
     (fun v=>x36 hN j (ofLex v).1 (x v) hk hn0 hM)
     (fun i:Fin k=>(j.2 i).2.val) Hgap Hmass'
end x6
namespace x6
open x3 x2 Astra2.GaussianMass
open scoped BigOperators
open Finset Real
theorem x6y (k n:ℕ) (hk:4≤k) (hn:4≤n) (he:Even n)
   (size:10^40≤n) (width:10^44*k≤n^2) :
   let M:=(k*n)^2+k*n
   let B:=(k:ℝ)^(k*n^2/2)
   let Z:=x1k k n M
   ∃ g:x2r k n→GV k n→Fin M→ℝ,
     (∀ j i b,0≤g j i b) ∧
     (∀ j i,(∑ b,g j i b)≤Z*Real.exp (300000000/(n:ℝ))) ∧
     ∀ x:GV k n→Fin M,zv x<0 →
     (∀ i b,|zv (Function.update x i b)|≤4*(((k*n:ℕ):ℝ)*M)*|zv x|) →
     ∃ j:x2r k n,
       |zv x|≤B*Real.exp (1000*(k:ℝ)-3*(n:ℝ)^2/10^33)*
       (∏ i:Fin k,Real.exp (-(1/(2*10^38):ℝ))^((j.2 i).2.val))*
       (∏ i:GV k n,g j i (x i)):=by
 classical
 intro M B Z
 haveI:NeZero k:=⟨by omega⟩
 haveI:NeZero n:=⟨by omega⟩
 obtain ⟨g,hg,hnorm,Hcover⟩:=x3i k n hk hn he size width
 refine ⟨g,hg,hnorm,?_⟩
 intro x hneg hlocal
 obtain ⟨c,G,hD0,hmin,hmean,hout,hbad,hp,hsep,hnear,Hmass⟩:=
   x45 hk he size width x hneg (by simpa only [mul_assoc] using hlocal)
 exact Hcover x c G |zv x| (abs_pos.mpr hneg.ne) hD0 hmean hout hbad hp hsep hnear Hmass
end x6
end
section
namespace Astra2.GaussianMass
open Finset
open scoped BigOperators
open Classical in
theorem xat (k n:ℕ) :
   (univ:Finset (GV k n × GV k n)).filter
     (fun p=> p.1< p.2 ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj p.1 p.2)=x9u k n:=by
 classical
 ext e
 unfold x9u
 simp only [mem_filter,mem_univ,true_and]
 rcases e with ⟨u,v⟩
 obtain ⟨⟨i,a⟩,rfl⟩:=(toLex:Fin k × Fin n ≃ GV k n).surjective u
 obtain ⟨⟨j,b⟩,rfl⟩:=(toLex:Fin k × Fin n ≃ GV k n).surjective v
 change (toLex (i,a)< toLex (j,b) ∧ (OMA.S_mo_468040.completeMultipartite k n).Adj (toLex (i,a)) (toLex (j,b))) ↔ i< j
 simp only [Prod.Lex.toLex_lt_toLex,OMA.S_mo_468040.completeMultipartite,SimpleGraph.fromRel_adj]
 constructor
 · rintro ⟨h,hn,hne⟩
   change i≠j ∨ j≠i at hne
   rcases h with h|⟨h,_⟩
   · exact h
   · rcases hne with h'|h' <;> simp_all
 · intro hij
   exact ⟨Or.inl hij,fun H=> hij.ne (congrArg (fun v:GV k n=> (ofLex v).1) H),Or.inl hij.ne⟩
end Astra2.GaussianMass
namespace x6
open x3 x2 Astra2.GaussianMass
open scoped BigOperators
open Finset Real
theorem x6r (k n M:ℕ) (x:GV k n→Fin M) :
   let z:=Complex.exp (Complex.I* (2*Real.pi/M:ℝ))
   ((OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite k n)).eval₂
       (Int.castRingHom ℂ) (fun i=>z^(x i).val)*
     ∏ i,(z^(x i).val)^(M-(k-1)*n/2)).re=zv x:=by
 intro z
 have E (i:GV k n):z^(x i).val=x1.phase (xs M (x i)):=by
   have H:z=x1.phase (2*Real.pi/(M:ℝ)):=by unfold z x1.phase;rw [mul_comm]
   rw [H,x1.x5s]
   unfold xs
   congr 1
   ring
 simp only [OMA.S_mo_468040.graphPolynomial,MvPolynomial.eval₂_prod,
     MvPolynomial.eval₂_sub,MvPolynomial.eval₂_X,xat,E]
 rfl
theorem x90:OMA.R_mo_468040_R2_H3_R1.H3:=by
 classical
 intro k n hk hn he size width
 have H:=x6y k n hk hn he size width
 dsimp only at H ⊢
 simp_rw [x6r]
 rw [← xaz k n ((k*n)^2+k*n) (by omega) (by omega) (by omega)]
 simpa only [mul_assoc] using H
end x6
theorem OMA.solution:OMA.R_mo_468040_R2_H3_R1.H3:=x6.x90
end
