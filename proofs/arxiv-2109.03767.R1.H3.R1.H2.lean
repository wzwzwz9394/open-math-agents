import OMAReductions.R_arxiv_2109_03767_R1_H3_R1
namespace OMA.c1
open OMA.S_arxiv_2109_03767 Finset Filter Asymptotics
open _root_.Finset renaming mem_filter → aa, sum_le_sum_of_subset_of_nonneg → ac, sum_congr → ad, sum_le_sum → ae, sum_nonneg → af, prod_nonneg → ag, prod_congr → ah, card_le_card → aj, filter_subset → ak, mem_univ → al, mem_range → am, mem_Icc → an, mem_Ico → ao, mem_erase → ap, mem_insert → ar, mem_singleton → au, mem_image → av, mem_biUnion → aw, mem_product → ax, dvd_lcm → ay, lcm_dvd → az, mul_sum → aA, sum_mul → aB, sum_fiberwise_of_maps_to → aC, sum_add_distrib → aD, sum_sub_distrib → aE, sum_neg_distrib → aF, sum_const → aG, sum_empty → aH, sum_eq_zero → aI, sum_image → aJ, sum_union → aK, sum_insert → aL, sum_singleton → aM, prod_singleton → aN, prod_union → aO, prod_const → aP, prod_le_prod → aQ, mul_prod_erase → aR, add_sum_erase → aS, sum_bij' → aT, prod_bij' → aU, sum_subset → aV, sum_comm → aW, disjoint_left → aX, mem_union_left → aY, mem_union_right → aZ, mem_inter → a3, inter_subset_left → a4, inter_subset_right → a5, prod_mul_distrib → a6, sum_bij → a7, dvd_prod_of_mem → a8, mem_insert_of_mem → a9, mem_insert_self → ba, mem_powerset → bb, sum_filter → bc, mem_union → bd, prod_insert → be, mem_coe → bf
open _root_.Real renaming sqrt → bg, log → bh, exp → bi, rpow_add → bj, rpow_mul → bk, rpow_sub → bl, rpow_nonneg → bm, rpow_natCast → bn, rpow_pos_of_pos → bo, rpow_le_rpow → br, rpow_le_rpow_of_exponent_le → bs, one_le_rpow → bt, sqrt_le_sqrt → bu, sqrt_mul → bv, sqrt_sq → bw, exp_pos → bx, sqrt_nonneg → bz
open _root_.Real (log_nonneg log_le_log log_mul log_exp)
open _root_.Fintype renaming piFinset → bA, mem_piFinset → bB
open _root_.Nat renaming Coprime → bC, mem_divisors → bD, mul_div_cancel' → bE, prime_of_mem_primeFactors → bF, cast_nonneg → bG, prod_primeFactors_of_squarefree → bH, gcd_dvd_right → bI, gcd_dvd_left → bJ, pos_of_ne_zero → bK, mem_primeFactors → bL, gcd → bM, squarefree_mul_iff → bN, cast_mul → bO, gcd_pos_of_pos_left → bP, cast_sub → bQ, cast_one → bR, mod_eq_of_lt → bS, cast_ne_zero → bT, le_of_dvd → bU, totient_mul → bV, primesLE → bW, dvd_antisymm → bX, dvd_gcd → bY
open _root_.Int renaming floor → bZ, cast_natCast → b0
open _root_.Equiv (Perm swap)
open scoped Classical Topology
noncomputable section
private abbrev O:=ℝ
private alias b3:=mul_le_mul_of_nonneg_left
private alias b4:=mul_le_mul_of_nonneg_right
private alias b5:=nsmul_eq_mul
private alias b6:=dvd_trans
private alias b7:=mul_nonneg
private alias b8:=abs_of_nonneg
private alias b9:=zero_le_one
private alias ca:=sq_nonneg
private alias cb:=mul_comm
private alias cc:=one_mul
private alias cd:=le_trans
private alias ce:=dvd_mul_right
private alias cf:=dvd_mul_left
private alias cg:=congrArg
private alias ch:=congrFun
private alias ci:=div_le_div_of_nonneg_right
private alias cj:=div_le_div_of_nonneg_left
private alias ck:=dvd_mul_of_dvd_left
private alias cl:=dvd_mul_of_dvd_right
private alias cm:=mul_le_mul
private alias cn:=mul_dvd_mul_left
private alias co:=div_nonneg
private alias cp:=add_le_add
private alias cq:=min_eq_right
private alias cr:=min_eq_left
private alias cs:=min_le_right
private alias ct:=le_max_left
private alias cu:=le_max_right
private alias cv:=mul_assoc
private alias cw:=if_neg
private alias cx:=if_pos
private alias cy:=pow_succ
private alias cz:=mul_one
private alias cA:=abs_mul
private alias cB:=mul_pow
private alias cC:=pow_add
private alias cD:=add_nonneg
private alias cE:=abs_nonneg
private alias cF:=pow_nonneg
private alias cG:=one_le_div
def eu (q:ℕ):O:=(-1:O)^q.primeFactors.card
lemma sx:eu 1 = 1:=by simp[eu]
lemma oR {p:ℕ} (hp:p.Prime):eu p = -1:=by simp[eu,hp.primeFactors]
lemma jk {a b:ℕ} (go:bC a b) :
 eu (a*b) = eu a*eu b:=by
 unfold eu;rw[go.primeFactors_mul,Finset.card_union_of_disjoint go.disjoint_primeFactors,cC]
lemma mV (q:ℕ):|eu q| = 1:=by simp[eu]
lemma ga (a b:ℕ) :
 (a*b).divisors = (a.divisors ×ˢ b.divisors).image (fun x:ℕ × ℕ=>x.1*x.2):=by
 ext d
 simp only[bD,av,ax,Prod.exists];constructor
 · rintro ⟨hd,hab0⟩
   have pb:a ≠ 0:=left_ne_zero_of_mul hab0;have oN:b ≠ 0:=right_ne_zero_of_mul hab0;obtain⟨d1,d2,wC,A3,rfl⟩:=Nat.dvd_mul.mp hd;exact ⟨d1,d2,⟨⟨wC,pb⟩,⟨A3,oN⟩⟩,rfl⟩
 · rintro ⟨d1,d2,⟨⟨wC,pb⟩,⟨A3,oN⟩⟩,rfl⟩
   exact ⟨mul_dvd_mul wC A3,mul_ne_zero pb oN⟩
lemma ff {a b:ℕ} (go:bC a b) :
 Set.InjOn (fun x:ℕ × ℕ=>x.1*x.2)
  ((a.divisors ×ˢ b.divisors:Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
 rintro ⟨x1,y1⟩ h1 ⟨x2,y2⟩ h2 en
 have t6:x1 ∈ a.divisors ∧ y1 ∈ b.divisors:=ax.mp h1;have wE:x2 ∈ a.divisors ∧ y2 ∈ b.divisors:=ax.mp h2;have Jb:=(bD.mp t6.1).1;have Nn:=(bD.mp t6.2).1;have Lf:=(bD.mp wE.1).1;have Nx:=(bD.mp wE.2).1;dsimp at en;have A6:bC x1 y2:=(go.coprime_dvd_left Jb).coprime_dvd_right Nx;have zK:bC x2 y1:=(go.coprime_dvd_left Lf).coprime_dvd_right Nn;have M5:x1 ∣ x2:=A6.dvd_of_dvd_mul_right ⟨y1,en.symm⟩;have L2:x2 ∣ x1:=zK.dvd_of_dvd_mul_right ⟨y2,en⟩;have hx:x1 = x2:=bX M5 L2;subst hx;have sb:x1 ≠ 0:=by rintro rfl;exact (bD.mp t6.1).2 (zero_dvd_iff.mp Jb)
 exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (bK sb) en)
lemma cY {Q:ℕ} (hQ:Squarefree Q) (f:ℕ → O)
 (qu:f 1 = 1)
 (uw:∀ a b:ℕ,Squarefree (a*b) → bC a b → f (a*b) = f a*f b) :
 ∑ d ∈ Q.divisors,f d = ∏ p ∈ Q.primeFactors,(1+f p):=by
 induction Q using Nat.strong_induction_on with
 | h Q ih=>
   have qT:Q ≠ 0:=hQ.ne_zero;by_cases hI:Q = 1
   · subst hI
     simp[qu]
   · let p:=Q.minFac
     have hp:p.Prime:=Nat.minFac_prime hI;have na:p ∣ Q:=Nat.minFac_dvd Q;let m:=Q/p;have px:p*m = Q:=Nat.mul_div_cancel' na;have ui:m < Q:=Nat.div_lt_self (bK qT) hp.one_lt;have yT:Squarefree m:=hQ.squarefree_of_dvd (Nat.div_dvd_of_dvd na);have dm:bC p m:=by
      rw[hp.coprime_iff_not_dvd];intro hpm_dvd;have ku:p*p ∣ Q:=by
       rw[← px];exact cn p hpm_dvd
      exact hp.not_isUnit (hQ p ku)
     rw[← px,ga p m,aJ (ff dm)];rw[sum_product,hp.divisors];have gP:1 ≠ p:=hp.ne_one.symm;rw[sum_pair gP];have it:(∑ y ∈ m.divisors,f (1*y))+(∑ y ∈ m.divisors,f (p*y)) = (1+f p) * ∑ y ∈ m.divisors,f y:=by
      have h1:∑ y ∈ m.divisors,f (1*y) = ∑ y ∈ m.divisors,f y:=by apply ad rfl;intro y _;rw[cc]
      have h2:∑ y ∈ m.divisors,f (p*y) = f p * ∑ y ∈ m.divisors,f y:=by
       rw[aA];apply ad rfl;intro y hy;have kS:y ∣ m:=(bD.mp hy).1;have Bm:Squarefree (p*y):=hQ.squarefree_of_dvd (px ▸ cn p kS);exact uw p y Bm (dm.coprime_dvd_right kS)
      rw[h1,h2];ring
     rw[it,ih m ui yT];rw[dm.primeFactors_mul,aO dm.disjoint_primeFactors,hp.primeFactors,aN]
lemma mC {q:ℕ} (hq:Squarefree q) :
 ∑ e ∈ q.divisors,eu (q/e) = if q = 1 then 1 else 0:=by
 rw[Nat.sum_div_divisors];rw[cY hq eu sx
  (fun _ _ _ dm=>jk dm)]
 by_cases lZ:q = 1
 · subst lZ;simp
 · rw[cw lZ]
   have hp:q.minFac ∈ q.primeFactors:=bL.mpr ⟨Nat.minFac_prime lZ,Nat.minFac_dvd q,hq.ne_zero⟩;refine prod_eq_zero hp ?_;rw[oR (Nat.minFac_prime lZ)];ring
lemma nM {q:ℕ} (hq:Squarefree q) :
 ∑ e ∈ q.divisors,eu (q/e)*(e:O) = (q.totient:O):=by
 have v9:∑ e ∈ q.divisors,eu (q/e)*(e:O) = ∑ d ∈ q.divisors,eu d*((q/d:ℕ):O):=by
  refine (ad rfl fun e he=>?_).trans
   (Nat.sum_div_divisors q (fun d=>eu d*((q/d:ℕ):O)))
  rw[Nat.div_div_self (bD.mp he).1 hq.ne_zero]
 rw[v9];have ij:∀ d ∈ q.divisors,eu d*((q/d:ℕ):O) = (q:O)*(eu d/(d:O)):=by
  intro d hd;have fX:d ∣ q:=(bD.mp hd).1;have sg:(d:O) ≠ 0:=by exact_mod_cast (Nat.pos_of_dvd_of_pos fX (bK hq.ne_zero)).ne'
  rw[Nat.cast_div fX sg];ring
 rw[ad rfl ij,← aA];rw[cY hq (fun d=>eu d/(d:O)) (by simp[sx])
   (fun _ _ _ dm=>by rw[jk dm,bO];ring)]
 have iZ:(q.totient:O) = (q:O) * ∏ p ∈ q.primeFactors,(1 - 1/(p:O)):=by
   rw[Nat.totient_eq_div_primeFactors_mul q];have iw:∏ p ∈ q.primeFactors,p = q:=bH hq;rw[iw,Nat.div_self (bK hq.ne_zero),cc,Nat.cast_prod];have wX:(q:O) = ∏ p ∈ q.primeFactors,(p:O):=by rw[← Nat.cast_prod,iw]
   rw[wX,← a6];apply ah rfl;intro p hp;have fR:p.Prime:=(bL.mp hp).1;have lB:(p:O) ≠ 0:=by exact_mod_cast fR.ne_zero
   rw[bQ fR.one_lt.le,bR];field_simp
 rw[iZ];congr 1;apply ah rfl;intro p hp;rw[oR (bL.mp hp).1];ring
lemma il {Q:ℕ} (hQ:Squarefree Q) :
 ∑ d ∈ Q.divisors,(1/(d.totient:O)) = ∏ p ∈ Q.primeFactors,((p:O)/((p:O) - 1)):=by
 rw[cY hQ (fun d=>1/(d.totient:O)) (by simp)
   (fun _ _ _ dm=>by rw[bV dm,bO];ring)]
 apply ah rfl
 intro p hp;have fR:p.Prime:=(bL.mp hp).1;rw[Nat.totient_prime fR,bQ fR.one_lt.le,bR];have hm:(p:O) - 1 ≠ 0:=sub_ne_zero.mpr (by exact_mod_cast fR.ne_one);field_simp;ring
lemma dO {α β:Type*} [DecidableEq β] (s:Finset α) (t:α → Finset β)
 (f:β → O) (hf:∀ a ∈ s,∀ b ∈ t a,0 ≤ f b) :
 ∑ x ∈ s.biUnion t,f x ≤ ∑ a ∈ s,∑ x ∈ t a,f x:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>
   rw[biUnion_insert,aL ha];have dr:∀ x ∈ (t a ∩ s.biUnion t),0 ≤ f x:=by
    intro x hx;exact hf a (ba a s) x (a3.mp hx).1
   have i9:∑ x ∈ t a ∪ s.biUnion t,f x ≤ (∑ x ∈ t a,f x)+(∑ x ∈ s.biUnion t,f x):=by
    have:=sum_union_inter (s₁:=t a) (s₂:=s.biUnion t) (f:=f);have N4:0 ≤ ∑ x ∈ t a ∩ s.biUnion t,f x:=af dr;linarith
   exact i9.trans (cp le_rfl
    (ih fun a' wF b hb=>hf a' (a9 wF) b hb))
lemma jM (L:ℕ) :
 ∑ j ∈ Icc 1 L,(1/(j:O)) ≤ 2*bg (L:O):=by
 induction L with
 | zero=>simp
 | succ L ih=>
   rw[sum_Icc_succ_top (by omega:1 ≤ L+1)];refine (cp ih le_rfl).trans ?_;have hL:(0:O) ≤ L:=bG L;have Ku:(0:O) < (L+1:ℕ):=by positivity
   have Cd:bg (L:O)^2 = (L:O):=Real.sq_sqrt hL;have yO:bg ((L+1:ℕ):O)^2 = ((L+1:ℕ):O):=Real.sq_sqrt Ku.le;have jf:(bg ((L+1:ℕ):O) - bg (L:O))*(bg ((L+1:ℕ):O)+bg (L:O)) = 1:=by
     calc (bg ((L+1:ℕ):O) - bg (L:O)) *
           (bg ((L+1:ℕ):O)+bg (L:O))
         = bg ((L+1:ℕ):O)^2 - bg (L:O)^2:=by ring
       _ = ((L+1:ℕ):O) - (L:O):=by rw[yO,Cd]
       _ = 1:=by push_cast;ring
   have so:bg ((L+1:ℕ):O)+bg (L:O) ≤ 2*((L+1:ℕ):O):=by
     have ha:bg (L:O) ≤ bg ((L+1:ℕ):O):=bu (by push_cast;linarith);have hb:bg ((L+1:ℕ):O) ≤ ((L+1:ℕ):O):=by
       nlinarith [yO,bz ((L+1:ℕ):O),
         show (1:O) ≤ ((L+1:ℕ):O) by exact_mod_cast (show 1 ≤ L+1 by omega)]
     linarith
   have fD:0 < bg ((L+1:ℕ):O)+bg (L:O):=by
     have:0 < bg ((L+1:ℕ):O):=Real.sqrt_pos.mpr Ku;linarith [bz (L:O)]
   have m2:1/((L+1:ℕ):O) ≤ 2*(bg ((L+1:ℕ):O) - bg (L:O)):=by
     rw[div_le_iff₀ Ku];nlinarith
   linarith
lemma ka (h:ℕ) :
 bh ((h:O)+1) ≤ ∑ n ∈ Icc 1 h,(1/(n:O)):=by
 induction h with
 | zero=>simp
 | succ h ih=>
   rw[sum_Icc_succ_top (by omega:1 ≤ h+1)];have gz:(0:O) < (h:O)+1:=by positivity
   have dd:((h+1:ℕ):O)+1 = ((h:O)+1)*(1+1/((h:O)+1)):=by push_cast;field_simp
   rw[dd,log_mul gz.ne' (by positivity)];have Ex:bh (1+1/((h:O)+1)) ≤ 1/((h:O)+1):=by
     have:=Real.log_le_sub_one_of_pos (show 0 < 1+1/((h:O)+1) by positivity)
     linarith
   push_cast at ih ⊢;linarith
lemma mN {h:ℕ} (hh:1 ≤ h) :
 bh (h:O) ≤ ∑ n ∈ Icc 1 h,(1/(n:O)):=by
 have H1:(0:O) < h:=by exact_mod_cast hh
 exact (log_le_log H1 (by linarith)).trans (ka h)
lemma jq (k:ℕ) :
 ∑ m ∈ Icc 2 (k+1),(1/(m:O)^2) ≤ 1 - 1/((k+1:ℕ):O):=by
 induction k with
 | zero=>simp
 | succ k ih=>
   rw[sum_Icc_succ_top (by omega:2 ≤ k+1+1)];refine (cp ih le_rfl).trans ?_;have o3:(0:O) < ((k+1:ℕ):O):=by positivity
   have wM:(0:O) < ((k+1+1:ℕ):O):=by positivity
   have m2:1/((k+1+1:ℕ):O)^2 ≤ 1/((k+1:ℕ):O) - 1/((k+1+1:ℕ):O):=by
     push_cast;field_simp;nlinarith
   linarith
lemma fW (h:ℕ) :
 ∑ m ∈ Icc 1 h,(1/(m:O)^2) ≤ 2:=by
 by_cases hh:h = 0
 · subst hh;simp
 · have dZ:Icc 1 h = insert 1 (Icc 2 h):=by
    ext x;simp only[an,ar];omega
   rw[dZ,aL (by simp)];obtain⟨k,rfl⟩:∃ k,h = k+1:=⟨h - 1,by omega⟩
   have p3:∑ m ∈ Icc 2 (k+1),(1/(m:O)^2) ≤ 1:=(jq k).trans (sub_le_self _ (by positivity));norm_num at p3 ⊢;linarith
lemma fy (s:Finset ℕ) {M:ℕ} (hM:1 ≤ M) (hs:∀ k ∈ s,M ≤ k) :
 ∑ k ∈ s,(1/(k:O)^2) ≤ 2/(M:O):=by
 let g (n:ℕ):O:=1/((n:O)+1) - 1/((n:O)+2);have hg (n:ℕ):0 ≤ g n:=by
  dsimp[g];exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
 have gg:∀ k ∈ s,1/(k:O)^2 ≤ 2*g (k - 1):=by
  intro k hk;have o3:1 ≤ k:=hM.trans (hs k hk);have Qw:(1:O) ≤ k:=by exact_mod_cast o3
  dsimp[g];rw[bQ o3,bR,sub_add_cancel];have he:(k:O) - 1+2 = (k:O)+1:=by ring
  rw[he];have rT:(0:O) < k:=by linarith
  have T2:(0:O) < (k:O)+1:=by linarith
  field_simp;nlinarith
 have eE:Set.InjOn (fun k=>k - 1) s:=by
  intro a ha b hb he;have jn:=hM.trans (hs a ha);have oE:=hM.trans (hs b hb);dsimp at he;omega
 let B:=s.sup id;have dr:s.image (fun k=>k - 1) ⊆ Ico (M - 1) B:=by
  intro x hx;obtain⟨k,hk,rfl⟩:=av.mp hx;have Uk:k ≤ B:=Finset.le_sup (f:=id) hk;have Uo:=hs k hk;exact ao.mpr ⟨by omega,by omega⟩
 have p3:∑ n ∈ Ico (M - 1) B,g n ≤ 1/(M:O):=by
  by_cases Qc:M - 1 ≤ B
  · have m2 (n:ℕ):g n = (((n:O)+1)⁻¹ - (((n+1:ℕ):O)+1)⁻¹):=by
     dsimp[g];push_cast;ring
    calc ∑ n ∈ Ico (M - 1) B,g n
        = ∑ n ∈ Ico (M - 1) B,(((n:O)+1)⁻¹ - (((n+1:ℕ):O)+1)⁻¹):=ad rfl fun n _=>m2 n
      _ = (((M - 1:ℕ):O)+1)⁻¹ - ((B:O)+1)⁻¹:=by
          have ht:=cg Neg.neg (Finset.sum_Ico_sub (fun n:ℕ=>((n:O)+1)⁻¹) Qc)
          simpa only[← aF,neg_sub]using ht
      _ ≤ (((M - 1:ℕ):O)+1)⁻¹:=sub_le_self _ (by positivity)
      _ = 1/(M:O):=by rw[bQ hM,bR,sub_add_cancel,one_div]
  · rw[Ico_eq_empty_of_le (le_of_not_ge Qc),aH];positivity
 calc ∑ k ∈ s,(1/(k:O)^2)
     ≤ ∑ k ∈ s,2*g (k - 1):=ae gg
   _ = 2 * ∑ n ∈ s.image (fun k=>k - 1),g n:=by rw[aJ eE,aA]
   _ ≤ 2 * ∑ n ∈ Ico (M - 1) B,g n:=b3 (ac dr fun n _ _=>hg n)
         (by norm_num)
   _ ≤ 2*(1/(M:O)):=b3 p3 (by norm_num)
   _ = 2/(M:O):=by ring
lemma ep {q y:ℕ} (hq:Squarefree q) (Ry:q ≤ y) :
 q ∣ primorial y:=
 hq.dvd_primorial.trans (primorial_dvd_primorial Ry)
lemma kg {h y:ℕ} (hh:1 ≤ h) (hy:h ≤ y) :
 (1/2:O)*bh (h:O) - 1 ≤ ∑ q ∈ (primorial y).divisors.filter (fun q:ℕ=>1 < q ∧ q ≤ h),(1/(q.totient:O)):=by
 let S:=(Icc 1 h).filter Squarefree;have eW:Icc 1 h ⊆ (S ×ˢ Icc 1 h).image (fun p:ℕ × ℕ=>p.2^2*p.1):=by
  intro n hn;have zF:=an.mp hn;obtain⟨q,m,q9,Jk,Sw,j5⟩:=Nat.sq_mul_squarefree_of_pos (by omega:0 < n);have Fr:q ≤ h:=by
    have:1*q ≤ m^2*q:=Nat.mul_le_mul_right q (Nat.one_le_pow 2 m Jk);omega
  have yN:m ≤ h:=by
    have yT:m ≤ m^2:=by nlinarith
    have:m^2*1 ≤ m^2*q:=Nat.mul_le_mul_left (m^2) q9;omega
  exact av.mpr ⟨(q,m),ax.mpr ⟨aa.mpr ⟨an.mpr ⟨q9,Fr⟩,j5⟩,an.mpr ⟨Jk,yN⟩⟩,Sw⟩
 have vg:bh (h:O) ≤ (∑ q ∈ S,(1/(q.totient:O)))*2:=by
  calc bh (h:O)
      ≤ ∑ n ∈ Icc 1 h,(1/(n:O)):=mN hh
    _ ≤ ∑ n ∈ (S ×ˢ Icc 1 h).image (fun p:ℕ × ℕ=>p.2^2*p.1),(1/(n:O)):=ac eW (fun _ _ _=>by positivity)
    _ ≤ ∑ p ∈ S ×ˢ Icc 1 h,(1/((p.2^2*p.1:ℕ):O)):=sum_image_le_of_nonneg (fun _ _=>by positivity)
    _ ≤ ∑ p ∈ S ×ˢ Icc 1 h,((1/(p.1.totient:O))*(1/(p.2:O)^2)):=by
        apply ae
        rintro ⟨q,m⟩ wB
        simp only[ax,S,aa,an]at wB;have ma:0 < q:=wB.1.1.1;have jQ:(0:O) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr ma
        have ig:(0:O) < (m:O)^2:=by
          have:0 < m:=wB.2.1;positivity
        have sl:(q.totient:O) ≤ q:=by exact_mod_cast Nat.totient_le q
        rw[bO,Nat.cast_pow,one_div_mul_one_div];exact one_div_le_one_div_of_le (mul_pos jQ ig) (by nlinarith)
    _ = (∑ q ∈ S,(1/(q.totient:O)))*(∑ m ∈ Icc 1 h,(1/(m:O)^2)):=by
        rw[sum_product,aB];apply ad rfl;intro q _;dsimp only;rw[← aA]
    _ ≤ (∑ q ∈ S,(1/(q.totient:O)))*2:=b3 (fW h) (af fun _ _=>by positivity)
 have uO:S = insert 1 (S.filter (1 < ·)):=by
  ext q
  simp only[S,aa,an,ar];constructor
  · rintro ⟨⟨lZ,xC⟩,sa⟩
    rcases eq_or_lt_of_le lZ with rfl | tz
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨⟨lZ,xC⟩,sa⟩,tz⟩
  · rintro (rfl | ⟨⟨⟨lZ,xC⟩,sa⟩,tz⟩)
    · exact ⟨⟨le_rfl,hh⟩,squarefree_one⟩
    · exact ⟨⟨lZ,xC⟩,sa⟩
 have tt:S.filter (1 < ·) ⊆
  (primorial y).divisors.filter (fun q:ℕ=>1 < q ∧ q ≤ h):=by
  intro q hq;simp only[S,aa,an,bD]at hq ⊢;exact ⟨⟨ep hq.1.2 (hq.1.1.2.trans hy),primorial_ne_zero y⟩,hq.2,hq.1.1.2⟩
 rw[uO,aL (by simp)]at vg;simp only[Nat.totient_one,bR,div_one]at vg;have eD:∑ q ∈ S.filter (1 < ·),(1/(q.totient:O)) ≤ ∑ q ∈ (primorial y).divisors.filter (fun q:ℕ=>1 < q ∧ q ≤ h),(1/(q.totient:O)):=ac tt (fun _ _ _=>by positivity)
 linarith
lemma jH (j:ℕ) (hj:1 ≤ j) :
 ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime,(1/((p:O) - 1)) ≤ 8/(j:O):=by
 let P:=(Ioc (2^j) (2^(j+1))).filter Nat.Prime;have yE:0 < bh 2:=Real.log_pos (by norm_num);have Ev:(P.card:O)*((j:O)*bh 2) ≤ (4:O)*(2:O)^j*bh 2:=by
   calc (P.card:O)*((j:O)*bh 2)
       = ∑ _p ∈ P,((j:O)*bh 2):=by rw[aG,b5]
     _ ≤ ∑ p ∈ P,bh (p:O):=by
         apply ae
         intro p hp;have wc:(2:O)^j < (p:O):=by exact_mod_cast (mem_Ioc.mp (aa.mp hp).1).1
         rw[← Real.log_pow];exact log_le_log (by positivity) wc.le
     _ ≤ ∑ p ∈ bW (2^(j+1)),bh (p:O):=by
         apply ac
         · intro p hp
           have Qp:=aa.mp hp;exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp Qp.1).2,Qp.2⟩
         · intro p hp _
           have Ky:=Nat.prime_of_mem_primesLE hp;have gP:(1:O) ≤ (p:O):=by exact_mod_cast Ky.one_lt.le
           exact log_nonneg gP
     _ = Chebyshev.theta ((2^(j+1):ℕ):O):=(Chebyshev.theta_eq_sum_primesLE_log (2^(j+1))).symm
     _ ≤ bh 4*((2^(j+1):ℕ):O):=Chebyshev.theta_le_log4_mul_x (by positivity)
     _ = (4:O)*(2:O)^j*bh 2:=by
         have S8:bh 4 = 2*bh 2:=by
           rw[show (4:O) = 2^2 by norm_num,Real.log_pow];norm_num
         rw[S8];push_cast;rw[cy];ring
 have e1:(P.card:O) ≤ 4*(2:O)^j/(j:O):=by
   have z8:(0:O) < j:=by exact_mod_cast hj
   rw[le_div_iff₀ z8];nlinarith
 calc ∑ p ∈ P,(1/((p:O) - 1))
     ≤ ∑ _p ∈ P,(2/(2:O)^j):=by
       apply ae
       intro p hp;have dR:=mem_Ioc.mp (aa.mp hp).1;have Q5:(2:O)^j+1 ≤ (p:O):=by exact_mod_cast (Nat.succ_le_of_lt dR.1)
       have h1:(2:O)^(j - 1) ≤ (p:O) - 1:=by
         have:(1:O) ≤ (2:O)^(j - 1):=one_le_pow₀ (by norm_num);have Qu:(2:O)^j = 2*(2:O)^(j - 1):=by
           conv_lhs=>rw[show j = (j - 1)+1 by omega,pow_succ']
         linarith
       rw[show (2:O)/(2:O)^j = 1/(2:O)^(j - 1) by
         conv_lhs=>rw[show j = (j - 1)+1 by omega,pow_succ'];field_simp]
       exact one_div_le_one_div_of_le (by positivity) h1
   _ = (P.card:O)*(2/(2:O)^j):=by rw[aG,b5]
   _ ≤ (4*(2:O)^j/(j:O))*(2/(2:O)^j):=b4 e1 (by positivity)
   _ = 8/(j:O):=by
       have Ut:(2:O)^j ≠ 0:=by positivity
       field_simp;ring
lemma ii (y:ℕ) :
 ∑ p ∈ bW y,(1/((p:O) - 1)) ≤ 1+16*bg ((Nat.log 2 y:O)):=by
 by_cases M6:y < 2
 · have sW:bW y = ∅:=by
    ext p
    simp only[Nat.mem_primesLE,notMem_empty,iff_false,not_and];intro S1 hp;have:=hp.two_le;omega
   rw[sW,aH];positivity
 · push Not at M6
   let L:=Nat.log 2 y;have eW:bW y ⊆
    insert 2 ((Icc 1 L).biUnion (fun j=>(Ioc (2^j) (2^(j+1))).filter Nat.Prime)):=by
    intro p hp;obtain⟨S1,fR⟩:=Nat.mem_primesLE.mp hp;by_cases fA:p = 2
    · exact ar.mpr (Or.inl fA)
    · refine ar.mpr (Or.inr (aw.mpr ?_))
      have Ug:3 ≤ p:=by have:=fR.two_le;omega
      let j:=Nat.log 2 (p - 1);have Jx:1 ≤ j:=Nat.log_pos (by decide:1 < 2) (by omega:2 ≤ p - 1);have Ty:j ≤ L:=Nat.log_mono_right (by omega:p - 1 ≤ y);have Qq:2^j ≤ p - 1:=Nat.pow_log_le_self 2 (by omega:p - 1 ≠ 0);have Qy:p - 1 < 2^(j+1):=Nat.lt_pow_succ_log_self (by decide:1 < 2) (p - 1);exact ⟨j,an.mpr ⟨Jx,Ty⟩,aa.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,fR⟩⟩
   let U:=(Icc 1 L).biUnion (fun j=>(Ioc (2^j) (2^(j+1))).filter Nat.Prime)
   have tp:∀ p ∈ U,0 ≤ 1/((p:O) - 1):=by
    intro p hp;obtain⟨j,_,zI⟩:=aw.mp hp;have fA:(2:O) ≤ (p:O):=by exact_mod_cast (aa.mp zI).2.two_le
    exact co b9 (by linarith)
   calc ∑ p ∈ bW y,(1/((p:O) - 1))
       ≤ ∑ p ∈ insert 2 U,(1/((p:O) - 1)):=by
         apply ac eW
         intro p hp _;rcases ar.mp hp with rfl | hpU
         · norm_num
         · exact tp p hpU
     _ ≤ 1 + ∑ p ∈ U,(1/((p:O) - 1)):=by
         by_cases gS:2 ∈ U
         · rw[insert_eq_of_mem gS];linarith
         · rw[aL gS];push_cast;norm_num
     _ ≤ 1 + ∑ j ∈ Icc 1 L,∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime,(1/((p:O) - 1)):=by
         refine cp le_rfl (dO _ _ _ ?_)
         intro j _ p hp;have fA:(2:O) ≤ (p:O):=by exact_mod_cast (aa.mp hp).2.two_le
         exact co b9 (by linarith)
     _ ≤ 1 + ∑ j ∈ Icc 1 L,(8/(j:O)):=by
         gcongr with j hj
         exact jH j (an.mp hj).1
     _ = 1+8 * ∑ j ∈ Icc 1 L,(1/(j:O)):=by congr 1;rw[aA];apply ad rfl;intro j _;ring
     _ ≤ 1+8*(2*bg (L:O)):=by gcongr;exact jM L
     _ = 1+16*bg ((Nat.log 2 y:O)):=by ring
lemma dp (C:O) (hC:0 ≤ C) {ε:O} (lg:0 < ε) :
 ∃ K:O,0 < K ∧ ∀ y:ℕ,1 ≤ y → ∏ p ∈ bW y,(1+C/((p:O) - 1)) ≤ K*(y:O) ^ ε:=by
 have yE:0 < bh 2:=Real.log_pos (by norm_num);let a:=ε * bh 2;have ha:0 < a:=mul_pos lg yE;let B:=C+64*C^2/a;refine ⟨bi B,bx B,fun y hy=>?_⟩
 let L:=Nat.log 2 y;have Ho:(2:O)^L ≤ (y:O):=by exact_mod_cast Nat.pow_log_le_self 2 (by omega:y ≠ 0)
 have z6:(L:O)*bh 2 ≤ bh (y:O):=by
   rw[← Real.log_pow];exact log_le_log (by positivity) Ho
 have H4:C*(1+16*bg (L:O)) ≤ B + ε * ((L:O)*bh 2):=by
   have sa:0 ≤ (a*bg (L:O) - 8*C)^2:=ca _;have Cd:bg (L:O)^2 = (L:O):=Real.sq_sqrt (bG L);have lO:(a*bg (L:O) - 8*C)^2 = a^2*(L:O) - 16*a*C*bg (L:O)+64*C^2:=by
     calc (a*bg (L:O) - 8*C)^2
         = a^2*(bg (L:O)^2) - 16*a*C*bg (L:O)+64*C^2:=by ring
       _ = a^2*(L:O) - 16*a*C*bg (L:O)+64*C^2:=by rw[Cd]
   have en:a*(C*(1+16*bg (L:O))) ≤ a*(B + ε * ((L:O)*bh 2)):=by
     have Vc:a*B = a*C+64*C^2:=by dsimp[B];field_simp
     have U1:a*(ε * ((L:O)*bh 2)) = a^2*(L:O):=by dsimp[a];ring
     nlinarith
   exact le_of_mul_le_mul_left en ha
 calc ∏ p ∈ bW y,(1+C/((p:O) - 1))
     ≤ ∏ p ∈ bW y,bi (C/((p:O) - 1)):=by
       apply aQ
       · intro p hp
         have fA:(2:O) ≤ (p:O):=by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
         exact cD b9 (co hC (by linarith))
       · intro p _;rw[add_comm];exact Real.add_one_le_exp _
   _ = bi (∑ p ∈ bW y,C/((p:O) - 1)):=(Real.exp_sum _ _).symm
   _ = bi (C * ∑ p ∈ bW y,(1/((p:O) - 1))):=by congr 1;rw[aA];apply ad rfl;intro p _;ring
   _ ≤ bi (C*(1+16*bg (L:O))):=Real.exp_le_exp.mpr (b3 (ii y) hC)
   _ ≤ bi (B + ε * bh (y:O)):=Real.exp_le_exp.mpr (H4.trans (by linarith [b3 z6 lg.le]))
   _ = bi B*(y:O) ^ ε:=by rw[Real.exp_add,Real.rpow_def_of_pos (by exact_mod_cast hy:(0:O) < y),cb ε]
lemma lM {p:ℕ} (hp:p.Prime) :
 ((p:O)/((p:O) - 1))^2 ≤ 1+6/(p:O):=by
 by_cases h2:p = 2
 · subst h2;norm_num
 · have fA:=hp.two_le
   have Ug:(3:O) ≤ p:=by exact_mod_cast (show 3 ≤ p by omega)
   have h1:0 < (p:O) - 1:=by linarith
   have h0:0 < (p:O):=by linarith
   rw[div_pow];apply (div_le_iff₀ (pow_pos h1 2)).mpr;field_simp;nlinarith
lemma ev {e:ℕ} (he:Squarefree e) :
 ((e:O)/(e.totient:O))^2 ≤ ∑ d ∈ e.divisors,(6:O)^d.primeFactors.card/(d:O):=by
 rw[cY he
  (fun d=>(6:O)^d.primeFactors.card/(d:O)) (by simp)
  (fun _ _ _ dm=>by
    rw[dm.primeFactors_mul,card_union_of_disjoint dm.disjoint_primeFactors,cC,bO];ring)]
 have iZ:(e:O)/(e.totient:O) = ∏ p ∈ e.primeFactors,((p:O)/((p:O) - 1)):=by
  have gW:∏ p ∈ e.primeFactors,p = e:=bH he;have wO:e.totient = ∏ p ∈ e.primeFactors,(p - 1):=by
   rw[Nat.totient_eq_div_primeFactors_mul e,gW,Nat.div_self (bK he.ne_zero),cc]
  rw[wO];conv_lhs=>arg 1;rw[← gW]
  rw[Nat.cast_prod,Nat.cast_prod,← prod_div_distrib];apply ah rfl;intro p hp;have ku:=(bL.mp hp).1;rw[bQ ku.one_lt.le,bR]
 rw[iZ,← prod_pow];apply aQ
 · intro p hp
   have ku:=(bL.mp hp).1;have fA:(2:O) ≤ (p:O):=by exact_mod_cast ku.two_le
   exact ca _
 · intro p hp
   have ku:=(bL.mp hp).1;rw[ku.primeFactors,card_singleton,pow_one];exact lM ku
lemma fJ (S:Finset ℕ) (hS:∀ d ∈ S,Squarefree d) :
 ∑ d ∈ S,(6:O)^d.primeFactors.card/((d:O)^2) ≤ bi 12:=by
 let M:=S.sup id;let Q:=primorial M;have hQ:Squarefree Q:=squarefree_primorial M;have dr:S ⊆ Q.divisors:=by
  intro d hd;have Mp:d ≤ M:=Finset.le_sup (f:=id) hd;exact bD.mpr
   ⟨ep (hS d hd) Mp,primorial_ne_zero M⟩
 calc ∑ d ∈ S,(6:O)^d.primeFactors.card/((d:O)^2)
     ≤ ∑ d ∈ Q.divisors,(6:O)^d.primeFactors.card/((d:O)^2):=ac dr (fun _ _ _=>by positivity)
   _ = ∏ p ∈ Q.primeFactors,(1+(6:O)^p.primeFactors.card/((p:O)^2)):=cY hQ _ (by simp) (fun _ _ _ dm=>by
         rw[dm.primeFactors_mul,card_union_of_disjoint dm.disjoint_primeFactors,cC,bO];ring)
   _ ≤ ∏ p ∈ Q.primeFactors,bi (6/((p:O)^2)):=by
       apply aQ (fun _ _=>by positivity)
       intro p hp;rw[(bL.mp hp).1.primeFactors,card_singleton,pow_one,add_comm];exact Real.add_one_le_exp _
   _ = bi (6 * ∑ p ∈ Q.primeFactors,(1/(p:O)^2)):=by rw[← Real.exp_sum,aA];congr 1;apply ad rfl;intro p _;ring
   _ ≤ bi (6 * ∑ m ∈ Icc 1 M,(1/(m:O)^2)):=by
       apply Real.exp_le_exp.mpr
       apply b3 _ (by norm_num)
       apply ac
       · intro p hp
         rw[primeFactors_primorial]at hp;obtain⟨px,ku⟩:=Nat.mem_primesLE.mp hp;exact an.mpr ⟨ku.one_lt.le,px⟩
       · intro _ _ _;positivity
   _ ≤ bi 12:=by
       apply Real.exp_le_exp.mpr
       linarith [fW M]
lemma e9 {h:ℕ} (hh:1 ≤ h) :
 ∑ e ∈ (Icc 1 h).filter Squarefree,((e:O)/(e.totient:O))^2 ≤ bi 12*(h:O):=by
 let S:=(Icc 1 h).filter Squarefree
 calc ∑ e ∈ S,((e:O)/(e.totient:O))^2
     ≤ ∑ e ∈ S,∑ d ∈ e.divisors,(6:O)^d.primeFactors.card/(d:O):=ae fun e he=>ev (aa.mp he).2
   _ ≤ ∑ e ∈ S,∑ d ∈ S,(if d ∣ e then (6:O)^d.primeFactors.card/(d:O) else 0):=by
       apply ae
       intro e he;rw[← bc];apply ac
       · intro d hd
         have tW:=aa.mp he;have fX:=(bD.mp hd).1;have gC:1 ≤ e:=(an.mp tW.1).1;exact aa.mpr ⟨aa.mpr
           ⟨an.mpr ⟨Nat.pos_of_dvd_of_pos fX gC,(bU gC fX).trans (an.mp tW.1).2⟩,tW.2.squarefree_of_dvd fX⟩,fX⟩
       · intro _ _ _;positivity
   _ = ∑ d ∈ S,∑ e ∈ S,(if d ∣ e then (6:O)^d.primeFactors.card/(d:O) else 0):=aW
   _ ≤ ∑ d ∈ S,((6:O)^d.primeFactors.card/(d:O))*((h:O)/(d:O)):=by
       apply ae
       intro d hd;rw[← bc,aG,b5,cb];apply b3 _ (by positivity);have eP:0 < d:=(an.mp (aa.mp hd).1).1;have e1:(S.filter (fun e=>d ∣ e)).card ≤ h/d:=by
         have eE:Set.InjOn (fun e=>e/d) (S.filter (fun e=>d ∣ e)):=by
           intro a ha b hb go;dsimp at go;rw[← Nat.mul_div_cancel' (aa.mp ha).2,← Nat.mul_div_cancel' (aa.mp hb).2,go]
         have vP:(S.filter (fun e=>d ∣ e)).image (fun e=>e/d) ⊆ Icc 1 (h/d):=by
           intro k hk;obtain⟨e,he,rfl⟩:=av.mp hk;have tW:=an.mp (aa.mp (aa.mp he).1).1;have Nz:=(aa.mp he).2;exact an.mpr ⟨Nat.div_pos (bU tW.1 Nz) eP,Nat.div_le_div_right tW.2⟩
         calc (S.filter (fun e=>d ∣ e)).card
             = ((S.filter (fun e=>d ∣ e)).image (fun e=>e/d)).card:=(card_image_of_injOn eE).symm
           _ ≤ (Icc 1 (h/d)).card:=aj vP
           _ = h/d:=by simp
       refine (Nat.cast_le.mpr e1).trans ?_
       have Ec:(0:O) < d:=by exact_mod_cast eP
       rw[le_div_iff₀ Ec];exact_mod_cast Nat.div_mul_le_self h d
   _ = (h:O) * ∑ d ∈ S,(6:O)^d.primeFactors.card/((d:O)^2):=by rw[aA];apply ad rfl;intro d _;ring
   _ ≤ bi 12*(h:O):=by
       have _:=hh;rw[cb];exact b4
         (fJ S fun d hd=>(aa.mp hd).2) (by positivity)
lemma dC (S:Finset ℕ) {X:O} (hX:0 < X)
 (hS:∀ e ∈ S,Squarefree e ∧ X < (e:O)) :
 ∑ e ∈ S,(1/(e.totient:O)^2) ≤ (2*bi 12)/X:=by
 let D:=S.biUnion Nat.divisors;have uL:∀ d ∈ D,Squarefree d:=by
  intro d hd;obtain⟨e,he,Nz⟩:=aw.mp hd;exact (hS e he).1.squarefree_of_dvd (bD.mp Nz).1
 calc ∑ e ∈ S,(1/(e.totient:O)^2)
     = ∑ e ∈ S,((e:O)/(e.totient:O))^2/(e:O)^2:=by
       apply ad rfl;intro e he
       have N9:(e:O) ≠ 0:=by exact_mod_cast (hS e he).1.ne_zero
       field_simp
   _ ≤ ∑ e ∈ S,(∑ d ∈ e.divisors,(6:O)^d.primeFactors.card/(d:O))/(e:O)^2:=by
       apply ae;intro e he
       exact ci (ev (hS e he).1)
         (ca _)
   _ ≤ ∑ d ∈ D,((6:O)^d.primeFactors.card/(d:O)^3) * ∑ e ∈ S.filter (fun e=>d ∣ e),(1/((e/d:ℕ):O)^2):=by
       simp_rw [sum_div]
       have h1:∑ e ∈ S,∑ d ∈ e.divisors,((6:O)^d.primeFactors.card/(d:O))/(e:O)^2 ≤ ∑ e ∈ S,∑ d ∈ D,(if d ∣ e then ((6:O)^d.primeFactors.card/(d:O))/(e:O)^2 else 0):=by
         apply ae;intro e he
         rw[← bc];apply ac
         · intro d hd
           exact aa.mpr ⟨aw.mpr ⟨e,he,hd⟩,(bD.mp hd).1⟩
         · intro _ _ _;positivity
       refine h1.trans ?_
       rw[aW];apply ae;intro d _;rw[aA,bc];apply ae;intro e _;by_cases zm:d ∣ e
       · rw[cx zm,cx zm]
         have Ix:(e:O) = (d:O)*((e/d:ℕ):O):=by exact_mod_cast (Nat.mul_div_cancel' zm).symm
         rw[Ix];ring_nf;exact le_rfl
       · simp[zm]
   _ ≤ ∑ d ∈ D,((6:O)^d.primeFactors.card/(d:O)^3)*(2*(d:O)/X):=by
       apply ae;intro d hd
       apply b3 _ (by positivity)
       have eP:0 < d:=bK (uL d hd).ne_zero;have Ec:(0:O) < d:=by exact_mod_cast eP
       let M:=max 1 (⌊X/(d:O)⌋₊ + 1);have vd:1 ≤ M:=ct _ _;have R8:X/(d:O) < (M:O):=by
         have za:X/(d:O) < ((⌊X/(d:O)⌋₊ + 1:ℕ):O):=by push_cast;exact Nat.lt_floor_add_one (X/(d:O))
         exact za.trans_le (by exact_mod_cast cu 1 _)
       have eE:Set.InjOn (fun e=>e/d) (S.filter (fun e=>d ∣ e)):=by
         intro a ha b hb go;dsimp at go;rw[← Nat.mul_div_cancel' (aa.mp ha).2,← Nat.mul_div_cancel' (aa.mp hb).2,go]
       let Fn (k:ℕ):O:=1/(k:O)^2;change ∑ e ∈ S.filter (fun e=>d ∣ e),Fn (e/d) ≤ _
       rw[← aJ eE];refine (fy _ vd ?_).trans ?_
       · intro k hk
         obtain⟨e,he,rfl⟩:=av.mp hk;have tW:=aa.mp he;have Un:X < (e:O):=(hS e tW.1).2;have o3:1 ≤ e/d:=Nat.div_pos (bU (bK (hS e tW.1).1.ne_zero) tW.2) eP;have wM:⌊X/(d:O)⌋₊ + 1 ≤ e/d:=by
           have gA:X/(d:O) < ((e/d:ℕ):O):=by
             rw[div_lt_iff₀ Ec];have:((e/d:ℕ):O)*(d:O) = (e:O):=by exact_mod_cast Nat.div_mul_cancel tW.2
             linarith
           exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr gA)
         exact max_le o3 wM
       · have r3:(0:O) < M:=by exact_mod_cast vd
         rw[div_le_div_iff₀ r3 hX];have:=(div_lt_iff₀ Ec).mp R8;nlinarith
   _ = (2/X) * ∑ d ∈ D,(6:O)^d.primeFactors.card/(d:O)^2:=by
       rw[aA];apply ad rfl;intro d hd;have sg:(d:O) ≠ 0:=by exact_mod_cast (uL d hd).ne_zero
       field_simp
   _ ≤ (2*bi 12)/X:=by
       rw[show (2*bi 12)/X = (2/X)*bi 12 by ring]
       exact b3 (fJ D uL) (by positivity)
lemma ki {ε:O} (lg:0 < ε) :
 ∃ f3:O,0 < f3 ∧ ∀ (K:ℕ),0 < K → ∀ (X:O),0 < X → ∑ T ∈ K.divisors.filter (fun T:ℕ=>Squarefree T ∧ X < (T:O)),(((T:O)/(T.totient:O))^2/(T:O)) ≤ f3*(K:O) ^ ε / bg X:=by
 let P0:ℕ:=⌊(5:O)^(1 / ε)⌋₊ + 2;let f3:O:=(5:O)^P0;refine ⟨f3,by positivity,fun K hK X hX=>?_⟩
 let R:ℕ:=∏ p ∈ K.primeFactors,p;have tY:Squarefree R:=by
   refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq=>?_)
     fun p hp=>(bL.mp hp).1.squarefree
   dsimp[Function.onFun];rw[← Nat.coprime_iff_isRelPrime];exact (Nat.coprime_primes (bL.mp hp).1
     (bL.mp hq).1).mpr hpq
 have D3:R ∣ K:=Nat.prod_primeFactors_dvd K;have Ha:(R:O) ≤ (K:O):=by exact_mod_cast bU hK D3
 have dr:(K.divisors.filter (fun T:ℕ=>Squarefree T ∧ X < (T:O))) ⊆
     R.divisors.filter (fun T:ℕ=>X < (T:O)):=by
   intro T hT;simp only[aa,bD]at hT ⊢;refine ⟨⟨?_,tY.ne_zero⟩,hT.2.2⟩;rw[← bH hT.2.1];apply prod_dvd_prod_of_subset;intro p hp;exact bL.mpr
     ⟨(bL.mp hp).1,(bL.mp hp).2.1.trans hT.1.1,hK.ne'⟩
 have E9:0 < bg X:=Real.sqrt_pos.mpr hX
 calc ∑ T ∈ K.divisors.filter (fun T:ℕ=>Squarefree T ∧ X < (T:O)),
       (((T:O)/(T.totient:O))^2/(T:O))
     ≤ ∑ T ∈ R.divisors.filter (fun T:ℕ=>X < (T:O)),(((T:O)/(T.totient:O))^2/(T:O)):=ac dr (fun _ _ _=>by positivity)
   _ ≤ ∑ T ∈ R.divisors.filter (fun T:ℕ=>X < (T:O)),(((T:O)/(T.totient:O))^2/(bg X*bg (T:O))):=by
       apply ae;intro T hT
       have Qb:X < (T:O):=(aa.mp hT).2;have y5:(0:O) < T:=hX.trans Qb;have eD:bg X*bg (T:O) ≤ (T:O):=by
         calc bg X*bg (T:O)
             ≤ bg (T:O)*bg (T:O):=b4 (bu Qb.le) (bz _)
           _ = (T:O):=Real.mul_self_sqrt y5.le
       exact cj (by positivity) (mul_pos E9 (Real.sqrt_pos.mpr y5)) eD
   _ ≤ (1/bg X) * ∑ T ∈ R.divisors,(((T:O)/(T.totient:O))^2/bg (T:O)):=by
       have rn:∀ T:ℕ,((T:O)/(T.totient:O))^2/(bg X*bg (T:O)) = (1/bg X)*(((T:O)/(T.totient:O))^2/bg (T:O)):=by intro T;ring
       simp_rw [rn,← aA]
       exact b3
         (ac (ak _ _) fun _ _ _=>by positivity)
         (by positivity)
   _ = (1/bg X) * ∏ p ∈ R.primeFactors,(1+((p:O)/(p.totient:O))^2/bg (p:O)):=by
       congr 1
       exact cY tY _ (by simp) (fun a b _ dm=>by
         rw[bV dm,bO,bO,bv (bG a)];ring)
   _ ≤ (1/bg X)*(f3*(R:O) ^ ε):=by
       apply b3 _ (by positivity)
       have dZ:R.primeFactors = (R.primeFactors.filter (· ≤ P0)) ∪ (R.primeFactors.filter (P0 < ·)):=by
         ext p;simp only[bd,aa];constructor
         · intro hp;by_cases h:p ≤ P0;exact Or.inl ⟨hp,h⟩;exact Or.inr ⟨hp,by omega⟩
         · rintro (⟨hp,_⟩ | ⟨hp,_⟩) <;> exact hp
       have fs:Disjoint (R.primeFactors.filter (· ≤ P0)) (R.primeFactors.filter (P0 < ·)):=disjoint_filter.mpr fun _ _ h1 h2=>by omega
       rw[dZ,aO fs];have C9:∏ p ∈ R.primeFactors.filter (· ≤ P0),(1+((p:O)/(p.totient:O))^2/bg (p:O)) ≤ f3:=by
         calc ∏ p ∈ R.primeFactors.filter (· ≤ P0),
               (1+((p:O)/(p.totient:O))^2/bg (p:O))
             ≤ ∏ _p ∈ R.primeFactors.filter (· ≤ P0),(5:O):=by
               apply aQ (fun _ _=>by positivity)
               intro p hp;have ku:=(bL.mp (aa.mp hp).1).1;rw[Nat.totient_prime ku,bQ ku.one_lt.le,bR];have M9:(1:O) ≤ bg (p:O):=by
                 rw[← Real.sqrt_one];exact bu (by exact_mod_cast ku.one_lt.le)
               have Pp:((p:O)/((p:O) - 1))^2 ≤ 4:=by
                 have fA:(2:O) ≤ p:=by exact_mod_cast ku.two_le
                 have h1:(p:O)/((p:O) - 1) ≤ 2:=(div_le_iff₀ (by linarith)).mpr (by linarith);nlinarith [co (bG p) (show (0:O) ≤ (p:O)-1 by linarith)]
               have ij:((p:O)/((p:O) - 1))^2/bg (p:O) ≤ 4:=(div_le_iff₀ (by linarith)).mpr (by nlinarith);linarith
           _ = (5:O)^(R.primeFactors.filter (· ≤ P0)).card:=aP _
           _ ≤ (5:O)^P0:=by
               apply pow_le_pow_right₀ (by norm_num)
               have Hy:R.primeFactors.filter (· ≤ P0) ⊆ Icc 1 P0:=by
                 intro p hp;exact an.mpr ⟨(bL.mp (aa.mp hp).1).1.pos,(aa.mp hp).2⟩
               exact (aj Hy).trans (by simp)
       have pS:∏ p ∈ R.primeFactors.filter (P0 < ·),(1+((p:O)/(p.totient:O))^2/bg (p:O)) ≤ (R:O) ^ ε:=by
         calc ∏ p ∈ R.primeFactors.filter (P0 < ·),
               (1+((p:O)/(p.totient:O))^2/bg (p:O))
             ≤ ∏ p ∈ R.primeFactors.filter (P0 < ·),((p:O) ^ ε):=by
               apply aQ (fun _ _=>by positivity)
               intro p hp;have ku:=(bL.mp (aa.mp hp).1).1;have K8:P0 < p:=(aa.mp hp).2;rw[Nat.totient_prime ku,bQ ku.one_lt.le,bR];have fA:(2:O) ≤ p:=by exact_mod_cast ku.two_le
               have M9:(1:O) ≤ bg (p:O):=by rw[← Real.sqrt_one];exact bu (by linarith)
               have Pp:((p:O)/((p:O) - 1))^2/bg (p:O) ≤ 4:=by
                 have h1:(p:O)/((p:O) - 1) ≤ 2:=(div_le_iff₀ (by linarith)).mpr (by linarith);have h2:((p:O)/((p:O) - 1))^2 ≤ 4:=
                   by nlinarith [co (bG p) (show (0:O) ≤ (p:O)-1 by linarith)]
                 exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
               have wc:(5:O)^(1 / ε) < (p:O):=by
                 have:(5:O)^(1 / ε) < (P0:O):=by
                   dsimp[P0];push_cast;linarith [Nat.lt_floor_add_one ((5:O)^(1 / ε))]
                 exact this.trans (by exact_mod_cast K8)
               have h5:(5:O) ≤ (p:O) ^ ε:=by
                 have iH:=br (by positivity) wc.le lg.le;rwa[← bk (by norm_num),one_div_mul_cancel lg.ne',Real.rpow_one]at iH
               linarith
           _ ≤ ∏ p ∈ R.primeFactors,((p:O) ^ ε):=by
               apply prod_le_prod_of_subset_of_one_le (ak _ _)
               · intro p _
                 exact bm (bG p) _
               · intro p hp _
                 exact bt
                   (by exact_mod_cast (bL.mp hp).1.one_lt.le) lg.le
           _ = (∏ p ∈ R.primeFactors,(p:O)) ^ ε:=Real.finsetProd_rpow _ _ (fun _ _=>bG _) ε
           _ = (R:O) ^ ε:=by rw[← Nat.cast_prod,bH tY]
       exact cm C9 pS (ag fun _ _=>by positivity) (by positivity)
   _ ≤ f3*(K:O) ^ ε / bg X:=by
       have Ta:(R:O) ^ ε ≤ (K:O) ^ ε:=br (bG R) Ha lg.le;rw[one_div_mul_eq_div];exact ci (b3 Ta (by positivity)) E9.le
def c3 (θ:O):ℂ:=Complex.exp ((↑(2*Real.pi * θ):ℂ)*Complex.I)
lemma fB:c3 0 = 1:=by simp[c3]
lemma eI (a b:O):c3 (a+b) = c3 a*c3 b:=by
 unfold c3;rw[← Complex.exp_add];push_cast;ring_nf
lemma im (a:O):c3 (-a) = starRingEnd ℂ (c3 a):=by
 unfold c3;rw[← Complex.exp_conj];congr 1;push_cast;simp only[map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I];ring
lemma kT (a:O):‖c3 a‖ = 1:=by
 unfold c3;exact Complex.norm_exp_ofReal_mul_I _
lemma ic (m:ℤ):c3 (m:O) = 1:=by
 unfold c3;have:(↑(2*Real.pi*(m:O)):ℂ)*Complex.I = (m:ℂ)*(2*↑Real.pi*Complex.I):=by push_cast;ring
 rw[this];exact Complex.exp_int_mul_two_pi_mul_I m
lemma hO (θ:O) (m:ℤ):c3 (θ + (m:O)) = c3 θ:=by rw[eI,ic,cz]
lemma kR {a b:ℚ} (h:(a - b).den = 1) (n:ℤ) :
 c3 ((n:O)*(a:O)) = c3 ((n:O)*(b:O)):=by
 have hz:((a - b).num:ℚ) = a - b:=Rat.coe_int_num_of_den_eq_one h;have hR:(a:O) = (b:O)+((a - b).num:O):=by
  have hq:a = b+(a - b).num:=by linarith
  exact_mod_cast hq
 rw[hR,mul_add];have K5:(n:O)*((a - b).num:O) = ((n*(a - b).num:ℤ):O):=by push_cast;ring
 rw[K5,hO]
def cH (θ:O):O:=|θ - (round θ:O)|
lemma fe (θ:O):0 ≤ cH θ:=cE _
lemma eO (θ:O) (z:ℤ):cH θ ≤ |θ - (z:O)|:=by
 unfold cH;by_cases hz:z = round θ
 · subst hz;exact le_rfl
 · have jf:(1:ℤ) ≤ |round θ - z|:=Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hz))
   have L6:(1:O) ≤ |(round θ:O) - (z:O)|:=by
    have:((1:ℤ):O) ≤ ((|round θ - z|:ℤ):O):=by exact_mod_cast jf
    simpa only[Int.cast_one,Int.cast_abs,Int.cast_sub]using this
   have rK:|(round θ:O) - (z:O)| ≤ |(round θ:O) - θ| + |θ - (z:O)|:=abs_sub_le _ _ _;rw[abs_sub_comm (round θ:O) θ]at rK;have hr:=abs_sub_round θ;linarith
lemma eF (θ:O) (m:ℤ):cH (θ + (m:O)) = cH θ:=by
 apply le_antisymm
 · calc cH (θ + (m:O)) ≤ |(θ + (m:O)) - ((round θ + m:ℤ):O)|:=
         eO _ _
     _ = cH θ:=by unfold cH;push_cast;ring_nf
 · calc cH θ = cH ((θ + (m:O))+((-m:ℤ):O)):=by push_cast;ring_nf
     _ ≤ |((θ + (m:O))+((-m:ℤ):O)) - ((round (θ + (m:O)) - m:ℤ):O)|:=eO _ _
     _ = cH (θ + (m:O)):=by unfold cH;push_cast;ring_nf
lemma jE (a b:O):cH (a+b) ≤ cH a+cH b:=by
 calc cH (a+b) ≤ |(a+b) - ((round a+round b:ℤ):O)|:=
       eO _ _
   _ = |(a - (round a:O))+(b - (round b:O))|:=by push_cast;ring_nf
   _ ≤ cH a+cH b:=abs_add_le _ _
lemma fn (m n:ℕ) :
 cH ((m:O)/(n:O)) = ((min (m % n) (n - m % n):ℕ):O)/(n:O):=
 abs_sub_round_div_natCast_eq
lemma ec (θ:O) :
 2*cH θ ≤ ‖c3 θ - 1‖:=by
 let u:=θ - (round θ:O);have dd:c3 θ = c3 u:=by
  have:θ = u+(round θ:O):=by dsimp[u];ring
  rw[this,hO]
 rw[dd];have wv:‖c3 u - 1‖ ^ 2 = (2*Real.sin (Real.pi * |u|))^2:=by
  unfold c3;rw[Complex.exp_ofReal_mul_I];have dr:(↑(Real.cos (2*Real.pi*u))+↑(Real.sin (2*Real.pi*u))*Complex.I) - 1 = ↑(Real.cos (2*Real.pi*u) - 1)+↑(Real.sin (2*Real.pi*u))*Complex.I:=by push_cast;ring
  rw[dr,Complex.norm_add_mul_I,Real.sq_sqrt (by positivity)];have Uz:=Real.sin_sq_add_cos_sq (2*Real.pi*u);have Qt:Real.cos (2*Real.pi*u) = 1 - 2*Real.sin (Real.pi*u)^2:=by
    rw[show 2*Real.pi*u = 2*(Real.pi*u) by ring,Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi*u)]
  have uD:Real.sin (Real.pi * |u|)^2 = Real.sin (Real.pi*u)^2:=by
    rcases le_or_gt 0 u with hu | hu
    · rw[b8 hu]
    · rw[abs_of_neg hu,mul_neg,Real.sin_neg,neg_sq]
  rw[cB,uD];nlinarith
 have zo:|u| ≤ 1/2:=abs_sub_round θ;have q7:0 ≤ Real.pi * |u|:=b7 Real.pi_pos.le (cE u);have Q9:Real.pi * |u| ≤ Real.pi/2:=by nlinarith [Real.pi_pos]
 have yK:0 ≤ Real.sin (Real.pi * |u|):=Real.sin_nonneg_of_nonneg_of_le_pi q7 (by linarith [Real.pi_pos]);have u7:‖c3 u - 1‖ = 2*Real.sin (Real.pi * |u|):=by
   have:=cg bg wv;rwa[bw (norm_nonneg _),bw (by positivity)]at this
 rw[u7];have P8:(Real.pi * |u|)^2 ≤ 3:=by
   have J8:Real.pi < 3.15:=Real.pi_lt_d2;have:Real.pi * |u| ≤ 1.6:=by linarith
   nlinarith
 have Jy:|u| ≤ Real.sin (Real.pi * |u|):=by
   have Q2:=Real.sin_ge_sub_cube q7;have Ss:3 < Real.pi:=Real.pi_gt_three;nlinarith
 change 2 * |u| ≤ _;linarith
def cX (h:ℕ) (θ:O):O:=if cH θ * (h:O) ≤ 1 then (h:O) else 1/cH θ
lemma dc (h:ℕ) (θ:O):0 ≤ cX h θ:=by
 unfold cX;split_ifs
 · exact bG h
 · exact co b9 (fe θ)
lemma eg (h:ℕ) (θ:O):cX h θ ≤ (h:O):=by
 unfold cX;split_ifs with hcond
 · exact le_rfl
 · push Not at hcond
   have hd:0 < cH θ:=by
    by_contra eD;push Not at eD
    have:cH θ = 0:=le_antisymm eD (fe θ);rw[this,zero_mul]at hcond;linarith
   exact (div_le_iff₀ hd).mpr (by linarith)
lemma fo (h:ℕ) (θ:O) (hd:0 < cH θ) :
 cX h θ ≤ 1/cH θ:=by
 unfold cX;split_ifs with hcond
 · exact (le_div_iff₀ hd).mpr (by linarith)
 · exact le_rfl
lemma l2 (h:ℕ) (θ:O) (m:ℤ):cX h (θ + (m:O)) = cX h θ:=by simp only[cX,eF]
lemma gD {h:ℕ} (hh:1 ≤ h) (θ:O) :
 cX h θ = 1/max (1/(h:O)) (cH θ):=by
 have q8:(0:O) < h:=by exact_mod_cast hh
 unfold cX;split_ifs with hcond
 · have eD:cH θ ≤ 1/(h:O):=(le_div_iff₀ q8).mpr (by linarith)
   rw[max_eq_left eD,one_div_one_div]
 · push Not at hcond
   have gA:1/(h:O) < cH θ:=(div_lt_iff₀ q8).mpr (by linarith);rw[max_eq_right gA.le]
lemma h9 {h:ℕ} (hh:1 ≤ h) (α β:O) :
 cX h α * cX h β ≤ cX h (α + β)*(cX h α + cX h β):=by
 have q8:(0:O) < h:=by exact_mod_cast hh
 rw[gD hh α,gD hh β,gD hh (α + β)];let ua:=max (1/(h:O)) (cH α);let ub:=max (1/(h:O)) (cH β);let Pa:=max (1/(h:O)) (cH (α + β));have xY:0 < ua:=lt_of_lt_of_le (by positivity) (ct _ _);have Eh:0 < ub:=lt_of_lt_of_le (by positivity) (ct _ _);have Pj:0 < Pa:=lt_of_lt_of_le (by positivity) (ct _ _);have eD:Pa ≤ ua+ub:=by
   refine max_le ?_ ?_
   · have h1:1/(h:O) ≤ ua:=ct _ _
     linarith
   · exact (jE α β).trans (cp (cu _ _) (cu _ _))
 change (1/ua)*(1/ub) ≤ (1/Pa)*(1/ua+1/ub);rw[one_div_mul_one_div,div_add_div _ _ xY.ne' Eh.ne',cc,cz,one_div_mul_eq_div,div_div,div_le_div_iff₀ (mul_pos xY Eh) (mul_pos (mul_pos xY Eh) Pj)];rw[cc,cb (ub+ua)];exact b3 (by linarith only[eD]) (mul_pos xY Eh).le
lemma jr {a b:ℤ} {L:ℕ} (e1:(Icc a b).card ≤ L) (θ:O) :
 ‖∑ n ∈ Icc a b,c3 ((n:O) * θ)‖ ≤ cX L θ:=by
 have zu:‖∑ n ∈ Icc a b,c3 ((n:O) * θ)‖ ≤ (L:O):=by
  calc ‖∑ n ∈ Icc a b,c3 ((n:O) * θ)‖
      ≤ ∑ n ∈ Icc a b,‖c3 ((n:O) * θ)‖:=norm_sum_le _ _
    _ = ∑ _n ∈ Icc a b,(1:O):=ad rfl fun n _=>kT _
    _ = ((Icc a b).card:O):=by rw[aG,b5,cz]
    _ ≤ (L:O):=by exact_mod_cast e1
 unfold cX;split_ifs with hcond
 · exact zu
 · push Not at hcond
   have hd:0 < cH θ:=by
    by_contra eD;push Not at eD
    have:cH θ = 0:=le_antisymm eD (fe θ);rw[this,zero_mul]at hcond;linarith
   by_cases go:a ≤ b
   · obtain⟨k,hk⟩:∃ k:ℕ,b = a+k:=⟨(b - a).toNat,by omega⟩
     rw[hk];clear hk e1 zu go b;have p3:(c3 θ - 1)*(∑ n ∈ Icc a (a+(k:ℤ)),c3 ((n:O) * θ)) = c3 (((a+(k:ℤ)+1:ℤ):O) * θ) - c3 ((a:O) * θ):=by
       induction k with
       | zero=>
         simp only[Nat.cast_zero,add_zero,Icc_self,aM];rw[sub_mul,cc,cb (c3 θ),← eI];congr 1;push_cast;ring
       | succ k ih=>
         have Mr:Icc a (a+((k+1:ℕ):ℤ)) = insert (a+((k+1:ℕ):ℤ)) (Icc a (a+(k:ℤ))):=by ext x;simp only[an,ar];omega
         rw[Mr,aL (by simp),mul_add,ih];have uz:(c3 θ - 1)*c3 (((a+((k+1:ℕ):ℤ):ℤ):O) * θ) = c3 (((a+((k+1:ℕ):ℤ)+1:ℤ):O) * θ) -
               c3 (((a+(k:ℤ)+1:ℤ):O) * θ):=by
           rw[sub_mul,cc,cb (c3 θ),← eI];congr 1
           · congr 1;push_cast;ring
           · congr 1;push_cast;ring
         rw[uz];ring
     have gW:2*cH θ * ‖∑ n ∈ Icc a (a+(k:ℤ)),c3 ((n:O) * θ)‖ ≤ 2:=by
       calc 2*cH θ * ‖∑ n ∈ Icc a (a+(k:ℤ)),c3 ((n:O) * θ)‖
           ≤ ‖c3 θ - 1‖ * ‖∑ n ∈ Icc a (a+(k:ℤ)),c3 ((n:O) * θ)‖:=b4 (ec θ) (norm_nonneg _)
         _ = ‖(c3 θ - 1) * ∑ n ∈ Icc a (a+(k:ℤ)),c3 ((n:O) * θ)‖:=(norm_mul _ _).symm
         _ = ‖c3 (((a+(k:ℤ)+1:ℤ):O) * θ) - c3 ((a:O) * θ)‖:=by rw[p3]
         _ ≤ ‖c3 (((a+(k:ℤ)+1:ℤ):O) * θ)‖ + ‖c3 ((a:O) * θ)‖:=norm_sub_le _ _
         _ = 2:=by rw[kT,kT];norm_num
     rw[le_div_iff₀ hd];linarith
   · rw[Icc_eq_empty go,aH,norm_zero]
     exact co b9 hd.le
def de (h:ℕ) (θ:O):ℂ:=∑ n ∈ Icc 1 h,c3 ((n:O) * θ)
lemma tw (h:ℕ):de h 0 = (h:ℂ):=by
 unfold de;simp[fB]
lemma v8 (h:ℕ) (θ:O):de h (-θ) = starRingEnd ℂ (de h θ):=by
 unfold de;rw[map_sum];apply ad rfl;intro n _;rw[mul_neg,im]
lemma lG (h:ℕ) {a b:ℚ} (go:(a - b).den = 1) :
 de h (a:O) = de h (b:O):=by
 unfold de;apply ad rfl;intro n _;exact_mod_cast kR go (n:ℤ)
lemma fU (h:ℕ) (θ:O):‖de h θ‖ ≤ cX h θ:=by
 by_cases hh:h = 0
 · subst hh;simp[de,cX]
 · have jB:de h θ = ∑ n ∈ Icc (1:ℤ) (h:ℤ),c3 ((n:O) * θ):=by
    unfold de;refine a7 (fun (n:ℕ) _=>(n:ℤ)) ?_ ?_ ?_ ?_
    · intro n hn;simp only[an]at hn ⊢;exact ⟨by exact_mod_cast hn.1,by exact_mod_cast hn.2⟩
    · intro a _ b _ h;exact Int.ofNat.inj h
    · intro z hz
      simp only[an]at hz;exact ⟨z.toNat,an.mpr ⟨by omega,by omega⟩,Int.toNat_of_nonneg (by omega)⟩
    · intro n _;simp
   rw[jB];apply jr;rw[Int.card_Icc];omega
lemma k8 (m0 d:ℕ) (Jk:1 ≤ m0) :
 ∑ r ∈ Icc (m0+1) (m0+d),(1/(r:O)) ≤ bh ((m0+d:ℕ):O) - bh (m0:O):=by
 induction d with
 | zero=>simp
 | succ d ih=>
   rw[show m0+(d+1) = (m0+d)+1 by omega,sum_Icc_succ_top (by omega:m0+1 ≤ m0+d+1)]
   refine (cp ih le_rfl).trans ?_
   have y7:(0:O) < ((m0+d:ℕ):O):=by exact_mod_cast (by omega:0 < m0+d)
   have yP:(0:O) < ((m0+d+1:ℕ):O):=by exact_mod_cast (by omega:0 < m0+d+1)
   have Eq:1/((m0+d+1:ℕ):O) ≤ bh ((m0+d+1:ℕ):O) - bh ((m0+d:ℕ):O):=by
     have dr:=Real.log_le_sub_one_of_pos (div_pos y7 yP);rw[Real.log_div y7.ne' yP.ne']at dr;have Hf:((m0+d:ℕ):O)/((m0+d+1:ℕ):O) - 1 = - (1/((m0+d+1:ℕ):O)):=by push_cast;field_simp;ring
     linarith
   linarith
lemma mM {q h:ℕ} (hq:2 ≤ q) (hh:1 ≤ h) :
 ∑ a ∈ Ico 1 q,cX h ((a:O)/(q:O)) ≤ (q:O)*(4+2*bh (h:O)):=by
 have rQ:(0:O) < q:=by positivity
 have q8:(0:O) < h:=by exact_mod_cast hh
 let el:=(Ico 1 q).filter (fun a=>min a (q - a) ≤ q/h)
 let e0:=(Ico 1 q).filter (fun a=>q/h < min a (q - a))
 have dZ:Ico 1 q = el ∪ e0:=by
   ext a;simp only[el,e0,bd,aa];constructor
   · intro ha;by_cases h:min a (q - a) ≤ q/h;exact Or.inl ⟨ha,h⟩;exact Or.inr ⟨ha,by omega⟩
   · rintro (⟨ha,_⟩ | ⟨ha,_⟩) <;> exact ha
 have fs:Disjoint el e0:=disjoint_filter.mpr fun _ _ h1 h2=>by omega
 rw[dZ,aK fs];have oQ:∑ a ∈ el,cX h ((a:O)/(q:O)) ≤ 2*(q:O):=by
   by_cases xC:q/h = 0
   · have sW:el = ∅:=by
       ext a;simp only[el,aa,ao,notMem_empty,iff_false]
       rintro ⟨⟨jn,ss⟩,gM⟩
       rw[xC]at gM
       have:1 ≤ min a (q - a):=le_min jn (by omega);omega
     rw[sW,aH];positivity
   · have e1:el.card ≤ 2*(q/h):=by
       have dr:el ⊆ Icc 1 (q/h) ∪ Icc (q - q/h) (q - 1):=by
         intro a ha;obtain⟨⟨jn,ss⟩,gM⟩:=aa.mp ha |>.imp ao.mp id;rcases min_cases a (q - a) with ⟨_,eD⟩ | ⟨_,eD⟩
         · exact bd.mpr (Or.inl (an.mpr ⟨jn,by omega⟩))
         · exact bd.mpr (Or.inr (an.mpr ⟨by omega,by omega⟩))
       calc el.card ≤ (Icc 1 (q/h) ∪ Icc (q - q/h) (q - 1)).card:=aj dr
         _ ≤ (Icc 1 (q/h)).card+(Icc (q - q/h) (q - 1)).card:=card_union_le _ _
         _ ≤ (q/h)+(q/h):=by
             have Fo:q/h ≤ q:=Nat.div_le_self q h;rw[Nat.card_Icc,Nat.card_Icc,Nat.sub_add_cancel (by omega:1 ≤ q),Nat.sub_sub_self Fo,Nat.add_sub_cancel]
         _ = 2*(q/h):=by omega
     calc ∑ a ∈ el,cX h ((a:O)/(q:O))
         ≤ ∑ _a ∈ el,(h:O):=ae fun a _=>eg h _
       _ = (el.card:O)*(h:O):=by rw[aG,b5]
       _ ≤ ((2*(q/h):ℕ):O)*(h:O):=b4 (Nat.cast_le.mpr e1) q8.le
       _ = 2*(((q/h*h:ℕ):O)):=by push_cast;ring
       _ ≤ 2*(q:O):=b3 (by exact_mod_cast Nat.div_mul_le_self q h)
           (by norm_num)
 have jP:∑ a ∈ e0,cX h ((a:O)/(q:O)) ≤ (q:O)*(2+2*bh (h:O)):=by
   let m0:=q/h+1;let M0:=min (q/2) (h*m0);have iQ:1 ≤ m0:=Nat.le_add_left 1 (q/h);have rN:∀ a ∈ e0,min a (q - a) ∈ Icc m0 M0:=by
     intro a ha;have eK:=ao.mp (aa.mp ha).1;have tz:=(aa.mp ha).2;have sR:min a (q - a) ≤ q/2:=by rcases min_cases a (q - a) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
     have xf:q/2 ≤ h*m0:=by
       dsimp[m0];have:=Nat.lt_mul_div_succ q hh;omega
     exact an.mpr ⟨by omega,le_min sR (sR.trans xf)⟩
   have n8:∀ r ∈ Icc m0 M0,(e0.filter (fun a=>min a (q - a) = r)).card ≤ 2:=by
     intro r _;have dr:e0.filter (fun a=>min a (q - a) = r) ⊆ {r,q - r}:=by
       intro a ha;have dd:=(aa.mp ha).2;simp only[ar,au];rcases min_cases a (q - a) with ⟨h1,_⟩ | ⟨h1,_⟩
       · exact Or.inl (by omega)
       · have:=(ao.mp (aa.mp (aa.mp ha).1).1).2
         exact Or.inr (by omega)
     exact (aj dr).trans (card_le_two)
   calc ∑ a ∈ e0,cX h ((a:O)/(q:O))
       ≤ ∑ a ∈ e0,((q:O)/((min a (q - a):ℕ):O)):=by
         apply ae
         intro a ha;have eK:=ao.mp (aa.mp ha).1;have kc:1 ≤ min a (q - a):=le_min eK.1 (by omega);have jJ:cH ((a:O)/(q:O)) = ((min a (q - a):ℕ):O)/(q:O):=by rw[fn,bS eK.2]
         have eP:0 < cH ((a:O)/(q:O)):=by rw[jJ];exact div_pos (by exact_mod_cast kc) rQ
         refine (fo h _ eP).trans_eq ?_
         rw[jJ,one_div_div]
     _ = ∑ r ∈ Icc m0 M0,∑ a ∈ e0.filter (fun a=>min a (q - a) = r),((q:O)/((min a (q - a):ℕ):O)):=(aC rN _).symm
     _ ≤ ∑ r ∈ Icc m0 M0,2*((q:O)/(r:O)):=by
         apply ae;intro r hr
         have:∑ a ∈ e0.filter (fun a=>min a (q - a) = r),((q:O)/((min a (q - a):ℕ):O)) = ∑ _a ∈ e0.filter (fun a=>min a (q - a) = r),((q:O)/(r:O)):=ad rfl fun a ha=>by rw[(aa.mp ha).2]
         rw[this,aG,b5];exact b4 (by exact_mod_cast n8 r hr)
           (co rQ.le (bG r))
     _ = 2*(q:O) * ∑ r ∈ Icc m0 M0,(1/(r:O)):=by rw[aA];apply ad rfl;intro r _;ring
     _ ≤ 2*(q:O)*(1+bh (h:O)):=by
         apply b3 _ (by positivity)
         by_cases hM:m0 ≤ M0
         · have w8:(0:O) < m0:=by exact_mod_cast iQ
           have w7:Icc m0 M0 = insert m0 (Icc (m0+1) M0):=by ext x;simp only[an,ar];omega
           rw[w7,aL (by simp)];have h1:1/(m0:O) ≤ 1:=(div_le_one₀ w8).mpr (by exact_mod_cast iQ);have Ek:∑ r ∈ Icc (m0+1) M0,(1/(r:O)) ≤ bh (M0:O) - bh (m0:O):=by
             obtain⟨d,hd⟩:∃ d,M0 = m0+d:=⟨M0 - m0,by omega⟩
             rw[hd];exact k8 m0 d iQ
           have wq:(M0:O) ≤ (h:O)*(m0:O):=by
             have:M0 ≤ h*m0:=cs _ _;exact_mod_cast this
           have r3:(0:O) < M0:=by exact_mod_cast (iQ.trans hM)
           have zz:bh (M0:O) - bh (m0:O) ≤ bh (h:O):=by
             have:=log_le_log r3 wq;rw[log_mul q8.ne' w8.ne']at this;linarith
           linarith
         · rw[Icc_eq_empty hM,aH]
           have:0 ≤ bh (h:O):=log_nonneg (by exact_mod_cast hh);linarith
     _ = (q:O)*(2+2*bh (h:O)):=by ring
 have _:=hq;linarith
lemma dT {q h:ℕ} (hq:2 ≤ q) (hh:1 ≤ h) :
 ∑ a ∈ Ico 1 q,cX h ((a:O)/(q:O))^2 ≤ 8*(q:O)*min (q:O) (h:O):=by
 have rQ:(0:O) < q:=by positivity
 have q8:(0:O) < h:=by exact_mod_cast hh
 by_cases xC:q ≤ h
 · rw[cr (by exact_mod_cast xC)]
   let M0:=q/2;have rN:∀ a ∈ Ico 1 q,min a (q - a) ∈ Icc 1 M0:=by
     intro a ha;have eK:=ao.mp ha;exact an.mpr ⟨le_min eK.1 (by omega),by
       rcases min_cases a (q - a) with ⟨_,_⟩ | ⟨_,_⟩ <;> omega⟩
   have n8:∀ r ∈ Icc 1 M0,((Ico 1 q).filter (fun a=>min a (q - a) = r)).card ≤ 2:=by
     intro r _;have dr:(Ico 1 q).filter (fun a=>min a (q - a) = r) ⊆ {r,q - r}:=by
       intro a ha;have dd:=(aa.mp ha).2;have ss:=(ao.mp (aa.mp ha).1).2;simp only[ar,au];rcases min_cases a (q - a) with ⟨_,_⟩ | ⟨_,_⟩
       · exact Or.inl (by omega)
       · exact Or.inr (by omega)
     exact (aj dr).trans card_le_two
   calc ∑ a ∈ Ico 1 q,cX h ((a:O)/(q:O))^2
       ≤ ∑ a ∈ Ico 1 q,((q:O)/((min a (q - a):ℕ):O))^2:=by
         apply ae;intro a ha
         have eK:=ao.mp ha;have kc:1 ≤ min a (q - a):=le_min eK.1 (by omega);have jJ:cH ((a:O)/(q:O)) = ((min a (q - a):ℕ):O)/(q:O):=by rw[fn,bS eK.2]
         have eP:0 < cH ((a:O)/(q:O)):=by rw[jJ];exact div_pos (by exact_mod_cast kc) rQ
         have eD:=fo h _ eP;rw[jJ,one_div_div]at eD;exact pow_le_pow_left₀ (dc h _) eD 2
     _ = ∑ r ∈ Icc 1 M0,∑ a ∈ (Ico 1 q).filter (fun a=>min a (q - a) = r),((q:O)/((min a (q - a):ℕ):O))^2:=(aC rN _).symm
     _ ≤ ∑ r ∈ Icc 1 M0,2*((q:O)^2*(1/(r:O)^2)):=by
         apply ae;intro r hr
         have:∑ a ∈ (Ico 1 q).filter (fun a=>min a (q - a) = r),((q:O)/((min a (q - a):ℕ):O))^2 = ∑ _a ∈ (Ico 1 q).filter (fun a=>min a (q - a) = r),((q:O)^2*(1/(r:O)^2)):=ad rfl fun a ha=>by rw[(aa.mp ha).2,div_pow,mul_one_div]
         rw[this,aG,b5];exact b4 (by exact_mod_cast n8 r hr) (by positivity)
     _ = 2*(q:O)^2 * ∑ r ∈ Icc 1 M0,(1/(r:O)^2):=by rw[aA];apply ad rfl;intro r _;ring
     _ ≤ 2*(q:O)^2*2:=b3 (fW M0) (by positivity)
     _ ≤ 8*(q:O)*(q:O):=by nlinarith
 · push Not at xC
   rw[cq (by exact_mod_cast xC.le)];let el:=(Ico 1 q).filter (fun a=>min a (q - a) ≤ q/h)
   let e0:=(Ico 1 q).filter (fun a=>q/h < min a (q - a))
   have dZ:Ico 1 q = el ∪ e0:=by
     ext a;simp only[el,e0,bd,aa];constructor
     · intro ha;by_cases h:min a (q - a) ≤ q/h;exact Or.inl ⟨ha,h⟩;exact Or.inr ⟨ha,by omega⟩
     · rintro (⟨ha,_⟩ | ⟨ha,_⟩) <;> exact ha
   have fs:Disjoint el e0:=disjoint_filter.mpr fun _ _ h1 h2=>by omega
   rw[dZ,aK fs];have e1:el.card ≤ 2*(q/h):=by
     have dr:el ⊆ Icc 1 (q/h) ∪ Icc (q - q/h) (q - 1):=by
       intro a ha;have eK:=ao.mp (aa.mp ha).1;have gM:=(aa.mp ha).2;rcases min_cases a (q - a) with ⟨_,_⟩ | ⟨_,_⟩
       · exact bd.mpr (Or.inl (an.mpr ⟨eK.1,by omega⟩))
       · exact bd.mpr (Or.inr (an.mpr ⟨by omega,by omega⟩))
     calc el.card ≤ (Icc 1 (q/h) ∪ Icc (q - q/h) (q - 1)).card:=aj dr
       _ ≤ (Icc 1 (q/h)).card+(Icc (q - q/h) (q - 1)).card:=card_union_le _ _
       _ ≤ (q/h)+(q/h):=by
           have Fo:q/h ≤ q:=Nat.div_le_self q h;rw[Nat.card_Icc,Nat.card_Icc,Nat.sub_add_cancel (by omega:1 ≤ q),Nat.sub_sub_self Fo,Nat.add_sub_cancel]
       _ = 2*(q/h):=by omega
   have oQ:∑ a ∈ el,cX h ((a:O)/(q:O))^2 ≤ 2*(q:O)*(h:O):=by
     calc ∑ a ∈ el,cX h ((a:O)/(q:O))^2
         ≤ ∑ _a ∈ el,(h:O)^2:=ae fun a _=>pow_le_pow_left₀ (dc h _) (eg h _) 2
       _ = (el.card:O)*(h:O)^2:=by rw[aG,b5]
       _ ≤ ((2*(q/h):ℕ):O)*(h:O)^2:=b4 (Nat.cast_le.mpr e1) (ca _)
       _ = 2*(((q/h*h:ℕ):O))*(h:O):=by push_cast;ring
       _ ≤ 2*(q:O)*(h:O):=by
           have:((q/h*h:ℕ):O) ≤ (q:O):=by exact_mod_cast Nat.div_mul_le_self q h
           nlinarith
   let m0:=q/h+1;let M0:=q/2;have iQ:1 ≤ m0:=by omega
   have rN:∀ a ∈ e0,min a (q - a) ∈ Icc m0 M0:=by
     intro a ha;have eK:=ao.mp (aa.mp ha).1;have tz:=(aa.mp ha).2;exact an.mpr ⟨by omega,by
       rcases min_cases a (q - a) with ⟨_,_⟩ | ⟨_,_⟩ <;> omega⟩
   have n8:∀ r ∈ Icc m0 M0,(e0.filter (fun a=>min a (q - a) = r)).card ≤ 2:=by
     intro r _;have dr:e0.filter (fun a=>min a (q - a) = r) ⊆ {r,q - r}:=by
       intro a ha;have dd:=(aa.mp ha).2;have ss:=(ao.mp (aa.mp (aa.mp ha).1).1).2;simp only[ar,au];rcases min_cases a (q - a) with ⟨_,_⟩ | ⟨_,_⟩
       · exact Or.inl (by omega)
       · exact Or.inr (by omega)
     exact (aj dr).trans card_le_two
   have jP:∑ a ∈ e0,cX h ((a:O)/(q:O))^2 ≤ 4*(q:O)*(h:O):=by
     calc ∑ a ∈ e0,cX h ((a:O)/(q:O))^2
         ≤ ∑ a ∈ e0,((q:O)/((min a (q - a):ℕ):O))^2:=by
           apply ae;intro a ha
           have eK:=ao.mp (aa.mp ha).1;have kc:1 ≤ min a (q - a):=le_min eK.1 (by omega);have jJ:cH ((a:O)/(q:O)) = ((min a (q - a):ℕ):O)/(q:O):=by rw[fn,bS eK.2]
           have eP:0 < cH ((a:O)/(q:O)):=by rw[jJ];exact div_pos (by exact_mod_cast kc) rQ
           have eD:=fo h _ eP;rw[jJ,one_div_div]at eD;exact pow_le_pow_left₀ (dc h _) eD 2
       _ = ∑ r ∈ Icc m0 M0,∑ a ∈ e0.filter (fun a=>min a (q - a) = r),((q:O)/((min a (q - a):ℕ):O))^2:=(aC rN _).symm
       _ ≤ ∑ r ∈ Icc m0 M0,2*((q:O)^2*(1/(r:O)^2)):=by
           apply ae;intro r hr
           have:∑ a ∈ e0.filter (fun a=>min a (q - a) = r),((q:O)/((min a (q - a):ℕ):O))^2 = ∑ _a ∈ e0.filter (fun a=>min a (q - a) = r),((q:O)^2*(1/(r:O)^2)):=ad rfl fun a ha=>by rw[(aa.mp ha).2,div_pow,mul_one_div]
           rw[this,aG,b5];exact b4 (by exact_mod_cast n8 r hr) (by positivity)
       _ = 2*(q:O)^2 * ∑ r ∈ Icc m0 M0,(1/(r:O)^2):=by rw[aA];apply ad rfl;intro r _;ring
       _ ≤ 2*(q:O)^2*(2/(m0:O)):=b3
             (fy _ iQ fun r hr=>(an.mp hr).1) (by positivity)
       _ ≤ 4*(q:O)*(h:O):=by
           have w8:(0:O) < m0:=by exact_mod_cast iQ
           have wB:(q:O) < (h:O)*(m0:O):=by dsimp[m0];exact_mod_cast Nat.lt_mul_div_succ q hh
           rw[show 2*(q:O)^2*(2/(m0:O)) = 4*(q:O)^2/(m0:O) by ring]
           rw[div_le_iff₀ w8];nlinarith
   have _:=hq;nlinarith
lemma fQ {q:ℕ} (hq:1 ≤ q) (lo δ:O) (Km:0 ≤ δ) :
 ((range q).filter (fun a:ℕ=>cH (lo+(a:O)/(q:O)) ≤ δ)).card ≤ ⌊2*(q:O) * δ⌋₊ + 1:=by
 let _:=Km;let S:Finset ℕ:=(range q).filter (fun a:ℕ=>cH (lo+(a:O)/(q:O)) ≤ δ)
 by_cases sW:S = ∅
 · change S.card ≤ _;rw[sW,card_empty];omega
 · obtain⟨a0,pb⟩:=Finset.nonempty_iff_ne_empty.mpr sW
   have rQ:(0:O) < q:=by exact_mod_cast hq
   let f (a:ℕ):ℤ:=(a:ℤ) - (q:ℤ)*round (lo+(a:O)/(q:O));have Gp:Set.InjOn f S:=by
     intro a1 jn a2 pD hfeq;have h1:a1 < q:=am.mp (aa.mp jn).1;have h2:a2 < q:=am.mp (aa.mp pD).1;have eX:(f a1) % (q:ℤ) = (f a2) % (q:ℤ):=by rw[hfeq]
     dsimp[f]at eX;rw[Int.sub_emod,Int.mul_emod_right,sub_zero,Int.emod_emod,Int.sub_emod,Int.mul_emod_right,sub_zero,Int.emod_emod]at eX;rw[Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)]at eX;exact Int.ofNat.inj eX
   have sn:∀ a ∈ S,|(f a:O)+(q:O)*lo| ≤ (q:O) * δ:=by
     intro a ha;have hd:=(aa.mp ha).2;unfold cH at hd;have Fy:|(q:O)*(lo+(a:O)/(q:O) - (round (lo+(a:O)/(q:O)):O))| ≤ (q:O) * δ:=by
       rw[cA,abs_of_pos rQ];exact b3 hd rQ.le
     have dd:(q:O)*(lo+(a:O)/(q:O) - (round (lo+(a:O)/(q:O)):O)) = (f a:O)+(q:O)*lo:=by dsimp[f];push_cast;field_simp;ring
     rwa[dd]at Fy
   let kF:=(S.image f).min' (Nonempty.image ⟨a0,pb⟩ f);let kK:=(S.image f).max' (Nonempty.image ⟨a0,pb⟩ f);obtain⟨Ft,zO,Cg⟩:=av.mp (min'_mem (S.image f) _);obtain⟨Hu,A8,Bz⟩:=av.mp (max'_mem (S.image f) _);have D0:((kK - kF:ℤ):O) ≤ 2*(q:O) * δ:=by
     have h1:=sn Ft zO
     have h2:=sn Hu A8;rw[Cg]at h1;rw[Bz]at h2;rw[abs_le]at h1 h2;push_cast;linarith
   have pg:0 ≤ kK - kF:=sub_nonneg.mpr (min'_le _ _ (max'_mem _ _));have L1:(kK - kF).toNat ≤ ⌊2*(q:O) * δ⌋₊:=by
     apply Nat.le_floor
     have:(((kK - kF).toNat:ℕ):O) = ((kK - kF:ℤ):O):=by exact_mod_cast Int.toNat_of_nonneg pg
     rw[this];exact D0
   have dr:S.image f ⊆ Icc kF kK:=by
     intro k hk;exact an.mpr ⟨min'_le _ _ hk,le_max' _ _ hk⟩
   calc S.card = (S.image f).card:=(card_image_of_injOn Gp).symm
     _ ≤ (Icc kF kK).card:=aj dr
     _ = (kK+1 - kF).toNat:=Int.card_Icc kF kK
     _ = (kK - kF).toNat+1:=by omega
     _ ≤ ⌊2*(q:O) * δ⌋₊ + 1:=by omega
lemma nA {q:ℕ} (hq:1 ≤ q) (k:ℤ) :
 ∑ a ∈ range q,c3 ((k:O)*((a:O)/(q:O))) = if (q:ℤ) ∣ k then (q:ℂ) else 0:=by
 by_cases dU:(q:ℤ) ∣ k
 · rw[cx dU]
   obtain⟨m,rfl⟩:=dU;have fZ:∀ a ∈ range q,c3 ((((q:ℤ)*m:ℤ):O)*((a:O)/(q:O))) = 1:=by
    intro a _;have q9:(q:O) ≠ 0:=by exact_mod_cast (show q ≠ 0 by omega)
    have:((((q:ℤ)*m:ℤ):O)*((a:O)/(q:O))) = ((m*(a:ℤ):ℤ):O):=by push_cast;field_simp
    rw[this,ic]
   rw[ad rfl fZ,aG,card_range,b5,cz]
 · rw[cw dU]
   let ω:=c3 ((k:O)/(q:O));have iH:∀ a:ℕ,c3 ((k:O)*((a:O)/(q:O))) = ω ^ a:=by
    intro a;induction a with
    | zero=>simp[fB]
    | succ a ih=>
      have:(k:O)*(((a+1:ℕ):O)/(q:O)) = (k:O)*((a:O)/(q:O))+(k:O)/(q:O):=by push_cast;ring
      rw[this,eI,ih,cy]
   simp_rw [iH]
   have Bv:ω - 1 ≠ 0:=by
    intro h0;have Cb:‖ω - 1‖ = 0:=by rw[h0,norm_zero]
    have sg:cH ((k:O)/(q:O)) = 0:=by
      have:=ec ((k:O)/(q:O));have pV:=fe ((k:O)/(q:O));dsimp[ω]at Cb;linarith
    unfold cH at sg;have dd:(k:O)/(q:O) = (round ((k:O)/(q:O)):O):=sub_eq_zero.mp (abs_eq_zero.mp sg);have rQ:(q:O) ≠ 0:=by exact_mod_cast (show q ≠ 0 by omega)
    have Qw:(k:O) = ((q:ℤ)*round ((k:O)/(q:O)):ℤ):=by
      push_cast;exact (div_eq_iff rQ).mp dd |>.trans (cb _ _)
    exact dU ⟨round ((k:O)/(q:O)),by exact_mod_cast Qw⟩
   have en:(ω - 1) * ∑ a ∈ range q,ω ^ a = 0:=by
    rw[cb,geom_sum_mul];have Ph:ω ^ q = 1:=by
     rw[← iH q];have rQ:(q:O) ≠ 0:=by exact_mod_cast (show q ≠ 0 by omega)
     have:(k:O)*((q:O)/(q:O)) = (k:O):=by field_simp
     rw[this,ic]
    rw[Ph,sub_self]
   exact (mul_eq_zero.mp en).resolve_left Bv
lemma j8 {q:ℕ} (hq:1 ≤ q) (h:ℕ) :
 q*((Icc 1 h ×ˢ Icc 1 h).filter (fun p:ℕ × ℕ=>p.1 % q = p.2 % q)).card = h^2+(h % q)*(q - h % q):=by
 induction h with
 | zero=>simp
 | succ h ih=>
   let P (n:ℕ):=(Icc 1 n ×ˢ Icc 1 n).filter (fun p:ℕ × ℕ=>p.1 % q = p.2 % q)
   let L:=(Icc 1 h).filter (fun n:ℕ=>n % q = (h+1) % q)
   have x9:L.card = h/q:=by
    have jB:Finset.card (range (h/q)) = L.card:=by
     refine Finset.card_bij (fun k _=>h+1 - (k+1)*q) ?_ ?_ ?_
     · intro k hk
       have Hv:k < h/q:=am.mp hk;have Kb:1 ≤ (k+1)*q:=Nat.mul_pos (by omega) hq;have Ma:(k+1)*q ≤ h:=by
         have:(k+1)*q ≤ (h/q)*q:=Nat.mul_le_mul_right q (Nat.succ_le_of_lt Hv);exact this.trans (Nat.div_mul_le_self h q)
       refine aa.mpr ⟨an.mpr ⟨by omega,by omega⟩,?_⟩
       have dd:(h+1 - (k+1)*q)+(k+1)*q = h+1:=by omega
       conv_rhs=>rw[← dd,Nat.add_mul_mod_self_right]
     · intro k1 o3 k2 wM dd
       change h+1 - (k1+1)*q = h+1 - (k2+1)*q at dd;have h1:(k1+1)*q ≤ h:=(Nat.mul_le_mul_right q (Nat.succ_le_of_lt (am.mp o3))).trans
         (Nat.div_mul_le_self h q)
       have h2:(k2+1)*q ≤ h:=(Nat.mul_le_mul_right q (Nat.succ_le_of_lt (am.mp wM))).trans
         (Nat.div_mul_le_self h q)
       have hm:(k1+1)*q = (k2+1)*q:=by omega
       have:=Nat.eq_of_mul_eq_mul_right hq hm;omega
     · intro n hn
       have zF:=an.mp (aa.mp hn).1;have Az:=(aa.mp hn).2;have dU:q ∣ (h+1 - n):=by
        have eD:n ≤ h+1:=by omega
        have hZ:(q:ℤ) ∣ (((h+1:ℕ):ℤ) - (n:ℤ)):=Int.dvd_of_emod_eq_zero (by
            rw[Int.sub_emod];have:((h+1:ℕ):ℤ) % (q:ℤ) = (n:ℤ) % (q:ℤ):=by exact_mod_cast Az.symm
            rw[this,sub_self,Int.zero_emod])
        have T8:(q:ℤ) ∣ ((h+1 - n:ℕ):ℤ):=by rwa[bQ eD]
        exact Int.ofNat_dvd.mp T8
       obtain⟨m,hm⟩:=dU;have ig:1 ≤ m:=by
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | fD
        · omega
        · exact fD
       have yN:m ≤ h/q:=by
        apply (Nat.le_div_iff_mul_le hq).mpr
        rw[cb];omega
       refine ⟨m - 1,am.mpr (by omega),?_⟩
       rw[Nat.sub_add_cancel ig,cb];omega
    simpa using jB.symm
   have xw:(P (h+1)).card = (P h).card+2*L.card+1:=by
    let A1:=L.image (fun n:ℕ=>(n,h+1))
    let A2:=L.image (fun n:ℕ=>(h+1,n))
    have w6:P (h+1) = insert (h+1,h+1) (P h ∪ (A1 ∪ A2)):=by
     ext ⟨x,y⟩
     simp only[P,L,A1,A2,aa,ax,an,ar,bd,av,Prod.mk.injEq];constructor
     · rintro ⟨⟨⟨sP,wD⟩,⟨vU,M6⟩⟩,eX⟩
       by_cases hx:x = h+1
       · by_cases hy:y = h+1
         · exact Or.inl ⟨hx,hy⟩
         · exact Or.inr (Or.inr (Or.inr ⟨y,⟨⟨vU,by omega⟩,eX.symm ▸ hx ▸ rfl⟩,hx.symm,rfl⟩))
       · by_cases hy:y = h+1
         · exact Or.inr (Or.inr (Or.inl ⟨x,⟨⟨sP,by omega⟩,hy ▸ eX⟩,rfl,hy.symm⟩))
         · exact Or.inr (Or.inl ⟨⟨⟨sP,by omega⟩,⟨vU,by omega⟩⟩,eX⟩)
     · rintro (⟨rfl,rfl⟩ | ⟨⟨⟨sP,wD⟩,⟨vU,M6⟩⟩,eX⟩ |
        ⟨n,⟨⟨tC,Jz⟩,eX⟩,rfl,rfl⟩ | ⟨n,⟨⟨tC,Jz⟩,eX⟩,rfl,rfl⟩)
       · exact ⟨⟨⟨by omega,le_rfl⟩,⟨by omega,le_rfl⟩⟩,rfl⟩
       · exact ⟨⟨⟨sP,by omega⟩,⟨vU,by omega⟩⟩,eX⟩
       · exact ⟨⟨⟨tC,by omega⟩,⟨by omega,le_rfl⟩⟩,eX⟩
       · exact ⟨⟨⟨by omega,le_rfl⟩,⟨tC,by omega⟩⟩,eX.symm⟩
    have Pc:Disjoint A1 A2:=by
     rw[aX];intro p gP fA;obtain⟨n1,tC,wL⟩:=av.mp gP;obtain⟨n2,_,yy⟩:=av.mp fA;have:n1 ≤ h:=(an.mp (aa.mp tC).1).2;have wA:n1 = h+1:=(Prod.mk.inj (wL.trans yy.symm)).1;omega
    have Tz:Disjoint (P h) (A1 ∪ A2):=by
     rw[aX];intro p hpP hpA;have fA:p.2 ≤ h:=(an.mp (ax.mp (aa.mp hpP).1).2).2;have gP:p.1 ≤ h:=(an.mp (ax.mp (aa.mp hpP).1).1).2;rcases bd.mp hpA with h1 | h2
     · obtain⟨n,_,he⟩:=av.mp h1;rw[← he]at fA;omega
     · obtain⟨n,_,he⟩:=av.mp h2;rw[← he]at gP;omega
    have mI:(h+1,h+1) ∉ P h ∪ (A1 ∪ A2):=by
     simp only[P,L,A1,A2,bd,aa,ax,an,av,Prod.mk.injEq,not_or];refine ⟨by omega,?_,?_⟩ <;> rintro ⟨n,⟨⟨_,Jz⟩,_⟩,wL,yy⟩ <;> omega
    have Hc:Function.Injective (fun n:ℕ=>(n,h+1)):=fun _ _ wA=>(Prod.mk.inj wA).1
    have G8:Function.Injective (fun n:ℕ=>(h+1,n)):=fun _ _ wA=>(Prod.mk.inj wA).2
    rw[w6,card_insert_of_notMem mI,card_union_of_disjoint Tz,card_union_of_disjoint Pc,card_image_of_injective L Hc,card_image_of_injective L G8];omega
   change q*(P (h+1)).card = _;rw[xw,x9];let t:=h/q;let r:=h % q;have eG:q*t+r = h:=Nat.div_add_mod h q;have r6:r < q:=Nat.mod_lt h hq;change q*((P h).card+2*t+1) = (h+1)^2+((h+1) % q)*(q - (h+1) % q);rw[mul_add,mul_add,ih];change (h^2+r*(q - r)+q*(2*t)+q*1) = _;by_cases vt:r+1 < q
   · have mv:(h+1) % q = r+1:=by
      rw[← eG,add_assoc,Nat.mul_add_mod,bS vt]
     rw[mv];zify [r6.le,vt.le];have hZ:(q:ℤ)*(t:ℤ)+(r:ℤ) = (h:ℤ):=by exact_mod_cast eG
     nlinarith [hZ]
   · have gF:r+1 = q:=by omega
     have mv:(h+1) % q = 0:=by
       rw[← eG,add_assoc,gF];have:q*t+q = q*(t+1):=by ring
       rw[this,Nat.mul_mod_right]
     rw[mv];zify [r6.le];have hZ:(q:ℤ)*(t:ℤ)+(r:ℤ) = (h:ℤ):=by exact_mod_cast eG
     have Le:(r:ℤ)+1 = (q:ℤ):=by exact_mod_cast gF
     nlinarith [hZ,Le]
lemma f6 {q:ℕ} (hq:1 ≤ q) (h:ℕ) :
 ∑ a ∈ range q,‖de h ((a:O)/(q:O))‖ ^ 2 = (h:O)^2+((h % q:ℕ):O)*((q - h % q:ℕ):O):=by
 have v0:∀ z:ℂ,‖z‖ ^ 2 = (z*starRingEnd ℂ z).re:=by
  intro z;rw[Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
 simp_rw [v0]
 rw[← Complex.re_sum];have lO:∑ a ∈ range q,de h ((a:O)/(q:O))*starRingEnd ℂ (de h ((a:O)/(q:O))) = ∑ p ∈ Icc 1 h ×ˢ Icc 1 h,∑ a ∈ range q,c3 ((((p.1:ℤ) - (p.2:ℤ):ℤ):O)*((a:O)/(q:O))):=by
  have gg:∀ a ∈ range q,de h ((a:O)/(q:O))*starRingEnd ℂ (de h ((a:O)/(q:O))) = ∑ p ∈ Icc 1 h ×ˢ Icc 1 h,c3 ((((p.1:ℤ) - (p.2:ℤ):ℤ):O)*((a:O)/(q:O))):=by
   intro a _;unfold de;rw[map_sum,sum_mul_sum,← sum_product'];apply ad rfl;rintro ⟨n,m⟩ _;rw[← im,← eI];congr 1;push_cast;ring
  rw[ad rfl gg,aW]
 rw[lO];simp_rw [nA hq];have lR:∀ p ∈ Icc 1 h ×ˢ Icc 1 h,((q:ℤ) ∣ ((p.1:ℤ) - (p.2:ℤ))) ↔ p.1 % q = p.2 % q:=by
  rintro ⟨n,m⟩ _
  constructor
  · intro hd
    have eX:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd);exact_mod_cast eX
  · intro eX
    have Ir:(n:ℤ) % (q:ℤ) = (m:ℤ) % (q:ℤ):=by exact_mod_cast eX
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp Ir)
 have xu:(∑ p ∈ Icc 1 h ×ˢ Icc 1 h,if (q:ℤ) ∣ ((p.1:ℤ) - (p.2:ℤ)) then (q:ℂ) else 0) = ((q*((Icc 1 h ×ˢ Icc 1 h).filter (fun p:ℕ × ℕ=>p.1 % q = p.2 % q)).card:ℕ):ℂ):=by
  have hc:(∑ p ∈ Icc 1 h ×ˢ Icc 1 h,if (q:ℤ) ∣ ((p.1:ℤ) - (p.2:ℤ)) then (q:ℂ) else 0) = ∑ p ∈ Icc 1 h ×ˢ Icc 1 h,if p.1 % q = p.2 % q then (q:ℂ) else 0:=ad rfl fun p hp=>if_congr (lR p hp) rfl rfl
  rw[hc,← bc,aG,b5,cb];push_cast;ring
 rw[xu,j8 hq h,Complex.natCast_re];push_cast;ring
lemma gq {q:ℕ} (hq:1 ≤ q) (h:ℕ) :
 ∑ a ∈ Ico 1 q,‖de h ((a:O)/(q:O))‖ ^ 2 = ((h % q:ℕ):O)*((q - h % q:ℕ):O):=by
 have Ds:range q = insert 0 (Ico 1 q):=by ext a;simp only[am,ar,ao];omega
 have iZ:=f6 hq h;rw[Ds,aL (by simp),Nat.cast_zero,zero_div,tw,Complex.norm_natCast]at iZ;linarith
def cN (q:ℕ):Finset ℕ:=(range q).filter (fun a:ℕ=>bC a q)
@[simp] lemma jC (q:ℕ):(cN q).card = q.totient:=by
 unfold cN;rw[Nat.totient_eq_card_coprime];congr 1;ext a;simp[Nat.coprime_comm]
lemma gO {q:ℕ} (hq:Squarefree q) (lZ:1 < q) (h:ℕ) :
 ∑ a ∈ cN q,(‖de h ((a:O)/(q:O))‖ ^ 2 - (h:O)) = ∑ e ∈ q.divisors.filter (· ≤ h),eu (q/e)*(((h % e:ℕ):O)*((e - h % e:ℕ):O) - (e:O)*(h:O)+(h:O)^2):=by
 have ma:1 ≤ q:=lZ.le;have M8:∀ a ∈ range q,(if bC a q then (1:O) else 0) = ∑ d ∈ q.divisors,(if d ∣ a then eu d else 0):=by
  intro a _;let g:=bM a q;have zr:Squarefree g:=hq.squarefree_of_dvd (bI a q);have eG:q.divisors.filter (fun d=>d ∣ a) = g.divisors:=by
   ext d;simp only[aa,bD]
   exact ⟨fun ⟨⟨hdq,_⟩,wH⟩=>⟨bY wH hdq,zr.ne_zero⟩,fun ⟨hdg,_⟩=>⟨⟨hdg.trans (bI a q),hq.ne_zero⟩,hdg.trans (bJ a q)⟩⟩
  rw[← bc,eG];have l5:=mC zr;rw[Nat.sum_div_divisors]at l5;rw[← l5]
 have Bi:∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2 = ∑ e ∈ q.divisors,eu (q/e)*((h:O)^2+((h % e:ℕ):O)*((e - h % e:ℕ):O)):=by
  unfold cN;rw[bc];have rn:∀ a ∈ range q,(if bC a q then ‖de h ((a:O)/(q:O))‖ ^ 2 else 0) = (∑ d ∈ q.divisors,if d ∣ a then eu d else 0) * ‖de h ((a:O)/(q:O))‖ ^ 2:=by
   intro a ha;rw[← M8 a ha];split_ifs <;> ring
  rw[ad rfl rn];simp_rw [aB];rw[aW];have gj:∀ d ∈ q.divisors,∑ a ∈ range q,(if d ∣ a then eu d else 0) * ‖de h ((a:O)/(q:O))‖ ^ 2 = eu d*((h:O)^2+((h % (q/d):ℕ):O)*(((q/d) - h % (q/d):ℕ):O)):=by
   intro d hd;have fX:d ∣ q:=(bD.mp hd).1;let e:=q/d;have zm:d*e = q:=Nat.mul_div_cancel' fX;have eP:0 < d:=Nat.pos_of_dvd_of_pos fX ma;have gC:1 ≤ e:=Nat.div_pos (bU ma fX) eP;have jB:∑ a ∈ (range q).filter (fun a=>d ∣ a),‖de h ((a:O)/(q:O))‖ ^ 2 = ∑ b ∈ range e,‖de h ((b:O)/(e:O))‖ ^ 2:=by
    refine a7 (fun a _=>a/d) ?_ ?_ ?_ ?_
    · intro a ha
      have ql:a < d*e:=zm ▸ am.mp (aa.mp ha).1;exact am.mpr ((Nat.div_lt_iff_lt_mul eP).mpr (by rwa[cb]))
    · intro a1 jn a2 pD dd
      change a1/d = a2/d at dd;rw[← Nat.mul_div_cancel' (aa.mp jn).2,← Nat.mul_div_cancel' (aa.mp pD).2,dd]
    · intro b hb
      refine ⟨d*b,aa.mpr ⟨am.mpr (zm ▸ Nat.mul_lt_mul_of_pos_left
       (am.mp hb) eP),ce d b⟩,Nat.mul_div_right b eP⟩
    · intro a ha
      have Sa:a = d*(a/d):=(Nat.mul_div_cancel' (aa.mp ha).2).symm;have Ec:(d:O) ≠ 0:=by exact_mod_cast eP.ne'
      congr 3
      conv_lhs=>rw[Sa,← zm]
      push_cast;exact mul_div_mul_left _ _ Ec
   have qA:∑ a ∈ range q,(if d ∣ a then eu d else 0) * ‖de h ((a:O)/(q:O))‖ ^ 2 = eu d * ∑ a ∈ (range q).filter (fun a=>d ∣ a),‖de h ((a:O)/(q:O))‖ ^ 2:=by
    rw[aA,bc];apply ad rfl;intro a _;split_ifs <;> ring
   rw[qA,jB,f6 gC h]
  rw[ad rfl gj];have Fe:=Nat.sum_div_divisors q
   (fun e=>eu (q/e)*((h:O)^2+((h % e:ℕ):O)*((e - h % e:ℕ):O)))
  refine (ad rfl fun d hd=>?_).trans Fe
  congr 1;exact cg eu (Nat.div_div_self (bD.mp hd).1 hq.ne_zero).symm
 rw[aE,Bi,aG,jC,b5,← nM hq,aB,← aE];have Jc:∑ x ∈ q.divisors,(eu (q/x)*((h:O)^2+((h % x:ℕ):O)*((x - h % x:ℕ):O)) -
   eu (q/x)*(x:O)*(h:O)) =
  ∑ e ∈ q.divisors,eu (q/e)*(((h % e:ℕ):O)*((e - h % e:ℕ):O) - (e:O)*(h:O)+(h:O)^2):=by
  apply ad rfl;intro e _;ring
 rw[Jc,← sum_filter_add_sum_filter_not q.divisors (· ≤ h)];suffices uN:∑ e ∈ q.divisors.filter (fun e=>¬ e ≤ h),eu (q/e)*(((h % e:ℕ):O)*((e - h % e:ℕ):O) - (e:O)*(h:O)+(h:O)^2) = 0 by
  rw[uN,add_zero]
 apply aI
 intro e he;have tz:h < e:=lt_of_not_ge (aa.mp he).2;rw[bS tz,bQ tz.le];ring
def cJ (Q:ℕ):Finset ℕ:=Q.divisors.filter (1 < ·)
def df (Q h:ℕ):O:=∑ q ∈ cJ Q,(1/(q.totient:O)^2) * ∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2
def dG (Q h:ℕ):O:=(h:O) * ∑ q ∈ cJ Q,(1/(q.totient:O))
def ek (Q h:ℕ):O:=df Q h - dG Q h
lemma ol (Q h:ℕ) :
 ek Q h = ∑ q ∈ cJ Q,(1/(q.totient:O)^2) * ∑ a ∈ cN q,(‖de h ((a:O)/(q:O))‖ ^ 2 - (h:O)):=by
 unfold ek df dG
 rw[aA,← aE];apply ad rfl;intro q hq;have ma:0 < q:=(zero_lt_one.trans (aa.mp hq).2);have Jn:(q.totient:O) ≠ 0:=by exact_mod_cast (Nat.totient_pos.mpr ma).ne'
 rw[aE,aG,jC,b5,mul_sub];congr 1;field_simp
private lemma j6 {h y:ℕ} (gz:1 ≤ h) (hy:h ≤ y) :
 ((1/2:O)*bh (h:O) - (1+bi 12))*(h:O) ≤ ∑ q ∈ (cJ (primorial y)).filter (· ≤ h),(1/(q.totient:O)^2) * ∑ a ∈ cN q,((h:O) - ‖de h ((a:O)/(q:O))‖ ^ 2):=by
 have q8:(0:O) < h:=by exact_mod_cast gz
 let Q:=primorial y;have hQ:Squarefree Q:=squarefree_primorial y;let nP:=(cJ Q).filter (· ≤ h);have gg:∀ q ∈ nP,(h:O)/(q.totient:O) - ((q:O)/(q.totient:O))^2 ≤ (1/(q.totient:O)^2) * ∑ a ∈ cN q,((h:O) - ‖de h ((a:O)/(q:O))‖ ^ 2):=by
   intro q hq;have lZ:1 < q:=(aa.mp (aa.mp hq).1).2;have jQ:(0:O) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr (zero_lt_one.trans lZ)
   rw[aE,aG,jC,b5];have ny:cN q ⊆ Ico 1 q:=by
     intro a ha;have ql:=am.mp (aa.mp ha).1;have dm:=(aa.mp ha).2;refine ao.mpr ⟨?_,ql⟩;rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | fD
     · exfalso;rw[Nat.coprime_zero_left]at dm;omega
     · exact fD
   have Qz:∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2 ≤ (q:O)^2:=by
     calc ∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2
         ≤ ∑ a ∈ Ico 1 q,‖de h ((a:O)/(q:O))‖ ^ 2:=ac ny (fun _ _ _=>ca _)
       _ = ((h % q:ℕ):O)*((q - h % q:ℕ):O):=gq lZ.le h
       _ ≤ (q:O)*(q:O):=by
           have h1:((h % q:ℕ):O) ≤ (q:O):=
             by exact_mod_cast (Nat.mod_lt h (zero_lt_one.trans lZ)).le
           have h2:((q - h % q:ℕ):O) ≤ (q:O):=by exact_mod_cast Nat.sub_le q (h % q)
           exact cm h1 h2 (bG _) (by positivity)
       _ = (q:O)^2:=by ring
   have h1:(q.totient:O)*(h:O) - (q:O)^2 ≤ (q.totient:O)*(h:O) - ∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2:=by linarith
   have Jn:(q.totient:O) ≠ 0:=jQ.ne'
   calc (h:O)/(q.totient:O) - ((q:O)/(q.totient:O))^2
       = (1/(q.totient:O)^2)*((q.totient:O)*(h:O) - (q:O)^2):=by field_simp
     _ ≤ (1/(q.totient:O)^2)*((q.totient:O)*(h:O) - ∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2):=b3 h1 (by positivity)
 refine cd ?_ (ae gg)
 rw[aE];have x8:nP = (primorial y).divisors.filter (fun q:ℕ=>1 < q ∧ q ≤ h):=by ext q;simp only[nP,cJ,Q,aa];tauto
 have sw:((1/2:O)*bh (h:O) - 1)*(h:O) ≤ ∑ q ∈ nP,(h:O)/(q.totient:O):=by
   have qA:∑ q ∈ nP,(h:O)/(q.totient:O) = (h:O) * ∑ q ∈ nP,(1/(q.totient:O)):=by rw[aA];apply ad rfl;intro q _;ring
   rw[qA,x8,cb _ (h:O)];exact b3 (kg gz hy) q8.le
 have Sc:∑ q ∈ nP,((q:O)/(q.totient:O))^2 ≤ bi 12*(h:O):=by
   refine (ac ?_ (fun _ _ _=>ca _)).trans
     (e9 gz)
   intro q hq;have K6:=aa.mp hq;have lZ:=(aa.mp K6.1).2;have o4:=(bD.mp (aa.mp K6.1).1).1;exact aa.mpr ⟨an.mpr ⟨lZ.le,K6.2⟩,hQ.squarefree_of_dvd o4⟩
 linarith
private lemma j3 {Q h:ℕ} (hQ:Squarefree Q) (gz:1 ≤ h) :
 |∑ q ∈ (cJ Q).filter (h < ·),(1/(q.totient:O)^2) * ∑ e ∈ q.divisors.filter (· ≤ h),eu (q/e)*(((h % e:ℕ):O)*((e - h % e:ℕ):O) - (e:O)*(h:O))| ≤ 2*bi 24*(h:O):=by
 have q8:(0:O) < h:=by exact_mod_cast gz
 let gQ:=(cJ Q).filter (h < ·);let xN:=(Icc 1 h).filter Squarefree
 calc |∑ q ∈ gQ,(1/(q.totient:O)^2) *
       ∑ e ∈ q.divisors.filter (· ≤ h),eu (q/e)*(((h % e:ℕ):O)*((e - h % e:ℕ):O) - (e:O)*(h:O))|
     ≤ ∑ q ∈ gQ,(1/(q.totient:O)^2) * ∑ e ∈ q.divisors.filter (· ≤ h),((e:O)*(h:O)):=by
       refine (abs_sum_le_sum_abs _ _).trans (ae fun q _=>?_)
       rw[cA,b8 (by positivity)];refine b3 ((abs_sum_le_sum_abs _ _).trans (ae fun e he=>?_))
         (by positivity)
       rw[cA,mV,cc];have Ff:e ≤ h:=(aa.mp he).2;have gC:1 ≤ e:=Nat.pos_of_dvd_of_pos (bD.mp (aa.mp he).1).1
         (bK (bD.mp (aa.mp he).1).2)
       have r6:h % e < e:=Nat.mod_lt h gC;have Uv:(0:O) ≤ ((h % e:ℕ):O)*((e - h % e:ℕ):O):=by positivity
       have Uu:((h % e:ℕ):O)*((e - h % e:ℕ):O) ≤ (e:O)*(h:O):=by
         have h1:((h % e:ℕ):O) ≤ (e:O):=by exact_mod_cast r6.le
         have h2:((e - h % e:ℕ):O) ≤ (h:O):=
           by exact_mod_cast ((Nat.sub_le e (h % e)).trans Ff)
         exact cm h1 h2 (bG _) (by positivity)
       rw[abs_le];constructor <;> linarith
   _ ≤ ∑ e ∈ xN,(((e:O)*(h:O))/(e.totient:O)^2) * ∑ m ∈ Q.divisors.filter (fun m:ℕ=>(h:O)/(e:O) < (m:O)),(1/(m.totient:O)^2):=by
       simp_rw [aA]
       have h1:∑ q ∈ gQ,∑ e ∈ q.divisors.filter (· ≤ h),(1/(q.totient:O)^2)*((e:O)*(h:O)) ≤ ∑ q ∈ gQ,∑ e ∈ xN,(if e ∣ q then (1/(q.totient:O)^2)*((e:O)*(h:O)) else 0):=by
         apply ae;intro q hq
         have j5:Squarefree q:=hQ.squarefree_of_dvd (bD.mp (aa.mp (aa.mp hq).1).1).1;rw[← bc];apply ac
         · intro e he
           have Fj:=aa.mp he;have ms:=(bD.mp Fj.1).1;exact aa.mpr ⟨aa.mpr ⟨an.mpr
             ⟨Nat.pos_of_dvd_of_pos ms (bK j5.ne_zero),Fj.2⟩,
             j5.squarefree_of_dvd ms⟩,ms⟩
         · intro _ _ _;positivity
       refine h1.trans ?_
       rw[aW];apply ae;intro e he;rw[← bc];have gC:1 ≤ e:=(an.mp (aa.mp he).1).1;have Ii:(0:O) < e:=by exact_mod_cast gC
       have eE:Set.InjOn (fun q=>q/e) (gQ.filter (fun q:ℕ=>e ∣ q)):=by
         intro q1 h1 q2 h2 wA;change q1/e = q2/e at wA;rw[← Nat.mul_div_cancel' (aa.mp h1).2,← Nat.mul_div_cancel' (aa.mp h2).2,wA]
       have jN:∀ q ∈ gQ.filter (fun q:ℕ=>e ∣ q),(1/(q.totient:O)^2)*((e:O)*(h:O)) = (((e:O)*(h:O))/(e.totient:O)^2)*(1/((q/e).totient:O)^2):=by
         intro q hq;have lH:e ∣ q:=(aa.mp hq).2;have j5:Squarefree q:=hQ.squarefree_of_dvd
             (bD.mp (aa.mp (aa.mp (aa.mp hq).1).1).1).1
         have dm:bC e (q/e):=by
           rw[Nat.coprime_iff_gcd_eq_one];by_contra ex;let p:=(bM e (q/e)).minFac;have hp:p.Prime:=Nat.minFac_prime ex;have vC:p ∣ e:=(Nat.minFac_dvd _).trans (bJ _ _);have B2:p ∣ q/e:=(Nat.minFac_dvd _).trans (bI _ _);have ku:p*p ∣ q:=by
             rw[← Nat.mul_div_cancel' lH];exact mul_dvd_mul vC B2
           exact hp.not_isUnit (j5 p ku)
         have nK:q.totient = e.totient*(q/e).totient:=by
           conv_lhs=>rw[← Nat.mul_div_cancel' lH]
           exact bV dm
         rw[nK,bO];ring
       rw[ad rfl jN,← aA,← aA];apply b3 _ (by positivity);let Na (m:ℕ):O:=1/(m.totient:O)^2;change ∑ q ∈ gQ.filter (fun q:ℕ=>e ∣ q),Na (q/e) ≤ _
       rw[← aJ eE];apply ac
       · intro m hm
         obtain⟨q,hq,rfl⟩:=av.mp hm;have D5:=aa.mp hq;have I1:(h:O) < (q:O):=by exact_mod_cast (aa.mp D5.1).2
         have n9:q ∈ Q.divisors:=(aa.mp (aa.mp D5.1).1).1;have rg:q/e ∣ Q:=(Nat.div_dvd_of_dvd D5.2).trans (bD.mp n9).1;refine aa.mpr ⟨bD.mpr ⟨rg,hQ.ne_zero⟩,?_⟩;rw[div_lt_iff₀ Ii];have:((q/e:ℕ):O)*(e:O) = (q:O):=by exact_mod_cast Nat.div_mul_cancel D5.2
         linarith
       · intro _ _ _;positivity
   _ ≤ ∑ e ∈ xN,(((e:O)*(h:O))/(e.totient:O)^2)*((2*bi 12)/((h:O)/(e:O))):=by
       apply ae;intro e he
       have gC:1 ≤ e:=(an.mp (aa.mp he).1).1;have Ii:(0:O) < e:=by exact_mod_cast gC
       apply b3 _ (by positivity)
       refine dC _ (div_pos q8 Ii) ?_
       intro m hm;exact ⟨hQ.squarefree_of_dvd (bD.mp (aa.mp hm).1).1,(aa.mp hm).2⟩
   _ = (2*bi 12) * ∑ e ∈ xN,((e:O)/(e.totient:O))^2:=by
       rw[aA];apply ad rfl;intro e he;have gC:1 ≤ e:=(an.mp (aa.mp he).1).1;have Ii:(0:O) < e:=by exact_mod_cast gC
       have N9:(e:O) ≠ 0:=Ii.ne';have H1:(h:O) ≠ 0:=q8.ne';field_simp
   _ ≤ (2*bi 12)*(bi 12*(h:O)):=b3 (e9 gz) (by positivity)
   _ = 2*bi 24*(h:O):=by
       have:bi 12*bi 12 = bi 24:=by rw[← Real.exp_add];norm_num
       nlinarith
private lemma jR {Q h:ℕ} (hQ:Squarefree Q) (gz:1 ≤ h) :
 |∑ q ∈ (cJ Q).filter (h < ·),(1/(q.totient:O)^2) * ∑ e ∈ q.divisors.filter (fun e=>¬ e ≤ h),eu (q/e)*(h:O)^2| ≤ 8*bi 24*(h:O):=by
 have q8:(0:O) < h:=by exact_mod_cast gz
 let gQ:=(cJ Q).filter (h < ·);let s8:=Q.divisors.filter (fun e:ℕ=>(h:O) < (e:O))
 calc |∑ q ∈ gQ,(1/(q.totient:O)^2) *
       ∑ e ∈ q.divisors.filter (fun e=>¬ e ≤ h),eu (q/e)*(h:O)^2|
     ≤ ∑ q ∈ gQ,(1/(q.totient:O)^2) * ∑ _e ∈ q.divisors.filter (fun e=>¬ e ≤ h),(h:O)^2:=by
       refine (abs_sum_le_sum_abs _ _).trans (ae fun q _=>?_)
       rw[cA,b8 (by positivity)];refine b3 ((abs_sum_le_sum_abs _ _).trans (ae fun e _=>?_))
         (by positivity)
       rw[cA,mV,cc,b8 (ca _)]
   _ ≤ ∑ e ∈ s8,((h:O)^2/(e.totient:O)^2) * ∑ m ∈ Q.divisors,(1/(m.totient:O)^2):=by
       simp_rw [aA]
       have h1:∑ q ∈ gQ,∑ _e ∈ q.divisors.filter (fun e=>¬ e ≤ h),(1/(q.totient:O)^2)*(h:O)^2 ≤ ∑ q ∈ gQ,∑ e ∈ s8,(if e ∣ q then (1/(q.totient:O)^2)*(h:O)^2 else 0):=by
         apply ae;intro q hq
         have n9:q ∈ Q.divisors:=(aa.mp (aa.mp hq).1).1;rw[← bc];apply ac
         · intro e he
           have Fj:=aa.mp he;have ms:=(bD.mp Fj.1).1;have Hq:(h:O) < (e:O):=by exact_mod_cast (lt_of_not_ge Fj.2)
           exact aa.mpr ⟨aa.mpr ⟨bD.mpr
             ⟨ms.trans (bD.mp n9).1,hQ.ne_zero⟩,Hq⟩,ms⟩
         · intro _ _ _;positivity
       refine h1.trans ?_
       rw[aW];apply ae;intro e _;rw[← bc];have eE:Set.InjOn (fun q=>q/e) (gQ.filter (fun q:ℕ=>e ∣ q)):=by
         intro q1 h1 q2 h2 wA;change q1/e = q2/e at wA;rw[← Nat.mul_div_cancel' (aa.mp h1).2,← Nat.mul_div_cancel' (aa.mp h2).2,wA]
       have jN:∀ q ∈ gQ.filter (fun q:ℕ=>e ∣ q),(1/(q.totient:O)^2)*(h:O)^2 = ((h:O)^2/(e.totient:O)^2)*(1/((q/e).totient:O)^2):=by
         intro q hq;have lH:e ∣ q:=(aa.mp hq).2;have j5:Squarefree q:=hQ.squarefree_of_dvd
             (bD.mp (aa.mp (aa.mp (aa.mp hq).1).1).1).1
         have dm:bC e (q/e):=by
           rw[Nat.coprime_iff_gcd_eq_one];by_contra ex;let p:=(bM e (q/e)).minFac;have hp:p.Prime:=Nat.minFac_prime ex;have vC:p ∣ e:=(Nat.minFac_dvd _).trans (bJ _ _);have B2:p ∣ q/e:=(Nat.minFac_dvd _).trans (bI _ _);have ku:p*p ∣ q:=by
             rw[← Nat.mul_div_cancel' lH];exact mul_dvd_mul vC B2
           exact hp.not_isUnit (j5 p ku)
         have nK:q.totient = e.totient*(q/e).totient:=by
           conv_lhs=>rw[← Nat.mul_div_cancel' lH]
           exact bV dm
         rw[nK,bO];ring
       rw[ad rfl jN,← aA,← aA];apply b3 _ (by positivity);let Na (m:ℕ):O:=1/(m.totient:O)^2;change ∑ q ∈ gQ.filter (fun q:ℕ=>e ∣ q),Na (q/e) ≤ _
       rw[← aJ eE];apply ac
       · intro m hm
         obtain⟨q,hq,rfl⟩:=av.mp hm;have D5:=aa.mp hq;have n9:q ∈ Q.divisors:=(aa.mp (aa.mp D5.1).1).1;exact bD.mpr
           ⟨(Nat.div_dvd_of_dvd D5.2).trans (bD.mp n9).1,hQ.ne_zero⟩
       · intro _ _ _;positivity
   _ = ((h:O)^2 * ∑ e ∈ s8,(1/(e.totient:O)^2))*(∑ m ∈ Q.divisors,(1/(m.totient:O)^2)):=by rw[← aB];congr 1;rw[aA];apply ad rfl;intro e _;ring
   _ ≤ ((h:O)^2*((2*bi 12)/(h:O)))*((2*bi 12)/(1/2:O)):=by
       have yw:∑ e ∈ s8,(1/(e.totient:O)^2) ≤ (2*bi 12)/(h:O):=dC s8 q8 fun e he=>
           ⟨hQ.squarefree_of_dvd (bD.mp (aa.mp he).1).1,(aa.mp he).2⟩
       have Cf:∑ m ∈ Q.divisors,(1/(m.totient:O)^2) ≤ (2*bi 12)/(1/2:O):=by
         refine dC Q.divisors (by norm_num) fun m hm=>?_
         have ig:1 ≤ m:=Nat.pos_of_dvd_of_pos (bD.mp hm).1
           (bK hQ.ne_zero)
         have zi:(1:O) ≤ m:=by exact_mod_cast ig
         exact ⟨hQ.squarefree_of_dvd (bD.mp hm).1,by linarith⟩
       have ha:(h:O)^2 * ∑ e ∈ s8,(1/(e.totient:O)^2) ≤ (h:O)^2*((2*bi 12)/(h:O)):=b3 yw (ca _);exact cm ha Cf (af fun _ _=>by positivity) (by positivity)
   _ = 8*bi 24*(h:O):=by
       have H1:(h:O) ≠ 0:=q8.ne';have M4:bi 12*bi 12 = bi 24:=by rw[← Real.exp_add];norm_num
       field_simp;nlinarith
lemma iP :
 ∃ H0:ℕ,2 ≤ H0 ∧ ∀ {h y:ℕ},H0 ≤ h → h ≤ y → (1/4:O)*((h:O)*bh (h:O)) ≤ - ek (primorial y) h:=by
 let K:O:=2+bi 12+12*bi 24;let H0:ℕ:=max 3 (⌊bi (4*K)⌋₊ + 1);refine ⟨H0,by omega,fun {h y} hh hy=>?_⟩
 have gz:1 ≤ h:=by omega
 have q8:(0:O) < h:=by exact_mod_cast gz
 let Q:=primorial y;have hQ:Squarefree Q:=squarefree_primorial y;rw[ol,← aF];let nP:=(cJ Q).filter (· ≤ h);let gQ:=(cJ Q).filter (h < ·);have dZ:cJ Q = nP ∪ gQ:=by
   ext q;simp only[nP,gQ,bd,aa];constructor
   · intro hq;rcases le_or_gt q h with eD | tz;exact Or.inl ⟨hq,eD⟩;exact Or.inr ⟨hq,tz⟩
   · rintro (⟨hq,_⟩ | ⟨hq,_⟩) <;> exact hq
 have fs:Disjoint nP gQ:=disjoint_filter.mpr fun _ _ h1 h2=>by omega
 have ur:∀ q ∈ cJ Q,- ((1/(q.totient:O)^2) * ∑ a ∈ cN q,(‖de h ((a:O)/(q:O))‖ ^ 2 - (h:O))) = (1/(q.totient:O)^2) * ∑ a ∈ cN q,((h:O) - ‖de h ((a:O)/(q:O))‖ ^ 2):=by
   intro q _;rw[← mul_neg,← aF];congr 1;apply ad rfl;intro a _;ring
 rw[ad rfl ur,dZ,aK fs];have N7:=j6 gz hy;have pu:|∑ q ∈ gQ,(1/(q.totient:O)^2) * ∑ a ∈ cN q,((h:O) - ‖de h ((a:O)/(q:O))‖ ^ 2)| ≤ 10*bi 24*(h:O):=by
   have j4:∀ q ∈ gQ,∑ a ∈ cN q,((h:O) - ‖de h ((a:O)/(q:O))‖ ^ 2) = - (∑ e ∈ q.divisors.filter (· ≤ h),eu (q/e)*(((h % e:ℕ):O)*((e - h % e:ℕ):O) - (e:O)*(h:O)))+(∑ e ∈ q.divisors.filter (fun e=>¬ e ≤ h),eu (q/e)*(h:O)^2):=by
     intro q hq;have I1:h < q:=(aa.mp hq).2;have lZ:1 < q:=by omega
     have j5:Squarefree q:=hQ.squarefree_of_dvd (bD.mp (aa.mp (aa.mp hq).1).1).1;have I0:=gO j5 lZ h;have vH:∑ a ∈ cN q,((h:O) - ‖de h ((a:O)/(q:O))‖ ^ 2) = - ∑ a ∈ cN q,(‖de h ((a:O)/(q:O))‖ ^ 2 - (h:O)):=by rw[← aF];apply ad rfl;intro a _;ring
     rw[vH,I0];have K7:∑ e ∈ q.divisors,eu (q/e)*(h:O)^2 = 0:=by rw[← aB,mC j5,cw (by omega:q ≠ 1),zero_mul]
     rw[← sum_filter_add_sum_filter_not q.divisors (· ≤ h)]at K7;have vV:∑ e ∈ q.divisors.filter (· ≤ h),eu (q/e)*(((h % e:ℕ):O)*((e - h % e:ℕ):O) - (e:O)*(h:O)+(h:O)^2) = (∑ e ∈ q.divisors.filter (· ≤ h),eu (q/e)*(((h % e:ℕ):O)*((e - h % e:ℕ):O) - (e:O)*(h:O)))+(∑ e ∈ q.divisors.filter (· ≤ h),eu (q/e)*(h:O)^2):=by rw[← aD];apply ad rfl;intro e _;ring
     rw[vV];linarith
   have tE:∀ q ∈ gQ,(1/(q.totient:O)^2) * ∑ a ∈ cN q,((h:O) - ‖de h ((a:O)/(q:O))‖ ^ 2) = - ((1/(q.totient:O)^2) * ∑ e ∈ q.divisors.filter (· ≤ h),eu (q/e)*(((h % e:ℕ):O)*((e - h % e:ℕ):O) - (e:O)*(h:O)))+((1/(q.totient:O)^2) * ∑ e ∈ q.divisors.filter (fun e=>¬ e ≤ h),eu (q/e)*(h:O)^2):=by intro q hq;rw[j4 q hq];ring
   rw[ad rfl tE,aD,aF];refine (abs_add_le _ _).trans ?_;rw[abs_neg];have oE:=j3 hQ gz;have w0:=jR hQ gz;linarith
 have w2:4*K ≤ bh (h:O):=by
   have Ik:bi (4*K) < (H0:O):=by
     have:⌊bi (4*K)⌋₊ + 1 ≤ H0:=cu 3 _;have za:bi (4*K) < ((⌊bi (4*K)⌋₊ + 1:ℕ):O):=by push_cast;exact Nat.lt_floor_add_one _
     exact za.trans_le (by exact_mod_cast this)
   have wP:bi (4*K) ≤ (h:O):=Ik.le.trans (by exact_mod_cast hh);have:=log_le_log (bx _) wP;rwa[log_exp]at this
 have D8:- (10*bi 24*(h:O)) ≤ ∑ q ∈ gQ,(1/(q.totient:O)^2) * ∑ a ∈ cN q,((h:O) - ‖de h ((a:O)/(q:O))‖ ^ 2):=(abs_le.mp pu).1;dsimp[K]at w2;nlinarith [bx 12,bx 24]
lemma oC {y h:ℕ} (hh:1 ≤ h) :
 df (primorial y) h ≤ (h:O) * ∏ p ∈ bW y,(1+2/((p:O) - 1)):=by
 let Q:=primorial y;have hQ:Squarefree Q:=squarefree_primorial y;unfold df
 calc ∑ q ∈ cJ Q,
       (1/(q.totient:O)^2) * ∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2
     ≤ ∑ q ∈ cJ Q,((q:O)*(h:O)/(q.totient:O)^2):=by
       apply ae;intro q hq
       have lZ:1 < q:=(aa.mp hq).2;have ny:cN q ⊆ Ico 1 q:=by
         intro a ha;have ql:=am.mp (aa.mp ha).1;have dm:=(aa.mp ha).2;refine ao.mpr ⟨?_,ql⟩;rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | fD
         · exfalso;rw[Nat.coprime_zero_left]at dm;omega
         · exact fD
       have hE:∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2 ≤ (q:O)*(h:O):=by
         calc ∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2
             ≤ ∑ a ∈ Ico 1 q,‖de h ((a:O)/(q:O))‖ ^ 2:=ac ny (fun _ _ _=>ca _)
           _ = ((h % q:ℕ):O)*((q - h % q:ℕ):O):=gq lZ.le h
           _ ≤ (h:O)*(q:O):=by
               have h1:((h % q:ℕ):O) ≤ (h:O):=by exact_mod_cast Nat.mod_le h q
               have h2:((q - h % q:ℕ):O) ≤ (q:O):=by exact_mod_cast Nat.sub_le q (h % q)
               nlinarith only[h1,h2,(bG (h % q):(0:O) ≤ _),(bG (q - h % q):(0:O) ≤ _)]
           _ = (q:O)*(h:O):=cb _ _
       rw[show (q:O)*(h:O)/(q.totient:O)^2 = (1/(q.totient:O)^2)*((q:O)*(h:O)) by ring]
       exact b3 hE (by positivity)
   _ ≤ (h:O) * ∑ q ∈ Q.divisors,((q:O)/(q.totient:O)^2):=by
       have qA:∑ q ∈ cJ Q,((q:O)*(h:O)/(q.totient:O)^2) = (h:O) * ∑ q ∈ cJ Q,((q:O)/(q.totient:O)^2):=by rw[aA];apply ad rfl;intro q _;ring
       rw[qA];exact b3
         (ac (ak (1 < ·) Q.divisors)
           fun _ _ _=>by positivity)
         (by positivity)
   _ = (h:O) * ∏ p ∈ Q.primeFactors,(1+(p:O)/(p.totient:O)^2):=by
       congr 1
       exact cY hQ _ (by simp) (fun a b _ dm=>by
         rw[bV dm,bO,bO];ring)
   _ ≤ (h:O) * ∏ p ∈ bW y,(1+2/((p:O) - 1)):=by
       have _:=hh;rw[show Q.primeFactors = bW y from primeFactors_primorial y];apply b3 _ (bG h);apply aQ (fun _ _=>by positivity)
       intro p hp;have ku:=Nat.prime_of_mem_primesLE hp;rw[Nat.totient_prime ku,bQ ku.one_lt.le,bR];have fA:(2:O) ≤ p:=by exact_mod_cast ku.two_le
       have gP:0 < (p:O) - 1:=by linarith
       have h1:(p:O)/((p:O) - 1)^2 ≤ 2/((p:O) - 1):=by
         rw[div_le_div_iff₀ (sq_pos_of_pos gP) gP];nlinarith
       linarith
lemma ik (Q h:ℕ):0 ≤ df Q h:=af fun _ _=>b7 (by positivity) (af fun _ _=>ca _)
lemma iW (Q h:ℕ):0 ≤ dG Q h:=b7 (bG h) (af fun _ _=>by positivity)
lemma uI (y h:ℕ) :
 dG (primorial y) h ≤ (h:O) * ∏ p ∈ bW y,(1+1/((p:O) - 1)):=by
 let Q:=primorial y;have hQ:Squarefree Q:=squarefree_primorial y;unfold dG
 apply b3 _ (bG h)
 calc ∑ q ∈ cJ Q,(1/(q.totient:O))
     ≤ ∑ q ∈ Q.divisors,(1/(q.totient:O)):=ac (ak (1 < ·) Q.divisors) fun _ _ _=>by positivity
   _ = ∏ p ∈ Q.primeFactors,((p:O)/((p:O) - 1)):=il hQ
   _ = ∏ p ∈ bW y,(1+1/((p:O) - 1)):=by
       rw[show Q.primeFactors = bW y from primeFactors_primorial y];apply ah rfl;intro p hp;have ku:=Nat.prime_of_mem_primesLE hp;have:(p:O) - 1 ≠ 0:=sub_ne_zero.mpr (by exact_mod_cast ku.ne_one);field_simp;ring
def dq (y:ℕ) (D:Finset ℤ):O:=∏ p ∈ (range (y+1)).subtype Nat.Prime,localFactor D p
def dS (y:ℕ) (D:Finset ℤ):O:=∑ T ∈ D.powerset,(-1:O)^(D \ T).card*dq y T
def di (k h:ℕ):Finset (Fin k → ℤ):=(bA (fun _:Fin k=>Icc (1:ℤ) h)).filter Function.Injective
def cI (Q:ℕ):O:=(Q:O)/(Q.totient:O)
def iv (Q:ℕ) (n:ℤ):O:=if bC n.natAbs Q then cI Q - 1 else -1
def d6 (Q h:ℕ) (x:ℕ):O:=∑ d ∈ Icc (1:ℤ) h,iv Q ((x:ℤ)+d)
def cZ (Q k h:ℕ) (x:ℕ):O:=∑ d ∈ di k h,∏ i:Fin k,iv Q ((x:ℤ)+d i)
def g6 (Q k h:ℕ):O:=(1/(Q:O)) * ∑ x ∈ range Q,cZ Q k h x
def dQ (Q k h:ℕ):O:=(1/(Q:O)) * ∑ x ∈ range Q,d6 Q h x^k
def cM (m:ℕ):O:=((2*m).factorial:O)/((2:O)^m*(m.factorial:O))
def cL (k r:ℕ):O:=(k.factorial:O)/(((k - 2*r).factorial:O)*(r.factorial:O)*(2:O)^r)
def dA (Q k h:ℕ):ℂ:=∑ q ∈ bA (fun _:Fin k=>cJ Q),∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0),
   ∏ i:Fin k,((eu (q i)/((q i).totient:O):O):ℂ)*de h ((a i:O)/(q i:O))
def cQ {r:ℕ} (q:Fin (2*r) → ℕ):Prop:=∃ e:Fin (2*r) ≃ Fin r × Fin 2,(∀ j:Fin r,q (e.symm (j,0)) = q (e.symm (j,1))) ∧(∀ j1 j2:Fin r,j1 ≠ j2 → q (e.symm (j1,0)) ≠ q (e.symm (j2,0)))
private def sr (h:ℕ) (θ:O):O:=if cH θ = 0 then (h:O) else min (h:O) (1/cH θ)
private lemma dJ (h:ℕ) (θ:O):sr h θ = cX h θ:=by
 unfold sr cX;by_cases hz:cH θ = 0
 · simp[hz]
 · have hd:0 < cH θ:=lt_of_le_of_ne (fe θ) (Ne.symm hz)
   rw[cw hz];split_ifs with eD
   · exact cr ((le_div_iff₀ hd).mpr (by linarith only[eD]))
   · push Not at eD
     exact cq ((div_lt_iff₀ hd).mpr (by linarith only[eD])).le
private lemma ej (y:ℕ):1 ≤ primorial y:=bK (primorial_ne_zero y)
private lemma fq {Q:ℕ} (hQ:Squarefree Q) (f:ℕ → O)
 (h1:f 1 = 1) (en:∀ a b,a*b ∣ Q → bC a b → f (a*b) = f a*f b) :
 ∑ d ∈ Q.divisors,f d = ∏ p ∈ Q.primeFactors,(1+f p):=by
 have qc:∀ n:ℕ,n ∣ Q → ∑ d ∈ n.divisors,f d = ∏ p ∈ n.primeFactors,(1+f p):=by
  intro n;induction n using Nat.strong_induction_on with
  | h n ih=>
    intro hn;have Ie:Squarefree n:=hQ.squarefree_of_dvd hn;have Eb:n ≠ 0:=Ie.ne_zero;by_cases tC:n = 1
    · subst tC;simp[h1]
    · let p:=n.minFac
      have hp:p.Prime:=Nat.minFac_prime tC;have na:p ∣ n:=Nat.minFac_dvd n;let m:=n/p;have px:p*m = n:=Nat.mul_div_cancel' na;have ui:m < n:=Nat.div_lt_self (bK Eb) hp.one_lt;have rg:m ∣ Q:=(Nat.div_dvd_of_dvd na).trans hn;have dm:bC p m:=by
       rw[hp.coprime_iff_not_dvd];intro hpm_dvd;exact hp.not_isUnit (Ie p (by rw[← px];exact cn p hpm_dvd))
      rw[← px,ga p m,aJ (ff dm)];rw[sum_product,hp.divisors,sum_pair hp.ne_one.symm];have it:(∑ y ∈ m.divisors,f (1*y))+(∑ y ∈ m.divisors,f (p*y)) = (1+f p) * ∑ y ∈ m.divisors,f y:=by
       have Em:∑ y ∈ m.divisors,f (1*y) = ∑ y ∈ m.divisors,f y:=ad rfl fun y _=>by rw[cc]
       have Kv:∑ y ∈ m.divisors,f (p*y) = f p * ∑ y ∈ m.divisors,f y:=by
        rw[aA];apply ad rfl;intro y hy;have kS:y ∣ m:=(bD.mp hy).1;exact en p y ((cn p kS).trans (px ▸ hn)) (dm.coprime_dvd_right kS)
       rw[Em,Kv];ring
      rw[it,ih m ui rg,dm.primeFactors_mul,aO dm.disjoint_primeFactors,hp.primeFactors,aN]
 exact qc Q (dvd_refl Q)
namespace jT
private abbrev fT (y:ℕ):Finset Nat.Primes:=(range (y+1)).subtype Nat.Prime
private lemma eN {p:Nat.Primes} {y:ℕ} :
 p ∈ fT y ↔ p.val ≤ y:=by
 change (⟨p.val,p.prop⟩:{n:ℕ // n.Prime}) ∈ (range (y+1)).subtype Nat.Prime ↔ _;rw[Finset.mem_subtype,am,Nat.lt_succ_iff]
private lemma om (j:ℕ) {u:O} (hu:0 ≤ u) (Qn:u ≤ 1) :
 0 ≤ (1 - u)^j - (1 - (j:O)*u) ∧(1 - u)^j - (1 - (j:O)*u) ≤ (j:O)^2*u^2:=by
 induction j with
 | zero=>norm_num
 | succ j ih=>
   rw[cy,Nat.cast_succ];have he:(1 - u)^j*(1 - u) - (1 - ((j:O)+1)*u) = ((1 - u)^j - (1 - (j:O)*u))*(1 - u)+(j:O)*u^2:=by ring
   rw[he];constructor
   · exact cD (b7 ih.1 (sub_nonneg.mpr Qn)) (by positivity)
   · calc
       _ ≤ ((j:O)^2*u^2)*(1 - u)+(j:O)*u^2:=add_le_add_left (b4 ih.2 (sub_nonneg.mpr Qn)) _
       _ ≤ (j:O)^2*u^2+(j:O)*u^2:=by
         have hm:=b3 (show 1 - u ≤ 1 by linarith only[hu])
           (show 0 ≤ (j:O)^2*u^2 by positivity)
         exact add_le_add_left (by simpa only[cz]using hm) _
       _ ≤ _:=by
         have h:=b7 (show 0 ≤ (j:O)+1 by positivity) (ca u)
         nlinarith only[h]
private def dl (j:ℕ):O:=(2:O)^j*(j:O)^2
private lemma iC (j:ℕ):0 ≤ dl j:=by
 unfold dl;positivity
private lemma ng {j k:ℕ} (h:j ≤ k) :
 dl j ≤ dl k:=by
 unfold dl;gcongr;norm_num
private lemma i3 {D:Finset ℤ} {h:ℕ} (hD:D ⊆ Icc (1:ℤ) h)
 {p:Nat.Primes} (hp:h < p.val) :
 localFactor D p ≤ 1 ∧ 1 - localFactor D p ≤ dl D.card/(p.val:O)^2:=by
 let j:=D.card;let u:=1/(p.val:O);have fA:(2:O) ≤ p.val:=by exact_mod_cast p.prop.two_le
 have hu:0 ≤ u:=by positivity
 have oB:u ≤ (1:O)/2:=by
   dsimp[u];exact one_div_le_one_div_of_le (by norm_num) fA
 have hn:0 < (1 - u)^j:=pow_pos (by linarith only[oB]) _;have tI:((1:O)/2)^j ≤ (1 - u)^j:=pow_le_pow_left₀ (by norm_num) (by linarith only[oB]) _;obtain⟨Qq,Qy⟩:=om j hu (by linarith only[oB]);have iK:localFactor D p = (1 - (j:O)*u)/(1 - u)^j:=by
   unfold localFactor;rw[OMA.R_arxiv_2109_03767_R1.nu_eq_card_of_le hD hp];simp only[u,j,div_eq_mul_inv];ring
 rw[iK];constructor
 · exact (div_le_one₀ hn).mpr (by linarith only[Qq])
 · calc
     _ = ((1 - u)^j - (1 - (j:O)*u))/(1 - u)^j:=by field_simp
     _ ≤ ((j:O)^2*u^2)/(1 - u)^j:=ci Qy hn.le
     _ ≤ ((j:O)^2*u^2)/(((1:O)/2)^j):=cj (by positivity) (pow_pos (by norm_num) _) tI
     _ = _:=by
       simp only[j,u,dl,div_eq_mul_inv,cc,inv_pow,inv_inv];ring
private lemma io {D:Finset ℤ} {h y:ℕ} (hD:D ⊆ Icc (1:ℤ) h)
 (hy:h ≤ y) :
 Multipliable (fun p:{p:Nat.Primes // p ∉ fT y}=>localFactor D p.val):=by
 let s:=fT y;let F (p:{p:Nat.Primes // p ∉ s}):=localFactor D p.val;have eE:Function.Injective (fun p:{p:Nat.Primes // p ∉ s}=>p.val.val):=fun _ _ he=>Subtype.ext (Subtype.ext he)
 have Nw:Summable (fun n:ℕ=>dl D.card/(n:O)^2):=by
  simpa only[div_eq_mul_inv]using
   ((Real.summable_nat_pow_inv (p:=2)).mpr (by decide)).mul_left (dl D.card)
 have hs:Summable (fun p=>F p - 1):=by
  apply (Nw.comp_injective eE).of_norm_bounded
  intro p;have hp:h < p.val.val:=hy.trans_lt (lt_of_not_ge (fun hp=>p.prop (eN.mpr hp)))
  obtain⟨hl,hu⟩:=i3 hD hp;change ‖localFactor D p.val - 1‖ ≤ _;rw[Real.norm_of_nonpos (sub_nonpos.mpr hl),neg_sub];exact hu
 apply (Real.multipliable_one_add_of_summable hs).congr
 intro p;ring
private lemma kz {ι:Type*} (s:Finset ι) (f:ι → O)
 (Kg:∀ i,0 ≤ f i) (qu:∀ i,f i ≤ 1) :
 1 - (∏ i ∈ s,f i) ≤ ∑ i ∈ s,(1 - f i):=by
 induction s using Finset.induction_on with
 | empty=>simp only[prod_empty,sub_self,aH,le_refl]
 | insert i s hi ih=>
   rw[be hi,aL hi];have gW:∏ j ∈ s,f j ≤ 1:=prod_le_one (fun j _=>Kg j) (fun j _=>qu j)
   have hm:f i*(1 - ∏ j ∈ s,f j) ≤ 1 - ∏ j ∈ s,f j:=mul_le_of_le_one_left (sub_nonneg.mpr gW) (qu i);linarith only[ih,hm]
private lemma ln {ι:Type*} (s:Finset ι) (val:ι → ℕ)
 (eE:Set.InjOn val s) (y:ℕ) (hy:∀ i ∈ s,y < val i) :
 (∑ i ∈ s,1/((val i:ℕ):O)^2) ≤ 2/((y+1:ℕ):O):=by
 let g (n:ℕ):O:=((n:O)+1)⁻¹ - ((n:O)+2)⁻¹;let b:=s.sup val;have hg (n:ℕ):0 ≤ g n:=by
  unfold g;exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith only[]))
 have gg (i:ι) (hi:i ∈ s) :
  1/(val i:O)^2 ≤ 2*g (val i - 1):=by
  have Kh:1 ≤ val i:=by have:=hy i hi;omega
  have hv:(1:O) ≤ val i:=by exact_mod_cast Kh
  simp only[g,bQ Kh,bR,sub_add_cancel];have he:(val i:O) - 1+2 = (val i:O)+1:=by ring
  rw[he];have hp:0 < (val i:O):=by linarith only[hv]
  have hq:0 < (val i:O)+1:=by linarith only[hv]
  field_simp;nlinarith only[hv]
 have hi:Set.InjOn (fun i=>val i - 1) s:=by
  intro i hi j hj he;apply eE hi hj;have h1:=hy i hi;have h2:=hy j hj;dsimp at he;omega
 have dr:s.image (fun i=>val i - 1) ⊆ Ico y b:=by
  intro i hi;obtain⟨j,hj,rfl⟩:=av.mp hi;have hb:val j ≤ b:=Finset.le_sup hj;have Vb:=hy j hj;exact ao.mpr ⟨by omega,by omega⟩
 have it:(∑ n ∈ Ico y b,g n) ≤ ((y:O)+1)⁻¹:=by
  by_cases h:y ≤ b
  · have m2 (n:ℕ):g n = ((n:O)+1)⁻¹ - (((n+1:ℕ):O)+1)⁻¹:=by
     simp only[g,Nat.cast_add,bR,add_assoc,one_add_one_eq_two]
    calc
     _ = ∑ n ∈ Ico y b,(((n:O)+1)⁻¹ - (((n+1:ℕ):O)+1)⁻¹):=ad rfl fun n _=>m2 n
     _ = ((y:O)+1)⁻¹ - ((b:O)+1)⁻¹:=by
      have ht:=cg Neg.neg (Finset.sum_Ico_sub (fun n:ℕ=>((n:O)+1)⁻¹) h)
      simpa only[← aF,neg_sub]using ht
     _ ≤ _:=sub_le_self _ (by positivity)
  · rw[Ico_eq_empty_of_le (le_of_not_ge h),aH]
    positivity
 calc
  _ ≤ ∑ i ∈ s,2*g (val i - 1):=ae gg
  _ = 2 * ∑ n ∈ s.image (fun i=>val i - 1),g n:=by rw[aJ hi,aA]
  _ ≤ 2 * ∑ n ∈ Ico y b,g n:=b3 (ac dr (fun n _ _=>hg n)) (by norm_num)
  _ ≤ _:=by
    rw[Nat.cast_add,bR,div_eq_mul_inv];exact b3 it (by norm_num)
private lemma qm (h:ℕ) (hh:1 ≤ h) :
 (∏ n ∈ Icc 2 h,(n:O)/((n:O) - 1)) = (h:O):=by
 obtain⟨m,rfl⟩:∃ m:ℕ,h = m+1:=⟨h - 1,by omega⟩
 induction m with
 | zero=>norm_num
 | succ m ih=>
   rw[prod_Icc_succ_top (show 2 ≤ m+1+1 by omega),ih (by omega)]
   push_cast;have hm:(m:O)+1 ≠ 0:=by positivity
   field_simp;ring
private lemma jy (D:Finset ℤ) (y:ℕ):0 ≤ dq y D:=ag (fun p _=>OMA.R_arxiv_2109_03767_R1.local_nonneg D p)
private lemma iE {D:Finset ℤ} {h y:ℕ} (hD:D ⊆ Icc (1:ℤ) h)
 (hh:1 ≤ h) (hy:h ≤ y):dq y D ≤ (h:O)^D.card:=by
 have dr:fT h ⊆ fT y:=fun p hp=>eN.mpr ((eN.mp hp).trans hy)
 calc
  _ ≤ dq h D:=prod_le_prod_of_subset_of_le_one dr (fun p _=>OMA.R_arxiv_2109_03767_R1.local_nonneg D p)
    (fun p _ hp=>(i3 hD (lt_of_not_ge (fun hn=>hp (eN.mpr hn)))).1)
  _ ≤ ∏ p ∈ fT h,((p.val:O)/((p.val:O) - 1))^D.card:=by
   apply aQ (fun p _=>OMA.R_arxiv_2109_03767_R1.local_nonneg D p)
   intro p _;have hp:(1:O) < p.val:=by exact_mod_cast p.prop.one_lt
   have lB:(0:O) < p.val:=zero_lt_one.trans hp;have hm:0 < (p.val:O) - 1:=sub_pos.mpr hp;have he:(((1:O) - 1/p.val)^D.card)⁻¹ = ((p.val:O)/((p.val:O) - 1))^D.card:=by
     rw[← inv_pow];have h:((1:O) - 1/p.val)⁻¹ = (p.val:O)/((p.val:O) - 1):=by field_simp
     rw[h]
   rw[localFactor,he];exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  _ ≤ ∏ n ∈ Icc 2 h,((n:O)/((n:O) - 1))^D.card:=by
   let S:=(fT h).map (show Nat.Primes ↪ ℕ from
    ⟨fun p=>p.val,fun _ _ he=>Subtype.ext he⟩)
   change (∏ p ∈ fT h,((p.val:O)/((p.val:O) - 1))^D.card) ≤ _;have rN:(∏ n ∈ S,((n:O)/((n:O) - 1))^D.card) = ∏ p ∈ fT h,((p.val:O)/((p.val:O) - 1))^D.card:=by
    unfold S;rw[prod_map];rfl
   rw[← rN];have hS:S ⊆ Icc 2 h:=by
    intro n hn;obtain⟨p,hp,rfl⟩:=mem_map.mp hn;exact an.mpr ⟨p.prop.two_le,eN.mp hp⟩
   have hn (n:ℕ) (hn:n ∈ Icc 2 h):1 ≤ ((n:O)/((n:O) - 1))^D.card:=by
    have h2:(2:O) ≤ n:=by exact_mod_cast (an.mp hn).1
    apply one_le_pow₀
    exact (le_div_iff₀ (by linarith only[h2]:0 < (n:O) - 1)).mpr (by linarith only[h2])
   exact prod_le_prod_of_subset_of_one_le hS
    (fun n hn'=>b9.trans (hn n (hS hn'))) (fun n hn' _=>hn n hn')
  _ = _:=by rw[prod_pow,qm h hh]
private lemma mq {ι:Type*} (v:ι → ℕ) (hv:Function.Injective v)
 (y:ℕ) (hy:∀ i,y < v i) (f:ι → O) (hf:Multipliable f)
 (Kg:∀ i,0 ≤ f i) (qu:∀ i,f i ≤ 1) (C:O) (hC:0 ≤ C)
 (gg:∀ i,1 - f i ≤ C/(v i:O)^2) :
 (∏' i,f i) ≤ 1 ∧ 1 - 2*C/((y+1:ℕ):O) ≤ ∏' i,f i:=by
 refine ⟨hasProd_le_of_prod_le hf.hasProd
  (fun E=>Finset.prod_le_one (fun i _=>Kg i) (fun i _=>qu i)),
  le_hasProd_of_le_prod hf.hasProd fun E=>?_⟩
 have ha:=kz E f Kg qu;have it:(∑ i ∈ E,(1 - f i)) ≤ 2*C/((y+1:ℕ):O):=by
  calc
   _ ≤ ∑ i ∈ E,C*(1/(v i:O)^2):=by
    apply ae
    intro i _;simpa only[mul_one_div]using gg i
   _ = C*(∑ i ∈ E,1/(v i:O)^2):=by rw[aA]
   _ ≤ _:=by
     rw[cb 2,mul_div_assoc];exact b3
       (ln E v hv.injOn y (fun i _=>hy i)) hC
 linarith only[ha,it]
lemma er {D:Finset ℤ} {h y:ℕ}
 (hD:D ⊆ Icc (1:ℤ) h) (hh:1 ≤ h) (hy:h ≤ y) :
 |singularSeries D - dq y D| ≤ (h:O)^D.card*(2*((2:O)^D.card*(D.card:O)^2)/(y:O)):=by
 let s:=fT y;let F (p:Nat.Primes):O:=localFactor D p;let f (p:{p:Nat.Primes // p ∉ s}):O:=F p.val;let v (p:{p:Nat.Primes // p ∉ s}):ℕ:=p.val.val;have Qo:Multipliable f:=io hD hy;have hv:Function.Injective v:=fun _ _ he=>Subtype.ext (Subtype.ext he)
 have pS (p:{p:Nat.Primes // p ∉ s}):y < v p:=lt_of_not_ge (fun hp=>p.prop (eN.mpr hp))
 have jP (p:{p:Nat.Primes // p ∉ s}) :
  f p ≤ 1 ∧ 1 - f p ≤ dl D.card/(v p:O)^2:=
  i3 hD (hy.trans_lt (pS p))
 obtain⟨hu,hl⟩:=mq v hv y pS f Qo
  (fun p=>OMA.R_arxiv_2109_03767_R1.local_nonneg D p.val) (fun p=>(jP p).1)
  (dl D.card) (iC _) (fun p=>(jP p).2)
 have xk:HasProd (fun p:(s:Set Nat.Primes)=>F p.val) (dq y D):=s.hasProd F
 have qr:HasProd (fun p:((s:Set Nat.Primes)ᶜ:Set Nat.Primes)=>F p.val)
  (∏' p,f p):=Qo.hasProd
 have gW:HasProd F (dq y D*(∏' p,f p)):=xk.mul_compl qr;have he:dq y D*(∏' p,f p) = singularSeries D:=gW.tprod_eq.symm;have h7:|singularSeries D - dq y D| ≤ (h:O)^D.card*(2*dl D.card/((y+1:ℕ):O)):=by
  rw[← he,← mul_sub_one,cA,b8 (jy D y),abs_of_nonpos (sub_nonpos.mpr hu),neg_sub];exact cm (iE hD hh hy) (by linarith only[hl])
    (sub_nonneg.mpr hu) (by positivity)
 refine h7.trans ?_
 have Kd:(0:O) < y:=by exact_mod_cast (hh.trans hy)
 have vU:(y:O) ≤ ((y+1:ℕ):O):=by exact_mod_cast (Nat.le_succ y)
 have z5:0 ≤ 2*dl D.card:=b7 (by norm_num) (iC _);have ij:2*dl D.card/((y+1:ℕ):O) ≤ 2*dl D.card/(y:O):=cj z5 Kd vU;exact b3 ij (by positivity)
private abbrev mb (y:ℕ):={p:Nat.Primes // p ∈ fT y}
private def dj (y:ℕ):ℕ:=∏ p:mb y,p.val.val
private lemma jt (y:ℕ):dj y = primorial y:=by
 unfold dj primorial;refine Finset.prod_bij (fun (p:mb y) _=>p.val.val) ?_ ?_ ?_ (fun _ _=>rfl)
 · intro p _
   exact aa.mpr ⟨am.mpr (Nat.lt_succ_of_le (eN.mp p.prop)),p.val.prop⟩
 · intro p _ q _ he
   exact Subtype.ext (Subtype.ext he)
 · intro n hn
   obtain⟨Sg,F4⟩:=aa.mp hn;have eD:n ≤ y:=Nat.lt_succ_iff.mp (am.mp Sg);exact ⟨⟨⟨n,F4⟩,eN.mpr eD⟩,al _,rfl⟩
private instance sieveMod_neZero (y:ℕ):NeZero (dj y):=⟨prod_ne_zero_iff.mpr (fun p _=>p.val.prop.ne_zero)⟩
private instance pidx_neZero {y:ℕ} (p:mb y):NeZero p.val.val:=⟨p.val.prop.ne_zero⟩
private lemma kA {ι:Type*} (s:Finset ι) (f:ι → ℕ)
 (hp:∀ i ∈ s,(f i).Prime) (eE:Set.InjOn f s) :
 (∏ i ∈ s,f i).totient = ∏ i ∈ s,(f i - 1):=by
 induction s using Finset.induction_on with
 | empty=>simp only[prod_empty,Nat.totient_one]
 | insert a s ha ih=>
   rw[be ha,be ha];have ro:(f a).Prime:=hp a (ba a s);have dm:bC (f a) (∏ i ∈ s,f i):=by
    refine bC.prod_right fun i hi=>?_
    have J8:(f i).Prime:=hp i (a9 hi);refine (Nat.coprime_primes ro J8).mpr ?_;intro he;exact ha (eE (ba a s) (a9 hi) he ▸ hi)
   rw[bV dm,Nat.totient_prime ro,ih (fun i hi=>hp i (a9 hi)) (eE.mono (subset_insert a s))]
private lemma mR (y:ℕ) :
 cI (dj y) = ∏ p:mb y,(1 - 1/(p.val.val:O))⁻¹:=by
 unfold cI dj;have iZ:(∏ p:mb y,p.val.val).totient = ∏ p:mb y,(p.val.val - 1):=kA univ (fun p:mb y=>p.val.val)
   (fun p _=>p.val.prop)
   (fun p _ q _ he=>Subtype.ext (Subtype.ext he))
 rw[iZ,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib];apply ah rfl;intro p _;have gP:1 ≤ p.val.val:=p.val.prop.one_le;have jz:(1:O) < p.val.val:=by exact_mod_cast p.val.prop.one_lt
 have fD:(0:O) < p.val.val:=zero_lt_one.trans jz;have hm:(p.val.val:O) - 1 ≠ 0:=(sub_pos.mpr jz).ne';rw[bQ gP,bR];field_simp
private def gm (y:ℕ) :
 ZMod (dj y) ≃+* ((p:mb y) → ZMod p.val.val):=by
 apply ZMod.prodEquivPi
 intro p q hpq;exact (Nat.coprime_primes p.val.prop q.val.prop).mpr fun h=>hpq (Subtype.ext (Subtype.ext h))
private def pj {y:ℕ} (p:mb y) (D:Finset ℤ):Finset (ZMod p.val.val):=D.image (fun d:ℤ=>-(d:ZMod p.val.val))
private lemma o9 {y:ℕ} (p:mb y) (D:Finset ℤ) :
 (pj p D).card = nu p.val D:=by
 let r:=p.val.val;let c (d:ℤ):=(d:ZMod r);calc
  _ = ((D.image c).image (fun z:ZMod r=>-z)).card:=
   cg Finset.card (Finset.image_image (s:=D) (f:=c) (g:=fun z:ZMod r=>-z)).symm
  _ = _:=card_image_of_injective _ neg_injective
private lemma nj {y:ℕ} (x:ZMod (dj y)) (d:ℤ) :
 IsUnit (x+(d:ZMod (dj y))) ↔
  ∀ p:mb y,gm y x p ≠ -(d:ZMod p.val.val):=by
 rw[← MulEquiv.isUnit_map (gm y),map_add,map_intCast,Pi.isUnit_iff];apply forall_congr';intro p;let:Fact p.val.val.Prime:=⟨p.val.prop⟩;change IsUnit (gm y x p+(d:ZMod p.val.val)) ↔ _;rw[isUnit_iff_ne_zero];exact not_congr add_eq_zero_iff_eq_neg
private lemma mP (y:ℕ) (D:Finset ℤ) :
 ((univ:Finset (ZMod (dj y))).filter
  (fun x=>∀ d ∈ D,IsUnit (x+(d:ZMod (dj y))))).card =
  ∏ p:mb y,(p.val.val - nu p.val D):=by
 let A:=(univ:Finset (ZMod (dj y))).filter
  (fun x=>∀ d ∈ D,IsUnit (x+(d:ZMod (dj y))))
 let B:=bA (fun p:mb y=>(pj p D)ᶜ)
 have he (x:ZMod (dj y)):x ∈ A ↔ gm y x ∈ B:=by
  simp only[A,B,aa,al,true_and,bB,mem_compl,nj,pj,av,not_exists,not_and];constructor
  · intro h p d hd he
    exact h d hd p he.symm
  · intro h d hd p he
    exact h p d hd he.symm
 have hc:A.card = B.card:=Finset.card_bij (fun x _=>gm y x)
  (fun x hx=>(he x).mp hx) (fun x _ z _ hxz=>(gm y).injective hxz)
  (fun z hz=>⟨(gm y).symm z,(he _).mpr (by simpa only[RingEquiv.apply_symm_apply]using hz),(gm y).apply_symm_apply z⟩)
 rw[hc];simp only[B,Fintype.card_piFinset,card_compl,ZMod.card,o9]
private lemma gT (n:ℤ) (Q:ℕ) :
 IsUnit (n:ZMod Q) ↔ bC n.natAbs Q:=by
 rcases Int.natAbs_eq n with h | h
 · conv_lhs=>rw[h]
   simpa only[b0]using ZMod.isUnit_iff_coprime n.natAbs Q
 · conv_lhs=>rw[h]
   rw[Int.cast_neg,b0];have vH:IsUnit (-(n.natAbs:ZMod Q)) ↔ IsUnit (n.natAbs:ZMod Q):=⟨fun hu=>by simpa only[neg_neg]using hu.neg,fun hu=>hu.neg⟩
   rw[vH];exact ZMod.isUnit_iff_coprime n.natAbs Q
private lemma jw (Q:ℕ) [NeZero Q] (f:ZMod Q → O) :
 ∑ x ∈ range Q,f (x:ZMod Q) = ∑ z:ZMod Q,f z:=by
 refine a7 (fun x _=>(x:ZMod Q)) (fun _ _=>al _) ?_ ?_ (fun _ _=>rfl)
 · intro a ha b hb he
   have wF:a < Q:=am.mp ha;have Sv:b < Q:=am.mp hb;have K0:=cg ZMod.val he;rwa[ZMod.val_natCast_of_lt wF,ZMod.val_natCast_of_lt Sv]at K0
 · intro z _
   exact ⟨z.val,am.mpr (ZMod.val_lt z),ZMod.natCast_zmod_val z⟩
private lemma gK (y:ℕ) (T:Finset ℤ) :
 dq y T = (1/(dj y:O)) * ∑ x ∈ range (dj y),∏ d ∈ T,(if bC ((x:ℤ)+d).natAbs (dj y) then cI (dj y) else 0):=by
 have Fm (x:ℕ) (d:ℤ) :
  bC ((x:ℤ)+d).natAbs (dj y) ↔
   IsUnit ((x:ZMod (dj y))+(d:ZMod (dj y))):=by
  rw[← gT,Int.cast_add,b0]
 simp_rw [Fm]
 rw[jw (dj y)
  (fun z=>∏ d ∈ T,if IsUnit (z+(d:ZMod (dj y))) then cI (dj y) else 0)]
 have gg (z:ZMod (dj y)) :
  (∏ d ∈ T,if IsUnit (z+(d:ZMod (dj y))) then cI (dj y) else 0) = if ∀ d ∈ T,IsUnit (z+(d:ZMod (dj y))) then
    cI (dj y)^T.card else 0:=by
  by_cases h:∀ d ∈ T,IsUnit (z+(d:ZMod (dj y)))
  · rw[cx h]
    calc
     _ = ∏ _d ∈ T,cI (dj y):=ah rfl fun d hd=>cx (h d hd)
     _ = _:=aP _
  · rw[cw h]
    push Not at h
    obtain⟨d,hd,hz⟩:=h;exact prod_eq_zero hd (cw hz)
 simp_rw [gg]
 rw[← bc,aG,b5,mP,one_div_mul_eq_div,mR];unfold dq dj;rw[← prod_attach,← prod_pow,Nat.cast_prod,Nat.cast_prod,← a6,← prod_div_distrib];apply ah rfl;intro p _;let r:=p.val.val;let n:=nu r T;have hn:n ≤ r:=OMA.R_arxiv_2109_03767_R1.nu_le_prime T p.val;have hp:(0:O) < r:=by exact_mod_cast p.val.prop.pos
 change (((1:O) - 1/(r:O))^T.card)⁻¹ * (1 - (n:O)/r) = (((r - n:ℕ):O)*((1 - 1/(r:O))⁻¹)^T.card)/(r:O);rw[bQ hn,inv_pow];field_simp
private lemma jo (y:ℕ) (T:Finset ℤ) :
 dq y T = (1/(primorial y:O)) * ∑ x ∈ range (primorial y),∏ d ∈ T,(if bC ((x:ℤ)+d).natAbs (primorial y) then cI (primorial y) else 0):=by
 rw[← jt y];exact gK y T
private lemma ho (y:ℕ) (D:Finset ℤ) :
 dS y D = (1/(primorial y:O)) * ∑ x ∈ range (primorial y),∏ d ∈ D,iv (primorial y) ((x:ℤ)+d):=by
 unfold dS;simp_rw [jo,← cv,cb ((-1:O)^_) (1/(primorial y:O)),cv,← aA];congr 1;simp_rw [aA];rw[aW];apply ad rfl;intro x _;have hw (d:ℤ):iv (primorial y) ((x:ℤ)+d) = (if bC ((x:ℤ)+d).natAbs (primorial y) then cI (primorial y) else 0)+(-1:O):=by
  unfold iv;by_cases hc:bC ((x:ℤ)+d).natAbs (primorial y)
  · rw[cx hc,cx hc];ring
  · rw[cw hc,cw hc];ring
 simp_rw [hw]
 rw[prod_add];apply ad rfl;intro T _;rw[aP,cb]
private lemma eV (y k h:ℕ) :
 g6 (primorial y) k h = ∑ d ∈ di k h,dS y (univ.image d):=by
 unfold g6 cZ;rw[aW,aA];apply ad rfl;intro d hd;rw[ho];congr 1;apply ad rfl;intro x _;rw[prod_image (aa.mp hd).2.injOn]
private lemma jm {k h:ℕ} {d:Fin k → ℤ} (hd:d ∈ di k h) :
 univ.image d ⊆ Icc (1:ℤ) h:=by
 intro t ht;obtain⟨i,_,rfl⟩:=av.mp ht;exact bB.mp (aa.mp hd).1 i
private lemma kt {k h:ℕ} {d:Fin k → ℤ} (hd:d ∈ di k h) :
 (univ.image d).card = k:=by
 rw[card_image_of_injective _ (aa.mp hd).2,card_univ,Fintype.card_fin]
private lemma ld (k h:ℕ):(di k h).card ≤ h^k:=by
 unfold di;refine (card_filter_le _ _).trans_eq ?_;rw[Fintype.card_piFinset_const];congr 1;rw[Int.card_Icc];omega
private lemma gy {D:Finset ℤ} {k h y:ℕ}
 (hD:D ⊆ Icc (1:ℤ) h) (hk:D.card ≤ k) (hh:1 ≤ h) (hy:h ≤ y) :
 |singularSeriesZero D - dS y D| ≤ (2:O)^k*((h:O)^k*(2*dl k/(y:O))):=by
 unfold singularSeriesZero dS;rw[← aE];calc
  _ ≤ ∑ T ∈ D.powerset,|(-1:O)^(D \ T).card*singularSeries T -
   (-1:O)^(D \ T).card*dq y T|:=abs_sum_le_sum_abs _ _
  _ ≤ ∑ _T ∈ D.powerset,(h:O)^k*(2*dl k/(y:O)):=by
   apply ae
   intro T hT;have P7:=bb.mp hT;have Q3:=(aj P7).trans hk;rw[← mul_sub,cA,abs_pow,abs_neg,abs_one,one_pow,cc];refine (er (P7.trans hD) hh hy).trans ?_;have h1:(h:O)^T.card ≤ (h:O)^k:=pow_le_pow_right₀ (by exact_mod_cast hh) Q3;have h2:dl T.card ≤ dl k:=ng Q3;have h3:2*dl T.card/(y:O) ≤ 2*dl k/(y:O):=ci (b3 h2 (by norm_num)) (by positivity);exact cm h1 h3 (by positivity) (by positivity)
  _ ≤ _:=by
   rw[aG,b5];apply b4 _ (by unfold dl;positivity);rw[card_powerset];exact_mod_cast Nat.pow_le_pow_right (by decide:1 ≤ 2) hk
lemma eC (k h:ℕ) (hh:1 ≤ h) :
 |R k h - g6 (primorial (h^(2*k+2))) k h| ≤ (2:O)^(2*k+1)*((k:O)^2+1):=by
 let y:=h^(2*k+2);have Rc:(1:O) ≤ h:=by exact_mod_cast hh
 have hy:h ≤ y:=by
   change h ≤ h^(2*k+2);simpa only[pow_one]using Nat.pow_le_pow_right hh (show 1 ≤ 2*k+2 by omega)
 rw[eV y k h];change |(∑ d ∈ di k h,singularSeriesZero (univ.image d)) -
   (∑ d ∈ di k h,dS y (univ.image d))| ≤ _
 rw[← aE];calc
   _ ≤ ∑ d ∈ di k h,|singularSeriesZero (univ.image d) -
         dS y (univ.image d)|:=abs_sum_le_sum_abs _ _
   _ ≤ ∑ _d ∈ di k h,(2:O)^k*((h:O)^k*(2*dl k/(y:O))):=by
     apply ae
     intro d hd;exact gy (jm hd)
       (kt hd).le hh hy
   _ ≤ (h:O)^k*((2:O)^k*((h:O)^k*(2*dl k/(y:O)))):=by
     rw[aG,b5];apply b4 _ (by unfold dl;positivity);exact_mod_cast ld k h
   _ = (2:O)^(2*k+1)*(k:O)^2*((h:O)^(2*k)/(h:O)^(2*k+2)):=by
     unfold dl;change (h:O)^k*((2:O)^k*((h:O)^k*(2*((2:O)^k*(k:O)^2)/((h^(2*k+2):ℕ):O)))) = _;rw[Nat.cast_pow,show 2*k = k+k by omega,show k+k+1 = k+(k+1) by omega,cC (2:O),cC (2:O),pow_one,cC (h:O)]
     ring
   _ ≤ (2:O)^(2*k+1)*(k:O)^2*1:=by
     apply b3 _ (by positivity)
     have H1:(0:O) < h:=zero_lt_one.trans_le Rc;exact (div_le_one (pow_pos H1 _)).mpr (pow_le_pow_right₀ Rc (by omega))
   _ ≤ _:=by
     rw[cz];have fD:(0:O) ≤ (2:O)^(2*k+1):=by positivity
     linarith only[fD]
end jT
lemma er {D:Finset ℤ} {h y:ℕ}
 (hD:D ⊆ Icc (1:ℤ) h) (hh:1 ≤ h) (hy:h ≤ y) :
 |singularSeries D - dq y D| ≤ (h:O)^D.card*(2*((2:O)^D.card*(D.card:O)^2)/(y:O)):=
 jT.er hD hh hy
lemma eC (k h:ℕ) (hh:1 ≤ h) :
 |R k h - g6 (primorial (h^(2*k+2))) k h| ≤ (2:O)^(2*k+1)*((k:O)^2+1):=
 jT.eC k h hh
namespace ft
lemma cT {Q:ℕ} (hQ:Squarefree Q) :
 cI Q = ∏ p ∈ Q.primeFactors,((p:O)/((p:O) - 1)):=by
 have qT:Q ≠ 0:=hQ.ne_zero;have eS:(0:O) < (Q:O):=by exact_mod_cast bK qT
 have vE:=Nat.totient_eq_mul_prod_factors Q;have iZ:(Q.totient:O) = (Q:O) * ∏ p ∈ Q.primeFactors,(1 - ((p:O))⁻¹):=by
   have h:=cg (fun x:ℚ=>(x:O)) vE
   simpa only[Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv]using h
 have Hk:(∏ p ∈ Q.primeFactors,(1 - ((p:O))⁻¹)) ≠ 0:=by
   refine Finset.prod_ne_zero_iff.mpr fun p hp=>?_
   have fA:(2:O) ≤ (p:O):=by exact_mod_cast (bF hp).two_le
   have lB:(p:O) ≠ 0:=by linarith only[fA]
   have dr:1 - ((p:O))⁻¹ = ((p:O) - 1)/(p:O):=by field_simp[lB]
   rw[dr];have:(0:O) < (p:O) - 1:=by linarith only[fA]
   positivity
 unfold cI;rw[iZ,div_mul_eq_div_div,div_self eS.ne',one_div,← Finset.prod_inv_distrib];refine ah rfl fun p hp=>?_
 have fA:(2:O) ≤ (p:O):=by exact_mod_cast (bF hp).two_le
 have lB:(p:O) ≠ 0:=by linarith only[fA]
 have gP:(p:O) - 1 ≠ 0:=by linarith only[fA]
 field_simp[lB,gP]
private lemma h6 {s:Finset ℕ} (hs:∀ p ∈ s,p.Prime) :
 ((∏ p ∈ s,p).totient:O) = ∏ p ∈ s,((p:O) - 1):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert p s Fs ih=>
   have hp:p.Prime:=hs p (ba p s);have Q8:∀ q ∈ s,q.Prime:=fun q hq=>hs q (a9 hq)
   have dm:bC p (∏ q ∈ s,q):=by
    rw[hp.coprime_iff_not_dvd];intro dU;rw[hp.prime.dvd_finsetProd_iff]at dU;rcases dU with ⟨q,Qe,vW⟩;have hq:q.Prime:=Q8 q Qe;have dd:p = q:=(Nat.prime_dvd_prime_iff_eq hp hq).mp vW;exact Fs (dd ▸ Qe)
   rw[be Fs,be Fs,bV dm,Nat.totient_prime hp,bO,ih Q8];have gP:1 ≤ p:=hp.one_le;rw[bQ gP,bR]
private lemma gx {Q:ℕ} (hQ:Squarefree Q) :
 ∑ q ∈ Q.divisors,(1/(q.totient:O)) = ∏ p ∈ Q.primeFactors,((p:O)/((p:O) - 1)):=by
 have qT:Q ≠ 0:=hQ.ne_zero;have iw:∏ p ∈ Q.primeFactors,((p:O)/((p:O) - 1)) = ∏ p ∈ Q.primeFactors,(1+1/((p:O) - 1)):=by
  refine ah rfl fun p hp=>?_
  have fA:(2:O) ≤ (p:O):=by exact_mod_cast (bF hp).two_le
  have gP:(p:O) - 1 ≠ 0:=by linarith only[fA]
  field_simp[gP];ring
 rw[iw,Finset.prod_one_add];symm;refine a7 (fun s _=>∏ p ∈ s,p) ?_ ?_ ?_ ?_
 · intro s hs
   have dr:s ⊆ Q.primeFactors:=bb.mp hs;refine bD.mpr ⟨?_,qT⟩;have dU:∏ p ∈ s,p ∣ ∏ p ∈ Q.primeFactors,p:=Finset.prod_dvd_prod_of_subset s Q.primeFactors id dr;simpa only[bH hQ]using dU
 · intro s₁ p5 s₂ qd dd
   have sh:s₁ ⊆ Q.primeFactors:=bb.mp p5;have sp:s₂ ⊆ Q.primeFactors:=bb.mp qd;ext p;constructor
   · intro hp₁
     have hp:p.Prime:=bF (sh hp₁);have dU:p ∣ ∏ q ∈ s₂,q:=by
      rw[← dd];exact a8 id hp₁
     rw[hp.prime.dvd_finsetProd_iff]at dU;rcases dU with ⟨q,zn,vW⟩;have hq:q.Prime:=bF (sp zn);exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp vW) ▸ zn
   · intro hp₂
     have hp:p.Prime:=bF (sp hp₂);have dU:p ∣ ∏ q ∈ s₁,q:=by
      rw[dd];exact a8 id hp₂
     rw[hp.prime.dvd_finsetProd_iff]at dU;rcases dU with ⟨q,sj,vW⟩;have hq:q.Prime:=bF (sh sj);exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp vW) ▸ sj
 · intro q hq
   have o4:q ∣ Q:=(bD.mp hq).1;refine ⟨q.primeFactors,bb.mpr (Nat.primeFactors_mono o4 qT),?_⟩;exact bH (hQ.squarefree_of_dvd o4)
 · intro s hs
   have dr:s ⊆ Q.primeFactors:=bb.mp hs;have jz:∀ p ∈ s,p.Prime:=fun p hp=>bF (dr hp)
   rw[h6 jz,one_div,← Finset.prod_inv_distrib];refine ah rfl fun p _=>?_
   rw[one_div]
lemma eh {Q h:ℕ} (hQ:Squarefree Q) (hI:1 ≤ Q) :
 dG Q h = (h:O)*(cI Q - 1):=by
 have qT:Q ≠ 0:=by omega
 have up:1 ∈ Q.divisors:=bD.mpr ⟨one_dvd Q,qT⟩;have Hz:1 ∉ cJ Q:=by simp[cJ]
 have dZ:Q.divisors = insert 1 (cJ Q):=by
   ext q
   simp only[ar,cJ,aa];constructor
   · intro hq
     have fD:0 < q:=Nat.pos_of_mem_divisors hq;rcases eq_or_lt_of_le (Nat.succ_le_of_lt fD) with rfl | tz
     · exact Or.inl rfl
     · exact Or.inr ⟨hq,tz⟩
   · rintro (rfl | ⟨hq,_⟩)
     · exact up
     · exact hq
 have it:∑ q ∈ Q.divisors,(1/(q.totient:O)) = 1 + ∑ q ∈ cJ Q,(1/(q.totient:O)):=by
   rw[dZ,aL Hz];simp
 have iZ:=(gx hQ).trans (cT hQ).symm;unfold dG
 congr 1
 linarith only[it,iZ]
lemma ef (m:ℕ) (V D:O) :
 ∑ r ∈ range (m+1),cL (2*m) r*(- D)^r*(cM (m - r)*V^(m - r)) = cM m*(V - D)^m:=by
 have fZ:∀ r ∈ range (m+1),cL (2*m) r*(- D)^r*(cM (m - r)*V^(m - r)) = cM m*((- D)^r*V^(m - r)*(m.choose r:O)):=by
  intro r hr;have pU:r ≤ m:=Nat.lt_succ_iff.mp (am.mp hr);have dr:2*m - 2*r = 2*(m - r):=by omega
  have Gr:(((2*(m - r)).factorial:O)) ≠ 0:=by positivity
  have Jf:(r.factorial:O) ≠ 0:=by positivity
  have zU:((m - r).factorial:O) ≠ 0:=by positivity
  have Jl:(m.factorial:O) ≠ 0:=by positivity
  have Bs:(2:O)^r ≠ 0:=by positivity
  have N0:(2:O)^(m - r) ≠ 0:=by positivity
  have Nh:(2:O)^m ≠ 0:=by positivity
  have iH:(2:O)^r*(2:O)^(m - r) = (2:O)^m:=by rw[← cC,Nat.add_sub_cancel' pU]
  have xV:(m.choose r:O)*(r.factorial:O)*((m - r).factorial:O) = (m.factorial:O):=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial pU
  unfold cL cM;rw[dr];field_simp[Gr,Jf,zU,Jl,Bs,N0,Nh];rw[← iH,← xV];ring
 rw[ad rfl fZ,← aA,← add_pow (-D) V m];congr 2;ring
private lemma t1 (Q:ℕ) (n:ℤ) :
 iv Q n^2 = (cI Q - 2)*iv Q n+(cI Q - 1):=by
 unfold iv;split_ifs <;> ring
private lemma fk (k h:ℕ) (j:Fin (k+1)) (f g:ℤ → O) :
 ∑ d ∈ di (k+1) h,g (d j) * ∏ i:Fin k,f (d (j.succAbove i)) = ∑ e ∈ di k h,(∑ d' ∈ (Icc (1:ℤ) h).filter (fun d'=>d' ∉ univ.image e),g d') * ∏ i:Fin k,f (e i):=by
 have nW :
  ∑ e ∈ di k h,(∑ d' ∈ (Icc (1:ℤ) h).filter (fun d'=>d' ∉ univ.image e),g d') * ∏ i:Fin k,f (e i) =
  ∑ p ∈ (di k h).sigma (fun e=>(Icc (1:ℤ) h).filter (fun d'=>d' ∉ univ.image e)),g p.2 * ∏ i:Fin k,f (p.1 i):=by
  rw[Finset.sum_sigma];refine ad rfl fun e _=>?_
  rw[aB]
 rw[nW];symm;refine a7 (fun p _=>j.insertNth p.2 p.1) ?_ ?_ ?_ ?_
 · intro p hp
   rcases mem_sigma.mp hp with ⟨he,y6⟩;rcases aa.mp he with ⟨Fd,Ae⟩;rcases aa.mp y6 with ⟨wY,r9⟩;rw[di,aa];refine ⟨bB.mpr fun i=>?_,?_⟩
   · refine j.succAboveCases ?_ (fun a=>?_) i
     · simpa only[Fin.insertNth_apply_same]using wY
     · simpa only[Fin.insertNth_apply_succAbove]using bB.mp Fd a
   · intro uU gN kv
     revert kv
     refine j.succAboveCases ?_ (fun dX=>?_) uU
     · refine j.succAboveCases (fun _=>rfl) (fun gr kv=>?_) gN
       simp only[Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]at kv;exact (r9 (av.mpr ⟨gr,al gr,kv.symm⟩)).elim
     · refine j.succAboveCases (fun kv=>?_) (fun gr kv=>?_) gN
       simp only[Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]at kv;exact (r9 (av.mpr ⟨dX,al dX,kv⟩)).elim;simp only[Fin.insertNth_apply_succAbove]at kv;rw[Ae kv]
 · intro p₁ _ p₂ _ dd
   have h2:p₁.2 = p₂.2:=by
    have:=ch dd j;simpa only[Fin.insertNth_apply_same]using this
   have h1:p₁.1 = p₂.1:=by
    funext a
    have:=ch dd (j.succAbove a);simpa only[Fin.insertNth_apply_succAbove]using this
   exact Sigma.ext h1 (heq_of_eq h2)
 · intro d hd
   rcases aa.mp hd with ⟨y9,uu⟩;let e:Fin k → ℤ:=fun a=>d (j.succAbove a)
   let d':ℤ:=d j;refine ⟨⟨e,d'⟩,mem_sigma.mpr ⟨?_,?_⟩,?_⟩
   · refine aa.mpr ⟨bB.mpr fun a=>bB.mp y9 _,?_⟩
     intro dX gr kv;exact Fin.succAbove_right_injective (uu kv)
   · refine aa.mpr ⟨bB.mp y9 j,?_⟩
     intro gS;rcases av.mp gS with ⟨a,_,ha⟩;exact Fin.succAbove_ne j a (uu ha)
   · funext i
     refine j.succAboveCases ?_ (fun a=>?_) i
     · simp[d']
     · simp[e]
 · intro p _
   simp only[Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
lemma fG {Q k h:ℕ} (hQ:Squarefree Q) (hI:1 ≤ Q)
 (o3:1 ≤ k) (Nv:k ≤ h) (x:ℕ) :
 cZ Q (k+1) h x = (d6 Q h x - (k:O)*(cI Q - 2))*cZ Q k h x -
   (k:O)*(dG Q h - ((k - 1:ℕ):O)*(cI Q - 1))*cZ Q (k - 1) h x:=by
 let f:ℤ → O:=fun n=>iv Q ((x:ℤ)+n)
 have rC :
  d6 Q h x*cZ Q k h x = ∑ d ∈ di k h,(∑ d' ∈ Icc (1:ℤ) h,f d') * ∏ i:Fin k,f (d i):=by
  unfold d6 cZ;rw[aA]
 have tk:∀ d ∈ di k h,∑ d' ∈ Icc (1:ℤ) h,f d' = (∑ d' ∈ (Icc (1:ℤ) h).filter (fun d'=>d' ∉ univ.image d),f d') + ∑ j:Fin k,f (d j):=by
  intro d hd;have dr:univ.image d ⊆ Icc (1:ℤ) h:=by
   intro y hy;rcases av.mp hy with ⟨j,_,rfl⟩;exact bB.mp (aa.mp hd).1 j
  have eE:Function.Injective d:=(aa.mp hd).2;have G7:∑ d' ∈ Icc (1:ℤ) h,f d' = (∑ d' ∈ (Icc (1:ℤ) h).filter (fun d'=>d' ∉ univ.image d),f d') + ∑ d' ∈ (Icc (1:ℤ) h).filter (fun d'=>d' ∈ univ.image d),f d':=by rw[add_comm,Finset.sum_filter_add_sum_filter_not]
  have ns:(Icc (1:ℤ) h).filter (fun d'=>d' ∈ univ.image d) = univ.image d:=Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr dr)
  rw[G7,ns,aJ (fun a _ b _ go=>eE go)]
 have zX :
  ∑ d ∈ di k h,(∑ d' ∈ (Icc (1:ℤ) h).filter (fun d'=>d' ∉ univ.image d),f d') * ∏ i:Fin k,f (d i) =
  cZ Q (k+1) h x:=by
  rw[← fk k h (Fin.last k) f f];unfold cZ;refine ad rfl fun d _=>?_
  rw[Fin.prod_univ_castSucc,cb];simp only[f,Fin.succAbove_last]
 have qH:∀ j:Fin k,∑ d ∈ di k h,f (d j) * ∏ i:Fin k,f (d i) = (cI Q - 2)*cZ Q k h x+(cI Q - 1)*(((h:O) - ((k - 1:ℕ):O))*cZ Q (k - 1) h x):=by
  intro j;obtain⟨k',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k ≠ 0);have G4:∀ d:Fin (k'+1) → ℤ,f (d j) * ∏ i:Fin (k'+1),f (d i) = (cI Q - 2) * ∏ i:Fin (k'+1),f (d i)+(cI Q - 1)*(1 * ∏ i:Fin k',f (d (j.succAbove i))):=by
    intro d;rw[Fin.prod_univ_succAbove (fun i=>f (d i)) j,← cv,← sq,t1]
    ring
  simp_rw [G4,aD,← aA]
  congr 1
  congr 1
  rw[cc];have ot:=fk k' h j f (fun _=>(1:O))
  simp only[cc]at ot;change ∑ d ∈ di (k'+1) h,∏ i:Fin k',f (d (j.succAbove i)) = _;rw[ot];have e1:∀ e ∈ di k' h,∑ _d' ∈ (Icc (1:ℤ) h).filter (fun d'=>d' ∉ univ.image e),(1:O) = (h:O) - (k':O):=by
    intro e he;have dr:univ.image e ⊆ Icc (1:ℤ) h:=by
      intro y hy;rcases av.mp hy with ⟨a,_,rfl⟩;exact bB.mp (aa.mp he).1 a
    have mI:(Icc (1:ℤ) h).filter (fun d'=>d' ∉ univ.image e) = Icc (1:ℤ) h \ univ.image e:=by
      ext y
      simp
    rw[mI,aG,b5,cz,Finset.card_sdiff_of_subset dr];have s1:(Icc (1:ℤ) h).card = h:=by simp[Int.card_Icc]
    have sX:(univ.image e).card = k':=by rw[Finset.card_image_of_injective _ (aa.mp he).2,Finset.card_fin]
    rw[s1,sX,bQ (by omega:k' ≤ h)]
  rw[ad rfl fun e he=>by rw[e1 e he]]
  rw[← aA];rfl
 have Bh :
  ∑ d ∈ di k h,(∑ j:Fin k,f (d j)) * ∏ i:Fin k,f (d i) = (k:O)*(cI Q - 2)*cZ Q k h x+(k:O)*(dG Q h - ((k - 1:ℕ):O)*(cI Q - 1))*cZ Q (k - 1) h x:=by
  calc
   ∑ d ∈ di k h,(∑ j:Fin k,f (d j)) * ∏ i:Fin k,f (d i)
    = ∑ j:Fin k,∑ d ∈ di k h,f (d j) * ∏ i:Fin k,f (d i):=by
     simp_rw [aB]
     exact aW
   _ = ∑ _j:Fin k,((cI Q - 2)*cZ Q k h x+(cI Q - 1)*(((h:O) - ((k - 1:ℕ):O))*cZ Q (k - 1) h x)):=by refine ad rfl fun j _=>qH j
   _ = (k:O)*((cI Q - 2)*cZ Q k h x+(cI Q - 1)*(((h:O) - ((k - 1:ℕ):O))*cZ Q (k - 1) h x)):=by rw[aG,Finset.card_fin,b5]
   _ = (k:O)*(cI Q - 2)*cZ Q k h x+(k:O)*(dG Q h - ((k - 1:ℕ):O)*(cI Q - 1))*cZ Q (k - 1) h x:=by
     rw[eh hQ hI];ring
 have rP:d6 Q h x*cZ Q k h x = cZ Q (k+1) h x+((k:O)*(cI Q - 2)*cZ Q k h x+(k:O)*(dG Q h - ((k - 1:ℕ):O)*(cI Q - 1))*cZ Q (k - 1) h x):=by
  rw[rC];have rW:∀ d ∈ di k h,(∑ d' ∈ Icc (1:ℤ) h,f d') * ∏ i:Fin k,f (d i) = (∑ d' ∈ (Icc (1:ℤ) h).filter (fun d'=>d' ∉ univ.image d),f d') * ∏ i:Fin k,f (d i)+(∑ j:Fin k,f (d j)) * ∏ i:Fin k,f (d i):=by
   intro d hd;rw[tk d hd,add_mul]
  rw[ad rfl rW,aD,zX,Bh]
 linarith only[rP]
private def cV (k:ℕ) (Δ D:O):O:=∑ r ∈ range (k/2+1),cL k r*(- D)^r * Δ ^ (k - 2*r)
private lemma fI {k r:ℕ} (vt:1 ≤ r) (Tv:2*r ≤ k) :
 cL (k+1) r = cL k r+(k:O)*cL (k - 1) (r - 1):=by
 have qy:k+1 - 2*r = (k - 2*r)+1:=by omega
 have uE:k - 1 - 2*(r - 1) = k+1 - 2*r:=by omega
 have Bw:((k - 2*r).factorial:O) ≠ 0:=by positivity
 have xb:(((k - 2*r+1).factorial:O)) ≠ 0:=by positivity
 have Dt:(r.factorial:O) ≠ 0:=by positivity
 have ys:((r - 1).factorial:O) ≠ 0:=by positivity
 have Bs:(2:O)^r ≠ 0:=by positivity
 have Nd:(2:O)^(r - 1) ≠ 0:=by positivity
 have z0:(k:O)*((k - 1).factorial:O) = (k.factorial:O):=by
   have o3:1 ≤ k:=by omega
   exact_mod_cast Nat.mul_factorial_pred (by omega:k ≠ 0)
 have zD:(r:O)*((r - 1).factorial:O) = (r.factorial:O):=by exact_mod_cast Nat.mul_factorial_pred (by omega:r ≠ 0)
 have Dv:(((k - 2*r)+1:ℕ):O)*((k - 2*r).factorial:O) = ((k - 2*r+1).factorial:O):=by exact_mod_cast Nat.factorial_succ (k - 2*r)
 have zM:(2:O)*(2:O)^(r - 1) = (2:O)^r:=by
   conv_rhs=>rw[show r = (r - 1)+1 by omega,pow_succ']
 have xO:((k+1).factorial:O) = ((k+1:ℕ):O)*(k.factorial:O):=by exact_mod_cast Nat.factorial_succ k
 unfold cL;rw[uE,qy,xO];field_simp[Bw,xb,Dt,ys,Bs,Nd];have ly:((k+1:ℕ):O) = (((k - 2*r+1:ℕ):O))+2*(r:O):=by
   have:k+1 = (k - 2*r+1)+2*r:=by omega
   exact_mod_cast this
 rw[← Dv,← zD,← zM];have vY:(k:O)*((k - 1).factorial:O) = (k.factorial:O):=z0;rw[cv _ (k:O),vY,ly];ring
private lemma mc {j:ℕ} :
 cL (2*j+2) (j+1) = ((2*j+1:ℕ):O)*cL (2*j) j:=by
 have qy:2*j+2 - 2*(j+1) = 0:=by omega
 have uE:2*j - 2*j = 0:=by omega
 have zW:(j.factorial:O) ≠ 0:=by positivity
 have Kr:((j+1).factorial:O) ≠ 0:=by positivity
 have Qu:(2:O)^j ≠ 0:=by positivity
 have Ro:(2:O)^(j+1) ≠ 0:=by positivity
 unfold cL;rw[qy,uE];simp only[Nat.factorial_zero,bR,cc];rw[show (2*j+2).factorial = (2*j+2)*((2*j+1)*(2*j).factorial) by
       rw[Nat.factorial_succ,Nat.factorial_succ],
     Nat.factorial_succ j,cy]
 push_cast;field_simp[zW,Qu]
private lemma i7 {k:ℕ} (hk:1 ≤ k) (Δ D:O) :
 cV (k+1) Δ D = Δ * cV k Δ D - (k:O)*D*cV (k - 1) Δ D:=by
 unfold cV;rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
 · have T9:k = 2*j:=by omega
   subst T9;have Jx:1 ≤ j:=by omega
   have vy:(2*j+1)/2 = j:=by omega
   have wn:(2*j)/2 = j:=by omega
   have vO:(2*j - 1)/2 = j - 1:=by omega
   rw[vy,wn,vO];obtain⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:j ≠ 0);simp only[Nat.succ_sub_one,Nat.succ_eq_add_one];rw[Finset.sum_range_succ' _ (t+1),Finset.sum_range_succ' _ (t+1)];have Ja:cL (2*(t+1)+1) 0*(-D)^0 * Δ ^ (2*(t+1)+1 - 2*0) = Δ ^ (2*(t+1)+1):=by
     unfold cL;simp only[Nat.mul_zero,Nat.sub_zero,Nat.factorial_zero,bR,pow_zero,cz];rw[div_self (by positivity:((2*(t+1)+1).factorial:O) ≠ 0),cc]
   have Px:cL (2*(t+1)) 0*(-D)^0 * Δ ^ (2*(t+1) - 2*0) = Δ ^ (2*(t+1)):=by
     unfold cL;simp only[Nat.mul_zero,Nat.sub_zero,Nat.factorial_zero,bR,pow_zero,cz];rw[div_self (by positivity:((2*(t+1)).factorial:O) ≠ 0),cc]
   rw[Ja,Px,mul_add Δ,aA,aA];have dL :
       ∑ r ∈ range (t+1),cL (2*(t+1)+1) (r+1)*(-D)^(r+1) * Δ ^ (2*(t+1)+1 - 2*(r+1)) =
       ∑ r ∈ range (t+1),(Δ * (cL (2*(t+1)) (r+1)*(-D)^(r+1) * Δ ^ (2*(t+1) - 2*(r+1))) -
           ((2*(t+1):ℕ):O)*D*(cL (2*(t+1) - 1) r*(-D)^r * Δ ^ (2*(t+1) - 1 - 2*r))):=by
     refine ad rfl fun r hr=>?_
     have U8:r ≤ t:=Nat.lt_succ_iff.mp (am.mp hr);have qa:=fI (k:=2*(t+1)) (r:=r+1) (by omega) (by omega);simp only[Nat.add_sub_cancel]at qa;have wL:2*(t+1)+1 - 2*(r+1) = (2*(t+1) - 2*(r+1))+1:=by omega
     have yy:2*(t+1) - 1 - 2*r = 2*(t+1)+1 - 2*(r+1):=by omega
     rw[qa,yy,wL,cy Δ,cy (-D)];ring
   rw[dL,aE,pow_succ' Δ (2*(t+1))];ring
 · subst hj
   have vy:(2*j+1+1)/2 = j+1:=by omega
   have wn:(2*j+1)/2 = j:=by omega
   have vO:(2*j+1 - 1)/2 = j:=by omega
   rw[vy,wn,vO,show 2*j+1 - 1 = 2*j by omega]
   rw[Finset.sum_range_succ _ (j+1),Finset.sum_range_succ' _ j,Finset.sum_range_succ' _ j,Finset.sum_range_succ _ j];rw[mul_add Δ,mul_add (((2*j+1:ℕ):O)*D),aA,aA];have h0:cL (2*j+1+1) 0*(-D)^0 * Δ ^ (2*j+1+1 - 2*0) = Δ * (cL (2*j+1) 0*(-D)^0 * Δ ^ (2*j+1 - 2*0)):=by
     unfold cL;simp only[Nat.mul_zero,Nat.sub_zero,Nat.factorial_zero,bR,pow_zero,cz,cc,div_self (by positivity:((2*j+1+1).factorial:O) ≠ 0),div_self (by positivity:((2*j+1).factorial:O) ≠ 0)];rw[pow_succ']
   have Ah:cL (2*j+1+1) (j+1)*(-D)^(j+1) * Δ ^ (2*j+1+1 - 2*(j+1)) = - (((2*j+1:ℕ):O)*D*(cL (2*j) j*(-D)^j * Δ ^ (2*j - 2*j))):=by
     have ht:=mc (j:=j);rw[show 2*j+1+1 = 2*j+2 by omega,show 2*j+2 - 2*(j+1) = 0 by omega,
         show 2*j - 2*j = 0 by omega,ht,cy (-D)]
     simp only[pow_zero,cz];ring
   have Py :
       ∑ r ∈ range j,cL (2*j+1+1) (r+1)*(-D)^(r+1) * Δ ^ (2*j+1+1 - 2*(r+1)) =
       ∑ r ∈ range j,(Δ * (cL (2*j+1) (r+1)*(-D)^(r+1) * Δ ^ (2*j+1 - 2*(r+1))) -
           ((2*j+1:ℕ):O)*D*(cL (2*j) r*(-D)^r * Δ ^ (2*j - 2*r))):=by
     refine ad rfl fun r hr=>?_
     have Uw:r < j:=am.mp hr;have qa:=fI (k:=2*j+1) (r:=r+1) (by omega) (by omega);simp only[Nat.add_sub_cancel]at qa;have wL:2*j+1+1 - 2*(r+1) = (2*j+1 - 2*(r+1))+1:=by omega
     have yy:2*j - 2*r = 2*j+1+1 - 2*(r+1):=by omega
     rw[qa,yy,wL,cy Δ,cy (-D)];ring
   rw[h0,Ah,Py,aE];ring
private def c0 (k:ℕ) (S Δ:O):O:=∑ s ∈ range k,S^(k - 1 - s) * |Δ| ^ s
private lemma fb {k:ℕ} {S Δ:O} (hS:0 ≤ S):0 ≤ c0 k S Δ:=by
 unfold c0;refine af fun s _=>?_
 positivity
private lemma kQ {k:ℕ} {S Δ:O} (hS:0 ≤ S) :
 |Δ| * c0 k S Δ ≤ c0 (k+1) S Δ:=by
 unfold c0;rw[aA,Finset.sum_range_succ' _ k];have h0:0 ≤ S^(k+1 - 1 - 0) * |Δ| ^ 0:=by positivity
 have Bg :
     ∑ s ∈ range k,|Δ| * (S^(k - 1 - s) * |Δ| ^ s) = ∑ s ∈ range k,S^(k+1 - 1 - (s+1)) * |Δ| ^ (s+1):=by
   refine ad rfl fun s _=>?_
   have:k+1 - 1 - (s+1) = k - 1 - s:=by omega
   rw[this,cy];ring
 rw[Bg];linarith only[h0]
private lemma gB {k:ℕ} {S Δ:O} (hS:1 ≤ S) :
 c0 k S Δ ≤ c0 (k+1) S Δ:=by
 unfold c0;rw[Finset.sum_range_succ _ k];have uz:0 ≤ S^(k+1 - 1 - k) * |Δ| ^ k:=by positivity
 have fZ:∑ s ∈ range k,S^(k - 1 - s) * |Δ| ^ s ≤ ∑ s ∈ range k,S^(k+1 - 1 - s) * |Δ| ^ s:=by
   refine ae fun s hs=>?_
   have Ti:s < k:=am.mp hs;refine b4 ?_ (by positivity);exact pow_le_pow_right₀ hS (by omega)
 linarith only[fZ,uz]
private lemma lC {k:ℕ} {S Δ:O} (hS:0 ≤ S) :
 S^2*c0 k S Δ ≤ c0 (k+2) S Δ:=by
 unfold c0;rw[aA,Finset.sum_range_succ _ (k+1),Finset.sum_range_succ _ k];have h1:0 ≤ S^(k+2 - 1 - k) * |Δ| ^ k:=by positivity
 have h2:0 ≤ S^(k+2 - 1 - (k+1)) * |Δ| ^ (k+1):=by positivity
 have fZ:∑ s ∈ range k,S^2*(S^(k - 1 - s) * |Δ| ^ s) = ∑ s ∈ range k,S^(k+2 - 1 - s) * |Δ| ^ s:=by
   refine ad rfl fun s hs=>?_
   have Ti:s < k:=am.mp hs;have:k+2 - 1 - s = 2+(k - 1 - s):=by omega
   rw[this,cC];ring
 rw[fZ];linarith only[h1,h2]
private lemma gY {k:ℕ} {Δ D W:O} (t4:0 ≤ D) (Eg:D ≤ W) :
 |cV k Δ D| ≤ (∑ r ∈ range (k/2+1),cL k r)*c0 (k+1) (bg W) Δ:=by
 have Sx:0 ≤ W:=t4.trans Eg;have yZ:0 ≤ bg W:=bz W;unfold cV;calc
  |∑ r ∈ range (k/2+1),cL k r*(- D)^r * Δ ^ (k - 2*r)|
   ≤ ∑ r ∈ range (k/2+1),|cL k r*(- D)^r * Δ ^ (k - 2*r)|:=Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ r ∈ range (k/2+1),cL k r*c0 (k+1) (bg W) Δ:=by
    refine ae fun r hr=>?_
    have Tv:2*r ≤ k:=by
     have:=Nat.lt_succ_iff.mp (am.mp hr);omega
    have Qh:0 ≤ cL k r:=by unfold cL;positivity
    rw[cA,cA,b8 Qh,abs_pow,abs_neg,b8 t4,abs_pow,cv];refine b3 ?_ Qh;have Md:D^r ≤ (bg W)^(2*r):=by
      rw[pow_mul,Real.sq_sqrt Sx];exact pow_le_pow_left₀ t4 Eg r
    have gS:k - 2*r ∈ range (k+1):=am.mpr (by omega);have dr:k+1 - 1 - (k - 2*r) = 2*r:=by omega
    have nV:(bg W)^(2*r) * |Δ| ^ (k - 2*r) ≤ c0 (k+1) (bg W) Δ:=by
      unfold c0;have eD:=Finset.single_le_sum (fun s _=>(by positivity:0 ≤ (bg W)^(k+1 - 1 - s) * |Δ| ^ s)) gS
      simpa only[dr]using eD
    exact (b4 Md (by positivity)).trans nV
  _ = (∑ r ∈ range (k/2+1),cL k r)*c0 (k+1) (bg W) Δ:=by rw[← aB]
private lemma mJ {m:ℕ} {W Δ:O} (hW:0 < W) :
 c0 (2*m) (bg W) Δ ≤ (2*m:O)*(W^m + Δ ^ (2*m))/bg W:=by
 have hS:0 < bg W:=Real.sqrt_pos.mpr hW;unfold c0;have fZ:∀ s ∈ range (2*m),(bg W)^(2*m - 1 - s) * |Δ| ^ s ≤ (W^m + Δ ^ (2*m))/bg W:=by
  intro s hs;have Q7:s < 2*m:=am.mp hs;have zo:(|Δ| / bg W)^s ≤ 1+(|Δ| / bg W)^(2*m):=by
   set u:=|Δ| / bg W;have Pe:0 ≤ u:=by positivity
   by_cases Lo:u ≤ 1
   · have:u^s ≤ 1:=pow_le_one₀ Pe Lo
     have:0 ≤ u^(2*m):=by positivity
     linarith
   · push Not at Lo
     have:u^s ≤ u^(2*m):=pow_le_pow_right₀ Lo.le (by omega);linarith
  have k9:(bg W)^(2*m - 1 - s) * |Δ| ^ s = (W^m/bg W)*(|Δ| / bg W)^s:=by
   have Lp:W^m = (bg W)^(2*m):=by rw[pow_mul,Real.sq_sqrt hW.le]
   rw[Lp,div_pow];have vQ:bg W ≠ 0:=hS.ne';have xs:(bg W)^(2*m) = (bg W)^(2*m - 1 - s)*(bg W)^(s+1):=by
    rw[← cC];congr 1;omega
   rw[xs,cy];field_simp[vQ]
  rw[k9];have Lp:W^m = (bg W)^(2*m):=by rw[pow_mul,Real.sq_sqrt hW.le]
  have uS:|Δ| ^ (2*m) = Δ ^ (2*m):=by rw[pow_mul,sq_abs,← pow_mul]
  calc
   (W^m/bg W)*(|Δ| / bg W)^s
    ≤ (W^m/bg W)*(1+(|Δ| / bg W)^(2*m)):=by refine b3 zo (by positivity)
   _ = (W^m + Δ ^ (2*m))/bg W:=by
    rw[div_pow,uS];have vQ:bg W ≠ 0:=hS.ne';have w9:(bg W)^(2*m) ≠ 0:=by positivity
    rw[Lp];field_simp[vQ,w9]
 calc
  ∑ s ∈ range (2*m),(bg W)^(2*m - 1 - s) * |Δ| ^ s
   ≤ ∑ _s ∈ range (2*m),(W^m + Δ ^ (2*m))/bg W:=ae fZ
  _ = (2*m:O)*(W^m + Δ ^ (2*m))/bg W:=by
   rw[aG,Finset.card_range,b5];push_cast;ring
private lemma pN (Q h x:ℕ):cZ Q 0 h x = 1:=by
 unfold cZ di;have t2:(bA (fun _:Fin 0=>Icc (1:ℤ) h)).filter Function.Injective = {Fin.elim0}:=by
  ext d
  simp only[aa,bB,au];constructor
  · intro _
    funext i
    exact i.elim0
  · rintro rfl
    refine ⟨fun i=>i.elim0,fun i=>i.elim0⟩
 rw[t2];simp
private lemma qX (Q h x:ℕ):cZ Q 1 h x = d6 Q h x:=by
 unfold cZ d6;symm;refine a7 (fun d' _=>fun _:Fin 1=>d') ?_ ?_ ?_ ?_
 · intro d' y6
   rw[di,aa];refine ⟨bB.mpr fun _=>y6,fun a b _=>Subsingleton.elim a b⟩
 · intro a _ b _ dd
   exact ch dd 0
 · intro d hd
   refine ⟨d 0,bB.mp (aa.mp hd).1 0,?_⟩
   funext i
   rw[Subsingleton.elim i 0]
 · intro d' _
   simp
private lemma kE {Q:ℕ} (hI:1 ≤ Q):1 ≤ cI Q:=by
 have jQ:0 < Q.totient:=Nat.totient_pos.mpr (by omega);have sl:Q.totient ≤ Q:=Nat.totient_le Q;unfold cI;rw[le_div_iff₀ (by exact_mod_cast jQ),cc];exact_mod_cast sl
private lemma g9 (k:ℕ) :
 ∃ C:O,0 < C ∧ ∀ {Q h:ℕ},Squarefree Q → 1 ≤ Q → k ≤ h → ∀ x:ℕ,
   |cZ Q k h x - cV k (d6 Q h x) (dG Q h)| ≤ C*(cI Q)^k*c0 k (bg ((h:O)+dG Q h)) (d6 Q h x):=by
 induction k using Nat.strong_induction_on with
 | _ k ih=>
   match k with
   | 0=>
     refine ⟨1,one_pos,fun _ _ _ x=>?_⟩
     rw[pN];unfold cV cL c0;simp
   | 1=>
     refine ⟨1,one_pos,fun _ _ _ x=>?_⟩
     rw[qX];unfold cV cL c0 cI;simp only[Nat.reduceDiv,Nat.reduceAdd,range_one,aM,Nat.mul_zero,Nat.sub_zero,Nat.factorial_one,bR,Nat.factorial_zero,pow_zero,cz,div_self one_ne_zero,cc,pow_one,sub_self,abs_zero];positivity
   | n+2=>
     rcases ih (n+1) (by omega) with ⟨C1,yn,J6⟩;rcases ih n (by omega) with ⟨C0,J5,J0⟩;let A1:O:=∑ r ∈ range ((n+1)/2+1),cL (n+1) r;let A0:O:=∑ r ∈ range (n/2+1),cL n r;have Dc:0 ≤ A1:=af fun r _=>by unfold cL;positivity
     have Ad:0 ≤ A0:=af fun r _=>by unfold cL;positivity
     let C:O:=C1+((n+1:ℕ):O)*(A1+C1)+((n+1:ℕ):O)*C0+((n+1:ℕ):O)*(n:O)*(A0+C0);have rS:0 < C:=by positivity
     refine ⟨C,rS,fun {Q h} hQ hI Nv x=>?_⟩
     set ρ:=cI Q;set D:=dG Q h;set W:=(h:O)+D;set S:=bg W;set Δ:=d6 Q h x;have nx:1 ≤ ρ:=kE hI;have uq:|ρ - 2| ≤ ρ:=abs_le.mpr ⟨by linarith only[nx],by linarith only[nx]⟩
     have q4:0 ≤ ρ - 1:=by linarith only[nx]
     have p7:ρ - 1 ≤ ρ:=by linarith only[nx]
     have gd:D = (h:O)*(ρ - 1):=eh hQ hI;have t4:0 ≤ D:=by rw[gd];positivity
     have Eg:D ≤ W:=by show D ≤ (h:O)+D;linarith only[show (0:O) ≤ (h:O) by positivity]
     have Qj:1 ≤ W:=by
       have gz:(1:O) ≤ (h:O):=by exact_mod_cast (by omega:1 ≤ h)
       linarith only[gz,t4]
     have D7:1 ≤ S:=by
       rw[show (1:O) = bg 1 by simp]
       exact bu Qj
     have yZ:0 ≤ S:=by linarith only[D7]
     have Jj:S^2 = W:=Real.sq_sqrt (by linarith only[Qj]);have Re:|cZ Q (n+1) h x - cV (n+1) Δ D| ≤ C1 * ρ ^ (n+1)*c0 (n+1) S Δ:=J6 hQ hI (by omega) x;have Ql:|cZ Q n h x - cV n Δ D| ≤ C0 * ρ ^ n*c0 n S Δ:=J0 hQ hI (by omega) x;have Rv:|cZ Q (n+1) h x| ≤ (A1+C1) * ρ ^ (n+1)*c0 (n+2) S Δ:=by
       have Sy:|cV (n+1) Δ D| ≤ A1*c0 (n+2) S Δ:=gY t4 Eg;have rK:|cZ Q (n+1) h x| ≤
           |cV (n+1) Δ D| + |cZ Q (n+1) h x - cV (n+1) Δ D|:=by
         simpa[sub_eq_add_neg]using
           abs_add_le (cV (n+1) Δ D) (cZ Q (n+1) h x - cV (n+1) Δ D)
       have Nu:c0 (n+1) S Δ ≤ c0 (n+2) S Δ:=gB D7;have pT:1 ≤ ρ ^ (n+1):=one_le_pow₀ nx;have h1:A1*c0 (n+2) S Δ ≤ A1 * ρ ^ (n+1)*c0 (n+2) S Δ:=by
         have:A1*1 ≤ A1 * ρ ^ (n+1):=b3 pT Dc;have:=b4 this (fb yZ:0 ≤ c0 (n+2) S Δ);linarith only[this]
       have h2:C1 * ρ ^ (n+1)*c0 (n+1) S Δ ≤ C1 * ρ ^ (n+1)*c0 (n+2) S Δ:=b3 Nu (by positivity);linarith only[rK,Sy,Re,h1,h2]
     have Tf:|cZ Q n h x| ≤ (A0+C0) * ρ ^ n*c0 (n+1) S Δ:=by
       have Ik:|cV n Δ D| ≤ A0*c0 (n+1) S Δ:=gY t4 Eg;have rK:|cZ Q n h x| ≤
           |cV n Δ D| + |cZ Q n h x - cV n Δ D|:=by
         simpa[sub_eq_add_neg]using
           abs_add_le (cV n Δ D) (cZ Q n h x - cV n Δ D)
       have Nf:c0 n S Δ ≤ c0 (n+1) S Δ:=gB D7;have pT:1 ≤ ρ ^ n:=one_le_pow₀ nx;have h1:A0*c0 (n+1) S Δ ≤ A0 * ρ ^ n*c0 (n+1) S Δ:=by
         have:A0*1 ≤ A0 * ρ ^ n:=b3 pT Ad;have:=b4 this (fb yZ:0 ≤ c0 (n+1) S Δ);linarith only[this]
       have h2:C0 * ρ ^ n*c0 n S Δ ≤ C0 * ρ ^ n*c0 (n+1) S Δ:=b3 Nf (by positivity);linarith only[rK,Ik,Ql,h1,h2]
     have yU:=fG hQ hI (k:=n+1) (h:=h) (by omega) (by omega) x;have zh:=i7 (k:=n+1) (by omega) Δ D;simp only[Nat.add_sub_cancel]at yU zh;have jf:cZ Q (n+2) h x - cV (n+2) Δ D = Δ * (cZ Q (n+1) h x - cV (n+1) Δ D) -
         ((n+1:ℕ):O)*(ρ - 2)*cZ Q (n+1) h x -
         ((n+1:ℕ):O)*D*(cZ Q n h x - cV n Δ D) +
         ((n+1:ℕ):O)*(n:O)*(ρ - 1)*cZ Q n h x:=by
       linarith only[yU,zh]
     have yG:|Δ * (cZ Q (n+1) h x - cV (n+1) Δ D)| ≤ C1 * ρ ^ (n+2)*c0 (n+2) S Δ:=by
       rw[cA];calc
         |Δ| * |cZ Q (n+1) h x - cV (n+1) Δ D|
             ≤ |Δ| * (C1 * ρ ^ (n+1)*c0 (n+1) S Δ):=b3 Re (cE Δ)
         _ = C1 * ρ ^ (n+1)*(|Δ| * c0 (n+1) S Δ):=by ring
         _ ≤ C1 * ρ ^ (n+1)*c0 (n+2) S Δ:=b3 (kQ yZ) (by positivity)
         _ ≤ C1 * ρ ^ (n+2)*c0 (n+2) S Δ:=by
                 refine b4 ?_ (fb yZ)
                 refine b3 ?_ yn.le
                 exact pow_le_pow_right₀ nx (by omega)
     have Ej:|((n+1:ℕ):O)*(ρ - 2)*cZ Q (n+1) h x| ≤ ((n+1:ℕ):O)*(A1+C1) * ρ ^ (n+2)*c0 (n+2) S Δ:=by
       rw[cA,cA,b8 (by positivity:(0:O) ≤ ((n+1:ℕ):O))];calc
         ((n+1:ℕ):O) * |ρ - 2| * |cZ Q (n+1) h x|
             ≤ ((n+1:ℕ):O) * ρ * ((A1+C1) * ρ ^ (n+1)*c0 (n+2) S Δ):=by
                 refine cm ?_ Rv (cE _) (by positivity)
                 exact b3 uq (by positivity)
         _ = ((n+1:ℕ):O)*(A1+C1) * ρ ^ (n+2)*c0 (n+2) S Δ:=by rw[cy];ring
     have R2:|((n+1:ℕ):O)*D*(cZ Q n h x - cV n Δ D)| ≤ ((n+1:ℕ):O)*C0 * ρ ^ (n+2)*c0 (n+2) S Δ:=by
       rw[cA,cA,b8 (by positivity:(0:O) ≤ ((n+1:ℕ):O)),b8 t4];calc
         ((n+1:ℕ):O)*D * |cZ Q n h x - cV n Δ D|
             ≤ ((n+1:ℕ):O)*W*(C0 * ρ ^ n*c0 n S Δ):=by
                 refine cm ?_ Ql (cE _) (by positivity)
                 exact b3 Eg (by positivity)
         _ = ((n+1:ℕ):O)*C0 * ρ ^ n*(S^2*c0 n S Δ):=by rw[Jj];ring
         _ ≤ ((n+1:ℕ):O)*C0 * ρ ^ n*c0 (n+2) S Δ:=b3 (lC yZ) (by positivity)
         _ ≤ ((n+1:ℕ):O)*C0 * ρ ^ (n+2)*c0 (n+2) S Δ:=by
                 refine b4 ?_ (fb yZ)
                 refine b3 ?_ (by positivity)
                 exact pow_le_pow_right₀ nx (by omega)
     have Ue:|((n+1:ℕ):O)*(n:O)*(ρ - 1)*cZ Q n h x| ≤ ((n+1:ℕ):O)*(n:O)*(A0+C0) * ρ ^ (n+2)*c0 (n+2) S Δ:=by
       rw[cA,cA,cA,b8 (by positivity:(0:O) ≤ ((n+1:ℕ):O)),b8 (by positivity:(0:O) ≤ (n:O)),b8 q4];calc
         ((n+1:ℕ):O)*(n:O)*(ρ - 1) * |cZ Q n h x|
             ≤ ((n+1:ℕ):O)*(n:O) * ρ * ((A0+C0) * ρ ^ n*c0 (n+1) S Δ):=by
                 refine cm ?_ Tf (cE _) (by positivity)
                 exact b3 p7 (by positivity)
         _ ≤ ((n+1:ℕ):O)*(n:O) * ρ * ((A0+C0) * ρ ^ n*c0 (n+2) S Δ):=by
                 refine b3 ?_ (by positivity)
                 exact b3 (gB D7) (by positivity)
         _ = ((n+1:ℕ):O)*(n:O)*(A0+C0) * ρ ^ (n+1)*c0 (n+2) S Δ:=by rw[cy];ring
         _ ≤ ((n+1:ℕ):O)*(n:O)*(A0+C0) * ρ ^ (n+2)*c0 (n+2) S Δ:=by
                 refine b4 ?_ (fb yZ)
                 refine b3 ?_ (by positivity)
                 exact pow_le_pow_right₀ nx (by omega)
     rw[jf];have tP:=abs_add_le
       (Δ * (cZ Q (n+1) h x - cV (n+1) Δ D) -
         ((n+1:ℕ):O)*(ρ - 2)*cZ Q (n+1) h x -
         ((n+1:ℕ):O)*D*(cZ Q n h x - cV n Δ D))
       (((n+1:ℕ):O)*(n:O)*(ρ - 1)*cZ Q n h x)
     have uW:=abs_sub
       (Δ * (cZ Q (n+1) h x - cV (n+1) Δ D) -
         ((n+1:ℕ):O)*(ρ - 2)*cZ Q (n+1) h x)
       (((n+1:ℕ):O)*D*(cZ Q n h x - cV n Δ D))
     have u9:=abs_sub
       (Δ * (cZ Q (n+1) h x - cV (n+1) Δ D))
       (((n+1:ℕ):O)*(ρ - 2)*cZ Q (n+1) h x)
     have Hn:C * ρ ^ (n+2)*c0 (n+2) S Δ = C1 * ρ ^ (n+2)*c0 (n+2) S Δ + ((n+1:ℕ):O)*(A1+C1) * ρ ^ (n+2)*c0 (n+2) S Δ + ((n+1:ℕ):O)*C0 * ρ ^ (n+2)*c0 (n+2) S Δ + ((n+1:ℕ):O)*(n:O)*(A0+C0) * ρ ^ (n+2)*c0 (n+2) S Δ:=by
       simp only[C];ring
     linarith only[tP,uW,u9,yG,Ej,R2,Ue,Hn]
lemma et (m:ℕ) (hm:1 ≤ m) :
 ∃ C_H:O,0 < C_H ∧ ∀ {Q h:ℕ},Squarefree Q → 1 ≤ Q → 2*m+1 ≤ h →
  |g6 Q (2*m) h -
   ∑ r ∈ range (m+1),cL (2*m) r*(- dG Q h)^r*dQ Q (2*(m - r)) h| ≤
   C_H*(cI Q)^(2*m)*(((h:O)+dG Q h)^m+dQ Q (2*m) h)/bg (h:O):=by
 rcases g9 (2*m) with ⟨C,rS,hC⟩;have ig:(0:O) < (2*m:O):=by positivity
 refine ⟨C*(2*m:O),mul_pos rS ig,fun {Q h} hQ hI hh=>?_⟩
 set ρ:=cI Q;set D:=dG Q h;set W:=(h:O)+D;have eS:(0:O) < (Q:O):=by exact_mod_cast (by omega:0 < Q)
 have c2:(0:O) < (h:O):=by exact_mod_cast (by omega:0 < h)
 have nx:1 ≤ ρ:=kE hI;have t4:0 ≤ D:=by
   rw[show D = (h:O)*(ρ - 1) from eh hQ hI];have:0 ≤ ρ - 1:=by linarith only[nx]
   positivity
 have A7:0 < W:=by linarith only[c2,t4]
 have vZ:bg (h:O) ≤ bg W:=bu (by linarith only[t4]);have xr :
     g6 Q (2*m) h -
       ∑ r ∈ range (m+1),cL (2*m) r*(- D)^r*dQ Q (2*(m - r)) h =
     (1/(Q:O)) * ∑ x ∈ range Q,(cZ Q (2*m) h x - cV (2*m) (d6 Q h x) D):=by
   unfold g6 dQ cV;have ij:(2*m)/2 = m:=by omega
   rw[ij];have gj :
       ∑ r ∈ range (m+1),cL (2*m) r*(-D)^r*((1/(Q:O)) * ∑ x ∈ range Q,d6 Q h x^(2*(m - r))) =
       (1/(Q:O)) * ∑ x ∈ range Q,∑ r ∈ range (m+1),cL (2*m) r*(-D)^r*d6 Q h x^(2*m - 2*r):=by
     calc
       ∑ r ∈ range (m+1),cL (2*m) r*(-D)^r*((1/(Q:O)) * ∑ x ∈ range Q,d6 Q h x^(2*(m - r)))
           = ∑ r ∈ range (m+1),∑ x ∈ range Q,(1/(Q:O))*(cL (2*m) r*(-D)^r*d6 Q h x^(2*(m - r))):=by
               refine ad rfl fun r _=>?_
               rw[mul_left_comm _ (1/(Q:O)),aA,aA]
       _ = ∑ x ∈ range Q,∑ r ∈ range (m+1),(1/(Q:O))*(cL (2*m) r*(-D)^r*d6 Q h x^(2*(m - r))):=aW
       _ = (1/(Q:O)) * ∑ x ∈ range Q,∑ r ∈ range (m+1),cL (2*m) r*(-D)^r*d6 Q h x^(2*m - 2*r):=by
               rw[aA];refine ad rfl fun x _=>?_
               rw[aA];refine ad rfl fun r _=>?_
               rw[show 2*m - 2*r = 2*(m - r) by omega]
   rw[gj,← mul_sub,← aE]
 have G4:∀ x:ℕ,
     |cZ Q (2*m) h x - cV (2*m) (d6 Q h x) D| ≤ C*(2*m:O) * ρ ^ (2*m)*(W^m+(d6 Q h x)^(2*m))/bg (h:O):=by
   intro x;have h1:=hC (Q:=Q) (h:=h) hQ hI (by omega) x;have h2:=mJ (m:=m) (Δ:=d6 Q h x) A7;have h3:(W^m+(d6 Q h x)^(2*m))/bg W ≤ (W^m+(d6 Q h x)^(2*m))/bg (h:O):=by
     have z5:0 ≤ W^m+(d6 Q h x)^(2*m):=by
       have h1:0 ≤ W^m:=by positivity
       have h2:0 ≤ (d6 Q h x)^(2*m):=by rw[pow_mul];positivity
       linarith only[h1,h2]
     exact cj z5 (Real.sqrt_pos.mpr c2) vZ
   calc
     |cZ Q (2*m) h x - cV (2*m) (d6 Q h x) D|
         ≤ C * ρ ^ (2*m)*c0 (2*m) (bg W) (d6 Q h x):=h1
     _ ≤ C * ρ ^ (2*m)*((2*m:O)*(W^m+(d6 Q h x)^(2*m))/bg W):=b3 h2 (by positivity)
     _ = C*(2*m:O) * ρ ^ (2*m)*((W^m+(d6 Q h x)^(2*m))/bg W):=by ring
     _ ≤ C*(2*m:O) * ρ ^ (2*m)*((W^m+(d6 Q h x)^(2*m))/bg (h:O)):=b3 h3 (by positivity)
     _ = C*(2*m:O) * ρ ^ (2*m)*(W^m+(d6 Q h x)^(2*m))/bg (h:O):=by ring
 rw[xr,cA,b8 (by positivity:(0:O) ≤ 1/(Q:O))];calc
   1/(Q:O) * |∑ x ∈ range Q,(cZ Q (2*m) h x - cV (2*m) (d6 Q h x) D)|
       ≤ 1/(Q:O) * ∑ x ∈ range Q,|cZ Q (2*m) h x - cV (2*m) (d6 Q h x) D|:=b3 (Finset.abs_sum_le_sum_abs _ _) (by positivity)
   _ ≤ 1/(Q:O) * ∑ x ∈ range Q,(C*(2*m:O) * ρ ^ (2*m)*(W^m+(d6 Q h x)^(2*m))/bg (h:O)):=b3 (ae fun x _=>G4 x) (by positivity)
   _ = C*(2*m:O) * ρ ^ (2*m)*(W^m+dQ Q (2*m) h)/bg (h:O):=by
           unfold dQ
           simp_rw [div_eq_mul_inv (C*(2*m:O) * ρ ^ (2*m)*_),mul_add]
           rw[← aB,aD,← aA,← aA,aG,Finset.card_range,b5];have Fu:(Q:O) ≠ 0:=eS.ne';have v4:bg (h:O) ≠ 0:=(Real.sqrt_pos.mpr c2).ne';field_simp[Fu,v4]
end ft
lemma cT {Q:ℕ} (hQ:Squarefree Q) :
 cI Q = ∏ p ∈ Q.primeFactors,((p:O)/((p:O) - 1)):=
 ft.cT hQ
lemma fG {Q k h:ℕ} (hQ:Squarefree Q) (hI:1 ≤ Q)
 (o3:1 ≤ k) (Nv:k ≤ h) (x:ℕ) :
 cZ Q (k+1) h x = (d6 Q h x - (k:O)*(cI Q - 2))*cZ Q k h x -
   (k:O)*(dG Q h - ((k - 1:ℕ):O)*(cI Q - 1))*cZ Q (k - 1) h x:=
 ft.fG hQ hI o3 Nv x
lemma et (m:ℕ) (hm:1 ≤ m) :
 ∃ C_H:O,0 < C_H ∧ ∀ {Q h:ℕ},Squarefree Q → 1 ≤ Q → 2*m+1 ≤ h →
  |g6 Q (2*m) h -
   ∑ r ∈ range (m+1),cL (2*m) r*(- dG Q h)^r*dQ Q (2*(m - r)) h| ≤
   C_H*(cI Q)^(2*m)*(((h:O)+dG Q h)^m+dQ Q (2*m) h)/bg (h:O):=
 ft.et m hm
lemma ef (m:ℕ) (V D:O) :
 ∑ r ∈ range (m+1),cL (2*m) r*(- D)^r*(cM (m - r)*V^(m - r)) = cM m*(V - D)^m:=
 ft.ef m V D
namespace fV
def c3 (θ:O):ℂ:=Complex.exp (2*Real.pi*Complex.I*(θ:ℂ))
def de (h:ℕ) (θ:O):ℂ:=∑ n ∈ Icc 1 h,c3 ((n:O) * θ)
def df (Q h:ℕ):O:=∑ q ∈ cJ Q,(1/(q.totient:O)^2) * ∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2
def dA (Q k h:ℕ):ℂ:=∑ q ∈ bA (fun _:Fin k=>cJ Q),∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0),
   ∏ i:Fin k,((eu (q i)/((q i).totient:O):O):ℂ)*de h ((a i:O)/(q i:O))
lemma eJ {Q k h:ℕ} (hQ:Squarefree Q) (hI:1 ≤ Q) :
 (k = 0 → dQ Q k h = 1) ∧
 (1 ≤ k → (dQ Q k h:ℂ) = dA Q k h) ∧
 (k = 2 → dQ Q k h = df Q h):=by
 have qT:Q ≠ 0:=by omega
 have zv:0 < Q:=by omega
 have fB:c3 0 = 1:=by simp[c3]
 have eI:∀ θ₁ θ₂:O,c3 (θ₁ + θ₂) = c3 θ₁ * c3 θ₂:=by
   intro θ₁ θ₂;unfold c3;rw[← Complex.exp_add];congr 1;push_cast;ring
 have im:∀ θ:O,c3 (-θ) = starRingEnd ℂ (c3 θ):=by
   intro θ;unfold c3;rw[← Complex.exp_conj];congr 1;simp only[map_mul,Complex.conj_ofNat,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg];ring
 have iu:∀ m:ℤ,c3 (m:O) = 1:=by
   intro m;unfold c3;rw[Complex.exp_eq_one_iff];refine ⟨m,?_⟩;push_cast;ring
 have Ed:∀ n:ℕ,c3 (n:O) = 1:=by
   intro n;simpa using iu (n:ℤ)
 have l6:∀ θ:O,c3 θ = 1 ↔ ∃ m:ℤ,θ = (m:O):=by
   intro θ;constructor
   · intro h1
     unfold c3 at h1;rw[Complex.exp_eq_one_iff]at h1;rcases h1 with ⟨m,hm⟩;have Hg:(2*Real.pi*Complex.I:ℂ) ≠ 0:=by simp[Real.pi_ne_zero,Complex.I_ne_zero]
     have Mg:(θ:ℂ) = (m:ℂ):=by
       apply mul_left_cancel₀ Hg
       simpa[cb,mul_left_comm]using hm
     exact ⟨m,by exact_mod_cast Mg⟩
   · rintro ⟨m,rfl⟩
     exact iu m
 have oD:∀ (θ:O) (n:ℕ),c3 ((n:O) * θ) = c3 θ ^ n:=by
   intro θ n;induction n with
   | zero=>simp[fB]
   | succ n ih=>rw[Nat.cast_succ,add_mul,cc,eI,ih,cy]
 have h8:∀ (θ:O) (m:ℤ),c3 (θ + (m:O)) = c3 θ:=by
   intro θ m;rw[eI,iu,cz]
 have wN:∀ θ:O,c3 (1 - θ) = starRingEnd ℂ (c3 θ):=by
   intro θ;have:(1 - θ:O) = -θ + ((1:ℤ):O):=by push_cast;ring
   rw[this,h8,im]
 have dK:∀ θ:O,cH θ = 0 ↔ ∃ m:ℤ,θ = (m:O):=by
   intro θ;unfold cH;rw[abs_eq_zero,sub_eq_zero];constructor
   · intro hround;exact ⟨round θ,hround⟩
   · rintro ⟨m,rfl⟩;simp
 have jg:∀ {m:ℕ} (Ur:0 < m) (r:ℤ),∑ x ∈ range m,c3 ((x:O)*((r:O)/(m:O))) = if (m:ℤ) ∣ r then (m:ℂ) else 0:=by
   intro m hm r;have zi:(m:O) ≠ 0:=bT.mpr (by omega);have iH:∀ x ∈ range m,c3 ((x:O)*((r:O)/(m:O))) = c3 ((r:O)/(m:O))^x:=fun x _=>oD _ x
   rw[ad rfl iH];split_ifs with dU
   · rcases dU with ⟨t,rfl⟩
     have ij:((m*t:ℤ):O)/(m:O) = (t:O):=by
       push_cast;field_simp[zi]
     rw[ij,iu];simp
   · have ex:c3 ((r:O)/(m:O)) ≠ 1:=by
       intro h1;rw[l6]at h1;rcases h1 with ⟨t,ht⟩;have pU:(r:O) = (m:O)*(t:O):=by
         field_simp[zi]at ht;linarith only[ht]
       have Le:r = (m:ℤ)*t:=by exact_mod_cast pU
       exact dU ⟨t,Le⟩
     rw[geom_sum_eq ex];have Ah:c3 ((r:O)/(m:O))^m = 1:=by
       rw[← oD];have:(m:O)*((r:O)/(m:O)) = (r:O):=by field_simp[zi]
       rw[this,iu]
     rw[Ah,sub_self,zero_div]
 have pm:∀ θ:O,de h (1 - θ) = starRingEnd ℂ (de h θ):=by
   intro θ;unfold de;rw[map_sum];apply ad rfl;intro n _;have dr:(n:O)*(1 - θ) = -((n:O) * θ)+((n:ℤ):O):=by push_cast;ring
   rw[dr,h8,im]
 let R:ℕ → ℕ → ℂ:=fun q n=>((eu q/(q.totient:O):O):ℂ) * ∑ a ∈ cN q,c3 ((n:O)*((a:O)/(q:O)))
 have sc:∀ n:ℕ,R 1 n = 1:=by
   intro n;have L7:cN 1 = {0}:=by
     ext a
     simp[cN]
   simp[R,eu,L7,fB]
 have yr:∀ {p:ℕ} (Ul:p.Prime) (n:ℕ),R 1 n+R p n = if p ∣ n then 0 else (cI p:ℂ):=by
   intro p hp n;have iU:0 < p:=hp.pos;have Pm:1 < p:=hp.one_lt;have nY:p.totient = p - 1:=Nat.totient_prime hp;have Gu:0 < p - 1:=by omega
   have Q4:((p - 1:ℕ):O) ≠ 0:=bT.mpr (by omega);have zj:((p:ℂ) - 1) ≠ 0:=by
     have:((p - 1:ℕ):ℂ) = (p:ℂ) - 1:=by simpa using bQ (R:=ℂ) iU
     rw[← this];exact bT.mpr (by omega)
   have Ip:eu p = -1:=by simp[eu,hp.primeFactors]
   have L7:cN p = (range p).erase 0:=by
     ext a
     simp only[cN,aa,am,ap];constructor
     · rintro ⟨ha,dm⟩
       refine ⟨?_,ha⟩
       rintro rfl
       simp at dm
       omega
     · rintro ⟨pb,ha⟩
       refine ⟨ha,?_⟩
       rw[Nat.coprime_comm,hp.coprime_iff_not_dvd];intro dU;have:=bU (by omega) dU;omega
   have rh:∑ a ∈ (range p).erase 0,c3 ((n:O)*((a:O)/(p:O))) = (∑ a ∈ range p,c3 ((n:O)*((a:O)/(p:O)))) - 1:=by
     have h0:0 ∈ range p:=am.mpr iU;have:=aS (range p)
       (fun a=>c3 ((n:O)*((a:O)/(p:O)))) h0
     simp only[Nat.cast_zero,zero_div,mul_zero,fB]at this;exact eq_sub_of_add_eq' this
   have sI:∑ a ∈ range p,c3 ((n:O)*((a:O)/(p:O))) = if p ∣ n then (p:ℂ) else 0:=by
     have rW:∑ a ∈ range p,c3 ((n:O)*((a:O)/(p:O))) = ∑ a ∈ range p,c3 ((a:O)*(((n:ℤ):O)/(p:O))):=by
       apply ad rfl
       intro a _;congr 1;push_cast;ring
     rw[rW,jg iU (n:ℤ)];simp[Int.natCast_dvd_natCast]
   rw[sc];dsimp only[R];rw[Ip,nY,L7,rh,sI];have m5:((p - 1:ℕ):ℂ) = (p:ℂ) - 1:=by simpa using bQ (R:=ℂ) iU
   split_ifs with dU
   · push_cast
     rw[m5];field_simp[zj];ring
   · unfold cI
     rw[nY];push_cast;rw[m5];field_simp[zj];ring
 have I8:∀ {cW dx:ℕ} (Qa:bC cW dx) (U0:0 < cW) (U5:0 < dx) (n:ℕ),R (cW*dx) n = R cW n*R dx n:=by
   intro cW dx dm h1 h2 n;have Ip:eu (cW*dx) = eu cW*eu dx:=by
     unfold eu;have Tr:(cW*dx).primeFactors = cW.primeFactors ∪ dx.primeFactors:=Nat.primeFactors_mul (by omega) (by omega);have fs:Disjoint cW.primeFactors dx.primeFactors:=bC.disjoint_primeFactors dm;rw[Tr,Finset.card_union_of_disjoint fs,cC]
   have nY:(cW*dx).totient = cW.totient*dx.totient:=bV dm;have vF:∑ a ∈ cN (cW*dx),c3 ((n:O)*((a:O)/((cW*dx:ℕ):O))) = (∑ dX ∈ cN cW,c3 ((n:O)*((dX:O)/(cW:O))))*(∑ gr ∈ cN dx,c3 ((n:O)*((gr:O)/(dx:O)))):=by
     rw[Finset.sum_mul_sum];symm;rw[← Finset.sum_product'];have tK:∀ x ∈ cN cW ×ˢ cN dx,(x.1*dx+x.2*cW) % (cW*dx) ∈ cN (cW*dx):=by
       intro ⟨dX,gr⟩ hx;simp only[ax,cN,aa,am]at hx ⊢;refine ⟨Nat.mod_lt _ (Nat.mul_pos h1 h2),?_⟩;rw[Nat.coprime_mul_iff_right];constructor
       · have eX:((dX*dx+gr*cW) % (cW*dx)) % cW = (dX*dx) % cW:=by
           rw[Nat.mod_mod_of_dvd _ (ce cW dx)];simp[Nat.add_mul_mod_self_right]
         rw[Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,eX,← Nat.gcd_rec,Nat.gcd_comm];exact hx.1.2.mul_left dm.symm
       · have eX:((dX*dx+gr*cW) % (cW*dx)) % dx = (gr*cW) % dx:=by
           rw[Nat.mod_mod_of_dvd _ (cf dx cW)];simp
         rw[Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,eX,← Nat.gcd_rec,Nat.gcd_comm];exact hx.2.2.mul_left dm
     have pI:Set.InjOn (fun x:ℕ × ℕ=>(x.1*dx+x.2*cW) % (cW*dx))
         ↑(cN cW ×ˢ cN dx):=by
       intro ⟨dX,gr⟩ ha ⟨b₁,b₂⟩ hb dd;simp only[bf,ax,cN,aa,am]at ha hb;dsimp only at dd;have lK:(dX*dx) % cW = (b₁ * dx) % cW:=by
         have h:=congr_arg (· % cW) dd;rwa[Nat.mod_mod_of_dvd _ (ce cW dx),Nat.mod_mod_of_dvd _ (ce cW dx),Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]at h
       have ul:(gr*cW) % dx = (b₂ * cW) % dx:=by
         have h:=congr_arg (· % dx) dd;rw[Nat.mod_mod_of_dvd _ (cf dx cW),Nat.mod_mod_of_dvd _ (cf dx cW)]at h;simpa using h
       have Cm:dX = b₁:=by
         have oi:(dX*dx) ≡ (b₁ * dx) [MOD cW]:=lK;have um:dX ≡ b₁ [MOD cW]:=Nat.ModEq.cancel_right_of_coprime dm oi;rwa[Nat.ModEq,bS ha.1.1,bS hb.1.1]at um
       have zE:gr = b₂:=by
         have oi:(gr*cW) ≡ (b₂ * cW) [MOD dx]:=ul;have um:gr ≡ b₂ [MOD dx]:=Nat.ModEq.cancel_right_of_coprime dm.symm oi;rwa[Nat.ModEq,bS ha.2.1,bS hb.2.1]at um
       exact Prod.ext Cm zE
     have v5:(cN cW ×ˢ cN dx).card = (cN (cW*dx)).card:=by
       have nq:∀ q:ℕ,(cN q).card = q.totient:=by
         intro q;rw[Nat.totient_eq_card_coprime];unfold cN;congr 1;ext a;simp only[aa,Nat.coprime_comm]
       rw[Finset.card_product,nq,nq,nq,nY]
     have vP:(cN cW ×ˢ cN dx).image (fun x:ℕ × ℕ=>(x.1*dx+x.2*cW) % (cW*dx)) = cN (cW*dx):=by
       apply Finset.eq_of_subset_of_card_le
       · intro y hy
         rcases av.mp hy with ⟨x,hx,rfl⟩;exact tK x hx
       · rw[Finset.card_image_of_injOn pI,v5]
     apply Finset.sum_nbij (fun x:ℕ × ℕ=>(x.1*dx+x.2*cW) % (cW*dx))
     · intro x hx;exact tK x hx
     · exact pI
     · intro y hy
       rw[← vP]at hy;exact av.mp hy
     · intro ⟨dX,gr⟩ _
       rw[← eI];have Pd:(cW:O) ≠ 0:=bT.mpr (by omega);have N6:(dx:O) ≠ 0:=bT.mpr (by omega);have J4:0 < cW*dx:=Nat.mul_pos h1 h2;have Qd:((cW*dx:ℕ):O) ≠ 0:=bT.mpr (by omega);have vM:dX*dx+gr*cW = (cW*dx)*((dX*dx+gr*cW)/(cW*dx))+(dX*dx+gr*cW) % (cW*dx):=(Nat.div_add_mod _ _).symm;have ly:((n:O)*((dX:O)/(cW:O))+(n:O)*((gr:O)/(dx:O))) = (n:O)*((((dX*dx+gr*cW) % (cW*dx):ℕ):O)/((cW*dx:ℕ):O))+(((n*((dX*dx+gr*cW)/(cW*dx)):ℕ):ℤ):O):=by
         have yz:(dX*dx+gr*cW:O) = ((cW*dx:ℕ):O)*(((dX*dx+gr*cW)/(cW*dx):ℕ):O)+(((dX*dx+gr*cW) % (cW*dx):ℕ):O):=by exact_mod_cast vM
         rw[b0,bO,bO];rw[bO]at yz;field_simp[Pd,N6];linear_combination (n:O)*yz
       rw[ly,h8]
   dsimp only[R];rw[Ip,nY,vF];push_cast;ring
 have nD:∀ (M:ℕ) (Sp:Squarefree M) (Uc:1 ≤ M) (n:ℕ),∑ q ∈ M.divisors,R q n = if bC n M then (cI M:ℂ) else 0:=by
   intro M;induction M using Nat.strong_induction_on with
   | h M ih=>
     intro hM vd n;by_cases Pl:M = 1
     · subst Pl
       simp[Nat.divisors_one,sc,cI]
     · have P6:1 < M:=by omega
       obtain⟨p,hp,dU⟩:=Nat.exists_prime_and_dvd (by omega:M ≠ 1);rcases dU with ⟨M',rfl⟩;have xa:M' ≠ 0:=by intro h0;subst h0;simp at vd
       have Fh:1 ≤ M':=by omega
       have sD:¬ p ∣ M':=by
         intro px;rcases px with ⟨t,rfl⟩;have sa:p*p ∣ p*(p*t):=⟨t,by ring⟩
         exact hp.not_isUnit (hM p sa)
       have dm:bC p M':=hp.coprime_iff_not_dvd.mpr sD;have Bt:Squarefree M':=hM.of_mul_right;have Fz:M' < p*M':=by nlinarith only[hp.one_lt,Fh]
       have eG:(p*M').divisors = M'.divisors ∪ M'.divisors.image (p * ·):=by
         ext d
         simp only[bD,bd,av];constructor
         · rintro ⟨hd,_⟩
           by_cases tD:p ∣ d
           · right
             rcases tD with ⟨d',rfl⟩;refine ⟨d',⟨?_,xa⟩,rfl⟩;exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
           · left
             have xz:bC p d:=hp.coprime_iff_not_dvd.mpr tD;exact ⟨xz.symm.dvd_of_dvd_mul_left hd,xa⟩
         · rintro (⟨hd,_⟩ | ⟨d',⟨y6,_⟩,rfl⟩)
           · exact ⟨cl hd p,Nat.mul_ne_zero hp.ne_zero xa⟩
           · exact ⟨Nat.mul_dvd_mul_left p y6,Nat.mul_ne_zero hp.ne_zero xa⟩
       have fs:Disjoint M'.divisors (M'.divisors.image (p * ·)):=by
         rw[aX];intro d wC A3;rcases av.mp A3 with ⟨d',_,rfl⟩;have xA:p*d' ∣ M':=(bD.mp wC).1;exact sD (b6 (ce p d') xA)
       have eE:Set.InjOn (fun d:ℕ=>p*d) ↑M'.divisors:=by
         intro a _ b _ dd;exact Nat.eq_of_mul_eq_mul_left hp.pos dd
       rw[eG,aK fs,aJ eE];have th:∑ d ∈ M'.divisors,R (p*d) n = R p n * ∑ d ∈ M'.divisors,R d n:=by
         rw[aA];apply ad rfl;intro d hd;have fX:d ∣ M':=(bD.mp hd).1;have eP:0 < d:=Nat.pos_of_dvd_of_pos fX (by omega);exact I8 (dm.coprime_dvd_right fX) hp.pos eP n
       rw[th];have iK:∑ d ∈ M'.divisors,R d n+R p n * ∑ d ∈ M'.divisors,R d n = (R 1 n+R p n) * ∑ d ∈ M'.divisors,R d n:=by rw[sc];ring
       rw[iK,yr hp n,ih M' Fz Bt Fh n];have lv:cI (p*M') = cI p*cI M':=by
         unfold cI;rw[bV dm];push_cast;ring
       by_cases tD:p ∣ n
       · have Np:¬ bC n (p*M'):=by
           simp only[Nat.coprime_mul_iff_right];rintro ⟨J9,_⟩;rw[Nat.coprime_comm,hp.coprime_iff_not_dvd]at J9;exact J9 tD
         simp[tD,Np]
       · have J9:bC n p:=by
           rw[Nat.coprime_comm,hp.coprime_iff_not_dvd];exact tD
         have F3:bC n (p*M') ↔ bC n M':=by
           rw[Nat.coprime_mul_iff_right];exact ⟨And.right,fun hc=>⟨J9,hc⟩⟩
         by_cases Kq:bC n M'
         · rw[cw tD,cx Kq,cx (F3.mpr Kq),lv]
           exact (Complex.ofReal_mul _ _).symm
         · have Np:¬ bC n (p*M'):=fun hc=>Kq (F3.mp hc)
           rw[cw tD,cw Kq,cw Np,mul_zero]
 have vk:∀ n:ℕ,((iv Q (n:ℤ):O):ℂ) = ∑ q ∈ cJ Q,R q n:=by
   intro n;have up:1 ∈ Q.divisors:=bD.mpr ⟨one_dvd Q,qT⟩;have xE:cJ Q = Q.divisors.erase 1:=by
     ext q
     simp only[cJ,aa,ap,bD];constructor
     · rintro ⟨hq,lZ⟩;exact ⟨by omega,hq⟩
     · rintro ⟨ex,hq⟩
       have fD:0 < q:=Nat.pos_of_dvd_of_pos hq.1 zv;exact ⟨hq,by omega⟩
   have dZ:=aS Q.divisors (fun q=>R q n) up
   rw[sc,← xE,nD Q hQ hI n]at dZ;have dr:∑ q ∈ cJ Q,R q n = (if bC n Q then (cI Q:ℂ) else 0) - 1:=by linear_combination dZ
   rw[dr];unfold iv;simp only[Int.natAbs_natCast];split_ifs <;> push_cast <;> ring
 have tL:∀ x:ℕ,((d6 Q h x:O):ℂ) = ∑ q ∈ cJ Q,∑ a ∈ cN q,((eu q/(q.totient:O):O):ℂ)*de h ((a:O)/(q:O))*c3 ((x:O)*((a:O)/(q:O))):=by
   intro x;unfold d6;push_cast;have vR:∑ d ∈ Icc (1:ℤ) h,((iv Q ((x:ℤ)+d):O):ℂ) = ∑ m ∈ Icc 1 h,((iv Q ((x+m:ℕ):ℤ):O):ℂ):=by
     symm
     apply Finset.sum_nbij (fun m:ℕ=>(m:ℤ))
     · intro m hm
       simp only[an]at hm ⊢;omega
     · intro m₁ _ m₂ _ oi;dsimp only at oi;exact_mod_cast oi
     · intro d hd
       have y6:=an.mp (bf.mp hd);refine ⟨d.toNat,?_,Int.toNat_of_nonneg (by omega)⟩;exact bf.mpr (an.mpr ⟨by omega,by omega⟩)
     · intro m _;congr 2
   rw[vR];simp_rw [vk,R,aA];rw[aW];apply ad rfl;intro q _;rw[aW];apply ad rfl;intro a _;unfold de;rw[aA,aB];apply ad rfl;intro m _;have Dp:((x+m:ℕ):O)*((a:O)/(q:O)) = (m:O)*((a:O)/(q:O))+(x:O)*((a:O)/(q:O)):=by push_cast;ring
   rw[Dp,eI];push_cast;ring
 have pu:(dQ Q k h:ℂ) = dA Q k h:=by
   unfold dQ dA;rw[Complex.ofReal_mul,Complex.ofReal_sum];simp_rw [Complex.ofReal_pow,tL];have yc:∀ x:ℕ,(∑ q ∈ cJ Q,∑ a ∈ cN q,((eu q/(q.totient:O):O):ℂ)*de h ((a:O)/(q:O))*c3 ((x:O)*((a:O)/(q:O))))^k = ∑ q ∈ bA (fun _:Fin k=>cJ Q),∑ a ∈ bA (fun i:Fin k=>cN (q i)),(∏ i:Fin k,((eu (q i)/((q i).totient:O):O):ℂ)*de h ((a i:O)/(q i:O)))*c3 ((x:O) * ∑ i:Fin k,(a i:O)/(q i:O)):=by
     intro x;rw[Finset.sum_pow'];apply ad rfl;intro q _;rw[Finset.prod_univ_sum];apply ad rfl;intro a _;rw[a6];congr 1;have Cn:∀ (s:Finset (Fin k)) (f:Fin k → O),∏ i ∈ s,c3 (f i) = c3 (∑ i ∈ s,f i):=by
       intro s f;induction s using Finset.induction_on with
       | empty=>simp[fB]
       | insert i s his ih=>rw[be his,aL his,ih,eI]
     rw[Cn,aA]
   simp_rw [yc]
   rw[aW,aA];apply ad rfl;intro q hq;rw[aW,aA,bc];apply ad rfl;intro a _;rw[← aA];have Ay:∀ i:Fin k,q i ∣ Q ∧ q i ≠ 0:=by
     intro i;have J2:=(bB.mp hq) i;simp only[cJ,aa,bD]at J2;exact ⟨J2.1.1,by omega⟩
   let K:ℤ:=∑ i:Fin k,((a i*(Q/q i):ℕ):ℤ);have B4:∑ i:Fin k,(a i:O)/(q i:O) = (K:O)/(Q:O):=by
     have Ki:(Q:O) ≠ 0:=bT.mpr qT;dsimp only[K];rw[Int.cast_sum,Finset.sum_div];apply ad rfl;intro i _;obtain⟨dU,Pq⟩:=Ay i;have Kw:(q i:O) ≠ 0:=bT.mpr Pq;have en:q i*(Q/q i) = Q:=Nat.mul_div_cancel' dU;have oP:(q i:O)*((Q/q i:ℕ):O) = (Q:O):=by exact_mod_cast en
     rw[b0,bO];field_simp[Kw,Ki];linear_combination (a i:O)*oP.symm
   rw[B4,jg zv K];have lR:(Q:ℤ) ∣ K ↔ cH ((K:O)/(Q:O)) = 0:=by
     rw[dK];have Ki:(Q:O) ≠ 0:=bT.mpr qT;constructor
     · rintro ⟨m,hm⟩
       refine ⟨m,?_⟩
       have zi:(K:O) = (Q:O)*(m:O):=by exact_mod_cast hm
       field_simp[Ki];exact zi
     · rintro ⟨m,hm⟩
       refine ⟨m,?_⟩
       have zi:(K:O) = (Q:O)*(m:O):=by
         field_simp[Ki]at hm;linarith only[hm]
       exact_mod_cast zi
   have Ua:(Q:ℂ) ≠ 0:=bT.mpr qT;by_cases dU:(Q:ℤ) ∣ K
   · rw[cx dU,cx (lR.mp dU)]
     push_cast;field_simp[Ua]
   · rw[cw dU,cw (fun hd=>dU (lR.mpr hd))]
     simp
 refine ⟨?_,?_,?_⟩
 · intro hk0
   subst hk0;unfold dQ
   simp[qT]
 · intro _hk1
   exact pu
 · intro wM
   subst wM;apply Complex.ofReal_injective;rw[pu];unfold dA;have r5 :
       ∑ q ∈ bA (fun _:Fin 2=>cJ Q),∑ a ∈ (bA (fun i:Fin 2=>cN (q i))).filter
             (fun a=>cH (∑ i:Fin 2,(a i:O)/(q i:O)) = 0),
           ∏ i:Fin 2,((eu (q i)/((q i).totient:O):O):ℂ)*de h ((a i:O)/(q i:O)) =
       ∑ eb ∈ cJ Q,∑ cW ∈ cJ Q,∑ es ∈ cN eb,∑ dX ∈ cN cW,if cH ((es:O)/(eb:O)+(dX:O)/(cW:O)) = 0 then
             (((eu eb/(eb.totient:O):O):ℂ)*de h ((es:O)/(eb:O))) *
             (((eu cW/(cW.totient:O):O):ℂ)*de h ((dX:O)/(cW:O)))
           else 0:=by
     rw[← Finset.sum_product'];apply Finset.sum_nbij (fun q:Fin 2 → ℕ=>(q 0,q 1))
     · intro q hq
       simp only[bB,ax]at hq ⊢;exact ⟨hq 0,hq 1⟩
     · intro cW _ dx _ dd
       ext i
       fin_cases i
       · exact congr_arg Prod.fst dd
       · exact congr_arg Prod.snd dd
     · intro ⟨eb,cW⟩ hq
       simp only[bf,ax]at hq;refine ⟨![eb,cW],?_,by simp⟩
       rw[bf,bB];intro i;fin_cases i <;> simp[hq.1,hq.2]
     · intro q _
       rw[bc,← Finset.sum_product'];apply Finset.sum_nbij (fun a:Fin 2 → ℕ=>(a 0,a 1))
       · intro a ha
         simp only[bB,ax]at ha ⊢;exact ⟨ha 0,ha 1⟩
       · intro dX _ gr _ dd
         ext i
         fin_cases i
         · exact congr_arg Prod.fst dd
         · exact congr_arg Prod.snd dd
       · intro ⟨es,dX⟩ ha
         simp only[bf,ax]at ha;refine ⟨![es,dX],?_,by simp⟩
         rw[bf,bB];intro i;fin_cases i <;> simp[ha.1,ha.2]
       · intro a _
         simp[Fin.sum_univ_two,Fin.prod_univ_two]
   rw[r5];unfold df
   rw[Complex.ofReal_sum];apply ad rfl;intro eb hq₀;rw[Complex.ofReal_mul,Complex.ofReal_sum];conv_rhs=>
     arg 1
     rw[Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast]
   have Jp:1 < eb:=(aa.mp hq₀).2;have vN:0 < eb:=by omega
   have Aq:(eb:O) ≠ 0:=bT.mpr (by omega);have gj :
       ∑ cW ∈ cJ Q,∑ es ∈ cN eb,∑ dX ∈ cN cW,(if cH ((es:O)/(eb:O)+(dX:O)/(cW:O)) = 0 then
           (((eu eb/(eb.totient:O):O):ℂ)*de h ((es:O)/(eb:O))) *
           (((eu cW/(cW.totient:O):O):ℂ)*de h ((dX:O)/(cW:O)))
         else 0) =
       ∑ es ∈ cN eb,(1/((eb.totient:ℂ)^2))*(‖de h ((es:O)/(eb:O))‖ ^ 2:ℂ):=by
     rw[aW];apply ad rfl;intro es ha₀;have kb:es < eb:=(aa.mp ha₀).1 |> am.mp;have mh:bC es eb:=(aa.mp ha₀).2;have Ef:0 < es:=by
       by_contra h0
       have:es = 0:=by omega
       subst this;simp at mh;omega
     have jN:∀ cW ∈ cJ Q,∑ dX ∈ cN cW,(if cH ((es:O)/(eb:O)+(dX:O)/(cW:O)) = 0 then
             (((eu eb/(eb.totient:O):O):ℂ)*de h ((es:O)/(eb:O))) *
             (((eu cW/(cW.totient:O):O):ℂ)*de h ((dX:O)/(cW:O)))
           else 0) =
         if cW = eb then
           (1/((eb.totient:ℂ)^2))*(‖de h ((es:O)/(eb:O))‖ ^ 2:ℂ)
         else 0:=by
       intro cW sj;have F9:1 < cW:=(aa.mp sj).2;have qk:0 < cW:=by omega
       have rD:(cW:O) ≠ 0:=bT.mpr (by omega);have ml:∀ dX ∈ cN cW,cH ((es:O)/(eb:O)+(dX:O)/(cW:O)) = 0 ↔
             cW = eb ∧ dX = eb - es:=by
         intro dX ha₁;have pX:dX < cW:=(aa.mp ha₁).1 |> am.mp;have oG:bC dX cW:=(aa.mp ha₁).2;have Ee:0 < dX:=by
           by_contra h0
           have:dX = 0:=by omega
           subst this;simp at oG;omega
         rw[dK];constructor
         · rintro ⟨m,hm⟩
           have oP:((es*cW+dX*eb:ℕ):O) = (m:O)*((eb*cW:ℕ):O):=by
             push_cast;field_simp[Aq,rD]at hm;linarith only[hm]
           have ig:(0:O) < (m:O):=by
             have vK:(0:O) < ((es*cW+dX*eb:ℕ):O):=by positivity
             have nW:(0:O) < ((eb*cW:ℕ):O):=by positivity
             nlinarith only[oP,vK,nW]
           have z3:(m:O) < 2:=by
             have vK:((es*cW+dX*eb:ℕ):O) < 2*((eb*cW:ℕ):O):=by
               have op:es*cW+dX*eb < 2*(eb*cW):=by nlinarith only[kb,pX,vN,qk]
               exact_mod_cast op
             have nW:(0:O) < ((eb*cW:ℕ):O):=by positivity
             nlinarith only[oP,vK,nW]
           have L0:m = 1:=by
             have Va:(0:ℤ) < m:=by exact_mod_cast ig
             have Uy:m < 2:=by exact_mod_cast z3
             omega
           subst L0;have op:es*cW+dX*eb = eb*cW:=by
             simp only[Int.cast_one,cc]at oP;exact_mod_cast oP
           have Ct:eb ∣ cW:=by
             have hd:eb ∣ es*cW:=by
               refine ⟨cW - dX,?_⟩
               have:es*cW+dX*eb = eb*cW:=op;have eD:dX ≤ cW:=pX.le;zify [eD]at this ⊢;linarith only[this]
             exact mh.symm.dvd_of_dvd_mul_left hd
           have Cu:cW ∣ eb:=by
             have hd:cW ∣ dX*eb:=by
               refine ⟨eb - es,?_⟩
               have eD:es ≤ eb:=kb.le;zify [eD]at op ⊢;linarith only[op]
             exact oG.symm.dvd_of_dvd_mul_left hd
           have s3:cW = eb:=bX Cu Ct;refine ⟨s3,?_⟩;subst s3;have lm:(es+dX)*cW = cW*cW:=by linarith only[op]
           have dL:es+dX = cW:=Nat.eq_of_mul_eq_mul_right qk lm;omega
         · rintro ⟨rfl,rfl⟩
           refine ⟨1,?_⟩
           push_cast;have eD:es ≤ cW:=kb.le;rw[bQ eD];field_simp[rD];ring
       by_cases s3:cW = eb
       · subst s3
         rw[cx rfl];have p4:cW - es ∈ cN cW:=by
           simp only[cN,aa,am];refine ⟨by omega,?_⟩;exact (Nat.coprime_self_sub_left kb.le).mpr mh
         rw[Finset.sum_eq_single (cW - es)]
         · rw[cx ((ml (cW - es) p4).mpr ⟨rfl,rfl⟩)]
           have uB:((cW - es:ℕ):O)/(cW:O) = 1 - (es:O)/(cW:O):=by
             rw[bQ kb.le];field_simp[rD]
           rw[uB,pm];have zN:eu cW*eu cW = 1:=by
             unfold eu;rw[← cC];exact Even.neg_one_pow ⟨cW.primeFactors.card,rfl⟩
           have Je:de h ((es:O)/(cW:O))*starRingEnd ℂ (de h ((es:O)/(cW:O))) = (‖de h ((es:O)/(cW:O))‖ ^ 2:ℂ):=by
             rw[Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;rfl
           have w3:((eu cW/(cW.totient:O):O):ℂ)*((eu cW/(cW.totient:O):O):ℂ) = 1/((cW.totient:ℂ)^2):=by
             have uR:(eu cW/(cW.totient:O))*(eu cW/(cW.totient:O)) = 1/(cW.totient:O)^2:=by
               calc (eu cW/(cW.totient:O))*(eu cW/(cW.totient:O))
                   = (eu cW*eu cW)/(cW.totient:O)^2:=by ring
                 _ = 1/(cW.totient:O)^2:=by rw[zN]
             have hC:=congr_arg (fun r:O=>(r:ℂ)) uR
             simpa using hC
           calc (((eu cW/(cW.totient:O):O):ℂ)*de h ((es:O)/(cW:O))) *
               (((eu cW/(cW.totient:O):O):ℂ)*starRingEnd ℂ (de h ((es:O)/(cW:O))))
               = (((eu cW/(cW.totient:O):O):ℂ)*((eu cW/(cW.totient:O):O):ℂ))*(de h ((es:O)/(cW:O))*starRingEnd ℂ (de h ((es:O)/(cW:O)))):=by ring
             _ = (1/((cW.totient:ℂ)^2))*(‖de h ((es:O)/(cW:O))‖ ^ 2:ℂ):=by rw[w3,Je]
         · intro dX ha₁ ex
           rw[cw];intro gc;exact ex ((ml dX ha₁).mp gc).2
         · intro mI;exact absurd p4 mI
       · rw[cw s3]
         apply aI
         intro dX ha₁;rw[cw];intro gc;exact s3 ((ml dX ha₁).mp gc).1
     rw[ad rfl jN];simp[hq₀]
   rw[gj,aA];apply ad rfl;intro es _;rw[Complex.ofReal_pow]
private lemma mK (θ:O):c3 θ = OMA.c1.c3 θ:=by
 unfold c3 OMA.c1.c3;congr 1;push_cast;ring
private lemma jI (h:ℕ) (θ:O):de h θ = OMA.c1.de h θ:=by
 unfold de OMA.c1.de;exact ad rfl fun _ _=>mK _
private lemma mr (Q h:ℕ) :
 df Q h = OMA.c1.df Q h:=by
 unfold df OMA.c1.df
 refine ad rfl fun q _=>cg _ (ad rfl fun a _=>by rw[jI])
private lemma j7 (Q k h:ℕ) :
 dA Q k h = OMA.c1.dA Q k h:=by
 unfold dA OMA.c1.dA;refine ad rfl fun q _=>ad rfl fun a _=>
  ah rfl fun i _=>by rw[jI]
end fV
lemma eJ {Q k h:ℕ} (hQ:Squarefree Q) (hI:1 ≤ Q) :
 (k = 0 → dQ Q k h = 1) ∧
 (1 ≤ k → (dQ Q k h:ℂ) = dA Q k h) ∧
 (k = 2 → dQ Q k h = df Q h):=by
 obtain⟨h0,h1,h2⟩:=fV.eJ (h:=h) hQ hI;exact ⟨h0,fun hk=>(h1 hk).trans (fV.j7 Q k h),fun hk=>(h2 hk).trans (fV.mr Q h)⟩
namespace ie
private lemma dK (θ:O) :
 cH θ = 0 ↔ ∃ m:ℤ,θ = (m:O):=by
 constructor
 · intro h
   refine ⟨round θ,?_⟩
   simp only[cH,abs_eq_zero,sub_eq_zero]at h;exact h
 · rintro ⟨m,rfl⟩
   simp only[cH,round_intCast,sub_self,abs_zero]
private lemma ez {α:Type*} {s:Finset α} {f:α → ℕ} {p:ℕ}
 (hp:p.Prime) (h:p ∣ s.lcm f):∃ i ∈ s,p ∣ f i:=by
 induction s using Finset.induction_on with
 | empty=>
   simp only[lcm_empty]at h;exact absurd h hp.not_dvd_one
 | insert a s ha ih=>
   rw[lcm_insert]at h;have dU:p ∣ f a*s.lcm f:=h.trans (Nat.lcm_dvd_mul _ _);rcases hp.dvd_mul.mp dU with h1 | h2
   · exact ⟨a,ba a s,h1⟩
   · rcases ih h2 with ⟨i,hi,I0⟩
     exact ⟨i,a9 hi,I0⟩
private def e6 (p r' u v:ℕ):ℕ:=(r'*u+p*v) % (p*r')
private lemma oF {p r' u v:ℕ} (hp:1 ≤ p) (oT:1 ≤ r') :
 e6 p r' u v < p*r':=
 Nat.mod_lt _ (Nat.mul_pos hp oT)
private lemma oq {p r' u v:ℕ} (hp:1 ≤ p) (oT:1 ≤ r') :
 (e6 p r' u v:O)/((p*r':ℕ):O) = (u:O)/(p:O)+(v:O)/(r':O) -
   (((r'*u+p*v)/(p*r'):ℕ):O):=by
 have lB:(p:O) ≠ 0:=bT.mpr (by omega);have sY:(r':O) ≠ 0:=bT.mpr (by omega);have eX:e6 p r' u v+(p*r')*((r'*u+p*v)/(p*r')) = r'*u+p*v:=by
   simp only[e6];exact Nat.mod_add_div _ _
 have oS:(e6 p r' u v:O)+(p:O)*(r':O)*(((r'*u+p*v)/(p*r'):ℕ):O) = (r':O)*(u:O)+(p:O)*(v:O):=by exact_mod_cast eX
 rw[bO];field_simp[lB,sY];linarith only[oS]
private lemma iO {p r':ℕ} (dm:bC p r') :
 Set.InjOn (fun uv:ℕ × ℕ=>e6 p r' uv.1 uv.2)
  ((range p ×ˢ range r':Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
 intro ⟨e8,v₁⟩ h1 ⟨fm,v₂⟩ h2 dd;simp only[bf,ax,am]at h1 h2;have eX:r'*e8+p*v₁ ≡ r'*fm+p*v₂ [MOD p*r']:=by simpa only[Nat.ModEq,e6]using dd
 have zC:r'*e8+p*v₁ ≡ r'*fm+p*v₂ [MOD p]:=eX.of_dvd (ce p r');have yf:r'*e8 ≡ r'*fm [MOD p]:=by
  have t6:r'*e8+p*v₁ ≡ r'*e8 [MOD p]:=by simpa only[add_zero]using (Nat.ModEq.refl (r'*e8)).add (Nat.modEq_zero_iff_dvd.mpr (ce p v₁))
  have wE:r'*fm+p*v₂ ≡ r'*fm [MOD p]:=by simpa only[add_zero]using (Nat.ModEq.refl (r'*fm)).add (Nat.modEq_zero_iff_dvd.mpr (ce p v₂))
  exact t6.symm.trans (zC.trans wE)
 have ug:e8 ≡ fm [MOD p]:=Nat.ModEq.cancel_left_of_coprime dm yf;have hu:e8 = fm:=by
  rw[Nat.ModEq,bS h1.1,bS h2.1]at ug;exact ug
 have Dm:r'*e8+p*v₁ ≡ r'*fm+p*v₂ [MOD r']:=eX.of_dvd (cf r' p);have yt:p*v₁ ≡ p*v₂ [MOD r']:=by
  have t6:r'*e8+p*v₁ ≡ p*v₁ [MOD r']:=by simpa only[zero_add]using (Nat.modEq_zero_iff_dvd.mpr (ce r' e8)).add (Nat.ModEq.refl (p*v₁))
  have wE:r'*fm+p*v₂ ≡ p*v₂ [MOD r']:=by simpa only[zero_add]using (Nat.modEq_zero_iff_dvd.mpr (ce r' fm)).add (Nat.ModEq.refl (p*v₂))
  exact t6.symm.trans (Dm.trans wE)
 have po:v₁ ≡ v₂ [MOD r']:=Nat.ModEq.cancel_left_of_coprime dm.symm yt;have hv:v₁ = v₂:=by
  rw[Nat.ModEq,bS h1.2,bS h2.2]at po;exact po
 exact Prod.ext hu hv
private lemma pL {p r':ℕ} (hp:1 ≤ p) (oT:1 ≤ r') (dm:bC p r') :
 Set.BijOn (fun uv:ℕ × ℕ=>e6 p r' uv.1 uv.2)
  ((range p ×ˢ range r':Finset (ℕ × ℕ)):Set (ℕ × ℕ))
  ((range (p*r'):Finset ℕ):Set ℕ):=by
 have jj:Set.MapsTo (fun uv:ℕ × ℕ=>e6 p r' uv.1 uv.2)
  ((range p ×ˢ range r':Finset (ℕ × ℕ)):Set (ℕ × ℕ))
  ((range (p*r'):Finset ℕ):Set ℕ):=by
  intro ⟨u,v⟩ _;simp only[bf,am];exact oF hp oT
 have eE:=iO dm;have e1:(range (p*r')).card ≤ (range p ×ˢ range r').card:=by simp only[card_range,card_product,le_refl]
 have kH:Set.SurjOn (fun uv:ℕ × ℕ=>e6 p r' uv.1 uv.2)
  ((range p ×ˢ range r':Finset (ℕ × ℕ)):Set (ℕ × ℕ))
  ((range (p*r'):Finset ℕ):Set ℕ):=
  Finset.surjOn_of_injOn_of_card_le _ jj eE e1
 exact ⟨jj,eE,kH⟩
private lemma ew {p m:ℕ} (hm:1 ≤ m) (dm:bC p m) :
 Set.BijOn (fun x:ℕ=>(p*x) % m)
  ((range m:Finset ℕ):Set ℕ)
  ((range m:Finset ℕ):Set ℕ):=by
 have jj:Set.MapsTo (fun x:ℕ=>(p*x) % m)
  ((range m:Finset ℕ):Set ℕ)
  ((range m:Finset ℕ):Set ℕ):=by
  intro x _;simp only[bf,am];exact Nat.mod_lt _ hm
 have eE:Set.InjOn (fun x:ℕ=>(p*x) % m)
  ((range m:Finset ℕ):Set ℕ):=by
  intro x₁ hx₁ x₂ hx₂ dd;simp only[bf,am]at hx₁ hx₂;have eX:p*x₁ ≡ p*x₂ [MOD m]:=dd;have hx:=Nat.ModEq.cancel_left_of_coprime dm.symm eX;rw[Nat.ModEq,bS hx₁,bS hx₂]at hx;exact hx
 have kH:=Finset.surjOn_of_injOn_of_card_le _ jj eE le_rfl;exact ⟨jj,eE,kH⟩
private lemma ls {p:ℕ} (hp:1 ≤ p) (m:ℤ) {f g:ℕ → O}
 (hf:∀ u,0 ≤ f u) (hg:∀ u,0 ≤ g u) :
 ∑ u ∈ (range p ×ˢ range p).filter (fun u=>(p:ℤ) ∣ m+(u.1:ℤ)+(u.2:ℤ)),f u.1*g u.2 ≤
 bg (∑ u ∈ range p,f u^2)*bg (∑ u ∈ range p,g u^2):=by
 have H7:(0:ℤ) < (p:ℤ):=by omega
 let φ:ℕ → ℕ:=fun u=>((-(m+(u:ℤ))) % (p:ℤ)).toNat
 have nH:∀ u,φ u < p:=by
   intro u;have pV:0 ≤ (-(m+(u:ℤ))) % (p:ℤ):=Int.emod_nonneg _ H7.ne';have gA:(-(m+(u:ℤ))) % (p:ℤ) < (p:ℤ):=Int.emod_lt_of_pos _ H7;dsimp only[φ];omega
 have mw:∀ u ∈ range p,∀ v ∈ range p,((p:ℤ) ∣ m+(u:ℤ)+(v:ℤ)) ↔ v = φ u:=by
   intro u _ v hv;simp only[am]at hv;have pV:0 ≤ (-(m+(u:ℤ))) % (p:ℤ):=Int.emod_nonneg _ H7.ne';have po:(v:ℤ) % (p:ℤ) = (v:ℤ):=Int.emod_eq_of_lt (by omega) (by omega);constructor
   · intro dU
     rcases dU with ⟨q,hq⟩;have h1:(v:ℤ) = -(m+(u:ℤ))+(p:ℤ)*q:=by linarith only[hq]
     have h2:(v:ℤ) % (p:ℤ) = (-(m+(u:ℤ))) % (p:ℤ):=by rw[h1,Int.add_mul_emod_self_left]
     rw[po]at h2;dsimp only[φ];omega
   · intro hveq
     have Th:(v:ℤ) = (-(m+(u:ℤ))) % (p:ℤ):=by rw[hveq];dsimp only[φ];omega
     have h1:(m+((u:ℤ)+(-(m+(u:ℤ))) % (p:ℤ))) % (p:ℤ) = 0:=by rw[← add_assoc,Int.add_emod,Int.emod_emod,← Int.add_emod,add_neg_cancel,Int.zero_emod]
     rw[add_assoc,Th];exact Int.dvd_of_emod_eq_zero h1
 have mW:Set.InjOn φ ((range p:Finset ℕ):Set ℕ):=by
   intro e8 hu₁ fm hu₂ dd;simp only[bf,am]at hu₁ hu₂;have h1:(p:ℤ) ∣ m+(e8:ℤ)+(φ e8:ℤ):=(mw e8 (am.mpr hu₁) (φ e8) (am.mpr (nH e8))).mpr rfl;have h2:(p:ℤ) ∣ m+(fm:ℤ)+(φ e8:ℤ):=by
     rw[dd];exact (mw fm (am.mpr hu₂) (φ fm) (am.mpr (nH fm))).mpr rfl
   have jf:(p:ℤ) ∣ (e8:ℤ) - (fm:ℤ):=by
     have dr:=dvd_sub h1 h2;have Hf:(m+(e8:ℤ)+(φ e8:ℤ)) - (m+(fm:ℤ)+(φ e8:ℤ)) = (e8:ℤ) - (fm:ℤ):=by ring
     rwa[Hf]at dr
   rcases jf with ⟨q,hq⟩;have:q = 0:=by
     by_contra q9
     have z9:(e8:ℤ) < (p:ℤ):=by omega
     have Cy:(fm:ℤ) < (p:ℤ):=by omega
     rcases lt_or_gt_of_ne q9 with vH | fD
     · have eD:(p:ℤ)*q ≤ -(p:ℤ):=by nlinarith only[H7,vH]
       linarith only[hq,eD,Cy]
     · have wZ:(p:ℤ) ≤ (p:ℤ)*q:=by nlinarith only[H7,fD]
       linarith only[hq,wZ,z9]
   rw[this,mul_zero]at hq;omega
 have qe:Set.MapsTo φ ((range p:Finset ℕ):Set ℕ) ((range p:Finset ℕ):Set ℕ):=fun u _=>bf.mpr (am.mpr (nH u))
 have lj:Set.BijOn φ ((range p:Finset ℕ):Set ℕ) ((range p:Finset ℕ):Set ℕ):=⟨qe,mW,Finset.surjOn_of_injOn_of_card_le _ qe mW le_rfl⟩;have dL :
     ∑ u ∈ (range p ×ˢ range p).filter (fun u=>(p:ℤ) ∣ m+(u.1:ℤ)+(u.2:ℤ)),f u.1*g u.2 =
     ∑ u ∈ range p,f u*g (φ u):=by
   refine a7 (fun uv _=>uv.1) ?_ ?_ ?_ ?_
   · intro ⟨u,v⟩ rE
     simp only[aa,ax]at rE;exact rE.1.1
   · intro ⟨e8,v₁⟩ h1 ⟨fm,v₂⟩ h2 dd
     simp only[aa,ax]at h1 h2;have Gv:=(mw e8 h1.1.1 v₁ h1.1.2).mp h1.2;have Gx:=(mw fm h2.1.1 v₂ h2.1.2).mp h2.2;exact Prod.ext dd (by dsimp only at dd ⊢;rw[Gv,Gx,dd])
   · intro u hu
     refine ⟨(u,φ u),?_,rfl⟩
     simp only[aa,ax];exact ⟨⟨hu,am.mpr (nH u)⟩,(mw u hu (φ u) (am.mpr (nH u))).mpr rfl⟩
   · intro ⟨u,v⟩ rE
     simp only[aa,ax]at rE;have hv:=(mw u rE.1.1 v rE.1.2).mp rE.2;rw[hv]
 rw[dL];have Dy:=Finset.sum_mul_sq_le_sq_mul_sq (range p) f (fun u=>g (φ u))
 have pV:0 ≤ ∑ u ∈ range p,f u*g (φ u):=af (fun u _=>b7 (hf u) (hg (φ u)))
 have l5:∑ u ∈ range p,g (φ u)^2 = ∑ u ∈ range p,g u^2:=by
   refine a7 (fun u _=>φ u) ?_ ?_ ?_ (fun _ _=>rfl)
   · intro u hu;exact bf.mp (lj.mapsTo (bf.mpr hu))
   · intro e8 h1 fm h2 dd;exact lj.injOn (bf.mpr h1) (bf.mpr h2) dd
   · intro v hv
     rcases lj.surjOn (bf.mpr hv) with ⟨u,hu,dd⟩;exact ⟨u,bf.mp hu,dd⟩
 rw[l5]at Dy;have h1:=bu Dy;rw[bw pV,bv (af (fun _ _=>ca _))]at h1
 exact h1
private lemma f5 {p:ℕ} (f:ℕ → O) (hf:∀ u,0 ≤ f u) :
 ∑ u ∈ range p,f u ≤ bg (p:O)*bg (∑ u ∈ range p,f u^2):=by
 have Dy:=Finset.sum_mul_sq_le_sq_mul_sq (range p) (fun _=>(1:O)) f
 simp only[cc,one_pow,aG,card_range,b5,cz]at Dy;have pV:0 ≤ ∑ u ∈ range p,f u:=af (fun u _=>hf u)
 have h1:=bu Dy;rw[bw pV,bv (bG p)]at h1;exact h1
private lemma kY {k p:ℕ} (hp:1 ≤ p) (S:Finset (Fin k))
 (hS:2 ≤ S.card) (m:ℤ) (f:Fin k → ℕ → O) (hf:∀ i u,0 ≤ f i u) :
 ∑ u ∈ (bA (fun i:Fin k=>if i ∈ S then range p else range 1)).filter
  (fun u=>(p:ℤ) ∣ m + ∑ i ∈ S,(u i:ℤ)),
  ∏ i ∈ S,f i (u i) ≤
 bg (p:O)^(S.card - 2) * ∏ i ∈ S,bg (∑ u ∈ range p,f i u^2):=by
 induction S using Finset.induction_on generalizing m with
 | empty=>simp only[card_empty]at hS;omega
 | insert j S hj ih=>
   by_cases e1:S.card < 2
   ·
    have D7:S.card = 1:=by
     rw[card_insert_of_notMem hj]at hS;omega
    rcases Finset.card_eq_one.mp D7 with ⟨gN,rfl⟩;have wG:j ≠ gN:=by intro dd;subst dd;exact hj (mem_singleton_self j)
    have dL :
     ∑ u ∈ (bA (fun i:Fin k=>if i ∈ insert j ({gN}:Finset (Fin k)) then range p else range 1)).filter
      (fun u=>(p:ℤ) ∣ m + ∑ i ∈ insert j ({gN}:Finset (Fin k)),(u i:ℤ)),
      ∏ i ∈ insert j ({gN}:Finset (Fin k)),f i (u i) =
     ∑ uv ∈ (range p ×ˢ range p).filter (fun uv=>(p:ℤ) ∣ m+(uv.1:ℤ)+(uv.2:ℤ)),f j uv.1*f gN uv.2:=by
     refine a7 (fun u _=>(u j,u gN)) ?_ ?_ ?_ ?_
     · intro u hu
       simp only[aa,bB,ax]at hu ⊢;refine ⟨⟨?_,?_⟩,?_⟩
       · simpa only[ba,↓reduceIte]using hu.1 j
       · simpa only[a9 (mem_singleton_self gN),↓reduceIte]using hu.1 gN
       · have h2:=hu.2
         rw[aL hj,aM,← add_assoc]at h2;exact h2
     · intro e8 h1 fm h2 dd
       simp only[aa,bB]at h1 h2;simp only[Prod.mk.injEq]at dd;funext i;by_cases Eu:i = j
       · subst Eu;exact dd.1
       · by_cases tX:i = gN
         · subst tX;exact dd.2
         · have pa:i ∉ insert j ({gN}:Finset (Fin k)):=by
            simp only[ar,au,Eu,tX,or_self,not_false_eq_true]
           have Ei:e8 i ∈ range 1:=by simpa only[pa,↓reduceIte]using h1.1 i
           have La:fm i ∈ range 1:=by simpa only[pa,↓reduceIte]using h2.1 i
           simp only[am]at Ei La;omega
     · intro ⟨a,b⟩ go
       simp only[aa,ax]at go;let u:Fin k → ℕ:=fun i=>if i = j then a else if i = gN then b else 0
       refine ⟨u,?_,?_⟩
       · simp only[aa,bB]
         refine ⟨?_,?_⟩
         · intro i
           by_cases Eu:i = j
           · subst Eu;simpa only[u,ba,↓reduceIte]using go.1.1
           · by_cases tX:i = gN
             · rw[tX]
               simpa only[u,wG.symm,a9 (mem_singleton_self gN),↓reduceIte]
                using go.1.2
             · have pa:i ∉ insert j ({gN}:Finset (Fin k)):=by
                simp only[ar,au,Eu,tX,or_self,not_false_eq_true]
               simp only[u,Eu,tX,pa,↓reduceIte,am,Nat.zero_lt_one]
         · rw[aL hj,aM]
           have:u j = a:=by simp only[u,↓reduceIte]
           have:u gN = b:=by simp only[u,wG.symm,↓reduceIte]
           simpa only[‹u j = a›,‹u gN = b›,← add_assoc]using go.2
       · simp only[u,↓reduceIte,wG.symm]
     · intro u _
       rw[be hj,aN]
    rw[dL,card_insert_of_notMem hj,card_singleton];simp only[Nat.reduceAdd,tsub_self,pow_zero,cc,be hj,aN];exact ls hp m (hf j) (hf gN)
   ·
    have Ln:2 ≤ S.card:=by omega
    have dZ :
        ∑ u ∈ (bA (fun i:Fin k=>if i ∈ insert j S then range p else range 1)).filter
            (fun u=>(p:ℤ) ∣ m + ∑ i ∈ insert j S,(u i:ℤ)),
          ∏ i ∈ insert j S,f i (u i) =
        ∑ a ∈ range p,f j a * ∑ u ∈ (bA (fun i:Fin k=>if i ∈ S then range p else range 1)).filter
              (fun u=>(p:ℤ) ∣ (m+(a:ℤ)) + ∑ i ∈ S,(u i:ℤ)),
            ∏ i ∈ S,f i (u i):=by
      simp_rw [aA]
      rw[← Finset.sum_sigma (range p)
        (fun a=>(bA (fun i:Fin k=>if i ∈ S then range p else range 1)).filter
          (fun u=>(p:ℤ) ∣ (m+(a:ℤ)) + ∑ i ∈ S,(u i:ℤ)))
        (fun x=>f j x.1 * ∏ i ∈ S,f i (x.2 i))]
      refine a7 (fun u _=>⟨u j,Function.update u j 0⟩) ?_ ?_ ?_ ?_
      · intro u hu
        simp only[mem_sigma,aa,bB]at hu ⊢;refine ⟨by simpa only[ba,↓reduceIte]using hu.1 j,?_,?_⟩
        · intro i
          by_cases ok:i = j
          · subst ok
            simp only[Function.update_self,hj,↓reduceIte,am,Nat.zero_lt_one]
          · rw[Function.update_of_ne ok]
            have gS:(i ∈ insert j S) = (i ∈ S):=by simp only[ar,ok,false_or]
            simpa only[gS]using hu.1 i
        · have rB:∑ i ∈ S,((Function.update u j 0 i:ℕ):ℤ) = ∑ i ∈ S,(u i:ℤ):=ad rfl (fun i hi=>by
              have ok:i ≠ j:=fun dd=>hj (dd ▸ hi)
              rw[Function.update_of_ne ok])
          rw[rB,add_assoc];have h2:=hu.2;rw[aL hj]at h2;exact h2
      · intro e8 _ fm _ dd
        simp only[Sigma.mk.injEq,heq_eq_eq]at dd;funext i;by_cases ok:i = j
        · subst ok;exact dd.1
        · have:=congr_fun dd.2 i
          rwa[Function.update_of_ne ok,Function.update_of_ne ok]at this
      · intro ⟨a,u⟩ hau
        simp only[mem_sigma,aa,bB]at hau;refine ⟨Function.update u j a,?_,?_⟩
        · simp only[aa,bB]
          refine ⟨?_,?_⟩
          · intro i
            by_cases ok:i = j
            · subst ok
              simpa only[Function.update_self,ba,↓reduceIte]using hau.1
            · rw[Function.update_of_ne ok]
              have gS:(i ∈ insert j S) = (i ∈ S):=by simp only[ar,ok,false_or]
              simpa only[gS]using hau.2.1 i
          · rw[aL hj,Function.update_self]
            have rB:∑ i ∈ S,((Function.update u j a i:ℕ):ℤ) = ∑ i ∈ S,(u i:ℤ):=ad rfl (fun i hi=>by
                have ok:i ≠ j:=fun dd=>hj (dd ▸ hi)
                rw[Function.update_of_ne ok])
            rw[rB,← add_assoc];exact hau.2.2
        · have Li:u j = 0:=by
            have gS:u j ∈ range 1:=by simpa only[hj,↓reduceIte]using hau.2.1 j
            simp only[am]at gS;omega
          refine Sigma.ext (by simp only[Function.update_self]) (heq_of_eq ?_)
          funext i
          by_cases ok:i = j
          · subst ok;simp only[Function.update_self,Li]
          · dsimp only;rw[Function.update_of_ne ok,Function.update_of_ne ok]
      · intro u _
        rw[be hj];congr 1;refine ah rfl (fun i hi=>?_)
        have ok:i ≠ j:=fun dd=>hj (dd ▸ hi)
        dsimp only;rw[Function.update_of_ne ok]
    rw[dZ];have m2 :
        ∑ a ∈ range p,f j a * ∑ u ∈ (bA (fun i:Fin k=>if i ∈ S then range p else range 1)).filter
              (fun u=>(p:ℤ) ∣ (m+(a:ℤ)) + ∑ i ∈ S,(u i:ℤ)),
            ∏ i ∈ S,f i (u i) ≤
        ∑ a ∈ range p,f j a*(bg (p:O)^(S.card - 2) * ∏ i ∈ S,bg (∑ u ∈ range p,f i u^2)):=by
      refine ae (fun a _=>?_)
      exact b3 (ih Ln (m+(a:ℤ))) (hf j a)
    refine m2.trans ?_
    rw[← aB];have xX:0 ≤ bg (p:O)^(S.card - 2) * ∏ i ∈ S,bg (∑ u ∈ range p,f i u^2):=b7 (cF (bz _) _)
        (ag (fun _ _=>bz _))
    have Dy:=b4 (f5 (p:=p) (f j) (hf j)) xX;refine Dy.trans_eq ?_;rw[card_insert_of_notMem hj,be hj];have lO:S.card+1 - 2 = (S.card - 2)+1:=by omega
    rw[lO,cy];ring
private lemma g0 {α:Type*} {s:Finset α} {f:α → ℕ}
 (hf:∀ i ∈ s,1 ≤ f i):1 ≤ s.lcm f:=by
 induction s using Finset.induction_on with
 | empty=>simp only[lcm_empty,le_refl]
 | insert a s ha ih=>
   rw[lcm_insert];have jn:=hf a (ba a s);have Em:=ih (fun i hi=>hf i (a9 hi))
   exact bK (Nat.lcm_ne_zero (by omega) (by omega))
lemma dN {k:ℕ} (hk:2 ≤ k) (r:Fin k → ℕ)
 (hr:∀ i:Fin k,Squarefree (r i) ∧ 1 ≤ r i)
 (eW:∀ p:ℕ,p.Prime → p ∣ (univ.lcm r) → ∃ i j:Fin k,i ≠ j ∧ p ∣ r i ∧ p ∣ r j)
 (θ:O) (G:Fin k → ℕ → O) (hG:∀ i b,0 ≤ G i b) :
 ∑ b ∈ (bA (fun i:Fin k=>range (r i))).filter
  (fun b=>cH (θ + ∑ i:Fin k,(b i:O)/(r i:O)) = 0),
  ∏ i:Fin k,G i (b i) ≤
  (1/((univ.lcm r:ℕ):O)) * ∏ i:Fin k,bg ((r i:O) * ∑ b ∈ range (r i),G i b^2):=by
 have _:=hk;have sw:∀ R:ℕ,∀ (r:Fin k → ℕ),univ.lcm r = R → (∀ i:Fin k,Squarefree (r i) ∧ 1 ≤ r i) → (∀ p:ℕ,p.Prime → p ∣ (univ.lcm r) → ∃ i j:Fin k,i ≠ j ∧ p ∣ r i ∧ p ∣ r j) → ∀ (θ:O) (G:Fin k → ℕ → O),(∀ i b,0 ≤ G i b) → ∑ b ∈ (bA (fun i:Fin k=>range (r i))).filter
   (fun b=>cH (θ + ∑ i:Fin k,(b i:O)/(r i:O)) = 0),
   ∏ i:Fin k,G i (b i) ≤
   (1/((univ.lcm r:ℕ):O)) * ∏ i:Fin k,bg ((r i:O) * ∑ b ∈ range (r i),G i b^2):=by
  intro R;induction R using Nat.strong_induction_on with
  | h R ih=>
    intro r hR hr eW θ G hG;have Us:1 ≤ R:=by
     rw[← hR];exact g0 (fun i _=>(hr i).2)
    by_cases yH:R = 1
    ·
     have vt:∀ i:Fin k,r i = 1:=by
      intro i;have dU:r i ∣ 1:=by
       rw[← yH,← hR];exact ay (al i)
      exact Nat.dvd_one.mp dU
     have nW :
      (1/((univ.lcm r:ℕ):O)) * ∏ i:Fin k,bg ((r i:O) * ∑ b ∈ range (r i),G i b^2) =
      ∏ i:Fin k,G i 0:=by
      rw[hR,yH,bR,div_one,cc];refine ah rfl (fun i _=>?_)
      rw[vt i,bR,cc,range_one,aM,bw (hG i 0)]
     rw[nW];have dr :
      ∑ b ∈ (bA (fun i:Fin k=>range (r i))).filter
       (fun b=>cH (θ + ∑ i:Fin k,(b i:O)/(r i:O)) = 0),
       ∏ i:Fin k,G i (b i) ≤
      ∑ b ∈ bA (fun i:Fin k=>range (r i)),∏ i:Fin k,G i (b i):=
      ac (ak _ _)
       (fun b _ _=>ag (fun i _=>hG i (b i)))
     refine dr.trans_eq ?_
     have t2:bA (fun i:Fin k=>range (r i)) = {fun _=>0}:=by
      ext b
      simp only[bB,au,am,vt];constructor
      · intro hb;funext i;have:=hb i;omega
      · intro hb i;subst hb;simp only[Nat.zero_lt_one]
     rw[t2,aM]
    ·
     have Qr:1 < R:=by omega
     let p:ℕ:=R.minFac;have hp:p.Prime:=Nat.minFac_prime (by omega);have gP:1 ≤ p:=hp.one_lt.le;have tA:p ∣ R:=Nat.minFac_dvd R;let P:Finset (Fin k):=univ.filter (fun i=>p ∣ r i)
     let r':Fin k → ℕ:=fun i=>if p ∣ r i then r i/p else r i
     have Sr:2 ≤ P.card:=by
       rcases eW p hp (hR.symm ▸ tA) with ⟨uU,gN,ex,zb,yI⟩;have dr:({uU,gN}:Finset (Fin k)) ⊆ P:=by
         intro i hi;simp only[ar,au]at hi;simp only[P,aa,al,true_and];rcases hi with rfl | rfl <;> assumption
       have B3:({uU,gN}:Finset (Fin k)).card = 2:=by
         rw[card_insert_of_notMem (by simp only[au,ex,not_false_eq_true]),card_singleton]
       exact B3 ▸ aj dr
     have gF:∀ i:Fin k,i ∈ P → r i = p*r' i:=by
       intro i hi;simp only[P,aa,al,true_and]at hi;simp only[r',hi,↓reduceIte];exact (Nat.mul_div_cancel' hi).symm
     have fv:∀ i:Fin k,i ∉ P → r' i = r i:=by
       intro i hi;simp only[P,aa,al,true_and]at hi;simp only[r',hi,↓reduceIte]
     have fz:∀ i:Fin k,bC p (r' i):=by
       intro i;rw[hp.coprime_iff_not_dvd];by_cases hi:i ∈ P
       · intro tD
         have sa:p*p ∣ r i:=by
           rw[gF i hi];exact cn p tD
         exact hp.not_isUnit ((hr i).1 p sa)
       · rw[fv i hi]
         simpa only[P,aa,al,true_and]using hi
     have oT:∀ i:Fin k,Squarefree (r' i) ∧ 1 ≤ r' i:=by
       intro i;by_cases hi:i ∈ P
       · have en:=gF i hi
         refine ⟨(hr i).1.squarefree_of_dvd ⟨p,by rw[cb];exact en⟩,?_⟩
         have E8:=(hr i).2;rw[en]at E8;by_contra h0;have hz:r' i = 0:=by omega
         simp only[hz,mul_zero]at E8;omega
       · rw[fv i hi];exact hr i
     let R':ℕ:=univ.lcm r';have Nc:1 ≤ R':=g0 (fun i _=>(oT i).2)
     have oJ:R' ∣ R:=by
       rw[← hR];refine az (fun i _=>?_)
       have Sz:r' i ∣ r i:=by
         by_cases hi:i ∈ P
         · exact ⟨p,by rw[cb];exact gF i hi⟩
         · rw[fv i hi]
       exact Sz.trans (ay (al i))
     have kM:¬ (p ∣ R'):=by
       intro tD;rcases ez hp tD with ⟨i,_,I0⟩;exact (hp.coprime_iff_not_dvd.mp (fz i)) I0
     have ox:R = p*R':=by
       apply bX
       · rw[← hR]
         refine az (fun i _=>?_)
         by_cases hi:i ∈ P
         · rw[gF i hi]
           exact cn p (ay (al i))
         · rw[← fv i hi]
           exact (ay (al i)).trans (cf R' p)
       · exact (hp.coprime_iff_not_dvd.mpr kM).mul_dvd_of_dvd_of_dvd tA oJ
     have tM:R' < R:=by
       rw[ox];have:2 ≤ p:=hp.two_le;nlinarith only[this,Nc]
     have H5:∀ q:ℕ,q.Prime → q ∣ R' → ∃ i j:Fin k,i ≠ j ∧ q ∣ r' i ∧ q ∣ r' j:=by
       intro q hq hqR';have Sl:q ≠ p:=fun dd=>kM (dd ▸ hqR')
       have rQ:q ∣ univ.lcm r:=hR.symm ▸ (hqR'.trans oJ);rcases eW q hq rQ with ⟨i,j,ex,hi,hj⟩;have qN:∀ l:Fin k,q ∣ r l → q ∣ r' l:=by
         intro l hl;by_cases Qx:l ∈ P
         · rw[gF l Qx]at hl
           rcases hq.dvd_mul.mp hl with hq_p | hq_r'
           · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_p) Sl
           · exact hq_r'
         · rwa[fv l Qx]
       exact ⟨i,j,ex,qN i hi,qN j hj⟩
     let H:Fin k → ℕ → O:=fun i v=>if i ∈ P then bg (∑ u ∈ range p,G i (e6 p (r' i) u v)^2) else G i v
     have Iq:∀ i v,0 ≤ H i v:=by
       intro i v;by_cases hi:i ∈ P
       · simp only[H,hi,↓reduceIte];exact bz _
       · simp only[H,hi,↓reduceIte];exact hG i v
     let ir:(Fin k → ℕ) × (Fin k → ℕ) → (Fin k → ℕ):=fun vu i=>if i ∈ P then e6 p (r' i) (vu.2 i) (vu.1 i) else vu.1 i
     let i4:=bA (fun i:Fin k=>range (r' i))
     let m9:=bA (fun i:Fin k=>if i ∈ P then range p else range 1)
     let qz:=bA (fun i:Fin k=>range (r i))
     have l4:Set.BijOn ir ((i4 ×ˢ m9:Finset _):Set _) (qz:Set _):=by
       have jj:Set.MapsTo ir ((i4 ×ˢ m9:Finset _):Set _) (qz:Set _):=by
         intro ⟨v,u⟩ ze;simp only[bf,ax,i4,m9,qz,bB]at ze ⊢;intro i;by_cases hi:i ∈ P
         · simp only[ir,hi,↓reduceIte,gF i hi,am]
           exact oF gP (oT i).2
         · simp only[ir,hi,↓reduceIte,← fv i hi]
           exact ze.1 i
       have eE:Set.InjOn ir ((i4 ×ˢ m9:Finset _):Set _):=by
         intro ⟨v₁,e8⟩ h1 ⟨v₂,fm⟩ h2 dd;simp only[bf,ax,i4,m9,bB]at h1 h2;have Ey:v₁ = v₂:=by
           funext i
           have oY:=congr_fun dd i;by_cases hi:i ∈ P
           · simp only[ir,hi,↓reduceIte]at oY
             have Ly:e8 i ∈ range p:=by simpa only[hi,↓reduceIte]using h1.2 i
             have L9:fm i ∈ range p:=by simpa only[hi,↓reduceIte]using h2.2 i
             have tO:=iO (fz i)
               (show (e8 i,v₁ i) ∈ ((range p ×ˢ range (r' i):Finset _):Set _) from
                 bf.mpr (ax.mpr ⟨Ly,h1.1 i⟩))
               (show (fm i,v₂ i) ∈ ((range p ×ˢ range (r' i):Finset _):Set _) from
                 bf.mpr (ax.mpr ⟨L9,h2.1 i⟩))
               oY
             exact (Prod.mk.inj tO).2
           · simpa only[ir,hi,↓reduceIte]using oY
         have uh:e8 = fm:=by
           funext i
           have oY:=congr_fun dd i;by_cases hi:i ∈ P
           · simp only[ir,hi,↓reduceIte]at oY
             have Ly:e8 i ∈ range p:=by simpa only[hi,↓reduceIte]using h1.2 i
             have L9:fm i ∈ range p:=by simpa only[hi,↓reduceIte]using h2.2 i
             have tO:=iO (fz i)
               (show (e8 i,v₁ i) ∈ ((range p ×ˢ range (r' i):Finset _):Set _) from
                 bf.mpr (ax.mpr ⟨Ly,h1.1 i⟩))
               (show (fm i,v₂ i) ∈ ((range p ×ˢ range (r' i):Finset _):Set _) from
                 bf.mpr (ax.mpr ⟨L9,h2.1 i⟩))
               oY
             exact (Prod.mk.inj tO).1
           · have Ei:e8 i ∈ range 1:=by simpa only[hi,↓reduceIte]using h1.2 i
             have La:fm i ∈ range 1:=by simpa only[hi,↓reduceIte]using h2.2 i
             simp only[am]at Ei La;omega
         exact Prod.ext Ey uh
       have e1:qz.card ≤ (i4 ×ˢ m9).card:=by
         simp only[qz,i4,m9,card_product,Fintype.card_piFinset,← a6];refine le_of_eq (ah rfl (fun i _=>?_))
         by_cases hi:i ∈ P
         · simp only[hi,↓reduceIte,card_range,gF i hi,cb]
         · simp only[hi,↓reduceIte,card_range,fv i hi,cz]
       exact ⟨jj,eE,Finset.surjOn_of_injOn_of_card_le _ jj eE e1⟩
     have oy:∀ v u,cH (θ + ∑ i:Fin k,(ir (v,u) i:O)/(r i:O)) = 0 ↔
           cH ((p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O)) = 0 ∧∃ m:ℤ,(p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O) = (m:O) ∧(p:ℤ) ∣ m + ∑ i ∈ P,(u i:ℤ):=by
       intro v u;let K:ℤ:=∑ i ∈ P,(((r' i*u i+p*v i)/(p*r' i):ℕ):ℤ);have rb :
           ∑ i:Fin k,(ir (v,u) i:O)/(r i:O) = (∑ i:Fin k,(v i:O)/(r' i:O))+(∑ i ∈ P,(u i:O))/(p:O) - (K:O):=by
         have fZ:∀ i:Fin k,(ir (v,u) i:O)/(r i:O) = (v i:O)/(r' i:O)+(if i ∈ P then (u i:O)/(p:O) -
                   (((r' i*u i+p*v i)/(p*r' i):ℕ):O) else 0):=by
           intro i;by_cases hi:i ∈ P
           · simp only[ir,hi,↓reduceIte,gF i hi]
             rw[oq gP (oT i).2];ring
           · simp only[ir,hi,↓reduceIte,fv i hi,add_zero]
         simp_rw [fZ,aD,← bc,
           show univ.filter (fun i=>i ∈ P) = P by ext i;simp only[aa,al,true_and]]
         simp only[aE,← Finset.sum_div];have hK:(K:O) = ∑ i ∈ P,(((r' i*u i+p*v i)/(p*r' i):ℕ):O):=by simp only[K,Int.cast_sum,b0]
         rw[hK];ring
       have lB:(p:O) ≠ 0:=bT.mpr (by omega);have pQ :
           (p:O)*(θ + ∑ i:Fin k,(v i:O)/(r' i:O)) = (p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O):=by
         rw[mul_add,aA];congr 1;refine ad rfl (fun i _=>?_)
         rw[bO];ring
       rw[dK,dK,rb];constructor
       · rintro ⟨n,hn⟩
         let m:ℤ:=(p:ℤ)*(n+K) - ∑ i ∈ P,(u i:ℤ);have hm:(p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O) = (m:O):=by
           rw[← pQ];have h1:θ + ∑ i:Fin k,(v i:O)/(r' i:O) = ((n+K:ℤ):O) - (∑ i ∈ P,(u i:O))/(p:O):=by push_cast;linarith only[hn]
           rw[h1,mul_sub,mul_div_cancel₀ _ lB];simp only[m,Int.cast_sub,Int.cast_mul,b0,Int.cast_add,Int.cast_sum]
         refine ⟨⟨m,hm⟩,m,hm,?_⟩
         refine ⟨n+K,?_⟩
         simp only[m];ring
       · rintro ⟨_,m,hm,⟨q,hq⟩⟩
         refine ⟨q - K,?_⟩
         have h1:(p:O)*(θ + ∑ i:Fin k,(v i:O)/(r' i:O)) = (m:O):=by rw[pQ,hm]
         have rQ:(m:O) + ∑ i ∈ P,(u i:O) = (p:O)*(q:O):=by
           have:=congr_arg (fun z:ℤ=>(z:O)) hq
           simpa only[Int.cast_add,Int.cast_sum,b0,Int.cast_mul]using this
         have h2:(p:O)*(θ + (∑ i:Fin k,(v i:O)/(r' i:O)+(∑ i ∈ P,(u i:O))/(p:O) - (K:O))) = (p:O)*((q - K:ℤ):O):=by
           rw[show θ + (∑ i:Fin k,(v i:O)/(r' i:O)+(∑ i ∈ P,(u i:O))/(p:O) - (K:O)) = (θ + ∑ i:Fin k,(v i:O)/(r' i:O))+(∑ i ∈ P,(u i:O))/(p:O) - (K:O) by ring]
           rw[mul_sub,mul_add,mul_div_cancel₀ _ lB,h1,rQ];push_cast;ring
         exact mul_left_cancel₀ lB h2
     have yj :
         ∑ b ∈ qz.filter (fun b=>cH (θ + ∑ i:Fin k,(b i:O)/(r i:O)) = 0),∏ i:Fin k,G i (b i) =
         ∑ v ∈ i4.filter (fun v=>
             cH ((p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O)) = 0),
           (∏ i ∈ Pᶜ,G i (v i)) * ∑ u ∈ m9.filter (fun u=>
               (p:ℤ) ∣ round ((p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O)) + ∑ i ∈ P,(u i:ℤ)),
               ∏ i ∈ P,G i (e6 p (r' i) (u i) (v i)):=by
       have h1 :
           ∑ b ∈ qz.filter (fun b=>cH (θ + ∑ i:Fin k,(b i:O)/(r i:O)) = 0),∏ i:Fin k,G i (b i) =
           ∑ vu ∈ (i4 ×ˢ m9).filter (fun vu=>
               cH (θ + ∑ i:Fin k,(ir vu i:O)/(r i:O)) = 0),
             ∏ i:Fin k,G i (ir vu i):=by
         symm
         refine a7 (fun vu _=>ir vu) ?_ ?_ ?_ (fun _ _=>rfl)
         · intro vu ze
           simp only[aa]at ze ⊢;exact ⟨bf.mp (l4.mapsTo (bf.mpr ze.1)),ze.2⟩
         · intro vu₁ h1 vu₂ h2 dd
           simp only[aa]at h1 h2;exact l4.injOn (bf.mpr h1.1) (bf.mpr h2.1) dd
         · intro b hb
           simp only[aa]at hb;rcases l4.surjOn (bf.mpr hb.1) with ⟨vu,ze,dd⟩;exact ⟨vu,aa.mpr ⟨bf.mp ze,dd ▸ hb.2⟩,dd⟩
       rw[h1];have wo :
           (i4 ×ˢ m9).filter (fun vu=>cH (θ + ∑ i:Fin k,(ir vu i:O)/(r i:O)) = 0) =
           (i4.filter (fun v=>
             cH ((p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O)) = 0)).biUnion
             (fun v=>(m9.filter (fun u=>
               (p:ℤ) ∣ round ((p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O)) + ∑ i ∈ P,(u i:ℤ))).image (fun u=>(v,u))):=by
         ext ⟨v,u⟩
         simp only[aa,ax,aw,av,Prod.mk.injEq];constructor
         · rintro ⟨⟨hv,hu⟩,gc⟩
           rcases (oy v u).mp gc with ⟨Ac,m,hm,dU⟩;have pU:round ((p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O)) = m:=by rw[hm,round_intCast]
           exact ⟨v,⟨hv,Ac⟩,u,⟨hu,pU.symm ▸ dU⟩,rfl,rfl⟩
         · rintro ⟨v',⟨hv,Ac⟩,u',⟨hu,dU⟩,rfl,rfl⟩
           refine ⟨⟨hv,hu⟩,(oy v' u').mpr ⟨Ac,?_⟩⟩
           refine ⟨round ((p:O) * θ + ∑ i:Fin k,((p*v' i:ℕ):O)/(r' i:O)),?_,dU⟩
           simp only[cH,abs_eq_zero,sub_eq_zero]at Ac;exact Ac
       rw[wo,Finset.sum_biUnion]
       · refine ad rfl (fun v _=>?_)
         rw[aJ (fun _ _ _ _ h=>(Prod.mk.inj h).2),aA]
         refine ad rfl (fun u _=>?_)
         have gW:=(Finset.prod_mul_prod_compl P (fun i=>G i (ir (v,u) i))).symm
         rw[gW,cb];congr 1
         · refine ah rfl (fun i hi=>?_)
           simp only[mem_compl]at hi;simp only[ir,hi,↓reduceIte]
         · refine ah rfl (fun i hi=>?_)
           simp only[ir,hi,↓reduceIte]
       · intro v₁ _ v₂ _ ex
         change Disjoint _ _;rw[aX];intro ⟨a,b⟩ h1 h2;simp only[av,Prod.mk.injEq]at h1 h2;rcases h1 with ⟨_,_,jn,_⟩;rcases h2 with ⟨_,_,pD,_⟩;exact ex (jn.trans pD.symm)
     have h7 :
         ∑ b ∈ qz.filter (fun b=>cH (θ + ∑ i:Fin k,(b i:O)/(r i:O)) = 0),∏ i:Fin k,G i (b i) ≤
         bg (p:O)^(P.card - 2) * ∑ v ∈ i4.filter (fun v=>
               cH ((p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O)) = 0),
             ∏ i:Fin k,H i (v i):=by
       rw[yj,aA];refine ae (fun v _=>?_)
       have gj:=kY gP P Sr
         (round ((p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O)))
         (fun i u=>G i (e6 p (r' i) u (v i)))
         (fun i u=>hG i _)
       have Ic:0 ≤ ∏ i ∈ Pᶜ,G i (v i):=ag (fun i _=>hG i (v i))
       have eD:=b3 gj Ic;refine eD.trans_eq ?_;have A5 :
           (∏ i ∈ P,H i (v i))*(∏ i ∈ Pᶜ,H i (v i)) = ∏ i:Fin k,H i (v i):=
         Finset.prod_mul_prod_compl P (fun i=>H i (v i))
       have h1:∏ i ∈ P,H i (v i) = ∏ i ∈ P,bg (∑ u ∈ range p,G i (e6 p (r' i) u (v i))^2):=ah rfl (fun i hi=>by simp only[H,hi,↓reduceIte])
       have h2:∏ i ∈ Pᶜ,H i (v i) = ∏ i ∈ Pᶜ,G i (v i):=ah rfl (fun i hi=>by
           simp only[mem_compl]at hi;simp only[H,hi,↓reduceIte])
       rw[← A5,h1,h2];ring
     let y4:Fin k → ℕ → ℕ:=fun i x=>(p*x) % r' i
     let vr:Fin k → ℕ → ℕ:=fun i=>Function.invFunOn (y4 i) (range (r' i))
     let G':Fin k → ℕ → O:=fun i w=>H i (vr i w)
     have zV:∀ i w,0 ≤ G' i w:=fun i w=>Iq i _
     have sA:∀ i v,v ∈ range (r' i) → vr i (y4 i v) = v:=by
       intro i v hv;have jB:=ew (oT i).2 (fz i);exact jB.injOn.leftInvOn_invFunOn (bf.mpr hv)
     have tx :
         ∑ v ∈ i4.filter (fun v=>
             cH ((p:O) * θ + ∑ i:Fin k,((p*v i:ℕ):O)/(r' i:O)) = 0),
           ∏ i:Fin k,H i (v i) =
         ∑ w ∈ i4.filter (fun w=>
             cH ((p:O) * θ + ∑ i:Fin k,(w i:O)/(r' i:O)) = 0),
           ∏ i:Fin k,G' i (w i):=by
       refine a7 (fun v _ i=>y4 i (v i)) ?_ ?_ ?_ ?_
       · intro v hv
         simp only[aa,i4,bB]at hv ⊢;refine ⟨fun i=>bf.mp ((ew (oT i).2 (fz i)).mapsTo (bf.mpr (hv.1 i))),?_⟩
         rw[dK]at hv ⊢;rcases hv.2 with ⟨m,hm⟩;let Q:ℤ:=∑ i:Fin k,((p*v i/r' i:ℕ):ℤ);refine ⟨m - Q,?_⟩;have ij:∀ i:Fin k,((p*v i:ℕ):O)/(r' i:O) = (y4 i (v i):O)/(r' i:O)+((p*v i/r' i:ℕ):O):=by
           intro i;have sY:(r' i:O) ≠ 0:=bT.mpr (by have:=(oT i).2;omega);have eX:(p*v i) % r' i+r' i*(p*v i/r' i) = p*v i:=Nat.mod_add_div _ _;have oS:(y4 i (v i):O)+(r' i:O)*((p*v i/r' i:ℕ):O) = ((p*v i:ℕ):O):=by exact_mod_cast eX
           field_simp[sY];linarith only[oS]
         simp_rw [ij,aD]at hm
         have hQ:(Q:O) = ∑ i:Fin k,((p*v i/r' i:ℕ):O):=by simp only[Q,Int.cast_sum,b0]
         push_cast;linarith only[hm,hQ]
       · intro v₁ h1 v₂ h2 dd
         simp only[aa,i4,bB]at h1 h2;funext i;exact (ew (oT i).2 (fz i)).injOn
           (bf.mpr (h1.1 i)) (bf.mpr (h2.1 i)) (congr_fun dd i)
       · intro w hw
         simp only[aa,i4,bB]at hw;let v:Fin k → ℕ:=fun i=>vr i (w i)
         have zY:∀ i,v i ∈ range (r' i):=by
           intro i;have jB:=ew (oT i).2 (fz i);have kH:=jB.surjOn (bf.mpr (hw.1 i));exact bf.mp (Function.invFunOn_mem kH)
         have Gj:∀ i,y4 i (v i) = w i:=by
           intro i;have jB:=ew (oT i).2 (fz i);have kH:=jB.surjOn (bf.mpr (hw.1 i));exact Function.invFunOn_eq kH
         refine ⟨v,?_,funext Gj⟩
         simp only[aa,i4,bB];refine ⟨zY,?_⟩;rw[dK]at hw ⊢;rcases hw.2 with ⟨m,hm⟩;let Q:ℤ:=∑ i:Fin k,((p*v i/r' i:ℕ):ℤ);refine ⟨m+Q,?_⟩;have ij:∀ i:Fin k,((p*v i:ℕ):O)/(r' i:O) = (w i:O)/(r' i:O)+((p*v i/r' i:ℕ):O):=by
           intro i;have sY:(r' i:O) ≠ 0:=bT.mpr (by have:=(oT i).2;omega);have eX:(p*v i) % r' i+r' i*(p*v i/r' i) = p*v i:=Nat.mod_add_div _ _;have oS:(y4 i (v i):O)+(r' i:O)*((p*v i/r' i:ℕ):O) = ((p*v i:ℕ):O):=by exact_mod_cast eX
           rw[Gj i]at oS;field_simp[sY];linarith only[oS]
         simp_rw [ij,aD]
         have hQ:(Q:O) = ∑ i:Fin k,((p*v i/r' i:ℕ):O):=by simp only[Q,Int.cast_sum,b0]
         push_cast;linarith only[hm,hQ]
       · intro v hv
         simp only[aa,i4,bB]at hv;refine ah rfl (fun i _=>?_)
         simp only[G',sA i (v i) (hv.1 i)]
     have B9:∀ i:Fin k,∑ w ∈ range (r' i),G' i w^2 = ∑ b ∈ range (r i),G i b^2:=by
       intro i;have h1:∑ w ∈ range (r' i),G' i w^2 = ∑ v ∈ range (r' i),H i v^2:=by
         symm
         refine a7 (fun v _=>y4 i v) ?_ ?_ ?_ ?_
         · intro v hv
           exact bf.mp ((ew (oT i).2 (fz i)).mapsTo (bf.mpr hv))
         · intro v₁ h1 v₂ h2 dd
           exact (ew (oT i).2 (fz i)).injOn
             (bf.mpr h1) (bf.mpr h2) dd
         · intro w hw
           rcases (ew (oT i).2 (fz i)).surjOn (bf.mpr hw) with ⟨v,hv,dd⟩;exact ⟨v,bf.mp hv,dd⟩
         · intro v hv
           simp only[G',sA i v hv]
       rw[h1];by_cases hi:i ∈ P
       · simp only[H,hi,↓reduceIte]
         have sa:∀ v,bg (∑ u ∈ range p,G i (e6 p (r' i) u v)^2)^2 = ∑ u ∈ range p,G i (e6 p (r' i) u v)^2:=fun v=>Real.sq_sqrt (af (fun _ _=>ca _))
         simp_rw [sa]
         rw[aW,← Finset.sum_product'];have jB:=pL gP (oT i).2 (fz i);refine a7 (fun uv _=>e6 p (r' i) uv.1 uv.2) ?_ ?_ ?_ (fun _ _=>rfl)
         · intro uv rE
           have:=bf.mp (jB.mapsTo (bf.mpr rE));rwa[← gF i hi]at this
         · intro uv₁ h1 uv₂ h2 dd
           exact jB.injOn (bf.mpr h1) (bf.mpr h2) dd
         · intro b hb
           rw[gF i hi]at hb;rcases jB.surjOn (bf.mpr hb) with ⟨uv,rE,dd⟩;exact ⟨uv,bf.mp rE,dd⟩
       · simp only[H,hi,↓reduceIte,fv i hi]
     have T5:=ih R' tM r' rfl oT H5 ((p:O) * θ) G' zV;rw[tx]at h7;refine h7.trans ((b3 T5
       (cF (bz _) _)).trans_eq ?_)
     simp_rw [B9]
     have nN :
         ∏ i:Fin k,bg ((r i:O) * ∑ b ∈ range (r i),G i b^2) = bg (p:O)^P.card * ∏ i:Fin k,bg ((r' i:O) * ∑ b ∈ range (r i),G i b^2):=by
       have fZ:∀ i:Fin k,bg ((r i:O) * ∑ b ∈ range (r i),G i b^2) = (if i ∈ P then bg (p:O) else 1)*bg ((r' i:O) * ∑ b ∈ range (r i),G i b^2):=by
         intro i;by_cases hi:i ∈ P
         · simp only[hi,↓reduceIte,gF i hi,bO,cv]
           rw[bv (bG p)]
         · simp only[hi,↓reduceIte,cc,fv i hi]
       simp_rw [fZ,a6,Finset.prod_ite,Finset.prod_const_one,cz,aP]
       have ns:univ.filter (fun i=>i ∈ P) = P:=by ext i;simp only[aa,al,true_and]
       rw[ns]
     rw[hR,ox,show univ.lcm r' = R' from rfl,nN,bO];have Jg:(p:O) ≠ 0:=bT.mpr (by omega);have Dw:(R':O) ≠ 0:=bT.mpr (by omega);have iH:bg (p:O)^P.card = bg (p:O)^(P.card - 2)*(p:O):=by
       have dZ:P.card = (P.card - 2)+2:=by omega
       conv_lhs=>rw[dZ]
       rw[cC,Real.sq_sqrt (bG p)]
     rw[iH];field_simp[Jg,Dw]
 exact sw (univ.lcm r) r rfl hr eW θ G hG
private lemma em {α:Type*} {s:Finset α} {f:α → ℕ} {p:ℕ}
 (hp:p.Prime) (h:p ∣ ∏ x ∈ s,f x):∃ x ∈ s,p ∣ f x:=by
 induction s using Finset.induction_on with
 | empty=>
   simp only[prod_empty]at h;exact absurd h hp.not_dvd_one
 | insert a s ha ih=>
   rw[be ha]at h;rcases hp.dvd_mul.mp h with h1 | h2
   · exact ⟨a,ba a s,h1⟩
   · rcases ih h2 with ⟨x,hx,Er⟩
     exact ⟨x,a9 hx,Er⟩
private lemma eo {f:ℕ → O} {n:ℕ}
 (hn:Squarefree n) (qu:f 1 = 1)
 (uw:∀ a b,1 ≤ a → 1 ≤ b → bC a b → f (a*b) = f a*f b) :
 ∑ d ∈ n.divisors,f d = ∏ p ∈ n.primeFactors,(1+f p):=by
 have Eb:n ≠ 0:=hn.ne_zero;have yv:∀ s:Finset ℕ,(∀ p ∈ s,p.Prime) → f (∏ p ∈ s,p) = ∏ p ∈ s,f p:=by
  intro s;induction s using Finset.induction_on with
  | empty=>intro _;simp only[prod_empty,qu]
  | insert a s ha ih=>
    intro hs;have pv:a.Prime:=hs a (ba a s);have rV:∀ p ∈ s,p.Prime:=fun p hp=>hs p (a9 hp)
    rw[be ha,be ha];have dm:bC a (∏ p ∈ s,p):=pv.coprime_iff_not_dvd.mpr (fun dU=>by
      rcases em pv dU with ⟨q,hq,Ji⟩;have dd:=(Nat.prime_dvd_prime_iff_eq pv (rV q hq)).mp Ji;exact ha (dd ▸ hq))
    have rq:1 ≤ ∏ p ∈ s,p:=bK (Finset.prod_ne_zero_iff.mpr (fun p hp=>(rV p hp).ne_zero))
    rw[uw a (∏ p ∈ s,p) pv.one_lt.le rq dm,ih rV]
 rw[Finset.prod_one_add];rw[show ∑ x ∈ n.primeFactors.powerset,∏ p ∈ x,f p = ∑ x ∈ n.primeFactors.powerset,f (∏ p ∈ x,p) from
  ad rfl (fun s hs=>(yv s (fun p hp=>bF (bb.mp hs hp))).symm)]
 symm
 refine a7 (fun s _=>∏ p ∈ s,p) ?_ ?_ ?_ (fun _ _=>rfl)
 · intro s hs
   have dr:s ⊆ n.primeFactors:=bb.mp hs;rw[bD];refine ⟨?_,Eb⟩;calc
    ∏ p ∈ s,p ∣ ∏ p ∈ n.primeFactors,p:=Finset.prod_dvd_prod_of_subset s n.primeFactors id dr
    _ = n:=bH hn
 · intro s₁ h1 s₂ h2 dd
   have p5:∀ p ∈ s₁,p.Prime:=fun p hp=>bF (bb.mp h1 hp)
   have qd:∀ p ∈ s₂,p.Prime:=fun p hp=>bF (bb.mp h2 hp)
   have gP:(∏ p ∈ s₁,p).primeFactors = s₁:=by
    ext q
    simp only[bL];constructor
    · rintro ⟨hq,dU,_⟩
      rcases em hq dU with ⟨r,hr,Ng⟩;rwa[(Nat.prime_dvd_prime_iff_eq hq (p5 r hr)).mp Ng]
    · intro hq
      exact ⟨p5 q hq,a8 _ hq,Finset.prod_ne_zero_iff.mpr (fun p hp=>(p5 p hp).ne_zero)⟩
   have fA:(∏ p ∈ s₂,p).primeFactors = s₂:=by
    ext q
    simp only[bL];constructor
    · rintro ⟨hq,dU,_⟩
      rcases em hq dU with ⟨r,hr,Ng⟩;rwa[(Nat.prime_dvd_prime_iff_eq hq (qd r hr)).mp Ng]
    · intro hq
      exact ⟨qd q hq,a8 _ hq,Finset.prod_ne_zero_iff.mpr (fun p hp=>(qd p hp).ne_zero)⟩
   rw[← gP,← fA,dd]
 · intro d hd
   rw[bD]at hd;have Ap:Squarefree d:=hn.squarefree_of_dvd hd.1;refine ⟨d.primeFactors,bb.mpr (Nat.primeFactors_mono hd.1 Eb),bH Ap⟩
lemma dW {Q k:ℕ} (hQ:Squarefree Q) (hI:1 ≤ Q) (hk:1 ≤ k) :
 ∑ q ∈ bA (fun _:Fin k=>cJ Q),(1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,((q i:O)/((q i).totient:O)) ≤ (cI Q)^(3^k):=by
 have _:=hk;have qT:Q ≠ 0:=by omega
 have iV:∀ n:ℕ,0 ≤ cI n:=fun n=>co (bG _) (bG _)
 have lv:∀ a b,1 ≤ a → 1 ≤ b → bC a b → cI (a*b) = cI a*cI b:=by
   intro a b _ _ dm;simp only[cI,bO,bV dm];ring
 have qP:cI 1 = 1:=by simp only[cI,bR,Nat.totient_one,div_one]
 let yQ:=bA (fun _:Fin k=>cJ Q)
 have h7 :
     ∑ q ∈ yQ,(1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,cI (q i) ≤
     ∑ d ∈ Q.divisors,(1/(d:O))*(∑ r ∈ d.divisors,cI r)^k:=by
   have jj:∀ q ∈ yQ,univ.lcm q ∈ Q.divisors:=by
     intro q hq;rw[bD];refine ⟨az (fun i _=>?_),qT⟩
     simp only[yQ,bB,cJ,aa,bD]at hq;exact (hq i).1.1
   rw[← aC jj];refine ae (fun d hd=>?_)
   have sg:d ≠ 0:=(bD.mp hd).1 |> fun h=>by
     intro sg;rw[sg,zero_dvd_iff]at h;exact qT h
   have dr:yQ.filter (fun q=>univ.lcm q = d) ⊆
       bA (fun _:Fin k=>d.divisors):=by
     intro q hq;simp only[aa,bB,bD]at hq ⊢;intro i;refine ⟨?_,sg⟩;rw[← hq.2];exact ay (al i)
   have eD :
       ∑ q ∈ yQ.filter (fun q=>univ.lcm q = d),(1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,cI (q i) ≤
       ∑ q ∈ bA (fun _:Fin k=>d.divisors),(1/(d:O)) * ∏ i:Fin k,cI (q i):=by
     have j4 :
         ∑ q ∈ yQ.filter (fun q=>univ.lcm q = d),(1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,cI (q i) =
         ∑ q ∈ yQ.filter (fun q=>univ.lcm q = d),(1/(d:O)) * ∏ i:Fin k,cI (q i):=
       ad rfl (fun q hq=>by rw[(aa.mp hq).2])
     rw[j4];exact ac dr
       (fun q _ _=>b7 (co b9 (bG _))
         (ag (fun i _=>iV _)))
   refine eD.trans_eq ?_
   rw[← aA];congr 1;rw[show (∑ r ∈ d.divisors,cI r)^k = ∏ _i:Fin k,∑ r ∈ d.divisors,cI r by
     simp only[aP,card_univ,Fintype.card_fin]]
   rw[Finset.prod_sum];refine a7 (fun q _=>fun i _=>q i) ?_ ?_ ?_ ?_
   · intro q hq
     rw[Finset.mem_pi];simp only[bB]at hq;exact fun i _=>hq i
   · intro cW _ dx _ dd
     funext i
     exact congr_fun (congr_fun dd i) (al i)
   · intro f hf
     refine ⟨fun i=>f i (al i),?_,?_⟩
     · rw[Finset.mem_pi]at hf
       simp only[bB];exact fun i=>hf i (al i)
     · funext i _;rfl
   · intro q _
     exact (Finset.prod_attach univ (fun i=>cI (q i))).symm
 let g:ℕ → O:=fun d=>(1/(d:O))*(∏ p ∈ d.primeFactors,(1+cI p))^k
 have gj:∀ d ∈ Q.divisors,(1/(d:O))*(∑ r ∈ d.divisors,cI r)^k = g d:=by
   intro d hd;have Ap:Squarefree d:=hQ.squarefree_of_dvd (bD.mp hd).1;rw[eo Ap qP lv]
 have l5:∑ d ∈ Q.divisors,g d = ∏ p ∈ Q.primeFactors,(1+g p):=by
   refine eo hQ ?_ ?_
   · simp only[g,bR,div_one,Nat.primeFactors_one,prod_empty,one_pow,cz]
   · intro a b ha hb dm
     have pb:a ≠ 0:=by omega
     have oN:b ≠ 0:=by omega
     have fs:Disjoint a.primeFactors b.primeFactors:=by
       rw[aX];intro p ro vf;have hp:p.Prime:=bF ro;exact hp.not_dvd_one (dm.gcd_eq_one ▸ bY
         (Nat.dvd_of_mem_primeFactors ro) (Nat.dvd_of_mem_primeFactors vf))
     simp only[g,bO,Nat.primeFactors_mul pb oN,aO fs,cB];ring
 have oZ:∀ p ∈ Q.primeFactors,1+g p ≤ (cI p)^(3^k):=by
   intro p dR;have hp:p.Prime:=bF dR;have fA:(2:O) ≤ (p:O):=by exact_mod_cast hp.two_le
   have fx:(0:O) < (p:O) - 1:=by linarith only[fA]
   have iU:(0:O) < (p:O):=by linarith only[fA]
   have iZ:((p.totient:ℕ):O) = (p:O) - 1:=by rw[Nat.totient_prime hp,bQ hp.one_lt.le,bR]
   have t3:cI p = (p:O)/((p:O) - 1):=by simp only[cI,iZ]
   have Sn:g p = (1/(p:O))*(1+cI p)^k:=by simp only[g,hp.primeFactors,aN]
   have uo:1+cI p ≤ 3:=by
     rw[t3];have h1:(p:O)/((p:O) - 1) ≤ 2:=by
       rw[div_le_iff₀ fx];linarith only[fA]
     linarith only[h1]
   have xG:(1+cI p)^k ≤ ((3^k:ℕ):O):=by
     have pV:0 ≤ 1+cI p:=cD b9 (iV p);exact_mod_cast pow_le_pow_left₀ pV uo k
   have xt:(1/(p:O))*(1+cI p)^k ≤ ((3^k:ℕ):O)/((p:O) - 1):=by
     calc
       (1/(p:O))*(1+cI p)^k
           ≤ (1/(p:O))*((3^k:ℕ):O):=b3 xG (co b9 iU.le)
       _ = ((3^k:ℕ):O)/(p:O):=by ring
       _ ≤ ((3^k:ℕ):O)/((p:O) - 1):=cj (bG _) fx (by linarith only[])
   have zd:=one_add_mul_le_pow (by linarith only[co b9 fx.le] :
     (-2:O) ≤ 1/((p:O) - 1)) (3^k)
   have xp:1+1/((p:O) - 1) = cI p:=by
     rw[t3];field_simp[fx.ne'];ring
   rw[xp]at zd;calc
     1+g p = 1+(1/(p:O))*(1+cI p)^k:=by rw[Sn]
     _ ≤ 1+((3^k:ℕ):O)/((p:O) - 1):=by linarith only[xt]
     _ = 1+((3^k:ℕ):O)*(1/((p:O) - 1)):=by ring
     _ ≤ (cI p)^(3^k):=zd
 have tm:∏ p ∈ Q.primeFactors,cI p = cI Q:=by
   have sV:∀ s:Finset ℕ,(∀ p ∈ s,p.Prime) → cI (∏ p ∈ s,p) = ∏ p ∈ s,cI p:=by
     intro s;induction s using Finset.induction_on with
     | empty=>intro _;simp only[prod_empty,qP]
     | insert a s ha ih=>
       intro hs;have pv:a.Prime:=hs a (ba a s);have rV:∀ p ∈ s,p.Prime:=fun p hp=>hs p (a9 hp)
       rw[be ha,be ha];have dm:bC a (∏ p ∈ s,p):=pv.coprime_iff_not_dvd.mpr (fun dU=>by
           rcases em pv dU with ⟨q,hq,Ji⟩;exact ha ((Nat.prime_dvd_prime_iff_eq pv (rV q hq)).mp Ji ▸ hq))
       have rq:1 ≤ ∏ p ∈ s,p:=bK (Finset.prod_ne_zero_iff.mpr (fun p hp=>(rV p hp).ne_zero))
       rw[lv a (∏ p ∈ s,p) pv.one_lt.le rq dm,ih rV]
   rw[← sV Q.primeFactors (fun p hp=>bF hp),bH hQ]
 calc
   ∑ q ∈ bA (fun _:Fin k=>cJ Q),(1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,((q i:O)/((q i).totient:O))
       = ∑ q ∈ yQ,(1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,cI (q i):=rfl
   _ ≤ ∑ d ∈ Q.divisors,(1/(d:O))*(∑ r ∈ d.divisors,cI r)^k:=h7
   _ = ∑ d ∈ Q.divisors,g d:=ad rfl gj
   _ = ∏ p ∈ Q.primeFactors,(1+g p):=l5
   _ ≤ ∏ p ∈ Q.primeFactors,(cI p)^(3^k):=aQ (fun p _=>cD b9
         (b7 (co b9 (bG _))
           (cF (ag (fun _ _=>cD b9 (iV _))) _)))
         oZ
   _ = (∏ p ∈ Q.primeFactors,cI p)^(3^k):=by rw[Finset.prod_pow]
   _ = (cI Q)^(3^k):=by rw[tm]
end ie
lemma dN {k:ℕ} (hk:2 ≤ k) (r:Fin k → ℕ)
 (hr:∀ i:Fin k,Squarefree (r i) ∧ 1 ≤ r i)
 (eW:∀ p:ℕ,p.Prime → p ∣ (univ.lcm r) → ∃ i j:Fin k,i ≠ j ∧ p ∣ r i ∧ p ∣ r j)
 (θ:O) (G:Fin k → ℕ → O) (hG:∀ i b,0 ≤ G i b) :
 ∑ b ∈ (bA (fun i:Fin k=>range (r i))).filter
  (fun b=>cH (θ + ∑ i:Fin k,(b i:O)/(r i:O)) = 0),
  ∏ i:Fin k,G i (b i) ≤
  (1/((univ.lcm r:ℕ):O)) * ∏ i:Fin k,bg ((r i:O) * ∑ b ∈ range (r i),G i b^2):=
 ie.dN hk r hr eW θ G hG
lemma dW {Q k:ℕ} (hQ:Squarefree Q) (hI:1 ≤ Q) (hk:1 ≤ k) :
 ∑ q ∈ bA (fun _:Fin k=>cJ Q),(1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,((q i:O)/((q i).totient:O)) ≤ (cI Q)^(3^k):=
 ie.dW hQ hI hk
namespace jY
private def cX (h:ℕ) (θ:O):O:=if cH θ = 0 then (h:O) else min (h:O) (1/cH θ)
private lemma dJ (h:ℕ) (θ:O):cX h θ = OMA.c1.cX h θ:=OMA.c1.dJ h θ
private lemma dT {q h:ℕ} (hq:2 ≤ q) (hh:1 ≤ h) :
 ∑ a ∈ Ico 1 q,cX h ((a:O)/(q:O))^2 ≤ 8*(q:O)*min (q:O) (h:O):=by
 simpa only[dJ]using OMA.c1.dT hq hh
private lemma dc (h:ℕ) (θ:O):0 ≤ cX h θ:=by
 unfold cX cH;split_ifs with hz
 · positivity
 · have fD:0 < |θ - (round θ:O)|:=lt_of_le_of_ne (cE _) (Ne.symm hz)
   exact le_min (bG h) (by positivity)
private lemma jV {q a:ℕ} (jn:1 ≤ a) (ss:a < q) :
 cH ((a:O)/(q:O)) = ((min a (q - a):ℕ):O)/(q:O):=by
 unfold cH;set θ:O:=(a:O)/(q:O);have ni:(0:O) < (q:O):=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one jn |>.trans ss)
 have F0:0 ≤ θ:=by positivity
 have Ih:θ ≤ 1:=(div_le_one ni).mpr (by exact_mod_cast ss.le);have tv:round θ = 0 ∨ round θ = 1:=by
   rw[round_eq];have Ax:(0:ℤ) ≤ ⌊θ + 1/2⌋:=Int.floor_nonneg.mpr (by linarith only[F0]);have un:⌊θ + 1/2⌋ ≤ (1:ℤ):=by
     have:θ + 1/2 < (2:ℤ):=by norm_num;linarith only[Ih]
     have:=Int.floor_lt.mpr this;omega
   omega
 have dr:1 - θ = ((q - a:ℕ):O)/(q:O):=by
   have Ji:((q - a:ℕ):O) = (q:O) - (a:O):=by exact_mod_cast bQ ss.le
   rw[Ji,sub_div,div_self ni.ne']
 have xI:min θ (1 - θ) = ((min a (q - a):ℕ):O)/(q:O):=by
   rw[dr];change min ((a:O)/(q:O)) (((q - a:ℕ):O)/(q:O)) = _;rw[min_div_div_right ni.le];congr 1;exact_mod_cast rfl
 rw[← xI];rcases tv with sY | vt
 · rw[sY,Int.cast_zero,sub_zero,b8 F0]
   have eD:θ ≤ 1/2:=by
     rw[round_eq]at sY;have:θ + 1/2 < (1:ℤ):=Int.floor_lt.mp (by omega);norm_num at this;linarith only[this]
   exact (cr (by linarith only[eD])).symm
 · rw[vt,Int.cast_one,abs_sub_comm,b8 (by linarith only[Ih])]
   have wZ:1/2 ≤ θ:=by
     rw[round_eq]at vt;have:(1:ℤ) ≤ θ + 1/2:=Int.le_floor.mp (by omega);norm_num at this;linarith only[this]
   exact (cq (by linarith only[wZ])).symm
private lemma kW {q h:ℕ} {L:O} (hq:2 ≤ q) (hh:1 ≤ h) (hL:0 < L) :
 ∑ a ∈ (Ico 1 q).filter (fun a:ℕ=>L/(h:O) < cH ((a:O)/(q:O))),cX h ((a:O)/(q:O))^2 ≤
 4*(q:O)*(h:O)/L:=by
 set S:Finset ℕ:=(Ico 1 q).filter (fun a:ℕ=>L/(h:O) < cH ((a:O)/(q:O)))
 set M:=max 1 ⌈(q:O)*L/(h:O)⌉₊;have vd:1 ≤ M:=ct _ _;have ni:(0:O) < (q:O):=by positivity
 have m8:(0:O) < (h:O):=by positivity
 have Qg:(q:O)*L/(h:O) ≤ (M:O):=cd (Nat.le_ceil _) (by exact_mod_cast cu 1 ⌈(q:O)*L/(h:O)⌉₊);have fZ:∀ a ∈ S,cX h ((a:O)/(q:O))^2 ≤ (q:O)^2*(1/((min a (q - a):ℕ):O)^2):=by
   intro a ha;have Fv:=(aa.mp ha).1;have jn:1 ≤ a:=(ao.mp Fv).1;have ss:a < q:=(ao.mp Fv).2;have gc:cH ((a:O)/(q:O)) = ((min a (q - a):ℕ):O)/(q:O):=jV jn ss;have x4:(0:O) < ((min a (q - a):ℕ):O):=by exact_mod_cast lt_min (by omega) (by omega)
   have Es:0 ≤ cX h ((a:O)/(q:O)):=dc h _;have I6:0 < cH ((a:O)/(q:O)):=by rw[gc];positivity
   have Rg:cX h ((a:O)/(q:O)) ≤ (q:O)/((min a (q - a):ℕ):O):=by
     unfold cX;rw[cw I6.ne',gc]
     calc min (h:O) (1/(((min a (q - a):ℕ):O)/(q:O)))
         ≤ 1/(((min a (q - a):ℕ):O)/(q:O)):=cs _ _
       _ = (q:O)/((min a (q - a):ℕ):O):=by field_simp[ni.ne',x4.ne']
   calc cX h ((a:O)/(q:O))^2
       ≤ ((q:O)/((min a (q - a):ℕ):O))^2:=by gcongr
     _ = (q:O)^2*(1/((min a (q - a):ℕ):O)^2):=by ring
 have oH:∀ a ∈ S,M ≤ min a (q - a):=by
   intro a ha;have Fv:=(aa.mp ha).1;have gA:=(aa.mp ha).2;have jn:1 ≤ a:=(ao.mp Fv).1;have ss:a < q:=(ao.mp Fv).2;rw[jV jn ss]at gA;refine max_le (by omega) (Nat.ceil_le.mpr ?_);have:(q:O)*(L/(h:O)) < ((min a (q - a):ℕ):O):=by
     have:=(lt_div_iff₀ ni).mp gA;linarith only[this]
   have dd:(q:O)*L/(h:O) = (q:O)*(L/(h:O)):=by ring
   linarith only[this,dd]
 set uF:=S.filter (fun a=>a ≤ q - a)
 set rm:=S.filter (fun a=>¬ a ≤ q - a)
 have P4:∑ a ∈ uF,(1/((min a (q - a):ℕ):O)^2) ≤ 2/(M:O):=by
   calc ∑ a ∈ uF,(1/((min a (q - a):ℕ):O)^2)
       = ∑ a ∈ uF,(1/(a:O)^2):=ad rfl fun a ha=>by rw[cr (aa.mp ha).2]
     _ ≤ 2/(M:O):=fy uF vd fun a ha=>by
         have Kz:=(aa.mp ha).1;have:=oH a Kz;rwa[cr (aa.mp ha).2]at this
 have Q6:∑ a ∈ rm,(1/((min a (q - a):ℕ):O)^2) ≤ 2/(M:O):=by
   have eE:Set.InjOn (fun a=>q - a) (rm:Set ℕ):=by
     intro a ha b hb go;have ss:a < q:=(ao.mp (aa.mp (aa.mp ha).1).1).2;have Um:b < q:=(ao.mp (aa.mp (aa.mp hb).1).1).2;dsimp at go;omega
   calc ∑ a ∈ rm,(1/((min a (q - a):ℕ):O)^2)
       = ∑ a ∈ rm,(1/((q - a:ℕ):O)^2):=ad rfl fun a ha=>by
           rw[cq (le_of_not_ge (aa.mp ha).2)]
     _ = ∑ b ∈ rm.image (fun a=>q - a),(1/(b:O)^2):=(aJ (f:=fun b:ℕ=>1/(b:O)^2) eE).symm
     _ ≤ 2/(M:O):=fy (rm.image (fun a=>q - a)) vd fun b hb=>by
         rcases av.mp hb with ⟨a,ha,rfl⟩;have Kz:=(aa.mp ha).1;have:=oH a Kz;rwa[cq (le_of_not_ge (aa.mp ha).2)]at this
 calc ∑ a ∈ S,cX h ((a:O)/(q:O))^2
     ≤ ∑ a ∈ S,(q:O)^2*(1/((min a (q - a):ℕ):O)^2):=ae fZ
   _ = (q:O)^2 * ∑ a ∈ S,(1/((min a (q - a):ℕ):O)^2):=by rw[← aA]
   _ = (q:O)^2*(∑ a ∈ uF,(1/((min a (q - a):ℕ):O)^2) + ∑ a ∈ rm,(1/((min a (q - a):ℕ):O)^2)):=by rw[sum_filter_add_sum_filter_not]
   _ ≤ (q:O)^2*(2/(M:O)+2/(M:O)):=by gcongr
   _ = 4*(q:O)^2/(M:O):=by ring
   _ ≤ 4*(q:O)^2/((q:O)*L/(h:O)):=by gcongr
   _ = 4*(q:O)*(h:O)/L:=by field_simp[ni.ne',m8.ne',hL.ne']
private lemma ju {k:ℕ} {q:Fin k → ℕ} {p:ℕ}
 (hp:p.Prime) (dU:p ∣ univ.lcm q):∃ i:Fin k,p ∣ q i:=by
 have qc:∀ s:Finset (Fin k),p ∣ s.lcm q → ∃ i ∈ s,p ∣ q i:=by
  intro s;induction s using Finset.induction with
  | empty=>
    rw[Finset.lcm_empty];intro h;exact (hp.not_dvd_one h).elim
  | @insert a s _ ih=>
    rw[Finset.lcm_insert];intro h;have:p ∣ q a ∨ p ∣ s.lcm q:=hp.dvd_mul.mp (b6 h (Nat.lcm_dvd_mul _ _));rcases this with ha | hs
    · exact ⟨a,ba _ _,ha⟩
    · rcases ih hs with ⟨i,hi,J8⟩
      exact ⟨i,a9 hi,J8⟩
 rcases qc univ dU with ⟨i,_,hi⟩;exact ⟨i,hi⟩
private lemma fF {k:ℕ} {q:Fin k → ℕ}
 (hq:∀ i:Fin k,Squarefree (q i) ∧ 1 < q i)
 (ry:∃ p:ℕ,p.Prime ∧ p ∣ univ.lcm q ∧¬ ∃ i j:Fin k,i ≠ j ∧ p ∣ q i ∧ p ∣ q j) :
 (bA (fun i:Fin k=>cN (q i))).filter
  (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0) = ∅:=by
 rcases ry with ⟨p,hp,qn,qW⟩;rcases ju hp qn with ⟨dg,sz⟩;have uV:∀ j:Fin k,j ≠ dg → ¬ p ∣ q j:=fun j hj zI=>qW ⟨dg,j,hj.symm,sz,zI⟩
 apply Finset.eq_empty_of_forall_notMem
 intro a ha;have oW:=bB.mp (aa.mp ha).1;have hz:=(aa.mp ha).2;set D:ℕ:=univ.lcm q;have yM:0 < D:=bK fun h0=>by
  have:∃ i ∈ (univ:Finset (Fin k)),q i = 0:=by
   have qc:∀ s:Finset (Fin k),s.lcm q = 0 → ∃ i ∈ s,q i = 0:=by
    intro s;induction s using Finset.induction with
    | empty=>simp
    | @insert x s _ ih=>
      rw[Finset.lcm_insert];intro h;rcases Nat.lcm_eq_zero_iff.mp h with hx | hs
      · exact ⟨x,ba _ _,hx⟩
      · rcases ih hs with ⟨i,hi,J2⟩
        exact ⟨i,a9 hi,J2⟩
   exact qc univ h0
  rcases this with ⟨i,_,hi⟩;have:=(hq i).2;omega
 have qx:∀ i:Fin k,q i ∣ D:=fun i=>ay (al i)
 set c:Fin k → ℕ:=fun i=>D/q i
 have rG:∀ i:Fin k,c i*q i = D:=fun i=>Nat.div_mul_cancel (qx i)
 set z:ℤ:=round (∑ i:Fin k,(a i:O)/(q i:O));have dL:∑ i:Fin k,(a i:O)/(q i:O) = (z:O):=by
  unfold cH at hz;linarith only[abs_eq_zero.mp hz]
 have tZ:(∑ i:Fin k,c i*a i:ℕ) = (D*z:ℤ):=by
  have uR:((∑ i:Fin k,c i*a i:ℕ):O) = ((D*z:ℤ):O):=by
   calc ((∑ i:Fin k,c i*a i:ℕ):O)
       = ∑ i:Fin k,((c i:O)*(a i:O)):=by push_cast;rfl
     _ = ∑ i:Fin k,(D:O)*((a i:O)/(q i:O)):=by
         refine ad rfl fun i _=>?_
         have ym:(0:O) < (q i:O):=by exact_mod_cast (lt_trans Nat.zero_lt_one (hq i).2)
         have Sh:(c i:O)*(q i:O) = (D:O):=by exact_mod_cast rG i
         field_simp[ym.ne']
         calc (c i:O)*(a i:O)*(q i:O)
             = ((c i:O)*(q i:O))*(a i:O):=by ring
           _ = (D:O)*(a i:O):=by rw[Sh]
           _ = (a i:O)*(D:O):=by ring
     _ = (D:O) * ∑ i:Fin k,(a i:O)/(q i:O):=by rw[← aA]
     _ = (D:O)*(z:O):=by rw[dL]
     _ = ((D*z:ℤ):O):=by push_cast;rfl
  exact_mod_cast uR
 have nE:p ∣ ∑ i:Fin k,c i*a i:=by
  have rt:(D:ℤ) ∣ ((∑ i:Fin k,c i*a i:ℕ):ℤ):=⟨z,by linarith only[tZ]⟩
  exact b6 qn (Int.natCast_dvd_natCast.mp rt)
 have pk:∀ j ∈ univ.erase dg,p ∣ c j*a j:=by
  intro j hj;have wG:j ≠ dg:=(ap.mp hj).1;have Ci:p ∣ c j*q j:=by rwa[rG j]
  have Hx:p ∣ c j:=(hp.dvd_mul.mp Ci).resolve_right (uV j wG);exact ck Hx _
 have p9:p ∣ ∑ j ∈ univ.erase dg,c j*a j:=Finset.dvd_sum pk;have sZ:p ∣ c dg*a dg:=by
  have dZ:∑ i:Fin k,c i*a i = c dg*a dg + ∑ j ∈ univ.erase dg,c j*a j:=(aS univ (fun i=>c i*a i) (al dg)).symm
  rw[dZ]at nE;exact (Nat.dvd_add_left p9).mp nE
 rcases hp.dvd_mul.mp sZ with hp_ci0 | ru
 · have ta:∀ i:Fin k,q i ∣ D/p:=by
    intro i;by_cases hi:i = dg
    · subst hi
      rcases hp_ci0 with ⟨t,ht⟩;refine ⟨t,?_⟩;have pQ:p*(D/p) = D:=Nat.mul_div_cancel' qn;have:p*(D/p) = p*(q i*t):=by rw[pQ,← rG i,ht];ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    · have dm:bC (q i) p:=(hp.coprime_iff_not_dvd.mpr (uV i hi)).symm
      have:q i ∣ p*(D/p):=by
       rw[Nat.mul_div_cancel' qn];exact qx i
      exact dm.dvd_of_dvd_mul_left this
   have sM:D ∣ D/p:=az fun i _=>ta i
   have yd:0 < D/p:=Nat.div_pos (bU yM qn) hp.pos;have Rk:D ≤ D/p:=bU yd sM;have K9:D/p < D:=Nat.div_lt_self yM hp.one_lt;omega
 · have dm:bC (a dg) (q dg):=(aa.mp (oW dg)).2
   have:p ∣ 1:=by
    rw[← dm.gcd_eq_one];exact bY ru sz
   exact hp.not_dvd_one this
lemma ea {r Q h:ℕ} (hr:2 ≤ r)
 (hQ:Squarefree Q) (hI:1 ≤ Q) (hh:2 ≤ h) :
 let k:=2*r;let δ:O:=1/(16*(k:O));let L:O:=(h:O) ^ δ;∑ q ∈ bA (fun _:Fin k=>cJ Q),(∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))),
   ∏ i:Fin k,cX h ((a i:O)/(q i:O)) ≤
  (k:O)*2*(8:O)^r*(h:O)^((r:O) - δ / 2)*(cI Q)^(3^k):=by
 intro k δ L;have wM:2 ≤ k:=by omega
 have gz:1 ≤ h:=by omega
 have m8:(0:O) < (h:O):=by positivity
 have Go:0 < L:=bo m8 δ;have Dz:2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1) ≤ 2*(8:O)^r*(h:O)^((r:O) - δ / 2):=by
   have s0:1 ≤ bg 8:=by
     calc (1:O) = bg 1:=by simp
       _ ≤ bg 8:=bu (by norm_num)
   have Qs:bg 8^(k - 1) ≤ (8:O)^r:=by
     calc bg 8^(k - 1)
         ≤ bg 8^k:=pow_le_pow_right₀ s0 (Nat.sub_le k 1)
       _ = (bg 8^2)^r:=by rw[← pow_mul]
       _ = (8:O)^r:=by rw[Real.sq_sqrt (by norm_num)]
   have E4:bg (h:O)*bg (h:O)^(k - 1) = (h:O)^r:=by
     have vY:1+(k - 1) = 2*r:=by omega
     calc bg (h:O)*bg (h:O)^(k - 1)
         = bg (h:O)^(1+(k - 1)):=by rw[cC,pow_one]
       _ = bg (h:O)^(2*r):=by rw[vY]
       _ = (bg (h:O)^2)^r:=by rw[← pow_mul]
       _ = (h:O)^r:=by rw[Real.sq_sqrt m8.le]
   have Dl:bg L = (h:O)^(δ / 2):=by
     rw[Real.sqrt_eq_rpow,← bk m8.le];congr 1;ring
   have ij:(h:O)^r/(h:O)^(δ / 2) = (h:O)^((r:O) - δ / 2):=by rw[← bn (h:O) r,← bl m8]
   calc 2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1)
       = 2*(bg (h:O)/bg L)*(bg 8*bg (h:O))^(k - 1):=by rw[Real.sqrt_div m8.le,bv (by norm_num)]
     _ = 2*bg 8^(k - 1)*((bg (h:O)*bg (h:O)^(k - 1))/bg L):=by rw[cB];ring
     _ = 2*bg 8^(k - 1)*(h:O)^((r:O) - δ / 2):=by rw[E4,Dl,ij]
     _ ≤ 2*(8:O)^r*(h:O)^((r:O) - δ / 2):=by
           have:0 ≤ (h:O)^((r:O) - δ / 2):=by positivity
           gcongr
 set C:O:=(k:O)*2*(8:O)^r*(h:O)^((r:O) - δ / 2);have Et:0 ≤ C:=by positivity
 have fZ:∀ q ∈ bA (fun _:Fin k=>cJ Q),(∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
         (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))),
       ∏ i:Fin k,cX h ((a i:O)/(q i:O)) ≤
     ((1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,((q i:O)/((q i).totient:O)))*C:=by
   intro q hqmem;have km:∀ i:Fin k,Squarefree (q i) ∧ 1 < q i:=by
     intro i;have hi:=aa.mp (bB.mp hqmem i);exact ⟨hQ.squarefree_of_dvd (Nat.dvd_of_mem_divisors hi.1),hi.2⟩
   by_cases eW:∀ p:ℕ,p.Prime → p ∣ (univ.lcm q) → ∃ i j:Fin k,i ≠ j ∧ p ∣ q i ∧ p ∣ q j
   · set S:=(bA (fun i:Fin k=>cN (q i))).filter
       (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O)))
     set Z:=(bA (fun i:Fin k=>range (q i))).filter
       (fun a=>cH (0 + ∑ i:Fin k,(a i:O)/(q i:O)) = 0)
     have An:S ⊆ Z:=by
       intro a ha;have oW:=bB.mp (aa.mp ha).1;have uN:=(aa.mp ha).2.1;exact aa.mpr ⟨bB.mpr fun i=>(aa.mp (oW i)).1,
         by simpa only[zero_add]using uN⟩
     have lJ:∀ i:Fin k,cN (q i) ⊆ Ico 1 (q i):=by
       intro i b hb;have Tt:=(aa.mp hb).1;have Rn:=(aa.mp hb).2;have Tw:=(km i).2;have oN:b ≠ 0:=by
         intro h0;subst h0;rw[Nat.coprime_zero_left]at Rn;omega
       exact ao.mpr ⟨by omega,am.mp Tt⟩
     have x5:∀ dg:Fin k,∑ a ∈ S,(if L/(h:O) < cH ((a dg:O)/(q dg:O))
             then ∏ i:Fin k,cX h ((a i:O)/(q i:O)) else 0) ≤
         (1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*(2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1)):=by
       intro dg;let G:Fin k → ℕ → O:=fun i b=>
         if i = dg then
           if b ∈ cN (q i) ∧ L/(h:O) < cH ((b:O)/(q i:O))
           then cX h ((b:O)/(q i:O)) else 0
         else
           if b ∈ cN (q i) then cX h ((b:O)/(q i:O)) else 0
       have iI:∀ i b,0 ≤ G i b:=by
         intro i b;dsimp only[G];split_ifs <;> first | exact dc h _ | exact le_rfl
       have xK:∀ a ∈ S,(if L/(h:O) < cH ((a dg:O)/(q dg:O))
            then ∏ i:Fin k,cX h ((a i:O)/(q i:O)) else 0) =
           ∏ i:Fin k,G i (a i):=by
         intro a ha;have oW:=bB.mp (aa.mp ha).1;by_cases jP:L/(h:O) < cH ((a dg:O)/(q dg:O))
         · rw[cx jP]
           refine ah rfl fun i _=>?_
           dsimp only[G];by_cases hi:i = dg
           · subst hi;rw[cx rfl,cx ⟨oW i,jP⟩]
           · rw[cw hi,cx (oW i)]
         · rw[cw jP]
           symm
           exact Finset.prod_eq_zero (al dg) (by
             dsimp only[G];rw[cx rfl,cw (fun hx=>jP hx.2)])
       have Kp:bg ((q dg:O) * ∑ b ∈ range (q dg),G dg b^2) ≤ (q dg:O)*(2*bg ((h:O)/L)):=by
         have Ar:∑ b ∈ range (q dg),G dg b^2 ≤ 4*(q dg:O)*(h:O)/L:=by
           have h1:∑ b ∈ range (q dg),G dg b^2 = ∑ b ∈ (cN (q dg)).filter (fun b:ℕ=>L/(h:O) < cH ((b:O)/(q dg:O))),cX h ((b:O)/(q dg:O))^2:=by
             calc ∑ b ∈ range (q dg),G dg b^2
                 = ∑ b ∈ range (q dg),(if b ∈ cN (q dg) ∧ L/(h:O) < cH ((b:O)/(q dg:O))
                     then cX h ((b:O)/(q dg:O))^2 else 0):=
                   ad rfl fun b _=>by
                     dsimp only[G];rw[cx rfl];split_ifs <;> simp
               _ = ∑ b ∈ (range (q dg)).filter (fun b=>b ∈ cN (q dg) ∧ L/(h:O) < cH ((b:O)/(q dg:O))),cX h ((b:O)/(q dg:O))^2:=by rw[← bc]
               _ = ∑ b ∈ (cN (q dg)).filter (fun b:ℕ=>L/(h:O) < cH ((b:O)/(q dg:O))),cX h ((b:O)/(q dg:O))^2:=by
                   refine ad ?_ fun _ _=>rfl
                   ext b;simp only[aa]
                   constructor
                   · rintro ⟨_,hred,jP⟩;exact ⟨hred,jP⟩
                   · rintro ⟨hred,jP⟩;exact ⟨(aa.mp hred).1,hred,jP⟩
           rw[h1]
           calc ∑ b ∈ (cN (q dg)).filter (fun b:ℕ=>L/(h:O) < cH ((b:O)/(q dg:O))),
                   cX h ((b:O)/(q dg:O))^2
               ≤ ∑ b ∈ (Ico 1 (q dg)).filter (fun b:ℕ=>L/(h:O) < cH ((b:O)/(q dg:O))),cX h ((b:O)/(q dg:O))^2:=ac
                   (filter_subset_filter (fun b:ℕ=>L/(h:O) < cH ((b:O)/(q dg:O))) (lJ dg))
                   fun _ _ _=>ca _
             _ ≤ 4*(q dg:O)*(h:O)/L:=kW (km dg).2 gz Go
         have k3:(0:O) ≤ (q dg:O):=by positivity
         calc bg ((q dg:O) * ∑ b ∈ range (q dg),G dg b^2)
             ≤ bg ((q dg:O)*(4*(q dg:O)*(h:O)/L)):=bu (by gcongr)
           _ = bg ((q dg:O)^2*(2^2*((h:O)/L))):=by congr 1;ring
           _ = (q dg:O)*(2*bg ((h:O)/L)):=by
               rw[bv (ca _),bw k3,bv (by norm_num),bw (by norm_num)]
       have wS:∀ i:Fin k,i ≠ dg → bg ((q i:O) * ∑ b ∈ range (q i),G i b^2) ≤ (q i:O)*bg (8*(h:O)):=by
         intro i hi;have Ar:∑ b ∈ range (q i),G i b^2 ≤ 8*(q i:O)*(h:O):=by
           have h1:∑ b ∈ range (q i),G i b^2 = ∑ b ∈ cN (q i),cX h ((b:O)/(q i:O))^2:=by
             calc ∑ b ∈ range (q i),G i b^2
                 = ∑ b ∈ range (q i),(if b ∈ cN (q i)
                     then cX h ((b:O)/(q i:O))^2 else 0):=
                   ad rfl fun b _=>by
                     dsimp only[G];rw[cw hi];split_ifs <;> simp
               _ = ∑ b ∈ (range (q i)).filter (· ∈ cN (q i)),cX h ((b:O)/(q i:O))^2:=by rw[← bc]
               _ = ∑ b ∈ cN (q i),cX h ((b:O)/(q i:O))^2:=by
                   congr 1;ext b;simp only[aa,and_iff_right_iff_imp]
                   exact fun hb=>(aa.mp hb).1
           rw[h1]
           calc ∑ b ∈ cN (q i),cX h ((b:O)/(q i:O))^2
               ≤ ∑ b ∈ Ico 1 (q i),cX h ((b:O)/(q i:O))^2:=ac (lJ i) fun _ _ _=>ca _
             _ ≤ 8*(q i:O)*min (q i:O) (h:O):=dT (km i).2 gz
             _ ≤ 8*(q i:O)*(h:O):=by gcongr;exact cs _ _
         have k3:(0:O) ≤ (q i:O):=by positivity
         calc bg ((q i:O) * ∑ b ∈ range (q i),G i b^2)
             ≤ bg ((q i:O)*(8*(q i:O)*(h:O))):=bu (by gcongr)
           _ = bg ((q i:O)^2*(8*(h:O))):=by congr 1;ring
           _ = (q i:O)*bg (8*(h:O)):=by rw[bv (ca _),bw k3]
       have nN :
           ∏ i:Fin k,bg ((q i:O) * ∑ b ∈ range (q i),G i b^2) ≤
           (∏ i:Fin k,(q i:O))*(2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1)):=by
         rw[← aR univ (fun i=>bg ((q i:O) * ∑ b ∈ range (q i),G i b^2)) (al dg)]
         rw[← aR univ (fun i=>(q i:O)) (al dg)]
         have zx :
             ∏ i ∈ univ.erase dg,bg ((q i:O) * ∑ b ∈ range (q i),G i b^2) ≤
             (∏ i ∈ univ.erase dg,(q i:O))*(bg (8*(h:O)))^(k - 1):=by
           calc ∏ i ∈ univ.erase dg,bg ((q i:O) * ∑ b ∈ range (q i),G i b^2)
               ≤ ∏ i ∈ univ.erase dg,((q i:O)*bg (8*(h:O))):=aQ (fun _ _=>bz _)
                   (fun i hi=>wS i (ap.mp hi).1)
             _ = (∏ i ∈ univ.erase dg,(q i:O)) * ∏ _i ∈ univ.erase dg,bg (8*(h:O)):=a6
             _ = (∏ i ∈ univ.erase dg,(q i:O))*(bg (8*(h:O)))^(k - 1):=by rw[aP,card_erase_of_mem (al dg),card_fin]
         calc bg ((q dg:O) * ∑ b ∈ range (q dg),G dg b^2) *
                 ∏ i ∈ univ.erase dg,bg ((q i:O) * ∑ b ∈ range (q i),G i b^2)
             ≤ ((q dg:O)*(2*bg ((h:O)/L)))*((∏ i ∈ univ.erase dg,(q i:O))*(bg (8*(h:O)))^(k - 1)):=by gcongr
           _ = (q dg:O)*(∏ i ∈ univ.erase dg,(q i:O))*(2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1)):=by ring
       calc ∑ a ∈ S,(if L/(h:O) < cH ((a dg:O)/(q dg:O))
             then ∏ i:Fin k,cX h ((a i:O)/(q i:O)) else 0)
           = ∑ a ∈ S,∏ i:Fin k,G i (a i):=ad rfl xK
         _ ≤ ∑ a ∈ Z,∏ i:Fin k,G i (a i):=ac An fun _ _ _=>ag fun i _=>iI i _
         _ ≤ (1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,bg ((q i:O) * ∑ b ∈ range (q i),G i b^2):=dN wM q (fun i=>⟨(km i).1,(km i).2.le⟩) eW 0 G iI
         _ ≤ (1/((univ.lcm q:ℕ):O))*((∏ i:Fin k,(q i:O))*(2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1))):=by gcongr
         _ = (1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*(2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1)):=by ring
     have so :
         ∑ a ∈ S,∏ i:Fin k,cX h ((a i:O)/(q i:O)) ≤
         (1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*C:=by
       calc ∑ a ∈ S,∏ i:Fin k,cX h ((a i:O)/(q i:O))
           ≤ ∑ a ∈ S,∑ dg:Fin k,(if L/(h:O) < cH ((a dg:O)/(q dg:O))
                then ∏ i:Fin k,cX h ((a i:O)/(q i:O)) else 0):=by
             refine ae fun a ha=>?_
             rcases (aa.mp ha).2.2 with ⟨dg,sz⟩
             calc ∏ i:Fin k,cX h ((a i:O)/(q i:O))
                 = (if L/(h:O) < cH ((a dg:O)/(q dg:O))
                    then ∏ i:Fin k,cX h ((a i:O)/(q i:O)) else 0):=by
                   rw[cx sz]
               _ ≤ ∑ j:Fin k,(if L/(h:O) < cH ((a j:O)/(q j:O))
                      then ∏ i:Fin k,cX h ((a i:O)/(q i:O)) else 0):=
                   Finset.single_le_sum
                     (f:=fun j:Fin k=>
                       if L/(h:O) < cH ((a j:O)/(q j:O))
                       then ∏ i:Fin k,cX h ((a i:O)/(q i:O)) else 0)
                     (fun j _=>by
                       split_ifs
                       · exact ag fun i _=>dc h _
                       · exact le_rfl)
                     (al dg)
         _ = ∑ dg:Fin k,∑ a ∈ S,(if L/(h:O) < cH ((a dg:O)/(q dg:O))
                then ∏ i:Fin k,cX h ((a i:O)/(q i:O)) else 0):=aW
         _ ≤ ∑ _i₀:Fin k,(1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*(2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1)):=ae fun dg _=>x5 dg
         _ = (k:O)*((1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*(2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1))):=by rw[aG,card_fin,b5]
         _ ≤ (1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*C:=by
             have vK:(k:O)*((1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*(2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1))) = ((1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O)))*((k:O)*(2*bg ((h:O)/L)*(bg (8*(h:O)))^(k - 1))):=by ring
             have nW:(1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*C = ((1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O)))*((k:O)*(2*(8:O)^r*(h:O)^((r:O) - δ / 2))):=by dsimp only[C];ring
             rw[vK,nW];gcongr
     calc (∏ i:Fin k,(1/((q i).totient:O))) *
             ∑ a ∈ S,∏ i:Fin k,cX h ((a i:O)/(q i:O))
         ≤ (∏ i:Fin k,(1/((q i).totient:O)))*((1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*C):=by gcongr
       _ = ((1/((univ.lcm q:ℕ):O))*((∏ i:Fin k,(1/((q i).totient:O)))*(∏ i:Fin k,(q i:O))))*C:=by ring
       _ = ((1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,((q i:O)/((q i).totient:O)))*C:=by
           rw[← a6];congr 2;exact ah rfl fun i _=>by ring
   · have ry:∃ p:ℕ,p.Prime ∧ p ∣ univ.lcm q ∧¬ ∃ i j:Fin k,i ≠ j ∧ p ∣ q i ∧ p ∣ q j:=by
       by_contra h
       exact eW fun p hp dU=>by
         by_contra h2
         exact h ⟨p,hp,dU,h2⟩
     have rY:(bA (fun i:Fin k=>cN (q i))).filter
         (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))) = ∅:=by
       refine Finset.subset_empty.mp ?_
       have dr:(bA (fun i:Fin k=>cN (q i))).filter
           (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))) ⊆
           (bA (fun i:Fin k=>cN (q i))).filter
             (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0):=
         fun a ha=>aa.mpr ⟨(aa.mp ha).1,(aa.mp ha).2.1⟩
       exact dr.trans (fF km ry).subset
     rw[rY,aH,mul_zero];positivity
 calc ∑ q ∈ bA (fun _:Fin k=>cJ Q),
       (∏ i:Fin k,(1/((q i).totient:O))) *
       ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
           (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))),
         ∏ i:Fin k,cX h ((a i:O)/(q i:O))
     ≤ ∑ q ∈ bA (fun _:Fin k=>cJ Q),((1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,((q i:O)/((q i).totient:O)))*C:=ae fZ
   _ = (∑ q ∈ bA (fun _:Fin k=>cJ Q),(1/((univ.lcm q:ℕ):O)) * ∏ i:Fin k,((q i:O)/((q i).totient:O)))*C:=by rw[← aB]
   _ ≤ (cI Q)^(3^k)*C:=by
       have:=dW hQ hI (by omega:1 ≤ k);gcongr
   _ = C*(cI Q)^(3^k):=cb _ _
end jY
lemma ea {r Q h:ℕ} (hr:2 ≤ r)
 (hQ:Squarefree Q) (hI:1 ≤ Q) (hh:2 ≤ h) :
 let k:=2*r;let δ:O:=1/(16*(k:O));let L:O:=(h:O) ^ δ;∑ q ∈ bA (fun _:Fin k=>cJ Q),(∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))),
   ∏ i:Fin k,cX h ((a i:O)/(q i:O)) ≤
  (k:O)*2*(8:O)^r*(h:O)^((r:O) - δ / 2)*(cI Q)^(3^k):=by
 simpa only[jY.dJ]using
  jY.ea hr hQ hI hh
namespace g3
private def cX (h:ℕ) (θ:O):O:=if cH θ = 0 then (h:O) else min (h:O) (1/cH θ)
private lemma dJ (h:ℕ) (θ:O):cX h θ = OMA.c1.cX h θ:=OMA.c1.dJ h θ
private lemma dc (h:ℕ) (θ:O):0 ≤ cX h θ:=by simpa only[dJ]using OMA.c1.dc h θ
private lemma eg (h:ℕ) (θ:O):cX h θ ≤ (h:O):=by simpa only[dJ]using OMA.c1.eg h θ
lemma dF {k:ℕ} (hk:3 ≤ k) (q:Fin k → ℕ)
 (hq:∀ i:Fin k,Squarefree (q i) ∧ 1 < q i)
 (eW:∀ p:ℕ,p.Prime → p ∣ (univ.lcm q) → ∃ i j:Fin k,i ≠ j ∧ p ∣ q i ∧ p ∣ q j)
 {h:ℕ} (hh:2 ≤ h) {L:O} (hL:1 ≤ L)
 (gM:∀ i:Fin k,(h:O)/L ≤ (q i:O)) :
 let q0:=q ⟨0,by omega⟩
 let q1:=q ⟨1,by omega⟩
 let D:=bM q0 q1;let S:=bM D ((univ.filter (fun i:Fin k=>2 ≤ i.val)).lcm q)
 let cK:=(q0/D)*(q1/D)*S;∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
     (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
   (∏ i:Fin k,cX h ((a i:O)/(q i:O))) ≤
   (1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*(bg (3*(h:O)*L))^(k - 2)*(h:O)*bg ((4*(cK:O)*L/(h:O)+if q0 = q1 then 1 else 0)/(cK:O))*(2*L+(h:O)/(D:O)):=by
 intro q0 q1 D S cK;set i0:Fin k:=⟨0,by omega⟩ with lu
 set i1:Fin k:=⟨1,by omega⟩ with iJ
 have e5:q0 = q i0:=rfl;have fd:q1 = q i1:=rfl;have Fw:i0 ≠ i1:=by
   intro dd;have:=congr_arg Fin.val dd;simp only[lu,iJ]at this;omega
 set da:Finset (Fin k):=univ.filter (fun i:Fin k=>2 ≤ i.val) with dk
 set c7:ℕ:=da.lcm q with D6;have A9:D = bM q0 q1:=rfl;have B5:S = bM D c7:=rfl;set cS:ℕ:=q0/D with vv;set cU:ℕ:=q1/D with vx;set T:ℕ:=D/S with Bx;have vh:Squarefree q0:=(hq i0).1;have vn:Squarefree q1:=(hq i1).1;have o2:1 < q0:=(hq i0).2;have pK:1 < q1:=(hq i1).2;have h4:0 < q0:=by omega
 have py:0 < q1:=by omega
 have c2:0 < h:=by omega
 have sm:(0:O) < (h:O):=by exact_mod_cast c2
 have dI:(0:O) < L:=by linarith only[hL]
 have kj:D ∣ q0:=bJ q0 q1;have mm:D ∣ q1:=bI q0 q1;have i5:0 < D:=bP q1 h4;have xD:(0:O) < (D:O):=by exact_mod_cast i5
 have jZ:S ∣ D:=bJ D c7;have lA:S ∣ c7:=bI D c7;have dY:0 < S:=bP c7 i5;have gI:cS*D = q0:=Nat.div_mul_cancel kj;have iS:cU*D = q1:=Nat.div_mul_cancel mm;have jW:S*T = D:=Nat.mul_div_cancel' jZ;have f4:0 < cS:=Nat.div_pos (bU h4 kj) i5;have iD:0 < cU:=Nat.div_pos (bU py mm) i5;have fp:0 < T:=Nat.div_pos (bU i5 jZ) dY;have iL:Squarefree (cS*D):=gI.symm ▸ vh;have kZ:Squarefree (cU*D):=iS.symm ▸ vn;have gV:bC cS D:=(bN.mp iL).1;have si:Squarefree cS:=(bN.mp iL).2.1;have yY:Squarefree D:=(bN.mp iL).2.2;have g4:bC cU D:=(bN.mp kZ).1;have se:Squarefree cU:=(bN.mp kZ).2.1;have fj:bC cS cU:=Nat.coprime_div_gcd_div_gcd i5;have kk:Squarefree (S*T):=jW.symm ▸ yY;have n5:bC S T:=(bN.mp kk).1;have zk:Squarefree S:=(bN.mp kk).2.1;have Ib:Squarefree T:=(bN.mp kk).2.2;have nO:bC cS S:=gV.coprime_dvd_right jZ;have nv:bC cU S:=g4.coprime_dvd_right jZ;have lW:T ∣ D:=⟨S,by linarith only[jW]⟩
 have nI:bC cS T:=gV.coprime_dvd_right lW;have nn:bC cU T:=g4.coprime_dvd_right lW;have d4:cK = cS*cU*S:=rfl;have dz:0 < cK:=by
   rw[d4];exact Nat.mul_pos (Nat.mul_pos f4 iD) dY
 have gs:(0:O) < (cK:O):=by exact_mod_cast dz
 have oM:Squarefree cK:=by
   rw[d4,bN];refine ⟨nO.mul_left nv,?_,zk⟩;exact bN.mpr ⟨fj,si,se⟩
 have lw:bC T cK:=by
   rw[d4];exact (nI.symm.mul_right nn.symm).mul_right n5.symm
 have nF:0 < c7:=by
   have nl:∀ s:Finset (Fin k),(∀ i ∈ s,0 < q i) → 0 < s.lcm q:=by
     intro s;induction s using Finset.induction_on with
     | empty=>intro _;simp
     | @insert a s ha ih=>
       intro hs;rw[Finset.lcm_insert];exact bK (Nat.lcm_ne_zero (hs a (ba a s)).ne'
         (ih (fun i hi=>hs i (a9 hi))).ne')
   exact nl da (fun i _=>by have:=(hq i).2;omega)
 have lQ:bC T c7:=by
   apply Nat.coprime_of_dvd
   intro p hp hpT tA;have Rt:p ∣ D:=b6 hpT lW;have B7:p ∣ S:=bY Rt tA;exact hp.not_dvd_one (n5.gcd_eq_one ▸ bY B7 hpT)
 have nQ:bC T (Nat.lcm cK c7):=by
   apply Nat.coprime_of_dvd
   intro p hp hpT jl;have nC:Nat.lcm cK c7 ∣ cK*c7:=Nat.lcm_dvd (ce cK c7) (cf c7 cK);rcases hp.dvd_mul.mp (b6 jl nC) with gP | fA
   · exact hp.not_dvd_one (lw.gcd_eq_one ▸ bY hpT gP)
   · exact hp.not_dvd_one (lQ.gcd_eq_one ▸ bY hpT fA)
 have fO:cK*T = cS*cU*D:=by
   rw[d4]
   calc cS*cU*S*T = cS*cU*(S*T):=by ring
     _ = cS*cU*D:=by rw[jW]
 have o8:0 < cK*T:=Nat.mul_pos dz fp;have mo:q0 = cS*S*T:=by rw[← gI,← jW];ring
 have mi:q1 = cU*S*T:=by rw[← iS,← jW];ring
 have m4:Nat.lcm q0 q1 = cK*T:=by
   apply bX
   · apply Nat.lcm_dvd
     · rw[fO,mo,← jW]
       exact ⟨cU,by ring⟩
     · rw[fO,mi,← jW]
       exact ⟨cS,by ring⟩
   · have wC:q0 ∣ Nat.lcm q0 q1:=Nat.dvd_lcm_left q0 q1
     have A3:q1 ∣ Nat.lcm q0 q1:=Nat.dvd_lcm_right q0 q1;rw[fO];have nk:cS ∣ Nat.lcm q0 q1:=b6 ⟨D,by rw[← gI]⟩ wC
     have nz:cU ∣ Nat.lcm q0 q1:=b6 ⟨D,by rw[← iS]⟩ A3
     have rt:D ∣ Nat.lcm q0 q1:=b6 kj wC;exact (gV.mul_left g4).mul_dvd_of_dvd_of_dvd
       (fj.mul_dvd_of_dvd_of_dvd nk nz) rt
 have kI:univ.lcm q = T*Nat.lcm cK c7:=by
   have sO:univ.lcm q = Nat.lcm (Nat.lcm q0 q1) c7:=by
     apply bX
     · apply az
       intro i _;by_cases h0:i.val = 0
       · have hi:i = i0:=Fin.ext h0
         rw[hi,← e5];exact b6 (Nat.dvd_lcm_left q0 q1) (Nat.dvd_lcm_left _ _)
       · by_cases h1:i.val = 1
         · have hi:i = i1:=Fin.ext h1
           rw[hi,← fd];exact b6 (Nat.dvd_lcm_right q0 q1) (Nat.dvd_lcm_left _ _)
         · have hi:i ∈ da:=by
             simp only[dk,aa,al,true_and];omega
           exact b6 (ay hi) (Nat.dvd_lcm_right _ _)
     · apply Nat.lcm_dvd
       · apply Nat.lcm_dvd
         · exact ay (al i0)
         · exact ay (al i1)
       · apply az
         intro i _;exact ay (al i)
   rw[sO,m4];apply bX
   · apply Nat.lcm_dvd
     · have h1:=Nat.mul_dvd_mul_left T (Nat.dvd_lcm_left cK c7)
       rwa[cb T cK]at h1
     · exact cl (Nat.dvd_lcm_right cK c7) T
   · apply nQ.mul_dvd_of_dvd_of_dvd
     · exact b6 (cf T cK) (Nat.dvd_lcm_left _ _)
     · apply Nat.lcm_dvd
       · exact b6 (ce cK T) (Nat.dvd_lcm_left _ _)
       · exact Nat.dvd_lcm_right _ _
 let r:Fin (k - 1) → ℕ:=fun j=>
   if hj:j.val = 0 then cK else q ⟨j.val+1,by omega⟩
 have sY:r ⟨0,by omega⟩ = cK:=by simp[r]
 have hU:∀ j:Fin (k - 1),1 ≤ j.val → r j = q ⟨j.val+1,by omega⟩:=by
   intro j hj;have ex:j.val ≠ 0:=by omega
   simp[r,ex]
 have hr:∀ j:Fin (k - 1),Squarefree (r j) ∧ 1 ≤ r j:=by
   intro j;by_cases hj:j.val = 0
   · simp only[r,hj,↓reduceDIte]
     exact ⟨oM,dz⟩
   · simp only[r,hj,↓reduceDIte]
     have:=hq ⟨j.val+1,by omega⟩
     exact ⟨this.1,by omega⟩
 set c9:Finset (Fin (k - 1)):=univ.filter (fun j:Fin (k - 1)=>1 ≤ j.val) with dh
 have hY:c7 = c9.lcm r:=by
   apply bX
   · apply az
     intro i hi;simp only[dk,aa,al,true_and]at hi;let j:Fin (k - 1):=⟨i.val - 1,by omega⟩
     have hj:j ∈ c9:=by simp only[dh,aa,al,true_and,j];omega
     have L4:r j = q i:=by
       rw[hU j (by simp only[j];omega)];congr 1;apply Fin.ext;simp only[j];omega
     rw[← L4];exact ay hj
   · apply az
     intro j hj;simp only[dh,aa,al,true_and]at hj;rw[hU j hj];let i:Fin k:=⟨j.val+1,by omega⟩
     have hi:i ∈ da:=by simp only[dk,aa,al,true_and,i];omega
     exact ay hi
 have me:univ.lcm r = Nat.lcm cK c7:=by
   apply bX
   · apply az
     intro j _;by_cases hj:j.val = 0
     · simp only[r,hj,↓reduceDIte]
       exact Nat.dvd_lcm_left cK c7
     · rw[hY]
       have F5:j ∈ c9:=by simp only[dh,aa,al,true_and];omega
       exact b6 (ay F5) (Nat.dvd_lcm_right cK _)
   · apply Nat.lcm_dvd
     · rw[← sY]
       exact ay (al (⟨0,by omega⟩:Fin (k - 1)))
     · rw[hY]
       apply az
       intro j _;exact ay (al j)
 have mE:univ.lcm q = T*univ.lcm r:=by rw[kI,me]
 have Bo:∀ p:ℕ,p.Prime → p ∣ (univ.lcm r) → ∃ j1 j2:Fin (k - 1),j1 ≠ j2 ∧ p ∣ r j1 ∧ p ∣ r j2:=by
   intro p hp jl;have Dn:p ∣ univ.lcm q:=by rw[mE];exact cl jl T
   have Ht:p ∣ cK ∨ p ∣ c7:=by
     rw[me]at jl;have nC:Nat.lcm cK c7 ∣ cK*c7:=Nat.lcm_dvd (ce cK c7) (cf c7 cK);exact hp.dvd_mul.mp (b6 jl nC)
   have jG:p ∣ c7 → ∃ j:Fin (k - 1),1 ≤ j.val ∧ p ∣ r j:=by
     intro tA;rw[hY]at tA;have:∃ j ∈ c9,p ∣ r j:=by
       by_contra hall
       push Not at hall
       have uJ:∀ s:Finset (Fin (k - 1)),(∀ j ∈ s,¬ p ∣ r j) → ¬ p ∣ s.lcm r:=by
         intro s;induction s using Finset.induction_on with
         | empty=>
           intro _ hd;simp only[Finset.lcm_empty]at hd;exact hp.not_dvd_one hd
         | @insert a s ha ih=>
           intro hns hd;rw[Finset.lcm_insert]at hd;have y6:p ∣ r a*s.lcm r:=b6 hd (Nat.lcm_dvd (ce _ _) (cf _ _));rcases hp.dvd_mul.mp y6 with h1 | h2
           · exact hns a (ba a s) h1
           · exact ih (fun j hj=>hns j (a9 hj)) h2
       exact uJ c9 hall tA
     rcases this with ⟨j,hj,zI⟩;simp only[dh,aa,al,true_and]at hj;exact ⟨j,hj,zI⟩
   by_cases nr:p ∣ cK
   · have tA:p ∣ c7:=by
       rw[d4]at nr;rcases hp.dvd_mul.mp nr with hp01 | B7
       · rcases hp.dvd_mul.mp hp01 with hp0' | hp1'
         · have vq:p ∣ q0:=by rw[← gI];exact ck hp0' D
           have n3:¬ p ∣ q1:=by
             intro hp_q1;rw[← iS]at hp_q1;rcases hp.dvd_mul.mp hp_q1 with h1 | hD
             · exact hp.not_dvd_one (fj.gcd_eq_one ▸ bY hp0' h1)
             · exact hp.not_dvd_one (gV.gcd_eq_one ▸ bY hp0' hD)
           obtain⟨a,b,go,ro,vf⟩:=eW p hp Dn;by_cases ha:2 ≤ a.val
           · exact b6 ro (ay (by simp[dk,ha]))
           · by_cases hb:2 ≤ b.val
             · exact b6 vf (ay (by simp[dk,hb]))
             · have pb:a = i0:=by
                 apply Fin.ext
                 have:a.val ≠ 1:=fun h1=>n3 (by have jn:a = i1:=Fin.ext h1;rw[fd,← jn];exact ro)
                 simp only[lu];omega
               have oN:b = i0:=by
                 apply Fin.ext
                 have:b.val ≠ 1:=fun h1=>n3 (by have oE:b = i1:=Fin.ext h1;rw[fd,← oE];exact vf)
                 simp only[lu];omega
               exact absurd (pb.trans oN.symm) go
         · have nB:¬ p ∣ q0:=by
             intro vq;rw[← gI]at vq;rcases hp.dvd_mul.mp vq with h0 | hD
             · exact hp.not_dvd_one (fj.gcd_eq_one ▸ bY h0 hp1')
             · exact hp.not_dvd_one (g4.gcd_eq_one ▸ bY hp1' hD)
           obtain⟨a,b,go,ro,vf⟩:=eW p hp Dn;by_cases ha:2 ≤ a.val
           · exact b6 ro (ay (by simp[dk,ha]))
           · by_cases hb:2 ≤ b.val
             · exact b6 vf (ay (by simp[dk,hb]))
             · have jn:a = i1:=by
                 apply Fin.ext
                 have:a.val ≠ 0:=fun h0=>nB (by have pb:a = i0:=Fin.ext h0;rw[e5,← pb];exact ro)
                 simp only[iJ];omega
               have oE:b = i1:=by
                 apply Fin.ext
                 have:b.val ≠ 0:=fun h0=>nB (by have oN:b = i0:=Fin.ext h0;rw[e5,← oN];exact vf)
                 simp only[iJ];omega
               exact absurd (jn.trans oE.symm) go
       · exact b6 B7 lA
     obtain⟨j,hj,zI⟩:=jG tA;refine ⟨⟨0,by omega⟩,j,?_,?_,zI⟩
     · intro dd;have:=congr_arg Fin.val dd;simp only at this;omega
     · rwa[sY]
   · have tA:p ∣ c7:=Ht.resolve_left nr
     have nB:¬ p ∣ q0:=by
       intro lB;rw[← gI]at lB;rcases hp.dvd_mul.mp lB with h0' | hD
       · exact nr (by rw[d4];exact ck (ck h0' cU) S)
       · have B7:p ∣ S:=bY hD tA
         exact nr (by rw[d4];exact cl B7 _)
     have n3:¬ p ∣ q1:=by
       intro gP;rw[← iS]at gP;rcases hp.dvd_mul.mp gP with t6 | hD
       · exact nr (by rw[d4];exact ck (cl t6 cS) S)
       · have B7:p ∣ S:=bY hD tA
         exact nr (by rw[d4];exact cl B7 _)
     obtain⟨a,b,go,ro,vf⟩:=eW p hp Dn;have pD:2 ≤ a.val:=by
       by_contra gA
       by_cases h0:a.val = 0
       · exact nB (by have pb:a = i0:=Fin.ext h0;rw[e5,← pb];exact ro)
       · exact n3 (by have jn:a = i1:=Fin.ext (by simp only[iJ];omega);rw[fd,← jn];exact ro)
     have w0:2 ≤ b.val:=by
       by_contra gA
       by_cases h0:b.val = 0
       · exact nB (by have oN:b = i0:=Fin.ext h0;rw[e5,← oN];exact vf)
       · exact n3 (by have oE:b = i1:=Fin.ext (by simp only[iJ];omega);rw[fd,← oE];exact vf)
     let ja:Fin (k - 1):=⟨a.val - 1,by omega⟩
     let jb:Fin (k - 1):=⟨b.val - 1,by omega⟩
     refine ⟨ja,jb,?_,?_,?_⟩
     · intro dd
       have hv:=congr_arg Fin.val dd;simp only[ja,jb]at hv;exact go (Fin.ext (by omega))
     · rw[hU ja (by simp only[ja];omega)]
       convert ro using 2;apply Fin.ext;simp only[ja];omega
     · rw[hU jb (by simp only[jb];omega)]
       convert vf using 2;apply Fin.ext;simp only[jb];omega
 clear vh vn o2 pK kj mm jZ lA
   iL kZ gV si yY g4 se kk
   n5 zk Ib nO nv lW nI nn
   oM lw nQ m4 kI hY
   me A9 B5 vv vx Bx o8 xD
 have nZ:∀ f:Fin k → O,∑ i:Fin k,f i = f i0+f i1 + ∑ i ∈ da,f i:=by
   intro f;have fs:Disjoint ({i0,i1}:Finset (Fin k)) da:=by
     rw[aX];intro i hi ht;simp only[ar,au]at hi;simp only[dk,aa,al,true_and]at ht;rcases hi with rfl | rfl <;> simp only[lu,iJ]at ht <;> omega
   have i9:({i0,i1}:Finset (Fin k)) ∪ da = univ:=by
     ext i
     simp only[bd,ar,au,dk,aa,al,true_and,iff_true];by_cases h0:i.val = 0
     · left;left;exact Fin.ext h0
     · by_cases h1:i.val = 1
       · left;right;exact Fin.ext h1
       · right;omega
   calc ∑ i:Fin k,f i
       = ∑ i ∈ ({i0,i1}:Finset (Fin k)) ∪ da,f i:=by rw[i9]
     _ = ∑ i ∈ ({i0,i1}:Finset (Fin k)),f i + ∑ i ∈ da,f i:=aK fs
     _ = f i0+f i1 + ∑ i ∈ da,f i:=by rw[Finset.sum_pair Fw]
 have lr:∀ (a:Fin k → ℕ),∑ i ∈ da,(a i:O)/(q i:O) = ∑ j ∈ c9,(a ⟨j.val+1,by omega⟩:O)/(r j:O):=by
   intro a;apply a7 (fun i hi=>(⟨i.val - 1,by
     simp only[dk,aa,al,true_and]at hi;omega⟩:Fin (k - 1)))
   · intro i hi
     simp only[dk,aa,al,true_and]at hi;simp only[dh,aa,al,true_and];omega
   · intro uU zb gN yI dd
     simp only[dk,aa,al,true_and]at zb yI;have hv:=congr_arg Fin.val dd;simp only at hv;exact Fin.ext (by omega)
   · intro j hj
     simp only[dh,aa,al,true_and]at hj;refine ⟨⟨j.val+1,by omega⟩,by simp[dk];omega,?_⟩
     apply Fin.ext;simp only;omega
   · intro i hi
     simp only[dk,aa,al,true_and]at hi;have dr:i.val - 1+1 = i.val:=by omega
     rw[hU ⟨i.val - 1,by omega⟩ (by dsimp only;omega)]
     have Iz:(⟨i.val - 1+1,by omega⟩:Fin k) = i:=Fin.ext dr
     rw[Iz]
 have gp:∀ a0 a1:ℕ,T ∣ (a0*cU+a1*cS) →
     let dy:=((a0*cU+a1*cS)/T) % cK
     (a0:O)/(q0:O)+(a1:O)/(q1:O) = (dy:O)/(cK:O)+((((a0*cU+a1*cS)/T)/cK:ℕ):O):=by
   intro a0 a1 hT_dvd;set u:=(a0*cU+a1*cS)/T;have Cs:T*u = a0*cU+a1*cS:=Nat.mul_div_cancel' hT_dvd;have tb:cK*(u/cK)+u % cK = u:=Nat.div_add_mod u cK;have lq:(0:O) < (q0:O):=by exact_mod_cast h4
   have lz:(0:O) < (q1:O):=by exact_mod_cast py
   have o0:(0:O) < (T:O):=by exact_mod_cast fp
   have Kl:(0:O) < (S:O):=by exact_mod_cast dY
   have ty:(0:O) < (cS:O):=by exact_mod_cast f4
   have Ep:(0:O) < (cU:O):=by exact_mod_cast iD
   have rZ:(q0:O) = (cS:O)*(S:O)*(T:O):=by exact_mod_cast mo
   have rj:(q1:O) = (cU:O)*(S:O)*(T:O):=by exact_mod_cast mi
   have l9:(cK:O) = (cS:O)*(cU:O)*(S:O):=by exact_mod_cast d4
   have Ge:(T:O)*(u:O) = (a0:O)*(cU:O)+(a1:O)*(cS:O):=by exact_mod_cast Cs
   have Cw:(cK:O)*((u/cK:ℕ):O)+((u % cK:ℕ):O) = (u:O):=by exact_mod_cast tb
   have h1:(a0:O)/(q0:O)+(a1:O)/(q1:O) = (u:O)/(cK:O):=by
     rw[rZ,rj,l9];field_simp;linarith only[Ge]
   rw[h1];field_simp;linarith only[Cw]
 let gf:Finset (ℕ × ℕ):=(cN q0 ×ˢ cN q1).filter (fun p=>
     cH ((p.1:O)/(q0:O)) ≤ L/(h:O) ∧
     cH ((p.2:O)/(q1:O)) ≤ L/(h:O))
 let gv:ℕ → Finset (ℕ × ℕ):=fun dy=>
   gf.filter (fun p=>T ∣ (p.1*cU+p.2*cS) ∧ ((p.1*cU+p.2*cS)/T) % cK = dy)
 let G0:ℕ → O:=fun dy=>(h:O)^2*((gv dy).card:O)
 let G:Fin (k - 1) → ℕ → O:=fun j b=>
   if j.val = 0 then G0 b
   else if b ∈ cN (r j) ∧ cH ((b:O)/(r j:O)) ≤ L/(h:O) then (h:O) else 0
 have iI:∀ j b,0 ≤ G j b:=by
   intro j b;by_cases hj:j.val = 0
   · simp only[G,hj,↓reduceIte]
     dsimp only[G0];exact b7 (ca _) (bG _)
   · simp only[G,hj,↓reduceIte]
     split_ifs <;> positivity
 let B:O:=(h:O)*(D:O)*(2*L+(h:O)/(D:O));have oz:0 ≤ B:=by positivity
 have uP:∀ dy:ℕ,G0 dy ≤ B:=by
   intro dy;have nS:(gv dy).card ≤ ⌊2*(D:O)*(L/(h:O))⌋₊ + 1:=by
     by_cases ex:(gv dy).Nonempty
     · obtain⟨p0,lB⟩:=ex
       let qU:ℕ:=p0.1 % cS;have wm:∀ p ∈ gv dy,p.1 % cS = qU:=by
         intro p hp;simp only[gv,aa]at hp lB;have yG:=hp.2.1;have Rr:=lB.2.1;have lK:=hp.2.2;have E2:=lB.2.2;have Dd:((cK*T:ℕ):ℤ) ∣
             ((p.1:ℤ)*cU+p.2*cS) - ((p0.1:ℤ)*cU+p0.2*cS):=by
           set u1:=(p.1*cU+p.2*cS)/T;set u0:=(p0.1*cU+p0.2*cS)/T;have wL:(p.1:ℤ)*cU+p.2*cS = (T:ℤ)*u1:=by exact_mod_cast (Nat.mul_div_cancel' yG).symm
           have N9:(p0.1:ℤ)*cU+p0.2*cS = (T:ℤ)*u0:=by exact_mod_cast (Nat.mul_div_cancel' Rr).symm
           have uQ:(cK:ℤ) ∣ (u1:ℤ) - u0:=by
             have h1:=Nat.div_add_mod u1 cK;have h0:=Nat.div_add_mod u0 cK;refine ⟨(u1/cK:ℤ) - (u0/cK:ℤ),?_⟩;have Lg:(u1:ℤ) = (cK:ℤ)*(u1/cK:ℤ)+(dy:ℤ):=by have:=h1;rw[lK]at this;exact_mod_cast this.symm
             have Tq:(u0:ℤ) = (cK:ℤ)*(u0/cK:ℤ)+(dy:ℤ):=by have:=h0;rw[E2]at this;exact_mod_cast this.symm
             linarith only[Lg,Tq]
           rcases uQ with ⟨m,hm⟩;refine ⟨m,?_⟩;push_cast
           calc (p.1:ℤ)*cU+p.2*cS - ((p0.1:ℤ)*cU+p0.2*cS)
               = (T:ℤ)*((u1:ℤ) - u0):=by linarith only[wL,N9]
             _ = (T:ℤ)*((cK:ℤ)*m):=by rw[hm]
             _ = (cK:ℤ)*(T:ℤ)*m:=by ring
         have rF:(cS:ℤ) ∣ ((p.1:ℤ) - p0.1)*(cU:ℤ):=by
           have qG:(cS:ℤ) ∣ ((cK*T:ℕ):ℤ):=by
             exact_mod_cast (show cS ∣ cK*T from by rw[fO];exact ⟨cU*D,by ring⟩)
           have h1:=b6 qG Dd;have qB:(cS:ℤ) ∣ ((p.2:ℤ) - p0.2)*(cS:ℤ):=cf _ _;have Iw:((p.1:ℤ) - p0.1)*cU = (((p.1:ℤ)*cU+p.2*cS) - ((p0.1:ℤ)*cU+p0.2*cS)) -
               ((p.2:ℤ) - p0.2)*cS:=by ring
           rw[Iw];exact dvd_sub h1 qB
         have os:(cS:ℤ) ∣ (p.1:ℤ) - p0.1:=by exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using fj)).dvd_of_dvd_mul_right rF
         have hz:(p.1:ℤ) ≡ (p0.1:ℤ) [ZMOD (cS:ℤ)]:=Int.modEq_iff_dvd.mpr (by
             obtain⟨c,hc⟩:=os;exact ⟨-c,by linarith only[hc]⟩)
         exact Int.natCast_modEq_iff.mp hz
       let sd:Finset ℕ:=(range D).filter (fun c=>cH ((qU:O)/(q0:O)+(c:O)/(D:O)) ≤ L/(h:O))
       have sH:(gv dy).card ≤ sd.card:=by
         apply Finset.card_le_card_of_injOn (fun p=>p.1/cS)
         · intro p hp
           have px:p.1 % cS = qU:=wm p hp;rw[bf]at hp;dsimp only[gv,gf,cN]at hp;rw[aa,aa,ax,aa,am,aa,am]at hp;have z4:p.1 < q0:=hp.1.1.1.1;have Gk:p.1/cS < D:=by
             rw[Nat.div_lt_iff_lt_mul f4,cb,gI];exact z4
           have pG:p.1 = qU+(p.1/cS)*cS:=by
             have Mp:=Nat.div_add_mod p.1 cS;rw[cb cS (p.1/cS)]at Mp;omega
           have tV:(qU:O)/(q0:O)+((p.1/cS:ℕ):O)/(D:O) = (p.1:O)/(q0:O):=by
             have Fb:(p.1:O) = (qU:O)+((p.1/cS:ℕ):O)*(cS:O):=by exact_mod_cast pG
             have yA:(q0:O) = (cS:O)*(D:O):=by exact_mod_cast gI.symm
             have ty:(0:O) < (cS:O):=by exact_mod_cast f4
             rw[Fb,yA];field_simp
           rw[bf];dsimp only[sd];rw[aa,am];exact ⟨Gk,tV ▸ hp.1.2.1⟩
         · intro p1 gP p2 fA eG
           have lK:p1.1 % cS = qU:=wm p1 gP;have ul:p2.1 % cS = qU:=wm p2 fA;have oK:p1.1 = p2.1:=by
             dsimp only at eG;have h1:=Nat.div_add_mod p1.1 cS;have h2:=Nat.div_add_mod p2.1 cS;rw[eG,lK]at h1;rw[ul]at h2;omega
           rw[bf]at gP fA;dsimp only[gv,gf,cN]at gP fA;rw[aa,aa,ax,aa,am,aa,am]at gP fA;have yG:=gP.2.1;have Ej:=fA.2.1;have Pg:=gP.2.2;have Mo:=fA.2.2;have te:(q1:ℤ) ∣ (p1.2:ℤ) - p2.2:=by
             set u1:=(p1.1*cU+p1.2*cS)/T;set u2:=(p2.1*cU+p2.2*cS)/T;have wL:(p1.1:ℤ)*cU+p1.2*cS = (T:ℤ)*u1:=by exact_mod_cast (Nat.mul_div_cancel' yG).symm
             have yy:(p2.1:ℤ)*cU+p2.2*cS = (T:ℤ)*u2:=by exact_mod_cast (Nat.mul_div_cancel' Ej).symm
             have uQ:(cK:ℤ) ∣ (u1:ℤ) - u2:=by
               have h1:=Nat.div_add_mod u1 cK;have h2:=Nat.div_add_mod u2 cK;rw[Pg]at h1;rw[Mo]at h2;refine ⟨(u1/cK:ℤ) - (u2/cK:ℤ),?_⟩;have Lg:(u1:ℤ) = (cK:ℤ)*(u1/cK:ℤ)+(dy:ℤ):=by exact_mod_cast h1.symm
               have Uh:(u2:ℤ) = (cK:ℤ)*(u2/cK:ℤ)+(dy:ℤ):=by exact_mod_cast h2.symm
               linarith only[Lg,Uh]
             rcases uQ with ⟨m,hm⟩;have lm:((p1.2:ℤ) - p2.2)*(cS:ℤ) = (q1:ℤ)*(cS:ℤ)*m:=by
               have Mf:(p1.1:ℤ) = (p2.1:ℤ):=by exact_mod_cast oK
               have Aa:(T:ℤ)*(cK:ℤ) = (q1:ℤ)*(cS:ℤ):=by
                 have op:T*cK = q1*cS:=by rw[cb T cK,fO,← iS];ring
                 exact_mod_cast op
               calc ((p1.2:ℤ) - p2.2)*(cS:ℤ)
                   = ((p1.1:ℤ)*cU+p1.2*cS) - ((p2.1:ℤ)*cU+p2.2*cS):=by rw[Mf];ring
                 _ = (T:ℤ)*((u1:ℤ) - u2):=by linarith only[wL,yy]
                 _ = (T:ℤ)*((cK:ℤ)*m):=by rw[hm]
                 _ = ((T:ℤ)*(cK:ℤ))*m:=by ring
                 _ = (q1:ℤ)*(cS:ℤ)*m:=by rw[Aa]
             have uZ:(cS:ℤ) ≠ 0:=by exact_mod_cast f4.ne'
             refine ⟨m,mul_right_cancel₀ uZ ?_⟩
             linarith only[lm]
           have Lj:p1.2 < q1:=gP.1.1.2.1;have Mv:p2.2 < q1:=fA.1.1.2.1;have s4:p1.2 = p2.2:=by
             rcases te with ⟨m,hm⟩;have Jk:m = 0:=by nlinarith only[hm,Lj,Mv]
             rw[Jk,mul_zero]at hm;omega
           exact Prod.ext oK s4
       exact cd sH (fQ i5 _ _ (by positivity))
     · rw[Finset.not_nonempty_iff_eq_empty.mp ex,card_empty]
       exact Nat.zero_le _
   calc G0 dy
       = (h:O)^2*((gv dy).card:O):=rfl
     _ ≤ (h:O)^2*((⌊2*(D:O)*(L/(h:O))⌋₊:O)+1):=by gcongr;exact_mod_cast nS
     _ ≤ (h:O)^2*(2*(D:O)*(L/(h:O))+1):=by
         gcongr
         exact Nat.floor_le (by positivity)
     _ = B:=by
         simp only[B];field_simp
 let d3:Finset ℕ:=(range cK).filter (fun b=>cH ((b:O)/(cK:O)) ≤ 2*L/(h:O) ∧ (q0 ≠ q1 → b ≠ 0))
 have gG:∀ b ∈ range cK,b ∉ d3 → G0 b = 0:=by
   intro b hb mI;have Bj:gv b = ∅:=by
     rw[Finset.eq_empty_iff_forall_notMem];intro p hp;apply mI;simp only[d3,aa];refine ⟨hb,?_,?_⟩
     · simp only[gv,gf,aa]at hp
       have vC:=gp p.1 p.2 hp.2.1;have T7:((p.1*cU+p.2*cS)/T) % cK = b:=hp.2.2;have gc:cH ((b:O)/(cK:O)) = cH ((p.1:O)/(q0:O)+(p.2:O)/(q1:O)):=by
         rw[vC,T7];exact (eF _ (((p.1*cU+p.2*cS)/T)/cK:ℤ)).symm
       calc cH ((b:O)/(cK:O))
           = cH ((p.1:O)/(q0:O)+(p.2:O)/(q1:O)):=gc
         _ ≤ cH ((p.1:O)/(q0:O))+cH ((p.2:O)/(q1:O)):=jE _ _
         _ ≤ L/(h:O)+L/(h:O):=cp hp.1.2.1 hp.1.2.2
         _ = 2*L/(h:O):=by ring
     · intro ex oN
       simp only[gv,gf,aa,ax,cN]at hp;have vC:=gp p.1 p.2 hp.2.1;rw[hp.2.2,oN]at vC;simp only[Nat.cast_zero,zero_div,zero_add]at vC;set m:ℕ:=((p.1*cU+p.2*cS)/T)/cK;have wj:p.1*q1+p.2*q0 = m*q0*q1:=by
         have hr:(p.1:O)*q1+(p.2:O)*q0 = (m:O)*q0*q1:=by
           have yA:(q0:O) ≠ 0:=by exact_mod_cast h4.ne'
           have Qk:(q1:O) ≠ 0:=by exact_mod_cast py.ne'
           have:=congr_arg (fun x:O=>x*(q0:O)*(q1:O)) vC
           field_simp at this;linarith only[this]
         exact_mod_cast hr
       have rk:q0 ∣ q1:=by
         have hd:q0 ∣ p.1*q1:=by
           have:p.1*q1+p.2*q0 = q0*(m*q1):=by linarith only[wj]
           exact ⟨m*q1 - p.2,by rw[Nat.mul_sub_left_distrib,cb q0 p.2];omega⟩
         exact hp.1.1.1.2.symm.dvd_of_dvd_mul_left hd
       have r0:q1 ∣ q0:=by
         have hd:q1 ∣ p.2*q0:=by
           have:p.1*q1+p.2*q0 = q1*(m*q0):=by linarith only[wj]
           exact ⟨m*q0 - p.1,by rw[Nat.mul_sub_left_distrib,cb q1 p.1];omega⟩
         exact hp.1.1.2.2.symm.dvd_of_dvd_mul_left hd
       exact ex (bX rk r0)
   simp[G0,Bj]
 have ps:(d3.card:O) ≤ 4*(cK:O)*L/(h:O)+(if q0 = q1 then (1:O) else 0):=by
   let δ:O:=2*L/(h:O);let M:ℕ:=⌊(cK:O) * δ⌋₊;let gL:Finset ℕ:=Finset.Icc 1 M;let jF:Finset ℕ:=gL.image (fun t=>cK - t)
   have yq:d3.filter (· ≠ 0) ⊆ gL ∪ jF:=by
     intro b hb;simp only[d3,aa,am]at hb;have zS:1 ≤ b:=by omega
     have G6:b < cK:=hb.1.1;have gc:|(b:O)/(cK:O) - (round ((b:O)/(cK:O)):O)| ≤ δ:=hb.1.2.1;set m:ℤ:=round ((b:O)/(cK:O));by_cases hm:m ≤ 0
     · have Nm:(m:O) ≤ 0:=by exact_mod_cast hm
       have eD:(b:O)/(cK:O) ≤ δ:=by
         have:=(abs_le.mp gc).2;linarith only[this,Nm]
       have Tu:b ≤ M:=by
         apply Nat.le_floor
         have:=(div_le_iff₀ gs).mp eD;linarith only[this]
       exact aY _ (by simp[gL,zS,Tu])
     · have Fq:(1:O) ≤ (m:O):=by exact_mod_cast (show (1:ℤ) ≤ m by omega)
       have eD:(cK - b:O)/(cK:O) ≤ δ:=by
         have:=(abs_le.mp gc).1;have dr:(cK - b:O)/(cK:O) = 1 - (b:O)/(cK:O):=by field_simp
         rw[dr];linarith only[this,Fq]
       have T3:cK - b ≤ M:=by
         apply Nat.le_floor
         have ly:((cK - b:ℕ):O) = (cK:O) - (b:O):=bQ G6.le;rw[ly];have:=(div_le_iff₀ gs).mp eD;linarith only[this]
       refine aZ _ (av.mpr ⟨cK - b,?_,by omega⟩)
       simp only[gL,an];exact ⟨by omega,T3⟩
   have qf:((d3.filter (· ≠ 0)).card:O) ≤ 4*(cK:O)*L/(h:O):=by
     have op:(d3.filter (· ≠ 0)).card ≤ 2*M:=by
       calc (d3.filter (· ≠ 0)).card
           ≤ (gL ∪ jF).card:=aj yq
         _ ≤ gL.card+jF.card:=Finset.card_union_le _ _
         _ ≤ M+M:=by
             have Ts:gL.card = M:=by simp[gL]
             have U9:jF.card ≤ M:=by
               calc jF.card ≤ gL.card:=Finset.card_image_le
                 _ = M:=Ts
             omega
         _ = 2*M:=by ring
     calc ((d3.filter (· ≠ 0)).card:O)
         ≤ 2*(M:O):=by exact_mod_cast op
       _ ≤ 2*((cK:O) * δ):=by gcongr;exact Nat.floor_le (by positivity)
       _ = 4*(cK:O)*L/(h:O):=by simp only[δ];ring
   by_cases dd:q0 = q1
   · simp only[dd,↓reduceIte]
     have dZ:d3.card ≤ (d3.filter (· ≠ 0)).card+1:=by
       calc d3.card
           = (d3.filter (· ≠ 0)).card+(d3.filter (fun x=>¬ x ≠ 0)).card:=(Finset.card_filter_add_card_filter_not (s:=d3) (p:=(· ≠ 0))).symm
         _ ≤ (d3.filter (· ≠ 0)).card+({0}:Finset ℕ).card:=by
               gcongr
               intro b hb;simp only[aa,not_not]at hb;simp[hb.2]
         _ = (d3.filter (· ≠ 0)).card+1:=by simp
     have nw:(d3.card:O) ≤ ((d3.filter (· ≠ 0)).card:O)+1:=by exact_mod_cast dZ
     linarith only[nw,qf]
   · simp only[dd,↓reduceIte,add_zero]
     have ns:d3.filter (· ≠ 0) = d3:=by
       apply Finset.filter_true_of_mem
       intro b hb;simp only[d3,aa]at hb;exact hb.2.2 dd
     rw[← ns];exact qf
 set C0:O:=4*(cK:O)*L/(h:O)+(if q0 = q1 then (1:O) else 0);have Ab:0 ≤ C0:=by
   simp only[C0];split_ifs <;> positivity
 have C7:∑ b ∈ range cK,G0 b^2 ≤ C0*B^2:=by
   have dL:∑ b ∈ range cK,G0 b^2 = ∑ b ∈ d3,G0 b^2:=by
     symm
     apply aV (ak _ _)
     intro b hb mI;rw[gG b hb mI,zero_pow (by decide)]
   rw[dL]
   calc ∑ b ∈ d3,G0 b^2
       ≤ ∑ _b ∈ d3,B^2:=by
         apply ae
         intro b _;have h0:0 ≤ G0 b:=b7 (ca _) (bG _);exact pow_le_pow_left₀ h0 (uP b) 2
     _ = (d3.card:O)*B^2:=by rw[aG,b5]
     _ ≤ C0*B^2:=by gcongr
 clear uP gG ps d3 fj fO;have od:∀ j ∈ c9,bg ((r j:O) * ∑ b ∈ range (r j),G j b^2) ≤ (r j:O)*bg (3*(h:O)*L):=by
   intro j hj;simp only[dh,aa,al,true_and]at hj;have ex:j.val ≠ 0:=by omega
   have xJ:0 < r j:=by have:=(hr j).2;omega
   have t9:(0:O) < (r j:O):=by exact_mod_cast xJ
   have dL:∑ b ∈ range (r j),G j b^2 = (h:O)^2*(((range (r j)).filter (fun b=>
         b ∈ cN (r j) ∧ cH ((b:O)/(r j:O)) ≤ L/(h:O))).card:O):=by
     have fZ:∀ b,G j b^2 = if b ∈ cN (r j) ∧ cH ((b:O)/(r j:O)) ≤ L/(h:O)
         then (h:O)^2 else 0:=by
       intro b;simp only[G,ex,↓reduceIte];split_ifs <;> simp
     rw[show ∑ b ∈ range (r j),G j b^2 = ∑ b ∈ range (r j),if b ∈ cN (r j) ∧ cH ((b:O)/(r j:O)) ≤ L/(h:O)
             then (h:O)^2 else 0 from ad rfl (fun b _=>fZ b)]
     rw[Finset.sum_ite,aG,Finset.sum_const_zero,add_zero,b5,cb]
   have nS:((range (r j)).filter (fun b=>
         b ∈ cN (r j) ∧ cH ((b:O)/(r j:O)) ≤ L/(h:O))).card ≤
       ⌊2*(r j:O)*(L/(h:O))⌋₊ + 1:=by
     refine cd (aj ?_) (fQ (hr j).2 0 (L/(h:O)) (by positivity))
     intro b hb;simp only[aa]at hb ⊢;exact ⟨hb.1,by simpa using hb.2.2⟩
   have vi:(1:O) ≤ (r j:O)*(L/(h:O)):=by
     have Ui:(h:O)/L ≤ (r j:O):=by
       rw[hU j hj];exact gM ⟨j.val+1,by omega⟩
     have:=(div_le_iff₀ dI).mp Ui;rw[mul_div_assoc',le_div_iff₀ sm];linarith only[this]
   have so:∑ b ∈ range (r j),G j b^2 ≤ 3*(r j:O)*(h:O)*L:=by
     rw[dL]
     calc (h:O)^2*(((range (r j)).filter (fun b=>
           b ∈ cN (r j) ∧ cH ((b:O)/(r j:O)) ≤ L/(h:O))).card:O)
         ≤ (h:O)^2*((⌊2*(r j:O)*(L/(h:O))⌋₊:O)+1):=by gcongr;exact_mod_cast nS
       _ ≤ (h:O)^2*(2*(r j:O)*(L/(h:O))+1):=by gcongr;exact Nat.floor_le (by positivity)
       _ ≤ (h:O)^2*(3*(r j:O)*(L/(h:O))):=by gcongr;linarith only[vi]
       _ = 3*(r j:O)*(h:O)*L:=by field_simp
   calc bg ((r j:O) * ∑ b ∈ range (r j),G j b^2)
       ≤ bg ((r j:O)*(3*(r j:O)*(h:O)*L)):=by apply bu;gcongr
     _ = bg ((r j:O)^2*(3*(h:O)*L)):=by ring_nf
     _ = bg ((r j:O)^2)*bg (3*(h:O)*L):=bv (by positivity) _
     _ = (r j:O)*bg (3*(h:O)*L):=by rw[bw t9.le]
 let fc:Finset (Fin k → ℕ):=(bA (fun i:Fin k=>cN (q i))).filter (fun a=>
     cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧
     ∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O))
 let lb:Finset (Fin (k - 1) → ℕ):=(bA (fun j:Fin (k - 1)=>range (r j))).filter (fun b=>cH (0 + ∑ j:Fin (k - 1),(b j:O)/(r j:O)) = 0)
 let φ:(Fin k → ℕ) → (Fin (k - 1) → ℕ):=fun a j=>
   if j.val = 0 then ((a i0*cU+a i1*cS)/T) % cK else a ⟨j.val+1,by omega⟩
 have kC:∀ a ∈ fc,T ∣ (a i0*cU+a i1*cS):=by
   intro a ha;simp only[fc,aa]at ha;have C8:cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0:=ha.2.1;set m:ℤ:=round (∑ i:Fin k,(a i:O)/(q i:O));have ws:∑ i:Fin k,(a i:O)/(q i:O) = (m:O):=by
     have:|∑ i:Fin k,(a i:O)/(q i:O) - (m:O)| = 0:=C8;exact sub_eq_zero.mp (abs_eq_zero.mp this)
   set m1:ℕ:=∑ i ∈ da,a i*(c7/q i);have x7:∑ i ∈ da,(a i:O)/(q i:O) = (m1:O)/(c7:O):=by
     have xh:(0:O) < (c7:O):=by exact_mod_cast nF
     rw[eq_div_iff xh.ne',aB];simp only[m1,Nat.cast_sum,bO];apply ad rfl;intro i hi;have hd:q i ∣ c7:=ay hi;have en:(c7/q i)*q i = c7:=Nat.div_mul_cancel hd;have J3:(0:O) < (q i:O):=by have:=(hq i).2;exact_mod_cast (show 0 < q i by omega)
     have ob:((c7/q i:ℕ):O)*(q i:O) = (c7:O):=by exact_mod_cast en
     field_simp;rw[← ob];ring
   rw[nZ,x7]at ws;have lm:(((a i0*cU+a i1*cS)*c7:ℕ):ℤ) = (T:ℤ)*((m:ℤ)*(cK:ℤ)*(c7:ℤ) - (cK:ℤ)*(m1:ℤ)):=by
     have hr:((a i0*cU+a i1*cS)*c7:O) = (T:O)*((m:O)*(cK:O)*(c7:O) - (cK:O)*(m1:O)):=by
       have rZ:(q0:O) = (cS:O)*(S:O)*(T:O):=by exact_mod_cast mo
       have rj:(q1:O) = (cU:O)*(S:O)*(T:O):=by exact_mod_cast mi
       have l9:(cK:O) = (cS:O)*(cU:O)*(S:O):=by exact_mod_cast d4
       have M7:(cS:O) ≠ 0:=by exact_mod_cast f4.ne'
       have Ny:(cU:O) ≠ 0:=by exact_mod_cast iD.ne'
       have Tb:(S:O) ≠ 0:=by exact_mod_cast dY.ne'
       have R7:(T:O) ≠ 0:=by exact_mod_cast fp.ne'
       have S2:(c7:O) ≠ 0:=by exact_mod_cast nF.ne'
       rw[← e5,← fd,rZ,rj]at ws;have:=congr_arg (fun x:O=>x*((cS:O)*(cU:O)*(S:O)*(T:O)*(c7:O))) ws
       field_simp at this;rw[l9];linarith only[this]
     exact_mod_cast hr
   have q5:T ∣ (a i0*cU+a i1*cS)*c7:=by
     have hz:(T:ℤ) ∣ (((a i0*cU+a i1*cS)*c7:ℕ):ℤ):=⟨_,lm⟩;exact_mod_cast hz
   exact lQ.dvd_of_dvd_mul_right q5
 have jj:∀ a ∈ fc,φ a ∈ lb:=by
   intro a ha;have hT:=kC a ha;simp only[fc,aa,bB]at ha;simp only[lb,aa,bB];refine ⟨?_,?_⟩
   · intro j
     by_cases hj:j.val = 0
     · simp only[φ,r,hj,↓reduceIte,↓reduceDIte,am]
       exact Nat.mod_lt _ dz
     · simp only[φ,r,hj,↓reduceIte,↓reduceDIte]
       have:=ha.1 ⟨j.val+1,by omega⟩
       simp only[cN,aa]at this;exact this.1
   · have nw:∑ j:Fin (k - 1),(φ a j:O)/(r j:O) = (φ a ⟨0,by omega⟩:O)/(cK:O) + ∑ j ∈ c9,(a ⟨j.val+1,by omega⟩:O)/(r j:O):=by
       have fs:Disjoint ({⟨0,by omega⟩}:Finset (Fin (k - 1))) c9:=by simp[dh]
       have i9:({⟨0,by omega⟩}:Finset (Fin (k - 1))) ∪ c9 = univ:=by
         ext j
         simp only[bd,au,dh,aa,al,true_and,iff_true];by_cases h0:j.val = 0
         · left;exact Fin.ext h0
         · right;omega
       calc ∑ j:Fin (k - 1),(φ a j:O)/(r j:O)
           = ∑ j ∈ ({⟨0,by omega⟩}:Finset (Fin (k - 1))) ∪ c9,(φ a j:O)/(r j:O):=by rw[i9]
         _ = (φ a ⟨0,by omega⟩:O)/(r ⟨0,by omega⟩:O) + ∑ j ∈ c9,(φ a j:O)/(r j:O):=by rw[aK fs,aM]
         _ = (φ a ⟨0,by omega⟩:O)/(cK:O) + ∑ j ∈ c9,(a ⟨j.val+1,by omega⟩:O)/(r j:O):=by
               rw[sY];congr 1;apply ad rfl;intro j hj;simp only[dh,aa,al,true_and]at hj;have ex:j.val ≠ 0:=by omega
               simp[φ,ex]
     rw[zero_add,nw,← lr];have vC:=gp (a i0) (a i1) hT;have Pf:φ a ⟨0,by omega⟩ = ((a i0*cU+a i1*cS)/T) % cK:=by simp[φ]
     rw[Pf];set m0:ℕ:=((a i0*cU+a i1*cS)/T)/cK;have sF:(a i0:O)/(q0:O)+(a i1:O)/(q1:O) + ∑ i ∈ da,(a i:O)/(q i:O) = ((((a i0*cU+a i1*cS)/T) % cK:ℕ):O)/(cK:O) + ∑ i ∈ da,(a i:O)/(q i:O)+(m0:O):=by linarith only[vC]
     have sg:cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0:=ha.2.1;rw[nZ,sF]at sg;have:=eF
       (((((a i0*cU+a i1*cS)/T) % cK:ℕ):O)/(cK:O) + ∑ i ∈ da,(a i:O)/(q i:O)) (m0:ℤ)
     simpa using this.symm.trans sg
 have pl:Disjoint ({⟨0,by omega⟩}:Finset (Fin (k - 1))) c9:=by
   rw[Finset.disjoint_singleton_left,dh,aa];intro h;exact absurd h.2 (by dsimp only;omega)
 have n4:({⟨0,by omega⟩}:Finset (Fin (k - 1))) ∪ c9 = univ:=by
   ext j
   simp only[bd,au,dh,aa,al,true_and,iff_true];by_cases h0:j.val = 0
   · left;exact Fin.ext h0
   · right;omega
 have oo:∀ b:Fin (k - 1) → ℕ,∏ j:Fin (k - 1),G j (b j) = G0 (b ⟨0,by omega⟩) * ∏ j ∈ c9,G j (b j):=by
   intro b
   calc ∏ j:Fin (k - 1),G j (b j)
       = ∏ j ∈ ({⟨0,by omega⟩}:Finset (Fin (k - 1))) ∪ c9,G j (b j):=by rw[n4]
     _ = G ⟨0,by omega⟩ (b ⟨0,by omega⟩) * ∏ j ∈ c9,G j (b j):=by rw[aO pl,aN]
     _ = G0 (b ⟨0,by omega⟩) * ∏ j ∈ c9,G j (b j):=by simp[G]
 have jL:c9.card = k - 2:=by
   have iZ:=Finset.card_union_of_disjoint pl;rw[n4,Finset.card_univ,Fintype.card_fin,Finset.card_singleton]at iZ;omega
 have qY :
     ∑ a ∈ fc,(∏ i:Fin k,cX h ((a i:O)/(q i:O))) ≤
     ∑ b ∈ lb,∏ j:Fin (k - 1),G j (b j):=by
   have h7:∑ a ∈ fc,(∏ i:Fin k,cX h ((a i:O)/(q i:O))) ≤ ∑ _a ∈ fc,(h:O)^k:=ae (fun a _=>by
       have hp:∏ i:Fin k,cX h ((a i:O)/(q i:O)) ≤ ∏ _i:Fin k,(h:O):=aQ (fun i _=>dc h _) (fun i _=>eg h _)
       rwa[aP,Finset.card_univ,Fintype.card_fin]at hp)
   have rU:∑ _a ∈ fc,(h:O)^k = ∑ b ∈ lb,∑ _a ∈ fc.filter (fun a=>φ a = b),(h:O)^k:=(aC jj _).symm
   have z7:∑ b ∈ lb,∑ _a ∈ fc.filter (fun a=>φ a = b),(h:O)^k ≤ ∑ b ∈ lb,∏ j:Fin (k - 1),G j (b j):=ae (fun b _=>by
       by_cases ex:(fc.filter (fun a=>φ a = b)).Nonempty
       · obtain⟨Gi,rM⟩:=ex
         rw[aa]at rM;have k4:∏ j ∈ c9,G j (b j) = (h:O)^(k - 2):=by
           have Gq:∀ j ∈ c9,G j (b j) = (h:O):=by
             intro j hj;rw[dh,aa]at hj;have xF:j.val ≠ 0:=by omega
             have T4:b j = Gi ⟨j.val+1,by omega⟩:=by
               have:=congr_fun rM.2 j;dsimp only[φ]at this;rw[cw xF]at this;exact this.symm
             have Kn:=rM.1;dsimp only[fc]at Kn;rw[aa,bB]at Kn;dsimp only[G];rw[cw xF,T4,hU j hj.2];exact cx ⟨Kn.1 ⟨j.val+1,by omega⟩,Kn.2.2 ⟨j.val+1,by omega⟩⟩
           rw[ah rfl Gq,aP,jL]
         have kn:(fc.filter (fun a=>φ a = b)).card ≤ (gv (b ⟨0,by omega⟩)).card:=by
           apply Finset.card_le_card_of_injOn (fun a=>(a i0,a i1))
           · intro a ha
             rw[bf,aa]at ha;have Sk:=kC a ha.1;have Ja:=congr_fun ha.2 ⟨0,by omega⟩
             dsimp only[φ]at Ja;rw[cx rfl]at Ja;have wF:=ha.1;dsimp only[fc]at wF;rw[aa,bB]at wF;rw[bf];dsimp only[gv,gf];rw[aa,aa,ax];exact ⟨⟨⟨wF.1 i0,wF.1 i1⟩,wF.2.2 i0,wF.2.2 i1⟩,Sk,Ja⟩
           · intro a1 jn a2 pD hpair_eq'
             rw[bf,aa]at jn pD;funext i;by_cases h0:i.val = 0
             · rw[Fin.ext h0 (b:=i0)];exact congr_arg Prod.fst hpair_eq'
             · by_cases h1:i.val = 1
               · rw[Fin.ext h1 (b:=i1)];exact congr_arg Prod.snd hpair_eq'
               · let j:Fin (k - 1):=⟨i.val - 1,by omega⟩
                 have xF:j.val ≠ 0:=by dsimp only[j];omega
                 have qu:=congr_fun jn.2 j;have Dx:=congr_fun pD.2 j;dsimp only[φ]at qu Dx;rw[cw xF]at qu Dx;have he:a1 ⟨j.val+1,by omega⟩ = a2 ⟨j.val+1,by omega⟩:=qu.trans Dx.symm
                 have Iz:(⟨j.val+1,by omega⟩:Fin k) = i:=Fin.ext (by dsimp only[j];omega)
                 rwa[Iz]at he
         rw[oo,k4,aG,b5];dsimp only[G0];have iH:(h:O)^2*(h:O)^(k - 2) = (h:O)^k:=by rw[← cC];congr 1;omega
         have Gw:((fc.filter (fun a=>φ a = b)).card:O) ≤ ((gv (b ⟨0,by omega⟩)).card:O):=Nat.cast_le.mpr kn
         calc ((fc.filter (fun a=>φ a = b)).card:O)*(h:O)^k
             ≤ ((gv (b ⟨0,by omega⟩)).card:O)*(h:O)^k:=b4 Gw (cF sm.le k)
           _ = (h:O)^2*((gv (b ⟨0,by omega⟩)).card:O)*(h:O)^(k - 2):=by rw[← iH];ring
       · rw[Finset.not_nonempty_iff_eq_empty.mp ex,aH]
         exact ag (fun j _=>iI j (b j)))
   exact cd h7 (rU.trans_le z7)
 have S6:=dN (k:=k - 1) (by omega) r hr Bo 0 G iI;have l8 :
     ∏ j:Fin (k - 1),bg ((r j:O) * ∑ b ∈ range (r j),G j b^2) =
     bg ((cK:O) * ∑ b ∈ range cK,G0 b^2) *
     ∏ j ∈ c9,bg ((r j:O) * ∑ b ∈ range (r j),G j b^2):=by
   calc ∏ j:Fin (k - 1),bg ((r j:O) * ∑ b ∈ range (r j),G j b^2)
       = ∏ j ∈ ({⟨0,by omega⟩}:Finset (Fin (k - 1))) ∪ c9,bg ((r j:O) * ∑ b ∈ range (r j),G j b^2):=by rw[n4]
     _ = bg ((r ⟨0,by omega⟩:O) * ∑ b ∈ range (r ⟨0,by omega⟩),G ⟨0,by omega⟩ b^2) * ∏ j ∈ c9,bg ((r j:O) * ∑ b ∈ range (r j),G j b^2):=by rw[aO pl,aN]
     _ = bg ((cK:O) * ∑ b ∈ range cK,G0 b^2) * ∏ j ∈ c9,bg ((r j:O) * ∑ b ∈ range (r j),G j b^2):=by rw[sY];simp only[G,↓reduceIte]
 have sN :
     bg ((cK:O) * ∑ b ∈ range cK,G0 b^2) ≤ (cK:O)*bg (C0/(cK:O))*B:=by
   calc bg ((cK:O) * ∑ b ∈ range cK,G0 b^2)
       ≤ bg ((cK:O)*(C0*B^2)):=by apply bu;gcongr
     _ = bg (((cK:O)*B)^2*(C0/(cK:O))):=by
           congr 1
           have F1:(cK:O) ≠ 0:=gs.ne';field_simp[F1]
     _ = bg (((cK:O)*B)^2)*bg (C0/(cK:O)):=bv (ca _) _
     _ = (cK:O)*B*bg (C0/(cK:O)):=by rw[bw (b7 gs.le oz)]
     _ = (cK:O)*bg (C0/(cK:O))*B:=by ring
 have oj :
     ∏ j ∈ c9,bg ((r j:O) * ∑ b ∈ range (r j),G j b^2) ≤ (∏ j ∈ c9,(r j:O))*(bg (3*(h:O)*L))^(k - 2):=by
   calc ∏ j ∈ c9,bg ((r j:O) * ∑ b ∈ range (r j),G j b^2)
       ≤ ∏ j ∈ c9,((r j:O)*bg (3*(h:O)*L)):=aQ (fun _ _=>bz _) od
     _ = (∏ j ∈ c9,(r j:O))*(∏ _j ∈ c9,bg (3*(h:O)*L)):=a6
     _ = (∏ j ∈ c9,(r j:O))*(bg (3*(h:O)*L))^(k - 2):=by rw[aP,jL]
 have rp :
     (T:O)*(D:O)*(cK:O)*(∏ j ∈ c9,(r j:O)) = ∏ i:Fin k,(q i:O):=by
   have k4:∏ j ∈ c9,(r j:O) = ∏ i ∈ da,(q i:O):=by
     apply Finset.prod_bij (fun j hj=>(⟨j.val+1,by
       simp only[dh,aa,al,true_and]at hj;omega⟩:Fin k))
     · intro j hj
       simp only[dh,aa,al,true_and]at hj;simp only[dk,aa,al,true_and];omega
     · intro j₁ _ j₂ _ dd
       have hv:=congr_arg Fin.val dd;simp only at hv;exact Fin.ext (by omega)
     · intro i hi
       simp only[dk,aa,al,true_and]at hi;refine ⟨⟨i.val - 1,by omega⟩,by simp[dh];omega,?_⟩
       apply Fin.ext;simp only;omega
     · intro j hj
       simp only[dh,aa,al,true_and]at hj;rw[hU j hj]
   have fs:Disjoint ({i0,i1}:Finset (Fin k)) da:=by
     rw[aX];intro i hi ht;simp only[ar,au]at hi;simp only[dk,aa,al,true_and]at ht;rcases hi with rfl | rfl <;> simp only[lu,iJ]at ht <;> omega
   have i9:({i0,i1}:Finset (Fin k)) ∪ da = univ:=by
     ext i
     simp only[bd,ar,au,dk,aa,al,true_and,iff_true];by_cases h0:i.val = 0
     · left;left;exact Fin.ext h0
     · by_cases h1:i.val = 1
       · left;right;exact Fin.ext h1
       · right;omega
   have K4:T*D*cK = q0*q1:=by
     calc T*D*cK = T*D*(cS*cU*S):=by rw[d4]
       _ = (cS*D)*(cU*(S*T)):=by ring
       _ = (cS*D)*(cU*D):=by rw[jW]
       _ = q0*q1:=by rw[gI,iS]
   have Ch:(T:O)*(D:O)*(cK:O) = (q0:O)*(q1:O):=by exact_mod_cast K4
   rw[k4,Ch]
   calc (q0:O)*(q1:O) * ∏ i ∈ da,(q i:O)
       = (∏ i ∈ ({i0,i1}:Finset (Fin k)),(q i:O)) * ∏ i ∈ da,(q i:O):=by rw[Finset.prod_pair Fw]
     _ = ∏ i ∈ ({i0,i1}:Finset (Fin k)) ∪ da,(q i:O):=(aO fs).symm
     _ = ∏ i:Fin k,(q i:O):=by rw[i9]
 have wz:(1/((univ.lcm r:ℕ):O)) = (T:O)/((univ.lcm q:ℕ):O):=by
   have J7:(0:O) < ((univ.lcm r:ℕ):O):=by
     have nl:∀ s:Finset (Fin (k - 1)),(∀ j ∈ s,0 < r j) → 0 < s.lcm r:=by
       intro s;induction s using Finset.induction_on with
       | empty=>intro _;simp
       | @insert a s ha ih=>
         intro hs;rw[Finset.lcm_insert];exact bK (Nat.lcm_ne_zero (hs a (ba a s)).ne'
           (ih (fun j hj=>hs j (a9 hj))).ne')
     exact_mod_cast nl univ (fun j _=>by have:=(hr j).2;omega)
   have u3:((univ.lcm q:ℕ):O) = (T:O)*((univ.lcm r:ℕ):O):=by exact_mod_cast mE
   rw[u3];field_simp
 calc ∑ a ∈ fc,(∏ i:Fin k,cX h ((a i:O)/(q i:O)))
     ≤ ∑ b ∈ lb,∏ j:Fin (k - 1),G j (b j):=qY
   _ ≤ (1/((univ.lcm r:ℕ):O)) * ∏ j:Fin (k - 1),bg ((r j:O) * ∑ b ∈ range (r j),G j b^2):=S6
   _ = (T:O)/((univ.lcm q:ℕ):O)*(bg ((cK:O) * ∑ b ∈ range cK,G0 b^2) * ∏ j ∈ c9,bg ((r j:O) * ∑ b ∈ range (r j),G j b^2)):=by rw[wz,l8]
   _ ≤ (T:O)/((univ.lcm q:ℕ):O)*(((cK:O)*bg (C0/(cK:O))*B)*((∏ j ∈ c9,(r j:O))*(bg (3*(h:O)*L))^(k - 2))):=by
         apply b3
         · exact cm sN oj
             (ag (fun _ _=>bz _))
             (b7 (b7 gs.le (bz _)) oz)
         · exact co (bG _) (bG _)
   _ = (1/((univ.lcm q:ℕ):O))*((T:O)*(D:O)*(cK:O)*(∏ j ∈ c9,(r j:O)))*(bg (3*(h:O)*L))^(k - 2)*(h:O)*bg (C0/(cK:O))*(2*L+(h:O)/(D:O)):=by simp only[B];ring
   _ = (1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*(bg (3*(h:O)*L))^(k - 2)*(h:O)*bg ((4*(cK:O)*L/(h:O)+if q0 = q1 then 1 else 0)/(cK:O))*(2*L+(h:O)/(D:O)):=by rw[rp]
end g3
lemma dF {k:ℕ} (hk:3 ≤ k) (q:Fin k → ℕ)
 (hq:∀ i:Fin k,Squarefree (q i) ∧ 1 < q i)
 (eW:∀ p:ℕ,p.Prime → p ∣ (univ.lcm q) → ∃ i j:Fin k,i ≠ j ∧ p ∣ q i ∧ p ∣ q j)
 {h:ℕ} (hh:2 ≤ h) {L:O} (hL:1 ≤ L)
 (gM:∀ i:Fin k,(h:O)/L ≤ (q i:O)) :
 let q0:=q ⟨0,by omega⟩
 let q1:=q ⟨1,by omega⟩
 let D:=bM q0 q1;let S:=bM D ((univ.filter (fun i:Fin k=>2 ≤ i.val)).lcm q)
 let cK:=(q0/D)*(q1/D)*S;∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
     (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
   (∏ i:Fin k,cX h ((a i:O)/(q i:O))) ≤
   (1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*(bg (3*(h:O)*L))^(k - 2)*(h:O)*bg ((4*(cK:O)*L/(h:O)+if q0 = q1 then 1 else 0)/(cK:O))*(2*L+(h:O)/(D:O)):=by
 simpa only[g3.dJ]using
  g3.dF hk q hq eW hh hL gM
namespace g5
private def cX (h:ℕ) (θ:O):O:=if cH θ = 0 then (h:O) else min (h:O) (1/cH θ)
private lemma dJ (h:ℕ) (θ:O):cX h θ = OMA.c1.cX h θ:=OMA.c1.dJ h θ
private abbrev fu:=ej
private abbrev cY:=@fq
private lemma dc (h:ℕ) (θ:O):0 ≤ cX h θ:=by simpa only[dJ]using OMA.c1.dc h θ
private lemma eg (h:ℕ) (θ:O):cX h θ ≤ (h:O):=by simpa only[dJ]using OMA.c1.eg h θ
private lemma dT {q h:ℕ} (hq:2 ≤ q) (hh:1 ≤ h) :
 ∑ a ∈ Ico 1 q,cX h ((a:O)/(q:O))^2 ≤ 8*(q:O)*min (q:O) (h:O):=by
 simpa only[dJ]using OMA.c1.dT hq hh
private lemma dF {k:ℕ} (hk:3 ≤ k) (q:Fin k → ℕ)
 (hq:∀ i:Fin k,Squarefree (q i) ∧ 1 < q i)
 (eW:∀ p:ℕ,p.Prime → p ∣ (univ.lcm q) → ∃ i j:Fin k,i ≠ j ∧ p ∣ q i ∧ p ∣ q j)
 {h:ℕ} (hh:2 ≤ h) {L:O} (hL:1 ≤ L)
 (gM:∀ i:Fin k,(h:O)/L ≤ (q i:O)) :
 let q0:=q ⟨0,by omega⟩
 let q1:=q ⟨1,by omega⟩
 let D:=bM q0 q1;let S:=bM D ((univ.filter (fun i:Fin k=>2 ≤ i.val)).lcm q)
 let cK:=(q0/D)*(q1/D)*S;∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
     (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
   (∏ i:Fin k,cX h ((a i:O)/(q i:O))) ≤
   (1/((univ.lcm q:ℕ):O))*(∏ i:Fin k,(q i:O))*(bg (3*(h:O)*L))^(k - 2)*(h:O)*bg ((4*(cK:O)*L/(h:O)+if q0 = q1 then 1 else 0)/(cK:O))*(2*L+(h:O)/(D:O)):=by
 simpa only[dJ]using
  OMA.c1.dF hk q hq eW hh hL gM
private lemma mn (n:ℕ) (x:O) (hx:0 ≤ x) :
 1+(n:O)*x ≤ (1+x)^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw[cy];push_cast;have h1:(1+(n:O)*x)*(1+x) = 1+((n:O)+1)*x+(n:O)*x^2:=by ring
   have h2:0 ≤ (n:O)*x^2:=by positivity
   calc 1+((n:O)+1)*x
       ≤ 1+((n:O)+1)*x+(n:O)*x^2:=by linarith only[h2]
     _ = (1+(n:O)*x)*(1+x):=h1.symm
     _ ≤ (1+x)^n*(1+x):=b4 ih (by linarith only[hx])
private lemma mS (M:O) (T:ℕ) (_Sp:0 ≤ M) (hT:1 ≤ T) (c:ℤ) :
 ((Icc (-(⌊M⌋:ℤ)) (⌊M⌋:ℤ)).filter (fun n:ℤ=>(T:ℤ) ∣ n - c)).card ≤ Nat.floor (2*M/(T:O))+1:=by
 set S:=(Icc (-(⌊M⌋:ℤ)) (⌊M⌋:ℤ)).filter (fun n:ℤ=>(T:ℤ) ∣ n - c)
 by_cases ex:S.Nonempty
 · set a:=S.min' ex
   have eK:a ∈ S:=Finset.min'_mem S ex;have Mj:-(⌊M⌋:ℤ) ≤ a ∧ a ≤ (⌊M⌋:ℤ):=an.mp (aa.mp eK).1;have vp:(T:ℤ) ∣ a - c:=(aa.mp eK).2;have lx:(0:ℤ) < (T:ℤ):=by exact_mod_cast (by omega:0 < T)
   have Ew:Set.InjOn (fun n:ℤ=>((n - a)/(T:ℤ)).toNat) (S:Set ℤ):=by
     intro x hx y hy hxy;dsimp only at hxy;have R3:a ≤ x:=Finset.min'_le S x hx;have Up:a ≤ y:=Finset.min'_le S y hy;have Jt:(T:ℤ) ∣ x - a:=by
       have:=dvd_sub (aa.mp hx).2 vp;rwa[show (x - c) - (a - c) = x - a by ring]at this
     have Ke:(T:ℤ) ∣ y - a:=by
       have:=dvd_sub (aa.mp hy).2 vp;rwa[show (y - c) - (a - c) = y - a by ring]at this
     have Fl:0 ≤ (x - a)/(T:ℤ):=Int.ediv_nonneg (by omega) lx.le;have Jd:0 ≤ (y - a)/(T:ℤ):=Int.ediv_nonneg (by omega) lx.le;have hq:(x - a)/(T:ℤ) = (y - a)/(T:ℤ):=by rw[← Int.toNat_of_nonneg Fl,← Int.toNat_of_nonneg Jd,hxy]
     have ip:x - a = (T:ℤ)*((x - a)/(T:ℤ)):=(Int.mul_ediv_cancel' Jt).symm;have P5:y - a = (T:ℤ)*((y - a)/(T:ℤ)):=(Int.mul_ediv_cancel' Ke).symm;rw[hq]at ip;omega
   have Ca:Set.MapsTo (fun n:ℤ=>((n - a)/(T:ℤ)).toNat) (S:Set ℤ)
       (range (Nat.floor (2*M/(T:O))+1):Set ℕ):=by
     intro x hx;have R3:a ≤ x:=Finset.min'_le S x hx;have Nr:-(⌊M⌋:ℤ) ≤ x ∧ x ≤ (⌊M⌋:ℤ):=an.mp (aa.mp hx).1;have vb:x - a ≤ 2*(⌊M⌋:ℤ):=by omega
     have Gc:0 ≤ (x - a)/(T:ℤ):=Int.ediv_nonneg (by omega) lx.le;have yp:(((x - a)/(T:ℤ)).toNat:O) ≤ 2*M/(T:O):=by
       have fp:(0:O) < (T:O):=by exact_mod_cast (by omega:0 < T)
       have en:(T:ℤ)*((x - a)/(T:ℤ)) ≤ x - a:=by
         have h1:=Int.mul_ediv_add_emod (x - a) (T:ℤ);have h2:=Int.emod_nonneg (x - a) lx.ne';omega
       have ob:(((x - a)/(T:ℤ)).toNat:O)*(T:O) ≤ ((x - a:ℤ):O):=by
         have h1:(((x - a)/(T:ℤ)).toNat:ℤ)*(T:ℤ) ≤ x - a:=by rw[Int.toNat_of_nonneg Gc,cb];exact en
         exact_mod_cast h1
       have za:((⌊M⌋:ℤ):O) ≤ M:=Int.floor_le M;have Ck:((x - a:ℤ):O) ≤ 2*M:=by
         have:((x - a:ℤ):O) ≤ 2*((⌊M⌋:ℤ):O):=by exact_mod_cast vb
         linarith only[this,za]
       rw[le_div_iff₀ fp];exact cd ob Ck
     simp only[bf,am];have:=Nat.le_floor yp;omega
   calc S.card ≤ (range (Nat.floor (2*M/(T:O))+1)).card:=
         Finset.card_le_card_of_injOn _ Ca Ew
     _ = Nat.floor (2*M/(T:O))+1:=Finset.card_range _
 · rw[Finset.not_nonempty_iff_eq_empty.mp ex,Finset.card_empty];omega
private lemma fa (M:O) (hM:1 ≤ M) :
 ((Icc (-(⌊M⌋:ℤ)) (⌊M⌋:ℤ)).card:O) ≤ 3*M:=by
 have Ml:0 ≤ ⌊M⌋:=Int.floor_nonneg.mpr (by linarith only[hM]);have e1:(Icc (-(⌊M⌋:ℤ)) (⌊M⌋:ℤ)).card = (2 * ⌊M⌋ + 1).toNat:=by rw[Int.card_Icc];congr 1;omega
 have x0:((Icc (-(⌊M⌋:ℤ)) (⌊M⌋:ℤ)).card:O) = 2*((⌊M⌋:ℤ):O)+1:=by
   rw[e1];have:((2 * ⌊M⌋ + 1).toNat:ℤ) = 2 * ⌊M⌋ + 1:=Int.toNat_of_nonneg (by omega);exact_mod_cast this
 rw[x0];linarith only[hM,Int.floor_le M]
private lemma fr (g:ℕ → O) {a b:ℕ} (dm:bC a b)
 (hg:∀ u v,bC u v → g (u*v) = g u*g v) :
 ∑ x ∈ (a*b).divisors,g x = (∑ u ∈ a.divisors,g u)*(∑ v ∈ b.divisors,g v):=by
 rw[Finset.sum_mul_sum,← Finset.sum_product'];have dZ:∀ x:ℕ,x ∣ a*b → x = bM x a*bM x b:=by
  intro x Er;have N3:bC (bM x a) (bM x b):=(dm.coprime_dvd_left (bI x a)).coprime_dvd_right (bI x b);apply bX
  · by_cases sb:x = 0
    · subst sb
      have:a = 0 ∨ b = 0:=mul_eq_zero.mp (Nat.eq_zero_of_zero_dvd Er);rcases this with rfl | rfl <;> simp
    · have oI:bM x a ∣ x:=bJ x a
      have ts:bM x a ∣ a:=bI x a;have mZ:0 < bM x a:=bP a (bK sb);set g1:=bM x a;set g2:=bM x b;set y:=x/g1;have ip:x = g1*y:=(Nat.mul_div_cancel' oI).symm;have zp:a = g1*(a/g1):=(Nat.mul_div_cancel' ts).symm;have kS:y ∣ (a/g1)*b:=by
       have h1:g1*y ∣ g1*((a/g1)*b):=by rw[← cv,← zp,← ip];exact Er
       exact (Nat.mul_dvd_mul_iff_left mZ).mp h1
      have wU:bC y (a/g1):=by
       rw[Nat.coprime_iff_gcd_eq_one];have N8:g1*bM y (a/g1) ∣ x:=by
        have h1:g1*bM y (a/g1) ∣ g1*y:=cn g1 (bJ _ _);rwa[← ip]at h1
       have Mh:g1*bM y (a/g1) ∣ a:=by
        have h1:g1*bM y (a/g1) ∣ g1*(a/g1):=cn g1 (bI _ _);rwa[← zp]at h1
       have eD:g1*bM y (a/g1) ≤ g1*1:=by simpa using bU mZ (bY N8 Mh)
       have fD:0 < bM y (a/g1):=bP _ (Nat.div_pos (bU (bK sb) oI) mZ);have:=Nat.le_of_mul_le_mul_left eD mZ;omega
      have wa:y ∣ b:=wU.dvd_of_dvd_mul_left kS;have tg:y ∣ g2:=bY (by rw[ip];exact cf _ _) wa;have Aj:g1*y ∣ g1*g2:=cn g1 tg;rwa[← ip]at Aj
  · exact N3.mul_dvd_of_dvd_of_dvd (bJ x a) (bJ x b)
 refine a7
  (fun x _=>(bM x a,bM x b))
  ?_ ?_ ?_ ?_
 · intro x hx
   have ex:=(bD.mp hx).2;exact ax.mpr
    ⟨bD.mpr ⟨bI x a,left_ne_zero_of_mul ex⟩,bD.mpr ⟨bI x b,right_ne_zero_of_mul ex⟩⟩
 · intro x1 sP x2 wD dd
   have h1:=dZ x1 (bD.mp sP).1;have h2:=dZ x2 (bD.mp wD).1;have Ru:bM x1 a = bM x2 a:=cg Prod.fst dd;have R1:bM x1 b = bM x2 b:=cg Prod.snd dd;rw[h1,h2,Ru,R1]
 · intro ⟨u,v⟩ hp
   have xY:=bD.mp (ax.mp hp).1;have Jw:=bD.mp (ax.mp hp).2;refine ⟨u*v,bD.mpr ⟨mul_dvd_mul xY.1 Jw.1,mul_ne_zero xY.2 Jw.2⟩,?_⟩;have Tj:bC v a:=dm.symm.coprime_dvd_left Jw.1;have Eh:bC u b:=dm.coprime_dvd_left xY.1;ext
   · dsimp only
     exact bX
      ((Tj.symm.coprime_dvd_left (bI (u*v) a)).dvd_of_dvd_mul_right (bJ (u*v) a))
      (bY (ce u v) xY.1)
   · dsimp only
     exact bX
      ((Eh.symm.coprime_dvd_left (bI (u*v) b)).dvd_of_dvd_mul_left (bJ (u*v) b))
      (bY (cf v u) Jw.1)
 · intro x hx
   have N3:bC (bM x a) (bM x b):=(dm.coprime_dvd_left (bI x a)).coprime_dvd_right (bI x b);conv_lhs=>rw[dZ x (bD.mp hx).1]
   exact hg _ _ N3
private lemma ks {Q:ℕ} (hQ:Squarefree Q) :
 ∑ T ∈ Q.divisors,((T:O)/(T.totient:O)^2) ≤ (cI Q)^2:=by
 have kv:=cY hQ (fun T=>(T:O)/(T.totient:O)^2)
  (by simp) (by intro a b _ dm;rw[bV dm];push_cast;ring)
 rw[kv,cT hQ,← Finset.prod_pow];apply aQ (fun _ _=>by positivity)
 intro p hp;have eM:p.Prime:=bF hp;have fA:(2:O) ≤ (p:O):=by exact_mod_cast eM.two_le
 have fx:(0:O) < (p:O) - 1:=by linarith only[fA]
 have nY:(p.totient:O) = (p:O) - 1:=by rw[Nat.totient_prime eM,bQ eM.one_le,bR]
 rw[nY];have jf:((p:O)/((p:O) - 1))^2 - (1+(p:O)/((p:O) - 1)^2) = ((p:O) - 1)/((p:O) - 1)^2:=by field_simp[fx.ne'];ring
 linarith only[jf,(by positivity:0 ≤ ((p:O) - 1)/((p:O) - 1)^2)]
private lemma md {Q k:ℕ} (hQ:Squarefree Q) :
 ∑ d ∈ Q.divisors,(1/(d:O))*(∑ q ∈ d.divisors,(q:O)/(q.totient:O))^k*(∑ S ∈ d.divisors,((S:O)/(S.totient:O))^2) ≤
 (cI Q)^(5*3^k):=by
 set f1:ℕ → O:=fun d=>∑ q ∈ d.divisors,(q:O)/(q.totient:O)
 set f2:ℕ → O:=fun d=>∑ S ∈ d.divisors,((S:O)/(S.totient:O))^2
 have qs:=cY hQ
  (fun d=>(1/(d:O))*f1 d^k*f2 d)
  (by simp[f1,f2])
  (by
    intro a b _ dm;have qu:f1 (a*b) = f1 a*f1 b:=fr (fun x=>(x:O)/(x.totient:O)) dm
      (fun u v rE=>by rw[bV rE];push_cast;ring)
    have Dx:f2 (a*b) = f2 a*f2 b:=fr (fun x=>((x:O)/(x.totient:O))^2) dm
      (fun u v rE=>by rw[bV rE];push_cast;ring)
    rw[qu,Dx,cB];push_cast;ring)
 rw[qs,cT hQ,← Finset.prod_pow];apply aQ (fun _ _=>by positivity)
 intro p hp;have eM:p.Prime:=bF hp;have fA:(2:O) ≤ (p:O):=by exact_mod_cast eM.two_le
 have fx:(0:O) < (p:O) - 1:=by linarith only[fA]
 have nY:(p.totient:O) = (p:O) - 1:=by rw[Nat.totient_prime eM,bQ eM.one_le,bR]
 set x:O:=1/((p:O) - 1);have r2:0 < x:=by positivity
 have uc:x ≤ 1:=by rw[div_le_one fx];linarith only[fA]
 have Lw:(p:O)/((p:O) - 1) = 1+x:=by simp only[x];field_simp[fx.ne'];ring
 have Gb:f1 p = 2+x:=by
   simp only[f1,eM.divisors,Finset.sum_pair eM.ne_one.symm,bR,Nat.totient_one,div_one,nY,Lw];ring
 have I7:f2 p = 1+(1+x)^2:=by
   simp only[f2,eM.divisors,Finset.sum_pair eM.ne_one.symm,bR,Nat.totient_one,div_one,one_pow,nY,Lw]
 have Kc:1/(p:O) ≤ x:=by simp only[x];exact cj (by norm_num) fx (by linarith only[])
 have h1:(2+x)^k ≤ (3:O)^k:=pow_le_pow_left₀ (by linarith only[r2]) (by linarith only[uc]) k;have h2:1+(1+x)^2 ≤ 5:=by nlinarith only[r2,uc]
 rw[Gb,I7,Lw]
 calc 1+1/(p:O)*(2+x)^k*(1+(1+x)^2)
     ≤ 1+x*(3:O)^k*5:=by gcongr
   _ = 1+((5*3^k:ℕ):O)*x:=by push_cast;ring
   _ ≤ (1+x)^(5*3^k):=mn (5*3^k) x r2.le
private lemma gX {k:ℕ} (hk:1 ≤ k) :
 let α:=1/(64*(k:O));let ji:=1/(α * bh 2)+1;0 < ji ∧ ∀ h:ℕ,2 ≤ h → ((Nat.log 2 h+1:ℕ):O) ≤ ji*(h:O) ^ α:=by
 have jK:(0:O) < (k:O):=by exact_mod_cast hk
 have st:0 < 1/(64*(k:O)):=by positivity
 have D9:0 < bh 2:=Real.log_pos (by norm_num);refine ⟨by positivity,?_⟩;intro h hh;have c2:(0:O) < (h:O):=by exact_mod_cast (by omega:0 < h)
 have gz:(1:O) ≤ (h:O):=by exact_mod_cast (by omega:1 ≤ h)
 set j:=Nat.log 2 h;set α:O:=1/(64*(k:O));have vT:(2:O)^j ≤ (h:O):=by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
 have Jh:bi ((j:O)*(α * bh 2)) ≤ (h:O) ^ α:=by
   rw[show (j:O)*(α * bh 2) = bh ((2:O)^j) * α by rw[Real.log_pow];ring]
   calc bi (bh ((2:O)^j) * α)
       = ((2:O)^j) ^ α:=(Real.rpow_def_of_pos (by positivity) α).symm
     _ ≤ (h:O) ^ α:=br (by positivity) vT st.le
 have F7:(j:O)*(α * bh 2) ≤ (h:O) ^ α:=cd (by linarith only[Real.add_one_le_exp ((j:O)*(α * bh 2))]) Jh;have I9:(j:O) ≤ (1/(α * bh 2))*(h:O) ^ α:=by
   have fD:0 < α * bh 2:=by positivity
   calc (j:O) = (1/(α * bh 2))*((j:O)*(α * bh 2)):=by field_simp[fD.ne']
     _ ≤ (1/(α * bh 2))*(h:O) ^ α:=b3 F7 (by positivity)
 have vi:(1:O) ≤ (h:O) ^ α:=bt gz st.le;push_cast;linarith only[I9,vi]
private lemma lX {r:ℕ} (hr:2 ≤ r) (q:Fin (2*r) → ℕ)
 (wi:∀ i,Squarefree (q i) ∧ 1 < q i)
 (eW:∀ p:ℕ,p.Prime → p ∣ univ.lcm q → ∃ i j,i ≠ j ∧ p ∣ q i ∧ p ∣ q j)
 {B:O} (Ce:0 < B) (gM:∀ i,B ≤ (q i:O))
 (F4:¬ cQ q) :
 (∃ i0 i1 i2:Fin (2*r),i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧ q i0 = q i1 ∧ q i1 = q i2) ∨
 (∃ i0 i1:Fin (2*r),i0 ≠ i1 ∧ q i0 ≠ q i1 ∧B^(1/((2*r - 1:ℕ):O)) ≤ (bM (q i0) (q i1):O)):=by
 by_cases r8:∃ i0 i1 i2:Fin (2*r),i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧ q i0 = q i1 ∧ q i1 = q i2
 · exact Or.inl r8
 · right
   have vs:∃ i0:Fin (2*r),∀ j:Fin (2*r),j ≠ i0 → q j ≠ q i0:=by
    by_contra hno_uniq
    push Not at hno_uniq
    have kn:∀ v ∈ univ.image q,(univ.filter (fun i:Fin (2*r)=>q i = v)).card = 2:=by
     intro v hv;obtain⟨i0,_,Kh⟩:=av.mp hv;obtain⟨j0,zQ,Bn⟩:=hno_uniq i0;have So:2 ≤ (univ.filter (fun i:Fin (2*r)=>q i = v)).card:=by
      have dr:({i0,j0}:Finset (Fin (2*r))) ⊆ univ.filter (fun i=>q i = v):=by
       intro x hx;simp only[ar,au]at hx;rcases hx with rfl | rfl <;> simp[Kh,Bn]
      calc 2 = ({i0,j0}:Finset (Fin (2*r))).card:=(Finset.card_pair zQ.symm).symm
        _ ≤ _:=aj dr
     have xf:(univ.filter (fun i:Fin (2*r)=>q i = v)).card ≤ 2:=by
      by_contra hgt2
      obtain⟨s,r4,wQ⟩:=Finset.exists_subset_card_eq (by omega:3 ≤ (univ.filter (fun i:Fin (2*r)=>q i = v)).card)
      obtain⟨a,b,c,go,Si,S4,u5⟩:=Finset.card_eq_three.mp wQ;have ha:=(aa.mp (r4 (show a ∈ s by rw[u5];simp))).2
      have hb:=(aa.mp (r4 (show b ∈ s by rw[u5];simp))).2
      have hc:=(aa.mp (r4 (show c ∈ s by rw[u5];simp))).2
      exact r8 ⟨a,b,c,go,Si,S4,ha.trans hb.symm,hb.trans hc.symm⟩
     omega
    have tj:(univ.image q).card = r:=by
     have h1:∑ v ∈ univ.image q,(univ.filter (fun i:Fin (2*r)=>q i = v)).card = 2*r:=by simpa[Fintype.card_fin]using (Finset.card_eq_sum_card_image q univ).symm
     have h2:∑ v ∈ univ.image q,(univ.filter (fun i:Fin (2*r)=>q i = v)).card = 2*(univ.image q).card:=by
      calc _ = ∑ _v ∈ univ.image q,2:=ad rfl kn
        _ = 2*(univ.image q).card:=by simp[cb]
     omega
    let rX:Fin r ≃ (univ.image q):=(Fintype.equivFinOfCardEq (by simp[tj])).symm;have tJ:∀ j:Fin r,∃ f:Fin 2 ≃ {i:Fin (2*r) // q i = (rX j).val},True:=by
      intro j;refine ⟨(Fintype.equivFinOfCardEq ?_).symm,trivial⟩;rw[Fintype.card_subtype];exact kn (rX j).val (rX j).property
    choose ePair _ using tJ
    let φ:Fin r × Fin 2 → Fin (2*r):=fun p=>(ePair p.1 p.2).val
    have mW:Function.Injective φ:=by
      intro p1 p2 hp;have hv:(rX p1.1).val = (rX p2.1).val:=by rw[← (ePair p1.1 p1.2).property,← (ePair p2.1 p2.2).property];exact cg q hp
      have hj:p1.1 = p2.1:=rX.injective (Subtype.ext hv);rcases p1 with ⟨j1,b1⟩;rcases p2 with ⟨j2,b2⟩;dsimp only at hj;subst hj;exact cg (j1,·) ((ePair j1).injective (Subtype.ext hp))
    have lj:Function.Bijective φ:=(Fintype.bijective_iff_injective_and_card φ).mpr ⟨mW,by simp[Fintype.card_prod,Fintype.card_fin,cb]⟩
    apply F4
    refine ⟨(Equiv.ofBijective φ lj).symm,?_,?_⟩
    · intro j;change q (φ (j,0)) = q (φ (j,1))
      rw[(ePair j 0).property,(ePair j 1).property]
    · intro j1 j2 ex;change q (φ (j1,0)) ≠ q (φ (j2,0))
      rw[(ePair j1 0).property,(ePair j2 0).property];intro dd;exact ex (rX.injective (Subtype.ext dd))
   obtain⟨i0,wu⟩:=vs;have v2:Squarefree (q i0):=(wi i0).1;have gR:0 < q i0:=by have:=(wi i0).2;omega
   have mu:q i0 ∣ ∏ j ∈ univ.erase i0,bM (q i0) (q j):=by
     conv_lhs=>rw[← bH v2]
     apply Finset.prod_primes_dvd
     · intro p hp;exact (bF hp).prime
     · intro p hp
       have eM:=bF hp;have vD:=Nat.dvd_of_mem_primeFactors hp;obtain⟨ia,ib,zR,wH,C4⟩:=eW p eM (b6 vD (ay (al i0)));have G5:∃ j ∈ univ.erase i0,p ∣ q j:=by
         by_cases h1:ia = i0
         · exact ⟨ib,ap.mpr ⟨fun h2=>zR (h1.trans h2.symm),al _⟩,C4⟩
         · exact ⟨ia,ap.mpr ⟨h1,al _⟩,wH⟩
       obtain⟨j,C5,Dj⟩:=G5;exact b6 (bY vD Dj) (a8 _ C5)
   have vS:(q i0:O) ≤ ∏ j ∈ univ.erase i0,(bM (q i0) (q j):O):=by
     have tn:0 < ∏ j ∈ univ.erase i0,bM (q i0) (q j):=Finset.prod_pos fun j _=>bP _ gR
     exact_mod_cast bU tn mu
   set ds:=B^(1/((2*r - 1:ℕ):O));have zT:∃ i1 ∈ univ.erase i0,ds ≤ (bM (q i0) (q i1):O):=by
     by_contra hno;push Not at hno
     have qt:(univ.erase i0).card = 2*r - 1:=by simp[Finset.card_erase_of_mem,Fintype.card_fin]
     have tN:∏ j ∈ univ.erase i0,(bM (q i0) (q j):O) < ds^(2*r - 1):=by
       calc _ < ∏ _j ∈ univ.erase i0,ds:=Finset.prod_lt_prod_of_nonempty
               (fun j _=>by exact_mod_cast bP _ gR) hno
               (Finset.card_pos.mp (by rw[qt];omega))
         _ = ds^(2*r - 1):=by simp[qt]
     have It:ds^(2*r - 1) = B:=by
       simp only[ds];rw[← bn _ (2*r - 1),← bk Ce.le,one_div_mul_cancel (by exact_mod_cast (by omega:2*r - 1 ≠ 0)),Real.rpow_one]
     linarith only[gM i0,vS,tN,It]
   obtain⟨i1,xW,Hp⟩:=zT;have vJ:i1 ≠ i0:=(ap.mp xW).1;exact ⟨i0,i1,vJ.symm,(wu i1 vJ).symm,Hp⟩
private lemma ez {α:Type*} {p:ℕ} (hp:p.Prime) (s:Finset α) (f:α → ℕ)
 (hd:p ∣ s.lcm f):∃ i ∈ s,p ∣ f i:=by
 induction s using Finset.induction with
 | empty=>
   simp only[Finset.lcm_empty]at hd;exact absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one
 | @insert a s _ ih=>
   rw[Finset.lcm_insert]at hd;have en:p ∣ f a*s.lcm f:=b6 hd (Nat.lcm_dvd (ce _ _) (cf _ _));rcases hp.dvd_mul.mp en with h1 | h2
   · exact ⟨a,ba _ _,h1⟩
   · obtain⟨i,hi,Iz⟩:=ih h2
     exact ⟨i,a9 hi,Iz⟩
private lemma lS {k Q:ℕ} (hQ:Squarefree Q) (_R6:1 ≤ Q) (h:ℕ) (L:O)
 (q:Fin k → ℕ) (hq:∀ i,Squarefree (q i) ∧ 1 < q i ∧ q i ∣ Q)
 (yB:¬ ∀ p:ℕ,p.Prime → p ∣ univ.lcm q → ∃ i j,i ≠ j ∧ p ∣ q i ∧ p ∣ q j) :
 (bA (fun i:Fin k=>cN (q i))).filter
  (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)) = ∅:=by
 rw[Finset.filter_eq_empty_iff];intro a ha ⟨uf,_⟩;simp only[not_forall,not_exists,not_and]at yB;obtain⟨p,hp,jl,qW⟩:=yB;obtain⟨i0,_,pP⟩:=ez hp univ q jl;set g7:ℕ:=univ.lcm q;have qh:g7 ∣ Q:=az fun i _=>(hq i).2.2
 have sU:Squarefree g7:=hQ.squarefree_of_dvd qh;have pe:q i0 ∣ g7:=ay (al i0);have pE:¬ p ∣ g7/q i0:=fun hd=>hp.not_isUnit (sU p (by rw[← Nat.mul_div_cancel' pe];exact mul_dvd_mul pP hd))
 have qO:∀ j:Fin k,j ≠ i0 → p ∣ g7/q j:=by
  intro j hj;have S9:¬ p ∣ q j:=fun hd=>qW i0 j hj.symm pP hd
  have en:p ∣ q j*(g7/q j):=by rw[Nat.mul_div_cancel' (ay (al j))];exact jl
  exact (hp.dvd_mul.mp en).resolve_left S9
 set z:ℤ:=round (∑ i:Fin k,(a i:O)/(q i:O));have dL:∑ i:Fin k,(a i:O)/(q i:O) = (z:O):=by linarith only[abs_eq_zero.mp uf]
 have sJ:∑ i:Fin k,((a i*(g7/q i):ℕ):ℤ) = z*(g7:ℤ):=by
  have S5:(∑ i:Fin k,((a i*(g7/q i):ℕ):O)) = (z:O)*(g7:O):=by
   rw[← dL,aB];apply ad rfl;intro i _;have zy:(q i:O) ≠ 0:=by exact_mod_cast (by have:=(hq i).2.1;omega:q i ≠ 0)
   have Hm:(g7:O) = (q i:O)*((g7/q i:ℕ):O):=by exact_mod_cast (Nat.mul_div_cancel' (ay (al i))).symm
   rw[Hm,bO];field_simp[zy]
  have Tg:((∑ i:Fin k,a i*(g7/q i):ℕ):O) = ((z*(g7:ℤ)):O):=by simpa only[Nat.cast_sum,Int.cast_mul,b0]using S5
  have Pb:((∑ i:Fin k,a i*(g7/q i):ℕ):ℤ) = z*(g7:ℤ):=Int.cast_injective (α:=O) (by simpa only[b0,Int.cast_mul]using Tg);simpa only[Nat.cast_sum]using Pb
 have pH:(p:ℤ) ∣ ∑ i ∈ univ.erase i0,((a i*(g7/q i):ℕ):ℤ):=Finset.dvd_sum fun i hi=>by
   exact_mod_cast cl (qO i (ap.mp hi).1) _
 have su:=aS univ (fun i=>((a i*(g7/q i):ℕ):ℤ)) (al i0)
 rw[sJ]at su;have xT:p ∣ a i0*(g7/q i0):=by
  have hz:(p:ℤ) ∣ ((a i0*(g7/q i0):ℕ):ℤ):=by
   rw[show ((a i0*(g7/q i0):ℕ):ℤ) = z*(g7:ℤ) - ∑ i ∈ univ.erase i0,((a i*(g7/q i):ℕ):ℤ) by linarith only[su]]
   exact dvd_sub (cl (by exact_mod_cast jl) z) pH
  exact_mod_cast hz
 have ru:p ∣ a i0:=(hp.dvd_mul.mp xT).resolve_right pE;have ue:bC (a i0) (q i0):=(aa.mp ((bB.mp ha) i0)).2;exact hp.not_dvd_one (by rw[← ue.gcd_eq_one];exact bY ru pP)
private lemma lU {k:ℕ} {h:ℕ} (hh:0 < h) {L:O} (hL:0 < L)
 (q:Fin k → ℕ) (hq:∀ i,1 < q i)
 (yL:¬ ∀ i:Fin k,(h:O)/L ≤ (q i:O)) :
 (bA (fun i:Fin k=>cN (q i))).filter
  (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)) = ∅:=by
 rw[Finset.filter_eq_empty_iff];intro a ha ⟨_,oQ⟩;simp only[not_forall,not_le]at yL
 obtain⟨i0,A4⟩:=yL
 have H3:1 < q i0:=hq i0;have gR:(0:O) < (q i0:O):=by exact_mod_cast (by omega:0 < q i0)
 have c2:(0:O) < (h:O):=by exact_mod_cast hh
 have eK:=(bB.mp ha) i0;have ql:a i0 < q i0:=am.mp (aa.mp eK).1;have C3:bC (a i0) (q i0):=(aa.mp eK).2;have nd:0 < a i0:=by
   by_contra h0;have:a i0 = 0:=by omega
   rw[this,Nat.coprime_zero_left]at C3;omega
 set m0:ℤ:=round ((a i0:O)/(q i0:O));have Ia:(a i0:ℤ) - m0*(q i0:ℤ) ≠ 0:=by
   intro hz;have hd:q i0 ∣ a i0:=Int.natCast_dvd_natCast.mp ⟨m0,by linarith only[hz]⟩
   have:=bU nd hd;omega
 have Cz:(1:O) ≤ |((a i0:ℤ) - m0*(q i0:ℤ):O)|:=by exact_mod_cast Int.one_le_abs Ia
 have v7:1/(q i0:O) ≤ cH ((a i0:O)/(q i0:O)):=by
   simp only[cH];have dd:(a i0:O)/(q i0:O) - (m0:O) = ((a i0:ℤ) - m0*(q i0:ℤ):O)/(q i0:O):=by push_cast;field_simp[gR.ne']
   rw[dd,abs_div,abs_of_pos gR];exact ci Cz gR.le
 have h1:(h:O) ≤ L*(q i0:O):=by linarith only[(div_le_div_iff₀ gR c2).mp (cd v7 (oQ i0))]
 have Ba:(h:O)/L ≤ (q i0:O):=(div_le_iff₀ hL).mpr (by linarith only[h1]);linarith only[A4,Ba]
private lemma m7 {r:ℕ} (hr:2 ≤ r) {h:ℕ} (hh:2 ≤ h) {Q:ℕ}
 (e3:Squarefree Q) (eS:1 ≤ Q) {L:O} (dI:0 < L) (iT:1 ≤ L)
 (P:(Fin (2*r) → ℕ) → Prop)
 (hP:∀ q ∈ bA (fun _:Fin (2*r)=>cJ Q),P q → ((∀ p:ℕ,p.Prime → p ∣ univ.lcm q → ∃ i j:Fin (2*r),i ≠ j ∧ p ∣ q i ∧ p ∣ q j) ∧(∀ i:Fin (2*r),(h:O)/L ≤ (q i:O))) ∧((q ⟨0,by omega⟩ = q ⟨1,by omega⟩ ∧∃ i2 ∈ univ.filter (fun i:Fin (2*r)=>2 ≤ i.val),q ⟨1,by omega⟩ = q i2) ∨(q ⟨0,by omega⟩ ≠ q ⟨1,by omega⟩ ∧(h:O)/(2*L) ≤ (bM (q ⟨0,by omega⟩) (q ⟨1,by omega⟩):O)))) :
 ∑ q ∈ (bA (fun _:Fin (2*r)=>cJ Q)).filter P,(∏ i:Fin (2*r),(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin (2*r)=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin (2*r),(a i:O)/(q i:O)) = 0 ∧∀ i:Fin (2*r),cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
   ∏ i:Fin (2*r),cX h ((a i:O)/(q i:O)) ≤
  8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2)*(cI Q)^(3^(2*r)):=by
 have c2:(0:O) < (h:O):=by exact_mod_cast (by omega:0 < h)
 have mY:2*r - 2 = 2*(r - 1):=by omega
 set dn:=bA (fun _:Fin (2*r)=>cJ Q)
 set c5:Fin (2*r):=⟨0,by omega⟩
 set c8:Fin (2*r):=⟨1,by omega⟩
 set da:Finset (Fin (2*r)):=univ.filter (fun i=>2 ≤ i.val)
 have G4:∀ q ∈ dn.filter P,(∏ i:Fin (2*r),(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin (2*r)=>cN (q i))).filter
         (fun a=>cH (∑ i:Fin (2*r),(a i:O)/(q i:O)) = 0 ∧∀ i:Fin (2*r),cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
       ∏ i:Fin (2*r),cX h ((a i:O)/(q i:O)) ≤
     8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2) *
     ((1/((univ.lcm q:ℕ):O)) * ∏ i:Fin (2*r),((q i:O)/((q i).totient:O))):=by
   intro q hq_mem;have hq:=(aa.mp hq_mem).1;obtain⟨⟨eW,gM⟩,D4⟩:=hP q hq (aa.mp hq_mem).2;have pC:∀ i:Fin (2*r),Squarefree (q i) ∧ 1 < q i:=fun i=>by
     have hi:=(bB.mp hq) i;exact ⟨e3.squarefree_of_dvd (bD.mp (aa.mp hi).1).1,(aa.mp hi).2⟩
   have yD:=dF (by omega:3 ≤ 2*r) q pC eW hh iT gM
   dsimp only at yD;set D:=bM (q c5) (q c8);set S:=bM D (da.lcm q);set cK:=(q c5/D)*(q c8/D)*S;have gh:0 < q c5:=by have:=(pC c5).2;omega
   have s2:0 < q c8:=by have:=(pC c8).2;omega
   have i5:(0:O) < (D:O):=by exact_mod_cast bP _ gh
   have N1 :
       bg ((4*(cK:O)*L/(h:O)+if q c5 = q c8 then 1 else 0)/(cK:O)) *
       (2*L+(h:O)/(D:O)) ≤ 8*bg (L/(h:O))*L:=by
     rcases D4 with ⟨ov,i2,wW,uk⟩ | ⟨hne01,hD_ge⟩
     · have gd:D = q c5:=by simp[D,ov]
       have pM:q c5 ∣ da.lcm q:=by rw[ov,uk];exact ay wW
       have Hh:S = q c5:=by simp[S,gd,Nat.gcd_eq_left pM]
       have d4:cK = q c5:=by simp only[cK,gd,Hh,← ov,Nat.div_self gh,cc]
       have h4:(0:O) < (q c5:O):=by exact_mod_cast gh
       have Pw:(h:O)/(D:O) ≤ L:=by rw[gd,div_le_iff₀ h4];linarith only[(div_le_iff₀ dI).mp (gM c5)]
       have T6:1/(cK:O) ≤ L/(h:O):=by rw[d4,div_le_div_iff₀ h4 c2];linarith only[(div_le_iff₀ dI).mp (gM c5)]
       have Ao:(4*(cK:O)*L/(h:O)+if q c5 = q c8 then 1 else 0)/(cK:O) ≤ 5*(L/(h:O)):=by
         rw[cx ov];have dz:(0:O) < (cK:O):=by rw[d4];exact h4
         rw[show (4*(cK:O)*L/(h:O)+1)/(cK:O) = 4*(L/(h:O))+1/(cK:O) by
           field_simp[dz.ne',c2.ne']]
         linarith only[T6]
       have R5:bg 5*3 ≤ 8:=by
         have:(bg 5*3)^2 ≤ (8:O)^2:=by rw[cB,Real.sq_sqrt (by norm_num)];norm_num
         nlinarith only[this,bz 5]
       calc _ ≤ bg (5*(L/(h:O)))*(3*L):=
             cm (bu Ao) (by linarith only[Pw]) (by positivity) (bz _)
         _ = (bg 5*3)*bg (L/(h:O))*L:=by rw[bv (by norm_num)];ring
         _ ≤ 8*bg (L/(h:O))*L:=by gcongr
     · have dz:(0:O) < (cK:O):=by
         exact_mod_cast Nat.mul_pos
           (Nat.mul_pos (Nat.div_pos (bU gh (bJ _ _)) (bP _ gh))
             (Nat.div_pos (bU s2 (bI _ _)) (bP _ gh)))
           (bP _ (bP _ gh))
       have Ao:(4*(cK:O)*L/(h:O)+if q c5 = q c8 then 1 else 0)/(cK:O) = 4*(L/(h:O)):=by rw[cw hne01,add_zero];field_simp[dz.ne',c2.ne']
       have Pw:(h:O)/(D:O) ≤ 2*L:=by
         rw[div_le_iff₀ i5];linarith only[(div_le_iff₀ (by positivity:(0:O) < 2*L)).mp hD_ge]
       calc _ ≤ bg (4*(L/(h:O)))*(4*L):=by
             rw[Ao];exact b3 (by linarith only[Pw]) (bz _)
         _ = 8*bg (L/(h:O))*L:=by
             rw[bv (by norm_num),show bg 4 = 2 by norm_num];ring
   have vG :
       (bg (3*(h:O)*L))^(2*r - 2)*(h:O)*(8*bg (L/(h:O))*L) =
       8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2):=by
     rw[mY,pow_mul,Real.sq_sqrt (by positivity),cB,cB];have w5:bg (L/(h:O)) = L^((1:O)/2)*(h:O)^(-(1:O)/2):=by
       rw[Real.sqrt_eq_rpow,Real.div_rpow dI.le c2.le,div_eq_mul_inv,← Real.rpow_neg c2.le,neg_div]
     have Ub:(h:O)^(r - 1)*(h:O)*(h:O)^(-(1:O)/2) = (h:O)^((r:O) - 1/2):=by
       calc (h:O)^(r - 1)*(h:O)*(h:O)^(-(1:O)/2)
           = (h:O)^((r - 1:ℕ):O)*(h:O)^(1:O)*(h:O)^(-(1:O)/2):=by rw[bn,Real.rpow_one]
         _ = (h:O)^(((r - 1:ℕ):O)+1+(-(1:O)/2)):=by rw[← bj c2,← bj c2]
         _ = (h:O)^((r:O) - 1/2):=by congr 1;rw[bQ (by omega:1 ≤ r)];push_cast;ring
     have Sj:L^(r - 1)*L^((1:O)/2)*L = L^((r:O)+1/2):=by
       calc L^(r - 1)*L^((1:O)/2)*L
           = L^((r - 1:ℕ):O)*L^((1:O)/2)*L^(1:O):=by rw[bn,Real.rpow_one]
         _ = L^(((r - 1:ℕ):O)+(1:O)/2+1):=by rw[← bj dI,← bj dI]
         _ = L^((r:O)+1/2):=by congr 1;rw[bQ (by omega:1 ≤ r)];push_cast;ring
     rw[w5]
     calc (3:O)^(r - 1)*(h:O)^(r - 1)*L^(r - 1)*(h:O) *
           (8*(L^((1:O)/2)*(h:O)^(-(1:O)/2))*L)
         = 8*(3:O)^(r - 1)*((h:O)^(r - 1)*(h:O)*(h:O)^(-(1:O)/2))*(L^(r - 1)*L^((1:O)/2)*L):=by ring
       _ = 8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2):=by rw[Ub,Sj]
   have iw:(∏ i:Fin (2*r),(1/((q i).totient:O)))*(∏ i:Fin (2*r),(q i:O)) = ∏ i:Fin (2*r),((q i:O)/((q i).totient:O)):=by
     rw[← a6];exact ah rfl fun _ _=>by ring
   calc _ ≤ (∏ i:Fin (2*r),(1/((q i).totient:O))) *
         ((1/((univ.lcm q:ℕ):O))*(∏ i:Fin (2*r),(q i:O))*(bg (3*(h:O)*L))^(2*r - 2)*(h:O)*(bg ((4*(cK:O)*L/(h:O)+if q c5 = q c8 then 1 else 0)/(cK:O))*(2*L+(h:O)/(D:O)))):=by gcongr;simpa only[cv]using yD
     _ ≤ (∏ i:Fin (2*r),(1/((q i).totient:O)))*((1/((univ.lcm q:ℕ):O))*(∏ i:Fin (2*r),(q i:O))*(bg (3*(h:O)*L))^(2*r - 2)*(h:O)*(8*bg (L/(h:O))*L)):=by gcongr
     _ = ((bg (3*(h:O)*L))^(2*r - 2)*(h:O)*(8*bg (L/(h:O))*L))*((1/((univ.lcm q:ℕ):O)) * ∏ i:Fin (2*r),((q i:O)/((q i).totient:O))):=by rw[← iw];ring
     _ = _:=by rw[vG]
 calc ∑ q ∈ dn.filter P,_
     ≤ ∑ q ∈ dn.filter P,8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2)*((1/((univ.lcm q:ℕ):O)) * ∏ i:Fin (2*r),((q i:O)/((q i).totient:O))):=ae G4
   _ = 8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2) * ∑ q ∈ dn.filter P,((1/((univ.lcm q:ℕ):O)) * ∏ i:Fin (2*r),((q i:O)/((q i).totient:O))):=by rw[aA]
   _ ≤ 8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2) * ∑ q ∈ dn,((1/((univ.lcm q:ℕ):O)) * ∏ i:Fin (2*r),((q i:O)/((q i).totient:O))):=b3 (ac (ak _ _) fun _ _ _=>by positivity) (by positivity)
   _ ≤ _:=b3 (dW e3 eS (by omega)) (by positivity)
private lemma m3 {cK:ℕ} {h:ℕ} {dH jA:O}
 (dz:1 ≤ cK) (j9:0 ≤ dH)
 (Tsub:Finset ℕ) (eL:ℕ → Finset (ℤ × ℤ)) (dD:ℕ → ℤ × ℤ → ℕ)
 (sL:∀ T ∈ Tsub,∀ p ∈ eL T,dD T p < cK)
 (nX:∀ dy ∈ range cK,(h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*(((eL T).filter (fun p=>dD T p = dy)).card:O) ≤ dH)
 (v1:(h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*((eL T).card:O) ≤ jA) :
 let H0:ℕ → O:=fun dy=>(h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*(((eL T).filter (fun p=>dD T p = dy)).card:O)
 ∑ b ∈ range cK,H0 b^2 ≤ dH*jA:=by
 intro H0;have _:=dz;have z1:∀ b,0 ≤ H0 b:=fun b=>b7 (ca _) (af fun _ _=>b7 (by positivity) (bG _))
 have wk:∑ b ∈ range cK,H0 b ≤ jA:=by
  have dd:∑ b ∈ range cK,H0 b = (h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*((eL T).card:O):=by
   dsimp only[H0];rw[← aA];congr 1;rw[aW];apply ad rfl;intro T hT;rw[← aA];congr 1;rw[← Nat.cast_sum];congr 1;exact (Finset.card_eq_sum_card_fiberwise (f:=dD T) (s:=eL T) (t:=range cK)
    fun p hp=>bf.mpr (am.mpr (sL T hT p hp))).symm
  rw[dd];exact v1
 calc ∑ b ∈ range cK,H0 b^2 = ∑ b ∈ range cK,H0 b*H0 b:=
       ad rfl fun _ _=>sq _
   _ ≤ ∑ b ∈ range cK,dH*H0 b:=ae fun b hb=>b4 (nX b hb) (z1 b)
   _ = dH * ∑ b ∈ range cK,H0 b:=(aA _ _ _).symm
   _ ≤ dH*jA:=b3 wk j9
private lemma k7 {r h:ℕ} (hr:2 ≤ r) (hh:1 ≤ h) {L:O}
 (cR:Fin (2*r - 2) → ℕ) (d9:∀ j,Squarefree (cR j) ∧ 1 < cR j)
 (cS cU S:ℕ) (fS:2 ≤ cS) (kd:2 ≤ cU) (dY:1 ≤ S)
 (eQ:cS*cU*S ∣ univ.lcm cR)
 (i6:bC cS S) (iR:bC cU S)
 (q:Fin (2*r) → ℕ) (T:ℕ)
 (uy:∀ j:Fin (2*r - 2),q ⟨j.val+2,by omega⟩ = cR j)
 (e5:q ⟨0,by omega⟩ = cS*S*T) (fd:q ⟨1,by omega⟩ = cU*S*T)
 (fp:1 ≤ T) (jc:bC T (univ.lcm cR))
 (lV:bC T cS) (lf:bC T cU) (mX:bC T S)
 (iG:Finset (ℤ × ℤ))
 (sT:iG =
   let B0:=bZ (L*((cS*S*T:ℕ):O)/(h:O));let B1:=bZ (L*((cU*S*T:ℕ):O)/(h:O))
   (Icc (-B0) B0 ×ˢ Icc (-B1) B1).filter fun p=>
     1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧
     (T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ))
 (G:Fin (2*r - 1) → ℕ → O) (lE:∀ d7 b,0 ≤ G d7 b)
 (yg:∀ (j:Fin (2*r - 2)) (b:ℕ),G ⟨j.val+1,by omega⟩ b = if 1 ≤ b then cX h ((b:O)/(cR j:O)) else 0) :
 let cK:=cS*cU*S;let ee:Fin (2*r - 1) → ℕ:=fun d7=>if d7.val = 0 then cK else cR ⟨d7.val - 1,by omega⟩
 let dD:ℤ × ℤ → ℕ:=fun p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % (cK:ℤ)).toNat
 let n7:=(bA (fun d7:Fin (2*r - 1)=>range (ee d7))).filter
   (fun b=>cH (0 + ∑ d7:Fin (2*r - 1),(b d7:O)/(ee d7:O)) = 0)
 (∏ i:Fin (2*r),(1/((q i).totient:O))) *
 ∑ a ∈ (bA (fun i:Fin (2*r)=>cN (q i))).filter
     (fun a=>cH (∑ i:Fin (2*r),(a i:O)/(q i:O)) = 0 ∧∀ i:Fin (2*r),cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
   ∏ i:Fin (2*r),cX h ((a i:O)/(q i:O)) ≤
 (∏ j:Fin (2*r - 2),(1/((cR j).totient:O)))*(1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2) * ∑ b ∈ n7,((h:O)^2*(1/(T.totient:O)^2)*((iG.filter (fun p=>dD p = b ⟨0,by omega⟩)).card:O)) * ∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (b ⟨j.val+1,by omega⟩):=by
 intro cK ee dD n7;let c5:Fin (2*r):=⟨0,by omega⟩
 let c8:Fin (2*r):=⟨1,by omega⟩
 have kN:c5 ≠ c8:=fun dd=>by have:=cg Fin.val dd;simp[c5,c8]at this
 let c7:ℕ:=univ.lcm cR;have dz:1 ≤ cK:=Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) dY;have o2:1 < q c5:=by
   have:q c5 = cS*S*T:=e5;rw[this]
   calc 1 < 2*1*1:=by omega
     _ ≤ cS*S*T:=Nat.mul_le_mul (Nat.mul_le_mul fS dY) fp
 have pK:1 < q c8:=by
   have:q c8 = cU*S*T:=fd;rw[this]
   calc 1 < 2*1*1:=by omega
     _ ≤ cU*S*T:=Nat.mul_le_mul (Nat.mul_le_mul kd dY) fp
 have ri:∏ i:Fin (2*r),(1/((q i).totient:O)) = (∏ j:Fin (2*r - 2),(1/((cR j).totient:O)))*(1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2)*(1/(T.totient:O)^2):=by
   have Hm:∏ i:Fin (2*r),(1/((q i).totient:O)) = (1/((q c5).totient:O))*(1/((q c8).totient:O)) * ∏ j:Fin (2*r - 2),(1/((cR j).totient:O)):=by
     rw[← aR univ _ (al c5),← aR (univ.erase c5) _ (ap.mpr ⟨kN.symm,al _⟩),← cv];congr 1;refine Finset.prod_bij' (fun i _=>⟨i.val - 2,by omega⟩) (fun j _=>⟨j.val+2,by omega⟩)
       (fun _ _=>al _)
       (fun j _=>ap.mpr ⟨by simp[Fin.ext_iff,c8],ap.mpr ⟨by simp[Fin.ext_iff,c5],al _⟩⟩)
       (fun i hi=>by
         have h1:=(ap.mp hi).1;have h0:=(ap.mp (ap.mp hi).2).1;have yx:i.val ≠ 0:=fun hv=>h0 (Fin.ext hv)
         have zt:i.val ≠ 1:=fun hv=>h1 (Fin.ext hv)
         ext;dsimp only;omega)
       (fun _ _=>by ext;dsimp only;omega)
       (fun i hi=>by
         have h1:=(ap.mp hi).1;have h0:=(ap.mp (ap.mp hi).2).1;have yx:i.val ≠ 0:=fun hv=>h0 (Fin.ext hv)
         have zt:i.val ≠ 1:=fun hv=>h1 (Fin.ext hv)
         have iF:=uy ⟨i.val - 2,by omega⟩
         rw[show (⟨i.val - 2+2,by omega⟩:Fin (2*r)) = i by ext;dsimp only;omega]at iF;rw[iF])
   have lB:((q c5).totient:O) = (cS.totient:O)*(S.totient:O)*(T.totient:O):=by rw[e5,bV (bC.mul_left lV.symm mX.symm),bV i6];push_cast;ring
   have gP:((q c8).totient:O) = (cU.totient:O)*(S.totient:O)*(T.totient:O):=by rw[fd,bV (bC.mul_left lf.symm mX.symm),bV iR];push_cast;ring
   rw[Hm,lB,gP];ring
 set td:=(bA (fun i:Fin (2*r)=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin (2*r),(a i:O)/(q i:O)) = 0 ∧∀ i:Fin (2*r),cH ((a i:O)/(q i:O)) ≤ L/(h:O))
 let mx:(Fin (2*r) → ℕ) → ℤ × ℤ:=fun a=>
   ((a c5:ℤ) - round ((a c5:O)/(q c5:O))*(q c5:ℤ),(a c8:ℤ) - round ((a c8:O)/(q c8:O))*(q c8:ℤ))
 let jp:(Fin (2*r) → ℕ) → (Fin (2*r - 1) → ℕ):=fun a d7=>
   if d7.val = 0 then dD (mx a) else a ⟨d7.val+1,by omega⟩
 let mz:=n7.biUnion fun b=>(iG.filter (fun p=>dD p = b ⟨0,by omega⟩)).image (fun p=>(b,p))
 have yl:∀ a ∈ td,(jp a,mx a) ∈ mz:=by
   intro a ha;have qS:=bB.mp (aa.mp ha).1;have uf:=(aa.mp ha).2.1;have oQ:=(aa.mp ha).2.2;set p:=mx a;have lq:(0:O) < (q c5:O):=by exact_mod_cast (by omega:0 < q c5)
   have lz:(0:O) < (q c8:O):=by exact_mod_cast (by omega:0 < q c8)
   have pG:(p.1:O)/(q c5:O) = (a c5:O)/(q c5:O) - (round ((a c5:O)/(q c5:O)):O):=by simp only[p,mx];push_cast;field_simp[lq.ne']
   have tS:(p.2:O)/(q c8:O) = (a c8:O)/(q c8:O) - (round ((a c8:O)/(q c8:O)):O):=by simp only[p,mx];push_cast;field_simp[lz.ne']
   have lD:∀ (x:ℤ) (B:O),|(x:O)| ≤ B → x ∈ Icc (-bZ B) (bZ B):=fun x B hx=>by
     rw[an];refine ⟨?_,Int.le_floor.mpr (abs_le.mp hx).2⟩;have:(-x:ℤ) ≤ bZ B:=Int.le_floor.mpr (by push_cast;linarith only[(abs_le.mp hx).1]);omega
   have w1:p.1 ∈ Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))):=lD _ _ (by
       have h1:=oQ c5;simp only[cH]at h1;rw[← pG,abs_div,abs_of_pos lq]at h1;rw[← e5];linarith only[(div_le_iff₀ lq).mp h1,show L/(h:O)*(q c5:O) = L*(q c5:O)/(h:O) by ring])
   have wV:p.2 ∈ Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O))):=lD _ _ (by
       have h1:=oQ c8;simp only[cH]at h1;rw[← tS,abs_div,abs_of_pos lz]at h1;rw[← fd];linarith only[(div_le_iff₀ lz).mp h1,show L/(h:O)*(q c8:O) = L*(q c8:O)/(h:O) by ring])
   have qC:∀ (ai qi u:ℕ) (m:ℤ),ai ∈ cN qi → 1 < qi → u ∣ qi → 1 ≤ ((ai:ℤ) - m*(qi:ℤ)).natAbs ∧ bC ((ai:ℤ) - m*(qi:ℤ)).natAbs u:=by
     intro ai qi u m Kk My hu;have gA:=am.mp (aa.mp Kk).1;have dm:=(aa.mp Kk).2;have nd:0 < ai:=by
       by_contra h0
       have Dk:ai = 0:=by omega
       have wh:bC 0 qi:=Dk ▸ dm;rw[Nat.coprime_zero_left]at wh;omega
     constructor
     · apply Int.natAbs_pos.mpr;intro hz
       have hd:qi ∣ ai:=Int.natCast_dvd_natCast.mp ⟨m,by linarith only[hz]⟩
       have:=bU nd hd;omega
     · rw[Nat.coprime_iff_gcd_eq_one];by_contra tG
       obtain⟨pr,jz,Gg⟩:=Nat.exists_prime_and_dvd tG;have Al:(pr:ℤ) ∣ (ai:ℤ) - m*(qi:ℤ):=Int.natCast_dvd.mpr (b6 Gg (bJ _ _));have zg:pr ∣ u:=b6 Gg (bI _ _);have De:pr ∣ ai:=Int.natCast_dvd_natCast.mp (by
         rw[show (ai:ℤ) = ((ai:ℤ) - m*(qi:ℤ))+m*(qi:ℤ) by ring]
         exact dvd_add Al (cl (Int.natCast_dvd_natCast.mpr (b6 zg hu)) m))
       exact jz.not_dvd_one (Nat.eq_one_of_dvd_coprimes (dm.coprime_dvd_right hu) De zg ▸ dvd_refl pr)
   have Ig:=qC (a c5) (q c5) cS (round ((a c5:O)/(q c5:O))) (qS c5) o2 (by rw[e5];exact ck (ce _ _) _);have Fi:=qC (a c8) (q c8) cU (round ((a c8:O)/(q c8:O))) (qS c8) pK (by rw[fd];exact ck (ce _ _) _);set z:ℤ:=round (∑ i:Fin (2*r),(a i:O)/(q i:O)) - round ((a c5:O)/(q c5:O)) - round ((a c8:O)/(q c8:O));have lP:(p.1*(cU:ℤ)+p.2*(cS:ℤ):O)/((cK:O)*(T:O)) + ∑ j:Fin (2*r - 2),(a ⟨j.val+2,by omega⟩:O)/(cR j:O) = (z:O):=by
     have ww:∑ i:Fin (2*r),(a i:O)/(q i:O) = (a c5:O)/(q c5:O)+(a c8:O)/(q c8:O) + ∑ j:Fin (2*r - 2),(a ⟨j.val+2,by omega⟩:O)/(cR j:O):=by
       rw[← aS univ _ (al c5),← aS (univ.erase c5) _ (ap.mpr ⟨kN.symm,al _⟩),← add_assoc];congr 1;refine aT (fun i _=>⟨i.val - 2,by omega⟩) (fun j _=>⟨j.val+2,by omega⟩)
         (fun _ _=>al _)
         (fun j _=>ap.mpr ⟨by simp[Fin.ext_iff,c8],ap.mpr ⟨by simp[Fin.ext_iff,c5],al _⟩⟩)
         (fun i hi=>by
           have h1:=(ap.mp hi).1;have h0:=(ap.mp (ap.mp hi).2).1;have yx:i.val ≠ 0:=fun hv=>h0 (Fin.ext hv);have zt:i.val ≠ 1:=fun hv=>h1 (Fin.ext hv)
           ext;dsimp only;omega)
         (fun _ _=>by ext;dsimp only;omega)
         (fun i hi=>by
           have h1:=(ap.mp hi).1;have h0:=(ap.mp (ap.mp hi).2).1;have yx:i.val ≠ 0:=fun hv=>h0 (Fin.ext hv);have zt:i.val ≠ 1:=fun hv=>h1 (Fin.ext hv)
           have rA:(⟨i.val - 2+2,by omega⟩:Fin (2*r)) = i:=by ext;dsimp only;omega
           have iF:=uy ⟨i.val - 2,by omega⟩;rw[rA]at iF;rw[iF,rA])
     have Gm:(p.1*(cU:ℤ)+p.2*(cS:ℤ):O)/((cK:O)*(T:O)) = (p.1:O)/(q c5:O)+(p.2:O)/(q c8:O):=by
       rw[show (q c5:O) = (cS:O)*(S:O)*(T:O) by exact_mod_cast e5,
           show (q c8:O) = (cU:O)*(S:O)*(T:O) by exact_mod_cast fd]
       simp only[cK];push_cast;field_simp[(by exact_mod_cast (by omega:cS ≠ 0):(cS:O) ≠ 0),(by exact_mod_cast (by omega:cU ≠ 0):(cU:O) ≠ 0),(by exact_mod_cast (by omega:S ≠ 0):(S:O) ≠ 0),(by exact_mod_cast (by omega:T ≠ 0):(T:O) ≠ 0)]
     rw[Gm,pG,tS];simp only[z];push_cast;linarith only[ww,abs_eq_zero.mp uf]
   have nt:(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ):=by
     have hm:=cg (· * ((c7*T:ℕ):O)) lP;rw[add_mul,aB]at hm;have h1:(p.1*(cU:ℤ)+p.2*(cS:ℤ):O)/((cK:O)*(T:O))*((c7*T:ℕ):O) = ((c7/cK:ℕ):O)*(p.1*(cU:ℤ)+p.2*(cS:ℤ):O):=by
       have hR:(c7:O) = (cK:O)*((c7/cK:ℕ):O):=by exact_mod_cast (Nat.mul_div_cancel' eQ).symm
       rw[bO c7 T,hR];field_simp[(by exact_mod_cast (by omega:cK ≠ 0):(cK:O) ≠ 0),(by exact_mod_cast (by omega:T ≠ 0):(T:O) ≠ 0)]
     have h2:∑ j:Fin (2*r - 2),(a ⟨j.val+2,by omega⟩:O)/(cR j:O)*((c7*T:ℕ):O) = (T:O) * ∑ j:Fin (2*r - 2),((a ⟨j.val+2,by omega⟩*(c7/cR j):ℕ):O):=by
       rw[aA];apply ad rfl;intro j _;have hR:(c7:O) = (cR j:O)*((c7/cR j:ℕ):O):=by exact_mod_cast (Nat.mul_div_cancel' (ay (al j))).symm
       rw[bO c7 T,bO (a ⟨j.val+2,by omega⟩) (c7/cR j),hR]
       field_simp[(by exact_mod_cast (by have:=(d9 j).2;omega:cR j ≠ 0):(cR j:O) ≠ 0)]
     rw[h1,h2]at hm;have Cj:((c7/cK:ℕ):ℤ)*(p.1*(cU:ℤ)+p.2*(cS:ℤ)) = (T:ℤ)*(z*(c7:ℤ) - ∑ j:Fin (2*r - 2),((a ⟨j.val+2,by omega⟩*(c7/cR j):ℕ):ℤ)):=by
       apply Int.cast_injective (α:=O)
       simp only[Int.cast_mul,Int.cast_add,Int.cast_sub,b0,Int.cast_sum,bO]at hm ⊢;linarith only[hm]
     have yb:bC (T:ℤ).natAbs ((c7/cK:ℕ):ℤ).natAbs:=by rw[Int.natAbs_natCast,Int.natAbs_natCast];exact jc.coprime_dvd_right (Nat.div_dvd_of_dvd eQ)
     exact (Int.isCoprime_iff_nat_coprime.mpr yb).dvd_of_dvd_mul_left ⟨_,Cj⟩
   have xM:jp a ∈ n7:=by
     refine aa.mpr ⟨bB.mpr fun d7=>?_,?_⟩
     · dsimp only[jp,ee];split_ifs with h0
       · rw[am];dsimp only[dD]
         have gA:=Int.emod_lt_of_pos (((mx a).1*cU+(mx a).2*cS)/(T:ℤ)) (by exact_mod_cast (by omega:0 < cK):(0:ℤ) < (cK:ℤ));have pV:=Int.emod_nonneg (((mx a).1*cU+(mx a).2*cS)/(T:ℤ)) (by exact_mod_cast (by omega:cK ≠ 0):(cK:ℤ) ≠ 0);omega
       · have iF:=uy ⟨d7.val - 1,by omega⟩
         rw[show (⟨d7.val - 1+2,by omega⟩:Fin (2*r)) = ⟨d7.val+1,by omega⟩ by ext;dsimp only;omega]at iF
         rw[← iF];exact (aa.mp (qS ⟨d7.val+1,by omega⟩)).1
     · set qJ:ℤ:=(p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)
       set tf:ℤ:=qJ/(cK:ℤ);have Ez:(p.1*(cU:ℤ)+p.2*(cS:ℤ):O)/((cK:O)*(T:O)) = (qJ:O)/(cK:O):=by
         have Ea:(p.1*(cU:ℤ)+p.2*(cS:ℤ):O) = (T:O)*(qJ:O):=by exact_mod_cast (Int.mul_ediv_cancel' nt).symm
         rw[Ea];field_simp[(by exact_mod_cast (by omega:T ≠ 0):(T:O) ≠ 0)]
       have Bq:(dD p:O)/(cK:O) = (qJ:O)/(cK:O) - (tf:O):=by
         have pV:=Int.emod_nonneg qJ (by exact_mod_cast (by omega:cK ≠ 0):(cK:ℤ) ≠ 0);have ij:=Int.mul_ediv_add_emod qJ (cK:ℤ);have Mw:(dD p:ℤ) = qJ - (cK:ℤ)*tf:=by dsimp only[dD,tf];rw[Int.toNat_of_nonneg pV];omega
         have M2:(dD p:O) = (qJ:O) - (cK:O)*(tf:O):=by
           rw[show (dD p:O) = ((dD p:ℤ):O) by exact (b0 _).symm,Mw,Int.cast_sub,Int.cast_mul,b0]
         rw[M2];field_simp[(by exact_mod_cast (by omega:cK ≠ 0):(cK:O) ≠ 0)]
       have rb:0 + ∑ d7:Fin (2*r - 1),(jp a d7:O)/(ee d7:O) = ((z - tf:ℤ):O):=by
         rw[zero_add,← aS univ _ (al (⟨0,by omega⟩:Fin (2*r - 1)))]
         have zx:∑ d7 ∈ univ.erase (⟨0,by omega⟩:Fin (2*r - 1)),(jp a d7:O)/(ee d7:O) = ∑ j:Fin (2*r - 2),(a ⟨j.val+2,by omega⟩:O)/(cR j:O):=by
           refine aT (fun d7 _=>⟨d7.val - 1,by omega⟩) (fun j _=>⟨j.val+1,by omega⟩)
             (fun _ _=>al _) (fun _ _=>ap.mpr ⟨by simp[Fin.ext_iff],al _⟩)
             (fun d7 mg=>by have ex:d7.val ≠ 0:=fun h0=>(ap.mp mg).1 (Fin.ext h0);ext;dsimp only;omega)
             (fun _ _=>by ext;dsimp only;omega)
             (fun d7 mg=>by
               have ex:d7.val ≠ 0:=fun h0=>(ap.mp mg).1 (Fin.ext h0)
               dsimp only[jp,ee];rw[cw ex,cw ex];congr 3;ext;dsimp only;omega)
         have Mt:(jp a ⟨0,by omega⟩:O)/(ee ⟨0,by omega⟩:O) = (dD p:O)/(cK:O):=by dsimp only[jp,ee];rw[cx rfl,cx rfl]
         rw[Mt,zx,Bq,← Ez,Int.cast_sub z tf];linarith only[lP]
       rw[rb];simp[cH]
   have t7:p ∈ iG:=by
     rw[sT];exact aa.mpr ⟨ax.mpr ⟨w1,wV⟩,Ig.1,Fi.1,Ig.2,Fi.2,nt⟩
   exact aw.mpr ⟨jp a,xM,av.mpr ⟨p,aa.mpr ⟨t7,by simp[jp,p]⟩,rfl⟩⟩
 have Cc:Set.InjOn (fun a=>(jp a,mx a)) (td:Set (Fin (2*r) → ℕ)):=by
   intro a1 jn a2 pD dd;have hB:=cg Prod.fst dd;have hN:=cg Prod.snd dd;have wp:=bB.mp (aa.mp jn).1;have tR:=bB.mp (aa.mp pD).1;have oA:∀ (x y qv:ℕ),x < qv → y < qv → (qv:ℤ) ∣ (x:ℤ) - (y:ℤ) → x = y:=by
     intro x y qv hx hy hd;by_contra ex;have h1:qv ≤ ((x:ℤ) - (y:ℤ)).natAbs:=bU (Int.natAbs_pos.mpr (by omega)) (Int.natCast_dvd.mp hd);omega
   funext i
   by_cases h0:i = c5
   · subst h0
     have Ls:=am.mp (aa.mp (wp c5)).1;have Me:=am.mp (aa.mp (tR c5)).1;have Rh:=cg Prod.fst hN;dsimp only[mx]at Rh;exact oA _ _ _ Ls Me ⟨round ((a1 c5:O)/(q c5:O)) - round ((a2 c5:O)/(q c5:O)),by linarith only[Rh]⟩
   · by_cases h1:i = c8
     · subst h1
       have Ls:=am.mp (aa.mp (wp c8)).1;have Me:=am.mp (aa.mp (tR c8)).1;have Q1:=cg Prod.snd hN;dsimp only[mx]at Q1;exact oA _ _ _ Ls Me ⟨round ((a1 c8:O)/(q c8:O)) - round ((a2 c8:O)/(q c8:O)),by linarith only[Q1]⟩
     · have yx:i.val ≠ 0:=fun hv=>h0 (Fin.ext hv)
       have zt:i.val ≠ 1:=fun hv=>h1 (Fin.ext hv)
       have Qf:2 ≤ i.val:=by omega
       have tB:=ch hB ⟨i.val - 1,by omega⟩
       dsimp only[jp]at tB;rw[cw (by omega),cw (by omega)]at tB;simpa only[show (⟨i.val - 1+1,by omega⟩:Fin (2*r)) = i by ext;dsimp only;omega]using tB
 have E5:∑ a ∈ td,∏ i:Fin (2*r),cX h ((a i:O)/(q i:O)) ≤ (h:O)^2 * ∑ b ∈ n7,((iG.filter (fun p=>dD p = b ⟨0,by omega⟩)).card:O) * ∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (b ⟨j.val+1,by omega⟩):=by
   have Cq:∀ a ∈ td,∏ i:Fin (2*r),cX h ((a i:O)/(q i:O)) ≤ (h:O)^2 * ∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (jp a ⟨j.val+1,by omega⟩):=by
     intro a ha;have qS:=bB.mp (aa.mp ha).1;rw[← aR univ _ (al c5),← aR (univ.erase c5) _ (ap.mpr ⟨kN.symm,al _⟩),← cv];have Hj:cX h ((a c5:O)/(q c5:O))*cX h ((a c8:O)/(q c8:O)) ≤ (h:O)^2:=by rw[sq];exact cm (eg h _) (eg h _) (dc h _) (by positivity)
     have ht:∏ i ∈ (univ.erase c5).erase c8,cX h ((a i:O)/(q i:O)) = ∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (jp a ⟨j.val+1,by omega⟩):=by
       refine Finset.prod_bij' (fun i _=>⟨i.val - 2,by omega⟩) (fun j _=>⟨j.val+2,by omega⟩)
         (fun _ _=>al _)
         (fun j _=>ap.mpr ⟨by simp[Fin.ext_iff,c8],ap.mpr ⟨by simp[Fin.ext_iff,c5],al _⟩⟩)
         (fun i hi=>by
           have h1:=(ap.mp hi).1;have h0:=(ap.mp (ap.mp hi).2).1;have yx:i.val ≠ 0:=fun hv=>h0 (Fin.ext hv);have zt:i.val ≠ 1:=fun hv=>h1 (Fin.ext hv)
           ext;dsimp only;omega)
         (fun _ _=>by ext;dsimp only;omega)
         (fun i hi=>by
           have h1:=(ap.mp hi).1;have h0:=(ap.mp (ap.mp hi).2).1;have yx:i.val ≠ 0:=fun hv=>h0 (Fin.ext hv);have zt:i.val ≠ 1:=fun hv=>h1 (Fin.ext hv)
           have dm:=(aa.mp (qS i)).2;have iF:=uy ⟨i.val - 2,by omega⟩
           rw[show (⟨i.val - 2+2,by omega⟩:Fin (2*r)) = i by ext;dsimp only;omega]at iF
           have My:1 < q i:=by rw[iF];exact (d9 ⟨i.val - 2,by omega⟩).2
           have nd:1 ≤ a i:=by
             by_contra h0
             have Dk:a i = 0:=by omega
             have wh:bC 0 (q i):=Dk ▸ dm;rw[Nat.coprime_zero_left]at wh;omega
           have D4:(⟨i.val - 2+1,by omega⟩:Fin (2*r - 1)).val ≠ 0:=by dsimp only;omega
           have rA:(⟨i.val - 2+1+1,by omega⟩:Fin (2*r)) = i:=by ext;dsimp only;omega
           rw[yg ⟨i.val - 2,by omega⟩ (jp a ⟨i.val - 2+1,by omega⟩)]
           simp only[jp,D4,↓reduceIte,rA,nd,iF])
     rw[ht];exact b4 Hj (ag fun _ _=>lE _ _)
   calc _ ≤ (h:O)^2 * ∑ a ∈ td,∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (jp a ⟨j.val+1,by omega⟩):=by
         rw[aA];exact ae Cq
     _ ≤ (h:O)^2 * ∑ bp ∈ mz,∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (bp.1 ⟨j.val+1,by omega⟩):=by
         apply b3 _ (by positivity)
         have vP:=aJ (s:=td) (g:=fun a=>(jp a,mx a))
           (f:=fun bp=>∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (bp.1 ⟨j.val+1,by omega⟩)) Cc
         rw[← vP];exact ac (fun bp Ko=>by obtain⟨a,ha,rfl⟩:=av.mp Ko;exact yl a ha) fun _ _ _=>ag fun _ _=>lE _ _
     _ = _:=by
         congr 1;rw[Finset.sum_biUnion]
         · apply ad rfl;intro b _
           rw[aJ fun _ _ _ _ hp=>(Prod.mk.inj hp).2];simp[aG]
         · intro b1 _ b2 _ ex;dsimp only[Function.onFun];rw[aX];intro bp h1 h2
           obtain⟨_,_,rfl⟩:=av.mp h1;obtain⟨_,_,wE⟩:=av.mp h2;exact ex (Prod.mk.inj wE).1.symm
 rw[ri]
 calc _ ≤ (∏ j:Fin (2*r - 2),(1/((cR j).totient:O)))*(1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2) *
       ((1/(T.totient:O)^2)*((h:O)^2 * ∑ b ∈ n7,((iG.filter (fun p=>dD p = b ⟨0,by omega⟩)).card:O) * ∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (b ⟨j.val+1,by omega⟩))):=by
       rw[cv];exact b3 (b3 E5 (by positivity)) (by positivity)
   _ = _:=by congr 1;rw[← cv,aA];exact ad rfl fun _ _=>by ring
private lemma mL {r h:ℕ} (hr:2 ≤ r) (hh:1 ≤ h) {L:O}
 (cR:Fin (2*r - 2) → ℕ) (d9:∀ j,Squarefree (cR j) ∧ 1 < cR j)
 (cS cU S:ℕ) (fS:2 ≤ cS) (kd:2 ≤ cU) (dY:1 ≤ S)
 (i8:Squarefree (cS*cU*S))
 (kq:univ.lcm (fun d7:Fin (2*r - 1)=>
  if d7.val = 0 then cS*cU*S else cR ⟨d7.val - 1,by omega⟩) = univ.lcm cR)
 (mt:∀ p:ℕ,p.Prime → p ∣ univ.lcm (fun d7:Fin (2*r - 1)=>
  if d7.val = 0 then cS*cU*S else cR ⟨d7.val - 1,by omega⟩) →
  ∃ i j:Fin (2*r - 1),i ≠ j ∧p ∣ (if i.val = 0 then cS*cU*S else cR ⟨i.val - 1,by omega⟩) ∧p ∣ (if j.val = 0 then cS*cU*S else cR ⟨j.val - 1,by omega⟩))
 (eQ:cS*cU*S ∣ univ.lcm cR)
 (i6:bC cS S) (iR:bC cU S)
 (iN:Finset (Fin (2*r) → ℕ)) (eH:(Fin (2*r) → ℕ) → ℕ) (Tsub:Finset ℕ)
 (rL:∀ q ∈ iN,eH q ∈ Tsub → (∀ j:Fin (2*r - 2),q ⟨j.val+2,by omega⟩ = cR j) ∧q ⟨0,by omega⟩ = cS*S*eH q ∧ q ⟨1,by omega⟩ = cU*S*eH q ∧1 ≤ eH q ∧ bC (eH q) (univ.lcm cR) ∧bC (eH q) cS ∧ bC (eH q) cU ∧ bC (eH q) S)
 (nh:Set.InjOn eH (iN.filter (fun q=>eH q ∈ Tsub):Set (Fin (2*r) → ℕ)))
 (eL:ℕ → Finset (ℤ × ℤ))
 (pZ:∀ T,eL T =
  let B0:=bZ (L*((cS*S*T:ℕ):O)/(h:O));let B1:=bZ (L*((cU*S*T:ℕ):O)/(h:O))
  (Icc (-B0) B0 ×ˢ Icc (-B1) B1).filter fun p=>
   1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧
   (T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ))
 (dH jA:O) (j9:0 ≤ dH)
 (nX:∀ dy ∈ range (cS*cU*S),(h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*(((eL T).filter (fun p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % ((cS*cU*S:ℕ):ℤ)).toNat = dy)).card:O) ≤ dH)
 (v1:(h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*((eL T).card:O) ≤ jA) :
 ∑ q ∈ iN.filter (fun q=>eH q ∈ Tsub),(∏ i:Fin (2*r),(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin (2*r)=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin (2*r),(a i:O)/(q i:O)) = 0 ∧∀ i:Fin (2*r),cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
   ∏ i:Fin (2*r),cX h ((a i:O)/(q i:O)) ≤
  (8:O)^(r - 1)*(h:O)^(r - 1)*bg (((cS*cU*S:ℕ):O)*dH*jA) *
  (1/((univ.lcm cR:ℕ):O))*(∏ j:Fin (2*r - 2),((cR j:O)/((cR j).totient:O))) *
  (1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2):=by
 have mY:2*r - 2 = 2*(r - 1):=by omega
 let c5:Fin (2*r):=⟨0,by omega⟩
 let c8:Fin (2*r):=⟨1,by omega⟩
 have kN:c5 ≠ c8:=fun dd=>by have:=cg Fin.val dd;simp[c5,c8]at this
 let c7:ℕ:=univ.lcm cR;let cK:ℕ:=cS*cU*S;have dz:1 ≤ cK:=Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) dY;let ee:Fin (2*r - 1) → ℕ:=fun d7=>if d7.val = 0 then cK else cR ⟨d7.val - 1,by omega⟩
 have nG:∀ d7:Fin (2*r - 1),Squarefree (ee d7) ∧ 1 ≤ ee d7:=fun d7=>by
   dsimp only[ee];split_ifs
   · exact ⟨i8,dz⟩
   · exact ⟨(d9 ⟨d7.val - 1,by omega⟩).1,by have:=(d9 ⟨d7.val - 1,by omega⟩).2;omega⟩
 let dD:ℕ → ℤ × ℤ → ℕ:=fun T p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % (cK:ℤ)).toNat
 let H0:ℕ → O:=fun dy=>(h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*(((eL T).filter (fun p=>dD T p = dy)).card:O)
 let G:Fin (2*r - 1) → ℕ → O:=fun d7 b=>if d7.val = 0 then H0 b else if 1 ≤ b then cX h ((b:O)/(ee d7:O)) else 0
 have lE:∀ d7 b,0 ≤ G d7 b:=fun d7 b=>by
   dsimp only[G];split_ifs
   · exact b7 (by positivity) (af fun _ _=>by positivity)
   · exact dc h _
   · exact le_rfl
 have I4:=dN (by omega:2 ≤ 2*r - 1) ee nG mt 0 G lE;rw[show univ.lcm ee = c7 from kq]at I4;set n7:=(bA (fun d7:Fin (2*r - 1)=>range (ee d7))).filter
   (fun b=>cH (0 + ∑ d7:Fin (2*r - 1),(b d7:O)/(ee d7:O)) = 0)
 have wx:∀ q ∈ iN.filter (fun q=>eH q ∈ Tsub),(∏ i:Fin (2*r),(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin (2*r)=>cN (q i))).filter
         (fun a=>cH (∑ i:Fin (2*r),(a i:O)/(q i:O)) = 0 ∧∀ i:Fin (2*r),cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
       ∏ i:Fin (2*r),cX h ((a i:O)/(q i:O)) ≤
     (∏ j:Fin (2*r - 2),(1/((cR j).totient:O)))*(1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2) * ∑ b ∈ n7,((h:O)^2*(1/((eH q).totient:O)^2)*(((eL (eH q)).filter (fun p=>dD (eH q) p = b ⟨0,by omega⟩)).card:O)) * ∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (b ⟨j.val+1,by omega⟩):=by
   intro q wB;have qK:=(aa.mp wB).1;obtain⟨uy,e5,fd,fp,jc,lV,lf,mX⟩:=rL q qK (aa.mp wB).2;exact k7 hr hh cR d9 cS cU S fS kd dY
     eQ i6 iR q (eH q) uy e5 fd fp jc lV lf mX
     (eL (eH q)) (pZ (eH q)) G lE
     (fun j b=>by
       dsimp only[G,ee];have Kj:(⟨j.val+1,by omega⟩:Fin (2*r - 1)).val ≠ 0:=by dsimp only;omega
       rw[cw Kj,cw Kj];simp only[Nat.add_sub_cancel])
 have xc:∑ q ∈ iN.filter (fun q=>eH q ∈ Tsub),(∏ i:Fin (2*r),(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin (2*r)=>cN (q i))).filter
         (fun a=>cH (∑ i:Fin (2*r),(a i:O)/(q i:O)) = 0 ∧∀ i:Fin (2*r),cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
       ∏ i:Fin (2*r),cX h ((a i:O)/(q i:O)) ≤
     (∏ j:Fin (2*r - 2),(1/((cR j).totient:O)))*(1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2) *
     ∑ b ∈ n7,∏ d7:Fin (2*r - 1),G d7 (b d7):=by
   set tq:O:=(∏ j:Fin (2*r - 2),(1/((cR j).totient:O)))*(1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2);let qI:ℕ → O:=fun T=>∑ b ∈ n7,((h:O)^2*(1/(T.totient:O)^2)*(((eL T).filter (fun p=>dD T p = b ⟨0,by omega⟩)).card:O)) * ∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (b ⟨j.val+1,by omega⟩)
   calc ∑ q ∈ iN.filter (fun q=>eH q ∈ Tsub),
           (∏ i:Fin (2*r),(1/((q i).totient:O))) *
           ∑ a ∈ (bA (fun i:Fin (2*r)=>cN (q i))).filter
               (fun a=>cH (∑ i:Fin (2*r),(a i:O)/(q i:O)) = 0 ∧∀ i:Fin (2*r),cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
             ∏ i:Fin (2*r),cX h ((a i:O)/(q i:O))
       ≤ ∑ q ∈ iN.filter (fun q=>eH q ∈ Tsub),tq*qI (eH q):=ae wx
     _ = tq * ∑ q ∈ iN.filter (fun q=>eH q ∈ Tsub),qI (eH q):=(aA _ _ _).symm
     _ = tq * ∑ T ∈ (iN.filter (fun q=>eH q ∈ Tsub)).image eH,qI T:=by congr 1;exact (aJ nh).symm
     _ ≤ tq * ∑ T ∈ Tsub,qI T:=
         have ve:0 ≤ tq:=b7 (b7 (b7
           (ag fun _ _=>co b9 (bG _))
           (co b9 (bG _)))
           (co b9 (bG _)))
           (co b9 (ca _))
         b3 (ac
           (fun T hT=>by obtain⟨q,hq,rfl⟩:=av.mp hT;exact (aa.mp hq).2)
           fun _ _ _=>af fun _ _=>b7
             (b7 (b7 (ca _) (co b9 (ca _))) (bG _))
             (ag fun _ _=>lE _ _)) ve
     _ = tq * ∑ b ∈ n7,∏ d7:Fin (2*r - 1),G d7 (b d7):=by
         congr 1;dsimp only[qI];rw[aW];apply ad rfl;intro b _
         rw[← aB];have Hm:∏ d7:Fin (2*r - 1),G d7 (b d7) = H0 (b ⟨0,by omega⟩) * ∏ j:Fin (2*r - 2),G ⟨j.val+1,by omega⟩ (b ⟨j.val+1,by omega⟩):=by
           rw[← aR univ _ (al (⟨0,by omega⟩:Fin (2*r - 1)))]
           refine congrArg₂ (· * ·) (by dsimp only[G];rfl) ?_
           refine Finset.prod_bij' (fun d7 _=>⟨d7.val - 1,by omega⟩) (fun j _=>⟨j.val+1,by omega⟩)
             (fun _ _=>al _) (fun _ _=>ap.mpr ⟨by simp[Fin.ext_iff],al _⟩)
             (fun d7 mg=>by have ex:d7.val ≠ 0:=fun h0=>(ap.mp mg).1 (Fin.ext h0);ext;dsimp only;omega)
             (fun _ _=>by ext;dsimp only;omega)
             (fun d7 mg=>by
               have ex:d7.val ≠ 0:=fun h0=>(ap.mp mg).1 (Fin.ext h0)
               have rA:d7 = ⟨d7.val - 1+1,by omega⟩:=Fin.ext (by dsimp only;omega)
               exact congrArg₂ G rA (cg b rA))
         rw[Hm];simp only[H0,aA,cv]
 have xe:∑ b ∈ range cK,G ⟨0,by omega⟩ b^2 ≤ dH*jA:=by
   have dd:∑ b ∈ range cK,G ⟨0,by omega⟩ b^2 = ∑ b ∈ range cK,H0 b^2:=ad rfl fun _ _=>rfl
   rw[dd];exact m3 dz j9 Tsub eL dD
     (fun T _ p _=>by
       dsimp only[dD];have gA:=Int.emod_lt_of_pos ((p.1*cU+p.2*cS)/(T:ℤ)) (by exact_mod_cast (by omega:0 < cK):(0:ℤ) < (cK:ℤ));have pV:=Int.emod_nonneg ((p.1*cU+p.2*cS)/(T:ℤ)) (by exact_mod_cast (by omega:cK ≠ 0):(cK:ℤ) ≠ 0);omega)
     nX v1
 have zc:∏ d7:Fin (2*r - 1),bg ((ee d7:O) * ∑ b ∈ range (ee d7),G d7 b^2) ≤ bg ((cK:O)*dH*jA)*(8:O)^(r - 1)*(h:O)^(r - 1) * ∏ j:Fin (2*r - 2),(cR j:O):=by
   rw[← aR univ _ (al (⟨0,by omega⟩:Fin (2*r - 1)))]
   have E1:bg ((ee ⟨0,by omega⟩:O) * ∑ b ∈ range (ee ⟨0,by omega⟩),G ⟨0,by omega⟩ b^2) ≤ bg ((cK:O)*dH*jA):=by simp only[ee,↓reduceIte];apply bu;rw[cv];exact b3 xe (by positivity)
   have vB:∏ d7 ∈ univ.erase (⟨0,by omega⟩:Fin (2*r - 1)),bg ((ee d7:O) * ∑ b ∈ range (ee d7),G d7 b^2) ≤ (8:O)^(r - 1)*(h:O)^(r - 1) * ∏ j:Fin (2*r - 2),(cR j:O):=by
     have dd:∏ d7 ∈ univ.erase (⟨0,by omega⟩:Fin (2*r - 1)),bg ((ee d7:O) * ∑ b ∈ range (ee d7),G d7 b^2) = ∏ j:Fin (2*r - 2),bg ((cR j:O) * ∑ b ∈ Ico 1 (cR j),cX h ((b:O)/(cR j:O))^2):=by
       refine Finset.prod_bij' (fun d7 _=>⟨d7.val - 1,by omega⟩) (fun j _=>⟨j.val+1,by omega⟩)
         (fun _ _=>al _) (fun _ _=>ap.mpr ⟨by simp[Fin.ext_iff],al _⟩)
         (fun d7 mg=>by have ex:d7.val ≠ 0:=fun h0=>(ap.mp mg).1 (Fin.ext h0);ext;dsimp only;omega)
         (fun _ _=>by ext;dsimp only;omega)
         (fun d7 mg=>by
           have ex:d7.val ≠ 0:=fun h0=>(ap.mp mg).1 (Fin.ext h0)
           have Fk:ee d7 = cR ⟨d7.val - 1,by omega⟩:=by simp[ee,ex]
           rw[Fk];congr 2;have dr:=aV (f:=fun b=>G d7 b^2) (s₁:=Ico 1 (cR ⟨d7.val - 1,by omega⟩)) (s₂:=range (cR ⟨d7.val - 1,by omega⟩))
             (fun b hb=>am.mpr (ao.mp hb).2)
             (fun b hb hnb=>by
               have oN:b = 0:=by rw[am]at hb;rw[ao]at hnb;omega
               subst oN;simp[G,ex])
           rw[← dr];exact ad rfl fun b hb=>by simp[G,ex,(ao.mp hb).1,Fk])
     rw[dd]
     calc _ ≤ ∏ j:Fin (2*r - 2),(bg (8*(h:O))*(cR j:O)):=
           aQ (fun _ _=>bz _) fun j _=>by
             calc _ ≤ bg ((cR j:O)*(8*(cR j:O)*(h:O))):=
                   bu (b3 (cd (dT (d9 j).2 hh) (by gcongr;exact cs _ _)) (by positivity))
               _ = bg ((8*(h:O))*(cR j:O)^2):=by congr 1;ring
               _ = bg (8*(h:O))*(cR j:O):=by rw[bv (by positivity),bw (by positivity)]
       _ = _:=by
           rw[a6,aP,Finset.card_fin];have iH:bg (8*(h:O))^(2*r - 2) = (8:O)^(r - 1)*(h:O)^(r - 1):=by rw[mY,pow_mul,Real.sq_sqrt (by positivity),cB]
           rw[iH]
   calc _ ≤ bg ((cK:O)*dH*jA)*((8:O)^(r - 1)*(h:O)^(r - 1) * ∏ j:Fin (2*r - 2),(cR j:O)):=
         cm E1 vB (ag fun _ _=>bz _) (bz _)
     _ = _:=by ring
 have Dg:(∏ j:Fin (2*r - 2),(1/((cR j).totient:O)))*(∏ j:Fin (2*r - 2),(cR j:O)) = ∏ j:Fin (2*r - 2),((cR j:O)/((cR j).totient:O)):=by
   rw[← a6];exact ah rfl fun _ _=>by ring
 calc _ ≤ _*((1/(c7:O)) * ∏ d7:Fin (2*r - 1),bg ((ee d7:O) * ∑ b ∈ range (ee d7),G d7 b^2)):=
       cd xc (b3 I4 (by positivity))
   _ ≤ _*((1/(c7:O))*(bg ((cK:O)*dH*jA)*(8:O)^(r - 1)*(h:O)^(r - 1) * ∏ j:Fin (2*r - 2),(cR j:O))):=by gcongr
   _ = _:=by rw[← Dg];ring
private lemma jO {cS cU S T h:ℕ} {L:O}
 (f4:0 < cS) (iD:0 < cU) (dY:0 < S) (_Jv:1 ≤ T)
 (c2:(0:O) < (h:O)) (dI:0 < L)
 (f9:bC cS cU) (pt:(S:O)*(T:O) < (h:O)/(2*L))
 (dy:ℕ) :
 let cK:=cS*cU*S;let B0:=bZ (L*((cS*S*T:ℕ):O)/(h:O));let B1:=bZ (L*((cU*S*T:ℕ):O)/(h:O))
 (((Icc (-B0) B0 ×ˢ Icc (-B1) B1).filter fun p=>
  1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧
  (T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).filter
  (fun p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % (cK:ℤ)).toNat = dy)).card ≤ 1:=by
 intro cK B0 B1;have dz:0 < cK:=Nat.mul_pos (Nat.mul_pos f4 iD) dY;have lT:(0:ℤ) < (cK:ℤ):=by exact_mod_cast dz
 rw[Finset.card_le_one];intro p1 gP p2 fA;have Cp:=(aa.mp gP).1;have B8:=(aa.mp fA).1;have x6:((p1.1*(cU:ℤ)+p1.2*(cS:ℤ))/(T:ℤ)) % (cK:ℤ) = ((p2.1*(cU:ℤ)+p2.2*(cS:ℤ))/(T:ℤ)) % (cK:ℤ):=by
   have hb:=(aa.mp gP).2.trans (aa.mp fA).2.symm;have tC:=Int.emod_nonneg ((p1.1*(cU:ℤ)+p1.2*(cS:ℤ))/(T:ℤ)) lT.ne';have Jz:=Int.emod_nonneg ((p2.1*(cU:ℤ)+p2.2*(cS:ℤ))/(T:ℤ)) lT.ne';rw[← Int.toNat_of_nonneg tC,← Int.toNat_of_nonneg Jz,hb]
 have Fo:(cK:ℤ) ∣ (p1.1*(cU:ℤ)+p1.2*(cS:ℤ))/(T:ℤ) -
     (p2.1*(cU:ℤ)+p2.2*(cS:ℤ))/(T:ℤ):=by
   apply Int.dvd_of_emod_eq_zero
   rw[Int.sub_emod,x6,sub_self,Int.zero_emod]
 have Fp:(cK:ℤ)*(T:ℤ) ∣ (p1.1 - p2.1)*(cU:ℤ)+(p1.2 - p2.2)*(cS:ℤ):=by
   have h1:=Int.mul_ediv_cancel' (aa.mp Cp).2.2.2.2.2;have h2:=Int.mul_ediv_cancel' (aa.mp B8).2.2.2.2.2;rw[show (p1.1 - p2.1)*(cU:ℤ)+(p1.2 - p2.2)*(cS:ℤ) = (T:ℤ)*((p1.1*(cU:ℤ)+p1.2*(cS:ℤ))/(T:ℤ) -
         (p2.1*(cU:ℤ)+p2.2*(cS:ℤ))/(T:ℤ)) by linarith only[h1,h2],
     cb (cK:ℤ)]
   exact cn _ Fo
 have kp:∀ (x:ℤ) (B:O),x ∈ Icc (-bZ B) (bZ B) → |(x:O)| ≤ B:=by
   intro x B hx;rw[abs_le];have za:(bZ B:O) ≤ B:=Int.floor_le B;have hl:-(bZ B:O) ≤ (x:O):=by exact_mod_cast (an.mp hx).1
   have hr:(x:O) ≤ (bZ B:O):=by exact_mod_cast (an.mp hx).2
   exact ⟨by linarith only[hl,za],by linarith only[hr,za]⟩
 have mF:∀ (x:ℤ) (M:ℕ),(M:ℤ) ∣ x → |(x:O)| < (M:O) → x = 0:=by
   intro x M Er hxlt;by_contra ex;have h1:M ≤ x.natAbs:=bU (Int.natAbs_pos.mpr ex) (Int.natCast_dvd.mp Er);have h2:(M:O) ≤ |(x:O)|:=by
     rw[show |(x:O)| = (x.natAbs:O) by rw[← Int.cast_abs,Int.abs_eq_natAbs,b0]]
     exact_mod_cast h1
   linarith only[h2,hxlt]
 have nk:(cS:ℤ) ∣ p1.1 - p2.1:=by
   have sg:(cS:ℤ) ∣ (p1.1 - p2.1)*(cU:ℤ)+(p1.2 - p2.2)*(cS:ℤ):=b6 (by exact_mod_cast (show cS ∣ cK*T from ck (ck (ce _ _) _) _)) Fp
   have Lb:(cS:ℤ) ∣ (p1.1 - p2.1)*(cU:ℤ):=by
     rw[show (p1.1 - p2.1)*(cU:ℤ) = ((p1.1 - p2.1)*(cU:ℤ)+(p1.2 - p2.2)*(cS:ℤ)) - (p1.2 - p2.2)*(cS:ℤ) by ring]
     exact dvd_sub sg (cf _ _)
   exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using f9):IsCoprime (cS:ℤ) (cU:ℤ)).dvd_of_dvd_mul_right Lb
 have nz:(cU:ℤ) ∣ p1.2 - p2.2:=by
   have wC:(cU:ℤ) ∣ (p1.1 - p2.1)*(cU:ℤ)+(p1.2 - p2.2)*(cS:ℤ):=b6 (by exact_mod_cast (show cU ∣ cK*T from ck (ck (cf _ _) _) _)) Fp
   have L5:(cU:ℤ) ∣ (p1.2 - p2.2)*(cS:ℤ):=by
     rw[show (p1.2 - p2.2)*(cS:ℤ) = ((p1.1 - p2.1)*(cU:ℤ)+(p1.2 - p2.2)*(cS:ℤ)) - (p1.1 - p2.1)*(cU:ℤ) by ring]
     exact dvd_sub wC (cf _ _)
   exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using f9.symm):IsCoprime (cU:ℤ) (cS:ℤ)).dvd_of_dvd_mul_right L5
 have sf:∀ (M:ℕ),0 < M → 2*(L*((M*S*T:ℕ):O)/(h:O)) < (M:O):=by
   intro M hM;push_cast;have h1:2*L*((S:O)*(T:O)) < (h:O):=by linarith only[(lt_div_iff₀ (by positivity:(0:O) < 2*L)).mp pt]
   rw[show 2*(L*((M:O)*(S:O)*(T:O))/(h:O)) = (M:O)*(2*L*((S:O)*(T:O))/(h:O)) by ring]
   calc _ < (M:O)*1:=mul_lt_mul_of_pos_left ((div_lt_one c2).mpr h1) (by exact_mod_cast hM)
     _ = (M:O):=cz _
 have Rd:p1.1 - p2.1 = 0:=mF _ cS nk (by
   calc |((p1.1 - p2.1:ℤ):O)| = |(p1.1:O) - (p2.1:O)|:=by push_cast;rfl
     _ ≤ |(p1.1:O)| + |(p2.1:O)|:=abs_sub _ _
     _ ≤ 2*(L*((cS*S*T:ℕ):O)/(h:O)):=by
         linarith only[kp _ _ (ax.mp (aa.mp Cp).1).1,kp _ _ (ax.mp (aa.mp B8).1).1]
     _ < (cS:O):=sf cS f4)
 have Rj:p1.2 - p2.2 = 0:=mF _ cU nz (by
   calc |((p1.2 - p2.2:ℤ):O)| = |(p1.2:O) - (p2.2:O)|:=by push_cast;rfl
     _ ≤ |(p1.2:O)| + |(p2.2:O)|:=abs_sub _ _
     _ ≤ 2*(L*((cU*S*T:ℕ):O)/(h:O)):=by
         linarith only[kp _ _ (ax.mp (aa.mp Cp).1).2,kp _ _ (ax.mp (aa.mp B8).1).2]
     _ < (cU:O):=sf cU iD)
 exact Prod.ext (by omega) (by omega)
private lemma lh {Q cS cU S h:ℕ} {L:O}
 (e3:Squarefree Q) (eS:1 ≤ Q) (c2:(0:O) < (h:O)) (dI:0 < L)
 (e4:Finset ℕ)
 (q3:∀ T ∈ e4,1 ≤ T ∧ T ∣ Q ∧ bC T cS ∧ bC T cU ∧(h:O)/L ≤ ((cS*S*T:ℕ):O) ∧ (h:O)/L ≤ ((cU*S*T:ℕ):O))
 (mD:(h:O)/L ≤ ((cS*S:ℕ):O) ∨ (h:O)/L ≤ ((cU*S:ℕ):O)) :
 (h:O)^2 * ∑ T ∈ e4,(1/(T.totient:O)^2)*(((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
   Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
   fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).card:O) ≤
  9*L^2*(cS:O)*(cU:O)*(S:O)^2*(cI Q)^2:=by
 have xo:∀ T ∈ e4,(((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
   Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
   fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).card:O) ≤
  9*L^2*(cS:O)*(cU:O)*(S:O)^2*(T:O)/(h:O)^2:=by
  intro T hT;obtain⟨fp,_,lV,lf,C6,Cv⟩:=q3 T hT;have o0:(0:O) < (T:O):=by exact_mod_cast fp
  set B0:=L*((cS*S*T:ℕ):O)/(h:O);set B1:=L*((cU*S*T:ℕ):O)/(h:O);have Qi:1 ≤ B0:=(cG c2).mpr (by linarith only[(div_le_iff₀ dI).mp C6]);have Ra:1 ≤ B1:=(cG c2).mpr (by linarith only[(div_le_iff₀ dI).mp Cv]);have ou:∀ (B:O) (u v:ℕ) (pW:ℤ),1 ≤ B → bC T u → (h:O)/L ≤ ((v*S:ℕ):O) → B/(T:O) = L*(v:O)*(S:O)/(h:O) → (((Icc (-bZ B) (bZ B)).filter (fun n:ℤ=>(T:ℤ) ∣ n*(u:ℤ)+pW)).card:O) ≤ 3*L*(v:O)*(S:O)/(h:O):=by
    intro B u v pW hB dm hv_big hBdiv;set F:=(Icc (-bZ B) (bZ B)).filter (fun n:ℤ=>(T:ℤ) ∣ n*(u:ℤ)+pW)
    by_cases ex:F.Nonempty
    · obtain⟨c,hc⟩:=ex
      have dr:F ⊆ (Icc (-bZ B) (bZ B)).filter (fun n:ℤ=>(T:ℤ) ∣ n - c):=fun n hn=>
        aa.mpr ⟨(aa.mp hn).1,(Int.isCoprime_iff_nat_coprime.mpr (by simpa using dm):IsCoprime (T:ℤ) (u:ℤ)).dvd_of_dvd_mul_right (by
          rw[show (n - c)*(u:ℤ) = (n*u+pW) - (c*u+pW) by ring]
          exact dvd_sub (aa.mp hn).2 (aa.mp hc).2)⟩
      have hr:(F.card:O) ≤ 2*B/(T:O)+1:=by
        have h1:(F.card:O) ≤ (Nat.floor (2*B/(T:O)):O)+1:=by exact_mod_cast cd (aj dr) (mS B T (by linarith only[hB]) fp c)
        linarith only[h1,Nat.floor_le (by positivity:0 ≤ 2*B/(T:O))]
      have Rl:1 ≤ L*(v:O)*(S:O)/(h:O):=(cG c2).mpr (by
        have:=(div_le_iff₀ dI).mp hv_big;push_cast at this;linarith only[this])
      rw[mul_div_assoc,hBdiv]at hr;linarith only[hr,Rl,show 2*(L*(v:O)*(S:O)/(h:O))+(L*(v:O)*(S:O)/(h:O)) = 3*L*(v:O)*(S:O)/(h:O) by ring]
    · rw[Finset.not_nonempty_iff_eq_empty.mp ex,Finset.card_empty,Nat.cast_zero];positivity
  rcases mD with Px | h1b
  · have dr :
        ((Icc (-bZ B0) (bZ B0) ×ˢ Icc (-bZ B1) (bZ B1)).filter
          fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)) ⊆
        (Icc (-bZ B1) (bZ B1)).biUnion fun n1=>
          ((Icc (-bZ B0) (bZ B0)).filter (fun n0:ℤ=>(T:ℤ) ∣ n0*(cU:ℤ)+n1*(cS:ℤ))).image (fun n0=>(n0,n1)):=
      fun p hp=>aw.mpr
        ⟨p.2,(ax.mp (aa.mp hp).1).2,av.mpr ⟨p.1,aa.mpr ⟨(ax.mp (aa.mp hp).1).1,(aa.mp hp).2.2.2.2.2⟩,rfl⟩⟩
    have E7:(((Icc (-bZ B0) (bZ B0) ×ˢ Icc (-bZ B1) (bZ B1)).filter
          fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).card:O) ≤
        ∑ n1 ∈ Icc (-bZ B1) (bZ B1),(((Icc (-bZ B0) (bZ B0)).filter (fun n0:ℤ=>(T:ℤ) ∣ n0*(cU:ℤ)+n1*(cS:ℤ))).card:O):=by
      exact_mod_cast cd (aj dr) (cd Finset.card_biUnion_le (ae fun _ _=>Finset.card_image_le))
    calc _ ≤ ∑ _n1 ∈ Icc (-bZ B1) (bZ B1),(3*L*(cS:O)*(S:O)/(h:O)):=
          cd E7 (ae fun n1 _=>ou B0 cU cS (n1*cS) Qi lf Px (by simp only[B0];push_cast;field_simp[o0.ne',c2.ne']))
      _ = ((Icc (-bZ B1) (bZ B1)).card:O)*(3*L*(cS:O)*(S:O)/(h:O)):=by rw[aG,b5]
      _ ≤ (3*B1)*(3*L*(cS:O)*(S:O)/(h:O)):=b4 (fa B1 Ra) (by positivity)
      _ = _:=by simp only[B1];push_cast;ring
  · have dr :
        ((Icc (-bZ B0) (bZ B0) ×ˢ Icc (-bZ B1) (bZ B1)).filter
          fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)) ⊆
        (Icc (-bZ B0) (bZ B0)).biUnion fun n0=>
          ((Icc (-bZ B1) (bZ B1)).filter (fun n1:ℤ=>(T:ℤ) ∣ n1*(cS:ℤ)+n0*(cU:ℤ))).image (fun n1=>(n0,n1)):=
      fun p hp=>aw.mpr
        ⟨p.1,(ax.mp (aa.mp hp).1).1,av.mpr ⟨p.2,aa.mpr ⟨(ax.mp (aa.mp hp).1).2,by rw[add_comm];exact (aa.mp hp).2.2.2.2.2⟩,rfl⟩⟩
    have E7:(((Icc (-bZ B0) (bZ B0) ×ˢ Icc (-bZ B1) (bZ B1)).filter
          fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).card:O) ≤
        ∑ n0 ∈ Icc (-bZ B0) (bZ B0),
        (((Icc (-bZ B1) (bZ B1)).filter (fun n1:ℤ=>(T:ℤ) ∣ n1*(cS:ℤ)+n0*(cU:ℤ))).card:O):=by
      exact_mod_cast cd (aj dr) (cd Finset.card_biUnion_le (ae fun _ _=>Finset.card_image_le))
    calc _ ≤ ∑ _n0 ∈ Icc (-bZ B0) (bZ B0),(3*L*(cU:O)*(S:O)/(h:O)):=
          cd E7 (ae fun n0 _=>ou B1 cS cU (n0*cU) Ra lV h1b (by simp only[B1];push_cast;field_simp[o0.ne',c2.ne']))
      _ = ((Icc (-bZ B0) (bZ B0)).card:O)*(3*L*(cU:O)*(S:O)/(h:O)):=by rw[aG,b5]
      _ ≤ (3*B0)*(3*L*(cU:O)*(S:O)/(h:O)):=b4 (fa B0 Qi) (by positivity)
      _ = _:=by simp only[B0];push_cast;ring
 have zA:e4 ⊆ Q.divisors:=fun T hT=>bD.mpr ⟨(q3 T hT).2.1,by omega⟩
 calc _ ≤ (h:O)^2 * ∑ T ∈ e4,(1/(T.totient:O)^2)*(9*L^2*(cS:O)*(cU:O)*(S:O)^2*(T:O)/(h:O)^2):=
       b3 (ae fun T hT=>b3 (xo T hT) (by positivity)) (by positivity)
   _ = 9*L^2*(cS:O)*(cU:O)*(S:O)^2 * ∑ T ∈ e4,((T:O)/(T.totient:O)^2):=by
       rw[aA,aA];exact ad rfl fun _ _=>by field_simp[c2.ne']
   _ ≤ 9*L^2*(cS:O)*(cU:O)*(S:O)^2 * ∑ T ∈ Q.divisors,((T:O)/(T.totient:O)^2):=b3 (ac zA fun _ _ _=>by positivity) (by positivity)
   _ ≤ _:=b3 (ks e3) (by positivity)
private lemma ll {cS cU S U h:ℕ} {L δ f3:O}
 (fS:2 ≤ cS) (dY:1 ≤ S) (pd:1 ≤ U)
 (c2:(0:O) < (h:O)) (dI:0 < L) (iT:1 ≤ L) (fY:0 < δ)
 (f9:bC cS cU)
 (ph:((cS*S:ℕ):O) < (h:O)/L)
 (pz:((cU*S:ℕ):O) < (h:O)/L)
 (tT:(S:O)*(U:O) < (h:O)/(2*L))
 (Lh:1 ≤ 2*L*(cS:O)*(S:O)*(U:O)/(h:O))
 (vd:1 ≤ 2*L*(cU:O)*(S:O)*(U:O)/(h:O))
 (jS:∀ (K:ℕ),0 < K → ∀ (X:O),0 < X → ∑ T ∈ K.divisors.filter (fun T:ℕ=>Squarefree T ∧ X < (T:O)),(((T:O)/(T.totient:O))^2/(T:O)) ≤ f3*(K:O) ^ δ / bg X)
 (lL:0 < f3)
 (B:Finset ℕ)
 (li:∀ T ∈ B,Squarefree T ∧ U ≤ T ∧ T ≤ 2*U) :
 (h:O)^2 * ∑ T ∈ B,(1/(T.totient:O)^2)*(((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
   Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
   fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).card:O) ≤
  36*f3*bg 2*(4:O) ^ δ * L^2*(h:O)^(2 * δ)*(cS:O)*(cU:O)*(S:O)^2*bg (U:O):=by
 have ey:(0:O) < (U:O):=by exact_mod_cast pd
 set M0:O:=2*L*(cS:O)*(S:O)*(U:O)/(h:O);set M1:O:=2*L*(cU:O)*(S:O)*(U:O)/(h:O);set Bc:=(Icc (-bZ M0) (bZ M0) ×ˢ Icc (-bZ M1) (bZ M1)).filter
   fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU
 have uG:∀ T ∈ B,((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
       Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
       fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)) ⊆ Bc:=fun T hTb p hp=>by
   have Sq:(T:O) ≤ 2*(U:O):=by exact_mod_cast (li T hTb).2.2
   have Ax:bZ (L*((cS*S*T:ℕ):O)/(h:O)) ≤ bZ M0:=Int.floor_mono (by
     simp only[M0];push_cast
     calc _ ≤ L*((cS:O)*(S:O)*(2*(U:O)))/(h:O):=by gcongr
       _ = _:=by ring)
   have un:bZ (L*((cU*S*T:ℕ):O)/(h:O)) ≤ bZ M1:=Int.floor_mono (by
     simp only[M1];push_cast
     calc _ ≤ L*((cU:O)*(S:O)*(2*(U:O)))/(h:O):=by gcongr
       _ = _:=by ring)
   have jz:=ax.mp (aa.mp hp).1;have hc:=(aa.mp hp).2;exact aa.mpr ⟨ax.mpr
     ⟨an.mpr ⟨by linarith only[(an.mp jz.1).1,Ax],by linarith only[(an.mp jz.1).2,Ax]⟩,an.mpr ⟨by linarith only[(an.mp jz.2).1,un],by linarith only[(an.mp jz.2).2,un]⟩⟩,
     hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1⟩
 have xj:∀ p ∈ Bc,∑ T ∈ B.filter (fun T:ℕ=>(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)),(1/(T.totient:O)^2) ≤ f3*bg 2*(4:O) ^ δ * (h:O)^(2 * δ)/((U:O)*bg (U:O)):=by
   intro p hp;set K:=(p.1*(cU:ℤ)+p.2*(cS:ℤ)).natAbs;have uj:0 < K:=Int.natAbs_pos.mpr fun hz=>by
     have Ac:cS ∣ p.1.natAbs:=Int.natCast_dvd.mp
       ((Int.isCoprime_iff_nat_coprime.mpr (by simpa using f9):IsCoprime (cS:ℤ) (cU:ℤ)).dvd_of_dvd_mul_right ⟨-p.2,by linarith only[hz]⟩)
     have xd:bC p.1.natAbs cS:=(aa.mp hp).2.2.2.1;have h1:cS ∣ 1:=by rw[← xd.gcd_eq_one];exact bY Ac (dvd_refl _)
     have:=bU (by norm_num) h1;omega
   have E3:(K:O) ≤ 4*(h:O)^2:=by
     have jz:=ax.mp (aa.mp hp).1;have Mc:|(p.1:O)| ≤ M0:=abs_le.mpr ⟨by linarith only[(by exact_mod_cast (an.mp jz.1).1:-(bZ M0:O) ≤ p.1),Int.floor_le M0],
       by linarith only[(by exact_mod_cast (an.mp jz.1).2:(p.1:O) ≤ bZ M0),Int.floor_le M0]⟩
     have Ld:|(p.2:O)| ≤ M1:=abs_le.mpr ⟨by linarith only[(by exact_mod_cast (an.mp jz.2).1:-(bZ M1:O) ≤ p.2),Int.floor_le M1],
       by linarith only[(by exact_mod_cast (an.mp jz.2).2:(p.2:O) ≤ bZ M1),Int.floor_le M1]⟩
     have Tx:(K:O) = |(p.1:O)*(cU:O)+(p.2:O)*(cS:O)|:=by
       rw[show (K:O) = |((p.1*(cU:ℤ)+p.2*(cS:ℤ):ℤ):O)| by rw[← b0,Int.natCast_natAbs,Int.cast_abs]];push_cast;rfl
     have Ka:(1:O) ≤ (S:O):=by exact_mod_cast dY
     have K3:(cS:O)*(S:O) < (h:O)/L:=by exact_mod_cast ph
     have Mi:(cU:O)*(S:O) < (h:O)/L:=by exact_mod_cast pz
     calc (K:O) ≤ |(p.1:O)| * (cU:O) + |(p.2:O)| * (cS:O):=by
           rw[Tx];refine cd (abs_add_le _ _) ?_;simp only[cA,b8 (by positivity:(0:O) ≤ cU),b8 (by positivity:(0:O) ≤ cS)];exact le_rfl
       _ ≤ M0*(cU:O)+M1*(cS:O):=by gcongr
       _ = 4*L*(cS:O)*(cU:O)*(S:O)*(U:O)/(h:O):=by simp only[M0,M1];ring
       _ ≤ 4*L*((cS:O)*(S:O))*((cU:O)*(S:O))*((S:O)*(U:O))/(h:O):=by
           have Ln:(1:O) ≤ (S:O)^2:=by nlinarith only[Ka]
           have gW:(cS:O)*(cU:O)*(S:O)*(U:O) ≤ (cS:O)*(cU:O)*(S:O)^3*(U:O):=by nlinarith only[Ln,(by positivity:0 ≤ (cS:O)*(cU:O)*(S:O)*(U:O))]
           have:=ci (b3 gW (by positivity:0 ≤ 4*L)) c2.le;rw[show 4*L*((cS:O)*(S:O))*((cU:O)*(S:O))*((S:O)*(U:O)) = 4*L*((cS:O)*(cU:O)*(S:O)^3*(U:O)) by ring]
           rw[show 4*L*(cS:O)*(cU:O)*(S:O)*(U:O) = 4*L*((cS:O)*(cU:O)*(S:O)*(U:O)) by ring]
           exact this
       _ ≤ 4*L*((h:O)/L)*((h:O)/L)*((h:O)/(2*L))/(h:O):=by gcongr
       _ = 2*(h:O)^2/L^2:=by field_simp[dI.ne',c2.ne'];ring
       _ ≤ 4*(h:O)^2:=cd (div_le_self (by positivity) (by nlinarith only[iT])) (by linarith only[ca (h:O)])
   have Fg:B.filter (fun T:ℕ=>(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)) ⊆
       K.divisors.filter (fun T:ℕ=>Squarefree T ∧ (U:O)/2 < (T:O)):=fun T hT=>by
     have Ko:=li T (aa.mp hT).1;exact aa.mpr ⟨bD.mpr ⟨Int.natCast_dvd.mp (aa.mp hT).2,uj.ne'⟩,Ko.1,by linarith only[(by exact_mod_cast Ko.2.1:(U:O) ≤ (T:O)),ey]⟩
   have Mb:(K:O) ^ δ ≤ (4:O) ^ δ * (h:O)^(2 * δ):=by
     calc _ ≤ (4*(h:O)^2) ^ δ:=br (by positivity) E3 fY.le
       _ = _:=by rw[Real.mul_rpow (by norm_num) (by positivity),← bn (h:O) 2,← bk c2.le];push_cast;rfl
   calc _ ≤ (1/(U:O)) * ∑ T ∈ B.filter (fun T:ℕ=>(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)),(((T:O)/(T.totient:O))^2/(T:O)):=by
         rw[aA];apply ae;intro T hT;have y3:(U:O) ≤ (T:O):=by exact_mod_cast (li T (aa.mp hT).1).2.1
         have S7:(0:O) < (T:O):=lt_of_lt_of_le ey y3;have xU:(T.totient:O) ≠ 0:=by exact_mod_cast (Nat.totient_pos.mpr (by have:=(li T (aa.mp hT).1).2.1;omega)).ne'
         rw[show 1/(T.totient:O)^2 = (1/(T:O))*(((T:O)/(T.totient:O))^2/(T:O)) by field_simp[S7.ne',xU]]
         exact b4 (one_div_le_one_div_of_le ey y3) (by positivity)
     _ ≤ (1/(U:O))*(f3*(K:O) ^ δ / bg ((U:O)/2)):=b3 (cd (ac Fg fun _ _ _=>by positivity) (jS K uj ((U:O)/2) (by positivity))) (by positivity)
     _ ≤ (1/(U:O))*(f3*((4:O) ^ δ * (h:O)^(2 * δ))/(bg (U:O)/bg 2)):=by rw[Real.sqrt_div (by positivity)];gcongr
     _ = _:=by field_simp[ey.ne',(Real.sqrt_pos.mpr ey).ne',(Real.sqrt_pos.mpr (by norm_num:(0:O) < 2)).ne']
 have En:(Bc.card:O) ≤ 36*L^2*(cS:O)*(cU:O)*(S:O)^2*(U:O)^2/(h:O)^2:=by
   have E7:(Bc.card:O) ≤ ((Icc (-bZ M0) (bZ M0)).card:O)*((Icc (-bZ M1) (bZ M1)).card:O):=by exact_mod_cast (by rw[← Finset.card_product];exact aj (ak _ _))
   calc _ ≤ (3*M0)*(3*M1):=cd E7 (cm (fa M0 Lh) (fa M1 vd) (by positivity) (by positivity))
     _ = _:=by simp only[M0,M1];ring
 calc _ ≤ (h:O)^2 * ∑ T ∈ B,∑ p ∈ Bc.filter (fun p=>(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)),(1/(T.totient:O)^2):=
       b3 (ae fun T hT=>by
         rw[aG,b5,cb];exact b4 (by exact_mod_cast aj fun p hp=>aa.mpr ⟨uG T hT hp,(aa.mp hp).2.2.2.2.2⟩) (by positivity)) (by positivity)
   _ = (h:O)^2 * ∑ p ∈ Bc,∑ T ∈ B.filter (fun T:ℕ=>(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)),(1/(T.totient:O)^2):=by congr 1;simp_rw [bc];exact aW
   _ ≤ (h:O)^2*((Bc.card:O)*(f3*bg 2*(4:O) ^ δ * (h:O)^(2 * δ)/((U:O)*bg (U:O)))):=by rw[← b5,← aG];exact b3 (ae xj) (by positivity)
   _ ≤ (h:O)^2*((36*L^2*(cS:O)*(cU:O)*(S:O)^2*(U:O)^2/(h:O)^2)*(f3*bg 2*(4:O) ^ δ * (h:O)^(2 * δ)/((U:O)*bg (U:O)))):=by gcongr
   _ = _:=by
       have o6:=(Real.sqrt_pos.mpr ey).ne';have o1:=Real.mul_self_sqrt ey.le;field_simp[c2.ne',ey.ne',o6];nlinarith only[o1]
private lemma kx {α:Type*} {r h Q cS cU S:ℕ}
 {L δ α_log ds C_3a C_3_tot F_outer:O}
 (gz:(1:O) ≤ (h:O)) (c2:(0:O) < (h:O))
 (dI:0 < L) (fY:0 < δ) (kU:0 < α_log)
 (e3:Squarefree Q) (eS:1 ≤ Q) (dY:1 ≤ S)
 (fH:0 < ds) (l3:1 ≤ ds)
 (qF:C_3a = 6*bg (bi 12)*(8:O)^(r - 1))
 (qV:C_3a ≤ C_3_tot) (Fc:0 ≤ F_outer) (fi:1 ≤ cI Q)
 (ko:(h:O)^(r - 1)*(h:O) = (h:O)^(r:O))
 (c7:ℕ) (cR:Fin (2*r - 2) → ℕ)
 (qs:F_outer = (1/(c7:O))*(∏ j:Fin (2*r - 2),((cR j:O)/((cR j).totient:O)))*((cS:O)/(cS.totient:O))*((cU:O)/(cU.totient:O))*((S:O)/(S.totient:O))^2)
 (iN:Finset α) (g:α → O) (eH:α → ℕ)
 (la:∀ T ∈ iN.image eH,Squarefree T ∧ 1 ≤ T ∧ T ∣ Q ∧bC T cS ∧ bC T cU ∧ds ≤ (S:O)*(T:O) ∧(h:O)/L ≤ ((cS*S*T:ℕ):O) ∧ (h:O)/L ≤ ((cU*S*T:ℕ):O))
 (fN:∀ T ∈ iN.image eH,∀ dy:ℕ,(((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
   Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
   fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).filter
   (fun p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % ((cS*cU*S:ℕ):ℤ)).toNat = dy)).card ≤ 1)
 (fM:∀ (Tsub:Finset ℕ) (dH jA:O),Tsub ⊆ iN.image eH → 0 ≤ dH → 0 ≤ jA → (∀ dy ∈ range (cS*cU*S),(h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*((((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
    Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
    fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).filter
    (fun p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % ((cS*cU*S:ℕ):ℤ)).toNat = dy)).card:O) ≤ dH) →
  (h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*(((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
    Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
    fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).card:O) ≤ jA →
  ∑ q ∈ iN.filter (fun q=>eH q ∈ Tsub),g q ≤ (8:O)^(r - 1)*(h:O)^(r - 1)*bg (((cS*cU*S:ℕ):O)*dH*jA)*(1/(c7:O))*(∏ j:Fin (2*r - 2),((cR j:O)/((cR j).totient:O)))*(1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2))
 (mD:(h:O)/L ≤ ((cS*S:ℕ):O) ∨ (h:O)/L ≤ ((cU*S:ℕ):O)) :
 ∑ q ∈ iN,g q ≤ C_3_tot*(h:O)^(r:O)*L*(h:O) ^ δ * (h:O) ^ α_log*(cI Q)*F_outer /
   ds^((1:O)/4):=by
 have iV:0 ≤ cI Q:=by linarith only[fi]
 have xP:0 ≤ C_3a:=by rw[qF];positivity
 have vL:0 ≤ C_3_tot:=cd xP qV;set e4:=iN.image eH;set wK:O:=max (1/2:O) (ds/(S:O));have sC:0 < wK:=lt_of_lt_of_le (by norm_num) (ct _ _);have ya:ds ≤ (S:O)*wK:=by
   have Jr:(0:O) < (S:O):=by exact_mod_cast dY
   calc ds = (S:O)*(ds/(S:O)):=by field_simp[Jr.ne']
     _ ≤ (S:O)*wK:=b3 (cu _ _) Jr.le
 set dH:=4*bi 12*(h:O)^2/wK;set jA:=9*L^2*(cS:O)*(cU:O)*(S:O)^2*(cI Q)^2;have sQ:∀ dy ∈ range (cS*cU*S),(h:O)^2 * ∑ T ∈ e4,(1/(T.totient:O)^2)*((((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
       Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
       fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).filter
       (fun p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % ((cS*cU*S:ℕ):ℤ)).toNat = dy)).card:O) ≤ dH:=fun dy _=>by
   have ht:∑ T ∈ e4,(1/(T.totient:O)^2) ≤ (2*bi 12)/(wK/2):=dC e4 (by positivity) fun T hTm=>by
       have hp:=la T hTm;have yG:(1:O) ≤ (T:O):=by exact_mod_cast hp.2.1
       have Jr:(0:O) < (S:O):=by exact_mod_cast dY
       have Bl:wK ≤ (T:O):=max_le (by linarith only[yG])
         ((div_le_iff₀ Jr).mpr (by linarith only[hp.2.2.2.2.2.1]))
       exact ⟨hp.1,by linarith only[Bl,yG]⟩
   calc _ ≤ (h:O)^2 * ∑ T ∈ e4,(1/(T.totient:O)^2)*1:=
         b3 (ae fun T hT=>b3 (by exact_mod_cast fN T hT dy) (by positivity)) (by positivity)
     _ ≤ (h:O)^2*((2*bi 12)/(wK/2)):=by simpa only[cz]using b3 ht (by positivity)
     _ = dH:=by simp only[dH];field_simp[sC.ne'];ring
 have yh:=lh e3 eS c2 dI e4
   (fun T hTm=>let hp:=la T hTm;⟨hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2⟩) mD
 have sB:=fM e4 dH jA Subset.rfl (by positivity) (by positivity) sQ yh;rw[Finset.filter_true_of_mem fun q hq=>Finset.mem_image_of_mem eH hq]at sB
 have zH:bg (((cS*cU*S:ℕ):O)*dH*jA) ≤ 6*bg (bi 12)*(h:O)*L*(cI Q)*((cS:O)*(cU:O)*(S:O)^2)/ds^((1:O)/4):=by
   have dd:((cS*cU*S:ℕ):O)*dH*jA = (36*bi 12)*((h:O)*L*(cI Q)*((cS:O)*(cU:O)*(S:O)^2))^2/((S:O)*wK):=by
     simp only[dH,jA];push_cast;field_simp[sC.ne',(by exact_mod_cast (by omega:S ≠ 0):(S:O) ≠ 0)];ring
   rw[dd,Real.sqrt_div (by positivity),bv (by positivity),
     show bg (36*bi 12) = 6*bg (bi 12) by rw[bv (by norm_num),show bg 36 = 6 by norm_num],
     bw (by positivity)]
   have tI:ds^((1:O)/4) ≤ bg ((S:O)*wK):=by
     calc ds^((1:O)/4) ≤ ds^((1:O)/2):=bs l3 (by norm_num)
       _ = bg ds:=(Real.sqrt_eq_rpow ds).symm
       _ ≤ bg ((S:O)*wK):=bu ya
   rw[show 6*bg (bi 12)*((h:O)*L*cI Q*((cS:O)*(cU:O)*(S:O)^2)) = 6*bg (bi 12)*(h:O)*L*cI Q*((cS:O)*(cU:O)*(S:O)^2) by ring]
   exact cj (by positivity) (bo fH _) tI
 have Bu:1 ≤ (h:O) ^ δ * (h:O) ^ α_log:=one_le_mul_of_one_le_of_one_le (bt gz fY.le) (bt gz kU.le)
 calc ∑ q ∈ iN,g q ≤ (8:O)^(r - 1)*(h:O)^(r - 1) *
       (6*bg (bi 12)*(h:O)*L*(cI Q)*((cS:O)*(cU:O)*(S:O)^2)/ds^((1:O)/4)) *
       (1/(c7:O))*(∏ j:Fin (2*r - 2),((cR j:O)/((cR j).totient:O))) *
       (1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2):=
       cd sB (by gcongr)
   _ = C_3a*((h:O)^(r - 1)*(h:O))*L*1*(cI Q)*F_outer/ds^((1:O)/4):=by rw[qF,qs];ring
   _ = (C_3a*1)*((h:O)^(r:O)*L*(cI Q)*F_outer/ds^((1:O)/4)):=by rw[ko];ring
   _ ≤ (C_3_tot*((h:O) ^ δ * (h:O) ^ α_log))*((h:O)^(r:O)*L*(cI Q)*F_outer/ds^((1:O)/4)):=b4 (cm qV Bu b9 (by positivity)) (by positivity)
   _ = _:=by ring
private lemma ky {α:Type*} {r h Q cS cU S:ℕ}
 {L δ α_log ds f3 ji C_3b_one C_3_tot F_outer:O}
 (c2:(0:O) < (h:O)) (dI:0 < L) (iT:1 ≤ L) (fY:0 < δ)
 (_Ju:1 ≤ Q) (fS:2 ≤ cS) (dY:1 ≤ S) (f9:bC cS cU)
 (fH:0 < ds) (lL:0 < f3)
 (qw:C_3b_one = 12*bg (bi 12*f3*bg 2*(4:O) ^ δ)*(2:O)^((1:O)/4)*(8:O)^(r - 1))
 (ut:0 ≤ ji) (qV:C_3b_one*ji ≤ C_3_tot) (Fc:0 ≤ F_outer)
 (ko:(h:O)^(r - 1)*(h:O) = (h:O)^(r:O))
 (fi:1 ≤ cI Q)
 (wR:((Nat.log 2 h+1:ℕ):O) ≤ ji*(h:O) ^ α_log)
 (jS:∀ (K:ℕ),0 < K → ∀ (X:O),0 < X → ∑ T ∈ K.divisors.filter (fun T:ℕ=>Squarefree T ∧ X < (T:O)),(((T:O)/(T.totient:O))^2/(T:O)) ≤ f3*(K:O) ^ δ / bg X)
 (c7:ℕ) (cR:Fin (2*r - 2) → ℕ)
 (qs:F_outer = (1/(c7:O))*(∏ j:Fin (2*r - 2),((cR j:O)/((cR j).totient:O)))*((cS:O)/(cS.totient:O))*((cU:O)/(cU.totient:O))*((S:O)/(S.totient:O))^2)
 (iN:Finset α) (g:α → O) (eH:α → ℕ)
 (la:∀ T ∈ iN.image eH,Squarefree T ∧ 1 ≤ T ∧ T < h ∧ds ≤ (S:O)*(T:O) ∧ (S:O)*(T:O) < (h:O)/(2*L) ∧(h:O)/L ≤ ((cS*S*T:ℕ):O) ∧ (h:O)/L ≤ ((cU*S*T:ℕ):O))
 (fN:∀ T ∈ iN.image eH,∀ dy:ℕ,(((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
   Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
   fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).filter
   (fun p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % ((cS*cU*S:ℕ):ℤ)).toNat = dy)).card ≤ 1)
 (fM:∀ (Tsub:Finset ℕ) (dH jA:O),Tsub ⊆ iN.image eH → 0 ≤ dH → 0 ≤ jA → (∀ dy ∈ range (cS*cU*S),(h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*((((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
    Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
    fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).filter
    (fun p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % ((cS*cU*S:ℕ):ℤ)).toNat = dy)).card:O) ≤ dH) →
  (h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*(((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
    Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
    fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).card:O) ≤ jA →
  ∑ q ∈ iN.filter (fun q=>eH q ∈ Tsub),g q ≤ (8:O)^(r - 1)*(h:O)^(r - 1)*bg (((cS*cU*S:ℕ):O)*dH*jA)*(1/(c7:O))*(∏ j:Fin (2*r - 2),((cR j:O)/((cR j).totient:O)))*(1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2))
 (ph:((cS*S:ℕ):O) < (h:O)/L)
 (pz:((cU*S:ℕ):O) < (h:O)/L) :
 ∑ q ∈ iN,g q ≤ C_3_tot*(h:O)^(r:O)*L*(h:O) ^ δ * (h:O) ^ α_log*(cI Q)*F_outer /
   ds^((1:O)/4):=by
 have xn:0 ≤ C_3b_one:=by rw[qw];positivity
 have vL:0 ≤ C_3_tot:=cd (b7 xn ut) qV;have iV:0 ≤ cI Q:=by linarith only[fi]
 set e4:=iN.image eH;let vz:ℕ → Finset ℕ:=fun j=>e4.filter (fun T=>2^j ≤ T ∧ T < 2^(j+1))
 have zZ:Set.PairwiseDisjoint (range (Nat.log 2 h+1):Set ℕ) (fun j=>iN.filter (fun q=>eH q ∈ vz j)):=by
   intro j1 _ j2 _ ex;dsimp only[Function.onFun];rw[aX];intro q h1 h2;have oE:=(aa.mp (aa.mp h1).2).2;have w0:=(aa.mp (aa.mp h2).2).2;rcases lt_or_gt_of_ne ex with gA | tz
   · have:=Nat.pow_le_pow_right (by norm_num:1 ≤ 2) (by omega:j1+1 ≤ j2);omega
   · have:=Nat.pow_le_pow_right (by norm_num:1 ≤ 2) (by omega:j2+1 ≤ j1);omega
 have uT:∑ q ∈ iN,g q = ∑ j ∈ range (Nat.log 2 h+1),∑ q ∈ iN.filter (fun q=>eH q ∈ vz j),g q:=by
   rw[← Finset.sum_biUnion zZ];congr 1;ext q;simp only[aw,am,aa,vz];refine ⟨fun hq=>?_,fun ⟨_,_,hq,_⟩=>hq⟩
   have hp:=la (eH q) (Finset.mem_image_of_mem eH hq);have fp:=hp.2.1;have pq:=hp.2.2.1;exact ⟨Nat.log 2 (eH q),Nat.lt_succ_of_le (Nat.log_mono_right pq.le),hq,Finset.mem_image_of_mem eH hq,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) _⟩
 have rJ:∀ j ∈ range (Nat.log 2 h+1),∑ q ∈ iN.filter (fun q=>eH q ∈ vz j),g q ≤ C_3b_one*(h:O)^(r:O)*L*(h:O) ^ δ * F_outer/ds^((1:O)/4):=by
   intro j _;by_cases ex:(vz j).Nonempty
   · obtain⟨T0,pA⟩:=ex
     set U:ℕ:=2^j;have pd:1 ≤ U:=Nat.one_le_pow _ _ (by norm_num);have ey:(0:O) < (U:O):=by exact_mod_cast pd
     have lB:=la T0 (aa.mp pA).1;have nL:(T0:O) < 2*(U:O):=by exact_mod_cast (by have:=(aa.mp pA).2.2;rw[pow_succ']at this;exact this:T0 < 2*U)
     have Cr:ds/2 ≤ (S:O)*(U:O):=by linarith only[lB.2.2.2.1,b3 nL.le (by positivity:(0:O) ≤ S)]
     have tT:(S:O)*(U:O) < (h:O)/(2*L):=lt_of_le_of_lt (b3 (by exact_mod_cast (aa.mp pA).2.1) (by positivity)) lB.2.2.2.2.1;set M0:O:=2*L*(cS:O)*(S:O)*(U:O)/(h:O);set M1:O:=2*L*(cU:O)*(S:O)*(U:O)/(h:O);have Lh:1 ≤ M0:=(cG c2).mpr (by
       have h1:=(div_le_iff₀ dI).mp lB.2.2.2.2.2.1;push_cast at h1;nlinarith only[h1,b3 nL.le (by positivity:0 ≤ (cS:O)*(S:O)),dI])
     have vd:1 ≤ M1:=(cG c2).mpr (by
       have h1:=(div_le_iff₀ dI).mp lB.2.2.2.2.2.2;push_cast at h1;nlinarith only[h1,b3 nL.le (by positivity:0 ≤ (cU:O)*(S:O)),dI])
     set dH:=4*bi 12*(h:O)^2/(U:O);set jA:=36*f3*bg 2*(4:O) ^ δ * L^2*(h:O)^(2 * δ)*(cS:O)*(cU:O)*(S:O)^2*bg (U:O);have sK:∀ dy ∈ range (cS*cU*S),(h:O)^2 * ∑ T ∈ vz j,(1/(T.totient:O)^2)*((((Icc (-bZ (L*((cS*S*T:ℕ):O)/(h:O))) (bZ (L*((cS*S*T:ℕ):O)/(h:O))) ×ˢ
           Icc (-bZ (L*((cU*S*T:ℕ):O)/(h:O))) (bZ (L*((cU*S*T:ℕ):O)/(h:O)))).filter
           fun p=>1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧(T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)).filter
           (fun p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % ((cS*cU*S:ℕ):ℤ)).toNat = dy)).card:O) ≤ dH:=fun dy _=>by
       have ht:=dC (vz j) (by positivity:0 < (U:O)/2) fun T hTb=>
         ⟨(la T (aa.mp hTb).1).1,by linarith only[(by exact_mod_cast (aa.mp hTb).2.1:(U:O) ≤ (T:O)),ey]⟩
       calc _ ≤ (h:O)^2 * ∑ T ∈ vz j,(1/(T.totient:O)^2)*1:=
             b3 (ae fun T hTb=>b3 (by exact_mod_cast fN T (aa.mp hTb).1 dy) (by positivity)) (by positivity)
         _ ≤ (h:O)^2*((2*bi 12)/((U:O)/2)):=by simpa only[cz]using b3 ht (by positivity)
         _ = dH:=by simp only[dH];field_simp[ey.ne'];ring
     have yo:=ll fS dY pd c2 dI iT fY f9
       ph pz tT Lh vd jS lL (vz j)
       (fun T hTb=>⟨(la T (aa.mp hTb).1).1,(aa.mp hTb).2.1,
         by have:=(aa.mp hTb).2.2;rw[pow_succ']at this;exact this.le⟩)
     have sB:=fM (vz j) dH jA (ak _ _) (by positivity) (by positivity) sK yo;have zH:bg (((cS*cU*S:ℕ):O)*dH*jA) ≤ 12*bg (bi 12*f3*bg 2*(4:O) ^ δ)*(2:O)^((1:O)/4)*(h:O)*L*(h:O) ^ δ * ((cS:O)*(cU:O)*(S:O)^2)/ds^((1:O)/4):=by
       have dd:((cS*cU*S:ℕ):O)*dH*jA = (144*(bi 12*f3*bg 2*(4:O) ^ δ))*((h:O)*L*(h:O) ^ δ * ((cS:O)*(cU:O)*(S:O)^2))^2/((S:O)*bg (U:O)):=by
         simp only[dH,jA];push_cast;have o6:=(Real.sqrt_pos.mpr ey).ne';have o1:=Real.mul_self_sqrt ey.le;have Pt:((h:O) ^ δ)^2 = (h:O)^(2 * δ):=by rw[← bn _ 2,← bk c2.le];ring_nf
         rw[← Pt];field_simp[ey.ne',(by exact_mod_cast (by omega:S ≠ 0):(S:O) ≠ 0),o6];nlinarith only[o1]
       rw[dd,Real.sqrt_div (by positivity),bv (by positivity),
         show bg (144*(bi 12*f3*bg 2*(4:O) ^ δ)) = 12*bg (bi 12*f3*bg 2*(4:O) ^ δ) by rw[bv (by norm_num),show bg 144 = 12 by norm_num],
         bw (by positivity)]
       have tI:ds^((1:O)/4)/(2:O)^((1:O)/4) ≤ bg ((S:O)*bg (U:O)):=by
         calc _ = (ds/2)^((1:O)/4):=(Real.div_rpow fH.le (by norm_num) _).symm
           _ = bg (bg (ds/2)):=by rw[Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← bk (by positivity)];norm_num
           _ ≤ bg ((S:O)*bg (U:O)):=bu (by
               calc bg (ds/2) ≤ bg ((S:O)*(U:O)):=bu Cr
                 _ = bg (S:O)*bg (U:O):=bv (by positivity) _
                 _ ≤ (S:O)*bg (U:O):=b4 (by
                     have Ka:(1:O) ≤ (S:O):=by exact_mod_cast dY
                     calc bg (S:O) ≤ bg ((S:O)^2):=bu (by nlinarith only[Ka])
                       _ = (S:O):=bw (by linarith only[Ka])) (bz _))
       calc _ ≤ 12*bg (bi 12*f3*bg 2*(4:O) ^ δ)*((h:O)*L*(h:O) ^ δ * ((cS:O)*(cU:O)*(S:O)^2))/(ds^((1:O)/4)/(2:O)^((1:O)/4)):=
             cj (by positivity) (by positivity) tI
         _ = _:=by field_simp[(bo fH _).ne',(bo (by norm_num:(0:O) < 2) _).ne']
     calc _ ≤ (8:O)^(r - 1)*(h:O)^(r - 1) *
           (12*bg (bi 12*f3*bg 2*(4:O) ^ δ)*(2:O)^((1:O)/4)*(h:O)*L*(h:O) ^ δ * ((cS:O)*(cU:O)*(S:O)^2)/ds^((1:O)/4)) *
           (1/(c7:O))*(∏ j:Fin (2*r - 2),((cR j:O)/((cR j).totient:O))) *
           (1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2):=
           cd sB (by gcongr)
       _ = C_3b_one*((h:O)^(r - 1)*(h:O))*L*(h:O) ^ δ * F_outer/ds^((1:O)/4):=by rw[qw,qs];ring
       _ = _:=by rw[ko]
   · rw[Finset.not_nonempty_iff_eq_empty.mp ex];simp;positivity
 calc ∑ q ∈ iN,g q = ∑ j ∈ range (Nat.log 2 h+1),∑ q ∈ iN.filter (fun q=>eH q ∈ vz j),g q:=uT
   _ ≤ ((Nat.log 2 h+1:ℕ):O)*(C_3b_one*(h:O)^(r:O)*L*(h:O) ^ δ * F_outer/ds^((1:O)/4)):=by
       refine cd (ae rJ) ?_
       rw[aG,Finset.card_range,b5]
   _ ≤ (ji*(h:O) ^ α_log)*(C_3b_one*(h:O)^(r:O)*L*(h:O) ^ δ * F_outer/ds^((1:O)/4)):=b4 wR (by positivity)
   _ = (C_3b_one*ji*1)*((h:O)^(r:O)*L*(h:O) ^ δ * (h:O) ^ α_log*F_outer/ds^((1:O)/4)):=by ring
   _ ≤ (C_3_tot*(cI Q))*((h:O)^(r:O)*L*(h:O) ^ δ * (h:O) ^ α_log*F_outer/ds^((1:O)/4)):=b4 (cm qV fi b9 (by positivity)) (by positivity)
   _ = _:=by ring
private lemma eR {α:Type*} [DecidableEq α] (s₁ s₂:Finset α)
 (f:α → O) (hf:∀ x,0 ≤ f x) :
 ∑ x ∈ s₁ ∪ s₂,f x ≤ ∑ x ∈ s₁,f x + ∑ x ∈ s₂,f x:=by
 linarith only[Finset.sum_union_inter (s₁:=s₁) (s₂:=s₂) (f:=f),af (s:=s₁ ∩ s₂) fun x _=>hf x]
private lemma dO {ι α:Type*} [DecidableEq α] (s:Finset ι) (t:ι → Finset α)
 (f:α → O) (hf:∀ x,0 ≤ f x) :
 ∑ x ∈ s.biUnion t,f x ≤ ∑ i ∈ s,∑ x ∈ t i,f x:=by
 classical
 induction s using Finset.induction with
 | empty=>simp
 | insert a s ha ih=>
   rw[Finset.biUnion_insert,aL ha];linarith only[eR (t a) (s.biUnion t) f hf,ih]
private lemma jv {k Q:ℕ} (wM:2 ≤ k) (e3:Squarefree Q) (eS:1 ≤ Q)
 (ei:Finset ((Fin (k - 2) → ℕ) × ℕ × ℕ × ℕ))
 (gS:∀ key ∈ ei,univ.lcm key.1 ∣ Q ∧ key.2.1 ∣ univ.lcm key.1 ∧ key.2.2.1 ∣ univ.lcm key.1 ∧ key.2.2.2 ∣ univ.lcm key.1) :
 ∑ key ∈ ei,(1/((univ.lcm key.1:ℕ):O))*(∏ j:Fin (k - 2),((key.1 j:O)/((key.1 j).totient:O)))*((key.2.1:O)/(key.2.1.totient:O))*((key.2.2.1:O)/(key.2.2.1.totient:O))*((key.2.2.2:O)/(key.2.2.2.totient:O))^2 ≤ (cI Q)^(5*3^k):=by
 let qR:=Q.divisors.biUnion fun d=>
  ((bA (fun _:Fin (k - 2)=>d.divisors)).filter (fun cR=>univ.lcm cR = d)).biUnion fun cR=>(d.divisors ×ˢ d.divisors ×ˢ d.divisors).image fun t=>(cR,t)
 have dr:ei ⊆ qR:=by
  intro ⟨cR,cS,cU,S⟩ hkm;obtain⟨nm,Lt,Ns,Nb⟩:=gS _ hkm;set d:=univ.lcm cR;have pJ:d ≠ 0:=fun h0=>by rw[h0]at nm;exact (Nat.pos_iff_ne_zero.mp eS) (Nat.eq_zero_of_zero_dvd nm)
  exact aw.mpr ⟨d,bD.mpr ⟨nm,by omega⟩,aw.mpr ⟨cR,aa.mpr ⟨bB.mpr fun j=>bD.mpr ⟨ay (al j),pJ⟩,rfl⟩,av.mpr ⟨(cS,cU,S),ax.mpr
        ⟨bD.mpr ⟨Lt,pJ⟩,ax.mpr ⟨bD.mpr ⟨Ns,pJ⟩,bD.mpr ⟨Nb,pJ⟩⟩⟩,rfl⟩⟩⟩
 calc _ ≤ ∑ key ∈ qR,_:=ac dr fun _ _ _=>by positivity
   _ ≤ ∑ d ∈ Q.divisors,∑ cR ∈ (bA (fun _:Fin (k - 2)=>d.divisors)).filter (fun cR=>univ.lcm cR = d),∑ t ∈ d.divisors ×ˢ d.divisors ×ˢ d.divisors,(1/(d:O))*(∏ j:Fin (k - 2),((cR j:O)/((cR j).totient:O)))*((t.1:O)/(t.1.totient:O))*((t.2.1:O)/(t.2.1.totient:O))*((t.2.2:O)/(t.2.2.totient:O))^2:=by
       refine cd (dO _ _ _ fun _=>by positivity) (ae fun d _=>
         cd (dO _ _ _ fun _=>by positivity) (ae fun cR uy=>?_))
       rw[aJ fun _ _ _ _ ht=>(Prod.mk.inj ht).2]
       exact le_of_eq (ad rfl fun _ _=>by rw[(aa.mp uy).2])
   _ ≤ ∑ d ∈ Q.divisors,(1/(d:O))*(∑ q ∈ d.divisors,(q:O)/(q.totient:O))^k*(∑ S ∈ d.divisors,((S:O)/(S.totient:O))^2):=ae fun d _=>by
         set A:O:=∑ q ∈ d.divisors,(q:O)/(q.totient:O);set B:O:=∑ S ∈ d.divisors,((S:O)/(S.totient:O))^2;have Nl:∑ t ∈ d.divisors ×ˢ d.divisors ×ˢ d.divisors,((t.1:O)/(t.1.totient:O))*((t.2.1:O)/(t.2.1.totient:O))*((t.2.2:O)/(t.2.2.totient:O))^2 = A^2*B:=by
           rw[Finset.sum_product];simp_rw [Finset.sum_product]
           calc ∑ x ∈ d.divisors,∑ y ∈ d.divisors,∑ z ∈ d.divisors,
                   ((x:O)/(x.totient:O))*((y:O)/(y.totient:O))*((z:O)/(z.totient:O))^2
               = ∑ x ∈ d.divisors,∑ y ∈ d.divisors,(((x:O)/(x.totient:O))*((y:O)/(y.totient:O)))*B:=ad rfl fun _ _=>ad rfl fun _ _=>(aA _ _ _).symm
             _ = ∑ x ∈ d.divisors,((x:O)/(x.totient:O))*(A*B):=ad rfl fun _ _=>by simp_rw [cv,← aA,← aB];rfl
             _ = A^2*B:=by rw[← aB,show ∑ x ∈ d.divisors,(x:O)/(x.totient:O) = A from rfl];ring
         have Ud:∑ cR ∈ (bA (fun _:Fin (k - 2)=>d.divisors)).filter (fun cR=>univ.lcm cR = d),∏ j:Fin (k - 2),((cR j:O)/((cR j).totient:O)) ≤ A^(k - 2):=by
           refine cd (ac (ak _ _) fun _ _ _=>by positivity) ?_
           have Fs:∑ cR ∈ bA (fun _:Fin (k - 2)=>d.divisors),∏ j:Fin (k - 2),((cR j:O)/((cR j).totient:O)) = ∏ _j:Fin (k - 2),A:=(Finset.prod_univ_sum (t:=fun _:Fin (k - 2)=>d.divisors) (f:=fun _ q=>(q:O)/(q.totient:O))).symm
           rw[Fs,aP,Finset.card_fin]
         calc _ = (1/(d:O))*(∑ cR ∈ (bA (fun _:Fin (k - 2)=>d.divisors)).filter (fun cR=>univ.lcm cR = d),
                   ∏ j:Fin (k - 2),((cR j:O)/((cR j).totient:O))) *
                 (∑ t ∈ d.divisors ×ˢ d.divisors ×ˢ d.divisors,((t.1:O)/(t.1.totient:O))*((t.2.1:O)/(t.2.1.totient:O))*((t.2.2:O)/(t.2.2.totient:O))^2):=by
               simp_rw [cv,← aA,← aB]
           _ ≤ (1/(d:O))*A^(k - 2)*(A^2*B):=by rw[Nl];gcongr
           _ = (1/(d:O))*(A^(k - 2)*A^2)*B:=by ring
           _ = (1/(d:O))*A^k*B:=by rw[← cC,show k - 2+2 = k by omega]
   _ ≤ (cI Q)^(5*3^k):=md e3
private lemma k0 {k Q h:ℕ} {L:O}
 (σ:Perm (Fin k)) (P:(Fin k → ℕ) → Prop) :
 let dn:=bA (fun _:Fin k=>cJ Q)
 let g:(Fin k → ℕ) → O:=fun q=>
  (∏ i:Fin k,(1/((q i).totient:O))) *
  ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
   ∏ i:Fin k,cX h ((a i:O)/(q i:O))
 ∑ q ∈ dn.filter (fun q=>P (q ∘ σ)),g q = ∑ q ∈ dn.filter P,g q:=by
 intro dn g;refine aT (fun q _=>q ∘ σ) (fun q _=>q ∘ σ.symm)
  (fun q hq=>aa.mpr ⟨bB.mpr fun i=>bB.mp (aa.mp hq).1 (σ i),(aa.mp hq).2⟩)
  (fun q hq=>aa.mpr ⟨bB.mpr fun i=>bB.mp (aa.mp hq).1 (σ.symm i),
   by rw[show (q ∘ σ.symm) ∘ σ = q by funext i;simp];exact (aa.mp hq).2⟩)
  (fun _ _=>by funext i;simp) (fun _ _=>by funext i;simp)
  (fun q _=>by
    dsimp only[g];congr 1
    · exact (Equiv.prod_comp σ (fun i=>1/((q i).totient:O))).symm
    · refine aT (fun a _=>a ∘ σ) (fun a _=>a ∘ σ.symm)
        (fun a ha=>aa.mpr ⟨bB.mpr fun i=>bB.mp (aa.mp ha).1 (σ i),
          by change cH (∑ i:Fin k,(a (σ i):O)/(q (σ i):O)) = 0
             rw[Equiv.sum_comp σ (fun i=>(a i:O)/(q i:O))];exact (aa.mp ha).2.1,
          fun i=>(aa.mp ha).2.2 (σ i)⟩)
        (fun a ha=>aa.mpr ⟨bB.mpr fun i=>by
            simpa only[Function.comp_apply,Equiv.apply_symm_apply]using bB.mp (aa.mp ha).1 (σ.symm i),
          by have h0:=(aa.mp ha).2.1
             change cH (∑ i:Fin k,(a i:O)/(q (σ i):O)) = 0 at h0;rw[← Equiv.sum_comp σ.symm (fun i=>(a i:O)/(q (σ i):O))]at h0
             simpa only[Function.comp_apply,Equiv.apply_symm_apply]using h0,
          fun i=>by simpa only[Function.comp_apply,Equiv.apply_symm_apply]using (aa.mp ha).2.2 (σ.symm i)⟩)
        (fun _ _=>by funext i;simp) (fun _ _=>by funext i;simp)
        (fun a _=>(Equiv.prod_comp σ (fun i=>cX h ((a i:O)/(q i:O)))).symm))
private lemma mT {k:ℕ} (wM:2 ≤ k) (q:Fin k → ℕ)
 (wi:∀ i:Fin k,Squarefree (q i))
 (eW:∀ p:ℕ,p.Prime → p ∣ univ.lcm q → ∃ i j:Fin k,i ≠ j ∧ p ∣ q i ∧ p ∣ q j) :
 let c5:Fin k:=⟨0,by omega⟩
 let c8:Fin k:=⟨1,by omega⟩
 let da:Finset (Fin k):=univ.filter (fun i:Fin k=>2 ≤ i.val)
 q c5/bM (q c5) (q c8) ∣ da.lcm q ∧
 q c8/bM (q c5) (q c8) ∣ da.lcm q:=by
 intro c5 c8 da;set D:=bM (q c5) (q c8);have oB:∀ (ia ib:Fin k),(ia = c5 ∧ ib = c8) ∨ (ia = c8 ∧ ib = c5) → q ia/D ∣ da.lcm q:=by
  intro ia ib nU;have gd:D = bM (q ia) (q ib):=by
   rcases nU with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · rfl
   · exact Nat.gcd_comm _ _
  set u:=q ia/D;have Bk:Squarefree u:=(wi ia).squarefree_of_dvd (Nat.div_dvd_of_dvd (gd ▸ bJ _ _));conv_lhs=>rw[← bH Bk]
  apply Finset.prod_primes_dvd (da.lcm q) (fun p hp=>(bF hp).prime)
  intro p hp;have eM:=bF hp;have Gs:=Nat.dvd_of_mem_primeFactors hp;have v3:D*u = q ia:=Nat.mul_div_cancel' (gd ▸ bJ _ _);have zw:p ∣ q ia:=b6 Gs (by rw[← v3];exact cf _ _);have wf:¬ p ∣ q ib:=fun hp_qb=>
    eM.not_dvd_one (Nat.eq_one_of_dvd_coprimes
      ((bN.mp (by rw[v3];exact wi ia)).1)
      (gd ▸ bY zw hp_qb) Gs ▸ dvd_refl p)
  obtain⟨ix,iy,ex,Jt,Ke⟩:=eW p eM (b6 zw (ay (al ia)));have oO:∀ i:Fin k,i ≠ ia → i ≠ ib → i ∈ da:=fun i hna hnb=>by
    refine aa.mpr ⟨al _,?_⟩
    rcases nU with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have yx:i.val ≠ 0:=fun hv=>hna (Fin.ext hv)
      have zt:i.val ≠ 1:=fun hv=>hnb (Fin.ext hv)
      omega
    · have yx:i.val ≠ 0:=fun hv=>hnb (Fin.ext hv)
      have zt:i.val ≠ 1:=fun hv=>hna (Fin.ext hv)
      omega
  by_cases Rf:ix = ia
  · have Rs:iy ≠ ib:=fun hy=>wf (hy ▸ Ke)
    exact b6 Ke (ay (oO iy (fun hy=>ex (Rf.trans hy.symm)) Rs))
  · by_cases yX:ix = ib
    · exact absurd (yX ▸ Jt) wf
    · exact b6 Jt (ay (oO ix Rf yX))
 exact ⟨oB c5 c8 (Or.inl ⟨rfl,rfl⟩),oB c8 c5 (Or.inr ⟨rfl,rfl⟩)⟩
private lemma kV {k r:ℕ} (E6:4 ≤ k)
 (δ eY α_log:O)
 (Km:δ = 1/(16*(k:O)))
 (Ga:eY = 1/(32*(k:O)))
 (Rq:α_log = 1/(64*(k:O))) :
 (r:O) + δ + δ + α_log + α_log - (1 - δ)/(4*((k - 1:ℕ):O)) ≤ (r:O) - eY:=by
 have jK:(0:O) < (k:O):=by exact_mod_cast (by omega:0 < k)
 have yk:(4:O) ≤ (k:O):=by exact_mod_cast E6
 have Ai:δ + δ + α_log + α_log = 10/(64*(k:O)):=by rw[Km,Rq];field_simp[jK.ne'];ring
 have y8:(15:O)/16 ≤ 1 - δ:=by
   rw[Km];linarith only[cj (by norm_num:(0:O) ≤ 1)
     (by norm_num:(0:O) < 16) (by linarith only[yk]:(16:O) ≤ 16*k)]
 have Gl:(15:O)/(64*(k:O)) ≤ (1 - δ)/(4*((k - 1:ℕ):O)):=by
   have Lz:((k - 1:ℕ):O) ≤ (k:O):=by exact_mod_cast (by omega:k - 1 ≤ k)
   have H9:(0:O) < ((k - 1:ℕ):O):=by exact_mod_cast (by omega:0 < k - 1)
   calc (15:O)/(64*(k:O)) = (15/16)/(4*(k:O)):=by field_simp[jK.ne'];ring
     _ ≤ (1 - δ)/(4*(k:O)):=ci y8 (by positivity)
     _ ≤ (1 - δ)/(4*((k - 1:ℕ):O)):=cj (by linarith only[y8]) (by positivity) (by linarith only[Lz])
 rw[Ga];have it:10/(64*(k:O))+1/(32*(k:O)) ≤ 15/(64*(k:O)):=by
   rw[show 10/(64*(k:O))+1/(32*(k:O)) = 12/(64*(k:O)) by
     field_simp[jK.ne'];ring]
   exact ci (by norm_num) (by positivity)
 linarith only[Ai,Gl,it]
private lemma jd {r Q h:ℕ} (hr:2 ≤ r) (hh:1 ≤ h)
 (e3:Squarefree Q) (eS:1 ≤ Q) (dI:0 < (h:O)^(1/(16*((2*r:ℕ):O))))
 (dn:Finset (Fin (2*r) → ℕ))
 (zf:dn = bA (fun _:Fin (2*r)=>cJ Q))
 (g:(Fin (2*r) → ℕ) → O)
 (rf:∀ q,g q = (∏ i:Fin (2*r),(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin (2*r)=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin (2*r),(a i:O)/(q i:O)) = 0 ∧∀ i:Fin (2*r),cH ((a i:O)/(q i:O)) ≤ (h:O)^(1/(16*((2*r:ℕ):O)))/(h:O)),
   ∏ i:Fin (2*r),cX h ((a i:O)/(q i:O)))
 (lk:∀ q,0 ≤ g q)
 (P1 P2 P3:(Fin (2*r) → ℕ) → Prop) (B:O)
 (Hl:∑ q ∈ dn.filter P1,g q + ∑ q ∈ dn.filter P2,g q + ∑ q ∈ dn.filter P3,g q ≤ B)
 (zq:∀ q ∈ dn,(∀ p:ℕ,p.Prime → p ∣ univ.lcm q → ∃ i j:Fin (2*r),i ≠ j ∧ p ∣ q i ∧ p ∣ q j) → (∀ i:Fin (2*r),(h:O)/(h:O)^(1/(16*((2*r:ℕ):O))) ≤ (q i:O)) → ∀ (σ:Perm (Fin (2*r))),((q (σ ⟨0,by omega⟩) = q (σ ⟨1,by omega⟩) ∧∃ i2:Fin (2*r),2 ≤ i2.val ∧ q (σ ⟨1,by omega⟩) = q (σ i2)) → P1 (q ∘ σ)) ∧(q (σ ⟨0,by omega⟩) ≠ q (σ ⟨1,by omega⟩) → (h:O)/(2*(h:O)^(1/(16*((2*r:ℕ):O)))) ≤ (bM (q (σ ⟨0,by omega⟩)) (q (σ ⟨1,by omega⟩)):O) → P2 (q ∘ σ)) ∧(q (σ ⟨0,by omega⟩) ≠ q (σ ⟨1,by omega⟩) → (bM (q (σ ⟨0,by omega⟩)) (q (σ ⟨1,by omega⟩)):O) <
       (h:O)/(2*(h:O)^(1/(16*((2*r:ℕ):O)))) →
     ((h:O)/(h:O)^(1/(16*((2*r:ℕ):O))))^(1/((2*r - 1:ℕ):O)) ≤ (bM (q (σ ⟨0,by omega⟩)) (q (σ ⟨1,by omega⟩)):O) → P3 (q ∘ σ))) :
 ∑ q ∈ dn.filter (fun q=>¬ cQ q),g q ≤ ((2*r:ℕ):O)^2*B:=by
 let k:ℕ:=2*r;let L:O:=(h:O)^(1/(16*(k:O)));let c5:Fin k:=⟨0,by omega⟩
 let c8:Fin k:=⟨1,by omega⟩
 have kN:c5 ≠ c8:=fun dd=>by have:=cg Fin.val dd;simp[c5,c8]at this
 have dM:∀ q ∈ dn,∀ i:Fin k,Squarefree (q i) ∧ 1 < q i ∧ q i ∣ Q:=by
   intro q hq i;rw[zf]at hq;have hi:=(bB.mp hq) i;have hd:=(bD.mp (aa.mp hi).1).1;exact ⟨e3.squarefree_of_dvd hd,(aa.mp hi).2,hd⟩
 let kD:Finset (Fin k × Fin k):=(univ ×ˢ univ).filter (fun p=>p.1 ≠ p.2)
 let gu:Fin k × Fin k → Perm (Fin k):=fun p=>swap c5 p.1*swap c8 (swap c5 p.1 p.2)
 have tu:∀ p ∈ kD,gu p c5 = p.1:=fun p hp=>by
   have ex:p.1 ≠ p.2:=(aa.mp hp).2;dsimp only[gu,Perm.mul_apply];have Au:c5 ≠ swap c5 p.1 p.2:=fun dd=>ex (by
     have:=cg (swap c5 p.1) dd;simp only[Equiv.swap_apply_left,Equiv.swap_apply_self]at this;exact this)
   rw[Equiv.swap_apply_of_ne_of_ne kN Au,Equiv.swap_apply_left]
 have rH:∀ p ∈ kD,gu p c8 = p.2:=fun p _=>by
   dsimp only[gu,Perm.mul_apply];rw[Equiv.swap_apply_left,Equiv.swap_apply_self]
 let uC:=kD.biUnion fun p=>
   dn.filter (fun q=>P1 (q ∘ gu p)) ∪ dn.filter (fun q=>P2 (q ∘ gu p)) ∪
     dn.filter (fun q=>P3 (q ∘ gu p))
 have c2:(0:O) < (h:O):=by exact_mod_cast hh
 have sG:∀ q ∈ dn.filter (fun q=>¬ cQ q),g q = 0 ∨ q ∈ uC:=by
   intro q hq;have l0:=(aa.mp hq).1;have F4:=(aa.mp hq).2;by_cases eW:∀ p:ℕ,p.Prime → p ∣ univ.lcm q → ∃ i j:Fin k,i ≠ j ∧ p ∣ q i ∧ p ∣ q j
   · by_cases gM:∀ i:Fin k,(h:O)/L ≤ (q i:O)
     · right
       rcases lX hr q (fun i=>⟨(dM q l0 i).1,(dM q l0 i).2.1⟩)
           eW (by positivity) gM F4 with
         ⟨i0,i1,i2,Hj,h02,D4,ov,uk⟩ | ⟨i0,i1,Hj,hne_q,hD_ge⟩
       · have kB:(i0,i1) ∈ kD:=aa.mpr ⟨ax.mpr ⟨al _,al _⟩,Hj⟩
         refine aw.mpr ⟨(i0,i1),kB,aY _ (aY _ (aa.mpr ⟨l0,?_⟩))⟩
         have sy:=(zq q l0 eW gM (gu (i0,i1))).1;refine sy ⟨by rw[tu _ kB,rH _ kB];exact ov,(gu (i0,i1)).symm i2,?_,?_⟩
         · have Eb:(gu (i0,i1)).symm i2 ≠ c5:=fun he=>
             h02 (by have:=cg (gu (i0,i1)) he;simp[tu _ kB]at this;exact this.symm)
           have tC:(gu (i0,i1)).symm i2 ≠ c8:=fun he=>D4 (by have:=cg (gu (i0,i1)) he;simp[rH _ kB]at this;exact this.symm)
           have U6:((gu (i0,i1)).symm i2).val ≠ 0:=fun hv=>Eb (Fin.ext hv)
           have U7:((gu (i0,i1)).symm i2).val ≠ 1:=fun hv=>tC (Fin.ext hv)
           omega
         · rw[rH _ kB,Equiv.apply_symm_apply];exact uk
       · have kB:(i0,i1) ∈ kD:=aa.mpr ⟨ax.mpr ⟨al _,al _⟩,Hj⟩
         have tQ:q (gu (i0,i1) c5) ≠ q (gu (i0,i1) c8):=by rw[tu _ kB,rH _ kB];exact hne_q
         have sy:=zq q l0 eW gM (gu (i0,i1));refine aw.mpr ⟨(i0,i1),kB,?_⟩;by_cases t8:(h:O)/(2*L) ≤ (bM (q i0) (q i1):O)
         · exact aY _ (aZ _ (aa.mpr ⟨l0,sy.2.1 tQ (by rw[tu _ kB,rH _ kB];exact t8)⟩))
         · push Not at t8
           exact aZ _ (aa.mpr ⟨l0,sy.2.2 tQ (by rw[tu _ kB,rH _ kB];exact t8)
               (by rw[tu _ kB,rH _ kB];exact hD_ge)⟩)
     · left;rw[rf,lU (by omega) dI q
         (fun i=>(dM q l0 i).2.1) gM,aH,mul_zero]
   · left;rw[rf,lS e3 eS h L q (dM q l0) eW,aH,mul_zero]
 have p6:(kD.card:O) ≤ (k:O)^2:=by
   have e1:kD.card ≤ k*k:=
     calc kD.card ≤ (univ ×ˢ univ:Finset (Fin k × Fin k)).card:=
           aj (ak _ _)
       _ = k*k:=by simp[Fintype.card_fin]
   rw[sq];exact_mod_cast e1
 have ux:∀ (σ:Perm (Fin k)) (P:(Fin k → ℕ) → Prop),∑ q ∈ dn.filter (fun q=>P (q ∘ σ)),g q = ∑ q ∈ dn.filter P,g q:=by
   intro σ P;subst zf;have Gy:g = fun q=>
       (∏ i:Fin k,(1/((q i).totient:O))) *
       ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
           (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
         ∏ i:Fin k,cX h ((a i:O)/(q i:O)):=funext rf
   rw[Gy];exact k0 σ P
 calc ∑ q ∈ dn.filter (fun q=>¬ cQ q),g q
     = ∑ q ∈ (dn.filter (fun q=>¬ cQ q)) ∩ uC,g q:=by
       symm
       exact aV a4 fun q hq hni=>(sG q hq).resolve_right fun hu=>hni (a3.mpr ⟨hq,hu⟩)
   _ ≤ ∑ q ∈ uC,g q:=ac a5 fun q _ _=>lk q
   _ ≤ ∑ p ∈ kD,(∑ q ∈ dn.filter (fun q=>P1 (q ∘ gu p)),g q + ∑ q ∈ dn.filter (fun q=>P2 (q ∘ gu p)),g q + ∑ q ∈ dn.filter (fun q=>P3 (q ∘ gu p)),g q):=cd (dO _ _ _ lk) (ae fun p _=>by
         have h1:=eR
           (dn.filter (fun q=>P1 (q ∘ gu p)) ∪ dn.filter (fun q=>P2 (q ∘ gu p)))
           (dn.filter (fun q=>P3 (q ∘ gu p))) g lk
         have h2:=eR
           (dn.filter (fun q=>P1 (q ∘ gu p)))
           (dn.filter (fun q=>P2 (q ∘ gu p))) g lk
         linarith only[h1,h2])
   _ = (kD.card:O)*(∑ q ∈ dn.filter P1,g q + ∑ q ∈ dn.filter P2,g q + ∑ q ∈ dn.filter P3,g q):=by
       rw[ad rfl fun p _=>by rw[ux _ P1,ux _ P2,ux _ P3],aG,b5]
   _ ≤ (k:O)^2*B:=cm p6 Hl
         (cD (cD (af fun _ _=>lk _)
           (af fun _ _=>lk _))
           (af fun _ _=>lk _))
         (by positivity)
lemma dV (m r:ℕ) (hm:1 ≤ m) (hr:2 ≤ r) (pU:r ≤ m) :
 ∃ C_nd eY:O,0 < C_nd ∧ 0 < eY ∧ ∀ h:ℕ,2 ≤ h →
  let k:=2*r;let Q:=primorial (h^(4*m+2));let δ:O:=1/(16*(k:O));let L:O:=(h:O) ^ δ;∑ q ∈ (bA (fun _:Fin k=>cJ Q)).filter
   (fun q=>¬ cQ q),
   (∏ i:Fin k,(1/((q i).totient:O))) *
   ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
    (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
    ∏ i:Fin k,cX h ((a i:O)/(q i:O)) ≤
   C_nd*(h:O)^((r:O) - eY):=by
 let _:=pU;set k:ℕ:=2*r with Dh;have E6:4 ≤ k:=by omega
 have U3:3 ≤ k:=by omega
 have o3:1 ≤ k:=by omega
 have jK:(0:O) < (k:O):=by exact_mod_cast (by omega:0 < k)
 have yR:(0:O) < ((k - 1:ℕ):O):=by exact_mod_cast (by omega:0 < k - 1)
 have mY:k - 2 = 2*(r - 1):=by omega
 set δ:O:=1/(16*(k:O)) with pn;have fY:0 < δ:=by positivity
 set eY:O:=1/(32*(k:O)) with oX;have oU:0 < eY:=by positivity
 set α_log:O:=1/(64*(k:O)) with k6;have kU:0 < α_log:=by positivity
 set I3:O:=1/(64*(k:O)*((5*3^k+1:ℕ):O)*((4*m+2:ℕ):O)) with wt;have vm:0 < I3:=by positivity
 obtain⟨f3,lL,jS⟩:=ki fY;obtain⟨K_Q,pB,tl⟩:=dp 1 b9 vm;obtain⟨oL,qD⟩:=gX o3;set ji:O:=1/(α_log*bh 2)+1;set oh:O:=16*(3:O)^(r - 1);set C_3a:O:=6*bg (bi 12)*(8:O)^(r - 1);set C_3b_one:O:=12*bg (bi 12*f3*bg 2*(4:O) ^ δ)*(2:O)^((1:O)/4)*(8:O)^(r - 1);set C_3_tot:O:=C_3a+C_3b_one*ji;set yV:O:=(k:O)^2*(oh+C_3_tot)*K_Q^(5*3^k+1);refine ⟨yV,eY,by positivity,oU,?_⟩
 intro h hh;dsimp only;have c2:(0:O) < (h:O):=by exact_mod_cast (by omega:0 < h)
 have gz:(1:O) ≤ (h:O):=by exact_mod_cast (by omega:1 ≤ h)
 set Q:ℕ:=primorial (h^(4*m+2));set L:O:=(h:O) ^ δ;have dI:0 < L:=bo c2 δ;have iT:1 ≤ L:=bt gz fY.le;have e3:Squarefree Q:=squarefree_primorial _;have eS:1 ≤ Q:=fu _;have fi:1 ≤ cI Q:=by
   rw[cI,cG (by exact_mod_cast Nat.totient_pos.mpr eS)];exact_mod_cast Nat.totient_le Q
 have mG:(cI Q)^(5*3^k+1) ≤ K_Q^(5*3^k+1)*(h:O) ^ α_log:=by
   have ud:cI Q ≤ K_Q*((h^(4*m+2):ℕ):O)^I3:=by
     rw[cT e3,primeFactors_primorial];have kv:∏ p ∈ bW (h^(4*m+2)),((p:O)/((p:O) - 1)) = ∏ p ∈ bW (h^(4*m+2)),(1+1/((p:O) - 1)):=by
       apply ah rfl;intro p hp
       have eM:p.Prime:=(Nat.mem_primesLE.mp hp).2;have fA:(2:O) ≤ (p:O):=by exact_mod_cast eM.two_le
       have Kx:(p:O) - 1 ≠ 0:=by linarith only[fA]
       field_simp[Kx];ring
     rw[kv];exact tl (h^(4*m+2)) (Nat.one_le_pow _ _ (by omega))
   have t0:(((h^(4*m+2):ℕ):O)^I3)^(5*3^k+1) = (h:O) ^ α_log:=by
     rw[Nat.cast_pow,← bn (h:O) (4*m+2),← bk c2.le,← bn _ (5*3^k+1),← bk c2.le];congr 1;rw[wt,k6];have tG:((5*3^k+1:ℕ):O) ≠ 0:=by positivity
     have Au:((4*m+2:ℕ):O) ≠ 0:=by exact_mod_cast (by omega:4*m+2 ≠ 0)
     field_simp[jK.ne',tG,Au]
   calc (cI Q)^(5*3^k+1)
       ≤ (K_Q*((h^(4*m+2):ℕ):O)^I3)^(5*3^k+1):=pow_le_pow_left₀ (by linarith only[fi]) ud _
     _ = K_Q^(5*3^k+1)*(((h^(4*m+2):ℕ):O)^I3)^(5*3^k+1):=cB _ _ _
     _ = K_Q^(5*3^k+1)*(h:O) ^ α_log:=by rw[t0]
 set g:(Fin k → ℕ) → O:=fun q=>
   (∏ i:Fin k,(1/((q i).totient:O))) *
   ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
       (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
     ∏ i:Fin k,cX h ((a i:O)/(q i:O))
 have lk:∀ q,0 ≤ g q:=fun q=>
   b7 (ag fun _ _=>by positivity)
     (af fun _ _=>ag fun _ _=>dc h _)
 set dn:Finset (Fin k → ℕ):=bA (fun _:Fin k=>cJ Q)
 have dM:∀ q ∈ dn,∀ i:Fin k,Squarefree (q i) ∧ 1 < q i ∧ q i ∣ Q:=by
   intro q hq i;have hi:=(bB.mp hq) i;have hd:=(bD.mp (aa.mp hi).1).1;exact ⟨e3.squarefree_of_dvd hd,(aa.mp hi).2,hd⟩
 set uH:(Fin k → ℕ) → Prop:=fun q=>∀ p:ℕ,p.Prime → p ∣ univ.lcm q → ∃ i j:Fin k,i ≠ j ∧ p ∣ q i ∧ p ∣ q j
 set Ak:(Fin k → ℕ) → Prop:=fun q=>∀ i:Fin k,(h:O)/L ≤ (q i:O)
 set ds:O:=((h:O)/L)^(1/((k - 1:ℕ):O));have fH:0 < ds:=bo (by positivity) _;set c5:Fin k:=⟨0,by omega⟩
 set c8:Fin k:=⟨1,by omega⟩
 have kN:c5 ≠ c8:=fun dd=>by have:=cg Fin.val dd;simp[c5,c8]at this
 set da:Finset (Fin k):=univ.filter (fun i:Fin k=>2 ≤ i.val)
 set P1:(Fin k → ℕ) → Prop:=fun q=>uH q ∧ Ak q ∧ q c5 = q c8 ∧ ∃ i2 ∈ da,q c8 = q i2
 set P2:(Fin k → ℕ) → Prop:=fun q=>uH q ∧ Ak q ∧ q c5 ≠ q c8 ∧ (h:O)/(2*L) ≤ (bM (q c5) (q c8):O)
 set P3:(Fin k → ℕ) → Prop:=fun q=>
   uH q ∧ Ak q ∧ q c5 ≠ q c8 ∧ (bM (q c5) (q c8):O) < (h:O)/(2*L) ∧ds ≤ (bM (q c5) (q c8):O)
 have m6:∀ (P:(Fin k → ℕ) → Prop),(∀ q ∈ dn,P q → P1 q ∨ P2 q) → ∑ q ∈ dn.filter P,g q ≤ 8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2)*(cI Q)^(3^k):=fun P hP=>m7 hr hh e3 eS dI iT P fun q hq hp=>by
     rcases hP q hq hp with h1 | h2
     · exact ⟨⟨h1.1,h1.2.1⟩,Or.inl ⟨h1.2.2.1,h1.2.2.2⟩⟩
     · exact ⟨⟨h2.1,h2.2.1⟩,Or.inr ⟨h2.2.2.1,h2.2.2.2⟩⟩
 have pY:∑ q ∈ dn.filter P1,g q + ∑ q ∈ dn.filter P2,g q ≤ oh*K_Q^(5*3^k+1)*(h:O)^((r:O) - eY):=by
   have h1:=m6 P1 fun _ _ x=>Or.inl x
   have h2:=m6 P2 fun _ _ x=>Or.inr x
   have Pk:L^((r:O)+1/2) ≤ (h:O)^((1:O)/16):=by
     have lO:δ * ((r:O)+1/2) ≤ 1/16:=by
       rw[pn,show (k:O) = 2*(r:O) by exact_mod_cast Dh]
       have F2:(2:O) ≤ (r:O):=by exact_mod_cast hr
       calc (1/(16*(2*(r:O))))*((r:O)+1/2)
           ≤ (1/(16*(2*(r:O))))*(2*(r:O)):=by gcongr;linarith only[F2]
         _ = 1/16:=by field_simp[show (r:O) ≠ 0 by linarith only[F2]]
     calc L^((r:O)+1/2) = (h:O)^(δ * ((r:O)+1/2)):=(bk c2.le _ _).symm
       _ ≤ (h:O)^((1:O)/16):=bs gz lO
   have Ks:(cI Q)^(3^k) ≤ K_Q^(5*3^k+1)*(h:O) ^ α_log:=cd (pow_le_pow_right₀ fi (by omega:3^k ≤ 5*3^k+1)) mG;have nJ:(r:O) - 1/2+1/16 + α_log ≤ (r:O) - eY:=by
     rw[k6,oX];have yk:(4:O) ≤ (k:O):=by exact_mod_cast E6
     have:1/(64*(k:O))+1/(32*(k:O)) ≤ 1/64:=by
       rw[show 1/(64*(k:O))+1/(32*(k:O)) = 3/(64*(k:O)) by field_simp[jK.ne'];ring]
       calc 3/(64*(k:O)) ≤ 3/(64*4):=by gcongr
         _ ≤ 1/64:=by norm_num
     linarith only[this]
   calc ∑ q ∈ dn.filter P1,g q + ∑ q ∈ dn.filter P2,g q
       ≤ oh*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2)*(cI Q)^(3^k):=by
         have hC:oh*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2)*(cI Q)^(3^k) = 8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2)*(cI Q)^(3^k)+8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2)*(cI Q)^(3^k):=by simp only[oh];ring
         rw[hC];have t6:∑ q ∈ dn.filter P1,g q ≤ 8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2)*(cI Q)^(3^k):=by convert h1
         have wE:∑ q ∈ dn.filter P2,g q ≤ 8*(3:O)^(r - 1)*(h:O)^((r:O) - 1/2)*L^((r:O)+1/2)*(cI Q)^(3^k):=by convert h2
         exact cp t6 wE
     _ ≤ oh*(h:O)^((r:O) - 1/2)*(h:O)^((1:O)/16)*(K_Q^(5*3^k+1)*(h:O) ^ α_log):=by gcongr
     _ = oh*K_Q^(5*3^k+1)*(h:O)^((r:O) - 1/2+1/16 + α_log):=by rw[bj c2,bj c2];ring
     _ ≤ oh*K_Q^(5*3^k+1)*(h:O)^((r:O) - eY):=b3 (bs gz nJ) (by positivity)
 have r1:∑ q ∈ dn.filter P3,g q ≤ C_3_tot*K_Q^(5*3^k+1)*(h:O)^((r:O) - eY):=by
   let jD:(Fin k → ℕ) → (Fin (k - 2) → ℕ) × ℕ × ℕ × ℕ:=fun q=>
     let D:=bM (q c5) (q c8)
     (fun j:Fin (k - 2)=>q ⟨j.val+2,by omega⟩,q c5/D,q c8/D,bM D (da.lcm q))
   let ei:=(dn.filter P3).image jD;have oa:∀ (q:Fin k → ℕ) (cR:Fin (k - 2) → ℕ),(fun j:Fin (k - 2)=>q ⟨j.val+2,by omega⟩) = cR → da.lcm q = univ.lcm cR:=by
     intro q cR uy;apply bX
     · apply az;intro i hi
       have tX:2 ≤ i.val:=(aa.mp hi).2;have iF:=ch uy ⟨i.val - 2,by omega⟩
       rw[show (⟨i.val - 2+2,by omega⟩:Fin k) = i by ext;dsimp only;omega]at iF
       rw[iF];exact ay (al _)
     · apply az;intro j _
       rw[← ch uy j];exact ay (aa.mpr ⟨al _,by dsimp only;omega⟩)
   have kh:∀ q ∈ dn.filter P3,q c5/bM (q c5) (q c8) ∣ da.lcm q ∧q c8/bM (q c5) (q c8) ∣ da.lcm q:=fun q hq_m=>mT (by omega) q (fun i=>(dM q (aa.mp hq_m).1 i).1) (aa.mp hq_m).2.1
   have l3:1 ≤ ds:=by
     apply bt _ (by positivity)
     rw[cG dI]
     calc L = (h:O) ^ δ:=rfl
       _ ≤ (h:O)^(1:O):=bs gz (by
           rw[pn,div_le_one (by positivity)];have yk:(4:O) ≤ (k:O):=by exact_mod_cast E6
           linarith only[yk])
       _ = (h:O):=Real.rpow_one _
   have ko:(h:O)^(r - 1)*(h:O) = (h:O)^(r:O):=by
     calc (h:O)^(r - 1)*(h:O)
         = (h:O)^((r - 1:ℕ):O)*(h:O)^(1:O):=by rw[bn,Real.rpow_one]
       _ = (h:O)^(((r - 1:ℕ):O)+1):=(bj c2 _ _).symm
       _ = (h:O)^(r:O):=by congr 1;rw[bQ (by omega:1 ≤ r)];push_cast;ring
   have xv:∀ key ∈ ei,∑ q ∈ (dn.filter P3).filter (fun q=>jD q = key),g q ≤ C_3_tot*(h:O)^(r:O)*L*(h:O) ^ δ * (h:O) ^ α_log*(cI Q)*(1/((univ.lcm key.1:ℕ):O))*(∏ j:Fin (k - 2),((key.1 j:O)/((key.1 j).totient:O)))*((key.2.1:O)/(key.2.1.totient:O))*((key.2.2.1:O)/(key.2.2.1.totient:O))*((key.2.2.2:O)/(key.2.2.2.totient:O))^2 /
         ds^((1:O)/4):=by
     intro ⟨cR,cS,cU,S⟩ hkey_mem;obtain⟨dw,jX,nR⟩:=av.mp hkey_mem;set iN:=(dn.filter P3).filter (fun q=>jD q = (cR,cS,cU,S))
     set c7:ℕ:=univ.lcm cR;set cK:ℕ:=cS*cU*S;have ed:(fun j:Fin (k - 2)=>dw ⟨j.val+2,by omega⟩) = cR ∧dw c5/bM (dw c5) (dw c8) = cS ∧dw c8/bM (dw c5) (dw c8) = cU ∧bM (bM (dw c5) (dw c8)) (da.lcm dw) = S:=by simpa[jD]using nR
     have pR:da.lcm dw = c7:=oa dw cR ed.1;have gn:=(aa.mp jX).1;have iB:=(aa.mp jX).2;have my:0 < dw c5:=by have:=(dM dw gn c5).2.1;omega
     have qQ:0 < dw c8:=by have:=(dM dw gn c8).2.1;omega
     have iY:0 < bM (dw c5) (dw c8):=bP _ my;have nb:cS ∣ c7:=by rw[← pR,← ed.2.1];exact (kh dw jX).1
     have nc:cU ∣ c7:=by rw[← pR,← ed.2.2.1];exact (kh dw jX).2
     have vI:S ∣ c7:=by rw[← pR,← ed.2.2.2];exact bI _ _
     have tF:Squarefree cS:=(dM dw gn c5).1.squarefree_of_dvd (by rw[← ed.2.1];exact Nat.div_dvd_of_dvd (bJ _ _));have uX:Squarefree cU:=(dM dw gn c8).1.squarefree_of_dvd (by rw[← ed.2.2.1];exact Nat.div_dvd_of_dvd (bI _ _));have Dr:Squarefree S:=(dM dw gn c5).1.squarefree_of_dvd (by rw[← ed.2.2.2];exact b6 (bJ _ _) (bJ _ _));have f9:bC cS cU:=by rw[← ed.2.1,← ed.2.2.1];exact Nat.coprime_div_gcd_div_gcd iY
     have i6:bC cS S:=by
       have en:bM (dw c5) (dw c8)*cS = dw c5:=by rw[← ed.2.1];exact Nat.mul_div_cancel' (bJ _ _)
       exact ((bN.mp (by rw[en];exact (dM dw gn c5).1)).1.symm).coprime_dvd_right (by rw[← ed.2.2.2];exact bJ _ _)
     have iR:bC cU S:=by
       have en:bM (dw c5) (dw c8)*cU = dw c8:=by rw[← ed.2.2.1];exact Nat.mul_div_cancel' (bI _ _)
       exact ((bN.mp (by rw[en];exact (dM dw gn c8).1)).1.symm).coprime_dvd_right (by rw[← ed.2.2.2];exact bJ _ _)
     have fS:2 ≤ cS:=by
       have fD:(0:O) < (cS:O):=by rw[← ed.2.1];exact_mod_cast Nat.div_pos (bU my (bJ _ _)) iY
       have en:(dw c5:O) = (bM (dw c5) (dw c8):O)*(cS:O):=by rw[← ed.2.1];exact_mod_cast (Nat.mul_div_cancel' (bJ _ _)).symm
       have gA:2*((h:O)/(2*L)) < (cS:O)*((h:O)/(2*L)):=by
         rw[show 2*((h:O)/(2*L)) = (h:O)/L by field_simp[dI.ne']]
         calc (h:O)/L ≤ (dw c5:O):=iB.2.1 c5
           _ = (bM (dw c5) (dw c8):O)*(cS:O):=en
           _ < ((h:O)/(2*L))*(cS:O):=mul_lt_mul_of_pos_right iB.2.2.2.1 fD
           _ = (cS:O)*((h:O)/(2*L)):=cb _ _
       have:(2:O) ≤ (cS:O):=(lt_of_mul_lt_mul_right gA (by positivity)).le;exact_mod_cast this
     have kd:2 ≤ cU:=by
       have fD:(0:O) < (cU:O):=by rw[← ed.2.2.1];exact_mod_cast Nat.div_pos (bU qQ (bI _ _)) iY
       have en:(dw c8:O) = (bM (dw c5) (dw c8):O)*(cU:O):=by rw[← ed.2.2.1];exact_mod_cast (Nat.mul_div_cancel' (bI _ _)).symm
       have gA:2*((h:O)/(2*L)) < (cU:O)*((h:O)/(2*L)):=by
         rw[show 2*((h:O)/(2*L)) = (h:O)/L by field_simp[dI.ne']]
         calc (h:O)/L ≤ (dw c8:O):=iB.2.1 c8
           _ = (bM (dw c5) (dw c8):O)*(cU:O):=en
           _ < ((h:O)/(2*L))*(cU:O):=mul_lt_mul_of_pos_right iB.2.2.2.1 fD
           _ = (cU:O)*((h:O)/(2*L)):=cb _ _
       have:(2:O) ≤ (cU:O):=(lt_of_mul_lt_mul_right gA (by positivity)).le;exact_mod_cast this
     have dY:1 ≤ S:=by rw[← ed.2.2.2];exact bP _ iY
     have i8:Squarefree cK:=bN.mpr ⟨bC.mul_left i6 iR,bN.mpr ⟨f9,tF,uX⟩,Dr⟩;have dz:1 ≤ cK:=Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) dY;have eQ:cK ∣ c7:=(bC.mul_left i6 iR).mul_dvd_of_dvd_of_dvd (f9.mul_dvd_of_dvd_of_dvd nb nc) vI;have d9:∀ j:Fin (k - 2),Squarefree (cR j) ∧ 1 < cR j:=by
       intro j;have:=dM dw gn ⟨j.val+2,by omega⟩
       rw[ch ed.1 j]at this;exact ⟨this.1,this.2.1⟩
     let eH:(Fin k → ℕ) → ℕ:=fun q=>bM (q c5) (q c8)/bM (bM (q c5) (q c8)) (da.lcm q)
     let e4:Finset ℕ:=iN.image eH;have eB:∀ q ∈ iN,q c5 = cS*S*eH q ∧ q c8 = cU*S*eH q ∧Squarefree (eH q) ∧ 1 ≤ eH q ∧ eH q ∣ Q ∧bC (eH q) c7 ∧ bC (eH q) cS ∧ bC (eH q) cU ∧ bC (eH q) S ∧ds ≤ (S:O)*(eH q:O) ∧ (S:O)*(eH q:O) < (h:O)/(2*L) ∧(h:O)/L ≤ ((cS*S*eH q:ℕ):O) ∧ (h:O)/L ≤ ((cU*S*eH q:ℕ):O) ∧eH q < h:=by
       intro q qK;have l0:=(aa.mp (aa.mp qK).1).1;have sE:=(aa.mp (aa.mp qK).1).2;have rT:(fun j:Fin (k - 2)=>q ⟨j.val+2,by omega⟩) = cR ∧q c5/bM (q c5) (q c8) = cS ∧q c8/bM (q c5) (q c8) = cU ∧bM (bM (q c5) (q c8)) (da.lcm q) = S:=by simpa[jD]using (aa.mp qK).2
       set Dq:=bM (q c5) (q c8);have Gz:da.lcm q = c7:=oa q cR rT.1;have gd:Dq = S*eH q:=by
         have He:eH q = Dq/S:=by dsimp only[eH];rw[show bM (q c5) (q c8) = Dq from rfl,rT.2.2.2]
         rw[He];exact (Nat.mul_div_cancel' (by rw[← rT.2.2.2];exact bJ _ _)).symm
       have e5:q c5 = cS*S*eH q:=by
         have:Dq*cS = q c5:=by rw[← rT.2.1];exact Nat.mul_div_cancel' (bJ _ _)
         rw[← this,gd];ring
       have fd:q c8 = cU*S*eH q:=by
         have:Dq*cU = q c8:=by rw[← rT.2.2.1];exact Nat.mul_div_cancel' (bI _ _)
         rw[← this,gd];ring
       have sk:Squarefree Dq:=(dM q l0 c5).1.squarefree_of_dvd (bJ _ _);have D1:Squarefree (eH q):=sk.squarefree_of_dvd (by rw[gd];exact cf _ _);have fp:1 ≤ eH q:=Nat.pos_of_mul_pos_left (by rw[← gd];exact bP _ (by have:=(dM q l0 c5).2.1;omega));have vA:eH q ∣ Q:=b6 (by rw[e5];exact cf _ _) (dM q l0 c5).2.2;have r7:bC S (eH q):=(bN.mp (by rw[← gd];exact sk)).1;have jc:bC (eH q) c7:=by
         rw[Nat.coprime_iff_gcd_eq_one];by_contra tG;obtain⟨p,eM,Bp⟩:=Nat.exists_prime_and_dvd tG;have Mk:p ∣ S:=by
           rw[← rT.2.2.2,Gz];exact bY (b6 (b6 Bp (bJ _ _)) (by rw[gd];exact cf _ _))
             (b6 Bp (bI _ _))
         exact eM.not_dvd_one (Nat.eq_one_of_dvd_coprimes r7 Mk (b6 Bp (bJ _ _)) ▸ dvd_refl p)
       have Be:ds ≤ (S:O)*(eH q:O):=by
         have h1:ds ≤ (Dq:O):=sE.2.2.2.2;rw[gd,bO]at h1;exact h1
       have pt:(S:O)*(eH q:O) < (h:O)/(2*L):=by
         have h1:(Dq:O) < (h:O)/(2*L):=sE.2.2.2.1;rw[gd,bO]at h1;exact h1
       have pq:eH q < h:=by
         have:(eH q:O) < (h:O):=lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) (by exact_mod_cast dY))
             (lt_trans pt (by rw[div_lt_iff₀ (by positivity:(0:O) < 2*L)];nlinarith only[c2,iT]))
         exact_mod_cast this
       exact ⟨e5,fd,D1,fp,vA,jc,jc.coprime_dvd_right nb,jc.coprime_dvd_right nc,r7.symm,Be,pt,e5 ▸ sE.2.1 c5,fd ▸ sE.2.1 c8,pq⟩
     let eL:ℕ → Finset (ℤ × ℤ):=fun T=>
       let B0:=bZ (L*((cS*S*T:ℕ):O)/(h:O));let B1:=bZ (L*((cU*S*T:ℕ):O)/(h:O))
       (Icc (-B0) B0 ×ˢ Icc (-B1) B1).filter fun p=>
         1 ≤ p.1.natAbs ∧ 1 ≤ p.2.natAbs ∧ bC p.1.natAbs cS ∧ bC p.2.natAbs cU ∧
         (T:ℤ) ∣ p.1*(cU:ℤ)+p.2*(cS:ℤ)
     let dD:ℕ → ℤ × ℤ → ℕ:=fun T p=>(((p.1*(cU:ℤ)+p.2*(cS:ℤ))/(T:ℤ)) % (cK:ℤ)).toNat
     have fN:∀ T ∈ e4,∀ dy:ℕ,((eL T).filter (fun p=>dD T p = dy)).card ≤ 1:=fun T hTm dy=>by
       obtain⟨q,El,rfl⟩:=av.mp hTm;exact jO (by omega) (by omega) dY (eB q El).2.2.2.1 c2 dI
         f9 (eB q El).2.2.2.2.2.2.2.2.2.2.1 dy
     set ee:Fin (k - 1) → ℕ:=fun d7=>if d7.val = 0 then cK else cR ⟨d7.val - 1,by omega⟩
     have nG:∀ d7,Squarefree (ee d7) ∧ 1 ≤ ee d7:=fun d7=>by
       dsimp only[ee];split_ifs
       · exact ⟨i8,dz⟩
       · exact ⟨(d9 _).1,by have:=(d9 ⟨d7.val - 1,by omega⟩).2;omega⟩
     have kq:univ.lcm ee = c7:=by
       apply bX
       · apply az;intro d7 _;dsimp only[ee];split_ifs
         · exact eQ
         · exact ay (al _)
       · apply az;intro j _
         rw[← show ee ⟨j.val+1,by omega⟩ = cR j by dsimp only[ee];simp]
         exact ay (al _)
     have mt:∀ p:ℕ,p.Prime → p ∣ univ.lcm ee → ∃ i j:Fin (k - 1),i ≠ j ∧ p ∣ ee i ∧ p ∣ ee j:=by
       intro p eM hp_lcm;rw[kq]at hp_lcm;obtain⟨ia,ib,ex,wH,C4⟩:=iB.1 p eM (b6 (by rwa[pR]) (az fun i _=>ay (al i)))
       have kP:dw ∈ iN:=aa.mpr ⟨jX,nR⟩;have kO:∀ i:Fin k,i = c5 ∨ i = c8 → p ∣ dw i → p ∣ cK:=by
         intro i hi hdi;have Aw:=(eB dw kP).2.2.2.2.2.1;have t5:¬ p ∣ eH dw:=fun hd=>eM.not_dvd_one (Nat.eq_one_of_dvd_coprimes Aw hd hp_lcm ▸ dvd_refl p)
         rcases hi with rfl | rfl
         · rw[(eB dw kP).1]at hdi
           exact b6 ((eM.dvd_mul.mp hdi).resolve_right t5) (by rw[show cK = cS*S*cU by ring];exact ce _ _)
         · rw[(eB dw kP).2.1]at hdi
           exact b6 ((eM.dvd_mul.mp hdi).resolve_right t5) (by rw[show cK = cU*S*cS by ring];exact ce _ _)
       have lN:∀ i:Fin k,2 ≤ i.val → p ∣ dw i → p ∣ ee ⟨i.val - 1,by omega⟩:=by
         intro i tX hdi;have dd:ee ⟨i.val - 1,by omega⟩ = dw i:=by
           dsimp only[ee];rw[cw (by omega)];have iF:=ch ed.1 ⟨i.val - 2,by omega⟩
           rw[show (⟨i.val - 2+2,by omega⟩:Fin k) = i by ext;dsimp only;omega]at iF
           have mg:(⟨i.val - 1 - 1,by omega⟩:Fin (k - 2)) = ⟨i.val - 2,by omega⟩:=by ext;dsimp only;omega
           rw[mg,iF]
         rw[dd];exact hdi
       by_cases Rb:2 ≤ ia.val
       · by_cases Mq:2 ≤ ib.val
         · exact ⟨⟨ia.val - 1,by omega⟩,⟨ib.val - 1,by omega⟩,fun dd=>ex (Fin.ext (by have:=cg Fin.val dd;dsimp only at this;omega)),lN ia Rb wH,lN ib Mq C4⟩
         · exact ⟨⟨0,by omega⟩,⟨ia.val - 1,by omega⟩,fun dd=>by have:=cg Fin.val dd;dsimp only at this;omega,
             by simpa[ee]using kO ib (by simp only[Fin.ext_iff,c5,c8];omega) C4,
             lN ia Rb wH⟩
       · by_cases Mq:2 ≤ ib.val
         · exact ⟨⟨0,by omega⟩,⟨ib.val - 1,by omega⟩,fun dd=>by have:=cg Fin.val dd;dsimp only at this;omega,
             by simpa[ee]using kO ia (by simp only[Fin.ext_iff,c5,c8];omega) wH,
             lN ib Mq C4⟩
         · obtain⟨j0,_,Kj⟩:=ez eM univ cR hp_lcm
           exact ⟨⟨0,by omega⟩,⟨j0.val+1,by omega⟩,fun dd=>by have:=cg Fin.val dd;dsimp only at this;omega,
             by simpa[ee]using kO ia (by simp only[Fin.ext_iff,c5,c8];omega) wH,
             by simpa[ee]using Kj⟩
     have fM:∀ (Tsub:Finset ℕ) (dH jA:O),Tsub ⊆ e4 → 0 ≤ dH → 0 ≤ jA → (∀ dy ∈ range cK,(h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*(((eL T).filter (fun p=>dD T p = dy)).card:O) ≤ dH) → (h:O)^2 * ∑ T ∈ Tsub,(1/(T.totient:O)^2)*((eL T).card:O) ≤ jA → ∑ q ∈ iN.filter (fun q=>eH q ∈ Tsub),g q ≤ (8:O)^(r - 1)*(h:O)^(r - 1)*bg ((cK:O)*dH*jA)*(1/(c7:O))*(∏ j:Fin (k - 2),((cR j:O)/((cR j).totient:O)))*(1/(cS.totient:O))*(1/(cU.totient:O))*(1/(S.totient:O)^2):=by
       intro Tsub dH jA _ j9 _ nX v1;have nh:Set.InjOn eH (iN.filter (fun q=>eH q ∈ Tsub):Set (Fin k → ℕ)):=by
         intro q1 lZ q2 hq2 hTeq;have h1:=eB q1 (aa.mp lZ).1;have h2:=eB q2 (aa.mp hq2).1;have Lq:(fun j:Fin (k - 2)=>q1 ⟨j.val+2,by omega⟩) = cR:=by simpa[jD]using cg Prod.fst (aa.mp (aa.mp lZ).1).2
         have Kt:(fun j:Fin (k - 2)=>q2 ⟨j.val+2,by omega⟩) = cR:=by simpa[jD]using cg Prod.fst (aa.mp (aa.mp hq2).1).2
         funext i
         by_cases h0:i = c5
         · subst h0;rw[h1.1,h2.1,hTeq]
         · by_cases Ei:i = c8
           · subst Ei;rw[h1.2.1,h2.2.1,hTeq]
           · have tX:2 ≤ i.val:=by simp only[Fin.ext_iff,c5,c8]at h0 Ei;omega
             simpa only[show (⟨i.val - 2+2,by omega⟩:Fin k) = i by ext;dsimp only;omega]using
               (ch Lq ⟨i.val - 2,by omega⟩).trans (ch Kt ⟨i.val - 2,by omega⟩).symm
       exact mL hr (by omega:1 ≤ h) cR d9 cS cU S fS kd dY
         i8 kq mt eQ i6 iR iN eH Tsub
         (fun q qK _=>
           let rT:(fun j:Fin (k - 2)=>q ⟨j.val+2,by omega⟩) = cR:=by simpa[jD]using cg Prod.fst (aa.mp qK).2
           let hp:=eB q qK;⟨fun j=>ch rT j,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.1⟩)
         nh eL (fun _=>rfl) dH jA j9 nX v1
     set F_outer:O:=(1/(c7:O))*(∏ j:Fin (k - 2),((cR j:O)/((cR j).totient:O)))*((cS:O)/(cS.totient:O))*((cU:O)/(cU.totient:O))*((S:O)/(S.totient:O))^2;have xq:C_3a ≤ C_3_tot:=by simp only[C_3_tot];linarith only[(by positivity:0 ≤ C_3b_one*ji)]
     have x3:C_3b_one*ji ≤ C_3_tot:=by simp only[C_3_tot];linarith only[(by positivity:0 ≤ C_3a)]
     by_cases mD:(h:O)/L ≤ ((cS*S:ℕ):O) ∨ (h:O)/L ≤ ((cU*S:ℕ):O)
     · have Rz:=kx (C_3a:=C_3a) (C_3_tot:=C_3_tot) (F_outer:=F_outer)
         gz c2 dI fY kU e3 eS dY fH l3
         rfl xq (by positivity) fi ko c7 cR rfl iN g eH
         (fun T hTm=>by
           obtain⟨q,El,rfl⟩:=av.mp hTm;have hp:=eB q El;exact ⟨hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
         fN fM mD
       exact cd Rz (le_of_eq (by simp only[F_outer,c7];ring))
     · push Not at mD
       have Tm:=ky (α_log:=α_log) (C_3b_one:=C_3b_one) (C_3_tot:=C_3_tot) (F_outer:=F_outer)
         c2 dI iT fY eS fS dY f9 fH lL
         rfl (by positivity) x3 (by positivity) ko fi (qD h hh) jS c7 cR rfl iN g eH
         (fun T hTm=>by
           obtain⟨q,El,rfl⟩:=av.mp hTm;have hp:=eB q El;exact ⟨hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2.2,hp.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
         fN fM mD.1 mD.2
       exact cd Tm (le_of_eq (by simp only[F_outer,c7];ring))
   have qj :
       ∑ key ∈ ei,(1/((univ.lcm key.1:ℕ):O))*(∏ j:Fin (k - 2),((key.1 j:O)/((key.1 j).totient:O)))*((key.2.1:O)/(key.2.1.totient:O))*((key.2.2.1:O)/(key.2.2.1.totient:O))*((key.2.2.2:O)/(key.2.2.2.totient:O))^2 ≤ (cI Q)^(5*3^k):=
     jv (by omega) e3 eS ei fun ⟨cR,cS,cU,S⟩ hkm=>by
       obtain⟨q,wB,Su⟩:=av.mp hkm;have rT:(fun j:Fin (k - 2)=>q ⟨j.val+2,by omega⟩) = cR ∧q c5/bM (q c5) (q c8) = cS ∧q c8/bM (q c5) (q c8) = cU ∧bM (bM (q c5) (q c8)) (da.lcm q) = S:=by simpa[jD]using Su
       have jJ:da.lcm q = univ.lcm cR:=oa q cR rT.1;have us:=kh q wB;rw[jJ]at us;exact ⟨az fun j _=>by dsimp only;rw[← ch rT.1 j];exact (dM q (aa.mp wB).1 ⟨j.val+2,by omega⟩).2.2,rT.2.1 ▸ us.1,rT.2.2.1 ▸ us.2,by rw[← rT.2.2.2,← jJ];exact bI _ _⟩
   have rl:ds^((1:O)/4) = (h:O)^((1 - δ)/(4*((k - 1:ℕ):O))):=by
     simp only[ds];rw[show (h:O)/L = (h:O)^(1 - δ) by rw[show L = (h:O) ^ δ from rfl,bl c2,Real.rpow_one],← bk c2.le,← bk c2.le];congr 1;ring
   have nJ:(r:O) + δ + δ + α_log + α_log - (1 - δ)/(4*((k - 1:ℕ):O)) ≤ (r:O) - eY:=kV E6 δ eY α_log pn oX k6;rw[← aC (s:=dn.filter P3) (t:=ei) (g:=jD) (fun q hq=>Finset.mem_image_of_mem jD hq)]
   calc _ ≤ ∑ key ∈ ei,_:=ae xv
     _ = (C_3_tot*(h:O)^(r:O)*L*(h:O) ^ δ * (h:O) ^ α_log*(cI Q)/ds^((1:O)/4)) * ∑ key ∈ ei,_:=by
         rw[aA];exact ad rfl fun _ _=>by ring
     _ ≤ (C_3_tot*(h:O)^(r:O)*L*(h:O) ^ δ * (h:O) ^ α_log*(cI Q)/ds^((1:O)/4))*(cI Q)^(5*3^k):=b3 qj (by positivity)
     _ = C_3_tot*(h:O)^(r:O)*(h:O) ^ δ * (h:O) ^ δ * (h:O) ^ α_log*(cI Q)^(5*3^k+1)/ds^((1:O)/4):=by rw[cy];ring
     _ ≤ C_3_tot*(h:O)^(r:O)*(h:O) ^ δ * (h:O) ^ δ * (h:O) ^ α_log*(K_Q^(5*3^k+1)*(h:O) ^ α_log)/ds^((1:O)/4):=ci
           (b3 mG
             (b7 (b7 (b7 (b7
               (cD (by dsimp only[C_3a];positivity) (b7 (by dsimp only[C_3b_one];positivity) oL.le))
               (bm c2.le _)) (bm c2.le _)) (bm c2.le _)) (bm c2.le _)))
           (bm fH.le _)
     _ = C_3_tot*K_Q^(5*3^k+1)*(h:O)^((r:O) + δ + δ + α_log + α_log - (1 - δ)/(4*((k - 1:ℕ):O))):=by rw[rl,bl c2,bj c2,bj c2,bj c2,bj c2];ring
     _ ≤ C_3_tot*K_Q^(5*3^k+1)*(h:O)^((r:O) - eY):=b3 (bs gz nJ)
           (b7 (cD (by dsimp only[C_3a];positivity) (b7 (by dsimp only[C_3b_one];positivity) oL.le)) (cF pB.le _))
 have mf:∀ (σ:Perm (Fin k)) (q:Fin k → ℕ),uH q → uH (q ∘ σ):=by
   intro σ q eW pr jz jl;have dd:univ.lcm (q ∘ σ) = univ.lcm q:=bX
     (az fun _ _=>ay (al _))
     (az fun i _=>by simpa using ay (f:=q ∘ σ) (al (σ.symm i)))
   rw[dd]at jl;obtain⟨ia,ib,ex,wH,C4⟩:=eW pr jz jl;exact ⟨σ.symm ia,σ.symm ib,fun he=>ex (σ.symm.injective he),by simpa using wH,by simpa using C4⟩
 have uM :
     ∑ q ∈ @Finset.filter _ P1 (fun a=>Classical.propDecidable (P1 a)) dn,g q +
     ∑ q ∈ @Finset.filter _ P2 (fun a=>Classical.propDecidable (P2 a)) dn,g q +
     ∑ q ∈ @Finset.filter _ P3 (fun a=>Classical.propDecidable (P3 a)) dn,g q ≤
     (oh+C_3_tot)*K_Q^(5*3^k+1)*(h:O)^((r:O) - eY):=by
   have Nt:∑ q ∈ @Finset.filter _ P1 (fun a=>Classical.propDecidable (P1 a)) dn,g q = ∑ q ∈ dn.filter P1,g q:=ad (by ext x;simp) fun _ _=>rfl
   have Nq:∑ q ∈ @Finset.filter _ P2 (fun a=>Classical.propDecidable (P2 a)) dn,g q = ∑ q ∈ dn.filter P2,g q:=ad (by ext x;simp) fun _ _=>rfl
   have N5:∑ q ∈ @Finset.filter _ P3 (fun a=>Classical.propDecidable (P3 a)) dn,g q = ∑ q ∈ dn.filter P3,g q:=ad (by ext x;simp) fun _ _=>rfl
   rw[Nt,Nq,N5,add_mul,add_mul];exact cp pY r1
 have Aj:=jd hr (by omega:1 ≤ h) e3 eS dI dn rfl g (fun _=>rfl) lk P1 P2 P3
   ((oh+C_3_tot)*K_Q^(5*3^k+1)*(h:O)^((r:O) - eY))
   uM
   (fun q _ eW gM σ=>
     ⟨fun ⟨h1,i2,tX,h2⟩=>⟨mf σ q eW,fun _=>gM _,h1,i2,aa.mpr ⟨al _,tX⟩,h2⟩,fun ex wZ=>⟨mf σ q eW,fun _=>gM _,ex,wZ⟩,fun ex gA wZ=>⟨mf σ q eW,fun _=>gM _,ex,gA,wZ⟩⟩)
 exact cd Aj (le_of_eq (by simp only[yV];ring))
end g5
lemma dV (m r:ℕ) (hm:1 ≤ m) (hr:2 ≤ r) (pU:r ≤ m) :
 ∃ C_nd eY:O,0 < C_nd ∧ 0 < eY ∧ ∀ h:ℕ,2 ≤ h →
  let k:=2*r;let Q:=primorial (h^(4*m+2));let δ:O:=1/(16*(k:O));let L:O:=(h:O) ^ δ;∑ q ∈ (bA (fun _:Fin k=>cJ Q)).filter
   (fun q=>¬ cQ q),
   (∏ i:Fin k,(1/((q i).totient:O))) *
   ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
    (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
    ∏ i:Fin k,cX h ((a i:O)/(q i:O)) ≤
   C_nd*(h:O)^((r:O) - eY):=by
 simpa only[g5.dJ]using
  g5.dV m r hm hr pU
namespace jh
private def gl (_Q h:ℕ) {k:ℕ} (q:Fin k → ℕ):O:=(∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0),
   ∏ i:Fin k,cX h ((a i:O)/(q i:O))
private def fg (_Q h:ℕ) {k:ℕ} (q:Fin k → ℕ):ℂ:=∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
  (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0),
  ∏ i:Fin k,((eu (q i)/((q i).totient:O):O):ℂ)*de h ((a i:O)/(q i:O))
private lemma gb (Q h:ℕ) {k:ℕ} (q:Fin k → ℕ) :
 ‖fg Q h q‖ ≤ gl Q h q:=by
 unfold fg gl;calc
  ‖∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0),
   ∏ i:Fin k,((eu (q i)/((q i).totient:O):O):ℂ)*de h ((a i:O)/(q i:O))‖
    ≤ ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
     (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0),
     ‖∏ i:Fin k,((eu (q i)/((q i).totient:O):O):ℂ)*de h ((a i:O)/(q i:O))‖:=norm_sum_le _ _
  _ ≤ ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
   (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0),
   ∏ i:Fin k,(1/((q i).totient:O))*cX h ((a i:O)/(q i:O)):=by
   refine ae fun a _=>?_
   rw[norm_prod];refine aQ (fun i _=>norm_nonneg _) fun i _=>?_
   rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,mV,b8 (bG _)];exact b3 (fU h _) (by positivity)
  _ = (∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
    (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0),
    ∏ i:Fin k,cX h ((a i:O)/(q i:O)):=by
   rw[aA];refine ad rfl fun a _=>?_
   rw[a6]
private lemma dP (r:ℕ):0 < cM r:=by
 unfold cM;positivity
private lemma mO (r:ℕ) :
 cM (r+1) = (2*(r:O)+1)*cM r:=by
 unfold cM;have h1:(2*(r+1)).factorial = (2*r+2)*((2*r+1)*(2*r).factorial):=by
  have dd:2*(r+1) = (2*r+1)+1:=by omega
  rw[dd,Nat.factorial_succ,Nat.factorial_succ]
 have h2:(r+1).factorial = (r+1)*r.factorial:=Nat.factorial_succ r;rw[h1,h2];push_cast;have hr:(r:O)+1 ≠ 0:=by positivity
 have Bs:(2:O)^r ≠ 0:=by positivity
 have R0:(r.factorial:O) ≠ 0:=by positivity
 rw[cy];field_simp[hr,Bs,R0]
private lemma gk {Q:ℕ} (hI:1 ≤ Q):1 ≤ cI Q:=by
 unfold cI;have fD:(0:O) < (Q.totient:O):=by exact_mod_cast Nat.totient_pos.mpr (by omega)
 rw[cG fD];exact_mod_cast Nat.totient_le Q
private lemma kf {Q d:ℕ} (hQ:Squarefree Q) (hd:d ∣ Q) :
 cI d ≤ cI Q:=by
 have H6:Squarefree d:=hQ.squarefree_of_dvd hd;have dr:d.primeFactors ⊆ Q.primeFactors:=Nat.primeFactors_mono hd hQ.ne_zero;have wd:∀ p ∈ Q.primeFactors,(1:O) ≤ (p:O)/((p:O) - 1):=by
  intro p hp;have jz:p.Prime:=bF hp;have fA:(2:O) ≤ (p:O):=by exact_mod_cast jz.two_le
  have px:(0:O) < (p:O) - 1:=by linarith only[fA]
  rw[cG px];linarith only[fA]
 have G9:(0:O) ≤ ∏ p ∈ d.primeFactors,((p:O)/((p:O) - 1)):=ag fun p hp=>cd b9 (wd p (dr hp))
 have rr:(1:O) ≤ ∏ p ∈ Q.primeFactors \ d.primeFactors,((p:O)/((p:O) - 1)):=Finset.one_le_prod fun p hp=>wd p (mem_sdiff.mp hp).1
 rw[cT H6,cT hQ,← Finset.prod_sdiff dr];calc
  ∏ p ∈ d.primeFactors,((p:O)/((p:O) - 1))
   = 1 * ∏ p ∈ d.primeFactors,((p:O)/((p:O) - 1)):=(cc _).symm
  _ ≤ (∏ p ∈ Q.primeFactors \ d.primeFactors,((p:O)/((p:O) - 1))) * ∏ p ∈ d.primeFactors,((p:O)/((p:O) - 1)):=b4 rr G9
private lemma iz {ε:O} (lg:0 < ε) :
 ∃ K:O,0 < K ∧ ∀ y:ℕ,1 ≤ y → cI (primorial y) ≤ K*(y:O) ^ ε:=by
 obtain⟨K,hK,Fa⟩:=dp 1 (by norm_num) lg;refine ⟨K,hK,fun y hy=>?_⟩
 rw[cT (squarefree_primorial y),primeFactors_primorial y];have dd:∏ p ∈ bW y,(p:O)/((p:O) - 1) = ∏ p ∈ bW y,(1+1/((p:O) - 1)):=by
   refine ah rfl fun p hp=>?_
   have jz:p.Prime:=(Nat.mem_primesLE.mp hp).2;have fA:(2:O) ≤ (p:O):=by exact_mod_cast jz.two_le
   have px:(p:O) - 1 ≠ 0:=by linarith only[fA]
   field_simp[px];ring
 rw[dd];exact Fa y hy
private lemma fK {M:ℕ} {ε:O} (lg:0 < ε) :
 ∃ K:O,0 < K ∧ ∀ y:ℕ,1 ≤ y → (cI (primorial y))^M ≤ K*(y:O) ^ ε:=by
 by_cases hM:M = 0
 · subst hM
   refine ⟨1,by norm_num,fun y hy=>?_⟩
   simp only[pow_zero,cc];exact bt (by exact_mod_cast hy) lg.le
 · have oV:(0:O) < (M:O):=by exact_mod_cast bK hM
   obtain⟨K,hK,Fa⟩:=iz (div_pos lg oV);refine ⟨K^M,pow_pos hK M,fun y hy=>?_⟩
   have nW:0 ≤ cI (primorial y):=by
     unfold cI;positivity
   calc
     (cI (primorial y))^M ≤ (K*(y:O)^(ε / (M:O)))^M:=pow_le_pow_left₀ nW (Fa y hy) M
     _ = K^M*((y:O)^(ε / (M:O)))^M:=cB _ _ _
     _ = K^M*(y:O) ^ ε:=by
       congr 1
       rw[← bn ((y:O)^(ε / (M:O))) M,← bk (bG y)];congr 1;field_simp[oV.ne']
private lemma iA {ε:O} (lg:0 < ε) :
 ∃ K:O,0 < K ∧ ∀ y h:ℕ,1 ≤ y → 1 ≤ h → df (primorial y) h ≤ K*(h:O)*(y:O) ^ ε:=by
 obtain⟨K,hK,Fa⟩:=dp 2 (by norm_num) lg;refine ⟨K,hK,fun y h hy hh=>?_⟩
 calc
   df (primorial y) h
       ≤ (h:O) * ∏ p ∈ bW y,(1+2/((p:O) - 1)):=oC hh
   _ ≤ (h:O)*(K*(y:O) ^ ε):=b3 (Fa y hy) (bG h)
   _ = K*(h:O)*(y:O) ^ ε:=by ring
private lemma gX {ε:O} (lg:0 < ε) :
 ∃ C:O,0 < C ∧ ∀ h:ℕ,1 ≤ h → 4+2*bh (h:O) ≤ C*(h:O) ^ ε:=by
 refine ⟨4+2 / ε,by positivity,fun h hh=>?_⟩
 have h1:(1:O) ≤ (h:O) ^ ε:=bt (by exact_mod_cast hh) lg.le;have Ex:bh (h:O) ≤ (h:O) ^ ε / ε:=Real.log_le_rpow_div (bG h) lg;calc
   4+2*bh (h:O)
       ≤ 4*(h:O) ^ ε + 2*((h:O) ^ ε / ε):=by linarith only[h1,Ex]
   _ = (4+2 / ε)*(h:O) ^ ε:=by ring
private lemma fP {Q:ℕ} (hQ:Squarefree Q) :
 ∑ s ∈ Q.divisors,(s:O)/(s.totient:O)^2 ≤ (cI Q)^2:=by
 have dd:=cY hQ
  (fun s:ℕ=>(s:O)/(s.totient:O)^2)
  (by simp)
  (fun a b _ go=>by
    rw[bV go];push_cast;ring)
 rw[dd,cT hQ,← Finset.prod_pow];refine aQ (fun p _=>by positivity) fun p hp=>?_
 have jz:p.Prime:=bF hp;have fA:(2:O) ≤ (p:O):=by exact_mod_cast jz.two_le
 have px:(0:O) < (p:O) - 1:=by linarith only[fA]
 have iZ:(p.totient:O) = (p:O) - 1:=by rw[Nat.totient_prime jz,bQ jz.one_lt.le,bR]
 rw[iZ,div_pow,le_div_iff₀ (pow_pos px 2)];have h1:(1+(p:O)/((p:O) - 1)^2)*((p:O) - 1)^2 = ((p:O) - 1)^2+(p:O):=by field_simp[px.ne']
 rw[h1];nlinarith only[fA]
private lemma gi (θ:O):cH θ = 0 ↔ ∃ z:ℤ,θ = (z:O):=by
 unfold cH;constructor
 · intro h
   refine ⟨round θ,?_⟩
   linarith only[abs_eq_zero.mp h]
 · rintro ⟨z,rfl⟩
   simp[round_intCast]
private lemma iq {a q:ℕ} (pb:0 < a) (ss:a < q) :
 cH ((a:O)/(q:O)) ≠ 0:=by
 intro h;obtain⟨z,hz⟩:=(gi _).mp h;have q9:(0:O) < (q:O):=by exact_mod_cast (show 0 < q by omega)
 have fD:(0:O) < (z:O):=by
   rw[← hz];exact div_pos (by exact_mod_cast pb) q9
 have gA:(z:O) < 1:=by
   rw[← hz,div_lt_one q9];exact_mod_cast ss
 have Ux:(0:ℤ) < z:=by exact_mod_cast fD
 have Uj:z < 1:=by exact_mod_cast gA
 omega
private lemma db {Q q:ℕ} (hQ:Squarefree Q) (hq:q ∈ cJ Q) :
 q ∣ Q ∧ 2 ≤ q ∧ Squarefree q:=by
 simp only[cJ,aa,bD]at hq;refine ⟨hq.1.1,by omega,hQ.squarefree_of_dvd hq.1.1⟩
private lemma dB {q:ℕ} (hq:2 ≤ q):cN q ⊆ Ico 1 q:=by
 intro a ha;simp only[cN,aa,am]at ha;refine ao.mpr ⟨?_,ha.1⟩;by_contra h0;push Not at h0;have pb:a = 0:=by omega
 subst pb;have:=Nat.coprime_zero_left q |>.mp ha.2;omega
private lemma e7 (h:ℕ) (m:ℕ) (ε:O) :
 ((h^(4*m+2):ℕ):O)^(ε / (4*(m:O)+2)) = (h:O) ^ ε:=by
 rw[Nat.cast_pow,← bn (h:O) (4*m+2),← bk (bG h)];congr 1;have Iy:(4*(m:O)+2) ≠ 0:=by positivity
 push_cast;field_simp[Iy]
private lemma js (m r:ℕ) (hm:1 ≤ m) (hr:2 ≤ r) (pU:r ≤ m) :
 ∃ C_np fh:O,0 < C_np ∧ 0 < fh ∧ fh ≤ 1/2 ∧ ∀ h:ℕ,2 ≤ h →
  let k:=2*r;let Q:=primorial (h^(4*m+2));∑ q ∈ (bA (fun _:Fin k=>cJ Q)).filter
   (fun q=>¬ cQ q),
   gl Q h q ≤ C_np*(h:O)^((r:O) - fh):=by
 set k:ℕ:=2*r;have jK:(0:O) < (k:O):=by positivity
 set δ:O:=1/(16*(k:O));have fY:0 < δ:=by positivity
 obtain⟨K_Q,pB,rd⟩:=fK (M:=3^k) (ε:=(δ / 4)/(4*(m:O)+2)) (by positivity);obtain⟨C_nd,eY,wb,oU,Cl⟩:=dV m r hm hr pU;set nf:O:=(k:O)*2*(8:O)^r*K_Q;set fh:O:=min (δ / 4) (min eY (1/2));have l7:0 < fh:=by positivity
 have lF:fh ≤ 1/2:=cd (cs _ _) (cs _ _);refine ⟨nf+C_nd,fh,by positivity,l7,lF,fun h hh=>?_⟩
 set Q:=primorial (h^(4*m+2));set L:O:=(h:O) ^ δ;set dn:=bA (fun _:Fin k=>cJ Q)
 have hQ:Squarefree Q:=squarefree_primorial _;have hI:1 ≤ Q:=ej _;have vU:1 ≤ h^(4*m+2):=Nat.one_le_pow _ _ (by omega);have gz:(1:O) ≤ (h:O):=by exact_mod_cast (show 1 ≤ h by omega)
 have dZ:∀ q:Fin k → ℕ,gl Q h q ≤ (∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
             (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))),
           ∏ i:Fin k,cX h ((a i:O)/(q i:O)) +
       (∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
             (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
           ∏ i:Fin k,cX h ((a i:O)/(q i:O)):=by
   intro q;unfold gl;rw[← mul_add];refine b3 ?_ (ag fun i _=>by positivity)
   set S0:=(bA (fun i:Fin k=>cN (q i))).filter
     (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0)
   have fs:Disjoint
       (S0.filter (fun a=>∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))))
       (S0.filter (fun a=>∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O))):=by
     rw[aX];intro a jn pD;obtain⟨i,hi⟩:=(aa.mp jn).2;have eD:=(aa.mp pD).2 i;linarith only[hi,eD]
   have i9 :
       (S0.filter (fun a=>∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O)))) ∪
       (S0.filter (fun a=>∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O))) = S0:=by
     ext a
     simp only[bd,aa];constructor
     · rintro (⟨ha,_⟩ | ⟨ha,_⟩) <;> exact ha
     · intro ha
       by_cases jP:∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))
       · exact Or.inl ⟨ha,jP⟩
       · push Not at jP
         exact Or.inr ⟨ha,jP⟩
   have qu:(bA (fun i:Fin k=>cN (q i))).filter
       (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))) =
       S0.filter (fun a=>∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))):=by
     rw[Finset.filter_filter]
   have Dx:(bA (fun i:Fin k=>cN (q i))).filter
       (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)) =
       S0.filter (fun a=>∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)):=by
     rw[Finset.filter_filter]
   rw[qu,Dx,← aK fs,i9]
 have tU :
     ∑ q ∈ dn.filter (fun q=>¬ cQ q),(∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
             (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))),
           ∏ i:Fin k,cX h ((a i:O)/(q i:O)) ≤
     nf*(h:O)^((r:O) - δ / 4):=by
   calc
     _ ≤ ∑ q ∈ dn,(∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
               (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))),
             ∏ i:Fin k,cX h ((a i:O)/(q i:O)):=by
         refine ac (ak _ _) fun q _ _=>?_
         exact b7 (ag fun _ _=>by positivity)
           (af fun _ _=>ag fun _ _=>dc _ _)
     _ ≤ (k:O)*2*(8:O)^r*(h:O)^((r:O) - δ / 2)*(cI Q)^(3^k):=ea hr hQ hI hh
     _ ≤ (k:O)*2*(8:O)^r*(h:O)^((r:O) - δ / 2)*(K_Q*(h:O)^(δ / 4)):=by
         refine b3 ?_ (by positivity)
         have h0:=rd (h^(4*m+2)) vU;rwa[e7 h m (δ / 4)]at h0
     _ = nf*(h:O)^((r:O) - δ / 4):=by
         have Sd:(h:O)^((r:O) - δ / 2)*(h:O)^(δ / 4) = (h:O)^((r:O) - δ / 4):=by
           rw[← bj (by positivity)];congr 1;ring
         dsimp only[nf];calc
           (k:O)*2*(8:O)^r*(h:O)^((r:O) - δ / 2)*(K_Q*(h:O)^(δ / 4))
               = (k:O)*2*(8:O)^r*K_Q*((h:O)^((r:O) - δ / 2)*(h:O)^(δ / 4)):=by ring
           _ = (k:O)*2*(8:O)^r*K_Q*(h:O)^((r:O) - δ / 4):=by rw[Sd]
 have ti:=Cl h hh;have gP:(h:O)^((r:O) - δ / 4) ≤ (h:O)^((r:O) - fh):=bs gz (by
     have:fh ≤ δ / 4:=min_le_left _ _;linarith only[this])
 have fA:(h:O)^((r:O) - eY) ≤ (h:O)^((r:O) - fh):=bs gz (by
     have:fh ≤ eY:=cd (cs _ _) (min_le_left _ _);linarith only[this])
 calc
   ∑ q ∈ dn.filter (fun q=>¬ cQ q),gl Q h q
       ≤ ∑ q ∈ dn.filter (fun q=>¬ cQ q),((∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
                 (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∃ i:Fin k,L/(h:O) < cH ((a i:O)/(q i:O))),
               ∏ i:Fin k,cX h ((a i:O)/(q i:O)) +
           (∏ i:Fin k,(1/((q i).totient:O))) * ∑ a ∈ (bA (fun i:Fin k=>cN (q i))).filter
                 (fun a=>cH (∑ i:Fin k,(a i:O)/(q i:O)) = 0 ∧∀ i:Fin k,cH ((a i:O)/(q i:O)) ≤ L/(h:O)),
               ∏ i:Fin k,cX h ((a i:O)/(q i:O))):=
         ae fun q _=>dZ q
   _ = _+_:=aD
   _ ≤ nf*(h:O)^((r:O) - δ / 4)+C_nd*(h:O)^((r:O) - eY):=cp tU ti
   _ ≤ nf*(h:O)^((r:O) - fh)+C_nd*(h:O)^((r:O) - fh):=cp
         (b3 gP (by positivity))
         (b3 fA wb.le)
   _ = (nf+C_nd)*(h:O)^((r:O) - fh):=by ring
private def du {r:ℕ} (π:Fin r → Fin (2*r) × Fin (2*r)):Prop:=(∀ j:Fin r,(π j).1 < (π j).2) ∧(∀ j1 j2:Fin r,j1 < j2 → (π j1).1 < (π j2).1) ∧(∀ x:Fin (2*r),∃ j:Fin r,x = (π j).1 ∨ x = (π j).2)
private def dt {r:ℕ} (π:Fin r → Fin (2*r) × Fin (2*r)) :
 Fin r × Fin 2 → Fin (2*r):=
 fun jb=>if jb.2 = 0 then (π jb.1).1 else (π jb.1).2
private lemma gZ {r:ℕ} {π:Fin r → Fin (2*r) × Fin (2*r)}
 (ow:du π):Function.Bijective (dt π):=by
 have kH:Function.Surjective (dt π):=by
  intro x;obtain⟨j,hx | hx⟩:=ow.2.2 x
  · exact ⟨(j,0),by simp[dt,hx]⟩
  · exact ⟨(j,1),by simp[dt,hx]⟩
 have e1:Fintype.card (Fin r × Fin 2) = Fintype.card (Fin (2*r)):=by simp[cb]
 exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨kH,e1⟩
private def fC {r:ℕ} {π:Fin r → Fin (2*r) × Fin (2*r)}
 (ow:du π):Fin r × Fin 2 ≃ Fin (2*r):=
 Equiv.ofBijective (dt π) (gZ ow)
private lemma gE {r:ℕ}
 {π:Fin (r+1) → Fin (2*(r+1)) × Fin (2*(r+1))}
 (ow:du π):(π 0).1 = 0:=by
 obtain⟨j,hj | hj⟩:=ow.2.2 0
 · by_cases h0:j = 0
   · simpa[h0]using hj.symm
   · have gA:=ow.2.1 0 j (Fin.pos_of_ne_zero h0)
     rw[← hj]at gA;exact absurd gA (not_lt_of_ge (Fin.zero_le _))
 · have gA:=ow.1 j
   rw[← hj]at gA;exact absurd gA (not_lt_of_ge (Fin.zero_le _))
private lemma pf {r:ℕ} (b:{x:Fin (2*(r+1)) // x ≠ 0}) :
 (univ.filter (fun x:Fin (2*(r+1))=>x ≠ 0 ∧ x ≠ b.1)).card = 2*r:=by
 have dd:univ.filter (fun x:Fin (2*(r+1))=>x ≠ 0 ∧ x ≠ b.1) = (univ.erase 0).erase b.1:=by
  ext x
  simp only[aa,al,true_and,ap];tauto
 rw[dd,Finset.card_erase_of_mem (ap.mpr ⟨b.2,al _⟩),Finset.card_erase_of_mem (al _),Finset.card_univ,Fintype.card_fin];omega
private lemma je (r:ℕ) :
 ((univ.filter (@du r)).card:O) = cM r:=by
 induction r with
 | zero=>
   have h1:(univ.filter (@du 0)).card = 1:=by
    have:univ.filter (@du 0) = univ:=by
     ext π
     simp only[aa,al,true_and,du];exact ⟨fun _=>trivial,fun _=>⟨fun j=>j.elim0,fun j=>j.elim0,fun x=>x.elim0⟩⟩
    rw[this,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero]
   rw[h1];unfold cM;norm_num
 | succ r ih=>
   let yJ (b:{x:Fin (2*(r+1)) // x ≠ 0}):Finset (Fin (2*(r+1))):=univ.filter (fun x=>x ≠ 0 ∧ x ≠ b.1)
   let lY (b:{x:Fin (2*(r+1)) // x ≠ 0}):Fin (2*r) ≃o yJ b:=(yJ b).orderIsoOfFin (pf b);have jB:(univ.filter (@du (r+1))).card = (∑ _b:{x:Fin (2*(r+1)) // x ≠ 0},(univ.filter (@du r)).card):=by
    have qL :
     Fintype.card (Σ _b:{x:Fin (2*(r+1)) // x ≠ 0},{σ:Fin r → Fin (2*r) × Fin (2*r) // du σ}) =
     ∑ _b:{x:Fin (2*(r+1)) // x ≠ 0},(univ.filter (@du r)).card:=by
     rw[Fintype.card_sigma];refine ad rfl fun b _=>?_
     rw[Fintype.card_subtype]
    rw[← qL,← Fintype.card_subtype];refine Fintype.card_congr ?_;refine
     {toFun:=fun ⟨π,ow⟩=>
      let h0:(π 0).1 = 0:=gE ow
      let hb:(π 0).2 ≠ 0:=by
       intro dd;have:=ow.1 0;rw[h0,dd]at this;exact lt_irrefl 0 this
      let b:{x:Fin (2*(r+1)) // x ≠ 0}:=⟨(π 0).2,hb⟩
      let eE:Function.Injective (dt π):=(gZ ow).1
      have yF:∀ j:Fin r,(π j.succ).1 ∈ yJ b:=fun j=>by
       refine aa.mpr ⟨al _,?_,?_⟩
       · intro dd
         have:=eE (show dt π (j.succ,0) = dt π (0,0) by
          simp[dt,dd,h0])
         simp[Fin.succ_ne_zero]at this
       · intro dd
         have:=eE (show dt π (j.succ,0) = dt π (0,1) by
          simp[dt,dd,b])
         simp[Fin.succ_ne_zero]at this
      have zs:∀ j:Fin r,(π j.succ).2 ∈ yJ b:=fun j=>by
       refine aa.mpr ⟨al _,?_,?_⟩
       · intro dd
         have:=eE (show dt π (j.succ,1) = dt π (0,0) by
          simp[dt,dd,h0])
         simp[Fin.succ_ne_zero]at this
       · intro dd
         have:=eE (show dt π (j.succ,1) = dt π (0,1) by
          simp[dt,dd,b])
         simp[Fin.succ_ne_zero]at this
      ⟨b,⟨fun j=>((lY b).symm ⟨(π j.succ).1,yF j⟩,(lY b).symm ⟨(π j.succ).2,zs j⟩),⟨fun j=>(lY b).symm.lt_iff_lt.mpr (ow.1 j.succ),fun j1 j2 gA=>(lY b).symm.lt_iff_lt.mpr (ow.2.1 j1.succ j2.succ (Fin.succ_lt_succ_iff.mpr gA)),fun x=>by
         obtain⟨j,hj | hj⟩:=ow.2.2 (lY b x).1
         · cases j using Fin.cases with
           | zero=>
             have sb:=(aa.mp (lY b x).2).2.1;rw[hj,h0]at sb;exact absurd rfl sb
           | succ j=>
             refine ⟨j,Or.inl ?_⟩
             have dr:(⟨(π j.succ).1,yF j⟩:yJ b) = lY b x:=Subtype.ext hj.symm;dsimp only;rw[dr,(lY b).symm_apply_apply]
         · cases j using Fin.cases with
           | zero=>
             have yX:=(aa.mp (lY b x).2).2.2;rw[hj]at yX;exact absurd rfl yX
           | succ j=>
             refine ⟨j,Or.inr ?_⟩
             have dr:(⟨(π j.succ).2,zs j⟩:yJ b) = lY b x:=Subtype.ext hj.symm;dsimp only;rw[dr,(lY b).symm_apply_apply]⟩⟩⟩
      invFun:=fun ⟨b,⟨σ,hσ⟩⟩=>
       let π:Fin (r+1) → Fin (2*(r+1)) × Fin (2*(r+1)):=Fin.cons (0,b.1) (fun j=>((lY b (σ j).1).1,(lY b (σ j).2).1))
       ⟨π,⟨fun j=>by
        cases j using Fin.cases with
        | zero=>exact Fin.pos_of_ne_zero b.2
        | succ j=>exact (lY b).lt_iff_lt.mpr (hσ.1 j),
        fun j1 j2 gA=>by
         cases j1 using Fin.cases with
         | zero=>
           cases j2 using Fin.cases with
           | zero=>exact absurd gA (lt_irrefl _)
           | succ j2=>exact Fin.pos_of_ne_zero (aa.mp (lY b (σ j2).1).2).2.1
         | succ j1=>
           cases j2 using Fin.cases with
           | zero=>exact absurd gA (not_lt_of_ge (Fin.zero_le _))
           | succ j2=>exact (lY b).lt_iff_lt.mpr (hσ.2.1 j1 j2 (Fin.succ_lt_succ_iff.mp gA)),
        fun x=>by
         by_cases sb:x = 0
         · exact ⟨0,Or.inl (by simp[π,sb])⟩
         · by_cases yX:x = b.1
           · exact ⟨0,Or.inr (by simp[π,yX])⟩
           · have gS:x ∈ yJ b:=aa.mpr ⟨al _,sb,yX⟩
             obtain⟨j,hj | hj⟩:=hσ.2.2 ((lY b).symm ⟨x,gS⟩)
             · refine ⟨j.succ,Or.inl ?_⟩
               change x = (lY b (σ j).1).1;rw[← hj,(lY b).apply_symm_apply]
             · refine ⟨j.succ,Or.inr ?_⟩
               change x = (lY b (σ j).2).1;rw[← hj,(lY b).apply_symm_apply]⟩⟩
      left_inv:=fun ⟨π,ow⟩=>by
       apply Subtype.ext
       funext j
       cases j using Fin.cases with
       | zero=>exact Prod.ext (gE ow).symm rfl
       | succ j=>apply Prod.ext <;> simp[(lY _).apply_symm_apply]
      right_inv:=fun ⟨b,⟨σ,hσ⟩⟩=>by
       refine Sigma.ext (Subtype.ext rfl) ?_
       refine heq_of_eq (Subtype.ext ?_)
       funext j
       dsimp only[Fin.cons_succ];let F8:Fin (r+1) → Fin (2*(r+1)) × Fin (2*(r+1)):=Fin.cons (0,b.1) (fun j=>((lY b (σ j).1).1,(lY b (σ j).2).1))
       have Il:∀ (h:(F8 0).2 ≠ 0),(⟨(F8 0).2,h⟩:{x:Fin (2*(r+1)) // x ≠ 0}) = b:=fun _=>Subtype.ext rfl
       have qc:∀ (y:Fin (2*r)) (x:{x:Fin (2*(r+1)) // x ≠ 0}) (hx:x = b)
        (hy:(lY b y).1 ∈ yJ x),(lY x).symm ⟨(lY b y).1,hy⟩ = y:=by
        intro y x hx hy;subst hx;exact (lY x).symm_apply_apply y
       apply Prod.ext
       · exact qc (σ j).1 _ (Il _) _
       · exact qc (σ j).2 _ (Il _) _}
   rw[jB,aG,Finset.card_univ,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_unique];have dr:2*(r+1) - 1 = 2*r+1:=by omega
   rw[dr,smul_eq_mul,bO,ih,mO];push_cast;ring
private lemma fw {r:ℕ} {q:Fin (2*r) → ℕ}
 (hq:cQ q) :
 ∃! π:Fin r → Fin (2*r) × Fin (2*r),du π ∧ ∀ j:Fin r,q (π j).1 = q (π j).2:=by
 obtain⟨e,nU,gc⟩:=hq;have Jo:∀ x y:Fin (2*r),q x = q y → (e x).1 = (e y).1:=by
  intro x y hxy;by_contra ex;have hx:q x = q (e.symm ((e x).1,0)):=by
   have sb:x = e.symm ((e x).1,(e x).2):=(e.symm_apply_apply x).symm;cases h:(e x).2 using Fin.cases with
   | zero=>conv_lhs=>rw[sb,h]
   | succ t=>
     have q7:t = 0:=Subsingleton.elim t 0;subst q7;change (e x).2 = 1 at h;conv_lhs=>rw[sb,h]
     exact (nU (e x).1).symm
  have hy:q y = q (e.symm ((e y).1,0)):=by
   have Kd:y = e.symm ((e y).1,(e y).2):=(e.symm_apply_apply y).symm;cases h:(e y).2 using Fin.cases with
   | zero=>conv_lhs=>rw[Kd,h]
   | succ t=>
     have q7:t = 0:=Subsingleton.elim t 0;subst q7;change (e y).2 = 1 at h;conv_lhs=>rw[Kd,h]
     exact (nU (e y).1).symm
  exact gc (e x).1 (e y).1 ex (by rw[← hx,← hy,hxy])
 let eU (j:Fin r):Fin (2*r):=min (e.symm (j,0)) (e.symm (j,1));let jU (j:Fin r):Fin (2*r):=max (e.symm (j,0)) (e.symm (j,1));have Gn:∀ j:Fin r,eU j < jU j:=fun j=>by
  have ex:e.symm (j,0) ≠ e.symm (j,1):=fun dd=>by
   have:=e.symm.injective dd;simp at this
  exact lt_of_le_of_ne min_le_max fun h=>by
   dsimp only[eU,jU]at h;rcases le_total (e.symm (j,0)) (e.symm (j,1)) with eD | eD
   · rw[cr eD,max_eq_right eD]at h;exact ex h
   · rw[cq eD,max_eq_left eD]at h;exact ex h.symm
 have Ll:∀ j:Fin r,q (eU j) = q (jU j):=fun j=>by
  dsimp only[eU,jU];rcases le_total (e.symm (j,0)) (e.symm (j,1)) with h | h
  · rw[cr h,max_eq_right h,nU j]
  · rw[cq h,max_eq_left h,(nU j).symm]
 have pI:Function.Injective eU:=fun j1 j2 h=>by
  have h1:(e (eU j1)).1 = j1:=by
   dsimp only[eU];rcases le_total (e.symm (j1,0)) (e.symm (j1,1)) with eD | eD
   · rw[cr eD,e.apply_symm_apply]
   · rw[cq eD,e.apply_symm_apply]
  have h2:(e (eU j2)).1 = j2:=by
   dsimp only[eU];rcases le_total (e.symm (j2,0)) (e.symm (j2,1)) with eD | eD
   · rw[cr eD,e.apply_symm_apply]
   · rw[cq eD,e.apply_symm_apply]
  rw[← h1,← h2,h]
 let S:Finset (Fin (2*r)):=univ.image eU;have xR:S.card = r:=by rw[Finset.card_image_of_injective _ pI,Finset.card_univ,Fintype.card_fin]
 let φ:Fin r ≃o S:=S.orderIsoOfFin xR;let Br (x:S):Fin r:=(e x.1).1;have qZ:∀ x:S,eU (Br x) = x.1:=fun x=>by
  obtain⟨j,_,hj⟩:=av.mp x.2;have iF:Br x = j:=by
   dsimp only[Br];rw[← hj];dsimp only[eU];rcases le_total (e.symm (j,0)) (e.symm (j,1)) with eD | eD
   · rw[cr eD,e.apply_symm_apply]
   · rw[cq eD,e.apply_symm_apply]
  rw[iF,hj]
 let q6:Fin r → Fin (2*r) × Fin (2*r):=fun k=>((φ k).1,jU (Br (φ k)))
 have Di:du q6 ∧ ∀ k:Fin r,q (q6 k).1 = q (q6 k).2:=by
  refine ⟨⟨fun k=>?_,fun k1 k2 gA=>φ.lt_iff_lt.mpr gA,fun x=>?_⟩,fun k=>?_⟩
  · dsimp only[q6]
    rw[← qZ (φ k)];exact Gn _
  · have gS:eU (e x).1 ∈ S:=av.mpr ⟨(e x).1,al _,rfl⟩
    let k:=φ.symm ⟨eU (e x).1,gS⟩;have B6:(φ k).1 = eU (e x).1:=cg Subtype.val (φ.apply_symm_apply _);have Q0:Br (φ k) = (e x).1:=by
     dsimp only[Br];rw[B6];dsimp only[eU];rcases le_total (e.symm ((e x).1,0)) (e.symm ((e x).1,1)) with eD | eD
     · rw[cr eD,e.apply_symm_apply]
     · rw[cq eD,e.apply_symm_apply]
    have ip:x = e.symm ((e x).1,(e x).2):=(e.symm_apply_apply x).symm;cases ht:(e x).2 using Fin.cases with
    | zero=>
      rw[ht]at ip;rcases le_total (e.symm ((e x).1,0)) (e.symm ((e x).1,1)) with eD | eD
      · exact ⟨k,Or.inl (by dsimp only[q6];rw[B6];change x = min _ _;rw[cr eD,ip];simp[e.apply_symm_apply])⟩
      · exact ⟨k,Or.inr (by dsimp only[q6];rw[Q0];change x = max _ _;rw[max_eq_left eD,ip];simp[e.apply_symm_apply])⟩
    | succ t=>
      have q7:t = 0:=Subsingleton.elim t 0;subst q7;change (e x).2 = 1 at ht;rw[ht]at ip;rcases le_total (e.symm ((e x).1,0)) (e.symm ((e x).1,1)) with eD | eD
      · exact ⟨k,Or.inr (by dsimp only[q6];rw[Q0];change x = max _ _;rw[max_eq_right eD,ip];simp[e.apply_symm_apply])⟩
      · exact ⟨k,Or.inl (by dsimp only[q6];rw[B6];change x = min _ _;rw[cq eD,ip];simp[e.apply_symm_apply])⟩
  · dsimp only[q6]
    rw[← qZ (φ k)];exact Ll _
 refine ⟨q6,Di,fun π ⟨hπ_m,hπ_q⟩=>?_⟩
 have gp:∀ k:Fin r,(π k).1 = eU (e (π k).1).1 ∧ (π k).2 = jU (e (π k).1).1:=by
  intro k;set j:=(e (π k).1).1;have Jq:(e (π k).2).1 = j:=(Jo (π k).1 (π k).2 (hπ_q k)).symm;have gA:=hπ_m.1 k;have ex:(e (π k).1).2 ≠ (e (π k).2).2:=fun dd=>by
   have:e (π k).1 = e (π k).2:=Prod.ext Jq.symm dd;exact lt_irrefl _ (by rw[e.injective this]at gA;exact gA)
  have sP:(π k).1 = e.symm (j,(e (π k).1).2):=(e.symm_apply_apply _).symm;have wD:(π k).2 = e.symm (j,(e (π k).2).2):=by
   have:=(e.symm_apply_apply (π k).2).symm;rw[show e (π k).2 = (j,(e (π k).2).2) from Prod.ext Jq rfl]at this;exact this
  have yS:∀ u:Fin 2,u = 0 ∨ u = 1:=fun u=>by
   cases u using Fin.cases with
   | zero=>exact Or.inl rfl
   | succ t=>exact Or.inr (by have:=Subsingleton.elim t 0;subst this;rfl)
  rcases yS (e (π k).1).2 with h1 | h1 <;> rcases yS (e (π k).2).2 with h2 | h2
  · exact absurd (h1.trans h2.symm) ex
  · rw[h1]at sP;rw[h2]at wD;rw[sP,wD]at gA
    exact ⟨by dsimp[eU];rw[cr gA.le,sP],
           by dsimp[jU];rw[max_eq_right gA.le,wD]⟩
  · rw[h1]at sP;rw[h2]at wD;rw[sP,wD]at gA
    exact ⟨by dsimp[eU];rw[cq gA.le,sP],
           by dsimp[jU];rw[max_eq_left gA.le,wD]⟩
  · exact absurd (h1.trans h2.symm) ex
 have Hw:∀ k:Fin r,(π k).1 ∈ S:=fun k=>av.mpr ⟨(e (π k).1).1,al _,(gp k).1.symm⟩
 let g:Fin r → S:=fun k=>⟨(π k).1,Hw k⟩
 have xL:StrictMono g:=fun k1 k2 gA=>hπ_m.2.1 k1 k2 gA
 have lp:StrictMono (φ.symm ∘ g):=φ.symm.strictMono.comp xL;have Df:∀ k:Fin r,φ.symm (g k) = k:=by
  have e1:Fintype.card (Fin r) = Fintype.card (Fin r):=rfl;have kH:Function.Surjective (φ.symm ∘ g):=(Fintype.bijective_iff_injective_and_card _).mpr ⟨lp.injective,e1⟩ |>.2;have wZ:∀ k:Fin r,k ≤ φ.symm (g k):=fun k=>lp.id_le k
  have eD:∀ k:Fin r,φ.symm (g k) ≤ k:=by
   intro k;by_contra gA;push Not at gA;have vw:(Finset.Ici k).card ≤ (Finset.Ici (φ.symm (g k))).card:=by
    exact Finset.card_le_card_of_injOn (φ.symm ∘ g)
     (fun i hi=>by
      simp only[bf,Finset.mem_Ici]at hi ⊢;exact lp.monotone hi)
     (fun _ _ _ _ dd=>lp.injective dd)
   rw[Fin.card_Ici,Fin.card_Ici]at vw;have:k.1 < (φ.symm (g k)).1:=gA;omega
  exact fun k=>le_antisymm (eD k) (wZ k)
 funext k
 have h1:(π k).1 = (q6 k).1:=by
  have:=cg (fun x=>(φ x).1) (Df k)
  simpa[g,q6]using this
 have h2:(π k).2 = (q6 k).2:=by
  rw[(gp k).2];dsimp only[q6,Br];rw[h1]
 exact Prod.ext h1 h2
private lemma l1 {Q h k:ℕ} (e:Fin k ≃ Fin k) (q:Fin k → ℕ) :
 fg Q h (q ∘ e) = fg Q h q:=by
 unfold fg;let eA:(Fin k → ℕ) ≃ (Fin k → ℕ):=
  {toFun:=fun a=>a ∘ e.symm
   invFun:=fun a=>a ∘ e
   left_inv:=fun a=>by funext i;simp
   right_inv:=fun a=>by funext i;simp}
 refine Finset.sum_equiv eA (fun a=>?_) (fun a _=>?_)
 · simp only[aa,bB,Function.comp_apply,eA,Equiv.coe_fn_mk]
   constructor
   · rintro ⟨ha,hd⟩
     refine ⟨fun i=>by simpa using ha (e.symm i),?_⟩
     have it:∑ i:Fin k,(a (e.symm i):O)/(q i:O) = ∑ i:Fin k,(a i:O)/(q (e i):O):=by simpa using (Equiv.sum_comp e (fun i=>(a (e.symm i):O)/(q i:O))).symm
     rwa[it]
   · rintro ⟨ha,hd⟩
     refine ⟨fun i=>by simpa using ha (e i),?_⟩
     have it:∑ i:Fin k,(a (e.symm i):O)/(q i:O) = ∑ i:Fin k,(a i:O)/(q (e i):O):=by simpa using (Equiv.sum_comp e (fun i=>(a (e.symm i):O)/(q i:O))).symm
     rwa[← it]
 · simp only[Function.comp_apply,eA,Equiv.coe_fn_mk]
   simpa using Equiv.prod_comp e
    (fun i=>((eu (q i)/((q i).totient:O):O):ℂ)*de h ((a (e.symm i):O)/(q i:O)))
private def gw (r:ℕ):Fin r × Fin 2 ≃ Fin (2*r) where
 toFun:=fun ⟨j,t⟩=>⟨2*j.1+t.1,by omega⟩
 invFun:=fun i=>(⟨i.1/2,by omega⟩,⟨i.1 % 2,by omega⟩)
 left_inv:=fun ⟨j,t⟩=>by
   apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
 right_inv:=fun i=>by
   apply Fin.ext;dsimp;omega
private def hA {r:ℕ} (p:Fin r → ℕ):Fin (2*r) → ℕ:=fun i=>p ((gw r).symm i).1
private def gH (Q h r:ℕ):ℂ:=∑ p ∈ bA (fun _:Fin r=>cJ Q),fg Q h (hA p)
private lemma jx (Q h r:ℕ)
 {π:Fin r → Fin (2*r) × Fin (2*r)} (ow:du π) :
 ∑ q ∈ (bA (fun _:Fin (2*r)=>cJ Q)).filter
  (fun q=>∀ j:Fin r,q (π j).1 = q (π j).2),
  fg Q h q = gH Q h r:=by
 unfold gH;let mU:=fC ow;let σ:Fin (2*r) ≃ Fin (2*r):=(gw r).symm.trans mU;refine Finset.sum_nbij (fun q j=>q (π j).1) ?_ ?_ ?_ ?_
 · intro q hq
   simp only[aa,bB]at hq ⊢;intro j;exact hq.1 (π j).1
 · intro q1 lZ q2 hq2 dd
   simp only[bf,aa]at lZ hq2;funext i;have hi:i = mU (mU.symm i):=(mU.apply_symm_apply i).symm;rw[hi];cases ht:(mU.symm i).2 using Fin.cases with
   | zero=>
     have:mU (mU.symm i) = (π (mU.symm i).1).1:=by
      dsimp only[mU,fC,Equiv.ofBijective_apply,dt];exact cx ht
     rw[this];exact ch dd _
   | succ t=>
     have q7:t = 0:=Subsingleton.elim t 0;subst q7;have:mU (mU.symm i) = (π (mU.symm i).1).2:=by
      dsimp only[mU,fC,Equiv.ofBijective_apply,dt];exact cw (by dsimp only[mU,fC]at ht;rw[ht];exact Fin.succ_ne_zero 0)
     rw[this,← lZ.2,← hq2.2];exact ch dd _
 · intro p hp
   simp only[bf,bB]at hp;refine ⟨fun i=>p (mU.symm i).1,?_,?_⟩
   · simp only[bf,aa,bB]
     refine ⟨fun i=>hp _,fun j=>?_⟩
     have h1:mU.symm (π j).1 = (j,0):=mU.symm_apply_eq.mpr (by simp[mU,fC,dt]);have h2:mU.symm (π j).2 = (j,1):=mU.symm_apply_eq.mpr (by simp[mU,fC,dt]);rw[h1,h2]
   · funext j
     have h1:mU.symm (π j).1 = (j,0):=mU.symm_apply_eq.mpr (by simp[mU,fC,dt]);simp[h1]
 · intro q hq
   simp only[aa]at hq;have Jm:hA (fun j=>q (π j).1) = q ∘ σ:=by
    funext i
    dsimp only[hA,Function.comp_apply,σ,Equiv.trans_apply];cases ht:((gw r).symm i).2 using Fin.cases with
    | zero=>
      change q (π ((gw r).symm i).1).1 = q (dt π ((gw r).symm i));simp[dt,ht]
    | succ t=>
      have q7:t = 0:=Subsingleton.elim t 0;subst q7;change q (π ((gw r).symm i).1).1 = q (dt π ((gw r).symm i));simp[dt,ht,hq.2]
   rw[Jm,l1]
private lemma fE (Q h r:ℕ) :
 ‖dA Q (2*r) h - (cM r:ℂ)*gH Q h r‖ ≤ (1+cM r) * ∑ q ∈ (bA (fun _:Fin (2*r)=>cJ Q)).filter
    (fun q=>¬ cQ q),
    gl Q h q:=by
 set dn:=bA (fun _:Fin (2*r)=>cJ Q)
 set M:=univ.filter (@du r);have wy:dA Q (2*r) h = (∑ q ∈ dn.filter cQ,fg Q h q)+(∑ q ∈ dn.filter (fun q=>¬ cQ q),fg Q h q):=by
  unfold dA fg;exact (Finset.sum_filter_add_sum_filter_not dn cQ _).symm
 have gp:∑ q ∈ dn.filter cQ,fg Q h q = ∑ π ∈ M,∑ q ∈ dn.filter (fun q=>cQ q ∧ ∀ j:Fin r,q (π j).1 = q (π j).2),fg Q h q:=by
  have rn:∀ π ∈ M,∑ q ∈ dn.filter (fun q=>cQ q ∧ ∀ j:Fin r,q (π j).1 = q (π j).2),fg Q h q = ∑ q ∈ dn.filter cQ,if ∀ j:Fin r,q (π j).1 = q (π j).2 then fg Q h q else 0:=by
   intro π _;rw[← bc,Finset.filter_filter]
  rw[ad rfl rn,aW];refine ad rfl fun q hq=>?_
  obtain⟨q6,Di,qW⟩:=fw (aa.mp hq).2;rw[← bc];have ns:M.filter (fun π=>∀ j:Fin r,q (π j).1 = q (π j).2) = {q6}:=by
   ext π
   simp only[M,aa,al,true_and,au];exact ⟨fun h=>qW π h,fun h=>h ▸ Di⟩
  rw[ns,aM]
 have xi:(M.card:ℂ) = (cM r:ℂ):=by exact_mod_cast je r
 have s5 :
  (∑ q ∈ dn.filter cQ,fg Q h q) - (cM r:ℂ)*gH Q h r =
  - ∑ π ∈ M,∑ q ∈ dn.filter
   (fun q=>¬ cQ q ∧ ∀ j:Fin r,q (π j).1 = q (π j).2),
   fg Q h q:=by
  rw[← xi,← b5,← aG,gp];have rn:(∑ π ∈ M,gH Q h r) = ∑ π ∈ M,∑ q ∈ dn.filter (fun q=>∀ j:Fin r,q (π j).1 = q (π j).2),fg Q h q:=ad rfl fun π ow=>(jx Q h r (aa.mp ow).2).symm
  rw[rn,← aE,← aF];refine ad rfl fun π _=>?_
  have hs:=Finset.sum_filter_add_sum_filter_not
   (dn.filter (fun q=>∀ j:Fin r,q (π j).1 = q (π j).2))
   cQ (fg Q h)
  simp only[Finset.filter_filter]at hs;have R4:(dn.filter (fun q=>(∀ j:Fin r,q (π j).1 = q (π j).2) ∧ cQ q)) = dn.filter (fun q=>cQ q ∧ ∀ j:Fin r,q (π j).1 = q (π j).2):=by ext q;simp[and_comm]
  have Qt:(dn.filter (fun q=>(∀ j:Fin r,q (π j).1 = q (π j).2) ∧ ¬ cQ q)) = dn.filter (fun q=>¬ cQ q ∧ ∀ j:Fin r,q (π j).1 = q (π j).2):=by ext q;simp[and_comm]
  rw[R4,Qt]at hs;linear_combination hs
 rw[wy,add_sub_right_comm,s5];calc
  ‖-(∑ π ∈ M,∑ q ∈ dn.filter
   (fun q=>¬ cQ q ∧ ∀ j:Fin r,q (π j).1 = q (π j).2),
   fg Q h q) +
   ∑ q ∈ dn.filter (fun q=>¬ cQ q),fg Q h q‖
    ≤ ‖∑ π ∈ M,∑ q ∈ dn.filter
     (fun q=>¬ cQ q ∧ ∀ j:Fin r,q (π j).1 = q (π j).2),
     fg Q h q‖ +
     ‖∑ q ∈ dn.filter (fun q=>¬ cQ q),fg Q h q‖:=by
     exact cd (norm_add_le _ _) (by rw[norm_neg])
  _ ≤ (∑ π ∈ M,∑ q ∈ dn.filter (fun q=>¬ cQ q),gl Q h q) + ∑ q ∈ dn.filter (fun q=>¬ cQ q),gl Q h q:=by
   refine cp ?_ ?_
   · refine cd (norm_sum_le _ _) (ae fun π _=>?_)
     refine cd (norm_sum_le _ _) ?_
     refine cd (ae fun q _=>gb Q h q) ?_
     refine ac (fun q hq=>by
      simp only[aa]at hq ⊢;exact ⟨hq.1,hq.2.1⟩)
      (fun q _ _=>b7 (ag fun _ _=>by positivity)
        (af fun _ _=>ag fun _ _=>dc _ _))
   · exact cd (norm_sum_le _ _)
      (ae fun q _=>gb Q h q)
  _ = (1+cM r) * ∑ q ∈ dn.filter (fun q=>¬ cQ q),gl Q h q:=by
   rw[aG,b5,je];ring
private def d8 (h q b:ℕ):ℂ:=∑ ab ∈ (cN q ×ˢ cN q).filter (fun ab=>(ab.1+ab.2) % q = b),de h ((ab.1:O)/(q:O))*de h ((ab.2:O)/(q:O))
private lemma mA {h q:ℕ} (hq:2 ≤ q) :
 d8 h q 0 = ((∑ a ∈ cN q,‖de h ((a:O)/(q:O))‖ ^ 2:O):ℂ):=by
 unfold d8;rw[Complex.ofReal_sum];refine Finset.sum_nbij (fun ab=>ab.1) ?_ ?_ ?_ ?_
 · intro ab go
   exact (ax.mp (aa.mp go).1).1
 · intro ab1 hab1 ab2 hab2 dd
   simp only[bf,aa,ax]at hab1 hab2;have jn:=ao.mp (dB hq hab1.1.1);have pD:=ao.mp (dB hq hab1.1.2);have oE:=ao.mp (dB hq hab2.1.1);have w0:=ao.mp (dB hq hab2.1.2);have vg:ab1.1+ab1.2 = q:=by
    obtain⟨k,hk⟩:=Nat.dvd_of_mod_eq_zero hab1.2;have o3:k = 1:=by nlinarith only[hk,jn.1,jn.2,pD.1,pD.2]
    rw[hk,o3,cz]
   have Qm:ab2.1+ab2.2 = q:=by
    obtain⟨k,hk⟩:=Nat.dvd_of_mod_eq_zero hab2.2;have o3:k = 1:=by nlinarith only[hk,oE.1,oE.2,w0.1,w0.2]
    rw[hk,o3,cz]
   dsimp only at dd;exact Prod.ext dd (by omega)
 · intro a ha
   have Kk:=ao.mp (dB hq ha);have dm:bC (q - a) q:=(Nat.coprime_self_sub_left Kk.2.le).mpr (aa.mp ha).2;refine ⟨(a,q - a),?_,rfl⟩;simp only[bf,aa,ax];refine ⟨⟨ha,aa.mpr ⟨am.mpr (by omega),dm⟩⟩,?_⟩;have:a+(q - a) = q:=by omega
   simp[this]
 · intro ab go
   simp only[aa,ax]at go;have jn:=ao.mp (dB hq go.1.1);have pD:=ao.mp (dB hq go.1.2);have it:ab.1+ab.2 = q:=by
    obtain⟨k,hk⟩:=Nat.dvd_of_mod_eq_zero go.2;have o3:k = 1:=by nlinarith only[hk,jn.1,jn.2,pD.1,pD.2]
    rw[hk,o3,cz]
   have dr:ab.2 = q - ab.1:=by omega
   rw[dr];have Lu:de h (((q - ab.1:ℕ):O)/(q:O)) = de h (-((ab.1:O)/(q:O))):=by
     let aq:ℚ:=((q - ab.1:ℕ):ℚ)/(q:ℚ);let bq:ℚ:=-((ab.1:ℚ)/(q:ℚ));have jf:aq - bq = 1:=by
       dsimp only[aq,bq];have q9:(q:ℚ) ≠ 0:=by exact_mod_cast (show q ≠ 0 by omega)
       field_simp[q9];rw[bQ jn.2.le];ring
     have:=lG h (a:=aq) (b:=bq) (by simp[jf]);simpa[aq,bq]using this
   rw[Lu,v8,Complex.mul_conj,Complex.normSq_eq_norm_sq]
private lemma nT {h q b:ℕ} (hq:2 ≤ q) (hh:1 ≤ h) (hb:b ∈ Ico 1 q) :
 ‖d8 h q b‖ ≤ 2*(q:O)*(4+2*bh (h:O))*cX h ((b:O)/(q:O)):=by
 unfold d8;set S:=(cN q ×ˢ cN q).filter (fun ab=>(ab.1+ab.2) % q = b)
 have gg:∀ ab ∈ S,‖de h ((ab.1:O)/(q:O))*de h ((ab.2:O)/(q:O))‖ ≤ cX h ((b:O)/(q:O))*(cX h ((ab.1:O)/(q:O))+cX h ((ab.2:O)/(q:O))):=by
  intro ab go;have eX:(ab.1+ab.2) % q = b:=(aa.mp go).2;have dL:(ab.1:O)/(q:O)+(ab.2:O)/(q:O) = (b:O)/(q:O)+(((ab.1+ab.2)/q:ℕ):ℤ):=by
   have q9:(q:O) ≠ 0:=by exact_mod_cast (show q ≠ 0 by omega)
   have ij:q*((ab.1+ab.2)/q)+b = ab.1+ab.2:=by rw[← eX,Nat.div_add_mod]
   set dv:=(ab.1+ab.2)/q;have tH:(q:O)*(dv:O)+(b:O) = (ab.1:O)+(ab.2:O):=by exact_mod_cast ij
   rw[b0];field_simp[q9];linarith only[tH]
  calc
   ‖de h ((ab.1:O)/(q:O))*de h ((ab.2:O)/(q:O))‖
    = ‖de h ((ab.1:O)/(q:O))‖ * ‖de h ((ab.2:O)/(q:O))‖:=norm_mul _ _
   _ ≤ cX h ((ab.1:O)/(q:O))*cX h ((ab.2:O)/(q:O)):=cm (fU _ _) (fU _ _)
     (norm_nonneg _) (dc _ _)
   _ ≤ cX h ((ab.1:O)/(q:O)+(ab.2:O)/(q:O))*(cX h ((ab.1:O)/(q:O))+cX h ((ab.2:O)/(q:O))):=h9 hh _ _
   _ = cX h ((b:O)/(q:O))*(cX h ((ab.1:O)/(q:O))+cX h ((ab.2:O)/(q:O))):=by rw[dL,l2]
 have Pv:∑ ab ∈ S,cX h ((ab.1:O)/(q:O)) ≤ ∑ a ∈ Ico 1 q,cX h ((a:O)/(q:O)):=by
  have eE:Set.InjOn Prod.fst (S:Set (ℕ × ℕ)):=by
   intro ab1 h1 ab2 h2 dd;simp only[bf,S,aa,ax]at h1 h2;have D4:=(am.mp (aa.mp h1.1.2).1);have Rx:=(am.mp (aa.mp h2.1.2).1);have lK:(ab1.1+ab1.2) % q = (ab1.1+ab2.2) % q:=by rw[h1.2,← h2.2,dd]
   have zE:ab1.2 = ab2.2:=by
    have oi:ab1.2 % q = ab2.2 % q:=Nat.ModEq.add_left_cancel' ab1.1 (show (ab1.1+ab1.2) ≡ (ab1.1+ab2.2) [MOD q] from lK);rwa[bS D4,bS Rx]at oi
   exact Prod.ext dd zE
  calc
   ∑ ab ∈ S,cX h ((ab.1:O)/(q:O))
    = ∑ a ∈ S.image Prod.fst,cX h ((a:O)/(q:O)):=(aJ (f:=fun a:ℕ=>cX h ((a:O)/(q:O))) eE).symm
   _ ≤ ∑ a ∈ Ico 1 q,cX h ((a:O)/(q:O)):=ac (fun a ha=>by
     obtain⟨ab,go,rfl⟩:=av.mp ha;exact dB hq (ax.mp (aa.mp go).1).1)
     (fun _ _ _=>dc _ _)
 have Ps:∑ ab ∈ S,cX h ((ab.2:O)/(q:O)) ≤ ∑ a ∈ Ico 1 q,cX h ((a:O)/(q:O)):=by
  have eE:Set.InjOn Prod.snd (S:Set (ℕ × ℕ)):=by
   intro ab1 h1 ab2 h2 dd;simp only[bf,S,aa,ax]at h1 h2;have Sm:=(am.mp (aa.mp h1.1.1).1);have Te:=(am.mp (aa.mp h2.1.1).1);have lK:(ab1.1+ab1.2) % q = (ab2.1+ab1.2) % q:=by rw[h1.2,← h2.2,dd]
   have Cm:ab1.1 = ab2.1:=by
    have oi:ab1.1 % q = ab2.1 % q:=Nat.ModEq.add_right_cancel' ab1.2 (show (ab1.1+ab1.2) ≡ (ab2.1+ab1.2) [MOD q] from lK);rwa[bS Sm,bS Te]at oi
   exact Prod.ext Cm dd
  calc
   ∑ ab ∈ S,cX h ((ab.2:O)/(q:O))
    = ∑ a ∈ S.image Prod.snd,cX h ((a:O)/(q:O)):=(aJ (f:=fun a:ℕ=>cX h ((a:O)/(q:O))) eE).symm
   _ ≤ ∑ a ∈ Ico 1 q,cX h ((a:O)/(q:O)):=ac (fun a ha=>by
     obtain⟨ab,go,rfl⟩:=av.mp ha;exact dB hq (ax.mp (aa.mp go).1).2)
     (fun _ _ _=>dc _ _)
 have _:=hb;calc
  ‖d8 h q b‖
   ≤ ∑ ab ∈ S,‖de h ((ab.1:O)/(q:O))*de h ((ab.2:O)/(q:O))‖:=norm_sum_le _ _
  _ ≤ ∑ ab ∈ S,cX h ((b:O)/(q:O))*(cX h ((ab.1:O)/(q:O))+cX h ((ab.2:O)/(q:O))):=ae gg
  _ = cX h ((b:O)/(q:O))*((∑ ab ∈ S,cX h ((ab.1:O)/(q:O)))+(∑ ab ∈ S,cX h ((ab.2:O)/(q:O)))):=by rw[← aA,aD]
  _ ≤ cX h ((b:O)/(q:O))*(2*((q:O)*(4+2*bh (h:O)))):=by
   refine b3 ?_ (dc _ _)
   have hF:=mM hq hh;linarith only[Pv,Ps,hF]
  _ = 2*(q:O)*(4+2*bh (h:O))*cX h ((b:O)/(q:O)):=by ring
private lemma u6 (Q h r:ℕ) :
 gH Q h r = ∑ p ∈ bA (fun _:Fin r=>cJ Q),∑ b ∈ (bA (fun j:Fin r=>range (p j))).filter
    (fun b=>cH (∑ j:Fin r,(b j:O)/(p j:O)) = 0),
    ∏ j:Fin r,((1/((p j).totient:O)^2:O):ℂ)*d8 h (p j) (b j):=by
 unfold gH;refine ad rfl fun p hp=>?_
 have iU:∀ j:Fin r,0 < p j:=fun j=>by
  have:=(aa.mp (bB.mp hp j)).2;omega
 unfold fg;let e:=gw r;let kX (a:Fin (2*r) → ℕ) (j:Fin r):ℕ:=(a (e (j,0))+a (e (j,1))) % p j;have qq:∀ a:Fin (2*r) → ℕ,cH (∑ i:Fin (2*r),(a i:O)/(hA p i:O)) = cH (∑ j:Fin r,(kX a j:O)/(p j:O)):=by
  intro a;have it:∑ i:Fin (2*r),(a i:O)/(hA p i:O) = (∑ j:Fin r,(kX a j:O)/(p j:O))+(((∑ j:Fin r,(a (e (j,0))+a (e (j,1)))/p j:ℕ):ℤ):O):=by
   rw[← Equiv.sum_comp e (fun i=>(a i:O)/(hA p i:O)),Fintype.sum_prod_type]
   rw[b0,Nat.cast_sum,← aD];refine ad rfl fun j _=>?_
   have h0:hA p (e (j,0)) = p j:=by simp[hA,e]
   have h1:hA p (e (j,1)) = p j:=by simp[hA,e]
   have lB:(p j:O) ≠ 0:=by exact_mod_cast (iU j).ne'
   have ij:p j*((a (e (j,0))+a (e (j,1)))/p j)+kX a j = a (e (j,0))+a (e (j,1)):=Nat.div_add_mod _ _;set dv:=(a (e (j,0))+a (e (j,1)))/p j;have tH:(p j:O)*(dv:O)+(kX a j:O) = (a (e (j,0)):O)+(a (e (j,1)):O):=by exact_mod_cast ij
   rw[Fin.sum_univ_two,h0,h1];field_simp[lB];linarith only[tH]
  rw[it,eF]
 rw[← aC
  (g:=kX)
  (t:=(bA (fun j:Fin r=>range (p j))).filter
   (fun b=>cH (∑ j:Fin r,(b j:O)/(p j:O)) = 0))
  (fun a ha=>by
   simp only[aa,bB]at ha ⊢;exact ⟨fun j=>am.mpr (Nat.mod_lt _ (iU j)),by rw[← qq a];exact ha.2⟩)]
 refine ad rfl fun b hb=>?_
 have rI :
  ∏ j:Fin r,((1/((p j).totient:O)^2:O):ℂ)*d8 h (p j) (b j) =
  ∑ ab ∈ bA (fun j:Fin r=>
   (cN (p j) ×ˢ cN (p j)).filter (fun xy=>(xy.1+xy.2) % p j = b j)),
   ∏ j:Fin r,((1/((p j).totient:O)^2:O):ℂ)*(de h ((ab j).1/(p j:O))*de h ((ab j).2/(p j:O))):=by
  unfold d8;simp_rw [aA];rw[Finset.prod_univ_sum]
 rw[rI];refine Finset.sum_nbij (fun a j=>(a (e (j,0)),a (e (j,1)))) ?_ ?_ ?_ ?_
 · intro a ha
   simp only[aa,bB,ax]at ha ⊢;intro j;have h0:hA p (e (j,0)) = p j:=by simp[hA,e]
   have h1:hA p (e (j,1)) = p j:=by simp[hA,e]
   refine ⟨⟨?_,?_⟩,ch ha.2 j⟩
   · simpa[h0]using ha.1.1 (e (j,0))
   · simpa[h1]using ha.1.1 (e (j,1))
 · intro a1 _ a2 _ dd
   funext i
   have hi:i = e (e.symm i):=(e.apply_symm_apply i).symm;rw[hi];cases ht:(e.symm i).2 using Fin.cases with
   | zero=>
     have:e (e.symm i) = e ((e.symm i).1,0):=by congr 1;exact Prod.ext rfl ht
     rw[this];exact cg Prod.fst (ch dd (e.symm i).1)
   | succ t=>
     have q7:t = 0:=Subsingleton.elim t 0;subst q7;change (e.symm i).2 = 1 at ht;have:e (e.symm i) = e ((e.symm i).1,1):=by congr 1;exact Prod.ext rfl ht
     rw[this];exact cg Prod.snd (ch dd (e.symm i).1)
 · intro ab go
   simp only[bf,bB,aa,ax]at go;let a (i:Fin (2*r)):ℕ:=if (e.symm i).2 = 0 then (ab (e.symm i).1).1 else (ab (e.symm i).1).2;refine ⟨a,?_,?_⟩
   · simp only[bf,aa,bB]
     have eX:kX a = b:=by
      funext j
      dsimp only[kX,a];simp only[e.symm_apply_apply,↓reduceIte,Fin.one_eq_zero_iff];exact (go j).2
     refine ⟨⟨fun i=>?_,?_⟩,eX⟩
     · dsimp only[a,hA]
       cases ht:(e.symm i).2 using Fin.cases with
       | zero=>
         simp only[↓reduceIte];exact (go (e.symm i).1).1.1
       | succ t=>
         have q7:t = 0:=Subsingleton.elim t 0;subst q7;simp only[Fin.succ_ne_zero,↓reduceIte];exact (go (e.symm i).1).1.2
     · rw[qq a,eX]
       exact (aa.mp hb).2
   · funext j
     apply Prod.ext <;> dsimp only[a] <;> simp[e.symm_apply_apply]
 · intro a _
   rw[← Equiv.prod_comp e (fun i=>((eu (hA p i)/((hA p i).totient:O):O):ℂ)*de h ((a i:O)/(hA p i:O))),Fintype.prod_prod_type]
   refine ah rfl fun j _=>?_
   have h0:hA p (e (j,0)) = p j:=by simp[hA,e]
   have h1:hA p (e (j,1)) = p j:=by simp[hA,e]
   rw[Fin.prod_univ_two,h0,h1];have Ip:eu (p j)^2 = 1:=by
     have:=mV (p j);have:=cg (fun x:O=>x^2) this
     simpa[sq_abs]using this
   have hc:((eu (p j)/((p j).totient:O):O):ℂ)*((eu (p j)/((p j).totient:O):O):ℂ) = ((1/((p j).totient:O)^2:O):ℂ):=by
     rw[← Complex.ofReal_mul];congr 1;have:(eu (p j)/((p j).totient:O))*(eu (p j)/((p j).totient:O)) = eu (p j)^2/((p j).totient:O)^2:=by ring
     rw[this,Ip]
   linear_combination (de h ((a (e (j,0)):O)/(p j:O))*de h ((a (e (j,1)):O)/(p j:O)))*hc
private def cO {c4:ℕ} (p:Fin c4 → ℕ) (i:Fin c4):ℕ:=∏ pr ∈ (p i).primeFactors.filter (fun pr=>∀ j:Fin c4,j ≠ i → ¬ pr ∣ p j),pr
private def cP {c4:ℕ} (p:Fin c4 → ℕ) (i:Fin c4):ℕ:=p i/cO p i
private lemma f7 {c4:ℕ} {Q:ℕ} (hQ:Squarefree Q) {p:Fin c4 → ℕ}
 (hp:∀ i:Fin c4,p i ∈ cJ Q) (i:Fin c4) :
 cO p i ∣ p i:=by
 have sa:Squarefree (p i):=(db hQ (hp i)).2.2;calc
  cO p i ∣ ∏ pr ∈ (p i).primeFactors,pr:=Finset.prod_dvd_prod_of_subset _ _ _ (ak _ _)
  _ = p i:=bH sa
private lemma c6 {c4:ℕ} {Q:ℕ} (hQ:Squarefree Q) {p:Fin c4 → ℕ}
 (hp:∀ i:Fin c4,p i ∈ cJ Q) (i:Fin c4) :
 cP p i*cO p i = p i:=
 Nat.div_mul_cancel (f7 hQ hp i)
private lemma k5 {c4:ℕ} {Q:ℕ} (hQ:Squarefree Q) {p:Fin c4 → ℕ}
 (hp:∀ i:Fin c4,p i ∈ cJ Q) (i:Fin c4) :
 1 ≤ cP p i:=by
 have en:=c6 hQ hp i;have h2:=(db hQ (hp i)).2.1;by_contra h0;push Not at h0;have Mn:cP p i = 0:=by omega
 rw[Mn,zero_mul]at en;omega
private lemma gJ {c4:ℕ} {Q:ℕ} (hQ:Squarefree Q) {p:Fin c4 → ℕ}
 (hp:∀ i:Fin c4,p i ∈ cJ Q) (i:Fin c4) :
 1 ≤ cO p i:=by
 have en:=c6 hQ hp i;have h2:=(db hQ (hp i)).2.1;by_contra h0;push Not at h0;have Mn:cO p i = 0:=by omega
 rw[Mn,mul_zero]at en;omega
private lemma fL {c4:ℕ} {Q:ℕ} (hQ:Squarefree Q) {p:Fin c4 → ℕ}
 (hp:∀ i:Fin c4,p i ∈ cJ Q) (i:Fin c4) :
 bC (cP p i) (cO p i):=by
 have sa:Squarefree (p i):=(db hQ (hp i)).2.2;have en:=c6 hQ hp i;refine Nat.coprime_iff_gcd_eq_one.mpr ?_;have dU:bM (cP p i) (cO p i)*bM (cP p i) (cO p i) ∣ p i:=by
  rw[← en];exact mul_dvd_mul (bJ _ _) (bI _ _)
 exact Nat.isUnit_iff.mp (sa _ dU)
private lemma f0 {c4:ℕ} {p:Fin c4 → ℕ} {i j:Fin c4} (wG:j ≠ i) :
 bC (cO p i) (p j):=by
 unfold cO;refine Nat.coprime_prod_left_iff.mpr fun pr jz=>?_
 have gS:=aa.mp jz;have zJ:pr.Prime:=bF gS.1;exact zJ.coprime_iff_not_dvd.mpr (gS.2 j wG)
private lemma e2 {c4:ℕ} {Q:ℕ} (hQ:Squarefree Q)
 {p:Fin c4 → ℕ} (hp:∀ i:Fin c4,p i ∈ cJ Q)
 {b:Fin c4 → ℕ} (hb:cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0)
 (i:Fin c4):cO p i ∣ b i:=by
 obtain⟨z,hz⟩:=(gi _).mp hb;have lB:∀ j:Fin c4,(p j:O) ≠ 0:=fun j=>by
  have:=(db hQ (hp j)).2.1;exact_mod_cast (show p j ≠ 0 by omega)
 have ob:∑ j:Fin c4,(b j:O)*(∏ k ∈ univ.erase j,(p k:O)) = (z:O)*(∏ k:Fin c4,(p k:O)):=by
  have:=cg (fun x:O=>x * ∏ k:Fin c4,(p k:O)) hz
  rw[aB]at this;convert this using 1;refine ad rfl fun j _=>?_
  rw[← aR univ (fun k=>(p k:O)) (al j)]
  field_simp[lB j]
 have vX:∑ j:Fin c4,(b j:ℤ)*(∏ k ∈ univ.erase j,(p k:ℤ)) = z*(∏ k:Fin c4,(p k:ℤ)):=by exact_mod_cast ob
 have Pr:(b i:ℤ)*(∏ k ∈ univ.erase i,(p k:ℤ)) = z*(∏ k:Fin c4,(p k:ℤ)) -
  ∑ j ∈ univ.erase i,(b j:ℤ)*(∏ k ∈ univ.erase j,(p k:ℤ)):=by
  rw[← aS univ
   (fun j=>(b j:ℤ)*(∏ k ∈ univ.erase j,(p k:ℤ))) (al i)]at vX
  linarith only[vX]
 have qo:((cO p i:ℕ):ℤ) ∣ ((p i:ℕ):ℤ):=Int.natCast_dvd_natCast.mpr (f7 hQ hp i);have qE:((cO p i:ℕ):ℤ) ∣
  z*(∏ k:Fin c4,(p k:ℤ)) -
  ∑ j ∈ univ.erase i,(b j:ℤ)*(∏ k ∈ univ.erase j,(p k:ℤ)):=by
  refine dvd_sub ?_ ?_
  · exact cl (b6 qo
     (a8 (fun k=>(p k:ℤ)) (al i))) _
  · refine Finset.dvd_sum fun j hj=>?_
    have zP:i ∈ univ.erase j:=ap.mpr ⟨(ap.mp hj).1.symm,al i⟩;exact cl (b6 qo
     (a8 (fun k=>(p k:ℤ)) zP)) _
 rw[← Pr]at qE;have u4:cO p i ∣ b i * ∏ k ∈ univ.erase i,p k:=by exact_mod_cast qE
 have dm:bC (cO p i) (∏ k ∈ univ.erase i,p k):=Nat.coprime_prod_right_iff.mpr fun j hj=>f0 (ap.mp hj).1
 exact dm.dvd_of_dvd_mul_right u4
private lemma o7 {c4:ℕ} {Q:ℕ} (hQ:Squarefree Q)
 {p:Fin c4 → ℕ} (hp:∀ i:Fin c4,p i ∈ cJ Q)
 {pr:ℕ} (jz:pr.Prime) (dU:pr ∣ univ.lcm (cP p)) :
 ∃ i j:Fin c4,i ≠ j ∧ pr ∣ cP p i ∧ pr ∣ cP p j:=by
 have og:univ.lcm (cP p) ∣ ∏ i:Fin c4,cP p i:=az fun i _=>a8 _ (al i)
 have mu:pr ∣ ∏ i:Fin c4,cP p i:=b6 dU og;obtain⟨i,_,hi⟩:=(jz.prime.dvd_finsetProd_iff (cP p)).mp mu;have zl:pr ∣ p i:=by
  rw[← c6 hQ hp i];exact ck hi _
 have Bb:¬ pr ∣ cO p i:=by
  intro hu;have dm:=fL hQ hp i;exact jz.not_dvd_one (dm.gcd_eq_one ▸ bY hi hu)
 have xg:pr ∈ (p i).primeFactors:=bL.mpr ⟨jz,zl,by
   have:=(db hQ (hp i)).2.1;omega⟩
 have qb:¬ ∀ j:Fin c4,j ≠ i → ¬ pr ∣ p j:=by
  intro hall;exact Bb (a8 _ (aa.mpr ⟨xg,hall⟩))
 push Not at qb
 obtain⟨j,wG,yC⟩:=qb;have xH:¬ pr ∣ cO p j:=by
  intro Li;have dm:=f0 (p:=p) (i:=j) (j:=i) wG.symm;exact jz.not_dvd_one (dm.gcd_eq_one ▸ bY Li zl)
 have G2:pr ∣ cP p j:=by
  rw[← c6 hQ hp j]at yC;exact (jz.dvd_mul.mp yC).resolve_right xH
 exact ⟨i,j,wG.symm,hi,G2⟩
private lemma kw {c4 Q h:ℕ} (Mm:2 ≤ c4)
 (hQ:Squarefree Q) (hI:1 ≤ Q) (hh:1 ≤ h) :
 ∑ p ∈ bA (fun _:Fin c4=>cJ Q),(∏ i:Fin c4,(p i:O)/((p i).totient:O)^2) * ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
   (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
   ∏ i:Fin c4,cX h ((b i:O)/(p i:O)) ≤
  (8*(h:O))^((c4:O)/2)*(cI Q)^(3*c4+3^c4):=by
 set P:=bA (fun _:Fin c4=>cJ Q)
 set kJ:=P.filter (fun p=>∀ i:Fin c4,1 < cP p i)
 have sS:∀ p ∈ P,¬ (∀ i:Fin c4,1 < cP p i) → ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
   (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
   ∏ i:Fin c4,cX h ((b i:O)/(p i:O)) = 0:=by
  intro p hp mI;push Not at mI;obtain⟨i,hi⟩:=mI;have dR:∀ j:Fin c4,p j ∈ cJ Q:=bB.mp hp;have Em:cP p i = 1:=by
   have:=k5 hQ dR i;omega
  have uh:cO p i = p i:=by
   have:=c6 hQ dR i;rwa[Em,cc]at this
  refine aI fun b hb=>?_
  have wg:=aa.mp hb;have dU:=e2 hQ dR wg.2 i;rw[uh]at dU;have tB:=ao.mp (bB.mp wg.1 i);have eD:=bU tB.1 dU;omega
 have s9 :
  ∑ p ∈ P,(∏ i:Fin c4,(p i:O)/((p i).totient:O)^2) * ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
    (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
    ∏ i:Fin c4,cX h ((b i:O)/(p i:O)) =
  ∑ p ∈ kJ,(∏ i:Fin c4,(p i:O)/((p i).totient:O)^2) * ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
    (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
    ∏ i:Fin c4,cX h ((b i:O)/(p i:O)):=by
  rw[← Finset.sum_filter_add_sum_filter_not P (fun p=>∀ i:Fin c4,1 < cP p i)]
  have h0:∑ p ∈ P.filter (fun p=>¬ ∀ i:Fin c4,1 < cP p i),(∏ i:Fin c4,(p i:O)/((p i).totient:O)^2) * ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
    (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
    ∏ i:Fin c4,cX h ((b i:O)/(p i:O)) = 0:=
   aI fun p hp=>by
    rw[sS p (aa.mp hp).1 (aa.mp hp).2,mul_zero]
  rw[h0,add_zero]
 rw[s9];have nV:∀ p ∈ kJ,(∏ i:Fin c4,(p i:O)/((p i).totient:O)^2) * ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
    (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
    ∏ i:Fin c4,cX h ((b i:O)/(p i:O)) ≤
  (cI Q)^c4*(8*(h:O))^((c4:O)/2)*((1/((univ.lcm (cP p):ℕ):O)) * ∏ i:Fin c4,((cP p i:O)/((cP p i).totient:O)))*(∏ i:Fin c4,((cO p i:O)/((cO p i).totient:O)^2)):=by
  intro p hp;have dR:∀ i:Fin c4,p i ∈ cJ Q:=bB.mp (aa.mp hp).1;have pc:∀ i:Fin c4,1 < cP p i:=(aa.mp hp).2;let G (i:Fin c4) (c:ℕ):O:=if 1 ≤ c then cX h ((c:O)/(cP p i:O)) else 0;have lE:∀ i c,0 ≤ G i c:=fun i c=>by
   dsimp only[G];split_ifs
   · exact dc _ _
   · exact le_rfl
  have Da :
   ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
    (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
    ∏ i:Fin c4,cX h ((b i:O)/(p i:O)) ≤
   ∑ c ∈ (bA (fun i:Fin c4=>range (cP p i))).filter
    (fun c=>cH (0 + ∑ i:Fin c4,(c i:O)/(cP p i:O)) = 0),
    ∏ i:Fin c4,G i (c i):=by
   refine le_of_eq_of_le ?_ (ac (ak
    (fun c:Fin c4 → ℕ=>∀ i:Fin c4,1 ≤ c i) _)
    (fun _ _ _=>ag fun i _=>lE i _))
   have eG:∀ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
    (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
    ∀ i:Fin c4,(b i/cO p i:ℕ)*cO p i = b i:=
    fun b hb i=>Nat.div_mul_cancel (e2 hQ dR (aa.mp hb).2 i)
   have pF:∀ (c:ℕ) (i:Fin c4),((c*cO p i:ℕ):O)/(p i:O) = (c:O)/(cP p i:O):=fun c i=>by
    have en:(p i:O) = (cP p i:O)*(cO p i:O):=by exact_mod_cast (c6 hQ dR i).symm
    have Pe:(cO p i:O) ≠ 0:=by
     exact_mod_cast (show cO p i ≠ 0 by have:=gJ hQ dR i;omega)
    rw[en,bO];field_simp[Pe]
   refine Finset.sum_nbij (fun b i=>b i/cO p i) ?_ ?_ ?_ ?_
   · intro b hb
     simp only[aa,bB,zero_add]at hb ⊢;have tB:∀ i,b i = (b i/cO p i)*cO p i:=fun i=>(eG b (aa.mpr ⟨bB.mpr hb.1,hb.2⟩) i).symm
     refine ⟨⟨fun i=>am.mpr ?_,?_⟩,fun i=>?_⟩
     · have en:=c6 hQ dR i
       have gA:=(ao.mp (hb.1 i)).2;rw[tB i,← en]at gA;exact Nat.lt_of_mul_lt_mul_right gA
     · have dL:∑ i:Fin c4,((b i/cO p i:ℕ):O)/(cP p i:O) = ∑ i:Fin c4,(b i:O)/(p i:O):=by
        refine ad rfl fun i _=>?_
        rw[← pF,← tB i]
       rw[dL];exact hb.2
     · have h1:=(ao.mp (hb.1 i)).1
       by_contra h0
       have q9:b i/cO p i = 0:=Nat.eq_zero_of_not_pos (fun hp=>h0 hp)
       have Po:=tB i;rw[q9,zero_mul]at Po;omega
   · intro b1 oE b2 w0 dd
     funext i
     have hq:b1 i/cO p i = b2 i/cO p i:=ch dd i;rw[← eG b1 oE i,← eG b2 w0 i,hq]
   · intro c hc
     simp only[bf,aa,bB,zero_add]at hc;refine ⟨fun i=>c i*cO p i,?_,?_⟩
     · simp only[bf,aa,bB]
       refine ⟨fun i=>ao.mpr ⟨?_,?_⟩,?_⟩
       · exact Nat.mul_pos (hc.2 i) (gJ hQ dR i)
       · rw[← c6 hQ dR i]
         exact Nat.mul_lt_mul_of_pos_right (am.mp (hc.1.1 i)) (gJ hQ dR i)
       · have dL:∑ i:Fin c4,((c i*cO p i:ℕ):O)/(p i:O) = ∑ i:Fin c4,(c i:O)/(cP p i:O):=ad rfl fun i _=>pF (c i) i
         rw[dL];exact hc.1.2
     · funext i
       exact Nat.mul_div_cancel _ (gJ hQ dR i)
   · intro b hb
     refine ah rfl fun i _=>?_
     have tB:b i = (b i/cO p i)*cO p i:=(eG b hb i).symm;have fD:1 ≤ b i/cO p i:=by
      have h1:=(ao.mp (bB.mp (aa.mp hb).1 i)).1;by_contra h0;have q9:b i/cO p i = 0:=Nat.eq_zero_of_not_pos (fun hp=>h0 hp)
      rw[q9,zero_mul]at tB;omega
     dsimp only[G];rw[cx fD,← pF,← tB]
  have un:=dN Mm (cP p)
   (fun i=>⟨(db hQ (dR i)).2.2.squarefree_of_dvd
    (dvd_of_mul_right_eq _ (c6 hQ dR i)),k5 hQ dR i⟩)
   (fun pr jz dU=>o7 hQ dR jz dU)
   0 G lE
  have uY:∏ i:Fin c4,bg ((cP p i:O) * ∑ c ∈ range (cP p i),G i c^2) ≤ (8*(h:O))^((c4:O)/2) * ∏ i:Fin c4,(cP p i:O):=by
   have iK:∀ i:Fin c4,bg ((cP p i:O) * ∑ c ∈ range (cP p i),G i c^2) ≤ bg (8*(h:O))*(cP p i:O):=by
    intro i;have ra:∑ c ∈ range (cP p i),G i c^2 = ∑ c ∈ Ico 1 (cP p i),cX h ((c:O)/(cP p i:O))^2:=by
     have gF:range (cP p i) = insert 0 (Ico 1 (cP p i)):=by
      ext c
      simp only[am,ar,ao];have:=k5 hQ dR i;omega
     rw[gF,aL (by simp)];have Sb:G i 0^2 = 0:=by simp[G]
     rw[Sb,zero_add];refine ad rfl fun c hc=>?_
     simp[G,(ao.mp hc).1]
    rw[ra];have z2:∑ c ∈ Ico 1 (cP p i),cX h ((c:O)/(cP p i:O))^2 ≤ 8*(cP p i:O)*(h:O):=cd (dT (by have:=pc i;omega) hh)
       (b3 (cs _ _) (by positivity))
    calc
     bg ((cP p i:O) * ∑ c ∈ Ico 1 (cP p i),cX h ((c:O)/(cP p i:O))^2)
      ≤ bg ((cP p i:O)*(8*(cP p i:O)*(h:O))):=bu (b3 z2 (bG _))
     _ = bg ((8*(h:O))*(cP p i:O)^2):=by ring_nf
     _ = bg (8*(h:O))*(cP p i:O):=by rw[bv (by positivity),bw (bG _)]
   calc
    ∏ i:Fin c4,bg ((cP p i:O) * ∑ c ∈ range (cP p i),G i c^2)
     ≤ ∏ i:Fin c4,(bg (8*(h:O))*(cP p i:O)):=aQ (fun _ _=>bz _) fun i _=>iK i
    _ = (bg (8*(h:O)))^c4 * ∏ i:Fin c4,(cP p i:O):=by rw[a6,aP,Finset.card_univ,Fintype.card_fin]
    _ = (8*(h:O))^((c4:O)/2) * ∏ i:Fin c4,(cP p i:O):=by
     congr 1
     rw[Real.sqrt_eq_rpow,← bn ((8*(h:O))^((1:O)/2)) c4,← bk (by positivity)];congr 1;ring
  have G1 :
   (∏ i:Fin c4,(p i:O)/((p i).totient:O)^2)*(∏ i:Fin c4,(cP p i:O)) ≤
   (cI Q)^c4*(∏ i:Fin c4,(cP p i:O)/((cP p i).totient:O))*(∏ i:Fin c4,(cO p i:O)/((cO p i).totient:O)^2):=by
   rw[← a6];have n6:(cI Q)^c4 = ∏ _i:Fin c4,cI Q:=by rw[aP,Finset.card_univ,Fintype.card_fin]
   rw[n6];rw[show (∏ _i:Fin c4,cI Q)*(∏ i:Fin c4,(cP p i:O)/((cP p i).totient:O))*(∏ i:Fin c4,(cO p i:O)/((cO p i).totient:O)^2) = ∏ i:Fin c4,cI Q*((cP p i:O)/((cP p i).totient:O))*((cO p i:O)/((cO p i).totient:O)^2) from by
    rw[← a6,← a6]]
   refine aQ (fun _ _=>by positivity) fun i _=>?_
   have en:(p i:O) = (cP p i:O)*(cO p i:O):=by exact_mod_cast (c6 hQ dR i).symm
   have iZ:((p i).totient:O) = ((cP p i).totient:O)*((cO p i).totient:O):=by
     have:=bV (fL hQ dR i);rw[c6 hQ dR i]at this;exact_mod_cast this
   have D2:cP p i ∣ Q:=b6 (dvd_of_mul_right_eq _ (c6 hQ dR i))
       (db hQ (dR i)).1
   have Db:(cP p i:O)/((cP p i).totient:O) ≤ cI Q:=kf hQ D2;have Du:(p i:O)/((p i).totient:O)^2*(cP p i:O) = ((cP p i:O)/((cP p i).totient:O))*((cP p i:O)/((cP p i).totient:O))*((cO p i:O)/((cO p i).totient:O)^2):=by rw[en,iZ];ring
   rw[Du];have pV:0 ≤ ((cP p i:O)/((cP p i).totient:O))*((cO p i:O)/((cO p i).totient:O)^2):=by positivity
   calc
     ((cP p i:O)/((cP p i).totient:O))*((cP p i:O)/((cP p i).totient:O))*((cO p i:O)/((cO p i).totient:O)^2)
         = ((cP p i:O)/((cP p i).totient:O))*(((cP p i:O)/((cP p i).totient:O))*((cO p i:O)/((cO p i).totient:O)^2)):=by ring
     _ ≤ cI Q*(((cP p i:O)/((cP p i).totient:O))*((cO p i:O)/((cO p i).totient:O)^2)):=b4 Db pV
     _ = cI Q*((cP p i:O)/((cP p i).totient:O))*((cO p i:O)/((cO p i).totient:O)^2):=by ring
  calc
   (∏ i:Fin c4,(p i:O)/((p i).totient:O)^2) * ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
     (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
     ∏ i:Fin c4,cX h ((b i:O)/(p i:O))
    ≤ (∏ i:Fin c4,(p i:O)/((p i).totient:O)^2)*((1/((univ.lcm (cP p):ℕ):O))*((8*(h:O))^((c4:O)/2) * ∏ i:Fin c4,(cP p i:O))):=b3
      (cd Da (cd un (b3 uY (by positivity))))
      (ag fun _ _=>by positivity)
   _ = (8*(h:O))^((c4:O)/2)*(1/((univ.lcm (cP p):ℕ):O))*((∏ i:Fin c4,(p i:O)/((p i).totient:O)^2) * ∏ i:Fin c4,(cP p i:O)):=by ring
   _ ≤ (8*(h:O))^((c4:O)/2)*(1/((univ.lcm (cP p):ℕ):O))*((cI Q)^c4*(∏ i:Fin c4,(cP p i:O)/((cP p i).totient:O))*(∏ i:Fin c4,(cO p i:O)/((cO p i).totient:O)^2)):=b3 G1 (by positivity)
   _ = (cI Q)^c4*(8*(h:O))^((c4:O)/2)*((1/((univ.lcm (cP p):ℕ):O)) * ∏ i:Fin c4,(cP p i:O)/((cP p i).totient:O))*(∏ i:Fin c4,(cO p i:O)/((cO p i).totient:O)^2):=by ring
 let o5:=bA (fun _:Fin c4=>cJ Q) ×ˢ
  bA (fun _:Fin c4=>Q.divisors)
 let gU (rs:(Fin c4 → ℕ) × (Fin c4 → ℕ)):O:=((1/((univ.lcm rs.1:ℕ):O)) * ∏ i:Fin c4,(rs.1 i:O)/((rs.1 i).totient:O))*(∏ i:Fin c4,(rs.2 i:O)/((rs.2 i).totient:O)^2);have u8 :
  ∑ p ∈ kJ,gU (cP p,cO p) ≤ ∑ rs ∈ o5,gU rs:=by
  have eE:Set.InjOn (fun p:Fin c4 → ℕ=>(cP p,cO p))
   (kJ:Set (Fin c4 → ℕ)):=by
   intro p1 h1 p2 h2 dd;have Rw:=bB.mp (aa.mp h1).1;have Nh:=bB.mp (aa.mp h2).1;have hf:cP p1 = cP p2:=cg Prod.fst dd;have hs:cO p1 = cO p2:=cg Prod.snd dd;funext i;rw[← c6 hQ Rw i,← c6 hQ Nh i,hf,hs]
  have dr:kJ.image (fun p=>(cP p,cO p)) ⊆ o5:=by
   intro rs hrs;obtain⟨p,hp,rfl⟩:=av.mp hrs;have dR:=bB.mp (aa.mp hp).1;have pc:=(aa.mp hp).2;refine ax.mpr ⟨bB.mpr fun i=>?_,bB.mpr fun i=>?_⟩
   · simp only[cJ,aa,bD]
     refine ⟨⟨b6 (dvd_of_mul_right_eq _ (c6 hQ dR i))
      (db hQ (dR i)).1,hQ.ne_zero⟩,pc i⟩
   · exact bD.mpr ⟨b6 (f7 hQ dR i)
      (db hQ (dR i)).1,hQ.ne_zero⟩
  calc
   ∑ p ∈ kJ,gU (cP p,cO p)
    = ∑ rs ∈ kJ.image (fun p=>(cP p,cO p)),gU rs:=(aJ eE).symm
   _ ≤ ∑ rs ∈ o5,gU rs:=ac dr fun rs _ _=>by
     dsimp only[gU];positivity
 have rc:∑ rs ∈ o5,gU rs ≤ (cI Q)^(3^c4)*(cI Q)^(2*c4):=by
  rw[Finset.sum_product];have Ij:∑ rv ∈ bA (fun _:Fin c4=>cJ Q),∑ sv ∈ bA (fun _:Fin c4=>Q.divisors),gU (rv,sv) = (∑ rv ∈ bA (fun _:Fin c4=>cJ Q),(1/((univ.lcm rv:ℕ):O)) * ∏ i:Fin c4,(rv i:O)/((rv i).totient:O))*(∑ sv ∈ bA (fun _:Fin c4=>Q.divisors),∏ i:Fin c4,(sv i:O)/((sv i).totient:O)^2):=by
   rw[aB];refine ad rfl fun rv _=>?_
   rw[aA]
  rw[Ij];have Em:=dW hQ hI (by omega:1 ≤ c4);have Kv:∑ sv ∈ bA (fun _:Fin c4=>Q.divisors),∏ i:Fin c4,(sv i:O)/((sv i).totient:O)^2 ≤ (cI Q)^(2*c4):=by
    have gW:∑ sv ∈ bA (fun _:Fin c4=>Q.divisors),∏ i:Fin c4,(sv i:O)/((sv i).totient:O)^2 = (∑ s ∈ Q.divisors,(s:O)/(s.totient:O)^2)^c4:=by
      rw[← Finset.prod_univ_sum (f:=fun (_:Fin c4) (s:ℕ)=>(s:O)/(s.totient:O)^2),aP,Finset.card_univ,Fintype.card_fin]
    rw[gW];calc
      (∑ s ∈ Q.divisors,(s:O)/(s.totient:O)^2)^c4
          ≤ ((cI Q)^2)^c4:=pow_le_pow_left₀ (af fun _ _=>by positivity)
              (fP hQ) c4
      _ = (cI Q)^(2*c4):=by rw[← pow_mul]
  have iV:0 ≤ (cI Q)^(3^c4):=cF (cd b9 (gk hI)) _;exact cm Em Kv
    (af fun _ _=>ag fun _ _=>by positivity) iV
 have qg:0 ≤ (cI Q)^c4:=cF (cd b9 (gk hI)) _;calc
  ∑ p ∈ kJ,(∏ i:Fin c4,(p i:O)/((p i).totient:O)^2) * ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
    (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
    ∏ i:Fin c4,cX h ((b i:O)/(p i:O))
   ≤ ∑ p ∈ kJ,(cI Q)^c4*(8*(h:O))^((c4:O)/2)*gU (cP p,cO p):=by
    refine ae fun p hp=>?_
    simpa[gU,cv]using nV p hp
  _ = (cI Q)^c4*(8*(h:O))^((c4:O)/2) * ∑ p ∈ kJ,gU (cP p,cO p):=(aA _ _ _).symm
  _ ≤ (cI Q)^c4*(8*(h:O))^((c4:O)/2)*((cI Q)^(3^c4)*(cI Q)^(2*c4)):=b3 (cd u8 rc) (b7 qg (by positivity))
  _ = (8*(h:O))^((c4:O)/2)*(cI Q)^(3*c4+3^c4):=by
   have iH:(cI Q)^c4*((cI Q)^(3^c4)*(cI Q)^(2*c4)) = (cI Q)^(3*c4+3^c4):=by
    rw[← cC,← cC];congr 1;omega
   calc
    (cI Q)^c4*(8*(h:O))^((c4:O)/2)*((cI Q)^(3^c4)*(cI Q)^(2*c4))
     = (8*(h:O))^((c4:O)/2)*((cI Q)^c4*((cI Q)^(3^c4)*(cI Q)^(2*c4))):=by ring
    _ = (8*(h:O))^((c4:O)/2)*(cI Q)^(3*c4+3^c4):=by rw[iH]
private lemma iX (m r:ℕ) (hm:1 ≤ m) (hr:2 ≤ r) :
 ∃ C_off:O,0 < C_off ∧ ∀ h:ℕ,2 ≤ h →
  let Q:=primorial (h^(4*m+2));‖gH Q h r - (df Q h:ℂ)^r‖ ≤ C_off*(h:O)^((r:O) - 1/2):=by
 have uK:(0:O) < (r:O):=by positivity
 have ig:(0:O) < 4*(m:O)+2:=by positivity
 set L8:O:=(1/(8*(r:O)))/(4*(m:O)+2);set Bd:O:=1/(8*(r:O));set Mu:O:=(1/4)/(4*(m:O)+2);obtain⟨K_V,Kf,Am⟩:=iA (ε:=L8) (by positivity);obtain⟨C_log,Eo,v6⟩:=gX (ε:=Bd) (by positivity);obtain⟨K_Q,pB,rd⟩:=fK (M:=3*r+3^r) (ε:=Mu) (by positivity);set mB:O:=(max K_V 1)^r*(2*max C_log 1)^r*(8:O)^((r:O)/2)*K_Q;refine ⟨(2:O)^r*mB,by positivity,fun h hh=>?_⟩
 set Q:=primorial (h^(4*m+2));have hQ:Squarefree Q:=squarefree_primorial _;have hI:1 ≤ Q:=ej _;have vU:1 ≤ h^(4*m+2):=Nat.one_le_pow _ _ (by omega);have gz:1 ≤ h:=by omega
 have xQ:(1:O) ≤ (h:O):=by exact_mod_cast gz
 let kG (b:Fin r → ℕ):Finset (Fin r):=univ.filter (fun j=>b j ≠ 0)
 let f8 (T:Finset (Fin r)):ℂ:=∑ p ∈ bA (fun _:Fin r=>cJ Q),∑ b ∈ ((bA (fun j:Fin r=>range (p j))).filter
         (fun b=>cH (∑ j:Fin r,(b j:O)/(p j:O)) = 0)).filter
         (fun b=>kG b = T),
       ∏ j:Fin r,((1/((p j).totient:O)^2:O):ℂ)*d8 h (p j) (b j)
 have s7:gH Q h r = ∑ T ∈ (univ:Finset (Fin r)).powerset,f8 T:=by
   rw[u6];have v9 :
       ∑ p ∈ bA (fun _:Fin r=>cJ Q),∑ b ∈ (bA (fun j:Fin r=>range (p j))).filter
             (fun b=>cH (∑ j:Fin r,(b j:O)/(p j:O)) = 0),
           ∏ j:Fin r,((1/((p j).totient:O)^2:O):ℂ)*d8 h (p j) (b j) =
       ∑ p ∈ bA (fun _:Fin r=>cJ Q),∑ T ∈ (univ:Finset (Fin r)).powerset,∑ b ∈ ((bA (fun j:Fin r=>range (p j))).filter
               (fun b=>cH (∑ j:Fin r,(b j:O)/(p j:O)) = 0)).filter
               (fun b=>kG b = T),
             ∏ j:Fin r,((1/((p j).totient:O)^2:O):ℂ)*d8 h (p j) (b j):=
     ad rfl fun p _=>
       (aC
         (fun b _=>bb.mpr (subset_univ _)) _).symm
   rw[v9,aW]
 have Ag:f8 ∅ = (df Q h:ℂ)^r:=by
   dsimp only[f8];have gj:∀ p ∈ bA (fun _:Fin r=>cJ Q),∑ b ∈ ((bA (fun j:Fin r=>range (p j))).filter
           (fun b=>cH (∑ j:Fin r,(b j:O)/(p j:O)) = 0)).filter
           (fun b=>kG b = ∅),
         ∏ j:Fin r,((1/((p j).totient:O)^2:O):ℂ)*d8 h (p j) (b j) =
       ∏ j:Fin r,((1/((p j).totient:O)^2:O):ℂ)*d8 h (p j) 0:=by
     intro p hp;have L3:((bA (fun j:Fin r=>range (p j))).filter
           (fun b=>cH (∑ j:Fin r,(b j:O)/(p j:O)) = 0)).filter
           (fun b=>kG b = ∅) = {fun _=>0}:=by
       ext b
       simp only[aa,bB,am,au,kG,Finset.filter_eq_empty_iff,al,not_not,true_implies];constructor
       · rintro ⟨_,h0⟩;funext j;exact @h0 j
       · rintro rfl
         refine ⟨⟨fun j=>by
           have:=(db hQ (bB.mp hp j)).2.1;dsimp only;omega,
           (gi _).mpr ⟨0,by simp⟩⟩,fun _=>rfl⟩
     rw[L3,aM]
   rw[ad rfl gj,← Finset.prod_univ_sum (f:=fun (_:Fin r) (q:ℕ)=>
       ((1/(q.totient:O)^2:O):ℂ)*d8 h q 0),
     aP,Finset.card_univ,Fintype.card_fin]
   congr 1
   unfold df
   rw[Complex.ofReal_sum];refine ad rfl fun q hq=>?_
   rw[mA (db hQ hq).2.1,← Complex.ofReal_mul]
 have yu:gH Q h r - (df Q h:ℂ)^r = ∑ T ∈ ((univ:Finset (Fin r)).powerset).erase ∅,f8 T:=by
   rw[s7,← Ag];have gS:(∅:Finset (Fin r)) ∈ (univ:Finset (Fin r)).powerset:=by simp
   rw[← aS _ _ gS,add_sub_cancel_left]
 have va:∀ T:Finset (Fin r),T.card = 1 → f8 T = 0:=by
   intro T hT;obtain⟨j0,rfl⟩:=Finset.card_eq_one.mp hT;dsimp only[f8];refine aI fun p hp=>aI fun b hb=>?_
   have I5:=aa.mp hb;have F6:=aa.mp I5.1;have mH:∀ j:Fin r,b j ≠ 0 ↔ j = j0:=fun j=>by
     have:=Finset.ext_iff.mp I5.2 j;simpa[kG]using this
   have dL:∑ j:Fin r,(b j:O)/(p j:O) = (b j0:O)/(p j0:O):=by
     refine Finset.sum_eq_single j0 (fun j _ hj=>?_) (fun h=>absurd (al j0) h)
     have oN:b j = 0:=by
       by_contra ex
       exact hj ((mH j).mp ex)
     simp[oN]
   have xB:0 < b j0:=bK ((mH j0).mpr rfl);have Cx:b j0 < p j0:=am.mp (bB.mp F6.1 j0);have gc:=F6.2;rw[dL]at gc;exact absurd gc (iq xB Cx)
 have p8:∀ T:Finset (Fin r),2 ≤ T.card → ‖f8 T‖ ≤ mB*(h:O)^((r:O) - 1/2):=by
   intro T Ej;set c4:=T.card;have kl:c4 ≤ r:=by simpa[c4]using Finset.card_le_univ T
   let Tc:Finset (Fin r):=Tᶜ;let eT:Fin c4 ≃ T:=(Fintype.equivFinOfCardEq (by simp[c4]:Fintype.card T = c4)).symm
   let d0:(Fin c4 → ℕ) × (Tc → ℕ) ≃ (Fin r → ℕ):=
     {toFun:=fun ⟨f1,f2⟩ j=>
         if hj:j ∈ T then f1 (eT.symm ⟨j,hj⟩) else f2 ⟨j,by simp[Tc,hj]⟩
      invFun:=fun f=>(fun i=>f (eT i).1,fun j=>f j.1)
      left_inv:=fun ⟨f1,f2⟩=>by
        apply Prod.ext
        · funext i
          simp[(eT i).2]
        · funext j
          have:j.1 ∉ T:=Finset.mem_compl.mp j.2;simp[this]
      right_inv:=fun f=>by
        funext j
        dsimp only;split_ifs with hj
        · simp
        · rfl}
   have iK :
       f8 T = (df Q h:ℂ)^(r - c4) * ∑ p ∈ bA (fun _:Fin c4=>cJ Q),∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
               (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
             ∏ i:Fin c4,((1/((p i).totient:O)^2:O):ℂ)*d8 h (p i) (b i):=by
     dsimp only[f8];have qp:Fintype.card Tc = r - c4:=by
       rw[Fintype.card_coe];change Tᶜ.card = r - c4;rw[Finset.card_compl,Fintype.card_fin]
     have wT:(df Q h:ℂ)^(r - c4) = ∑ p2 ∈ bA (fun _:Tc=>cJ Q),∏ j:Tc,((1/((p2 j).totient:O)^2:O):ℂ)*d8 h (p2 j) 0:=by
       rw[← Finset.prod_univ_sum (f:=fun (_:Tc) (q:ℕ)=>
           ((1/(q.totient:O)^2:O):ℂ)*d8 h q 0),
         aP,Finset.card_univ,qp]
       congr 1
       unfold df
       rw[Complex.ofReal_sum];refine ad rfl fun q hq=>?_
       rw[mA (db hQ hq).2.1,← Complex.ofReal_mul]
     rw[wT,aB];rw[show (∑ p ∈ bA (fun _:Fin r=>cJ Q),_) = ∑ pp ∈ bA (fun _:Fin c4=>cJ Q) ×ˢ
             bA (fun _:Tc=>cJ Q),
           ∑ b ∈ ((bA (fun j:Fin r=>range (d0 pp j))).filter
               (fun b=>cH (∑ j:Fin r,(b j:O)/(d0 pp j:O)) = 0)).filter
               (fun b=>kG b = T),
             ∏ j:Fin r,((1/((d0 pp j).totient:O)^2:O):ℂ)*d8 h (d0 pp j) (b j) from by
       refine (Finset.sum_nbij (fun pp=>d0 pp) ?_ ?_ ?_ ?_).symm
       · intro pp ku
         simp only[ax,bB]at ku ⊢;intro j;change (if hj:j ∈ T then pp.1 (eT.symm ⟨j,hj⟩) else pp.2 ⟨j,_⟩) ∈ cJ Q;split_ifs
         · exact ku.1 _
         · exact ku.2 _
       · intro _ _ _ _ dd;exact d0.injective dd
       · intro p hp
         refine ⟨d0.symm p,?_,d0.apply_symm_apply p⟩
         simp only[bf,ax,bB]at hp ⊢;exact ⟨fun _=>hp _,fun _=>hp _⟩
       · intro _ _;rfl]
     rw[Finset.sum_product_right];refine ad rfl fun p2 fA=>?_
     rw[aA];refine ad rfl fun p1 gP=>?_
     rw[aA];let mj (b1:Fin c4 → ℕ):Fin r → ℕ:=d0 (b1,fun _=>0)
     refine (Finset.sum_nbij mj ?_ ?_ ?_ ?_).symm
     · intro b1 oE
       simp only[aa,bB,ao,am]at oE ⊢;have mH:kG (mj b1) = T:=by
         ext j
         simp only[kG,aa,al,true_and,mj,d0,Equiv.coe_fn_mk];split_ifs with hj
         · exact ⟨fun _=>hj,fun _=>by have:=(oE.1 (eT.symm ⟨j,hj⟩)).1;omega⟩
         · simp[hj]
       have dL:∑ j:Fin r,(mj b1 j:O)/(d0 (p1,p2) j:O) = ∑ i:Fin c4,(b1 i:O)/(p1 i:O):=by
         have h1:=aV (subset_univ T)
           (f:=fun j:Fin r=>(mj b1 j:O)/(d0 (p1,p2) j:O))
           (fun j _ hj=>by simp[mj,d0,hj])
         rw[← h1,← Finset.sum_attach T];refine Finset.sum_nbij (fun x=>eT.symm x) (fun _ _=>al _)
           (fun _ _ _ _ dd=>eT.symm.injective dd)
           (fun i _=>⟨eT i,al _,eT.symm_apply_apply i⟩)
           (fun x _=>by simp[mj,d0,x.2])
       refine ⟨⟨fun j=>?_,by rw[dL];exact oE.2⟩,mH⟩
       dsimp only[mj,d0,Equiv.coe_fn_mk];split_ifs with hj
       · exact (oE.1 (eT.symm ⟨j,hj⟩)).2
       · have:=(db hQ (bB.mp fA ⟨j,Finset.mem_compl.mpr hj⟩)).2.1
         omega
     · intro b1 _ b1' _ dd
       have:=d0.injective dd;exact cg Prod.fst this
     · intro b hb
       simp only[bf,aa,bB,am]at hb;have mH:∀ j:Fin r,b j ≠ 0 ↔ j ∈ T:=fun j=>by
         have:=Finset.ext_iff.mp hb.2 j;simpa[kG]using this
       refine ⟨fun i=>b (eT i).1,?_,?_⟩
       · simp only[bf,aa,bB,ao]
         have dL:∑ i:Fin c4,(b (eT i).1:O)/(p1 i:O) = ∑ j:Fin r,(b j:O)/(d0 (p1,p2) j:O):=by
           symm
           have h1:=aV (subset_univ T)
             (f:=fun j:Fin r=>(b j:O)/(d0 (p1,p2) j:O))
             (fun j _ hj=>by
               have oN:b j = 0:=by by_contra ex;exact hj ((mH j).mp ex)
               simp[oN])
           rw[← h1,← Finset.sum_attach T];refine Finset.sum_nbij (fun x=>eT.symm x) (fun _ _=>al _)
             (fun _ _ _ _ dd=>eT.symm.injective dd)
             (fun i _=>⟨eT i,al _,eT.symm_apply_apply i⟩)
             (fun x _=>by simp[d0,x.2])
         refine ⟨fun i=>⟨bK ((mH _).mpr (eT i).2),?_⟩,?_⟩
         · have:=hb.1.1 (eT i).1
           simpa[d0,(eT i).2]using this
         · rw[dL];exact hb.1.2
       · funext j
         dsimp only[mj,d0,Equiv.coe_fn_mk];split_ifs with hj
         · simp
         · symm;by_contra ex;exact hj ((mH j).mp ex)
     · intro b1 _
       rw[← Finset.prod_filter_mul_prod_filter_not univ (fun j:Fin r=>j ∈ T)]
       have M3:∏ j ∈ univ.filter (fun j:Fin r=>j ∈ T),((1/((d0 (p1,p2) j).totient:O)^2:O):ℂ)*d8 h (d0 (p1,p2) j) (mj b1 j) = ∏ i:Fin c4,((1/((p1 i).totient:O)^2:O):ℂ)*d8 h (p1 i) (b1 i):=by
         refine Finset.prod_nbij (fun j=>if hj:j ∈ T then eT.symm ⟨j,hj⟩ else eT.symm (eT ⟨0,by omega⟩))
           (fun _ _=>al _)
           (fun j1 Jx j2 Jq dd=>by
             have h1:j1 ∈ T:=(aa.mp Jx).2;have h2:j2 ∈ T:=(aa.mp Jq).2;simp only[h1,h2,↓reduceDIte]at dd;exact cg Subtype.val (eT.symm.injective dd))
           (fun i _=>⟨(eT i).1,aa.mpr ⟨al _,(eT i).2⟩,by simp[(eT i).2]⟩)
           (fun j hj=>by
             have R9:j ∈ T:=(aa.mp hj).2;simp[R9,mj,d0])
       have Im:∏ j ∈ univ.filter (fun j:Fin r=>j ∉ T),((1/((d0 (p1,p2) j).totient:O)^2:O):ℂ)*d8 h (d0 (p1,p2) j) (mj b1 j) = ∏ j:Tc,((1/((p2 j).totient:O)^2:O):ℂ)*d8 h (p2 j) 0:=by
         have zG:univ.filter (fun j:Fin r=>j ∉ T) = Tc:=by ext j;simp[Tc]
         rw[zG,← Finset.prod_coe_sort Tc];refine ah rfl fun j _=>?_
         have hj:j.1 ∉ T:=Finset.mem_compl.mp j.2;simp[mj,d0,hj]
       rw[M3,Im,cb]
   rw[iK,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,b8 (ik Q h)];have Co:(df Q h)^(r - c4) ≤ (max K_V 1)^r*(h:O)^((r - c4:O)+1/8):=by
     have h1:df Q h ≤ max K_V 1*(h:O)*(h:O)^(1/(8*(r:O))):=by
       have h0:=Am (h^(4*m+2)) h vU gz;rw[e7 h m (1/(8*(r:O)))]at h0;exact cd h0 (b4
         (b4 (ct _ _) (bG h)) (by positivity))
     calc
       (df Q h)^(r - c4)
           ≤ (max K_V 1*(h:O)*(h:O)^(1/(8*(r:O))))^(r - c4):=pow_le_pow_left₀ (ik Q h) h1 _
       _ = (max K_V 1)^(r - c4)*((h:O)^(r - c4)*((h:O)^(1/(8*(r:O))))^(r - c4)):=by rw[cB,cB,cv]
       _ ≤ (max K_V 1)^r*(h:O)^((r - c4:O)+1/8):=by
           have I2:(max K_V 1)^(r - c4) ≤ (max K_V 1)^r:=pow_le_pow_right₀ (cu _ _) (by omega);have lO:((h:O)^(1/(8*(r:O))))^(r - c4) ≤ (h:O)^((1:O)/8):=by
             rw[← bn ((h:O)^(1/(8*(r:O)))) (r - c4),← bk (bG h)];refine bs xQ ?_;have Rm:((r - c4:ℕ):O) ≤ (r:O):=by exact_mod_cast (by omega:r - c4 ≤ r)
             calc
               1/(8*(r:O))*((r - c4:ℕ):O)
                   ≤ 1/(8*(r:O))*(r:O):=b3 Rm (by positivity)
               _ = 1/8:=by field_simp[uK.ne']
           have Dp:(h:O)^(r - c4)*(h:O)^((1:O)/8) = (h:O)^((r - c4:O)+1/8):=by
             rw[← bn (h:O) (r - c4),← bj (by positivity),bQ kl]
           rw[← Dp];exact cm I2 (b3 lO (by positivity))
             (by positivity) (by positivity)
   have xl :
       ‖∑ p ∈ bA (fun _:Fin c4=>cJ Q),∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
             (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
           ∏ i:Fin c4,((1/((p i).totient:O)^2:O):ℂ)*d8 h (p i) (b i)‖ ≤
       (2*max C_log 1)^r*(8:O)^((r:O)/2)*K_Q*(h:O)^((c4:O)/2+1/8+1/4):=by
     have rK :
         ‖∑ p ∈ bA (fun _:Fin c4=>cJ Q),∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
               (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
             ∏ i:Fin c4,((1/((p i).totient:O)^2:O):ℂ)*d8 h (p i) (b i)‖ ≤
         (2*(4+2*bh (h:O)))^c4 * ∑ p ∈ bA (fun _:Fin c4=>cJ Q),(∏ i:Fin c4,(p i:O)/((p i).totient:O)^2) * ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
                 (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
               ∏ i:Fin c4,cX h ((b i:O)/(p i:O)):=by
       rw[aA];refine cd (norm_sum_le _ _) (ae fun p hp=>?_)
       rw[← cv,aA];refine cd (norm_sum_le _ _) (ae fun b hb=>?_)
       rw[norm_prod];calc
         ∏ i:Fin c4,‖((1/((p i).totient:O)^2:O):ℂ)*d8 h (p i) (b i)‖
             ≤ ∏ i:Fin c4,(2*(4+2*bh (h:O)))*((p i:O)/((p i).totient:O)^2)*cX h ((b i:O)/(p i:O)):=by
               refine aQ (fun _ _=>norm_nonneg _) fun i _=>?_
               rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,b8 (by positivity)];have hJ:=nT (db hQ (bB.mp hp i)).2.1
                 gz (bB.mp (aa.mp hb).1 i)
               calc
                 1/((p i).totient:O)^2 * ‖d8 h (p i) (b i)‖
                     ≤ 1/((p i).totient:O)^2*(2*(p i:O)*(4+2*bh (h:O))*cX h ((b i:O)/(p i:O))):=b3 hJ (by positivity)
                 _ = (2*(4+2*bh (h:O)))*((p i:O)/((p i).totient:O)^2)*cX h ((b i:O)/(p i:O)):=by ring
         _ = (2*(4+2*bh (h:O)))^c4*(∏ i:Fin c4,(p i:O)/((p i).totient:O)^2)*(∏ i:Fin c4,cX h ((b i:O)/(p i:O))):=by
             rw[a6,a6,aP,Finset.card_univ,Fintype.card_fin]
     have gj:=kw Ej hQ hI gz;have wr:(2*(4+2*bh (h:O)))^c4 ≤ (2*max C_log 1)^r*(h:O)^((1:O)/8):=by
       have h1:2*(4+2*bh (h:O)) ≤ (2*max C_log 1)*(h:O)^(1/(8*(r:O))):=by
         have h0:=v6 h gz;have:=b3
           (cd h0 (b4 (ct C_log 1) (by positivity)))
           (by norm_num:(0:O) ≤ 2)
         linarith only[this]
       have pV:0 ≤ 2*(4+2*bh (h:O)):=by have:=log_nonneg xQ;linarith only[this]
       calc
         (2*(4+2*bh (h:O)))^c4
             ≤ ((2*max C_log 1)*(h:O)^(1/(8*(r:O))))^c4:=pow_le_pow_left₀ pV h1 c4
         _ = (2*max C_log 1)^c4*((h:O)^(1/(8*(r:O))))^c4:=cB _ _ _
         _ ≤ (2*max C_log 1)^r*(h:O)^((1:O)/8):=by
             have sR:(2*max C_log 1)^c4 ≤ (2*max C_log 1)^r:=pow_le_pow_right₀ (by have:=cu C_log 1;linarith only[this]) kl;have xf:((h:O)^(1/(8*(r:O))))^c4 ≤ (h:O)^((1:O)/8):=by
               rw[← bn ((h:O)^(1/(8*(r:O)))) c4,← bk (bG h)];refine bs xQ ?_;have G3:(c4:O) ≤ (r:O):=by exact_mod_cast kl
               calc
                 1/(8*(r:O))*(c4:O)
                     ≤ 1/(8*(r:O))*(r:O):=b3 G3 (by positivity)
                 _ = 1/8:=by field_simp[uK.ne']
             exact cm sR xf (by positivity) (by positivity)
     have yi:(cI Q)^(3*c4+3^c4) ≤ K_Q*(h:O)^((1:O)/4):=by
       have wq:3*c4+3^c4 ≤ 3*r+3^r:=Nat.add_le_add (Nat.mul_le_mul_left 3 kl) (Nat.pow_le_pow_right (by norm_num) kl);calc
         (cI Q)^(3*c4+3^c4)
             ≤ (cI Q)^(3*r+3^r):=pow_le_pow_right₀ (gk hI) wq
         _ ≤ K_Q*(h:O)^((1:O)/4):=by
             have h0:=rd (h^(4*m+2)) vU;rwa[e7 h m (1/4)]at h0
     have Io:(8:O)^((c4:O)/2) ≤ (8:O)^((r:O)/2):=bs (by norm_num) (by
         have:(c4:O) ≤ (r:O):=by exact_mod_cast kl
         linarith only[this])
     have s6:(h:O)^((c4:O)/2)*(h:O)^((1:O)/8)*(h:O)^((1:O)/4) = (h:O)^((c4:O)/2+1/8+1/4):=by rw[← bj (by positivity),← bj (by positivity)]
     calc
       _ ≤ ((2*max C_log 1)^r*(h:O)^((1:O)/8))*(((8:O)^((r:O)/2)*(h:O)^((c4:O)/2))*(K_Q*(h:O)^((1:O)/4))):=by
           have pO:0 ≤ ∑ p ∈ bA (fun _:Fin c4=>cJ Q),(∏ i:Fin c4,(p i:O)/((p i).totient:O)^2) * ∑ b ∈ (bA (fun i:Fin c4=>Ico 1 (p i))).filter
                   (fun b=>cH (∑ i:Fin c4,(b i:O)/(p i:O)) = 0),
                 ∏ i:Fin c4,cX h ((b i:O)/(p i:O)):=
             af fun _ _=>b7 (ag fun _ _=>by positivity)
               (af fun _ _=>ag fun _ _=>dc _ _)
           refine cd rK (cm wr ?_ pO (by positivity))
           refine cd gj ?_
           rw[Real.mul_rpow (by norm_num) (bG h)];exact cm (b4 Io (by positivity)) yi
             (cF (cd b9 (gk hI)) _) (by positivity)
       _ = (2*max C_log 1)^r*(8:O)^((r:O)/2)*K_Q*((h:O)^((c4:O)/2)*(h:O)^((1:O)/8)*(h:O)^((1:O)/4)):=by ring
       _ = (2*max C_log 1)^r*(8:O)^((r:O)/2)*K_Q*(h:O)^((c4:O)/2+1/8+1/4):=by rw[s6]
   have rx:(h:O)^((r - c4:O)+1/8)*(h:O)^((c4:O)/2+1/8+1/4) ≤ (h:O)^((r:O) - 1/2):=by
     rw[← bj (by positivity)];refine bs xQ ?_;have Iu:(2:O) ≤ (c4:O):=by exact_mod_cast Ej
     linarith only[Iu]
   calc
     (df Q h)^(r - c4) * ‖_‖
         ≤ ((max K_V 1)^r*(h:O)^((r - c4:O)+1/8))*((2*max C_log 1)^r*(8:O)^((r:O)/2)*K_Q*(h:O)^((c4:O)/2+1/8+1/4)):=cm Co xl (norm_nonneg _) (by positivity)
     _ = mB*((h:O)^((r - c4:O)+1/8)*(h:O)^((c4:O)/2+1/8+1/4)):=by dsimp only[mB];ring
     _ ≤ mB*(h:O)^((r:O) - 1/2):=b3 rx (by positivity)
 dsimp only;rw[yu];calc
   ‖∑ T ∈ ((univ:Finset (Fin r)).powerset).erase ∅,f8 T‖
       ≤ ∑ T ∈ ((univ:Finset (Fin r)).powerset).erase ∅,‖f8 T‖:=norm_sum_le _ _
   _ ≤ ∑ _T ∈ ((univ:Finset (Fin r)).powerset).erase ∅,mB*(h:O)^((r:O) - 1/2):=by
       refine ae fun T hT=>?_
       have ex:T ≠ ∅:=(ap.mp hT).1;have fD:1 ≤ T.card:=Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr ex);by_cases h1:T.card = 1
       · rw[va T h1,norm_zero];positivity
       · exact p8 T (by omega)
   _ ≤ ((univ:Finset (Fin r)).powerset.card:O)*(mB*(h:O)^((r:O) - 1/2)):=by
       rw[aG,b5];refine b4 ?_ (by positivity);exact_mod_cast Finset.card_erase_le
   _ = (2:O)^r*mB*(h:O)^((r:O) - 1/2):=by
       rw[Finset.card_powerset,Finset.card_univ,Fintype.card_fin];push_cast;ring
lemma dE (m r:ℕ) (hm:1 ≤ m) (hr:1 ≤ r) (pU:r ≤ m) :
 ∃ xx δ_V:O,0 < xx ∧ 0 < δ_V ∧ δ_V ≤ 1/2 ∧ ∀ h:ℕ,2 ≤ h →
  |dQ (primorial (h^(4*m+2))) (2*r) h -
   cM r*(df (primorial (h^(4*m+2))) h)^r| ≤
   xx*(h:O)^((r:O) - δ_V):=by
 by_cases vt:r = 1
 · subst vt
   refine ⟨1,1/2,by norm_num,by norm_num,le_rfl,fun h _=>?_⟩
   have T1:cM 1 = 1:=by unfold cM;norm_num
   have hV:dQ (primorial (h^(4*m+2))) 2 h = df (primorial (h^(4*m+2))) h:=(eJ (squarefree_primorial _) (ej _)).2.2 rfl;rw[show 2*1 = 2 by rfl,hV,T1,cc,pow_one,sub_self,abs_zero]
   positivity
 · have Js:2 ≤ r:=by omega
   obtain⟨C_np,fh,Gd,l7,lF,Bf⟩:=js m r hm Js pU;obtain⟨C_off,tc,xZ⟩:=iX m r hm Js;set xx:O:=(1+cM r)*C_np+cM r*C_off;refine ⟨xx,fh,by have:=dP r;positivity,l7,lF,fun h hh=>?_⟩
   set Q:=primorial (h^(4*m+2));have hQ:Squarefree Q:=squarefree_primorial _;have hI:1 ≤ Q:=ej _;have Lc:(dQ Q (2*r) h:ℂ) = dA Q (2*r) h:=(eJ hQ hI).2.1 (by omega);have ly:|dQ Q (2*r) h - cM r*(df Q h)^r| = ‖dA Q (2*r) h - (cM r:ℂ)*(df Q h:ℂ)^r‖:=by
     rw[← Lc,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
   rw[ly];have h1:=cd (fE Q h r)
     (b3 (Bf h hh) (by have:=dP r;positivity))
   have h2:‖(cM r:ℂ)*gH Q h r - (cM r:ℂ)*(df Q h:ℂ)^r‖ ≤ cM r*C_off*(h:O)^((r:O) - fh):=by
     rw[← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dP r)];have iH:(h:O)^((r:O) - 1/2) ≤ (h:O)^((r:O) - fh):=bs (by exact_mod_cast (show 1 ≤ h by omega))
         (by linarith only[lF])
     calc
       cM r * ‖gH Q h r - (df Q h:ℂ)^r‖
           ≤ cM r*(C_off*(h:O)^((r:O) - 1/2)):=b3 (xZ h hh) (dP r).le
       _ ≤ cM r*(C_off*(h:O)^((r:O) - fh)):=b3
             (b3 iH tc.le) (dP r).le
       _ = cM r*C_off*(h:O)^((r:O) - fh):=by ring
   calc
     ‖dA Q (2*r) h - (cM r:ℂ)*(df Q h:ℂ)^r‖
         = ‖(dA Q (2*r) h - (cM r:ℂ)*gH Q h r)+((cM r:ℂ)*gH Q h r - (cM r:ℂ)*(df Q h:ℂ)^r)‖:=by congr 1;ring
     _ ≤ ‖dA Q (2*r) h - (cM r:ℂ)*gH Q h r‖ + ‖(cM r:ℂ)*gH Q h r - (cM r:ℂ)*(df Q h:ℂ)^r‖:=norm_add_le _ _
     _ ≤ (1+cM r)*(C_np*(h:O)^((r:O) - fh))+cM r*C_off*(h:O)^((r:O) - fh):=cp h1 h2
     _ = xx*(h:O)^((r:O) - fh):=by dsimp only[xx];ring
end jh
lemma dE (m r:ℕ) (hm:1 ≤ m) (hr:1 ≤ r) (pU:r ≤ m) :
 ∃ xx δ_V:O,0 < xx ∧ 0 < δ_V ∧ δ_V ≤ 1/2 ∧ ∀ h:ℕ,2 ≤ h →
  |dQ (primorial (h^(4*m+2))) (2*r) h -
   cM r*(df (primorial (h^(4*m+2))) h)^r| ≤
   xx*(h:O)^((r:O) - δ_V):=
 jh.dE m r hm hr pU
namespace kL
private abbrev fu:=ej
private lemma rO {Q h:ℕ} (hQ:Squarefree Q) (hI:1 ≤ Q):dQ Q 0 h = 1:=(eJ hQ hI).1 rfl
private lemma dP (m:ℕ):0 < cM m:=by
 unfold cM;positivity
private lemma fl (k r:ℕ):0 ≤ cL k r:=by
 unfold cL;positivity
private lemma mQ:cM 0 = 1:=by simp[cM]
private lemma kr (y:ℕ) :
 cI (primorial y) = ∏ p ∈ bW y,(1+1/((p:O) - 1)):=by
 rw[cT (squarefree_primorial y),primeFactors_primorial];refine ah rfl fun p hp=>?_
 have fA:2 ≤ p:=(Nat.mem_primesLE.mp hp).2.two_le;have gP:(p:O) - 1 ≠ 0:=by
  have:(2:O) ≤ (p:O):=by exact_mod_cast fA
  linarith only[this]
 field_simp[gP];ring
private lemma oe (M:ℕ) {ε:O} (lg:0 < ε) :
 ∃ K:O,0 < K ∧ ∀ h:ℕ,1 ≤ h → cI (primorial (h^M)) ≤ K*(h:O)^((M:O) * ε):=by
 obtain⟨K,hK,np⟩:=dp 1 (by norm_num) lg;refine ⟨K,hK,fun h hh=>?_⟩
 rw[kr];have hy:1 ≤ h^M:=Nat.one_le_pow M h hh;have h1:=np (h^M) hy;have iH:((h^M:ℕ):O) ^ ε = (h:O)^((M:O) * ε):=by rw[Nat.cast_pow,← bn (h:O) M,← bk (by positivity)]
 rwa[iH]at h1
private lemma lI (M:ℕ) {ε:O} (lg:0 < ε) :
 ∃ K:O,0 < K ∧ ∀ h:ℕ,1 ≤ h → dG (primorial (h^M)) h ≤ K*(h:O)^(1+(M:O) * ε):=by
 obtain⟨K,hK,np⟩:=dp 1 (by norm_num) lg;refine ⟨K,hK,fun h hh=>?_⟩
 have hy:1 ≤ h^M:=Nat.one_le_pow M h hh;have H8:(0:O) < (h:O):=by positivity
 calc dG (primorial (h^M)) h
     ≤ (h:O) * ∏ p ∈ bW (h^M),(1+1/((p:O) - 1)):=uI (h^M) h
   _ ≤ (h:O)*(K*((h^M:ℕ):O) ^ ε):=by
       gcongr
       exact np (h^M) hy
   _ = K*((h:O)^(1:O)*(h:O)^((M:O) * ε)):=by
       rw[Nat.cast_pow,← bn (h:O) M,← bk H8.le,Real.rpow_one];ring
   _ = K*(h:O)^(1+(M:O) * ε):=by rw[← bj H8]
private lemma oc (M:ℕ) {ε:O} (lg:0 < ε) :
 ∃ K:O,0 < K ∧ ∀ h:ℕ,1 ≤ h → df (primorial (h^M)) h ≤ K*(h:O)^(1+(M:O) * ε):=by
 obtain⟨K,hK,np⟩:=dp 2 (by norm_num) lg;refine ⟨K,hK,fun h hh=>?_⟩
 have hy:1 ≤ h^M:=Nat.one_le_pow M h hh;have H8:(0:O) < (h:O):=by positivity
 calc df (primorial (h^M)) h
     ≤ (h:O) * ∏ p ∈ bW (h^M),(1+2/((p:O) - 1)):=oC hh
   _ ≤ (h:O)*(K*((h^M:ℕ):O) ^ ε):=by
       gcongr
       exact np (h^M) hy
   _ = K*((h:O)^(1:O)*(h:O)^((M:O) * ε)):=by
       rw[Nat.cast_pow,← bn (h:O) M,← bk H8.le,Real.rpow_one];ring
   _ = K*(h:O)^(1+(M:O) * ε):=by rw[← bj H8]
private lemma lc {s:Finset ℕ} {f:ℕ → ℕ → O} {m:O}
 (hf:∀ r ∈ s,∃ C δ:O,0 < C ∧ 0 < δ ∧∀ h:ℕ,2 ≤ h → f r h ≤ C*(h:O)^(m - δ)) :
 ∃ C δ:O,0 < C ∧ 0 < δ ∧∀ h:ℕ,2 ≤ h → ∑ r ∈ s,f r h ≤ C*(h:O)^(m - δ):=by
 induction s using Finset.induction_on with
 | empty=>
   refine ⟨1,1,by norm_num,by norm_num,fun h _=>?_⟩
   simp only[aH,cc];positivity
 | @insert a s ha ih=>
   obtain⟨C1,wI,J6,Lv,oE⟩:=hf a (ba a s);obtain⟨C2,wJ,Ri,N2,w0⟩:=ih (fun r hr=>hf r (a9 hr))
   refine ⟨C1+C2,min wI wJ,by linarith only[J6,Ri],lt_min Lv N2,fun h hh=>?_⟩
   have gz:(1:O) ≤ (h:O):=by exact_mod_cast (by omega:1 ≤ h)
   have Hb:(h:O)^(m - wI) ≤ (h:O)^(m - min wI wJ):=bs gz (by linarith only[min_le_left wI wJ]);have Hd:(h:O)^(m - wJ) ≤ (h:O)^(m - min wI wJ):=bs gz (by linarith only[cs wI wJ]);rw[aL ha]
   calc f a h + ∑ r ∈ s,f r h
       ≤ C1*(h:O)^(m - wI)+C2*(h:O)^(m - wJ):=cp (oE h hh) (w0 h hh)
     _ ≤ C1*(h:O)^(m - min wI wJ)+C2*(h:O)^(m - min wI wJ):=cp (b3 Hb J6.le)
           (b3 Hd Ri.le)
     _ = (C1+C2)*(h:O)^(m - min wI wJ):=by ring
private lemma g8 (m r:ℕ) (hm:1 ≤ m) (hr:r ≤ m) :
 ∃ C δ:O,0 < C ∧ 0 < δ ∧ ∀ h:ℕ,2 ≤ h →
  |cL (2*m) r*(- dG (primorial (h^(4*m+2))) h)^r*(dQ (primorial (h^(4*m+2))) (2*(m - r)) h -
    cM (m - r)*(df (primorial (h^(4*m+2))) h)^(m - r))| ≤
  C*(h:O)^((m:O) - δ):=by
 by_cases pU:r = m
 · subst pU
   refine ⟨1,1,by norm_num,by norm_num,fun h _=>?_⟩
   simp only[Nat.sub_self,mul_zero,rO (squarefree_primorial _) (fu _),mQ,pow_zero,cz,sub_self,abs_zero,cc];positivity
 · have qy:1 ≤ m - r:=by omega
   have Hs:m - r ≤ m:=Nat.sub_le m r;obtain⟨CV,rz,U4,Lk,_,hV⟩:=dE m (m - r) hm qy Hs;let M:ℕ:=4*m+2;have oV:(0:O) < (M:O):=by positivity
   have uA:(0:O) < (m:O):=by positivity
   let ε:O:=rz/(2*(M:O)*(m:O));have lg:0 < ε:=by positivity
   obtain⟨KD,Rp,hD⟩:=lI M lg;let C:O:=cL (2*m) r*KD^r*CV+1;have hC:0 < C:=by
     have:=fl (2*m) r;positivity
   refine ⟨C,rz/2,hC,by linarith only[Lk],fun h hh=>?_⟩
   have gz:1 ≤ h:=by omega
   have c2:(0:O) < (h:O):=by positivity
   have ke:(1:O) ≤ (h:O):=by exact_mod_cast gz
   have Md:(dG (primorial (h^M)) h)^r ≤ KD^r*(h:O)^((r:O)+rz/2):=by
     have h1:=pow_le_pow_left₀ (iW _ _) (hD h gz) r;have h2:(KD*(h:O)^(1+(M:O) * ε))^r = KD^r*(h:O)^((r:O)+(r:O)*((M:O) * ε)):=by
       rw[cB,← bn ((h:O)^(1+(M:O) * ε)) r,← bk c2.le];congr 2;ring
     have lO:(r:O)+(r:O)*((M:O) * ε) ≤ (r:O)+rz/2:=by
       have vo:(r:O) ≤ (m:O):=by exact_mod_cast hr
       have Gh:(m:O)*((M:O) * ε) = rz/2:=by
         dsimp only[ε];field_simp[oV.ne',uA.ne']
       have vc:0 ≤ (M:O) * ε:=by positivity
       nlinarith only[vo,Gh,vc]
     calc (dG (primorial (h^M)) h)^r
         ≤ KD^r*(h:O)^((r:O)+(r:O)*((M:O) * ε)):=h2 ▸ h1
       _ ≤ KD^r*(h:O)^((r:O)+rz/2):=b3 (bs ke lO)
             (cF Rp.le r)
   have ly:(r:O)+((m - r:ℕ):O) = (m:O):=by exact_mod_cast Nat.add_sub_cancel' hr
   have gW:((h:O)^((r:O)+rz/2))*((h:O)^(((m - r:ℕ):O) - rz)) = (h:O)^((m:O) - rz/2):=by
     rw[← bj c2];congr 1;linarith only[ly]
   have Ni:|cL (2*m) r*(- dG (primorial (h^M)) h)^r*(dQ (primorial (h^M)) (2*(m - r)) h -
         cM (m - r)*(df (primorial (h^M)) h)^(m - r))| =
       cL (2*m) r*(dG (primorial (h^M)) h)^r *
         |dQ (primorial (h^M)) (2*(m - r)) h -
           cM (m - r)*(df (primorial (h^M)) h)^(m - r)|:=by
     rw[cA,cA,b8 (fl _ _),abs_pow,abs_neg,b8 (iW _ _)]
   calc |cL (2*m) r*(- dG (primorial (h^M)) h)^r *
         (dQ (primorial (h^M)) (2*(m - r)) h -
           cM (m - r)*(df (primorial (h^M)) h)^(m - r))|
       = cL (2*m) r*(dG (primorial (h^M)) h)^r *
         |dQ (primorial (h^M)) (2*(m - r)) h -
           cM (m - r)*(df (primorial (h^M)) h)^(m - r)|:=Ni
     _ ≤ cL (2*m) r*(KD^r*(h:O)^((r:O)+rz/2))*(CV*(h:O)^(((m - r:ℕ):O) - rz)):=by
         have y0:=fl (2*m) r;exact cm (b3 Md y0) (hV h hh) (cE _)
           (b7 y0 (by positivity))
     _ = (cL (2*m) r*KD^r*CV)*((h:O)^((r:O)+rz/2)*(h:O)^(((m - r:ℕ):O) - rz)):=by ring
     _ = (cL (2*m) r*KD^r*CV)*(h:O)^((m:O) - rz/2):=by rw[gW]
     _ ≤ C*(h:O)^((m:O) - rz/2):=by
         gcongr
         dsimp only[C];linarith only[]
private lemma iM (m:ℕ) (hm:1 ≤ m) :
 ∃ C δ:O,0 < C ∧ 0 < δ ∧ ∀ h:ℕ,max 2 (2*m+1) ≤ h →
  |g6 (primorial (h^(4*m+2))) (2*m) h -
   ∑ r ∈ range (m+1),cL (2*m) r*(- dG (primorial (h^(4*m+2))) h)^r*dQ (primorial (h^(4*m+2))) (2*(m - r)) h| ≤
  C*(h:O)^((m:O) - δ):=by
 let M:ℕ:=4*m+2;have oV:(0:O) < (M:O):=by positivity
 have uA:(0:O) < (m:O):=by positivity
 obtain⟨CH,J1,hH⟩:=et m hm;obtain⟨CVm,Gf,Pu,Gt,_,Td⟩:=dE m m hm hm le_rfl;let ε:O:=1/(12*(M:O)*(m:O));have lg:0 < ε:=by positivity
 have Lx:(M:O) * ε = 1/(12*(m:O)):=by
   dsimp only[ε];field_simp[oV.ne']
 have we:(m:O)*((M:O) * ε) = 1/12:=by
   rw[Lx];field_simp[uA.ne']
 obtain⟨K1,U2,Nj⟩:=oe M lg;obtain⟨K1D,Sf,hD⟩:=lI M lg;obtain⟨K2,Uq,Tp⟩:=oc M lg;let vl:O:=CH*K1^(2*m)*((1+K1D)^m+cM m*K2^m+CVm);have E0:0 < vl:=by
   have:=dP m;positivity
 refine ⟨vl,1/4,E0,by norm_num,fun h hh=>?_⟩
 have Tl:2 ≤ h:=cd (ct _ _) hh;have gz:1 ≤ h:=by omega
 have S3:2*m+1 ≤ h:=cd (cu _ _) hh;have c2:(0:O) < (h:O):=by positivity
 have ke:(1:O) ≤ (h:O):=by exact_mod_cast gz
 have yW:=hH (squarefree_primorial (h^M)) (fu (h^M)) S3;have n6:(cI (primorial (h^M)))^(2*m) ≤ K1^(2*m)*(h:O)^(1/6:O):=by
   have pV:0 ≤ cI (primorial (h^M)):=by
     unfold cI;positivity
   have h1:=pow_le_pow_left₀ pV (Nj h gz) (2*m);have h2:(K1*(h:O)^((M:O) * ε))^(2*m) = K1^(2*m)*(h:O)^(1/6:O):=by
     rw[cB,← bn ((h:O)^((M:O) * ε)) (2*m),← bk c2.le];congr 2;push_cast;rw[show (M:O) * ε * (2*(m:O)) = 2*((m:O)*((M:O) * ε)) by ring,we]
     norm_num
   exact h2 ▸ h1
 have tr:((h:O)+dG (primorial (h^M)) h)^m ≤ (1+K1D)^m*(h:O)^((m:O)+1/12):=by
   have sR:(h:O) ≤ (h:O)^(1+(M:O) * ε):=by
     calc (h:O) = (h:O)^(1:O):=(Real.rpow_one _).symm
       _ ≤ (h:O)^(1+(M:O) * ε):=bs ke (by linarith only[show 0 ≤ (M:O) * ε by positivity])
   have it:(h:O)+dG (primorial (h^M)) h ≤ (1+K1D)*(h:O)^(1+(M:O) * ε):=by linarith only[sR,hD h gz]
   have h1:=pow_le_pow_left₀ (by linarith only[c2,iW (primorial (h^M)) h]) it m;have h2:((1+K1D)*(h:O)^(1+(M:O) * ε))^m = (1+K1D)^m*(h:O)^((m:O)+1/12):=by
     rw[cB,← bn ((h:O)^(1+(M:O) * ε)) m,← bk c2.le];congr 2;linarith only[we]
   exact h2 ▸ h1
 have Af:dQ (primorial (h^M)) (2*m) h ≤ (cM m*K2^m+CVm)*(h:O)^((m:O)+1/12):=by
   have jf:=(abs_le.mp (Td h Tl)).2;have Mz:(df (primorial (h^M)) h)^m ≤ K2^m*(h:O)^((m:O)+1/12):=by
     have h1:=pow_le_pow_left₀ (ik _ _) (Tp h gz) m;have h2:(K2*(h:O)^(1+(M:O) * ε))^m = K2^m*(h:O)^((m:O)+1/12):=by
       rw[cB,← bn ((h:O)^(1+(M:O) * ε)) m,← bk c2.le];congr 2;linarith only[we]
     exact h2 ▸ h1
   have wl:(h:O)^((m:O) - Gf) ≤ (h:O)^((m:O)+1/12):=bs ke (by linarith only[Gt]);have xm:=(dP m).le
   calc dQ (primorial (h^M)) (2*m) h
       ≤ cM m*(df (primorial (h^M)) h)^m+CVm*(h:O)^((m:O) - Gf):=by linarith only[jf]
     _ ≤ cM m*(K2^m*(h:O)^((m:O)+1/12))+CVm*(h:O)^((m:O)+1/12):=cp (b3 Mz xm)
           (b3 wl Pu.le)
     _ = (cM m*K2^m+CVm)*(h:O)^((m:O)+1/12):=by ring
 have Fx:bg (h:O) = (h:O)^(1/2:O):=Real.sqrt_eq_rpow (h:O);have vj:(h:O)^(1/6:O)*(h:O)^((m:O)+1/12)/(h:O)^(1/2:O) = (h:O)^((m:O) - 1/4):=by
   rw[← bj c2,← bl c2];congr 1;ring
 have pO:0 ≤ ((h:O)+dG (primorial (h^M)) h)^m+dQ (primorial (h^M)) (2*m) h:=by
   have h1:0 ≤ CH*(cI (primorial (h^M)))^(2*m)*(((h:O)+dG (primorial (h^M)) h)^m+dQ (primorial (h^M)) (2*m) h) /
       bg (h:O):=cd (cE _) yW
   have qg:0 < cI (primorial (h^M)):=by
     unfold cI;have hI:1 ≤ primorial (h^M):=fu _;have nY:0 < (primorial (h^M)).totient:=Nat.totient_pos.mpr (by omega);positivity
   have fD:0 < CH*(cI (primorial (h^M)))^(2*m)/bg (h:O):=by positivity
   rw[mul_div_right_comm]at h1;exact nonneg_of_mul_nonneg_right h1 fD
 calc |g6 (primorial (h^M)) (2*m) h -
       ∑ r ∈ range (m+1),cL (2*m) r*(- dG (primorial (h^M)) h)^r*dQ (primorial (h^M)) (2*(m - r)) h|
     ≤ CH*(cI (primorial (h^M)))^(2*m)*(((h:O)+dG (primorial (h^M)) h)^m+dQ (primorial (h^M)) (2*m) h) /
         bg (h:O):=yW
   _ ≤ CH*(K1^(2*m)*(h:O)^(1/6:O))*((1+K1D)^m*(h:O)^((m:O)+1/12)+(cM m*K2^m+CVm)*(h:O)^((m:O)+1/12)) /
         (h:O)^(1/2:O):=by
       rw[Fx];refine ci ?_ (by positivity);exact cm (b3 n6 J1.le)
         (cp tr Af) pO (by positivity)
   _ = vl*((h:O)^(1/6:O)*(h:O)^((m:O)+1/12)/(h:O)^(1/2:O)):=by
       dsimp only[vl];ring
   _ = vl*(h:O)^((m:O) - 1/4):=by rw[vj]
lemma d5:OMA.R_arxiv_2109_03767_R1_H3_R1.H2:=by
 intro m hm;let M:ℕ:=4*m+2;have Hi:2*(2*m)+2 = M:=by omega
 have Lr:1 ≤ M:=by omega
 let c:O:=(1/2:O)*cM m*(1/4:O)^m;have hc:0 < c:=by
   have:=dP m;positivity
 obtain⟨H0,_,Av⟩:=iP;obtain⟨CH,Pn,J1,Pz,Tk⟩:=iM m hm;obtain⟨CS,Lm,Qv,Ms,Tn⟩:=lc (s:=range (m+1))
     (f:=fun r h=>
       |cL (2*m) r*(- dG (primorial (h^M)) h)^r*(dQ (primorial (h^M)) (2*(m - r)) h -
           cM (m - r)*(df (primorial (h^M)) h)^(m - r))|)
     (m:=(m:O))
     (fun r hr=>g8 m r hm (Nat.lt_succ_iff.mp (am.mp hr)))
 let C0:O:=(2:O)^(4*m+1)*(((2*m:ℕ):O)^2+1);have J0:0 < C0:=by positivity
 let pw:O:=C0+CH+CS;have P9:0 < pw:=by linarith only[J0,J1,Qv]
 let eZ:O:=min (1/2:O) (min Pn Lm);have zL:0 < eZ:=lt_min (by norm_num) (lt_min Pz Ms);have rR:Tendsto (fun h:ℕ=>(h:O)^eZ) atTop atTop:=(tendsto_rpow_atTop zL).comp tendsto_natCast_atTop_atTop
 refine ⟨c,hc,?_⟩
 filter_upwards [eventually_ge_atTop (max (max H0 3) (2*m+1)),rR.eventually_ge_atTop (pw/c)]with h hh hbig
 have Ik:H0 ≤ h:=cd (ct _ _) (cd (ct _ _) hh);have h3:3 ≤ h:=cd (cu _ _) (cd (ct _ _) hh);have Nk:2*m+1 ≤ h:=cd (cu _ _) hh;have h2:2 ≤ h:=by omega
 have h1:1 ≤ h:=by omega
 have c2:(0:O) < (h:O):=by positivity
 have ke:(1:O) ≤ (h:O):=by exact_mod_cast h1
 let Q:ℕ:=primorial (h^M);have tP:|R (2*m) h - g6 Q (2*m) h| ≤ C0*(h:O)^((m:O) - eZ):=by
   have xS:=eC (2*m) h h1;rw[Hi]at xS;have zB:(0:O) ≤ (m:O) - eZ:=by
     have Se:(1:O) ≤ (m:O):=by exact_mod_cast hm
     have hd:eZ ≤ 1/2:=min_le_left _ _;linarith only[Se,hd]
   have Cz:(1:O) ≤ (h:O)^((m:O) - eZ):=bt ke zB
   calc |R (2*m) h - g6 Q (2*m) h|
       ≤ C0:=by
         dsimp only[C0,Q];simpa[show 2*(2*m)+1 = 4*m+1 by omega]using xS
     _ = C0*1:=(cz C0).symm
     _ ≤ C0*(h:O)^((m:O) - eZ):=b3 Cz J0.le
 have uW:|g6 Q (2*m) h -
     ∑ r ∈ range (m+1),cL (2*m) r*(- dG Q h)^r*dQ Q (2*(m - r)) h| ≤
     CH*(h:O)^((m:O) - eZ):=by
   have xS:=Tk h (max_le h2 Nk);have lO:(m:O) - Pn ≤ (m:O) - eZ:=by
     have:eZ ≤ Pn:=cd (cs _ _) (min_le_left _ _);linarith only[this]
   exact xS.trans (b3 (bs ke lO) J1.le)
 have u9:|(∑ r ∈ range (m+1),cL (2*m) r*(- dG Q h)^r*dQ Q (2*(m - r)) h) -
     cM m*(ek Q h)^m| ≤
     CS*(h:O)^((m:O) - eZ):=by
   have Mx:cM m*(ek Q h)^m = ∑ r ∈ range (m+1),cL (2*m) r*(- dG Q h)^r*(cM (m - r)*(df Q h)^(m - r)):=by simpa only[ek]using (ef m (df Q h) (dG Q h)).symm
   rw[Mx,← aE];have j4:∀ r ∈ range (m+1),cL (2*m) r*(- dG Q h)^r*dQ Q (2*(m - r)) h -
       cL (2*m) r*(- dG Q h)^r*(cM (m - r)*(df Q h)^(m - r)) =
       cL (2*m) r*(- dG Q h)^r*(dQ Q (2*(m - r)) h -
           cM (m - r)*(df Q h)^(m - r)):=fun r _=>by ring
   rw[ad rfl j4];have h1:=Finset.abs_sum_le_sum_abs
     (fun r=>cL (2*m) r*(- dG Q h)^r*(dQ Q (2*(m - r)) h - cM (m - r)*(df Q h)^(m - r)))
     (range (m+1))
   have h2:=Tn h h2;have lO:(m:O) - Lm ≤ (m:O) - eZ:=by
     have:eZ ≤ Lm:=cd (cs _ _) (cs _ _);linarith only[this]
   exact (h1.trans h2).trans
     (b3 (bs ke lO) Qv.le)
 have rP:|R (2*m) h - cM m*(ek Q h)^m| ≤ pw*(h:O)^((m:O) - eZ):=by
   have h7:=abs_sub_le (R (2*m) h) (g6 Q (2*m) h) (cM m*(ek Q h)^m);have rU:=abs_sub_le (g6 Q (2*m) h)
     (∑ r ∈ range (m+1),cL (2*m) r*(- dG Q h)^r*dQ Q (2*(m - r)) h)
     (cM m*(ek Q h)^m)
   dsimp only[pw];linarith only[h7,rU,tP,uW,u9]
 have Iv:(1:O) ≤ bh (h:O):=by
   rw[Real.le_log_iff_exp_le c2];have St:(3:O) ≤ (h:O):=by exact_mod_cast h3
   linarith only[Real.exp_one_lt_d9,St]
 have ye:pw*(h:O)^((m:O) - eZ) ≤ c*((h:O)*bh (h:O))^m:=by
   have ij:pw ≤ c*(h:O)^eZ:=by rwa[div_le_iff₀ hc,cb]at hbig
   have k9:(h:O)^((m:O) - eZ)*(h:O)^eZ = (h:O)^m:=by rw[← bj c2,sub_add_cancel,bn]
   have Ea:pw*(h:O)^((m:O) - eZ) ≤ c*(h:O)^m:=by
     calc pw*(h:O)^((m:O) - eZ)
         ≤ (c*(h:O)^eZ)*(h:O)^((m:O) - eZ):=b4 ij (by positivity)
       _ = c*((h:O)^((m:O) - eZ)*(h:O)^eZ):=by ring
       _ = c*(h:O)^m:=by rw[k9]
   have Bs:(h:O)^m ≤ ((h:O)*bh (h:O))^m:=by
     refine pow_le_pow_left₀ c2.le ?_ m
     nlinarith only[c2,Iv]
   exact Ea.trans (b3 Bs hc.le)
 have Uf:h ≤ h^M:=Nat.le_self_pow (by omega:M ≠ 0) h;have sw:2*c*((h:O)*bh (h:O))^m ≤ (-1:O)^m*(cM m*(ek Q h)^m):=by
   have Js:=Av Ik Uf;have w4:((1/4:O)*((h:O)*bh (h:O)))^m ≤ (- ek Q h)^m:=pow_le_pow_left₀ (by positivity) Js m;have Hr:(- ek Q h)^m = (-1:O)^m*(ek Q h)^m:=by
     rw[show - ek Q h = (-1:O)*ek Q h by ring,cB]
   have en:=b3 (Hr ▸ w4) (dP m).le;rw[cB]at en
   calc 2*c*((h:O)*bh (h:O))^m
       = cM m*((1/4:O)^m*((h:O)*bh (h:O))^m):=by
         dsimp only[c];ring
     _ ≤ cM m*((-1:O)^m*(ek Q h)^m):=en
     _ = (-1:O)^m*(cM m*(ek Q h)^m):=by ring
 have qM:(-1:O)^m*(cM m*(ek Q h)^m) -
     (-1:O)^m*R (2*m) h ≤ pw*(h:O)^((m:O) - eZ):=by
   have Ea:(-1:O)^m*(cM m*(ek Q h)^m) -
       (-1:O)^m*R (2*m) h ≤
       |(-1:O)^m*(R (2*m) h - cM m*(ek Q h)^m)|:=by
     calc (-1:O)^m*(cM m*(ek Q h)^m) - (-1:O)^m*R (2*m) h
         = - ((-1:O)^m*(R (2*m) h - cM m*(ek Q h)^m)):=by ring
       _ ≤ |(-1:O)^m*(R (2*m) h - cM m*(ek Q h)^m)|:=neg_le_abs _
   rw[cA,abs_pow,abs_neg,abs_one,one_pow,cc]at Ea;exact Ea.trans rP
 linarith only[sw,qM,ye]
end kL
lemma d5:OMA.R_arxiv_2109_03767_R1_H3_R1.H2:=kL.d5
end
end OMA.c1
theorem OMA.solution : OMA.R_arxiv_2109_03767_R1_H3_R1.H2 :=OMA.c1.d5
