import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

-- Leaf H3 of H3.R1 (Case 1B: (Bp0 + Cp0).gcd = 1, 4 <= w or mixed w = 3)
-- Credit: @pokemonlover1234
--
-- Proves H3 of H3.R1: genus-0 single-leaf triples with (Bp0 + Cp0).gcd = 1, C.gcd = 1,
-- w + v >= 7, and either w >= 4 or (w = 3, 2 in Bp0, 3 in Bp0).
-- Uses generalized 3-interval 1D Helly + edgeAt_shift + gcd_bound_of_no_div_pair +
-- discrete IVT step-down + multiTree_edge_22_of_split across four exhaustive regimes:
-- 1. Opposite-side no-divisor pair (rB in Bp0, rC in Cp0) for w >= 4.
-- 2. Same-B / Same-C no-divisor pair (r1 < r2, r1 not| r2) when no opposite pair exists.
-- 3. Mixed w = 3 ({2, 3} subset Bp0), splitting on 3 not| rC, 2 not| rC, or all Cp0 mult of 6.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (add_cons card_add card_cons card_eq_one card_eq_zero card_erase_add_one card_erase_of_mem card_pos card_replicate card_singleton card_zero cons_add cons_erase cons_ne_zero cons_swap count_add count_eq_zero dvd_sum eq_replicate exists_mem_of_ne_zero gcd_dvd induction_on le_add_left le_iff_count le_sum_of_mem length_sort mem_add mem_coe mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_le mem_of_mem_erase mem_replicate mem_singleton mem_singleton_self mem_sort mem_toFinset nodup_singleton nodup_zero pair_comm pairwise_sort replicate_add replicate_succ replicate_zero singleton_add singleton_ne_zero sort_eq sum_add sum_coe sum_cons sum_erase sum_replicate sum_singleton sum_zero)
open List (getElem_mem getElem_take length_drop mem_iff_getElem pairwise_iff_getElem sum_append)
open Finset (card_bij card_product card_univ disjoint_left mem_filter mem_image mem_union mem_univ)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private lemma _bg {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bY {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [Multiset.map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [Multiset.map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _b2 {s:Multiset ℕ} (hs:s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,x≤ y:=by
 induction s using induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmin⟩
     by_cases ham:a≤ m
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans ham (hmin y hyt)
     · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmin y hyt

private lemma _b1 {s:Multiset ℕ} (hs:s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmax⟩
     by_cases hma:m≤ a
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma _b {s:Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega

private lemma _ar {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _aC {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
   (hb2:2≤ b.card) (hc2:2≤ c.card)
   (hbsum:b.sum=d) (hcsum:c.sum=d) (hle:b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1:b.card * x≤ d:=hbsum ▸ _b hxb;have h2:c.card * x≤ d:=hcsum ▸ _b hxc
 have h3:(b.card+c.card) * x≤ 2 * d:=by rw [Nat.add_mul];omega
 set u:=b.card+c.card;set f:=d+2 - u
 have hu4:4≤ u:=by omega
 have hf1:1≤ f:=by omega
 have hd_eq:d=u+f - 2:=by omega
 by_contra hgt
 have hxf:f+1≤ x:=by omega
 have hmul:u * (f+1)≤ u * x:=Nat.mul_le_mul_left u hxf
 have hbound2:u * (f+1)+4≤ 2 * u+2 * f:=by omega
 zify at hu4 hf1 hbound2
 nlinarith

private lemma _a7 {s:Multiset ℕ} (h1:1 ∈ s):s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _w {s:Multiset ℕ} {a : ℕ} (h:a ∈ s):s≠ 0:=by
 rintro rfl;simp at h

private lemma _t (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _q (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_t,_t,cons_swap]

private lemma _co {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _ay {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private def _bX (G : ℕ) (L:List ℕ):Prop :=
 ∀ i (hi:i+1 < L.length),L[i+1]≤ L[i]+G

private def _e (L:List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def _a (L:List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma _af {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij:i≤ j) (hj:j < L.length):L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _aJ {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => i.val < k)).sum (fun i => L[i.val])=_e L k:=by
 classical
 induction L generalizing k with
 | nil =>
   have hk0:k=0:=by simpa using hk
   subst hk0;simp [_e]
 | cons a t ih =>
   cases k with
   | zero => simp [_e]
   | succ k' =>
     have hk':k'≤ t.length:=by simpa using hk
     have hih:(Finset.univ.filter (fun i:Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
         (t.take k').sum:=by
       simpa [_e] using ih hk'
     rw [_e,List.take_succ_cons,List.sum_cons,← hih]
     have h0:(0:Fin (a :: t).length) ∈
         Finset.univ.filter (fun i:Fin (a :: t).length => i.val < k'+1):=by simp
     rw [← Finset.add_sum_erase _ (fun i:Fin (a :: t).length => (a :: t)[i.val]) h0]
     congr 1
     let e:Fin t.length ↪ Fin (a :: t).length :=
       ⟨Fin.succ,Fin.succ_injective _⟩
     have heq:(Finset.univ.filter (fun i:Fin (a :: t).length => i.val < k'+1)).erase 0 =
         (Finset.univ.filter (fun i:Fin t.length => i.val < k')).map e:=by
       ext x
       simp only [Finset.mem_erase,mem_filter,mem_univ,true_and,Finset.mem_map,e];constructor
       · rintro ⟨hx0,hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j,by simpa using hxk,rfl⟩
       · rintro ⟨j,hjk,rfl⟩
         exact ⟨Fin.succ_ne_zero j,by simpa using hjk⟩
     rw [heq,Finset.sum_map];rfl

private lemma _bD {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)).sum (fun i => L[i.val]) =
     _a L k:=by
 classical
 have hcomp:(Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k)) ∪
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k))
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have htot:(Finset.univ:Finset (Fin L.length)).sum (fun i => L[i.val])=L.sum:=by
   have h1:=_aJ (L:=L) (k:=L.length) le_rfl
   have h2:Finset.univ.filter (fun i:Fin L.length => i.val < L.length)=Finset.univ:=by
     ext i;simp
   rw [h2,_e,List.take_length] at h1;exact h1
 have hsum:=Finset.sum_union hdisj (f:=fun i:Fin L.length => L[i.val])
 rw [hcomp,htot,_aJ (by omega:L.length - k≤ L.length)] at hsum
 have htd:=congrArg List.sum (List.take_append_drop (L.length - k) L);rw [sum_append] at htd;rw [_e] at hsum;rw [_a];omega

private lemma _br {n k : ℕ} (hk:k≤ n) :
   (Finset.univ.filter (fun i:Fin n => i.val < k)).card=k:=by
 induction n generalizing k with
 | zero =>
   have hk0:k=0:=by omega
   subst hk0;simp
 | succ n ih =>
   cases k with
   | zero => simp
   | succ k' =>
     have hk':k'≤ n:=by omega
     have h0:(0:Fin (n+1)) ∈ Finset.univ.filter (fun i:Fin (n+1) => i.val < k'+1):=by simp
     rw [← Finset.card_erase_add_one h0];let e:Fin n ↪ Fin (n+1):=⟨Fin.succ,Fin.succ_injective _⟩
     have heq:(Finset.univ.filter (fun i:Fin (n+1) => i.val < k'+1)).erase 0 =
         (Finset.univ.filter (fun i:Fin n => i.val < k')).map e:=by
       ext x
       simp only [Finset.mem_erase,mem_filter,mem_univ,true_and,Finset.mem_map,e];constructor
       · rintro ⟨hx0,hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j,by simpa using hxk,rfl⟩
       · rintro ⟨j,hjk,rfl⟩
         exact ⟨Fin.succ_ne_zero j,by simpa using hjk⟩
     rw [heq,Finset.card_map,ih hk']

private lemma _bq {n k : ℕ} (hk:k≤ n) :
   (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)).card=k:=by
 have hcomp:(Finset.univ.filter (fun i:Fin n => i.val < n - k)) ∪
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin n => i.val < n - k))
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have h:=Finset.card_union_of_disjoint hdisj
 rw [hcomp,card_univ,Fintype.card_fin,_br (by omega:n - k≤ n)] at h
 omega

private lemma _c2 {n k : ℕ} (hk:k≤ n) (S:Finset (Fin n)) (hcard:S.card=k)
   (hne:S≠ Finset.univ.filter (fun i:Fin n => n - k≤ i.val)) :
   ∃ (i:Fin n) (hi:i.val+1 < n),i ∈ S∧⟨i.val+1,hi⟩ ∉ S:=by
 by_contra hall
 push Not at hall
 have hup : ∀ i:Fin n,i ∈ S→ ∀ j:Fin n,i.val≤ j.val→ j ∈ S:=by
   intro i hi j hij
   obtain ⟨d,hd⟩ : ∃ d,j.val=i.val+d:=⟨j.val - i.val,by omega⟩
   induction d generalizing j with
   | zero =>
     have:j=i:=Fin.ext (by omega)
     exact this ▸ hi
   | succ d ih =>
     have hlt:i.val+d < n:=by omega
     have hprev:(⟨i.val+d,hlt⟩:Fin n) ∈ S:=ih ⟨i.val+d,hlt⟩ (Nat.le_add_right _ _) rfl
     have hnext:=hall ⟨i.val+d,hlt⟩ (by dsimp;omega) hprev
     have:j=⟨i.val+d+1,by omega⟩:=Fin.ext (by omega)
     exact this ▸ hnext
 have hsub:S ⊆ Finset.univ.filter (fun i:Fin n => n - k≤ i.val):=by
   intro i hi;rw [mem_filter];refine ⟨mem_univ _,?_⟩
   by_contra hlt
   push Not at hlt
   have hge:Finset.univ.filter (fun j:Fin n => i.val≤ j.val) ⊆ S:=by
     intro j hj;exact hup i hi j (mem_filter.mp hj).2
   have hc1:=Finset.card_le_card hge
   have hc2:(Finset.univ.filter (fun j:Fin n => i.val≤ j.val)).card=n - i.val:=by
     have:=_bq (n:=n) (k:=n - i.val) (by omega)
     have heq:n - (n - i.val)=i.val:=by omega
     rwa [heq] at this
   rw [hc2,hcard] at hc1;omega
 exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [_bq hk,hcard]))

private lemma _aB {L:List ℕ} (S:Finset (Fin L.length)) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=S.card∧s₁.sum=S.sum (fun i => L[i.val]):=by
 classical
 let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val]);let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val]);refine ⟨s₁,s₂,?_,?_,?_⟩
 · have hval:S.val+(Finset.univ \ S).val=(Finset.univ:Finset (Fin L.length)).val:=by
     have hu:S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff=Finset.univ:=by
       rw [Finset.disjUnion_eq_union,Finset.union_sdiff_of_subset (Finset.subset_univ S)]
     exact congrArg Finset.val hu
   have hmap:s₁ + s₂ = ((Finset.univ:Finset (Fin L.length)).val).map (fun i => L[i.val]):=by
     dsimp only [s₁,s₂];rw [← Multiset.map_add,hval]
   rw [hmap]
   have hfl:((Finset.univ:Finset (Fin L.length)).val).map (fun i => L[i.val])=(L:Multiset ℕ):=by
     have h1:(Finset.univ:Finset (Fin L.length)).val=(List.finRange L.length:Multiset (Fin L.length)):=by
       simp [Fin.univ_def]
     have hmap_eq:(List.finRange L.length).map (fun i => L[i.val])=L:=by
       apply List.ext_getElem
       · simp
       · intro i h1 h2;simp
     rw [h1,Multiset.map_coe,hmap_eq]
   exact hfl.symm
 · simp [s₁]
 · rfl

private lemma _ak {L:List ℕ} (_hsort:L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap:_bX G L) (hk:k≤ L.length) (hAB:A≤ B)
   (hmin_le:_e L k≤ B) (hmax_ge:A≤ _a L k)
   (hstep:A≤ _e L k∨_a L k≤ B∨G≤ B - A+1) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 classical
 rcases hstep with hlo | hhi | hG
 · let S:=Finset.univ.filter (fun i:Fin L.length => i.val < k);rcases _aB (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_br hk],by rw [hsum,_aJ hk];exact hlo,
     by rw [hsum,_aJ hk];exact hmin_le⟩
 · let S:=Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val);rcases _aB (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_bq hk],by rw [hsum,_bD hk];exact hmax_ge,
     by rw [hsum,_bD hk];exact hhi⟩
 · have hwalk : ∀ (rem : ℕ) (S:Finset (Fin L.length)),
       S.card=k→ S.sum (fun i => L[i.val])≤ B →
       k * L.length - S.sum (fun i => i.val)≤ rem →
       ∃ T:Finset (Fin L.length),T.card=k ∧
         A≤ T.sum (fun i => L[i.val])∧T.sum (fun i => L[i.val])≤ B:=by
     intro rem
     induction rem with
     | zero =>
       intro S hcard hle hrem
       have hSmax:S.sum (fun i => i.val) < k * L.length∨k=0:=by
         by_cases hk0:k=0
         · exact Or.inr hk0
         · left
           have:S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
             Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
           simpa [hcard] using this
       rcases hSmax with hlt | rfl
       · omega
       · have hS0:S = ∅ := Finset.card_eq_zero.mp hcard;subst hS0
         have hA0:A=0:=by
           have:=hmax_ge;simp [_a] at this;omega
         exact ⟨∅,rfl,by simp [hA0],by simp⟩
     | succ rem ih =>
       intro S hcard hle hrem
       by_cases hge:A≤ S.sum (fun i => L[i.val])
       · exact ⟨S,hcard,hge,hle⟩
       · have hne:S≠ Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val):=by
           intro heq;rw [heq,_bD hk] at hge;exact hge hmax_ge
         rcases _c2 hk S hcard hne with ⟨i,hi,hi_in,hj_not⟩;let j:Fin L.length:=⟨i.val+1,hi⟩;let S':=insert j (S.erase i)
         have hj_ne_i:j≠ i:=by intro h;have:=congrArg Fin.val h;dsimp [j] at this;omega
         have hj_not_er:j ∉ S.erase i:=fun h => hj_not (Finset.mem_of_mem_erase h)
         have hcard':S'.card=k:=by
           rw [Finset.card_insert_of_notMem hj_not_er,Finset.card_erase_of_mem hi_in,hcard]
           have:0 < k:=by rw [← hcard];exact Finset.card_pos.mpr ⟨i,hi_in⟩
           omega
         have hsum_er:(S.erase i).sum (fun x => L[x.val])+L[i.val]=S.sum (fun x => L[x.val]) :=
           Finset.sum_erase_add S (fun x => L[x.val]) hi_in
         have hsum':S'.sum (fun x => L[x.val])=(S.erase i).sum (fun x => L[x.val])+L[i.val+1]:=by
           rw [Finset.sum_insert hj_not_er];dsimp [j];omega
         have hgap_ij:L[i.val+1]≤ L[i.val]+G:=hgap i.val hi
         have hle':S'.sum (fun x => L[x.val])≤ B:=by omega
         have hidx_er:(S.erase i).sum (fun x => x.val)+i.val=S.sum (fun x => x.val) :=
           Finset.sum_erase_add S (fun x => x.val) hi_in
         have hidx':S'.sum (fun x => x.val)=S.sum (fun x => x.val)+1:=by
           rw [Finset.sum_insert hj_not_er];dsimp [j];omega
         have hlt_tot:S.sum (fun x => x.val) < k * L.length:=by
           have:S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
             Finset.sum_lt_sum_of_nonempty ⟨i,hi_in⟩ (fun x _ => x.isLt)
           simpa [hcard] using this
         exact ih S' hcard' hle' (by omega)
   let S0:=Finset.univ.filter (fun i:Fin L.length => i.val < k)
   rcases hwalk (k * L.length) S0 (_br hk) (by rw [_aJ hk];exact hmin_le) (by omega)
     with ⟨T,hTcard,hTge,hTle⟩
   rcases _aB (L:=L) T with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,hTcard],by rw [hsum];exact hTge,by rw [hsum];exact hTle⟩

private lemma _d (L:List ℕ) {k : ℕ} (hk:k≤ L.length) :
   _e L k+_a L (L.length - k)=L.sum:=by
 rw [_e,_a,show L.length - (L.length - k)=k by omega,
   ← sum_append,List.take_append_drop]

private lemma _aq (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_e L j≤ _e L k:=by
 rw [_e,_e]
 have h:(L.take k).take j=L.take j:=by rw [List.take_take,Nat.min_eq_left hjk]
 rw [← h];have:=congrArg List.sum (List.take_append_drop j (L.take k));rw [sum_append] at this;omega

private lemma _a3 (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_a L j≤ _a L k:=by
 rw [_a,_a]
 have h:(L.drop (L.length - k)).drop (L.length - j - (L.length - k))=L.drop (L.length - j):=by
   rw [List.drop_drop];congr 1;omega
 rw [← h];have:=congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)));rw [sum_append] at this;omega

private lemma _i {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) {k : ℕ} (hk:k≤ L.length) :
   _e L k≤ _a L k:=by
 have h1:_e L k=((List.finRange k).map (fun i:Fin k => L[i.val]'(by omega))).sum:=by
   rw [_e]
   have ht:L.take k=(List.finRange k).map (fun i:Fin k => L[i.val]'(by omega)):=by
     apply List.ext_getElem
     · simp [List.length_take,Nat.min_eq_left hk]
     · intro i h1 h2;simp
   rw [ht]
 have h2:_a L k=((List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega))).sum:=by
   rw [_a]
   have hd:L.drop (L.length - k)=(List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega)):=by
     apply List.ext_getElem
     · simp [length_drop];omega
     · intro i h1 h2;simp
   rw [hd]
 rw [h1,h2]
 have hsum_le : ∀ {α : Type} (l:List α) (f g : α → ℕ),
     (∀ x ∈ l,f x≤ g x)→ (l.map f).sum≤ (l.map g).sum:=by
   intro α l f g hfg
   induction l with
   | nil => simp
   | cons a t ih =>
     simp only [List.map_cons,List.sum_cons]
     have ha:=hfg a (by simp)
     have ht:=ih (fun x hx => hfg x (by simp [hx]))
     omega
 exact hsum_le (List.finRange k) _ _ (fun i _ => by
   have hi:=i.isLt
   exact _af hsort (by omega) (by omega))

private lemma _cr {lo hi : ℕ} (hlohi:lo≤ hi)
   (P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ → Prop)
   (hP_hi:P₁ hi∧P₂ hi∧P₃ hi)
   (hQ_lo:Q₁ lo∧Q₂ lo∧Q₃ lo)
   (hnojump : ∀ k,lo≤ k→ k < hi →
     (¬ P₁ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1)) ∧
     (¬ P₂ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1)) ∧
     (¬ P₃ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1))) :
   ∃ k,lo≤ k∧k≤ hi∧P₁ k∧P₂ k∧P₃ k∧Q₁ k∧Q₂ k∧Q₃ k:=by
 classical
 let P : ℕ → Prop:=fun k => P₁ k∧P₂ k∧P₃ k
 have hex : ∃ n,n≤ hi - lo∧P (lo+n):=⟨hi - lo,le_rfl,by rwa [Nat.add_sub_of_le hlohi]⟩
 let n₀ := Nat.find hex;have hn₀_spec:n₀ ≤ hi - lo∧P (lo+n₀):=Nat.find_spec hex
 have hk_hi:lo+n₀ ≤ hi:=by omega
 by_cases hn0:n₀ = 0
 · refine ⟨lo,le_rfl,hlohi,?_,?_,?_,hQ_lo.1,hQ_lo.2.1,hQ_lo.2.2⟩
   · have:=hn₀_spec.2.1;rwa [hn0,Nat.add_zero] at this
   · have:=hn₀_spec.2.2.1;rwa [hn0,Nat.add_zero] at this
   · have:=hn₀_spec.2.2.2;rwa [hn0,Nat.add_zero] at this
 · have hlt:n₀ - 1 < n₀ := by omega
   have hnot : ¬ (n₀ - 1≤ hi - lo∧P (lo+(n₀ - 1))):=Nat.find_min hex hlt
   have hnotP : ¬ P (lo+(n₀ - 1)):=fun h => hnot ⟨by omega,h⟩
   have hkm:lo+(n₀ - 1)+1=lo+n₀ := by omega
   have hnj:=hnojump (lo+(n₀ - 1)) (by omega) (by omega)
   have hQ:Q₁ (lo+n₀)∧Q₂ (lo+n₀)∧Q₃ (lo+n₀):=by
     rw [← hkm]
     by_cases h1:P₁ (lo+(n₀ - 1))
     · by_cases h2:P₂ (lo+(n₀ - 1))
       · exact hnj.2.2 (fun h3 => hnotP ⟨h1,h2,h3⟩)
       · exact hnj.2.1 h2
     · exact hnj.1 h1
   exact ⟨lo+n₀,by omega,hk_hi,hn₀_spec.2.1,hn₀_spec.2.2.1,hn₀_spec.2.2.2,
     hQ.1,hQ.2.1,hQ.2.2⟩

private lemma _ag {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k w : ℕ} (hk:k < L.length) (hle : ∀ x ∈ L,x≤ w) :
   _e L (k+1)≤ _a L k+w:=by
 cases L with
 | nil => simp at hk
 | cons a t =>
   have ha:a≤ w:=hle a (by simp)
   have hk':k≤ t.length:=by simpa using Nat.lt_succ_iff.mp hk
   have ht_sort:t.Pairwise (· ≤ ·):=(List.pairwise_cons.mp hsort).2
   have hmin:_e (a :: t) (k+1)=a+_e t k:=by simp [_e]
   have hmax:_a (a :: t) k=_a t k:=by
     rw [_a,_a,List.length_cons]
     have hpos:t.length+1 - k=(t.length - k)+1:=by omega
     rw [hpos,List.drop_succ_cons]
   rw [hmin,hmax];have:=_i ht_sort hk';omega

private lemma _f {L:List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk:k≤ L.length) :
   2 * k≤ _a L k:=by
 have haux : ∀ (l:List ℕ),(∀ x ∈ l,2≤ x)→ 2 * l.length≤ l.sum:=by
   intro l hl
   induction l with
   | nil => simp
   | cons a t ih =>
     simp only [List.length_cons,List.sum_cons]
     have ha:=hl a (by simp)
     have ht:=ih (fun x hx => hl x (by simp [hx]))
     omega
 have hdrop:=haux (L.drop (L.length - k)) (fun x hx => h2 x (List.mem_of_mem_drop hx))
 rw [length_drop,show L.length - (L.length - k)=k by omega] at hdrop
 exact hdrop

private lemma _aZ {A B:List ℕ} (hAB:A.length=B.length)
   (hle : ∀ i (hi:i < A.length),A[i]'hi≤ B[i]'(hAB ▸ hi)):A.sum≤ B.sum:=by
 induction A generalizing B with
 | nil => cases B <;> simp_all
 | cons a as ih =>
   cases B with
   | nil => simp at hAB
   | cons b bs =>
     simp only [List.sum_cons];have h0:a≤ b:=hle 0 (Nat.zero_lt_succ _);have htl:as.sum≤ bs.sum:=ih (Nat.succ.inj hAB) (fun i hi => hle (i+1) (Nat.succ_lt_succ hi));omega

private lemma _Q {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k : ℕ} (hk:k < L.length) :
   _e L (k+1)≤ _a L k+L[0]'(by omega):=by
 have htake:L.take (k+1)=L[0]'(by omega) :: (L.tail).take k:=by
   cases L with
   | nil => simp at hk
   | cons a t => simp
 rw [_e,htake,List.sum_cons,_a]
 suffices h:((L.tail).take k).sum≤ (L.drop (L.length - k)).sum by omega
 have hlen1:((L.tail).take k).length=k:=by
   rw [List.length_take,List.length_tail];omega
 have hlen2:(L.drop (L.length - k)).length=k:=by
   rw [length_drop];omega
 apply _aZ (by omega)
 intro i hi;rw [hlen1] at hi;rw [getElem_take,List.getElem_tail,List.getElem_drop]
 exact _af hsort (by omega) (by omega)

private lemma _O {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k1 k2 : ℕ} (hsum_k:k1+k2+1=L.length) :
   _e L (k1+1)+_e L (k2+1)≤ L.sum+L[0]'(by omega):=by
 have hk1_lt:k1 < L.length:=by omega
 have htake1:_e L (k1+1)=_e L k1+L[k1]'hk1_lt:=by
   rw [_e,_e,List.take_succ_eq_append_getElem hk1_lt,sum_append,List.sum_singleton]
 have hcompl:_e L k1+_a L (k2+1)=L.sum:=by
   have h:=_d L (k:=k1) (by omega)
   rwa [show L.length - k1=k2+1 by omega] at h
 have hstep:_e L (k2+1)+L[k1]'hk1_lt≤ _a L (k2+1)+L[0]'(by omega):=by
   rw [_e,_a,show L.length - (k2+1)=k1 by omega]
   have hA:L.take (k2+1)=L[0]'(by omega) :: (L.tail).take k2:=by
     cases L with
     | nil => simp at hk1_lt
     | cons a t => simp
   have hB:L.drop k1=L[k1]'hk1_lt :: L.drop (k1+1):=by
     rw [List.drop_eq_getElem_cons hk1_lt]
   rw [hA,hB,List.sum_cons,List.sum_cons]
   suffices h:((L.tail).take k2).sum≤ (L.drop (k1+1)).sum by omega
   have hlen1:((L.tail).take k2).length=k2:=by
     rw [List.length_take,List.length_tail];omega
   have hlen2:(L.drop (k1+1)).length=k2:=by
     rw [length_drop];omega
   apply _aZ (by omega)
   intro i hi;rw [hlen1] at hi;rw [getElem_take,List.getElem_tail,List.getElem_drop]
   exact _af hsort (by omega) (by omega)
 omega

private lemma _M {L:List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk:k≤ L.length) :
   2 * k≤ _e L k:=by
 have hlen:(L.take k).length=k:=by rw [List.length_take,Nat.min_eq_left hk]
 have htake2 : ∀ x ∈ L.take k,2≤ x:=fun x hx => h2 x (List.mem_of_mem_take hx)
 have hsum : ∀ (A:List ℕ),(∀ x ∈ A,2≤ x)→ 2 * A.length≤ A.sum:=by
   intro A hA
   induction A with
   | nil => simp
   | cons a t ih =>
     simp only [List.length_cons,List.sum_cons]
     have:=hA a (by simp)
     have:=ih (fun x hx => hA x (by simp [hx]))
     omega
 have:=hsum (L.take k) htake2;rw [hlen] at this;exact this

private noncomputable def _Z {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_Z p a).card

private lemma _s {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _Z p a↔p.SameCycle a x:=by
 classical
 simp [_Z]

private lemma _cn {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _Z p a :=
 _s.mpr (SameCycle.refl p a)

private lemma _c3 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_Z p a=_Z p b:=by
 ext x
 simp only [_s];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _bC {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_Z p a) (_Z p b):=by
 rw [disjoint_left];intro x ha hb;exact h ((_s.mp ha).trans (_s.mp hb).symm)

private lemma _bF {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_Z p a={a}:=by
 ext x
 simp only [_s,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _av {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_Z p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_s,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _cq {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_cn p a⟩

private lemma _N {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _av hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_bF h]

private lemma _at {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_av h]

private lemma _o {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_c3 h]

private lemma _cu {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_Z p⁻¹ a=_Z p a:=by
   ext x
   simp only [_s]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _aE {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _x {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _a0 {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _R {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _aj {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _A {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(swap a b * p).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 classical
 let q:Perm α := swap a b * p
 have hstep : ∀ u : α,∀ n : ℕ,(∀ k < n,(p ^ k) u≠ p⁻¹ a∧(p ^ k) u≠ p⁻¹ b) →
     (q ^ n) u=(p ^ n) u:=by
   intro u n
   induction n with
   | zero => intro _;rfl
   | succ n ih =>
     intro hr;have ihn:(q ^ n) u=(p ^ n) u:=ih (fun k hk => hr k (Nat.lt_succ_of_lt hk));rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ihn]
     have hna:p ((p ^ n) u)≠ a:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_a0 p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_a0 p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_x p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_x p]
       exact _R h1
   exact _R (by rw [hstep a n hr,hn])
 have hqab:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_x p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_x p]
       exact (_R h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_x p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _R (by rw [hstep b n hr,hn])
 have hclosed : ∀ u,(p.SameCycle a u∨p.SameCycle b u) →
     (p.SameCycle a (q u)∨p.SameCycle b (q u)):=by
   intro u hu;change p.SameCycle a (swap a b (p u))∨p.SameCycle b (swap a b (p u))
   by_cases h1:p u=a
   · rw [h1,swap_apply_left];exact Or.inr (SameCycle.refl p b)
   · by_cases h2:p u=b
     · rw [h2,swap_apply_right];exact Or.inl (SameCycle.refl p a)
     · rw [swap_apply_of_ne_of_ne h1 h2];rcases hu with ha | hb
       · exact Or.inl (sameCycle_apply_right.mpr ha)
       · exact Or.inr (sameCycle_apply_right.mpr hb)
 have hpow : ∀ n : ℕ,p.SameCycle a ((q ^ n) a)∨p.SameCycle b ((q ^ n) a):=by
   intro n
   induction n with
   | zero => exact Or.inl (SameCycle.refl p a)
   | succ n ih => rw [pow_succ',Perm.mul_apply];exact hclosed _ ih
 intro x;constructor
 · intro hx;obtain ⟨n,hn⟩:=hx.exists_nat_pow_eq;rw [← hn];exact hpow n
 · intro hx;rcases hx with ha | hb
   · exact hqa x ha
   · exact hqab.trans (hqb x hb)

private lemma _b9 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (swap a b * p).SameCycle x y↔p.SameCycle x y:=by
 have hfix : ∀ z,p.SameCycle x z→ (swap a b * p) z=p z:=by
   intro z hz;change swap a b (p z)=p z;apply swap_apply_of_ne_of_ne
   · intro h;exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
   · intro h;exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
 have hpow : ∀ k : ℕ,((swap a b * p) ^ k) x=(p ^ k) x:=by
   intro k
   induction k with
   | zero => rfl
   | succ k ih =>
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_R rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _R hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _R (by rw [hpow n,hn])

private lemma _z {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(p * swap a b).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 intro x
 have hconj:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1:(p * (swap a b * p) * p⁻¹).SameCycle a x ↔
     (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_x p]
 rw [h1]
 have hpa:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_A p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_A p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _b8 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (p * swap a b).SameCycle x y↔p.SameCycle x y:=by
 have hconj:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1:(p * (swap a b * p) * p⁻¹).SameCycle x y ↔
     (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_x p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_b9 p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _bt {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_Z (swap a b * p) a=_Z p a ∪ _Z p b:=by
   ext x
   simp only [_s,mem_union];exact _A p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bC hab)]

private lemma _as {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_Z (p * swap a b) a=_Z p a ∪ _Z p b:=by
   ext x
   simp only [_s,mem_union];exact _z p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bC hab)]

private lemma _bS {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_Z (swap a b * p) x=_Z p x:=by
   ext y
   simp only [_s];exact _b9 p ha hb
 simp [oL,horb]

private lemma _bR {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_Z (p * swap a b) x=_Z p x:=by
   ext y
   simp only [_s];exact _b8 p ha hb
 simp [oL,horb]

private def _m {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _a5 {m : ℕ} (p:Perm (Fin m)):_m p 0=0:=rfl

private lemma _L {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _m p i.succ=(p i).succ:=rfl

private lemma _cl {m : ℕ}:_m (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bI {m : ℕ} (p q:Perm (Fin m)):_m (p * q)=_m p * _m q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _cs {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _m (p ^ k)=(_m p) ^ k:=by
 induction k with
 | zero => exact _cl
 | succ k ih => rw [pow_succ,pow_succ,_bI,ih]

private lemma _H {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_m p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _cs,_L] at hk;exact _R (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _R (by rw [← _cs,_L,hk])

private lemma _r {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_m p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_a5 p);exact Fin.succ_ne_zero i this.symm

private lemma _bJ {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_m p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_m p)⁻¹ = _m p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_a5]
   · rw [Perm.inv_eq_iff_eq];simp [_L]
 have hpow : ∀ n : ℤ,(_m p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _L,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_L,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _V {m : ℕ} (p:Perm (Fin m)):oL (_m p) 0=1 :=
 (_N (_m p) 0).mpr (_a5 p)

private lemma _C {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_m p) i.succ=oL p i:=by
 have hbij:_Z (_m p) i.succ=(_Z p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_s,_r]
   · simp only [_s,mem_image,_H,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _cp {m : ℕ} (p:Perm (Fin m)) :
   (_m p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_m p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_a5]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_L]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _J {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_m p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_m p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_L]
 have hqu:q u.succ=0:=by simp [q,t,_a5]
 have hqne : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_L]
 have hstep : ∀ i:Fin m,q.SameCycle i.succ (p i).succ:=by
   intro i
   by_cases hi:i=u
   · rw [hi];refine ⟨(2 : ℕ),?_⟩;rw [zpow_natCast,sq,Perm.mul_apply,hqu,hq0]
   · exact ⟨1,by simp [hqne i hi]⟩
 constructor
 · intro h
   by_contra hne
   have hinv : ∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q v=0→ p.SameCycle a u)∧(∀ j:Fin m,q v=j.succ→ p.SameCycle a j):=by
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;have hau:p.SameCycle a u:=h0 rfl;rw [hq0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact hau.trans ⟨1,rfl⟩⟩
     · intro _ hs;have hai:p.SameCycle a i:=hs i rfl
       by_cases hi:i=u
       · rw [hi,hqu];exact ⟨fun _ => hi ▸ hai,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · rw [hqne i hi]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨1,rfl⟩⟩
   have hinv_back : ∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q⁻¹ v=0→ p.SameCycle a u)∧(∀ j:Fin m,q⁻¹ v=j.succ→ p.SameCycle a j):=by
     have hqinv0:q⁻¹ 0=u.succ:=by rw [Perm.inv_eq_iff_eq];exact hqu.symm
     have hqinvpu:q⁻¹ (p u).succ=0:=by rw [Perm.inv_eq_iff_eq];exact hq0.symm
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;rw [hqinv0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact h0 rfl⟩
     · intro _ hs;have hai:p.SameCycle a i:=hs i rfl
       by_cases hi:i=p u
       · subst hi;rw [hqinvpu]
         exact ⟨fun _ => hai.trans ⟨-1,by simp⟩,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · have hne':p⁻¹ i≠ u:=fun heq => hi (by rw [← heq];simp)
         have hqinv:q⁻¹ i.succ=(p⁻¹ i).succ:=by
           rw [Perm.inv_eq_iff_eq];rw [hqne (p⁻¹ i) hne'];simp
         rw [hqinv]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨-1,rfl⟩⟩
   rcases h with ⟨k,hk⟩
   have hpred : ∀ n : ℤ,
       ((q ^ n) a.succ=0→ p.SameCycle a u) ∧
       (∀ j:Fin m,(q ^ n) a.succ=j.succ→ p.SameCycle a j):=by
     intro n
     induction n using Int.induction_on with
     | zero =>
       simp only [zpow_zero,Perm.coe_one,id_eq]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [Fin.succ_injective _ hj]⟩
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact hinv _ ih.1 ih.2
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       exact hinv_back _ ih.1 ih.2
   exact hne ((hpred k).2 b hk)
 · rintro ⟨k,hk⟩
   have hpow : ∀ n : ℤ,q.SameCycle a.succ ((p ^ n) a).succ:=by
     intro n
     induction n using Int.induction_on with
     | zero => simpa using SameCycle.refl q a.succ
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact ih.trans (hstep ((p ^ (n : ℤ)) a))
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_x] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _ap {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _m p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _m p)⁻¹ = _m p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _aj,hinv_eq,_J,_aj]

private def _j {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _ai {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _j p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_j]

private lemma _ab {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _j p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_j]

private lemma _bT {d₁ d₂ : ℕ} :
   _j (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_j]

private lemma _bz {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _j (p₁ * q₁) (p₂ * q₂)=_j p₁ p₂ * _j q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_j]

private lemma _bf {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_j p₁ p₂)⁻¹ = _j p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _bz,mul_inv_cancel,mul_inv_cancel,_bT])).symm

private lemma _bu {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_j p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_ai,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _bf,_ai,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _c1 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_j p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_ab,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _bf,_ab,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bo {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_j p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bu] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bu p₁ p₂ k a⟩

private lemma _bp {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_j p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_c1] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_c1 p₁ p₂ k a⟩

private lemma _K {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_j p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_bu] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _au {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_j p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_Z (_j p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_Z p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_s,mem_image,_bo];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_s,mem_image];constructor
     · intro hsc;exact absurd hsc (_K p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _aF {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_j p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_Z (_j p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_Z p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_s,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_K p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_s,mem_image,_bp];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _bK {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _a4 {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _c9 {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _y {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
   Transitive x y z ↔ ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),g i=j:=by
 have heq:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({y,z}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · have hx:u=(y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
       rw [hx]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     · exact subset_closure (by simp)
     · exact subset_closure (by simp)
   · exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl | rfl <;> simp)
 change (∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),g i=j)↔_;rw [heq]

private lemma _bm {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
   Transitive x y z ↔
     ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y}:Set (Perm (Fin d))),g i=j:=by
 have heq:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({x,y}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];have hz:z=(x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz;rw [hz]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
   · exact Subgroup.closure_mono (by
       intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg ⊢;tauto)
 simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive,heq]

private lemma _am {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne:a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_x p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_x p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_x p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_x p]
 have hdisj_ra:r.Disjoint ca:=by
   intro x
   by_cases hx:p.SameCycle a x
   · exact Or.inl (hr_a x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hdisj_rb:r.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle b x
   · exact Or.inl (hr_b x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hp_eq:p=ca * cb * r:=by
   have h1:ca * cb=cb * ca:=hdisj_ab.commute;have h2:r * ca=ca * r:=hdisj_ra.commute;have h3:r * cb=cb * r:=hdisj_rb.commute;have h4:ca * cb⁻¹ = cb⁻¹ * ca:=hdisj_ab.inv_right.commute
   calc p=p * (ca⁻¹ * ca) * (cb⁻¹ * cb):=by simp
     _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by
       calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
         = p * ca⁻¹ * (ca * cb⁻¹) * cb:=by simp [mul_assoc]
         _=p * ca⁻¹ * (cb⁻¹ * ca) * cb:=by rw [h4]
         _=(p * ca⁻¹ * cb⁻¹) * (ca * cb):=by simp [mul_assoc]
         _=(p * ca⁻¹ * cb⁻¹) * (cb * ca):=by rw [h1]
         _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by simp [mul_assoc]
     _=r * cb * ca:=rfl
     _=cb * r * ca:=by rw [h3]
     _=cb * (r * ca):=by rw [mul_assoc]
     _=cb * (ca * r):=by rw [h2]
     _=(cb * ca) * r:=by rw [← mul_assoc]
     _=(ca * cb) * r:=by rw [h1]
 have horb_q:_Z q a=_Z p a ∪ _Z p b:=by
   ext x
   simp only [_s,mem_union];exact _A p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_A p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _av hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_bC hab)]
   rfl
 have hdisj_qar:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_A p hab x).mp h))
 have hq_eq:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have hrx:r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx:q.SameCycle a x:=(_A p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_A p hab (p x)).mp h with h1 | h2
       · exact hx.1 (sameCycle_apply_right.mp h1)
       · exact hx.2 (sameCycle_apply_right.mp h2)
     have hqapx:qa (p x)=p x:=cycleOf_apply_of_not_sameCycle hnq
     have hqx:q x=p x:=by
       change swap a b (p x)=p x;apply swap_apply_of_ne_of_ne
       · intro h;exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
       · intro h;exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
     change q x=qa (r x);rw [hrx,hqapx,hqx]
 have hq_ct:q.cycleType={oL p a+oL p b}+r.cycleType:=by
   rw [hq_eq,hdisj_qar.cycleType_mul,hqa_cyc.cycleType,hqa_card]
 have hp_ct:p.cycleType=ca.cycleType+cb.cycleType+r.cycleType:=by
   have hdisj_abr:(ca * cb).Disjoint r:=hdisj_ra.symm.mul_left hdisj_rb.symm;rw [hp_eq,hdisj_abr.cycleType_mul,hdisj_ab.cycleType_mul]
 have hunit : ∀ u:Fin d,
     (p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} ∧
     (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
   intro u
   by_cases hu:p u=u
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_N p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_at hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_aE q;have hple:=_aE p
 have hfix_cnt:(if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
     (d - q.cycleType.sum)=d - p.cycleType.sum:=by
   have h1:q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [hq_ct];simp
   have h2:p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by
     rw [hp_ct];simp [add_assoc]
   have h3:ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=hua.2;have h4:cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=hub.2;omega
 have hrep:Multiset.replicate (d - p.cycleType.sum) 1 =
     (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
     Multiset.replicate (d - q.cycleType.sum) 1:=by
   rw [← hfix_cnt,replicate_add,replicate_add]
   congr 1;congr 1
   · split_ifs <;> simp
   · split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [hrep,hq_ct,hp_ct];have hpair:({oL p a,oL p b}:Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [hpair,← hua.1,← hub.1];simp only [ca,cb];abel

private lemma _X {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_bK];exact _am p hab

private lemma _bk {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases hm1:m=1
 · subst hm1;have hpu:p u=u:=Subsingleton.elim _ _;exact (_N p u).mpr hpu
 · have h2:2≤ m:=by omega
   have hct:p.cycleType={m}:=by
     have h1 : ∀ k ∈ p.cycleType,2≤ k:=fun k hk => two_le_of_mem_cycleType hk
     have hsub:p.cycleType≤ fullCycleType p:=by simp [fullCycleType]
     rw [hp] at hsub;rcases Multiset.le_singleton.mp hsub with h0 | hfull
     · exfalso
       have hsum:(fullCycleType p).sum=m:=by rw [hp];simp
       have hcard:(fullCycleType p).card=1:=by rw [hp];simp
       simp only [fullCycleType,h0,zero_add,sum_zero,Nat.sub_zero,
         card_replicate] at hcard
       omega
     · exact hfull
   have hsupp:p.support.card=m:=by
     rw [← sum_cycleType,hct];simp
   have hsu:p.support=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using hsupp)
   have hne:p u≠ u:=mem_support.mp (hsu ▸ mem_univ u)
   have hcyc:p.IsCycle:=by
     rw [← Equiv.Perm.card_cycleType_eq_one,hct];simp
   have horb:_Z p u=Finset.univ:=by
     ext x
     simp only [_s,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _ba {m : ℕ} (p:Perm (Fin m)) (u:Fin m)
   {k : ℕ} {rest:Multiset ℕ} (h:fullCycleType p=oL p u::ₘk::ₘrest) :
   ∃ v:Fin m,¬ p.SameCycle u v∧oL p v=k:=by
 classical
 by_cases hk1:k=1
 · subst hk1
   have hcnt:(fullCycleType p).count 1=(Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
     have hno1:p.cycleType.count 1=0 :=
       count_eq_zero.mpr (fun h1 => by have:=two_le_of_mem_cycleType h1;omega)
     have hfix_card:(Finset.univ.filter (fun x:Fin m => p x=x)).card=m - p.cycleType.sum:=by
       rw [sum_cycleType]
       have hcompl:(Finset.univ.filter (fun x:Fin m => p x=x))=p.supportᶜ := by
         ext x;simp [mem_support]
       rw [hcompl,Finset.card_compl,Fintype.card_fin]
     simp [fullCycleType,count_add,hno1,hfix_card]
   by_cases hpu:p u=u
   · have hou:oL p u=1:=(_N p u).mpr hpu
     have hge2:1 < (Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
       rw [← hcnt,h,hou];simp
     obtain ⟨v,hv_mem,hvu⟩:=Finset.exists_mem_ne hge2 u;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hvu (hsc.eq_of_left hpu).symm,(_N p v).mpr hv_mem⟩
   · have hge1:0 < (Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
       rw [← hcnt,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     obtain ⟨v,hv_mem⟩:=Finset.card_pos.mp hge1;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem),(_N p v).mpr hv_mem⟩
 · have hk_pos:0 < k:=by
     have hmem:k ∈ fullCycleType p:=by rw [h];simp
     simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,rfl⟩
     · have:=two_le_of_mem_cycleType hct;omega
     · omega
   have hk2:2≤ k:=by omega
   have hct_count : ∀ x,2≤ x→ (fullCycleType p).count x=p.cycleType.count x:=by
     intro x hx
     have hrep:(Multiset.replicate (m - p.cycleType.sum) 1).count x=0 :=
       count_eq_zero.mpr (fun hm => by
         have:=(mem_replicate.mp hm).2;omega)
     simp [fullCycleType,count_add,hrep]
   have hct_def:p.cycleType=p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
     Equiv.Perm.cycleType_def p
   by_cases hkeq:oL p u=k
   · have hpu:p u≠ u:=fun h1 => by have:=(_N p u).mpr h1;omega
     have hge2:2≤ p.cycleType.count k:=by
       rw [← hct_count k hk2,h,hkeq];simp
     rw [hct_def,Multiset.count_map] at hge2
     have hcard_f:1 < (p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
       have hfeq:(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card =
           (Multiset.filter (fun a:Perm (Fin m) => k=a.support.card) p.cycleFactorsFinset.val).card:=by
         change (Multiset.filter (fun c:Perm (Fin m) => c.support.card=k) p.cycleFactorsFinset.val).card=_
         congr 1;apply Multiset.filter_congr;intro c _;exact eq_comm
       omega
     obtain ⟨c,hc_mem,hne_c⟩:=Finset.exists_mem_ne hcard_f (p.cycleOf u);simp only [mem_filter] at hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0 < c.support.card)
     have hcv:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
     have hpv:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
     refine ⟨v,?_,?_⟩
     · intro hsc
       exact hne_c (by rw [← hcv,hsc.cycleOf_eq])
     · rw [_at hpv,hcv,hc_mem.2]
   · have hge1:1≤ p.cycleType.count k:=by
       rw [← hct_count k hk2,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     have hk_mem:k ∈ p.cycleType:=Multiset.count_pos.mp (by omega)
     rw [hct_def,mem_map] at hk_mem;rcases hk_mem with ⟨c,hc_mem,hc_card⟩;have hc_cf:c ∈ p.cycleFactorsFinset:=hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0 < c.support.card)
     have hcv:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
     have hpv:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
     have hov:oL p v=k:=by rw [_at hpv,hcv,hc_card]
     exact ⟨v,fun hsc => hkeq (by rw [_o hsc,hov]),hov⟩

private lemma _W {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_m p)=fullCycleType p+{1}:=by
 have hle:=_aE p;simp only [fullCycleType,_cp]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _F {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_cq p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_N,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,Multiset.count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_bg];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_N p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _at hu_ne];exact ho
       · rw [Perm.mem_support,Perm.cycleOf_apply_self];exact hu_ne
     · rintro ⟨c,⟨hc_mem,hc_card⟩,hu_in⟩
       have hcu:c u=p u:=(p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
       have hu_ne:p u≠ u:=by rw [← hcu];exact Perm.mem_support.mp hu_in
       have hc_eq:p.cycleOf u=c:=by
         have h1:p.cycleOf u ∈ p.cycleFactorsFinset :=
           p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
         by_contra hne
         have hd:=p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u;rcases hd with h0 | h0
         · rw [Perm.cycleOf_apply_self] at h0;exact hu_ne h0
         · exact Perm.mem_support.mp hu_in h0
       rw [_at hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _k {d m : ℕ} {p:Perm (Fin d)}
   (hm:m ∈ fullCycleType p) : ∃ u:Fin d,oL p u=m:=by
 classical
 have hpos:0 < (fullCycleType p).count m:=Multiset.count_pos.mpr hm
 have hm_pos:0 < m:=by
   by_contra h0
   have hm0:m=0:=by omega
   subst hm0;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard:0 < (Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
   rw [← _F];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _by {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← Multiset.count_pos];have h1:=_F p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _a8 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_j p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm:m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p:Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType hct;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_F,_F,_F]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_j p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_au]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_aF]
       constructor
       · intro hj;right;exact ⟨j,hj,rfl⟩
       · rintro (⟨k,_,hkeq⟩ | ⟨k,hk,hkeq⟩)
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have hdisj:Disjoint
       ((Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j))):=by
     rw [disjoint_left];intro x hx1 hx2;rcases mem_image.mp hx1 with ⟨i,_,rfl⟩;rcases mem_image.mp hx2 with ⟨j,_,heq⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
   rw [hpart,Finset.card_union_of_disjoint hdisj,
     Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _bZ {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_j x₁ x₂ * swap j₁ j₂) * (_j y₁ y₂ * swap i₁ i₂) * _j z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm:swap j₁ j₂ * _j y₁ y₂ = _j y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_ai]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_ab y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_ai]
   | inr b =>
     simp only [Perm.mul_apply,_ab]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_ai y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_ab]
 calc (_j x₁ x₂ * swap j₁ j₂) * (_j y₁ y₂ * swap i₁ i₂) * _j z₁ z₂
     = _j x₁ x₂ * (swap j₁ j₂ * _j y₁ y₂) * swap i₁ i₂ * _j z₁ z₂ := by group
   _=_j x₁ x₂ * (_j y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _j z₁ z₂ := by rw [hcomm]
   _=_j x₁ x₂ * _j y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _j z₁ z₂ := by group
   _=_j x₁ x₂ * _j y₁ y₂ * _j z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_j (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_bz,_bz]
   _=1:=by rw [hxyz₁,hxyz₂,_bT]

private lemma _c0 {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_j x₁ x₂ * swap j₁ j₂) (_j y₁ y₂ * swap i₁ i₂) (_j z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_bZ hxyz₁ hxyz₂ u₁ u₂;rw [_y hxyz'];set y':=_j y₁ y₂ * swap i₁ i₂;set z':=_j z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_j y₁ y₂).SameCycle i₁ i₂ := _K y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_j y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_j y₁ y₂).SameCycle i₁ a
     · have hb1:(_j y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_z (_j y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_z (_j y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_j y₁ y₂).SameCycle i₂ a
       · have hb2:(_j y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_z (_j y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_z (_j y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_b8 (_j y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_y hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_bo y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_ai z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_x] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_y hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_bp y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_ab z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_x] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _j y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_ab]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b => exact hreach_inl a b
   | inr b =>
     rcases hreach_inl a u₁ with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inr (y₂ u₂) b with ⟨g2,hg2,heq2⟩
     exact ⟨g2 * gb * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,
         heqb,heq2]⟩
 | inr a =>
   cases sq with
   | inr b => exact hreach_inr a b
   | inl b =>
     rcases hreach_inr a (y₂ u₂) with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inl u₁ b with ⟨g2,hg2,heq2⟩
     have hbinv:gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr heqb.symm
     exact ⟨g2 * gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,hbinv,
         show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl,heq2]⟩

private lemma _cv {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_m x * ty;let y':=_m y * t;let z':=_m z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL z' e.succ=oL z e∧(∀ f:Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:_m y * t=ty * _m y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_a5,_L]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_a5,_L]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_L,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_m x * ty * (_m y * t) * _m z:=rfl
     _=_m x * ty * (ty * _m y) * _m z:=by rw [hty_conj]
     _=_m x * (ty * ty) * _m y * _m z:=by group
     _=_m x * _m y * _m z:=by simp [ty]
     _=_m (x * y * z):=by rw [← _bI,← _bI]
     _=1:=by rw [hxyz,_cl]
 have htr':Transitive x' y' z':=by
   rw [_y hmul];have htr_yz:=(_y hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0y:y' 0=(y u).succ:=by simp [y',t,_L]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau:a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_a5,_L]⟩
     · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_L]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_a0 g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_m x).SameCycle (y u).succ 0:=_r x (y u);have hny : ¬ (_m y).SameCycle u.succ 0:=_r y u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_X (_m x) hnx;rw [_W,_C,_V] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_X (_m y) hny;rw [_W,_C,_V] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'=fullCycleType z+{1}:=_W z
 have hy_sc0:y'.SameCycle u.succ 0 :=
   (_z (_m y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=oL y u+1:=by
   rw [← _o hy_sc0,_as (_m y) hny,_C,_V]
 have hoL_z0:oL z' 0=1:=_V z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_m y).SameCycle u.succ e.succ:=fun h =>
     hne ((_H y u e).mp h)
   have h2 : ¬ (_m y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _r y e h.symm
   refine ⟨by rw [_bR (_m y) h1 h2,_C],fun hsc => ?_⟩
   rcases (_z (_m y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_m y).SameCycle u.succ e.succ:=(_H y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_z (_m y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _o hsc,_as (_m y) hny,_C,_V,
     _o hse]
 · intro e;exact ⟨_C z e,fun f => _H z e f⟩

private lemma _ce {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_m x * ty;let y':=_m y;let z':=t * _m z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _m y=_m y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_a5,_L]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_a5,_L]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_L,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_m x * (ty * _m y) * (t * _m z):=by simp [x',y',z',mul_assoc]
     _=_m x * (_m y * t) * (t * _m z):=by rw [hty_conj]
     _=_m x * _m y * (t * t) * _m z:=by group
     _=_m x * _m y * _m z:=by simp [t]
     _=_m (x * y * z):=by rw [← _bI,← _bI]
     _=1:=by rw [hxyz,_cl]
 have htr':Transitive x' y' z':=by
   rw [_y hmul];have htr_yz:=(_y hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_a5]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_L,_a5,haz]⟩
     · have hne:(z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_L,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_a0 g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_m x).SameCycle (y u).succ 0:=_r x (y u);have hnz : ¬ (_m z).SameCycle u.succ 0:=_r z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_X (_m x) hnx;rw [_W,_C,_V] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_W y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_am (_m z) hnz;rw [_W,_C,_V] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_A (_m z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_V y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _o hz_sc0,_bt (_m z) hnz,_C,_V]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_m z).SameCycle u.succ e.succ:=fun h =>
     hne ((_H z u e).mp h)
   have h2 : ¬ (_m z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _r z e h.symm
   refine ⟨by rw [_bS (_m z) h1 h2,_C],fun hsc => ?_⟩
   rcases (_A (_m z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_m z).SameCycle u.succ e.succ:=(_H z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_A (_m z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _o hsc,_bt (_m z) hnz,_C,_V,
     _o hse]
 · intro e;exact ⟨_C y e,fun f => _H y e f⟩

private lemma _ct {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ):=by
 intro t x' y' z'
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=t * _m x * (t * t) * _m y * _m z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_m x * _m y * _m z) * t:=by simp [t,mul_assoc]
     _=t * _m (x * y * z) * t:=by rw [← _bI,← _bI]
     _=1:=by rw [hxyz,_cl,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_y hmul];have htr_yz:=(_y hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_a5]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_L,_a5,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_L,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_a5,_L]⟩
       · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_L]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_a0 g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_m y).SameCycle u.succ 0:=_r y u;have hnz : ¬ (_m z).SameCycle u.succ 0:=_r z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _m x * t⁻¹ by rw [← htinv],_bK,_W]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_am (_m y) hny;rw [_W,_C,_V] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_X (_m z) hnz;rw [_W,_C,_V] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_m y).SameCycle u.succ e.succ:=fun h =>
     hne ((_H y u e).mp h)
   have h2 : ¬ (_m y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _r y e h.symm
   refine ⟨by rw [_bS (_m y) h1 h2,_C],fun hsc => ?_⟩
   rcases (_A (_m y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_m y).SameCycle u.succ e.succ:=(_H y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_A (_m y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _o hsc,_bt (_m y) hny,_C,_V,
     _o hse]
 · intro e hne
   have h1 : ¬ (_m z).SameCycle u.succ e.succ:=fun h =>
     hne ((_H z u e).mp h)
   have h2 : ¬ (_m z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _r z e h.symm
   refine ⟨by rw [_bR (_m z) h1 h2,_C],fun hsc => ?_⟩
   rcases (_z (_m z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_m z).SameCycle u.succ e.succ:=(_H z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_z (_m z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _o hsc,_as (_m z) hnz,_C,_V,
     _o hse]

private def _g (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _a9 {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_g d b c):_g d' b c:=by
 subst h;exact ht

private lemma _aa {d : ℕ} {b c:Multiset ℕ}
   (ht:_g d b c):_g d c b:=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
     rcases hs with hs | hs | hs <;> rw [hs]
     · exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨p,hp,hij⟩;exact ⟨p,hsub hp,hij⟩
 have hzi:z⁻¹ = x * y:=by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz,one_mul]
     _=x * y:=by group
 have hface_iff : ∀ w:Fin d,x⁻¹.SameCycle g (z⁻¹ w)↔x.SameCycle g (y w):=by
   intro w;rw [_aj,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv:oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_s];exact _aj x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_a4,hfx,add_comm]
 · rw [_a4,hfz]
 · rw [_a4,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_aj z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_aj y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _ci:_g 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_bF (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _cj (r : ℕ) :
   ∀ {d k s1 s2 : ℕ} {b c:Multiset ℕ},
   k≤ d →
   (∃ (x y z:Perm (Fin d)) (g u:Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     (∀ v:Fin d,∃ w:Fin d,y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v:Fin d,∃ w:Fin d,z.SameCycle v w∧x.SameCycle g (y w))) →
   ∃ (x y z:Perm (Fin (d+r))) (g u:Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     (∀ v:Fin (d+r),∃ w:Fin (d+r),y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v:Fin (d+r),∃ w:Fin (d+r),z.SameCycle v w∧x.SameCycle g (y w)):=by
 induction r with
 | zero => intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _ct hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_m x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _m x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _m x * t⁻¹) ^ n=t * (_m x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _m x * t⁻¹) ^ n=t * (_m x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_Z x' g').card=(_Z (_m x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_s] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_s] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_s,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_C,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _m x * t)=_;rw [hfx',hfx]
     have hrep:Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy'':fullCycleType y'=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy'
     have h1:fullCycleType y'+{s1+r}=(s1+(r+1))::ₘb+{s1+r}:=by
       rw [hfy',show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hfz'':fullCycleType z'=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz'
     have h1:fullCycleType z'+{s2+r}=(s2+(r+1))::ₘc+{s2+r}:=by
       rw [hfz',show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hy_face_lift : ∀ e:Fin (d+r),x.SameCycle g (y e)→ x'.SameCycle g' (y' e.succ):=by
     intro e he;rw [hsc_x']
     have h1:t g'=g.succ:=by simp [g',t]
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_L]
     rw [h1,h2,_bJ];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_a5]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_a5]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_ap y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_ap y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_J z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_J z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _Y {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_g d b ((y0 - m)::ₘc)) :
   _g (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _k hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _o hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _o hu_face,hgoL]
 rcases _ce hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_m x * swap (y u).succ (0:Fin (d+1));let y1:=_m y;let z1:=swap u.succ (0:Fin (d+1)) * _m z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_J x (y u) g (y u)).mpr hu_face;rw [_o hsc_gu];have hns : ¬ (_m x).SameCycle (y u).succ 0:=_r x (y u);have ho:=_as (_m x) hns;rw [_C,_V,hxu_oL,hk_eq] at ho;exact ho
 have hfx1':fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL,hk_eq] at hfx1
   have h1:fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1]
     have hrep:d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
     rw [hrep];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hfy1':fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1':fullCycleType z1=(y0 - m+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h1:fullCycleType z1+{y0 - m}=(y0 - m+1)::ₘc+{y0 - m}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hx1_g0:x1.SameCycle g1 0:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_J x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_a5]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_a5] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_bJ y e w).mpr hw1,
       by simpa [y1,_L] using (_J x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_a5] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_ap z u e w).mpr hw1,
       by simpa [y1,_L] using (_J x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _cj (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim:d+1+(m - 1)=d+m:=by omega
 have h1m:1+(m - 1)=m:=by omega
 have hy0m:y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _a9 hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _cm {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
   (ht:_g d b c) :
   _g (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
 by_cases hg1:g=1
 · subst hg1;simp only [mul_one,one_mul,Multiset.map_id'];exact ht
 have hg2:2≤ g:=by omega
 rcases ht with ⟨x,y,z,gf,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 let z0:Fin g:=⟨0,by omega⟩
 let glast:Fin g:=⟨g - 1,by omega⟩
 have hnot0 : ¬ (0 < z0.val):=by change ¬ (0 < 0);omega
 have hnot_glast : ¬ (glast.val+1 < g):=by change ¬ (g - 1+1 < g);omega
 let Xp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if p.2=z0 then (x p.1,z0) else p
     invFun:=fun p => if p.2=z0 then (x⁻¹ p.1,z0) else p
     left_inv:=fun ⟨e,k⟩ => by by_cases hk:k=z0 <;> simp [hk]
     right_inv:=fun ⟨e,k⟩ => by by_cases hk:k=z0 <;> simp [hk] }
 let Yp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (y p.1,z0)
     invFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (y⁻¹ p.1,glast)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_a0,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_x,hkz] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_a0,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_x,hkl] }
 have hXYZ:Xp * Yp * Zp=1:=by
   apply Equiv.ext;rintro ⟨e,k⟩;change Xp (Yp (Zp (e,k)))=(e,k)
   by_cases hk:0 < k.val
   · have hZp_v:Zp (e,k)=(e,⟨k.val - 1,by omega⟩):=by simp [Zp,hk]
     have hlt:k.val - 1+1 < g:=by omega
     have hkeq:(⟨k.val - 1+1,hlt⟩:Fin g)=k:=Fin.ext (by change k.val - 1+1=k.val;omega)
     have hYp_v:Yp (e,⟨k.val - 1,by omega⟩)=(e,k):=by
       change (if h:k.val - 1+1 < g then (e,⟨k.val - 1+1,h⟩) else (y e,z0))=(e,k);rw [dif_pos hlt,hkeq]
     have hne0:k≠ z0:=fun h => by have:=congrArg Fin.val h;change k.val=0 at this;omega
     have hXp_v:Xp (e,k)=(e,k):=by simp [Xp,hne0]
     rw [hZp_v,hYp_v,hXp_v]
   · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
     have hZp_v:Zp (e,k)=(z e,glast):=by simp [Zp,hk]
     have hYp_v:Yp (z e,glast)=(y (z e),z0):=by
       change (if h:glast.val+1 < g then (z e,⟨glast.val+1,h⟩) else (y (z e),z0))=_;rw [dif_neg hnot_glast]
     have hXp_v:Xp (y (z e),z0)=(x (y (z e)),z0):=by simp [Xp]
     have hxyz_e:x (y (z e))=e:=by
       have:=congrArg (fun p:Perm (Fin d) => p e) hxyz;simpa [Perm.mul_apply] using this
     rw [hZp_v,hYp_v,hXp_v,hxyz_e,hkz]
 have hYp_pow : ∀ (e:Fin d) (j : ℕ) (hj:j < g),(Yp ^ j) (e,z0)=(e,⟨j,hj⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [z0]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     simp only [Yp,Equiv.coe_fn_mk,hj,↓reduceDIte]
 have hYp_g : ∀ e:Fin d,(Yp ^ g) (e,z0)=(y e,z0):=by
   intro e
   have hpow:Yp ^ g=Yp * Yp ^ (g - 1):=by rw [← pow_succ',Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply,hYp_pow e (g - 1) (by omega)]
   have hnot : ¬ (g - 1+1 < g):=by omega
   simp only [Yp,Equiv.coe_fn_mk,hnot,↓reduceDIte]
 have hYp_mg : ∀ (e:Fin d) (n : ℤ),(Yp ^ (n * (g : ℤ))) (e,z0)=((y ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1:((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hYp_g ((y ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_x]
 have hZp_pow_down : ∀ (e:Fin d) (j : ℕ),j < g→ (Zp ^ j) (e,glast)=(e,⟨g - 1 - j,by omega⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [glast]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     have hpos:0 < g - 1 - j:=by omega
     simp only [Zp,Equiv.coe_fn_mk,hpos,↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1=g - 1 - (j+1);omega))
 have hZp_g : ∀ e:Fin d,(Zp ^ g) (e,z0)=(z e,z0):=by
   intro e
   have hpow:Zp ^ g=Zp ^ (g - 1) * Zp:=by rw [← pow_succ,Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply]
   have hz_step:Zp (e,z0)=(z e,glast):=by
     simp only [Zp,Equiv.coe_fn_mk,hnot0,↓reduceDIte]
   rw [hz_step,hZp_pow_down (z e) (g - 1) (by omega)]
   exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1)=0;omega))
 have hZp_mg : ∀ (e:Fin d) (n : ℤ),(Zp ^ (n * (g : ℤ))) (e,z0)=((z ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1:((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hZp_g ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_x]
 have hYp_sc_k : ∀ (e:Fin d) (k:Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,glast) (e,k):=fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ),by
     rw [zpow_natCast]
     have h:=hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq:(⟨g - 1 - (g - 1 - k.val),by omega⟩:Fin g)=k:=Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
     simpa [heq] using h⟩
 have hYp_sc_iff : ∀ (e1 e2:Fin d) (k1 k2:Fin g),Yp.SameCycle (e1,k1) (e2,k2)↔y.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hred:Yp.SameCycle (e1,k1) (e2,k2)↔Yp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
      fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq:m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0:0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg:r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hYp_mg] at hm;have hrn:r=(r.toNat : ℤ):=(Int.toNat_of_nonneg hr0).symm
     rw [hrn,zpow_natCast,hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
     have h1:(y ^ q) e1=e2:=congrArg Prod.fst hm;exact ⟨q,h1⟩
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hYp_mg,hn]⟩
 have hZp_sc_iff : ∀ (e1 e2:Fin d) (k1 k2:Fin g),Zp.SameCycle (e1,k1) (e2,k2)↔z.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hsc0 : ∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,z0) (e,k):=fun e k =>
     (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
   have hred:Zp.SameCycle (e1,k1) (e2,k2)↔Zp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
      fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq:m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0:0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg:r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hZp_mg] at hm
     by_cases hr_zero:r=0
     · rw [hr_zero,zpow_zero,Perm.coe_one,id_eq] at hm;exact ⟨q,congrArg Prod.fst hm⟩
     · have hr1:r=(r.toNat - 1 : ℕ)+1:=by omega
       have hr_lt:r.toNat - 1 < g:=by omega
       rw [hr1,zpow_add_one,Perm.mul_apply] at hm
       have hz_s:Zp ((z ^ q) e1,z0)=(z ((z ^ q) e1),glast):=by simp [Zp,z0]
       rw [hz_s,zpow_natCast,hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm;have h2:=congrArg (fun p:Fin d × Fin g => p.2.val) hm;simp [z0] at h2;omega
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hZp_mg,hn]⟩
 have hXp_pow : ∀ (e:Fin d) (n : ℤ),(Xp ^ n) (e,z0)=((x ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       zpow_add,zpow_one,Perm.mul_apply]
     simp [Xp]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [Perm.inv_eq_iff_eq];simp [Xp]
 have hXp_sc0 : ∀ (e1 e2:Fin d) (k:Fin g),Xp.SameCycle (e1,z0) (e2,k)↔k=z0∧x.SameCycle e1 e2:=by
   intro e1 e2 k;constructor
   · rintro ⟨n,hn⟩;rw [hXp_pow] at hn
     exact ⟨(congrArg Prod.snd hn).symm,⟨n,congrArg Prod.fst hn⟩⟩
   · rintro ⟨rfl,⟨n,hn⟩⟩;exact ⟨n,by rw [hXp_pow,hn]⟩
 have hXp_fix : ∀ (e:Fin d) (k:Fin g),k≠ z0→ Xp (e,k)=(e,k):=fun e k hk => by simp [Xp,hk]
 let φ : Fin d × Fin g ≃ Fin (d * g):=finProdFinEquiv
 let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
   MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext;intro u;simp [Equiv.permCongr_apply])
 have hΦ_apply : ∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),Φ P (φ u) = φ (P u):=fun P u => by
   simp [Φ,Equiv.permCongr_apply]
 let X := Φ Xp;let Y := Φ Yp;let Z := Φ Zp
 have hXYZ':X * Y * Z=1:=by
   change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,hXYZ,map_one]
 have htr':Transitive X Y Z:=by
   rw [_y hXYZ'];have htr_yz:=(_y hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
   have hY_mem:Y ∈ G:=subset_closure (by simp)
   have hZ_mem:Z ∈ G:=subset_closure (by simp)
   have hlift_k : ∀ (e:Fin d) (k:Fin g),∃ p ∈ G,p (φ (e,z0)) = φ (e,k):=fun e k =>
     ⟨Y ^ k.val,G.pow_mem hY_mem _,by
       change (Φ Yp ^ k.val) (φ (e,z0)) = φ (e,k)
       rw [← map_pow,hΦ_apply,hYp_pow e k.val k.isLt]⟩
   have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ e:Fin d,∃ p ∈ G,p (φ (e,z0)) = φ (p0 e,z0):=by
     intro p0 hp0
     induction hp0 using closure_induction with
     | mem s hs =>
       intro e;rcases hs with rfl | rfl
       · exact ⟨Y ^ g,G.pow_mem hY_mem _,by
           change (Φ Yp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hYp_g]⟩
       · exact ⟨Z ^ g,G.pow_mem hZ_mem _,by
           change (Φ Zp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hZp_g]⟩
     | one => intro e;exact ⟨1,G.one_mem,rfl⟩
     | mul a b _ _ iha ihb =>
       intro e;rcases ihb e with ⟨pb,hpb,hb⟩;rcases iha (b e) with ⟨pa,hpa,ha⟩
       exact ⟨pa * pb,G.mul_mem hpa hpb,by rw [Perm.mul_apply,hb,ha];rfl⟩
     | inv a _ iha =>
       intro e;rcases iha (a⁻¹ e) with ⟨pa,hpa,ha⟩;refine ⟨pa⁻¹,G.inv_mem hpa,?_⟩;rw [Perm.inv_eq_iff_eq];simpa using ha.symm
   intro i j;rcases φ.surjective i with ⟨⟨ei,ki⟩,rfl⟩;rcases φ.surjective j with ⟨⟨ej,kj⟩,rfl⟩;rcases hlift_k ei ki with ⟨p1,hp1,h1⟩;rcases htr_yz ei ej with ⟨p0,hp0,h0⟩;rcases hlift_yz p0 hp0 ei with ⟨p2,hp2,h2⟩;rcases hlift_k ej kj with ⟨p3,hp3,h3⟩;refine ⟨p3 * p2 * p1⁻¹,G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1),?_⟩;rw [Perm.mul_apply,Perm.mul_apply,Perm.inv_eq_iff_eq.mpr h1.symm,h2,h0,h3]
 have hsc_congr : ∀ (P:Perm (Fin d × Fin g)) (u v:Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v)↔P.SameCycle u v:=by
   intro P u v;constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply,hn]
 have hoL_congr : ∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),
     oL (Φ P) (φ u)=oL P u:=by
   intro P u;simp only [oL];refine card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha;rw [_s] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_s,hsc_congr];exact _s.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_Z Yp (e,k)=_Z y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_s,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_Z Zp (e,k)=_Z z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_s,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_s,hXp_sc0] at h;exact _s.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_s,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_s.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_s.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_N Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0:m=0
   · subst hm0
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _k h with ⟨u,hu⟩;exact (_cq _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _k hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _cq p u
       exact (Nat.mul_pos (by omega:0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_F]
   have hcard_eq:(Finset.univ.filter (fun u:Fin (d * g) => oL (Φ P) u=m)).card =
       (Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=m)).card:=by
     refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu;rw [mem_filter] at hu ⊢;refine ⟨mem_univ _,?_⟩;have h1:=hoL_P (φ.symm u).1 (φ.symm u).2;rw [Prod.mk.eta] at h1;rw [← h1,← hoL_congr,Equiv.apply_symm_apply];exact hu.2
     · intro u1 _ u2 _ h;exact φ.symm.injective h
     · intro v hv;rw [mem_filter] at hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [mem_filter];refine ⟨mem_univ _,?_⟩;rw [hoL_congr,hoL_P];exact hv.2
   rw [hcard_eq]
   by_cases hdvd:g ∣ m
   · rcases hdvd with ⟨q,rfl⟩
     have hfilt:Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=g * q) =
         (Finset.univ.filter (fun e:Fin d => oL p e=q)) ×ˢ Finset.univ:=by
       ext ⟨e,k⟩;simp [Nat.mul_right_inj (by omega:g≠ 0)]
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _F]
     have hcnt:((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp:Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0:((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx':fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add:fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0:m=0
     · subst hm0
       have h1:(fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h => by
         rcases _k h with ⟨u,hu⟩;exact (_cq _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,Multiset.count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _k h with ⟨u,hu⟩;exact (_cq _ u).ne' hu)
       rw [h1,h2]
     have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_F,count_add,mul_add,_F]
     have hcard_eq:(Finset.univ.filter (fun u:Fin (d * g) => oL X u=m)).card =
         (Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=m)).card:=by
       refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu;rw [mem_filter] at hu ⊢
         exact ⟨mem_univ _,by rw [← hoL_congr];simpa using hu.2⟩
       · intro u1 _ u2 _ h;exact φ.symm.injective h
       · intro v hv;rw [mem_filter] at hv
         exact ⟨φ v,mem_filter.mpr ⟨mem_univ _,by rw [hoL_congr];exact hv.2⟩,φ.symm_apply_apply v⟩
     rw [hcard_eq]
     by_cases hm1:m=1
     · subst hm1
       have hpart:Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=1) =
           ((Finset.univ.filter (fun e:Fin d => oL x e=1)) ×ˢ ({z0}:Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,mem_union,Finset.mem_product,
           Finset.mem_singleton,Finset.mem_erase]
         by_cases hk:k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         Multiset.count_replicate_self,one_mul]
       rw [disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,Finset.mem_singleton,Finset.mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt:Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e:Fin d => oL x e=m)) ×ˢ ({z0}:Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,Finset.mem_product,Finset.mem_singleton]
         by_cases hk:k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,Multiset.count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← replicate_add]
   congr 1
   have hkd:b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx:(fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aE x;omega
     rw [hsumx] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have:d - (b.card+c.card - 1)+d * (g - 1)=d * g - (b.card+c.card - 1):=by
     have hdg:d+d * (g - 1)=d * g:=by
       calc d+d * (g - 1)=d * 1+d * (g - 1):=by ring
         _=d * (1+(g - 1)):=by rw [← Nat.mul_add]
         _=d * g:=by congr 1;omega
     omega
   rw [this]
 have hcard_map:(b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 refine ⟨X,Y,Z,φ (gf,z0),hXYZ',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hcard_map,hoL_congr,hoL_X0,hgoL]
 · rw [hcard_map];exact hfx'
 · rw [← hfy];exact hmap_fct Yp y hoL_Y
 · rw [← hfz];exact hmap_fct Zp z hoL_Z
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hyf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw:Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h:glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hzf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw:Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h:glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩

private lemma _aK {d xb yc : ℕ} {b c:Multiset ℕ}
   (hb3:3≤ b.card) (hc3:3≤ c.card)
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ x ∈ c,0 < x)
   (hbsum:b.sum=d) (hcsum:c.sum=d)
   (hg1:(b+c).gcd=1) (hle:b.card+c.card - 1≤ d)
   (hxb_in:xb ∈ b) (hxb_b : ∀ y ∈ b,xb≤ y) (hxb_c : ∀ y ∈ c,xb≤ y)
   (hyc_in:yc ∈ c) (hxb_lt:xb < yc) :
   ∃ y ∈ c,xb < y ∧
     ((b.erase xb)+((y - xb)::ₘ(c.erase y))).gcd * (b.card+c.card - 2)≤ d - xb:=by
 set b_rest:=b.erase xb
 have hbr_sum:b_rest.sum=d - xb:=by
   have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_rest];omega
 have hbr_card:b_rest.card=b.card - 1:=card_erase_of_mem hxb_in;set c1:=(yc - xb)::ₘ(c.erase yc);set g1:=(b_rest+c1).gcd
 by_cases h1:g1 * (b.card+c.card - 2)≤ d - xb
 · exact ⟨yc,hyc_in,hxb_lt,h1⟩
 · have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
     _aC (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2:2≤ g1:=by
     have hg1_pos:0 < g1:=_ar (by simp [c1]) (fun z hz => by
       rcases mem_add.mp hz with h | h
       · exact hbpos z (mem_of_mem_erase h)
       · rcases mem_cons.mp h with rfl | h'
         · omega
         · exact hcpos z (mem_of_mem_erase h'))
     by_contra hlt;have hg1_1:g1=1:=by omega
     rw [hg1_1,one_mul] at h1;omega
   have hce_ne:c.erase yc≠ 0:=by
     intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hyc_in] at this;simp at this;omega
   rcases exists_mem_of_ne_zero hce_ne with ⟨y2,hy2_er⟩;have hy2_in:y2 ∈ c:=mem_of_mem_erase hy2_er;have hg1_dvd_br : ∀ z ∈ b_rest,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
   have hg1_dvd_c1 : ∀ z ∈ c.erase yc,g1 ∣ z:=fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
   have hg1_dvd_sub1:g1 ∣ yc - xb:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have hg1_ndvd_xb : ¬ g1 ∣ xb:=by
     intro hdvd
     have hdvd_yc:g1 ∣ yc:=by
       have:yc=(yc - xb)+xb:=by omega
       rw [this];exact Nat.dvd_add hg1_dvd_sub1 hdvd
     have hall : ∀ z ∈ b+c,g1 ∣ z:=by
       intro z hz;rcases mem_add.mp hz with h | h
       · by_cases hzx:z=xb;rwa [hzx];exact hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h)
       · by_cases hzy:z=yc;rwa [hzy];exact hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h)
     have h1':g1 ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr hall
     rw [hg1] at h1';have:=Nat.le_of_dvd (by decide) h1';omega
   have hxb_lt2:xb < y2:=by
     have hle2:xb≤ y2:=hxb_c y2 hy2_in;have hne2:y2≠ xb:=fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er);omega
   set c2:=(y2 - xb)::ₘ(c.erase y2);set g2:=(b_rest+c2).gcd
   by_cases h2:g2 * (b.card+c.card - 2)≤ d - xb
   · exact ⟨y2,hy2_in,hxb_lt2,h2⟩
   · exfalso
     have hg2_ge2:2≤ g2:=by
       have hg2_pos:0 < g2:=_ar (by simp [c2]) (fun z hz => by
         rcases mem_add.mp hz with h | h
         · exact hbpos z (mem_of_mem_erase h)
         · rcases mem_cons.mp h with rfl | h'
           · omega
           · exact hcpos z (mem_of_mem_erase h'))
       by_contra hlt;have hg2_1:g2=1:=by omega
       rw [hg2_1,one_mul] at h2;omega
     have hg2_dvd_br : ∀ z ∈ b_rest,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
     have hg2_dvd_c2 : ∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
     have hcop:Nat.Coprime g1 g2:=by
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_co hyc_in hy2_er))
       have hp_xb:p ∣ xb:=by
         have hsub:p ∣ yc - xb:=dvd_trans hp1 hg1_dvd_sub1
         have:xb=yc - (yc - xb):=by omega
         rw [this];exact Nat.dvd_sub hp_yc hsub
       have hall : ∀ z ∈ b+c,p ∣ z:=by
         intro z hz;rcases mem_add.mp hz with h | h
         · by_cases hzx:z=xb;rwa [hzx];exact dvd_trans hp1 (hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h))
         · by_cases hzy:z=yc;rwa [hzy];exact dvd_trans hp1 (hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h))
       rw [← hg1];exact Multiset.dvd_gcd.mpr hall
     have hbr_ge:b_rest.card * (g1 * g2)≤ b_rest.sum:=by
       apply _b;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card:c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [card_erase_of_mem hy2_er,card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge:c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _b;intro z hz;have hz1:z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc:z ∈ c:=mem_of_mem_erase hz1
       have hz2:z ∈ c.erase y2:=by
         have h1':=cons_erase hy2_er;have h2':=cons_erase hyc_in
         have h3':c=y2::ₘyc::ₘc_rem:=by
           rw [← h2',← h1',cons_swap]
         have h4':c.erase y2=yc::ₘc_rem:=by rw [h3',Multiset.erase_cons_head]
         rw [h4'];exact mem_cons_of_mem hz
       exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
     have hcr_sum_le:c_rem.sum+2≤ d - xb:=by
       have h1':=congrArg Multiset.sum (cons_erase hy2_er);have h2':=congrArg Multiset.sum (cons_erase hyc_in);rw [hcsum,sum_cons] at h2';rw [sum_cons] at h1';have hyc_pos:=hcpos yc hyc_in;dsimp only [c_rem];omega
     have hsum_ineq:(b.card+c.card - 3) * (g1 * g2)+2≤ 2 * (d - xb):=by
       have hA:(b.card - 1) * (g1 * g2)≤ d - xb:=by rwa [hbr_card,hbr_sum] at hbr_ge
       have hB:(c.card - 2) * (g1 * g2)+2≤ d - xb:=by
         rw [hcr_card] at hcr_ge;omega
       have hC:(b.card+c.card - 3) * (g1 * g2)=(b.card - 1) * (g1 * g2)+(c.card - 2) * (g1 * g2):=by
         rw [← Nat.add_mul];congr 1;omega
       omega
     have hne_g:g1≠ g2:=by
       intro heq
       have:g1 ∣ Nat.gcd g1 g1:=by rw [Nat.gcd_self]
       rw [Nat.Coprime,← heq] at hcop;rw [hcop] at this
       have:=Nat.le_of_dvd (by decide) this;omega
     set mn:=min g1 g2
     have hmn_pos:0 < mn:=by omega
     have h3mn:3 * mn≤ g1 * g2:=by
       by_cases hle':g1≤ g2
       · have hmn_eq:mn=g1:=min_eq_left hle'
         have hg2_3:3≤ g2:=by omega
         rw [hmn_eq,mul_comm 3 g1];exact Nat.mul_le_mul_left g1 hg2_3
       · have hmn_eq:mn=g2:=min_eq_right (le_of_not_ge hle')
         have hg1_3:3≤ g1:=by omega
         rw [hmn_eq];exact Nat.mul_le_mul_right g2 hg1_3
     have hmn_lt:d - xb < mn * (b.card+c.card - 2):=by
       by_cases hle':g1≤ g2
       · have hmn_eq:mn=g1:=min_eq_left hle';rw [hmn_eq];omega
       · have hmn_eq:mn=g2:=min_eq_right (le_of_not_ge hle');rw [hmn_eq];omega
     have hcontra:3 * mn * (b.card+c.card - 3) < 2 * mn * (b.card+c.card - 2):=by
       have hL:(b.card+c.card - 3) * (3 * mn)≤ (b.card+c.card - 3) * (g1 * g2) :=
         Nat.mul_le_mul_left _ h3mn
       have hL':3 * mn * (b.card+c.card - 3)=(b.card+c.card - 3) * (3 * mn):=by ring
       have hR':2 * mn * (b.card+c.card - 2)=2 * (mn * (b.card+c.card - 2)):=by ring
       omega
     have hcontra2:mn * (3 * (b.card+c.card - 3)) < mn * (2 * (b.card+c.card - 2)):=by
       calc mn * (3 * (b.card+c.card - 3))=3 * mn * (b.card+c.card - 3):=by ring
         _ < 2 * mn * (b.card+c.card - 2):=hcontra
         _=mn * (2 * (b.card+c.card - 2)):=by ring
     have hcontra3:3 * (b.card+c.card - 3) < 2 * (b.card+c.card - 2) :=
       Nat.lt_of_mul_lt_mul_left hcontra2
     omega

private lemma _l (n : ℕ) :
   ∀ {d : ℕ} {b c:Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _g d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c:Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _g d b c:=by
     intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle;have hb_pos_c:1≤ b.card:=card_pos.mpr hb0;have hc_pos_c:1≤ c.card:=card_pos.mpr hc0
     by_cases hb1:b.card=1
     · rcases card_eq_one.mp hb1 with ⟨bv,rfl⟩
       have hbv:bv=d:=by simpa using hbsum
       subst bv
       have hn1:1+c.card=n:=by simpa using hn
       by_cases hc1:c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv:cv=d:=by simpa using hcsum
         subst cv
         have hd1:d=1:=by
           have hdvd:d ∣ ({d}+{d}:Multiset ℕ).gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
             simp only [mem_add,mem_singleton] at hx
             rcases hx with rfl | rfl <;> exact dvd_refl _)
           rw [hgcd] at hdvd
           have hd_pos:0 < d:=hbpos d (by simp)
           have:=Nat.le_of_dvd (by decide) hdvd
           omega
         subst hd1;exact _ci
       · rcases exists_mem_of_ne_zero hc0 with ⟨c0,hc0_in⟩;set c_rest:=c.erase c0
         have hcr_ne:c_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hc0_in] at this;simp at this;omega
         have hcr_pos : ∀ x ∈ c_rest,0 < x:=fun x hx => hcpos x (mem_of_mem_erase hx)
         have hcr_sum:c_rest.sum=d - c0:=by
           have:=congrArg Multiset.sum (cons_erase hc0_in);rw [hcsum,sum_cons] at this;dsimp only [c_rest];omega
         have hc0_lt:c0 < d:=by
           rcases exists_mem_of_ne_zero hcr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hcr_pos z hz;omega
         have hcr_card:c_rest.card=c.card - 1:=card_erase_of_mem hc0_in
         have hgd':({d - c0}+c_rest).gcd * (({d - c0}:Multiset ℕ).card+c_rest.card - 1)≤ d - c0:=by
           have h1:c_rest.card * ({d - c0}+c_rest).gcd≤ c_rest.sum :=
             _b (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [card_singleton];rw [hcr_sum] at h1
           have:1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_aa hsub
         have hcr_le:c_rest.card+(0:Multiset ℕ).card≤ d - c0:=by
           have:=_b (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_Y (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_aa (_a9 (d':=d) (by omega) hatt)
         rwa [cons_erase hc0_in] at hres
     · by_cases hc1:c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv:cv=d:=by simpa using hcsum
         subst cv
         have hn1:b.card+1=n:=by simpa using hn
         rcases exists_mem_of_ne_zero hb0 with ⟨b0,hb0_in⟩;set b_rest:=b.erase b0
         have hbr_ne:b_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hb0_in] at this;simp at this;omega
         have hbr_pos : ∀ x ∈ b_rest,0 < x:=fun x hx => hbpos x (mem_of_mem_erase hx)
         have hbr_sum:b_rest.sum=d - b0:=by
           have:=congrArg Multiset.sum (cons_erase hb0_in);rw [hbsum,sum_cons] at this;dsimp only [b_rest];omega
         have hb0_lt:b0 < d:=by
           rcases exists_mem_of_ne_zero hbr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hbr_pos z hz;omega
         have hbr_card:b_rest.card=b.card - 1:=card_erase_of_mem hb0_in
         have hgd':(b_rest+{d - b0}).gcd * (b_rest.card+({d - b0}:Multiset ℕ).card - 1)≤ d - b0:=by
           have h1:b_rest.card * (b_rest+{d - b0}).gcd≤ b_rest.sum :=
             _b (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [card_singleton];rw [hbr_sum] at h1
           have:b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le:b_rest.card+(0:Multiset ℕ).card≤ d - b0:=by
           have:=_b (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_Y (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_a9 (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2:2≤ b.card:=by omega
         have hc2:2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c':Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _g d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2}:Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12:u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'':2+c'.card=n:=by simpa using hn'
           have hle'':2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne:c'≠ 0:=card_pos.mp (by omega)
           rcases _b1 hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
           have hb1_pos:0 < b1:=hb'pos b1 (by simp)
           have hb2_pos:0 < b2:=hb'pos b2 (by simp)
           have hb12_sum:b1+b2=d:=by simpa using hb'sum
           by_cases hlt_max:b1 < cmax
           · set c_er:=c'.erase cmax;set c2:=(cmax - b1)::ₘc_er
             have hc2_sum:c2.sum=d - b1:=by
               have:=congrArg Multiset.sum (cons_erase hcmax_in);rw [hc'sum,sum_cons] at this;simp only [c2,c_er,sum_cons];omega
             have hc2_pos : ∀ z ∈ c2,0 < z:=fun z hz => by
               rcases mem_cons.mp hz with rfl | h'
               · omega
               · exact hc'pos z (mem_of_mem_erase h')
             have hc2_card:c2.card=c'.card:=by
               simp only [c2,card_cons,c_er,card_erase_of_mem hcmax_in,Nat.pred_eq_sub_one];omega
             have hgd2:({b2}+c2).gcd * (({b2}:Multiset ℕ).card+c2.card - 1)≤ d - b1:=by
               have h1:c2.card * ({b2}+c2).gcd≤ c2.sum :=
                 _b (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [card_singleton];rw [hc2_sum] at h1
               have:1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att:({b2}:Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_b (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [card_singleton];omega
             have hatt:=_Y (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_a9 (d':=d) (by omega) hatt
             have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _b2 hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
             have hcer_ne:c_er≠ 0:=by
               intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hx_in] at this;simp at this;omega
             have hcer_pos : ∀ z ∈ c_er,0 < z:=fun z hz => hc'pos z (mem_of_mem_erase hz)
             have hcer_sum:c_er.sum=d - x:=by
               have:=congrArg Multiset.sum (cons_erase hx_in);rw [hc'sum,sum_cons] at this;dsimp only [c_er];omega
             have hcer_card:c_er.card=c'.card - 1:=card_erase_of_mem hx_in
             have hx_lt_b2:x < b2:=by
               by_contra hge
               have hxe:x=b2:=by have:=hx_le cmax hcmax_in;omega
               have hb1e:b1=b2:=by have:=hx_le cmax hcmax_in;omega
               have hcall : ∀ z ∈ c',z=b2:=fun z hz => by
                 have:=hx_le z hz;have:=hcmax_ge z hz;omega
               have hcs:c'.sum=c'.card * b2:=by
                 have h1:c'=Multiset.replicate c'.card b2:=eq_replicate.mpr ⟨rfl,hcall⟩
                 conv_lhs => rw [h1];simp [smul_eq_mul]
               have hgcd_all:b2 ∣ ({b1,b2}+c').gcd:=Multiset.dvd_gcd.mpr (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl
                   · rw [hb1e]
                   · exact dvd_refl _
                 · rw [hcall z h])
               rw [hgcd'] at hgcd_all
               have hb2_1:b2=1:=by have:=Nat.le_of_dvd (by decide) hgcd_all;omega
               rw [hb2_1] at hb1e hcs hb12_sum hle';simp at hle' hcs hb12_sum;omega
             have hx_le_gap:x≤ d+2 - (2+c'.card) :=
               _aC (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _g d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_aa hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_Y (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_aa (_a9 (d':=d) (by omega) hatt)
               have hbe:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+c_er).gcd;have hgd1_gt:d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos:0 < g1:=_ar (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge:c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _b (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
               have hg1_dvd_sum:g1 ∣ d - x:=by
                 have h1:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have h2:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:d - x=b1+(b2 - x):=by omega
                 rw [this];exact Nat.dvd_add h1 h2
               have hcer_eq_g1:d - x=c_er.card * g1:=by
                 rcases hg1_dvd_sum with ⟨q,hq⟩
                 have hq1:c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg1_ge) hg1_pos
                 have hq2:q < c_er.card+1:=by
                   have:g1 * q < g1 * (2+c_er.card - 1):=by rw [← hq];exact hgd1_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hqe:q=c_er.card:=by omega
                 rw [hq,hqe,mul_comm]
               have hall_g1 : ∀ z ∈ c_er,z=g1:=by
                 intro z hz;have hz_ge:g1≤ z:=Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                 by_contra hne
                 have hz_gt:g1+1≤ z:=by omega
                 have hrest:=_b (s:=c_er.erase z) (m:=g1)
                   (fun w hw => Nat.le_of_dvd (hcer_pos w (mem_of_mem_erase hw))
                     (hg1_dvd_cer w (mem_of_mem_erase hw)))
                 have hs:=congrArg Multiset.sum (cons_erase hz);have hc':=card_erase_of_mem hz;rw [hc',Nat.pred_eq_sub_one] at hrest;rw [hcer_sum,hcer_eq_g1,sum_cons] at hs
                 have:c_er.card * g1=(c_er.card - 1) * g1+g1:=by
                   have h1:1≤ c_er.card:=card_pos.mpr hcer_ne
                   conv_lhs => rw [(by omega:c_er.card=(c_er.card - 1)+1)]
                   rw [Nat.add_mul,one_mul]
                 omega
               have hg1_ndvd_x : ¬ g1 ∣ x:=by
                 intro hdx
                 have hdb1:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2:g1 ∣ b2:=by
                   have:b2=(b2 - x)+x:=by omega
                   rw [this];exact Nat.dvd_add hdb2x hdx
                 have hall : ∀ z ∈ ({b1,b2}:Multiset ℕ)+c',g1 ∣ z:=by
                   intro z hz;rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl
                     · exact hdb1
                     · exact hdb2
                   · by_cases hzx:z=x
                     · rwa [hzx]
                     · exact hg1_dvd_cer z ((mem_erase_of_ne hzx).mpr h)
                 have h1:=Multiset.dvd_gcd.mpr hall;rw [hgcd'] at h1
                 have hg1_1:g1=1:=by have:=Nat.le_of_dvd (by decide) h1;omega
                 rw [hg1_1,one_mul] at hgd1_gt;omega
               have hx_lt_b1:x < b1:=by
                 rcases exists_mem_of_ne_zero hcer_ne with ⟨z0,hz0⟩;have hz0_eq:z0=g1:=hall_g1 z0 hz0;have hz0_in:z0 ∈ c':=mem_of_mem_erase hz0;have hle1:x≤ g1:=hz0_eq ▸ hx_le z0 hz0_in;have hne1:x≠ g1:=fun h => hg1_ndvd_x (h ▸ dvd_refl g1);have hle2:g1≤ b1:=le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max);omega
               set g2:=(({b2,b1 - x}:Multiset ℕ)+c_er).gcd
               have hgd2:g2 * (2+c_er.card - 1)≤ d - x:=by
                 by_contra h2
                 have h2_gt:d - x < g2 * (2+c_er.card - 1):=Nat.lt_of_not_le h2;have hg2_dvd_cer : ∀ z ∈ c_er,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
                 have hg2_ge:c_er.card * g2≤ d - x:=by
                   rw [← hcer_sum];exact _b (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum:g2 ∣ d - x:=by
                   have h1:g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2':g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have:d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos:0 < g2:=_ar (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl <;> omega
                   · exact hcer_pos z h)
                 have hq1:c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg2_ge) hg2_pos
                 have hq2:q < c_er.card+1:=by
                   have:g2 * q < g2 * (2+c_er.card - 1):=by rw [← hq];exact h2_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hcer_eq_g2:d - x=c_er.card * g2:=by rw [hq,(by omega:q=c_er.card),mul_comm]
                 have hg12:g1=g2:=Nat.eq_of_mul_eq_mul_left (card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                 have hdb2:g1 ∣ b2:=hg12 ▸ gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:x=b2 - (b2 - x):=by omega
                 exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b2,b1 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum
                 (by change g2 * (({b2,b1 - x}:Multiset ℕ).card+c_er.card - 1)≤ d - x;simpa using hgd2)
               have hsub_s:=_aa hsub;have hpair_sw:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_Y (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_aa (_a9 (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _aa (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3:3≤ b.card:=by omega
             have hc3:3≤ c.card:=by omega
             rcases _b2 hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _b2 hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _b1 hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _b1 hb0 with ⟨yb,hyb_in,hyb_ge⟩
             have hnot_all_eq : ¬ (yc≤ xb∧yb≤ xc):=by
               rintro ⟨h1,h2⟩
               have hall : ∀ z ∈ b+c,z=xb:=by
                 intro z hz;rcases mem_add.mp hz with h | h
                 · have:=hxb_le z h;have:=hyb_ge z h;have:=hxc_le yc hyc_in;omega
                 · have:=hxc_le z h;have:=hyc_ge z h;have:=hxb_le yb hyb_in;omega
               have hgd_xb:xb ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
               rw [hgcd] at hgd_xb
               have hxb1:xb=1:=by
                 have:=hbpos xb hxb_in;have:=Nat.le_of_dvd (by decide) hgd_xb;omega
               have hbs:b.sum=b.card:=by
                 have h1':b=Multiset.replicate b.card 1:=eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inl hz))⟩
                 conv_lhs => rw [h1'];simp
               have hcs:c.sum=c.card:=by
                 have h1':c=Multiset.replicate c.card 1:=eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inr hz))⟩
                 conv_lhs => rw [h1'];simp
               omega
             by_cases hside:xb≤ xc∧xb < yc
             · rcases _aK hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum:b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum:((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hxb_in;have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hy_in
               have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
                 _aC hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_Y (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_a9 (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2:xc≤ xb∧xc < yb:=by
                 have h1:xb≤ yb:=hxb_le yb hyb_in;have h2:xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle':xb≤ xc
                 · have:yc≤ xb:=by omega
                   omega
                 · omega
               rcases _aK hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum:c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum:((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hxc_in;have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hy_in
               have hxc_gap:xc≤ d+2 - (c.card+b.card) :=
                 _aC hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_Y (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_aa (_a9 (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_ar hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bY hg_pos hgb;have hdc:=_bY hg_pos hgc
   have hdg:g ∣ d:=by rw [← hbsum];exact ⟨(b.map (· / g)).sum,by rw [← hdb.2,mul_comm]⟩
   set b':=b.map (· / g)
   set c':=c.map (· / g)
   set d':=d / g
   have hb'sum:b'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,hbsum,Nat.div_mul_cancel hdg]
   have hc'sum:c'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
   have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
   have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
   have hg'_eq1:(b'+c').gcd=1:=by
     apply Nat.eq_one_of_dvd_one
     have hdvd_all : ∀ x ∈ b+c,g * (b'+c').gcd ∣ x:=by
       intro x hx;have hgx:g ∣ x:=gcd_dvd hx
       have hx_in:x / g ∈ b'+c':=by
         rcases mem_add.mp hx with h | h
         · exact mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
         · exact mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
       have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
       rwa [Nat.mul_div_cancel' hgx] at h3
     have h5:g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
     have hpos':0 < (b'+c').gcd:=_ar (by simp [b',c',hb0]) (fun y hy => by
       rcases mem_add.mp hy with h | h;exact hb'pos y h;exact hc'pos y h)
     have hle1:(b'+c').gcd≤ 1:=Nat.le_of_mul_le_mul_left (by simpa using h5:g * (b'+c').gcd≤ g * 1) hg_pos
     have heq1:(b'+c').gcd=1:=by omega
     rw [heq1]
   have hd'_pos:1≤ d':=Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
   have hle':b'.card+c'.card - 1≤ d':=by
     rw [Multiset.card_map,Multiset.card_map]
     have:g * (b.card+c.card - 1)≤ g * d':=by rwa [Nat.mul_div_cancel' hdg]
     exact Nat.le_of_mul_le_mul_left this hg_pos
   have ht':=h_gcd1 (d:=d') (b:=b') (c:=c') (by simp [b',c',hn]) (by simp [b',hb0]) (by simp [c',hc0])
     hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
   have hinf:=_cm hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _a9 (Nat.div_mul_cancel hdg) hinf

private def _h (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _U {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_h d b c w v):_h d' b c w v:=by
 subst h;exact ht

private lemma _aQ {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_h d b c w v):_h d c b v w:=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:x⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:y⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:z⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   intro i j;rcases htr i j with ⟨g,hg,hgi⟩;exact ⟨g,hsub hg,hgi⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,u,hxyz',htr',?_,?_,?_,?_,?_⟩
 · rw [_a4,hfx,add_comm c.card b.card]
 · rw [_a4,hfz]
 · rw [_a4,hfy]
 · rw [_cu,hzu]
 · rw [_cu,hyu]

private lemma _ca {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let e₁ := finSumFinEquiv (Sum.inl u₁);let e₂ := finSumFinEquiv (Sum.inr u₂);let τ := swap e₁ e₂
   Transitive (_j x₁ x₂) (_j y₁ y₂ * τ) (τ * _j z₁ z₂):=by
 intro e₁ e₂ τ;let x':Perm (Fin (d₁ + d₂)):=_j x₁ x₂;let y':Perm (Fin (d₁ + d₂)):=_j y₁ y₂ * τ;let z':Perm (Fin (d₁ + d₂)) := τ * _j z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_j x₁ x₂ * _j y₁ y₂ * (τ * τ) * _j z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_j (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _bz]
     _=1:=by rw [hxyz₁,hxyz₂,_bT]
 rw [_bm hxyz'];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have hx'H:x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_j y₁ y₂).SameCycle e₁ e₂ := _K y₁ y₂ u₁ u₂
 have hsc_e1_e2:y'.SameCycle e₁ e₂ :=
   (_z (_j y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_z (_j y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _ai y₁ y₂ u₁⟩)
 have hsc_e2_y2u2:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_z (_j y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _ab y₁ y₂ u₂⟩))
 rcases hsc_e1_y1u1 with ⟨k₁,hk₁⟩;rcases hsc_e2_y2u2 with ⟨k₂,hk₂⟩;rcases hsc_e1_e2 with ⟨km,hkm⟩

 let P₁ : Fin d₁ → Prop:=fun i => ∃ g ∈ H,g e₁ = finSumFinEquiv (Sum.inl i);have hP1_u1:P₁ u₁ := ⟨1,H.one_mem,rfl⟩
 have hP1_all : ∀ i:Fin d₁,P₁ i:=by
   let K₁ : Subgroup (Perm (Fin d₁)):={
     carrier:={ g₁ | ∀ i,P₁ i↔P₁ (g₁ i) }
     mul_mem':=fun ha hb i => (hb i).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha i => by
       have:=(ha (a⁻¹ i)).symm;simpa using this
   }
   have hle₁ : Subgroup.closure ({x₁,y₁}:Set (Perm (Fin d₁)))≤ K₁ := by
     rw [closure_le];intro g₁ hg₁;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg₁;rcases hg₁ with hg₁ | hg₁
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgi,_ai]⟩
       · rintro ⟨g,hg,hgi⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_j x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_bf,_ai,_a0]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _j y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_ai]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact hP1_u1
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv:y'⁻¹ = τ * _j y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_bf]
           rw [hinv,Perm.mul_apply,_ai,_a0,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_bm hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

 let P₂ : Fin d₂ → Prop:=fun j => ∃ g ∈ H,g e₂ = finSumFinEquiv (Sum.inr j);have hP2_u2:P₂ u₂ := ⟨1,H.one_mem,rfl⟩
 have hP2_all : ∀ j:Fin d₂,P₂ j:=by
   let K₂ : Subgroup (Perm (Fin d₂)):={
     carrier:={ g₂ | ∀ j,P₂ j↔P₂ (g₂ j) }
     mul_mem':=fun ha hb j => (hb j).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha j => by
       have:=(ha (a⁻¹ j)).symm;simpa using this
   }
   have hle₂ : Subgroup.closure ({x₂,y₂}:Set (Perm (Fin d₂)))≤ K₂ := by
     rw [closure_le];intro g₂ hg₂;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg₂;rcases hg₂ with hg₂ | hg₂
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_ab]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_j x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_bf,_ab,_a0]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _j y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_ab]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact hP2_u2
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv:y'⁻¹ = τ * _j y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_bf]
           rw [hinv,Perm.mul_apply,_ab,_a0,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_bm hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_a0,hgbe]

private lemma _bx {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂':Multiset ℕ}
   (ht₁ : _h d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _h d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
   ∃ x y z:Perm (Fin (d₁ + d₂)),
     fullCycleType x =
       ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
       ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1) ∧
     fullCycleType y=(w₁ + w₂)::ₘ(b₁'+b₂') ∧
     fullCycleType z=(v₁ + v₂)::ₘ(c₁'+c₂') ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht₁ with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases ht₂ with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hyu₂,hzu₂⟩;let e₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂);let e₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂);let τ := swap e₁ e₂;let x':=_j x₁ x₂;let y':=_j y₁ y₂ * τ;let z' := τ * _j z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_j x₁ x₂ * _j y₁ y₂ * (τ * τ) * _j z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_j (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _bz]
     _=1:=by rw [hxyz₁,hxyz₂,_bT]
 have htr':Transitive x' y' z' :=
   _ca hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx':fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_a8,hfx₁,hfx₂]
   have h1:(w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2:(w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy':fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_X (_j y₁ y₂) (_K y₁ y₂ u₁ u₂);rw [_au,_aF,hyu₁,hyu₂,_a8,hfy₁,hfy₂] at hmerge
   have hcancel:fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_t,
             cons_add,add_cons,_t]
   exact add_right_cancel hcancel
 have hfz':fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_am (_j z₁ z₂) (_K z₁ z₂ u₁ u₂);rw [_au,_aF,hzu₁,hzu₂,_a8,hfz₁,hfz₂] at hmerge
   have hcancel:fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_t,
             cons_add,add_cons,_t]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _bH {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hf3:3≤ b_rem.card+c_rem.card+1)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:1+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem) :
   _h d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hbr_ne:b_rem≠ 0:=by
   intro h0;subst h0;simp at hbsum;omega
 have hd_pos:1≤ d:=by omega
 have hgcd:(b_rem+((v - 1)::ₘc_rem)).gcd=1:=by
   apply _a7;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl h1b)
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 have hmt:_g (d - 1) b_rem ((v - 1)::ₘc_rem):=by
   apply _l (b_rem.card+((v - 1)::ₘc_rem).card) rfl hbr_ne
     (by simp) hbr_pos
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · omega
   · simp only [sum_cons];omega
   · rw [hgcd,one_mul,hcard_sub];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _k (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _o hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _o hxu₁,hgoL,hcard_sub]
 have hlift:=_ce hxyz₀ htr₀ u₁;rcases hlift with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_m x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card} :=
         _q _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_m y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_t]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _m z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _U hdim
 refine ⟨_m x₀ * swap (y₀ u₁).succ 0,_m y₀,swap u₁.succ 0 * _m z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _bb {d w v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hv2:2≤ v)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:w+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem)
   (hall1 : ∀ x ∈ b_rem,x=1) :
   _h d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 have hgcd:((w::ₘb_rem)+(v::ₘc_rem)).gcd=1:=by
   apply _a7;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl (mem_cons_of_mem h1b))
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_eq:(w::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 have hmt:_g d (w::ₘb_rem) (v::ₘc_rem):=by
   apply _l ((w::ₘb_rem).card+(v::ₘc_rem).card) rfl
     (by simp) (by simp)
   · intro x hx;rcases mem_cons.mp hx with rfl | hxb
     · omega
     · exact hbr_pos x hxb
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · simp only [sum_cons];exact hbsum
   · simp only [sum_cons];exact hcsum
   · rw [hgcd,one_mul,hcard_eq];exact hle
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩;rcases _k (hfz ▸ mem_cons_self v c_rem) with ⟨u₀,hu₀⟩
 have hex : ∃ u:Fin d,z.SameCycle u₀ u∧oL y u=w:=by
   by_contra hnone
   push Not at hnone
   have hy_fix : ∀ u:Fin d,z.SameCycle u₀ u→ y u=u:=by
     intro u hsc;have hmem:oL y u ∈ w::ₘb_rem:=hfy ▸ _by y u;rcases mem_cons.mp hmem with heq | hbr
     · exact absurd heq (hnone u hsc)
     · exact (_N y u).mp (hall1 _ hbr)

   let K:Subgroup (Perm (Fin d)):={
     carrier:={ g | ∀ u,z.SameCycle u₀ u↔z.SameCycle u₀ (g u) }
     mul_mem':=fun ha hb u => (hb u).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha u => by have:=(ha (a⁻¹ u)).symm;simpa using this
   }
   have hleK:Subgroup.closure ({y,z}:Set (Perm (Fin d)))≤ K:=by
     rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg
     · rw [hg];intro u;constructor
       · intro hsc;rw [hy_fix u hsc];exact hsc
       · intro hsc;have hyu_fix:=hy_fix (y u) hsc;have:y u=u:=y.injective hyu_fix
         rwa [this] at hsc
     · rw [hg];intro u;constructor
       · intro hsc;exact hsc.trans ⟨1,by simp⟩
       · intro hsc;exact hsc.trans ⟨-1,by simp⟩
   rcases _k (hfy ▸ mem_cons_self w b_rem) with ⟨ew,hew⟩;rcases ((_y hxyz).mp htr) u₀ ew with ⟨g,hg,hge⟩;have hsc_ew:z.SameCycle u₀ ew:=hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀);have h1_ew:oL y ew=1:=(_N y ew).mpr (hy_fix ew hsc_ew);omega
 rcases hex with ⟨u,hsc,hyu⟩
 exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,by rw [← _o hsc,hu₀]⟩

private lemma _bP {d : ℕ} {b_rem c_rem:Multiset ℕ}
   (hf4:4≤ b_rem.card+c_rem.card+1)
   (hcr_ne:c_rem≠ 0) (h1b:1 ∈ b_rem)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:2+b_rem.sum=d) (hcsum:2+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) :
   _h d (2::ₘb_rem) (2::ₘc_rem) 2 2:=by
 let b_sub:=b_rem.erase 1;have hb_eq:1::ₘb_sub=b_rem:=cons_erase h1b
 have hb_card:b_sub.card+1=b_rem.card:=by
   have:=congrArg Multiset.card hb_eq;simp only [card_cons] at this;omega
 have hb_sum:1+b_sub.sum=b_rem.sum:=by
   have:=congrArg Multiset.sum hb_eq;simp only [sum_cons] at this;omega
 have hgcd:((1::ₘb_sub)+c_rem).gcd=1 :=
   _a7 (mem_add.mpr (Or.inl (mem_cons_self 1 b_sub)))
 have hcard0:(1::ₘb_sub).card+c_rem.card - 1=b_rem.card+c_rem.card - 1:=by
   simp only [card_cons];omega
 have hmt:_g (d - 2) (1::ₘb_sub) c_rem:=by
   apply _l ((1::ₘb_sub).card+c_rem.card) rfl
     (by simp) hcr_ne
   · intro x hx;exact hbr_pos x (hb_eq ▸ hx)
   · exact hcr_pos
   · rw [hb_eq];omega
   · omega
   · rw [hgcd,one_mul,hcard0];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,hyf₀,_⟩;rcases _k (hfy₀ ▸ mem_cons_self 1 b_sub) with ⟨u₀,hu₀⟩;rcases hyf₀ u₀ with ⟨u₁,hyu₁,hxu₁⟩
 have hoL_y1:oL y₀ u₁ = 1:=by rw [← _o hyu₁,hu₀]
 have hy1_fix:y₀ u₁ = u₁ := (_N y₀ u₁).mp hoL_y1
 have hoL_x1:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card - 1:=by
   rw [← _o hxu₁,hgoL,hcard0]

 have hW:=_cv hxyz₀ htr₀ u₁;rcases hW with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,_,_,_,_⟩;let x₁ := _m x₀ * swap (y₀ u₁).succ 0;let y₁ := _m y₀ * swap u₁.succ 0;let z₁ := _m z₀
 have hfx₁_eq:fullCycleType x₁ =
     (b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   change fullCycleType x₁ + {oL x₀ (y₀ u₁)}=fullCycleType x₀ + {oL x₀ (y₀ u₁)+1} at hfx₁;rw [hoL_x1,hfx₀,hcard0] at hfx₁
   have hrep:d - 2 - (b_rem.card+c_rem.card - 1)=d - (b_rem.card+c_rem.card+1):=by omega
   have hinc:b_rem.card+c_rem.card - 1+1=b_rem.card+c_rem.card:=by omega
   rw [hrep,hinc] at hfx₁
   have hcancel:fullCycleType x₁ + {b_rem.card+c_rem.card - 1} =
       ((b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card - 1}:=by
     calc fullCycleType x₁ + {b_rem.card+c_rem.card - 1}
         = ((b_rem.card+c_rem.card - 1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=hfx₁
       _=((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card - 1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hfy₁_eq:fullCycleType y₁ = 2::ₘb_sub:=by
   change fullCycleType y₁ + {oL y₀ u₁}=fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁;rw [hoL_y1,hfy₀] at hfy₁
   have hcancel:fullCycleType y₁ + {1}=(2::ₘb_sub)+{1}:=by
     calc fullCycleType y₁ + {1}=(1::ₘb_sub)+{2}:=hfy₁
       _=(2::ₘb_sub)+{1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hfz₁_eq:fullCycleType z₁ = 1::ₘc_rem:=by
   change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁;rw [hfz₁,hfz₀,_t]
 have hy1_apply0:y₁ 0=u₁.succ:=by
   simp only [y₁,Perm.mul_apply,swap_apply_right,_L,hy1_fix]
 have hoL_x1_y10:oL x₁ (y₁ 0)=b_rem.card+c_rem.card:=by
   rw [hy1_apply0]
   have hx1_eq:x₁ = _m x₀ * swap u₁.succ 0:=by simp only [x₁,hy1_fix]
   rw [hx1_eq,_as (_m x₀) (_r x₀ u₁),
     _C,_V]
   rw [hy1_fix] at hoL_x1;omega

 have hB:=_ce hxyz₁ htr₁ 0;rcases hB with ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,_,_,_,_,hz2_same,hy2_pres⟩;let x₂ := _m x₁ * swap (y₁ 0).succ 0;let y₂ := _m y₁;let z₂ := swap (0:Fin (d - 2+1)).succ 0 * _m z₁
 have hfx₂_eq:fullCycleType x₂ =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   change fullCycleType x₂ + {oL x₁ (y₁ 0)}=fullCycleType x₁ + {oL x₁ (y₁ 0)+1} at hfx₂;rw [hoL_x1_y10,hfx₁_eq] at hfx₂
   have hcancel:fullCycleType x₂ + {b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType x₂ + {b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₂
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_q _ _ _
   exact add_right_cancel hcancel
 have hfy₂_eq:fullCycleType y₂ = 2::ₘb_rem:=by
   change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂;rw [hfy₂,hfy₁_eq,← hb_eq,_t,cons_swap]
 have hfz₂_eq:fullCycleType z₂ = 2::ₘc_rem:=by
   change fullCycleType z₂ + {oL z₁ 0}=fullCycleType z₁ + {oL z₁ 0+1} at hfz₂;rw [hz1_0,hfz₁_eq] at hfz₂
   have hcancel:fullCycleType z₂ + {1}=(2::ₘc_rem)+{1}:=by
     calc fullCycleType z₂ + {1}=(1::ₘc_rem)+{2}:=hfz₂
       _=(2::ₘc_rem)+{1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hoL_y2:oL y₂ (0:Fin (d - 2+1)).succ=2:=by
   have:=(hy2_pres 0).1;rw [this,hy1_0,hoL_y1]
 have hoL_z2:oL z₂ (0:Fin (d - 2+1)).succ=2:=by
   have:=(hz2_same 0 (SameCycle.refl z₁ 0)).1;rw [this,hz1_0]
 have hdim:d - 2+1+1=d:=by omega
 apply _U hdim;refine ⟨x₂,y₂,z₂,(0:Fin (d - 2+1)).succ,hxyz₂,htr₂,?_,hfy₂_eq,hfz₂_eq,hoL_y2,hoL_z2⟩
 have hcard_eq:(2::ₘb_rem).card+(2::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 2+1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx₂_eq

private lemma _aX :
   ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem:Multiset ℕ},
   3≤ b_rem.card+c_rem.card+1 →
   1≤ w→ 1≤ v→ 3≤ w+v →
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c_rem,0 < y) →
   w+b_rem.sum=d→ v+c_rem.sum=d →
   b_rem.card+c_rem.card+1≤ d →
   (1 ∈ b_rem∨1 ∈ c_rem) →
   _h d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hw_one:w=1
   · subst hw_one
     exact _bH (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hv_one:v=1
   · subst hv_one
     exact _aQ (_bH (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm)
   have hw2:2≤ w:=by omega
   have hv2:2≤ v:=by omega
   by_cases hall_b : ∀ x ∈ b_rem,x=1
   · exact _bb hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
   by_cases hall_c : ∀ y ∈ c_rem,y=1
   · exact _aQ (_bb hv2 hw2 hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm hall_c)
   push Not at hall_b hall_c;rcases hall_b with ⟨x_big,hx_big_mem,hx_big_ne1⟩;rcases hall_c with ⟨y_big,hy_big_mem,hy_big_ne1⟩
   have hx_big2:2≤ x_big:=by have:=hbr_pos x_big hx_big_mem;omega
   have hy_big2:2≤ y_big:=by have:=hcr_pos y_big hy_big_mem;omega
   have hbr_ne:b_rem≠ 0:=_w hx_big_mem;have hcr_ne:c_rem≠ 0:=_w hy_big_mem

   have hf4:4≤ b_rem.card+c_rem.card+1:=by
     rcases h1 with h1b | h1c
     · have hne:x_big≠ 1:=by omega
       have hmem2:x_big ∈ b_rem.erase 1:=(mem_erase_of_ne hne).mpr hx_big_mem
       have hcb:2≤ b_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1b);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_w hmem2);omega
       have hcc:1≤ c_rem.card:=card_pos.mpr hcr_ne;omega
     · have hne:y_big≠ 1:=by omega
       have hmem2:y_big ∈ c_rem.erase 1:=(mem_erase_of_ne hne).mpr hy_big_mem
       have hcc:2≤ c_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1c);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_w hmem2);omega
       have hcb:1≤ b_rem.card:=card_pos.mpr hbr_ne;omega
   by_cases hs_pos:b_rem.card+c_rem.card+1 < d
   ·
     by_cases hwv5:5≤ w+v
     ·
       have hprev:_h (d - 1) ((w - 1)::ₘb_rem) ((v - 1)::ₘc_rem) (w - 1) (v - 1) :=
         ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
           (by omega) (by omega) (by omega) h1
       rcases hprev with ⟨x₀,y₀,z₀,u₀,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu₀,hzu₀⟩;have hA:=_ct hxyz₀ htr₀ u₀;rcases hA with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,hy1_same,_,hz1_same⟩
       have hcard0:((w - 1)::ₘb_rem).card+((v - 1)::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hcard1:(w::ₘb_rem).card+(v::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hfx_eq:fullCycleType (swap u₀.succ 0 * _m x₀ * swap u₀.succ 0) =
           (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
         rw [hfx₁,hfx₀,hcard0]
         have hrep:d - (b_rem.card+c_rem.card+1)=(d - 1 - (b_rem.card+c_rem.card+1))+1:=by omega
         rw [hrep,replicate_add,Multiset.replicate_one,cons_add]
       have hfy_eq:fullCycleType (swap u₀.succ 0 * _m y₀)=w::ₘb_rem:=by
         rw [hyu₀,hfy₀,show w - 1+1=w by omega] at hfy₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _m y₀)+{w - 1}=(w::ₘb_rem)+{w - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _m y₀)+{w - 1}
               = ((w - 1)::ₘb_rem)+{w}:=hfy₁
             _=(w::ₘb_rem)+{w - 1}:=_q _ _ _
         exact add_right_cancel hcancel
       have hfz_eq:fullCycleType (_m z₀ * swap u₀.succ 0)=v::ₘc_rem:=by
         rw [hzu₀,hfz₀,show v - 1+1=v by omega] at hfz₁
         have hcancel:fullCycleType (_m z₀ * swap u₀.succ 0)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
           calc fullCycleType (_m z₀ * swap u₀.succ 0)+{v - 1}
               = ((v - 1)::ₘc_rem)+{v}:=hfz₁
             _=(v::ₘc_rem)+{v - 1}:=_q _ _ _
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _U hdim
       refine ⟨swap u₀.succ 0 * _m x₀ * swap u₀.succ 0,swap u₀.succ 0 * _m y₀,
         _m z₀ * swap u₀.succ 0,u₀.succ,hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · rw [hcard1,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
         exact hfx_eq
       · have:=(hy1_same u₀ (SameCycle.refl y₀ u₀)).1;rw [this,hyu₀];omega
       · have:=(hz1_same u₀ (SameCycle.refl z₀ u₀)).1;rw [this,hzu₀];omega
     ·
       have hw_eq2:w=2:=by omega
       have hv_eq2:v=2:=by omega
       subst hw_eq2;subst hv_eq2;rcases h1 with h1b | h1c
       · exact _bP hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
       · exact _aQ (_bP (by omega) hbr_ne h1c hcr_pos hbr_pos
           hcsum hbsum (by omega))
   ·
     have hdf:d=b_rem.card+c_rem.card+1:=by omega

     have hpeel_left : ∀ {w' v' : ℕ} {br cr:Multiset ℕ},
         2≤ w'→ 2≤ v'→ 4≤ br.card+cr.card+1 →
         d=br.card+cr.card+1 →
         (∀ x ∈ br,0 < x)→ (∀ y ∈ cr,0 < y) →
         w'+br.sum=d→ v'+cr.sum=d →
         1 ∈ br→ (∃ y ∈ cr,2≤ y) →
         _h d (w'::ₘbr) (v'::ₘcr) w' v':=by
       intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb,hyb_mem,hyb2⟩;let br_sub:=br.erase 1;let cr_sub:=(yb - 1)::ₘ(cr.erase yb);have hbr_eq:1::ₘbr_sub=br:=cons_erase h1br;have hcr_eq:yb::ₘ(cr.erase yb)=cr:=cons_erase hyb_mem
       have hbr_card:br_sub.card+1=br.card:=by
         have:=congrArg Multiset.card hbr_eq;simp only [card_cons] at this;omega
       have hcr_card:cr_sub.card=cr.card:=by
         have:=congrArg Multiset.card hcr_eq;simp only [cr_sub,card_cons] at this ⊢;omega
       have hbr_sum:1+br_sub.sum=br.sum:=by
         have:=congrArg Multiset.sum hbr_eq;simp only [sum_cons] at this;omega
       have hcr_sum:cr_sub.sum+1=cr.sum:=by
         have:=congrArg Multiset.sum hcr_eq;simp only [cr_sub,sum_cons] at this ⊢;omega

       have h1_sub:1 ∈ br_sub∨1 ∈ cr_sub:=by
         by_contra hno1
         push Not at hno1
         have hge2_sum : ∀ {s:Multiset ℕ},(∀ x ∈ s,2≤ x)→ 2 * s.card≤ s.sum:=by
           intro s hs
           induction s using induction_on with
           | empty => simp
           | cons a t iht =>
             simp only [card_cons,sum_cons];have ha:=hs a (mem_cons_self _ _);have ht:=iht (fun x hx => hs x (mem_cons_of_mem hx));omega
         have hsb2:2 * br_sub.card≤ br_sub.sum:=hge2_sum (fun x hx => by
           have hxp:=hbr' x (mem_of_mem_erase hx);have hx1:x≠ 1:=fun h => hno1.1 (h ▸ hx)
           omega)
         have hsc2:2 * cr_sub.card≤ cr_sub.sum:=hge2_sum (fun y hy => by
           have hyp:0 < y:=by
             rcases mem_cons.mp hy with rfl | hy2
             · omega
             · exact hcr' y (mem_of_mem_erase hy2)
           have hy1:y≠ 1:=fun h => hno1.2 (h ▸ hy)
           omega)
         omega
       have hprev:_h (d - 1) (w'::ₘbr_sub) (v'::ₘcr_sub) w' v':=by
         apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
         · intro x hx;exact hbr' x (mem_of_mem_erase hx)
         · intro y hy;rcases mem_cons.mp hy with rfl | hy2
           · omega
           · exact hcr' y (mem_of_mem_erase hy2)
         · omega
         · omega
         · omega
         · exact h1_sub
       rcases hprev with ⟨x₀,y₀,z₀,u_edge,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu,hzu⟩
       have hcard0:(w'::ₘbr_sub).card+(v'::ₘcr_sub).card - 1=d - 1:=by
         simp only [card_cons];omega
       have hfx0_sing:fullCycleType x₀ = {d - 1}:=by
         rw [hfx₀,hcard0,Nat.sub_self,replicate_zero];rfl
       have hfz0_form:fullCycleType z₀ = oL z₀ u_edge::ₘ(yb - 1)::ₘ(cr.erase yb):=by
         rw [hzu,hfz₀]
       rcases _ba z₀ u_edge hfz0_form with ⟨u₀,hnot_sc,hu₀⟩;have hoL_x0:oL x₀ (y₀ u₀)=d - 1:=_bk hfx0_sing (y₀ u₀);have hB:=_ce hxyz₀ htr₀ u₀;rcases hB with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,_,_,hz1_other,_,hy1_pres⟩
       have hfx_eq:fullCycleType (_m x₀ * swap (y₀ u₀).succ 0)={d}:=by
         rw [hoL_x0,hfx0_sing] at hfx₁
         have hinc:d - 1+1=d:=by omega
         have hcancel:fullCycleType (_m x₀ * swap (y₀ u₀).succ 0)+{d - 1}={d}+{d - 1}:=by
           calc fullCycleType (_m x₀ * swap (y₀ u₀).succ 0)+{d - 1}
               = {d - 1}+{d - 1+1}:=hfx₁
             _={d}+{d - 1}:=by rw [hinc,add_comm]
         exact add_right_cancel hcancel
       have hfy_eq:fullCycleType (_m y₀)=w'::ₘbr:=by
         rw [hfy₁,hfy₀,← hbr_eq,_t,cons_swap]
       have hfz_eq:fullCycleType (swap u₀.succ 0 * _m z₀)=v'::ₘcr:=by
         rw [hu₀,hfz₀,show yb - 1+1=yb by omega] at hfz₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _m z₀)+{yb - 1} =
             (v'::ₘcr)+{yb - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _m z₀)+{yb - 1}
               = (v'::ₘ(yb - 1)::ₘcr.erase yb)+{yb}:=hfz₁
             _=v'::ₘ(((yb - 1)::ₘcr.erase yb)+{yb}):=by rw [cons_add]
             _=v'::ₘ((yb::ₘcr.erase yb)+{yb - 1}):=by rw [_q]
             _=(v'::ₘcr)+{yb - 1}:=by rw [hcr_eq,cons_add]
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _U hdim
       refine ⟨_m x₀ * swap (y₀ u₀).succ 0,_m y₀,swap u₀.succ 0 * _m z₀,u_edge.succ,
         hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · have hcard1:(w'::ₘbr).card+(v'::ₘcr).card - 1=d:=by
           simp only [card_cons];omega
         rw [hcard1,show d - 1+1 - d=0 by omega,replicate_zero];exact hfx_eq
       · rw [(hy1_pres u_edge).1,hyu]
       · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1,hzu]
     rcases h1 with h1b | h1c
     · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big,hy_big_mem,hy_big2⟩
     · exact _aQ (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
         hcsum hbsum h1c ⟨x_big,hx_big_mem,hx_big2⟩)

private lemma _ah {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_g (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _h d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _k (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _o hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _o hxu₁,hgoL,hcard_sub]
 rcases _ce hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_m x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_q _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_m y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_t]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _m z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_q _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _U hdim
 refine ⟨_m x₀ * swap (y₀ u₁).succ 0,_m y₀,swap u₁.succ 0 * _m z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _aU {d w : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_g (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _h d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _aQ (_ah hw2 hd1 (by omega) (_aa hmt))

private lemma _cd {d f1 f2 s w v k : ℕ} {B_res C_res:Multiset ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hf1:3≤ f1) (_hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (_hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hres_sum:2 * (B_res.card+C_res.card)≤ B_res.sum+C_res.sum)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+B_res.sum+Lb.sum=d) (hLc_sum:v+C_res.sum+Lc.sum=d)
   (hBC:Lb.length+Lc.length+B_res.card+C_res.card=f1+f2 - 3)
   (hk_lt_B:k < Lb.length) (hkc_pos:1≤ f1 - 2 - k) (hkc_le_C:f1 - 2 - k≤ Lc.length)
   (hno_j11:w+_a Lb k < 1+_e Lc (f1 - 2 - k) →
     2+_e Lb (k+1)≤ (v - 1)+_a Lc (f1 - 2 - k - 1)) :
   (¬ (1+_e Lc (f1 - 2 - k)≤ w+_a Lb k) →
     2+_e Lb (k+1)≤ (v - 1)+_a Lc (f1 - 2 - (k+1)) ∧
     2+_e Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_a Lc (f1 - 2 - (k+1))) ∧
   (¬ (f1≤ w+_a Lb k) →
     2+_e Lb (k+1)≤ (v - 1)+_a Lc (f1 - 2 - (k+1)) ∧
     2+_e Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_a Lc (f1 - 2 - (k+1))) ∧
   (¬ (1+_e Lc (f1 - 2 - k)≤ d - f2) →
     2+_e Lb (k+1)≤ (v - 1)+_a Lc (f1 - 2 - (k+1)) ∧
     2+_e Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_a Lc (f1 - 2 - (k+1))):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1;have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx => (hLb_bd x hx).2;have hLc_le : ∀ y ∈ Lc,y≤ v:=fun y hy => (hLc_bd y hy).2;set kc:=f1 - 2 - k
 have hkc1_eq:f1 - 2 - (k+1)=kc - 1:=by omega
 have hstep_b:=_ag hsort_b hk_lt_B hLb_le
 have hstep_c:_e Lc kc≤ _a Lc (kc - 1)+v:=by
   have h:=_ag hsort_c (k:=kc - 1) (by omega) hLc_le
   rwa [show kc - 1+1=kc by omega] at h
 have hmax_b_2:=_f hLb2 (k:=k) (by omega)
 have hmax_c_2:=_f hLc2 (k:=kc - 1) (by omega)
 have hcompl_b:=_d Lb (k:=k+1) (by omega)
 have hcompl_c:=_d Lc (k:=kc) hkc_le_C
 have hrem_b:=_f hLb2 (k:=Lb.length - (k+1)) (by omega)
 have hrem_c:=_f hLc2 (k:=Lc.length - kc) (by omega)
 rw [hkc1_eq]
 have hj11:w+_a Lb k < 1+_e Lc kc →
     2+_e Lb (k+1)≤ (v - 1)+_a Lc (kc - 1):=hno_j11
 clear hsort_b hsort_c hLb_bd hLc_bd hLb2 hLc2 hLb_le hLc_le hno_j11 hkc1_eq
 refine ⟨fun hnp1 => ⟨hj11 (by omega),by omega,by omega⟩,
   fun hnp2 => ⟨by omega,by omega,by omega⟩,
   fun hnp3 => ⟨by omega,by omega,by omega⟩⟩

private lemma _B {d f1 f2 s w v : ℕ} {B_res C_res:Multiset ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hf1:3≤ f1) (hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hres_sum:2 * (B_res.card+C_res.card)≤ B_res.sum+C_res.sum)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+B_res.sum+Lb.sum=d) (hLc_sum:v+C_res.sum+Lc.sum=d)
   (hBC:Lb.length+Lc.length+B_res.card+C_res.card=f1+f2 - 3)
   (hres_le:B_res.card+C_res.card≤ f2 - 1)
   (hP_hi :
     (1+_e Lc (f1 - 2 - min Lb.length (f1 - 2))≤ w+_a Lb (min Lb.length (f1 - 2))) ∧
     (f1≤ w+_a Lb (min Lb.length (f1 - 2))) ∧
     (1+_e Lc (f1 - 2 - min Lb.length (f1 - 2))≤ d - f2))
   (hQ_lo :
     (2+_e Lb (max 0 (f1 - 2 - Lc.length))≤ (v - 1)+_a Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length))) ∧
     (2+_e Lb (max 0 (f1 - 2 - Lc.length))≤ d - f2) ∧
     (f1≤ (v - 1)+_a Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length)))) :
   (∃ k,k≤ Lb.length∧k≤ f1 - 2∧f1 - 2 - k≤ Lc.length ∧
     max (max (2+_e Lb k) (1+_e Lc (f1 - 2 - k))) f1 ≤
     min (min (w+_a Lb k) ((v - 1)+_a Lc (f1 - 2 - k))) (d - f2)) ∨
   (∃ k,k < Lb.length∧1≤ f1 - 2 - k∧f1 - 2 - k≤ Lc.length ∧
     w+_a Lb k < 1+_e Lc (f1 - 2 - k) ∧
     (v - 1)+_a Lc (f1 - 2 - k - 1) < 2+_e Lb (k+1)):=by
 by_contra hneither
 push Not at hneither;rcases hneither with ⟨hno_ov,hno_j11⟩
 have hlohi:max 0 (f1 - 2 - Lc.length)≤ min Lb.length (f1 - 2):=by omega
 have hnojump:=fun k (hlo_k:max 0 (f1 - 2 - Lc.length)≤ k) (hk_hi:k < min Lb.length (f1 - 2)) =>
   _cd hsort_b hsort_c hf1 hf2 hs2 hd_eq hw3 hv3 hwv7 hres_sum
     hLb_bd hLc_bd hLb_sum hLc_sum hBC (by omega) (by omega) (by omega)
     (hno_j11 k (by omega) (by omega) (by omega))
 rcases _cr hlohi
   (fun k => 1+_e Lc (f1 - 2 - k)≤ w+_a Lb k)
   (fun k => f1≤ w+_a Lb k)
   (fun k => 1+_e Lc (f1 - 2 - k)≤ d - f2)
   (fun k => 2+_e Lb k≤ (v - 1)+_a Lc (f1 - 2 - k))
   (fun k => 2+_e Lb k≤ d - f2)
   (fun k => f1≤ (v - 1)+_a Lc (f1 - 2 - k))
   hP_hi hQ_lo hnojump with ⟨k,hlo_k,hk_hi,hp1,hp2,hp3',hq1,hq2,hq3⟩
 have hle_b:=_i hsort_b (k:=k) (by omega)
 have hle_c:=_i hsort_c (k:=f1 - 2 - k) (by omega)
 exact absurd (by omega) (not_le.mpr (hno_ov k (by omega) (by omega) (by omega)))

private lemma _a2 {d f1 f2 s w v : ℕ} {B_res C_res:Multiset ℕ} {Lb Lc:List ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+B_res.sum+Lb.sum=d) (hLc_sum:v+C_res.sum+Lc.sum=d)
   (hBC:Lb.length+Lc.length+B_res.card+C_res.card=f1+f2 - 3)
   (hres_le:B_res.card+C_res.card≤ f2 - 1)
   (hB_hi_ok:Lb.length < f1 - 2 →
     B_res.sum+2≤ v+C_res.sum+2 * (f2 - 1 - (B_res.card+C_res.card)) ∧
     f2+1≤ v+C_res.sum+2 * (f2 - 1 - (B_res.card+C_res.card)))
   (hC_lo_ok:Lc.length < f1 - 2 →
     C_res.sum+2≤ w+B_res.sum+2 * (f2 - 1 - (B_res.card+C_res.card)) ∧
     f2+1≤ w+B_res.sum+2 * (f2 - 1 - (B_res.card+C_res.card))) :
   ((1+_e Lc (f1 - 2 - min Lb.length (f1 - 2))≤ w+_a Lb (min Lb.length (f1 - 2))) ∧
     (f1≤ w+_a Lb (min Lb.length (f1 - 2))) ∧
     (1+_e Lc (f1 - 2 - min Lb.length (f1 - 2))≤ d - f2)) ∧
   ((2+_e Lb (max 0 (f1 - 2 - Lc.length))≤ (v - 1)+_a Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length))) ∧
     (2+_e Lb (max 0 (f1 - 2 - Lc.length))≤ d - f2) ∧
     (f1≤ (v - 1)+_a Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length)))):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1;constructor
 · by_cases hhiB:f1 - 2≤ Lb.length
   · rw [Nat.min_eq_right hhiB,Nat.sub_self];have hmin0:_e Lc 0=0:=rfl;have hmax_ge:=_f hLb2 (k:=f1 - 2) hhiB
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [Nat.min_eq_left (by omega)]
     have hmax_all:_a Lb Lb.length=Lb.sum:=by simp [_a]
     have hcompl:=_d Lc (k:=f1 - 2 - Lb.length) (by omega)
     have hmax_c:=_f hLc2 (k:=Lc.length - (f1 - 2 - Lb.length)) (by omega)
     have hrem_eq:Lc.length - (f1 - 2 - Lb.length)=f2 - 1 - (B_res.card+C_res.card):=by omega
     rw [hrem_eq] at hcompl hmax_c
     have hok:=hB_hi_ok (by omega)
     have hLb_ge2:2 * Lb.length≤ Lb.sum:=by
       simpa [_a] using _f hLb2 (k:=Lb.length) le_rfl
     have hLc_ge2:2 * Lc.length≤ Lc.sum:=by
       simpa [_a] using _f hLc2 (k:=Lc.length) le_rfl
     rw [hmax_all]
     exact ⟨by omega,by omega,by omega⟩
 · by_cases hloC:f1 - 2≤ Lc.length
   · rw [show max 0 (f1 - 2 - Lc.length)=0 by omega,Nat.sub_zero]
     have hmin0:_e Lb 0=0:=rfl;have hmax_ge:=_f hLc2 (k:=f1 - 2) hloC
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [show max 0 (f1 - 2 - Lc.length)=f1 - 2 - Lc.length by omega,
       show f1 - 2 - (f1 - 2 - Lc.length)=Lc.length by omega]
     have hmax_all:_a Lc Lc.length=Lc.sum:=by simp [_a]
     have hcompl:=_d Lb (k:=f1 - 2 - Lc.length) (by omega)
     have hmax_b:=_f hLb2 (k:=Lb.length - (f1 - 2 - Lc.length)) (by omega)
     have hrem_eq:Lb.length - (f1 - 2 - Lc.length)=f2 - 1 - (B_res.card+C_res.card):=by omega
     rw [hrem_eq] at hcompl hmax_b
     have hok:=hC_lo_ok (by omega)
     have hLb_ge2:2 * Lb.length≤ Lb.sum:=by
       simpa [_a] using _f hLb2 (k:=Lb.length) le_rfl
     have hLc_ge2:2 * Lc.length≤ Lc.sum:=by
       simpa [_a] using _f hLc2 (k:=Lc.length) le_rfl
     rw [hmax_all]
     exact ⟨by omega,by omega,by omega⟩

private lemma _c8 {f1 w v k : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hk_lt:k < Lb.length) (hkc_pos:1≤ f1 - 2 - k) (hkc_le:f1 - 2 - k≤ Lc.length)
   (hjp:w+_a Lb k < 1+_e Lc (f1 - 2 - k))
   (hjq:(v - 1)+_a Lc (f1 - 2 - k - 1) < 2+_e Lb (k+1)) :
   w+v≤ Lb[0]'(by omega)+Lc[0]'(by omega)+2:=by
 have hgc_b:=_Q hsort_b hk_lt
 have hgc_c:_e Lc (f1 - 2 - k)≤ _a Lc (f1 - 2 - k - 1)+Lc[0]'(by omega):=by
   have h:=_Q hsort_c (k:=f1 - 2 - k - 1) (by omega)
   rwa [show f1 - 2 - k - 1+1=f1 - 2 - k by omega] at h
 omega

private lemma _aP {d p q w v rB rC k1 k2 : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hw3:3≤ w) (hv3:3≤ v) (hrB2:2≤ rB) (hrB_w:rB≤ w) (hrC2:2≤ rC) (hrC_v:rC≤ v)
   (hLc_le : ∀ y ∈ Lc,y≤ v)
   (hLb_sum:1+w+rB+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 5)
   (hk1_lt:k1 < Lb.length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ Lc.length)
   (hj1_p:w+_a Lb k1 < 1+_e Lc (q - 2 - k1))
   (hj1_q:(v - 1)+_a Lc (q - 2 - k1 - 1) < 2+_e Lb (k1+1))
   (hk2_lt:k2 < Lb.length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ Lc.length)
   (hj2_p:w+_a Lb k2 < 1+_e Lc (p - 2 - k2))
   (hj2_q:(v - 1)+_a Lc (p - 2 - k2 - 1) < 2+_e Lb (k2+1)) :
   k1+k2+1=Lb.length∧(q - 2 - k1 - 1)+(p - 2 - k2 - 1)=Lc.length ∧
   v+w+rB≤ rC+Lb[0]'(by omega)+3 ∧
   w+v≤ Lb[0]'(by omega)+Lc[0]'(by omega)+2:=by
 set B:=Lb.length;set C:=Lc.length;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2
 have hsum_idx:(k1+k2)+(kc1+kc2)=B+C+1:=by omega
 by_cases hge_B:B≤ k1+k2
 · exfalso
   have hmax_b_sum:Lb.sum≤ _a Lb k1+_a Lb k2:=by
     have h1:=_a3 Lb (show Lb.length - k2≤ k1 by omega)
     have h2:=_i hsort_b (k:=k2) (by omega)
     have h3:=_d Lb (k:=k2) (by omega);omega
   have hmin_c_sum:_e Lc kc1+_e Lc kc2≤ Lc.sum+v:=by
     have h1:=_aq Lc (show kc1 - 1≤ Lc.length - kc2 by omega)
     have h2':_e Lc kc1≤ _e Lc (kc1 - 1)+v:=by
       have hkc_eq:kc1=(kc1 - 1)+1:=by omega
       have htake:_e Lc ((kc1 - 1)+1)=_e Lc (kc1 - 1)+Lc[kc1 - 1]'(by omega):=by
         rw [_e,_e,List.take_succ_eq_append_getElem (by omega:kc1 - 1 < Lc.length),
           sum_append,List.sum_singleton]
       have hle:=hLc_le _ (getElem_mem (by omega:kc1 - 1 < Lc.length))
       calc _e Lc kc1=_e Lc ((kc1 - 1)+1):=congrArg (_e Lc) hkc_eq
         _=_e Lc (kc1 - 1)+Lc[kc1 - 1]'(by omega):=htake
         _≤ _e Lc (kc1 - 1)+v:=by omega
     have h3:=_i hsort_c (k:=kc2) (by omega)
     have h4:=_d Lc (k:=Lc.length - kc2) (by omega)
     rw [show Lc.length - (Lc.length - kc2)=kc2 by omega] at h4;omega
   omega
 by_cases hle_B2:k1+k2+2≤ B
 · exfalso
   have hmax_c_sum:Lc.sum≤ _a Lc (kc1 - 1)+_a Lc (kc2 - 1):=by
     have h1:=_a3 Lc (show Lc.length - (kc2 - 1)≤ kc1 - 1 by omega)
     have h2:=_i hsort_c (k:=kc2 - 1) (by omega)
     have h3:=_d Lc (k:=kc2 - 1) (by omega);omega
   have hmin_b_sum:_e Lb (k1+1)+_e Lb (k2+1)≤ Lb.sum:=by
     have h1:=_aq Lb (show k1+1≤ Lb.length - (k2+1) by omega)
     have h2:=_i hsort_b (k:=k2+1) (by omega)
     have h3:=_d Lb (k:=Lb.length - (k2+1)) (by omega)
     rw [show Lb.length - (Lb.length - (k2+1))=k2+1 by omega] at h3;omega
   omega
 have hsum_B:k1+k2+1=B:=by omega
 have hmax_c_sum:Lc.sum≤ _a Lc (kc1 - 1)+_a Lc (kc2 - 1):=by
   have h1:=_i hsort_c (k:=kc2 - 1) (by omega)
   have h2:=_d Lc (k:=kc2 - 1) (by omega)
   rw [show Lc.length - (kc2 - 1)=kc1 - 1 by omega] at h2;omega
 have hmin_b_succ:=_O hsort_b hsum_B;have hgc:=_c8 hsort_b hsort_c hk1_lt hkc1_pos hkc1_le hj1_p hj1_q
 refine ⟨hsum_B,by omega,by omega,hgc⟩

private lemma _bn {d p q w v rC k1 k2 : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (_hw3:3≤ w) (hv3:3≤ v) (hrC2:2≤ rC) (hbound:rC+4≤ w+v)
   (hLb_le : ∀ x ∈ Lb,x≤ w) (hLc_le : ∀ y ∈ Lc,y≤ v)
   (hLb_sum:1+w+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 4)
   (hk1_lt:k1 < Lb.length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ Lc.length)
   (hj1_p:w+_a Lb k1 < 1+_e Lc (q - 2 - k1))
   (hj1_q:(v - 1)+_a Lc (q - 2 - k1 - 1) < 2+_e Lb (k1+1))
   (hk2_lt:k2 < Lb.length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ Lc.length)
   (hj2_p:w+_a Lb k2 < 1+_e Lc (p - 2 - k2))
   (hj2_q:(v - 1)+_a Lc (p - 2 - k2 - 1) < 2+_e Lb (k2+1)) :
   False:=by
 set B:=Lb.length;set C:=Lc.length;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2
 have hsum_idx:(k1+k2)+(kc1+kc2)=B+C:=by omega
 by_cases hge_B:B≤ k1+k2
 · have hmax_b_sum:Lb.sum≤ _a Lb k1+_a Lb k2:=by
     have h1:=_a3 Lb (show Lb.length - k2≤ k1 by omega)
     have h2:=_i hsort_b (k:=k2) (by omega)
     have h3:=_d Lb (k:=k2) (by omega);omega
   have hmin_c_sum:_e Lc kc1+_e Lc kc2≤ Lc.sum:=by
     have h1:=_aq Lc (show kc1≤ Lc.length - kc2 by omega)
     have h2:=_i hsort_c (k:=kc2) (by omega)
     have h3:=_d Lc (k:=Lc.length - kc2) (by omega)
     rw [show Lc.length - (Lc.length - kc2)=kc2 by omega] at h3;omega
   omega
 by_cases hle_B2:k1+k2+2≤ B
 · have hmax_c_sum:Lc.sum≤ _a Lc (kc1 - 1)+_a Lc (kc2 - 1):=by
     have h1:=_a3 Lc (show Lc.length - (kc2 - 1)≤ kc1 - 1 by omega)
     have h2:=_i hsort_c (k:=kc2 - 1) (by omega)
     have h3:=_d Lc (k:=kc2 - 1) (by omega);omega
   have hmin_b_sum:_e Lb (k1+1)+_e Lb (k2+1)≤ Lb.sum:=by
     have h1:=_aq Lb (show k1+1≤ Lb.length - (k2+1) by omega)
     have h2:=_i hsort_b (k:=k2+1) (by omega)
     have h3:=_d Lb (k:=Lb.length - (k2+1)) (by omega)
     rw [show Lb.length - (Lb.length - (k2+1))=k2+1 by omega] at h3;omega
   omega

 have hsum_B:k1+k2+1=B:=by omega
 have hsum_C:(kc1 - 1)+(kc2 - 1)+1=C:=by omega
 have hmin_c_succ:_e Lc kc1+_e Lc kc2≤ Lc.sum+Lc[0]'(by omega):=by
   have h:=_O hsort_c hsum_C
   rwa [show kc1 - 1+1=kc1 by omega,show kc2 - 1+1=kc2 by omega] at h
 have hmax_b_lo:Lb.sum≤ _a Lb k1+_a Lb k2+Lb[0]'(by omega):=by
   have h1:=_d Lb (k:=k1+1) (by omega)
   rw [show Lb.length - (k1+1)=k2 by omega] at h1
   have h2:=_Q hsort_b hk1_lt;omega
 have hb0_le:Lb[0]'(by omega)≤ w:=hLb_le _ (getElem_mem (by omega))
 have hc0_le:Lc[0]'(by omega)≤ v:=hLc_le _ (getElem_mem (by omega))
 omega

private lemma _aL {d f1 f2 s w v k : ℕ}
   {B_res C_res Bp Cp B1 B2_rem C1 C2_rem:Multiset ℕ} {d1 w1 v1 w2 v2 : ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hBp_sp:Bp=B1+B2_rem) (hCp_sp:Cp=C1+C2_rem)
   (hB1c:B1.card=k) (hC1c:C1.card=f1 - 2 - k) (hk_f:k≤ f1 - 2)
   (hw1:1≤ w1) (hv1:1≤ v1) (hwv1:3≤ w1+v1) (hww:w1+w2=w) (hvv:v1+v2=v)
   (hB1s:w1+1+B1.sum=d1) (hC1s:v1+C1.sum=d1) (hd1_lo:f1≤ d1) (hd1_hi:d1+f2≤ d)
   (hT2:_h (d - d1) (w2::ₘ(B_res+B2_rem)) (v2::ₘ(C_res+C2_rem)) w2 v2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 have hB1_pos : ∀ x ∈ B1,0 < x:=fun x hx => by
   have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inl hx))).1;omega
 have hC1_pos : ∀ y ∈ C1,0 < y:=fun y hy => by
   have:=(hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inl hy))).1;omega
 have hB2c:B2_rem.card+k=Bp.card:=by
   have:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at this;omega
 have hC2c:C2_rem.card+(f1 - 2 - k)=Cp.card:=by
   have:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at this;omega
 have hT1:_h d1 (w1::ₘ1::ₘB1) (v1::ₘC1) w1 v1:=by
   apply _aX d1 (by simp only [card_cons,hB1c,hC1c];omega)
     hw1 hv1 hwv1
   · intro x hx;rcases mem_cons.mp hx with rfl | hxb;exact Nat.one_pos;exact hB1_pos x hxb
   · exact hC1_pos
   · simp only [sum_cons];omega
   · omega
   · simp only [card_cons,hB1c,hC1c];omega
   · exact Or.inl (mem_cons_self 1 B1)
 rcases _bx hT1 hT2 with ⟨x_p,y_p,z_p,hfx,hfy,hfz,hxyz,htr⟩
 apply _c9 (show d1+(d - d1)=d by omega)
 refine ⟨x_p,y_p,z_p,?_,?_,?_,hxyz,htr⟩
 · rw [hfx]
   have h1:(1::ₘB1).card+C1.card+1=f1:=by simp only [card_cons,hB1c,hC1c];omega
   have h2:(B_res+B2_rem).card+(C_res+C2_rem).card+1=f2:=by
     simp only [card_add];omega
   rw [h1,h2]
   have hs_eq:(d1 - f1)+(d - d1 - f2)=s:=by omega
   rw [← hs_eq,replicate_add];simp only [← singleton_add];abel
 · rw [hfy,hww,hBp_sp];simp only [← singleton_add];abel
 · rw [hfz,hvv,hCp_sp];simp only [← singleton_add];abel

private lemma _P {d f1 f2 s w v k : ℕ}
   {B_res C_res Bp Cp B1 B2_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v)
   (hBres_ge2 : ∀ x ∈ B_res,2≤ x) (hCres_ge2 : ∀ y ∈ C_res,2≤ y)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+B_res.sum+Bp.sum=d) (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hBp_sp:Bp=B1+B2_rem) (hB1c:B1.card=k) (hk_f:k≤ f1 - 2) (hkc_le:f1 - 2 - k≤ Cp.card)
   (hB2_ne:B_res+B2_rem≠ 0)
   (hd1_le:(w+B1.sum)+f2+1≤ d)
   (hov_lo1:1+_e (Cp.sort (· ≤ ·)) (f1 - 2 - k)≤ w+B1.sum)
   (hov_f1:f1≤ w+B1.sum)
   (hlt1:w+B1.sum < (v - 1)+_a (Cp.sort (· ≤ ·)) (f1 - 2 - k))
   (hgcd_T2 : ∀ (C2_rem:Multiset ℕ) (v2 : ℕ),
     C2_rem≤ Cp→ 2≤ v2→ v2+C_res.sum+C2_rem.sum=d - (w+B1.sum) →
     C2_rem.card=Cp.card - (f1 - 2 - k) →
     ((B_res+B2_rem)+((v2 - 1)::ₘ(C_res+C2_rem))).gcd * (f2 - 1)≤ d - (w+B1.sum) - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lc:=Cp.sort (· ≤ ·)
 set kc:=f1 - 2 - k
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp:=sort_eq Cp (· ≤ ·)
 have hLc_len:Lc.length=Cp.card:=length_sort (· ≤ ·)
 have hgap_c:_bX (v - 2) Lc:=by
   intro i hi
   have hi':i < Lc.length:=by omega
   have h1:=hCp_bd Lc[i] ((mem_sort (· ≤ ·)).mp (getElem_mem hi'))
   have h2:=hCp_bd Lc[i+1] ((mem_sort (· ≤ ·)).mp (getElem_mem hi))
   omega
 set d1:=w+B1.sum
 have hstep_c:d1+1 - (v - 1)≤ _e Lc kc∨_a Lc kc≤ d1 - 1 ∨
     v - 2≤ (d1 - 1) - (d1+1 - (v - 1))+1:=by
   by_cases h0:d1+1 - (v - 1)=0
   · exact Or.inl (by omega)
   · exact Or.inr (Or.inr (by omega))
 rcases _ak hsort_c hgap_c (by omega:kc≤ Lc.length) (by omega) (by omega)
   (by omega) hstep_c with ⟨C1,C2_rem,hCp_sp,hC1c,hSC_lo,hSC_hi⟩
 rw [hLc_coe] at hCp_sp;set v1:=d1 - C1.sum;set v2:=v - v1
 have hB2_card:B2_rem.card=Bp.card - k:=by
   have:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at this;omega
 have hC2_card:C2_rem.card=Cp.card - kc:=by
   have:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at this;omega
 have hB2_sum:B1.sum+B2_rem.sum=Bp.sum:=by
   have:=congrArg Multiset.sum hBp_sp;simp only [sum_add] at this;omega
 have hC2_sum:C1.sum+C2_rem.sum=Cp.sum:=by
   have:=congrArg Multiset.sum hCp_sp;simp only [sum_add] at this;omega
 have hf2_eq:(B_res+B2_rem).card+((v2 - 1)::ₘ(C_res+C2_rem)).card - 1=f2 - 1:=by
   simp only [card_cons,card_add,hB2_card,hC2_card]
   have hkb:k≤ Bp.card:=by
     have:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at this;omega
   clear * - hBC hkb hk_f hkc_le hf1 hf2 kc;omega
 have hT2_mt:_g (d - d1 - 1) (B_res+B2_rem) ((v2 - 1)::ₘ(C_res+C2_rem)):=by
   apply _l f2
   · clear * - hf2_eq hf2;omega
   · exact hB2_ne
   · exact cons_ne_zero
   · intro x hx;rcases mem_add.mp hx with hr | hb
     · have:=hBres_ge2 x hr;omega
     · have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inr hb))).1;omega
   · intro y hy;rcases mem_cons.mp hy with rfl | hy1
     · clear * - hSC_lo hSC_hi hv3 v1 v2;omega
     · rcases mem_add.mp hy1 with hr | hc
       · have:=hCres_ge2 y hr;omega
       · have:=(hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inr hc))).1;omega
   · simp only [sum_add];clear * - hB_sum hB2_sum hd1_le d1;omega
   · simp only [sum_cons,sum_add];clear * - hC_sum hC2_sum hSC_lo hSC_hi hv3 hd1_le v1 v2 d1;omega
   · rw [hf2_eq]
     exact hgcd_T2 C2_rem v2 (hCp_sp ▸ le_add_left _ _)
       (by clear * - hSC_lo hSC_hi hv3 v1 v2;omega)
       (by clear * - hC_sum hC2_sum hSC_lo hSC_hi hv3 hd1_le v1 v2 d1;omega) hC2_card
 have hT2:_h (d - d1) (1::ₘ(B_res+B2_rem)) (v2::ₘ(C_res+C2_rem)) 1 v2 :=
   _ah (by clear * - hSC_lo hSC_hi hv3 v1 v2;omega)
     (by clear * - hd1_le hf2;omega)
     (by clear * - hf2_eq hd1_le hf2;simp only [card_cons] at hf2_eq;omega) hT2_mt
 exact _aL (w1:=w - 1) (v1:=v1) (w2:=1) (v2:=v2)
   hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
   (by clear * - hw3;omega) (by clear * - hSC_hi hw3 v1 d1;omega)
   (by clear * - hw3 hSC_hi v1 d1;omega) (by clear * - hw3;omega)
   (by clear * - hSC_lo hSC_hi hw3 hv3 v1 v2 d1;omega) (by clear * - hw3 d1;omega)
   (by clear * - hSC_hi hw3 v1 d1;omega) hov_f1 (by clear * - hd1_le;omega) hT2

private lemma _a1 {d f1 f2 s w v k : ℕ}
   {B_res C_res Bp Cp C1 C2_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v)
   (hBres_ge2 : ∀ x ∈ B_res,2≤ x) (hCres_ge2 : ∀ y ∈ C_res,2≤ y)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+B_res.sum+Bp.sum=d) (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hCp_sp:Cp=C1+C2_rem) (hk_le:k≤ Bp.card) (hk_f:k≤ f1 - 2) (hC1c:C1.card=f1 - 2 - k)
   (hC2_ne:C_res+C2_rem≠ 0)
   (hd1_le:((v - 1)+C1.sum)+f2+1≤ d)
   (hov_lo2:2+_e (Bp.sort (· ≤ ·)) k≤ (v - 1)+C1.sum)
   (hov_f1:f1≤ (v - 1)+C1.sum)
   (hlt2:(v - 1)+C1.sum < w+_a (Bp.sort (· ≤ ·)) k)
   (hgcd_T2 : ∀ (B2_rem:Multiset ℕ) (w2 : ℕ),
     B2_rem≤ Bp→ 2≤ w2→ w2≤ w - 1→ w2+B_res.sum+B2_rem.sum=d - ((v - 1)+C1.sum) →
     B2_rem.card=Bp.card - k →
     (((w2 - 1)::ₘ(B_res+B2_rem))+(C_res+C2_rem)).gcd * (f2 - 1)≤ d - ((v - 1)+C1.sum) - 1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp.sort (· ≤ ·)
 set kc:=f1 - 2 - k
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp:=sort_eq Bp (· ≤ ·)
 have hLb_len:Lb.length=Bp.card:=length_sort (· ≤ ·)
 have hgap_b:_bX (w - 2) Lb:=by
   intro i hi
   have hi':i < Lb.length:=by omega
   have h1:=hBp_bd Lb[i] ((mem_sort (· ≤ ·)).mp (getElem_mem hi'))
   have h2:=hBp_bd Lb[i+1] ((mem_sort (· ≤ ·)).mp (getElem_mem hi))
   omega
 set d1:=(v - 1)+C1.sum
 have hstep_b:d1+1 - w≤ _e Lb k∨_a Lb k≤ d1 - 2 ∨
     w - 2≤ (d1 - 2) - (d1+1 - w)+1:=by
   by_cases h0:d1+1 - w=0
   · exact Or.inl (by omega)
   · exact Or.inr (Or.inr (by omega))
 rcases _ak hsort_b hgap_b (by omega:k≤ Lb.length) (by omega) (by omega)
   (by omega) hstep_b with ⟨B1,B2_rem,hBp_sp,hB1c,hSB_lo,hSB_hi⟩
 rw [hLb_coe] at hBp_sp;set w1:=d1 - 1 - B1.sum;set w2:=w - w1
 have hB2_card:B2_rem.card=Bp.card - k:=by
   have:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at this;omega
 have hC2_card:C2_rem.card=Cp.card - kc:=by
   have:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at this;omega
 have hB2_sum:B1.sum+B2_rem.sum=Bp.sum:=by
   have:=congrArg Multiset.sum hBp_sp;simp only [sum_add] at this;omega
 have hC2_sum:C1.sum+C2_rem.sum=Cp.sum:=by
   have:=congrArg Multiset.sum hCp_sp;simp only [sum_add] at this;omega
 have hf2_eq:((w2 - 1)::ₘ(B_res+B2_rem)).card+(C_res+C2_rem).card - 1=f2 - 1:=by
   simp only [card_cons,card_add,hB2_card,hC2_card]
   have hkc_le:kc≤ Cp.card:=by
     have:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at this;omega
   clear * - hBC hk_le hk_f hkc_le hf1 hf2 kc;omega
 have hT2_mt:_g (d - d1 - 1) ((w2 - 1)::ₘ(B_res+B2_rem)) (C_res+C2_rem):=by
   apply _l f2
   · clear * - hf2_eq hf2;omega
   · exact cons_ne_zero
   · exact hC2_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx1
     · clear * - hSB_lo hSB_hi hw3 w1 w2;omega
     · rcases mem_add.mp hx1 with hr | hb
       · have:=hBres_ge2 x hr;omega
       · have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inr hb))).1;omega
   · intro y hy;rcases mem_add.mp hy with hr | hc
     · have:=hCres_ge2 y hr;omega
     · have:=(hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inr hc))).1;omega
   · simp only [sum_cons,sum_add];clear * - hB_sum hB2_sum hSB_lo hSB_hi hw3 hv3 hd1_le w1 w2 d1;omega
   · simp only [sum_add];clear * - hC_sum hC2_sum hv3 hd1_le d1;omega
   · rw [hf2_eq]
     exact hgcd_T2 B2_rem w2 (hBp_sp ▸ le_add_left _ _)
       (by clear * - hSB_lo hSB_hi hw3 w1 w2;omega)
       (by clear * - hSB_lo hSB_hi hw3 hv3 w1 w2 d1;omega)
       (by clear * - hB_sum hB2_sum hSB_lo hSB_hi hw3 hv3 hd1_le w1 w2 d1;omega) hB2_card
 have hT2:_h (d - d1) (w2::ₘ(B_res+B2_rem)) (1::ₘ(C_res+C2_rem)) w2 1 :=
   _aU (by clear * - hSB_lo hSB_hi hw3 w1 w2;omega)
     (by clear * - hd1_le hf2;omega)
     (by clear * - hf2_eq hd1_le hf2;simp only [card_cons] at hf2_eq;omega) hT2_mt
 exact _aL (w1:=w1) (v1:=v - 1) (w2:=w2) (v2:=1)
   hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
   (by clear * - hSB_hi hv3 w1 d1;omega) (by clear * - hv3;omega)
   (by clear * - hSB_hi hv3 w1 d1;omega) (by clear * - hSB_lo hSB_hi hw3 hv3 w1 w2 d1;omega)
   (by clear * - hv3;omega) (by clear * - hSB_hi hv3 w1 d1;omega)
   (by clear * - hv3 d1;omega) hov_f1 (by clear * - hd1_le;omega) hT2

private lemma _bj {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aE p;omega

private lemma _aA {d w v r1 r2 : ℕ} {br cr:Multiset ℕ}
   (_hne:w≠ v)
   (hr1:r1 ∈ br+cr) (hr2:r2 ∈ br+cr)
   (hge2 : ∀ x ∈ br+cr,2≤ x)
   (hbsum:w+br.sum=d) (hcsum:v+cr.sum=d)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ br+cr) :
   ((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd * (br.card+cr.card)≤ d - min w v:=by
 set g:=((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd
 by_cases hg1:g≤ 1
 · have hsum2:=_b (s:=br+cr) (m:=2) hge2;rw [card_add,sum_add] at hsum2
   have hle1:g * (br.card+cr.card)≤ br.card+cr.card:=by nlinarith only [hg1]
   have hmin_le:2 * min w v≤ w+v:=by omega
   clear * - hsum2 hle1 hbsum hcsum hmin_le;omega
 · have hg2:2≤ g:=by omega
   have hgr1:g ∣ r1:=gcd_dvd (mem_cons_of_mem hr1);have hgr2:g ∣ r2:=gcd_dvd (mem_cons_of_mem hr2);have hg_not_mem:g ∉ br+cr:=hnodiv g hg2 hgr1 hgr2
   have hge_2g : ∀ x ∈ br+cr,2 * g≤ x:=fun x hx => by
     have hgx:g ∣ x:=gcd_dvd (mem_cons_of_mem hx);have hx2:2≤ x:=hge2 x hx;rcases hgx with ⟨k,rfl⟩
     have hk0:k≠ 0:=by intro hk;subst hk;omega
     have hk1:k≠ 1:=by intro hk;subst hk;rw [mul_one] at hx;exact hg_not_mem hx
     have hk2:2≤ k:=by omega
     nlinarith only [hk2,hg2]
   have hsum_2g:=_b (s:=br+cr) (m:=2 * g) hge_2g;rw [card_add,sum_add] at hsum_2g
   have hmul_eq:(br.card+cr.card) * (2 * g)=2 * (g * (br.card+cr.card)):=by ring
   have hmin_le:2 * min w v≤ w+v:=by omega
   clear * - hsum_2g hmul_eq hbsum hcsum hmin_le;omega

private lemma _E {dL dR t : ℕ} {brL crL brR crR:Multiset ℕ}
   (ht1:1≤ t) (hdL:1≤ dL)
   (hL:_g dL brL (t::ₘcrL))
   (hR:_g dR (t::ₘbrR) crR) :
   _h (dL+1+dR) ((t+1)::ₘ(brL+brR)) ((t+1)::ₘ(crL+crR)) (t+1) (t+1):=by
 have hfL_le:brL.card+(t::ₘcrL).card≤ dL+1:=by
   rcases hL with ⟨x,_,_,_,_,_,_,hfx,_,_,_,_⟩;have hsum:=_bj x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hsum
   have hne:1≤ brL.card+(t::ₘcrL).card:=by simp;omega
   omega
 have hE1:_h (dL+1) (1::ₘbrL) ((t+1)::ₘcrL) 1 (t+1) :=
   _ah (by omega) (by omega) (by simp only [card_cons] at hfL_le ⊢;omega)
     (by simpa using hL)
 rcases hE1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases hR with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hf1_eq:(1::ₘbrL).card+((t+1)::ₘcrL).card - 1=brL.card+crL.card+1:=by simp;omega
 have hf2_eq:(t::ₘbrR).card+crR.card - 1=brR.card+crR.card:=by simp
 rw [hf1_eq] at hfx₁

 have hxyu₁ : oL x₁ (y₁ u₁)=brL.card+crL.card+1:=by
   have hy1_fix:y₁ u₁ = u₁ := (_N y₁ u₁).mp hyu₁
   have hz1_ne:z₁ u₁ ≠ u₁ := fun h => by
     have:=(_N z₁ u₁).mpr h;omega
   have hx1_ne:x₁ (y₁ u₁)≠ y₁ u₁ := by
     intro h;rw [hy1_fix] at h
     have ha:(x₁ * y₁ * z₁) u₁ = u₁ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;have h2:y₁ (z₁ u₁)=u₁ := x₁.injective (ha.trans h.symm);exact hz1_ne (y₁.injective (h2.trans hy1_fix.symm))
   have hne1:oL x₁ (y₁ u₁)≠ 1:=fun h => hx1_ne ((_N x₁ (y₁ u₁)).mp h);have hmem:oL x₁ (y₁ u₁) ∈ fullCycleType x₁ := _by x₁ (y₁ u₁);rw [hfx₁,mem_cons] at hmem;rcases hmem with h | h
   · exact h
   · rw [mem_replicate] at h;exact absurd h.2 hne1
 have ht_mem:t ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _k ht_mem with ⟨w₂0,hw₂0⟩;rcases hyf₂ w₂0 with ⟨u₂,hysc₂,hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = t:=by rw [← _o hysc₂,hw₂0]
 have hxyu₂ : oL x₂ (y₂ u₂)=brR.card+crR.card:=by rw [← _o hxsc₂,hgoL₂,hf2_eq]
 let i₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr (y₂ u₂));let X:=_j x₁ x₂ * swap j₁ j₂;let Y:=_j y₁ y₂ * swap i₁ i₂;let Z:=_j z₁ z₂;have hXYZ:X * Y * Z=1:=_bZ hxyz₁ hxyz₂ u₁ u₂;have htr:Transitive X Y Z:=_c0 hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnot_x : ¬ (_j x₁ x₂).SameCycle j₁ j₂ := _K x₁ x₂ (y₁ u₁) (y₂ u₂);have hnot_y : ¬ (_j y₁ y₂).SameCycle i₁ i₂ := _K y₁ y₂ u₁ u₂
 have hfx:fullCycleType X=(((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1) ::ₘ
     Multiset.replicate ((dL+1+dR) - (((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1)) 1:=by
   have h:=_X (_j x₁ x₂) hnot_x;rw [_a8,_au,_aF,hfx₁,hfx₂,hf2_eq,hxyu₁,hxyu₂] at h
   have hcard_tot:((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1 =
       (brL.card+crL.card+1)+(brR.card+crR.card):=by
     simp only [card_cons,card_add];omega
   have hrep_tot:(dL+1 - (brL.card+crL.card+1))+(dR - (brR.card+crR.card)) =
       (dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card)):=by
     have h1:brL.card+crL.card+1≤ dL+1:=by
       have hs:=_bj x₁;rw [hfx₁,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     have h2:brR.card+crR.card≤ dR:=by
       have hs:=_bj x₂;rw [hfx₂,hf2_eq,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     omega
   rw [hcard_tot]
   have h2:fullCycleType X+({brL.card+crL.card+1}+{brR.card+crR.card}) =
       (((brL.card+crL.card+1)+(brR.card+crR.card)) ::ₘ
         Multiset.replicate ((dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card))) 1) +
       ({brL.card+crL.card+1}+{brR.card+crR.card}):=by
     calc fullCycleType X+({brL.card+crL.card+1}+{brR.card+crR.card})
         = fullCycleType X+{brL.card+crL.card+1,brR.card+crR.card}:=rfl
       _=((brL.card+crL.card+1)::ₘMultiset.replicate (dL+1 - (brL.card+crL.card+1)) 1) +
           ((brR.card+crR.card)::ₘMultiset.replicate (dR - (brR.card+crR.card)) 1) +
           {(brL.card+crL.card+1)+(brR.card+crR.card)}:=h
       _=(((brL.card+crL.card+1)+(brR.card+crR.card)) ::ₘ
             Multiset.replicate ((dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card))) 1) +
           ({brL.card+crL.card+1}+{brR.card+crR.card}):=by
           rw [← hrep_tot,replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy:fullCycleType Y=(t+1)::ₘ(brL+brR):=by
   have h:=_X (_j y₁ y₂) hnot_y;rw [_a8,_au,_aF,hfy₁,hfy₂,hyu₁,hyu₂] at h
   have h2:fullCycleType Y+({1}+{t})=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
     calc fullCycleType Y+({1}+{t})=fullCycleType Y+{1,t}:=rfl
       _=(1::ₘbrL)+(t::ₘbrR)+{1+t}:=h
       _=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
           rw [show 1+t=t+1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz:fullCycleType Z=(t+1)::ₘ(crL+crR):=by
   rw [show Z=_j z₁ z₂ from rfl,_a8,hfz₁,hfz₂];simp only [← singleton_add];abel
 have hYu:oL Y i₁ = t+1:=by
   rw [show Y=_j y₁ y₂ * swap i₁ i₂ from rfl,_as (_j y₁ y₂) hnot_y,
     _au,_aF,hyu₁,hyu₂];omega
 have hZu:oL Z i₁ = t+1:=by
   rw [show Z=_j z₁ z₂ from rfl,_au,hzu₁]
 exact ⟨X,Y,Z,i₁,hXYZ,htr,hfx,hfy,hfz,hYu,hZu⟩

private lemma _bN (t : ℕ) (ht:1≤ t):_g t {t} {t}:=by
 apply _l _ rfl
 · exact singleton_ne_zero _
 · exact singleton_ne_zero _
 · intro x hx;rw [mem_singleton.mp hx];omega
 · intro y hy;rw [mem_singleton.mp hy];omega
 · simp
 · simp
 · simp only [card_singleton];have:({t}+{t}:Multiset ℕ).gcd≤ t :=
     _ay ht (gcd_dvd (by simp))
   omega

private lemma _G {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ cr)
   (hmt:_g d br cr) :
   _h (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1):=by
 have hce:t::ₘcr.erase t=cr:=cons_erase ht_mem;rw [← hce] at hmt;have h:=_E ht1 hd1 hmt (_bN t ht1)
 have hcast:d+1+t=d+t+1:=by omega
 have h1:=_U hcast h;rw [add_zero] at h1
 have hcr:cr.erase t+{t}=cr:=by rw [add_comm,singleton_add,hce]
 rwa [hcr] at h1

private lemma _bQ {d : ℕ} {br cr:Multiset ℕ} (hmt:_g d br cr) :
   _g d cr br:=by
 rcases hmt with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   have h1:y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   rw [_y hxyz'];rw [_y hxyz] at htr
   have hle:Subgroup.closure ({y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hzy : ∀ w,z⁻¹ w=x (y w):=fun w => by
   have ha:(x * y * z) (z⁻¹ w)=z⁻¹ w:=by rw [hxyz];rfl
   have hzz:z (z⁻¹ w)=w:=by
     have h:=congrArg (· w) (mul_inv_cancel z)
     simp only [Perm.mul_apply,Perm.one_apply] at h;exact h
   simp only [Perm.mul_apply,hzz] at ha;exact ha.symm
 have hsc_inv : ∀ (p:Perm (Fin d)) (a b),p⁻¹.SameCycle a b↔p.SameCycle a b :=
   fun p a b => ⟨fun ⟨n,hn⟩ => ⟨-n,by simpa using hn⟩,fun ⟨n,hn⟩ => ⟨-n,by simpa using hn⟩⟩
 have hsc_x : ∀ w,x.SameCycle (y w) (x (y w)):=fun w => ⟨1,by simp⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',by rw [_cu,hgoL,add_comm],
   by rw [_a4,hfx,add_comm],by rw [_a4,hfz],
   by rw [_a4,hfy],?_,?_⟩
 · intro u;rcases hzf u with ⟨e,he1,he2⟩
   exact ⟨e,(hsc_inv z _ _).mpr he1,(hsc_inv x _ _).mpr (by rw [hzy];exact he2.trans (hsc_x e))⟩
 · intro u;rcases hyf u with ⟨e,he1,he2⟩
   exact ⟨e,(hsc_inv y _ _).mpr he1,(hsc_inv x _ _).mpr (by rw [hzy];exact he2.trans (hsc_x e))⟩

private lemma _I {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ br)
   (hmt:_g d br cr) :
   _h (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1) :=
 _aQ (_G ht1 hd1 ht_mem (_bQ hmt))

private lemma _S {d r1 r2 : ℕ} {br cr:Multiset ℕ}
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hr1:r1 ∈ br+cr) (hr2:r2 ∈ br+cr)
   (hge2 : ∀ x ∈ br+cr,2≤ x)
   (hbsum:br.sum=d) (hcsum:cr.sum=d)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ br+cr) :
   _g d br cr:=by
 apply _l _ rfl
 · exact hbr_ne
 · exact hcr_ne
 · intro x hx;have:=hge2 x (mem_add.mpr (Or.inl hx));omega
 · intro y hy;have:=hge2 y (mem_add.mpr (Or.inr hy));omega
 · exact hbsum
 · exact hcsum
 · set g:=(br+cr).gcd
   by_cases hg1:g≤ 1
   · have hsum2:=_b (s:=br+cr) (m:=2) hge2;rw [card_add,sum_add,hbsum,hcsum] at hsum2;have hsub:br.card+cr.card - 1≤ br.card+cr.card:=Nat.sub_le _ _;nlinarith only [hsum2,hg1,hsub]
   · have hg2:2≤ g:=by omega
     have hnot:g ∉ br+cr:=hnodiv g hg2 (gcd_dvd hr1) (gcd_dvd hr2)
     have h2g : ∀ x ∈ br+cr,2 * g≤ x:=fun x hx => by
       rcases gcd_dvd hx with ⟨k,rfl⟩;have hx2:=hge2 _ hx
       have hk0:k≠ 0:=by intro hk;subst hk;omega
       have hk1:k≠ 1:=by intro hk;subst hk;rw [mul_one] at hx;exact hnot hx
       have hk2:2≤ k:=by omega
       change 2 * g≤ g * k;nlinarith only [hk2,hg2]
     have hsum2g:=_b (s:=br+cr) (m:=2 * g) h2g;rw [card_add,sum_add,hbsum,hcsum] at hsum2g
     have hmul:(br.card+cr.card) * (2 * g)=2 * (g * (br.card+cr.card)):=by ring
     have hsub:g * (br.card+cr.card - 1)≤ g * (br.card+cr.card) :=
       Nat.mul_le_mul_left g (Nat.sub_le _ _)
     omega

private lemma _a6 {w v b0 A r1 r2 : ℕ} {C2:Multiset ℕ}
   (hw3:3≤ w) (hwv:w≤ v) (hwv7:7≤ w+v)
   (hb0_2:2≤ b0) (hb0_w:b0≤ w) (hA2:2≤ A)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v)
   (hsum:C2.sum=A * b0)
   (hr1:r1 ∈ Multiset.replicate A b0+C2) (hr2:r2 ∈ Multiset.replicate A b0+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ Multiset.replicate A b0+C2) :
   ∃ t,1≤ t∧t≤ w - 2∧2 * t+5≤ w+v ∧
     _h (A * b0+t+1) ((t+1)::ₘMultiset.replicate A b0) ((t+1)::ₘC2) (t+1) (t+1):=by
 set t_max:=if w=v then w - 3 else w - 2
 have htmax_bd:t_max≤ w - 2∧2 * t_max+5≤ w+v:=by
   by_cases heq:w=v
   · simp only [t_max,heq,↓reduceIte];omega
   · simp only [t_max,heq,↓reduceIte];omega
 have hB2_ne:Multiset.replicate A b0≠ 0:=card_pos.mp (by simp;omega)
 have hC2_ne:C2≠ 0:=card_pos.mp (by omega)
 have hge2_all : ∀ x ∈ Multiset.replicate A b0+C2,2≤ x:=fun x hx => by
   rcases mem_add.mp hx with hb | hc
   · rw [mem_replicate] at hb;omega
   · exact (hC2_bd x hc).1

 by_cases hcase1 : ∃ c ∈ C2,c≤ t_max
 · rcases hcase1 with ⟨c,hc_mem,hc_le⟩;have hc2:2≤ c:=(hC2_bd c hc_mem).1
   have hmt:_g (A * b0) (Multiset.replicate A b0) C2 :=
     _S hB2_ne hC2_ne hr1 hr2 hge2_all
       (by simp [sum_replicate,smul_eq_mul]) hsum hnodiv
   exact ⟨c,by omega,by omega,by omega,
     _G (by omega) (by nlinarith only [hA2,hb0_2]) hc_mem hmt⟩
 push Not at hcase1

 have hex_ndvd : ∃ y0 ∈ C2,¬ (b0 ∣ y0):=by
   by_contra hall
   push Not at hall
   have hb0_dvd : ∀ x ∈ Multiset.replicate A b0+C2,b0 ∣ x:=fun x hx => by
     rcases mem_add.mp hx with hb | hc
     · rw [mem_replicate] at hb;rw [hb.2]
     · exact hall x hc
   exact hnodiv b0 hb0_2 (hb0_dvd r1 hr1) (hb0_dvd r2 hr2)
     (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))

 by_cases hcase2 : ∃ y ∈ C2,y % b0≠ 0∧b0 - y % b0≤ t_max
 · rcases hcase2 with ⟨y,hy_mem,hy_mod,ht_le⟩;set r:=y % b0;set t:=b0 - r
   have hr_lt:r < b0:=Nat.mod_lt y (by omega)
   have ht1:1≤ t:=by omega
   have hyt_dvd:b0 ∣ (y+t):=by
     have h1:y=b0 * (y / b0)+r:=(Nat.div_add_mod y b0).symm
     exact ⟨y / b0+1,by rw [mul_add,mul_one];dsimp [t];omega⟩
   set x:=(y+t) / b0;have hxb0:x * b0=y+t:=Nat.div_mul_cancel hyt_dvd
   have hx1:1≤ x:=by
     have:b0≤ y+t:=by have:=Nat.mod_le y b0;dsimp [t,r] at *;omega
     exact Nat.div_pos this (by omega)
   have hCrem_ne:C2.erase y≠ 0:=card_pos.mp (by
     have:=card_erase_add_one hy_mem;omega)
   have hCrem_sum:(C2.erase y).sum+y=A * b0:=by
     have:=sum_erase hy_mem;omega
   have hCrem_gt:t < (C2.erase y).sum:=by
     rcases exists_mem_of_ne_zero hCrem_ne with ⟨y',hy'⟩;have hy'_gt:t_max < y':=hcase1 y' (mem_of_mem_erase hy');have hy'_le:y'≤ (C2.erase y).sum:=le_sum_of_mem hy';omega
   have hx_lt_A:x < A:=by
     have:x * b0 < A * b0:=by omega
     exact Nat.lt_of_mul_lt_mul_right this
   have hL:_g (x * b0) (Multiset.replicate x b0) (t::ₘ{y}):=by
     apply _l _ rfl
     · exact card_pos.mp (by simp;omega)
     · exact cons_ne_zero
     · intro a ha;rw [mem_replicate] at ha;omega
     · intro a ha;rcases mem_cons.mp ha with rfl | ha'
       · omega
       · rw [mem_singleton.mp ha'];have:=(hC2_bd y hy_mem).1;omega
     · simp [sum_replicate,smul_eq_mul]
     · simp only [sum_cons,sum_singleton];omega
     · set gL:=(Multiset.replicate x b0+(t::ₘ{y})).gcd
       have hgb0:gL ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
       have hgy:gL ∣ y:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_singleton_self _))))
       have hne_b0:gL≠ b0:=fun h => by
         rw [h] at hgy;exact hy_mod (Nat.mod_eq_zero_of_dvd hgy)
       have h2gL:2 * gL≤ b0:=by
         rcases hgb0 with ⟨q,hq⟩
         have hq0:q≠ 0:=by intro h;subst h;omega
         have hq1:q≠ 1:=by intro h;subst h;rw [mul_one] at hq;exact hne_b0 hq.symm
         have hq2:2≤ q:=by omega
         nlinarith only [hq,hq2]
       simp only [card_replicate,card_cons,card_singleton]
       rw [show x+(1+1) - 1=x+1 by omega]
       nlinarith only [h2gL,hx1]
   have hR:_g ((A - x) * b0+t) (t::ₘMultiset.replicate (A - x) b0) (C2.erase y):=by
     apply _l _ rfl
     · exact cons_ne_zero
     · exact hCrem_ne
     · intro a ha;rcases mem_cons.mp ha with rfl | ha'
       · omega
       · rw [mem_replicate] at ha';omega
     · intro a ha;have:=(hC2_bd a (mem_of_mem_erase ha)).1;omega
     · simp only [sum_cons,sum_replicate,smul_eq_mul];omega
     · have h1:x * b0+(A - x) * b0=A * b0:=by
         rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
       omega
     · set gR:=((t::ₘMultiset.replicate (A - x) b0)+C2.erase y).gcd
       have hcard_R:(t::ₘMultiset.replicate (A - x) b0).card+(C2.erase y).card - 1 =
           (A - x)+(C2.erase y).card:=by simp only [card_cons,card_replicate];omega
       rw [hcard_R]
       by_cases hg1:gR≤ 1
       · have h2c:=_b (s:=C2.erase y) (m:=2)
           (fun a ha => (hC2_bd a (mem_of_mem_erase ha)).1)
         have hsum_R:(C2.erase y).sum=(A - x) * b0+t:=by
           have h1:x * b0+(A - x) * b0=A * b0:=by
             rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
           omega
         have h2a:(A - x) * 2≤ (A - x) * b0:=Nat.mul_le_mul_left _ hb0_2;nlinarith only [hg1,h2c,hsum_R,h2a,ht1]
       · have hg2:2≤ gR:=by omega
         have hgb0:gR ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl
           (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩))))
         have hgt:gR ∣ t:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
         have hgy:gR ∣ y:=by
           have hd1:gR ∣ (x * b0):=dvd_mul_of_dvd_right hgb0 x;rw [hxb0] at hd1;exact (Nat.dvd_add_left hgt).mp hd1
         have hgdvd_all : ∀ a ∈ Multiset.replicate A b0+C2,gR ∣ a:=fun a ha => by
           rcases mem_add.mp ha with hb | hc
           · rw [mem_replicate] at hb;rw [hb.2];exact hgb0
           · by_cases hay:a=y
             · rw [hay];exact hgy
             · exact gcd_dvd (mem_add.mpr (Or.inr ((mem_erase_of_ne hay).mpr hc)))
         have hnot_mem:gR ∉ Multiset.replicate A b0+C2 :=
           hnodiv gR hg2 (hgdvd_all r1 hr1) (hgdvd_all r2 hr2)
         have h2g_b0:2 * gR≤ b0:=by
           rcases hgb0 with ⟨q,hq⟩
           have hq0:q≠ 0:=by intro h;subst h;omega
           have hq1:q≠ 1:=by
             intro h;subst h;rw [mul_one] at hq
             exact hnot_mem (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,hq.symm⟩)))
           have hq2:2≤ q:=by omega
           nlinarith only [hq,hq2]
         have h2g_cr : ∀ a ∈ C2.erase y,2 * gR≤ a:=fun a ha => by
           have hga:=hgdvd_all a (mem_add.mpr (Or.inr (mem_of_mem_erase ha)));rcases hga with ⟨q,hq⟩;have ha2:=(hC2_bd a (mem_of_mem_erase ha)).1
           have hq0:q≠ 0:=by intro h;subst h;omega
           have hq1:q≠ 1:=by
             intro h;subst h;rw [mul_one] at hq;exact hnot_mem (mem_add.mpr (Or.inr (hq ▸ mem_of_mem_erase ha)))
           have hq2:2≤ q:=by omega
           nlinarith only [hq,hq2]
         have hsum_cr:=_b h2g_cr
         have hsum_R:(C2.erase y).sum=(A - x) * b0+t:=by
           have h1:x * b0+(A - x) * b0=A * b0:=by
             rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
           omega
         have hmul_b:(A - x) * (2 * gR)≤ (A - x) * b0:=Nat.mul_le_mul_left _ h2g_b0;nlinarith only [hsum_cr,hsum_R,hmul_b,ht1]
   have hsp:=_E ht1 (by nlinarith only [hx1,hb0_2]) hL hR
   have hdim:x * b0+1+((A - x) * b0+t)=A * b0+t+1:=by
     have h1:x * b0+(A - x) * b0=A * b0:=by
       rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
     omega
   have hsp':=_U hdim hsp
   have hrep_B:Multiset.replicate x b0+Multiset.replicate (A - x) b0=Multiset.replicate A b0:=by
     rw [← replicate_add,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
   have hce_C:{y}+C2.erase y=C2:=by rw [singleton_add,cons_erase hy_mem]
   rw [hrep_B,hce_C] at hsp'
   exact ⟨t,ht1,by omega,by omega,hsp'⟩

 push Not at hcase2

 have hall_mod1 : ∀ y ∈ C2,y % b0=0∨y % b0=1:=by
   intro y hy
   by_cases h0:y % b0=0
   · exact Or.inl h0
   · right;have hgt:t_max < b0 - y % b0:=hcase2 y hy h0
     by_cases hwv_eq:w=v
     · simp only [t_max,hwv_eq,↓reduceIte] at hgt
       by_cases hb0_eq:b0=w
       · subst b0
         have hy_lt:y < w:=by
           have hle:=(hC2_bd y hy).2;have hne:y≠ w:=fun h => h0 (by rw [h,Nat.mod_self])
           omega
         have hmod_eq:y % w=y:=Nat.mod_eq_of_lt hy_lt
         have hy2:y=2:=by have:=(hC2_bd y hy).1;omega
         have hw4:w=4:=by
           have h1:=hcase1 y hy;simp only [t_max,hwv_eq,↓reduceIte] at h1;omega
         subst hw4;have hv4:v=4:=hwv_eq.symm;subst hv4

         exfalso
         have h2dvd_all : ∀ z ∈ Multiset.replicate A 4+C2,2 ∣ z:=fun z hz => by
           rcases mem_add.mp hz with hb | hc
           · rw [mem_replicate] at hb;rw [hb.2];decide
           · have hz2:=(hC2_bd z hc).1;have hzw:=(hC2_bd z hc).2
             by_cases hz3:z=3
             · exfalso
               have h3:=hcase2 z hc (by rw [hz3];decide)
               simp only [t_max,↓reduceIte] at h3;rw [hz3] at h3;omega
             · have:z=2∨z=4:=by omega
               rcases this with rfl | rfl <;> decide
         exact hnodiv 2 le_rfl (h2dvd_all r1 hr1) (h2dvd_all r2 hr2)
           (mem_add.mpr (Or.inr (hy2 ▸ hy)))
       · omega
     · simp only [t_max,hwv_eq,↓reduceIte] at hgt;omega
 rcases hex_ndvd with ⟨y0,hy0_mem,hy0_ndvd⟩
 have hy0_mod1:y0 % b0=1:=by
   rcases hall_mod1 y0 hy0_mem with h0 | h1
   · exact absurd (Nat.dvd_of_mod_eq_zero h0) hy0_ndvd
   · exact h1
 have hb0_ge3:3≤ b0:=by
   by_contra hlt
   have hb0_2eq:b0=2:=by omega
   have hgt:=hcase2 y0 hy0_mem (by omega)
   rw [hy0_mod1,hb0_2eq] at hgt
   by_cases hwv_eq:w=v
   · simp only [t_max,hwv_eq,↓reduceIte] at hgt;omega
   · simp only [t_max,hwv_eq,↓reduceIte] at hgt;omega
 have ht_le_tmax:b0 - 2≤ t_max:=by
   by_cases hwv_eq:w=v
   · simp only [t_max,hwv_eq,↓reduceIte]
     have hb0_lt:b0 < w:=by
       by_contra hge
       have hb0_eq:b0=w:=by omega
       have hy0_bd:=hC2_bd y0 hy0_mem
       have hy0_lt:y0 < w:=lt_of_le_of_ne (by omega) (fun h => hy0_ndvd (by rw [hb0_eq,h]))
       have:y0 % b0=y0:=by rw [hb0_eq];exact Nat.mod_eq_of_lt hy0_lt
       omega
     omega
   · simp only [t_max,hwv_eq,↓reduceIte];omega

 set ones:=C2.filter (fun y => y % b0=1)
 have hones_card:3≤ ones.card:=by
   have hsum_mod:C2.sum % b0=ones.card % b0:=by
     have : ∀ s:Multiset ℕ,(∀ y ∈ s,y % b0=0∨y % b0=1) →
         s.sum % b0=(s.filter (fun y => y % b0=1)).card % b0:=by
       intro s;induction s using induction_on with
       | empty => intro _;simp
       | cons a s ih =>
         intro hall;have ha:=hall a (mem_cons_self _ _);have hs:=ih (fun y hy => hall y (mem_cons_of_mem hy));rcases ha with ha0 | ha1
         · rw [sum_cons,Nat.add_mod,ha0,zero_add,Nat.mod_mod,hs,
             Multiset.filter_cons_of_neg s (by omega)]
         · simp only [sum_cons,Multiset.filter_cons_of_pos (p:=fun y => y % b0=1) s ha1,card_cons]
           conv_lhs => rw [Nat.add_mod,ha1,hs]
           conv_rhs => rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega:1 < b0)]
           congr 1;exact add_comm _ _
     exact this C2 hall_mod1
   rw [hsum,Nat.mul_mod_left] at hsum_mod;have hdvd:b0 ∣ ones.card:=Nat.dvd_of_mod_eq_zero hsum_mod.symm
   have hpos:0 < ones.card:=card_pos.mpr (_w
     (Multiset.mem_filter.mpr ⟨hy0_mem,hy0_mod1⟩))
   exact le_trans hb0_ge3 (Nat.le_of_dvd hpos hdvd)

 have hones_ne1:ones≠ 0:=card_pos.mp (by omega)
 rcases exists_mem_of_ne_zero hones_ne1 with ⟨y1,hy1_o⟩;have hy1_mem:y1 ∈ C2:=(Multiset.mem_filter.mp hy1_o).1;have hy1_m:y1 % b0=1:=(Multiset.mem_filter.mp hy1_o).2
 have hones_ne2:ones.erase y1≠ 0:=card_pos.mp (by
   have:=card_erase_add_one hy1_o;omega)
 rcases exists_mem_of_ne_zero hones_ne2 with ⟨y2,hy2_o1⟩;have hy2_o:y2 ∈ ones:=mem_of_mem_erase hy2_o1;have hy2_m:y2 % b0=1:=(Multiset.mem_filter.mp hy2_o).2
 have hones_ne3:(ones.erase y1).erase y2≠ 0:=card_pos.mp (by
   have h1:=card_erase_add_one hy1_o
   have h2:=card_erase_add_one hy2_o1;omega)
 rcases exists_mem_of_ne_zero hones_ne3 with ⟨y3,hy3_o2⟩;have hy3_m:y3 % b0=1:=(Multiset.mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hy3_o2))).2
 have hle_C2:y1::ₘy2::ₘ{y3}≤ C2:=by
   have h1:y1::ₘy2::ₘ{y3}≤ ones:=by
     have h3:{y3}≤ (ones.erase y1).erase y2:=Multiset.singleton_le.mpr hy3_o2;have h2:=Multiset.cons_le_cons y2 h3;rw [cons_erase hy2_o1] at h2;have h1':=Multiset.cons_le_cons y1 h2
     rwa [cons_erase hy1_o] at h1'
   exact le_trans h1 (Multiset.filter_le _ _)
 rcases Multiset.le_iff_exists_add.mp hle_C2 with ⟨C2_rest,hC2_sp⟩;set C2_rem:=y3::ₘC2_rest
 have hC2_eq:y1::ₘy2::ₘC2_rem=C2:=by
   rw [hC2_sp];simp only [C2_rem,← singleton_add];abel
 set t:=b0 - 2
 have ht1:1≤ t:=by omega
 have hyt_dvd:b0 ∣ (y1+y2+t):=by
   have h1:y1=b0 * (y1 / b0)+1:=by rw [← hy1_m];exact (Nat.div_add_mod y1 b0).symm
   have h2:y2=b0 * (y2 / b0)+1:=by rw [← hy2_m];exact (Nat.div_add_mod y2 b0).symm
   have hm:b0 * (y1 / b0+y2 / b0+1)=b0 * (y1 / b0)+b0 * (y2 / b0)+b0:=by ring
   exact ⟨y1 / b0+y2 / b0+1,by rw [hm];dsimp [t];omega⟩
 set x:=(y1+y2+t) / b0;have hxb0:x * b0=y1+y2+t:=Nat.div_mul_cancel hyt_dvd
 have hx1:1≤ x:=Nat.div_pos (by have:=(hC2_bd y1 hy1_mem).1;omega) (by omega)
 have hCrem_sum:C2_rem.sum+y1+y2=A * b0:=by
   have:=congrArg Multiset.sum hC2_eq;simp only [sum_cons] at this;omega
 have hy3_gt:t < C2_rem.sum:=by
   have hy3_in:y3 ∈ C2:=hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _));have h1:=hcase1 y3 hy3_in;have h2:y3≤ C2_rem.sum:=le_sum_of_mem (mem_cons_self _ _);omega
 have hx_lt_A:x < A:=Nat.lt_of_mul_lt_mul_right (by omega:x * b0 < A * b0)
 have hL:_g (x * b0) (Multiset.replicate x b0) (t::ₘy1::ₘ{y2}):=by
   apply _l _ rfl
   · exact card_pos.mp (by simp;omega)
   · exact cons_ne_zero
   · intro a ha;rw [mem_replicate] at ha;omega
   · intro a ha;rcases mem_cons.mp ha with rfl | ha1
     · omega
     · rcases mem_cons.mp ha1 with ha1' | ha2
       · rw [ha1'];have:=(hC2_bd y1 hy1_mem).1;omega
       · rw [mem_singleton.mp ha2];have:=(hC2_bd y2 (hC2_eq ▸ mem_cons_of_mem (mem_cons_self _ _))).1;omega
   · simp [sum_replicate,smul_eq_mul]
   · simp only [sum_cons,sum_singleton];omega
   · set gL:=(Multiset.replicate x b0+(t::ₘy1::ₘ{y2})).gcd
     have hgb0:gL ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
     have hgy1:gL ∣ y1:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))
     have hgL1:gL=1:=by
       have h1:gL ∣ (y1 % b0):=(Nat.dvd_mod_iff hgb0).mpr hgy1;rw [hy1_m] at h1;exact Nat.eq_one_of_dvd_one h1
     rw [hgL1,one_mul];simp only [card_replicate,card_cons,card_singleton]
     rw [show x+(1+(1+1)) - 1=x+2 by omega]
     nlinarith only [hb0_ge3,hx1]
 have hR:_g ((A - x) * b0+t) (t::ₘMultiset.replicate (A - x) b0) C2_rem:=by
   apply _l _ rfl
   · exact cons_ne_zero
   · exact cons_ne_zero
   · intro a ha;rcases mem_cons.mp ha with rfl | ha'
     · omega
     · rw [mem_replicate] at ha';omega
   · intro a ha;have:=(hC2_bd a (hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem ha))).1;omega
   · simp only [sum_cons,sum_replicate,smul_eq_mul];omega
   · have h1:x * b0+(A - x) * b0=A * b0:=by
       rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
     omega
   · set gR:=((t::ₘMultiset.replicate (A - x) b0)+C2_rem).gcd
     have hgb0:gR ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl
       (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩))))
     have hgy3:gR ∣ y3:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
     have hgR1:gR=1:=by
       have h1:gR ∣ (y3 % b0):=(Nat.dvd_mod_iff hgb0).mpr hgy3;rw [hy3_m] at h1;exact Nat.eq_one_of_dvd_one h1
     rw [hgR1,one_mul];simp only [card_cons,card_replicate]
     rw [show (A - x)+1+C2_rem.card - 1=(A - x)+C2_rem.card by omega]
     have h2c:=_b (s:=C2_rem) (m:=2)
       (fun a ha => (hC2_bd a (hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem ha))).1)
     have hsum_R:C2_rem.sum=(A - x) * b0+t:=by
       have h1:x * b0+(A - x) * b0=A * b0:=by
         rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
       omega
     have h3a:(A - x) * 3≤ (A - x) * b0:=Nat.mul_le_mul_left _ hb0_ge3;nlinarith only [h2c,hsum_R,h3a,ht1]
 have hsp:=_E ht1 (by nlinarith only [hx1,hb0_ge3]) hL hR
 have hdim:x * b0+1+((A - x) * b0+t)=A * b0+t+1:=by
   have h1:x * b0+(A - x) * b0=A * b0:=by
     rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
   omega
 have hsp':=_U hdim hsp
 have hrep_B:Multiset.replicate x b0+Multiset.replicate (A - x) b0=Multiset.replicate A b0:=by
   rw [← replicate_add,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
 have hC_eq':(y1::ₘ{y2})+C2_rem=C2:=by
   rw [← hC2_eq];simp only [← singleton_add];abel
 rw [hrep_B,hC_eq'] at hsp'
 exact ⟨t,ht1,by omega,by omega,hsp'⟩

private lemma _bd {d0 : ℕ} {b0m c0m:Multiset ℕ}
   (hbn:b0m≠ 0) (hcn:c0m≠ 0)
   (hbp : ∀ x ∈ b0m,0 < x) (hcp : ∀ y ∈ c0m,0 < y)
   (hbs:b0m.sum=d0) (hcs:c0m.sum=d0)
   (h1:1 ∈ b0m∨1 ∈ c0m) (hle:b0m.card+c0m.card - 1≤ d0) :
   _g d0 b0m c0m:=by
 apply _l _ rfl hbn hcn hbp hcp hbs hcs
 have hg1:(b0m+c0m).gcd=1:=_a7 (by
   rcases h1 with h | h;exact mem_add.mpr (Or.inl h);exact mem_add.mpr (Or.inr h))
 rw [hg1,one_mul];exact hle

private lemma _v {d0 : ℕ} {br cr:Multiset ℕ}
   (hcr_ne:cr≠ 0) (hbr2 : ∀ x ∈ br,2≤ x) (hcr2 : ∀ y ∈ cr,2≤ y)
   (hbs:1+br.sum=d0) (hcs:cr.sum=d0) :
   _g d0 (1::ₘbr) cr:=by
 apply _bd cons_ne_zero hcr_ne
   (fun x hx => by rcases mem_cons.mp hx with rfl | hx';exact Nat.one_pos;have:=hbr2 x hx';omega)
   (fun y hy => by have:=hcr2 y hy;omega)
   (by simp only [sum_cons];exact hbs) hcs (Or.inl (mem_cons_self _ _))
 have h2b:=_b hbr2;have h2c:=_b hcr2;simp only [card_cons];omega

private lemma _D {d0 : ℕ} {br cr:Multiset ℕ}
   (hbr_ne:br≠ 0) (hbr2 : ∀ x ∈ br,2≤ x) (hcr2 : ∀ y ∈ cr,2≤ y)
   (hbs:br.sum=d0) (hcs:1+cr.sum=d0) :
   _g d0 br (1::ₘcr):=by
 apply _bd hbr_ne cons_ne_zero
   (fun x hx => by have:=hbr2 x hx;omega)
   (fun y hy => by rcases mem_cons.mp hy with rfl | hy';exact Nat.one_pos;have:=hcr2 y hy';omega)
   hbs (by simp only [sum_cons];exact hcs) (Or.inr (mem_cons_self _ _))
 have h2b:=_b hbr2;have h2c:=_b hcr2;simp only [card_cons];omega

private lemma _T {w v S2 t y : ℕ} {B2 C2 brL brR:Multiset ℕ}
   (ht1:1≤ t) (htw:t≤ w - 2) (h2t:2 * t+5≤ w+v) (hy:y ∈ C2)
   (hB2_sum:B2.sum=S2) (hBsp:brL+brR=B2) (hL_sum:brL.sum=t+y)
   (hL_ok:_g (t+y) brL (t::ₘ{y}))
   (hR_ok:_g (brR.sum+t) (t::ₘbrR) (C2.erase y)) :
   ∃ t',1≤ t'∧t'≤ w - 2∧2 * t'+5≤ w+v ∧
     _h (S2+t'+1) ((t'+1)::ₘB2) ((t'+1)::ₘC2) (t'+1) (t'+1):=by
 have hsp:=_E ht1 (by omega) hL_ok hR_ok
 have hdim:(t+y)+1+(brR.sum+t)=S2+t+1:=by
   have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum] at this;omega
 have hsp':=_U hdim hsp
 have hce:{y}+C2.erase y=C2:=by rw [singleton_add,cons_erase hy]
 rw [hBsp,hce] at hsp';exact ⟨t,ht1,htw,h2t,hsp'⟩

private lemma _ao {w v S2 t y : ℕ} {B2 C2 brL brR:Multiset ℕ}
   (ht1:1≤ t) (htw:t≤ w - 2) (h2t:2 * t+5≤ w+v) (hy:y ∈ C2)
   (hB2_sum:B2.sum=S2) (hge2_B2 : ∀ x ∈ B2,2≤ x)
   (hBsp:brL+brR=B2) (hbrL_ne:brL≠ 0) (hR_sum:y=t+brR.sum)
   (hL_ok:_g brL.sum brL (t::ₘC2.erase y))
   (hR_ok:_g y (t::ₘbrR) {y}) :
   ∃ t',1≤ t'∧t'≤ w - 2∧2 * t'+5≤ w+v ∧
     _h (S2+t'+1) ((t'+1)::ₘB2) ((t'+1)::ₘC2) (t'+1) (t'+1):=by
 have hsp:=_E ht1 (by
   rcases exists_mem_of_ne_zero hbrL_ne with ⟨x,hx⟩;have hx2:=hge2_B2 x (hBsp ▸ mem_add.mpr (Or.inl hx))
   have hxle:=le_sum_of_mem hx;omega) hL_ok hR_ok
 have hdim:brL.sum+1+y=S2+t+1:=by
   have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum] at this;omega
 have hsp':=_U hdim hsp
 have hce:C2.erase y+{y}=C2:=by rw [add_comm,singleton_add,cons_erase hy]
 rw [hBsp,hce] at hsp';exact ⟨t,ht1,htw,h2t,hsp'⟩

private lemma _bc {w d0 : ℕ} {br cr:Multiset ℕ}
   (hw5:5≤ w) (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr_in : ∀ x ∈ br,x=w - 2∨x=w) (hcr_gt : ∀ y ∈ cr,w - 3 < y)
   (hbs:2+br.sum=d0) (hcs:cr.sum=d0) :
   _g d0 (2::ₘbr) cr:=by
 apply _l _ rfl cons_ne_zero hcr_ne
   (fun a ha => by rcases mem_cons.mp ha with rfl | ha';omega;rcases hbr_in a ha' with rfl | rfl <;> omega)
   (fun a ha => by have:=hcr_gt a ha;omega)
   (by simp only [sum_cons];exact hbs) hcs
 set gR:=((2::ₘbr)+cr).gcd
 have hg_le:gR≤ 2:=_ay (by omega) (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
 simp only [card_cons]
 rw [show br.card+1+cr.card - 1=br.card+cr.card by omega]
 by_cases hw5_eq:w=5
 · rcases exists_mem_of_ne_zero hbr_ne with ⟨a0,ha0⟩;have hga0:gR ∣ a0:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem ha0)))
   have hgR1:gR≤ 1:=by
     by_contra hgt;have hg2:gR=2:=by omega
     rw [hg2] at hga0;rcases hbr_in a0 ha0 with h | h <;> omega
   have h3b:=_b (s:=br) (m:=3) (fun a ha => by rcases hbr_in a ha with rfl | rfl <;> omega)
   have h3c:=_b (s:=cr) (m:=3) (fun a ha => by have:=hcr_gt a ha;omega)
   nlinarith only [hgR1,h3b,h3c,hbs,hcs]
 · have h4b:=_b (s:=br) (m:=4) (fun a ha => by rcases hbr_in a ha with rfl | rfl <;> omega)
   have h4c:=_b (s:=cr) (m:=4) (fun a ha => by have:=hcr_gt a ha;omega)
   nlinarith only [hg_le,h4b,h4c,hbs,hcs]

private lemma _aT {w v rB b0 A : ℕ} {C2:Multiset ℕ}
   (hw3:3≤ w) (hwv:w≤ v) (hwv7:7≤ w+v)
   (hrB_2:2≤ rB) (hrB_w:rB≤ w) (hb0_2:2≤ b0) (hb0_w:b0≤ w)
   (hdiff1:rB=b0+1∨b0=rB+1) (hA1:1≤ A)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v)
   (hsum:C2.sum=rB+A * b0)
   (hC_gt : ∀ c ∈ C2,(if w=v then w - 3 else w - 2) < c) :
   ∃ t,1≤ t∧t≤ w - 2∧2 * t+5≤ w+v ∧
     _h (rB+A * b0+t+1) ((t+1)::ₘrB::ₘMultiset.replicate A b0) ((t+1)::ₘC2) (t+1) (t+1):=by
 set B2:=rB::ₘMultiset.replicate A b0;set S2:=rB+A * b0;set t_max:=if w=v then w - 3 else w - 2
 have htmax_bd:t_max≤ w - 2∧2 * t_max+5≤ w+v:=by
   by_cases heq:w=v <;> simp only [t_max,heq,↓reduceIte] <;> omega
 have htmax_1:1≤ t_max:=by
   by_cases heq:w=v <;> simp only [t_max,heq,↓reduceIte] <;> omega
 have hB2_sum:B2.sum=S2:=by simp [B2,S2,sum_replicate,smul_eq_mul]
 have hC2_ne:C2≠ 0:=card_pos.mp (by omega)
 have hge2_B2 : ∀ x ∈ B2,2≤ x:=fun x hx => by
   rcases mem_cons.mp hx with rfl | hx';exact hrB_2;rw [mem_replicate] at hx';omega
 rcases exists_mem_of_ne_zero hC2_ne with ⟨y,hy_mem⟩;have hy_gt:t_max < y:=hC_gt y hy_mem;have hy_2:2≤ y:=(hC2_bd y hy_mem).1
 have hCrem_ne:C2.erase y≠ 0:=card_pos.mp (by have:=card_erase_add_one hy_mem;omega)
 have hCrem_sum:(C2.erase y).sum+y=S2:=by have:=sum_erase hy_mem;omega
 have hCrem_gt:t_max < (C2.erase y).sum:=by
   rcases exists_mem_of_ne_zero hCrem_ne with ⟨y',hy'⟩;exact lt_of_lt_of_le (hC_gt y' (mem_of_mem_erase hy')) (le_sum_of_mem hy')
 have hCrem2 : ∀ a ∈ C2.erase y,2≤ a:=fun a ha => (hC2_bd a (mem_of_mem_erase ha)).1
 have hrep2 : ∀ n,∀ a ∈ Multiset.replicate n b0,2≤ a:=fun _ a ha => by rw [mem_replicate] at ha;omega
 have hcons_rep2 : ∀ n,∀ a ∈ rB::ₘMultiset.replicate n b0,2≤ a:=fun _ a ha => by
   rcases mem_cons.mp ha with rfl | ha';exact hrB_2;rw [mem_replicate] at ha';omega
 by_cases hmod0:y % b0=0
 · set q:=y / b0;have hqb0:q * b0=y:=Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)
   have hq1:1≤ q:=Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod0)) (by omega)
   have hq_mul_step:(q - 1) * b0+b0=q * b0:=by
     calc (q - 1) * b0+b0=((q - 1)+1) * b0:=by ring
       _=q * b0:=by rw [Nat.sub_add_cancel hq1]
   rcases hdiff1 with hrB_gt | hb0_gt
   · have hq_le:q - 1 < A:=by
       have h2:q * b0 < (A+1) * b0:=by rw [Nat.add_mul,one_mul];omega
       have:=Nat.lt_of_mul_lt_mul_right h2;omega
     have hBsp:(rB::ₘMultiset.replicate (q - 1) b0)+Multiset.replicate (A - (q - 1)) b0=B2:=by
       simp only [B2,cons_add,← replicate_add,Nat.add_sub_cancel' (le_of_lt hq_le)]
     have hL_s:(rB::ₘMultiset.replicate (q - 1) b0).sum=1+y:=by
       simp only [sum_cons,sum_replicate,smul_eq_mul];omega
     exact _T le_rfl (by omega) (by omega) hy_mem hB2_sum hBsp hL_s
       (_D cons_ne_zero (hcons_rep2 _) (fun a ha => by rw [mem_singleton.mp ha];exact hy_2) hL_s (by simp))
       (_v hCrem_ne (hrep2 _) hCrem2 (by omega)
         (by have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum] at this;omega))
   · have hq_le:q - 1 < A:=by
       have h1:q * b0 < (A+1) * b0:=by rw [Nat.add_mul,one_mul];omega
       have:=Nat.lt_of_mul_lt_mul_right h1;omega
     have hBsp:Multiset.replicate (A - (q - 1)) b0+(rB::ₘMultiset.replicate (q - 1) b0)=B2:=by
       have:Multiset.replicate (A - (q - 1)) b0+(rB::ₘMultiset.replicate (q - 1) b0) =
           rB::ₘ(Multiset.replicate (A - (q - 1)) b0+Multiset.replicate (q - 1) b0):=by
         simp only [← singleton_add];abel
       rw [this,← replicate_add,Nat.sub_add_cancel (le_of_lt hq_le)]
     have hR_s:y=1+(rB::ₘMultiset.replicate (q - 1) b0).sum:=by
       simp only [sum_cons,sum_replicate,smul_eq_mul];omega
     exact _ao le_rfl (by omega) (by omega) hy_mem hB2_sum hge2_B2 hBsp
       (card_pos.mp (by simp;omega)) hR_s
       (_D (card_pos.mp (by simp;omega)) (hrep2 _) hCrem2 rfl
         (by have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum] at this;omega))
       (_v (singleton_ne_zero _) (hcons_rep2 _) (fun a ha => by rw [mem_singleton.mp ha];exact hy_2) hR_s.symm (by simp))
 · by_cases hmod1:y % b0=1
   · set q:=y / b0
     have hqb0:q * b0+1=y:=by
       have:=(Nat.div_add_mod y b0).symm;rw [hmod1,mul_comm] at this;exact this.symm
     have hy_ge:b0≤ y:=by by_contra hlt;have:=Nat.mod_eq_of_lt (by omega:y < b0);omega
     have hq1:1≤ q:=Nat.div_pos hy_ge (by omega)
     have hq_le:q≤ A:=by
       have hrB_le:rB≤ b0+1:=by rcases hdiff1 with h | h <;> omega
       have h1:q * b0 < (A+1) * b0:=by rw [Nat.add_mul,one_mul];omega
       have:=Nat.lt_of_mul_lt_mul_right h1;omega
     have hBsp:(rB::ₘMultiset.replicate (A - q) b0)+Multiset.replicate q b0=B2:=by
       simp only [B2,cons_add,← replicate_add,Nat.sub_add_cancel hq_le]
     have hR_s:y=1+(Multiset.replicate q b0).sum:=by simp [sum_replicate,smul_eq_mul];omega
     exact _ao le_rfl (by omega) (by omega) hy_mem hB2_sum hge2_B2 hBsp cons_ne_zero hR_s
       (_D cons_ne_zero (hcons_rep2 _) hCrem2 rfl
         (by have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum] at this;omega))
       (_v (singleton_ne_zero _) (hrep2 _) (fun a ha => by rw [mem_singleton.mp ha];exact hy_2) hR_s.symm (by simp))
   · by_cases hedge4:w=v∧b0=w∧y=2
     · rcases hedge4 with ⟨hwv_eq,hb0_eq,hy2_eq⟩
       have hw4:w=4:=by simp only [t_max,hwv_eq,↓reduceIte] at hy_gt;omega
       have hrB3:rB=3:=by rcases hdiff1 with h | h <;> omega
       have hBsp:{rB}+Multiset.replicate A b0=B2:=rfl
       exact _T le_rfl (by omega) (by omega) hy_mem hB2_sum hBsp (by simp;omega)
         (_D (singleton_ne_zero _)
           (fun a ha => by rw [mem_singleton.mp ha];exact hrB_2)
           (fun a ha => by rw [mem_singleton.mp ha];exact hy_2) (by simp;omega) (by simp))
         (_v hCrem_ne (hrep2 _) hCrem2 (by omega)
           (by have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum,sum_singleton] at this;omega))
     · set t:=b0 - y % b0
       have ht_le_max:t≤ t_max:=by
         have hr2':2≤ y % b0:=by omega
         by_cases heq:w=v
         · simp only [t_max,heq,↓reduceIte]
           by_cases hb0_eq:b0=w
           · have hy_lt:y < w:=by
               have:=(hC2_bd y hy_mem).2;have hne':y≠ w:=fun h => hmod0 (by rw [h,hb0_eq,Nat.mod_self])
               omega
             have hy_ne2:y≠ 2:=fun h => hedge4 ⟨heq,hb0_eq,h⟩;have hmy:y % w=y:=Nat.mod_eq_of_lt hy_lt;dsimp [t];rw [hb0_eq,hmy];simp only [t_max,heq,↓reduceIte] at hy_gt;omega
           · omega
         · simp only [t_max,heq,↓reduceIte];omega
       have ht1:1≤ t:=by have:=Nat.mod_lt y (by omega:0 < b0);omega
       set q:=(y+t) / b0
       have hqb0:q * b0=y+t:=Nat.div_mul_cancel ⟨y / b0+1,by
         have:=(Nat.div_add_mod y b0).symm;rw [mul_add,mul_one];dsimp [t];omega⟩
       have hq1:1≤ q:=Nat.div_pos (by have:=Nat.mod_le y b0;dsimp [t];omega) (by omega)
       have hq_le:q≤ A:=by
         rcases hdiff1 with hrB_gt | hb0_gt
         · by_cases ht_lt:t < t_max
           · have h1:q * b0 < (A+1) * b0:=by rw [Nat.add_mul,one_mul];omega
             have h2:q < A+1:=Nat.lt_of_mul_lt_mul_right h1;omega
           · have ht_eq:t=t_max:=by omega
             have hwv_eq:w=v:=by
               by_contra hne';simp only [t_max,hne',↓reduceIte] at ht_eq;omega
             simp only [t_max,hwv_eq,↓reduceIte] at ht_eq
             have hb0_eq:b0=w - 1:=by omega
             have hy_le_w:y≤ w:=hwv_eq ▸ (hC2_bd y hy_mem).2
             have hy_ne_w:y≠ w:=fun h => hmod1 (by
               rw [h,hb0_eq]
               have h1:w=(w - 1) * 1+1:=by omega
               conv_lhs => arg 1;rw [h1]
               rw [Nat.mul_add_mod];exact Nat.mod_eq_of_lt (by omega))
             have hy_ne_b0:y≠ b0:=fun h => hmod0 (by rw [h,Nat.mod_self])
             have hq_lt2:q * b0 < 2 * b0:=by omega
             have hq2:q < 2:=Nat.lt_of_mul_lt_mul_right hq_lt2;omega
         · have h1:q * b0 < (A+1) * b0:=by rw [Nat.add_mul,one_mul];omega
           have h2:q < A+1:=Nat.lt_of_mul_lt_mul_right h1;omega
       have hBsp:Multiset.replicate q b0+(rB::ₘMultiset.replicate (A - q) b0)=B2:=by
         have:Multiset.replicate q b0+(rB::ₘMultiset.replicate (A - q) b0) =
             rB::ₘ(Multiset.replicate q b0+Multiset.replicate (A - q) b0):=by
           simp only [← singleton_add];abel
         rw [this,← replicate_add,Nat.add_sub_cancel' hq_le]
       have hL_ok:_g (t+y) (Multiset.replicate q b0) (t::ₘ{y}):=by
         apply _l _ rfl (card_pos.mp (by simp;omega)) cons_ne_zero
           (fun a ha => by rw [mem_replicate] at ha;omega)
           (fun a ha => by rcases mem_cons.mp ha with rfl | ha';omega;rw [mem_singleton.mp ha'];omega)
           (by simp [sum_replicate,smul_eq_mul];omega) (by simp)
         set gL:=(Multiset.replicate q b0+(t::ₘ{y})).gcd
         have hgb0:gL ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
         have hgy:gL ∣ y:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_singleton_self _))));have hne_b0:gL≠ b0:=fun h => hmod0 (Nat.mod_eq_zero_of_dvd (h ▸ hgy))
         have h2gL:2 * gL≤ b0:=by
           rcases hgb0 with ⟨m,hm⟩
           have hm0:m≠ 0:=by intro h;subst h;omega
           have hm1:m≠ 1:=by intro h;subst h;rw [mul_one] at hm;exact hne_b0 hm.symm
           have hm2:2≤ m:=by omega
           nlinarith only [hm,hm2]
         simp only [card_replicate,card_cons,card_singleton]
         rw [show q+(1+1) - 1=q+1 by omega]
         nlinarith only [h2gL,hq1,hqb0]
       have hR_ok:_g ((rB::ₘMultiset.replicate (A - q) b0).sum+t)
           (t::ₘrB::ₘMultiset.replicate (A - q) b0) (C2.erase y):=by
         apply _l _ rfl cons_ne_zero hCrem_ne
           (fun a ha => by rcases mem_cons.mp ha with rfl | ha1;omega
                           rcases mem_cons.mp ha1 with rfl | ha2;omega;rw [mem_replicate] at ha2;omega)
           (fun a ha => by have:=(hC2_bd a (mem_of_mem_erase ha)).1;omega)
           (by simp only [sum_cons];omega)
           (by have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum,sum_replicate,smul_eq_mul] at this;omega)
         set gR:=((t::ₘrB::ₘMultiset.replicate (A - q) b0)+C2.erase y).gcd
         have hcard_R:(t::ₘrB::ₘMultiset.replicate (A - q) b0).card+(C2.erase y).card - 1 =
             1+(A - q)+(C2.erase y).card:=by simp only [card_cons,card_replicate];omega
         rw [hcard_R]
         by_cases hg1:gR≤ 1
         · have h2c:=_b (s:=C2.erase y) (m:=2)
             (fun a ha => (hC2_bd a (mem_of_mem_erase ha)).1)
           have h1:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum,sum_replicate,smul_eq_mul] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1 ⊢
           have hsc:(C2.erase y).sum=rB+(A - q) * b0+t:=by omega
           have h2a:(A - q) * 2≤ (A - q) * b0:=Nat.mul_le_mul_left _ hb0_2;nlinarith only [hg1,h2c,hsc,h2a,hrB_2,ht1]
         · have hg2:2≤ gR:=by omega
           by_cases hAq:q < A
           · exfalso;have hgrB:gR ∣ rB:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
             have hgb0:gR ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem
               (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩)))))
             have h1:gR ∣ 1:=by
               rcases hdiff1 with h | h
               · have:=Nat.dvd_sub hgrB hgb0;rwa [h,Nat.add_sub_cancel_left] at this
               · have:=Nat.dvd_sub hgb0 hgrB;rwa [h,Nat.add_sub_cancel_left] at this
             have:=Nat.le_of_dvd one_pos h1;omega
           · have hAq0:A - q=0:=by omega
             rw [hAq0,replicate_zero,sum_cons,sum_zero,add_zero,add_zero];have hgrB:gR ∣ rB:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))));have hgt:gR ∣ t:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
             have hsum_cr:(C2.erase y).sum=rB+t:=by
               have:=congrArg Multiset.sum hBsp
               rw [sum_add,hB2_sum,sum_replicate,smul_eq_mul,hAq0,
                 replicate_zero,sum_cons,sum_zero,add_zero] at this;omega
             have hc_2g : ∀ a ∈ C2.erase y,2 * gR≤ a:=fun a ha => by
               have hga:gR ∣ a:=gcd_dvd (mem_add.mpr (Or.inr ha));have hgt_a:t < a:=lt_of_le_of_lt ht_le_max (hC_gt a (mem_of_mem_erase ha));have ht_ge:gR≤ t:=Nat.le_of_dvd ht1 hgt;rcases hga with ⟨m,hm⟩
               have hm2:2≤ m:=by
                 by_contra hlt;have:m=0∨m=1:=by omega
                 rcases this with rfl | rfl <;> omega
               nlinarith only [hm,hm2]
             have hsum_2g:=_b hc_2g
             have hrB_ge:gR≤ rB:=Nat.le_of_dvd (by omega) hgrB
             have ht_ge:gR≤ t:=Nat.le_of_dvd ht1 hgt;have hcr1:1≤ (C2.erase y).card:=card_pos.mpr hCrem_ne;nlinarith only [hsum_2g,hsum_cr,hrB_ge,ht_ge,hcr1]
       exact _T ht1 (by omega) (by omega) hy_mem hB2_sum hBsp
         (by simp [sum_replicate,smul_eq_mul];omega) hL_ok hR_ok

private lemma _b0 {w rB b0 A r1 r2 : ℕ} {C2:Multiset ℕ}
   (hw4:4≤ w) (hpair:(rB=w - 2∧b0=w)∨(rB=w∧b0=w - 2)) (hA1:1≤ A)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ w)
   (hsum:C2.sum=rB+A * b0)
   (hC_gt : ∀ c ∈ C2,w - 3 < c)
   (hr1:r1 ∈ (rB::ₘMultiset.replicate A b0)+C2) (hr2:r2 ∈ (rB::ₘMultiset.replicate A b0)+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ (rB::ₘMultiset.replicate A b0)+C2) :
   ∃ t,1≤ t∧t≤ w - 2∧2 * t+5≤ w+w ∧
     _h (rB+A * b0+t+1) ((t+1)::ₘrB::ₘMultiset.replicate A b0) ((t+1)::ₘC2) (t+1) (t+1):=by
 set B2:=rB::ₘMultiset.replicate A b0;set S2:=rB+A * b0
 have hrB_2:2≤ rB:=by rcases hpair with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
 have hb0_2:2≤ b0:=by rcases hpair with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega
 have hB2_sum:B2.sum=S2:=by simp [B2,S2,sum_replicate,smul_eq_mul]
 have hB2_card:B2.card=A+1:=by simp [B2]
 have hC2_ne:C2≠ 0:=card_pos.mp (by omega)
 have hB2_in : ∀ x ∈ B2,x=w - 2∨x=w:=fun x hx => by
   rcases mem_cons.mp hx with rfl | hx'
   · rcases hpair with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
   · rw [mem_replicate] at hx';rcases hpair with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega
 have hge2_B2 : ∀ x ∈ B2,2≤ x:=fun x hx => by rcases hB2_in x hx with rfl | rfl <;> omega
 by_cases hw1_mem:w - 1 ∈ C2
 · have hCrem_ne:C2.erase (w - 1)≠ 0:=card_pos.mp (by have:=card_erase_add_one hw1_mem;omega)
   have hCrem_sum:(C2.erase (w - 1)).sum+(w - 1)=S2:=by have:=sum_erase hw1_mem;omega
   have hCrem2 : ∀ a ∈ C2.erase (w - 1),2≤ a:=fun a ha => (hC2_bd a (mem_of_mem_erase ha)).1
   have hL1:_g (1+(w - 1)) {w} (1::ₘ{w - 1}) :=
     _D (singleton_ne_zero _)
       (fun a ha => by rw [mem_singleton.mp ha];omega)
       (fun a ha => by rw [mem_singleton.mp ha];omega) (by simp;omega) (by simp)
   rcases hpair with ⟨hrB_eq,hb0_eq⟩ | ⟨hrB_eq,hb0_eq⟩
   · have hBsp:{w}+(rB::ₘMultiset.replicate (A - 1) b0)=B2:=by
       have:{w}+(rB::ₘMultiset.replicate (A - 1) b0)=rB::ₘ(b0::ₘMultiset.replicate (A - 1) b0):=by
         rw [hb0_eq];simp only [← singleton_add];abel
       rw [this,← replicate_succ,Nat.sub_add_cancel hA1]
     exact _T le_rfl (by omega) (by omega) hw1_mem hB2_sum hBsp (by simp;omega) hL1
       (_v hCrem_ne
         (fun a ha => by rcases mem_cons.mp ha with rfl | ha';exact hrB_2;rw [mem_replicate] at ha';omega)
         hCrem2 (by omega)
         (by have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum,sum_singleton] at this;omega))
   · have hBsp:{w}+Multiset.replicate A b0=B2:=by rw [← hrB_eq];rfl
     exact _T le_rfl (by omega) (by omega) hw1_mem hB2_sum hBsp (by simp;omega) hL1
       (_v hCrem_ne
         (fun a ha => by rw [mem_replicate] at ha;omega) hCrem2 (by omega)
         (by have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum,sum_singleton] at this;omega))
 · have hw5:5≤ w:=by
     by_contra hlt
     have hw4_eq:w=4:=by omega
     subst hw4_eq
     have h2all : ∀ z ∈ B2+C2,2 ∣ z:=fun z hz => by
       rcases mem_add.mp hz with hb | hc
       · rcases hB2_in z hb with rfl | rfl <;> decide
       · have h1:=hC_gt z hc;have h2:=(hC2_bd z hc).2
         have hz_ne:z≠ 3:=fun h => hw1_mem (by rw [show 4 - 1=3 by decide];exact h ▸ hc)
         have:z=2∨z=4:=by omega
         rcases this with rfl | rfl <;> decide
     have h2mem:2 ∈ B2+C2:=mem_add.mpr (Or.inl (by
       dsimp [B2];rcases hpair with ⟨h1,_⟩ | ⟨_,h2⟩
       · exact (show rB=2 by omega) ▸ mem_cons_self _ _
       · exact mem_cons_of_mem (mem_replicate.mpr ⟨by omega,by omega⟩)))
     exact hnodiv 2 le_rfl (h2all r1 hr1) (h2all r2 hr2) h2mem
   by_cases hw2_C:w - 2 ∈ C2
   · have hCrem_ne:C2.erase (w - 2)≠ 0:=card_pos.mp (by have:=card_erase_add_one hw2_C;omega)
     have hCrem_sum:(C2.erase (w - 2)).sum+(w - 2)=S2:=by have:=sum_erase hw2_C;omega
     have hw_B:w ∈ B2:=by
       dsimp [B2];rcases hpair with ⟨_,hb0_eq⟩ | ⟨hrB_eq,_⟩
       · exact mem_cons_of_mem (mem_replicate.mpr ⟨by omega,hb0_eq.symm⟩)
       · rw [hrB_eq];exact mem_cons_self _ _
     have hBsp:{w}+B2.erase w=B2:=by rw [singleton_add,cons_erase hw_B]
     have hBrem_ne:B2.erase w≠ 0:=card_pos.mp (by have:=card_erase_add_one hw_B;omega)
     exact _T (t:=2) (by omega) (by omega) (by omega) hw2_C hB2_sum hBsp (by simp;omega)
       (by
         apply _l _ rfl (singleton_ne_zero _) cons_ne_zero
           (fun a ha => by rw [mem_singleton.mp ha];omega)
           (fun a ha => by rcases mem_cons.mp ha with rfl | ha';omega;rw [mem_singleton.mp ha'];omega)
           (by simp;omega) (by simp)
         have hg_le:({w}+(2::ₘ{w - 2})).gcd≤ 2:=_ay (by omega) (gcd_dvd (by simp))
         simp only [card_singleton,card_cons];omega)
       (_bc hw5 hBrem_ne hCrem_ne
         (fun a ha => hB2_in a (mem_of_mem_erase ha))
         (fun a ha => hC_gt a (mem_of_mem_erase ha)) (by omega)
         (by have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum,sum_singleton] at this;omega))
   · rcases exists_mem_of_ne_zero hC2_ne with ⟨y,hy_mem⟩
     have hy_eq:y=w:=by
       have h1:=hC_gt y hy_mem;have h2:=(hC2_bd y hy_mem).2;have hne1:y≠ w - 1:=fun h => hw1_mem (h ▸ hy_mem);have hne2:y≠ w - 2:=fun h => hw2_C (h ▸ hy_mem);omega
     subst y
     have hw2_B:w - 2 ∈ B2:=by
       dsimp [B2];rcases hpair with ⟨hrB_eq,_⟩ | ⟨_,hb0_eq⟩
       · rw [hrB_eq];exact mem_cons_self _ _
       · exact mem_cons_of_mem (mem_replicate.mpr ⟨by omega,hb0_eq.symm⟩)
     have hBsp:B2.erase (w - 2)+{w - 2}=B2:=by
       rw [add_comm,singleton_add,cons_erase hw2_B]
     have hBrem_ne:B2.erase (w - 2)≠ 0:=card_pos.mp (by have:=card_erase_add_one hw2_B;omega)
     have hCrem_sum:(C2.erase w).sum+w=S2:=by have:=sum_erase hy_mem;omega
     have hCrem_ne:C2.erase w≠ 0:=card_pos.mp (by have:=card_erase_add_one hy_mem;omega)
     have hL_sym:_g (B2.erase (w - 2)).sum (2::ₘC2.erase w) (B2.erase (w - 2)) :=
       _bc hw5 hCrem_ne hBrem_ne
         (fun a ha => by
           have h1:=hC_gt a (mem_of_mem_erase ha);have h2:=(hC2_bd a (mem_of_mem_erase ha)).2;have hne1:a≠ w - 1:=fun h => hw1_mem (h ▸ mem_of_mem_erase ha)
           omega)
         (fun a ha => by rcases hB2_in a (mem_of_mem_erase ha) with rfl | rfl <;> omega)
         (by have:=congrArg Multiset.sum hBsp;rw [sum_add,hB2_sum,sum_singleton] at this;omega) rfl
     have hL_ok:_g (B2.erase (w - 2)).sum (B2.erase (w - 2)) (2::ₘC2.erase w) :=
       _bQ hL_sym
     exact _ao (t:=2) (by omega) (by omega) (by omega) hy_mem hB2_sum hge2_B2 hBsp hBrem_ne (by simp;omega)
       hL_ok
       (by
         apply _l _ rfl cons_ne_zero (singleton_ne_zero _)
           (fun a ha => by rcases mem_cons.mp ha with rfl | ha';omega;rw [mem_singleton.mp ha'];omega)
           (fun a ha => by rw [mem_singleton.mp ha];omega)
           (by simp;omega) (by simp)
         have hg_le:((2::ₘ{w - 2})+{w}).gcd≤ 2:=_ay (by omega) (gcd_dvd (by simp))
         simp only [card_singleton,card_cons];omega)

private lemma _u {w v rB b0 A r1 r2 : ℕ} {C2:Multiset ℕ}
   (hw3:3≤ w) (hwv:w≤ v) (hwv7:7≤ w+v)
   (hrB_2:2≤ rB) (hrB_w:rB≤ w) (hb0_2:2≤ b0) (hb0_w:b0≤ w) (hne:rB≠ b0) (hA1:1≤ A)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v)
   (hsum:C2.sum=rB+A * b0)
   (hr1:r1 ∈ (rB::ₘMultiset.replicate A b0)+C2) (hr2:r2 ∈ (rB::ₘMultiset.replicate A b0)+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ (rB::ₘMultiset.replicate A b0)+C2) :
   ∃ t,1≤ t∧t≤ w - 2∧2 * t+5≤ w+v ∧
     _h (rB+A * b0+t+1) ((t+1)::ₘrB::ₘMultiset.replicate A b0) ((t+1)::ₘC2) (t+1) (t+1):=by
 set B2:=rB::ₘMultiset.replicate A b0;set S2:=rB+A * b0;set t_max:=if w=v then w - 3 else w - 2
 have htmax_bd:t_max≤ w - 2∧2 * t_max+5≤ w+v:=by
   by_cases heq:w=v <;> simp only [t_max,heq,↓reduceIte] <;> omega
 have hB2_ne:B2≠ 0:=cons_ne_zero
 have hC2_ne:C2≠ 0:=card_pos.mp (by omega)
 have hge2_all : ∀ x ∈ B2+C2,2≤ x:=fun x hx => by
   rcases mem_add.mp hx with hb | hc
   · rcases mem_cons.mp hb with rfl | hb';exact hrB_2;rw [mem_replicate] at hb';omega
   · exact (hC2_bd x hc).1
 have hB2_sum:B2.sum=S2:=by simp [B2,S2,sum_replicate,smul_eq_mul]
 have hmt:_g S2 B2 C2 :=
   _S hB2_ne hC2_ne hr1 hr2 hge2_all hB2_sum hsum hnodiv
 by_cases hrB_le:rB≤ t_max
 · exact ⟨rB,by omega,by omega,by omega,
     _I (by omega) (by omega) (mem_cons_self _ _) hmt⟩
 by_cases hb0_le:b0≤ t_max
 · exact ⟨b0,by omega,by omega,by omega,
     _I (by omega) (by omega)
       (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩)) hmt⟩
 by_cases hC_le : ∃ c ∈ C2,c≤ t_max
 · rcases hC_le with ⟨c,hc_mem,hc_le⟩
   exact ⟨c,by have:=(hC2_bd c hc_mem).1;omega,by omega,by omega,
     _G (by have:=(hC2_bd c hc_mem).1;omega) (by omega) hc_mem hmt⟩
 push Not at hC_le
 by_cases hdiff1:rB=b0+1∨b0=rB+1
 · exact _aT hw3 hwv hwv7 hrB_2 hrB_w hb0_2 hb0_w hdiff1 hA1
     hC2_card hC2_bd hsum hC_le
 · have hwv_eq:w=v:=by
     by_contra hne'
     simp only [t_max,hne',↓reduceIte] at hrB_le hb0_le;omega
   subst v;simp only [t_max,↓reduceIte] at hrB_le hb0_le hC_le
   have hpair:(rB=w - 2∧b0=w)∨(rB=w∧b0=w - 2):=by omega
   exact _b0 (by omega) hpair hA1 hC2_card hC2_bd hsum hC_le hr1 hr2 hnodiv

private lemma _bs {w : ℕ} {B2 C2:Multiset ℕ}
   (hw4:4≤ w) (hB2_card:3≤ B2.card) (hB2_ge2 : ∀ x ∈ B2,2≤ x)
   (_hm2:w - 2 ∈ B2) (hm1:w - 1 ∈ B2) (hm0:w ∈ B2)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ y ∈ C2,w - 2≤ y∧y≤ w)
   (hsum:C2.sum=B2.sum) :
   _h (B2.sum+2) (2::ₘB2) (2::ₘC2) 2 2:=by
 have hC2_ne:C2≠ 0:=card_pos.mp (by omega)
 rcases exists_mem_of_ne_zero hC2_ne with ⟨y,hy_mem⟩;have hy_bd:=hC2_bd y hy_mem
 have hCrem_ne:C2.erase y≠ 0:=card_pos.mp (by have:=card_erase_add_one hy_mem;omega)
 have hCrem_sum:(C2.erase y).sum+y=B2.sum:=by have:=sum_erase hy_mem;omega
 have hCrem2 : ∀ a ∈ C2.erase y,2≤ a:=fun a ha => by have:=(hC2_bd a (mem_of_mem_erase ha)).1;omega
 have hsub : ∀ (b : ℕ) (hb:b ∈ B2),b=y+1 →
     _h (B2.sum+2) (2::ₘB2) (2::ₘC2) 2 2:=by
   intro b hb hby
   have hBrem_ne:B2.erase b≠ 0:=card_pos.mp (by have:=card_erase_add_one hb;omega)
   have hBrem_sum:(B2.erase b).sum+b=B2.sum:=by have:=sum_erase hb;omega
   have hL:_g b {b} (1::ₘ{y}):=_D (singleton_ne_zero _)
     (fun a ha => by rw [mem_singleton.mp ha];omega)
     (fun a ha => by rw [mem_singleton.mp ha];omega) (by simp) (by simp;omega)
   have hR:_g ((B2.erase b).sum+1) (1::ₘB2.erase b) (C2.erase y) :=
     _v hCrem_ne (fun a ha => hB2_ge2 a (mem_of_mem_erase ha)) hCrem2 (by omega) (by omega)
   have hsp:=_E le_rfl (by omega) hL hR
   have hsp':=_U (show b+1+((B2.erase b).sum+1)=B2.sum+2 by omega) hsp
   have hB_eq:{b}+B2.erase b=B2:=by rw [singleton_add,cons_erase hb]
   have hC_eq:{y}+C2.erase y=C2:=by rw [singleton_add,cons_erase hy_mem]
   rwa [hB_eq,hC_eq] at hsp'
 by_cases hy0:y=w - 2
 · exact hsub (w - 1) hm1 (by omega)
 · by_cases hy1:y=w - 1
   · exact hsub w hm0 (by omega)
   · have hy2:y=w:=by omega
     have hBrem_ne:B2.erase (w - 1)≠ 0:=card_pos.mp (by have:=card_erase_add_one hm1;omega)
     have hBrem_sum:(B2.erase (w - 1)).sum+(w - 1)=B2.sum:=by have:=sum_erase hm1;omega
     have hL:_g (B2.erase (w - 1)).sum (B2.erase (w - 1)) (1::ₘC2.erase y) :=
       _D hBrem_ne (fun a ha => hB2_ge2 a (mem_of_mem_erase ha)) hCrem2 rfl (by omega)
     have hR:_g w (1::ₘ{w - 1}) {w} :=
       _v (singleton_ne_zero _)
         (fun a ha => by rw [mem_singleton.mp ha];omega)
         (fun a ha => by rw [mem_singleton.mp ha];omega) (by simp;omega) (by simp)
     have hBrem_pos:1≤ (B2.erase (w - 1)).sum:=by
       rcases exists_mem_of_ne_zero hBrem_ne with ⟨a,ha⟩;have:=hB2_ge2 a (mem_of_mem_erase ha);have:=le_sum_of_mem ha;omega
     have hsp:=_E le_rfl hBrem_pos hL hR
     have hsp':=_U (show (B2.erase (w - 1)).sum+1+w=B2.sum+2 by omega) hsp
     have hB_eq:B2.erase (w - 1)+{w - 1}=B2:=by rw [add_comm,singleton_add,cons_erase hm1]
     have hC_eq:C2.erase y+{w}=C2:=by rw [add_comm,singleton_add,← hy2,cons_erase hy_mem]
     rwa [hB_eq,hC_eq] at hsp'

private lemma _ad {L:List ℕ} {k : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hk1:1≤ k) (hk_lt:k < L.length)
   (heq:_e L k=_a L k) :
   ∀ x ∈ L,x=L[0]'(by omega):=by
 have hstep : ∀ i (hi:i < k),L[i]'(by omega)=L[L.length - k+i]'(by omega):=by
   have hle : ∀ i (hi:i < k),L[i]'(by omega)≤ L[L.length - k+i]'(by omega):=fun i hi =>
     pairwise_iff_getElem.mp hsort i (L.length - k+i) (by omega) (by omega) (by omega)
   have hlen1:(L.take k).length=k:=List.length_take_of_le (le_of_lt hk_lt)
   have hlen2:(L.drop (L.length - k)).length=k:=by rw [length_drop];omega
   have hEqZip : ∀ (n : ℕ) (A B:List ℕ) (hA:A.length=n) (hB:B.length=n),
       (∀ i (hi:i < n),A[i]'(by omega)≤ B[i]'(by omega))→ A.sum=B.sum →
       ∀ i (hi:i < n),A[i]'(by omega)=B[i]'(by omega):=by
     intro n;induction n with
     | zero => intro _ _ _ _ _ _ i hi;omega
     | succ n ih =>
       intro A B hA hB hle' hsum'
       cases A with | nil => simp at hA | cons a as =>
       cases B with | nil => simp at hB | cons b bs =>
       simp only [List.sum_cons] at hsum'
       have hab:a≤ b:=hle' 0 (by omega)
       have htail:as.sum≤ bs.sum:=by
         have hsum_le : ∀ (m : ℕ) (X Y:List ℕ) (hX:X.length=m) (hY:Y.length=m),
             (∀ j (hj:j < m),X[j]'(by omega)≤ Y[j]'(by omega))→ X.sum≤ Y.sum:=by
           intro m;induction m with
           | zero => intro X Y hX hY _;cases X <;> cases Y <;> simp at hX hY ⊢
           | succ m ih2 =>
             intro X Y hX hY hle2
             cases X with | nil => simp at hX | cons x xs =>
             cases Y with | nil => simp at hY | cons y ys =>
             simp only [List.sum_cons]
             have h1:=hle2 0 (by omega)
             simp only [List.getElem_cons_zero] at h1
             have h2:=ih2 xs ys (by simpa using hX) (by simpa using hY)
               (fun j hj => by simpa using hle2 (j+1) (by omega))
             omega
         exact hsum_le n as bs (by simpa using hA) (by simpa using hB)
           (fun j hj => by simpa using hle' (j+1) (by omega))
       have hab_eq:a=b:=by omega
       have htl_eq:=ih as bs (by simpa using hA) (by simpa using hB)
         (fun j hj => by simpa using hle' (j+1) (by omega)) (by omega)
       intro i hi
       cases i with
       | zero => exact hab_eq
       | succ j => exact htl_eq j (by omega)
   intro i hi
   have:=hEqZip k (L.take k) (L.drop (L.length - k)) hlen1 hlen2
     (fun j hj => by rw [getElem_take,List.getElem_drop];exact hle j hj) heq i hi
   rwa [getElem_take,List.getElem_drop] at this

 have hall : ∀ j (hj:j < L.length),L[j]'hj=L[0]'(by omega):=by
   intro j
   induction j using Nat.strong_induction_on with
   | h j ih =>
     intro hj
     by_cases hj0:j=0
     · subst hj0;rfl
     · by_cases hjk:j < L.length - k
       ·
         have h1:L[0]'(by omega)≤ L[j]'hj:=pairwise_iff_getElem.mp hsort 0 j (by omega) hj (by omega)
         have h2:L[j]'hj≤ L[L.length - k]'(by omega) :=
           pairwise_iff_getElem.mp hsort j (L.length - k) hj (by omega) hjk
         have h3:L[0]'(by omega)=L[L.length - k]'(by omega):=by simpa using hstep 0 (by omega)
         omega
       ·
         have hi_lt:j - (L.length - k) < k:=by omega
         have hi_eq:=hstep (j - (L.length - k)) hi_lt
         have hidx:L.length - k+(j - (L.length - k))=j:=by omega
         have hji:j - (L.length - k) < j:=by omega
         have hprev:=ih (j - (L.length - k)) hji (by omega)
         simpa [hidx] using hi_eq.symm.trans hprev
 intro x hx;rcases mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;exact hall i hi

private lemma _aO {L:List ℕ} {a b : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (ha1:1≤ a) (hb1:1≤ b) (hab:a+b=L.length)
   (heq:_a L a+_a L b=L.sum) :
   ∀ x ∈ L,x=L[0]'(by omega):=by
 have hcomp:=_d L (k:=a) (by omega)
 rw [show L.length - a=b by omega] at hcomp
 exact _ad hsort ha1 (by omega) (by omega)

private lemma _aG {L:List ℕ} {a b : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (ha:a≤ L.length) (hb:b≤ L.length) (hab:a+b=L.length+2) :
   _e L a+_e L b≤ L.sum+L[0]'(by omega)+L[1]'(by omega):=by
 have h2a:2≤ a:=by omega
 have h2b:2≤ b:=by omega
 have htake_split : ∀ (m : ℕ),2≤ m→ m≤ L.length →
     _e L m=L[0]'(by omega)+L[1]'(by omega)+((L.drop 2).take (m - 2)).sum:=by
   intro m hm2 hmL
   cases L with
   | nil => simp at hmL;omega
   | cons x0 tl =>
     cases tl with
     | nil => simp at hmL;omega
     | cons x1 tl2 =>
       have hm':m=((m - 2)+1)+1:=by omega
       conv_lhs => rw [_e,hm',List.take_succ_cons,List.take_succ_cons,List.sum_cons,List.sum_cons]
       simp only [List.getElem_cons_zero,List.getElem_cons_succ,List.drop_succ_cons,List.drop_zero];omega
 have hL_split:L.sum=L[0]'(by omega)+L[1]'(by omega)+(L.drop 2).sum:=by
   have:=htake_split L.length (by omega) le_rfl
   have hmin_all:_e L L.length=L.sum:=by simp [_e]
   have htake_all:(L.drop 2).take (L.length - 2)=L.drop 2:=by
     rw [List.take_of_length_le];rw [length_drop]
   rw [hmin_all,htake_all] at this;exact this
 have hdrop_sort:(L.drop 2).Pairwise (· ≤ ·):=by
   have hsp:L.take 2 ++ L.drop 2=L:=List.take_append_drop 2 L;rw [← hsp] at hsort;exact (List.pairwise_append.mp hsort).2.1
 have hdrop_len:(L.drop 2).length=L.length - 2:=length_drop
 have hcomp:=_d (L.drop 2) (k:=a - 2) (by omega)
 have hle:=_i hdrop_sort (k:=b - 2) (by omega)
 rw [show (L.drop 2).length - (a - 2)=b - 2 by omega] at hcomp
 have hta:=htake_split a h2a ha;have htb:=htake_split b h2b hb;change _e (L.drop 2) (a - 2)+_a (L.drop 2) (b - 2)=(L.drop 2).sum at hcomp;dsimp [_e] at hcomp hle;omega

private lemma _b7 {w v r1 r2 : ℕ} {B_res B2_rem C2:Multiset ℕ}
   (hw3:3≤ w) (hwv:w≤ v) (hwv7:7≤ w+v)
   (hBres_card:B_res.card≤ 2) (hBres_nodup:B_res.Nodup)
   (hBres_bd : ∀ x ∈ B_res,2≤ x∧x≤ w)
   (hBrem_const:B2_rem=0 ∨ ∃ b0 A,1≤ A∧2≤ b0∧b0≤ w∧B2_rem=Multiset.replicate A b0)
   (hB2_card:2≤ (B_res+B2_rem).card)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v)
   (hsum:C2.sum=(B_res+B2_rem).sum)
   (hr1:r1 ∈ (B_res+B2_rem)+C2) (hr2:r2 ∈ (B_res+B2_rem)+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ (B_res+B2_rem)+C2) :
   ∃ t,1≤ t∧t≤ w - 2∧2 * t+5≤ w+v ∧
     _h ((B_res+B2_rem).sum+t+1)
       ((t+1)::ₘ(B_res+B2_rem)) ((t+1)::ₘC2) (t+1) (t+1):=by
 set B2:=B_res+B2_rem;set t_max:=if w=v then w - 3 else w - 2
 have htmax_bd:t_max≤ w - 2∧2 * t_max+5≤ w+v:=by
   by_cases heq:w=v <;> simp only [t_max,heq,↓reduceIte] <;> omega
 have hB2_bd : ∀ x ∈ B2,2≤ x∧x≤ w:=fun x hx => by
   rcases mem_add.mp hx with hr | hb
   · exact hBres_bd x hr
   · rcases hBrem_const with rfl | ⟨b0,A,_,hb2,hbw,rfl⟩
     · simp at hb
     · rw [mem_replicate] at hb;rw [hb.2];exact ⟨hb2,hbw⟩
 have hge2_all : ∀ x ∈ B2+C2,2≤ x:=fun x hx => by
   rcases mem_add.mp hx with hb | hc;exact (hB2_bd x hb).1;exact (hC2_bd x hc).1
 have hB2_ne:B2≠ 0:=card_pos.mp (by omega)
 have hC2_ne:C2≠ 0:=card_pos.mp (by omega)
 have hB2_pos:1≤ B2.sum:=by
   rcases exists_mem_of_ne_zero hB2_ne with ⟨x,hx⟩;have:=(hB2_bd x hx).1;have:=le_sum_of_mem hx;omega
 have hmt:_g B2.sum B2 C2 :=
   _S hB2_ne hC2_ne hr1 hr2 hge2_all rfl hsum hnodiv

 by_cases hB_star : ∃ b ∈ B2,b≤ t_max
 · rcases hB_star with ⟨b,hb_mem,hb_le⟩
   exact ⟨b,by have:=(hB2_bd b hb_mem).1;omega,by omega,by omega,
     _I (by have:=(hB2_bd b hb_mem).1;omega) hB2_pos hb_mem hmt⟩
 by_cases hC_star : ∃ c ∈ C2,c≤ t_max
 · rcases hC_star with ⟨c,hc_mem,hc_le⟩
   exact ⟨c,by have:=(hC2_bd c hc_mem).1;omega,by omega,by omega,
     _G (by have:=(hC2_bd c hc_mem).1;omega) hB2_pos hc_mem hmt⟩
 push Not at hB_star hC_star

 have hcases:B_res.card=0∨B_res.card=1∨B_res.card=2:=by omega
 rcases hcases with hc0 | hc1 | hc2
 · have hBres0:B_res=0:=card_eq_zero.mp hc0;rcases hBrem_const with rfl | ⟨b0,A,hA1,hb0_2,hb0_w,hrem_eq⟩
   · simp [B2,hBres0] at hB2_card
   · have hB2_eq:B2=Multiset.replicate A b0:=by simp [B2,hBres0,hrem_eq]
     have hA2:2≤ A:=by rw [hB2_eq,card_replicate] at hB2_card;exact hB2_card
     have hB2_sum:B2.sum=A * b0:=by rw [hB2_eq,sum_replicate,smul_eq_mul]
     rw [hB2_sum] at hsum ⊢;rw [hB2_eq] at hr1 hr2 hnodiv ⊢;exact _a6 hw3 hwv hwv7 hb0_2 hb0_w hA2 hC2_card hC2_bd hsum hr1 hr2 hnodiv
 · rcases card_eq_one.mp hc1 with ⟨rB,hBres1⟩;have hrB_bd:2≤ rB∧rB≤ w:=hBres_bd rB (hBres1 ▸ mem_singleton_self _);rcases hBrem_const with rfl | ⟨b0,A,hA1,hb0_2,hb0_w,hrem_eq⟩
   · simp [B2,hBres1] at hB2_card
   · have hB2_eq:B2=rB::ₘMultiset.replicate A b0:=by simp [B2,hBres1,hrem_eq]
     by_cases hreq:rB=b0
     · have hB2_rep:B2=Multiset.replicate (A+1) b0:=by rw [hB2_eq,hreq,← replicate_succ]
       have hB2_sum:B2.sum=(A+1) * b0:=by rw [hB2_rep,sum_replicate,smul_eq_mul]
       rw [hB2_sum] at hsum ⊢;rw [hB2_rep] at hr1 hr2 hnodiv ⊢
       exact _a6 hw3 hwv hwv7 hb0_2 hb0_w (by omega) hC2_card hC2_bd hsum hr1 hr2 hnodiv
     · have hB2_sum:B2.sum=rB+A * b0:=by rw [hB2_eq,sum_cons,sum_replicate,smul_eq_mul]
       rw [hB2_sum] at hsum ⊢;rw [hB2_eq] at hr1 hr2 hnodiv ⊢
       exact _u hw3 hwv hwv7 hrB_bd.1 hrB_bd.2 hb0_2 hb0_w hreq hA1
         hC2_card hC2_bd hsum hr1 hr2 hnodiv
 · rcases Multiset.card_eq_two.mp hc2 with ⟨a1,a2,hBres2⟩;have ha1_bd:2≤ a1∧a1≤ w:=hBres_bd a1 (hBres2 ▸ mem_cons_self _ _);have ha2_bd:2≤ a2∧a2≤ w:=hBres_bd a2 (hBres2 ▸ mem_cons_of_mem (mem_singleton_self _));rcases hBrem_const with rfl | ⟨b0,A,hA1,hb0_2,hb0_w,hrem_eq⟩
   · have hB2_eq:B2=a1::ₘMultiset.replicate 1 a2:=by simp [B2,hBres2]
     by_cases haeq:a1=a2
     · have hB2_rep:B2=Multiset.replicate 2 a2:=by rw [hB2_eq,haeq];rfl
       have hB2_sum:B2.sum=2 * a2:=by rw [hB2_rep,sum_replicate,smul_eq_mul]
       rw [hB2_sum] at hsum ⊢;rw [hB2_rep] at hr1 hr2 hnodiv ⊢;exact _a6 hw3 hwv hwv7 ha2_bd.1 ha2_bd.2 le_rfl hC2_card hC2_bd hsum hr1 hr2 hnodiv
     · have hB2_sum:B2.sum=a1+1 * a2:=by rw [hB2_eq];simp
       rw [hB2_sum] at hsum ⊢;rw [hB2_eq] at hr1 hr2 hnodiv ⊢
       exact _u hw3 hwv hwv7 ha1_bd.1 ha1_bd.2 ha2_bd.1 ha2_bd.2 haeq le_rfl
         hC2_card hC2_bd hsum hr1 hr2 hnodiv
   · have hB2_eq:B2=a1::ₘa2::ₘMultiset.replicate A b0:=by simp [B2,hBres2,hrem_eq]
     by_cases h1:a1=b0
     · have hB2_n:B2=a2::ₘMultiset.replicate (A+1) b0:=by
         rw [hB2_eq,h1,cons_swap,← replicate_succ]
       by_cases h2:a2=b0
       · have hB2_r:B2=Multiset.replicate (A+2) b0:=by rw [hB2_n,h2,← replicate_succ]
         have hB2_s:B2.sum=(A+2) * b0:=by rw [hB2_r,sum_replicate,smul_eq_mul]
         rw [hB2_s] at hsum ⊢;rw [hB2_r] at hr1 hr2 hnodiv ⊢
         exact _a6 hw3 hwv hwv7 hb0_2 hb0_w (by omega) hC2_card hC2_bd hsum hr1 hr2 hnodiv
       · have hB2_s:B2.sum=a2+(A+1) * b0:=by rw [hB2_n,sum_cons,sum_replicate,smul_eq_mul]
         rw [hB2_s] at hsum ⊢;rw [hB2_n] at hr1 hr2 hnodiv ⊢
         exact _u hw3 hwv hwv7 ha2_bd.1 ha2_bd.2 hb0_2 hb0_w h2 (by omega)
           hC2_card hC2_bd hsum hr1 hr2 hnodiv
     · by_cases h2:a2=b0
       · have hB2_n:B2=a1::ₘMultiset.replicate (A+1) b0:=by rw [hB2_eq,h2,← replicate_succ]
         have hB2_s:B2.sum=a1+(A+1) * b0:=by rw [hB2_n,sum_cons,sum_replicate,smul_eq_mul]
         rw [hB2_s] at hsum ⊢;rw [hB2_n] at hr1 hr2 hnodiv ⊢
         exact _u hw3 hwv hwv7 ha1_bd.1 ha1_bd.2 hb0_2 hb0_w h1 (by omega)
           hC2_card hC2_bd hsum hr1 hr2 hnodiv
       · by_cases h12:a1=a2
         · exfalso;rw [hBres2,h12] at hBres_nodup;exact (Multiset.nodup_cons.mp hBres_nodup).1 (mem_singleton_self _)
         ·

           have ha1_gt:t_max < a1:=hB_star a1 (hB2_eq ▸ mem_cons_self _ _);have ha2_gt:t_max < a2:=hB_star a2 (hB2_eq ▸ mem_cons_of_mem (mem_cons_self _ _))
           have hb0_gt:t_max < b0:=hB_star b0 (hB2_eq ▸ mem_cons_of_mem
             (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩)))
           have hwv_eq:w=v:=by
             by_contra hne'
             simp only [t_max,hne',↓reduceIte] at ha1_gt ha2_gt hb0_gt;omega
           simp only [t_max,hwv_eq,↓reduceIte] at ha1_gt ha2_gt hb0_gt hC_star
           have hw4:4≤ w:=by omega
           have hm_mem : ∀ z,w - 2≤ z→ z≤ w→ z ∈ B2:=fun z hz1 hz2 => by
             have:z=a1∨z=a2∨z=b0:=by omega
             rcases this with rfl | rfl | rfl
             · exact hB2_eq ▸ mem_cons_self _ _
             · exact hB2_eq ▸ mem_cons_of_mem (mem_cons_self _ _)
             · exact hB2_eq ▸ mem_cons_of_mem (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩))
           have h3d:=_bs hw4
             (by rw [hB2_eq];simp;omega) (fun x hx => (hB2_bd x hx).1)
             (hm_mem (w - 2) le_rfl (by omega)) (hm_mem (w - 1) (by omega) (by omega))
             (hm_mem w (by omega) le_rfl) hC2_card
             (fun y hy => ⟨by have:=hC_star y hy;omega,by have:=(hC2_bd y hy).2;omega⟩) hsum
           exact ⟨1,le_rfl,by omega,by omega,h3d⟩

private lemma _n (M:Multiset ℕ) (k : ℕ) (hk:k≤ M.card) :
   ∃ M1 M2:Multiset ℕ,M=M1+M2∧M1.card=k∧M1.sum=_a (M.sort (· ≤ ·)) k ∧
     M2.sum=_e (M.sort (· ≤ ·)) (M.card - k) ∧
     (M2:Multiset ℕ)=((M.sort (· ≤ ·)).take (M.card - k):List ℕ):=by
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 refine ⟨((L.drop (L.length - k):List ℕ):Multiset ℕ),
   ((L.take (L.length - k):List ℕ):Multiset ℕ),?_,?_,?_,?_,?_⟩
 · rw [add_comm,Multiset.coe_add,List.take_append_drop,hcoe]
 · simp [length_drop];omega
 · simp [_a]
 · simp [_e,hlen]
 · simp [hlen]

private lemma _an {d f1 f2 s w v d1 w1 v1 w2 v2 : ℕ}
   {B_tot C_tot B1 B2 C1 C2:Multiset ℕ}
   (hd_eq:f1+f2+s=d)
   (hBtot:B1+B2=B_tot) (hCtot:C1+C2=C_tot)
   (hB1p : ∀ x ∈ B1,0 < x) (hC1p : ∀ y ∈ C1,0 < y)
   (h1c:B1.card+C1.card=f1 - 2) (h2c:B2.card+C2.card=f2 - 1)
   (hf1:3≤ f1) (hf2:3≤ f2)
   (hw1:1≤ w1) (hv1:1≤ v1) (hwv1:3≤ w1+v1)
   (hww:w1+w2=w) (hvv:v1+v2=v)
   (hB1s:w1+1+B1.sum=d1) (hC1s:v1+C1.sum=d1)
   (hd1_lo:f1≤ d1) (hd1_hi:d1+f2≤ d)
   (hT2:_h (d - d1) (w2::ₘB2) (v2::ₘC2) w2 v2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘB_tot ∧
     fullCycleType z=v::ₘC_tot ∧
     x * y * z=1∧Transitive x y z:=by
 have hT1:_h d1 (w1::ₘ1::ₘB1) (v1::ₘC1) w1 v1:=by
   apply _aX d1 (by simp only [card_cons];omega) hw1 hv1 hwv1
   · intro x hx;rcases mem_cons.mp hx with rfl | hxb;exact Nat.one_pos;exact hB1p x hxb
   · exact hC1p
   · simp only [sum_cons];omega
   · omega
   · simp only [card_cons];omega
   · exact Or.inl (mem_cons_self _ _)
 rcases _bx hT1 hT2 with ⟨xp,yp,zp,hfx,hfy,hfz,hxyz,htr⟩
 apply _c9 (show d1+(d - d1)=d by omega)
 refine ⟨xp,yp,zp,?_,?_,?_,hxyz,htr⟩
 · rw [hfx]
   have h1:(1::ₘB1).card+C1.card+1=f1:=by simp only [card_cons];omega
   have h2:B2.card+C2.card+1=f2:=by omega
   rw [h1,h2]
   have hs_eq:(d1 - f1)+(d - d1 - f2)=s:=by omega
   rw [← hs_eq,replicate_add];simp only [← singleton_add];abel
 · rw [hfy,hww,show w::ₘ(1::ₘB1+B2)=1::ₘw::ₘ(B1+B2) by simp only [← singleton_add];abel,hBtot]
 · rw [hfz,hvv,hCtot]

private lemma _az {d f1 f2 s w v k : ℕ}
   {B_res C_res Bp Cp B1 B2_rem C1:Multiset ℕ} {rC : ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hwv:w < v)
   (hBres_ge2 : ∀ x ∈ B_res,2≤ x)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (_hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+B_res.sum+Bp.sum=d) (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hBp_sp:Bp=B1+B2_rem) (hB1c:B1.card=k) (hk1:1≤ k) (hk_f:k≤ f1 - 2)
   (hC_sp:C_res+Cp=C1+{rC}) (hC1c:C1.card=f1 - 2 - k) (hC1_pos : ∀ y ∈ C1,0 < y)
   (hT_eq:w+B1.sum=(v - 1)+C1.sum)
   (hT_lo:f1+1≤ w+B1.sum) (hT_hi:(w+B1.sum)+f2+1≤ d)
   (hm1:w - 1 ∈ B_res+B2_rem) (hm0:w ∈ B_res+B2_rem) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set B2:=B_res+B2_rem;set T:=w+B1.sum
 have hB1_ne:B1≠ 0:=card_pos.mp (by omega)
 rcases exists_mem_of_ne_zero hB1_ne with ⟨b0,hb0_mem⟩;have hb0_bd:2≤ b0∧b0≤ w:=hBp_bd b0 (hBp_sp ▸ mem_add.mpr (Or.inl hb0_mem))
 have hB1_pos : ∀ x ∈ B1,0 < x:=fun x hx => by have:=(hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inl hx))).1;omega
 have hB2_ge2 : ∀ x ∈ B2,2≤ x:=fun x hx => by
   rcases mem_add.mp hx with hr | hb;exact hBres_ge2 x hr;exact (hBp_bd x (hBp_sp ▸ mem_add.mpr (Or.inr hb))).1
 have hB2_card:B2.card=f2 - 2:=by
   have h1:=congrArg Multiset.card hBp_sp;simp only [card_add,hB1c] at h1;have h2:=congrArg Multiset.card hC_sp;simp only [card_add,card_singleton,hC1c] at h2;simp only [B2,card_add];omega
 have hB2_sum:B2.sum=d - T - 1:=by
   have h1:=congrArg Multiset.sum hBp_sp;simp only [sum_add] at h1;simp only [B2,sum_add];omega
 have hrC_eq:rC=d - T - 1:=by
   have h2:=congrArg Multiset.sum hC_sp;simp only [sum_add,sum_singleton] at h2;omega
 by_cases hb0_w:b0=w
 · set B1':=(w - 1)::ₘB1.erase w;set B2':=w::ₘB2.erase (w - 1);have hw_in_B1:w ∈ B1:=hb0_w ▸ hb0_mem;have hB1_sum_ge:w≤ B1.sum:=le_sum_of_mem hw_in_B1
   have hBtot:B1'+B2'=B_res+Bp:=by
     have h1:B1'+B2'=(w::ₘB1.erase w)+((w - 1)::ₘB2.erase (w - 1)):=by
       simp only [B1',B2',← singleton_add];abel
     rw [h1,cons_erase hw_in_B1,cons_erase hm1,hBp_sp];simp only [B2];abel
   have hB1's:B1'.sum=B1.sum - 1:=by have:=sum_erase hw_in_B1;simp only [B1',sum_cons];omega
   have hB2's:B2'.sum=B2.sum+1:=by have:=sum_erase hm1;simp only [B2',sum_cons];omega
   have hB1'c:B1'.card=k:=by have:=card_erase_add_one hw_in_B1;simp only [B1',card_cons];omega
   have hB2'c:B2'.card=f2 - 2:=by have:=card_erase_add_one hm1;simp only [B2',card_cons];omega
   have hT2_mt:_g (d - (T - 1) - 1) B2' (1::ₘ{rC}) :=
     _D cons_ne_zero
       (fun x hx => by rcases mem_cons.mp hx with rfl | hx';omega;exact hB2_ge2 x (mem_of_mem_erase hx'))
       (fun y hy => by rw [mem_singleton.mp hy];omega)
       (by rw [hB2's];omega) (by simp;omega)
   exact _an (d1:=T - 1) (w1:=w - 1) (v1:=v - 2) (w2:=1) (v2:=2) hd_eq
     hBtot hC_sp.symm
     (fun x hx => by rcases mem_cons.mp hx with rfl | hx';omega;exact hB1_pos x (mem_of_mem_erase hx'))
     hC1_pos (by omega) (by simp only [card_singleton];omega) hf1 hf2
     (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hB1's];omega) (by omega) (by omega) (by omega)
     (_ah (by omega) (by omega) (by rw [hB2'c];simp only [card_singleton];omega) hT2_mt)
 · set Δ := w - b0;set B1':=w::ₘB1.erase b0;set B2':=b0::ₘB2.erase w;have hB2_sum_ge:w≤ B2.sum:=le_sum_of_mem hm0
   have hBtot:B1'+B2'=B_res+Bp:=by
     have h1:B1'+B2'=(b0::ₘB1.erase b0)+(w::ₘB2.erase w):=by
       simp only [B1',B2',← singleton_add];abel
     rw [h1,cons_erase hb0_mem,cons_erase hm0,hBp_sp];simp only [B2];abel
   have hB1's:B1'.sum=B1.sum + Δ := by have:=sum_erase hb0_mem;simp only [B1',sum_cons,Δ];omega
   have hB2's:B2'.sum=B2.sum - Δ := by have:=sum_erase hm0;simp only [B2',sum_cons,Δ];omega
   have hB1'c:B1'.card=k:=by have:=card_erase_add_one hb0_mem;simp only [B1',card_cons];omega
   have hB2'c:B2'.card=f2 - 2:=by have:=card_erase_add_one hm0;simp only [B2',card_cons];omega
   have hm1_in:w - 1 ∈ B2.erase w:=(mem_erase_of_ne (by omega)).mpr hm1
   have hT2_mt:_g (d - T - 1) (Δ ::ₘ B2') {rC}:=by
     apply _l _ rfl cons_ne_zero (singleton_ne_zero _)
       (fun x hx => by rcases mem_cons.mp hx with rfl | hx1;omega
                       rcases mem_cons.mp hx1 with rfl | hx2;omega
                       have:=hB2_ge2 x (mem_of_mem_erase hx2);omega)
       (fun y hy => by rw [mem_singleton.mp hy];omega)
       (by rw [sum_cons,hB2's];omega) (by simp only [sum_singleton];omega)
     set g:=((Δ ::ₘ B2')+{rC}).gcd;have hgΔ : g ∣ Δ := gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)));have hgb0:g ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))));have hgm1:g ∣ (w - 1):=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem hm1_in))))
     have hgw:g ∣ w:=by have:=Nat.dvd_add hgΔ hgb0;rwa [show Δ + b0=w by omega] at this
     have hg1:g ∣ 1:=by have:=Nat.dvd_sub hgw hgm1;rwa [show w - (w - 1)=1 by omega] at this
     have hgle:g≤ 1:=Nat.le_of_dvd one_pos hg1
     rw [card_cons,hB2'c,card_singleton,show f2 - 2+1+1 - 1=f2 - 1 by omega]
     have hf2_le:f2 - 1≤ d - T - 1:=by omega
     nlinarith only [hgle,hf2_le]
   exact _an (d1:=T) (w1:=b0 - 1) (v1:=v - 1) (w2 := Δ + 1) (v2:=1) hd_eq
     hBtot hC_sp.symm
     (fun x hx => by rcases mem_cons.mp hx with rfl | hx';omega;exact hB1_pos x (mem_of_mem_erase hx'))
     hC1_pos (by omega) (by simp only [card_singleton];omega) hf1 hf2
     (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hB1's];omega) (by omega) (by omega) (by omega)
     (_aU (by omega) (by omega) (by rw [hB2'c];simp only [card_singleton];omega)
       (by simpa [show Δ + 1 - 1 = Δ by omega] using hT2_mt))

private lemma _bU {d f1 f2 s w v k : ℕ}
   {B_res C_res Bp Cp B1 C1 C2_rem:Multiset ℕ} {rB : ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hv3:3≤ v) (hvw:v < w)
   (hCres_ge2 : ∀ y ∈ C_res,2≤ y)
   (_hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+B_res.sum+Bp.sum=d) (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hB_sp:B_res+Bp=B1+{rB}) (hB1c:B1.card=k) (hB1_pos : ∀ x ∈ B1,0 < x)
   (hCp_sp:Cp=C1+C2_rem) (hC1c:C1.card=f1 - 2 - k) (hkc1:1≤ f1 - 2 - k) (_hk_f:k≤ f1 - 2)
   (hT_eq:w+B1.sum=(v - 1)+C1.sum)
   (hT_lo:f1+1≤ (v - 1)+C1.sum) (hT_hi:((v - 1)+C1.sum)+f2+1≤ d)
   (hm1:v - 1 ∈ C_res+C2_rem) (hm0:v ∈ C_res+C2_rem) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set C2:=C_res+C2_rem;set T:=(v - 1)+C1.sum
 have hC1_ne:C1≠ 0:=card_pos.mp (by omega)
 rcases exists_mem_of_ne_zero hC1_ne with ⟨c0,hc0_mem⟩;have hc0_bd:2≤ c0∧c0≤ v:=hCp_bd c0 (hCp_sp ▸ mem_add.mpr (Or.inl hc0_mem))
 have hC1_pos : ∀ y ∈ C1,0 < y:=fun y hy => by have:=(hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inl hy))).1;omega
 have hC2_ge2 : ∀ y ∈ C2,2≤ y:=fun y hy => by
   rcases mem_add.mp hy with hr | hc;exact hCres_ge2 y hr;exact (hCp_bd y (hCp_sp ▸ mem_add.mpr (Or.inr hc))).1
 have hC2_card:C2.card=f2 - 2:=by
   have h1:=congrArg Multiset.card hB_sp;simp only [card_add,card_singleton,hB1c] at h1;have h2:=congrArg Multiset.card hCp_sp;simp only [card_add,hC1c] at h2;simp only [C2,card_add];omega
 have hC2_sum:C2.sum=d - T - 1:=by
   have h2:=congrArg Multiset.sum hCp_sp;simp only [sum_add] at h2;simp only [C2,sum_add];omega
 have hrB_eq:rB=d - T - 1:=by
   have h1:=congrArg Multiset.sum hB_sp;simp only [sum_add,sum_singleton] at h1;omega
 by_cases hc0_v:c0=v
 · set C1':=(v - 1)::ₘC1.erase v;set C2':=v::ₘC2.erase (v - 1);have hv_in_C1:v ∈ C1:=hc0_v ▸ hc0_mem;have hC1_sum_ge:v≤ C1.sum:=le_sum_of_mem hv_in_C1
   have hCtot:C1'+C2'=C_res+Cp:=by
     have h1:C1'+C2'=(v::ₘC1.erase v)+((v - 1)::ₘC2.erase (v - 1)):=by
       simp only [C1',C2',← singleton_add];abel
     rw [h1,cons_erase hv_in_C1,cons_erase hm1,hCp_sp];simp only [C2];abel
   have hC1's:C1'.sum=C1.sum - 1:=by have:=sum_erase hv_in_C1;simp only [C1',sum_cons];omega
   have hC2's:C2'.sum=C2.sum+1:=by have:=sum_erase hm1;simp only [C2',sum_cons];omega
   have hC1'c:C1'.card=f1 - 2 - k:=by have:=card_erase_add_one hv_in_C1;simp only [C1',card_cons];omega
   have hC2'c:C2'.card=f2 - 2:=by have:=card_erase_add_one hm1;simp only [C2',card_cons];omega
   have hT2_mt:_g (d - (T - 1) - 1) (1::ₘ{rB}) C2' :=
     _v cons_ne_zero
       (fun x hx => by rw [mem_singleton.mp hx];omega)
       (fun y hy => by rcases mem_cons.mp hy with rfl | hy';omega;exact hC2_ge2 y (mem_of_mem_erase hy'))
       (by simp;omega) (by rw [hC2's];omega)
   exact _an (d1:=T - 1) (w1:=w - 2) (v1:=v - 1) (w2:=2) (v2:=1) hd_eq
     hB_sp.symm hCtot hB1_pos
     (fun y hy => by rcases mem_cons.mp hy with rfl | hy';omega;exact hC1_pos y (mem_of_mem_erase hy'))
     (by omega) (by simp only [card_singleton];omega) hf1 hf2
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hC1's];omega) (by omega) (by omega)
     (_aU (by omega) (by omega) (by rw [hC2'c];simp only [card_singleton];omega) hT2_mt)
 · set Δ := v - c0;set C1':=v::ₘC1.erase c0;set C2':=c0::ₘC2.erase v;have hC2_sum_ge:v≤ C2.sum:=le_sum_of_mem hm0
   have hCtot:C1'+C2'=C_res+Cp:=by
     have h1:C1'+C2'=(c0::ₘC1.erase c0)+(v::ₘC2.erase v):=by
       simp only [C1',C2',← singleton_add];abel
     rw [h1,cons_erase hc0_mem,cons_erase hm0,hCp_sp];simp only [C2];abel
   have hC1's:C1'.sum=C1.sum + Δ := by have:=sum_erase hc0_mem;simp only [C1',sum_cons,Δ];omega
   have hC2's:C2'.sum=C2.sum - Δ := by have:=sum_erase hm0;simp only [C2',sum_cons,Δ];omega
   have hC1'c:C1'.card=f1 - 2 - k:=by have:=card_erase_add_one hc0_mem;simp only [C1',card_cons];omega
   have hC2'c:C2'.card=f2 - 2:=by have:=card_erase_add_one hm0;simp only [C2',card_cons];omega
   have hm1_in:v - 1 ∈ C2.erase v:=(mem_erase_of_ne (by omega)).mpr hm1
   have hT2_mt:_g (d - T - 1) {rB} (Δ ::ₘ C2'):=by
     apply _l _ rfl (singleton_ne_zero _) cons_ne_zero
       (fun x hx => by rw [mem_singleton.mp hx];omega)
       (fun y hy => by rcases mem_cons.mp hy with rfl | hy1;omega
                       rcases mem_cons.mp hy1 with rfl | hy2;omega
                       have:=hC2_ge2 y (mem_of_mem_erase hy2);omega)
       (by simp only [sum_singleton];omega) (by rw [sum_cons,hC2's];omega)
     set g:=({rB}+(Δ ::ₘ C2')).gcd;have hgΔ : g ∣ Δ := gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)));have hgc0:g ∣ c0:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))));have hgm1:g ∣ (v - 1):=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_of_mem hm1_in))))
     have hgv:g ∣ v:=by have:=Nat.dvd_add hgΔ hgc0;rwa [show Δ + c0=v by omega] at this
     have hg1:g ∣ 1:=by have:=Nat.dvd_sub hgv hgm1;rwa [show v - (v - 1)=1 by omega] at this
     have hgle:g≤ 1:=Nat.le_of_dvd one_pos hg1
     rw [card_singleton,card_cons,hC2'c,show 1+(f2 - 2+1) - 1=f2 - 1 by omega]
     have hf2_le:f2 - 1≤ d - T - 1:=by omega
     nlinarith only [hgle,hf2_le]
   exact _an (d1:=T) (w1:=w - 1) (v1:=c0 - 1) (w2:=1) (v2 := Δ + 1) hd_eq
     hB_sp.symm hCtot hB1_pos
     (fun y hy => by rcases mem_cons.mp hy with rfl | hy';omega;exact hC1_pos y (mem_of_mem_erase hy'))
     (by omega) (by simp only [card_singleton];omega) hf1 hf2
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hC1's];omega) (by omega) (by omega)
     (_ah (by omega) (by omega) (by rw [hC2'c];simp only [card_singleton];omega)
       (by simpa [show Δ + 1 - 1 = Δ by omega] using hT2_mt))

private lemma _aI {d2 w2 v2 r1 r2 f2m : ℕ}
   {B_res C_res Bp Cp B2_rem C2_rem:Multiset ℕ}
   (hne:w2≠ v2) (hmin1:min w2 v2=1)
   (hBres_ge2 : ∀ x ∈ B_res,2≤ x) (hCres_ge2 : ∀ y ∈ C_res,2≤ y)
   (hBp_ge2 : ∀ x ∈ Bp,2≤ x) (hCp_ge2 : ∀ y ∈ Cp,2≤ y)
   (hr1:r1 ∈ B_res+C_res) (hr2:r2 ∈ B_res+C_res)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B_res+Bp+(C_res+Cp))
   (hB2le:B2_rem≤ Bp) (hC2le:C2_rem≤ Cp)
   (hbsum:w2+(B_res+B2_rem).sum=d2) (hcsum:v2+(C_res+C2_rem).sum=d2)
   (hcard:(B_res+B2_rem).card+(C_res+C2_rem).card=f2m) :
   ((Int.natAbs ((w2 : ℤ) - (v2 : ℤ)))::ₘ((B_res+B2_rem)+(C_res+C2_rem))).gcd * f2m≤ d2 - 1:=by
 rw [← hcard,← hmin1]
 exact _aA (d:=d2) (w:=w2) (v:=v2) (r1:=r1) (r2:=r2)
   (br:=B_res+B2_rem) (cr:=C_res+C2_rem) hne
   (by rcases mem_add.mp hr1 with h | h
       exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl h)))
       exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl h))))
   (by rcases mem_add.mp hr2 with h | h
       exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl h)))
       exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl h))))
   (fun x hx => by
     rcases mem_add.mp hx with hb | hc
     · rcases mem_add.mp hb with hr | hm;exact hBres_ge2 x hr;exact hBp_ge2 x (mem_of_le hB2le hm)
     · rcases mem_add.mp hc with hr | hm;exact hCres_ge2 x hr;exact hCp_ge2 x (mem_of_le hC2le hm))
   hbsum hcsum
   (fun g hg2 h1 h2 hmem => hnodiv g hg2 h1 h2 (by
     rcases mem_add.mp hmem with hb | hc
     · exact mem_add.mpr (Or.inl (by
         rcases mem_add.mp hb with hr | hm;exact mem_add.mpr (Or.inl hr)
         exact mem_add.mpr (Or.inr (mem_of_le hB2le hm))))
     · exact mem_add.mpr (Or.inr (by
         rcases mem_add.mp hc with hr | hm;exact mem_add.mpr (Or.inl hr)
         exact mem_add.mpr (Or.inr (mem_of_le hC2le hm))))))

private lemma _aS {d f1 f2 w r1 r2 k : ℕ}
   {B_res C_res Bp Cp B1 B2_rem C2_rem:Multiset ℕ} {v2 : ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2)
   (hBres_ge2 : ∀ x ∈ B_res,2≤ x) (hCres_ge2 : ∀ y ∈ C_res,2≤ y)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y)
   (hB_sum:1+w+B_res.sum+Bp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hr1:r1 ∈ B_res+C_res) (hr2:r2 ∈ B_res+C_res)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B_res+Bp+(C_res+Cp))
   (hk_le_B:k≤ Bp.card) (hk_f:k≤ f1 - 2) (hkc_le_C:f1 - 2 - k≤ Cp.card)
   (hBsp:Bp=B1+B2_rem) (hB1c:B1.card=k)
   (hC2le:C2_rem≤ Cp) (hv2:2≤ v2)
   (hC2s:v2+C_res.sum+C2_rem.sum=d - (w+B1.sum)) (hC2c:C2_rem.card=Cp.card - (f1 - 2 - k)) :
   ((B_res+B2_rem)+((v2 - 1)::ₘ(C_res+C2_rem))).gcd * (f2 - 1)≤ d - (w+B1.sum) - 1:=by
 have hB2le:B2_rem≤ Bp:=hBsp ▸ le_add_left _ _
 have hB2c:B2_rem.card=Bp.card - k:=by
   have:=congrArg Multiset.card hBsp;simp only [card_add,hB1c] at this;omega
 have hB2s:B2_rem.sum+B1.sum=Bp.sum:=by
   have:=congrArg Multiset.sum hBsp;simp only [sum_add] at this;omega
 have hcomm:(B_res+B2_rem)+((v2 - 1)::ₘ(C_res+C2_rem)) =
     (Int.natAbs ((1 : ℤ) - (v2 : ℤ)))::ₘ((B_res+B2_rem)+(C_res+C2_rem)):=by
   rw [show Int.natAbs ((1 : ℤ) - (v2 : ℤ))=v2 - 1 by omega];simp only [← singleton_add];abel
 rw [hcomm]
 exact _aI (w2:=1) (v2:=v2) (by omega) (Nat.min_eq_left (by omega))
   hBres_ge2 hCres_ge2 (fun x hx => (hBp_bd x hx).1) hCp_bd hr1 hr2 hnodiv hB2le hC2le
   (by simp only [sum_add];clear * - hB_sum hB2s;omega)
   (by simp only [sum_add];clear * - hC2s;omega)
   (by simp only [card_add,hB2c,hC2c];clear * - hBC hk_le_B hk_f hkc_le_C hf1 hf2;omega)

private lemma _aR {d f1 f2 v r1 r2 k : ℕ}
   {B_res C_res Bp Cp C1 C2_rem B2_rem:Multiset ℕ} {w2 : ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hv3:3≤ v)
   (hBres_ge2 : ∀ x ∈ B_res,2≤ x) (hCres_ge2 : ∀ y ∈ C_res,2≤ y)
   (hBp_bd : ∀ x ∈ Bp,2≤ x) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hr1:r1 ∈ B_res+C_res) (hr2:r2 ∈ B_res+C_res)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B_res+Bp+(C_res+Cp))
   (hk_le_B:k≤ Bp.card) (hk_f:k≤ f1 - 2) (hkc_le_C:f1 - 2 - k≤ Cp.card)
   (hCsp:Cp=C1+C2_rem) (hC1c:C1.card=f1 - 2 - k)
   (hB2le:B2_rem≤ Bp) (hw2:2≤ w2)
   (hB2s:w2+B_res.sum+B2_rem.sum=d - ((v - 1)+C1.sum)) (hB2c:B2_rem.card=Bp.card - k) :
   (((w2 - 1)::ₘ(B_res+B2_rem))+(C_res+C2_rem)).gcd * (f2 - 1)≤ d - ((v - 1)+C1.sum) - 1:=by
 have hC2le:C2_rem≤ Cp:=hCsp ▸ le_add_left _ _
 have hC2c:C2_rem.card=Cp.card - (f1 - 2 - k):=by
   have:=congrArg Multiset.card hCsp;simp only [card_add,hC1c] at this;omega
 have hC2s:C2_rem.sum+C1.sum=Cp.sum:=by
   have:=congrArg Multiset.sum hCsp;simp only [sum_add] at this;omega
 have hcomm:((w2 - 1)::ₘ(B_res+B2_rem))+(C_res+C2_rem) =
     (Int.natAbs ((w2 : ℤ) - (1 : ℤ)))::ₘ((B_res+B2_rem)+(C_res+C2_rem)):=by
   rw [show Int.natAbs ((w2 : ℤ) - (1 : ℤ))=w2 - 1 by omega];simp only [← singleton_add];abel
 rw [hcomm]
 exact _aI (w2:=w2) (v2:=1) (by omega) (Nat.min_eq_right (by omega))
   hBres_ge2 hCres_ge2 hBp_bd (fun y hy => (hCp_bd y hy).1) hr1 hr2 hnodiv hB2le hC2le
   (by simp only [sum_add];clear * - hB2s;omega)
   (by simp only [sum_add];clear * - hC_sum hC2s hv3;omega)
   (by simp only [card_add,hB2c,hC2c];clear * - hBC hk_le_B hk_f hkc_le_C hf1 hf2;omega)

private lemma _bE {r1 r2 : ℕ} {B2 C2:Multiset ℕ}
   (hB2_ge2 : ∀ x ∈ B2,2≤ x) (hsum:B2.sum=C2.sum)
   (hr1:r1 ∈ B2+C2) (hr2:r2 ∈ B2+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B2+C2) :
   ¬ (B2.card=1∧C2.card=1):=by
 rintro ⟨hb1,hc1⟩
 rcases card_eq_one.mp hb1 with ⟨x0,hx0⟩;rcases card_eq_one.mp hc1 with ⟨y0,hy0⟩
 have hxy:x0=y0:=by
   have h1:=congrArg Multiset.sum hx0;have h2:=congrArg Multiset.sum hy0;simp only [sum_singleton] at h1 h2;omega
 subst y0;have hx0_2:2≤ x0:=hB2_ge2 x0 (hx0 ▸ mem_singleton_self _)
 have hmem_eq : ∀ z ∈ B2+C2,z=x0:=fun z hz => by
   rw [hx0,hy0] at hz;rcases mem_add.mp hz with h | h <;> exact mem_singleton.mp h
 exact hnodiv x0 hx0_2 (by rw [hmem_eq r1 hr1]) (by rw [hmem_eq r2 hr2])
   (mem_add.mpr (Or.inl (hx0 ▸ mem_singleton_self _)))

private lemma _ae {r1 r2 z y0 : ℕ} {M:Multiset ℕ}
   (hz2:2≤ z) (hM_ne:M≠ 0) (hsum:M.sum=y0)
   (hr1:r1 ∈ M+{y0}) (hr2:r2 ∈ M+{y0})
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ M+{y0}) :
   ¬ (∀ b ∈ M,b=z):=fun hall => by
 have hzdvd_M : ∀ b ∈ M,z ∣ b:=fun b hb => by rw [hall b hb]
 have hzdvd_y:z ∣ y0:=hsum ▸ dvd_sum hzdvd_M
 have hzall : ∀ x ∈ M+{y0},z ∣ x:=fun x hx => by
   rcases mem_add.mp hx with hm | hy;exact hzdvd_M x hm;rwa [mem_singleton.mp hy]
 rcases exists_mem_of_ne_zero hM_ne with ⟨b0,hb0⟩;exact hnodiv z hz2 (hzall r1 hr1) (hzall r2 hr2) (mem_add.mpr (Or.inl (hall b0 hb0 ▸ hb0)))

private lemma _b6 {r1 r2 y0 : ℕ} {M:Multiset ℕ}
   (hM_card:2≤ M.card) (hM_ge2 : ∀ x ∈ M,2≤ x) (hM_sum:M.sum=y0) (hy0_le:y0≤ 4)
   (hr1:r1 ∈ M+{y0}) (hr2:r2 ∈ M+{y0})
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ M+{y0}):False:=by
 have h2M:=_b hM_ge2
 have hM_all2 : ∀ x ∈ M,x=2:=fun x hx => by
   have hce:=sum_erase hx;have h2e:=_b (s:=M.erase x) (m:=2) (fun a ha => hM_ge2 a (mem_of_mem_erase ha));have hcarde:=card_erase_add_one hx;have hx2:=hM_ge2 x hx;omega
 exact _ae le_rfl (card_pos.mp (by omega)) hM_sum hr1 hr2 hnodiv hM_all2

private lemma _bw {r1 r2 : ℕ} {B_res C_res Bp Cp B1 B2_rem C1 C2_rem:Multiset ℕ}
   (hBsp:Bp=B1+B2_rem) (hCsp:Cp=C1+C2_rem)
   (hr1:r1 ∈ B_res+C_res) (hr2:r2 ∈ B_res+C_res)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B_res+Bp+(C_res+Cp)) :
   r1 ∈ (B_res+B2_rem)+(C_res+C2_rem)∧r2 ∈ (B_res+B2_rem)+(C_res+C2_rem) ∧
   (∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ (B_res+B2_rem)+(C_res+C2_rem)):=by
 have hmem : ∀ z ∈ B_res+C_res,z ∈ (B_res+B2_rem)+(C_res+C2_rem):=fun z hz => by
   rcases mem_add.mp hz with h | h;exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl h)));exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl h)))
 refine ⟨hmem r1 hr1,hmem r2 hr2,fun g hg2 h1 h2 hm => hnodiv g hg2 h1 h2 (by
   rcases mem_add.mp hm with hb | hc
   · exact mem_add.mpr (Or.inl (by
       rcases mem_add.mp hb with hr | h;exact mem_add.mpr (Or.inl hr)
       exact mem_add.mpr (Or.inr (hBsp ▸ mem_add.mpr (Or.inr h)))))
   · exact mem_add.mpr (Or.inr (by
       rcases mem_add.mp hc with hr | h;exact mem_add.mpr (Or.inl hr)
       exact mem_add.mpr (Or.inr (hCsp ▸ mem_add.mpr (Or.inr h))))))⟩

private lemma _al {d f1 f2 s w v k t : ℕ}
   {B_res C_res Bp Cp B1 B2_rem C1 C2_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hBsp:Bp=B1+B2_rem) (hCsp:Cp=C1+C2_rem)
   (hB1c:B1.card=k) (hC1c:C1.card=f1 - 2 - k) (hk_f:k≤ f1 - 2)
   (hT_eq:w+B1.sum=(v - 1)+C1.sum) (hT_hi:(w+B1.sum)+f2+1≤ d)
   (ht1:1≤ t) (htw:t≤ w - 2) (htv:t≤ v - 2) (h2t:2 * t+5≤ w+v)
   (hE:_h (d - (w+B1.sum) - 1+t+1)
     ((t+1)::ₘ(B_res+B2_rem)) ((t+1)::ₘ(C_res+C2_rem)) (t+1) (t+1)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 have h2b:=_b (s:=B1) (m:=2) (fun x hx => (hBp_bd x (hBsp ▸ mem_add.mpr (Or.inl hx))).1);have h2c:=_b (s:=C1) (m:=2) (fun y hy => (hCp_bd y (hCsp ▸ mem_add.mpr (Or.inl hy))).1)
 exact _aL (d1:=w+B1.sum - t) (w1:=w - (t+1)) (v1:=v - (t+1))
   (w2:=t+1) (v2:=t+1) hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBsp hCsp hB1c hC1c hk_f
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (_U (by omega) hE)

private lemma _aW {d f1 f2 s w v r1 r2 k : ℕ}
   {B_res C_res Bp Cp:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hwv:w≤ v) (hwv7:7≤ w+v)
   (hBres_card:B_res.card≤ 2) (hBres_nodup:B_res.Nodup)
   (hBres_bd : ∀ x ∈ B_res,2≤ x∧x≤ w) (hCres_bd : ∀ y ∈ C_res,2≤ y∧y≤ v)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+B_res.sum+Bp.sum=d) (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hr1:r1 ∈ B_res+C_res) (hr2:r2 ∈ B_res+C_res)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B_res+Bp+(C_res+Cp))
   (hk_le_B:k≤ Bp.card) (hk_f:k≤ f1 - 2) (hkc_le_C:f1 - 2 - k≤ Cp.card)
   (heq:w+_a (Bp.sort (· ≤ ·)) k=(v - 1)+_a (Cp.sort (· ≤ ·)) (f1 - 2 - k))
   (hT_le_d:(w+_a (Bp.sort (· ≤ ·)) k)+f2+1≤ d) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp.sort (· ≤ ·)
 set Lc:=Cp.sort (· ≤ ·)
 set kc:=f1 - 2 - k with hkc_def;set T:=w+_a Lb k with hT_def
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp (· ≤ ·)
 have hLb_len:Lb.length=Bp.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp.card:=length_sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp:=sort_eq Bp (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hBres_ge2 : ∀ x ∈ B_res,2≤ x:=fun x hx => (hBres_bd x hx).1;have hCres_ge2 : ∀ y ∈ C_res,2≤ y:=fun y hy => (hCres_bd y hy).1
 have hT_ge_f1:f1+1≤ T:=by
   have h2b:=_f (L:=Lb) (k:=k) (fun x hx => (hLb_bd x hx).1) (by omega)
   have h2c:=_f (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by omega)
   omega
 by_cases hstep_b:_e Lb k < _a Lb k
 · have hgap_b:_bX (w - 2) Lb:=fun i hi => by
     have h1:=hLb_bd (Lb[i]'(by omega)) (getElem_mem (by omega))
     have h2:=hLb_bd (Lb[i+1]'hi) (getElem_mem hi);omega
   set L_lo:=max (f1 - w) (1+_e Lc kc - w);set R_hi:=_a Lb k - 1
   have hstep_ok:L_lo≤ _e Lb k∨_a Lb k≤ R_hi∨w - 2≤ R_hi - L_lo+1:=by
     by_cases hle:L_lo≤ _e Lb k
     · exact Or.inl hle
     · right;right
       have h2b:=_M (L:=Lb) (k:=k) (fun x hx => (hLb_bd x hx).1) (by omega)
       have h2c:=_f (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by omega)
       have hmc:=_i hsort_c (k:=kc) (by omega)
       omega
   rcases _ak hsort_b hgap_b (by omega:k≤ Lb.length)
     (by have:=_i hsort_c (k:=kc) (by omega);omega)
     (by omega) (by have:=_i hsort_c (k:=kc) (by omega);omega) hstep_ok with
     ⟨B1',B2'_rem,hBsp',hB1'c,hB1'lo,hB1'hi⟩
   rw [hLb_coe] at hBsp'
   have hB2'_ne:B_res+B2'_rem≠ 0:=by
     intro h0;have:=congrArg Multiset.sum h0;simp only [sum_add,sum_zero] at this;have hBs:=congrArg Multiset.sum hBsp';simp only [sum_add] at hBs;omega
   exact _P hf1 hf2 hd_eq hw3 hv3 hBres_ge2 hCres_ge2 hBp_bd hCp_bd
     hB_sum hC_sum hBC hBsp' hB1'c hk_f hkc_le_C hB2'_ne
     (by omega) (by change 1+_e Lc kc≤ w+B1'.sum;omega) (by omega)
     (by change w+B1'.sum < (v - 1)+_a Lc kc;omega)
     (fun C2_rem v2 hC2le hv2 hC2s hC2c =>
       _aS hf1 hf2 hBres_ge2 hCres_ge2 hBp_bd (fun y hy => (hCp_bd y hy).1)
         hB_sum hBC hr1 hr2 hnodiv hk_le_B hk_f hkc_le_C hBsp' hB1'c hC2le hv2 hC2s hC2c)
 · have hmin_eq_max:_e Lb k=_a Lb k :=
     le_antisymm (_i hsort_b (by omega)) (le_of_not_gt hstep_b)
   rcases _n Bp k hk_le_B with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,hB2_eq_take⟩;rcases _n Cp kc hkc_le_C with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,_⟩;change B1.sum=_a Lb k at hB1s;change C1.sum=_a Lc kc at hC1s;set B2:=B_res+B2_rem;set C2:=C_res+C2_rem
   have hB2_sum:B2.sum=d - T - 1:=by
     have h1:=congrArg Multiset.sum hBsp;simp only [sum_add] at h1;simp only [B2,sum_add];omega
   have hC2_sum:C2.sum=d - T - 1:=by
     have h2:=congrArg Multiset.sum hCsp;simp only [sum_add] at h2;simp only [C2,sum_add];omega
   have hB2_card_add:B2.card+C2.card=f2 - 1:=by
     have h1:=congrArg Multiset.card hBsp;simp only [card_add,hB1c] at h1;have h2:=congrArg Multiset.card hCsp;simp only [card_add,hC1c] at h2;simp only [B2,C2,card_add];omega
   have hB2_ne:B2≠ 0:=by intro h0;have:=congrArg Multiset.sum h0;simp only [sum_zero] at this;omega
   have hC2_ne:C2≠ 0:=by intro h0;have:=congrArg Multiset.sum h0;simp only [sum_zero] at this;omega
   have hB2_c1:1≤ B2.card:=card_pos.mpr hB2_ne;have hC2_c1:1≤ C2.card:=card_pos.mpr hC2_ne
   have hB2_bd : ∀ x ∈ B2,2≤ x∧x≤ w:=fun x hx => by
     rcases mem_add.mp hx with hr | hb;exact hBres_bd x hr;exact hBp_bd x (hBsp ▸ mem_add.mpr (Or.inr hb))
   have hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v:=fun y hy => by
     rcases mem_add.mp hy with hr | hc;exact hCres_bd y hr;exact hCp_bd y (hCsp ▸ mem_add.mpr (Or.inr hc))
   obtain ⟨hr1_in,hr2_in,hnodiv_2⟩:=_bw hBsp hCsp hr1 hr2 hnodiv;have hnot_both1:=_bE (fun x hx => (hB2_bd x hx).1) (hB2_sum.trans hC2_sum.symm) hr1_in hr2_in hnodiv_2
   have hfinish_tt : ∀ (t : ℕ),1≤ t→ t≤ w - 2→ t≤ v - 2→ 2 * t+5≤ w+v →
       _h (d - T - 1+t+1) ((t+1)::ₘB2) ((t+1)::ₘC2) (t+1) (t+1)→ _ :=
     fun t ht1 htw htv h2t hE => _al hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBsp hCsp hB1c hC1c hk_f
       (by rw [hB1s,hC1s];exact heq) (by rw [hB1s];exact hT_le_d) ht1 htw htv h2t (by rw [hB1s];exact hE)
   set t_max:=if w=v then w - 3 else w - 2
   have htmax_bd:t_max≤ w - 2∧2 * t_max+5≤ w+v:=by
     by_cases h:w=v <;> simp only [t_max,h,↓reduceIte] <;> omega
   have hmt:_g (d - T - 1) B2 C2 :=
     _S hB2_ne hC2_ne hr1_in hr2_in
       (fun x hx => by rcases mem_add.mp hx with hb | hc;exact (hB2_bd x hb).1;exact (hC2_bd x hc).1)
       hB2_sum hC2_sum hnodiv_2
   by_cases hB2_is1:B2.card=1
   · have hC2_ge2:2≤ C2.card:=by omega
     rcases card_eq_one.mp hB2_is1 with ⟨b_only,hb_only⟩;have hb_le_w:b_only≤ w:=(hB2_bd b_only (hb_only ▸ mem_singleton_self _)).2
     have hC2_s_le:C2.sum≤ w:=by have:=congrArg Multiset.sum hb_only;simp only [sum_singleton] at this;omega
     have hex_c : ∃ c ∈ C2,c≤ t_max:=by
       by_contra hno;push Not at hno
       have hge:=_b (s:=C2) (m:=t_max+1) (fun c hc => hno c hc)
       by_cases heq_wv:w=v
       · simp only [t_max,heq_wv,↓reduceIte] at hge hno
         by_cases hw4:w=4
         · subst hw4
           have hcomm:C2+{b_only}=B2+C2:=by rw [hb_only,add_comm]
           exact _b6 hC2_ge2 (fun y hy => (hC2_bd y hy).1)
             (by have:=congrArg Multiset.sum hb_only;simp only [sum_singleton] at this;omega)
             hb_le_w (hcomm ▸ hr1_in) (hcomm ▸ hr2_in) (fun g hg2 h1 h2 hm => hnodiv_2 g hg2 h1 h2 (hcomm ▸ hm))
         · have hge':C2.card * (w - 2)≤ C2.sum:=by rwa [show v - 3+1=w - 2 by omega] at hge
           have h2:2 * (w - 2)≤ C2.card * (w - 2):=Nat.mul_le_mul_right _ hC2_ge2;omega
       · simp only [t_max,heq_wv,↓reduceIte] at hge
         have hge':C2.card * (w - 1)≤ C2.sum:=by rwa [show w - 2+1=w - 1 by omega] at hge
         have h2:2 * (w - 1)≤ C2.card * (w - 1):=Nat.mul_le_mul_right _ hC2_ge2;omega
     rcases hex_c with ⟨c,hc_mem,hc_le⟩
     exact hfinish_tt c (by have:=(hC2_bd c hc_mem).1;omega) (by omega) (by omega) (by omega)
       (_G (by have:=(hC2_bd c hc_mem).1;omega) (by omega) hc_mem hmt)
   · by_cases hC2_is1:C2.card=1
     · by_cases hex_b : ∃ b ∈ B2,b≤ t_max
       · rcases hex_b with ⟨b,hb_mem,hb_le⟩
         exact hfinish_tt b (by have:=(hB2_bd b hb_mem).1;omega) (by omega) (by omega) (by omega)
           (_I (by have:=(hB2_bd b hb_mem).1;omega) (by omega) hb_mem hmt)
       · push Not at hex_b;rcases card_eq_one.mp hC2_is1 with ⟨rC_only,hrC_only⟩;have hrC_le:rC_only≤ v:=(hC2_bd rC_only (hrC_only ▸ mem_singleton_self _)).2
         have hB2_s_eq:B2.sum=rC_only:=by have:=congrArg Multiset.sum hrC_only;simp only [sum_singleton] at this;omega
         have hB2C:B2+{rC_only}=B2+C2:=by rw [hrC_only]
         have hw_lt_v:w < v:=by
           by_contra hge
           have hwv_eq:w=v:=by omega
           simp only [t_max,hwv_eq,↓reduceIte] at hex_b
           have hge_s:=_b (s:=B2) (m:=w - 2) (fun b hb => by have:=hex_b b hb;omega)
           have hB2_ge2:2≤ B2.card:=by omega
           have h2:2 * (w - 2)≤ B2.card * (w - 2):=Nat.mul_le_mul_right _ hB2_ge2
           have hw4:w=4:=by omega
           exact _b6 hB2_ge2 (fun x hx => (hB2_bd x hx).1) hB2_s_eq (by omega)
             (hB2C ▸ hr1_in) (hB2C ▸ hr2_in) (fun g hg2 h1 h2 hm => hnodiv_2 g hg2 h1 h2 (hB2C ▸ hm))
         have hwv_ne:w≠ v:=ne_of_lt hw_lt_v;simp only [t_max,hwv_ne,↓reduceIte] at hex_b
         have hB2_in : ∀ b ∈ B2,b=w - 1∨b=w:=fun b hb => by have:=hex_b b hb;have:=(hB2_bd b hb).2;omega
         have hnc : ∀ z,2≤ z→ ¬ (∀ b ∈ B2,b=z):=fun z hz2 =>
           _ae hz2 hB2_ne hB2_s_eq (hB2C ▸ hr1_in) (hB2C ▸ hr2_in)
             (fun g hg2 h1 h2 hm => hnodiv_2 g hg2 h1 h2 (hB2C ▸ hm))
         have hm1:w - 1 ∈ B2:=by by_contra hno;exact hnc w (by omega) (fun b hb => (hB2_in b hb).resolve_left (fun h => hno (h ▸ hb)))
         have hm0:w ∈ B2:=by by_contra hno;exact hnc (w - 1) (by omega) (fun b hb => (hB2_in b hb).resolve_right (fun h => hno (h ▸ hb)))
         have hk1:1≤ k:=by
           by_contra hk0;have hk0':k=0:=by omega
           have h2c:=_f (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by omega)
           have hmax0:_a Lb 0=0:=by simp [_a]
           rw [hT_def,hk0',hmax0] at heq;omega
         have hCtot_sp:C_res+Cp=C1+{rC_only}:=by
           rw [hCsp,show C_res+(C1+C2_rem)=C1+C2 by simp only [C2];abel,hrC_only]
         exact _az hf1 hf2 hd_eq hw3 hw_lt_v hBres_ge2 hBp_bd hCp_bd
           hB_sum hC_sum hBC hBsp hB1c hk1 hk_f hCtot_sp hC1c
           (fun y hy => by have:=(hCp_bd y (hCsp ▸ mem_add.mpr (Or.inl hy))).1;omega)
           (by rw [hB1s,hC1s,← hT_def];exact heq) (by rw [hB1s,← hT_def];exact hT_ge_f1)
           (by rw [hB1s,← hT_def];exact hT_le_d) hm1 hm0
     · have hBrem_const:B2_rem=0 ∨ ∃ b0 A,1≤ A∧2≤ b0∧b0≤ w∧B2_rem=Multiset.replicate A b0:=by
         by_cases h0:B2_rem=0
         · exact Or.inl h0
         · right
           have hk_lt:k < Lb.length:=by
             have:=congrArg Multiset.card hBsp;simp only [card_add,hB1c] at this;have hpos:=card_pos.mpr h0;omega
           have hk1:1≤ k:=by
             by_contra hk0;have hk0':k=0:=by omega
             have h2c:=_f (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by omega)
             have hmax0:_a Lb 0=0:=by simp [_a]
             rw [hT_def,hk0',hmax0] at heq;omega
           have hconst:=_ad hsort_b hk1 hk_lt hmin_eq_max
           set b0:=Lb[0]'(by omega)
           have hb0_bd:=hLb_bd b0 (getElem_mem (by omega))
           refine ⟨b0,B2_rem.card,card_pos.mpr h0,hb0_bd.1,hb0_bd.2,
             eq_replicate.mpr ⟨rfl,fun x hx => ?_⟩⟩
           rw [hB2_eq_take] at hx;exact hconst x (List.mem_of_mem_take (mem_coe.mp hx))
       rcases _b7 hw3 hwv hwv7 hBres_card hBres_nodup hBres_bd hBrem_const
         (by change 2≤ B2.card;omega) (by omega) hC2_bd (by change C2.sum=B2.sum;omega) hr1_in hr2_in hnodiv_2 with
         ⟨t,ht1,htw,h2t,hE⟩
       exact hfinish_tt t ht1 htw (by omega) h2t (_U (by change B2.sum+t+1=d - T - 1+t+1;omega) hE)

private lemma _aV {d f1 f2 s w v r1 r2 k : ℕ}
   {B_res C_res Bp Cp:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hvw:v < w) (hwv7:7≤ w+v)
   (hCres_card:C_res.card≤ 2) (hCres_nodup:C_res.Nodup)
   (hBres_bd : ∀ x ∈ B_res,2≤ x∧x≤ w) (hCres_bd : ∀ y ∈ C_res,2≤ y∧y≤ v)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+B_res.sum+Bp.sum=d) (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hr1:r1 ∈ B_res+C_res) (hr2:r2 ∈ B_res+C_res)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B_res+Bp+(C_res+Cp))
   (hk_le_B:k≤ Bp.card) (hk_f:k≤ f1 - 2) (hkc_le_C:f1 - 2 - k≤ Cp.card)
   (heq:w+_a (Bp.sort (· ≤ ·)) k=(v - 1)+_a (Cp.sort (· ≤ ·)) (f1 - 2 - k))
   (hT_le_d:(w+_a (Bp.sort (· ≤ ·)) k)+f2+1≤ d) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp.sort (· ≤ ·)
 set Lc:=Cp.sort (· ≤ ·)
 set kc:=f1 - 2 - k with hkc_def;set T:=w+_a Lb k with hT_def;have hvw_le:v≤ w:=le_of_lt hvw
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp (· ≤ ·)
 have hLb_len:Lb.length=Bp.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp.card:=length_sort (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp:=sort_eq Cp (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hBres_ge2 : ∀ x ∈ B_res,2≤ x:=fun x hx => (hBres_bd x hx).1;have hCres_ge2 : ∀ y ∈ C_res,2≤ y:=fun y hy => (hCres_bd y hy).1
 have hT_ge_f1:f1+1≤ T:=by
   have h2b:=_f (L:=Lb) (k:=k) (fun x hx => (hLb_bd x hx).1) (by omega)
   have h2c:=_f (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by omega)
   omega
 by_cases hstep_c:_e Lc kc < _a Lc kc
 · have hgap_c:_bX (v - 2) Lc:=fun i hi => by
     have h1:=hLc_bd (Lc[i]'(by omega)) (getElem_mem (by omega))
     have h2:=hLc_bd (Lc[i+1]'hi) (getElem_mem hi);omega
   set L_lo:=max (f1 - (v - 1)) (2+_e Lb k - (v - 1));set R_hi:=_a Lc kc - 1
   have hstep_ok:L_lo≤ _e Lc kc∨_a Lc kc≤ R_hi∨v - 2≤ R_hi - L_lo+1:=by
     by_cases hle:L_lo≤ _e Lc kc
     · exact Or.inl hle
     · right;right
       have h2c:=_M (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by omega)
       have h2b:=_f (L:=Lb) (k:=k) (fun x hx => (hLb_bd x hx).1) (by omega)
       have hmb:=_i hsort_b (k:=k) (by omega)
       omega
   rcases _ak hsort_c hgap_c (by omega:kc≤ Lc.length)
     (by have:=_i hsort_b (k:=k) (by omega);omega)
     (by omega) (by have:=_i hsort_b (k:=k) (by omega);omega) hstep_ok with
     ⟨C1',C2'_rem,hCsp',hC1'c,hC1'lo,hC1'hi⟩
   rw [hLc_coe] at hCsp'
   have hC2'_ne:C_res+C2'_rem≠ 0:=by
     intro h0;have:=congrArg Multiset.sum h0;simp only [sum_add,sum_zero] at this;have hCs:=congrArg Multiset.sum hCsp';simp only [sum_add] at hCs;omega
   exact _a1 hf1 hf2 hd_eq hw3 hv3 hBres_ge2 hCres_ge2 hBp_bd hCp_bd
     hB_sum hC_sum hBC hCsp' hk_le_B hk_f hC1'c hC2'_ne
     (by omega) (by change 2+_e Lb k≤ (v - 1)+C1'.sum;omega) (by omega)
     (by change (v - 1)+C1'.sum < w+_a Lb k;omega)
     (fun B2_rem w2 hB2le hw2 _ hB2s hB2c =>
       _aR hf1 hf2 hv3 hBres_ge2 hCres_ge2 (fun x hx => (hBp_bd x hx).1) hCp_bd
         hC_sum hBC hr1 hr2 hnodiv hk_le_B hk_f hkc_le_C hCsp' hC1'c hB2le hw2 hB2s hB2c)
 · have hmin_eq_max:_e Lc kc=_a Lc kc :=
     le_antisymm (_i hsort_c (by omega)) (le_of_not_gt hstep_c)
   rcases _n Bp k hk_le_B with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,_⟩;rcases _n Cp kc hkc_le_C with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,hC2_eq_take⟩;change B1.sum=_a Lb k at hB1s;change C1.sum=_a Lc kc at hC1s;set B2:=B_res+B2_rem;set C2:=C_res+C2_rem
   have hB2_sum:B2.sum=d - T - 1:=by
     have h1:=congrArg Multiset.sum hBsp;simp only [sum_add] at h1;simp only [B2,sum_add];omega
   have hC2_sum:C2.sum=d - T - 1:=by
     have h2:=congrArg Multiset.sum hCsp;simp only [sum_add] at h2;simp only [C2,sum_add];omega
   have hB2_card_add:B2.card+C2.card=f2 - 1:=by
     have h1:=congrArg Multiset.card hBsp;simp only [card_add,hB1c] at h1;have h2:=congrArg Multiset.card hCsp;simp only [card_add,hC1c] at h2;simp only [B2,C2,card_add];omega
   have hB2_ne:B2≠ 0:=by intro h0;have:=congrArg Multiset.sum h0;simp only [sum_zero] at this;omega
   have hC2_ne:C2≠ 0:=by intro h0;have:=congrArg Multiset.sum h0;simp only [sum_zero] at this;omega
   have hB2_c1:1≤ B2.card:=card_pos.mpr hB2_ne;have hC2_c1:1≤ C2.card:=card_pos.mpr hC2_ne
   have hB2_bd : ∀ x ∈ B2,2≤ x∧x≤ w:=fun x hx => by
     rcases mem_add.mp hx with hr | hb;exact hBres_bd x hr;exact hBp_bd x (hBsp ▸ mem_add.mpr (Or.inr hb))
   have hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v:=fun y hy => by
     rcases mem_add.mp hy with hr | hc;exact hCres_bd y hr;exact hCp_bd y (hCsp ▸ mem_add.mpr (Or.inr hc))
   obtain ⟨hr1_in,hr2_in,hnodiv_2⟩:=_bw hBsp hCsp hr1 hr2 hnodiv;have hnot_both1:=_bE (fun x hx => (hB2_bd x hx).1) (hB2_sum.trans hC2_sum.symm) hr1_in hr2_in hnodiv_2
   have hfinish_tt : ∀ (t : ℕ),1≤ t→ t≤ w - 2→ t≤ v - 2→ 2 * t+5≤ w+v →
       _h (d - T - 1+t+1) ((t+1)::ₘB2) ((t+1)::ₘC2) (t+1) (t+1)→ _ :=
     fun t ht1 htw htv h2t hE => _al hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBsp hCsp hB1c hC1c hk_f
       (by rw [hB1s,hC1s];exact heq) (by rw [hB1s];exact hT_le_d) ht1 htw htv h2t (by rw [hB1s];exact hE)
   have hmt:_g (d - T - 1) B2 C2 :=
     _S hB2_ne hC2_ne hr1_in hr2_in
       (fun x hx => by rcases mem_add.mp hx with hb | hc;exact (hB2_bd x hb).1;exact (hC2_bd x hc).1)
       hB2_sum hC2_sum hnodiv_2
   by_cases hC2_is1:C2.card=1
   · have hB2_ge2:2≤ B2.card:=by omega
     rcases card_eq_one.mp hC2_is1 with ⟨c_only,hc_only⟩;have hc_le_v:c_only≤ v:=(hC2_bd c_only (hc_only ▸ mem_singleton_self _)).2
     have hB2_s_le:B2.sum≤ v:=by have:=congrArg Multiset.sum hc_only;simp only [sum_singleton] at this;omega
     have hex_b : ∃ b ∈ B2,b≤ v - 2:=by
       by_contra hno;push Not at hno
       have hge:=_b (s:=B2) (m:=v - 1) (fun b hb => by have:=hno b hb;omega)
       have h2:2 * (v - 1)≤ B2.card * (v - 1):=Nat.mul_le_mul_right _ hB2_ge2;omega
     rcases hex_b with ⟨b,hb_mem,hb_le⟩
     exact hfinish_tt b (by have:=(hB2_bd b hb_mem).1;omega) (by omega) (by omega) (by omega)
       (_I (by have:=(hB2_bd b hb_mem).1;omega) (by omega) hb_mem hmt)
   · by_cases hB2_is1:B2.card=1
     · by_cases hex_c : ∃ c ∈ C2,c≤ v - 2
       · rcases hex_c with ⟨c,hc_mem,hc_le⟩
         exact hfinish_tt c (by have:=(hC2_bd c hc_mem).1;omega) (by omega) (by omega) (by omega)
           (_G (by have:=(hC2_bd c hc_mem).1;omega) (by omega) hc_mem hmt)
       · push Not at hex_c;rcases card_eq_one.mp hB2_is1 with ⟨rB_only,hrB_only⟩
         have hC2_in : ∀ c ∈ C2,c=v - 1∨c=v:=fun c hc => by have:=hex_c c hc;have:=(hC2_bd c hc).2;omega
         have hcomm:C2+{rB_only}=B2+C2:=by rw [hrB_only,add_comm]
         have hnc : ∀ z,2≤ z→ ¬ (∀ c ∈ C2,c=z):=fun z hz2 =>
           _ae hz2 hC2_ne
             (by have:=congrArg Multiset.sum hrB_only;simp only [sum_singleton] at this;omega)
             (hcomm ▸ hr1_in) (hcomm ▸ hr2_in) (fun g hg2 h1 h2 hm => hnodiv_2 g hg2 h1 h2 (hcomm ▸ hm))
         have hm1:v - 1 ∈ C2:=by by_contra hno;exact hnc v (by omega) (fun c hc => (hC2_in c hc).resolve_left (fun h => hno (h ▸ hc)))
         have hm0:v ∈ C2:=by by_contra hno;exact hnc (v - 1) (by omega) (fun c hc => (hC2_in c hc).resolve_right (fun h => hno (h ▸ hc)))
         have hkc1:1≤ kc:=by
           by_contra hkc0;have hkc0':kc=0:=by omega
           have hmax0:_a Lc 0=0:=by simp [_a]
           rw [hkc0',hmax0] at heq;omega
         have hBtot_sp:B_res+Bp=B1+{rB_only}:=by
           rw [hBsp,show B_res+(B1+B2_rem)=B1+B2 by simp only [B2];abel,hrB_only]
         exact _bU hf1 hf2 hd_eq hv3 hvw hCres_ge2 hBp_bd hCp_bd
           hB_sum hC_sum hBC hBtot_sp hB1c
           (fun x hx => by have:=(hBp_bd x (hBsp ▸ mem_add.mpr (Or.inl hx))).1;omega)
           hCsp hC1c hkc1 hk_f
           (by rw [hB1s,hC1s,← hT_def];exact heq) (by rw [hC1s,← heq];exact hT_ge_f1)
           (by rw [hC1s,← heq];exact hT_le_d) hm1 hm0
     · have hCrem_const:C2_rem=0 ∨ ∃ c0 A,1≤ A∧2≤ c0∧c0≤ v∧C2_rem=Multiset.replicate A c0:=by
         by_cases h0:C2_rem=0
         · exact Or.inl h0
         · right
           have hkc_lt:kc < Lc.length:=by
             have:=congrArg Multiset.card hCsp;simp only [card_add,hC1c] at this;have hpos:=card_pos.mpr h0;omega
           have hkc1:1≤ kc:=by
             by_contra hkc0;have hkc0':kc=0:=by omega
             have hmax0:_a Lc 0=0:=by simp [_a]
             rw [hkc0',hmax0] at heq;omega
           have hconst:=_ad hsort_c hkc1 hkc_lt hmin_eq_max
           set c0:=Lc[0]'(by omega)
           have hc0_bd:=hLc_bd c0 (getElem_mem (by omega))
           refine ⟨c0,C2_rem.card,card_pos.mpr h0,hc0_bd.1,hc0_bd.2,
             eq_replicate.mpr ⟨rfl,fun y hy => ?_⟩⟩
           rw [hC2_eq_take] at hy;exact hconst y (List.mem_of_mem_take (mem_coe.mp hy))
       have hcomm_BC:C2+B2=B2+C2:=add_comm _ _
       rcases _b7 hv3 hvw_le (by omega) hCres_card hCres_nodup hCres_bd hCrem_const
         (by change 2≤ C2.card;omega) (by omega) hB2_bd (by change B2.sum=C2.sum;omega) (hcomm_BC ▸ hr1_in) (hcomm_BC ▸ hr2_in)
         (fun g hg2 h1 h2 hm => hnodiv_2 g hg2 h1 h2 (hcomm_BC ▸ hm)) with
         ⟨t,ht1,htv,h2t,hE⟩
       exact hfinish_tt t ht1 (by omega) htv (by omega) (_U (by change C2.sum+t+1=d - T - 1+t+1;omega) (_aQ hE))

private lemma _p {d f1 f2 s w v r1 r2 k : ℕ}
   {B_res C_res Bp Cp:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hBres_card:B_res.card≤ 2) (hBres_nodup:B_res.Nodup)
   (hCres_card:C_res.card≤ 2) (hCres_nodup:C_res.Nodup)
   (hBres_bd : ∀ x ∈ B_res,2≤ x∧x≤ w) (hCres_bd : ∀ y ∈ C_res,2≤ y∧y≤ v)
   (hres_sum:2 * (B_res.card+C_res.card)+1≤ B_res.sum+C_res.sum)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+w+B_res.sum+Bp.sum=d) (hC_sum:v+C_res.sum+Cp.sum=d)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hr1:r1 ∈ B_res+C_res) (hr2:r2 ∈ B_res+C_res)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ B_res+Bp+(C_res+Cp))
   (hk_le_B:k≤ Bp.card) (hk_f:k≤ f1 - 2) (hkc_le_C:f1 - 2 - k≤ Cp.card)
   (hov:max (max (2+_e (Bp.sort (· ≤ ·)) k) (1+_e (Cp.sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
     min (min (w+_a (Bp.sort (· ≤ ·)) k) ((v - 1)+_a (Cp.sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(B_res+Bp) ∧
     fullCycleType z=v::ₘ(C_res+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp.sort (· ≤ ·)
 set Lc:=Cp.sort (· ≤ ·)
 set kc:=f1 - 2 - k with hkc_def
 have hLb_len:Lb.length=Bp.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp.card:=length_sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=Bp:=sort_eq Bp (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=Cp:=sort_eq Cp (· ≤ ·)
 have hBres_ge2 : ∀ x ∈ B_res,2≤ x:=fun x hx => (hBres_bd x hx).1;have hCres_ge2 : ∀ y ∈ C_res,2≤ y:=fun y hy => (hCres_bd y hy).1
 have hmin_le:min (w+_a Lb k) ((v - 1)+_a Lc kc)+f2+1≤ d:=by
   have hcomp_b:=_d Lb (k:=Lb.length - k) (by omega)
   rw [show Lb.length - (Lb.length - k)=k by omega] at hcomp_b
   have hcomp_c:=_d Lc (k:=Lc.length - kc) (by omega)
   rw [show Lc.length - (Lc.length - kc)=kc by omega] at hcomp_c
   have h2b:=_M (L:=Lb) (k:=Lb.length - k)
     (fun x hx => (hBp_bd x ((mem_sort (· ≤ ·)).mp hx)).1) (by omega)
   have h2c:=_M (L:=Lc) (k:=Lc.length - kc)
     (fun y hy => (hCp_bd y ((mem_sort (· ≤ ·)).mp hy)).1) (by omega)
   have hLb_s:Lb.sum=Bp.sum:=by rw [← sum_coe,hLb_coe]
   have hLc_s:Lc.sum=Cp.sum:=by rw [← sum_coe,hLc_coe]
   clear * - hcomp_b hcomp_c h2b h2c hLb_s hLc_s hLb_len hLc_len hB_sum hC_sum hBC hres_sum hk_le_B hkc_le_C hk_f hf1 hf2 hv3 hkc_def;omega
 rcases lt_trichotomy (w+_a Lb k) ((v - 1)+_a Lc kc) with hlt | heq | hgt
 · rcases _n Bp k hk_le_B with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,_⟩;change B1.sum=_a Lb k at hB1s
   have hB2_ne:B_res+B2_rem≠ 0:=by
     intro h0;have hs0:=congrArg Multiset.sum h0;simp only [sum_add,sum_zero] at hs0;have hBs:=congrArg Multiset.sum hBsp;simp only [sum_add] at hBs;omega
   exact _P hf1 hf2 hd_eq hw3 hv3 hBres_ge2 hCres_ge2 hBp_bd hCp_bd
     hB_sum hC_sum hBC hBsp hB1c hk_f hkc_le_C hB2_ne
     (by omega) (by change 1+_e Lc kc≤ w+B1.sum;omega) (by omega)
     (by change w+B1.sum < (v - 1)+_a Lc kc;omega)
     (fun C2_rem v2 hC2le hv2 hC2s hC2c =>
       _aS hf1 hf2 hBres_ge2 hCres_ge2 hBp_bd (fun y hy => (hCp_bd y hy).1)
         hB_sum hBC hr1 hr2 hnodiv hk_le_B hk_f hkc_le_C hBsp hB1c hC2le hv2 hC2s hC2c)
 · by_cases hwv:w≤ v
   · exact _aW hf1 hf2 hd_eq hw3 hv3 hwv hwv7
       hBres_card hBres_nodup hBres_bd hCres_bd hBp_bd hCp_bd hB_sum hC_sum hBC
       hr1 hr2 hnodiv hk_le_B hk_f hkc_le_C heq (by change (w+_a Lb k)+f2+1≤ d;omega)
   · exact _aV hf1 hf2 hd_eq hw3 hv3 (by omega) hwv7
       hCres_card hCres_nodup hBres_bd hCres_bd hBp_bd hCp_bd hB_sum hC_sum hBC
       hr1 hr2 hnodiv hk_le_B hk_f hkc_le_C heq (by change (w+_a Lb k)+f2+1≤ d;omega)
 · rcases _n Cp kc hkc_le_C with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,_⟩;change C1.sum=_a Lc kc at hC1s
   have hC2_ne:C_res+C2_rem≠ 0:=by
     intro h0;have hs0:=congrArg Multiset.sum h0;simp only [sum_add,sum_zero] at hs0;have hCs:=congrArg Multiset.sum hCsp;simp only [sum_add] at hCs;omega
   exact _a1 hf1 hf2 hd_eq hw3 hv3 hBres_ge2 hCres_ge2 hBp_bd hCp_bd
     hB_sum hC_sum hBC hCsp hk_le_B hk_f hC1c hC2_ne
     (by omega) (by change 2+_e Lb k≤ (v - 1)+C1.sum;omega) (by omega)
     (by change (v - 1)+C1.sum < w+_a Lb k;omega)
     (fun B2_rem w2 hB2le hw2 _ hB2s hB2c =>
       _aR hf1 hf2 hv3 hBres_ge2 hCres_ge2 (fun x hx => (hBp_bd x hx).1) hCp_bd
         hC_sum hBC hr1 hr2 hnodiv hk_le_B hk_f hkc_le_C hCsp hC1c hB2le hw2 hB2s hB2c)

private lemma _cc {d p q w v rB rC k1 k2 : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hw3:3≤ w) (hv3:3≤ v) (hrB2:2≤ rB) (hrB_w:rB≤ w) (hrC2:2≤ rC) (hrC_v:rC≤ v)
   (hLc_le : ∀ y ∈ Lc,y≤ v)
   (hLb_sum:1+w+rB+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 5)
   (hk1_lt:k1 < Lb.length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ Lc.length)
   (hj1_p:w+_a Lb k1 < 1+_e Lc (q - 2 - k1))
   (hj1_q:(v - 1)+_a Lc (q - 2 - k1 - 1) < 2+_e Lb (k1+1))
   (hk2_lt:k2 < Lb.length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ Lc.length)
   (hj2_p:w+_a Lb k2 < 1+_e Lc (p - 2 - k2))
   (hj2_q:(v - 1)+_a Lc (p - 2 - k2 - 1) < 2+_e Lb (k2+1)) :
   k1+k2+1=Lb.length∧(q - 2 - k1 - 1)+(p - 2 - k2 - 1)=Lc.length ∧
   Lc.sum≤ _a Lc (q - 2 - k1 - 1)+_a Lc (p - 2 - k2 - 1) ∧
   v+w+rB+(_a Lc (q - 2 - k1 - 1)+_a Lc (p - 2 - k2 - 1) - Lc.sum)≤ rC+Lb[0]'(by omega)+3 ∧
   w+v≤ Lb[0]'(by omega)+Lc[0]'(by omega)+2:=by
 have hbase:=_aP hsort_b hsort_c hw3 hv3 hrB2 hrB_w hrC2 hrC_v hLc_le
   hLb_sum hLc_sum hBC hk1_lt hkc1_pos hkc1_le hj1_p hj1_q hk2_lt hkc2_pos hkc2_le hj2_p hj2_q
 rcases hbase with ⟨hsum_B,hsum_C,_,hgc⟩;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2
 have hmax_c_sum:Lc.sum≤ _a Lc (kc1 - 1)+_a Lc (kc2 - 1):=by
   have h1:=_i hsort_c (k:=kc2 - 1) (by omega)
   have h2:=_d Lc (k:=kc2 - 1) (by omega)
   rw [show Lc.length - (kc2 - 1)=kc1 - 1 by omega] at h2;omega
 have hmin_b_succ:=_O hsort_b hsum_B
 exact ⟨hsum_B,hsum_C,hmax_c_sum,by omega,hgc⟩

private lemma _ch {d p q w v rB k1 k2 : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hw3:3≤ w) (hv3:3≤ v) (hrB2:2≤ rB) (hrB_w:rB≤ w)
   (hLb_sum:1+w+rB+Lb.sum=d) (hLc_sum:v+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 4)
   (hk1_lt:k1 < Lb.length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ Lc.length)
   (hj1_p:w+_a Lb k1 < 1+_e Lc (q - 2 - k1))
   (hj1_q:(v - 1)+_a Lc (q - 2 - k1 - 1) < 2+_e Lb (k1+1))
   (hk2_lt:k2 < Lb.length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ Lc.length)
   (hj2_p:w+_a Lb k2 < 1+_e Lc (p - 2 - k2))
   (hj2_q:(v - 1)+_a Lc (p - 2 - k2 - 1) < 2+_e Lb (k2+1)) :
   w+v+rB≤ Lb[0]'(by omega)+Lc[0]'(by omega)+3:=by
 set B:=Lb.length;set C:=Lc.length;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2
 have hsum_idx:(k1+k2)+(kc1+kc2)=B+C:=by omega
 by_cases hge_B:B≤ k1+k2
 · exfalso
   have hmax_b:Lb.sum≤ _a Lb k1+_a Lb k2:=by
     have h1:=_a3 Lb (show Lb.length - k2≤ k1 by omega)
     have h2:=_i hsort_b (k:=k2) (by omega)
     have h3:=_d Lb (k:=k2) (by omega);omega
   have hmin_c:_e Lc kc1+_e Lc kc2≤ Lc.sum:=by
     have h1:=_aq Lc (show kc1≤ Lc.length - kc2 by omega)
     have h2:=_i hsort_c (k:=kc2) (by omega)
     have h3:=_d Lc (k:=Lc.length - kc2) (by omega)
     rw [show Lc.length - (Lc.length - kc2)=kc2 by omega] at h3;omega
   omega
 by_cases hle_B2:k1+k2+2≤ B
 · exfalso
   have hmax_c:Lc.sum≤ _a Lc (kc1 - 1)+_a Lc (kc2 - 1):=by
     have h1:=_a3 Lc (show Lc.length - (kc2 - 1)≤ kc1 - 1 by omega)
     have h2:=_i hsort_c (k:=kc2 - 1) (by omega)
     have h3:=_d Lc (k:=kc2 - 1) (by omega);omega
   have hmin_b:_e Lb (k1+1)+_e Lb (k2+1)≤ Lb.sum:=by
     have h1:=_aq Lb (show k1+1≤ Lb.length - (k2+1) by omega)
     have h2:=_i hsort_b (k:=k2+1) (by omega)
     have h3:=_d Lb (k:=Lb.length - (k2+1)) (by omega)
     rw [show Lb.length - (Lb.length - (k2+1))=k2+1 by omega] at h3;omega
   omega
 have hsum_B:k1+k2+1=B:=by omega
 have hsum_C:(kc1 - 1)+(kc2 - 1)+1=C:=by omega
 have hmin_b_succ:=_O hsort_b hsum_B
 have hmax_c_lo:Lc.sum≤ _a Lc (kc1 - 1)+_a Lc (kc2 - 1)+Lc[0]'(by omega):=by
   have h1:=_d Lc (k:=kc1) (by omega)
   rw [show Lc.length - kc1=kc2 - 1 by omega] at h1
   have h2:=_Q hsort_c (k:=kc1 - 1) (by omega)
   rw [show kc1 - 1+1=kc1 by omega] at h2;omega
 omega

private lemma _aM {d p q s w v rB rC : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hrB2:2≤ rB) (hrB_w:rB≤ w) (hrC2:2≤ rC) (hrC_v:rC≤ v)
   (hLb_pos:1≤ Lb.length) (hLc_pos:1≤ Lc.length)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+rB+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 5) :
   ((1+_e Lc (p - 2 - min Lb.length (p - 2))≤ w+_a Lb (min Lb.length (p - 2))) ∧
     (p≤ w+_a Lb (min Lb.length (p - 2))) ∧
     (1+_e Lc (p - 2 - min Lb.length (p - 2))≤ d - q)) ∧
   ((2+_e Lb (max 0 (p - 2 - Lc.length))≤ (v - 1)+_a Lc (p - 2 - max 0 (p - 2 - Lc.length))) ∧
     (2+_e Lb (max 0 (p - 2 - Lc.length))≤ d - q) ∧
     (p≤ (v - 1)+_a Lc (p - 2 - max 0 (p - 2 - Lc.length)))):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1
 have hLb_ge2:2 * Lb.length≤ Lb.sum:=by simpa [_a] using _f hLb2 (k:=Lb.length) le_rfl
 have hLc_ge2:2 * Lc.length≤ Lc.sum:=by simpa [_a] using _f hLc2 (k:=Lc.length) le_rfl
 constructor
 · by_cases hhiB:p - 2≤ Lb.length
   · rw [Nat.min_eq_right hhiB,Nat.sub_self];have hmin0:_e Lc 0=0:=rfl;have hmax:=_f hLb2 (k:=p - 2) hhiB
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [Nat.min_eq_left (by omega)]
     have hmax_all:_a Lb Lb.length=Lb.sum:=by simp [_a]
     set j:=p - 2 - Lb.length
     have hcompl:=_d Lc (k:=j) (by omega)
     have hmax_c:=_f hLc2 (k:=Lc.length - j) (by omega)
     have hmin_half:2 * _e Lc j≤ Lc.sum:=by
       have h1:=_i hsort_c (k:=j) (by omega)
       have h2:=_a3 Lc (show j≤ Lc.length - j by omega);omega
     rw [hmax_all];exact ⟨by omega,by omega,by omega⟩
 · by_cases hloC:p - 2≤ Lc.length
   · rw [show max 0 (p - 2 - Lc.length)=0 by omega,Nat.sub_zero]
     have hmin0:_e Lb 0=0:=rfl;have hmax:=_f hLc2 (k:=p - 2) hloC
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [show max 0 (p - 2 - Lc.length)=p - 2 - Lc.length by omega,
       show p - 2 - (p - 2 - Lc.length)=Lc.length by omega]
     have hmax_all:_a Lc Lc.length=Lc.sum:=by simp [_a]
     set lo:=p - 2 - Lc.length
     have hcompl:=_d Lb (k:=lo) (by omega)
     have hmax_b:=_f hLb2 (k:=Lb.length - lo) (by omega)
     have hmin_half:2 * _e Lb lo≤ Lb.sum:=by
       have h1:=_i hsort_b (k:=lo) (by omega)
       have h2:=_a3 Lb (show lo≤ Lb.length - lo by omega);omega
     rw [hmax_all];exact ⟨by omega,by omega,by omega⟩

private lemma _aN {d p q s w v rB rC k2 : ℕ} {Lb Lc:List ℕ}
   (_hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hrB2:2≤ rB) (hrB_w:rB≤ w) (hrC2:2≤ rC) (hrC_v:rC≤ v)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+rB+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 5)
   (hk2_lt:k2 < Lb.length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ Lc.length)
   (hj2_p:w+_a Lb k2 < 1+_e Lc (p - 2 - k2))
   (_hj2_q:(v - 1)+_a Lc (p - 2 - k2 - 1) < 2+_e Lb (k2+1))
   (hQ_extra:Lc.length < q - 2→ rC+2≤ w+rB+_a Lb (p - 3)) :
   ((1+_e Lc (q - 2 - min Lb.length (q - 2))≤ w+_a Lb (min Lb.length (q - 2))) ∧
     (q≤ w+_a Lb (min Lb.length (q - 2))) ∧
     (1+_e Lc (q - 2 - min Lb.length (q - 2))≤ d - p)) ∧
   ((2+_e Lb (max 0 (q - 2 - Lc.length))≤ (v - 1)+_a Lc (q - 2 - max 0 (q - 2 - Lc.length))) ∧
     (2+_e Lb (max 0 (q - 2 - Lc.length))≤ d - p) ∧
     (q≤ (v - 1)+_a Lc (q - 2 - max 0 (q - 2 - Lc.length)))):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1;have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx => (hLb_bd x hx).2;have hLc_le : ∀ y ∈ Lc,y≤ v:=fun y hy => (hLc_bd y hy).2
 have hLb_ge2:2 * Lb.length≤ Lb.sum:=by simpa [_a] using _f hLb2 (k:=Lb.length) le_rfl
 have hLc_ge2:2 * Lc.length≤ Lc.sum:=by simpa [_a] using _f hLc2 (k:=Lc.length) le_rfl
 constructor
 · by_cases hhiB:q - 2≤ Lb.length
   · rw [Nat.min_eq_right hhiB,Nat.sub_self];have hmin0:_e Lc 0=0:=rfl;have hmax:=_f hLb2 (k:=q - 2) hhiB
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [Nat.min_eq_left (by omega)]
     have hmax_all:_a Lb Lb.length=Lb.sum:=by simp [_a]
     set j:=q - 2 - Lb.length
     have hcompl:=_d Lc (k:=j) (by omega)
     have hrem:Lc.length - j=p - 3:=by omega
     rw [hrem] at hcompl
     have hmax_c_2:=_f hLc2 (k:=p - 3) (by omega)
     have hstep_c:_e Lc (p - 2 - k2)≤ _a Lc (p - 2 - k2 - 1)+v:=by
       have h:=_ag hsort_c (k:=p - 2 - k2 - 1) (by omega) hLc_le
       rwa [show p - 2 - k2 - 1+1=p - 2 - k2 by omega] at h
     have hmono_c:=_a3 Lc (show p - 2 - k2 - 1≤ p - 3 by omega)

     have hmin_c_2:=_M hLc2 (k:=j) (by omega)
     rw [hmax_all]
     exact ⟨by omega,by omega,by omega⟩
 · by_cases hloC:q - 2≤ Lc.length
   · rw [show max 0 (q - 2 - Lc.length)=0 by omega,Nat.sub_zero]
     have hmin0:_e Lb 0=0:=rfl;have hmax:=_f hLc2 (k:=q - 2) hloC
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [show max 0 (q - 2 - Lc.length)=q - 2 - Lc.length by omega,
       show q - 2 - (q - 2 - Lc.length)=Lc.length by omega]
     have hmax_all:_a Lc Lc.length=Lc.sum:=by simp [_a]
     set lo:=q - 2 - Lc.length
     have hcompl:=_d Lb (k:=lo) (by omega)
     have hrem:Lb.length - lo=p - 3:=by omega
     rw [hrem] at hcompl
     have hmax_b_2:=_f hLb2 (k:=p - 3) (by omega)
     have hmin_b_2:=_M hLb2 (k:=lo) (by omega)
     have hq_ok:=hQ_extra (by omega)
     rw [hmax_all]

     exact ⟨by omega,by omega,by omega⟩

private lemma _aD {w v r1 d2 f2' extra : ℕ} {Bp_s Cp0 B2_rem C2:Multiset ℕ}
   (hr1_2:2≤ r1)
   (hBps_bd : ∀ x ∈ Bp_s,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hr1_min : ∀ z ∈ (r1::ₘBp_s)+Cp0,r1≤ z)
   (hr1_not_Bps:r1 ∉ Bp_s) (hC_ge3r1 : ∀ y ∈ Cp0,3 * r1≤ y)
   (hBle:B2_rem≤ Bp_s) (hCle:C2≤ Cp0) (hCne:C2≠ 0)
   (hsumB:r1+B2_rem.sum≤ d2)
   (hsumC:C2.sum≤ d2) (hf2':1+B2_rem.card+C2.card=f2') :
   ((extra::ₘr1::ₘB2_rem)+C2).gcd * f2'≤ d2:=by
 set g:=((extra::ₘr1::ₘB2_rem)+C2).gcd;have hgr1:g ∣ r1:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
 have hgle:g≤ r1:=Nat.le_of_dvd (by omega) hgr1
 by_cases hg1:g≤ 1
 · have h2b:=_b (s:=B2_rem) (m:=2) (fun x hx => (hBps_bd x (mem_of_le hBle hx)).1);have h2c:=_b (s:=C2) (m:=2) (fun y hy => (hCp_bd y (mem_of_le hCle hy)).1);nlinarith only [hg1,h2b,h2c,hsumB,hsumC,hf2',hr1_2]
 · have hg2:2≤ g:=by omega
   by_cases hgeq:g=r1
   · have hr1_eq:r1=g:=hgeq.symm
     have h3c:=_b (s:=C2) (m:=3 * g) (fun y hy => by
       have:=hC_ge3r1 y (mem_of_le hCle hy);omega)
     have h2b:=_b (s:=B2_rem) (m:=2 * g) (fun x hx => by
       have hgx:g ∣ x:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem hx))));rcases hgx with ⟨m,rfl⟩;have hx2:=(hBps_bd _ (mem_of_le hBle hx)).1
       have hm0:m≠ 0:=by intro h;subst h;omega
       have hm1:m≠ 1:=by intro h;subst h;rw [mul_one] at hx;exact hr1_not_Bps (hr1_eq ▸ mem_of_le hBle hx)
       have hm2:2≤ m:=by omega
       change 2 * g≤ g * m
       nlinarith only [hm2,hg2])
     have hd2_ge:3 * g≤ d2:=by
       rcases exists_mem_of_ne_zero hCne with ⟨y0,hy0⟩;have h1:=hC_ge3r1 y0 (mem_of_le hCle hy0);have h2:=le_sum_of_mem hy0;omega
     have hBs_le:B2_rem.sum+g≤ d2:=by omega
     nlinarith only [h3c,h2b,hsumC,hBs_le,hd2_ge,hf2',hg2]
   · have hg_lt:g < r1:=lt_of_le_of_ne hgle hgeq
     have h2g_B : ∀ x ∈ B2_rem,2 * g≤ x:=fun x hx => by
       have hgx:g ∣ x:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem hx))));rcases hgx with ⟨m,rfl⟩;have hx_ge:r1≤ g * m:=hr1_min _ (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_of_le hBle hx))))
       have hm2:2≤ m:=by nlinarith only [hx_ge,hg_lt,hg2]
       change 2 * g≤ g * m;nlinarith only [hm2,hg2]
     have h2g_C : ∀ y ∈ C2,2 * g≤ y:=fun y hy => by
       have hgy:g ∣ y:=gcd_dvd (mem_add.mpr (Or.inr hy));rcases hgy with ⟨m,rfl⟩;have hy_ge:r1≤ g * m:=hr1_min _ (mem_add.mpr (Or.inr (mem_of_le hCle hy)))
       have hm2:2≤ m:=by nlinarith only [hy_ge,hg_lt,hg2]
       change 2 * g≤ g * m;nlinarith only [hm2,hg2]
     have h2b:=_b h2g_B;have h2c:=_b h2g_C
     have h2r1:2 * g≤ r1:=by
       rcases hgr1 with ⟨m,hm⟩
       have hm2:2≤ m:=by nlinarith only [hm,hg_lt,hg2]
       nlinarith only [hm,hm2,hg2]
     nlinarith only [h2b,h2c,h2r1,hsumB,hsumC,hf2',hg2]

private lemma _bl {d f1 f2 w v r1 k v2 : ℕ} {Bp_s Cp0 B1 B2_rem C2_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hr1_2:2≤ r1)
   (hBps_bd : ∀ x ∈ Bp_s,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hr1_min : ∀ z ∈ (r1::ₘBp_s)+Cp0,r1≤ z)
   (hr1_not_Bps:r1 ∉ Bp_s) (hC_ge3r1 : ∀ y ∈ Cp0,3 * r1≤ y)
   (hBs_tot:1+w+({r1}:Multiset ℕ).sum+Bp_s.sum=d)
   (hBC_f:Bp_s.card+Cp0.card+({r1}:Multiset ℕ).card+(0:Multiset ℕ).card=f1+f2 - 3)
   (hkf:k≤ f1 - 2) (hkcC:f1 - 2 - k≤ Cp0.card)
   (hBsp:Bp_s=B1+B2_rem) (hB1c:B1.card=k)
   (hCle:C2_rem≤ Cp0) (hv2:2≤ v2)
   (hCs:v2+(0:Multiset ℕ).sum+C2_rem.sum=d - (w+B1.sum))
   (hCc:C2_rem.card=Cp0.card - (f1 - 2 - k)) :
   (({r1}+B2_rem)+((v2 - 1)::ₘ(0+C2_rem))).gcd * (f2 - 1)≤ d - (w+B1.sum) - 1:=by
 have hBle:B2_rem≤ Bp_s:=hBsp ▸ le_add_left _ _
 have hB2c:k+B2_rem.card=Bp_s.card:=by
   have:=congrArg Multiset.card hBsp;simp only [card_add,hB1c] at this;omega
 have hB2s:B2_rem.sum+B1.sum=Bp_s.sum:=by
   have:=congrArg Multiset.sum hBsp;simp only [sum_add] at this;omega
 by_cases hC0:C2_rem=0
 · rw [hC0,zero_add]
   have hf2_eq:1+B2_rem.card=f2 - 1:=by
     simp only [hC0,card_zero] at hCc;simp only [card_singleton,card_zero] at hBC_f;omega
   set g:=(({r1}+B2_rem)+{v2 - 1}).gcd
   have hge_g : ∀ x ∈ ({r1}:Multiset ℕ)+B2_rem,g≤ x:=fun x hx =>
     _ay (by rcases mem_add.mp hx with h1 | h2;rw [mem_singleton.mp h1];omega;have:=(hBps_bd x (mem_of_le hBle h2)).1;omega)
       (gcd_dvd (mem_add.mpr (Or.inl hx)))
   have hmul:=_b hge_g;simp only [card_add,card_singleton,sum_add,sum_singleton] at hmul
   have hB2_eq:r1+B2_rem.sum=d - (w+B1.sum) - 1:=by
     simp only [sum_singleton] at hBs_tot;omega
   rw [← hf2_eq];change g * (1+B2_rem.card)≤ d - (w+B1.sum) - 1;nlinarith only [hmul,hB2_eq]
 · have hcomm:({r1}+B2_rem)+((v2 - 1)::ₘ(0+C2_rem))=((v2 - 1)::ₘr1::ₘB2_rem)+C2_rem:=by
     simp only [zero_add,← singleton_add];abel
   rw [hcomm]
   exact _aD hr1_2 hBps_bd hCp_bd hr1_min hr1_not_Bps hC_ge3r1 hBle hCle hC0
     (by simp only [sum_singleton] at hBs_tot;omega)
     (by simp only [sum_zero] at hCs;omega)
     (by simp only [card_singleton,card_zero] at hBC_f;omega)

private lemma _c5 {d f1 f2 w v r1 k w2 : ℕ} {Bp_s Cp0 C1 C2_rem B2_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hv3:3≤ v) (hr1_2:2≤ r1)
   (hBps_bd : ∀ x ∈ Bp_s,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hr1_min : ∀ z ∈ (r1::ₘBp_s)+Cp0,r1≤ z)
   (hr1_not_Bps:r1 ∉ Bp_s) (hC_ge3r1 : ∀ y ∈ Cp0,3 * r1≤ y)
   (hC_sum:v+Cp0.sum=d)
   (hBC_f:Bp_s.card+Cp0.card+({r1}:Multiset ℕ).card+(0:Multiset ℕ).card=f1+f2 - 3)
   (hkB:k≤ Bp_s.card) (hkf:k≤ f1 - 2)
   (hCsp:Cp0=C1+C2_rem) (hC1c:C1.card=f1 - 2 - k)
   (hBle:B2_rem≤ Bp_s) (hw2:2≤ w2)
   (hBs:w2+({r1}:Multiset ℕ).sum+B2_rem.sum=d - ((v - 1)+C1.sum))
   (hBc:B2_rem.card=Bp_s.card - k) :
   (((w2 - 1)::ₘ({r1}+B2_rem))+(0+C2_rem)).gcd * (f2 - 1)≤ d - ((v - 1)+C1.sum) - 1:=by
 have hCle:C2_rem≤ Cp0:=hCsp ▸ le_add_left _ _
 have hC2c:(f1 - 2 - k)+C2_rem.card=Cp0.card:=by
   have:=congrArg Multiset.card hCsp;simp only [card_add,hC1c] at this;omega
 have hC2s:C2_rem.sum+C1.sum=Cp0.sum:=by
   have:=congrArg Multiset.sum hCsp;simp only [sum_add] at this;omega
 have hCne:C2_rem≠ 0:=by
   intro h0;have:=congrArg Multiset.sum h0;simp only [sum_zero] at this;simp only [sum_singleton] at hBs;omega
 have hcomm:((w2 - 1)::ₘ({r1}+B2_rem))+(0+C2_rem)=((w2 - 1)::ₘr1::ₘB2_rem)+C2_rem:=by
   simp only [zero_add,← singleton_add]
 rw [hcomm]
 exact _aD hr1_2 hBps_bd hCp_bd hr1_min hr1_not_Bps hC_ge3r1 hBle hCle hCne
   (by simp only [sum_singleton] at hBs;omega) (by omega)
   (by simp only [card_singleton,card_zero] at hBC_f;omega)

private lemma _bh {d f1 f2 s w v r1 k : ℕ} {Bp_s Cp0:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hdf:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hw_lt_v:w < v) (hwv7:7≤ w+v)
   (hr1_bd:2≤ r1∧r1≤ w) (hr1_lt_w:r1 < w)
   (hBps_bd : ∀ x ∈ Bp_s,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hr1_min : ∀ z ∈ (r1::ₘBp_s)+Cp0,r1≤ z)
   (hr1_not_Bps:r1 ∉ Bp_s) (hC_ge3r1 : ∀ y ∈ Cp0,3 * r1≤ y)
   (hBs_tot:1+w+({r1}:Multiset ℕ).sum+Bp_s.sum=d)
   (hCs_tot:v+(0:Multiset ℕ).sum+Cp0.sum=d)
   (hBC_f:Bp_s.card+Cp0.card+({r1}:Multiset ℕ).card+(0:Multiset ℕ).card=f1+f2 - 3)
   (hkB:k≤ Bp_s.card) (hkf:k≤ f1 - 2) (hkcC:f1 - 2 - k≤ Cp0.card)
   (heq:w+_a (Bp_s.sort (· ≤ ·)) k=(v - 1)+_a (Cp0.sort (· ≤ ·)) (f1 - 2 - k))
   (hmin_le:(w+_a (Bp_s.sort (· ≤ ·)) k)+f2+1≤ d) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ({r1}+Bp_s)∧fullCycleType z=v::ₘ(0+Cp0) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb_s:=Bp_s.sort (· ≤ ·)
 set Lc:=Cp0.sort (· ≤ ·)
 set kc:=f1 - 2 - k with hkc_def;set T:=w+_a Lb_s k with hT_def;have heq':w+_a Lb_s k=(v - 1)+_a Lc kc:=heq;change T+f2+1≤ d at hmin_le
 have hsort_bs:Lb_s.Pairwise (· ≤ ·):=pairwise_sort Bp_s (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp0 (· ≤ ·)
 have hLbs_len:Lb_s.length=Bp_s.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp0.card:=length_sort (· ≤ ·)
 have hLbs_bd : ∀ x ∈ Lb_s,2≤ x∧x≤ w:=fun x hx => hBps_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hT_ge_f1:f1+1≤ T:=by
   have h2b:=_f (L:=Lb_s) (k:=k) (fun x hx => (hLbs_bd x hx).1) (by omega)
   have h2c:=_f (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by omega)
   omega
 by_cases hstep_b:_e Lb_s k < _a Lb_s k
 · have hgap_b:_bX (w - 2) Lb_s:=fun i hi => by
     have h1:=hLbs_bd (Lb_s[i]'(by omega)) (getElem_mem (by omega))
     have h2:=hLbs_bd (Lb_s[i+1]'hi) (getElem_mem hi);omega
   set L_lo:=max (f1 - w) (1+_e Lc kc - w);set R_hi:=_a Lb_s k - 1
   have hstep_ok:L_lo≤ _e Lb_s k∨_a Lb_s k≤ R_hi∨w - 2≤ R_hi - L_lo+1:=by
     by_cases hle:L_lo≤ _e Lb_s k;exact Or.inl hle
     right;right
     have h2b:=_M (L:=Lb_s) (k:=k) (fun x hx => (hLbs_bd x hx).1) (by omega)
     have h2c:=_f (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by omega)
     have hmc:=_i hsort_c (k:=kc) (by omega);omega
   rcases _ak hsort_bs hgap_b (by omega:k≤ Lb_s.length)
     (by have:=_i hsort_c (k:=kc) (by omega);omega)
     (by omega) (by have:=_i hsort_c (k:=kc) (by omega);omega) hstep_ok with
     ⟨B1',B2'_rem,hBsp',hB1'c,hB1'lo,hB1'hi⟩
   rw [sort_eq] at hBsp'
   exact _P hf1 hf2 hdf hw3 hv3
     (fun x hx => by rw [mem_singleton.mp hx];exact hr1_bd.1) (fun _ hy => by simp at hy)
     hBps_bd hCp_bd hBs_tot hCs_tot hBC_f hBsp' hB1'c hkf hkcC (by simp)
     (by omega) (by change 1+_e Lc kc≤ w+B1'.sum;omega) (by omega)
     (by change w+B1'.sum < (v - 1)+_a Lc kc;omega)
     (fun C2_rem v2 hCle hv2 hCs hCc =>
       _bl hf1 hf2 hr1_bd.1 hBps_bd hCp_bd hr1_min hr1_not_Bps hC_ge3r1
         hBs_tot hBC_f hkf hkcC hBsp' hB1'c hCle hv2 hCs hCc)
 · rcases _n Bp_s k hkB with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,_⟩;rcases _n Cp0 kc hkcC with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,_⟩;change B1.sum=_a Lb_s k at hB1s;change C1.sum=_a Lc kc at hC1s;set B2:=({r1}:Multiset ℕ)+B2_rem;set C2:=(0:Multiset ℕ)+C2_rem
   have hB2_sum:B2.sum=d - T - 1:=by
     have h1:=congrArg Multiset.sum hBsp;simp only [sum_add] at h1;simp only [B2,sum_add,sum_singleton] at hBs_tot ⊢;omega
   have hC2_sum:C2.sum=d - T - 1:=by
     have h2:=congrArg Multiset.sum hCsp;simp only [sum_add] at h2;simp only [sum_zero,add_zero] at hCs_tot;simp only [C2,zero_add];omega
   have hC2_ne:C2≠ 0:=by intro h0;have:=congrArg Multiset.sum h0;simp only [sum_zero] at this;omega
   have hmt:_g (d - T - 1) B2 C2:=by
     apply _l _ rfl (by simp [B2]) hC2_ne
       (fun x hx => by rcases mem_add.mp hx with h1 | h2
                       · rw [mem_singleton.mp h1];omega
                       · have:=(hBps_bd x (hBsp ▸ mem_add.mpr (Or.inr h2))).1;omega)
       (fun y hy => by rw [show C2=C2_rem by simp [C2]] at hy
                       have:=(hCp_bd y (hCsp ▸ mem_add.mpr (Or.inr hy))).1;omega)
       hB2_sum hC2_sum
     set g:=(B2+C2).gcd
     have hcomm:B2+C2=(r1::ₘB2_rem)+C2_rem:=by simp [B2,C2]
     have hgr1:g ∣ r1:=gcd_dvd (by rw [hcomm];exact mem_add.mpr (Or.inl (mem_cons_self _ _)))
     have hg_eq:((r1::ₘr1::ₘB2_rem)+C2_rem).gcd=g:=by
       have h1':(r1::ₘr1::ₘB2_rem)+C2_rem=r1::ₘ(B2+C2):=by rw [hcomm];simp only [← singleton_add];abel
       rw [h1',Multiset.gcd_cons];exact Nat.gcd_eq_right hgr1
     have h1:g * (1+B2_rem.card+C2_rem.card)≤ d - T - 1:=by
       rw [← hg_eq]
       exact _aD hr1_bd.1 hBps_bd hCp_bd hr1_min hr1_not_Bps hC_ge3r1
         (hBsp ▸ le_add_left _ _) (hCsp ▸ le_add_left _ _)
         (by simpa [C2] using hC2_ne) (by simpa [B2] using le_of_eq hB2_sum)
         (by simpa [C2] using le_of_eq hC2_sum) rfl
     have hcard_le:B2.card+C2.card - 1≤ 1+B2_rem.card+C2_rem.card:=by
       simp only [B2,C2,card_add,card_singleton,card_zero];omega
     exact le_trans (Nat.mul_le_mul_left g hcard_le) h1
   have hfinish_tt : ∀ (t : ℕ),1≤ t→ t≤ w - 2→ 2 * t+5≤ w+v →
       _h (d - T - 1+t+1) ((t+1)::ₘB2) ((t+1)::ₘC2) (t+1) (t+1)→ _ :=
     fun t ht1 htw h2t hE => _al hf1 hf2 hdf hBps_bd hCp_bd hBC_f hBsp hCsp hB1c hC1c hkf
       (by rw [hB1s,hC1s];exact heq') (by rw [hB1s];exact hmin_le) ht1 htw (by omega) h2t (by rw [hB1s];exact hE)
   by_cases hr1_le:r1≤ w - 2
   · exact hfinish_tt r1 (by omega) hr1_le (by omega)
       (_I (by omega) (by omega) (mem_add.mpr (Or.inl (mem_singleton_self _))) hmt)
   · have hr1_eq:r1=w - 1:=by omega
     have hBps_allw : ∀ x ∈ Bp_s,x=w:=fun x hx => by
       have h1:=hr1_min x (mem_add.mpr (Or.inl (mem_cons_of_mem hx)));have h2:=(hBps_bd x hx).2;have hne:x≠ r1:=fun h => hr1_not_Bps (h ▸ hx);omega
     have hB2_rem_ne:B2_rem≠ 0:=by
       intro h0
       have hs:B2.sum=r1:=by simp [B2,h0]
       rcases exists_mem_of_ne_zero hC2_ne with ⟨y0,hy0⟩
       have h1:=hC_ge3r1 y0 (hCsp ▸ mem_add.mpr (Or.inr (by simpa [C2] using hy0)))
       have h2:=le_sum_of_mem hy0;omega
     have hB2_rep:B2_rem=Multiset.replicate B2_rem.card w :=
       eq_replicate.mpr ⟨rfl,fun x hx => hBps_allw x (hBsp ▸ mem_add.mpr (Or.inr hx))⟩
     have hw_in_B2:w ∈ B2:=mem_add.mpr (Or.inr (hB2_rep ▸ mem_replicate.mpr ⟨(card_pos.mpr hB2_rem_ne).ne',rfl⟩));have hm1_in_B2:w - 1 ∈ B2:=mem_add.mpr (Or.inl (hr1_eq ▸ mem_singleton_self _))
     by_cases hC2_1:C2.card=1
     · rcases card_eq_one.mp hC2_1 with ⟨rC_o,hrC_o⟩
       have hk1:1≤ k:=by
         by_contra hk0;have hk0':k=0:=by omega
         have h2c:=_f (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by omega)
         have hmax0:_a Lb_s 0=0:=by simp [_a]
         rw [hk0',hmax0] at heq';omega
       exact _az hf1 hf2 hdf hw3 hw_lt_v
         (fun x hx => by rw [mem_singleton.mp hx];exact hr1_bd.1) hBps_bd hCp_bd
         hBs_tot hCs_tot hBC_f hBsp hB1c hk1 hkf
         (by rw [zero_add,hCsp];simpa [C2] using congrArg (C1 + ·) hrC_o) hC1c
         (fun y hy => by have:=(hCp_bd y (hCsp ▸ mem_add.mpr (Or.inl hy))).1;omega)
         (by rw [hB1s,hC1s];exact heq') (by rw [hB1s,← hT_def];exact hT_ge_f1)
         (by rw [hB1s,← hT_def];omega) hm1_in_B2 hw_in_B2
     · have hC2_ge2:2≤ C2.card:=by have:=card_pos.mpr hC2_ne;omega
       have hnodiv_w : ∀ g : ℕ,2≤ g→ g ∣ (w - 1)→ g ∣ w→ g ∉ B2+C2:=fun g hg2 h1 h2 _ => by
         have hsub:=Nat.dvd_sub h2 h1;rw [show w - (w - 1)=1 by omega] at hsub
         have:=Nat.le_of_dvd one_pos hsub;omega
       have hB2_eq:B2=(w - 1)::ₘMultiset.replicate B2_rem.card w:=by
         rw [show B2=r1::ₘB2_rem by simp only [B2,singleton_add],hr1_eq]
         exact congrArg ((w - 1) ::ₘ ·) hB2_rep
       have hB2_s:(w - 1)+B2_rem.card * w=d - T - 1:=by
         have:=congrArg Multiset.sum hB2_eq;simp only [sum_cons,sum_replicate,smul_eq_mul] at this;omega
       rcases _u hw3 (le_of_lt hw_lt_v) hwv7
         (by omega) (by omega) (by omega) le_rfl (by omega) (card_pos.mpr hB2_rem_ne)
         hC2_ge2 (fun y hy => hCp_bd y (hCsp ▸ mem_add.mpr (Or.inr (by simpa [C2] using hy))))
         (by omega) (mem_add.mpr (Or.inl (hB2_eq ▸ hm1_in_B2)))
         (mem_add.mpr (Or.inl (hB2_eq ▸ hw_in_B2)))
         (fun g hg2 h1 h2 hm => hnodiv_w g hg2 h1 h2 (hB2_eq ▸ hm)) with
         ⟨t,ht1,htw,h2t,hE⟩
       rw [← hB2_eq] at hE
       exact hfinish_tt t ht1 htw h2t (_U (by omega) hE)

private lemma _aw {d f1 f2 s w v r1 k : ℕ} {Bp_s Cp0:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hdf:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hw_lt_v:w < v) (hwv7:7≤ w+v)
   (hr1_bd:2≤ r1∧r1≤ w) (hr1_lt_w:r1 < w)
   (hBps_bd : ∀ x ∈ Bp_s,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hr1_min : ∀ z ∈ (r1::ₘBp_s)+Cp0,r1≤ z)
   (hr1_not_Bps:r1 ∉ Bp_s) (hC_ge3r1 : ∀ y ∈ Cp0,3 * r1≤ y)
   (hBs_tot:1+w+({r1}:Multiset ℕ).sum+Bp_s.sum=d)
   (hC_sum:v+Cp0.sum=d)
   (hBC_f:Bp_s.card+Cp0.card+({r1}:Multiset ℕ).card+(0:Multiset ℕ).card=f1+f2 - 3)
   (hkB:k≤ Bp_s.card) (hkf:k≤ f1 - 2) (hkcC:f1 - 2 - k≤ Cp0.card)
   (hov:max (max (2+_e (Bp_s.sort (· ≤ ·)) k) (1+_e (Cp0.sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
     min (min (w+_a (Bp_s.sort (· ≤ ·)) k) ((v - 1)+_a (Cp0.sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ({r1}+Bp_s)∧fullCycleType z=v::ₘ(0+Cp0) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb_s:=Bp_s.sort (· ≤ ·)
 set Lc:=Cp0.sort (· ≤ ·)
 set kc:=f1 - 2 - k with hkc_def
 have hLbs_len:Lb_s.length=Bp_s.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp0.card:=length_sort (· ≤ ·)
 have hLbs_bd : ∀ x ∈ Lb_s,2≤ x∧x≤ w:=fun x hx => hBps_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hCs_tot:v+(0:Multiset ℕ).sum+Cp0.sum=d:=by simp only [sum_zero,add_zero];exact hC_sum
 have hmin_le:min (w+_a Lb_s k) ((v - 1)+_a Lc kc)+f2+1≤ d:=by
   have hcomp_b:=_d Lb_s (k:=Lb_s.length - k) (by omega)
   rw [show Lb_s.length - (Lb_s.length - k)=k by omega] at hcomp_b
   have hcomp_c:=_d Lc (k:=Lc.length - kc) (by omega)
   rw [show Lc.length - (Lc.length - kc)=kc by omega] at hcomp_c
   have h2b:=_M (L:=Lb_s) (k:=Lb_s.length - k) (fun x hx => (hLbs_bd x hx).1) (by omega)
   have h6c:(Lc.length - kc) * 3≤ _e Lc (Lc.length - kc):=by
     have h1 : ∀ y ∈ Lc.take (Lc.length - kc),3≤ y:=fun y hy => by
       have:=hC_ge3r1 y ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy));omega
     have hlen:=List.length_take_of_le (show Lc.length - kc≤ Lc.length by omega)
     have hs : ∀ L:List ℕ,(∀ y ∈ L,3≤ y)→ L.length * 3≤ L.sum:=by
       intro L;induction L with | nil => intro _;simp | cons a tl ih =>
         intro h;simp only [List.sum_cons,List.length_cons];have ha:=h a List.mem_cons_self;have ht:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy));omega
     have h1':=hs _ h1;rw [hlen] at h1';exact h1'
   have hLbs_s:Lb_s.sum=Bp_s.sum:=by rw [← sum_coe,sort_eq]
   have hLc_s:Lc.sum=Cp0.sum:=by rw [← sum_coe,sort_eq]
   simp only [sum_singleton,card_singleton,card_zero] at hBs_tot hBC_f
   by_cases hkc_lt:kc < Lc.length
   · omega
   · omega
 rcases lt_trichotomy (w+_a Lb_s k) ((v - 1)+_a Lc kc) with hlt | heq | hgt
 · rcases _n Bp_s k hkB with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,_⟩;change B1.sum=_a Lb_s k at hB1s
   exact _P hf1 hf2 hdf hw3 hv3
     (fun x hx => by rw [mem_singleton.mp hx];exact hr1_bd.1) (fun _ hy => by simp at hy)
     hBps_bd hCp_bd hBs_tot hCs_tot hBC_f hBsp hB1c hkf hkcC (by simp)
     (by omega) (by change 1+_e Lc kc≤ w+B1.sum;omega) (by omega)
     (by change w+B1.sum < (v - 1)+_a Lc kc;omega)
     (fun C2_rem v2 hCle hv2 hCs hCc =>
       _bl hf1 hf2 hr1_bd.1 hBps_bd hCp_bd hr1_min hr1_not_Bps hC_ge3r1
         hBs_tot hBC_f hkf hkcC hBsp hB1c hCle hv2 hCs hCc)
 · exact _bh hf1 hf2 hdf hw3 hv3 hw_lt_v hwv7 hr1_bd hr1_lt_w
     hBps_bd hCp_bd hr1_min hr1_not_Bps hC_ge3r1 hBs_tot hCs_tot hBC_f hkB hkf hkcC heq
     (by change (w+_a Lb_s k)+f2+1≤ d;omega)
 · rcases _n Cp0 kc hkcC with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,_⟩;change C1.sum=_a Lc kc at hC1s
   have hC2_ne:(0:Multiset ℕ)+C2_rem≠ 0:=by
     intro h0;have:=congrArg Multiset.sum h0;simp only [sum_add,sum_zero] at this;have hCs:=congrArg Multiset.sum hCsp;simp only [sum_add] at hCs;omega
   exact _a1 hf1 hf2 hdf hw3 hv3
     (fun x hx => by rw [mem_singleton.mp hx];exact hr1_bd.1) (fun _ hy => by simp at hy)
     hBps_bd hCp_bd hBs_tot hCs_tot hBC_f hCsp hkB hkf hC1c hC2_ne
     (by omega) (by change 2+_e Lb_s k≤ (v - 1)+C1.sum;omega) (by omega)
     (by change (v - 1)+C1.sum < w+_a Lb_s k;omega)
     (fun B2_rem w2 hBle hw2 _ hBs hBc =>
       _c5 hf1 hf2 hv3 hr1_bd.1 hBps_bd hCp_bd hr1_min hr1_not_Bps hC_ge3r1
         hC_sum hBC_f hkB hkf hCsp hC1c hBle hw2 hBs hBc)

private lemma _bB {d p q s w v r1 r2 : ℕ} {Bp0 Bp_s Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hw_lt_v:w < v) (hwv7:7≤ w+v)
   (hr1_bd:2≤ r1∧r1≤ w) (hr1_lt:r1 < r2)
   (hBp_s_eq:Bp0=r1::ₘBp_s) (hr2_in_Bps:r2 ∈ Bp_s) (hr1_not_Bps:r1 ∉ Bp_s)
   (hBps_bd : ∀ x ∈ Bp_s,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hr1_min : ∀ z ∈ Bp0+Cp0,r1≤ z)
   (hC_dvd2 : ∀ y ∈ Cp0,r2 ∣ y) (hC_ge3r1 : ∀ y ∈ Cp0,3 * r1≤ y)
   (hLc0_lt_v : ∀ h:0 < (Cp0.sort (· ≤ ·)).length,(Cp0.sort (· ≤ ·))[0]'h < v) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb_s:=Bp_s.sort (· ≤ ·)
 set Lc:=Cp0.sort (· ≤ ·)
 have hsort_bs:Lb_s.Pairwise (· ≤ ·):=pairwise_sort Bp_s (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp0 (· ≤ ·)
 have hLbs_len:Lb_s.length=Bp_s.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp0.card:=length_sort (· ≤ ·)
 have hLbs_bd : ∀ x ∈ Lb_s,2≤ x∧x≤ w:=fun x hx => hBps_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hBps_sum:r1+Bp_s.sum=Bp0.sum:=by
   have h:=congrArg Multiset.sum hBp_s_eq;simp only [sum_cons] at h;omega
 have hBps_card:Bp_s.card+1=Bp0.card:=by
   have h:=congrArg Multiset.card hBp_s_eq;simp only [card_cons] at h;omega
 have hBs_tot:1+w+({r1}:Multiset ℕ).sum+Bp_s.sum=d:=by
   simp only [sum_singleton];omega
 have hLbs_sum:1+w+({r1}:Multiset ℕ).sum+Lb_s.sum=d:=by
   have h1:Lb_s.sum=Bp_s.sum:=by rw [← sum_coe,sort_eq]
   simp only [sum_singleton];omega
 have hLc_sum':v+Lc.sum=d:=by
   have h1:Lc.sum=Cp0.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hLc_sum:v+(0:Multiset ℕ).sum+Lc.sum=d:=by
   simp only [sum_zero,add_zero];exact hLc_sum'
 have hBC_s:Lb_s.length+Lc.length+({r1}:Multiset ℕ).card+(0:Multiset ℕ).card=p+q - 3:=by
   simp only [card_singleton,card_zero];omega
 have hr1_lt_w:r1 < w:=by have:=(hBps_bd r2 hr2_in_Bps).2;omega
 have hr1_min' : ∀ z ∈ (r1::ₘBp_s)+Cp0,r1≤ z:=fun z hz => hr1_min z (hBp_s_eq ▸ hz)
 have hep_sp:=_a2 (f1:=p) (f2:=q) (B_res:={r1}) (C_res:=0) hp3 (by omega) hs2 hd_eq hw3 hv3
   hLbs_bd hLc_bd hLbs_sum hLc_sum hBC_s (by simp only [card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_singleton,sum_zero,card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_singleton,sum_zero,card_singleton,card_zero];omega)
 rcases _B (f1:=p) (f2:=q) (B_res:={r1}) (C_res:=0) hsort_bs hsort_c hp3 (by omega) hs2 hd_eq hw3 hv3 hwv7
     (by simp only [card_singleton,card_zero,sum_singleton,sum_zero];omega)
     hLbs_bd hLc_bd hLbs_sum hLc_sum hBC_s (by simp only [card_singleton,card_zero];omega) hep_sp.1 hep_sp.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨ks2,hks2B,hkcs2_pos,hkcs2_le,hjs2_p,hjs2_q⟩
 · have hres:=_aw (f1:=p) (f2:=q) hp3 (by omega) hd_eq hw3 hv3 hw_lt_v hwv7
     hr1_bd hr1_lt_w hBps_bd hCp_bd hr1_min' hr1_not_Bps hC_ge3r1 hBs_tot hC_sum
     (by rw [← hLbs_len,← hLc_len];exact hBC_s) (by rw [← hLbs_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
   rcases hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,hfx,by rw [hBp_s_eq,← singleton_add];exact hfy,by simpa using hfz,hxyz,htr⟩
 have hep_sq:=_a2 (f1:=q) (f2:=p) (B_res:={r1}) (C_res:=0) (by omega) hp3 hs2 (by omega) hw3 hv3
   hLbs_bd hLc_bd hLbs_sum hLc_sum (by omega) (by simp only [card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_singleton,sum_zero,card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_singleton,sum_zero,card_singleton,card_zero];omega)
 rcases _B (f1:=q) (f2:=p) (B_res:={r1}) (C_res:=0) hsort_bs hsort_c (by omega) hp3 hs2 (by omega) hw3 hv3 hwv7
     (by simp only [card_singleton,card_zero,sum_singleton,sum_zero];omega)
     hLbs_bd hLc_bd hLbs_sum hLc_sum (by omega) (by simp only [card_singleton,card_zero];omega) hep_sq.1 hep_sq.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨ks1,hks1B,hkcs1_pos,hkcs1_le,hjs1_p,hjs1_q⟩
 · have hres:=_aw (f1:=q) (f2:=p) (by omega) hp3 (show q+p+s=d by omega) hw3 hv3 hw_lt_v hwv7
     hr1_bd hr1_lt_w hBps_bd hCp_bd hr1_min' hr1_not_Bps hC_ge3r1 hBs_tot hC_sum
     (by rw [← hLbs_len,← hLc_len];omega) (by rw [← hLbs_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
   rcases hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],by rw [hBp_s_eq,← singleton_add];exact hfy,by simpa using hfz,hxyz,htr⟩
 exfalso
 have hdj:=_ch hsort_bs hsort_c hw3 hv3 hr1_bd.1 hr1_bd.2
   (by simp only [sum_singleton] at hLbs_sum;exact hLbs_sum) hLc_sum'
   (by simp only [card_singleton,card_zero] at hBC_s;omega)
   hks1B hkcs1_pos hkcs1_le hjs1_p hjs1_q hks2B hkcs2_pos hkcs2_le hjs2_p hjs2_q
 have hLbs0_le:Lb_s[0]'(by omega)≤ w:=(hLbs_bd _ (getElem_mem (by omega))).2
 have hLc0_lt:Lc[0]'(by omega) < v:=hLc0_lt_v (by omega)
 have hr1_eq2:r1=2:=by omega
 have hLbs0_w:Lb_s[0]'(by omega)=w:=by omega
 have hLc0_v1:Lc[0]'(by omega)=v - 1:=by omega
 have hBps_allw : ∀ x ∈ Bp_s,x=w:=fun x hx => by
   have hmem:x ∈ Lb_s:=(mem_sort (· ≤ ·)).mpr hx
   rcases mem_iff_getElem.mp hmem with ⟨i,hi,rfl⟩
   have h1:Lb_s[0]'(by omega)≤ Lb_s[i]'hi:=by
     by_cases hi0:i=0;subst hi0;exact le_rfl
     exact pairwise_iff_getElem.mp hsort_bs 0 i (by omega) hi (by omega)
   have h2:=(hLbs_bd _ (getElem_mem hi)).2;omega
 have hr2_w:r2=w:=hBps_allw r2 hr2_in_Bps;have hBps_rep:Bp_s=Multiset.replicate Bp_s.card w:=eq_replicate.mpr ⟨rfl,hBps_allw⟩
 have hwdvd_B:w ∣ Bp_s.sum:=by rw [hBps_rep,sum_replicate,smul_eq_mul];exact dvd_mul_left w _
 have hwdvd_C:w ∣ Cp0.sum:=dvd_sum (fun y hy => hr2_w ▸ hC_dvd2 y hy)
 have hwdvd_v1:w ∣ (v - 1):=by
   have h:=hC_dvd2 _ ((mem_sort (· ≤ ·)).mp (getElem_mem (by omega:0 < Lc.length)))
   rwa [hLc0_v1,hr2_w] at h
 have hd_sub:(w+Bp_s.sum)+3=(v - 1+Cp0.sum)+1:=by omega
 have hwdvd_lhs:w ∣ (w+Bp_s.sum):=dvd_add dvd_rfl hwdvd_B;have hwdvd_rhs:w ∣ (v - 1+Cp0.sum):=dvd_add hwdvd_v1 hwdvd_C
 have hwdvd_2:w ∣ 2:=by
   by_cases hle:w+Bp_s.sum≤ v - 1+Cp0.sum
   · have h1:=Nat.dvd_sub hwdvd_rhs hwdvd_lhs
     have h2:(v - 1+Cp0.sum) - (w+Bp_s.sum)=2:=by omega
     rwa [h2] at h1
   · exfalso;omega
 have:=Nat.le_of_dvd (by omega) hwdvd_2;omega

private lemma _c4 {d p q w v r1 r2 k1 k2 : ℕ} {Bp1 Cp0:Multiset ℕ}
   (hv3:3≤ v) (hr1_bd:2≤ r1∧r1≤ w) (hr2_bd:2≤ r2∧r2≤ w)
   (hr1_lt:r1 < r2) (hv_ge:2 * r2+1≤ v)
   (hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hLb_sum:1+w+r1+r2+(Bp1.sort (· ≤ ·)).sum=d)
   (hLc_sum:v+(Cp0.sort (· ≤ ·)).sum=d)
   (hBC1:(Bp1.sort (· ≤ ·)).length+(Cp0.sort (· ≤ ·)).length=p+q - 5)
   (hCgcd:(v::ₘCp0).gcd=1) (hC_dvd2 : ∀ y ∈ Cp0,r2 ∣ y)
   (hk1B:k1 < (Bp1.sort (· ≤ ·)).length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ (Cp0.sort (· ≤ ·)).length)
   (hj1_p:w+_a (Bp1.sort (· ≤ ·)) k1 < 1+_e (Cp0.sort (· ≤ ·)) (q - 2 - k1))
   (hj1_q:(v - 1)+_a (Cp0.sort (· ≤ ·)) (q - 2 - k1 - 1) < 2+_e (Bp1.sort (· ≤ ·)) (k1+1))
   (hk2B:k2 < (Bp1.sort (· ≤ ·)).length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ (Cp0.sort (· ≤ ·)).length)
   (hj2_p:w+_a (Bp1.sort (· ≤ ·)) k2 < 1+_e (Cp0.sort (· ≤ ·)) (p - 2 - k2))
   (hj2_q:(v - 1)+_a (Cp0.sort (· ≤ ·)) (p - 2 - k2 - 1) < 2+_e (Bp1.sort (· ≤ ·)) (k2+1)) :
   (∀ h:0 < (Cp0.sort (· ≤ ·)).length,(Cp0.sort (· ≤ ·))[0]'h < v)∧w < v∧r1 ∉ Bp1:=by
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp0.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp0 (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp1_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp_bd y ((mem_sort (· ≤ ·)).mp hy)
 set B:=Lb.length;set C:=Lc.length;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2
 have hsum_idx:(k1+k2)+(kc1+kc2)=B+C+1:=by omega
 have hnot_le_B : ¬ (k1+k2+1≤ B):=by
   intro hle
   by_cases heq:k1+k2+1=B
   · have hmax_c:Lc.sum≤ _a Lc (kc1 - 1)+_a Lc (kc2 - 1):=by
       have h1:=_i hsort_c (k:=kc2 - 1) (by omega)
       have h2:=_d Lc (k:=kc2 - 1) (by omega)
       rw [show Lc.length - (kc2 - 1)=kc1 - 1 by omega] at h2;omega
     have hmin_b:=_O hsort_b heq
     have hb0_le:Lb[0]'(by omega)≤ w:=(hLb_bd _ (getElem_mem (by omega))).2
     omega
   · have hmax_c:Lc.sum≤ _a Lc (kc1 - 1)+_a Lc (kc2 - 1):=by
       have h1:=_a3 Lc (show Lc.length - (kc2 - 1)≤ kc1 - 1 by omega)
       have h2:=_i hsort_c (k:=kc2 - 1) (by omega)
       have h3:=_d Lc (k:=kc2 - 1) (by omega);omega
     have hmin_b:_e Lb (k1+1)+_e Lb (k2+1)≤ Lb.sum:=by
       have h1:=_aq Lb (show k1+1≤ Lb.length - (k2+1) by omega)
       have h2:=_i hsort_b (k:=k2+1) (by omega)
       have h3:=_d Lb (k:=Lb.length - (k2+1)) (by omega)
       rw [show Lb.length - (Lb.length - (k2+1))=k2+1 by omega] at h3;omega
     omega
 have hnot_gt_B : ¬ (B+1≤ k1+k2):=by
   intro hge
   have hmax_b:Lb.sum≤ _a Lb k1+_a Lb k2:=by
     have h1:=_a3 Lb (show Lb.length - k2≤ k1 by omega)
     have h2:=_i hsort_b (k:=k2) (by omega)
     have h3:=_d Lb (k:=k2) (by omega);omega
   have hmin_c:_e Lc kc1+_e Lc kc2≤ Lc.sum:=by
     have h1:=_aq Lc (show kc1≤ Lc.length - kc2 by omega)
     have h2:=_i hsort_c (k:=kc2) (by omega)
     have h3:=_d Lc (k:=Lc.length - kc2) (by omega)
     rw [show Lc.length - (Lc.length - kc2)=kc2 by omega] at h3;omega
   omega
 have hsum_B:k1+k2=B:=by omega
 have hLc0_lt_v : ∀ h:0 < Lc.length,Lc[0]'h < v:=fun h => by
   have hle:=(hLc_bd _ (getElem_mem h)).2
   have hne:Lc[0]'h≠ v:=by
     intro heq
     have hdv : ∀ z ∈ v::ₘCp0,r2 ∣ z:=fun z hz => by
       rcases mem_cons.mp hz with rfl | hc
       · rw [← heq];exact hC_dvd2 _ ((mem_sort (· ≤ ·)).mp (getElem_mem h))
       · exact hC_dvd2 z hc
     have hrg:=Nat.le_of_dvd one_pos (hCgcd ▸ Multiset.dvd_gcd.mpr hdv);omega
   omega
 have hw_lt_v:w < v:=by
   have hmax_b:Lb.sum≤ _a Lb k1+_a Lb k2:=by
     have h1:=_i hsort_b (k:=k2) (by omega)
     have h2:=_d Lb (k:=k2) (by omega)
     rw [show Lb.length - k2=k1 by omega] at h2;omega
   have hmin_c:_e Lc kc1+_e Lc kc2≤ Lc.sum+Lc[0]'(by omega):=by
     have h:=_O hsort_c (show (kc1 - 1)+(kc2 - 1)+1=Lc.length by omega)
     rwa [show kc1 - 1+1=kc1 by omega,show kc2 - 1+1=kc2 by omega] at h
   have hlt:=hLc0_lt_v (by omega)
   omega
 have hr1_not_Bp1:r1 ∉ Bp1:=by
   have hmin_b2:=_aG hsort_b (a:=k1+1) (b:=k2+1) (by omega) (by omega) (by omega)
   have hmax_c_lo:Lc.sum≤ _a Lc (kc1 - 1)+_a Lc (kc2 - 1)+Lc[0]'(by omega):=by
     have h1:=_d Lc (k:=kc1) (by omega)
     rw [show Lc.length - kc1=kc2 - 1 by omega] at h1
     have h2:=_Q hsort_c (k:=kc1 - 1) (by omega)
     rw [show kc1 - 1+1=kc1 by omega] at h2;omega
   have hb1_le:Lb[1]'(by omega)≤ w:=(hLb_bd _ (getElem_mem (by omega))).2
   have hlt:=hLc0_lt_v (by omega)
   have hb0_ge:r1+1≤ Lb[0]'(by omega):=by omega
   intro hmem
   have hmemL:r1 ∈ Lb:=(mem_sort (· ≤ ·)).mpr hmem
   rcases mem_iff_getElem.mp hmemL with ⟨i,hi,heqi⟩
   have hle:Lb[0]'(by omega)≤ Lb[i]'hi:=by
     by_cases hi0:i=0;subst hi0;exact le_rfl
     exact pairwise_iff_getElem.mp hsort_b 0 i (by omega) hi (by omega)
   omega
 exact ⟨hLc0_lt_v,hw_lt_v,hr1_not_Bp1⟩

private lemma _bG {d p q s w v r1 r2 : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hCp_ne:Cp0≠ 0)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hCgcd:(v::ₘCp0).gcd=1)
   (hr1_min : ∀ z ∈ Bp0+Cp0,r1≤ z)
   (hr1_lt:r1 < r2) (hr1_ndvd : ¬ (r1 ∣ r2))
   (hr1_in:r1 ∈ Bp0) (hr2_in:r2 ∈ Bp0.erase r1)
   (hC_dvd1 : ∀ y ∈ Cp0,r1 ∣ y) (hC_dvd2 : ∀ y ∈ Cp0,r2 ∣ y) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 have hr1_bd:2≤ r1∧r1≤ w:=hBp_bd r1 hr1_in;have hr2_bd:2≤ r2∧r2≤ w:=hBp_bd r2 (mem_of_mem_erase hr2_in)
 have hC_ge2r2 : ∀ y ∈ Cp0,2 * r2≤ y:=fun y hy => by
   rcases hC_dvd2 y hy with ⟨m,rfl⟩;have hy2:=(hCp_bd _ hy).1
   have hm0:m≠ 0:=by intro h;subst h;omega
   have hm1:m≠ 1:=by intro h;subst h;rw [mul_one] at hy;exact hr1_ndvd (hC_dvd1 r2 hy)
   have hm2:2≤ m:=by omega
   nlinarith only [hm2,hr2_bd.1]
 have hC_ge3r1 : ∀ y ∈ Cp0,3 * r1≤ y:=fun y hy => by
   have h2r:=hC_ge2r2 y hy;rcases hC_dvd1 y hy with ⟨m,rfl⟩
   have:2 * r1 < r1 * m:=by omega
   have hm3:3≤ m:=by nlinarith only [this,hr1_bd.1]
   nlinarith only [hm3,hr1_bd.1]
 have hv_ge:2 * r2+1≤ v:=by
   rcases exists_mem_of_ne_zero hCp_ne with ⟨y0,hy0⟩;have hy0_ge:=hC_ge2r2 y0 hy0;have hy0_le:=(hCp_bd y0 hy0).2
   have hne:v≠ 2 * r2:=by
     intro heq
     have hdv : ∀ z ∈ v::ₘCp0,r2 ∣ z:=fun z hz => by
       rcases mem_cons.mp hz with rfl | hc
       · exact ⟨2,by omega⟩
       · exact hC_dvd2 z hc
     have hrg:=Nat.le_of_dvd one_pos (hCgcd ▸ Multiset.dvd_gcd.mpr hdv);omega
   omega
 set Bp1:=(Bp0.erase r1).erase r2
 have hBp_sp:Bp0=r1::ₘr2::ₘBp1:=by
   rw [cons_erase hr2_in,cons_erase hr1_in]
 have hBp_res:(r1::ₘ{r2})+Bp1=Bp0:=by
   rw [hBp_sp,cons_add,singleton_add]
 have hnodiv_12 : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ (r1::ₘ{r2})+Bp1+(0+Cp0):=by
   intro g hg2 hg1 hg2d hmem;rw [hBp_res,zero_add] at hmem
   have hle1:g≤ r1:=Nat.le_of_dvd (by omega) hg1
   have hge1:r1≤ g:=hr1_min g hmem
   exact hr1_ndvd (show g=r1 by omega ▸ hg2d)
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp0.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp0 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp0.card:=length_sort (· ≤ ·)
 have hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ w:=fun x hx =>
   hBp_bd x (mem_of_mem_erase (mem_of_mem_erase hx))
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp1_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hLb_sum:1+w+(r1::ₘ{r2}).sum+Lb.sum=d:=by
   have h1:Lb.sum=Bp1.sum:=by rw [← sum_coe,sort_eq]
   have h2:=congrArg Multiset.sum hBp_sp;simp only [sum_cons] at h2;simp only [sum_cons,sum_singleton];omega
 have hLc_sum:v+(0:Multiset ℕ).sum+Lc.sum=d:=by
   have h1:Lc.sum=Cp0.sum:=by rw [← sum_coe,sort_eq]
   simp only [sum_zero,add_zero];omega
 have hBC1:Lb.length+Lc.length+(r1::ₘ{r2}).card+(0:Multiset ℕ).card=p+q - 3:=by
   have h2:=congrArg Multiset.card hBp_sp;simp only [card_cons] at h2;simp only [card_cons,card_singleton,card_zero];omega
 have hnodup_res:(r1::ₘ{r2}).Nodup :=
   Multiset.nodup_cons.mpr ⟨fun h => by rw [mem_singleton.mp h] at hr1_lt;omega,nodup_singleton _⟩
 have hres_bd : ∀ x ∈ (r1::ₘ{r2}),2≤ x∧x≤ w:=fun x hx => by
   rcases mem_cons.mp hx with rfl | h';exact hr1_bd;rw [mem_singleton.mp h'];exact hr2_bd
 have hB1_tot:1+w+(r1::ₘ{r2}).sum+Bp1.sum=d:=by
   rw [← hBp_res,sum_add] at hB_sum;omega
 have hC1_tot:v+(0:Multiset ℕ).sum+Cp0.sum=d:=by
   simp only [sum_zero,add_zero];exact hC_sum
 have hep_p:=_a2 (f1:=p) (f2:=q) (B_res:=r1::ₘ{r2}) (C_res:=0) hp3 (by omega) hs2 hd_eq hw3 hv3
   hLb_bd hLc_bd hLb_sum hLc_sum hBC1 (by simp only [card_cons,card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_cons,sum_singleton,sum_zero,card_cons,card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_cons,sum_singleton,sum_zero,card_cons,card_singleton,card_zero];omega)
 rcases _B (f1:=p) (f2:=q) (B_res:=r1::ₘ{r2}) (C_res:=0) hsort_b hsort_c hp3 (by omega) hs2 hd_eq hw3 hv3 hwv7
     (by simp only [card_cons,card_singleton,card_zero,sum_cons,sum_singleton,sum_zero];omega)
     hLb_bd hLc_bd hLb_sum hLc_sum hBC1 (by simp only [card_cons,card_singleton,card_zero];omega) hep_p.1 hep_p.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k2,hk2B,hkc2_pos,hkc2_le,hj2_p,hj2_q⟩
 · rw [← hBp_res,show Cp0=0+Cp0 by simp]
   exact _p (f1:=p) (f2:=q) hp3 (by omega) hd_eq hw3 hv3 hwv7
     (by simp) hnodup_res (by simp) nodup_zero hres_bd (fun _ hy => by simp at hy)
     (by simp only [card_cons,card_singleton,card_zero,sum_cons,sum_singleton,sum_zero];omega)
     hBp1_bd hCp_bd hB1_tot hC1_tot (by rw [← hLb_len,← hLc_len];exact hBC1)
     (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_singleton_self _))))
     hnodiv_12 (by rw [← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
 have hep_q:=_a2 (f1:=q) (f2:=p) (B_res:=r1::ₘ{r2}) (C_res:=0) (by omega) hp3 hs2 (by omega) hw3 hv3
   hLb_bd hLc_bd hLb_sum hLc_sum (by omega) (by simp only [card_cons,card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_cons,sum_singleton,sum_zero,card_cons,card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_cons,sum_singleton,sum_zero,card_cons,card_singleton,card_zero];omega)
 rcases _B (f1:=q) (f2:=p) (B_res:=r1::ₘ{r2}) (C_res:=0) hsort_b hsort_c (by omega) hp3 hs2 (by omega) hw3 hv3 hwv7
     (by simp only [card_cons,card_singleton,card_zero,sum_cons,sum_singleton,sum_zero];omega)
     hLb_bd hLc_bd hLb_sum hLc_sum (by omega) (by simp only [card_cons,card_singleton,card_zero];omega) hep_q.1 hep_q.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k1,hk1B,hkc1_pos,hkc1_le,hj1_p,hj1_q⟩
 · have hswap:=_p (f1:=q) (f2:=p) (B_res:=r1::ₘ{r2}) (C_res:=0) (by omega) hp3 (show q+p+s=d by omega) hw3 hv3 hwv7
     (by simp) hnodup_res (by simp) nodup_zero hres_bd (fun _ hy => by simp at hy)
     (by simp only [card_cons,card_singleton,card_zero,sum_cons,sum_singleton,sum_zero];omega)
     hBp1_bd hCp_bd hB1_tot hC1_tot (by rw [← hLb_len,← hLc_len,add_comm q p];exact hBC1)
     (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_singleton_self _))))
     hnodiv_12 (by rw [← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
   rcases hswap with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],by rwa [hBp_res] at hfy,by simpa using hfz,hxyz,htr⟩
 have ⟨hLc0_lt_v,hw_lt_v,hr1_not_Bp1⟩:=_c4 hv3 hr1_bd hr2_bd hr1_lt hv_ge
   hBp1_bd hCp_bd
   (by change 1+w+r1+r2+Lb.sum=d;simp only [sum_cons,sum_singleton] at hLb_sum;clear * - hLb_sum;omega)
   (by change v+Lc.sum=d;simp only [sum_zero,add_zero] at hLc_sum;exact hLc_sum)
   (by change Lb.length+Lc.length=p+q - 5;simp only [card_cons,card_singleton,card_zero] at hBC1;clear * - hBC1;omega)
   hCgcd hC_dvd2 hk1B hkc1_pos hkc1_le hj1_p hj1_q hk2B hkc2_pos hkc2_le hj2_p hj2_q
 set Bp_s:=r2::ₘBp1
 have hr1_not_Bps:r1 ∉ Bp_s:=fun h => by
   rcases mem_cons.mp h with h1 | h2;omega;exact hr1_not_Bp1 h2
 have hBps_bd : ∀ x ∈ Bp_s,2≤ x∧x≤ w:=fun x hx => hBp_bd x (hBp_sp ▸ mem_cons_of_mem hx)
 exact _bB hp3 hpq hs2 hd_eq hw3 hv3 hw_lt_v hwv7 hr1_bd hr1_lt
   hBp_sp (mem_cons_self _ _) hr1_not_Bps hBps_bd hCp_bd hB_sum hC_sum hBC hr1_min
   hC_dvd2 hC_ge3r1 hLc0_lt_v

private lemma _b5 {w v r1 d2 f2' extra : ℕ} {Bp0 Cp_s B2 C2_rem:Multiset ℕ}
   (hr1_2:2≤ r1)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCps_bd : ∀ y ∈ Cp_s,2≤ y∧y≤ v)
   (hr1_min : ∀ z ∈ Bp0+(r1::ₘCp_s),r1≤ z)
   (hr1_not_Cps:r1 ∉ Cp_s) (hB_ge3r1 : ∀ x ∈ Bp0,3 * r1≤ x)
   (hBle:B2≤ Bp0) (hCle:C2_rem≤ Cp_s) (hBne:B2≠ 0)
   (hsumC:r1+C2_rem.sum≤ d2)
   (hsumB:B2.sum≤ d2) (hf2':B2.card+1+C2_rem.card=f2') :
   (B2+(extra::ₘr1::ₘC2_rem)).gcd * f2'≤ d2:=by
 rw [add_comm]
 exact _aD hr1_2 hCps_bd hBp_bd
   (fun z hz => hr1_min z (add_comm (r1::ₘCp_s) Bp0 ▸ hz))
   hr1_not_Cps hB_ge3r1 hCle hBle hBne hsumC hsumB (by omega)

private lemma _c7 {d f1 f2 w v r1 k v2 : ℕ} {Bp0 Cp_s B1 B2_rem C2_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hr1_2:2≤ r1)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCps_bd : ∀ y ∈ Cp_s,2≤ y∧y≤ v)
   (hr1_min : ∀ z ∈ Bp0+(r1::ₘCp_s),r1≤ z)
   (hr1_not_Cps:r1 ∉ Cp_s) (hB_ge3r1 : ∀ x ∈ Bp0,3 * r1≤ x)
   (hB_sum:1+w+Bp0.sum=d)
   (hBC_f:Bp0.card+Cp_s.card+(0:Multiset ℕ).card+({r1}:Multiset ℕ).card=f1+f2 - 3)
   (hkf:k≤ f1 - 2) (hkcC:f1 - 2 - k≤ Cp_s.card)
   (hBsp:Bp0=B1+B2_rem) (hB1c:B1.card=k)
   (hCle:C2_rem≤ Cp_s) (hv2:2≤ v2)
   (hCs:v2+({r1}:Multiset ℕ).sum+C2_rem.sum=d - (w+B1.sum))
   (hCc:C2_rem.card=Cp_s.card - (f1 - 2 - k)) :
   ((0+B2_rem)+((v2 - 1)::ₘ({r1}+C2_rem))).gcd * (f2 - 1)≤ d - (w+B1.sum) - 1:=by
 have hBle:B2_rem≤ Bp0:=hBsp ▸ le_add_left _ _
 have hB2c:k+B2_rem.card=Bp0.card:=by
   have:=congrArg Multiset.card hBsp;simp only [card_add,hB1c] at this;omega
 have hB2s:B2_rem.sum+B1.sum=Bp0.sum:=by
   have:=congrArg Multiset.sum hBsp;simp only [sum_add] at this;omega
 have hBne:B2_rem≠ 0:=by
   intro h0;have:=congrArg Multiset.sum h0;simp only [sum_zero] at this;simp only [sum_singleton] at hCs;omega
 have hcomm:(0+B2_rem)+((v2 - 1)::ₘ({r1}+C2_rem))=B2_rem+((v2 - 1)::ₘr1::ₘC2_rem):=by
   simp only [zero_add,← singleton_add]
 rw [hcomm]
 exact _b5 hr1_2 hBp_bd hCps_bd hr1_min hr1_not_Cps hB_ge3r1 hBle hCle hBne
   (by simp only [sum_singleton] at hCs;omega) (by omega)
   (by simp only [card_singleton,card_zero] at hBC_f;omega)

private lemma _c6 {d f1 f2 w v r1 k w2 : ℕ} {Bp0 Cp_s C1 C2_rem B2_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hv3:3≤ v) (hr1_2:2≤ r1)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCps_bd : ∀ y ∈ Cp_s,2≤ y∧y≤ v)
   (hr1_min : ∀ z ∈ Bp0+(r1::ₘCp_s),r1≤ z)
   (hr1_not_Cps:r1 ∉ Cp_s) (hB_ge3r1 : ∀ x ∈ Bp0,3 * r1≤ x)
   (hCs_tot:v+({r1}:Multiset ℕ).sum+Cp_s.sum=d)
   (hBC_f:Bp0.card+Cp_s.card+(0:Multiset ℕ).card+({r1}:Multiset ℕ).card=f1+f2 - 3)
   (hkB:k≤ Bp0.card) (hkf:k≤ f1 - 2)
   (hCsp:Cp_s=C1+C2_rem) (hC1c:C1.card=f1 - 2 - k)
   (hBle:B2_rem≤ Bp0) (hw2:2≤ w2)
   (hBs:w2+(0:Multiset ℕ).sum+B2_rem.sum=d - ((v - 1)+C1.sum))
   (hBc:B2_rem.card=Bp0.card - k) :
   (((w2 - 1)::ₘ(0+B2_rem))+({r1}+C2_rem)).gcd * (f2 - 1)≤ d - ((v - 1)+C1.sum) - 1:=by
 have hCle:C2_rem≤ Cp_s:=hCsp ▸ le_add_left _ _
 have hC2c:(f1 - 2 - k)+C2_rem.card=Cp_s.card:=by
   have:=congrArg Multiset.card hCsp;simp only [card_add,hC1c] at this;omega
 have hC2s:C2_rem.sum+C1.sum=Cp_s.sum:=by
   have:=congrArg Multiset.sum hCsp;simp only [sum_add] at this;omega
 by_cases hB0:B2_rem=0
 · rw [hB0,zero_add]
   have hf2_eq:1+C2_rem.card=f2 - 1:=by
     simp only [hB0,card_zero] at hBc;simp only [card_singleton,card_zero] at hBC_f;omega
   set g:=({w2 - 1}+({r1}+C2_rem)).gcd
   have hge_g : ∀ y ∈ ({r1}:Multiset ℕ)+C2_rem,g≤ y:=fun y hy =>
     _ay (by rcases mem_add.mp hy with h1 | h2;rw [mem_singleton.mp h1];omega;have:=(hCps_bd y (mem_of_le hCle h2)).1;omega)
       (gcd_dvd (mem_add.mpr (Or.inr hy)))
   have hmul:=_b hge_g;simp only [card_add,card_singleton,sum_add,sum_singleton] at hmul
   have hC2_eq:r1+C2_rem.sum=d - ((v - 1)+C1.sum) - 1:=by
     simp only [sum_singleton] at hCs_tot;omega
   rw [← hf2_eq];change g * (1+C2_rem.card)≤ d - ((v - 1)+C1.sum) - 1;nlinarith only [hmul,hC2_eq]
 · have hcomm:((w2 - 1)::ₘ(0+B2_rem))+({r1}+C2_rem)=B2_rem+((w2 - 1)::ₘr1::ₘC2_rem):=by
     simp only [zero_add,← singleton_add];abel
   rw [hcomm]
   exact _b5 hr1_2 hBp_bd hCps_bd hr1_min hr1_not_Cps hB_ge3r1 hBle hCle hB0
     (by simp only [sum_singleton] at hCs_tot;omega)
     (by simp only [sum_zero] at hBs;omega)
     (by simp only [card_singleton,card_zero] at hBC_f;omega)

private lemma _bi {d f1 f2 s w v r1 k : ℕ} {Bp0 Cp_s:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hdf:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v)
   (hr1_bd:2≤ r1∧r1≤ v) (hr1_le_w3:r1≤ w - 3) (hr1_le_v2:r1≤ v - 2)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCps_bd : ∀ y ∈ Cp_s,2≤ y∧y≤ v)
   (hr1_min : ∀ z ∈ Bp0+(r1::ₘCp_s),r1≤ z)
   (hr1_not_Cps:r1 ∉ Cp_s) (hB_ge3r1 : ∀ x ∈ Bp0,3 * r1≤ x)
   (hB_sum:1+w+Bp0.sum=d)
   (hCs_tot:v+({r1}:Multiset ℕ).sum+Cp_s.sum=d)
   (hBC_f:Bp0.card+Cp_s.card+(0:Multiset ℕ).card+({r1}:Multiset ℕ).card=f1+f2 - 3)
   (hkB:k≤ Bp0.card) (hkf:k≤ f1 - 2) (hkcC:f1 - 2 - k≤ Cp_s.card)
   (heq:w+_a (Bp0.sort (· ≤ ·)) k=(v - 1)+_a (Cp_s.sort (· ≤ ·)) (f1 - 2 - k))
   (hmin_le:(w+_a (Bp0.sort (· ≤ ·)) k)+f2+1≤ d) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(0+Bp0)∧fullCycleType z=v::ₘ({r1}+Cp_s) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp0.sort (· ≤ ·)
 set Lc_s:=Cp_s.sort (· ≤ ·)
 set kc:=f1 - 2 - k with hkc_def;set T:=w+_a Lb k with hT_def;change T+f2+1≤ d at hmin_le
 have hLb_len:Lb.length=Bp0.card:=length_sort (· ≤ ·)
 have hLcs_len:Lc_s.length=Cp_s.card:=length_sort (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLcs_bd : ∀ y ∈ Lc_s,2≤ y∧y≤ v:=fun y hy => hCps_bd y ((mem_sort (· ≤ ·)).mp hy)

 rcases _n Bp0 k hkB with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,_⟩;rcases _n Cp_s kc hkcC with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,_⟩;change B1.sum=_a Lb k at hB1s;change C1.sum=_a Lc_s kc at hC1s;set B2:=(0:Multiset ℕ)+B2_rem;set C2:=({r1}:Multiset ℕ)+C2_rem
 have hB2_sum:B2.sum=d - T - 1:=by
   have h1:=congrArg Multiset.sum hBsp;simp only [sum_add] at h1;simp only [B2,zero_add];clear * - h1 hB_sum hB1s hT_def;omega
 have hC2_sum:C2.sum=d - T - 1:=by
   have h2:=congrArg Multiset.sum hCsp;simp only [sum_add] at h2;simp only [C2,sum_add,sum_singleton] at hCs_tot ⊢;clear * - h2 hCs_tot hC1s heq hv3 hT_def;omega
 have hB2_ne:B2≠ 0:=by
   intro h0;have h0s:=congrArg Multiset.sum h0;simp only [sum_zero] at h0s;clear * - h0s hB2_sum hmin_le hf2;omega
 have hd1_f1:f1≤ T - r1:=by
   have h2b:=_f (L:=Lb) (k:=k) (fun x hx => (hLb_bd x hx).1) (by clear * - hkB hLb_len;omega)
   have h2c:=_f (L:=Lc_s) (k:=kc) (fun y hy => (hLcs_bd y hy).1) (by clear * - hkcC hLcs_len hkc_def;omega)
   clear * - h2b h2c hT_def heq hr1_le_w3 hr1_le_v2 hw3 hv3 hkf hkc_def hf1;omega
 have hmt:_g (d - T - 1) B2 C2:=by
   apply _l _ rfl hB2_ne (by simp [C2])
     (fun x hx => by rw [show B2=B2_rem by simp [B2]] at hx
                     have:=(hBp_bd x (hBsp ▸ mem_add.mpr (Or.inr hx))).1;omega)
     (fun y hy => by rcases mem_add.mp hy with h1 | h2
                     · rw [mem_singleton.mp h1];omega
                     · have:=(hCps_bd y (hCsp ▸ mem_add.mpr (Or.inr h2))).1;omega)
     hB2_sum hC2_sum
   set g:=(B2+C2).gcd
   have hcomm:B2+C2=B2_rem+(r1::ₘC2_rem):=by simp [B2,C2]
   have hgr1:g ∣ r1:=gcd_dvd (by rw [hcomm];exact mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have hg_eq:(B2_rem+(r1::ₘr1::ₘC2_rem)).gcd=g:=by
     have h1':B2_rem+(r1::ₘr1::ₘC2_rem)=r1::ₘ(B2+C2):=by rw [hcomm];simp only [← singleton_add];abel
     rw [h1',Multiset.gcd_cons];exact Nat.gcd_eq_right hgr1
   have h1:g * (B2_rem.card+1+C2_rem.card)≤ d - T - 1:=by
     rw [← hg_eq]
     exact _b5 hr1_bd.1 hBp_bd hCps_bd hr1_min hr1_not_Cps hB_ge3r1
       (hBsp ▸ le_add_left _ _) (hCsp ▸ le_add_left _ _) (by simpa [B2] using hB2_ne)
       (by simpa [C2] using le_of_eq hC2_sum)
       (by simpa [B2] using le_of_eq hB2_sum) rfl
   have hcard_le:B2.card+C2.card - 1≤ B2_rem.card+1+C2_rem.card:=by
     simp only [B2,C2,card_add,card_singleton,card_zero];omega
   exact le_trans (Nat.mul_le_mul_left g hcard_le) h1
 exact _al hf1 hf2 hdf hBp_bd hCps_bd hBC_f hBsp hCsp hB1c hC1c hkf
   (by rw [hB1s,hC1s];exact heq) (by rw [hB1s];exact hmin_le)
   (by omega) (by omega) hr1_le_v2 (by omega)
   (by rw [hB1s];exact _G (by omega) (by omega)
         (mem_add.mpr (Or.inl (mem_singleton_self _))) hmt)

private lemma _ax {d f1 f2 s w v r1 k : ℕ} {Bp0 Cp_s:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hdf:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v)
   (hr1_bd:2≤ r1∧r1≤ v) (hr1_le_w3:r1≤ w - 3) (hr1_le_v2:r1≤ v - 2)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCps_bd : ∀ y ∈ Cp_s,2≤ y∧y≤ v)
   (hr1_min : ∀ z ∈ Bp0+(r1::ₘCp_s),r1≤ z)
   (hr1_not_Cps:r1 ∉ Cp_s) (hB_ge3r1 : ∀ x ∈ Bp0,3 * r1≤ x)
   (hB_sum:1+w+Bp0.sum=d)
   (hCs_tot:v+({r1}:Multiset ℕ).sum+Cp_s.sum=d)
   (hBC_f:Bp0.card+Cp_s.card+(0:Multiset ℕ).card+({r1}:Multiset ℕ).card=f1+f2 - 3)
   (hkB:k≤ Bp0.card) (hkf:k≤ f1 - 2) (hkcC:f1 - 2 - k≤ Cp_s.card)
   (hov:max (max (2+_e (Bp0.sort (· ≤ ·)) k) (1+_e (Cp_s.sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
     min (min (w+_a (Bp0.sort (· ≤ ·)) k) ((v - 1)+_a (Cp_s.sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(0+Bp0)∧fullCycleType z=v::ₘ({r1}+Cp_s) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp0.sort (· ≤ ·)
 set Lc_s:=Cp_s.sort (· ≤ ·)
 set kc:=f1 - 2 - k with hkc_def
 have hLb_len:Lb.length=Bp0.card:=length_sort (· ≤ ·)
 have hLcs_len:Lc_s.length=Cp_s.card:=length_sort (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLcs_bd : ∀ y ∈ Lc_s,2≤ y∧y≤ v:=fun y hy => hCps_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hBs_tot:1+w+(0:Multiset ℕ).sum+Bp0.sum=d:=by simp only [sum_zero,add_zero];exact hB_sum
 have hmin_le:min (w+_a Lb k) ((v - 1)+_a Lc_s kc)+f2+1≤ d:=by
   have hcomp_b:=_d Lb (k:=Lb.length - k) (by omega)
   rw [show Lb.length - (Lb.length - k)=k by omega] at hcomp_b
   have hcomp_c:=_d Lc_s (k:=Lc_s.length - kc) (by omega)
   rw [show Lc_s.length - (Lc_s.length - kc)=kc by omega] at hcomp_c
   have h2c:=_M (L:=Lc_s) (k:=Lc_s.length - kc) (fun y hy => (hLcs_bd y hy).1) (by omega)
   have h6b:(Lb.length - k) * 3≤ _e Lb (Lb.length - k):=by
     have h1 : ∀ x ∈ Lb.take (Lb.length - k),3≤ x:=fun x hx => by
       have:=hB_ge3r1 x ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx));omega
     have hlen:=List.length_take_of_le (show Lb.length - k≤ Lb.length by omega)
     have hs : ∀ L:List ℕ,(∀ x ∈ L,3≤ x)→ L.length * 3≤ L.sum:=by
       intro L;induction L with | nil => intro _;simp | cons a tl ih =>
         intro h;simp only [List.sum_cons,List.length_cons];have ha:=h a List.mem_cons_self;have ht:=ih (fun x hx => h x (List.mem_cons_of_mem _ hx));omega
     have h1':=hs _ h1;rw [hlen] at h1';exact h1'
   have hLb_s:Lb.sum=Bp0.sum:=by rw [← sum_coe,sort_eq]
   have hLcs_s:Lc_s.sum=Cp_s.sum:=by rw [← sum_coe,sort_eq]
   simp only [sum_singleton,card_singleton,card_zero] at hCs_tot hBC_f;clear * - hcomp_b hcomp_c h2c h6b hLb_s hLcs_s hLb_len hLcs_len hB_sum hCs_tot hBC_f hr1_bd hkB hkf hkcC hf1 hf2 hv3 hkc_def
   by_cases hk_lt:k < Lb.length
   · omega
   · omega
 rcases lt_trichotomy (w+_a Lb k) ((v - 1)+_a Lc_s kc) with hlt | heq | hgt
 · rcases _n Bp0 k hkB with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,_⟩;change B1.sum=_a Lb k at hB1s
   have hB2_ne:(0:Multiset ℕ)+B2_rem≠ 0:=by
     intro h0;have h0s:=congrArg Multiset.sum h0;simp only [sum_add,sum_zero] at h0s;have hBs:=congrArg Multiset.sum hBsp;simp only [sum_add] at hBs;clear * - h0s hBs hB1s hB_sum hmin_le hlt hf2;omega
   exact _P hf1 hf2 hdf hw3 hv3
     (fun _ hx => by simp at hx) (fun y hy => by rw [mem_singleton.mp hy];exact hr1_bd.1)
     hBp_bd hCps_bd hBs_tot hCs_tot hBC_f hBsp hB1c hkf hkcC hB2_ne
     (by clear * - hmin_le hlt hB1s;omega)
     (by change 1+_e Lc_s kc≤ w+B1.sum;clear * - hov hB1s;omega)
     (by clear * - hov hB1s;omega)
     (by change w+B1.sum < (v - 1)+_a Lc_s kc;clear * - hlt hB1s;omega)
     (fun C2_rem v2 hCle hv2 hCs hCc =>
       _c7 hf1 hf2 hr1_bd.1 hBp_bd hCps_bd hr1_min hr1_not_Cps hB_ge3r1
         hB_sum hBC_f hkf hkcC hBsp hB1c hCle hv2 hCs hCc)
 · exact _bi hf1 hf2 hdf hw3 hv3 hr1_bd hr1_le_w3 hr1_le_v2
     hBp_bd hCps_bd hr1_min hr1_not_Cps hB_ge3r1 hB_sum hCs_tot hBC_f hkB hkf hkcC heq
     (by change (w+_a Lb k)+f2+1≤ d;clear * - hmin_le heq;omega)
 · rcases _n Cp_s kc hkcC with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,_⟩;change C1.sum=_a Lc_s kc at hC1s
   exact _a1 hf1 hf2 hdf hw3 hv3
     (fun _ hx => by simp at hx) (fun y hy => by rw [mem_singleton.mp hy];exact hr1_bd.1)
     hBp_bd hCps_bd hBs_tot hCs_tot hBC_f hCsp hkB hkf hC1c (by simp)
     (by clear * - hmin_le hgt hC1s;omega)
     (by change 2+_e Lb k≤ (v - 1)+C1.sum;clear * - hov hC1s;omega)
     (by clear * - hov hC1s;omega)
     (by change (v - 1)+C1.sum < w+_a Lb k;clear * - hgt hC1s;omega)
     (fun B2_rem w2 hBle hw2 _ hBs hBc =>
       _c6 hf1 hf2 hv3 hr1_bd.1 hBp_bd hCps_bd hr1_min hr1_not_Cps hB_ge3r1
         hCs_tot hBC_f hkB hkf hCsp hC1c hBle hw2 hBs hBc)

private lemma _aH {d p q s w v r1 r2 : ℕ} {Bp0 Cp0 Cp1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hr1_bd:2≤ r1∧r1≤ v) (hw_ge:2 * r2≤ w) (hr1_lt:r1 < r2)
   (hCp_sp:Cp0=r1::ₘr2::ₘCp1) (hCp1_card:1≤ Cp1.card)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hr1_min : ∀ z ∈ Bp0+Cp0,r1≤ z)
   (hB_ge3r1 : ∀ x ∈ Bp0,3 * r1≤ x)
   (hr2_lt_Lc0:r2 < (Cp1.sort (· ≤ ·))[0]'(by rw [length_sort];omega)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp0.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 set Cp_s:=r2::ₘCp1
 set Lc_s:=Cp_s.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp0 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hsort_cs:Lc_s.Pairwise (· ≤ ·):=pairwise_sort Cp_s (· ≤ ·)
 have hLb_len:Lb.length=Bp0.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLcs_len:Lc_s.length=Cp_s.card:=length_sort (· ≤ ·)
 have hCps_card:Cp_s.card=Cp1.card+1:=by simp [Cp_s]
 have hCp_s_eq:Cp0=r1::ₘCp_s:=hCp_sp
 have hCps_sum:r1+Cp_s.sum=Cp0.sum:=by
   have h:=congrArg Multiset.sum hCp_s_eq;simp only [sum_cons] at h;omega
 have hCps_card':Cp_s.card+1=Cp0.card:=by
   have h:=congrArg Multiset.card hCp_s_eq;simp only [card_cons] at h;omega
 have hr2_lt_Lc0':r2 < Lc[0]'(by omega):=hr2_lt_Lc0
 have hCps_gt : ∀ y ∈ Cp_s,r1 < y:=fun y hy => by
   rcases mem_cons.mp hy with rfl | hy1
   · exact hr1_lt
   · have hmem:y ∈ Lc:=(mem_sort (· ≤ ·)).mpr hy1
     rcases mem_iff_getElem.mp hmem with ⟨i,hi,rfl⟩
     have hle:Lc[0]'(by omega)≤ Lc[i]'hi:=by
       by_cases hi0:i=0;subst hi0;exact le_rfl
       exact pairwise_iff_getElem.mp hsort_c 0 i (by omega) hi (by omega)
     omega
 have hr1_not_Cps:r1 ∉ Cp_s:=fun h => by have:=hCps_gt r1 h;omega
 have hCps_bd : ∀ y ∈ Cp_s,2≤ y∧y≤ v:=fun y hy => hCp_bd y (hCp_s_eq ▸ mem_cons_of_mem hy)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLcs_bd : ∀ y ∈ Lc_s,2≤ y∧y≤ v:=fun y hy => hCps_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hLc_pos:0 < Lc.length:=by omega
 have hLc0_le_v:Lc[0]'hLc_pos≤ v :=
   (hCp_bd _ (hCp_sp ▸ mem_cons_of_mem (mem_cons_of_mem ((mem_sort (· ≤ ·)).mp (getElem_mem hLc_pos))))).2
 have hr1_le_w3:r1≤ w - 3:=by clear * - hw_ge hr1_lt hr1_bd;omega
 have hr1_le_v2:r1≤ v - 2:=by clear * - hr1_lt hr2_lt_Lc0' hLc0_le_v;omega
 have hLb_sum:1+w+(0:Multiset ℕ).sum+Lb.sum=d:=by
   have h1:Lb.sum=Bp0.sum:=by rw [← sum_coe,sort_eq]
   simp only [sum_zero,add_zero];omega
 have hCs_tot:v+({r1}:Multiset ℕ).sum+Cp_s.sum=d:=by
   simp only [sum_singleton];omega
 have hLcs_sum:v+({r1}:Multiset ℕ).sum+Lc_s.sum=d:=by
   have h1:Lc_s.sum=Cp_s.sum:=by rw [← sum_coe,sort_eq]
   simp only [sum_singleton];omega
 have hBC_s:Lb.length+Lc_s.length+(0:Multiset ℕ).card+({r1}:Multiset ℕ).card=p+q - 3:=by
   simp only [card_singleton,card_zero];omega
 have hr1_min' : ∀ z ∈ Bp0+(r1::ₘCp_s),r1≤ z:=fun z hz => hr1_min z (hCp_s_eq ▸ hz)
 have hep_sp:=_a2 (f1:=p) (f2:=q) (B_res:=0) (C_res:={r1}) hp3 (by omega) hs2 hd_eq hw3 hv3
   hLb_bd hLcs_bd hLb_sum hLcs_sum hBC_s (by simp only [card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_singleton,sum_zero,card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_singleton,sum_zero,card_singleton,card_zero];omega)
 rcases _B (f1:=p) (f2:=q) (B_res:=0) (C_res:={r1}) hsort_b hsort_cs hp3 (by omega) hs2 hd_eq hw3 hv3 hwv7
     (by simp only [card_singleton,card_zero,sum_singleton,sum_zero];omega)
     hLb_bd hLcs_bd hLb_sum hLcs_sum hBC_s (by simp only [card_singleton,card_zero];omega) hep_sp.1 hep_sp.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨ks2,hks2B,hkcs2_pos,hkcs2_le,hjs2_p,hjs2_q⟩
 · have hres:=_ax (f1:=p) (f2:=q) hp3 (by omega) hd_eq hw3 hv3
     hr1_bd hr1_le_w3 hr1_le_v2 hBp_bd hCps_bd hr1_min' hr1_not_Cps hB_ge3r1 hB_sum hCs_tot
     (by rw [← hLb_len,← hLcs_len];exact hBC_s) (by rw [← hLb_len];exact hkB) hkf (by rw [← hLcs_len];exact hkcC) hov
   rcases hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,hfx,by simpa using hfy,by rw [hCp_s_eq,← singleton_add];exact hfz,hxyz,htr⟩
 have hqp_d:q+p+s=d:=by clear * - hd_eq;omega
 have hBC_s_q:Lb.length+Lc_s.length+(0:Multiset ℕ).card+({r1}:Multiset ℕ).card=q+p - 3:=by
   rw [add_comm q p];exact hBC_s
 have hep_sq:=_a2 (f1:=q) (f2:=p) (B_res:=0) (C_res:={r1}) (by clear * - hp3 hpq;omega) hp3 hs2 hqp_d hw3 hv3
   hLb_bd hLcs_bd hLb_sum hLcs_sum hBC_s_q (by simp only [card_singleton,card_zero];clear * - hp3 hpq;omega)
   (fun _ => by simp only [sum_singleton,sum_zero,card_singleton,card_zero];clear * - hr1_bd hw3 hr1_le_w3;omega)
   (fun _ => by simp only [sum_singleton,sum_zero,card_singleton,card_zero];clear * - hr1_bd hw3 hv3 hp3 hr1_le_w3;omega)
 rcases _B (f1:=q) (f2:=p) (B_res:=0) (C_res:={r1}) hsort_b hsort_cs (by clear * - hp3 hpq;omega) hp3 hs2 hqp_d hw3 hv3 hwv7
     (by simp only [card_singleton,card_zero,sum_singleton,sum_zero];clear * - hr1_bd;omega)
     hLb_bd hLcs_bd hLb_sum hLcs_sum hBC_s_q (by simp only [card_singleton,card_zero];clear * - hp3 hpq;omega) hep_sq.1 hep_sq.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨ks1,hks1B,hkcs1_pos,hkcs1_le,hjs1_p,hjs1_q⟩
 · have hres:=_ax (f1:=q) (f2:=p) (by clear * - hp3 hpq;omega) hp3 hqp_d hw3 hv3
     hr1_bd hr1_le_w3 hr1_le_v2 hBp_bd hCps_bd hr1_min' hr1_not_Cps hB_ge3r1 hB_sum hCs_tot
     (by rw [← hLb_len,← hLcs_len];exact hBC_s_q) (by rw [← hLb_len];exact hkB) hkf (by rw [← hLcs_len];exact hkcC) hov
   rcases hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],by simpa using hfy,by rw [hCp_s_eq,← singleton_add];exact hfz,hxyz,htr⟩
 exact False.elim (_bn hsort_b hsort_cs hw3 hv3 hr1_bd.1 (by clear * - hr1_bd hr1_le_v2 hw3;omega)
   (fun x hx => (hLb_bd x hx).2) (fun y hy => (hLcs_bd y hy).2)
   (by simp only [sum_zero,add_zero] at hLb_sum;exact hLb_sum)
   (by simp only [sum_singleton] at hLcs_sum;exact hLcs_sum)
   (by simp only [card_singleton,card_zero] at hBC_s;clear * - hBC_s;omega)
   hks1B hkcs1_pos hkcs1_le hjs1_p hjs1_q hks2B hkcs2_pos hkcs2_le hjs2_p hjs2_q)

private lemma _cb {d p q w v r1 r2 k1 k2 : ℕ} {Bp0 Cp1:Multiset ℕ}
   (hv3:3≤ v) (hr1_bd:2≤ r1∧r1≤ v)
   (hr1_lt:r1 < r2) (hw_ge:2 * r2≤ w) (hCp1_card:1≤ Cp1.card)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v)
   (hLb_sum:1+w+(Bp0.sort (· ≤ ·)).sum=d)
   (hLc_sum:v+r1+r2+(Cp1.sort (· ≤ ·)).sum=d)
   (hBC1:(Bp0.sort (· ≤ ·)).length+(Cp1.sort (· ≤ ·)).length=p+q - 5)
   (hk1B:k1 < (Bp0.sort (· ≤ ·)).length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ (Cp1.sort (· ≤ ·)).length)
   (hj1_p:w+_a (Bp0.sort (· ≤ ·)) k1 < 1+_e (Cp1.sort (· ≤ ·)) (q - 2 - k1))
   (hj1_q:(v - 1)+_a (Cp1.sort (· ≤ ·)) (q - 2 - k1 - 1) < 2+_e (Bp0.sort (· ≤ ·)) (k1+1))
   (hk2B:k2 < (Bp0.sort (· ≤ ·)).length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ (Cp1.sort (· ≤ ·)).length)
   (hj2_p:w+_a (Bp0.sort (· ≤ ·)) k2 < 1+_e (Cp1.sort (· ≤ ·)) (p - 2 - k2))
   (hj2_q:(v - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - k2 - 1) < 2+_e (Bp0.sort (· ≤ ·)) (k2+1)) :
   r2 < (Cp1.sort (· ≤ ·))[0]'(by rw [length_sort];omega):=by
 set Lb:=Bp0.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp0 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 set B:=Lb.length;set C:=Lc.length;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2
 have hsum_idx:(k1+k2)+(kc1+kc2)=B+C+1:=by omega
 have hnot_ge_B : ¬ (B≤ k1+k2):=by
   intro hge
   have hmax_b:Lb.sum≤ _a Lb k1+_a Lb k2:=by
     have h1:=_a3 Lb (show Lb.length - k2≤ k1 by omega)
     have h2:=_i hsort_b (k:=k2) (by omega)
     have h3:=_d Lb (k:=k2) (by omega);omega
   have hmin_c:_e Lc kc1+_e Lc kc2≤ Lc.sum+v:=by
     have h1:=_aq Lc (show kc1 - 1≤ Lc.length - kc2 by omega)
     have h2:_e Lc kc1≤ _e Lc (kc1 - 1)+v:=by
       have htake:_e Lc ((kc1 - 1)+1)=_e Lc (kc1 - 1)+Lc[kc1 - 1]'(by omega):=by
         rw [_e,_e,List.take_succ_eq_append_getElem (by omega:kc1 - 1 < Lc.length),
           sum_append,List.sum_singleton]
       have hle:=(hLc_bd _ (getElem_mem (by omega:kc1 - 1 < Lc.length))).2
       conv_lhs => rw [show kc1=(kc1 - 1)+1 by omega,htake]
       omega
     have h3:=_i hsort_c (k:=kc2) (by omega)
     have h4:=_d Lc (k:=Lc.length - kc2) (by omega)
     rw [show Lc.length - (Lc.length - kc2)=kc2 by omega] at h4;omega
   omega
 have hnot_le_B2 : ¬ (k1+k2+2≤ B):=by
   intro hle
   have hmax_c:Lc.sum≤ _a Lc (kc1 - 1)+_a Lc (kc2 - 1):=by
     have h1:=_a3 Lc (show Lc.length - (kc2 - 1)≤ kc1 - 1 by omega)
     have h2:=_i hsort_c (k:=kc2 - 1) (by omega)
     have h3:=_d Lc (k:=kc2 - 1) (by omega);omega
   have hmin_b:_e Lb (k1+1)+_e Lb (k2+1)≤ Lb.sum:=by
     have h1:=_aq Lb (show k1+1≤ Lb.length - (k2+1) by omega)
     have h2:=_i hsort_b (k:=k2+1) (by omega)
     have h3:=_d Lb (k:=Lb.length - (k2+1)) (by omega)
     rw [show Lb.length - (Lb.length - (k2+1))=k2+1 by omega] at h3;omega
   omega
 have hsum_B:k1+k2+1=B:=by omega
 have hmin_c2:=_aG hsort_c (a:=kc1) (b:=kc2) hkc1_le hkc2_le (by omega)
 have hmax_b_lo:Lb.sum≤ _a Lb k1+_a Lb k2+Lb[0]'(by omega):=by
   have h1:=_d Lb (k:=k1+1) (by omega)
   rw [show Lb.length - (k1+1)=k2 by omega] at h1
   have h2:=_Q hsort_b hk1B;omega
 have hb0_le:Lb[0]'(by omega)≤ w:=(hLb_bd _ (getElem_mem (by omega))).2
 have hc1_le:Lc[1]'(by omega)≤ v:=(hLc_bd _ (getElem_mem (by omega))).2
 change r2 < Lc[0]'(by omega)
 omega

private lemma _cg {d p q s w v r1 r2 : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hBp_card2:2≤ Bp0.card) (hCp_card3:3≤ Cp0.card)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hr1_min : ∀ z ∈ Bp0+Cp0,r1≤ z)
   (hr1_lt:r1 < r2) (hr1_ndvd : ¬ (r1 ∣ r2))
   (hr1_in:r1 ∈ Cp0) (hr2_in:r2 ∈ Cp0.erase r1)
   (hB_dvd1 : ∀ x ∈ Bp0,r1 ∣ x) (hB_dvd2 : ∀ x ∈ Bp0,r2 ∣ x) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 have hr1_bd:2≤ r1∧r1≤ v:=hCp_bd r1 hr1_in;have hr2_bd:2≤ r2∧r2≤ v:=hCp_bd r2 (mem_of_mem_erase hr2_in)
 have hB_ge2r2 : ∀ x ∈ Bp0,2 * r2≤ x:=fun x hx => by
   rcases hB_dvd2 x hx with ⟨m,rfl⟩;have hx2:=(hBp_bd _ hx).1
   have hm0:m≠ 0:=by intro h;subst h;omega
   have hm1:m≠ 1:=by intro h;subst h;rw [mul_one] at hx;exact hr1_ndvd (hB_dvd1 r2 hx)
   have hm2:2≤ m:=by omega
   nlinarith only [hm2,hr2_bd.1]
 have hB_ge3r1 : ∀ x ∈ Bp0,3 * r1≤ x:=fun x hx => by
   have h2r:=hB_ge2r2 x hx;rcases hB_dvd1 x hx with ⟨m,rfl⟩
   have:2 * r1 < r1 * m:=by omega
   have hm3:3≤ m:=by nlinarith only [this,hr1_bd.1]
   nlinarith only [hm3,hr1_bd.1]
 have hw_ge:2 * r2≤ w:=by
   have hne:Bp0≠ 0:=card_pos.mp (by omega)
   rcases exists_mem_of_ne_zero hne with ⟨x0,hx0⟩;have:=hB_ge2r2 x0 hx0;have:=(hBp_bd x0 hx0).2;omega
 set Cp1:=(Cp0.erase r1).erase r2
 have hCp_sp:Cp0=r1::ₘr2::ₘCp1:=by
   rw [cons_erase hr2_in,cons_erase hr1_in]
 have hCp_res:(r1::ₘ{r2})+Cp1=Cp0:=by
   rw [hCp_sp,cons_add,singleton_add]
 have hCp1_card:1≤ Cp1.card:=by
   have:=congrArg Multiset.card hCp_sp;simp only [card_cons] at this;omega
 have hnodiv_12 : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ (0:Multiset ℕ)+Bp0+((r1::ₘ{r2})+Cp1):=by
   intro g hg2 hg1 hg2d hmem;rw [zero_add,hCp_res] at hmem
   have hle1:g≤ r1:=Nat.le_of_dvd (by omega) hg1
   have hge1:r1≤ g:=hr1_min g hmem
   exact hr1_ndvd (show g=r1 by omega ▸ hg2d)
 set Lb:=Bp0.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp0 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_len:Lb.length=Bp0.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v:=fun y hy =>
   hCp_bd y (mem_of_mem_erase (mem_of_mem_erase hy))
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hLb_sum:1+w+(0:Multiset ℕ).sum+Lb.sum=d:=by
   have h1:Lb.sum=Bp0.sum:=by rw [← sum_coe,sort_eq]
   simp only [sum_zero,add_zero];omega
 have hLc_sum:v+(r1::ₘ{r2}).sum+Lc.sum=d:=by
   have h1:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
   have h2:=congrArg Multiset.sum hCp_sp;simp only [sum_cons] at h2;simp only [sum_cons,sum_singleton];omega
 have hBC1:Lb.length+Lc.length+(0:Multiset ℕ).card+(r1::ₘ{r2}).card=p+q - 3:=by
   have h2:=congrArg Multiset.card hCp_sp;simp only [card_cons] at h2;simp only [card_cons,card_singleton,card_zero];omega
 have hnodup_res:(r1::ₘ{r2}).Nodup :=
   Multiset.nodup_cons.mpr ⟨fun h => by rw [mem_singleton.mp h] at hr1_lt;omega,nodup_singleton _⟩
 have hres_bd : ∀ y ∈ (r1::ₘ{r2}),2≤ y∧y≤ v:=fun y hy => by
   rcases mem_cons.mp hy with rfl | h';exact hr1_bd;rw [mem_singleton.mp h'];exact hr2_bd
 have hB1_tot:1+w+(0:Multiset ℕ).sum+Bp0.sum=d:=by
   simp only [sum_zero,add_zero];exact hB_sum
 have hC1_tot:v+(r1::ₘ{r2}).sum+Cp1.sum=d:=by
   rw [← hCp_res,sum_add] at hC_sum;omega
 have hep_p:=_a2 (f1:=p) (f2:=q) (B_res:=0) (C_res:=r1::ₘ{r2}) hp3 (by omega) hs2 hd_eq hw3 hv3
   hLb_bd hLc_bd hLb_sum hLc_sum hBC1 (by simp only [card_cons,card_singleton,card_zero];omega)
   (fun _ => by simp only [sum_cons,sum_singleton,sum_zero,card_cons,card_singleton,card_zero];omega)
   (fun hlt => by simp only [sum_cons,sum_singleton,sum_zero,card_cons,card_singleton,card_zero];omega)
 rcases _B (f1:=p) (f2:=q) (B_res:=0) (C_res:=r1::ₘ{r2}) hsort_b hsort_c hp3 (by omega) hs2 hd_eq hw3 hv3 hwv7
     (by simp only [card_cons,card_singleton,card_zero,sum_cons,sum_singleton,sum_zero];omega)
     hLb_bd hLc_bd hLb_sum hLc_sum hBC1 (by simp only [card_cons,card_singleton,card_zero];omega) hep_p.1 hep_p.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k2,hk2B,hkc2_pos,hkc2_le,hj2_p,hj2_q⟩
 · rw [show Bp0=0+Bp0 by simp,← hCp_res]
   exact _p (f1:=p) (f2:=q) hp3 (by omega) hd_eq hw3 hv3 hwv7
     (by simp) nodup_zero (by simp) hnodup_res (fun _ hx => by simp at hx) hres_bd
     (by simp only [card_cons,card_singleton,card_zero,sum_cons,sum_singleton,sum_zero];omega)
     hBp_bd hCp1_bd hB1_tot hC1_tot (by rw [← hLb_len,← hLc_len];exact hBC1)
     (mem_add.mpr (Or.inr (mem_cons_self _ _)))
     (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_singleton_self _))))
     hnodiv_12 (by rw [← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
 by_cases hp3_eq:p=3
 · apply _aH hp3 hpq hs2 hd_eq hw3 hv3 hwv7 hr1_bd hw_ge hr1_lt hCp_sp hCp1_card
     hBp_bd hCp_bd hB_sum hC_sum hBC hr1_min hB_ge3r1
   have hk2_0:k2=0:=by clear * - hp3_eq hkc2_pos;omega
   have hkc2_1:p - 2 - k2=1:=by clear * - hp3_eq hk2_0;omega
   rw [hkc2_1,hk2_0] at hj2_p
   have hmax0:_a Lb 0=0:=by simp [_a]
   have hmin1:_e Lc 1=Lc[0]'(by omega):=by
     rw [_e,List.take_succ_eq_append_getElem (by omega:0 < Lc.length),List.take_zero,List.nil_append,List.sum_singleton]
   rw [hmax0,hmin1] at hj2_p
   change r2 < Lc[0]'(by omega)
   clear * - hj2_p hw_ge hr2_bd;omega
 · have hqp_d:q+p+s=d:=by clear * - hd_eq;omega
   have hBC1_q:Lb.length+Lc.length+(0:Multiset ℕ).card+(r1::ₘ{r2}).card=q+p - 3:=by
     rw [add_comm q p];exact hBC1
   have hep_q:=_a2 (f1:=q) (f2:=p) (B_res:=0) (C_res:=r1::ₘ{r2}) (by clear * - hp3 hpq;omega) hp3 hs2 hqp_d hw3 hv3
     hLb_bd hLc_bd hLb_sum hLc_sum hBC1_q (by simp only [card_cons,card_singleton,card_zero];clear * - hp3 hpq hp3_eq;omega)
     (fun _ => by simp only [sum_cons,sum_singleton,sum_zero,card_cons,card_singleton,card_zero];clear * - hr1_bd hr2_bd hw_ge hw3;omega)
     (fun _ => by simp only [sum_cons,sum_singleton,sum_zero,card_cons,card_singleton,card_zero];clear * - hr1_bd hr2_bd hw_ge hr1_lt hw3 hv3 hp3 hp3_eq;omega)
   rcases _B (f1:=q) (f2:=p) (B_res:=0) (C_res:=r1::ₘ{r2}) hsort_b hsort_c (by clear * - hp3 hpq;omega) hp3 hs2 hqp_d hw3 hv3 hwv7
       (by simp only [card_cons,card_singleton,card_zero,sum_cons,sum_singleton,sum_zero];clear * - hr1_bd hr2_bd hr1_lt;omega)
       hLb_bd hLc_bd hLb_sum hLc_sum hBC1_q (by simp only [card_cons,card_singleton,card_zero];clear * - hp3 hpq hp3_eq;omega) hep_q.1 hep_q.2 with
     ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k1,hk1B,hkc1_pos,hkc1_le,hj1_p,hj1_q⟩
   · have hswap:=_p (f1:=q) (f2:=p) (B_res:=0) (C_res:=r1::ₘ{r2}) (by clear * - hp3 hpq;omega) hp3 hqp_d hw3 hv3 hwv7
       (by simp) nodup_zero (by simp) hnodup_res (fun _ hx => by simp at hx) hres_bd
       (by simp only [card_cons,card_singleton,card_zero,sum_cons,sum_singleton,sum_zero];clear * - hr1_bd hr2_bd hr1_lt;omega)
       hBp_bd hCp1_bd hB1_tot hC1_tot (by rw [← hLb_len,← hLc_len];exact hBC1_q)
       (mem_add.mpr (Or.inr (mem_cons_self _ _)))
       (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_singleton_self _))))
       hnodiv_12 (by rw [← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
     rcases hswap with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     exact ⟨x,y,z,by rw [hfx,cons_swap],by simpa using hfy,by rwa [hCp_res] at hfz,hxyz,htr⟩
   apply _aH hp3 hpq hs2 hd_eq hw3 hv3 hwv7 hr1_bd hw_ge hr1_lt hCp_sp hCp1_card
     hBp_bd hCp_bd hB_sum hC_sum hBC hr1_min hB_ge3r1
   exact _cb hv3 hr1_bd hr1_lt hw_ge hCp1_card hBp_bd hCp1_bd
     (by change 1+w+Lb.sum=d;simp only [sum_zero,add_zero] at hLb_sum;exact hLb_sum)
     (by change v+r1+r2+Lc.sum=d;simp only [sum_cons,sum_singleton] at hLc_sum;clear * - hLc_sum;omega)
     (by change Lb.length+Lc.length=p+q - 5;simp only [card_cons,card_singleton,card_zero] at hBC1;clear * - hBC1;omega)
     hk1B hkc1_pos hkc1_le hj1_p hj1_q hk2B hkc2_pos hkc2_le hj2_p hj2_q

private lemma _aY {d f1 f2 s w v rC : ℕ} {Lb Lc:List ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hrC2:2≤ rC)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=f1+f2 - 4) :
   (1+_e Lc (f1 - 2 - min Lb.length (f1 - 2))≤ w+_a Lb (min Lb.length (f1 - 2))) ∧
   (f1≤ w+_a Lb (min Lb.length (f1 - 2))) ∧
   (1+_e Lc (f1 - 2 - min Lb.length (f1 - 2))≤ d - f2):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1
 by_cases hhiB:f1 - 2≤ Lb.length
 · rw [Nat.min_eq_right hhiB,Nat.sub_self];have hmin0:_e Lc 0=0:=rfl;have hmax_ge:=_f hLb2 (k:=f1 - 2) hhiB
   rw [hmin0];exact ⟨by omega,by omega,by omega⟩
 · rw [Nat.min_eq_left (by omega)]
   have hmax_all:_a Lb Lb.length=Lb.sum:=by simp [_a]
   have hcompl:=_d Lc (k:=f1 - 2 - Lb.length) (by omega)
   have hmax_c:=_f hLc2 (k:=Lc.length - (f1 - 2 - Lb.length)) (by omega)
   have hrem_eq:Lc.length - (f1 - 2 - Lb.length)=f2 - 2:=by omega
   rw [hrem_eq] at hcompl hmax_c
   have hLb_ge2:2 * Lb.length≤ Lb.sum:=by
     simpa [_a] using _f hLb2 (k:=Lb.length) le_rfl
   have hLc_ge2:2 * Lc.length≤ Lc.sum:=by
     simpa [_a] using _f hLc2 (k:=Lc.length) le_rfl
   rw [hmax_all]
   exact ⟨by omega,by omega,by omega⟩

private lemma _bV {d f1 f2 s w v rB rC k : ℕ} {Bp0 Bp1 Cp0 Cp1:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hdf:f1+f2+s=d)
   (hw4:4≤ w) (hv3:3≤ v)
   (hrB_bd:2≤ rB∧rB≤ w) (hrC_bd:2≤ rC∧rC≤ v)
   (hrB_in:rB ∈ Bp0) (hrC_in:rC ∈ Cp0)
   (hBp_eq:Bp0=rB::ₘBp1) (hCp_eq:Cp0=rC::ₘCp1)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w)
   (hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ w) (hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v)
   (hBs_tot:1+w+(0:Multiset ℕ).sum+Bp0.sum=d)
   (hCs_tot:v+({rC}:Multiset ℕ).sum+Cp1.sum=d)
   (hBC_f:Bp0.card+Cp1.card+(0:Multiset ℕ).card+({rC}:Multiset ℕ).card=f1+f2 - 3)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0)
   (hrB3:rB≤ 3) (hLb_pos:0 < (Bp1.sort (· ≤ ·)).length)
   (_hLb0_ge:w - 1≤ (Bp1.sort (· ≤ ·))[0]'hLb_pos) (hrC_ge:v - 1≤ rC)
   (hrB3_eq:rB=3→ (Bp1.sort (· ≤ ·))[0]'hLb_pos=w∧rC=v)
   (hrB2_eq:rB=2→ rC=v - 1→ (Bp1.sort (· ≤ ·))[0]'hLb_pos=w)
   (hBp1_ge : ∀ x ∈ Bp1,(Bp1.sort (· ≤ ·))[0]'hLb_pos≤ x)
   (hLbs_0:(Bp0.sort (· ≤ ·))[0]'(by rw [length_sort];have:=congrArg Multiset.card hBp_eq;simp only [card_cons] at this;omega)=rB)
   (hkB:k≤ Bp0.card) (hkf:k≤ f1 - 2) (hkcC:f1 - 2 - k≤ Cp1.card)
   (heq:w+_a (Bp0.sort (· ≤ ·)) k=(v - 1)+_a (Cp1.sort (· ≤ ·)) (f1 - 2 - k))
   (hmin_le:(w+_a (Bp0.sort (· ≤ ·)) k)+f2+1≤ d) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(0+Bp0)∧fullCycleType z=v::ₘ({rC}+Cp1) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp1.sort (· ≤ ·)
 set Lb_s:=Bp0.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 set kc:=f1 - 2 - k with hkc_def;set T:=w+_a Lb_s k with hT_def;have heq':w+_a Lb_s k=(v - 1)+_a Lc kc:=heq;change T+f2+1≤ d at hmin_le
 have hLbs_len:Lb_s.length=Bp0.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLbs_bd : ∀ x ∈ Lb_s,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hk_lt:k < Lb_s.length:=by
   by_contra hge;have heq_k:k=Lb_s.length:=by omega
   have h1:_a Lb_s Lb_s.length=Bp0.sum:=by
     rw [_a,Nat.sub_self,List.drop_zero,← sum_coe,sort_eq]
   have h2:_a Lc kc≤ Cp1.sum:=by
     have:=_d Lc (k:=Lc.length - kc) (by omega)
     rw [show Lc.length - (Lc.length - kc)=kc by omega] at this
     have h3:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
     omega
   rw [heq_k,h1] at heq';simp only [sum_zero,add_zero] at hBs_tot;simp only [sum_singleton] at hCs_tot;omega
 rcases _n Bp0 k hkB with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,hB2_take⟩;rcases _n Cp1 kc hkcC with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,_⟩;change B1.sum=_a Lb_s k at hB1s;change C1.sum=_a Lc kc at hC1s;set B2:=(0:Multiset ℕ)+B2_rem;set C2:=({rC}:Multiset ℕ)+C2_rem
 have hrB_in_B2:rB ∈ B2:=by
   rw [show B2=B2_rem by simp [B2],hB2_take,mem_coe,← hLbs_0]
   have hlen_pos:0 < (Lb_s.take (Bp0.card - k)).length:=by rw [List.length_take];omega
   have h0:=getElem_mem hlen_pos
   rwa [getElem_take] at h0
 have hrC_in_C2:rC ∈ C2:=mem_add.mpr (Or.inl (mem_singleton_self _))
 have hB2_sum:B2.sum=d - T - 1:=by
   have h1:=congrArg Multiset.sum hBsp;simp only [sum_add] at h1;simp only [sum_zero,add_zero] at hBs_tot;simp only [B2,zero_add];omega
 have hC2_sum:C2.sum=d - T - 1:=by
   have h2:=congrArg Multiset.sum hCsp;simp only [sum_add] at h2;simp only [C2,sum_add,sum_singleton] at hCs_tot ⊢;omega
 have hB2_bd : ∀ x ∈ B2,2≤ x∧x≤ w:=fun x hx =>
   hBp_bd x (hBsp ▸ mem_add.mpr (Or.inr (by simpa [B2] using hx)))
 have hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v:=fun y hy => by
   rcases mem_add.mp hy with h1 | h2
   · rw [mem_singleton.mp h1];exact hrC_bd
   · exact hCp1_bd y (hCsp ▸ mem_add.mpr (Or.inr h2))
 have hnodiv_2 : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ B2+C2:=fun g hg2 h1 h2 hm =>
   hnodiv g hg2 h1 h2 (by
     rcases mem_add.mp hm with hb | hc
     · exact mem_add.mpr (Or.inl (hBsp ▸ mem_add.mpr (Or.inr (by simpa [B2] using hb))))
     · exact mem_add.mpr (Or.inr (by
         rcases mem_add.mp hc with h1' | h2'
         · rw [mem_singleton.mp h1'];exact hrC_in
         · exact hCp_eq ▸ mem_cons_of_mem (hCsp ▸ mem_add.mpr (Or.inr h2')))))
 have hfinish_tt : ∀ (t : ℕ),1≤ t→ t≤ w - 2→ t≤ v - 2→ 2 * t+5≤ w+v →
     _h (d - T - 1+t+1) ((t+1)::ₘB2) ((t+1)::ₘC2) (t+1) (t+1)→ _ :=
   fun t ht1 htw htv h2t hE => _al hf1 hf2 hdf hBp_bd hCp1_bd hBC_f hBsp hCsp hB1c hC1c hkf
     (by rw [hB1s,hC1s];exact heq') (by rw [hB1s];exact hmin_le) ht1 htw htv h2t (by rw [hB1s];exact hE)
 by_cases hrB_star:rB≤ w - 2∧rB≤ v - 2∧2 * rB+5≤ w+v
 · have hmt:_g (d - T - 1) B2 C2 :=
     _S (_w hrB_in_B2) (_w hrC_in_C2)
       (mem_add.mpr (Or.inl hrB_in_B2)) (mem_add.mpr (Or.inr hrC_in_C2))
       (fun x hx => by rcases mem_add.mp hx with hb | hc;exact (hB2_bd x hb).1;exact (hC2_bd x hc).1)
       hB2_sum hC2_sum hnodiv_2
   exact hfinish_tt rB (by omega) hrB_star.1 hrB_star.2.1 hrB_star.2.2
     (_I (by omega) (by omega) hrB_in_B2 hmt)
 · by_cases hconsec:rB+1=rC
   · have hB2_er_ne:B2.erase rB≠ 0:=by
       intro h0;have:=sum_erase hrB_in_B2;rw [h0,sum_zero] at this;have hle:=le_sum_of_mem hrC_in_C2;omega
     have hC2_er_ne:C2.erase rC≠ 0:=by
       intro h0;have:=sum_erase hrC_in_C2;rw [h0,sum_zero] at this;have hB2e:=sum_erase hrB_in_B2;rcases exists_mem_of_ne_zero hB2_er_ne with ⟨x0,hx0⟩;have h1:=(hB2_bd x0 (mem_of_mem_erase hx0)).1;have h2:=le_sum_of_mem hx0;omega
     have hL:_g (B2.erase rB).sum (B2.erase rB) (1::ₘC2.erase rC) :=
       _D hB2_er_ne
         (fun x hx => (hB2_bd x (mem_of_mem_erase hx)).1)
         (fun y hy => (hC2_bd y (mem_of_mem_erase hy)).1)
         rfl (by have h1:=sum_erase hrB_in_B2;have h2:=sum_erase hrC_in_C2;omega)
     have hR:_g rC (1::ₘ{rB}) {rC} :=
       _v (singleton_ne_zero _)
         (fun x hx => by rw [mem_singleton.mp hx];exact hrB_bd.1)
         (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd.1)
         (by simp;omega) (by simp)
     have hBer_pos:1≤ (B2.erase rB).sum:=by
       rcases exists_mem_of_ne_zero hB2_er_ne with ⟨x0,hx0⟩;have:=(hB2_bd x0 (mem_of_mem_erase hx0)).1;have:=le_sum_of_mem hx0;omega
     have hsp:=_E le_rfl hBer_pos hL hR
     have hB_eq':B2.erase rB+{rB}=B2:=by rw [add_comm,singleton_add,cons_erase hrB_in_B2]
     have hC_eq':C2.erase rC+{rC}=C2:=by rw [add_comm,singleton_add,cons_erase hrC_in_C2]
     rw [hB_eq',hC_eq'] at hsp;have h1:=sum_erase hrB_in_B2
     exact hfinish_tt 1 le_rfl (by omega) (by omega) (by omega) (_U (by omega) hsp)
   · have hwv:w≤ v:=by
       by_contra hlt;push Not at hlt
       have hv4_le:v≤ 4:=by omega
       by_cases hrB_eq3:rB=3
       · have ⟨_,hrCv⟩:=hrB3_eq hrB_eq3
         by_cases hv3':v=3
         · exact hnodiv 3 (by omega) (by rw [hrB_eq3]) (by rw [hrCv,hv3'])
             (mem_add.mpr (Or.inl (hrB_eq3 ▸ hrB_in)))
         · exact hconsec (by omega)
       · have hrB_is2:rB=2:=by omega
         have hv3':v=3:=by omega
         have hrC3:rC=3:=by
           by_contra hne;have hrC2':rC=2:=by omega
           exact hnodiv 2 le_rfl (by rw [hrB_is2]) (by rw [hrC2'])
             (mem_add.mpr (Or.inl (hrB_is2 ▸ hrB_in)))
         exact hconsec (by omega)
     have hLb0_w:Lb[0]'hLb_pos=w:=by
       by_cases hrB_eq3:rB=3
       · exact (hrB3_eq hrB_eq3).1
       · have hrB_is2:rB=2:=by omega
         have hw4_eq:w=4:=by omega
         have hv4_eq:v=4:=by omega
         have hrC3:rC=3:=by
           by_contra hne;have hrC4:rC=4:=by omega
           exact hnodiv 2 le_rfl (by rw [hrB_is2]) (by rw [hrC4];decide)
             (mem_add.mpr (Or.inl (hrB_is2 ▸ hrB_in)))
         exact hrB2_eq hrB_is2 (by omega)
     have hB2_er_allw : ∀ x ∈ B2.erase rB,x=w:=fun x hx => by
       have hle_B2:B2.erase rB≤ Bp1:=by
         have h1:rB::ₘB2.erase rB≤ rB::ₘBp1:=by
           rw [cons_erase hrB_in_B2,← hBp_eq,show B2=B2_rem by simp [B2]]
           exact hBsp ▸ le_add_left _ _
         exact (Multiset.cons_le_cons_iff rB).mp h1
       have hx_in:x ∈ Bp1:=mem_of_le hle_B2 hx;have h1:=hBp1_ge x hx_in;change Lb[0]'hLb_pos≤ x at h1;have h2:=(hBp1_bd x hx_in).2;clear * - h1 h2 hLb0_w;omega
     have hB2_er_rep:B2.erase rB=Multiset.replicate (B2.erase rB).card w :=
       eq_replicate.mpr ⟨rfl,hB2_er_allw⟩
     have hB2_eq:B2=rB::ₘMultiset.replicate (B2.erase rB).card w:=by
       rw [← hB2_er_rep,cons_erase hrB_in_B2]
     by_cases hB2_1:B2.card=1
     · exfalso
       have hB2_s:B2.sum=rB:=by
         have h0:B2.erase rB=0:=card_eq_zero.mp (by have:=card_erase_add_one hrB_in_B2;clear * - this hB2_1;omega)
         rw [← cons_erase hrB_in_B2,h0];simp
       have hC2_ge2:2≤ C2.card:=by
         by_contra hlt
         have h1:C2.card=1:=by have:=card_pos.mpr (_w hrC_in_C2);clear * - this hlt;omega
         have h0:C2.erase rC=0:=card_eq_zero.mp (by have:=card_erase_add_one hrC_in_C2;clear * - this h1;omega)
         have hC2_s:C2.sum=rC:=by rw [← cons_erase hrC_in_C2,h0];simp
         exact hnodiv_2 rB hrB_bd.1 dvd_rfl (by rw [show rC=rB by clear * - hB2_s hC2_s hB2_sum hC2_sum;omega])
           (mem_add.mpr (Or.inl hrB_in_B2))
       have h2c:=_b (s:=C2) (m:=2) (fun y hy => (hC2_bd y hy).1);clear * - h2c hC2_ge2 hB2_s hB2_sum hC2_sum hrB3;omega
     · have hA_pos:1≤ (B2.erase rB).card:=by
         have h:=card_erase_add_one hrB_in_B2;clear * - h hB2_1;omega
       by_cases hC2_1:C2.card=1
       · rcases card_eq_one.mp hC2_1 with ⟨rC_o,hrC_o⟩;have hrC_o_le:rC_o≤ v:=(hC2_bd rC_o (hrC_o ▸ mem_singleton_self _)).2
         have hw_lt_v:w < v:=by
           have h1:=congrArg Multiset.sum hB2_eq;simp only [sum_cons,sum_replicate,smul_eq_mul] at h1;have h2:=congrArg Multiset.sum hrC_o;simp only [sum_singleton] at h2;nlinarith only [h1,h2,hB2_sum,hC2_sum,hA_pos,hrB_bd.1,hw4,hrC_o_le]
         have hrB_m1:rB=w - 1:=by clear * - hrB_star hrB_bd hrB3 hw_lt_v hw4;omega
         have hk1:1≤ k:=by
           by_contra hk0;have hk0':k=0:=by clear * - hk0;omega
           have h2c:=_f (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by clear * - hkcC hLc_len hkc_def;omega)
           have hmax0:_a Lb_s 0=0:=by simp [_a]
           rw [hk0',hmax0] at heq';clear * - heq' h2c hw_lt_v hv3 hk0' hkf hkc_def hf1;omega
         have hT_ge_f1:f1+1≤ T:=by
           have h2b:=_f (L:=Lb_s) (k:=k) (fun x hx => (hLbs_bd x hx).1) (by clear * - hkB hLbs_len;omega)
           have h2c:=_f (L:=Lc) (k:=kc) (fun y hy => (hLc_bd y hy).1) (by clear * - hkcC hLc_len hkc_def;omega)
           clear * - h2b h2c hT_def heq' hw4 hv3 hkf hkc_def hf1;omega
         have hw_in_B2:w ∈ B2:=hB2_eq ▸ mem_cons_of_mem (mem_replicate.mpr ⟨by clear * - hA_pos;omega,rfl⟩)
         exact _az hf1 hf2 hdf (by clear * - hw4;omega) hw_lt_v
           (fun _ hx => by simp at hx) hBp_bd hCp1_bd hBs_tot hCs_tot hBC_f hBsp hB1c hk1 hkf
           (by rw [hCsp,show ({rC}:Multiset ℕ)+(C1+C2_rem)=C1+C2 by simp only [C2];abel,hrC_o])
           hC1c (fun y hy => by have:=(hCp1_bd y (hCsp ▸ mem_add.mpr (Or.inl hy))).1;clear * - this;omega)
           (by rw [hB1s,hC1s];exact heq') (by rw [hB1s,← hT_def];exact hT_ge_f1)
           (by rw [hB1s,← hT_def];exact hmin_le)
           (hrB_m1 ▸ hrB_in_B2) hw_in_B2
       · have hC2_ge2:2≤ C2.card:=by
           have h:=card_pos.mpr (_w hrC_in_C2);clear * - h hC2_1;omega
         have hB2_s:rB+(B2.erase rB).card * w=d - T - 1:=by
           have h:=congrArg Multiset.sum hB2_eq;simp only [sum_cons,sum_replicate,smul_eq_mul] at h;clear * - h hB2_sum;omega
         rcases _u (by clear * - hw4;omega) hwv (by clear * - hw4 hv3;omega) hrB_bd.1 hrB_bd.2
           (by clear * - hw4;omega) le_rfl (by clear * - hrB3 hw4;omega) hA_pos hC2_ge2 hC2_bd (by clear * - hB2_s hC2_sum;omega)
           (mem_add.mpr (Or.inl (hB2_eq ▸ hrB_in_B2))) (mem_add.mpr (Or.inr hrC_in_C2))
           (fun g hg2 h1 h2 hm => hnodiv_2 g hg2 h1 h2 (hB2_eq ▸ hm)) with
           ⟨t,ht1,htw,h2t,hE⟩
         rw [← hB2_eq] at hE
         exact hfinish_tt t ht1 htw (by clear * - htw hwv;omega) h2t (_U (by clear * - hB2_s;omega) hE)

private lemma _bW {d f1 f2 w v rB rC k w2 : ℕ} {Bp0 Cp0 Cp1 C1 C2_rem B2_rem:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hv3:3≤ v) (hrC_bd:2≤ rC∧rC≤ v)
   (hrC_in:rC ∈ Cp0) (hCp_eq:Cp0=rC::ₘCp1)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v)
   (hCs_tot:v+({rC}:Multiset ℕ).sum+Cp1.sum=d)
   (hBC_f:Bp0.card+Cp1.card+(0:Multiset ℕ).card+({rC}:Multiset ℕ).card=f1+f2 - 3)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0)
   (hgt_extra : ∀ (C1 C2_rem B2_rem:Multiset ℕ) (w2 : ℕ),
     Cp1=C1+C2_rem→ C1.card=f1 - 2 - k →
     C2_rem=(((Cp1.sort (· ≤ ·)).take ((Cp1.sort (· ≤ ·)).length - (f1 - 2 - k)):List ℕ):Multiset ℕ) →
     B2_rem≤ Bp0→ B2_rem≠ 0→ rB ∉ B2_rem→ 2≤ w2→ w2≤ w - 1 →
     w2+B2_rem.sum=d - ((v - 1)+C1.sum)→ B2_rem.card=Bp0.card - k →
     (((w2 - 1)::ₘB2_rem)+(rC::ₘC2_rem)).gcd * (f2 - 1)≤ d - ((v - 1)+C1.sum) - 1)
   (hkB:k≤ Bp0.card) (hkf:k≤ f1 - 2)
   (hCsp:Cp1=C1+C2_rem) (hC1c:C1.card=f1 - 2 - k)
   (hC2_take:C2_rem=(((Cp1.sort (· ≤ ·)).take ((Cp1.sort (· ≤ ·)).length - (f1 - 2 - k)):List ℕ):Multiset ℕ))
   (hBle:B2_rem≤ Bp0) (hw2:2≤ w2) (hw2_le:w2≤ w - 1)
   (hBs:w2+(0:Multiset ℕ).sum+B2_rem.sum=d - ((v - 1)+C1.sum))
   (hBc:B2_rem.card=Bp0.card - k) :
   (((w2 - 1)::ₘ(0+B2_rem))+({rC}+C2_rem)).gcd * (f2 - 1)≤ d - ((v - 1)+C1.sum) - 1:=by
 rw [zero_add]
 have hC2c:(f1 - 2 - k)+C2_rem.card=Cp1.card:=by
   have:=congrArg Multiset.card hCsp;simp only [card_add,hC1c] at this;omega
 have hC2s:C2_rem.sum+C1.sum=Cp1.sum:=by
   have:=congrArg Multiset.sum hCsp;simp only [sum_add] at this;omega
 by_cases hB0:B2_rem=0
 · rw [hB0]
   have hf2_eq:1+C2_rem.card=f2 - 1:=by
     simp only [hB0,card_zero] at hBc;simp only [card_singleton,card_zero] at hBC_f;clear * - hBc hC2c hBC_f hkB hkf hf1 hf2;omega
   set g:=({w2 - 1}+({rC}+C2_rem)).gcd
   have hge_g : ∀ y ∈ ({rC}:Multiset ℕ)+C2_rem,g≤ y:=fun y hy =>
     _ay (by rcases mem_add.mp hy with h1 | h2;rw [mem_singleton.mp h1];clear * - hrC_bd;omega;have:=(hCp1_bd y (hCsp ▸ mem_add.mpr (Or.inr h2))).1;clear * - this;omega)
       (gcd_dvd (mem_add.mpr (Or.inr hy)))
   have hmul:=_b hge_g;simp only [card_add,card_singleton,sum_add,sum_singleton] at hmul
   have hC2_eq:rC+C2_rem.sum=d - ((v - 1)+C1.sum) - 1:=by
     simp only [sum_singleton] at hCs_tot;clear * - hCs_tot hC2s hv3;omega
   rw [← hf2_eq];change g * (1+C2_rem.card)≤ d - ((v - 1)+C1.sum) - 1;rw [mul_comm,← hC2_eq];exact hmul
 · by_cases hrB_m:rB ∈ B2_rem
   · have hC2le:C2_rem≤ Cp1:=hCsp ▸ le_add_left _ _
     have hcard_eq:B2_rem.card+({rC}+C2_rem).card=f2 - 1:=by
       simp only [card_add,card_singleton,hBc];simp only [card_singleton,card_zero] at hBC_f;clear * - hC2c hBC_f hkB hkf hf1 hf2;omega
     have hcomm:((w2 - 1)::ₘB2_rem)+({rC}+C2_rem) =
         (Int.natAbs ((w2 : ℤ) - (1 : ℤ)))::ₘ(B2_rem+({rC}+C2_rem)):=by
       rw [show Int.natAbs ((w2 : ℤ) - (1 : ℤ))=w2 - 1 by clear * - hw2;omega];exact cons_add _ _ _
     rw [hcomm,← hcard_eq]
     have hgb:=_aA (d:=d - ((v - 1)+C1.sum)) (w:=w2) (v:=1) (r1:=rB) (r2:=rC)
       (br:=B2_rem) (cr:={rC}+C2_rem) (by clear * - hw2;omega)
       (mem_add.mpr (Or.inl hrB_m)) (mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self _)))))
       (fun x hx => by
         rcases mem_add.mp hx with hb | hc
         · exact (hBp_bd x (mem_of_le hBle hb)).1
         · rcases mem_add.mp hc with h1 | h2
           · rw [mem_singleton.mp h1];exact hrC_bd.1
           · exact (hCp1_bd x (mem_of_le hC2le h2)).1)
       (by simp only [sum_zero] at hBs;clear * - hBs;omega)
       (by simp only [sum_add,sum_singleton] at hCs_tot ⊢;clear * - hCs_tot hC2s hv3;omega)
       (fun g hg2 h1 h2 hm => hnodiv g hg2 h1 h2 (by
         rcases mem_add.mp hm with hb | hc
         · exact mem_add.mpr (Or.inl (mem_of_le hBle hb))
         · exact mem_add.mpr (Or.inr (by
             rcases mem_add.mp hc with h1' | h2'
             · rw [mem_singleton.mp h1'];exact hrC_in
             · exact hCp_eq ▸ mem_cons_of_mem (mem_of_le hC2le h2')))))
     rwa [Nat.min_eq_right (by clear * - hw2;omega:1≤ w2)] at hgb
   · rw [singleton_add]
     exact hgt_extra C1 C2_rem B2_rem w2 hCsp hC1c hC2_take
       hBle hB0 hrB_m hw2 hw2_le (by simp only [sum_zero] at hBs;clear * - hBs;omega) hBc

private lemma _ac {d f1 f2 s w v rB rC k : ℕ} {Bp0 Bp1 Cp0 Cp1:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hdf:f1+f2+s=d)
   (hw4:4≤ w) (hv3:3≤ v)
   (hrB_bd:2≤ rB∧rB≤ w) (hrC_bd:2≤ rC∧rC≤ v)
   (hrB_in:rB ∈ Bp0) (hrC_in:rC ∈ Cp0)
   (hBp_eq:Bp0=rB::ₘBp1) (hCp_eq:Cp0=rC::ₘCp1)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w)
   (hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ w) (hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC_f:Bp0.card+Cp1.card+(0:Multiset ℕ).card+({rC}:Multiset ℕ).card=f1+f2 - 3)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0)
   (hrB3:rB≤ 3) (hLb_pos:0 < (Bp1.sort (· ≤ ·)).length)
   (hLb0_ge:w - 1≤ (Bp1.sort (· ≤ ·))[0]'hLb_pos) (hrC_ge:v - 1≤ rC)
   (hrB3_eq:rB=3→ (Bp1.sort (· ≤ ·))[0]'hLb_pos=w∧rC=v)
   (hrB2_eq:rB=2→ rC=v - 1→ (Bp1.sort (· ≤ ·))[0]'hLb_pos=w)
   (hgt_extra : ∀ (C1 C2_rem B2_rem:Multiset ℕ) (w2 : ℕ),
     Cp1=C1+C2_rem→ C1.card=f1 - 2 - k →
     C2_rem=(((Cp1.sort (· ≤ ·)).take ((Cp1.sort (· ≤ ·)).length - (f1 - 2 - k)):List ℕ):Multiset ℕ) →
     B2_rem≤ Bp0→ B2_rem≠ 0→ rB ∉ B2_rem→ 2≤ w2→ w2≤ w - 1 →
     w2+B2_rem.sum=d - ((v - 1)+C1.sum)→ B2_rem.card=Bp0.card - k →
     (((w2 - 1)::ₘB2_rem)+(rC::ₘC2_rem)).gcd * (f2 - 1)≤ d - ((v - 1)+C1.sum) - 1)
   (hkB:k≤ Bp0.card) (hkf:k≤ f1 - 2) (hkcC:f1 - 2 - k≤ Cp1.card)
   (hov:max (max (2+_e (Bp0.sort (· ≤ ·)) k) (1+_e (Cp1.sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
     min (min (w+_a (Bp0.sort (· ≤ ·)) k) ((v - 1)+_a (Cp1.sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘ(0+Bp0)∧fullCycleType z=v::ₘ({rC}+Cp1) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp1.sort (· ≤ ·)
 set Lb_s:=Bp0.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 set kc:=f1 - 2 - k with hkc_def
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_bs:Lb_s.Pairwise (· ≤ ·):=pairwise_sort Bp0 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLbs_len:Lb_s.length=Bp0.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLbs_bd : ∀ x ∈ Lb_s,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by
   have h:=congrArg Multiset.sum hCp_eq;simp only [sum_cons] at h;omega
 have hBp1_card:Bp1.card+1=Bp0.card:=by
   have h:=congrArg Multiset.card hBp_eq;simp only [card_cons] at h;omega
 have hBp1_ge : ∀ x ∈ Bp1,Lb[0]'hLb_pos≤ x:=fun x hx => by
   have hmem:x ∈ Lb:=(mem_sort (· ≤ ·)).mpr hx
   rcases mem_iff_getElem.mp hmem with ⟨i,hi,rfl⟩
   by_cases hi0:i=0;subst hi0;exact le_rfl
   exact pairwise_iff_getElem.mp hsort_b 0 i hLb_pos hi (by omega)
 have hLb0_ge':w - 1≤ Lb[0]'hLb_pos:=hLb0_ge
 have hLbs_pos:0 < Lb_s.length:=by clear * - hLbs_len hBp1_card;omega
 have hLbs_0:Lb_s[0]'hLbs_pos=rB:=by
   have hge : ∀ x ∈ Bp0,rB≤ x:=fun x hx => by
     rw [hBp_eq] at hx;rcases mem_cons.mp hx with rfl | h';exact le_rfl;have h1:=hBp1_ge x h';clear * - h1 hLb0_ge' hw4 hrB3;omega
   have h1:=hge (Lb_s[0]'hLbs_pos) ((mem_sort (· ≤ ·)).mp (getElem_mem hLbs_pos))
   have hrB_m:rB ∈ Lb_s:=(mem_sort (· ≤ ·)).mpr hrB_in
   rcases mem_iff_getElem.mp hrB_m with ⟨i,hi,hi_eq⟩
   have h2:Lb_s[0]'hLbs_pos≤ Lb_s[i]'hi:=by
     by_cases hi0:i=0;subst hi0;exact le_rfl
     exact pairwise_iff_getElem.mp hsort_bs 0 i hLbs_pos hi (by omega)
   clear * - h1 h2 hi_eq;omega
 have hBs_tot:1+w+(0:Multiset ℕ).sum+Bp0.sum=d:=by simp only [sum_zero,add_zero];exact hB_sum
 have hCs_tot:v+({rC}:Multiset ℕ).sum+Cp1.sum=d:=by simp only [sum_singleton];clear * - hC_sum hCp1_sum;omega
 have hmin_le:min (w+_a Lb_s k) ((v - 1)+_a Lc kc)+f2+1≤ d:=by
   have hcomp_b:=_d Lb_s (k:=Lb_s.length - k) (by clear * - hkB hLbs_len;omega)
   rw [show Lb_s.length - (Lb_s.length - k)=k by clear * - hkB hLbs_len;omega] at hcomp_b
   have hcomp_c:=_d Lc (k:=Lc.length - kc) (by clear * - hkcC hLc_len hkc_def;omega)
   rw [show Lc.length - (Lc.length - kc)=kc by clear * - hkcC hLc_len hkc_def;omega] at hcomp_c
   have h2b:=_M (L:=Lb_s) (k:=Lb_s.length - k) (fun x hx => (hLbs_bd x hx).1) (by clear * - hkB hLbs_len;omega)
   have h2c:=_M (L:=Lc) (k:=Lc.length - kc) (fun y hy => (hLc_bd y hy).1) (by clear * - hkcC hLc_len hkc_def;omega)
   have hLbs_s:Lb_s.sum=Bp0.sum:=by rw [← sum_coe,sort_eq]
   have hLc_s:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
   simp only [card_singleton,card_zero] at hBC_f
   by_cases hrC3:3≤ rC
   · clear * - hcomp_b hcomp_c h2b h2c hLbs_s hLc_s hLbs_len hLc_len hB_sum hC_sum hCp1_sum hBC_f hrC3 hkB hkf hkcC hf1 hf2 hv3 hkc_def;omega
   · have hrC2_eq:rC=2:=by clear * - hrC_bd hrC3;omega
     have hv3_eq:v=3:=by clear * - hv3 hrC_ge hrC2_eq;omega
     have hrB_eq3:rB=3:=by
       by_contra hne;have hrB_is2:rB=2:=by clear * - hrB_bd hrB3 hne;omega
       exact hnodiv 2 le_rfl (by rw [hrB_is2]) (by rw [hrC2_eq])
         (mem_add.mpr (Or.inl (hrB_is2 ▸ hrB_in)))
     have h3b:(Lb_s.length - k) * 3≤ _e Lb_s (Lb_s.length - k):=by
       have h1 : ∀ x ∈ Lb_s.take (Lb_s.length - k),3≤ x:=fun x hx => by
         have xm:=(mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)
         rw [hBp_eq] at xm;rcases mem_cons.mp xm with rfl | h'
         · clear * - hrB_eq3;omega
         · have h2:=hBp1_ge x h';clear * - h2 hLb0_ge' hw4;omega
       have hlen:=List.length_take_of_le (show Lb_s.length - k≤ Lb_s.length by clear * - hkB hLbs_len;omega)
       have hs : ∀ L:List ℕ,(∀ x ∈ L,3≤ x)→ L.length * 3≤ L.sum:=by
         intro L;induction L with | nil => intro _;simp | cons a tl ih =>
           intro h;simp only [List.sum_cons,List.length_cons];have ha:=h a List.mem_cons_self;have ht:=ih (fun x hx => h x (List.mem_cons_of_mem _ hx));omega
       have h1':=hs _ h1;rw [hlen] at h1';exact h1'
     clear * - hcomp_b hcomp_c h2c h3b hLbs_s hLc_s hLbs_len hLc_len hB_sum hC_sum hCp1_sum hBC_f hrC2_eq hv3_eq hkB hkf hkcC hf1 hf2 hkc_def
     by_cases hk_lt:k < Lb_s.length
     · omega
     · omega
 rcases lt_trichotomy (w+_a Lb_s k) ((v - 1)+_a Lc kc) with hlt | heq | hgt
 · have hk_lt:k < Lb_s.length:=by
     by_contra hge;have heq':k=Lb_s.length:=by clear * - hge hkB hLbs_len;omega
     have h1:_a Lb_s Lb_s.length=Bp0.sum:=by
       rw [_a,Nat.sub_self,List.drop_zero,← sum_coe,sort_eq]
     have h2:_a Lc kc≤ Cp1.sum:=by
       have hcc:=_d Lc (k:=Lc.length - kc) (by clear * - hkcC hLc_len hkc_def;omega)
       rw [show Lc.length - (Lc.length - kc)=kc by clear * - hkcC hLc_len hkc_def;omega] at hcc
       have h3:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
       clear * - hcc h3;omega
     rw [heq',h1] at hlt;simp only [sum_singleton] at hCs_tot;clear * - hlt h2 hB_sum hCs_tot hv3 hrC_bd;omega
   rcases _n Bp0 k hkB with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,hB2_take⟩;change B1.sum=_a Lb_s k at hB1s
   have hrB_in_B2:rB ∈ B2_rem:=by
     rw [hB2_take,mem_coe,← hLbs_0]
     have hlen_pos:0 < (Lb_s.take (Bp0.card - k)).length:=by rw [List.length_take];clear * - hk_lt hLbs_len;omega
     have h0:=getElem_mem hlen_pos
     rwa [getElem_take] at h0
   have hB2_ne:(0:Multiset ℕ)+B2_rem≠ 0:=by rw [zero_add];exact _w hrB_in_B2
   exact _P hf1 hf2 hdf (by clear * - hw4;omega) hv3
     (fun _ hx => by simp at hx) (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd.1)
     hBp_bd hCp1_bd hBs_tot hCs_tot hBC_f hBsp hB1c hkf hkcC hB2_ne
     (by clear * - hmin_le hlt hB1s;omega)
     (by change 1+_e Lc kc≤ w+B1.sum;clear * - hov hB1s;omega)
     (by clear * - hov hB1s;omega)
     (by change w+B1.sum < (v - 1)+_a Lc kc;clear * - hlt hB1s;omega)
     (fun C2_rem v2 hCle hv2 hCs hCc => by
       have hBle:B2_rem≤ Bp0:=hBsp ▸ le_add_left _ _
       have hB2c:B2_rem.card=Bp0.card - k:=by
         have:=congrArg Multiset.card hBsp;simp only [card_add,hB1c] at this;omega
       have hB2s:B2_rem.sum+B1.sum=Bp0.sum:=by
         have:=congrArg Multiset.sum hBsp;simp only [sum_add] at this;omega
       have hcard_eq:B2_rem.card+(rC::ₘC2_rem).card=f2 - 1:=by
         simp only [card_cons,hB2c,hCc];simp only [card_singleton,card_zero] at hBC_f;omega
       have hcomm:(0+B2_rem)+((v2 - 1)::ₘ({rC}+C2_rem)) =
           (Int.natAbs ((1 : ℤ) - (v2 : ℤ)))::ₘ(B2_rem+(rC::ₘC2_rem)):=by
         rw [show Int.natAbs ((1 : ℤ) - (v2 : ℤ))=v2 - 1 by omega];simp only [zero_add,← singleton_add];abel
       rw [hcomm,← hcard_eq]
       have hgb:=_aA (d:=d - (w+B1.sum)) (w:=1) (v:=v2) (r1:=rB) (r2:=rC)
         (br:=B2_rem) (cr:=rC::ₘC2_rem) (by omega)
         (mem_add.mpr (Or.inl hrB_in_B2)) (mem_add.mpr (Or.inr (mem_cons_self _ _)))
         (fun x hx => by
           rcases mem_add.mp hx with hb | hc
           · exact (hBp_bd x (mem_of_le hBle hb)).1
           · rcases mem_cons.mp hc with rfl | hc';exact hrC_bd.1;exact (hCp1_bd x (mem_of_le hCle hc')).1)
         (by omega) (by simp only [sum_cons];simp only [sum_singleton] at hCs;omega)
         (fun g hg2 h1 h2 hm => hnodiv g hg2 h1 h2 (by
           rcases mem_add.mp hm with hb | hc
           · exact mem_add.mpr (Or.inl (mem_of_le hBle hb))
           · exact mem_add.mpr (Or.inr (by
               rcases mem_cons.mp hc with rfl | hc';exact hrC_in
               exact hCp_eq ▸ mem_cons_of_mem (mem_of_le hCle hc')))))
       rwa [Nat.min_eq_left (by omega:1≤ v2)] at hgb)
 · exact _bV hf1 hf2 hdf hw4 hv3 hrB_bd hrC_bd hrB_in hrC_in hBp_eq hCp_eq
     hBp_bd hBp1_bd hCp1_bd hBs_tot hCs_tot hBC_f hnodiv hrB3 hLb_pos hLb0_ge hrC_ge hrB3_eq hrB2_eq
     hBp1_ge hLbs_0 hkB hkf hkcC heq (by change (w+_a Lb_s k)+f2+1≤ d;clear * - hmin_le heq;omega)
 · rcases _n Cp1 kc hkcC with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,hC2_take⟩;change C1.sum=_a Lc kc at hC1s
   exact _a1 hf1 hf2 hdf (by clear * - hw4;omega) hv3
     (fun _ hx => by simp at hx) (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd.1)
     hBp_bd hCp1_bd hBs_tot hCs_tot hBC_f hCsp hkB hkf hC1c (by simp)
     (by clear * - hmin_le hgt hC1s;omega)
     (by change 2+_e Lb_s k≤ (v - 1)+C1.sum;clear * - hov hC1s;omega)
     (by clear * - hov hC1s;omega)
     (by change (v - 1)+C1.sum < w+_a Lb_s k;clear * - hgt hC1s;omega)
     (fun B2_rem w2 hBle hw2 hw2_le hBs hBc =>
       _bW hf1 hf2 hv3 hrC_bd hrC_in hCp_eq hBp_bd hCp1_bd hCs_tot hBC_f hnodiv hgt_extra
         hkB hkf hCsp hC1c (by rw [← length_sort (· ≤ ·)] at hC2_take;exact hC2_take)
         hBle hw2 hw2_le hBs hBc)

private lemma _b3 {p q w v rB rC k1 k2 g : ℕ}
   {Bp0 Bp1 Cp0 Cp1 C2_rem:Multiset ℕ}
   (hw4:4≤ w) (hv3:3≤ v) (hrB_bd:2≤ rB∧rB≤ w)
   (hrB_in:rB ∈ Bp0) (hCp_eq:Cp0=rC::ₘCp1) (hC2_le:C2_rem≤ Cp1)
   (hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v) (hCgcd:(v::ₘCp0).gcd=1)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0)
   (hk1B:k1 < (Bp1.sort (· ≤ ·)).length)
   (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ (Cp1.sort (· ≤ ·)).length)
   (hj1_p:w+_a (Bp1.sort (· ≤ ·)) k1 < 1+_e (Cp1.sort (· ≤ ·)) (q - 2 - k1))
   (hkc2_pos:1≤ p - 2 - k2) (_hkc2_le:p - 2 - k2≤ (Cp1.sort (· ≤ ·)).length)
   (hj2_p:w+_a (Bp1.sort (· ≤ ·)) k2 < 1+_e (Cp1.sort (· ≤ ·)) (p - 2 - k2))
   (hsum_C:(q - 2 - k1 - 1)+(p - 2 - k2 - 1)=(Cp1.sort (· ≤ ·)).length)
   (hmc_ge:(Cp1.sort (· ≤ ·)).sum≤ _a (Cp1.sort (· ≤ ·)) (q - 2 - k1 - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - k2 - 1))
   (hdelta:v+w+rB+(_a (Cp1.sort (· ≤ ·)) (q - 2 - k1 - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - k2 - 1) - (Cp1.sort (· ≤ ·)).sum) ≤
     rC+(Bp1.sort (· ≤ ·))[0]'(by omega)+3)
   (hgc:w+v≤ (Bp1.sort (· ≤ ·))[0]'(by omega)+(Cp1.sort (· ≤ ·))[0]'(by omega)+2)
   (hLb0_le:(Bp1.sort (· ≤ ·))[0]'(by omega)≤ w)
   (hg2:2≤ g) (hg_in:g ∈ rC::ₘC2_rem) (hgrC:g ∣ rC)
   (hgLc0:g ∣ (Cp1.sort (· ≤ ·))[0]'(by omega)) (hrC_eq_v:rC=v):False:=by
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hLb_pos:0 < Lb.length:=by clear * - hk1B;omega
 have hLc_pos:0 < Lc.length:=by clear * - hkc1_pos hkc1_le;omega
 have hgc':w+v≤ Lb[0]'hLb_pos+Lc[0]'hLc_pos+2:=hgc;have hLb0_le':Lb[0]'hLb_pos≤ w:=hLb0_le;have hdelta':v+w+rB+(_a Lc (q - 2 - k1 - 1)+_a Lc (p - 2 - k2 - 1) - Lc.sum)≤ rC+Lb[0]'hLb_pos+3:=hdelta;have hLc0_ge2:2≤ Lc[0]'hLc_pos:=(hLc_bd _ (getElem_mem hLc_pos)).1;have hLc0_le_v:Lc[0]'hLc_pos≤ v:=(hLc_bd _ (getElem_mem hLc_pos)).2
 have hLc0_lt:Lc[0]'hLc_pos < v:=by
   by_contra hge;have hLc0_v:Lc[0]'hLc_pos=v:=by clear * - hge hLc0_le_v;omega
   have hvdvd : ∀ z ∈ v::ₘCp0,v ∣ z:=fun z hz => by
     rcases mem_cons.mp hz with rfl | hc;exact dvd_rfl;rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc1;rw [hrC_eq_v]
     have hm:z ∈ Lc:=(mem_sort (· ≤ ·)).mpr hc1
     rcases mem_iff_getElem.mp hm with ⟨i,hi,rfl⟩
     have h1:Lc[0]'hLc_pos≤ Lc[i]'hi:=by
       by_cases hi0:i=0;subst hi0;exact le_rfl
       exact pairwise_iff_getElem.mp hsort_c 0 i hLc_pos hi (by omega)
     have h2:=(hLc_bd _ (getElem_mem hi)).2;rw [show Lc[i]'hi=v by clear * - h1 h2 hLc0_v;omega]
   have hvg:=Nat.le_of_dvd one_pos (hCgcd ▸ Multiset.dvd_gcd.mpr hvdvd);clear * - hvg hv3;omega
 have hgdvd_diff:g ∣ (v - Lc[0]'hLc_pos):=Nat.dvd_sub (hrC_eq_v ▸ hgrC) hgLc0
 have hdiff_le:g≤ v - Lc[0]'hLc_pos:=Nat.le_of_dvd (by clear * - hLc0_lt;omega) hgdvd_diff
 have hg_eq2:g=2:=by clear * - hg2 hdiff_le hgc' hLb0_le';omega
 have hLc0_v2:Lc[0]'hLc_pos=v - 2:=by clear * - hdiff_le hg_eq2 hgc' hLb0_le' hv3;omega
 have hv4_eq:v=4:=by
   rcases mem_cons.mp hg_in with h1 | h2
   · clear * - h1 hg_eq2 hrC_eq_v hv3;omega
   · have hm:g ∈ Lc:=(mem_sort (· ≤ ·)).mpr (mem_of_le hC2_le h2)
     rcases mem_iff_getElem.mp hm with ⟨i,hi,hi_eq⟩
     have h1:Lc[0]'hLc_pos≤ Lc[i]'hi:=by
       by_cases hi0:i=0;subst hi0;exact le_rfl
       exact pairwise_iff_getElem.mp hsort_c 0 i hLc_pos hi (by omega)
     clear * - h1 hi_eq hg_eq2 hLc0_v2 hLc0_ge2 hv3;omega
 by_cases hrB_eq2:rB=2
 · exact hnodiv 2 le_rfl (by rw [hrB_eq2]) (by rw [hrC_eq_v,hv4_eq];decide)
     (mem_add.mpr (Or.inl (hrB_eq2 ▸ hrB_in)))
 · have hrB_eq3:rB=3:=by clear * - hrB_bd hrB_eq2 hdelta' hmc_ge hrC_eq_v hLb0_le';omega
   have hmc_eq:_a Lc (q - 2 - k1 - 1)+_a Lc (p - 2 - k2 - 1)=Lc.sum:=by
     clear * - hdelta' hmc_ge hrB_eq3 hrC_eq_v hLb0_le';omega
   have hmin1:_e Lc 1=Lc[0]'hLc_pos:=by
     rw [_e,List.take_succ_eq_append_getElem hLc_pos,List.take_zero,List.nil_append,List.sum_singleton]
   have hkc1_2:2≤ q - 2 - k1:=by
     by_contra hlt;have h1:q - 2 - k1=1:=by clear * - hlt hkc1_pos;omega
     rw [h1,hmin1] at hj1_p;clear * - hj1_p hw4 hLc0_v2 hv4_eq;omega
   have hkc2_2:2≤ p - 2 - k2:=by
     by_contra hlt;have h1:p - 2 - k2=1:=by clear * - hlt hkc2_pos;omega
     rw [h1,hmin1] at hj2_p;clear * - hj2_p hw4 hLc0_v2 hv4_eq;omega
   have hLc_c:=_aO hsort_c (by clear * - hkc1_2;omega) (by clear * - hkc2_2;omega) hsum_C hmc_eq
   have h2all : ∀ z ∈ v::ₘCp0,2 ∣ z:=fun z hz => by
     rcases mem_cons.mp hz with rfl | hc;rw [hv4_eq];decide;rw [hCp_eq] at hc;rcases mem_cons.mp hc with rfl | hc1;rw [hrC_eq_v,hv4_eq];decide
     rw [hLc_c z ((mem_sort (· ≤ ·)).mpr hc1),hLc0_v2,hv4_eq]
   have h2g:=Nat.le_of_dvd one_pos (hCgcd ▸ Multiset.dvd_gcd.mpr h2all);omega

private lemma _b4 {d p q w v rB rC k1 k2 w2 g : ℕ}
   {Bp0 Bp1 Cp0 Cp1 C2_rem B2_rem:Multiset ℕ}
   (hv3:3≤ v) (hrB_bd:2≤ rB∧rB≤ w) (hrC_bd:2≤ rC∧rC≤ v)
   (hrB_in:rB ∈ Bp0) (hBp_eq:Bp0=rB::ₘBp1) (hCp_eq:Cp0=rC::ₘCp1)
   (hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ w) (hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0)
   (hk1B:k1 < (Bp1.sort (· ≤ ·)).length)
   (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ (Cp1.sort (· ≤ ·)).length)
   (hj1_p:w+_a (Bp1.sort (· ≤ ·)) k1 < 1+_e (Cp1.sort (· ≤ ·)) (q - 2 - k1))
   (hkc2_pos:1≤ p - 2 - k2) (_hkc2_le:p - 2 - k2≤ (Cp1.sort (· ≤ ·)).length)
   (hj2_p:w+_a (Bp1.sort (· ≤ ·)) k2 < 1+_e (Cp1.sort (· ≤ ·)) (p - 2 - k2))
   (hsum_C:(q - 2 - k1 - 1)+(p - 2 - k2 - 1)=(Cp1.sort (· ≤ ·)).length)
   (hmc_ge:(Cp1.sort (· ≤ ·)).sum≤ _a (Cp1.sort (· ≤ ·)) (q - 2 - k1 - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - k2 - 1))
   (hdelta:v+w+rB+(_a (Cp1.sort (· ≤ ·)) (q - 2 - k1 - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - k2 - 1) - (Cp1.sort (· ≤ ·)).sum) ≤
     rC+(Bp1.sort (· ≤ ·))[0]'(by omega)+3)
   (hgc:w+v≤ (Bp1.sort (· ≤ ·))[0]'(by omega)+(Cp1.sort (· ≤ ·))[0]'(by omega)+2)
   (hLb0_le:(Bp1.sort (· ≤ ·))[0]'(by omega)≤ w)
   (hBp1_ge : ∀ x ∈ Bp1,(Bp1.sort (· ≤ ·))[0]'(by omega)≤ x)
   (hB2_le_Bp1:B2_rem≤ Bp1) (hBne:B2_rem≠ 0) (hC2_le:C2_rem≤ Cp1)
   (hw2:2≤ w2) (hw2_le:w2≤ w - 1)
   (hg2:2≤ g) (hgw2:g ∣ (w2 - 1)) (hg_in:g ∈ rC::ₘC2_rem) (hgrC:g ∣ rC)
   (hgB2 : ∀ x ∈ B2_rem,g ∣ x)
   (hgLc0:g ∣ (Cp1.sort (· ≤ ·))[0]'(by omega)) (hrC_ne_v:rC≠ v):False:=by
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hLb_pos:0 < Lb.length:=by clear * - hk1B;omega
 have hLc_pos:0 < Lc.length:=by clear * - hkc1_pos hkc1_le;omega
 have hgc':w+v≤ Lb[0]'hLb_pos+Lc[0]'hLc_pos+2:=hgc;have hLb0_le':Lb[0]'hLb_pos≤ w:=hLb0_le;have hdelta':v+w+rB+(_a Lc (q - 2 - k1 - 1)+_a Lc (p - 2 - k2 - 1) - Lc.sum)≤ rC+Lb[0]'hLb_pos+3:=hdelta;have hBp1_ge' : ∀ x ∈ Bp1,Lb[0]'hLb_pos≤ x:=hBp1_ge;have hLc0_le_v:Lc[0]'hLc_pos≤ v:=(hLc_bd _ (getElem_mem hLc_pos)).2
 have hrC_v1:rC=v - 1:=by clear * - hrC_bd hrC_ne_v hdelta' hmc_ge hrB_bd hLb0_le';omega
 have hrB_eq2:rB=2:=by clear * - hrB_bd hrC_v1 hdelta' hmc_ge hLb0_le' hv3;omega
 have hLb0_w:Lb[0]'hLb_pos=w:=by clear * - hLb0_le' hrC_v1 hrB_eq2 hdelta' hmc_ge hv3;omega
 have hmc_eq:_a Lc (q - 2 - k1 - 1)+_a Lc (p - 2 - k2 - 1)=Lc.sum:=by
   clear * - hdelta' hmc_ge hrC_v1 hrB_eq2 hLb0_w hv3;omega
 have hLc0_ge:v - 2≤ Lc[0]'hLc_pos:=by clear * - hgc' hLb0_w;omega
 by_cases hLc0_eq:Lc[0]'hLc_pos=v - 1
 · have hg_eq:g=v - 1:=by
     have h1:=Nat.le_of_dvd (by clear * - hv3;omega) (hrC_v1 ▸ hgrC)
     have h2:v - 1≤ g:=by
       rcases mem_cons.mp hg_in with h | h
       · clear * - h hrC_v1;omega
       · have hm:g ∈ Lc:=(mem_sort (· ≤ ·)).mpr (mem_of_le hC2_le h)
         rcases mem_iff_getElem.mp hm with ⟨i,hi,hi_eq⟩
         have hle:Lc[0]'hLc_pos≤ Lc[i]'hi:=by
           by_cases hi0:i=0;subst hi0;exact le_rfl
           exact pairwise_iff_getElem.mp hsort_c 0 i hLc_pos hi (by omega)
         clear * - hle hi_eq hLc0_eq;omega
     clear * - h1 h2;omega
   have hv_lt_w:v - 1≤ w - 2:=by have h1:=Nat.le_of_dvd (by clear * - hw2;omega) hgw2;clear * - h1 hg_eq hw2_le;omega
   have hmin1:_e Lc 1=Lc[0]'hLc_pos:=by
     rw [_e,List.take_succ_eq_append_getElem hLc_pos,List.take_zero,List.nil_append,List.sum_singleton]
   have hkc1_2:2≤ q - 2 - k1:=by
     by_contra hlt;have h1:q - 2 - k1=1:=by clear * - hlt hkc1_pos;omega
     rw [h1,hmin1] at hj1_p;clear * - hj1_p hv_lt_w hLc0_eq hv3;omega
   have hkc2_2:2≤ p - 2 - k2:=by
     by_contra hlt;have h1:p - 2 - k2=1:=by clear * - hlt hkc2_pos;omega
     rw [h1,hmin1] at hj2_p;clear * - hj2_p hv_lt_w hLc0_eq hv3;omega
   have hLc_c:=_aO hsort_c (by clear * - hkc1_2;omega) (by clear * - hkc2_2;omega) hsum_C hmc_eq
   have hBp1_allw : ∀ x ∈ Bp1,x=w:=fun x hx => by
     have h1:=hBp1_ge' x hx;have h2:=(hBp1_bd x hx).2;clear * - h1 h2 hLb0_w;omega
   rcases exists_mem_of_ne_zero hBne with ⟨b0,hb0⟩;have hb0_w:b0=w:=hBp1_allw b0 (mem_of_le hB2_le_Bp1 hb0)
   have hgw:(v - 1) ∣ w:=by rw [← hg_eq,← hb0_w];exact hgB2 b0 hb0
   have hgdvd_B:(v - 1) ∣ (w+Bp1.sum):=dvd_add hgw (dvd_sum (fun x hx => by rw [hBp1_allw x hx];exact hgw))
   have hgdvd_C:(v - 1) ∣ (rC+Cp1.sum):=dvd_add (hrC_v1 ▸ dvd_rfl)
     (dvd_sum (fun y hy => by rw [hLc_c y ((mem_sort (· ≤ ·)).mpr hy),hLc0_eq]))
   have hBp1_sum:rB+Bp1.sum=Bp0.sum:=by have h:=congrArg Multiset.sum hBp_eq;simp only [sum_cons] at h;omega
   have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by have h:=congrArg Multiset.sum hCp_eq;simp only [sum_cons] at h;omega
   have hgdvd_2:(v - 1) ∣ 2:=by
     have hrhs:(v - 1) ∣ ((v - 1)+(rC+Cp1.sum)):=dvd_add dvd_rfl hgdvd_C;have hsub:=Nat.dvd_sub hrhs hgdvd_B
     have h2:((v - 1)+(rC+Cp1.sum)) - (w+Bp1.sum)=2:=by
       clear * - hB_sum hC_sum hBp1_sum hCp1_sum hrB_eq2 hv3;omega
     rwa [h2] at hsub
   have hv1_2:v - 1=2:=le_antisymm (Nat.le_of_dvd (by omega) hgdvd_2) (by clear * - hv3;omega)
   exact hnodiv 2 le_rfl (by rw [hrB_eq2]) (by rw [hrC_v1,hv1_2])
     (mem_add.mpr (Or.inl (hrB_eq2 ▸ hrB_in)))
 · have h1:g ∣ 1:=by
     by_cases hlt:Lc[0]'hLc_pos=v - 2
     · have hd:=Nat.dvd_sub (hrC_v1 ▸ hgrC) hgLc0
       rwa [show (v - 1) - Lc[0]'hLc_pos=1 by clear * - hlt hv3;omega] at hd
     · have hveq:Lc[0]'hLc_pos=v:=by clear * - hLc0_ge hLc0_le_v hLc0_eq hlt hv3;omega
       have hd:=Nat.dvd_sub (hveq ▸ hgLc0) (hrC_v1 ▸ hgrC)
       rwa [show v - (v - 1)=1 by clear * - hv3;omega] at hd
   have hle1:=Nat.le_of_dvd one_pos h1;clear * - hle1 hg2;omega

private lemma _be {d p q s w v rB rC k1 k2 f1 f2 k w2 : ℕ}
   {Bp0 Bp1 Cp0 Cp1 C1 C2_rem B2_rem:Multiset ℕ}
   (hd_eq:p+q+s=d) (hf1:3≤ f1) (hf2:3≤ f2) (hdf:f1+f2+s=d)
   (hw4:4≤ w) (hv3:3≤ v)
   (hrB_bd:2≤ rB∧rB≤ w) (hrC_bd:2≤ rC∧rC≤ v)
   (hrB_in:rB ∈ Bp0) (hBp_eq:Bp0=rB::ₘBp1) (hCp_eq:Cp0=rC::ₘCp1)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w)
   (hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ w) (hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hCgcd:(v::ₘCp0).gcd=1)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0)
   (hk1B:k1 < (Bp1.sort (· ≤ ·)).length)
   (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ (Cp1.sort (· ≤ ·)).length)
   (hj1_p:w+_a (Bp1.sort (· ≤ ·)) k1 < 1+_e (Cp1.sort (· ≤ ·)) (q - 2 - k1))
   (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ (Cp1.sort (· ≤ ·)).length)
   (hj2_p:w+_a (Bp1.sort (· ≤ ·)) k2 < 1+_e (Cp1.sort (· ≤ ·)) (p - 2 - k2))
   (hsum_C:(q - 2 - k1 - 1)+(p - 2 - k2 - 1)=(Cp1.sort (· ≤ ·)).length)
   (hmc_ge:(Cp1.sort (· ≤ ·)).sum≤ _a (Cp1.sort (· ≤ ·)) (q - 2 - k1 - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - k2 - 1))
   (hdelta:v+w+rB+(_a (Cp1.sort (· ≤ ·)) (q - 2 - k1 - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - k2 - 1) - (Cp1.sort (· ≤ ·)).sum) ≤
     rC+(Bp1.sort (· ≤ ·))[0]'(by omega)+3)
   (hgc:w+v≤ (Bp1.sort (· ≤ ·))[0]'(by omega)+(Cp1.sort (· ≤ ·))[0]'(by omega)+2)
   (hkf:k≤ f1 - 2)
   (hCsp:Cp1=C1+C2_rem) (hC1c:C1.card=f1 - 2 - k)
   (hC2_take:C2_rem=(((Cp1.sort (· ≤ ·)).take ((Cp1.sort (· ≤ ·)).length - (f1 - 2 - k)):List ℕ):Multiset ℕ))
   (hBle:B2_rem≤ Bp0) (hBne:B2_rem≠ 0) (hrB_nm:rB ∉ B2_rem)
   (hw2:2≤ w2) (hw2_le:w2≤ w - 1)
   (hBs:w2+B2_rem.sum=d - ((v - 1)+C1.sum)) (hBc:B2_rem.card=Bp0.card - k) :
   (((w2 - 1)::ₘB2_rem)+(rC::ₘC2_rem)).gcd * (f2 - 1)≤ d - ((v - 1)+C1.sum) - 1:=by
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp1_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by
   have h:=congrArg Multiset.sum hCp_eq;simp only [sum_cons] at h;omega
 have hCp1_card:Cp1.card+1=Cp0.card:=by
   have h:=congrArg Multiset.card hCp_eq;simp only [card_cons] at h;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk1B;omega
 have hLc_pos:0 < Lc.length:=by clear * - hkc1_pos hkc1_le;omega
 have hdelta':v+w+rB+(_a Lc (q - 2 - k1 - 1)+_a Lc (p - 2 - k2 - 1) - Lc.sum)≤ rC+Lb[0]'hLb_pos+3:=hdelta;have hLb0_le:Lb[0]'hLb_pos≤ w:=(hLb_bd _ (getElem_mem hLb_pos)).2
 have hLb0_ge:w - 1≤ Lb[0]'hLb_pos:=by clear * - hdelta' hmc_ge hrB_bd hrC_bd hw4 hv3;omega
 have hBp1_ge : ∀ x ∈ Bp1,Lb[0]'hLb_pos≤ x:=fun x hx => by
   have hmem:x ∈ Lb:=(mem_sort (· ≤ ·)).mpr hx
   rcases mem_iff_getElem.mp hmem with ⟨i,hi,rfl⟩
   by_cases hi0:i=0;subst hi0;exact le_rfl
   exact pairwise_iff_getElem.mp hsort_b 0 i hLb_pos hi (by omega)
 set d2:=d - ((v - 1)+C1.sum) - 1 with hd2_def
 have hB2_le_Bp1:B2_rem≤ Bp1:=by
   have h1:B2_rem≤ rB::ₘBp1:=hBp_eq ▸ hBle
   exact le_iff_count.mpr (fun a => by
     by_cases ha:a=rB
     · rw [ha,count_eq_zero.mpr hrB_nm];exact Nat.zero_le _
     · have:=le_iff_count.mp h1 a;rwa [Multiset.count_cons_of_ne ha] at this)
 have hC2_le:C2_rem≤ Cp1:=hCsp ▸ le_add_left _ _
 have hC2c:(f1 - 2 - k)+C2_rem.card=Cp1.card:=by
   have:=congrArg Multiset.card hCsp;simp only [card_add,hC1c] at this;omega
 have hC2s:C2_rem.sum+C1.sum=Cp1.sum:=by
   have:=congrArg Multiset.sum hCsp;simp only [sum_add] at this;omega
 have hsum_C2:rC+C2_rem.sum=d2:=by clear * - hC_sum hCp1_sum hC2s hd2_def hv3;omega
 have hB2_pos:1≤ B2_rem.card:=card_pos.mpr hBne
 have hcard_f2:B2_rem.card+(1+C2_rem.card)=f2 - 1:=by
   clear * - hBc hC2c hCp1_card hBC hd_eq hdf hf1 hf2 hkf hB2_pos;omega
 have hBs_d2:B2_rem.sum+w2=d2+1:=by clear * - hBs hd2_def hw2;omega
 set g:=(((w2 - 1)::ₘB2_rem)+(rC::ₘC2_rem)).gcd;change g * (f2 - 1)≤ d2
 by_cases hg1:g≤ 1
 · have h2b:=_b (s:=B2_rem) (m:=2) (fun x hx => (hBp_bd x (mem_of_le hBle hx)).1);have h2c:=_b (s:=C2_rem) (m:=2) (fun y hy => (hCp1_bd y (mem_of_le hC2_le hy)).1);nlinarith only [hg1,h2b,h2c,hBs_d2,hsum_C2,hcard_f2,hrC_bd.1,hw2]
 · have hg2:2≤ g:=by clear * - hg1;omega
   have hgw2:g ∣ (w2 - 1):=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
   have hg_le_w2:g≤ w2 - 1:=Nat.le_of_dvd (by clear * - hw2;omega) hgw2
   have h2g_B : ∀ x ∈ B2_rem,2 * g≤ x:=fun x hx => by
     have hgx:g ∣ x:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem hx)))
     have hxg:g < x:=by
       have h1:=hBp1_ge x (mem_of_le hB2_le_Bp1 hx);clear * - h1 hLb0_ge hg_le_w2 hw2_le hw4;omega
     rcases hgx with ⟨m,rfl⟩;have hm2:2≤ m:=by nlinarith only [hxg,hg2]
     change 2 * g≤ g * m;nlinarith only [hm2,hg2]
   have hsum_2g_B:=_b h2g_B
   have hg_not_C2:g ∉ rC::ₘC2_rem:=by
     intro hg_in;have hgrC:g ∣ rC:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
     have hC2_ne:C2_rem≠ 0:=by
       intro h0
       have hg_rC:g=rC:=by rw [h0] at hg_in;exact mem_singleton.mp hg_in
       rcases exists_mem_of_ne_zero hBne with ⟨b0,hb0⟩;have h1:=h2g_B b0 hb0;have h2:=le_sum_of_mem hb0;rw [h0,sum_zero,add_zero] at hsum_C2;clear * - h1 h2 hsum_C2 hBs_d2 hg_rC hw2 hg2;omega
     have hLc0_in:Lc[0]'hLc_pos ∈ C2_rem:=by
       rw [hC2_take,mem_coe]
       have hlen_pos:0 < (Lc.take (Lc.length - (f1 - 2 - k))).length:=by
         have hc_pos:=card_pos.mpr hC2_ne;rw [hC2_take,Multiset.coe_card] at hc_pos;exact hc_pos
       have h0:=getElem_mem hlen_pos;rwa [getElem_take] at h0
     have hgLc0:g ∣ Lc[0]'hLc_pos:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hLc0_in)))
     by_cases hrC_eq_v:rC=v
     · exact _b3 hw4 hv3 hrB_bd hrB_in hCp_eq hC2_le hCp1_bd hCgcd hnodiv
         hk1B hkc1_pos hkc1_le hj1_p hkc2_pos hkc2_le hj2_p hsum_C hmc_ge hdelta hgc hLb0_le
         hg2 hg_in hgrC hgLc0 hrC_eq_v
     · exact _b4 hv3 hrB_bd hrC_bd hrB_in hBp_eq hCp_eq hBp1_bd hCp1_bd
         hB_sum hC_sum hnodiv hk1B hkc1_pos hkc1_le hj1_p hkc2_pos hkc2_le hj2_p hsum_C hmc_ge hdelta hgc
         hLb0_le hBp1_ge hB2_le_Bp1 hBne hC2_le hw2 hw2_le hg2 hgw2 hg_in hgrC
         (fun x hx => gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem hx))))
         hgLc0 hrC_eq_v
   have h2g_C : ∀ y ∈ rC::ₘC2_rem,2 * g≤ y:=fun y hy => by
     have hgy:g ∣ y:=gcd_dvd (mem_add.mpr (Or.inr hy));rcases hgy with ⟨m,rfl⟩
     have hy2:2≤ g * m:=by
       rcases mem_cons.mp hy with h1 | h2;omega;exact (hCp1_bd _ (mem_of_le hC2_le h2)).1
     have hm0:m≠ 0:=by intro h;subst h;omega
     have hm1:m≠ 1:=by intro h;subst h;rw [mul_one] at hy;exact hg_not_C2 hy
     have hm2:2≤ m:=by omega
     change 2 * g≤ g * m;nlinarith only [hm2,hg2]
   have hsum_2g_C:=_b h2g_C;simp only [card_cons,sum_cons] at hsum_2g_C;nlinarith only [hsum_2g_B,hsum_2g_C,hBs_d2,hsum_C2,hcard_f2,hw2]

private lemma _ck {d p q w v rB rC w2 : ℕ} {Bp0 Bp1 Cp0 Cp1 C1 C2_rem B2_rem:Multiset ℕ}
   (hp3:3≤ p) (hw4:4≤ w) (hv3:3≤ v) (hrC_bd:2≤ rC∧rC≤ v)
   (hBp_eq:Bp0=rB::ₘBp1) (hCp_eq:Cp0=rC::ₘCp1)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v)
   (hC_sum:v+Cp0.sum=d) (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hp2_le:p - 2≤ Bp0.card) (hBp1_pos:1≤ Bp1.card) (hCp1_pos:1≤ Cp1.card)
   (hLb0_ge:w - 1≤ (Bp1.sort (· ≤ ·))[0]'(by rw [length_sort];omega))
   (hrC_ge:v - 1≤ rC) (hw_lt_v:w+1≤ v)
   (hgc:w+v≤ (Bp1.sort (· ≤ ·))[0]'(by rw [length_sort];omega) +
     (Cp1.sort (· ≤ ·))[0]'(by rw [length_sort];omega)+2)
   (hBp1_ge : ∀ x ∈ Bp1,(Bp1.sort (· ≤ ·))[0]'(by rw [length_sort];omega)≤ x)
   (hCp1_ge : ∀ y ∈ Cp1,(Cp1.sort (· ≤ ·))[0]'(by rw [length_sort];omega)≤ y)
   (hCsp:Cp1=C1+C2_rem) (hC1c:C1.card=p - 2 - (p - 2))
   (hBle:B2_rem≤ Bp0) (hrB_nm:rB ∉ B2_rem) (hw2:2≤ w2) (hw2_le_in:w2≤ w - 1)
   (hBs:w2+B2_rem.sum=d - ((v - 1)+C1.sum)) (hBc:B2_rem.card=Bp0.card - (p - 2)) :
   (((w2 - 1)::ₘB2_rem)+(rC::ₘC2_rem)).gcd * (q - 1)≤ d - ((v - 1)+C1.sum) - 1:=by
 have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by have h:=congrArg Multiset.sum hCp_eq;simp only [sum_cons] at h;omega
 have hCp1_card:Cp1.card+1=Cp0.card:=by have h:=congrArg Multiset.card hCp_eq;simp only [card_cons] at h;omega
 have hC1_0:C1=0:=card_eq_zero.mp (by clear * - hC1c;omega)
 have hC2_eq:C2_rem=Cp1:=by rw [hC1_0,zero_add] at hCsp;exact hCsp.symm
 have hB2_le_Bp1:B2_rem≤ Bp1:=by
   have h1:B2_rem≤ rB::ₘBp1:=hBp_eq ▸ hBle
   exact le_iff_count.mpr (fun a => by
     by_cases ha:a=rB;rw [ha,count_eq_zero.mpr hrB_nm];exact Nat.zero_le _
     have:=le_iff_count.mp h1 a;rwa [Multiset.count_cons_of_ne ha] at this)
 set d2:=d - ((v - 1)+C1.sum) - 1 with hd2_def
 have hsum_C2:rC+C2_rem.sum=d2:=by
   rw [hC2_eq];clear * - hC_sum hCp1_sum hd2_def hC1_0 hv3;simp only [hC1_0,sum_zero,add_zero] at hd2_def;omega
 have hcard_f2:B2_rem.card+(1+C2_rem.card)=q - 1:=by rw [hC2_eq];clear * - hBc hCp1_card hBC hp3 hp2_le;omega
 have hBs_d2:B2_rem.sum+w2=d2+1:=by clear * - hBs hd2_def hw2;omega
 set g:=(((w2 - 1)::ₘB2_rem)+(rC::ₘC2_rem)).gcd;change g * (q - 1)≤ d2
 by_cases hg1:g≤ 1
 · have h2b:=_b (s:=B2_rem) (m:=2) (fun x hx => (hBp_bd x (mem_of_le hBle hx)).1);have h2c:=_b (s:=C2_rem) (m:=2) (fun y hy => (hCp1_bd y (hC2_eq ▸ hy)).1);nlinarith only [hg1,h2b,h2c,hBs_d2,hsum_C2,hcard_f2,hrC_bd.1,hw2]
 · have hg2:2≤ g:=by clear * - hg1;omega
   have hgw2:g ∣ (w2 - 1):=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
   have hg_le:g≤ w - 2:=le_trans (Nat.le_of_dvd (by clear * - hw2;omega) hgw2) (by clear * - hw2_le_in;omega)
   have hLb0_le:(Bp1.sort (· ≤ ·))[0]'(by rw [length_sort];omega)≤ w :=
     (hBp_bd _ (hBp_eq ▸ mem_cons_of_mem ((mem_sort (· ≤ ·)).mp (getElem_mem (by rw [length_sort];omega))))).2
   have h2g_B : ∀ x ∈ B2_rem,2 * g≤ x:=fun x hx => by
     have hgx:g ∣ x:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem hx)))
     have hlt:g < x:=by have h1:=hBp1_ge x (mem_of_le hB2_le_Bp1 hx);clear * - h1 hLb0_ge hg_le hw4;omega
     rcases hgx with ⟨m,rfl⟩;have hm2:2≤ m:=by nlinarith only [hlt,hg2]
     change 2 * g≤ g * m;nlinarith only [hm2,hg2]
   have h2g_C : ∀ y ∈ rC::ₘC2_rem,2 * g≤ y:=fun y hy => by
     have hgy:g ∣ y:=gcd_dvd (mem_add.mpr (Or.inr hy))
     have hlt:g < y:=by
       rcases mem_cons.mp hy with rfl | hy'
       · clear * - hg_le hrC_ge hw_lt_v hw4;omega
       · have h1:=hCp1_ge y (hC2_eq ▸ hy');clear * - h1 hgc hLb0_le hg_le hw_lt_v hw4;omega
     rcases hgy with ⟨m,rfl⟩;have hm2:2≤ m:=by nlinarith only [hlt,hg2]
     change 2 * g≤ g * m;nlinarith only [hm2,hg2]
   have hsb:=_b h2g_B;have hsc:=_b h2g_C;simp only [card_cons,sum_cons] at hsc;nlinarith only [hsb,hsc,hBs_d2,hsum_C2,hcard_f2,hw2]

private lemma _bO {d p q s w v rB rC k2 : ℕ} {Bp0 Bp1 Cp0 Cp1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw4:4≤ w) (hv3:3≤ v)
   (hrB_bd:2≤ rB∧rB≤ w) (hrC_bd:2≤ rC∧rC≤ v)
   (hrB_in:rB ∈ Bp0) (hrC_in:rC ∈ Cp0)
   (hBp_eq:Bp0=rB::ₘBp1) (hCp_eq:Cp0=rC::ₘCp1)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w)
   (hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ w) (hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0)
   (hk2B:k2 < (Bp1.sort (· ≤ ·)).length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ (Cp1.sort (· ≤ ·)).length)
   (hj2_p:w+_a (Bp1.sort (· ≤ ·)) k2 < 1+_e (Cp1.sort (· ≤ ·)) (p - 2 - k2))
   (hj2_q:(v - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - k2 - 1) < 2+_e (Bp1.sort (· ≤ ·)) (k2+1))
   (hLc_lt:(Cp1.sort (· ≤ ·)).length < q - 2)
   (hrC_gt:w+rB+_a (Bp1.sort (· ≤ ·)) (p - 3) < rC+2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp1_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hBp1_sum:rB+Bp1.sum=Bp0.sum:=by
   have h:=congrArg Multiset.sum hBp_eq;simp only [sum_cons] at h;omega
 have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by
   have h:=congrArg Multiset.sum hCp_eq;simp only [sum_cons] at h;omega
 have hBp1_card:Bp1.card+1=Bp0.card:=by
   have h:=congrArg Multiset.card hBp_eq;simp only [card_cons] at h;omega
 have hCp1_card:Cp1.card+1=Cp0.card:=by
   have h:=congrArg Multiset.card hCp_eq;simp only [card_cons] at h;omega
 have hLb_sum:1+w+rB+Lb.sum=d:=by
   have h1:Lb.sum=Bp1.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hLc_sum:v+rC+Lc.sum=d:=by
   have h1:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hBC1:Lb.length+Lc.length=p+q - 5:=by omega
 have hCp_res:({rC}:Multiset ℕ)+Cp1=Cp0:=by rw [singleton_add,← hCp_eq]
 have hmono_b:=_a3 Lb (show k2≤ p - 3 by omega)
 have hgc_b:=_Q hsort_b hk2B
 have hmax_c_2:=_f (L:=Lc) (k:=p - 2 - k2 - 1) (fun y hy => (hLc_bd y hy).1) (by omega)
 have hLb0_le:Lb[0]'(by omega)≤ w:=(hLb_bd _ (getElem_mem (by omega))).2
 have hkc2_1:p - 2 - k2=1:=by omega
 have hk2_eq:k2=p - 3:=by omega
 have hLb0_ge:w - 1≤ Lb[0]'(by omega):=by omega
 have hrB3:rB≤ 3:=by omega
 have hrC_ge:v - 1≤ rC:=by omega
 have hw_lt_v:w+1≤ v:=by omega
 have hgc:=_c8 hsort_b hsort_c hk2B hkc2_pos hkc2_le hj2_p hj2_q
 have hBp1_ge : ∀ x ∈ Bp1,Lb[0]'(by omega)≤ x:=fun x hx => by
   have hmem:x ∈ Lb:=(mem_sort (· ≤ ·)).mpr hx
   rcases mem_iff_getElem.mp hmem with ⟨i,hi,rfl⟩
   by_cases hi0:i=0;subst hi0;exact le_rfl
   exact pairwise_iff_getElem.mp hsort_b 0 i (by omega) hi (by omega)
 have hCp1_ge : ∀ y ∈ Cp1,Lc[0]'(by omega)≤ y:=fun y hy => by
   have hmem:y ∈ Lc:=(mem_sort (· ≤ ·)).mpr hy
   rcases mem_iff_getElem.mp hmem with ⟨i,hi,rfl⟩
   by_cases hi0:i=0;subst hi0;exact le_rfl
   exact pairwise_iff_getElem.mp hsort_c 0 i (by omega) hi (by omega)
 set Lb_s:=Bp0.sort (· ≤ ·)
 have hLbs_eq:Lb_s=rB :: Lb:=by
   have hperm:Lb_s.Perm (rB :: Lb):=by
     rw [← Multiset.coe_eq_coe,sort_eq,
       show ((rB :: Lb:List ℕ):Multiset ℕ)=rB::ₘ(Lb:Multiset ℕ) from rfl,
       sort_eq,hBp_eq]
   have hsort_r:(rB :: Lb).Pairwise (· ≤ ·):=List.pairwise_cons.mpr ⟨fun x hx => by
     have:=hBp1_ge x ((mem_sort (· ≤ ·)).mp hx);omega,hsort_b⟩
   exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (pairwise_sort Bp0 (· ≤ ·)) hsort_r
 have hmin_p2:_e Lb_s (p - 2)=rB+_e Lb (p - 3):=by
   rw [hLbs_eq,_e,show p - 2=(p - 3)+1 by omega,List.take_succ_cons,List.sum_cons];rfl
 have hmin_le_max:_e Lb (p - 3)≤ _a Lb (p - 3):=_i hsort_b (by omega)
 have hmin_le_max_s:_e Lb_s (p - 2)≤ _a Lb_s (p - 2) :=
   _i (pairwise_sort Bp0 (· ≤ ·)) (by rw [length_sort];omega)
 have h2b_p3:=_M (L:=Lb) (k:=p - 3) (fun x hx => (hLb_bd x hx).1) (by omega)
 have h2c_all:2 * Lc.length≤ Lc.sum:=by simpa [_a] using _f (fun y hy => (hLc_bd y hy).1) (k:=Lc.length) le_rfl
 have hcomp_b:=_d Lb (k:=p - 3) (by omega)
 have h2b_rem:=_f (L:=Lb) (k:=Lb.length - (p - 3)) (fun x hx => (hLb_bd x hx).1) (by omega)
 have hmax_s_ge:2 * (p - 2)≤ _a Lb_s (p - 2) :=
   _f (L:=Lb_s) (k:=p - 2) (fun x hx => (hBp_bd x ((mem_sort (· ≤ ·)).mp hx)).1)
     (by rw [length_sort];omega)
 have hov_p2:max (max (2+_e Lb_s (p - 2)) (1+_e Lc (p - 2 - (p - 2)))) p ≤
     min (min (w+_a Lb_s (p - 2)) ((v - 1)+_a Lc (p - 2 - (p - 2)))) (d - q):=by
   rw [Nat.sub_self,show _e Lc 0=0 from rfl,show _a Lc 0=0 by simp [_a]]
   have hdq_bd:2+rB+_e Lb (p - 3)≤ d - q:=by
     clear * - hLb_sum hLc_sum hcomp_b h2b_rem h2c_all hBC1 hmin_le_max hrC_gt hk2B hk2_eq hw4 hv3 hp3 hpq hd_eq;omega
   clear * - hmin_p2 hmin_le_max hmin_le_max_s hmax_s_ge h2b_p3 hrB_bd hrC_gt hrC_bd hw4 hv3 hp3 hpq hs2 hd_eq hdq_bd;omega
 have hres:=_ac (f1:=p) (f2:=q) (k:=p - 2) hp3 (by clear * - hp3 hpq;omega) hd_eq hw4 hv3
   hrB_bd hrC_bd hrB_in hrC_in hBp_eq hCp_eq hBp_bd hBp1_bd hCp1_bd hB_sum hC_sum
   (by simp only [card_zero,card_singleton];clear * - hBC hCp1_card;omega) hnodiv
   hrB3 (by change 0 < Lb.length;clear * - hk2B;omega) hLb0_ge hrC_ge
   (fun h => ⟨by change Lb[0]'(by clear * - hk2B;omega)=w;clear * - h hrC_gt hrC_bd hj2_q hmono_b hgc_b hLb0_le hw4 hv3;omega,
              by clear * - h hrC_gt hrC_bd hj2_q hmono_b hgc_b hLb0_le hw4 hv3;omega⟩)
   (fun h1 h2 => by change Lb[0]'(by clear * - hk2B;omega)=w;clear * - h1 h2 hrC_gt hrC_bd hj2_q hmono_b hgc_b hLb0_le hw4 hv3;omega)
   (fun C1 C2_rem B2_rem w2 hCsp hC1c _ hBle _ hrB_nm hw2 hw2_le_in hBs hBc =>
     _ck hp3 hw4 hv3 hrC_bd hBp_eq hCp_eq hBp_bd hCp1_bd hC_sum hBC
       (by clear * - hk2B hLb_len hBp1_card hk2_eq;omega)
       (by clear * - hk2B hLb_len;omega) (by clear * - hkc2_pos hkc2_le hLc_len;omega)
       hLb0_ge hrC_ge hw_lt_v hgc hBp1_ge hCp1_ge hCsp hC1c hBle hrB_nm hw2 hw2_le_in hBs hBc)
   (by clear * - hk2B hLb_len hBp1_card hk2_eq;omega) le_rfl (by omega) hov_p2
 rcases hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 exact ⟨x,y,z,hfx,by simpa using hfy,by rwa [hCp_res] at hfz,hxyz,htr⟩

private lemma _bv {d p q s w v rB rC k1 k2 : ℕ} {Bp0 Bp1 Cp0 Cp1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw4:4≤ w) (hv3:3≤ v)
   (hrB_bd:2≤ rB∧rB≤ w) (hrC_bd:2≤ rC∧rC≤ v)
   (hrB_in:rB ∈ Bp0) (hrC_in:rC ∈ Cp0)
   (hBp_eq:Bp0=rB::ₘBp1) (hCp_eq:Cp0=rC::ₘCp1)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w)
   (hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ w) (hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hCgcd:(v::ₘCp0).gcd=1)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0)
   (hk1B:k1 < (Bp1.sort (· ≤ ·)).length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ (Cp1.sort (· ≤ ·)).length)
   (hj1_p:w+_a (Bp1.sort (· ≤ ·)) k1 < 1+_e (Cp1.sort (· ≤ ·)) (q - 2 - k1))
   (hj1_q:(v - 1)+_a (Cp1.sort (· ≤ ·)) (q - 2 - k1 - 1) < 2+_e (Bp1.sort (· ≤ ·)) (k1+1))
   (hk2B:k2 < (Bp1.sort (· ≤ ·)).length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ (Cp1.sort (· ≤ ·)).length)
   (hj2_p:w+_a (Bp1.sort (· ≤ ·)) k2 < 1+_e (Cp1.sort (· ≤ ·)) (p - 2 - k2))
   (hj2_q:(v - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - k2 - 1) < 2+_e (Bp1.sort (· ≤ ·)) (k2+1))
   (hep_p_lo:(2+_e (Bp1.sort (· ≤ ·)) (max 0 (p - 2 - (Cp1.sort (· ≤ ·)).length)) ≤
       (v - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - max 0 (p - 2 - (Cp1.sort (· ≤ ·)).length))) ∧
     (2+_e (Bp1.sort (· ≤ ·)) (max 0 (p - 2 - (Cp1.sort (· ≤ ·)).length))≤ d - q) ∧
     (p≤ (v - 1)+_a (Cp1.sort (· ≤ ·)) (p - 2 - max 0 (p - 2 - (Cp1.sort (· ≤ ·)).length))))
   (hep_q_lo:(2+_e (Bp1.sort (· ≤ ·)) (max 0 (q - 2 - (Cp1.sort (· ≤ ·)).length)) ≤
       (v - 1)+_a (Cp1.sort (· ≤ ·)) (q - 2 - max 0 (q - 2 - (Cp1.sort (· ≤ ·)).length))) ∧
     (2+_e (Bp1.sort (· ≤ ·)) (max 0 (q - 2 - (Cp1.sort (· ≤ ·)).length))≤ d - p) ∧
     (q≤ (v - 1)+_a (Cp1.sort (· ≤ ·)) (q - 2 - max 0 (q - 2 - (Cp1.sort (· ≤ ·)).length)))) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp1_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hCp_res:({rC}:Multiset ℕ)+Cp1=Cp0:=by rw [singleton_add,← hCp_eq]
 have hBp1_sum:rB+Bp1.sum=Bp0.sum:=by
   have h:=congrArg Multiset.sum hBp_eq;simp only [sum_cons] at h;omega
 have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by
   have h:=congrArg Multiset.sum hCp_eq;simp only [sum_cons] at h;omega
 have hBp1_card:Bp1.card+1=Bp0.card:=by
   have h:=congrArg Multiset.card hBp_eq;simp only [card_cons] at h;omega
 have hCp1_card:Cp1.card+1=Cp0.card:=by
   have h:=congrArg Multiset.card hCp_eq;simp only [card_cons] at h;omega
 have hLb_sum:1+w+rB+Lb.sum=d:=by
   have h1:Lb.sum=Bp1.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hLc_sum:v+rC+Lc.sum=d:=by
   have h1:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hBC1:Lb.length+Lc.length=p+q - 5:=by omega
 have hdd:=_cc hsort_b hsort_c (by omega) hv3 hrB_bd.1 hrB_bd.2 hrC_bd.1 hrC_bd.2
   (fun y hy => (hLc_bd y hy).2) hLb_sum hLc_sum hBC1
   hk1B hkc1_pos hkc1_le hj1_p hj1_q hk2B hkc2_pos hkc2_le hj2_p hj2_q
 rcases hdd with ⟨_,hsum_C,hmc_ge,hdelta,hgc⟩
 have hLb0_le:Lb[0]'(by omega)≤ w:=(hLb_bd _ (getElem_mem (by omega))).2
 have hrB3:rB≤ 3:=by omega
 have hLb0_ge:w - 1≤ Lb[0]'(by omega):=by omega
 have hrC_ge:v - 1≤ rC:=by omega
 have hBp1_ge : ∀ x ∈ Bp1,Lb[0]'(by omega)≤ x:=fun x hx => by
   have hmem:x ∈ Lb:=(mem_sort (· ≤ ·)).mpr hx
   rcases mem_iff_getElem.mp hmem with ⟨i,hi,rfl⟩
   by_cases hi0:i=0;subst hi0;exact le_rfl
   exact pairwise_iff_getElem.mp hsort_b 0 i (by omega) hi (by omega)
 set Lb_s:=Bp0.sort (· ≤ ·)
 have hsort_bs:Lb_s.Pairwise (· ≤ ·):=pairwise_sort Bp0 (· ≤ ·)
 have hLbs_len:Lb_s.length=Bp0.card:=length_sort (· ≤ ·)
 have hLbs_bd : ∀ x ∈ Lb_s,2≤ x∧x≤ w:=fun x hx => hBp_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLbs_sum':1+w+Lb_s.sum=d:=by
   have h1:Lb_s.sum=Bp0.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hLbs_sum:1+w+(0:Multiset ℕ).sum+Lb_s.sum=d:=by
   simp only [sum_zero,add_zero];exact hLbs_sum'
 have hLc_sum_s:v+({rC}:Multiset ℕ).sum+Lc.sum=d:=by
   simp only [sum_singleton];exact hLc_sum
 have hBC_s:Lb_s.length+Lc.length+(0:Multiset ℕ).card+({rC}:Multiset ℕ).card=p+q - 3:=by
   simp only [card_zero,card_singleton];omega
 have hLbs_eq:Lb_s=rB :: Lb:=by
   have hperm:Lb_s.Perm (rB :: Lb):=by
     rw [← Multiset.coe_eq_coe,sort_eq,
       show ((rB :: Lb:List ℕ):Multiset ℕ)=rB::ₘ(Lb:Multiset ℕ) from rfl,
       sort_eq,hBp_eq]
   have hsort_r:(rB :: Lb).Pairwise (· ≤ ·):=List.pairwise_cons.mpr ⟨fun x hx => by
     have:=hBp1_ge x ((mem_sort (· ≤ ·)).mp hx);omega,hsort_b⟩
   exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsort_bs hsort_r
 have hmin_le_opp : ∀ j,j≤ Lb.length→ _e Lb_s j≤ _e Lb j:=fun j hj => by
   cases j with
   | zero => simp [_e]
   | succ m =>
     have hm:m < Lb.length:=by clear * - hj;omega
     rw [hLbs_eq,_e,List.take_succ_cons,List.sum_cons]
     have htake:_e Lb (m+1)=(Lb.take m).sum+Lb[m]'hm:=by
       rw [_e,List.take_succ_eq_append_getElem hm,sum_append,List.sum_singleton]
     have hle:=hBp1_ge (Lb[m]'hm) ((mem_sort (· ≤ ·)).mp (getElem_mem hm))
     rw [htake];clear * - hle hLb0_ge hrB3 hw4;omega
 have hep_sp_hi:=_aY (f1:=p) (f2:=q) hp3 (by clear * - hp3 hpq;omega) hs2 hd_eq (by clear * - hw4;omega) hv3 hrC_bd.1
   hLbs_bd hLc_bd hLbs_sum' hLc_sum (by clear * - hBC_s;simp only [card_zero,card_singleton] at hBC_s;omega)
 have hep_sp_lo:(2+_e Lb_s (max 0 (p - 2 - Lc.length))≤ (v - 1)+_a Lc (p - 2 - max 0 (p - 2 - Lc.length))) ∧
     (2+_e Lb_s (max 0 (p - 2 - Lc.length))≤ d - q) ∧
     (p≤ (v - 1)+_a Lc (p - 2 - max 0 (p - 2 - Lc.length))):=by
   have hle:=hmin_le_opp (max 0 (p - 2 - Lc.length)) (by clear * - hBC1 hp3 hpq;omega)
   exact ⟨by clear * - hle hep_p_lo;omega,by clear * - hle hep_p_lo;omega,hep_p_lo.2.2⟩
 rcases _B (f1:=p) (f2:=q) (B_res:=0) (C_res:={rC}) hsort_bs hsort_c hp3 (by clear * - hp3 hpq;omega) hs2 hd_eq
     (by clear * - hw4;omega) hv3 (by clear * - hw4 hv3;omega)
     (by simp only [card_zero,card_singleton,sum_zero,sum_singleton];clear * - hrC_bd;omega)
     hLbs_bd hLc_bd hLbs_sum hLc_sum_s hBC_s (by simp only [card_zero,card_singleton];clear * - hp3 hpq;omega)
     hep_sp_hi hep_sp_lo with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨ks2,hks2B,hkcs2_pos,hkcs2_le,hjs2_p,hjs2_q⟩
 · have hres:=_ac (f1:=p) (f2:=q) hp3 (by clear * - hp3 hpq;omega) hd_eq hw4 hv3
     hrB_bd hrC_bd hrB_in hrC_in hBp_eq hCp_eq hBp_bd hBp1_bd hCp1_bd hB_sum hC_sum
     (by rw [← hLbs_len,← hLc_len];exact hBC_s) hnodiv hrB3 (by change 0 < Lb.length;clear * - hk1B;omega) hLb0_ge hrC_ge
     (fun h => ⟨by change Lb[0]'(by clear * - hk1B;omega)=w;clear * - h hdelta hmc_ge hrC_bd hLb0_le hw4 hv3;omega,
                by clear * - h hdelta hmc_ge hrC_bd hLb0_le hw4 hv3;omega⟩)
     (fun h1 h2 => by change Lb[0]'(by clear * - hk1B;omega)=w;clear * - h1 h2 hdelta hmc_ge hrC_bd hLb0_le hw4 hv3;omega)
     (fun C1 C2_rem B2_rem w2 => _be (f1:=p) (f2:=q) hd_eq hp3 (by clear * - hp3 hpq;omega) hd_eq
       hw4 hv3 hrB_bd hrC_bd hrB_in hBp_eq hCp_eq hBp_bd hBp1_bd hCp1_bd hB_sum hC_sum hBC hCgcd hnodiv
       hk1B hkc1_pos hkc1_le hj1_p hkc2_pos hkc2_le hj2_p hsum_C hmc_ge hdelta hgc hkf)
     (by rw [← hLbs_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
   rcases hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,hfx,by simpa using hfy,by rwa [hCp_res] at hfz,hxyz,htr⟩
 have hqp_d:q+p+s=d:=by clear * - hd_eq;omega
 have hBC_s_q:Lb_s.length+Lc.length+(0:Multiset ℕ).card+({rC}:Multiset ℕ).card=q+p - 3:=by
   rw [add_comm q p];exact hBC_s
 have hep_sq_hi:=_aY (f1:=q) (f2:=p) (by clear * - hp3 hpq;omega) hp3 hs2 hqp_d (by clear * - hw4;omega) hv3 hrC_bd.1
   hLbs_bd hLc_bd hLbs_sum' hLc_sum (by clear * - hBC_s_q;simp only [card_zero,card_singleton] at hBC_s_q;omega)
 have hep_sq_lo:(2+_e Lb_s (max 0 (q - 2 - Lc.length))≤ (v - 1)+_a Lc (q - 2 - max 0 (q - 2 - Lc.length))) ∧
     (2+_e Lb_s (max 0 (q - 2 - Lc.length))≤ d - p) ∧
     (q≤ (v - 1)+_a Lc (q - 2 - max 0 (q - 2 - Lc.length))):=by
   have hle:=hmin_le_opp (max 0 (q - 2 - Lc.length)) (by clear * - hBC1 hp3 hpq;omega)
   exact ⟨by clear * - hle hep_q_lo;omega,by clear * - hle hep_q_lo;omega,hep_q_lo.2.2⟩
 rcases _B (f1:=q) (f2:=p) (B_res:=0) (C_res:={rC}) hsort_bs hsort_c (by clear * - hp3 hpq;omega) hp3 hs2 hqp_d
     (by clear * - hw4;omega) hv3 (by clear * - hw4 hv3;omega)
     (by simp only [card_zero,card_singleton,sum_zero,sum_singleton];clear * - hrC_bd;omega)
     hLbs_bd hLc_bd hLbs_sum hLc_sum_s hBC_s_q (by simp only [card_zero,card_singleton];clear * - hp3 hpq;omega)
     hep_sq_hi hep_sq_lo with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨ks1,hks1B,hkcs1_pos,hkcs1_le,hjs1_p,hjs1_q⟩
 · have hres:=_ac (f1:=q) (f2:=p) (by clear * - hp3 hpq;omega) hp3 hqp_d hw4 hv3
     hrB_bd hrC_bd hrB_in hrC_in hBp_eq hCp_eq hBp_bd hBp1_bd hCp1_bd hB_sum hC_sum
     (by rw [← hLbs_len,← hLc_len];exact hBC_s_q) hnodiv hrB3 (by change 0 < Lb.length;clear * - hk1B;omega) hLb0_ge hrC_ge
     (fun h => ⟨by change Lb[0]'(by clear * - hk1B;omega)=w;clear * - h hdelta hmc_ge hrC_bd hLb0_le hw4 hv3;omega,
                by clear * - h hdelta hmc_ge hrC_bd hLb0_le hw4 hv3;omega⟩)
     (fun h1 h2 => by change Lb[0]'(by clear * - hk1B;omega)=w;clear * - h1 h2 hdelta hmc_ge hrC_bd hLb0_le hw4 hv3;omega)
     (fun C1 C2_rem B2_rem w2 => _be (f1:=q) (f2:=p) hd_eq (by clear * - hp3 hpq;omega) hp3 hqp_d
       hw4 hv3 hrB_bd hrC_bd hrB_in hBp_eq hCp_eq hBp_bd hBp1_bd hCp1_bd hB_sum hC_sum hBC hCgcd hnodiv
       hk1B hkc1_pos hkc1_le hj1_p hkc2_pos hkc2_le hj2_p hsum_C hmc_ge hdelta hgc hkf)
     (by rw [← hLbs_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
   rcases hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],by simpa using hfy,by rwa [hCp_res] at hfz,hxyz,htr⟩
 exact False.elim (_bn hsort_bs hsort_c (by clear * - hw4;omega) hv3 hrC_bd.1 (by clear * - hrC_bd hw4;omega)
   (fun x hx => (hLbs_bd x hx).2) (fun y hy => (hLc_bd y hy).2)
   hLbs_sum' hLc_sum (by simp only [card_singleton,card_zero] at hBC_s;clear * - hBC_s;omega)
   hks1B hkcs1_pos hkcs1_le hjs1_p hjs1_q hks2B hkcs2_pos hkcs2_le hjs2_p hjs2_q)

private lemma _bA {d p q s w v rB rC : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw4:4≤ w) (hv3:3≤ v)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hBp_card2:2≤ Bp0.card) (hCp_card2:2≤ Cp0.card)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hCgcd:(v::ₘCp0).gcd=1)
   (hrB_in:rB ∈ Bp0) (hrC_in:rC ∈ Cp0)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 have hrB_bd:2≤ rB∧rB≤ w:=hBp_bd rB hrB_in;have hrC_bd:2≤ rC∧rC≤ v:=hCp_bd rC hrC_in
 have hrBC_5:5≤ rB+rC:=by
   by_contra hlt
   have hrB2:rB=2:=by omega
   have hrC2:rC=2:=by omega
   exact hnodiv 2 le_rfl (by rw [hrB2]) (by rw [hrC2])
     (mem_add.mpr (Or.inl (hrB2 ▸ hrB_in)))
 set Bp1:=Bp0.erase rB;set Cp1:=Cp0.erase rC;have hBp_eq:Bp0=rB::ₘBp1:=(cons_erase hrB_in).symm;have hCp_eq:Cp0=rC::ₘCp1:=(cons_erase hrC_in).symm
 have hBp_res:({rB}:Multiset ℕ)+Bp1=Bp0:=by rw [singleton_add,← hBp_eq]
 have hCp_res:({rC}:Multiset ℕ)+Cp1=Cp0:=by rw [singleton_add,← hCp_eq]
 have hBp1_sum:rB+Bp1.sum=Bp0.sum:=by
   have h:=congrArg Multiset.sum hBp_eq;simp only [sum_cons] at h;omega
 have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by
   have h:=congrArg Multiset.sum hCp_eq;simp only [sum_cons] at h;omega
 have hBp1_card:Bp1.card+1=Bp0.card:=by
   have h:=congrArg Multiset.card hBp_eq;simp only [card_cons] at h;omega
 have hCp1_card:Cp1.card+1=Cp0.card:=by
   have h:=congrArg Multiset.card hCp_eq;simp only [card_cons] at h;omega
 have hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ w:=fun x hx => hBp_bd x (mem_of_mem_erase hx);have hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v:=fun y hy => hCp_bd y (mem_of_mem_erase hy)
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w:=fun x hx => hBp1_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hLb_sum:1+w+rB+Lb.sum=d:=by
   have h1:Lb.sum=Bp1.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hLc_sum:v+rC+Lc.sum=d:=by
   have h1:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hBC1:Lb.length+Lc.length=p+q - 5:=by omega
 have hnodiv' : ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ ({rB}:Multiset ℕ)+Bp1+({rC}+Cp1):=by
   intro g hg2 h1 h2 hm;rw [hBp_res,hCp_res] at hm;exact hnodiv g hg2 h1 h2 hm
 have hB1_tot:1+w+({rB}:Multiset ℕ).sum+Bp1.sum=d:=by simp only [sum_singleton];omega
 have hC1_tot:v+({rC}:Multiset ℕ).sum+Cp1.sum=d:=by simp only [sum_singleton];omega
 have hBC_opp:Bp1.card+Cp1.card+({rB}:Multiset ℕ).card+({rC}:Multiset ℕ).card=p+q - 3:=by
   simp only [card_singleton];omega
 have hep_p:=_aM hsort_b hsort_c hp3 hpq hs2 hd_eq (by omega) hv3
   hrB_bd.1 hrB_bd.2 hrC_bd.1 hrC_bd.2 (by omega) (by omega) hLb_bd hLc_bd hLb_sum hLc_sum hBC1
 rcases _B (f1:=p) (f2:=q) (B_res:={rB}) (C_res:={rC}) hsort_b hsort_c hp3 (by omega) hs2 hd_eq
     (by omega) hv3 (by omega) (by simp only [card_singleton,sum_singleton];omega) hLb_bd hLc_bd
     (by simp only [sum_singleton];exact hLb_sum) (by simp only [sum_singleton];exact hLc_sum)
     (by simp only [card_singleton];omega) (by simp only [card_singleton];omega) hep_p.1 hep_p.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k2,hk2B,hkc2_pos,hkc2_le,hj2_p,hj2_q⟩
 · rw [← hBp_res,← hCp_res]
   exact _p (f1:=p) (f2:=q) hp3 (by omega) hd_eq (by omega) hv3 (by omega)
     (by simp) (nodup_singleton _) (by simp) (nodup_singleton _)
     (fun x hx => by rw [mem_singleton.mp hx];exact hrB_bd)
     (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd)
     (by simp only [card_singleton,sum_singleton];omega)
     hBp1_bd hCp1_bd hB1_tot hC1_tot hBC_opp
     (mem_add.mpr (Or.inl (mem_singleton_self _)))
     (mem_add.mpr (Or.inr (mem_singleton_self _))) hnodiv'
     (by rw [← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
 by_cases hQ_ok:Lc.length < q - 2→ rC+2≤ w+rB+_a Lb (p - 3)
 · have hqp_d:q+p+s=d:=by clear * - hd_eq;omega
   have hBC_opp_q:Bp1.card+Cp1.card+({rB}:Multiset ℕ).card+({rC}:Multiset ℕ).card=q+p - 3:=by
     rw [add_comm q p];exact hBC_opp
   have hBC_len_q:Lb.length+Lc.length+({rB}:Multiset ℕ).card+({rC}:Multiset ℕ).card=q+p - 3:=by
     rw [hLb_len,hLc_len];exact hBC_opp_q
   have hep_q:=_aN hsort_b hsort_c hp3 hpq hs2 hd_eq (by clear * - hw4;omega) hv3
     hrB_bd.1 hrB_bd.2 hrC_bd.1 hrC_bd.2 hLb_bd hLc_bd hLb_sum hLc_sum hBC1
     hk2B hkc2_pos hkc2_le hj2_p hj2_q hQ_ok
   rcases _B (f1:=q) (f2:=p) (B_res:={rB}) (C_res:={rC}) hsort_b hsort_c (by clear * - hp3 hpq;omega) hp3 hs2 hqp_d
       (by clear * - hw4;omega) hv3 (by clear * - hw4 hv3;omega)
       (by simp only [card_singleton,sum_singleton];clear * - hrBC_5;omega) hLb_bd hLc_bd
       (by simp only [sum_singleton];exact hLb_sum) (by simp only [sum_singleton];exact hLc_sum)
       hBC_len_q (by simp only [card_singleton];clear * - hp3 hpq;omega) hep_q.1 hep_q.2 with
     ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k1,hk1B,hkc1_pos,hkc1_le,hj1_p,hj1_q⟩
   · have hswap:=_p (f1:=q) (f2:=p) (B_res:={rB}) (C_res:={rC}) (by clear * - hp3 hpq;omega) hp3 hqp_d
       (by clear * - hw4;omega) hv3 (by clear * - hw4 hv3;omega) (by simp) (nodup_singleton _) (by simp) (nodup_singleton _)
       (fun x hx => by rw [mem_singleton.mp hx];exact hrB_bd)
       (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd)
       (by simp only [card_singleton,sum_singleton];clear * - hrBC_5;omega)
       hBp1_bd hCp1_bd hB1_tot hC1_tot hBC_opp_q
       (mem_add.mpr (Or.inl (mem_singleton_self _)))
       (mem_add.mpr (Or.inr (mem_singleton_self _))) hnodiv'
       (by rw [← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
     rcases hswap with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     exact ⟨x,y,z,by rw [hfx,cons_swap],by rwa [hBp_res] at hfy,by rwa [hCp_res] at hfz,hxyz,htr⟩
   · exact _bv hp3 hpq hs2 hd_eq hw4 hv3 hrB_bd hrC_bd hrB_in hrC_in
       hBp_eq hCp_eq hBp_bd hBp1_bd hCp1_bd hB_sum hC_sum hBC hCgcd hnodiv
       hk1B hkc1_pos hkc1_le hj1_p hj1_q hk2B hkc2_pos hkc2_le hj2_p hj2_q hep_p.2 hep_q.2
 · push Not at hQ_ok
   exact _bO hp3 hpq hs2 hd_eq hw4 hv3 hrB_bd hrC_bd hrB_in hrC_in
     hBp_eq hCp_eq hBp_bd hBp1_bd hCp1_bd hB_sum hC_sum hBC hnodiv
     hk2B hkc2_pos hkc2_le hj2_p hj2_q hQ_ok.1 hQ_ok.2

private lemma _bM {d p q s v rC : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hv4:4≤ v)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ 3) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hBp_card2:2≤ Bp0.card) (hCp_card3:3≤ Cp0.card)
   (hB_sum:1+3+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (h2in:2 ∈ Bp0) (h3in:3 ∈ Bp0)
   (hrC_in:rC ∈ Cp0) (hrC_nd3 : ¬ (3 ∣ rC)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 have hrC_bd:=hCp_bd rC hrC_in;set Bp1:=Bp0.erase 3;set Cp1:=Cp0.erase rC;have hBp_eq:Bp0=3::ₘBp1:=(cons_erase h3in).symm;have hCp_eq:Cp0=rC::ₘCp1:=(cons_erase hrC_in).symm
 have hBp1_sum:3+Bp1.sum=Bp0.sum:=by
   have h:=congrArg Multiset.sum hBp_eq;simp only [sum_cons] at h;omega
 have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by
   have h:=congrArg Multiset.sum hCp_eq;simp only [sum_cons] at h;omega
 have hBp1_card:Bp1.card+1=Bp0.card:=by
   have h:=congrArg Multiset.card hBp_eq;simp only [card_cons] at h;omega
 have hCp1_card:Cp1.card+1=Cp0.card:=by
   have h:=congrArg Multiset.card hCp_eq;simp only [card_cons] at h;omega
 have h2_in_Bp1:2 ∈ Bp1:=(mem_erase_of_ne (by omega)).mpr h2in
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ 3:=fun x hx => hBp_bd x (mem_of_mem_erase hx);have hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v:=fun y hy => hCp_bd y (mem_of_mem_erase hy)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ 3:=fun x hx => hBp1_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hLb_sum:1+3+3+Lb.sum=d:=by
   have h1:Lb.sum=Bp1.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hLc_sum:v+rC+Lc.sum=d:=by
   have h1:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hBC1:Lb.length+Lc.length=p+q - 5:=by omega
 have hLb_pos:0 < Lb.length:=by clear * - hLb_len hBp1_card hBp_card2;omega
 have hLb0_2:Lb[0]'hLb_pos=2:=by
   have h1:=(hLb_bd (Lb[0]'hLb_pos) (getElem_mem hLb_pos)).1
   have h2m:2 ∈ Lb:=(mem_sort (· ≤ ·)).mpr h2_in_Bp1
   rcases mem_iff_getElem.mp h2m with ⟨i,hi,hi_eq⟩
   have hle:Lb[0]'hLb_pos≤ Lb[i]'hi:=by
     by_cases hi0:i=0;subst hi0;exact le_rfl
     exact pairwise_iff_getElem.mp hsort_b 0 i hLb_pos hi (by omega)
   clear * - h1 hle hi_eq;omega
 have hnodiv : ∀ g : ℕ,2≤ g→ g ∣ 3→ g ∣ rC→ g ∉ ({3}:Multiset ℕ)+Bp1+({rC}+Cp1):=by
   intro g hg2 hg3 hgr _
   have hle:=Nat.le_of_dvd (by omega) hg3
   have hor:g=2∨g=3:=by omega
   have hg_eq3:g=3:=by
     rcases hor with rfl | rfl
     · exact absurd hg3 (by decide)
     · rfl
   exact hrC_nd3 (hg_eq3 ▸ hgr)
 have hB1_tot:1+3+({3}:Multiset ℕ).sum+Bp1.sum=d:=by simp only [sum_singleton];omega
 have hC1_tot:v+({rC}:Multiset ℕ).sum+Cp1.sum=d:=by simp only [sum_singleton];omega
 have hBC_opp:Bp1.card+Cp1.card+({3}:Multiset ℕ).card+({rC}:Multiset ℕ).card=p+q - 3:=by
   simp only [card_singleton];omega
 have hep_p:=_aM hsort_b hsort_c hp3 hpq hs2 hd_eq le_rfl (by omega)
   (by omega) le_rfl hrC_bd.1 hrC_bd.2 (by omega) (by omega) hLb_bd hLc_bd hLb_sum hLc_sum hBC1
 rcases _B (f1:=p) (f2:=q) (B_res:={3}) (C_res:={rC}) hsort_b hsort_c hp3 (by omega) hs2 hd_eq
     le_rfl (by omega) (by omega) (by simp only [card_singleton,sum_singleton];omega) hLb_bd hLc_bd
     (by simp only [sum_singleton];exact hLb_sum) (by simp only [sum_singleton];exact hLc_sum)
     (by simp only [card_singleton];omega) (by simp only [card_singleton];omega) hep_p.1 hep_p.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k2,hk2B,hkc2_pos,hkc2_le,hj2_p,hj2_q⟩
 · rw [show Bp0={3}+Bp1 by rw [singleton_add,← hBp_eq],
       show Cp0={rC}+Cp1 by rw [singleton_add,← hCp_eq]]
   exact _p (f1:=p) (f2:=q) hp3 (by omega) hd_eq le_rfl (by omega) (by omega)
     (by simp) (nodup_singleton _) (by simp) (nodup_singleton _)
     (fun x hx => by rw [mem_singleton.mp hx];omega)
     (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd)
     (by simp only [card_singleton,sum_singleton];omega)
     hBp1_bd hCp1_bd hB1_tot hC1_tot hBC_opp
     (mem_add.mpr (Or.inl (mem_singleton_self _)))
     (mem_add.mpr (Or.inr (mem_singleton_self _))) hnodiv
     (by rw [← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
 have hQ_ok:Lc.length < q - 2→ rC+2≤ 3+3+_a Lb (p - 3):=by
   intro _;have hgc_b:=_Q hsort_b hk2B
   have hmono:=_a3 Lb (show k2≤ p - 3 by omega)
   omega
 have hqp_d:q+p+s=d:=by clear * - hd_eq;omega
 have hBC_opp_q:Bp1.card+Cp1.card+({3}:Multiset ℕ).card+({rC}:Multiset ℕ).card=q+p - 3:=by
   rw [add_comm q p];exact hBC_opp
 have hBC_len_q:Lb.length+Lc.length+({3}:Multiset ℕ).card+({rC}:Multiset ℕ).card=q+p - 3:=by
   rw [hLb_len,hLc_len];exact hBC_opp_q
 have hep_q:=_aN hsort_b hsort_c hp3 hpq hs2 hd_eq le_rfl (by clear * - hv4;omega)
   (by omega) le_rfl hrC_bd.1 hrC_bd.2 hLb_bd hLc_bd hLb_sum hLc_sum hBC1
   hk2B hkc2_pos hkc2_le hj2_p hj2_q hQ_ok
 rcases _B (f1:=q) (f2:=p) (B_res:={3}) (C_res:={rC}) hsort_b hsort_c (by clear * - hp3 hpq;omega) hp3 hs2 hqp_d
     le_rfl (by clear * - hv4;omega) (by clear * - hv4;omega)
     (by simp only [card_singleton,sum_singleton];clear * - hrC_bd;omega) hLb_bd hLc_bd
     (by simp only [sum_singleton];exact hLb_sum) (by simp only [sum_singleton];exact hLc_sum)
     hBC_len_q (by simp only [card_singleton];clear * - hp3 hpq;omega) hep_q.1 hep_q.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k1,hk1B,hkc1_pos,hkc1_le,hj1_p,hj1_q⟩
 · have hswap:=_p (f1:=q) (f2:=p) (B_res:={3}) (C_res:={rC}) (by clear * - hp3 hpq;omega) hp3 hqp_d
     le_rfl (by clear * - hv4;omega) (by clear * - hv4;omega) (by simp) (nodup_singleton _) (by simp) (nodup_singleton _)
     (fun x hx => by rw [mem_singleton.mp hx];omega)
     (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd)
     (by simp only [card_singleton,sum_singleton];clear * - hrC_bd;omega)
     hBp1_bd hCp1_bd hB1_tot hC1_tot hBC_opp_q
     (mem_add.mpr (Or.inl (mem_singleton_self _)))
     (mem_add.mpr (Or.inr (mem_singleton_self _))) hnodiv
     (by rw [← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
   rcases hswap with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],by rwa [singleton_add,← hBp_eq] at hfy,
     by rwa [singleton_add,← hCp_eq] at hfz,hxyz,htr⟩
 · exfalso
   have hdd:=_aP hsort_b hsort_c le_rfl (by omega) (by omega) le_rfl hrC_bd.1 hrC_bd.2
     (fun y hy => (hLc_bd y hy).2) hLb_sum hLc_sum hBC1
     hk1B hkc1_pos hkc1_le hj1_p hj1_q hk2B hkc2_pos hkc2_le hj2_p hj2_q
   omega

private lemma _bL {d p q s v rC : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hv4:4≤ v)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ 3) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hBp_card2:2≤ Bp0.card) (hCp_card3:3≤ Cp0.card)
   (hB_sum:1+3+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hCgcd:(v::ₘCp0).gcd=1)
   (h2in:2 ∈ Bp0)
   (hnd3 : ∀ y ∈ Cp0,3 ∣ y)
   (hrC_in:rC ∈ Cp0) (hrC_nd2 : ¬ (2 ∣ rC)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 have hrC_bd:=hCp_bd rC hrC_in;have hrC_3:3 ∣ rC:=hnd3 rC hrC_in
 have hrC_ge3:3≤ rC:=Nat.le_of_dvd (by omega) hrC_3
 have hv_nd3 : ¬ (3 ∣ v):=fun h3v => by
   have h3all : ∀ z ∈ v::ₘCp0,3 ∣ z:=fun z hz => by
     rcases mem_cons.mp hz with rfl | hc;exact h3v;exact hnd3 z hc
   have h3g:=Nat.le_of_dvd one_pos (hCgcd ▸ Multiset.dvd_gcd.mpr h3all);omega
 have hrC_lt_v:rC < v:=lt_of_le_of_ne hrC_bd.2 (fun h => hv_nd3 (h ▸ hrC_3));set Bp1:=Bp0.erase 2;set Cp1:=Cp0.erase rC;have hBp_eq:Bp0=2::ₘBp1:=(cons_erase h2in).symm;have hCp_eq:Cp0=rC::ₘCp1:=(cons_erase hrC_in).symm
 have hBp1_sum:2+Bp1.sum=Bp0.sum:=by
   have h:=congrArg Multiset.sum hBp_eq;simp only [sum_cons] at h;omega
 have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by
   have h:=congrArg Multiset.sum hCp_eq;simp only [sum_cons] at h;omega
 have hBp1_card:Bp1.card+1=Bp0.card:=by
   have h:=congrArg Multiset.card hBp_eq;simp only [card_cons] at h;omega
 have hCp1_card:Cp1.card+1=Cp0.card:=by
   have h:=congrArg Multiset.card hCp_eq;simp only [card_cons] at h;omega
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_len:Lb.length=Bp1.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ 3:=fun x hx => hBp_bd x (mem_of_mem_erase hx);have hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v:=fun y hy => hCp_bd y (mem_of_mem_erase hy)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ 3:=fun x hx => hBp1_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hLb_sum:1+3+2+Lb.sum=d:=by
   have h1:Lb.sum=Bp1.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hLc_sum:v+rC+Lc.sum=d:=by
   have h1:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
   omega
 have hBC1:Lb.length+Lc.length=p+q - 5:=by omega
 have hnodiv : ∀ g : ℕ,2≤ g→ g ∣ 2→ g ∣ rC→ g ∉ ({2}:Multiset ℕ)+Bp1+({rC}+Cp1):=by
   intro g hg2 hg2d hgr _
   have hg_eq2:g=2:=le_antisymm (Nat.le_of_dvd (by omega) hg2d) hg2
   exact hrC_nd2 (hg_eq2 ▸ hgr)
 have hLb0_not3 : ∀ h:0 < Lb.length,Lb[0]'h≠ 3:=fun h h3 => by
   have hall3' : ∀ x ∈ Bp1,x=3:=fun x hx => by
     have hm:x ∈ Lb:=(mem_sort (· ≤ ·)).mpr hx
     rcases mem_iff_getElem.mp hm with ⟨i,hi,rfl⟩
     have h1:Lb[0]'h≤ Lb[i]'hi:=by
       by_cases hi0:i=0;subst hi0;exact le_rfl
       exact pairwise_iff_getElem.mp hsort_b 0 i h hi (by omega)
     have h2:=(hLb_bd _ (getElem_mem hi)).2;omega
   have h3dB:3 ∣ d:=by
     have h3p:3 ∣ Bp1.sum:=dvd_sum (fun x hx => by rw [hall3' x hx])
     rcases h3p with ⟨m,hm⟩;exact ⟨2+m,by omega⟩
   have h3dC:3 ∣ Cp0.sum:=dvd_sum hnd3
   exact hv_nd3 (by have:=Nat.dvd_sub h3dB h3dC;rwa [show d - Cp0.sum=v by omega] at this)
 have hB1_tot:1+3+({2}:Multiset ℕ).sum+Bp1.sum=d:=by simp only [sum_singleton];omega
 have hC1_tot:v+({rC}:Multiset ℕ).sum+Cp1.sum=d:=by simp only [sum_singleton];omega
 have hBC_opp:Bp1.card+Cp1.card+({2}:Multiset ℕ).card+({rC}:Multiset ℕ).card=p+q - 3:=by
   simp only [card_singleton];omega
 have hep_p:=_aM hsort_b hsort_c hp3 hpq hs2 hd_eq le_rfl (by omega)
   le_rfl (by omega) hrC_bd.1 hrC_bd.2 (by omega) (by omega) hLb_bd hLc_bd hLb_sum hLc_sum hBC1
 rcases _B (f1:=p) (f2:=q) (B_res:={2}) (C_res:={rC}) hsort_b hsort_c hp3 (by omega) hs2 hd_eq
     le_rfl (by omega) (by omega) (by simp only [card_singleton,sum_singleton];omega) hLb_bd hLc_bd
     (by simp only [sum_singleton];exact hLb_sum) (by simp only [sum_singleton];exact hLc_sum)
     (by simp only [card_singleton];omega) (by simp only [card_singleton];omega) hep_p.1 hep_p.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k2,hk2B,hkc2_pos,hkc2_le,hj2_p,hj2_q⟩
 · rw [show Bp0={2}+Bp1 by rw [singleton_add,← hBp_eq],
       show Cp0={rC}+Cp1 by rw [singleton_add,← hCp_eq]]
   exact _p (f1:=p) (f2:=q) hp3 (by omega) hd_eq le_rfl (by omega) (by omega)
     (by simp) (nodup_singleton _) (by simp) (nodup_singleton _)
     (fun x hx => by rw [mem_singleton.mp hx];omega)
     (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd)
     (by simp only [card_singleton,sum_singleton];omega)
     hBp1_bd hCp1_bd hB1_tot hC1_tot hBC_opp
     (mem_add.mpr (Or.inl (mem_singleton_self _)))
     (mem_add.mpr (Or.inr (mem_singleton_self _))) hnodiv
     (by rw [← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
 have hLb_pos:0 < Lb.length:=by clear * - hk2B;omega
 have hLb0_2:Lb[0]'hLb_pos=2:=by
   have h1:=hLb_bd (Lb[0]'hLb_pos) (getElem_mem hLb_pos);have h2:=hLb0_not3 hLb_pos;clear * - h1 h2;omega
 have hQ_ok:Lc.length < q - 2→ rC+2≤ 3+2+_a Lb (p - 3):=by
   intro _;have hgc_b:=_Q hsort_b hk2B
   have hmono:=_a3 Lb (show k2≤ p - 3 by clear * - hkc2_pos;omega)
   clear * - hgc_b hmono hLb0_2 hj2_q hrC_lt_v hv4;omega
 have hqp_d:q+p+s=d:=by clear * - hd_eq;omega
 have hBC_opp_q:Bp1.card+Cp1.card+({2}:Multiset ℕ).card+({rC}:Multiset ℕ).card=q+p - 3:=by
   rw [add_comm q p];exact hBC_opp
 have hBC_len_q:Lb.length+Lc.length+({2}:Multiset ℕ).card+({rC}:Multiset ℕ).card=q+p - 3:=by
   rw [hLb_len,hLc_len];exact hBC_opp_q
 have hep_q:=_aN hsort_b hsort_c hp3 hpq hs2 hd_eq le_rfl (by clear * - hv4;omega)
   le_rfl (by omega) hrC_bd.1 hrC_bd.2 hLb_bd hLc_bd hLb_sum hLc_sum hBC1
   hk2B hkc2_pos hkc2_le hj2_p hj2_q hQ_ok
 rcases _B (f1:=q) (f2:=p) (B_res:={2}) (C_res:={rC}) hsort_b hsort_c (by clear * - hp3 hpq;omega) hp3 hs2 hqp_d
     le_rfl (by clear * - hv4;omega) (by clear * - hv4;omega)
     (by simp only [card_singleton,sum_singleton];clear * - hrC_ge3;omega) hLb_bd hLc_bd
     (by simp only [sum_singleton];exact hLb_sum) (by simp only [sum_singleton];exact hLc_sum)
     hBC_len_q (by simp only [card_singleton];clear * - hp3 hpq;omega) hep_q.1 hep_q.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k1,hk1B,hkc1_pos,hkc1_le,hj1_p,hj1_q⟩
 · have hswap:=_p (f1:=q) (f2:=p) (B_res:={2}) (C_res:={rC}) (by clear * - hp3 hpq;omega) hp3 hqp_d
     le_rfl (by clear * - hv4;omega) (by clear * - hv4;omega) (by simp) (nodup_singleton _) (by simp) (nodup_singleton _)
     (fun x hx => by rw [mem_singleton.mp hx];omega)
     (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd)
     (by simp only [card_singleton,sum_singleton];clear * - hrC_ge3;omega)
     hBp1_bd hCp1_bd hB1_tot hC1_tot hBC_opp_q
     (mem_add.mpr (Or.inl (mem_singleton_self _)))
     (mem_add.mpr (Or.inr (mem_singleton_self _))) hnodiv
     (by rw [← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
   rcases hswap with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],by rwa [singleton_add,← hBp_eq] at hfy,
     by rwa [singleton_add,← hCp_eq] at hfz,hxyz,htr⟩
 · exfalso
   have hdd:=_aP hsort_b hsort_c le_rfl (by omega) le_rfl (by omega) hrC_bd.1 hrC_bd.2
     (fun y hy => (hLc_bd y hy).2) hLb_sum hLc_sum hBC1
     hk1B hkc1_pos hkc1_le hj1_p hj1_q hk2B hkc2_pos hkc2_le hj2_p hj2_q
   omega

private lemma _cf {d p q s w v : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hBp_bd : ∀ x ∈ Bp0,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hBp_card2:2≤ Bp0.card) (hCp_card3:3≤ Cp0.card)
   (hB_sum:1+w+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hCgcd:(v::ₘCp0).gcd=1) (hBCgcd:(Bp0+Cp0).gcd=1)
   (hnonconst:4≤ w∨(w=3∧2 ∈ Bp0∧3 ∈ Bp0)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘw::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hnonconst with hw4 | ⟨hw3_eq,h2in,h3in⟩
 · by_cases hopp4 : ∃ rB ∈ Bp0,∃ rC ∈ Cp0,4≤ rB ∧ ∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0
   · rcases hopp4 with ⟨rB,hrB_in,rC,hrC_in,_,hnodiv⟩
     exact _bA hp3 hpq hs2 hd_eq hw4 hv3 hBp_bd hCp_bd hBp_card2 (by omega)
       hB_sum hC_sum hBC hCgcd hrB_in hrC_in hnodiv
   · by_cases hopp : ∃ rB ∈ Bp0,∃ rC ∈ Cp0,∀ g : ℕ,2≤ g→ g ∣ rB→ g ∣ rC→ g ∉ Bp0+Cp0
     · rcases hopp with ⟨rB,hrB_in,rC,hrC_in,hnodiv⟩
       exact _bA hp3 hpq hs2 hd_eq hw4 hv3 hBp_bd hCp_bd hBp_card2 (by omega)
         hB_sum hC_sum hBC hCgcd hrB_in hrC_in hnodiv
     · push Not at hopp;set S:=Bp0+Cp0
       have hS_ne:S≠ 0:=card_pos.mp (by simp [S];omega)
       have hS_ge2 : ∀ z ∈ S,2≤ z:=fun z hz => by
         rcases mem_add.mp hz with hb | hc;exact (hBp_bd z hb).1;exact (hCp_bd z hc).1
       let Sfin:=S.toFinset
       have hSfin_ne:Sfin.Nonempty:=by
         rcases exists_mem_of_ne_zero hS_ne with ⟨z,hz⟩;exact ⟨z,mem_toFinset.mpr hz⟩
       set r1:=Sfin.min' hSfin_ne;have hr1_in_S:r1 ∈ S:=mem_toFinset.mp (Finset.min'_mem Sfin hSfin_ne);have hr1_min : ∀ z ∈ S,r1≤ z:=fun z hz => Finset.min'_le Sfin z (mem_toFinset.mpr hz);have hr1_2:2≤ r1:=hS_ge2 r1 hr1_in_S
       have hex_nd1 : ∃ z ∈ S,¬ (r1 ∣ z):=by
         by_contra hall;push Not at hall
         have hrg:=Nat.le_of_dvd one_pos (hBCgcd ▸ Multiset.dvd_gcd.mpr hall);omega
       let S2fin:=(S.filter (fun z => ¬ (r1 ∣ z))).toFinset
       have hS2_ne:S2fin.Nonempty:=by
         rcases hex_nd1 with ⟨z,hz,hnd⟩;exact ⟨z,mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hz,hnd⟩)⟩
       set r2:=S2fin.min' hS2_ne;have hr2_mem_f:=Multiset.mem_filter.mp (mem_toFinset.mp (Finset.min'_mem S2fin hS2_ne));have hr2_in_S:r2 ∈ S:=hr2_mem_f.1;have hr1_ndvd : ¬ (r1 ∣ r2):=hr2_mem_f.2
       have hr2_min : ∀ z ∈ S,¬ (r1 ∣ z)→ r2≤ z:=fun z hz hnd =>
         Finset.min'_le S2fin z (mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hz,hnd⟩))
       have hr1_lt:r1 < r2:=lt_of_le_of_ne (hr1_min r2 hr2_in_S) (fun h => hr1_ndvd (h ▸ dvd_rfl))
       have hnodiv_r1 : ∀ z ∈ S,¬ (r1 ∣ z)→ ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ z→ g ∉ S:=fun z _ hnd g hg2 h1 hz hm => by
         have hge:=hr1_min g hm;have hle:=Nat.le_of_dvd (by omega) h1;exact hnd (show g=r1 by omega ▸ hz)
       have hnodiv_r2 : ∀ z ∈ S,¬ (r2 ∣ z)→ ∀ g : ℕ,2≤ g→ g ∣ r2→ g ∣ z→ g ∉ S:=fun z _ hnd g hg2 h2 hz hm => by
         have hnd_g : ¬ (r1 ∣ g):=fun h1g => hr1_ndvd (dvd_trans h1g h2)
         have hge:=hr2_min g hm hnd_g;have hle:=Nat.le_of_dvd (by omega) h2;exact hnd (show g=r2 by omega ▸ hz)
       rcases mem_add.mp hr1_in_S with hr1_B | hr1_C
       · have hC_dvd1 : ∀ y ∈ Cp0,r1 ∣ y:=fun y hy => by
           by_contra hnd
           rcases hopp r1 hr1_B y hy with ⟨g,hg2,h1,h2,hm⟩;exact hnodiv_r1 y (mem_add.mpr (Or.inr hy)) hnd g hg2 h1 h2 hm
         have hr2_B:r2 ∈ Bp0:=by
           rcases mem_add.mp hr2_in_S with h | h;exact h;exact absurd (hC_dvd1 r2 h) hr1_ndvd
         have hC_dvd2 : ∀ y ∈ Cp0,r2 ∣ y:=fun y hy => by
           by_contra hnd
           rcases hopp r2 hr2_B y hy with ⟨g,hg2,h1,h2,hm⟩;exact hnodiv_r2 y (mem_add.mpr (Or.inr hy)) hnd g hg2 h1 h2 hm
         exact _bG hp3 hpq hs2 hd_eq (by omega) hv3 hwv7 hBp_bd hCp_bd
           (card_pos.mp (by omega)) hB_sum hC_sum hBC hCgcd hr1_min hr1_lt hr1_ndvd
           hr1_B ((mem_erase_of_ne (by omega)).mpr hr2_B) hC_dvd1 hC_dvd2
       · have hB_dvd1 : ∀ x ∈ Bp0,r1 ∣ x:=fun x hx => by
           by_contra hnd
           rcases hopp x hx r1 hr1_C with ⟨g,hg2,h1,h2,hm⟩;exact hnodiv_r1 x (mem_add.mpr (Or.inl hx)) hnd g hg2 h2 h1 hm
         have hr2_C:r2 ∈ Cp0:=by
           rcases mem_add.mp hr2_in_S with h | h;exact absurd (hB_dvd1 r2 h) hr1_ndvd;exact h
         have hB_dvd2 : ∀ x ∈ Bp0,r2 ∣ x:=fun x hx => by
           by_contra hnd
           rcases hopp x hx r2 hr2_C with ⟨g,hg2,h1,h2,hm⟩;exact hnodiv_r2 x (mem_add.mpr (Or.inl hx)) hnd g hg2 h2 h1 hm
         exact _cg hp3 hpq hs2 hd_eq (by omega) hv3 hwv7 hBp_bd hCp_bd
           hBp_card2 hCp_card3 hB_sum hC_sum hBC hr1_min hr1_lt hr1_ndvd
           hr1_C ((mem_erase_of_ne (by omega)).mpr hr2_C) hB_dvd1 hB_dvd2
 · subst hw3_eq
   have hv4:4≤ v:=by omega
   by_cases hnd3 : ∃ rC ∈ Cp0,¬ (3 ∣ rC)
   · rcases hnd3 with ⟨rC,hrC_in,hrC_nd3⟩
     exact _bM hp3 hpq hs2 hd_eq hv4 hBp_bd hCp_bd hBp_card2 hCp_card3
       hB_sum hC_sum hBC h2in h3in hrC_in hrC_nd3
   · push Not at hnd3
     by_cases hnd2 : ∃ rC ∈ Cp0,¬ (2 ∣ rC)
     · rcases hnd2 with ⟨rC,hrC_in,hrC_nd2⟩
       exact _bL hp3 hpq hs2 hd_eq hv4 hBp_bd hCp_bd hBp_card2 hCp_card3
         hB_sum hC_sum hBC hCgcd h2in hnd3 hrC_in hrC_nd2
     · push Not at hnd2
       exact _bG hp3 hpq hs2 hd_eq le_rfl hv3 (by omega) hBp_bd hCp_bd
         (card_pos.mp (by omega)) hB_sum hC_sum hBC hCgcd
         (fun z hz => by rcases mem_add.mp hz with hb | hc;exact (hBp_bd z hb).1;exact (hCp_bd z hc).1)
         (by omega) (by decide) h2in ((mem_erase_of_ne (by omega)).mpr h3in) hnd2 hnd3

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3

open OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3 in

theorem OMA.solution:OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 :=
 fun _ _ _ _ _ _ _ _ => _cf
