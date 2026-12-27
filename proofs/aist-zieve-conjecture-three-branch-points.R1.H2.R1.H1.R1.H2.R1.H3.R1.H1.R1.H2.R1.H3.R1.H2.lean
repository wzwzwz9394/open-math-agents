import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

-- Leaf H2 of H3.R1 (Case 1A: (Bp0 + Cp0).gcd = 1, w = 3, Bp0 const 3 or 2)
-- Credit: @pokemonlover1234
--
-- Proves H2 of H3.R1: genus-0 single-leaf triples with (Bp0 + Cp0).gcd = 1, w = 3, v >= 4,
-- C.gcd = 1, and Bp0 constant 3 (B = {1, 3^a}) or constant 2 (B = {1, 3, 2^b}).
-- 1. B = {1, 3^a}: star-peel at v + generalized 3-interval 1D Helly + edgeAt_shift_iter +
-- discrete IVT overlap gluing (realizable_of_overlap_w3_const) + exact-tie / Bezout
-- (2, 2) multi-tree split (multiTree_edge_22_of_split).
-- 2. B = {1, 3, 2^b}: picks an odd rC in Cp0 (from (Bp0 + Cp0).gcd = 1), runs 1D Helly on
-- (f1 = p, f2 = q) and (f1 = q, f2 = p) with B_res = {2}, C_res = {rC}; double J(1, 1)
-- is eliminated unconditionally by parity + C.gcd = 1.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (add_cons card_add card_cons card_erase_add_one card_erase_of_mem card_pos card_replicate card_singleton card_zero cons_add cons_erase cons_ne_zero cons_swap count_add count_cons count_eq_zero count_replicate eq_replicate exists_mem_of_ne_zero gcd_dvd induction_on le_add_left le_sum_of_mem length_sort mem_add mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_of_le mem_of_mem_erase mem_replicate mem_singleton mem_singleton_self mem_sort mem_toFinset pair_comm pairwise_sort replicate_add replicate_succ replicate_zero singleton_add singleton_ne_zero sort_eq sum_add sum_coe sum_cons sum_replicate sum_singleton)
open List (getElem_mem length_cons length_drop)
open Finset (card_bij card_eq_zero card_map card_product card_union_of_disjoint card_univ disjoint_left filter_eq_empty_iff mem_filter mem_image mem_map mem_union mem_univ)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private lemma _aE {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bp {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [Multiset.map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [Multiset.map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _av {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _au {s:Multiset ℕ} (hs:s≠ 0) :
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

private lemma _g {s:Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega

private lemma _a8 {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _ai {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
   (hb2:2≤ b.card) (hc2:2≤ c.card)
   (hbsum:b.sum=d) (hcsum:c.sum=d) (hle:b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1:b.card * x≤ d:=hbsum ▸ _g hxb;have h2:c.card * x≤ d:=hcsum ▸ _g hxc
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

private lemma _x {s:Multiset ℕ} (h1:1 ∈ s):s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _X {s:Multiset ℕ} {a : ℕ} (h:a ∈ s):s≠ 0:=by
 rintro rfl;simp at h

private lemma _z (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _r (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_z,_z,cons_swap]

private lemma _bR {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _bk {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private lemma _bA {α : Type*} (a : α) (l:List α) :
   ((a :: l:List α):Multiset α)=a::ₘ(l:Multiset α):=rfl

private def _bV (G : ℕ) (L:List ℕ):Prop :=
 ∀ i (hi:i+1 < L.length),L[i+1]≤ L[i]+G

private def _f (L:List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def _e (L:List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma _a3 {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij:i≤ j) (hj:j < L.length):L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _al {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => i.val < k)).sum (fun i => L[i.val])=_f L k:=by
 classical
 induction L generalizing k with
 | nil =>
   have hk0:k=0:=by simpa using hk
   subst hk0;simp [_f]
 | cons a t ih =>
   cases k with
   | zero => simp [_f]
   | succ k' =>
     have hk':k'≤ t.length:=by simpa using hk
     have hih:(Finset.univ.filter (fun i:Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
         (t.take k').sum:=by
       simpa [_f] using ih hk'
     rw [_f,List.take_succ_cons,List.sum_cons,← hih]
     have h0:(0:Fin (a :: t).length) ∈
         Finset.univ.filter (fun i:Fin (a :: t).length => i.val < k'+1):=by simp
     rw [← Finset.add_sum_erase _ (fun i:Fin (a :: t).length => (a :: t)[i.val]) h0]
     congr 1
     let e:Fin t.length ↪ Fin (a :: t).length :=
       ⟨Fin.succ,Fin.succ_injective _⟩
     have heq:(Finset.univ.filter (fun i:Fin (a :: t).length => i.val < k'+1)).erase 0 =
         (Finset.univ.filter (fun i:Fin t.length => i.val < k')).map e:=by
       ext x
       simp only [Finset.mem_erase,mem_filter,mem_univ,true_and,mem_map,e];constructor
       · rintro ⟨hx0,hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j,by simpa using hxk,rfl⟩
       · rintro ⟨j,hjk,rfl⟩
         exact ⟨Fin.succ_ne_zero j,by simpa using hjk⟩
     rw [heq,Finset.sum_map];rfl

private lemma _b6 {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)).sum (fun i => L[i.val]) =
     _e L k:=by
 classical
 have hcomp:(Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k)) ∪
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k))
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have htot:(Finset.univ:Finset (Fin L.length)).sum (fun i => L[i.val])=L.sum:=by
   have h1:=_al (L:=L) (k:=L.length) le_rfl
   have h2:Finset.univ.filter (fun i:Fin L.length => i.val < L.length)=Finset.univ:=by
     ext i;simp
   rw [h2,_f,List.take_length] at h1;exact h1
 have hsum:=Finset.sum_union hdisj (f:=fun i:Fin L.length => L[i.val])
 rw [hcomp,htot,_al (by omega:L.length - k≤ L.length)] at hsum
 have htd:=congrArg List.sum (List.take_append_drop (L.length - k) L);rw [List.sum_append] at htd;rw [_f] at hsum;rw [_e];omega

private lemma _aO {n k : ℕ} (hk:k≤ n) :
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
       simp only [Finset.mem_erase,mem_filter,mem_univ,true_and,mem_map,e];constructor
       · rintro ⟨hx0,hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j,by simpa using hxk,rfl⟩
       · rintro ⟨j,hjk,rfl⟩
         exact ⟨Fin.succ_ne_zero j,by simpa using hjk⟩
     rw [heq,card_map,ih hk']

private lemma _aN {n k : ℕ} (hk:k≤ n) :
   (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)).card=k:=by
 have hcomp:(Finset.univ.filter (fun i:Fin n => i.val < n - k)) ∪
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin n => i.val < n - k))
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have h:=card_union_of_disjoint hdisj
 rw [hcomp,card_univ,Fintype.card_fin,_aO (by omega:n - k≤ n)] at h
 omega

private lemma _br {n k : ℕ} (hk:k≤ n) (S:Finset (Fin n)) (hcard:S.card=k)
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
     have:=_aN (n:=n) (k:=n - i.val) (by omega)
     have heq:n - (n - i.val)=i.val:=by omega
     rwa [heq] at this
   rw [hc2,hcard] at hc1;omega
 exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [_aN hk,hcard]))

private lemma _ah {L:List ℕ} (S:Finset (Fin L.length)) :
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

private lemma _b7 {L:List ℕ} (_hsort:L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap:_bV G L) (hk:k≤ L.length) (hAB:A≤ B)
   (hmin_le:_f L k≤ B) (hmax_ge:A≤ _e L k)
   (hstep:A≤ _f L k∨_e L k≤ B∨G≤ B - A+1) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 classical
 rcases hstep with hlo | hhi | hG
 · let S:=Finset.univ.filter (fun i:Fin L.length => i.val < k);rcases _ah (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aO hk],by rw [hsum,_al hk];exact hlo,
     by rw [hsum,_al hk];exact hmin_le⟩
 · let S:=Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val);rcases _ah (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aN hk],by rw [hsum,_b6 hk];exact hmax_ge,
     by rw [hsum,_b6 hk];exact hhi⟩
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
       · have hS0:S = ∅ := card_eq_zero.mp hcard;subst hS0
         have hA0:A=0:=by
           have:=hmax_ge;simp [_e] at this;omega
         exact ⟨∅,rfl,by simp [hA0],by simp⟩
     | succ rem ih =>
       intro S hcard hle hrem
       by_cases hge:A≤ S.sum (fun i => L[i.val])
       · exact ⟨S,hcard,hge,hle⟩
       · have hne:S≠ Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val):=by
           intro heq;rw [heq,_b6 hk] at hge;exact hge hmax_ge
         rcases _br hk S hcard hne with ⟨i,hi,hi_in,hj_not⟩;let j:Fin L.length:=⟨i.val+1,hi⟩;let S':=insert j (S.erase i)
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
   rcases hwalk (k * L.length) S0 (_aO hk) (by rw [_al hk];exact hmin_le) (by omega)
     with ⟨T,hTcard,hTge,hTle⟩
   rcases _ah (L:=L) T with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,hTcard],by rw [hsum];exact hTge,by rw [hsum];exact hTle⟩

private lemma _n (L:List ℕ) {k : ℕ} (hk:k≤ L.length) :
   _f L k+_e L (L.length - k)=L.sum:=by
 rw [_f,_e,show L.length - (L.length - k)=k by omega,
   ← List.sum_append,List.take_append_drop]

private lemma _bP (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_f L j≤ _f L k:=by
 rw [_f,_f]
 have h:(L.take k).take j=L.take j:=by rw [List.take_take,Nat.min_eq_left hjk]
 rw [← h];have:=congrArg List.sum (List.take_append_drop j (L.take k));rw [List.sum_append] at this;omega

private lemma _aW (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_e L j≤ _e L k:=by
 rw [_e,_e]
 have h:(L.drop (L.length - k)).drop (L.length - j - (L.length - k))=L.drop (L.length - j):=by
   rw [List.drop_drop];congr 1;omega
 rw [← h];have:=congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)));rw [List.sum_append] at this;omega

private lemma _L {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) {k : ℕ} (hk:k≤ L.length) :
   _f L k≤ _e L k:=by
 have h1:_f L k=((List.finRange k).map (fun i:Fin k => L[i.val]'(by omega))).sum:=by
   rw [_f]
   have ht:L.take k=(List.finRange k).map (fun i:Fin k => L[i.val]'(by omega)):=by
     apply List.ext_getElem
     · simp [List.length_take,Nat.min_eq_left hk]
     · intro i h1 h2;simp
   rw [ht]
 have h2:_e L k=((List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega))).sum:=by
   rw [_e]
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
   exact _a3 hsort (by omega) (by omega))

private lemma _bX {lo hi : ℕ} (hlohi:lo≤ hi)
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

private lemma _a4 {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k w : ℕ} (hk:k < L.length) (hle : ∀ x ∈ L,x≤ w) :
   _f L (k+1)≤ _e L k+w:=by
 cases L with
 | nil => simp at hk
 | cons a t =>
   have ha:a≤ w:=hle a (by simp)
   have hk':k≤ t.length:=by simpa using Nat.lt_succ_iff.mp hk
   have ht_sort:t.Pairwise (· ≤ ·):=(List.pairwise_cons.mp hsort).2
   have hmin:_f (a :: t) (k+1)=a+_f t k:=by simp [_f]
   have hmax:_e (a :: t) k=_e t k:=by
     rw [_e,_e,length_cons]
     have hpos:t.length+1 - k=(t.length - k)+1:=by omega
     rw [hpos,List.drop_succ_cons]
   rw [hmin,hmax];have:=_L ht_sort hk';omega

private lemma _w {L:List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk:k≤ L.length) :
   2 * k≤ _e L k:=by
 have haux : ∀ (l:List ℕ),(∀ x ∈ l,2≤ x)→ 2 * l.length≤ l.sum:=by
   intro l hl
   induction l with
   | nil => simp
   | cons a t ih =>
     simp only [length_cons,List.sum_cons]
     have ha:=hl a (by simp)
     have ht:=ih (fun x hx => hl x (by simp [hx]))
     omega
 have hdrop:=haux (L.drop (L.length - k)) (fun x hx => h2 x (List.mem_of_mem_drop hx))
 rw [length_drop,show L.length - (L.length - k)=k by omega] at hdrop
 exact hdrop

private lemma _ad {A B:List ℕ} (hAB:A.length=B.length)
   (hle : ∀ i (hi:i < A.length),A[i]'hi≤ B[i]'(hAB ▸ hi)):A.sum≤ B.sum:=by
 induction A generalizing B with
 | nil => cases B <;> simp_all
 | cons a as ih =>
   cases B with
   | nil => simp at hAB
   | cons b bs =>
     simp only [List.sum_cons];have h0:a≤ b:=hle 0 (Nat.zero_lt_succ _);have htl:as.sum≤ bs.sum:=ih (Nat.succ.inj hAB) (fun i hi => hle (i+1) (Nat.succ_lt_succ hi));omega

private lemma _aV {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k : ℕ} (hk:k < L.length) :
   _f L (k+1)≤ _e L k+L[0]'(by omega):=by
 have htake:L.take (k+1)=L[0]'(by omega) :: (L.tail).take k:=by
   cases L with
   | nil => simp at hk
   | cons a t => simp
 rw [_f,htake,List.sum_cons,_e]
 suffices h:((L.tail).take k).sum≤ (L.drop (L.length - k)).sum by omega
 have hlen1:((L.tail).take k).length=k:=by
   rw [List.length_take,List.length_tail];omega
 have hlen2:(L.drop (L.length - k)).length=k:=by
   rw [length_drop];omega
 apply _ad (by omega)
 intro i hi;rw [hlen1] at hi;rw [List.getElem_take,List.getElem_tail,List.getElem_drop]
 exact _a3 hsort (by omega) (by omega)

private lemma _ak {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k1 k2 : ℕ} (hsum_k:k1+k2+1=L.length) :
   _f L (k1+1)+_f L (k2+1)≤ L.sum+L[0]'(by omega):=by
 have hk1_lt:k1 < L.length:=by omega
 have htake1:_f L (k1+1)=_f L k1+L[k1]'hk1_lt:=by
   rw [_f,_f,List.take_succ_eq_append_getElem hk1_lt,List.sum_append,List.sum_singleton]
 have hcompl:_f L k1+_e L (k2+1)=L.sum:=by
   have h:=_n L (k:=k1) (by omega)
   rwa [show L.length - k1=k2+1 by omega] at h
 have hstep:_f L (k2+1)+L[k1]'hk1_lt≤ _e L (k2+1)+L[0]'(by omega):=by
   rw [_f,_e,show L.length - (k2+1)=k1 by omega]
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
   apply _ad (by omega)
   intro i hi;rw [hlen1] at hi;rw [List.getElem_take,List.getElem_tail,List.getElem_drop]
   exact _a3 hsort (by omega) (by omega)
 omega

private lemma _ap {L:List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk:k≤ L.length) :
   2 * k≤ _f L k:=by
 have hlen:(L.take k).length=k:=by rw [List.length_take,Nat.min_eq_left hk]
 have htake2 : ∀ x ∈ L.take k,2≤ x:=fun x hx => h2 x (List.mem_of_mem_take hx)
 have hsum : ∀ (A:List ℕ),(∀ x ∈ A,2≤ x)→ 2 * A.length≤ A.sum:=by
   intro A hA
   induction A with
   | nil => simp
   | cons a t ih =>
     simp only [length_cons,List.sum_cons]
     have:=hA a (by simp)
     have:=ih (fun x hx => hA x (by simp [hx]))
     omega
 have:=hsum (L.take k) htake2;rw [hlen] at this;exact this

private lemma _b1 {A B:List ℕ} (hlen:A.length=B.length)
   (hsum:A.sum=B.sum) (hle : ∀ t (ht:t < A.length),A[t]'ht≤ B[t]'(hlen ▸ ht)) :
   ∀ t (ht:t < A.length),A[t]'ht=B[t]'(hlen ▸ ht):=by
 induction A generalizing B with
 | nil => intro t ht;simp at ht
 | cons a as ih =>
   cases B with
   | nil => simp at hlen
   | cons b bs =>
     have hlen':as.length=bs.length:=by simpa using hlen
     have hab:a≤ b:=hle 0 (by simp)
     have hle' : ∀ t (ht:t < as.length),as[t]'ht≤ bs[t]'(hlen' ▸ ht) :=
       fun t ht => hle (t+1) (by simp;omega)
     have hsum_le:as.sum≤ bs.sum:=_ad hlen' hle';simp only [List.sum_cons] at hsum
     have ha_eq:a=b:=by omega
     have hsum':as.sum=bs.sum:=by omega
     intro t ht
     cases t with
     | zero => exact ha_eq
     | succ t' => exact ih hlen' hsum' hle' t' (by simpa using ht)

private noncomputable def _P {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_P p a).card

private lemma _t {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _P p a↔p.SameCycle a x:=by
 classical
 simp [_P]

private lemma _bQ {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _P p a :=
 _t.mpr (SameCycle.refl p a)

private lemma _bs {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_P p a=_P p b:=by
 ext x
 simp only [_t];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _b3 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_P p a) (_P p b):=by
 rw [disjoint_left];intro x ha hb;exact h ((_t.mp ha).trans (_t.mp hb).symm)

private lemma _b8 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_P p a={a}:=by
 ext x
 simp only [_t,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _ae {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_P p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_t,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _be {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_bQ p a⟩

private lemma _C {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _ae hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_b8 h]

private lemma _aa {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_ae h]

private lemma _b {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_bs h]

private lemma _ab {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_P p⁻¹ a=_P p a:=by
   ext x
   simp only [_t]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _aj {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _y {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _M {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _u {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _a5 {α : Type*} (p:Perm α) (a b : α) :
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_M p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_M p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       exact _u h1
   exact _u (by rw [hstep a n hr,hn])
 have hqab:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_y p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       exact (_u h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _u (by rw [hstep b n hr,hn])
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

private lemma _ax {α : Type*} [Fintype α] [DecidableEq α]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_u rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _u hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _u (by rw [hpow n,hn])

private lemma _m {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_y p]
 rw [h1]
 have hpa:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_A p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_A p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _U {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_y p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_ax p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aQ {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_P (swap a b * p) a=_P p a ∪ _P p b:=by
   ext x
   simp only [_t,mem_union];exact _A p hab x
 simp only [oL,horb,card_union_of_disjoint (_b3 hab)]

private lemma _Y {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_P (p * swap a b) a=_P p a ∪ _P p b:=by
   ext x
   simp only [_t,mem_union];exact _m p hab x
 simp only [oL,horb,card_union_of_disjoint (_b3 hab)]

private lemma _bi {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_P (swap a b * p) x=_P p x:=by
   ext y
   simp only [_t];exact _ax p ha hb
 simp [oL,horb]

private lemma _aq {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_P (p * swap a b) x=_P p x:=by
   ext y
   simp only [_t];exact _U p ha hb
 simp [oL,horb]

private def _l {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _K {m : ℕ} (p:Perm (Fin m)):_l p 0=0:=rfl

private lemma _G {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _l p i.succ=(p i).succ:=rfl

private lemma _bK {m : ℕ}:_l (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bb {m : ℕ} (p q:Perm (Fin m)):_l (p * q)=_l p * _l q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bY {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _l (p ^ k)=(_l p) ^ k:=by
 induction k with
 | zero => exact _bK
 | succ k ih => rw [pow_succ,pow_succ,_bb,ih]

private lemma _D {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_l p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _bY,_G] at hk;exact _u (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _u (by rw [← _bY,_G,hk])

private lemma _s {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_l p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_K p);exact Fin.succ_ne_zero i this.symm

private lemma _bc {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_l p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_l p)⁻¹ = _l p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_K]
   · rw [Perm.inv_eq_iff_eq];simp [_G]
 have hpow : ∀ n : ℤ,(_l p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _G,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_G,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _J {m : ℕ} (p:Perm (Fin m)):oL (_l p) 0=1 :=
 (_C (_l p) 0).mpr (_K p)

private lemma _B {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_l p) i.succ=oL p i:=by
 have hbij:_P (_l p) i.succ=(_P p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_t,_s]
   · simp only [_t,mem_image,_D,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _bS {m : ℕ} (p:Perm (Fin m)) :
   (_l p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_l p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_K]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_G]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _F {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_l p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_l p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_G]
 have hqu:q u.succ=0:=by simp [q,t,_K]
 have hqne : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_G]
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
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_y] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _a7 {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _l p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _l p)⁻¹ = _l p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _a5,hinv_eq,_F,_a5]

private def _a {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _Q {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _a p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_a]

private lemma _a1 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _a p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_a]

private lemma _bj {d₁ d₂ : ℕ} :
   _a (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_a]

private lemma _b0 {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _a (p₁ * q₁) (p₂ * q₂)=_a p₁ p₂ * _a q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_a]

private lemma _ag {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_a p₁ p₂)⁻¹ = _a p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _b0,mul_inv_cancel,mul_inv_cancel,_bj])).symm

private lemma _aS {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_a p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_Q,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ag,_Q,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bq {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_a p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_a1,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ag,_a1,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _aL {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_a p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aS] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aS p₁ p₂ k a⟩

private lemma _aM {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_a p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bq] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bq p₁ p₂ k a⟩

private lemma _o {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_a p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_aS] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _I {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_a p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_P (_a p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_P p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_t,mem_image,_aL];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_t,mem_image];constructor
     · intro hsc;exact absurd hsc (_o p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _T {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_a p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_P (_a p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_P p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_t,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_o p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_t,mem_image,_aM];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _bd {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _v {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _a2 {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _p {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _aH {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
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

private lemma _a6 {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne:a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_y p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_y p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_y p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_y p]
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
 have horb_q:_P q a=_P p a ∪ _P p b:=by
   ext x
   simp only [_t,mem_union];exact _A p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_A p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _ae hqa_ne,horb_q,
     card_union_of_disjoint (_b3 hab)]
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
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_C p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_aa hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_aj q;have hple:=_aj p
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

private lemma _E {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_bd];exact _a6 p hab

private lemma _aG {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases hm1:m=1
 · subst hm1;have hpu:p u=u:=Subsingleton.elim _ _;exact (_C p u).mpr hpu
 · have h2:2≤ m:=by omega
   have hct:p.cycleType={m}:=by
     have h1 : ∀ k ∈ p.cycleType,2≤ k:=fun k hk => two_le_of_mem_cycleType hk
     have hsub:p.cycleType≤ fullCycleType p:=by simp [fullCycleType]
     rw [hp] at hsub;rcases Multiset.le_singleton.mp hsub with h0 | hfull
     · exfalso
       have hsum:(fullCycleType p).sum=m:=by rw [hp];simp
       have hcard:(fullCycleType p).card=1:=by rw [hp];simp
       simp only [fullCycleType,h0,zero_add,Multiset.sum_zero,Nat.sub_zero,
         card_replicate] at hcard
       omega
     · exact hfull
   have hsupp:p.support.card=m:=by
     rw [← sum_cycleType,hct];simp
   have hsu:p.support=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using hsupp)
   have hne:p u≠ u:=mem_support.mp (hsu ▸ mem_univ u)
   have hcyc:p.IsCycle:=by
     rw [← Equiv.Perm.card_cycleType_eq_one,hct];simp
   have horb:_P p u=Finset.univ:=by
     ext x
     simp only [_t,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _aA {m : ℕ} (p:Perm (Fin m)) (u:Fin m)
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
   · have hou:oL p u=1:=(_C p u).mpr hpu
     have hge2:1 < (Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
       rw [← hcnt,h,hou];simp
     obtain ⟨v,hv_mem,hvu⟩:=Finset.exists_mem_ne hge2 u;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hvu (hsc.eq_of_left hpu).symm,(_C p v).mpr hv_mem⟩
   · have hge1:0 < (Finset.univ.filter (fun x:Fin m => p x=x)).card:=by
       rw [← hcnt,h];simp only [count_cons]
       split_ifs <;> omega
     obtain ⟨v,hv_mem⟩:=Finset.card_pos.mp hge1;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem),(_C p v).mpr hv_mem⟩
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
   · have hpu:p u≠ u:=fun h1 => by have:=(_C p u).mpr h1;omega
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
     · rw [_aa hpv,hcv,hc_mem.2]
   · have hge1:1≤ p.cycleType.count k:=by
       rw [← hct_count k hk2,h];simp only [count_cons]
       split_ifs <;> omega
     have hk_mem:k ∈ p.cycleType:=Multiset.count_pos.mp (by omega)
     rw [hct_def,Multiset.mem_map] at hk_mem;rcases hk_mem with ⟨c,hc_mem,hc_card⟩;have hc_cf:c ∈ p.cycleFactorsFinset:=hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0 < c.support.card)
     have hcv:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
     have hpv:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
     have hov:oL p v=k:=by rw [_aa hpv,hcv,hc_card]
     exact ⟨v,fun hsc => hkeq (by rw [_b hsc,hov]),hov⟩

private lemma _N {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_l p)=fullCycleType p+{1}:=by
 have hle:=_aj p;simp only [fullCycleType,_bS]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _q {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,card_eq_zero,filter_eq_empty_iff];intro u _;exact (_be p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_C,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aE];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_C p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _aa hu_ne];exact ho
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
       rw [_aa hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _d {d m : ℕ} {p:Perm (Fin d)}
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
   rw [← _q];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _aZ {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← Multiset.count_pos];have h1:=_q p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _H {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_a p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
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
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_q,_q,_q]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_a p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_I]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_T]
       constructor
       · intro hj;right;exact ⟨j,hj,rfl⟩
       · rintro (⟨k,_,hkeq⟩ | ⟨k,hk,hkeq⟩)
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have hdisj:Disjoint
       ((Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j))):=by
     rw [disjoint_left];intro x hx1 hx2;rcases mem_image.mp hx1 with ⟨i,_,rfl⟩;rcases mem_image.mp hx2 with ⟨j,_,heq⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
   rw [hpart,card_union_of_disjoint hdisj,
     Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _aR {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_a x₁ x₂ * swap j₁ j₂) * (_a y₁ y₂ * swap i₁ i₂) * _a z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm:swap j₁ j₂ * _a y₁ y₂ = _a y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_Q]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_a1 y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_Q]
   | inr b =>
     simp only [Perm.mul_apply,_a1]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_Q y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_a1]
 calc (_a x₁ x₂ * swap j₁ j₂) * (_a y₁ y₂ * swap i₁ i₂) * _a z₁ z₂
     = _a x₁ x₂ * (swap j₁ j₂ * _a y₁ y₂) * swap i₁ i₂ * _a z₁ z₂ := by group
   _=_a x₁ x₂ * (_a y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _a z₁ z₂ := by rw [hcomm]
   _=_a x₁ x₂ * _a y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _a z₁ z₂ := by group
   _=_a x₁ x₂ * _a y₁ y₂ * _a z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_a (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_b0,_b0]
   _=1:=by rw [hxyz₁,hxyz₂,_bj]

private lemma _aD {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_a x₁ x₂ * swap j₁ j₂) (_a y₁ y₂ * swap i₁ i₂) (_a z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_aR hxyz₁ hxyz₂ u₁ u₂;rw [_p hxyz'];set y':=_a y₁ y₂ * swap i₁ i₂;set z':=_a z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_a y₁ y₂).SameCycle i₁ i₂ := _o y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_a y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_a y₁ y₂).SameCycle i₁ a
     · have hb1:(_a y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_m (_a y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_m (_a y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_a y₁ y₂).SameCycle i₂ a
       · have hb2:(_a y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_m (_a y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_m (_a y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_U (_a y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_p hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aL y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_Q z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_y] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_p hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aM y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_a1 z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_y] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _a y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_a1]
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

private lemma _bZ {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_l x * ty;let y':=_l y * t;let z':=_l z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL z' e.succ=oL z e∧(∀ f:Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:_l y * t=ty * _l y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_K,_G]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_K,_G]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_G,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_l x * ty * (_l y * t) * _l z:=rfl
     _=_l x * ty * (ty * _l y) * _l z:=by rw [hty_conj]
     _=_l x * (ty * ty) * _l y * _l z:=by group
     _=_l x * _l y * _l z:=by simp [ty]
     _=_l (x * y * z):=by rw [← _bb,← _bb]
     _=1:=by rw [hxyz,_bK]
 have htr':Transitive x' y' z':=by
   rw [_p hmul];have htr_yz:=(_p hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0y:y' 0=(y u).succ:=by simp [y',t,_G]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau:a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_K,_G]⟩
     · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_G]⟩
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
       rw [← h',_M g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_l x).SameCycle (y u).succ 0:=_s x (y u);have hny : ¬ (_l y).SameCycle u.succ 0:=_s y u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_E (_l x) hnx;rw [_N,_B,_J] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_E (_l y) hny;rw [_N,_B,_J] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'=fullCycleType z+{1}:=_N z
 have hy_sc0:y'.SameCycle u.succ 0 :=
   (_m (_l y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=oL y u+1:=by
   rw [← _b hy_sc0,_Y (_l y) hny,_B,_J]
 have hoL_z0:oL z' 0=1:=_J z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_l y).SameCycle u.succ e.succ:=fun h =>
     hne ((_D y u e).mp h)
   have h2 : ¬ (_l y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _s y e h.symm
   refine ⟨by rw [_aq (_l y) h1 h2,_B],fun hsc => ?_⟩
   rcases (_m (_l y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_l y).SameCycle u.succ e.succ:=(_D y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_m (_l y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_Y (_l y) hny,_B,_J,
     _b hse]
 · intro e;exact ⟨_B z e,fun f => _D z e f⟩

private lemma _by {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_l x * ty;let y':=_l y;let z':=t * _l z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _l y=_l y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_K,_G]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_K,_G]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_G,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_l x * (ty * _l y) * (t * _l z):=by simp [x',y',z',mul_assoc]
     _=_l x * (_l y * t) * (t * _l z):=by rw [hty_conj]
     _=_l x * _l y * (t * t) * _l z:=by group
     _=_l x * _l y * _l z:=by simp [t]
     _=_l (x * y * z):=by rw [← _bb,← _bb]
     _=1:=by rw [hxyz,_bK]
 have htr':Transitive x' y' z':=by
   rw [_p hmul];have htr_yz:=(_p hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_K]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_G,_K,haz]⟩
     · have hne:(z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_G,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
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
       rw [← h',_M g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_l x).SameCycle (y u).succ 0:=_s x (y u);have hnz : ¬ (_l z).SameCycle u.succ 0:=_s z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_E (_l x) hnx;rw [_N,_B,_J] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_N y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_a6 (_l z) hnz;rw [_N,_B,_J] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_A (_l z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_J y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _b hz_sc0,_aQ (_l z) hnz,_B,_J]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_l z).SameCycle u.succ e.succ:=fun h =>
     hne ((_D z u e).mp h)
   have h2 : ¬ (_l z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _s z e h.symm
   refine ⟨by rw [_bi (_l z) h1 h2,_B],fun hsc => ?_⟩
   rcases (_A (_l z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_l z).SameCycle u.succ e.succ:=(_D z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_A (_l z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_aQ (_l z) hnz,_B,_J,
     _b hse]
 · intro e;exact ⟨_B y e,fun f => _D y e f⟩

private lemma _bU {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _l x * t;let y':=t * _l y;let z':=_l z * t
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
   calc x' * y' * z'=t * _l x * (t * t) * _l y * _l z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_l x * _l y * _l z) * t:=by simp [t,mul_assoc]
     _=t * _l (x * y * z) * t:=by rw [← _bb,← _bb]
     _=1:=by rw [hxyz,_bK,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_p hmul];have htr_yz:=(_p hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_K]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_G,_K,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_G,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_K,_G]⟩
       · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_G]⟩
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
       rw [← h',_M g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_l y).SameCycle u.succ 0:=_s y u;have hnz : ¬ (_l z).SameCycle u.succ 0:=_s z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _l x * t⁻¹ by rw [← htinv],_bd,_N]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_a6 (_l y) hny;rw [_N,_B,_J] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_E (_l z) hnz;rw [_N,_B,_J] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_l y).SameCycle u.succ e.succ:=fun h =>
     hne ((_D y u e).mp h)
   have h2 : ¬ (_l y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _s y e h.symm
   refine ⟨by rw [_bi (_l y) h1 h2,_B],fun hsc => ?_⟩
   rcases (_A (_l y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_l y).SameCycle u.succ e.succ:=(_D y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_A (_l y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_aQ (_l y) hny,_B,_J,
     _b hse]
 · intro e hne
   have h1 : ¬ (_l z).SameCycle u.succ e.succ:=fun h =>
     hne ((_D z u e).mp h)
   have h2 : ¬ (_l z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _s z e h.symm
   refine ⟨by rw [_aq (_l z) h1 h2,_B],fun hsc => ?_⟩
   rcases (_m (_l z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_l z).SameCycle u.succ e.succ:=(_D z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_m (_l z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _b hsc,_Y (_l z) hnz,_B,_J,
     _b hse]

private def _h (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _a0 {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_h d b c):_h d' b c:=by
 subst h;exact ht

private lemma _S {d : ℕ} {b c:Multiset ℕ}
   (ht:_h d b c):_h d c b:=by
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
   intro w;rw [_a5,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv:oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_t];exact _a5 x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_v,hfx,add_comm]
 · rw [_v,hfz]
 · rw [_v,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_a5 z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_a5 y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bI:_h 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_b8 (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _bJ (r : ℕ) :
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
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _bU hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _l x * t;let y':=t * _l y;let z':=_l z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_l x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _l x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _l x * t⁻¹) ^ n=t * (_l x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _l x * t⁻¹) ^ n=t * (_l x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_P x' g').card=(_P (_l x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_t] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_t] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_t,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_B,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _l x * t)=_;rw [hfx',hfx]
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
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_G]
     rw [h1,h2,_bc];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_K]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_K]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_a7 y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_a7 y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_F z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_F z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _O {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_h d b ((y0 - m)::ₘc)) :
   _h (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _d hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _b hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _b hu_face,hgoL]
 rcases _by hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_l x * swap (y u).succ (0:Fin (d+1));let y1:=_l y;let z1:=swap u.succ (0:Fin (d+1)) * _l z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_F x (y u) g (y u)).mpr hu_face;rw [_b hsc_gu];have hns : ¬ (_l x).SameCycle (y u).succ 0:=_s x (y u);have ho:=_Y (_l x) hns;rw [_B,_J,hxu_oL,hk_eq] at ho;exact ho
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
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_F x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_K]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_K] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_bc y e w).mpr hw1,
       by simpa [y1,_G] using (_F x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_K] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_a7 z u e w).mpr hw1,
       by simpa [y1,_G] using (_F x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _bJ (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim:d+1+(m - 1)=d+m:=by omega
 have h1m:1+(m - 1)=m:=by omega
 have hy0m:y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _a0 hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bO {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
   (ht:_h d b c) :
   _h (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_M,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_y,hkz] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_M,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_y,hkl] }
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_y]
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_y]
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
   rw [_p hXYZ'];have htr_yz:=(_p hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_t] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_t,hsc_congr];exact _t.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_P Yp (e,k)=_P y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_t,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_P Zp (e,k)=_P z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_t,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_t,hXp_sc0] at h;exact _t.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_t,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_t.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_t.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_C Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0:m=0
   · subst hm0
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _d h with ⟨u,hu⟩;exact (_be _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,hq,h0⟩;rcases _d hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _be p u
       exact (Nat.mul_pos (by omega:0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_q]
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
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _q]
     have hcnt:((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp:Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0:((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx':fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add:fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0:m=0
     · subst hm0
       have h1:(fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h => by
         rcases _d h with ⟨u,hu⟩;exact (_be _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _d h with ⟨u,hu⟩;exact (_be _ u).ne' hu)
       rw [h1,h2]
     have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_q,count_add,mul_add,_q]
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
       rw [hpart,card_union_of_disjoint,card_product,card_product,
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
       rw [hfilt,card_product,Finset.card_singleton,mul_one,count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← replicate_add]
   congr 1
   have hkd:b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx:(fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aj x;omega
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

private lemma _am {d xb yc : ℕ} {b c:Multiset ℕ}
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
     _ai (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2:2≤ g1:=by
     have hg1_pos:0 < g1:=_a8 (by simp [c1]) (fun z hz => by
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
       have hg2_pos:0 < g2:=_a8 (by simp [c2]) (fun z hz => by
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
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_bR hyc_in hy2_er))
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
       apply _g;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card:c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [card_erase_of_mem hy2_er,card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge:c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _g;intro z hz;have hz1:z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc:z ∈ c:=mem_of_mem_erase hz1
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

private lemma _k (n : ℕ) :
   ∀ {d : ℕ} {b c:Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _h d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c:Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _h d b c:=by
     intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle;have hb_pos_c:1≤ b.card:=card_pos.mpr hb0;have hc_pos_c:1≤ c.card:=card_pos.mpr hc0
     by_cases hb1:b.card=1
     · rcases Multiset.card_eq_one.mp hb1 with ⟨bv,rfl⟩
       have hbv:bv=d:=by simpa using hbsum
       subst bv
       have hn1:1+c.card=n:=by simpa using hn
       by_cases hc1:c.card=1
       · rcases Multiset.card_eq_one.mp hc1 with ⟨cv,rfl⟩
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
         subst hd1;exact _bI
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
             _g (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [card_singleton];rw [hcr_sum] at h1
           have:1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_S hsub
         have hcr_le:c_rest.card+(0:Multiset ℕ).card≤ d - c0:=by
           have:=_g (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_O (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_S (_a0 (d':=d) (by omega) hatt)
         rwa [cons_erase hc0_in] at hres
     · by_cases hc1:c.card=1
       · rcases Multiset.card_eq_one.mp hc1 with ⟨cv,rfl⟩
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
             _g (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [card_singleton];rw [hbr_sum] at h1
           have:b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le:b_rest.card+(0:Multiset ℕ).card≤ d - b0:=by
           have:=_g (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_O (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_a0 (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2:2≤ b.card:=by omega
         have hc2:2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c':Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _h d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2}:Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12:u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'':2+c'.card=n:=by simpa using hn'
           have hle'':2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne:c'≠ 0:=card_pos.mp (by omega)
           rcases _au hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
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
                 _g (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [card_singleton];rw [hc2_sum] at h1
               have:1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att:({b2}:Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_g (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [card_singleton];omega
             have hatt:=_O (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_a0 (d':=d) (by omega) hatt
             have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _av hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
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
               _ai (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _h d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_S hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_O (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_S (_a0 (d':=d) (by omega) hatt)
               have hbe:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+c_er).gcd;have hgd1_gt:d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos:0 < g1:=_a8 (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge:c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _g (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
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
                 have hrest:=_g (s:=c_er.erase z) (m:=g1)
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
                   rw [← hcer_sum];exact _g (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum:g2 ∣ d - x:=by
                   have h1:g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2':g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have:d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos:0 < g2:=_a8 (by simp) (fun z hz => by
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
               have hsub_s:=_S hsub;have hpair_sw:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_O (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_S (_a0 (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _S (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3:3≤ b.card:=by omega
             have hc3:3≤ c.card:=by omega
             rcases _av hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _av hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _au hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _au hb0 with ⟨yb,hyb_in,hyb_ge⟩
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
             · rcases _am hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum:b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum:((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hxb_in;have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hy_in
               have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
                 _ai hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_O (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_a0 (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2:xc≤ xb∧xc < yb:=by
                 have h1:xb≤ yb:=hxb_le yb hyb_in;have h2:xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle':xb≤ xc
                 · have:yc≤ xb:=by omega
                   omega
                 · omega
               rcases _am hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum:c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum:((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hxc_in;have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hy_in
               have hxc_gap:xc≤ d+2 - (c.card+b.card) :=
                 _ai hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_O (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_S (_a0 (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_a8 hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bp hg_pos hgb;have hdc:=_bp hg_pos hgc
   have hdg:g ∣ d:=by rw [← hbsum];exact ⟨(b.map (· / g)).sum,by rw [← hdb.2,mul_comm]⟩
   set b':=b.map (· / g)
   set c':=c.map (· / g)
   set d':=d / g
   have hb'sum:b'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,hbsum,Nat.div_mul_cancel hdg]
   have hc'sum:c'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
   have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
     rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
   have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
     rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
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
     have hpos':0 < (b'+c').gcd:=_a8 (by simp [b',c',hb0]) (fun y hy => by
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
   have hinf:=_bO hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _a0 (Nat.div_mul_cancel hdg) hinf

private def _i (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _af {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_i d b c w v):_i d' b c w v:=by
 subst h;exact ht

private lemma _aU {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_i d b c w v):_i d c b v w:=by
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
 · rw [_v,hfx,add_comm c.card b.card]
 · rw [_v,hfz]
 · rw [_v,hfy]
 · rw [_ab,hzu]
 · rw [_ab,hyu]

private lemma _bu {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let e₁ := finSumFinEquiv (Sum.inl u₁);let e₂ := finSumFinEquiv (Sum.inr u₂);let τ := swap e₁ e₂
   Transitive (_a x₁ x₂) (_a y₁ y₂ * τ) (τ * _a z₁ z₂):=by
 intro e₁ e₂ τ;let x':Perm (Fin (d₁ + d₂)):=_a x₁ x₂;let y':Perm (Fin (d₁ + d₂)):=_a y₁ y₂ * τ;let z':Perm (Fin (d₁ + d₂)) := τ * _a z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_a x₁ x₂ * _a y₁ y₂ * (τ * τ) * _a z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_a (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _b0]
     _=1:=by rw [hxyz₁,hxyz₂,_bj]
 rw [_aH hxyz'];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have hx'H:x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_a y₁ y₂).SameCycle e₁ e₂ := _o y₁ y₂ u₁ u₂
 have hsc_e1_e2:y'.SameCycle e₁ e₂ :=
   (_m (_a y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_m (_a y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _Q y₁ y₂ u₁⟩)
 have hsc_e2_y2u2:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_m (_a y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _a1 y₁ y₂ u₂⟩))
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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgi,_Q]⟩
       · rintro ⟨g,hg,hgi⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_a x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_ag,_Q,_M]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _a y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_Q]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact hP1_u1
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv:y'⁻¹ = τ * _a y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ag]
           rw [hinv,Perm.mul_apply,_Q,_M,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_aH hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_a1]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_a x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_ag,_a1,_M]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _a y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_a1]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact hP2_u2
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv:y'⁻¹ = τ * _a y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ag]
           rw [hinv,Perm.mul_apply,_a1,_M,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_aH hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_M,hgbe]

private lemma _bw {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂':Multiset ℕ}
   (ht₁ : _i d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _i d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
   ∃ x y z:Perm (Fin (d₁ + d₂)),
     fullCycleType x =
       ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
       ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1) ∧
     fullCycleType y=(w₁ + w₂)::ₘ(b₁'+b₂') ∧
     fullCycleType z=(v₁ + v₂)::ₘ(c₁'+c₂') ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht₁ with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases ht₂ with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hyu₂,hzu₂⟩;let e₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂);let e₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂);let τ := swap e₁ e₂;let x':=_a x₁ x₂;let y':=_a y₁ y₂ * τ;let z' := τ * _a z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_a x₁ x₂ * _a y₁ y₂ * (τ * τ) * _a z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_a (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _b0]
     _=1:=by rw [hxyz₁,hxyz₂,_bj]
 have htr':Transitive x' y' z' :=
   _bu hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx':fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_H,hfx₁,hfx₂]
   have h1:(w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2:(w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy':fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_E (_a y₁ y₂) (_o y₁ y₂ u₁ u₂);rw [_I,_T,hyu₁,hyu₂,_H,hfy₁,hfy₂] at hmerge
   have hcancel:fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_z,
             cons_add,add_cons,_z]
   exact add_right_cancel hcancel
 have hfz':fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_a6 (_a z₁ z₂) (_o z₁ z₂ u₁ u₂);rw [_I,_T,hzu₁,hzu₂,_H,hfz₁,hfz₂] at hmerge
   have hcancel:fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_z,
             cons_add,add_cons,_z]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _ba {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hf3:3≤ b_rem.card+c_rem.card+1)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:1+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem) :
   _i d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hbr_ne:b_rem≠ 0:=by
   intro h0;subst h0;simp at hbsum;omega
 have hd_pos:1≤ d:=by omega
 have hgcd:(b_rem+((v - 1)::ₘc_rem)).gcd=1:=by
   apply _x;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl h1b)
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 have hmt:_h (d - 1) b_rem ((v - 1)::ₘc_rem):=by
   apply _k (b_rem.card+((v - 1)::ₘc_rem).card) rfl hbr_ne
     (by simp) hbr_pos
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · omega
   · simp only [sum_cons];omega
   · rw [hgcd,one_mul,hcard_sub];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _d (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _b hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _b hxu₁,hgoL,hcard_sub]
 have hlift:=_by hxyz₀ htr₀ u₁;rcases hlift with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_l x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_l x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_l x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card} :=
         _r _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_l y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_z]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _l z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _l z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _l z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_r _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _af hdim
 refine ⟨_l x₀ * swap (y₀ u₁).succ 0,_l y₀,swap u₁.succ 0 * _l z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _aC {d w v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hv2:2≤ v)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:w+b_rem.sum=d) (hcsum:v+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem)
   (hall1 : ∀ x ∈ b_rem,x=1) :
   _i d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 have hgcd:((w::ₘb_rem)+(v::ₘc_rem)).gcd=1:=by
   apply _x;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl (mem_cons_of_mem h1b))
   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h1c))
 have hcard_eq:(w::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 have hmt:_h d (w::ₘb_rem) (v::ₘc_rem):=by
   apply _k ((w::ₘb_rem).card+(v::ₘc_rem).card) rfl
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
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩;rcases _d (hfz ▸ mem_cons_self v c_rem) with ⟨u₀,hu₀⟩
 have hex : ∃ u:Fin d,z.SameCycle u₀ u∧oL y u=w:=by
   by_contra hnone
   push Not at hnone
   have hy_fix : ∀ u:Fin d,z.SameCycle u₀ u→ y u=u:=by
     intro u hsc;have hmem:oL y u ∈ w::ₘb_rem:=hfy ▸ _aZ y u;rcases mem_cons.mp hmem with heq | hbr
     · exact absurd heq (hnone u hsc)
     · exact (_C y u).mp (hall1 _ hbr)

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
   rcases _d (hfy ▸ mem_cons_self w b_rem) with ⟨ew,hew⟩;rcases ((_p hxyz).mp htr) u₀ ew with ⟨g,hg,hge⟩;have hsc_ew:z.SameCycle u₀ ew:=hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀);have h1_ew:oL y ew=1:=(_C y ew).mpr (hy_fix ew hsc_ew);omega
 rcases hex with ⟨u,hsc,hyu⟩
 exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,by rw [← _b hsc,hu₀]⟩

private lemma _bh {d : ℕ} {b_rem c_rem:Multiset ℕ}
   (hf4:4≤ b_rem.card+c_rem.card+1)
   (hcr_ne:c_rem≠ 0) (h1b:1 ∈ b_rem)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum:2+b_rem.sum=d) (hcsum:2+c_rem.sum=d)
   (hle:b_rem.card+c_rem.card+1≤ d) :
   _i d (2::ₘb_rem) (2::ₘc_rem) 2 2:=by
 let b_sub:=b_rem.erase 1;have hb_eq:1::ₘb_sub=b_rem:=cons_erase h1b
 have hb_card:b_sub.card+1=b_rem.card:=by
   have:=congrArg Multiset.card hb_eq;simp only [card_cons] at this;omega
 have hb_sum:1+b_sub.sum=b_rem.sum:=by
   have:=congrArg Multiset.sum hb_eq;simp only [sum_cons] at this;omega
 have hgcd:((1::ₘb_sub)+c_rem).gcd=1 :=
   _x (mem_add.mpr (Or.inl (mem_cons_self 1 b_sub)))
 have hcard0:(1::ₘb_sub).card+c_rem.card - 1=b_rem.card+c_rem.card - 1:=by
   simp only [card_cons];omega
 have hmt:_h (d - 2) (1::ₘb_sub) c_rem:=by
   apply _k ((1::ₘb_sub).card+c_rem.card) rfl
     (by simp) hcr_ne
   · intro x hx;exact hbr_pos x (hb_eq ▸ hx)
   · exact hcr_pos
   · rw [hb_eq];omega
   · omega
   · rw [hgcd,one_mul,hcard0];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,hyf₀,_⟩;rcases _d (hfy₀ ▸ mem_cons_self 1 b_sub) with ⟨u₀,hu₀⟩;rcases hyf₀ u₀ with ⟨u₁,hyu₁,hxu₁⟩
 have hoL_y1:oL y₀ u₁ = 1:=by rw [← _b hyu₁,hu₀]
 have hy1_fix:y₀ u₁ = u₁ := (_C y₀ u₁).mp hoL_y1
 have hoL_x1:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card - 1:=by
   rw [← _b hxu₁,hgoL,hcard0]

 have hW:=_bZ hxyz₀ htr₀ u₁;rcases hW with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,_,_,_,_⟩;let x₁ := _l x₀ * swap (y₀ u₁).succ 0;let y₁ := _l y₀ * swap u₁.succ 0;let z₁ := _l z₀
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
           {b_rem.card+c_rem.card - 1}:=_r _ _ _
   exact add_right_cancel hcancel
 have hfy₁_eq:fullCycleType y₁ = 2::ₘb_sub:=by
   change fullCycleType y₁ + {oL y₀ u₁}=fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁;rw [hoL_y1,hfy₀] at hfy₁
   have hcancel:fullCycleType y₁ + {1}=(2::ₘb_sub)+{1}:=by
     calc fullCycleType y₁ + {1}=(1::ₘb_sub)+{2}:=hfy₁
       _=(2::ₘb_sub)+{1}:=_r _ _ _
   exact add_right_cancel hcancel
 have hfz₁_eq:fullCycleType z₁ = 1::ₘc_rem:=by
   change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁;rw [hfz₁,hfz₀,_z]
 have hy1_apply0:y₁ 0=u₁.succ:=by
   simp only [y₁,Perm.mul_apply,swap_apply_right,_G,hy1_fix]
 have hoL_x1_y10:oL x₁ (y₁ 0)=b_rem.card+c_rem.card:=by
   rw [hy1_apply0]
   have hx1_eq:x₁ = _l x₀ * swap u₁.succ 0:=by simp only [x₁,hy1_fix]
   rw [hx1_eq,_Y (_l x₀) (_s x₀ u₁),
     _B,_J]
   rw [hy1_fix] at hoL_x1;omega

 have hB:=_by hxyz₁ htr₁ 0;rcases hB with ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,_,_,_,_,hz2_same,hy2_pres⟩;let x₂ := _l x₁ * swap (y₁ 0).succ 0;let y₂ := _l y₁;let z₂ := swap (0:Fin (d - 2+1)).succ 0 * _l z₁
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
           {b_rem.card+c_rem.card}:=_r _ _ _
   exact add_right_cancel hcancel
 have hfy₂_eq:fullCycleType y₂ = 2::ₘb_rem:=by
   change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂;rw [hfy₂,hfy₁_eq,← hb_eq,_z,cons_swap]
 have hfz₂_eq:fullCycleType z₂ = 2::ₘc_rem:=by
   change fullCycleType z₂ + {oL z₁ 0}=fullCycleType z₁ + {oL z₁ 0+1} at hfz₂;rw [hz1_0,hfz₁_eq] at hfz₂
   have hcancel:fullCycleType z₂ + {1}=(2::ₘc_rem)+{1}:=by
     calc fullCycleType z₂ + {1}=(1::ₘc_rem)+{2}:=hfz₂
       _=(2::ₘc_rem)+{1}:=_r _ _ _
   exact add_right_cancel hcancel
 have hoL_y2:oL y₂ (0:Fin (d - 2+1)).succ=2:=by
   have:=(hy2_pres 0).1;rw [this,hy1_0,hoL_y1]
 have hoL_z2:oL z₂ (0:Fin (d - 2+1)).succ=2:=by
   have:=(hz2_same 0 (SameCycle.refl z₁ 0)).1;rw [this,hz1_0]
 have hdim:d - 2+1+1=d:=by omega
 apply _af hdim;refine ⟨x₂,y₂,z₂,(0:Fin (d - 2+1)).succ,hxyz₂,htr₂,?_,hfy₂_eq,hfz₂_eq,hoL_y2,hoL_z2⟩
 have hcard_eq:(2::ₘb_rem).card+(2::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 2+1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx₂_eq

private lemma _as :
   ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem:Multiset ℕ},
   3≤ b_rem.card+c_rem.card+1 →
   1≤ w→ 1≤ v→ 3≤ w+v →
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c_rem,0 < y) →
   w+b_rem.sum=d→ v+c_rem.sum=d →
   b_rem.card+c_rem.card+1≤ d →
   (1 ∈ b_rem∨1 ∈ c_rem) →
   _i d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hw_one:w=1
   · subst hw_one
     exact _ba (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hv_one:v=1
   · subst hv_one
     exact _aU (_ba (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm)
   have hw2:2≤ w:=by omega
   have hv2:2≤ v:=by omega
   by_cases hall_b : ∀ x ∈ b_rem,x=1
   · exact _aC hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
   by_cases hall_c : ∀ y ∈ c_rem,y=1
   · exact _aU (_aC hv2 hw2 hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm hall_c)
   push Not at hall_b hall_c;rcases hall_b with ⟨x_big,hx_big_mem,hx_big_ne1⟩;rcases hall_c with ⟨y_big,hy_big_mem,hy_big_ne1⟩
   have hx_big2:2≤ x_big:=by have:=hbr_pos x_big hx_big_mem;omega
   have hy_big2:2≤ y_big:=by have:=hcr_pos y_big hy_big_mem;omega
   have hbr_ne:b_rem≠ 0:=_X hx_big_mem;have hcr_ne:c_rem≠ 0:=_X hy_big_mem

   have hf4:4≤ b_rem.card+c_rem.card+1:=by
     rcases h1 with h1b | h1c
     · have hne:x_big≠ 1:=by omega
       have hmem2:x_big ∈ b_rem.erase 1:=(mem_erase_of_ne hne).mpr hx_big_mem
       have hcb:2≤ b_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1b);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_X hmem2);omega
       have hcc:1≤ c_rem.card:=card_pos.mpr hcr_ne;omega
     · have hne:y_big≠ 1:=by omega
       have hmem2:y_big ∈ c_rem.erase 1:=(mem_erase_of_ne hne).mpr hy_big_mem
       have hcc:2≤ c_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1c);simp only [card_cons] at hce;have hcp:=card_pos.mpr (_X hmem2);omega
       have hcb:1≤ b_rem.card:=card_pos.mpr hbr_ne;omega
   by_cases hs_pos:b_rem.card+c_rem.card+1 < d
   ·
     by_cases hwv5:5≤ w+v
     ·
       have hprev:_i (d - 1) ((w - 1)::ₘb_rem) ((v - 1)::ₘc_rem) (w - 1) (v - 1) :=
         ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
           (by omega) (by omega) (by omega) h1
       rcases hprev with ⟨x₀,y₀,z₀,u₀,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu₀,hzu₀⟩;have hA:=_bU hxyz₀ htr₀ u₀;rcases hA with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,hy1_same,_,hz1_same⟩
       have hcard0:((w - 1)::ₘb_rem).card+((v - 1)::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hcard1:(w::ₘb_rem).card+(v::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hfx_eq:fullCycleType (swap u₀.succ 0 * _l x₀ * swap u₀.succ 0) =
           (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
         rw [hfx₁,hfx₀,hcard0]
         have hrep:d - (b_rem.card+c_rem.card+1)=(d - 1 - (b_rem.card+c_rem.card+1))+1:=by omega
         rw [hrep,replicate_add,Multiset.replicate_one,cons_add]
       have hfy_eq:fullCycleType (swap u₀.succ 0 * _l y₀)=w::ₘb_rem:=by
         rw [hyu₀,hfy₀,show w - 1+1=w by omega] at hfy₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _l y₀)+{w - 1}=(w::ₘb_rem)+{w - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _l y₀)+{w - 1}
               = ((w - 1)::ₘb_rem)+{w}:=hfy₁
             _=(w::ₘb_rem)+{w - 1}:=_r _ _ _
         exact add_right_cancel hcancel
       have hfz_eq:fullCycleType (_l z₀ * swap u₀.succ 0)=v::ₘc_rem:=by
         rw [hzu₀,hfz₀,show v - 1+1=v by omega] at hfz₁
         have hcancel:fullCycleType (_l z₀ * swap u₀.succ 0)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
           calc fullCycleType (_l z₀ * swap u₀.succ 0)+{v - 1}
               = ((v - 1)::ₘc_rem)+{v}:=hfz₁
             _=(v::ₘc_rem)+{v - 1}:=_r _ _ _
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _af hdim
       refine ⟨swap u₀.succ 0 * _l x₀ * swap u₀.succ 0,swap u₀.succ 0 * _l y₀,
         _l z₀ * swap u₀.succ 0,u₀.succ,hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · rw [hcard1,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
         exact hfx_eq
       · have:=(hy1_same u₀ (SameCycle.refl y₀ u₀)).1;rw [this,hyu₀];omega
       · have:=(hz1_same u₀ (SameCycle.refl z₀ u₀)).1;rw [this,hzu₀];omega
     ·
       have hw_eq2:w=2:=by omega
       have hv_eq2:v=2:=by omega
       subst hw_eq2;subst hv_eq2;rcases h1 with h1b | h1c
       · exact _bh hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
       · exact _aU (_bh (by omega) hbr_ne h1c hcr_pos hbr_pos
           hcsum hbsum (by omega))
   ·
     have hdf:d=b_rem.card+c_rem.card+1:=by omega

     have hpeel_left : ∀ {w' v' : ℕ} {br cr:Multiset ℕ},
         2≤ w'→ 2≤ v'→ 4≤ br.card+cr.card+1 →
         d=br.card+cr.card+1 →
         (∀ x ∈ br,0 < x)→ (∀ y ∈ cr,0 < y) →
         w'+br.sum=d→ v'+cr.sum=d →
         1 ∈ br→ (∃ y ∈ cr,2≤ y) →
         _i d (w'::ₘbr) (v'::ₘcr) w' v':=by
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
       have hprev:_i (d - 1) (w'::ₘbr_sub) (v'::ₘcr_sub) w' v':=by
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
       rcases _aA z₀ u_edge hfz0_form with ⟨u₀,hnot_sc,hu₀⟩;have hoL_x0:oL x₀ (y₀ u₀)=d - 1:=_aG hfx0_sing (y₀ u₀);have hB:=_by hxyz₀ htr₀ u₀;rcases hB with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,_,_,hz1_other,_,hy1_pres⟩
       have hfx_eq:fullCycleType (_l x₀ * swap (y₀ u₀).succ 0)={d}:=by
         rw [hoL_x0,hfx0_sing] at hfx₁
         have hinc:d - 1+1=d:=by omega
         have hcancel:fullCycleType (_l x₀ * swap (y₀ u₀).succ 0)+{d - 1}={d}+{d - 1}:=by
           calc fullCycleType (_l x₀ * swap (y₀ u₀).succ 0)+{d - 1}
               = {d - 1}+{d - 1+1}:=hfx₁
             _={d}+{d - 1}:=by rw [hinc,add_comm]
         exact add_right_cancel hcancel
       have hfy_eq:fullCycleType (_l y₀)=w'::ₘbr:=by
         rw [hfy₁,hfy₀,← hbr_eq,_z,cons_swap]
       have hfz_eq:fullCycleType (swap u₀.succ 0 * _l z₀)=v'::ₘcr:=by
         rw [hu₀,hfz₀,show yb - 1+1=yb by omega] at hfz₁
         have hcancel:fullCycleType (swap u₀.succ 0 * _l z₀)+{yb - 1} =
             (v'::ₘcr)+{yb - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _l z₀)+{yb - 1}
               = (v'::ₘ(yb - 1)::ₘcr.erase yb)+{yb}:=hfz₁
             _=v'::ₘ(((yb - 1)::ₘcr.erase yb)+{yb}):=by rw [cons_add]
             _=v'::ₘ((yb::ₘcr.erase yb)+{yb - 1}):=by rw [_r]
             _=(v'::ₘcr)+{yb - 1}:=by rw [hcr_eq,cons_add]
         exact add_right_cancel hcancel
       have hdim:d - 1+1=d:=by omega
       apply _af hdim
       refine ⟨_l x₀ * swap (y₀ u₀).succ 0,_l y₀,swap u₀.succ 0 * _l z₀,u_edge.succ,
         hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · have hcard1:(w'::ₘbr).card+(v'::ₘcr).card - 1=d:=by
           simp only [card_cons];omega
         rw [hcard1,show d - 1+1 - d=0 by omega,replicate_zero];exact hfx_eq
       · rw [(hy1_pres u_edge).1,hyu]
       · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1,hzu]
     rcases h1 with h1b | h1c
     · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big,hy_big_mem,hy_big2⟩
     · exact _aU (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
         hcsum hbsum h1c ⟨x_big,hx_big_mem,hx_big2⟩)

private lemma _ar {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_h (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _i d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _d (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _b hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _b hxu₁,hgoL,hcard_sub]
 rcases _by hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_l x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_l x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_l x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_r _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_l y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_z]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _l z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _l z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _l z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_r _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _af hdim
 refine ⟨_l x₀ * swap (y₀ u₁).succ 0,_l y₀,swap u₁.succ 0 * _l z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _bz {d w : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_h (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _i d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _aU (_ar hw2 hd1 (by omega) (_S hmt))

private lemma _bE {d₁ w₀ v₀ : ℕ} {B₁ C₁ : Multiset ℕ}
   (ht:_i d₁ (w₀ ::ₘ B₁) (v₀ ::ₘ C₁) w₀ v₀) :
   ∃ (x y z:Perm (Fin (d₁ + 1))) (u₀ : Fin (d₁ + 1)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(B₁.card+C₁.card+1)::ₘ1::ₘMultiset.replicate (d₁ - (B₁.card+C₁.card+1)) 1 ∧
     fullCycleType y=(w₀ + 1)::ₘB₁ ∧
     fullCycleType z=(v₀ + 1)::ₘC₁ ∧
     oL z u₀ = v₀ + 1∧oL x (y u₀)=1:=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hcard:(w₀ ::ₘ B₁).card+(v₀ ::ₘ C₁).card - 1=B₁.card+C₁.card+1:=by simp;omega
 rw [hcard] at hfx;rcases _bU hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,_,_,hz_same⟩;let t:=swap u.succ (0:Fin (d₁ + 1));let x':=t * _l x * t;let y':=t * _l y;let z':=_l z * t
 have hfx_eq:fullCycleType x' =
     (B₁.card+C₁.card+1)::ₘ1::ₘMultiset.replicate (d₁ - (B₁.card+C₁.card+1)) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx';rw [hfx',hfx,cons_add,add_comm (Multiset.replicate _ 1) {1},singleton_add]
 have hfy_eq:fullCycleType y'=(w₀ + 1)::ₘB₁ := by
   change fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} at hfy';rw [hfy,hyu] at hfy'
   have h2:fullCycleType y'+{w₀}=((w₀ + 1)::ₘB₁)+{w₀}:=by
     rw [hfy'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz_eq:fullCycleType z'=(v₀ + 1)::ₘC₁ := by
   change fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} at hfz';rw [hfz,hzu] at hfz'
   have h2:fullCycleType z'+{v₀}=((v₀ + 1)::ₘC₁)+{v₀}:=by
     rw [hfz'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hz0:oL z' 0=v₀ + 1:=by
   have hsc:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_K]⟩
   rw [← _b hsc,(hz_same u (SameCycle.refl _ _)).1,hzu]
 have hx0:oL x' (y' 0)=1:=by
   have hy0:y' 0=u.succ:=by simp [y',t,_K]
   rw [hy0]
   exact (_C x' u.succ).mpr (by simp [x',t,_K])
 exact ⟨x',y',z',0,hxyz',htr',hfx_eq,hfy_eq,hfz_eq,hz0,hx0⟩

private lemma _bx {d f1 f2 s w v k : ℕ} {B_res C_res:Multiset ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hf1:3≤ f1) (_hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (_hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hres_sum:2 * (B_res.card+C_res.card)≤ B_res.sum+C_res.sum)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+B_res.sum+Lb.sum=d) (hLc_sum:v+C_res.sum+Lc.sum=d)
   (hBC:Lb.length+Lc.length+B_res.card+C_res.card=f1+f2 - 3)
   (hk_lt_B:k < Lb.length) (hkc_pos:1≤ f1 - 2 - k) (hkc_le_C:f1 - 2 - k≤ Lc.length)
   (hno_j11:w+_e Lb k < 1+_f Lc (f1 - 2 - k) →
     2+_f Lb (k+1)≤ (v - 1)+_e Lc (f1 - 2 - k - 1)) :
   (¬ (1+_f Lc (f1 - 2 - k)≤ w+_e Lb k) →
     2+_f Lb (k+1)≤ (v - 1)+_e Lc (f1 - 2 - (k+1)) ∧
     2+_f Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_e Lc (f1 - 2 - (k+1))) ∧
   (¬ (f1≤ w+_e Lb k) →
     2+_f Lb (k+1)≤ (v - 1)+_e Lc (f1 - 2 - (k+1)) ∧
     2+_f Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_e Lc (f1 - 2 - (k+1))) ∧
   (¬ (1+_f Lc (f1 - 2 - k)≤ d - f2) →
     2+_f Lb (k+1)≤ (v - 1)+_e Lc (f1 - 2 - (k+1)) ∧
     2+_f Lb (k+1)≤ d - f2∧f1≤ (v - 1)+_e Lc (f1 - 2 - (k+1))):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1;have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx => (hLb_bd x hx).2;have hLc_le : ∀ y ∈ Lc,y≤ v:=fun y hy => (hLc_bd y hy).2;set kc:=f1 - 2 - k
 have hkc1_eq:f1 - 2 - (k+1)=kc - 1:=by omega
 have hstep_b:=_a4 hsort_b hk_lt_B hLb_le
 have hstep_c:_f Lc kc≤ _e Lc (kc - 1)+v:=by
   have h:=_a4 hsort_c (k:=kc - 1) (by omega) hLc_le
   rwa [show kc - 1+1=kc by omega] at h
 have hmax_b_2:=_w hLb2 (k:=k) (by omega)
 have hmax_c_2:=_w hLc2 (k:=kc - 1) (by omega)
 have hcompl_b:=_n Lb (k:=k+1) (by omega)
 have hcompl_c:=_n Lc (k:=kc) hkc_le_C
 have hrem_b:=_w hLb2 (k:=Lb.length - (k+1)) (by omega)
 have hrem_c:=_w hLc2 (k:=Lc.length - kc) (by omega)
 rw [hkc1_eq]
 have hj11:w+_e Lb k < 1+_f Lc kc →
     2+_f Lb (k+1)≤ (v - 1)+_e Lc (kc - 1):=hno_j11
 clear hsort_b hsort_c hLb_bd hLc_bd hLb2 hLc2 hLb_le hLc_le hno_j11 hkc1_eq
 refine ⟨fun hnp1 => ⟨hj11 (by omega),by omega,by omega⟩,
   fun hnp2 => ⟨by omega,by omega,by omega⟩,
   fun hnp3 => ⟨by omega,by omega,by omega⟩⟩

private lemma _ay {d f1 f2 s w v : ℕ} {B_res C_res:Multiset ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hf1:3≤ f1) (hf2:3≤ f2) (hs2:2≤ s) (hd_eq:f1+f2+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hwv7:7≤ w+v)
   (hres_sum:2 * (B_res.card+C_res.card)≤ B_res.sum+C_res.sum)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+B_res.sum+Lb.sum=d) (hLc_sum:v+C_res.sum+Lc.sum=d)
   (hBC:Lb.length+Lc.length+B_res.card+C_res.card=f1+f2 - 3)
   (hres_le:B_res.card+C_res.card≤ f2 - 1)
   (hP_hi :
     (1+_f Lc (f1 - 2 - min Lb.length (f1 - 2))≤ w+_e Lb (min Lb.length (f1 - 2))) ∧
     (f1≤ w+_e Lb (min Lb.length (f1 - 2))) ∧
     (1+_f Lc (f1 - 2 - min Lb.length (f1 - 2))≤ d - f2))
   (hQ_lo :
     (2+_f Lb (max 0 (f1 - 2 - Lc.length))≤ (v - 1)+_e Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length))) ∧
     (2+_f Lb (max 0 (f1 - 2 - Lc.length))≤ d - f2) ∧
     (f1≤ (v - 1)+_e Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length)))) :
   (∃ k,k≤ Lb.length∧k≤ f1 - 2∧f1 - 2 - k≤ Lc.length ∧
     max (max (2+_f Lb k) (1+_f Lc (f1 - 2 - k))) f1 ≤
     min (min (w+_e Lb k) ((v - 1)+_e Lc (f1 - 2 - k))) (d - f2)) ∨
   (∃ k,k < Lb.length∧1≤ f1 - 2 - k∧f1 - 2 - k≤ Lc.length ∧
     w+_e Lb k < 1+_f Lc (f1 - 2 - k) ∧
     (v - 1)+_e Lc (f1 - 2 - k - 1) < 2+_f Lb (k+1)):=by
 by_contra hneither
 push Not at hneither;rcases hneither with ⟨hno_ov,hno_j11⟩
 have hlohi:max 0 (f1 - 2 - Lc.length)≤ min Lb.length (f1 - 2):=by omega
 have hnojump:=fun k (hlo_k:max 0 (f1 - 2 - Lc.length)≤ k) (hk_hi:k < min Lb.length (f1 - 2)) =>
   _bx hsort_b hsort_c hf1 hf2 hs2 hd_eq hw3 hv3 hwv7 hres_sum
     hLb_bd hLc_bd hLb_sum hLc_sum hBC (by omega) (by omega) (by omega)
     (hno_j11 k (by omega) (by omega) (by omega))
 rcases _bX hlohi
   (fun k => 1+_f Lc (f1 - 2 - k)≤ w+_e Lb k)
   (fun k => f1≤ w+_e Lb k)
   (fun k => 1+_f Lc (f1 - 2 - k)≤ d - f2)
   (fun k => 2+_f Lb k≤ (v - 1)+_e Lc (f1 - 2 - k))
   (fun k => 2+_f Lb k≤ d - f2)
   (fun k => f1≤ (v - 1)+_e Lc (f1 - 2 - k))
   hP_hi hQ_lo hnojump with ⟨k,hlo_k,hk_hi,hp1,hp2,hp3',hq1,hq2,hq3⟩
 have hle_b:=_L hsort_b (k:=k) (by omega)
 have hle_c:=_L hsort_c (k:=f1 - 2 - k) (by omega)
 exact absurd (by omega) (not_le.mpr (hno_ov k (by omega) (by omega) (by omega)))

private lemma _bt {f1 w v k : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hk_lt:k < Lb.length) (hkc_pos:1≤ f1 - 2 - k) (hkc_le:f1 - 2 - k≤ Lc.length)
   (hjp:w+_e Lb k < 1+_f Lc (f1 - 2 - k))
   (hjq:(v - 1)+_e Lc (f1 - 2 - k - 1) < 2+_f Lb (k+1)) :
   w+v≤ Lb[0]'(by omega)+Lc[0]'(by omega)+2:=by
 have hgc_b:=_aV hsort_b hk_lt
 have hgc_c:_f Lc (f1 - 2 - k)≤ _e Lc (f1 - 2 - k - 1)+Lc[0]'(by omega):=by
   have h:=_aV hsort_c (k:=f1 - 2 - k - 1) (by omega)
   rwa [show f1 - 2 - k - 1+1=f1 - 2 - k by omega] at h
 omega

private lemma _bv {d p q w v rB rC k1 k2 : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hw3:3≤ w) (hv3:3≤ v) (hrB2:2≤ rB) (hrB_w:rB≤ w) (hrC2:2≤ rC) (hrC_v:rC≤ v)
   (hLc_le : ∀ y ∈ Lc,y≤ v)
   (hLb_sum:1+w+rB+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 5)
   (hk1_lt:k1 < Lb.length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ Lc.length)
   (hj1_p:w+_e Lb k1 < 1+_f Lc (q - 2 - k1))
   (hj1_q:(v - 1)+_e Lc (q - 2 - k1 - 1) < 2+_f Lb (k1+1))
   (hk2_lt:k2 < Lb.length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ Lc.length)
   (hj2_p:w+_e Lb k2 < 1+_f Lc (p - 2 - k2))
   (hj2_q:(v - 1)+_e Lc (p - 2 - k2 - 1) < 2+_f Lb (k2+1)) :
   k1+k2+1=Lb.length∧(q - 2 - k1 - 1)+(p - 2 - k2 - 1)=Lc.length ∧
   v+w+rB≤ rC+Lb[0]'(by omega)+3 ∧
   w+v≤ Lb[0]'(by omega)+Lc[0]'(by omega)+2:=by
 set B:=Lb.length;set C:=Lc.length;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2
 have hsum_idx:(k1+k2)+(kc1+kc2)=B+C+1:=by omega
 by_cases hge_B:B≤ k1+k2
 · exfalso
   have hmax_b_sum:Lb.sum≤ _e Lb k1+_e Lb k2:=by
     have h1:=_aW Lb (show Lb.length - k2≤ k1 by omega)
     have h2:=_L hsort_b (k:=k2) (by omega)
     have h3:=_n Lb (k:=k2) (by omega);omega
   have hmin_c_sum:_f Lc kc1+_f Lc kc2≤ Lc.sum+v:=by
     have h1:=_bP Lc (show kc1 - 1≤ Lc.length - kc2 by omega)
     have h2':_f Lc kc1≤ _f Lc (kc1 - 1)+v:=by
       have hkc_eq:kc1=(kc1 - 1)+1:=by omega
       have htake:_f Lc ((kc1 - 1)+1)=_f Lc (kc1 - 1)+Lc[kc1 - 1]'(by omega):=by
         rw [_f,_f,List.take_succ_eq_append_getElem (by omega:kc1 - 1 < Lc.length),
           List.sum_append,List.sum_singleton]
       have hle:=hLc_le _ (getElem_mem (by omega:kc1 - 1 < Lc.length))
       calc _f Lc kc1=_f Lc ((kc1 - 1)+1):=congrArg (_f Lc) hkc_eq
         _=_f Lc (kc1 - 1)+Lc[kc1 - 1]'(by omega):=htake
         _≤ _f Lc (kc1 - 1)+v:=by omega
     have h3:=_L hsort_c (k:=kc2) (by omega)
     have h4:=_n Lc (k:=Lc.length - kc2) (by omega)
     rw [show Lc.length - (Lc.length - kc2)=kc2 by omega] at h4;omega
   omega
 by_cases hle_B2:k1+k2+2≤ B
 · exfalso
   have hmax_c_sum:Lc.sum≤ _e Lc (kc1 - 1)+_e Lc (kc2 - 1):=by
     have h1:=_aW Lc (show Lc.length - (kc2 - 1)≤ kc1 - 1 by omega)
     have h2:=_L hsort_c (k:=kc2 - 1) (by omega)
     have h3:=_n Lc (k:=kc2 - 1) (by omega);omega
   have hmin_b_sum:_f Lb (k1+1)+_f Lb (k2+1)≤ Lb.sum:=by
     have h1:=_bP Lb (show k1+1≤ Lb.length - (k2+1) by omega)
     have h2:=_L hsort_b (k:=k2+1) (by omega)
     have h3:=_n Lb (k:=Lb.length - (k2+1)) (by omega)
     rw [show Lb.length - (Lb.length - (k2+1))=k2+1 by omega] at h3;omega
   omega
 have hsum_B:k1+k2+1=B:=by omega
 have hmax_c_sum:Lc.sum≤ _e Lc (kc1 - 1)+_e Lc (kc2 - 1):=by
   have h1:=_L hsort_c (k:=kc2 - 1) (by omega)
   have h2:=_n Lc (k:=kc2 - 1) (by omega)
   rw [show Lc.length - (kc2 - 1)=kc1 - 1 by omega] at h2;omega
 have hmin_b_succ:=_ak hsort_b hsum_B;have hgc:=_bt hsort_b hsort_c hk1_lt hkc1_pos hkc1_le hj1_p hj1_q
 refine ⟨hsum_B,by omega,by omega,hgc⟩

private lemma _an {d f1 f2 s w v k : ℕ}
   {B_res C_res Bp Cp B1 B2_rem C1 C2_rem:Multiset ℕ} {d1 w1 v1 w2 v2 : ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ w) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hBC:Bp.card+Cp.card+B_res.card+C_res.card=f1+f2 - 3)
   (hBp_sp:Bp=B1+B2_rem) (hCp_sp:Cp=C1+C2_rem)
   (hB1c:B1.card=k) (hC1c:C1.card=f1 - 2 - k) (hk_f:k≤ f1 - 2)
   (hw1:1≤ w1) (hv1:1≤ v1) (hwv1:3≤ w1+v1) (hww:w1+w2=w) (hvv:v1+v2=v)
   (hB1s:w1+1+B1.sum=d1) (hC1s:v1+C1.sum=d1) (hd1_lo:f1≤ d1) (hd1_hi:d1+f2≤ d)
   (hT2:_i (d - d1) (w2::ₘ(B_res+B2_rem)) (v2::ₘ(C_res+C2_rem)) w2 v2) :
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
 have hT1:_i d1 (w1::ₘ1::ₘB1) (v1::ₘC1) w1 v1:=by
   apply _as d1 (by simp only [card_cons,hB1c,hC1c];omega)
     hw1 hv1 hwv1
   · intro x hx;rcases mem_cons.mp hx with rfl | hxb;exact Nat.one_pos;exact hB1_pos x hxb
   · exact hC1_pos
   · simp only [sum_cons];omega
   · omega
   · simp only [card_cons,hB1c,hC1c];omega
   · exact Or.inl (mem_cons_self 1 B1)
 rcases _bw hT1 hT2 with ⟨x_p,y_p,z_p,hfx,hfy,hfz,hxyz,htr⟩
 apply _a2 (show d1+(d - d1)=d by omega)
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

private lemma _b5 {d f1 f2 s w v k : ℕ}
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
   (hov_lo1:1+_f (Cp.sort (· ≤ ·)) (f1 - 2 - k)≤ w+B1.sum)
   (hov_f1:f1≤ w+B1.sum)
   (hlt1:w+B1.sum < (v - 1)+_e (Cp.sort (· ≤ ·)) (f1 - 2 - k))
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
 have hgap_c:_bV (v - 2) Lc:=by
   intro i hi
   have hi':i < Lc.length:=by omega
   have h1:=hCp_bd Lc[i] ((mem_sort (· ≤ ·)).mp (getElem_mem hi'))
   have h2:=hCp_bd Lc[i+1] ((mem_sort (· ≤ ·)).mp (getElem_mem hi))
   omega
 set d1:=w+B1.sum
 have hstep_c:d1+1 - (v - 1)≤ _f Lc kc∨_e Lc kc≤ d1 - 1 ∨
     v - 2≤ (d1 - 1) - (d1+1 - (v - 1))+1:=by
   by_cases h0:d1+1 - (v - 1)=0
   · exact Or.inl (by omega)
   · exact Or.inr (Or.inr (by omega))
 rcases _b7 hsort_c hgap_c (by omega:kc≤ Lc.length) (by omega) (by omega)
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
 have hT2_mt:_h (d - d1 - 1) (B_res+B2_rem) ((v2 - 1)::ₘ(C_res+C2_rem)):=by
   apply _k f2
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
 have hT2:_i (d - d1) (1::ₘ(B_res+B2_rem)) (v2::ₘ(C_res+C2_rem)) 1 v2 :=
   _ar (by clear * - hSC_lo hSC_hi hv3 v1 v2;omega)
     (by clear * - hd1_le hf2;omega)
     (by clear * - hf2_eq hd1_le hf2;simp only [card_cons] at hf2_eq;omega) hT2_mt
 exact _an (w1:=w - 1) (v1:=v1) (w2:=1) (v2:=v2)
   hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
   (by clear * - hw3;omega) (by clear * - hSC_hi hw3 v1 d1;omega)
   (by clear * - hw3 hSC_hi v1 d1;omega) (by clear * - hw3;omega)
   (by clear * - hSC_lo hSC_hi hw3 hv3 v1 v2 d1;omega) (by clear * - hw3 d1;omega)
   (by clear * - hSC_hi hw3 v1 d1;omega) hov_f1 (by clear * - hd1_le;omega) hT2

private lemma _b4 {d f1 f2 s w v k : ℕ}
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
   (hov_lo2:2+_f (Bp.sort (· ≤ ·)) k≤ (v - 1)+C1.sum)
   (hov_f1:f1≤ (v - 1)+C1.sum)
   (hlt2:(v - 1)+C1.sum < w+_e (Bp.sort (· ≤ ·)) k)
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
 have hgap_b:_bV (w - 2) Lb:=by
   intro i hi
   have hi':i < Lb.length:=by omega
   have h1:=hBp_bd Lb[i] ((mem_sort (· ≤ ·)).mp (getElem_mem hi'))
   have h2:=hBp_bd Lb[i+1] ((mem_sort (· ≤ ·)).mp (getElem_mem hi))
   omega
 set d1:=(v - 1)+C1.sum
 have hstep_b:d1+1 - w≤ _f Lb k∨_e Lb k≤ d1 - 2 ∨
     w - 2≤ (d1 - 2) - (d1+1 - w)+1:=by
   by_cases h0:d1+1 - w=0
   · exact Or.inl (by omega)
   · exact Or.inr (Or.inr (by omega))
 rcases _b7 hsort_b hgap_b (by omega:k≤ Lb.length) (by omega) (by omega)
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
 have hT2_mt:_h (d - d1 - 1) ((w2 - 1)::ₘ(B_res+B2_rem)) (C_res+C2_rem):=by
   apply _k f2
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
 have hT2:_i (d - d1) (w2::ₘ(B_res+B2_rem)) (1::ₘ(C_res+C2_rem)) w2 1 :=
   _bz (by clear * - hSB_lo hSB_hi hw3 w1 w2;omega)
     (by clear * - hd1_le hf2;omega)
     (by clear * - hf2_eq hd1_le hf2;simp only [card_cons] at hf2_eq;omega) hT2_mt
 exact _an (w1:=w1) (v1:=v - 1) (w2:=w2) (v2:=1)
   hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
   (by clear * - hSB_hi hv3 w1 d1;omega) (by clear * - hv3;omega)
   (by clear * - hSB_hi hv3 w1 d1;omega) (by clear * - hSB_lo hSB_hi hw3 hv3 w1 w2 d1;omega)
   (by clear * - hv3;omega) (by clear * - hSB_hi hv3 w1 d1;omega)
   (by clear * - hv3 d1;omega) hov_f1 (by clear * - hd1_le;omega) hT2

private lemma _j {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
   {B₁ C₁_rem B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = B₁)
   (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
   (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_h d₂ B_t (v_t::ₘC_t)) :
   ∃ (x y z:Perm (Fin (d₁ + d₂))),
     fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
       Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1 ∧
     fullCycleType y=B₁ + B_t ∧
     fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t) ∧
     x * y * z=1∧Transitive x y z ∧
     (∀ a b:Fin d₁,z₁.SameCycle a b→ z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
     (∀ a b:Fin d₁,¬ z₁.SameCycle u₀ a→ ¬ z₁.SameCycle u₀ b→ ¬ z₁.SameCycle a b →
       ¬ z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
     (∀ w:Fin d₁,¬ z₁.SameCycle u₀ w→ oL z (finSumFinEquiv (Sum.inl w))=oL z₁ w) ∧
     (∀ w:Fin d₁,z₁.SameCycle u₀ w→ oL z (finSumFinEquiv (Sum.inl w))=v₀ + v_t) ∧
     (∀ w:Fin d₁,¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=oL x₁ (y₁ w) ∧
       ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ w:Fin d₁,x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=f₂ + (B_t.card+C_t.card) ∧
       x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ a b:Fin d₁,x₁.SameCycle (y₁ a) (y₁ b) →
       x.SameCycle (y (finSumFinEquiv (Sum.inl a))) (y (finSumFinEquiv (Sum.inl b)))) ∧
     (∀ w:Fin d₁,oL y (finSumFinEquiv (Sum.inl w))=oL y₁ w) ∧
     (∀ a b:Fin d₁,y₁.SameCycle a b →
       y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))):=by
 rcases ht with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,_,hzf₂⟩
 have hv_mem:v_t ∈ fullCycleType z₂ := by rw [hfz₂];exact mem_cons_self _ _
 rcases _d hv_mem with ⟨w₂0,hw₂0⟩;rcases hzf₂ w₂0 with ⟨u₂,hzsc₂,hxsc₂⟩
 have hzu₂ : oL z₂ u₂ = v_t:=by rw [← _b hzsc₂,hw₂0]
 have hfT_eq:B_t.card+(v_t::ₘC_t).card - 1=B_t.card+C_t.card:=by simp
 have hxyu₂ : oL x₂ (y₂ u₂)=B_t.card+C_t.card:=by rw [← _b hxsc₂,hgoL₂,hfT_eq]
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have hxyz₂':x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1:=by
   have h1:y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_p hxyz₁'];rw [_p hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have htr₂':Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
   rw [_p hxyz₂'];rw [_p hxyz₂] at htr₂
   have hle:Subgroup.closure ({y₂,z₂}:Set (Perm (Fin d₂))) ≤
       Subgroup.closure ({z₂⁻¹,y₂⁻¹}:Set (Perm (Fin d₂))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₂];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₂]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₂ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₀);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (z₁⁻¹ u₀));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (z₂⁻¹ u₂));let X':=_a x₁⁻¹ x₂⁻¹ * swap j₁ j₂;let Z':=_a z₁⁻¹ z₂⁻¹ * swap i₁ i₂;let Y':=_a y₁⁻¹ y₂⁻¹;have halg':X' * Z' * Y'=1:=_aR hxyz₁' hxyz₂' u₀ u₂;have htr':Transitive X' Z' Y':=_aD hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂;let x:=X'⁻¹;let y:=Y'⁻¹;let z:=Z'⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Z' * Y'=X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
   have h2:Y'⁻¹ * Z'⁻¹ = X':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_p hxyz];rw [_p halg'] at htr'
   have hle:Subgroup.closure ({Z',Y'}:Set (Perm (Fin (d₁ + d₂)))) ≤
       Subgroup.closure ({y,z}:Set (Perm (Fin (d₁ + d₂)))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqz | hq'
     · rw [hqz,← inv_inv Z'];exact Subgroup.inv_mem _ (subset_closure (by simp [z]))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv Y']
       exact Subgroup.inv_mem _ (subset_closure (by simp [y]))
   intro a b;rcases htr' a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hsc_x_z1:x₁.SameCycle (z₁⁻¹ u₀) (y₁ u₀):=by
   have h1:x₁ (y₁ u₀)=z₁⁻¹ u₀ := by
     have ha:(x₁ * y₁ * z₁) (z₁⁻¹ u₀)=z₁⁻¹ u₀ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;rw [← Perm.mul_apply z₁ z₁⁻¹,mul_inv_cancel,Perm.one_apply] at ha;exact ha
   exact ⟨-1,by rw [zpow_neg_one,Perm.inv_eq_iff_eq];exact h1.symm⟩
 have hsc_x_z2:x₂.SameCycle (z₂⁻¹ u₂) (y₂ u₂):=by
   have h1:x₂ (y₂ u₂)=z₂⁻¹ u₂ := by
     have ha:(x₂ * y₂ * z₂) (z₂⁻¹ u₂)=z₂⁻¹ u₂ := by rw [hxyz₂];rfl
     simp only [Perm.mul_apply] at ha;rw [← Perm.mul_apply z₂ z₂⁻¹,mul_inv_cancel,Perm.one_apply] at ha;exact ha
   exact ⟨-1,by rw [zpow_neg_one,Perm.inv_eq_iff_eq];exact h1.symm⟩
 have hnot_x : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₁ j₂ :=
   _o x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
 have hnot_z : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
   _o z₁⁻¹ z₂⁻¹ u₀ u₂
 have hfx:fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
     Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1:=by
   have h:=_E (_a x₁⁻¹ x₂⁻¹) hnot_x
   rw [_H,_I,_T,_v,_v,
     _ab,_ab,hfx₁,hfx₂,hfT_eq,_b hsc_x_z1,hxyu₀,
     _b hsc_x_z2,hxyu₂] at h
   rw [← _v X'] at h
   have h2:fullCycleType x+({f₂}+{B_t.card+C_t.card}) =
       (f₁ ::ₘ (f₂ + (B_t.card+C_t.card))::ₘMultiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1) +
       ({f₂}+{B_t.card+C_t.card}):=by
     calc fullCycleType x+({f₂}+{B_t.card+C_t.card})
         = fullCycleType x+{f₂,B_t.card+C_t.card}:=rfl
       _=(f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1) +
           ((B_t.card+C_t.card)::ₘMultiset.replicate (d₂ - (B_t.card+C_t.card)) 1) +
           {f₂ + (B_t.card+C_t.card)}:=h
       _=(f₁ ::ₘ (f₂ + (B_t.card+C_t.card))::ₘMultiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1) +
           ({f₂}+{B_t.card+C_t.card}):=by
           rw [replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hy_eq:y=_a y₁ y₂ := by simp [y,Y',_ag]
 have hfy:fullCycleType y=B₁ + B_t:=by rw [hy_eq,_H,hfy₁,hfy₂]
 have hfz:fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t):=by
   have h:=_E (_a z₁⁻¹ z₂⁻¹) hnot_z
   rw [_H,_I,_T,_v,_v,
     _ab,_ab,hfz₁,hfz₂,hzu₀,hzu₂] at h
   rw [← _v Z'] at h
   have h2:fullCycleType z+({v₀}+{v_t})=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by
     calc fullCycleType z+({v₀}+{v_t})
         = fullCycleType z+{v₀,v_t}:=rfl
       _=(v₀ ::ₘ C₁_rem)+(v_t::ₘC_t)+{v₀ + v_t}:=h
       _=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hsc_inv_iff : ∀ {n : ℕ} (p:Perm (Fin n)) (a b:Fin n),p⁻¹.SameCycle a b↔p.SameCycle a b :=
   fun p a b => ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩,fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩⟩
 have hps_sc_inl : ∀ {n m : ℕ} (p:Perm (Fin n)) (q:Perm (Fin m)) (a b:Fin n),
     (_a p q).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))↔p.SameCycle a b:=by
   intro n m p q a b;constructor
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_a p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_Q,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ag,_Q,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow] at hk;exact Sum.inl.inj (finSumFinEquiv.injective hk)
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_a p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_Q,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ag,_Q,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow,hk]
 have hy_inl : ∀ w:Fin d₁,y (finSumFinEquiv (Sum.inl w))=finSumFinEquiv (Sum.inl (y₁ w)):=fun w => by
   rw [hy_eq,_Q]
 refine ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro a b hab;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:z₁.SameCycle u₀ a
   · have h1:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
       (_m (_a z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
     have h2:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
       (_m (_a z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
       ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
     have ha2 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
       _o z₁⁻¹ z₂⁻¹ a u₂ h.symm
     exact (_U (_a z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro a b ha hb hab hsc;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff] at hsc
   have ha1 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
     ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have ha2 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
     _o z₁⁻¹ z₂⁻¹ a u₂ h.symm
   exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
     ((_U (_a z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
 · intro w hw
   have hw1 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)):=fun h =>
     hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have hw2 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)):=fun h =>
     _o z₁⁻¹ z₂⁻¹ w u₂ h.symm
   rw [show z=Z'⁻¹ from rfl,_ab,_aq (_a z₁⁻¹ z₂⁻¹) hw1 hw2,
     _I,_ab]
 · intro w hw
   have hsc:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
     (_m (_a z₁⁻¹ z₂⁻¹) hnot_z _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
   rw [show z=Z'⁻¹ from rfl,_ab,← _b hsc,
     _Y (_a z₁⁻¹ z₂⁻¹) hnot_z,_I,_T,
     _ab,_ab,hzu₀,hzu₂]
 · intro w hw
   have hw1 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
   have hw2 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     _o x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_ab,_aq (_a x₁⁻¹ x₂⁻¹) hw1 hw2,
       _I,_ab]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];intro hsc
     have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
       (_m (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
     have hjw:=(_m (_a x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc);rcases hjw with h1 | h2
     · exact hw1 h1
     · exact hw2 h2
 · intro w hw
   have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
     (_m (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
   have hjw:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
     (_m (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_ab,← _b hjw,
       _Y (_a x₁⁻¹ x₂⁻¹) hnot_x,_I,_T,
       _ab,_ab,_b hsc_x_z1,hxyu₀,_b hsc_x_z2,hxyu₂]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];exact hj1.symm.trans hjw
 · intro a b hab;rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:x₁.SameCycle (y₁ u₀) (y₁ a)
   · have h1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
       (_m (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
     have h2:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
       (_m (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
     have ha2 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       _o x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
     exact (_U (_a x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro w;rw [hy_eq,_I]
 · intro a b hab;rw [hy_eq];exact (hps_sc_inl y₁ y₂ a b).mpr hab

private lemma _Z (r m : ℕ) (hr:1≤ r) (hm:1≤ m) :
   _h (r * m) (Multiset.replicate r m) {r * m}:=by
 apply _k (r+1)
 · simp
 · exact card_pos.mp (by simp;omega)
 · exact singleton_ne_zero _
 · intro x hx;rw [mem_replicate] at hx;omega
 · intro y hy;rw [mem_singleton.mp hy];exact Nat.mul_pos hr hm
 · simp [sum_replicate,smul_eq_mul]
 · simp
 · set g:=(Multiset.replicate r m+{r * m}).gcd
   have hgm:g ∣ m:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
   have hgle:g≤ m:=_bk hm hgm;have hmul:g * r≤ m * r:=Nat.mul_le_mul_right r hgle;simp only [card_replicate,card_singleton,Nat.add_sub_cancel];have:m * r=r * m:=mul_comm m r;omega

private lemma _aF {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aj p;omega

private lemma _bl {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
   {B₁ C₁_rem B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = B₁)
   (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
   (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_h d₂ B_t (v_t::ₘC_t)) :
   ∃ (x y z:Perm (Fin (d₁ + d₂))),
     fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
       Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1 ∧
     fullCycleType y=B₁ + B_t ∧
     fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t) ∧
     x * y * z=1∧Transitive x y z ∧
     (∀ w₀ : Fin d₁,¬ z₁.SameCycle u₀ w₀ → ¬ x₁.SameCycle (y₁ u₀) (y₁ w₀) →
       oL z (finSumFinEquiv (Sum.inl w₀))=oL z₁ w₀ ∧
       oL x (y (finSumFinEquiv (Sum.inl w₀)))=oL x₁ (y₁ w₀)):=by
 rcases _j x₁ y₁ z₁ u₀ hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hzu₀ hxyu₀ ht with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_,_,hzo,_,hxo,_,_,_,_⟩
 exact ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,fun w₀ hz hx => ⟨hzo w₀ hz,(hxo w₀ hx).1⟩⟩

private lemma _bD {d p q s v : ℕ} {Bno1 B_leaves B_rem Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hd:p+q+s=d)
   (hB_sp:B_leaves+B_rem=Bno1)
   (hBl_card:B_leaves.card=p - 1) (_hBr_ne:B_rem≠ 0)
   (hBC:Bno1.card+1+(Cp0.card+1)=p+q)
   (hB_ge2 : ∀ x ∈ Bno1,2≤ x) (hC_ge2 : ∀ y ∈ Cp0,2≤ y)
   (hB_sum:1+Bno1.sum=d) (hC_sum:v+Cp0.sum=d)
   (hv_ge:B_leaves.sum+2≤ v) (hd_ge:B_leaves.sum+q+1≤ d)
   (hbx3 : ∃ bx ∈ B_rem,3≤ bx∨3≤ v - B_leaves.sum) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘBno1 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hbx3 with ⟨bx,hbx_mem,hbx_cond⟩
 have hBs:B_leaves.sum+B_rem.sum=Bno1.sum:=by
   have:=congrArg Multiset.sum hB_sp;rwa [sum_add] at this
 have hBc:B_leaves.card+B_rem.card=Bno1.card:=by
   have:=congrArg Multiset.card hB_sp;rwa [card_add] at this
 have hbx_ge2:2≤ bx:=hB_ge2 bx (hB_sp ▸ mem_add.mpr (Or.inr hbx_mem));have hBre_card:(B_rem.erase bx).card+1=B_rem.card:=card_erase_add_one hbx_mem
 have hBre_sum:(B_rem.erase bx).sum+bx=B_rem.sum:=by
   have:=Multiset.sum_erase hbx_mem;omega
 set S:=B_leaves.sum
 have hE1:_i (d - S - 1)
     ((bx - 1)::ₘ1::ₘB_rem.erase bx) ((v - S - 1)::ₘCp0) (bx - 1) (v - S - 1):=by
   apply _as
   · simp only [card_cons];clear * - hBC hBc hBl_card hBre_card hp3 hpq;omega
   · clear * - hbx_ge2;omega
   · clear * - hv_ge;omega
   · clear * - hbx_ge2 hv_ge hbx_cond;omega
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · omega
     · have:=hB_ge2 x (hB_sp ▸ mem_add.mpr (Or.inr (mem_of_mem_erase hx')));omega
   · intro y hy;have:=hC_ge2 y hy;omega
   · simp only [sum_cons];clear * - hB_sum hBs hBre_sum hbx_ge2 hd_ge;omega
   · clear * - hC_sum hv_ge hd_ge;omega
   · simp only [card_cons];clear * - hBC hBc hBl_card hBre_card hd_ge hp3;omega
   · exact Or.inl (mem_cons_self _ _)
 rcases _bE hE1 with ⟨x₁,y₁,z₁,u₀,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hzu₀,hxu₀⟩
 have hcard_q:(1::ₘB_rem.erase bx).card+Cp0.card+1=q:=by
   simp only [card_cons];clear * - hBC hBc hBl_card hBre_card hp3;omega
 rw [hcard_q] at hfx₁
 have hBl_ne:B_leaves≠ 0:=card_pos.mp (by clear * - hBl_card hp3;omega)
 have hS_ge:2 * (p - 1)≤ S:=by
   have h2:B_leaves.card * 2≤ S:=_g (s:=B_leaves) (m:=2)
     (fun x hx => hB_ge2 x (hB_sp ▸ mem_add.mpr (Or.inl hx)))
   clear * - h2 hBl_card;omega
 have hS_pos:1≤ S:=by clear * - hS_ge hp3;omega
 have hT_star:_h S B_leaves {S}:=by
   apply _k p
   · simp only [hBl_card,card_singleton];clear * - hp3;omega
   · exact hBl_ne
   · exact singleton_ne_zero _
   · intro x hx;have:=hB_ge2 x (hB_sp ▸ mem_add.mpr (Or.inl hx));omega
   · intro y hy;rw [mem_singleton.mp hy];exact hS_pos
   · rfl
   · simp
   · set g:=(B_leaves+{S}).gcd
     have hge_g : ∀ x ∈ B_leaves,g≤ x:=fun x hx =>
       _bk (by have:=hB_ge2 x (hB_sp ▸ mem_add.mpr (Or.inl hx));omega)
         (gcd_dvd (mem_add.mpr (Or.inl hx)))
     have hmul:B_leaves.card * g≤ S:=_g (s:=B_leaves) (m:=g) hge_g;rw [hBl_card] at hmul;simp only [hBl_card,card_singleton]
     have hsub:p - 1+1 - 1=p - 1:=by omega
     rw [hsub];have:g * (p - 1)=(p - 1) * g:=mul_comm _ _;clear * - hmul this hp3;omega
 rcases _bl x₁ y₁ z₁ u₀ hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hzu₀ hxu₀ hT_star with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_⟩
 apply _a2 (by clear * - hd_ge hp3 hpq;omega:(d - S - 1+1)+S=d)
 refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,cons_swap]
   have hcp:1+(B_leaves.card+(0:Multiset ℕ).card)=p:=by
     simp only [hBl_card,card_zero];clear * - hp3;omega
   rw [hcp]
   have hs_eq:(d - S - 1 - q)+(S - (B_leaves.card+(0:Multiset ℕ).card))=s:=by
     simp only [hBl_card,card_zero];clear * - hd hd_ge hS_ge hp3 hpq;omega
   rw [hs_eq]
 · rw [hfy,← hB_sp,show bx - 1+1=bx by clear * - hbx_ge2;omega]
   have hce:=cons_erase hbx_mem
   calc (bx::ₘ1::ₘB_rem.erase bx)+B_leaves
       = 1::ₘ(B_leaves+(bx::ₘB_rem.erase bx)):=by simp only [← singleton_add];abel
     _=1::ₘ(B_leaves+B_rem):=by rw [hce]
 · rw [hfz,show v - S - 1+1+S=v by clear * - hv_ge;omega,add_zero]

private lemma _aw {d w v r1 r2 : ℕ} {br cr:Multiset ℕ}
   (_hne:w≠ v)
   (hr1:r1 ∈ br+cr) (hr2:r2 ∈ br+cr)
   (hge2 : ∀ x ∈ br+cr,2≤ x)
   (hbsum:w+br.sum=d) (hcsum:v+cr.sum=d)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ br+cr) :
   ((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd * (br.card+cr.card)≤ d - min w v:=by
 set g:=((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd
 by_cases hg1:g≤ 1
 · have hsum2:=_g (s:=br+cr) (m:=2) hge2;rw [card_add,sum_add] at hsum2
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
   have hsum_2g:=_g (s:=br+cr) (m:=2 * g) hge_2g;rw [card_add,sum_add] at hsum_2g
   have hmul_eq:(br.card+cr.card) * (2 * g)=2 * (g * (br.card+cr.card)):=by ring
   have hmin_le:2 * min w v≤ w+v:=by omega
   clear * - hsum_2g hmul_eq hbsum hcsum hmin_le;omega

private lemma _bn (n c r1 : ℕ) (hr1:r1≤ n * c) :
   ∃ L:List (ℕ × ℕ),L.length=n ∧
     (∀ p ∈ L,p.1+p.2=c) ∧
     (L.map Prod.fst).sum=r1 ∧
     (L.map Prod.snd).sum=n * c - r1:=by
 induction n generalizing r1 with
 | zero => exact ⟨[],rfl,by simp,by simp at hr1 ⊢;omega,by simp⟩
 | succ n ih =>
   let a:=min r1 c;have ha_le:a≤ c:=min_le_right _ _
   have hrem:r1 - a≤ n * c:=by
     have hmul:(n+1) * c=n * c+c:=by ring
     dsimp [a];omega
   rcases ih (r1 - a) hrem with ⟨L,hlen,hall,hs1,hs2⟩
   refine ⟨(a,c - a) :: L,by simp [hlen],?_,?_,?_⟩
   · intro p hp;rcases List.mem_cons.mp hp with rfl | hp'
     · dsimp only;omega
     · exact hall p hp'
   · simp only [List.map_cons,List.sum_cons,hs1];dsimp [a];omega
   · simp only [List.map_cons,List.sum_cons,hs2]
     have hmul:(n+1) * c=n * c+c:=by ring
     dsimp [a];omega

private lemma _a9 {dL dR t : ℕ} {brL crL brR crR:Multiset ℕ}
   (ht1:1≤ t) (hdL:1≤ dL)
   (hL:_h dL brL (t::ₘcrL))
   (hR:_h dR (t::ₘbrR) crR) :
   _i (dL+1+dR) ((t+1)::ₘ(brL+brR)) ((t+1)::ₘ(crL+crR)) (t+1) (t+1):=by
 have hfL_le:brL.card+(t::ₘcrL).card≤ dL+1:=by
   rcases hL with ⟨x,_,_,_,_,_,_,hfx,_,_,_,_⟩;have hsum:=_aF x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hsum
   have hne:1≤ brL.card+(t::ₘcrL).card:=by simp only [card_cons];omega
   omega
 have hE1:_i (dL+1) (1::ₘbrL) ((t+1)::ₘcrL) 1 (t+1) :=
   _ar (by omega) (by omega) (by simp only [card_cons] at hfL_le ⊢;omega)
     (by simpa using hL)
 rcases hE1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases hR with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hf1_eq:(1::ₘbrL).card+((t+1)::ₘcrL).card - 1=brL.card+crL.card+1:=by simp;omega
 have hf2_eq:(t::ₘbrR).card+crR.card - 1=brR.card+crR.card:=by simp
 rw [hf1_eq] at hfx₁

 have hxyu₁ : oL x₁ (y₁ u₁)=brL.card+crL.card+1:=by
   have hy1_fix:y₁ u₁ = u₁ := (_C y₁ u₁).mp hyu₁
   have hz1_ne:z₁ u₁ ≠ u₁ := fun h => by
     have:=(_C z₁ u₁).mpr h;omega
   have hx1_ne:x₁ (y₁ u₁)≠ y₁ u₁ := by
     intro h;rw [hy1_fix] at h
     have ha:(x₁ * y₁ * z₁) u₁ = u₁ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;have h2:y₁ (z₁ u₁)=u₁ := x₁.injective (ha.trans h.symm);exact hz1_ne (y₁.injective (h2.trans hy1_fix.symm))
   have hne1:oL x₁ (y₁ u₁)≠ 1:=fun h => hx1_ne ((_C x₁ (y₁ u₁)).mp h);have hmem:oL x₁ (y₁ u₁) ∈ fullCycleType x₁ := _aZ x₁ (y₁ u₁);rw [hfx₁,mem_cons] at hmem;rcases hmem with h | h
   · exact h
   · rw [mem_replicate] at h;exact absurd h.2 hne1
 have ht_mem:t ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _d ht_mem with ⟨w₂0,hw₂0⟩;rcases hyf₂ w₂0 with ⟨u₂,hysc₂,hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = t:=by rw [← _b hysc₂,hw₂0]
 have hxyu₂ : oL x₂ (y₂ u₂)=brR.card+crR.card:=by rw [← _b hxsc₂,hgoL₂,hf2_eq]
 let i₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr (y₂ u₂));let X:=_a x₁ x₂ * swap j₁ j₂;let Y:=_a y₁ y₂ * swap i₁ i₂;let Z:=_a z₁ z₂;have hXYZ:X * Y * Z=1:=_aR hxyz₁ hxyz₂ u₁ u₂;have htr:Transitive X Y Z:=_aD hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnot_x : ¬ (_a x₁ x₂).SameCycle j₁ j₂ := _o x₁ x₂ (y₁ u₁) (y₂ u₂);have hnot_y : ¬ (_a y₁ y₂).SameCycle i₁ i₂ := _o y₁ y₂ u₁ u₂
 have hfx:fullCycleType X=(((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1) ::ₘ
     Multiset.replicate ((dL+1+dR) - (((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1)) 1:=by
   have h:=_E (_a x₁ x₂) hnot_x;rw [_H,_I,_T,hfx₁,hfx₂,hf2_eq,hxyu₁,hxyu₂] at h
   have hcard_tot:((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1 =
       (brL.card+crL.card+1)+(brR.card+crR.card):=by
     simp only [card_cons,card_add];omega
   have hrep_tot:(dL+1 - (brL.card+crL.card+1))+(dR - (brR.card+crR.card)) =
       (dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card)):=by
     have h1:brL.card+crL.card+1≤ dL+1:=by
       have hs:=_aF x₁;rw [hfx₁,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     have h2:brR.card+crR.card≤ dR:=by
       have hs:=_aF x₂;rw [hfx₂,hf2_eq,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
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
   have h:=_E (_a y₁ y₂) hnot_y;rw [_H,_I,_T,hfy₁,hfy₂,hyu₁,hyu₂] at h
   have h2:fullCycleType Y+({1}+{t})=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
     calc fullCycleType Y+({1}+{t})=fullCycleType Y+{1,t}:=rfl
       _=(1::ₘbrL)+(t::ₘbrR)+{1+t}:=h
       _=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
           rw [show 1+t=t+1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz:fullCycleType Z=(t+1)::ₘ(crL+crR):=by
   rw [show Z=_a z₁ z₂ from rfl,_H,hfz₁,hfz₂];simp only [← singleton_add];abel
 have hYu:oL Y i₁ = t+1:=by
   rw [show Y=_a y₁ y₂ * swap i₁ i₂ from rfl,_Y (_a y₁ y₂) hnot_y,
     _I,_T,hyu₁,hyu₂];omega
 have hZu:oL Z i₁ = t+1:=by
   rw [show Z=_a z₁ z₂ from rfl,_I,hzu₁]
 exact ⟨X,Y,Z,i₁,hXYZ,htr,hfx,hfy,hfz,hYu,hZu⟩

private lemma _bg (t : ℕ) (ht:1≤ t):_h t {t} {t}:=by
 apply _k 2
 · simp
 · exact singleton_ne_zero _
 · exact singleton_ne_zero _
 · intro x hx;rw [mem_singleton.mp hx];omega
 · intro y hy;rw [mem_singleton.mp hy];omega
 · simp
 · simp
 · simp only [card_singleton];have:({t}+{t}:Multiset ℕ).gcd≤ t :=
     _bk ht (gcd_dvd (by simp))
   omega

private lemma _b2 {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ cr)
   (hmt:_h d br cr) :
   _i (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1):=by
 have hce:t::ₘcr.erase t=cr:=cons_erase ht_mem;rw [← hce] at hmt;have h:=_a9 ht1 hd1 hmt (_bg t ht1)
 have hcast:d+1+t=d+t+1:=by omega
 have h1:=_af hcast h;rw [add_zero] at h1
 have hcr:cr.erase t+{t}=cr:=by rw [add_comm,singleton_add,hce]
 rwa [hcr] at h1

private lemma _b9 {d r1 r2 : ℕ} {br cr:Multiset ℕ}
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hr1:r1 ∈ br+cr) (hr2:r2 ∈ br+cr)
   (hge2 : ∀ x ∈ br+cr,2≤ x)
   (hbsum:br.sum=d) (hcsum:cr.sum=d)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ br+cr) :
   _h d br cr:=by
 apply _k (br.card+cr.card)
 · rfl
 · exact hbr_ne
 · exact hcr_ne
 · intro x hx;have:=hge2 x (mem_add.mpr (Or.inl hx));omega
 · intro y hy;have:=hge2 y (mem_add.mpr (Or.inr hy));omega
 · exact hbsum
 · exact hcsum
 · set g:=(br+cr).gcd
   by_cases hg1:g≤ 1
   · have hsum2:=_g (s:=br+cr) (m:=2) hge2;rw [card_add,sum_add,hbsum,hcsum] at hsum2;have hsub:br.card+cr.card - 1≤ br.card+cr.card:=Nat.sub_le _ _
     have hle1:g * (br.card+cr.card - 1)≤ br.card+cr.card - 1:=by nlinarith only [hg1]
     omega
   · have hg2:2≤ g:=by omega
     have hnot:g ∉ br+cr:=hnodiv g hg2 (gcd_dvd hr1) (gcd_dvd hr2)
     have h2g : ∀ x ∈ br+cr,2 * g≤ x:=fun x hx => by
       rcases gcd_dvd hx with ⟨k,rfl⟩;have hx2:=hge2 _ hx
       have hk0:k≠ 0:=by intro hk;subst hk;omega
       have hk1:k≠ 1:=by intro hk;subst hk;rw [mul_one] at hx;exact hnot hx
       have hk2:2≤ k:=by omega
       nlinarith only [hk2,hg2]
     have hsum2g:=_g (s:=br+cr) (m:=2 * g) h2g;rw [card_add,sum_add,hbsum,hcsum] at hsum2g
     have hmul:(br.card+cr.card) * (2 * g)=2 * (g * (br.card+cr.card)):=by ring
     have hsub:g * (br.card+cr.card - 1)≤ g * (br.card+cr.card) :=
       Nat.mul_le_mul_left g (Nat.sub_le _ _)
     omega

private lemma _aX {b0 A r1 r2 t_max y : ℕ} {C2:Multiset ℕ}
   (hb0_2:2≤ b0) (hA2:2≤ A)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ z ∈ C2,2≤ z)
   (hsum:C2.sum=A * b0)
   (hr1:r1 ∈ Multiset.replicate A b0+C2) (hr2:r2 ∈ Multiset.replicate A b0+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ Multiset.replicate A b0+C2)
   (hgt_all : ∀ c ∈ C2,t_max < c)
   (hy_mem:y ∈ C2) (hy_mod:y % b0≠ 0) (ht_le:b0 - y % b0≤ t_max) :
   _i (A * b0+(b0 - y % b0)+1)
     (((b0 - y % b0)+1)::ₘMultiset.replicate A b0)
     (((b0 - y % b0)+1)::ₘC2) ((b0 - y % b0)+1) ((b0 - y % b0)+1):=by
 set r:=y % b0;set t:=b0 - r
 have hr_lt:r < b0:=Nat.mod_lt y (by omega)
 have ht1:1≤ t:=by omega
 have hyt_dvd:b0 ∣ (y+t):=by
   have h1:y=b0 * (y / b0)+r:=(Nat.div_add_mod y b0).symm;refine ⟨y / b0+1,?_⟩
   conv_lhs => rw [h1]
   rw [mul_add,mul_one];dsimp [t];omega
 set x:=(y+t) / b0;have hxb0:x * b0=y+t:=Nat.div_mul_cancel hyt_dvd
 have hx1:1≤ x:=by
   have hle:b0≤ y+t:=by have:=Nat.mod_le y b0;omega
   exact Nat.div_pos hle (by omega)
 have hCrem_ne:C2.erase y≠ 0:=card_pos.mp (by
   have:=card_erase_add_one hy_mem;omega)
 have hCrem_sum:(C2.erase y).sum+y=A * b0:=by
   have:=Multiset.sum_erase hy_mem;omega
 have hCrem_gt:t < (C2.erase y).sum:=by
   rcases exists_mem_of_ne_zero hCrem_ne with ⟨y',hy'⟩;have hy'_gt:t_max < y':=hgt_all y' (mem_of_mem_erase hy');have hy'_le:y'≤ (C2.erase y).sum:=le_sum_of_mem hy';omega
 have hx_lt_A:x < A:=by
   have:x * b0 < A * b0:=by omega
   exact Nat.lt_of_mul_lt_mul_right this
 have hL:_h (x * b0) (Multiset.replicate x b0) (t::ₘ{y}):=by
   apply _k (x+2)
   · simp
   · exact card_pos.mp (by simp;omega)
   · exact cons_ne_zero
   · intro a ha;rw [mem_replicate] at ha;omega
   · intro a ha;rcases mem_cons.mp ha with rfl | ha'
     · omega
     · rw [mem_singleton.mp ha'];have:=hC2_bd y hy_mem;omega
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
     have hcard_L:(Multiset.replicate x b0).card+(t::ₘ{y}).card - 1=x+1:=by simp
     rw [hcard_L];nlinarith only [h2gL,hx1]
 have hR:_h ((A - x) * b0+t) (t::ₘMultiset.replicate (A - x) b0) (C2.erase y):=by
   apply _k ((A - x)+1+(C2.erase y).card)
   · simp only [card_cons,card_replicate]
   · exact cons_ne_zero
   · exact hCrem_ne
   · intro a ha;rcases mem_cons.mp ha with rfl | ha'
     · omega
     · rw [mem_replicate] at ha';omega
   · intro a ha;have:=hC2_bd a (mem_of_mem_erase ha);omega
   · simp only [sum_cons,sum_replicate,smul_eq_mul];omega
   · have h1:x * b0+(A - x) * b0=A * b0:=by
       rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
     omega
   · set gR:=((t::ₘMultiset.replicate (A - x) b0)+C2.erase y).gcd
     have hcard_R:(t::ₘMultiset.replicate (A - x) b0).card+(C2.erase y).card - 1 =
         (A - x)+(C2.erase y).card:=by simp only [card_cons,card_replicate];omega
     rw [hcard_R]
     by_cases hg1:gR≤ 1
     · have h2c:=_g (s:=C2.erase y) (m:=2)
         (fun a ha => hC2_bd a (mem_of_mem_erase ha))
       have hsum_R:(C2.erase y).sum=(A - x) * b0+t:=by
         have h1:x * b0+(A - x) * b0=A * b0:=by
           rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
         omega
       nlinarith only [hg1,h2c,hsum_R,hb0_2,ht1]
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
         have hga:=hgdvd_all a (mem_add.mpr (Or.inr (mem_of_mem_erase ha)));rcases hga with ⟨q,hq⟩;have ha2:=hC2_bd a (mem_of_mem_erase ha)
         have hq0:q≠ 0:=by intro h;subst h;omega
         have hq1:q≠ 1:=by
           intro h;subst h;rw [mul_one] at hq;exact hnot_mem (mem_add.mpr (Or.inr (hq ▸ mem_of_mem_erase ha)))
         have hq2:2≤ q:=by omega
         nlinarith only [hq,hq2]
       have hsum_cr:=_g h2g_cr
       have hsum_R:(C2.erase y).sum=(A - x) * b0+t:=by
         have h1:x * b0+(A - x) * b0=A * b0:=by
           rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
         omega
       have hmul_b:(A - x) * (2 * gR)≤ (A - x) * b0:=Nat.mul_le_mul_left _ h2g_b0;nlinarith only [hsum_cr,hsum_R,hmul_b,ht1]
 have hsp:=_a9 ht1 (by nlinarith only [hx1,hb0_2]) hL hR
 have hdim:x * b0+1+((A - x) * b0+t)=A * b0+t+1:=by
   have h1:x * b0+(A - x) * b0=A * b0:=by
     rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
   omega
 have hsp':=_af hdim hsp
 have hrep_B:Multiset.replicate x b0+Multiset.replicate (A - x) b0=Multiset.replicate A b0:=by
   rw [← replicate_add,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
 have hce_C:{y}+C2.erase y=C2:=by rw [singleton_add,cons_erase hy_mem]
 rw [hrep_B,hce_C] at hsp';exact hsp'

private lemma _aY {b0 A t_max y0 : ℕ} {C2:Multiset ℕ}
   (hb0_ge3:3≤ b0) (ht_le_tmax:b0 - 2≤ t_max)
   (hC2_bd : ∀ z ∈ C2,2≤ z) (hsum:C2.sum=A * b0)
   (hgt_all : ∀ c ∈ C2,t_max < c)
   (hall_mod1 : ∀ y ∈ C2,y % b0=0∨y % b0=1)
   (hy0_mem:y0 ∈ C2) (hy0_mod1:y0 % b0=1) :
   _i (A * b0+(b0 - 2)+1)
     (((b0 - 2)+1)::ₘMultiset.replicate A b0)
     (((b0 - 2)+1)::ₘC2) ((b0 - 2)+1) ((b0 - 2)+1):=by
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
         · rw [sum_cons,Nat.add_mod,ha1,hs,
             Multiset.filter_cons_of_pos (p:=fun y => y % b0=1) s ha1,card_cons]
           conv_rhs => rw [Nat.add_mod,Nat.mod_eq_of_lt (by clear * - hb0_ge3;omega:1 < b0),add_comm]
     exact this C2 hall_mod1
   rw [hsum,Nat.mul_mod_left] at hsum_mod;have hdvd:b0 ∣ ones.card:=Nat.dvd_of_mod_eq_zero hsum_mod.symm
   have hpos:0 < ones.card:=card_pos.mpr (_X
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
   refine ⟨y1 / b0+y2 / b0+1,?_⟩
   conv_lhs => rw [h1,h2]
   rw [mul_add,mul_add,mul_one];dsimp [t];omega
 set x:=(y1+y2+t) / b0;have hxb0:x * b0=y1+y2+t:=Nat.div_mul_cancel hyt_dvd
 have hx1:1≤ x:=Nat.div_pos (by have:=hC2_bd y1 hy1_mem;omega) (by omega)
 have hCrem_sum:C2_rem.sum+y1+y2=A * b0:=by
   have:=congrArg Multiset.sum hC2_eq;simp only [sum_cons] at this;omega
 have hy3_gt:t < C2_rem.sum:=by
   have hy3_in:y3 ∈ C2:=hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _));have h1:=hgt_all y3 hy3_in;have h2:y3≤ C2_rem.sum:=le_sum_of_mem (mem_cons_self _ _);omega
 have hx_lt_A:x < A:=Nat.lt_of_mul_lt_mul_right (by omega:x * b0 < A * b0)
 have hL:_h (x * b0) (Multiset.replicate x b0) (t::ₘy1::ₘ{y2}):=by
   apply _k (x+3)
   · simp
   · exact card_pos.mp (by simp;omega)
   · exact cons_ne_zero
   · intro a ha;rw [mem_replicate] at ha;omega
   · intro a ha;rcases mem_cons.mp ha with rfl | ha1
     · omega
     · rcases mem_cons.mp ha1 with ha_eq | ha2
       · rw [ha_eq];have:=hC2_bd y1 hy1_mem;omega
       · rw [mem_singleton.mp ha2];have:=hC2_bd y2 (hC2_eq ▸ mem_cons_of_mem (mem_cons_self _ _));omega
   · simp [sum_replicate,smul_eq_mul]
   · simp only [sum_cons,sum_singleton];omega
   · set gL:=(Multiset.replicate x b0+(t::ₘy1::ₘ{y2})).gcd
     have hgb0:gL ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
     have hgy1:gL ∣ y1:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))
     have hgL1:gL=1:=by
       have h1:gL ∣ (y1 % b0):=(Nat.dvd_mod_iff hgb0).mpr hgy1;rw [hy1_m] at h1;exact Nat.eq_one_of_dvd_one h1
     have hcard_L:(Multiset.replicate x b0).card+(t::ₘy1::ₘ{y2}).card - 1=x+2:=by simp
     rw [hgL1,one_mul,hcard_L];nlinarith only [hb0_ge3,hx1]
 have hR:_h ((A - x) * b0+t) (t::ₘMultiset.replicate (A - x) b0) C2_rem:=by
   apply _k ((A - x)+1+C2_rem.card)
   · simp only [card_cons,card_replicate]
   · exact cons_ne_zero
   · exact cons_ne_zero
   · intro a ha;rcases mem_cons.mp ha with rfl | ha'
     · omega
     · rw [mem_replicate] at ha';omega
   · intro a ha;have:=hC2_bd a (hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem ha));omega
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
     have hcard_R:(t::ₘMultiset.replicate (A - x) b0).card+C2_rem.card - 1=(A - x)+C2_rem.card:=by
       simp only [card_cons,card_replicate];omega
     rw [hgR1,one_mul,hcard_R]
     have h2c:=_g (s:=C2_rem) (m:=2)
       (fun a ha => hC2_bd a (hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem ha)))
     have hsum_R:C2_rem.sum=(A - x) * b0+t:=by
       have h1:x * b0+(A - x) * b0=A * b0:=by
         rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
       omega
     nlinarith only [h2c,hsum_R,hb0_ge3,ht1]
 have hsp:=_a9 ht1 (by nlinarith only [hx1,hb0_ge3]) hL hR
 have hdim:x * b0+1+((A - x) * b0+t)=A * b0+t+1:=by
   have h1:x * b0+(A - x) * b0=A * b0:=by
     rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
   omega
 have hsp':=_af hdim hsp
 have hrep_B:Multiset.replicate x b0+Multiset.replicate (A - x) b0=Multiset.replicate A b0:=by
   rw [← replicate_add,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
 have hC_eq':(y1::ₘ{y2})+C2_rem=C2:=by
   rw [← hC2_eq];simp only [← singleton_add];abel
 rw [hrep_B,hC_eq'] at hsp';exact hsp'

private lemma _aI {w v b0 A r1 r2 : ℕ} {C2:Multiset ℕ}
   (hw3:3≤ w) (hwv:w≤ v) (hwv7:7≤ w+v)
   (hb0_2:2≤ b0) (hb0_w:b0≤ w) (hA2:2≤ A)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v)
   (hsum:C2.sum=A * b0)
   (hr1:r1 ∈ Multiset.replicate A b0+C2) (hr2:r2 ∈ Multiset.replicate A b0+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ Multiset.replicate A b0+C2) :
   ∃ t,1≤ t∧t≤ w - 2∧2 * t+5≤ w+v ∧
     _i (A * b0+t+1) ((t+1)::ₘMultiset.replicate A b0) ((t+1)::ₘC2) (t+1) (t+1):=by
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
   have hmt:_h (A * b0) (Multiset.replicate A b0) C2 :=
     _b9 hB2_ne hC2_ne hr1 hr2 hge2_all
       (by simp [sum_replicate,smul_eq_mul]) hsum hnodiv
   exact ⟨c,by omega,by omega,by omega,
     _b2 (by omega) (by nlinarith only [hA2,hb0_2]) hc_mem hmt⟩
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
 · rcases hcase2 with ⟨y,hy_mem,hy_mod,ht_le⟩
   have hr_lt:y % b0 < b0:=Nat.mod_lt y (by omega)
   exact ⟨b0 - y % b0,by omega,by omega,by omega,
     _aX hb0_2 hA2 hC2_card (fun z hz => (hC2_bd z hz).1)
       hsum hr1 hr2 hnodiv hcase1 hy_mem hy_mod ht_le⟩
 push Not at hcase2
 have hall_mod1 : ∀ y ∈ C2,y % b0=0∨y % b0=1:=by
   intro y hy
   by_cases h0:y % b0=0
   · exact Or.inl h0
   · right;have hgt:t_max < b0 - y % b0:=hcase2 y hy h0
     by_cases hwv_eq:w=v
     · simp only [t_max,hwv_eq,↓reduceIte] at hgt
       by_cases hb0_eq:b0=w
       · have hy_lt:y < b0:=by
           have hle:=(hC2_bd y hy).2;have hne:y≠ b0:=fun h => h0 (by rw [h,Nat.mod_self])
           omega
         have hmod_eq:y % b0=y:=Nat.mod_eq_of_lt hy_lt
         have hy2:y=2:=by have:=(hC2_bd y hy).1;omega
         have hb0_4:b0=4:=by
           have h1:=hcase1 y hy;simp only [t_max,hwv_eq,↓reduceIte] at h1;omega
         exfalso
         have h2dvd_all : ∀ z ∈ Multiset.replicate A b0+C2,2 ∣ z:=fun z hz => by
           rcases mem_add.mp hz with hb | hc
           · rw [mem_replicate] at hb;rw [hb.2,hb0_4];decide
           · have hz2:=(hC2_bd z hc).1;have hzw:=(hC2_bd z hc).2
             by_cases hz3:z=3
             · exfalso
               have h3:=hcase2 z hc (by rw [hz3,hb0_4];decide)
               simp only [t_max,hwv_eq,↓reduceIte,hz3,hb0_4] at h3;omega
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
     have hb0_ne:b0≠ w:=fun h => by
       have hle:=(hC2_bd y0 hy0_mem).2
       have hlt:y0 < b0:=by
         have hne:y0≠ b0:=fun he => by rw [he,Nat.mod_self] at hy0_mod1;omega
         omega
       rw [Nat.mod_eq_of_lt hlt] at hy0_mod1;have:=(hC2_bd y0 hy0_mem).1;omega
     omega
   · simp only [t_max,hwv_eq,↓reduceIte];omega
 exact ⟨b0 - 2,by omega,by omega,by omega,
   _aY hb0_ge3 ht_le_tmax (fun z hz => (hC2_bd z hz).1)
     hsum hcase1 hall_mod1 hy0_mem hy0_mod1⟩

private lemma _aP {L:List ℕ} {k : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hk1:1≤ k) (hk_lt:k < L.length)
   (heq:_f L k=_e L k) :
   ∀ x ∈ L,x=L[0]'(by omega):=by
 have hstep : ∀ i (hi:i < k),L[i]'(by omega)=L[L.length - k+i]'(by omega):=by
   have hle : ∀ i (hi:i < k),L[i]'(by omega)≤ L[L.length - k+i]'(by omega):=fun i hi =>
     List.pairwise_iff_getElem.mp hsort i (L.length - k+i) (by omega) (by omega) (by omega)
   have hlen1:(L.take k).length=k:=List.length_take_of_le (le_of_lt hk_lt)
   have hlen2:(L.drop (L.length - k)).length=k:=by rw [length_drop];omega
   have hEq:=_b1 (A:=L.take k) (B:=L.drop (L.length - k))
     (by omega) heq (fun j hj => by rw [List.getElem_take,List.getElem_drop];exact hle j (by omega))
   intro i hi
   have:=hEq i (by omega)
   rwa [List.getElem_take,List.getElem_drop] at this

 have hall : ∀ j (hj:j < L.length),L[j]'hj=L[0]'(by omega):=by
   intro j
   induction j using Nat.strong_induction_on with
   | h j ih =>
     intro hj
     by_cases hj0:j=0
     · subst hj0;rfl
     · by_cases hjk:j < L.length - k
       ·
         have h1:L[0]'(by omega)≤ L[j]'hj:=List.pairwise_iff_getElem.mp hsort 0 j (by omega) hj (by omega)
         have h2:L[j]'hj≤ L[L.length - k]'(by omega) :=
           List.pairwise_iff_getElem.mp hsort j (L.length - k) hj (by omega) hjk
         have h3:L[0]'(by omega)=L[L.length - k]'(by omega):=by simpa using hstep 0 (by omega)
         omega
       ·
         have hi_lt:j - (L.length - k) < k:=by omega
         have hi_eq:=hstep (j - (L.length - k)) hi_lt
         have hidx:L.length - k+(j - (L.length - k))=j:=by omega
         have hji:j - (L.length - k) < j:=by omega
         have hprev:=ih (j - (L.length - k)) hji (by omega)
         simpa [hidx] using hi_eq.symm.trans hprev
 intro x hx;rcases List.mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;exact hall i hi

private lemma _ao {L:List ℕ} {a b : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (ha1:1≤ a) (hb1:1≤ b) (hab:a+b=L.length)
   (heq:_e L a+_e L b=L.sum) :
   ∀ x ∈ L,x=L[0]'(by omega):=by
 have hcomp:=_n L (k:=a) (by omega)
 rw [show L.length - a=b by omega] at hcomp
 exact _aP hsort ha1 (by omega) (by omega)

private lemma _ac (M:Multiset ℕ) (k : ℕ) (hk:k≤ M.card) :
   ∃ M1 M2:Multiset ℕ,M=M1+M2∧M1.card=k∧M1.sum=_e (M.sort (· ≤ ·)) k ∧
     M2.sum=_f (M.sort (· ≤ ·)) (M.card - k) ∧
     (M2:Multiset ℕ)=((M.sort (· ≤ ·)).take (M.card - k):List ℕ):=by
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 refine ⟨((L.drop (L.length - k):List ℕ):Multiset ℕ),
   ((L.take (L.length - k):List ℕ):Multiset ℕ),?_,?_,?_,?_,?_⟩
 · rw [add_comm,Multiset.coe_add,List.take_append_drop,hcoe]
 · simp [length_drop];omega
 · simp [_e]
 · simp [_f,hlen]
 · simp [hlen]

private lemma _aT {d p q w v rB rC k1 k2 : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hw3:3≤ w) (hv3:3≤ v) (hrB2:2≤ rB) (hrB_w:rB≤ w) (hrC2:2≤ rC) (hrC_v:rC≤ v)
   (hLc_le : ∀ y ∈ Lc,y≤ v)
   (hLb_sum:1+w+rB+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 5)
   (hk1_lt:k1 < Lb.length) (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ Lc.length)
   (hj1_p:w+_e Lb k1 < 1+_f Lc (q - 2 - k1))
   (hj1_q:(v - 1)+_e Lc (q - 2 - k1 - 1) < 2+_f Lb (k1+1))
   (hk2_lt:k2 < Lb.length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ Lc.length)
   (hj2_p:w+_e Lb k2 < 1+_f Lc (p - 2 - k2))
   (hj2_q:(v - 1)+_e Lc (p - 2 - k2 - 1) < 2+_f Lb (k2+1)) :
   k1+k2+1=Lb.length∧(q - 2 - k1 - 1)+(p - 2 - k2 - 1)=Lc.length ∧
   Lc.sum≤ _e Lc (q - 2 - k1 - 1)+_e Lc (p - 2 - k2 - 1) ∧
   v+w+rB+(_e Lc (q - 2 - k1 - 1)+_e Lc (p - 2 - k2 - 1) - Lc.sum)≤ rC+Lb[0]'(by omega)+3 ∧
   w+v≤ Lb[0]'(by omega)+Lc[0]'(by omega)+2:=by
 have hbase:=_bv hsort_b hsort_c hw3 hv3 hrB2 hrB_w hrC2 hrC_v hLc_le
   hLb_sum hLc_sum hBC hk1_lt hkc1_pos hkc1_le hj1_p hj1_q hk2_lt hkc2_pos hkc2_le hj2_p hj2_q
 rcases hbase with ⟨hsum_B,hsum_C,_,hgc⟩;set kc1:=q - 2 - k1;set kc2:=p - 2 - k2
 have hmax_c_sum:Lc.sum≤ _e Lc (kc1 - 1)+_e Lc (kc2 - 1):=by
   have h1:=_L hsort_c (k:=kc2 - 1) (by omega)
   have h2:=_n Lc (k:=kc2 - 1) (by omega)
   rw [show Lc.length - (kc2 - 1)=kc1 - 1 by omega] at h2;omega
 have hmin_b_succ:=_ak hsort_b hsum_B
 exact ⟨hsum_B,hsum_C,hmax_c_sum,by omega,hgc⟩

private lemma _bf {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
   {B₁_rem C₁ B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = w₀ ::ₘ B₁_rem)
   (hfz₁ : fullCycleType z₁ = C₁)
   (hyu₀ : oL y₁ u₀ = w₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_h d₂ (w_t::ₘB_t) C_t) :
   ∃ (x y z:Perm (Fin (d₁ + d₂))),
     fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
       Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1 ∧
     fullCycleType y=(w₀ + w_t)::ₘ(B₁_rem+B_t) ∧
     fullCycleType z=C₁ + C_t ∧
     x * y * z=1∧Transitive x y z ∧
     (∀ w:Fin d₁,oL z (finSumFinEquiv (Sum.inl w))=oL z₁ w) ∧
     (∀ w:Fin d₁,¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=oL x₁ (y₁ w) ∧
       ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ w:Fin d₁,x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=f₂ + (B_t.card+C_t.card) ∧
       x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))):=by
 have hsc_inv : ∀ {n : ℕ} (p:Perm (Fin n)) (a b),p⁻¹.SameCycle a b↔p.SameCycle a b :=
   fun p a b => ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩,fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩⟩
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_p hxyz₁'];rw [_p hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hzy₁ : ∀ w:Fin d₁,z₁⁻¹ w=x₁ (y₁ w):=fun w => by
   have ha:(x₁ * y₁ * z₁) (z₁⁻¹ w)=z₁⁻¹ w:=by rw [hxyz₁];rfl
   simp only [Perm.mul_apply,_y] at ha;exact ha.symm
 have hsc_x₁ : ∀ w:Fin d₁,x₁.SameCycle (y₁ w) (z₁⁻¹ w):=fun w => ⟨1,by simp [hzy₁]⟩
 have ht_sym:_h d₂ C_t (w_t::ₘB_t):=_S ht
 rcases _j x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
     (by rw [_v,hfx₁]) (by rw [_v,hfz₁]) (by rw [_v,hfy₁])
     (by rw [_ab,hyu₀]) (by rw [_ab,← _b (hsc_x₁ u₀),hxyu₀]) ht_sym with
   ⟨X',Z',Y',hfx',hfz',hfy',hXZY',htr',_,_,_,_,hxoL_o,hxoL_s,_,hzoL',hzsc'⟩
 let x:=X'⁻¹;let y:=Y'⁻¹;let z:=Z'⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Z' * Y'=X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXZY')
   have h2:Y'⁻¹ * Z'⁻¹ = X':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_p hxyz];rw [_p hXZY'] at htr'
   have hle:Subgroup.closure ({Z',Y'}:Set (Perm (Fin (d₁ + d₂)))) ≤
       Subgroup.closure ({y,z}:Set (Perm (Fin (d₁ + d₂)))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqZ | hq'
     · rw [hqZ,← inv_inv Z'];exact Subgroup.inv_mem _ (subset_closure (by simp [z]))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv Y']
       exact Subgroup.inv_mem _ (subset_closure (by simp [y]))
   intro a b;rcases htr' a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hzy : ∀ w,z⁻¹ w=x (y w):=fun w => by
   have ha:(x * y * z) (z⁻¹ w)=z⁻¹ w:=by rw [hxyz];rfl
   simp only [Perm.mul_apply,_y] at ha;exact ha.symm
 have hsc_x : ∀ w,x.SameCycle (y w) (Z' w):=fun w => ⟨1,by simpa [z] using (hzy w).symm⟩
 refine ⟨x,y,z,by rw [show x=X'⁻¹ from rfl,_v,hfx',add_comm B_t.card C_t.card],
   by rw [show y=Y'⁻¹ from rfl,_v,hfy'],
   by rw [show z=Z'⁻¹ from rfl,_v,hfz'],
   hxyz,htr,?_,?_,?_⟩
 · intro w;rw [show z=Z'⁻¹ from rfl,_ab,hzoL' w,_ab]
 · intro w hw
   have hw' : ¬ x₁⁻¹.SameCycle (z₁⁻¹ u₀) (z₁⁻¹ w):=fun h =>
     hw ((hsc_x₁ u₀).trans (((hsc_inv x₁ _ _).mp h).trans (hsc_x₁ w).symm))
   have h1:=hxoL_o w hw';constructor
   · rw [_b (hsc_x (finSumFinEquiv (Sum.inl w))),← _ab x,show x⁻¹ = X' from inv_inv X',
       h1.1,_ab,← _b (hsc_x₁ w)]
   · intro hsc;apply h1.2;exact (hsc_inv x _ _).mpr ((hsc_x _).symm.trans (hsc.trans (hsc_x _)))
 · intro w hw
   have hw':x₁⁻¹.SameCycle (z₁⁻¹ u₀) (z₁⁻¹ w) :=
     (hsc_inv x₁ _ _).mpr ((hsc_x₁ u₀).symm.trans (hw.trans (hsc_x₁ w)))
   have h1:=hxoL_s w hw';constructor
   · rw [_b (hsc_x (finSumFinEquiv (Sum.inl w))),← _ab x,show x⁻¹ = X' from inv_inv X',
       h1.1,add_comm B_t.card C_t.card]
   · exact (hsc_x _).trans (((hsc_inv x _ _).mp h1.2).trans (hsc_x _).symm)

private lemma _bH (k : ℕ) (hk:2≤ k) :
   ∃ (x y z:Perm (Fin (k * 3)))
     (uZ4_f1 uZ4_f2 uZ2_f1 uZ2_f2:Fin (k * 3))
     (u3_f1 u3_f2:Fin (k - 2)→ Fin (k * 3)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=k::ₘk::ₘMultiset.replicate k 1 ∧
     fullCycleType y=Multiset.replicate k 3 ∧
     fullCycleType z=4::ₘ2::ₘMultiset.replicate (k - 2) 3 ∧
     oL z uZ4_f1=4∧oL z uZ4_f2=4∧z.SameCycle uZ4_f2 uZ4_f1 ∧
     oL z uZ2_f1=2∧oL z uZ2_f2=2∧z.SameCycle uZ2_f2 uZ2_f1 ∧
     ¬ z.SameCycle uZ4_f1 uZ2_f1 ∧
     oL x (y uZ4_f1)=k∧oL x (y uZ4_f2)=k ∧ ¬ x.SameCycle (y uZ4_f1) (y uZ4_f2) ∧
     x.SameCycle (y uZ4_f1) (y uZ2_f1)∧x.SameCycle (y uZ4_f2) (y uZ2_f2) ∧
     (∀ i:Fin (k - 2),
       oL z (u3_f1 i)=3∧oL z (u3_f2 i)=3∧z.SameCycle (u3_f2 i) (u3_f1 i) ∧
       ¬ z.SameCycle uZ4_f1 (u3_f1 i) ∧ ¬ z.SameCycle uZ2_f1 (u3_f1 i) ∧
       x.SameCycle (y uZ4_f1) (y (u3_f1 i))∧x.SameCycle (y uZ4_f2) (y (u3_f2 i))) ∧
     (∀ i j:Fin (k - 2),i≠ j→ ¬ z.SameCycle (u3_f1 i) (u3_f1 j)):=by
 have hk0:0 < k:=by omega
 let stepK:Fin k→ Fin k:=fun i => ⟨(i.val+1) % k,Nat.mod_lt _ hk0⟩;let predK:Fin k→ Fin k:=fun i => ⟨(i.val+k - 1) % k,Nat.mod_lt _ hk0⟩
 have hsp : ∀ i:Fin k,stepK (predK i)=i:=fun i => by
   apply Fin.ext;dsimp [stepK,predK];rw [Nat.mod_add_mod]
   rw [show i.val+k - 1+1=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
 have hps : ∀ i:Fin k,predK (stepK i)=i:=fun i => by
   apply Fin.ext;dsimp [stepK,predK]
   rw [show (i.val+1) % k+k - 1=(i.val+1) % k+(k - 1) by omega,Nat.mod_add_mod,
     show i.val+1+(k - 1)=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
 let f0:Fin k:=⟨0,hk0⟩
 let f1:Fin k:=⟨1,by omega⟩
 let flast:Fin k:=⟨k - 1,by omega⟩
 let j0:Fin 3:=⟨0,by decide⟩
 let j1:Fin 3:=⟨1,by decide⟩
 let j2:Fin 3:=⟨2,by decide⟩
 have hfin3 : ∀ j:Fin 3,j=j0∨j=j1∨j=j2:=fun j => by fin_cases j <;> simp [j0,j1,j2]
 let Xp:Perm (Fin k × Fin 3) :=
   { toFun:=fun p => if p.2=j0 then (predK p.1,j0) else if p.2=j1 then (stepK p.1,j1) else p
     invFun:=fun p => if p.2=j0 then (stepK p.1,j0) else if p.2=j1 then (predK p.1,j1) else p
     left_inv:=fun ⟨i,j⟩ => by fin_cases j <;> simp [j0,j1,hsp,hps]
     right_inv:=fun ⟨i,j⟩ => by fin_cases j <;> simp [j0,j1,hsp,hps] }
 let Yp:Perm (Fin k × Fin 3) :=
   { toFun:=fun p =>
       if p.1=f0 then (f0,if p.2=j0 then j2 else if p.2=j1 then j0 else j1)
       else (p.1,if p.2=j0 then j1 else if p.2=j1 then j2 else j0)
     invFun:=fun p =>
       if p.1=f0 then (f0,if p.2=j0 then j1 else if p.2=j1 then j2 else j0)
       else (p.1,if p.2=j0 then j2 else if p.2=j1 then j0 else j1)
     left_inv:=fun ⟨i,j⟩ => by
       by_cases hi:i=f0
       · subst hi;fin_cases j <;> simp [j0,j1,j2]
       · fin_cases j <;> simp [hi,j0,j1,j2]
     right_inv:=fun ⟨i,j⟩ => by
       by_cases hi:i=f0
       · subst hi;fin_cases j <;> simp [j0,j1,j2]
       · fin_cases j <;> simp [hi,j0,j1,j2] }
 let Zp:Perm (Fin k × Fin 3):=Yp⁻¹ * Xp⁻¹
 have hXYZp:Xp * Yp * Zp=1:=by simp only [Zp];group

 have hstep0:stepK f0=f1:=Fin.ext (by dsimp [stepK,f0,f1];rw [Nat.mod_eq_of_lt (by omega)])
 have hpred1:predK f1=f0:=by rw [← hstep0,hps]
 have hpred0:predK f0=flast:=Fin.ext (by dsimp [predK,f0,flast];rw [zero_add,Nat.mod_eq_of_lt (by omega)])
 have hsteplast:stepK flast=f0:=by rw [← hpred0,hsp]
 have hf1_ne0:f1≠ f0:=fun h => by have:=congrArg Fin.val h;dsimp [f1,f0] at this;omega
 have hflast_ne0:flast≠ f0:=fun h => by have:=congrArg Fin.val h;dsimp [flast,f0] at this;omega

 have hZp_00:Zp (f0,j0)=(f1,j2):=by
   simp [Zp,Xp,Yp,j0,j1,j2,hstep0,hf1_ne0]
 have hZp_12:Zp (f1,j2)=(f1,j1):=by
   simp [Zp,Xp,Yp,j0,j1,j2,hf1_ne0]
 have hZp_11:Zp (f1,j1)=(f0,j2):=by
   simp [Zp,Xp,Yp,j0,j1,j2,hpred1]
 have hZp_02:Zp (f0,j2)=(f0,j0):=by
   simp [Zp,Xp,Yp,j0,j1,j2]
 have hZp_01:Zp (f0,j1)=(flast,j0):=by
   simp [Zp,Xp,Yp,j0,j1,j2,hpred0,hflast_ne0]
 have hZp_last0:Zp (flast,j0)=(f0,j1):=by
   simp [Zp,Xp,Yp,j0,j1,j2,hsteplast]
 have hZp_3a : ∀ (i:Fin k),i≠ f0→ i≠ flast→ Zp (i,j0)=(stepK i,j2):=fun i hi0 hil => by
   have hsne:stepK i≠ f0:=fun h => hil (by have:=congrArg predK h;rw [hps,hpred0] at this;exact this)
   simp [Zp,Xp,Yp,j0,j1,j2,hsne]
 have hZp_3b : ∀ (i:Fin k),i≠ f0→ i≠ flast→ Zp (stepK i,j2)=(stepK i,j1):=fun i hi0 hil => by
   have hsne:stepK i≠ f0:=fun h => hil (by have:=congrArg predK h;rw [hps,hpred0] at this;exact this)
   simp [Zp,Xp,Yp,j0,j1,j2,hsne]
 have hZp_3c : ∀ (i:Fin k),i≠ f0→ i≠ flast→ Zp (stepK i,j1)=(i,j0):=fun i hi0 hil => by
   simp [Zp,Xp,Yp,j0,j1,j2,hps,hi0]

 have hYp_sc_iff : ∀ p q:Fin k × Fin 3,Yp.SameCycle p q↔p.1=q.1:=by
   rintro ⟨i1,a1⟩ ⟨i2,a2⟩
   constructor
   · rintro ⟨n,hn⟩
     have hfst : ∀ (z : ℤ) (a:Fin k × Fin 3),((Yp ^ z) a).1=a.1:=by
       intro z;induction z using Int.induction_on with
       | zero => intro a;rfl
       | succ n ih =>
         intro a;rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
         have hs : ∀ b:Fin k × Fin 3,(Yp b).1=b.1:=fun ⟨u,v⟩ => by
           by_cases hu:u=f0;subst hu;fin_cases v <;> simp [Yp,j0,j1,j2];fin_cases v <;> simp [Yp,hu,j0,j1,j2]
         rw [hs,ih]
       | pred n ih =>
         intro a;rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
         have hs : ∀ b:Fin k × Fin 3,(Yp⁻¹ b).1=b.1:=fun ⟨u,v⟩ => by
           by_cases hu:u=f0;subst hu;fin_cases v <;> simp [Yp,j0,j1,j2];fin_cases v <;> simp [Yp,hu,j0,j1,j2]
         rw [hs,ih]
     exact (hfst n (i1,a1)).symm.trans (congrArg Prod.fst hn)
   · intro h1;dsimp only at h1;subst h1
     have hreach : ∀ a:Fin 3,Yp.SameCycle (i1,j0) (i1,a):=fun a => by
       by_cases hi:i1=f0
       · subst hi;fin_cases a
         · exact SameCycle.refl _ _
         · exact ⟨2,by simp [zpow_ofNat,pow_succ,Yp,j0,j1,j2]⟩
         · exact ⟨1,by simp [Yp,j0,j1,j2]⟩
       · fin_cases a
         · exact SameCycle.refl _ _
         · exact ⟨1,by simp [Yp,hi,j0,j1,j2]⟩
         · exact ⟨2,by simp [zpow_ofNat,pow_succ,Yp,hi,j0,j1,j2]⟩
     exact (hreach a1).symm.trans (hreach a2)

 have hXp_pow0 : ∀ (r : ℕ) (i:Fin k),(Xp ^ r) (i,j0)=(⟨(i.val+k * r - r) % k,Nat.mod_lt _ hk0⟩,j0):=by
   intro r;induction r with
   | zero => intro i;simp [Nat.mod_eq_of_lt i.isLt]
   | succ r ih =>
     intro i;rw [pow_succ',Perm.mul_apply,ih i];simp only [Xp,Equiv.coe_fn_mk,↓reduceIte,predK];refine Prod.ext (Fin.ext ?_) rfl;dsimp only
     have hge:r≤ i.val+k * r:=by have:1 * r≤ k * r:=Nat.mul_le_mul_right r (by omega);omega
     have hkr:k * (r+1)=k * r+k:=by ring
     rw [show (i.val+k * r - r) % k+k - 1=(i.val+k * r - r) % k+(k - 1) by omega,Nat.mod_add_mod,
       show i.val+k * r - r+(k - 1)=i.val+k * (r+1) - (r+1) by omega]
 have hXp_pow1 : ∀ (r : ℕ) (i:Fin k),(Xp ^ r) (i,j1)=(⟨(i.val+r) % k,Nat.mod_lt _ hk0⟩,j1):=by
   intro r;induction r with
   | zero => intro i;simp [Nat.mod_eq_of_lt i.isLt]
   | succ r ih =>
     intro i;rw [pow_succ',Perm.mul_apply,ih i]
     simp only [Xp,Equiv.coe_fn_mk,show j1≠ j0 by decide,↓reduceIte,stepK]
     refine Prod.ext (Fin.ext ?_) rfl;dsimp only;rw [Nat.mod_add_mod,add_assoc]
 have hXp_snd : ∀ (z : ℤ) (a:Fin k × Fin 3),((Xp ^ z) a).2=a.2:=by
   have hs : ∀ b:Fin k × Fin 3,(Xp b).2=b.2:=fun ⟨u,v⟩ => by fin_cases v <;> simp [Xp,j0,j1]
   have hsi : ∀ b:Fin k × Fin 3,(Xp⁻¹ b).2=b.2:=fun b => by
     have:=hs (Xp⁻¹ b);rw [← Perm.mul_apply,mul_inv_cancel,Perm.one_apply] at this;exact this.symm
   intro z;induction z using Int.induction_on with
   | zero => intro a;rfl
   | succ n ih => intro a;rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,hs,ih]
   | pred n ih => intro a;rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,hsi,ih]
 have hXp_sc0 : ∀ (i1 i2:Fin k) (j:Fin 3),Xp.SameCycle (i1,j0) (i2,j)↔j=j0:=by
   intro i1 i2 j;constructor
   · rintro ⟨n,hn⟩;exact (congrArg Prod.snd hn).symm.trans (hXp_snd n (i1,j0))
   · rintro rfl
     refine ⟨((i1.val+k - i2.val : ℕ) : ℤ),?_⟩;rw [zpow_natCast,hXp_pow0];refine Prod.ext (Fin.ext ?_) rfl;dsimp only;set r:=i1.val+k - i2.val
     have hge:r≤ i1.val+k * r:=by have:1 * r≤ k * r:=Nat.mul_le_mul_right r (by omega);omega
     have hmod:i1.val+k * r - r=i2.val+k * (r - 1):=by
       have:k * r=k * (r - 1)+k:=by calc k * r=k * ((r - 1)+1):=by rw [Nat.sub_add_cancel (by omega)]
         _=k * (r - 1)+k:=by ring
       omega
     rw [hmod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i2.isLt]
 have hXp_sc1 : ∀ (i1 i2:Fin k) (j:Fin 3),Xp.SameCycle (i1,j1) (i2,j)↔j=j1:=by
   intro i1 i2 j;constructor
   · rintro ⟨n,hn⟩;exact (congrArg Prod.snd hn).symm.trans (hXp_snd n (i1,j1))
   · rintro rfl
     refine ⟨((i2.val+k - i1.val : ℕ) : ℤ),?_⟩;rw [zpow_natCast,hXp_pow1];refine Prod.ext (Fin.ext ?_) rfl;dsimp only
     rw [show i1.val+(i2.val+k - i1.val)=i2.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i2.isLt]

 let zIdx:Fin k × Fin 3→ Fin k:=fun p =>
   if p.2=j0 then p.1
   else if p.1=f0 then (if p.2=j1 then flast else f0)
   else predK p.1
 have hzIdx_Z : ∀ p:Fin k × Fin 3,zIdx (Zp p)=zIdx p:=fun ⟨i,j⟩ => by
   fin_cases j
   · by_cases hi0:i=f0
     · subst hi0;rw [hZp_00];simp [zIdx,j0,j1,j2,hf1_ne0,hpred1]
     · by_cases hil:i=flast
       · subst hil;rw [hZp_last0];simp [zIdx,j0,j1]
       · rw [hZp_3a i hi0 hil]
         have hsne:stepK i≠ f0:=fun h => hil (by have:=congrArg predK h;rw [hps,hpred0] at this;exact this)
         simp [zIdx,j0,j1,j2,hsne,hps]
   · by_cases hi0:i=f0
     · subst hi0;rw [hZp_01];simp [zIdx,j0,j1]
     · by_cases hi1:i=f1
       · subst hi1;rw [hZp_11];simp [zIdx,j0,j1,j2,hf1_ne0,hpred1]
       · have hp0:predK i≠ f0:=fun h => hi1 (by have:=congrArg stepK h;rw [hsp,hstep0] at this;exact this)
         have hpl:predK i≠ flast:=fun h => hi0 (by have:=congrArg stepK h;rw [hsp,hsteplast] at this;exact this)
         have h:=hZp_3c (predK i) hp0 hpl;rw [hsp] at h;rw [h];simp [zIdx,j0,j1,hi0]
   · by_cases hi0:i=f0
     · subst hi0;rw [hZp_02];simp [zIdx,j0,j1]
     · by_cases hi1:i=f1
       · subst hi1;rw [hZp_12];simp [zIdx,j0,j1,hf1_ne0]
       · have hp0:predK i≠ f0:=fun h => hi1 (by have:=congrArg stepK h;rw [hsp,hstep0] at this;exact this)
         have hpl:predK i≠ flast:=fun h => hi0 (by have:=congrArg stepK h;rw [hsp,hsteplast] at this;exact this)
         have h:=hZp_3b (predK i) hp0 hpl;rw [hsp] at h;rw [h];simp [zIdx,j0,j1,hi0]
 have hZp_sc_iff : ∀ p q:Fin k × Fin 3,Zp.SameCycle p q↔zIdx p=zIdx q:=by
   intro p q;constructor
   · rintro ⟨n,hn⟩
     have hinv : ∀ (z : ℤ) (a:Fin k × Fin 3),zIdx ((Zp ^ z) a)=zIdx a:=by
       intro z;induction z using Int.induction_on with
       | zero => intro a;rfl
       | succ n ih => intro a;rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,hzIdx_Z,ih]
       | pred n ih =>
         intro a;rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
         have hzi : ∀ b,zIdx (Zp⁻¹ b)=zIdx b:=fun b => by
           have:=hzIdx_Z (Zp⁻¹ b);rw [← Perm.mul_apply,mul_inv_cancel,Perm.one_apply] at this;exact this.symm
         rw [hzi,ih]
     exact (hinv n p).symm.trans (congrArg zIdx hn)
   · intro hidx
     have hreach : ∀ a:Fin k × Fin 3,Zp.SameCycle (zIdx a,j0) a:=fun ⟨i,j⟩ => by
       rcases hfin3 j with rfl | rfl | rfl
       · simp only [zIdx,↓reduceIte];exact SameCycle.refl _ _
       · by_cases hi0:i=f0
         · subst hi0;simp only [zIdx,show j1≠ j0 by decide,↓reduceIte]
           exact _u (k:=1) (by rw [pow_one,hZp_last0])
         · by_cases hi1:i=f1
           · subst hi1;simp only [zIdx,show j1≠ j0 by decide,hf1_ne0,↓reduceIte,hpred1]
             exact _u (k:=2) (by rw [pow_two,Perm.mul_apply,hZp_00,hZp_12])
           · simp only [zIdx,show j1≠ j0 by decide,hi0,↓reduceIte]
             have hp0:predK i≠ f0:=fun h => hi1 (by have:=congrArg stepK h;rw [hsp,hstep0] at this;exact this)
             have hpl:predK i≠ flast:=fun h => hi0 (by have:=congrArg stepK h;rw [hsp,hsteplast] at this;exact this)
             exact _u (k:=2) (by
               rw [pow_two,Perm.mul_apply,hZp_3a (predK i) hp0 hpl,hZp_3b (predK i) hp0 hpl,hsp])
       · by_cases hi0:i=f0
         · subst hi0;simp only [zIdx,show j2≠ j0 by decide,show j2≠ j1 by decide,↓reduceIte]
           exact _u (k:=3) (by
             rw [pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply,hZp_00,hZp_12,hZp_11])
         · by_cases hi1:i=f1
           · subst hi1;simp only [zIdx,show j2≠ j0 by decide,hf1_ne0,↓reduceIte,hpred1]
             exact _u (k:=1) (by rw [pow_one,hZp_00])
           · simp only [zIdx,show j2≠ j0 by decide,hi0,↓reduceIte]
             have hp0:predK i≠ f0:=fun h => hi1 (by have:=congrArg stepK h;rw [hsp,hstep0] at this;exact this)
             have hpl:predK i≠ flast:=fun h => hi0 (by have:=congrArg stepK h;rw [hsp,hsteplast] at this;exact this)
             exact _u (k:=1) (by rw [pow_one,hZp_3a (predK i) hp0 hpl,hsp])
     have h1:=hreach p;have h2:=hreach q;rw [hidx] at h1;exact h1.symm.trans h2

 let φ : Fin k × Fin 3 ≃ Fin (k * 3):=finProdFinEquiv;let x:Perm (Fin (k * 3)) := φ.permCongr Xp;let y:Perm (Fin (k * 3)) := φ.permCongr Yp;let z:Perm (Fin (k * 3)) := φ.permCongr Zp
 have hxyz:x * y * z=1:=by
   apply Equiv.ext;intro w;rcases φ.surjective w with ⟨p,rfl⟩;simp only [x,y,z,Perm.mul_apply,Equiv.permCongr_apply,Equiv.symm_apply_apply,Perm.one_apply]
   have h1:Xp (Yp (Zp p))=p:=by
     have:=congrArg (fun f:Perm (Fin k × Fin 3) => f p) hXYZp;simpa [Perm.mul_apply] using this
   rw [h1]
 have hcongr_inv : ∀ (P:Perm (Fin k × Fin 3)),(φ.permCongr P)⁻¹ = φ.permCongr P⁻¹ := fun P => by
   symm;apply eq_inv_of_mul_eq_one_left
   apply Equiv.ext;intro w;rcases φ.surjective w with ⟨p,rfl⟩;simp [Equiv.permCongr_apply]
 have hpow_congr : ∀ (P:Perm (Fin k × Fin 3)) (r : ℤ) (a:Fin k × Fin 3),
     ((φ.permCongr P) ^ r) (φ a) = φ ((P ^ r) a):=fun P r => by
   induction r using Int.induction_on with
   | zero => intro a;rfl
   | succ n ih => intro a;rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,Equiv.permCongr_apply,Equiv.symm_apply_apply,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih => intro a;rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,hcongr_inv,Equiv.permCongr_apply,Equiv.symm_apply_apply,zpow_add,zpow_neg_one,Perm.mul_apply]
 have hsc_congr : ∀ (P:Perm (Fin k × Fin 3)) (p q:Fin k × Fin 3),
     (φ.permCongr P).SameCycle (φ p) (φ q)↔P.SameCycle p q:=fun P p q =>
   ⟨fun ⟨n,hn⟩ => ⟨n,φ.injective (by rwa [hpow_congr] at hn)⟩,
    fun ⟨n,hn⟩ => ⟨n,by rw [hpow_congr,hn]⟩⟩
 have hoL_congr : ∀ (P:Perm (Fin k × Fin 3)) (p:Fin k × Fin 3),
     oL (φ.permCongr P) (φ p)=(Finset.univ.filter (fun q => P.SameCycle p q)).card:=by
   intro P p
   have h1:_P (φ.permCongr P) (φ p) =
       (Finset.univ.filter (fun q:Fin k × Fin 3 => P.SameCycle p q)).map φ.toEmbedding:=by
     ext w
     simp only [_t,mem_map,mem_filter,mem_univ,true_and,Equiv.coe_toEmbedding];constructor
     · intro hsc;refine ⟨φ.symm w,(hsc_congr P p (φ.symm w)).mp ?_,φ.apply_symm_apply w⟩
       rwa [φ.apply_symm_apply]
     · rintro ⟨q,hsc,rfl⟩
       exact (hsc_congr P p q).mpr hsc
   rw [oL,h1,card_map]

 have htr:Transitive x y z:=by
   intro a b;rcases φ.surjective a with ⟨⟨ia,ja⟩,rfl⟩;rcases φ.surjective b with ⟨⟨ib,jb⟩,rfl⟩;have h1:y.SameCycle (φ (ia,ja)) (φ (ia,j0)):=(hsc_congr Yp _ _).mpr ((hYp_sc_iff _ _).mpr rfl);have h2:x.SameCycle (φ (ia,j0)) (φ (ib,j0)):=(hsc_congr Xp _ _).mpr ((hXp_sc0 ia ib j0).mpr rfl);have h3:y.SameCycle (φ (ib,j0)) (φ (ib,jb)):=(hsc_congr Yp _ _).mpr ((hYp_sc_iff _ _).mpr rfl);rcases h1 with ⟨n1,hn1⟩;rcases h2 with ⟨n2,hn2⟩;rcases h3 with ⟨n3,hn3⟩
   refine ⟨y ^ n3 * x ^ n2 * y ^ n1,Subgroup.mul_mem _ (Subgroup.mul_mem _
     (zpow_mem _ (subset_closure (by simp)) n3)
     (zpow_mem _ (subset_closure (by simp)) n2))
     (zpow_mem _ (subset_closure (by simp)) n1),?_⟩
   simp only [Perm.mul_apply,hn1,hn2,hn3]

 have hoL_y : ∀ p:Fin k × Fin 3,oL y (φ p)=3:=fun ⟨i,j⟩ => by
   rw [hoL_congr]
   have hset:Finset.univ.filter (fun q:Fin k × Fin 3 => Yp.SameCycle (i,j) q) =
       Finset.univ.map ⟨fun r:Fin 3 => (i,r),fun _ _ h => (Prod.mk.inj h).2⟩:=by
     ext ⟨i',j'⟩
     simp only [mem_filter,mem_univ,true_and,mem_map,hYp_sc_iff]
     exact ⟨fun h => ⟨j',by subst h;rfl⟩,fun ⟨_,h⟩ => (Prod.mk.inj h).1⟩
   rw [hset,card_map,card_univ,Fintype.card_fin]
 have hoL_x0 : ∀ i:Fin k,oL x (φ (i,j0))=k:=fun i => by
   rw [hoL_congr]
   have hset:Finset.univ.filter (fun q:Fin k × Fin 3 => Xp.SameCycle (i,j0) q) =
       Finset.univ.map ⟨fun u:Fin k => (u,j0),fun _ _ h => (Prod.mk.inj h).1⟩:=by
     ext ⟨i',j'⟩
     simp only [mem_filter,mem_univ,true_and,mem_map,hXp_sc0]
     exact ⟨fun h => ⟨i',by subst h;rfl⟩,fun ⟨_,h⟩ => (Prod.mk.inj h).2.symm⟩
   rw [hset,card_map,card_univ,Fintype.card_fin]
 have hoL_x1 : ∀ i:Fin k,oL x (φ (i,j1))=k:=fun i => by
   rw [hoL_congr]
   have hset:Finset.univ.filter (fun q:Fin k × Fin 3 => Xp.SameCycle (i,j1) q) =
       Finset.univ.map ⟨fun u:Fin k => (u,j1),fun _ _ h => (Prod.mk.inj h).1⟩:=by
     ext ⟨i',j'⟩
     simp only [mem_filter,mem_univ,true_and,mem_map,hXp_sc1]
     exact ⟨fun h => ⟨i',by subst h;rfl⟩,fun ⟨_,h⟩ => (Prod.mk.inj h).2.symm⟩
   rw [hset,card_map,card_univ,Fintype.card_fin]
 have hoL_x2 : ∀ i:Fin k,oL x (φ (i,j2))=1:=fun i =>
   (_C x (φ (i,j2))).mpr (by simp [x,Xp,j0,j1,j2])
 have hoL_z_idx : ∀ i:Fin k,
     oL z (φ (i,j0))=if i=f0 then 4 else if i=flast then 2 else 3:=fun i => by
   rw [hoL_congr]
   by_cases hi0:i=f0
   · subst hi0;rw [if_pos rfl]
     have hset:Finset.univ.filter (fun q:Fin k × Fin 3 => Zp.SameCycle (f0,j0) q) =
         {(f0,j0),(f1,j2),(f1,j1),(f0,j2)}:=by
       ext ⟨u,v⟩;simp only [mem_filter,mem_univ,true_and,hZp_sc_iff,
         Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
       have hz0:zIdx (f0,j0)=f0:=by simp [zIdx]
       rw [hz0];rcases hfin3 v with rfl | rfl | rfl
       · simp [zIdx,show j0≠ j2 by decide,show j0≠ j1 by decide,eq_comm]
       · by_cases hu:u=f0
         · subst hu;simp [zIdx,hflast_ne0.symm,hf1_ne0.symm,show j1≠ j0 by decide,show j1≠ j2 by decide]
         · simp only [zIdx,show j1≠ j0 by decide,show j1≠ j2 by decide,hu,↓reduceIte,
             and_false,and_true,or_false,false_or]
           constructor
           · intro h;have:=congrArg stepK h;rw [hstep0,hsp] at this;exact this.symm
           · rintro rfl;exact hpred1.symm
       · by_cases hu:u=f0
         · subst hu;simp [zIdx,show j2≠ j0 by decide,show j2≠ j1 by decide]
         · simp only [zIdx,show j2≠ j0 by decide,show j2≠ j1 by decide,hu,↓reduceIte,
             and_false,and_true,or_false,false_or]
           constructor
           · intro h;have:=congrArg stepK h;rw [hstep0,hsp] at this;exact this.symm
           · rintro rfl;exact hpred1.symm
     rw [hset];simp [hf1_ne0,show j0≠ j2 by decide,show j2≠ j1 by decide,show j0≠ j1 by decide]
   · rw [if_neg hi0]
     by_cases hil:i=flast
     · subst hil;rw [if_pos rfl]
       have hset:Finset.univ.filter (fun q:Fin k × Fin 3 => Zp.SameCycle (flast,j0) q) =
           {(flast,j0),(f0,j1)}:=by
         ext ⟨u,v⟩;simp only [mem_filter,mem_univ,true_and,hZp_sc_iff,
           Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
         have hzl:zIdx (flast,j0)=flast:=by simp [zIdx]
         rw [hzl];rcases hfin3 v with rfl | rfl | rfl
         · simp [zIdx,show j0≠ j1 by decide,eq_comm]
         · by_cases hu:u=f0
           · subst hu;simp [zIdx,show j1≠ j0 by decide]
           · simp only [zIdx,show j1≠ j0 by decide,hu,↓reduceIte,and_false,false_and,or_self,iff_false]
             intro h;have:=congrArg stepK h;rw [hsteplast,hsp] at this;exact hu this.symm
         · by_cases hu:u=f0
           · subst hu;simp [zIdx,hflast_ne0,show j2≠ j0 by decide,show j2≠ j1 by decide]
           · simp only [zIdx,show j2≠ j0 by decide,show j2≠ j1 by decide,hu,↓reduceIte,
               and_false,or_self,iff_false]
             intro h;have:=congrArg stepK h;rw [hsteplast,hsp] at this;exact hu this.symm
       rw [hset];simp [hflast_ne0,show j0≠ j1 by decide]
     · rw [if_neg hil]
       have hsne:stepK i≠ f0:=fun h => hil (by have:=congrArg predK h;rw [hps,hpred0] at this;exact this)
       have hset:Finset.univ.filter (fun q:Fin k × Fin 3 => Zp.SameCycle (i,j0) q) =
           {(i,j0),(stepK i,j2),(stepK i,j1)}:=by
         ext ⟨u,v⟩;simp only [mem_filter,mem_univ,true_and,hZp_sc_iff,
           Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
         have hzi:zIdx (i,j0)=i:=by simp [zIdx]
         rw [hzi];rcases hfin3 v with rfl | rfl | rfl
         · simp [zIdx,show j0≠ j2 by decide,show j0≠ j1 by decide,eq_comm]
         · by_cases hu:u=f0
           · subst hu;simp [zIdx,hil,hsne.symm,show j1≠ j0 by decide,show j1≠ j2 by decide]
           · simp only [zIdx,show j1≠ j0 by decide,show j1≠ j2 by decide,hu,↓reduceIte,
               and_false,and_true,false_or]
             constructor
             · intro h;have:=congrArg stepK h;rw [hsp] at this;exact this.symm
             · rintro rfl;exact (hps i).symm
         · by_cases hu:u=f0
           · subst hu;simp [zIdx,hi0,hsne.symm,show j2≠ j0 by decide,show j2≠ j1 by decide]
           · simp only [zIdx,show j2≠ j0 by decide,show j2≠ j1 by decide,hu,↓reduceIte,
               and_false,and_true,or_false,false_or]
             constructor
             · intro h;have:=congrArg stepK h;rw [hsp] at this;exact this.symm
             · rintro rfl;exact (hps i).symm
       rw [hset];simp [show j0≠ j2 by decide,show j0≠ j1 by decide,show j2≠ j1 by decide]

 have hfy:fullCycleType y=Multiset.replicate k 3:=by
   apply Multiset.ext.mpr;intro m
   by_cases hm:m=0
   · subst hm;rw [count_replicate,if_neg (by omega)]
     exact count_eq_zero.mpr (fun h => by
       rcases _d h with ⟨u,hu⟩;have:=_be y u;omega)
   · have hcnt:=_q y m
     by_cases hm3:m=3
     · subst hm3;rw [Multiset.count_replicate_self]
       have hall:(Finset.univ.filter (fun w:Fin (k * 3) => oL y w=3)).card=k * 3:=by
         rw [Finset.filter_eq_self.mpr (fun w _ => by rcases φ.surjective w with ⟨p,rfl⟩;exact hoL_y p),
           card_univ,Fintype.card_fin]
       rw [hall] at hcnt;omega
     · rw [count_replicate,if_neg (Ne.symm hm3)]
       have hzero:(Finset.univ.filter (fun w:Fin (k * 3) => oL y w=m)).card=0:=by
         rw [card_eq_zero,filter_eq_empty_iff];intro w _;rcases φ.surjective w with ⟨p,rfl⟩;rw [hoL_y p];exact Ne.symm hm3
       rw [hzero] at hcnt
       have hm1:1≤ m:=by omega
       nlinarith only [hcnt,hm1]
 have hfx:fullCycleType x=k::ₘk::ₘMultiset.replicate k 1:=by
   apply Multiset.ext.mpr;intro m
   by_cases hm:m=0
   · subst hm;simp only [count_cons,count_replicate,show 0≠ k by omega,show (1 : ℕ)≠ 0 by omega,↓reduceIte,add_zero]
     exact count_eq_zero.mpr (fun h => by
       rcases _d h with ⟨u,hu⟩;have:=_be x u;omega)
   · have hcnt:=_q x m
     have hcard_m:(Finset.univ.filter (fun w:Fin (k * 3) => oL x w=m)).card =
         (Finset.univ.filter (fun p:Fin k × Fin 3 => oL x (φ p)=m)).card:=by
       have h:=card_map (s:=Finset.univ.filter (fun p:Fin k × Fin 3 => oL x (φ p)=m)) φ.toEmbedding;rw [← h];congr 1;ext w;simp only [mem_filter,mem_univ,true_and,mem_map,Equiv.coe_toEmbedding]
       exact ⟨fun hw => ⟨φ.symm w,by simpa using hw,φ.apply_symm_apply w⟩,fun ⟨p,hp,hpe⟩ => hpe ▸ hp⟩
     rw [hcard_m] at hcnt
     by_cases hmk:m=k
     · rw [hmk] at hcnt ⊢
       have hflt:Finset.univ.filter (fun p:Fin k × Fin 3 => oL x (φ p)=k) =
           Finset.univ ×ˢ ({j0,j1}:Finset (Fin 3)):=by
         ext ⟨i,j⟩;rcases hfin3 j with rfl | rfl | rfl
         · simp [hoL_x0]
         · simp [hoL_x1]
         · simp [hoL_x2,show j2≠ j0 by decide,show j2≠ j1 by decide,show (1 : ℕ)≠ k by omega]
       rw [hflt,card_product,card_univ,Fintype.card_fin,
         Finset.card_pair (show j0≠ j1 by decide)] at hcnt
       simp only [count_cons,count_replicate,↓reduceIte,show (1 : ℕ)≠ k by omega,zero_add]
       nlinarith only [hcnt,hk]
     · by_cases hm1:m=1
       · subst hm1
         have hflt:Finset.univ.filter (fun p:Fin k × Fin 3 => oL x (φ p)=1) =
             Finset.univ ×ˢ ({j2}:Finset (Fin 3)):=by
           ext ⟨i,j⟩;rcases hfin3 j with rfl | rfl | rfl
           · simp [hoL_x0,show j2≠ j0 by decide,show k≠ 1 by omega]
           · simp [hoL_x1,show j2≠ j1 by decide,show k≠ 1 by omega]
           · simp [hoL_x2]
         rw [hflt,card_product,card_univ,Fintype.card_fin,Finset.card_singleton,mul_one] at hcnt
         simp only [count_cons,count_replicate,show (1 : ℕ)≠ k by omega,↓reduceIte,add_zero]
         omega
       · have hflt:(Finset.univ.filter (fun p:Fin k × Fin 3 => oL x (φ p)=m)).card=0:=by
           rw [card_eq_zero,filter_eq_empty_iff]
           rintro ⟨i,j⟩ _;rcases hfin3 j with rfl | rfl | rfl
           · rw [hoL_x0];exact Ne.symm hmk
           · rw [hoL_x1];exact Ne.symm hmk
           · rw [hoL_x2];exact Ne.symm hm1
         rw [hflt] at hcnt;simp only [count_cons,count_replicate,hmk,Ne.symm hm1,↓reduceIte,add_zero]
         have hm_pos:1≤ m:=by omega
         nlinarith only [hcnt,hm_pos]
 have hfz:fullCycleType z=4::ₘ2::ₘMultiset.replicate (k - 2) 3:=by
   have hoL_z_any : ∀ p:Fin k × Fin 3,
       oL z (φ p)=if zIdx p=f0 then 4 else if zIdx p=flast then 2 else 3:=fun p => by
     have hsc:z.SameCycle (φ (zIdx p,j0)) (φ p):=(hsc_congr Zp _ _).mpr ((hZp_sc_iff _ _).mpr (by simp [zIdx]))
     rw [← _b hsc,hoL_z_idx]
   have hcnt_idx : ∀ i:Fin k,(Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=i)).card =
       if i=f0 then 4 else if i=flast then 2 else 3:=fun i => by
     have h1:=hoL_z_idx i;rw [hoL_congr] at h1;rw [← h1];congr 1;ext p;simp [hZp_sc_iff,zIdx,eq_comm]
   apply Multiset.ext.mpr;intro m
   by_cases hm:m=0
   · subst hm;simp only [count_cons,count_replicate,show (0 : ℕ)≠ 4 by decide,
       show (0 : ℕ)≠ 2 by decide,show (3 : ℕ)≠ 0 by decide,↓reduceIte,add_zero]
     exact count_eq_zero.mpr (fun h => by
       rcases _d h with ⟨u,hu⟩;have:=_be z u;omega)
   · have hcnt:=_q z m
     have hcard_m:(Finset.univ.filter (fun w:Fin (k * 3) => oL z w=m)).card =
         (Finset.univ.filter (fun p:Fin k × Fin 3 => oL z (φ p)=m)).card:=by
       have h:=card_map (s:=Finset.univ.filter (fun p:Fin k × Fin 3 => oL z (φ p)=m)) φ.toEmbedding;rw [← h];congr 1;ext w;simp only [mem_filter,mem_univ,true_and,mem_map,Equiv.coe_toEmbedding]
       exact ⟨fun hw => ⟨φ.symm w,by simpa using hw,φ.apply_symm_apply w⟩,fun ⟨p,hp,hpe⟩ => hpe ▸ hp⟩
     rw [hcard_m] at hcnt
     by_cases hm4:m=4
     · subst hm4
       have hflt:Finset.univ.filter (fun p:Fin k × Fin 3 => oL z (φ p)=4) =
           Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=f0):=by
         ext p;rw [mem_filter,mem_filter,hoL_z_any];split_ifs with h1 h2 <;> simp [h1]
       rw [hflt,hcnt_idx f0,if_pos rfl] at hcnt
       simp only [count_cons,count_replicate,↓reduceIte,show (4 : ℕ)≠ 2 by decide,
         show (3 : ℕ)≠ 4 by decide,add_zero];omega
     · by_cases hm2:m=2
       · subst hm2
         have hflt:Finset.univ.filter (fun p:Fin k × Fin 3 => oL z (φ p)=2) =
             Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=flast):=by
           ext p;rw [mem_filter,mem_filter,hoL_z_any]
           split_ifs with h1 h2
           · simp [h1,hflast_ne0.symm]
           · simp [h2]
           · simp [h2]
         rw [hflt,hcnt_idx flast,if_neg hflast_ne0,if_pos rfl] at hcnt
         simp only [count_cons,count_replicate,show (2 : ℕ)≠ 4 by decide,
           ↓reduceIte,show (3 : ℕ)≠ 2 by decide,add_zero];omega
       · by_cases hm3:m=3
         · subst hm3
           have htot:(Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=f0)).card +
               (Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=flast)).card +
               (Finset.univ.filter (fun p:Fin k × Fin 3 => oL z (φ p)=3)).card=k * 3:=by
             have hdisj1:Disjoint (Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=f0))
                 (Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=flast)) :=
               Finset.disjoint_filter.mpr (fun p _ h1 h2 => hflast_ne0 (h2.symm.trans h1))
             have hdisj2:Disjoint (Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=f0) ∪
                 Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=flast))
                 (Finset.univ.filter (fun p:Fin k × Fin 3 => oL z (φ p)=3)) :=
               disjoint_left.mpr (fun p hp1 hp2 => by
                 rw [mem_filter] at hp2;rw [hoL_z_any] at hp2
                 rcases mem_union.mp hp1 with h | h <;> rw [mem_filter] at h
                 · rw [if_pos h.2] at hp2;omega
                 · rw [if_neg (h.2.symm ▸ hflast_ne0),if_pos h.2] at hp2;omega)
             rw [← card_union_of_disjoint hdisj1,← card_union_of_disjoint hdisj2]
             have huniv:Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=f0) ∪
                 Finset.univ.filter (fun p:Fin k × Fin 3 => zIdx p=flast) ∪
                 Finset.univ.filter (fun p:Fin k × Fin 3 => oL z (φ p)=3)=Finset.univ:=by
               ext p;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true,hoL_z_any]
               by_cases h1:zIdx p=f0;exact Or.inl (Or.inl h1)
               by_cases h2:zIdx p=flast;exact Or.inl (Or.inr h2)
               exact Or.inr (by rw [if_neg h1,if_neg h2])
             rw [huniv,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
           rw [hcnt_idx f0,if_pos rfl,hcnt_idx flast,if_neg hflast_ne0,if_pos rfl] at htot
           simp only [count_cons,count_replicate,show (3 : ℕ)≠ 4 by decide,
             show (3 : ℕ)≠ 2 by decide,↓reduceIte,add_zero]
           omega
         · have hflt:(Finset.univ.filter (fun p:Fin k × Fin 3 => oL z (φ p)=m)).card=0:=by
             rw [card_eq_zero,filter_eq_empty_iff]
             intro p _;rw [hoL_z_any];split_ifs <;> omega
           rw [hflt] at hcnt;simp only [count_cons,count_replicate,hm4,hm2,Ne.symm hm3,↓reduceIte,add_zero]
           have hm_pos:1≤ m:=by omega
           nlinarith only [hcnt,hm_pos]

 let uZ4_f1 := φ (f1,j2);let uZ4_f2 := φ (f0,j2);let uZ2_f1 := φ (f0,j1);let uZ2_f2 := φ (flast,j0)
 let u3_f1:Fin (k - 2)→ Fin (k * 3):=fun i => φ (⟨i.val+2,by omega⟩,j2)
 let u3_f2:Fin (k - 2)→ Fin (k * 3):=fun i => φ (⟨i.val+1,by omega⟩,j0)
 have hy_eval : ∀ p,y (φ p) = φ (Yp p):=fun p => by simp [y]
 have hy_41:Yp (f1,j2)=(f1,j0):=by simp [Yp,hf1_ne0,j0,j1,j2]
 have hy_42:Yp (f0,j2)=(f0,j1):=by simp [Yp,j0,j1,j2]
 have hy_21:Yp (f0,j1)=(f0,j0):=by simp [Yp,j0,j1,j2]
 have hy_22:Yp (flast,j0)=(flast,j1):=by simp [Yp,hflast_ne0,j0,j1,j2]
 have hz_41:zIdx (f1,j2)=f0:=by simp [zIdx,hf1_ne0,j0,j1,j2,hpred1]
 have hz_42:zIdx (f0,j2)=f0:=by simp [zIdx,j0,j1,j2]
 have hz_21:zIdx (f0,j1)=flast:=by simp [zIdx,j0,j1]
 have hz_22:zIdx (flast,j0)=flast:=by simp [zIdx,j0]
 have hoL_z_any : ∀ p:Fin k × Fin 3,
     oL z (φ p)=if zIdx p=f0 then 4 else if zIdx p=flast then 2 else 3:=fun p => by
   have hsc:z.SameCycle (φ (zIdx p,j0)) (φ p):=(hsc_congr Zp _ _).mpr ((hZp_sc_iff _ _).mpr (by simp [zIdx,j0]))
   rw [← _b hsc,hoL_z_idx]
 refine ⟨x,y,z,uZ4_f1,uZ4_f2,uZ2_f1,uZ2_f2,u3_f1,u3_f2,hxyz,htr,hfx,hfy,hfz,
   by rw [hoL_z_any,hz_41,if_pos rfl],
   by rw [hoL_z_any,hz_42,if_pos rfl],
   (hsc_congr Zp _ _).mpr ((hZp_sc_iff _ _).mpr (by rw [hz_42,hz_41])),
   by rw [hoL_z_any,hz_21,if_neg hflast_ne0,if_pos rfl],
   by rw [hoL_z_any,hz_22,if_neg hflast_ne0,if_pos rfl],
   (hsc_congr Zp _ _).mpr ((hZp_sc_iff _ _).mpr (by rw [hz_22,hz_21])),
   fun h => hflast_ne0 (by have:=(hZp_sc_iff _ _).mp ((hsc_congr Zp _ _).mp h);rw [hz_41,hz_21] at this;exact this.symm),
   by rw [hy_eval,hy_41,hoL_x0],
   by rw [hy_eval,hy_42,hoL_x1],
   fun h => by rw [hy_eval,hy_41,hy_eval,hy_42,hsc_congr,hXp_sc0] at h;exact absurd h (by decide),
   by rw [hy_eval,hy_41,hy_eval,hy_21,hsc_congr,hXp_sc0],
   by rw [hy_eval,hy_42,hy_eval,hy_22,hsc_congr,hXp_sc1],?_,?_⟩
 · intro i
   have hi1_ne0:(⟨i.val+1,by omega⟩:Fin k)≠ f0:=fun h => by have:=congrArg Fin.val h;dsimp [f0] at this;omega
   have hi1_nel:(⟨i.val+1,by omega⟩:Fin k)≠ flast:=fun h => by have:=congrArg Fin.val h;dsimp [flast] at this;omega
   have hi2_ne0:(⟨i.val+2,by omega⟩:Fin k)≠ f0:=fun h => by have:=congrArg Fin.val h;dsimp [f0] at this;omega
   have hpred_i2:predK ⟨i.val+2,by omega⟩=⟨i.val+1,by omega⟩:=Fin.ext (by
     dsimp [predK];rw [show i.val+2+k - 1=(i.val+1)+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)])
   have hz1:zIdx (⟨i.val+2,by omega⟩,j2)=⟨i.val+1,by omega⟩:=by
     simp [zIdx,j0,j1,j2,hi2_ne0,hpred_i2]
   have hz2:zIdx (⟨i.val+1,by omega⟩,j0)=⟨i.val+1,by omega⟩:=by simp [zIdx,j0]
   have hy1:Yp (⟨i.val+2,by omega⟩,j2)=(⟨i.val+2,by omega⟩,j0):=by simp [Yp,hi2_ne0,j0,j1,j2]
   have hy2:Yp (⟨i.val+1,by omega⟩,j0)=(⟨i.val+1,by omega⟩,j1):=by simp [Yp,hi1_ne0,j0,j1,j2]
   refine ⟨by rw [hoL_z_any,hz1,if_neg hi1_ne0,if_neg hi1_nel],
     by rw [hoL_z_any,hz2,if_neg hi1_ne0,if_neg hi1_nel],
     (hsc_congr Zp _ _).mpr ((hZp_sc_iff _ _).mpr (by rw [hz2,hz1])),
     fun h => hi1_ne0 (by have:=(hZp_sc_iff _ _).mp ((hsc_congr Zp _ _).mp h);rw [hz_41,hz1] at this;exact this.symm),
     fun h => hi1_nel (by have:=(hZp_sc_iff _ _).mp ((hsc_congr Zp _ _).mp h);rw [hz_21,hz1] at this;exact this.symm),
     by rw [hy_eval,hy_41,hy_eval,hy1,hsc_congr,hXp_sc0],
     by rw [hy_eval,hy_42,hy_eval,hy2,hsc_congr,hXp_sc1]⟩
 · intro i j hij hsc
   have hi2_ne0:(⟨i.val+2,by omega⟩:Fin k)≠ f0:=fun h => by have:=congrArg Fin.val h;dsimp [f0] at this;omega
   have hj2_ne0:(⟨j.val+2,by omega⟩:Fin k)≠ f0:=fun h => by have:=congrArg Fin.val h;dsimp [f0] at this;omega
   have hpi:predK ⟨i.val+2,by omega⟩=⟨i.val+1,by omega⟩:=Fin.ext (by
     dsimp [predK];rw [show i.val+2+k - 1=(i.val+1)+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)])
   have hpj:predK ⟨j.val+2,by omega⟩=⟨j.val+1,by omega⟩:=Fin.ext (by
     dsimp [predK];rw [show j.val+2+k - 1=(j.val+1)+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)])
   have h:=(hZp_sc_iff _ _).mp ((hsc_congr Zp _ _).mp hsc)
   simp only [zIdx,show j2≠ j0 by decide,hi2_ne0,hj2_ne0,↓reduceIte,hpi,hpj] at h
   exact hij (Fin.ext (by have:=congrArg Fin.val h;dsimp only at this;omega))

private lemma _az (k : ℕ) (hk:2≤ k) (L:List (ℕ × ℕ)) (hLk:L.length≤ k - 2) :
   ∃ (x y z:Perm (Fin (k * 3+(L.map (fun p => p.1+p.2)).sum * 3)))
     (uZ4_f1 uZ4_f2 uZ2_f1 uZ2_f2:Fin (k * 3+(L.map (fun p => p.1+p.2)).sum * 3)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(k+(L.map Prod.fst).sum)::ₘ(k+(L.map Prod.snd).sum) ::ₘ
       Multiset.replicate (k+(L.map (fun p => p.1+p.2)).sum * 2) 1 ∧
     fullCycleType y=Multiset.replicate (k+(L.map (fun p => p.1+p.2)).sum) 3 ∧
     fullCycleType z=4::ₘ2::ₘ((L.map (fun p => (1+p.1+p.2) * 3):Multiset ℕ) +
       Multiset.replicate (k - 2 - L.length) 3) ∧
     oL z uZ4_f1=4∧oL z uZ4_f2=4∧z.SameCycle uZ4_f2 uZ4_f1 ∧
     oL z uZ2_f1=2∧oL z uZ2_f2=2∧z.SameCycle uZ2_f2 uZ2_f1 ∧
     ¬ z.SameCycle uZ4_f1 uZ2_f1 ∧
     oL x (y uZ4_f1)=k+(L.map Prod.fst).sum ∧
     oL x (y uZ4_f2)=k+(L.map Prod.snd).sum ∧
     ¬ x.SameCycle (y uZ4_f1) (y uZ4_f2) ∧
     x.SameCycle (y uZ4_f1) (y uZ2_f1)∧x.SameCycle (y uZ4_f2) (y uZ2_f2):=by
 suffices hinv : ∀ (L:List (ℕ × ℕ)) (hLk:L.length≤ k - 2),
     ∃ (x y z:Perm (Fin (k * 3+(L.map (fun p => p.1+p.2)).sum * 3)))
       (uZ4_f1 uZ4_f2 uZ2_f1 uZ2_f2:Fin (k * 3+(L.map (fun p => p.1+p.2)).sum * 3))
       (u3_f1 u3_f2:Fin (k - 2)→ Fin (k * 3+(L.map (fun p => p.1+p.2)).sum * 3)),
       x * y * z=1∧Transitive x y z ∧
       fullCycleType x=(k+(L.map Prod.fst).sum)::ₘ(k+(L.map Prod.snd).sum) ::ₘ
         Multiset.replicate (k+(L.map (fun p => p.1+p.2)).sum * 2) 1 ∧
       fullCycleType y=Multiset.replicate (k+(L.map (fun p => p.1+p.2)).sum) 3 ∧
       fullCycleType z=4::ₘ2::ₘ((L.map (fun p => (1+p.1+p.2) * 3):Multiset ℕ) +
         Multiset.replicate (k - 2 - L.length) 3) ∧
       oL z uZ4_f1=4∧oL z uZ4_f2=4∧z.SameCycle uZ4_f2 uZ4_f1 ∧
       oL z uZ2_f1=2∧oL z uZ2_f2=2∧z.SameCycle uZ2_f2 uZ2_f1 ∧
       ¬ z.SameCycle uZ4_f1 uZ2_f1 ∧
       oL x (y uZ4_f1)=k+(L.map Prod.fst).sum ∧
       oL x (y uZ4_f2)=k+(L.map Prod.snd).sum ∧
       ¬ x.SameCycle (y uZ4_f1) (y uZ4_f2) ∧
       x.SameCycle (y uZ4_f1) (y uZ2_f1)∧x.SameCycle (y uZ4_f2) (y uZ2_f2) ∧
       (∀ i:Fin (k - 2),L.length≤ i.val →
         oL z (u3_f1 i)=3∧oL z (u3_f2 i)=3∧z.SameCycle (u3_f2 i) (u3_f1 i) ∧
         ¬ z.SameCycle uZ4_f1 (u3_f1 i) ∧ ¬ z.SameCycle uZ2_f1 (u3_f1 i) ∧
         x.SameCycle (y uZ4_f1) (y (u3_f1 i))∧x.SameCycle (y uZ4_f2) (y (u3_f2 i))) ∧
       (∀ i j:Fin (k - 2),L.length≤ i.val→ L.length≤ j.val→ i≠ j →
         ¬ z.SameCycle (u3_f1 i) (u3_f1 j)) by
   rcases hinv L hLk with ⟨x,y,z,u41,u42,u21,u22,_,_,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,_,_⟩;exact ⟨x,y,z,u41,u42,u21,u22,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩
 intro L;induction L with
 | nil =>
   intro _;simp only [List.map_nil,List.sum_nil,zero_mul,add_zero,List.length_nil,Nat.sub_zero,Multiset.coe_nil,zero_add];rcases _bH k hk with ⟨x,y,z,u41,u42,u21,u22,u31,u32,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩
   exact ⟨x,y,z,u41,u42,u21,u22,u31,u32,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,
     fun i _ => h18 i,fun i j _ _ hij => h19 i j hij⟩
 | cons hd tl ih =>
   intro hLk;rcases hd with ⟨r1,r2⟩
   have htl_k:tl.length≤ k - 2:=by simp only [length_cons] at hLk;omega
   let n:=tl.length;let S:=(tl.map (fun p => p.1+p.2)).sum;let S1:=(tl.map Prod.fst).sum;let S2:=(tl.map Prod.snd).sum;let d0:=k * 3+S * 3
   rcases ih htl_k with ⟨x0,y0,z0,u41,u42,u21,u22,u31,u32,hxyz0,htr0,hfx0,hfy0,hfz0,
     h41,h42,h4sc,h21,h22,h2sc,h42disj,hx41,hx42,hnx4,hx421,hx422,htrk0,hdz0⟩
   let idx:Fin (k - 2):=⟨n,by simp only [length_cons] at hLk;omega⟩
   have hidx_t:=htrk0 idx le_rfl
   have hfz0_sp:fullCycleType z0=3::ₘ(4::ₘ2::ₘ((tl.map (fun p => (1+p.1+p.2) * 3):Multiset ℕ) +
       Multiset.replicate (k - 2 - (n+1)) 3)):=by
     rw [hfz0]
     have hrep:Multiset.replicate (k - 2 - n) 3=3::ₘMultiset.replicate (k - 2 - (n+1)) 3:=by
       rw [← replicate_succ];congr 1;clear * - hLk n;simp only [length_cons] at hLk;omega
     rw [hrep];simp only [← singleton_add];abel

   have hstep1 : ∃ (x1 y1 z1:Perm (Fin (d0+r1 * 3)))
       (v41 v42 v21 v22:Fin (d0+r1 * 3)) (v31 v32:Fin (k - 2)→ Fin (d0+r1 * 3)),
       x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
       fullCycleType x1=(k+S1+r1)::ₘ(k+S2)::ₘMultiset.replicate (k+S * 2+r1 * 2) 1 ∧
       fullCycleType y1=Multiset.replicate (k+S+r1) 3 ∧
       fullCycleType z1=((1+r1) * 3)::ₘ(4::ₘ2::ₘ((tl.map (fun p => (1+p.1+p.2) * 3):Multiset ℕ) +
         Multiset.replicate (k - 2 - (n+1)) 3)) ∧
       oL z1 (v32 idx)=(1+r1) * 3∧oL x1 (y1 (v32 idx))=k+S2 ∧
       ¬ z1.SameCycle (v32 idx) v41 ∧ ¬ z1.SameCycle (v32 idx) v42 ∧
       ¬ z1.SameCycle (v32 idx) v21 ∧ ¬ z1.SameCycle (v32 idx) v22 ∧
       x1.SameCycle (y1 (v32 idx)) (y1 v42) ∧
       oL z1 v41=4∧oL z1 v42=4∧z1.SameCycle v42 v41 ∧
       oL z1 v21=2∧oL z1 v22=2∧z1.SameCycle v22 v21 ∧
       ¬ z1.SameCycle v41 v21 ∧
       oL x1 (y1 v41)=k+S1+r1∧oL x1 (y1 v42)=k+S2 ∧
       ¬ x1.SameCycle (y1 v41) (y1 v42) ∧
       x1.SameCycle (y1 v41) (y1 v21)∧x1.SameCycle (y1 v42) (y1 v22) ∧
       (∀ i:Fin (k - 2),n+1≤ i.val →
         oL z1 (v31 i)=3∧oL z1 (v32 i)=3∧z1.SameCycle (v32 i) (v31 i) ∧
         ¬ z1.SameCycle v41 (v31 i) ∧ ¬ z1.SameCycle v21 (v31 i) ∧
         ¬ z1.SameCycle (v32 idx) (v31 i) ∧ ¬ z1.SameCycle (v32 idx) (v32 i) ∧
         x1.SameCycle (y1 v41) (y1 (v31 i))∧x1.SameCycle (y1 v42) (y1 (v32 i))) ∧
       (∀ i j:Fin (k - 2),n+1≤ i.val→ n+1≤ j.val→ i≠ j →
         ¬ z1.SameCycle (v31 i) (v31 j)):=by
     by_cases hr1:r1=0
     · subst hr1;simp only [zero_mul,add_zero]
       refine ⟨x0,y0,z0,u41,u42,u21,u22,u31,u32,hxyz0,htr0,hfx0,hfy0,by simpa using hfz0_sp,
         by simpa using hidx_t.2.1,by rw [← _b hidx_t.2.2.2.2.2.2,hx42],
         fun h => hidx_t.2.2.2.1 (h.symm.trans hidx_t.2.2.1),
         fun h => hidx_t.2.2.2.1 (h4sc.symm.trans (h.symm.trans hidx_t.2.2.1)),
         fun h => hidx_t.2.2.2.2.1 (h.symm.trans hidx_t.2.2.1),
         fun h => hidx_t.2.2.2.2.1 (h2sc.symm.trans (h.symm.trans hidx_t.2.2.1)),
         hidx_t.2.2.2.2.2.2.symm,
         h41,h42,h4sc,h21,h22,h2sc,h42disj,hx41,hx42,hnx4,hx421,hx422,?_,?_⟩
       · intro i hi;have hti:=htrk0 i (by omega)
         have hne:idx≠ i:=fun h => by have:=congrArg Fin.val h;dsimp [idx] at this;omega
         have hdz:=hdz0 idx i le_rfl (by omega) hne
         exact ⟨hti.1,hti.2.1,hti.2.2.1,hti.2.2.2.1,hti.2.2.2.2.1,
           fun h => hdz (hidx_t.2.2.1.symm.trans h),
           fun h => hdz (hidx_t.2.2.1.symm.trans (h.trans hti.2.2.1)),
           hti.2.2.2.2.2.1,hti.2.2.2.2.2.2⟩
       · intro i j hi hj hij;exact hdz0 i j (by omega) (by omega) hij
     · have hfx0_sw:fullCycleType x0=(k+S2)::ₘ(k+S1)::ₘMultiset.replicate (k+S * 2) 1:=by
         rw [hfx0,cons_swap]
       have hstar:=_Z r1 3 (by omega) (by omega)
       rcases _j x0 y0 z0 (u31 idx) hxyz0 htr0 hfx0_sw hfy0 hfz0_sp
           hidx_t.1 (by rw [← _b hidx_t.2.2.2.2.2.1,hx41]) hstar with
         ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,hzsc1,hznsc1,hzoL_o,hzoL_s,hxoL_o,hxoL_s,hxsc1,_,_⟩
       let emb:Fin d0→ Fin (d0+r1 * 3):=fun u => finSumFinEquiv (Sum.inl u)
       have hcard_r1:(Multiset.replicate r1 3).card+(0:Multiset ℕ).card=r1:=by simp
       have hsub_r1:r1 * 3 - r1=r1 * 2:=by omega
       rw [hcard_r1,hsub_r1,cons_swap] at hfx1;rw [← replicate_add] at hfy1
       rw [add_zero,show 3+r1 * 3=(1+r1) * 3 by ring] at hfz1
       have hnz_41 : ¬ z0.SameCycle (u31 idx) u41:=fun h => hidx_t.2.2.2.1 h.symm;have hnz_42 : ¬ z0.SameCycle (u31 idx) u42:=fun h => hidx_t.2.2.2.1 (h4sc.symm.trans h.symm);have hnz_21 : ¬ z0.SameCycle (u31 idx) u21:=fun h => hidx_t.2.2.2.2.1 h.symm;have hnz_22 : ¬ z0.SameCycle (u31 idx) u22:=fun h => hidx_t.2.2.2.2.1 (h2sc.symm.trans h.symm);have hnx_42 : ¬ x0.SameCycle (y0 (u31 idx)) (y0 u42):=fun h => hnx4 (hidx_t.2.2.2.2.2.1.trans h)
       have hnx_idx2 : ¬ x0.SameCycle (y0 (u31 idx)) (y0 (u32 idx)):=fun h =>
         hnx4 (hidx_t.2.2.2.2.2.1.trans (h.trans hidx_t.2.2.2.2.2.2.symm))
       have hgt_3:3 < (1+r1) * 3:=by omega
       have hne_z : ∀ w:Fin d0,¬ z0.SameCycle (u31 idx) w→ oL z0 w≤ 4 →
           ¬ z1.SameCycle (emb (u32 idx)) (emb w):=fun w hnw hle hsc => by
         have h1:=(hzsc1 _ _ hidx_t.2.2.1).symm.trans hsc;have ho:=_b h1;rw [hzoL_s (u31 idx) (SameCycle.refl _ _),hzoL_o w hnw] at ho
         have:6≤ (1+r1) * 3:=by omega
         omega
       refine ⟨x1,y1,z1,emb u41,emb u42,emb u21,emb u22,fun i => emb (u31 i),fun i => emb (u32 i),
         hxyz1,htr1,hfx1,hfy1,hfz1,
         (hzoL_s (u32 idx) hidx_t.2.2.1.symm).trans (by ring),
         (hxoL_o (u32 idx) hnx_idx2).1.trans (by rw [← _b hidx_t.2.2.2.2.2.2,hx42]),
         hne_z u41 hnz_41 (by omega),hne_z u42 hnz_42 (by omega),
         hne_z u21 hnz_21 (by omega),hne_z u22 hnz_22 (by omega),
         hxsc1 _ _ hidx_t.2.2.2.2.2.2.symm,
         (hzoL_o u41 hnz_41).trans h41,(hzoL_o u42 hnz_42).trans h42,hzsc1 _ _ h4sc,
         (hzoL_o u21 hnz_21).trans h21,(hzoL_o u22 hnz_22).trans h22,hzsc1 _ _ h2sc,
         hznsc1 _ _ hnz_41 hnz_21 h42disj,
         (hxoL_s u41 hidx_t.2.2.2.2.2.1.symm).1.trans (by rw [hcard_r1]),
         (hxoL_o u42 hnx_42).1.trans hx42,
         fun h => (hxoL_o u42 hnx_42).2 ((hxoL_s u41 hidx_t.2.2.2.2.2.1.symm).2.trans h),
         hxsc1 _ _ hx421,hxsc1 _ _ hx422,?_,?_⟩
       · intro i hi;have hti:=htrk0 i (by omega)
         have hne:idx≠ i:=fun h => by have:=congrArg Fin.val h;dsimp [idx] at this;omega
         have hdz1 : ¬ z0.SameCycle (u31 idx) (u31 i):=hdz0 idx i le_rfl (by omega) hne
         have hdz2 : ¬ z0.SameCycle (u31 idx) (u32 i):=fun h => hdz1 (h.trans hti.2.2.1)
         exact ⟨(hzoL_o (u31 i) hdz1).trans hti.1,(hzoL_o (u32 i) hdz2).trans hti.2.1,
           hzsc1 _ _ hti.2.2.1,
           hznsc1 _ _ hnz_41 hdz1 hti.2.2.2.1,hznsc1 _ _ hnz_21 hdz1 hti.2.2.2.2.1,
           hne_z (u31 i) hdz1 (by omega),hne_z (u32 i) hdz2 (by omega),
           hxsc1 _ _ hti.2.2.2.2.2.1,hxsc1 _ _ hti.2.2.2.2.2.2⟩
       · intro i j hi hj hij
         have hnei:idx≠ i:=fun h => by have:=congrArg Fin.val h;dsimp [idx] at this;omega
         have hnej:idx≠ j:=fun h => by have:=congrArg Fin.val h;dsimp [idx] at this;omega
         exact hznsc1 _ _ (hdz0 idx i le_rfl (by omega) hnei) (hdz0 idx j le_rfl (by omega) hnej)
           (hdz0 i j (by omega) (by omega) hij)

   rcases hstep1 with ⟨x1,y1,z1,v41,v42,v21,v22,v31,v32,hxyz1,htr1,hfx1,hfy1,hfz1,
     hzu1,hxu1,hnz41,hnz42,hnz21,hnz22,hxs42,h41_1,h42_1,h4sc_1,h21_1,h22_1,h2sc_1,h42d_1,
     hx41_1,hx42_1,hnx4_1,hx421_1,hx422_1,htrk1,hdz1⟩
   have hdim_eq:d0+r1 * 3+r2 * 3=k * 3+((r1+r2)+S) * 3:=by dsimp [d0];ring
   have hfin_cast : ∀ {dA dB : ℕ} (h:dA=dB),
       (∃ (x y z:Perm (Fin dA)) (w41 w42 w21 w22:Fin dA) (w31 w32:Fin (k - 2)→ Fin dA),
         x * y * z=1∧Transitive x y z ∧
         fullCycleType x=(k+(r1+S1))::ₘ(k+(r2+S2))::ₘMultiset.replicate (k+((r1+r2)+S) * 2) 1 ∧
         fullCycleType y=Multiset.replicate (k+((r1+r2)+S)) 3 ∧
         fullCycleType z=4::ₘ2::ₘ(((1+r1+r2) * 3)::ₘ(tl.map (fun p => (1+p.1+p.2) * 3):Multiset ℕ) +
           Multiset.replicate (k - 2 - (n+1)) 3) ∧
         oL z w41=4∧oL z w42=4∧z.SameCycle w42 w41 ∧
         oL z w21=2∧oL z w22=2∧z.SameCycle w22 w21 ∧ ¬ z.SameCycle w41 w21 ∧
         oL x (y w41)=k+(r1+S1)∧oL x (y w42)=k+(r2+S2) ∧ ¬ x.SameCycle (y w41) (y w42) ∧
         x.SameCycle (y w41) (y w21)∧x.SameCycle (y w42) (y w22) ∧
         (∀ i:Fin (k - 2),n+1≤ i.val →
           oL z (w31 i)=3∧oL z (w32 i)=3∧z.SameCycle (w32 i) (w31 i) ∧
           ¬ z.SameCycle w41 (w31 i) ∧ ¬ z.SameCycle w21 (w31 i) ∧
           x.SameCycle (y w41) (y (w31 i))∧x.SameCycle (y w42) (y (w32 i))) ∧
         (∀ i j:Fin (k - 2),n+1≤ i.val→ n+1≤ j.val→ i≠ j→ ¬ z.SameCycle (w31 i) (w31 j))) →
       (∃ (x y z:Perm (Fin dB)) (w41 w42 w21 w22:Fin dB) (w31 w32:Fin (k - 2)→ Fin dB),
         x * y * z=1∧Transitive x y z ∧
         fullCycleType x=(k+(r1+S1))::ₘ(k+(r2+S2))::ₘMultiset.replicate (k+((r1+r2)+S) * 2) 1 ∧
         fullCycleType y=Multiset.replicate (k+((r1+r2)+S)) 3 ∧
         fullCycleType z=4::ₘ2::ₘ(((1+r1+r2) * 3)::ₘ(tl.map (fun p => (1+p.1+p.2) * 3):Multiset ℕ) +
           Multiset.replicate (k - 2 - (n+1)) 3) ∧
         oL z w41=4∧oL z w42=4∧z.SameCycle w42 w41 ∧
         oL z w21=2∧oL z w22=2∧z.SameCycle w22 w21 ∧ ¬ z.SameCycle w41 w21 ∧
         oL x (y w41)=k+(r1+S1)∧oL x (y w42)=k+(r2+S2) ∧ ¬ x.SameCycle (y w41) (y w42) ∧
         x.SameCycle (y w41) (y w21)∧x.SameCycle (y w42) (y w22) ∧
         (∀ i:Fin (k - 2),n+1≤ i.val →
           oL z (w31 i)=3∧oL z (w32 i)=3∧z.SameCycle (w32 i) (w31 i) ∧
           ¬ z.SameCycle w41 (w31 i) ∧ ¬ z.SameCycle w21 (w31 i) ∧
           x.SameCycle (y w41) (y (w31 i))∧x.SameCycle (y w42) (y (w32 i))) ∧
         (∀ i j:Fin (k - 2),n+1≤ i.val→ n+1≤ j.val→ i≠ j→ ¬ z.SameCycle (w31 i) (w31 j))):=by
     intro dA dB h;subst h;exact id
   simp only [List.map_cons,List.sum_cons,length_cons,_bA];apply hfin_cast hdim_eq
   by_cases hr2:r2=0
   · subst hr2;simp only [add_zero]
     refine ⟨x1,y1,z1,v41,v42,v21,v22,v31,v32,hxyz1,htr1,
       by rw [hfx1];congr 1;omega;congr 1;omega;congr 1;ring,
       by rw [hfy1];congr 1;omega,
       by rw [hfz1];simp only [← singleton_add];abel,
       h41_1,h42_1,h4sc_1,h21_1,h22_1,h2sc_1,h42d_1,
       by rw [hx41_1];omega,by rw [hx42_1];omega,hnx4_1,hx421_1,hx422_1,
       fun i hi => by have h:=htrk1 i hi;exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2⟩,
       hdz1⟩
   · have hstar:=_Z r2 3 (by omega) (by omega)
     rcases _j x1 y1 z1 (v32 idx) hxyz1 htr1 hfx1 hfy1 hfz1 hzu1 hxu1 hstar with
       ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,hzsc2,hznsc2,hzoL_o,_,hxoL_o,hxoL_s,hxsc2,_,_⟩
     let emb:Fin (d0+r1 * 3)→ Fin (d0+r1 * 3+r2 * 3):=fun u => finSumFinEquiv (Sum.inl u)
     have hcard_r2:(Multiset.replicate r2 3).card+(0:Multiset ℕ).card=r2:=by simp
     have hsub_r2:r2 * 3 - r2=r2 * 2:=by omega
     rw [hcard_r2,hsub_r2] at hfx2;rw [← replicate_add] at hfy2;have hnx_41 : ¬ x1.SameCycle (y1 (v32 idx)) (y1 v41):=fun h => hnx4_1 (h.symm.trans hxs42)
     refine ⟨x2,y2,z2,emb v41,emb v42,emb v21,emb v22,fun i => emb (v31 i),fun i => emb (v32 i),
       hxyz2,htr2,
       by rw [hfx2];congr 1;omega;congr 1;omega;congr 1;ring,
       by rw [hfy2];congr 1;omega,
       by rw [hfz2,add_zero,show (1+r1) * 3+r2 * 3=(1+r1+r2) * 3 by ring];simp only [← singleton_add];abel,
       (hzoL_o v41 hnz41).trans h41_1,(hzoL_o v42 hnz42).trans h42_1,hzsc2 _ _ h4sc_1,
       (hzoL_o v21 hnz21).trans h21_1,(hzoL_o v22 hnz22).trans h22_1,hzsc2 _ _ h2sc_1,
       hznsc2 _ _ hnz41 hnz21 h42d_1,
       ((hxoL_o v41 hnx_41).1.trans hx41_1).trans (by omega),
       ((hxoL_s v42 hxs42).1.trans (by rw [hcard_r2])).trans (by omega),
       fun h => (hxoL_o v41 hnx_41).2 ((hxoL_s v42 hxs42).2.trans h.symm),
       hxsc2 _ _ hx421_1,hxsc2 _ _ hx422_1,?_,?_⟩
     · intro i hi;have hti:=htrk1 i hi
       exact ⟨(hzoL_o (v31 i) hti.2.2.2.2.2.1).trans hti.1,(hzoL_o (v32 i) hti.2.2.2.2.2.2.1).trans hti.2.1,
         hzsc2 _ _ hti.2.2.1,hznsc2 _ _ hnz41 hti.2.2.2.2.2.1 hti.2.2.2.1,
         hznsc2 _ _ hnz21 hti.2.2.2.2.2.1 hti.2.2.2.2.1,
         hxsc2 _ _ hti.2.2.2.2.2.2.2.1,hxsc2 _ _ hti.2.2.2.2.2.2.2.2⟩
     · intro i j hi hj hij;exact hznsc2 _ _ (htrk1 i hi).2.2.2.2.2.1 (htrk1 j hj).2.2.2.2.2.1 (hdz1 i j hi hj hij)

private lemma _bW :
   ∃ (x y z:Perm (Fin 6)) (uY2 uZ4 uZ2:Fin 6),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=3::ₘ2::ₘMultiset.replicate 1 1 ∧
     fullCycleType y=2::ₘ1::ₘ{3} ∧
     fullCycleType z=4::ₘ{2} ∧
     oL y uY2=2∧oL z uZ4=4∧oL z uZ2=2 ∧
     oL x (y uY2)=3∧oL x (y uZ4)=3∧oL x (y uZ2)=2 ∧
     x.SameCycle (y uY2) (y uZ4) ∧ ¬ x.SameCycle (y uY2) (y uZ2):=by
 let x:Perm (Fin 6) :=
   { toFun:=fun i => match i with | 0 => 5 | 1 => 1 | 2 => 0 | 3 => 4 | 4 => 3 | 5 => 2
     invFun:=fun i => match i with | 0 => 2 | 1 => 1 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 0
     left_inv:=by decide
     right_inv:=by decide }
 let y:Perm (Fin 6) :=
   { toFun:=fun i => match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 5 | 5 => 4
     invFun:=fun i => match i with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 5 | 5 => 4
     left_inv:=by decide
     right_inv:=by decide }
 let z:Perm (Fin 6) :=
   { toFun:=fun i => match i with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 0
     invFun:=fun i => match i with | 0 => 5 | 1 => 0 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 3
     left_inv:=by decide
     right_inv:=by decide }
 have hxyz:x * y * z=1:=by decide
 have htr:Transitive x y z:=by
   have h0 : ∀ a:Fin 6,∃ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin 6))),g 0=a:=by
     intro a
     have hx:x ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin 6))):=subset_closure (by simp)
     have hz:z ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin 6))):=subset_closure (by simp)
     fin_cases a
     · exact ⟨1,Subgroup.one_mem _,rfl⟩
     · exact ⟨z,hz,by decide⟩
     · exact ⟨x * x,Subgroup.mul_mem _ hx hx,by decide⟩
     · exact ⟨z * z,Subgroup.mul_mem _ hz hz,by decide⟩
     · exact ⟨z * (x * x),Subgroup.mul_mem _ hz (Subgroup.mul_mem _ hx hx),by decide⟩
     · exact ⟨x,hx,by decide⟩
   intro a b;rcases h0 a with ⟨ga,hga,ha⟩;rcases h0 b with ⟨gb,hgb,hb⟩;refine ⟨gb * ga⁻¹,Subgroup.mul_mem _ hgb (Subgroup.inv_mem _ hga),?_⟩;rw [Perm.mul_apply,← ha,_M,hb]
 have hsc_x:x.SameCycle (y 4) (y 0):=⟨2,by decide⟩
 have hnx : ¬ x.SameCycle (y 4) (y 2):=by
   rintro ⟨n,hn⟩
   have hinv : ∀ (r : ℤ),(x ^ r) (y 4)=0∨(x ^ r) (y 4)=5∨(x ^ r) (y 4)=2:=by
     intro r;induction r using Int.induction_on with
     | zero => right;left;decide
     | succ k ih =>
       rw [show (k : ℤ)+1=1+(k : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       rcases ih with h | h | h <;> rw [h]
       · right;left;decide
       · right;right;decide
       · left;decide
     | pred k ih =>
       rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       rcases ih with h | h | h <;> rw [h]
       · right;right;decide
       · left;decide
       · right;left;decide
   have h:=hinv n;rw [hn] at h
   rcases h with h | h | h <;> exact absurd h (by decide)
 have hoL_fin : ∀ (p:Perm (Fin 6)) (m : ℕ) (hm:0 < m) (_:p ^ m=1) (a:Fin 6),
     oL p a=(Finset.univ.filter (fun b:Fin 6 => ∃ r:Fin m,(p ^ r.val) a=b)).card:=by
   intro p m hm hpm a;rw [oL];congr 1;ext b;simp only [_t,mem_filter,mem_univ,true_and];constructor
   · rintro ⟨n,hn⟩
     have hq:=Int.emod_add_mul_ediv n m
     have hm0:0≤ n % (m : ℤ):=Int.emod_nonneg n (by omega)
     have hmlt:n % (m : ℤ) < (m : ℤ):=Int.emod_lt_of_pos n (by omega)
     let r : ℕ := (n % (m : ℤ)).toNat;have hr_eq:(r : ℤ)=n % (m : ℤ):=Int.toNat_of_nonneg hm0
     have hr_lt:r < m:=by omega
     have hp_eq:p ^ n=p ^ r:=by
       conv_lhs => rw [← hq,zpow_add,zpow_mul,zpow_natCast,hpm,one_zpow,mul_one,← hr_eq,zpow_natCast]
     exact ⟨⟨r,hr_lt⟩,by rw [← hp_eq];exact hn⟩
   · rintro ⟨r,hr⟩;exact ⟨r.val,by simpa using hr⟩
 have hx6:x ^ 6=1:=by decide
 have hy6:y ^ 6=1:=by decide
 have hz4:z ^ 4=1:=by decide
 have ho_x : ∀ i:Fin 6,oL x i=match i with | 0 => 3 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 2 | 5 => 3:=fun i => by
   fin_cases i <;> (rw [hoL_fin x 6 (by decide) hx6];decide)
 have ho_y : ∀ i:Fin 6,oL y i=match i with | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 2:=fun i => by
   fin_cases i <;> (rw [hoL_fin y 6 (by decide) hy6];decide)
 have ho_z : ∀ i:Fin 6,oL z i=match i with | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 4 | 4 => 2 | 5 => 4:=fun i => by
   fin_cases i <;> (rw [hoL_fin z 4 (by decide) hz4];decide)
 have hfx:fullCycleType x=3::ₘ2::ₘMultiset.replicate 1 1:=by
   let fx:Fin 6→ ℕ := fun w => match w with | 0 => 3 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 2 | 5 => 3
   apply Multiset.ext.mpr;intro m
   by_cases hm:m=0
   · subst hm
     exact (count_eq_zero.mpr (fun h => by
       rcases _d h with ⟨u,hu⟩;have:=_be x u;omega)).trans (by decide)
   · have hcnt:=_q x m
     have h1:(Finset.univ.filter (fun w:Fin 6 => oL x w=m)).card =
         (Finset.univ.filter (fun w:Fin 6 => fx w=m)).card:=by
       simp only [fx,ho_x]
     rw [h1] at hcnt
     by_cases hm3:m=3
     · subst hm3;have hc:(Finset.univ.filter (fun w:Fin 6 => fx w=3)).card=3:=by decide
       rw [hc] at hcnt;rw [show Multiset.count 3 (3::ₘ2::ₘMultiset.replicate 1 1)=1 by decide];omega
     by_cases hm2:m=2
     · subst hm2;have hc:(Finset.univ.filter (fun w:Fin 6 => fx w=2)).card=2:=by decide
       rw [hc] at hcnt;rw [show Multiset.count 2 (3::ₘ2::ₘMultiset.replicate 1 1)=1 by decide];omega
     by_cases hm1:m=1
     · subst hm1;have hc:(Finset.univ.filter (fun w:Fin 6 => fx w=1)).card=1:=by decide
       rw [hc] at hcnt;rw [show Multiset.count 1 (3::ₘ2::ₘMultiset.replicate 1 1)=1 by decide];omega
     have hz:(Finset.univ.filter (fun w:Fin 6 => fx w=m)).card=0:=by
       rw [card_eq_zero,filter_eq_empty_iff];intro w _;fin_cases w <;> simp only [fx] <;> omega
     rw [hz] at hcnt
     have hc0:Multiset.count m (3::ₘ2::ₘMultiset.replicate 1 1)=0 :=
       count_eq_zero.mpr (by simp only [mem_cons,mem_replicate];omega)
     rw [hc0];have hm_pos:1≤ m:=by omega
     nlinarith only [hcnt,hm_pos]
 have hfy:fullCycleType y=2::ₘ1::ₘ{3}:=by
   let fy:Fin 6→ ℕ := fun w => match w with | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 2
   apply Multiset.ext.mpr;intro m
   by_cases hm:m=0
   · subst hm
     exact (count_eq_zero.mpr (fun h => by
       rcases _d h with ⟨u,hu⟩;have:=_be y u;omega)).trans (by decide)
   · have hcnt:=_q y m
     have h1:(Finset.univ.filter (fun w:Fin 6 => oL y w=m)).card =
         (Finset.univ.filter (fun w:Fin 6 => fy w=m)).card:=by
       simp only [fy,ho_y]
     rw [h1] at hcnt
     by_cases hm3:m=3
     · subst hm3;have hc:(Finset.univ.filter (fun w:Fin 6 => fy w=3)).card=3:=by decide
       rw [hc] at hcnt;rw [show Multiset.count 3 (2::ₘ1::ₘ({3}:Multiset ℕ))=1 by decide];omega
     by_cases hm2:m=2
     · subst hm2;have hc:(Finset.univ.filter (fun w:Fin 6 => fy w=2)).card=2:=by decide
       rw [hc] at hcnt;rw [show Multiset.count 2 (2::ₘ1::ₘ({3}:Multiset ℕ))=1 by decide];omega
     by_cases hm1:m=1
     · subst hm1;have hc:(Finset.univ.filter (fun w:Fin 6 => fy w=1)).card=1:=by decide
       rw [hc] at hcnt;rw [show Multiset.count 1 (2::ₘ1::ₘ({3}:Multiset ℕ))=1 by decide];omega
     have hz:(Finset.univ.filter (fun w:Fin 6 => fy w=m)).card=0:=by
       rw [card_eq_zero,filter_eq_empty_iff];intro w _;fin_cases w <;> simp only [fy] <;> omega
     rw [hz] at hcnt
     have hc0:Multiset.count m (2::ₘ1::ₘ({3}:Multiset ℕ))=0 :=
       count_eq_zero.mpr (by simp only [mem_cons,mem_singleton];omega)
     rw [hc0];have hm_pos:1≤ m:=by omega
     nlinarith only [hcnt,hm_pos]
 have hfz:fullCycleType z=4::ₘ{2}:=by
   let fz:Fin 6→ ℕ := fun w => match w with | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 4 | 4 => 2 | 5 => 4
   apply Multiset.ext.mpr;intro m
   by_cases hm:m=0
   · subst hm
     exact (count_eq_zero.mpr (fun h => by
       rcases _d h with ⟨u,hu⟩;have:=_be z u;omega)).trans (by decide)
   · have hcnt:=_q z m
     have h1:(Finset.univ.filter (fun w:Fin 6 => oL z w=m)).card =
         (Finset.univ.filter (fun w:Fin 6 => fz w=m)).card:=by
       simp only [fz,ho_z]
     rw [h1] at hcnt
     by_cases hm4:m=4
     · subst hm4;have hc:(Finset.univ.filter (fun w:Fin 6 => fz w=4)).card=4:=by decide
       rw [hc] at hcnt;rw [show Multiset.count 4 (4::ₘ({2}:Multiset ℕ))=1 by decide];omega
     by_cases hm2:m=2
     · subst hm2;have hc:(Finset.univ.filter (fun w:Fin 6 => fz w=2)).card=2:=by decide
       rw [hc] at hcnt;rw [show Multiset.count 2 (4::ₘ({2}:Multiset ℕ))=1 by decide];omega
     have hz:(Finset.univ.filter (fun w:Fin 6 => fz w=m)).card=0:=by
       rw [card_eq_zero,filter_eq_empty_iff];intro w _;fin_cases w <;> simp only [fz] <;> omega
     rw [hz] at hcnt
     have hc0:Multiset.count m (4::ₘ({2}:Multiset ℕ))=0 :=
       count_eq_zero.mpr (by simp only [mem_cons,mem_singleton];omega)
     rw [hc0];have hm_pos:1≤ m:=by omega
     nlinarith only [hcnt,hm_pos]
 exact ⟨x,y,z,4,0,2,hxyz,htr,hfx,hfy,hfz,ho_y 4,ho_z 0,ho_z 2,
   by rw [show y 4=5 by decide,ho_x],
   by rw [show y 0=0 by decide,ho_x],
   by rw [show y 2=3 by decide,ho_x],hsc_x,hnx⟩

private lemma _aJ {d p q s w v rB rC : ℕ} {Lb Lc:List ℕ}
   (hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hrB2:2≤ rB) (hrB_w:rB≤ w) (hrC2:2≤ rC) (hrC_v:rC≤ v)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+rB+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 5)
   (hLb_pos:1≤ Lb.length) (hLc_pos:1≤ Lc.length) :
   ((1+_f Lc (p - 2 - min Lb.length (p - 2))≤ w+_e Lb (min Lb.length (p - 2))) ∧
     (p≤ w+_e Lb (min Lb.length (p - 2))) ∧
     (1+_f Lc (p - 2 - min Lb.length (p - 2))≤ d - q)) ∧
   ((2+_f Lb (max 0 (p - 2 - Lc.length))≤ (v - 1)+_e Lc (p - 2 - max 0 (p - 2 - Lc.length))) ∧
     (2+_f Lb (max 0 (p - 2 - Lc.length))≤ d - q) ∧
     (p≤ (v - 1)+_e Lc (p - 2 - max 0 (p - 2 - Lc.length)))):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1
 have hLb_ge2:2 * Lb.length≤ Lb.sum:=by simpa [_e] using _w hLb2 (k:=Lb.length) le_rfl
 have hLc_ge2:2 * Lc.length≤ Lc.sum:=by simpa [_e] using _w hLc2 (k:=Lc.length) le_rfl
 constructor
 · by_cases hhiB:p - 2≤ Lb.length
   · rw [Nat.min_eq_right hhiB,Nat.sub_self];have hmin0:_f Lc 0=0:=rfl;have hmax:=_w hLb2 (k:=p - 2) hhiB
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [Nat.min_eq_left (by omega)]
     have hmax_all:_e Lb Lb.length=Lb.sum:=by simp [_e]
     set j:=p - 2 - Lb.length
     have hcompl:=_n Lc (k:=j) (by omega)
     have hmax_c:=_w hLc2 (k:=Lc.length - j) (by omega)
     have hmin_half:2 * _f Lc j≤ Lc.sum:=by
       have h1:=_L hsort_c (k:=j) (by omega)
       have h2:=_aW Lc (show j≤ Lc.length - j by omega);omega
     rw [hmax_all];exact ⟨by omega,by omega,by omega⟩
 · by_cases hloC:p - 2≤ Lc.length
   · rw [show max 0 (p - 2 - Lc.length)=0 by omega,Nat.sub_zero]
     have hmin0:_f Lb 0=0:=rfl;have hmax:=_w hLc2 (k:=p - 2) hloC
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [show max 0 (p - 2 - Lc.length)=p - 2 - Lc.length by omega,
       show p - 2 - (p - 2 - Lc.length)=Lc.length by omega]
     have hmax_all:_e Lc Lc.length=Lc.sum:=by simp [_e]
     set lo:=p - 2 - Lc.length
     have hcompl:=_n Lb (k:=lo) (by omega)
     have hmax_b:=_w hLb2 (k:=Lb.length - lo) (by omega)
     have hmin_half:2 * _f Lb lo≤ Lb.sum:=by
       have h1:=_L hsort_b (k:=lo) (by omega)
       have h2:=_aW Lb (show lo≤ Lb.length - lo by omega);omega
     rw [hmax_all];exact ⟨by omega,by omega,by omega⟩

private lemma _aK {d p q s w v rB rC k2 : ℕ} {Lb Lc:List ℕ}
   (_hsort_b:Lb.Pairwise (· ≤ ·)) (hsort_c:Lc.Pairwise (· ≤ ·))
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hw3:3≤ w) (hv3:3≤ v) (hrB2:2≤ rB) (hrB_w:rB≤ w) (hrC2:2≤ rC) (hrC_v:rC≤ v)
   (hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ w) (hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v)
   (hLb_sum:1+w+rB+Lb.sum=d) (hLc_sum:v+rC+Lc.sum=d)
   (hBC:Lb.length+Lc.length=p+q - 5)
   (hk2_lt:k2 < Lb.length) (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ Lc.length)
   (hj2_p:w+_e Lb k2 < 1+_f Lc (p - 2 - k2))
   (_hj2_q:(v - 1)+_e Lc (p - 2 - k2 - 1) < 2+_f Lb (k2+1))
   (hQ_extra:Lc.length < q - 2→ rC+2≤ w+rB+_e Lb (p - 3)) :
   ((1+_f Lc (q - 2 - min Lb.length (q - 2))≤ w+_e Lb (min Lb.length (q - 2))) ∧
     (q≤ w+_e Lb (min Lb.length (q - 2))) ∧
     (1+_f Lc (q - 2 - min Lb.length (q - 2))≤ d - p)) ∧
   ((2+_f Lb (max 0 (q - 2 - Lc.length))≤ (v - 1)+_e Lc (q - 2 - max 0 (q - 2 - Lc.length))) ∧
     (2+_f Lb (max 0 (q - 2 - Lc.length))≤ d - p) ∧
     (q≤ (v - 1)+_e Lc (q - 2 - max 0 (q - 2 - Lc.length)))):=by
 have hLb2 : ∀ x ∈ Lb,2≤ x:=fun x hx => (hLb_bd x hx).1;have hLc2 : ∀ y ∈ Lc,2≤ y:=fun y hy => (hLc_bd y hy).1;have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx => (hLb_bd x hx).2;have hLc_le : ∀ y ∈ Lc,y≤ v:=fun y hy => (hLc_bd y hy).2
 have hLb_ge2:2 * Lb.length≤ Lb.sum:=by simpa [_e] using _w hLb2 (k:=Lb.length) le_rfl
 have hLc_ge2:2 * Lc.length≤ Lc.sum:=by simpa [_e] using _w hLc2 (k:=Lc.length) le_rfl
 constructor
 · by_cases hhiB:q - 2≤ Lb.length
   · rw [Nat.min_eq_right hhiB,Nat.sub_self];have hmin0:_f Lc 0=0:=rfl;have hmax:=_w hLb2 (k:=q - 2) hhiB
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [Nat.min_eq_left (by omega)]
     have hmax_all:_e Lb Lb.length=Lb.sum:=by simp [_e]
     set j:=q - 2 - Lb.length
     have hcompl:=_n Lc (k:=j) (by omega)
     have hrem:Lc.length - j=p - 3:=by omega
     rw [hrem] at hcompl
     have hmax_c_2:=_w hLc2 (k:=p - 3) (by omega)
     have hstep_c:_f Lc (p - 2 - k2)≤ _e Lc (p - 2 - k2 - 1)+v:=by
       have h:=_a4 hsort_c (k:=p - 2 - k2 - 1) (by omega) hLc_le
       rwa [show p - 2 - k2 - 1+1=p - 2 - k2 by omega] at h
     have hmono_c:=_aW Lc (show p - 2 - k2 - 1≤ p - 3 by omega)

     have hmin_c_2:=_ap hLc2 (k:=j) (by omega)
     rw [hmax_all]
     exact ⟨by omega,by omega,by omega⟩
 · by_cases hloC:q - 2≤ Lc.length
   · rw [show max 0 (q - 2 - Lc.length)=0 by omega,Nat.sub_zero]
     have hmin0:_f Lb 0=0:=rfl;have hmax:=_w hLc2 (k:=q - 2) hloC
     rw [hmin0];exact ⟨by omega,by omega,by omega⟩
   · rw [show max 0 (q - 2 - Lc.length)=q - 2 - Lc.length by omega,
       show q - 2 - (q - 2 - Lc.length)=Lc.length by omega]
     have hmax_all:_e Lc Lc.length=Lc.sum:=by simp [_e]
     set lo:=q - 2 - Lc.length
     have hcompl:=_n Lb (k:=lo) (by omega)
     have hrem:Lb.length - lo=p - 3:=by omega
     rw [hrem] at hcompl
     have hmax_b_2:=_w hLb2 (k:=p - 3) (by omega)
     have hmin_b_2:=_ap hLb2 (k:=lo) (by omega)
     have hq_ok:=hQ_extra (by omega)
     rw [hmax_all]

     exact ⟨by omega,by omega,by omega⟩

private lemma _aB {d f1 f2 s v b0 rC k : ℕ} {Bp Cp:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hv4:4≤ v) (hb0_2:2≤ b0) (hb0_3:b0≤ 3) (hrC_bd:2≤ rC∧rC≤ v)
   (hb0_ndvd : ¬ (b0 ∣ rC))
   (hBp_all : ∀ x ∈ Bp,x=b0) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+3+b0+Bp.sum=d) (hC_sum:v+rC+Cp.sum=d)
   (hBC:Bp.card+Cp.card+2=f1+f2 - 3)
   (hk_le_B:k≤ Bp.card) (hk_f:k≤ f1 - 2) (hkc_le_C:f1 - 2 - k≤ Cp.card)
   (heq:3+_e (Bp.sort (· ≤ ·)) k=(v - 1)+_e (Cp.sort (· ≤ ·)) (f1 - 2 - k))
   (hT_le:3+_e (Bp.sort (· ≤ ·)) k≤ d - f2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘ({b0}+Bp) ∧
     fullCycleType z=v::ₘ({rC}+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp.sort (· ≤ ·)
 set Lc:=Cp.sort (· ≤ ·)
 set kc:=f1 - 2 - k
 have hLb_len:Lb.length=Bp.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp.card:=length_sort (· ≤ ·)
 have hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ 3:=fun x hx => by rw [hBp_all x hx];omega
 have hnodiv : ∀ g : ℕ,2≤ g→ g ∣ b0→ g ∣ rC→ False:=fun g hg2 hgb hgr => by
   have hgb_eq:g=b0:=by
     have hle:=Nat.le_of_dvd (by omega) hgb
     rcases (show b0=2∨b0=3 by omega) with rfl | rfl
     · omega
     · have:g=2∨g=3:=by omega
       rcases this with rfl | rfl;omega;rfl
   exact hb0_ndvd (hgb_eq ▸ hgr)
 have hBC':Bp.card+Cp.card+({b0}:Multiset ℕ).card+({rC}:Multiset ℕ).card=f1+f2 - 3:=by
   simp;omega
 set T:=3+_e Lb k;have hT_eq:T=(v - 1)+_e Lc kc:=heq;have hT_df2:T≤ d - f2:=hT_le;rcases _ac Bp k hk_le_B with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,_⟩;rcases _ac Cp kc hkc_le_C with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,_⟩;change B1.sum=_e Lb k at hB1s;change C1.sum=_e Lc kc at hC1s;set B2:=({b0}:Multiset ℕ)+B2_rem;set C2:=({rC}:Multiset ℕ)+C2_rem
 have hB2_sum:B2.sum=d - T - 1:=by
   have h1:=congrArg Multiset.sum hBsp;simp only [sum_add] at h1
   have h2:B2.sum=b0+B2_rem.sum:=by simp [B2]
   clear * - h1 h2 hB_sum hB1s T;omega
 have hC2_sum:C2.sum=d - T - 1:=by
   have h1:=congrArg Multiset.sum hCsp;simp only [sum_add] at h1
   have h2:C2.sum=rC+C2_rem.sum:=by simp [C2]
   clear * - h1 h2 hC_sum hC1s hT_eq hv4;omega
 have hB2_all : ∀ x ∈ B2,x=b0:=fun x hx => by
   rcases mem_add.mp hx with h1 | h2
   · exact mem_singleton.mp h1
   · exact hBp_all x (hBsp ▸ mem_add.mpr (Or.inr h2))
 have hB2_rep:B2=Multiset.replicate B2.card b0:=eq_replicate.mpr ⟨rfl,hB2_all⟩
 have hB2_mul:B2.sum=B2.card * b0:=by
   conv_lhs => rw [hB2_rep]
   rw [sum_replicate,smul_eq_mul]
 have hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v:=fun y hy => by
   rcases mem_add.mp hy with h1 | h2
   · rw [mem_singleton.mp h1];exact hrC_bd
   · exact hCp_bd y (hCsp ▸ mem_add.mpr (Or.inr h2))
 have hB2_ge2:2≤ B2.card:=by
   have hpos:1≤ B2.card:=by simp [B2]
   by_contra hlt;have h1:B2.card=1:=by omega
   have hBs:B2.sum=b0:=by rw [hB2_mul,h1,one_mul]
   have hrC_in:rC ∈ C2:=mem_add.mpr (Or.inl (mem_singleton_self _));have hrC_ne:rC≠ b0:=fun h => hb0_ndvd (h ▸ dvd_rfl)
   have hrC_le:rC≤ b0:=by have:=le_sum_of_mem hrC_in;clear * - this hB2_sum hC2_sum hBs;omega
   have h32:b0=3∧rC=2:=by clear * - hb0_2 hb0_3 hrC_bd hrC_ne hrC_le;omega
   have her_s:(C2.erase rC).sum=1:=by
     have hce:=congrArg Multiset.sum (cons_erase hrC_in);simp only [sum_cons] at hce;clear * - hce hB2_sum hC2_sum hBs h32;omega
   have her_ne:C2.erase rC≠ 0:=by intro h0;rw [h0,Multiset.sum_zero] at her_s;omega
   rcases exists_mem_of_ne_zero her_ne with ⟨y0,hy0⟩;have h2:=(hC2_bd y0 (mem_of_mem_erase hy0)).1;have hle:=le_sum_of_mem hy0;clear * - h2 hle her_s;omega
 have hC2_ge2:2≤ C2.card:=by
   have hpos:1≤ C2.card:=by simp [C2]
   by_contra hlt;have h1:C2.card=1:=by omega
   have h0:C2_rem=0:=Multiset.card_eq_zero.mp (by simp only [C2,card_add,card_singleton] at h1;omega)
   have hCs:C2.sum=rC:=by simp [C2,h0]
   exact hb0_ndvd ⟨B2.card,by rw [mul_comm,← hB2_mul];clear * - hB2_sum hC2_sum hCs;omega⟩
 have hmt_edge:=_aI (w:=3) (v:=v) (b0:=b0) (A:=B2.card)
   (r1:=b0) (r2:=rC) (C2:=C2) le_rfl (by clear * - hv4;omega) (by clear * - hv4;omega)
   hb0_2 hb0_3 hB2_ge2 hC2_ge2 hC2_bd
   (by clear * - hB2_sum hC2_sum hB2_mul;omega)
   (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - hB2_ge2;omega,rfl⟩)))
   (mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self _)))))
   (fun g hg2 h1 h2 _ => hnodiv g hg2 h1 h2)
 rcases hmt_edge with ⟨t,ht1,htw,h2t,hE⟩;rw [← hB2_rep] at hE
 have h2b:=_w (L:=Lb) (k:=k)
   (fun x hx => (hBp_bd x ((mem_sort (· ≤ ·)).mp hx)).1) (by clear * - hLb_len hk_le_B;omega)
 have h2c:=_w (L:=Lc) (k:=kc)
   (fun y hy => (hCp_bd y ((mem_sort (· ≤ ·)).mp hy)).1) (by clear * - hLc_len hkc_le_C kc;omega)
 have hd1_f1:f1≤ T - t:=by clear * - h2b h2c hT_eq h2t hf1 hk_f hv4 T kc;omega
 exact _an (d1:=T - t) (w1:=3 - (t+1)) (v1:=v - (t+1))
   (w2:=t+1) (v2:=t+1) hf1 hf2 hd_eq hBp_bd hCp_bd hBC' hBsp hCsp hB1c hC1c hk_f
   (by clear * - ht1 htw;omega) (by clear * - ht1 htw hv4;omega) (by clear * - ht1 htw hv4;omega)
   (by clear * - ht1 htw;omega) (by clear * - ht1 htw hv4;omega)
   (by clear * - ht1 htw hB1s T;omega) (by clear * - ht1 htw hv4 hC1s hT_eq;omega)
   hd1_f1 (by clear * - hT_df2 hf2;omega)
   (_af (by clear * - hB2_mul hB2_sum hT_df2 hf2 ht1 htw T;omega) hE)

private lemma _R {d f1 f2 s v b0 rC k : ℕ} {Bp Cp:Multiset ℕ}
   (hf1:3≤ f1) (hf2:3≤ f2) (hd_eq:f1+f2+s=d)
   (hv4:4≤ v) (hb0_2:2≤ b0) (hb0_3:b0≤ 3) (hrC_bd:2≤ rC∧rC≤ v)
   (hb0_ndvd : ¬ (b0 ∣ rC))
   (hBp_all : ∀ x ∈ Bp,x=b0) (hCp_bd : ∀ y ∈ Cp,2≤ y∧y≤ v)
   (hB_sum:1+3+b0+Bp.sum=d) (hC_sum:v+rC+Cp.sum=d)
   (hBC:Bp.card+Cp.card+2=f1+f2 - 3)
   (hk_le_B:k≤ Bp.card) (hk_f:k≤ f1 - 2) (hkc_le_C:f1 - 2 - k≤ Cp.card)
   (hov:max (max (2+_f (Bp.sort (· ≤ ·)) k) (1+_f (Cp.sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
     min (min (3+_e (Bp.sort (· ≤ ·)) k) ((v - 1)+_e (Cp.sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘ({b0}+Bp) ∧
     fullCycleType z=v::ₘ({rC}+Cp) ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp.sort (· ≤ ·)
 set Lc:=Cp.sort (· ≤ ·)
 set kc:=f1 - 2 - k
 have hov':max (max (2+_f Lb k) (1+_f Lc kc)) f1 ≤
     min (min (3+_e Lb k) ((v - 1)+_e Lc kc)) (d - f2):=hov
 have hLb_len:Lb.length=Bp.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=Cp.card:=length_sort (· ≤ ·)
 have hBp_bd : ∀ x ∈ Bp,2≤ x∧x≤ 3:=fun x hx => by rw [hBp_all x hx];omega
 have hnodiv : ∀ g : ℕ,2≤ g→ g ∣ b0→ g ∣ rC→ False:=fun g hg2 hgb hgr => by
   have hgb_eq:g=b0:=by
     have hle:=Nat.le_of_dvd (by omega) hgb
     rcases (show b0=2∨b0=3 by omega) with rfl | rfl
     · omega
     · have:g=2∨g=3:=by omega
       rcases this with rfl | rfl;omega;rfl
   exact hb0_ndvd (hgb_eq ▸ hgr)
 have hB_sum':1+3+({b0}:Multiset ℕ).sum+Bp.sum=d:=by simp;omega
 have hC_sum':v+({rC}:Multiset ℕ).sum+Cp.sum=d:=by simp;omega
 have hBC':Bp.card+Cp.card+({b0}:Multiset ℕ).card+({rC}:Multiset ℕ).card=f1+f2 - 3:=by
   simp;omega
 have hmin_le:min (3+_e Lb k) ((v - 1)+_e Lc kc)+f2+1≤ d:=by
   have hcomp_b:=_n Lb (k:=Lb.length - k) (by omega)
   rw [show Lb.length - (Lb.length - k)=k by omega] at hcomp_b
   have hcomp_c:=_n Lc (k:=Lc.length - kc) (by omega)
   rw [show Lc.length - (Lc.length - kc)=kc by omega] at hcomp_c
   have h2b:=_ap (L:=Lb) (k:=Lb.length - k)
     (fun x hx => (hBp_bd x ((mem_sort (· ≤ ·)).mp hx)).1) (by omega)
   have h2c:=_ap (L:=Lc) (k:=Lc.length - kc)
     (fun y hy => (hCp_bd y ((mem_sort (· ≤ ·)).mp hy)).1) (by omega)
   have hLb_s:Lb.sum=Bp.sum:=by rw [← sum_coe,sort_eq]
   have hLc_s:Lc.sum=Cp.sum:=by rw [← sum_coe,sort_eq]
   have hres5:5≤ b0+rC:=by
     by_contra hlt;have:b0=2∧rC=2:=by omega
     exact hb0_ndvd (by rw [this.1,this.2])
   clear * - hcomp_b hcomp_c h2b h2c hLb_s hLc_s hres5 hB_sum hC_sum hBC hLb_len hLc_len hk_le_B hk_f hkc_le_C hf1 hf2 hv4 kc;omega
 rcases lt_trichotomy (3+_e Lb k) ((v - 1)+_e Lc kc) with hlt | heq | hgt
 · rcases _ac Bp k hk_le_B with ⟨B1,B2_rem,hBsp,hB1c,hB1s,_,_⟩;change B1.sum=_e Lb k at hB1s
   exact _b5 hf1 hf2 hd_eq le_rfl (by clear * - hv4;omega)
     (fun x hx => by rw [mem_singleton.mp hx];omega)
     (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd.1)
     hBp_bd hCp_bd hB_sum' hC_sum' hBC' hBsp hB1c hk_f hkc_le_C (by simp)
     (by clear * - hB1s hlt hmin_le;omega)
     (by change 1+_f Lc kc≤ 3+B1.sum;clear * - hov' hB1s;omega)
     (by clear * - hov' hB1s;omega)
     (by change 3+B1.sum < (v - 1)+_e Lc kc;clear * - hlt hB1s;omega)
     (fun C2_rem v2 hC2le hv2 hC2s hC2c => by
       have hB2le:B2_rem≤ Bp:=hBsp ▸ le_add_left _ _
       have hB2c:B2_rem.card=Bp.card - k:=by
         have:=congrArg Multiset.card hBsp;simp only [card_add,hB1c] at this;clear * - this;omega
       have hB2s:B2_rem.sum+B1.sum=Bp.sum:=by
         have:=congrArg Multiset.sum hBsp;simp only [sum_add] at this;clear * - this;omega
       have hcard_eq:(({b0}:Multiset ℕ)+B2_rem).card+(({rC}:Multiset ℕ)+C2_rem).card=f2 - 1:=by
         simp only [card_add,card_singleton,hB2c,hC2c];clear * - hBC hk_le_B hk_f hkc_le_C hf1 hf2;omega
       have hcomm:({b0}+B2_rem)+((v2 - 1)::ₘ({rC}+C2_rem)) =
           (Int.natAbs ((1 : ℤ) - (v2 : ℤ)))::ₘ(({b0}+B2_rem)+({rC}+C2_rem)):=by
         rw [show Int.natAbs ((1 : ℤ) - (v2 : ℤ))=v2 - 1 by clear * - hv2;omega];simp only [← singleton_add];abel
       rw [hcomm,← hcard_eq]
       have hgb:=_aw (d:=d - (3+B1.sum)) (w:=1) (v:=v2) (r1:=b0) (r2:=rC)
         (br:={b0}+B2_rem) (cr:={rC}+C2_rem) (by clear * - hv2;omega)
         (mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_singleton_self _)))))
         (mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self _)))))
         (fun x hx => by
           rcases mem_add.mp hx with hb | hc
           · rcases mem_add.mp hb with hr | hm
             · rw [mem_singleton.mp hr];exact hb0_2
             · exact (hBp_bd x (mem_of_le hB2le hm)).1
           · rcases mem_add.mp hc with hr | hm
             · rw [mem_singleton.mp hr];exact hrC_bd.1
             · exact (hCp_bd x (mem_of_le hC2le hm)).1)
         (by simp only [sum_add,sum_singleton];clear * - hB_sum hB2s;omega)
         (by simp only [sum_add,sum_singleton] at hC2s ⊢;clear * - hC2s;omega)
         (fun g hg2 h1 h2 _ => hnodiv g hg2 h1 h2)
       rwa [Nat.min_eq_left (by clear * - hv2;omega:1≤ v2)] at hgb)
 · exact _aB hf1 hf2 hd_eq hv4 hb0_2 hb0_3 hrC_bd hb0_ndvd
     hBp_all hCp_bd hB_sum hC_sum hBC hk_le_B hk_f hkc_le_C heq
     (by change 3+_e Lb k≤ d - f2;clear * - hmin_le heq;omega)
 · rcases _ac Cp kc hkc_le_C with ⟨C1,C2_rem,hCsp,hC1c,hC1s,_,_⟩;change C1.sum=_e Lc kc at hC1s
   exact _b4 hf1 hf2 hd_eq le_rfl (by clear * - hv4;omega)
     (fun x hx => by rw [mem_singleton.mp hx];omega)
     (fun y hy => by rw [mem_singleton.mp hy];exact hrC_bd.1)
     hBp_bd hCp_bd hB_sum' hC_sum' hBC' hCsp hk_le_B hk_f hC1c (by simp)
     (by clear * - hC1s hgt hmin_le;omega)
     (by change 2+_f Lb k≤ (v - 1)+C1.sum;clear * - hov' hC1s;omega)
     (by clear * - hov' hC1s;omega)
     (by change (v - 1)+C1.sum < 3+_e Lb k;clear * - hgt hC1s;omega)
     (fun B2_rem w2 hB2le hw2 _hw2_le hB2s hB2c => by
       have hC2le:C2_rem≤ Cp:=hCsp ▸ le_add_left _ _
       have hC2c:C2_rem.card=Cp.card - kc:=by
         have:=congrArg Multiset.card hCsp;simp only [card_add,hC1c] at this;clear * - this kc;omega
       have hC2s:C2_rem.sum+C1.sum=Cp.sum:=by
         have:=congrArg Multiset.sum hCsp;simp only [sum_add] at this;clear * - this;omega
       have hcard_eq:(({b0}:Multiset ℕ)+B2_rem).card+(({rC}:Multiset ℕ)+C2_rem).card=f2 - 1:=by
         simp only [card_add,card_singleton,hB2c,hC2c];clear * - hBC hk_le_B hk_f hkc_le_C hf1 hf2 kc;omega
       have hcomm:((w2 - 1)::ₘ({b0}+B2_rem))+({rC}+C2_rem) =
           (Int.natAbs ((w2 : ℤ) - (1 : ℤ)))::ₘ(({b0}+B2_rem)+({rC}+C2_rem)):=by
         rw [show Int.natAbs ((w2 : ℤ) - (1 : ℤ))=w2 - 1 by clear * - hw2;omega];simp only [← singleton_add];abel
       rw [hcomm,← hcard_eq]
       have hgb:=_aw (d:=d - ((v - 1)+C1.sum)) (w:=w2) (v:=1) (r1:=b0) (r2:=rC)
         (br:={b0}+B2_rem) (cr:={rC}+C2_rem) (by clear * - hw2;omega)
         (mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_singleton_self _)))))
         (mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self _)))))
         (fun x hx => by
           rcases mem_add.mp hx with hb | hc
           · rcases mem_add.mp hb with hr | hm
             · rw [mem_singleton.mp hr];exact hb0_2
             · exact (hBp_bd x (mem_of_le hB2le hm)).1
           · rcases mem_add.mp hc with hr | hm
             · rw [mem_singleton.mp hr];exact hrC_bd.1
             · exact (hCp_bd x (mem_of_le hC2le hm)).1)
         (by simp only [sum_add,sum_singleton] at hB2s ⊢;clear * - hB2s;omega)
         (by simp only [sum_add,sum_singleton];clear * - hC_sum hC2s hv4;omega)
         (fun g hg2 h1 h2 _ => hnodiv g hg2 h1 h2)
       rwa [Nat.min_eq_right (by clear * - hw2;omega:1≤ w2)] at hgb)

private lemma _at {L:List ℕ} {c : ℕ} (h : ∀ x ∈ L,x=c) :
   L.sum=L.length * c:=by
 induction L with
 | nil => simp
 | cons a tl ih =>
   simp only [List.sum_cons,length_cons,Nat.add_mul,one_mul];have ha:=h a (List.mem_cons.mpr (Or.inl rfl));have ht:=ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)));omega

private lemma _W {L:List ℕ} {c k : ℕ} (h : ∀ x ∈ L,x=c) (hk:k≤ L.length) :
   _f L k=k * c:=by
 rw [_f,_at (fun x hx => h x (List.mem_of_mem_take hx)),
   List.length_take_of_le hk]

private lemma _V {L:List ℕ} {c k : ℕ} (h : ∀ x ∈ L,x=c) (hk:k≤ L.length) :
   _e L k=k * c:=by
 rw [_e,_at (fun x hx => h x (List.mem_of_mem_drop hx)),
   length_drop,show L.length - (L.length - k)=k by omega]

private lemma _bo {d p q s v A t m r j : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hd_eq:p+q+s=d)
   (hB_tot:3::ₘBp0=Multiset.replicate A 3) (hd_A:d=1+3 * A)
   (hC_sum:v+Cp0.sum=d) (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hA_card:A=Bp0.card+1)
   (ht1:1≤ t) (hv_eq:v=3 * t+2)
   (hCp_sp:Cp0=Multiset.replicate (3 * m+1) v+Multiset.replicate r (3 * t))
   (hjm:j≤ m) (hp_eq:p=t+2+j * (v+3)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0∧x * y * z=1∧Transitive x y z:=by
 rcases _bH 2 le_rfl with ⟨x0,y0,z0,u41,u42,u21,u22,_,_,hxyz0,htr0,hfx0,hfy0,hfz0,
   h41,h42,h4sc,h21,h22,h2sc,h42d,hx41,hx42,hnx4,hx421,hx422,_,_⟩
 simp only [Nat.sub_self,replicate_zero] at hfz0
 have hA_eq:A=(3 * m+2+r) * t+2 * m+1:=by
   have hcs:=congrArg Multiset.sum hCp_sp;simp only [sum_add,sum_replicate,smul_eq_mul] at hcs;nlinarith only [hd_A,hC_sum,hcs,hv_eq]
 have hq_eq:q=t+2+(m - j) * (v+3)+r * (t+1):=by
   have hcc:=congrArg Multiset.card hCp_sp;simp only [card_add,card_replicate] at hcc
   have hsum_pq:(t+2+j * (v+3))+(t+2+(m - j) * (v+3)+r * (t+1)) =
       ((3 * m+2+r) * t+2 * m+1)+(3 * m+1+r)+2:=by
     have h1:j * (v+3)+(m - j) * (v+3)=m * (v+3):=by rw [← Nat.add_mul,Nat.add_sub_cancel' hjm]
     nlinarith only [h1,hv_eq,ht1]
   omega

 set d1:=3 * t+3 * j * v
 have hT1:_h d1 (Multiset.replicate (t+j * v) 3) ((3 * t)::ₘMultiset.replicate (3 * j) v):=by
   by_cases hj0:j=0
   · subst hj0;simpa [d1,mul_comm] using _Z t 3 ht1 (by omega)
   · apply _k (t+j * v+3 * j+1) (by simp;omega)
       (card_pos.mp (by simp;omega)) cons_ne_zero
       (fun x hx => by rw [mem_replicate] at hx;omega)
       (fun y hy => by rcases mem_cons.mp hy with rfl | hy';omega;rw [mem_replicate] at hy';omega)
       (by simp [d1,sum_replicate,smul_eq_mul];ring)
       (by simp [d1,sum_cons,sum_replicate,smul_eq_mul])
     set g:=(Multiset.replicate (t+j * v) 3+((3 * t)::ₘMultiset.replicate (3 * j) v)).gcd
     have hg3:g ∣ 3:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
     have hgv:g ∣ v:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩))))
     have hg1:g=1:=by
       have h1:g ∣ 2:=by
         have h2:=Nat.dvd_sub hgv (dvd_mul_of_dvd_left hg3 t)
         rwa [show v - 3 * t=2 by omega] at h2
       exact Nat.eq_one_of_dvd_one (by have:=Nat.dvd_sub hg3 h1;simpa using this)
     have hcard1:(Multiset.replicate (t+j * v) 3).card+((3 * t)::ₘMultiset.replicate (3 * j) v).card - 1 =
         t+j * v+3 * j:=by simp
     rw [hg1,one_mul,hcard1];dsimp [d1]
     have hj1:1≤ j:=by omega
     nlinarith only [hv_eq,ht1,hj1]
 have hfx0_sw:fullCycleType x0=2::ₘ2::ₘMultiset.replicate 2 1:=hfx0
 have hfz0_sw:fullCycleType z0=2::ₘ{4}:=by rw [hfz0,cons_swap];simp
 rcases _j x0 y0 z0 u21 hxyz0 htr0 hfx0_sw hfy0 hfz0_sw h21
     (by rw [← _b hx421,hx41]) hT1 with
   ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,_,_,hzoL_o,_,hxoL_o,_,_,_,_⟩

 set j2:=m - j;set b2c:=A - 2 - (t+j * v);set d2:=(3 * t - 2)+(3 * j2) * v+r * (3 * t)
 have hb2c_le:2+(t+j * v)≤ A:=by
   have hjm_v:j * v≤ m * v:=Nat.mul_le_mul_right v hjm;nlinarith only [hA_eq,hjm_v,hv_eq,ht1]
 have hb2c_add:b2c+2+t+j * v=A:=by dsimp [b2c];omega
 have h3t_sub:3 * t - 2+2=3 * t:=by omega
 have hb2c_eq:1+3 * b2c=d2:=by
   have h1:j * v+j2 * v=m * v:=by rw [← Nat.add_mul,Nat.add_sub_cancel' hjm]
   dsimp [d2];nlinarith only [h1,hA_eq,hb2c_add,h3t_sub,hv_eq,ht1]
 have hT2:_h d2 (1::ₘMultiset.replicate b2c 3)
     ((3 * t - 2)::ₘ(Multiset.replicate (3 * j2) v+Multiset.replicate r (3 * t))):=by
   apply _k (2+b2c+3 * j2+r) (by simp;omega)
     cons_ne_zero cons_ne_zero
     (fun x hx => by rcases mem_cons.mp hx with rfl | hx';omega;rw [mem_replicate] at hx';omega)
     (fun y hy => by rcases mem_cons.mp hy with rfl | hy'
                     · omega
                     · rcases mem_add.mp hy' with h1 | h2
                       · rw [mem_replicate] at h1;omega
                       · rw [mem_replicate] at h2;omega)
     (by simp [sum_cons,sum_replicate,smul_eq_mul];omega)
     (by simp [d2,sum_cons,sum_add,sum_replicate,smul_eq_mul];ring)
   have hg1:((1::ₘMultiset.replicate b2c 3) +
       ((3 * t - 2)::ₘ(Multiset.replicate (3 * j2) v+Multiset.replicate r (3 * t)))).gcd=1 :=
     _x (mem_add.mpr (Or.inl (mem_cons_self _ _)))
   have hcard2:(1::ₘMultiset.replicate b2c 3).card +
       ((3 * t - 2)::ₘ(Multiset.replicate (3 * j2) v+Multiset.replicate r (3 * t))).card - 1 =
       1+b2c+3 * j2+r:=by simp;omega
   rw [hg1,one_mul,hcard2];dsimp [d2] at hb2c_eq ⊢;nlinarith only [hb2c_eq,h3t_sub,hv_eq,ht1]
 have hnz_u42 : ¬ z0.SameCycle u21 u42:=fun h => h42d (h4sc.symm.trans h.symm);have hnx_u42 : ¬ x0.SameCycle (y0 u21) (y0 u42):=fun h => hnx4 (hx421.trans h)
 have hp1_eq:2+(t+j * v+3 * j)=p:=by nlinarith only [hp_eq]
 have hfx1_sw:fullCycleType x1=p::ₘ2::ₘMultiset.replicate (2+(d1 - (t+j * v+3 * j))) 1:=by
   rw [hfx1,cons_swap]
   have hcard1:(Multiset.replicate (t+j * v) 3).card+(Multiset.replicate (3 * j) v).card=t+j * v+3 * j:=by simp
   rw [hcard1];congr 1
 have hfz1_sw:fullCycleType z1=4::ₘ(v::ₘMultiset.replicate (3 * j) v):=by
   rw [hfz1,show 2+3 * t=v by omega,show ({4}:Multiset ℕ)+Multiset.replicate (3 * j) v =
     4::ₘMultiset.replicate (3 * j) v by simp,cons_swap]
 rcases _j x1 y1 z1 (finSumFinEquiv (Sum.inl u42)) hxyz1 htr1 hfx1_sw hfy1 hfz1_sw
     ((hzoL_o u42 hnz_u42).trans h42) ((hxoL_o u42 hnx_u42).1.trans hx42) hT2 with
   ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 have hdim_tot:2 * 3+d1+d2=d:=by
   have h1:j * v+j2 * v=m * v:=by rw [← Nat.add_mul,Nat.add_sub_cancel' hjm]
   dsimp [d1,d2];nlinarith only [h1,hA_eq,hd_A,h3t_sub,hv_eq,ht1]
 apply _a2 hdim_tot;refine ⟨x2,y2,z2,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2]
   have hcard2:(1::ₘMultiset.replicate b2c 3).card +
       (Multiset.replicate (3 * j2) v+Multiset.replicate r (3 * t)).card=1+b2c+3 * j2+r:=by simp;omega
   rw [hcard2]
   have hq2:2+(1+b2c+3 * j2+r)=q:=by
     have h1:j * v+j2 * v=m * v:=by rw [← Nat.add_mul,Nat.add_sub_cancel' hjm]
     have hq_e:q=t+2+j2 * (v+3)+r * (t+1):=hq_eq;nlinarith only [h1,hA_eq,hq_e,hb2c_add,hv_eq,ht1]
   have hs2':2+(d1 - (t+j * v+3 * j))+(d2 - (1+b2c+3 * j2+r))=s:=by
     have h1:t+j * v+3 * j≤ d1:=by dsimp [d1];nlinarith only [hv_eq,ht1]
     have h2:1+b2c+3 * j2+r≤ d2:=by dsimp [d2] at hb2c_eq ⊢;nlinarith only [hb2c_eq,h3t_sub,hv_eq,ht1]
     clear * - h1 h2 hdim_tot hd_eq hp1_eq hq2;omega
   rw [hq2,hs2']
 · rw [hfy2,← replicate_add]
   calc Multiset.replicate (2+(t+j * v)) 3+(1::ₘMultiset.replicate b2c 3)
       = 1::ₘ(Multiset.replicate (2+(t+j * v)) 3+Multiset.replicate b2c 3):=by simp only [← singleton_add];abel
     _=1::ₘMultiset.replicate A 3:=by rw [← replicate_add,show 2+(t+j * v)+b2c=A by omega]
     _=1::ₘ3::ₘBp0:=by rw [hB_tot]
 · rw [hfz2,show 4+(3 * t - 2)=v by omega,hCp_sp]
   have hrep_v:v::ₘ(v::ₘMultiset.replicate (3 * j) v +
       (Multiset.replicate (3 * j2) v+Multiset.replicate r (3 * t))) =
       v::ₘ(Multiset.replicate (3 * m+1) v+Multiset.replicate r (3 * t)):=by
     calc v::ₘ(v::ₘMultiset.replicate (3 * j) v+(Multiset.replicate (3 * j2) v+Multiset.replicate r (3 * t)))
         = v::ₘ((v::ₘ(Multiset.replicate (3 * j) v+Multiset.replicate (3 * j2) v))+Multiset.replicate r (3 * t)):=by
             simp only [← singleton_add];abel
       _=v::ₘ(Multiset.replicate (3 * m+1) v+Multiset.replicate r (3 * t)):=by
             rw [← replicate_add,← replicate_succ,show 3 * j+3 * j2+1=3 * m+1 by omega]
   exact hrep_v

private lemma _bT {d p q s v A t m j : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hd_eq:p+q+s=d)
   (hB_tot:3::ₘBp0=Multiset.replicate A 3) (hd_A:d=1+3 * A)
   (ht1:1≤ t) (hm1:1≤ m) (hv_eq:v=3 * t+1) (hjm:j < m)
   (hA_e1:A=(3 * m+1) * t+m)
   (hp_e1:p=2 * t+3+j * (v+3))
   (hq_e1:q=2 * t+3+(m - 1 - j) * (v+3))
   (hCp_sp:Cp0=v::ₘMultiset.replicate (3 * m - 1) v) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0∧x * y * z=1∧Transitive x y z:=by

 rcases _bW with ⟨x0,y0,z0,uY2,uZ4,uZ2,hxyz0,htr0,hfx0,hfy0,hfz0,
   hyu2,hzu4,hzu2,hxu2,hxu4,hxu2z,hxsc_y4,hnx_y2⟩
 set dY:=(3 * j+1) * v
 have hTY:_h dY (1::ₘMultiset.replicate (t+j * v) 3) (Multiset.replicate (3 * j+1) v):=by
   apply _k (1+(t+j * v)+(3 * j+1)) (by simp;omega)
     cons_ne_zero (card_pos.mp (by simp))
     (fun x hx => by rcases mem_cons.mp hx with rfl | hx';omega;rw [mem_replicate] at hx';omega)
     (fun y hy => by rw [mem_replicate] at hy;omega)
     (by simp [dY,sum_cons,sum_replicate,smul_eq_mul];nlinarith only [hv_eq])
     (by simp [dY,sum_replicate,smul_eq_mul];ring)
   have hg1:((1::ₘMultiset.replicate (t+j * v) 3)+Multiset.replicate (3 * j+1) v).gcd=1 :=
     _x (mem_add.mpr (Or.inl (mem_cons_self _ _)))
   have hcardY0:(1::ₘMultiset.replicate (t+j * v) 3).card+(Multiset.replicate (3 * j+1) v).card - 1 =
       t+j * v+(3 * j+1):=by simp;omega
   rw [hg1,one_mul,hcardY0];dsimp [dY];nlinarith only [hv_eq,ht1]
 have hfx0_sw:fullCycleType x0=2::ₘ3::ₘMultiset.replicate 1 1:=by rw [hfx0,cons_swap]
 rcases _bf x0 y0 z0 uY2 hxyz0 htr0 hfx0_sw hfy0 hfz0 hyu2 hxu2 hTY with
   ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,hzoL1,hxoL_o1,hxoL_s1⟩
 let e1:Fin 6→ Fin (6+dY):=fun w => finSumFinEquiv (Sum.inl w)
 have hcardY:(Multiset.replicate (t+j * v) 3).card+(Multiset.replicate (3 * j+1) v).card =
     t+j * v+(3 * j+1):=by simp
 rw [hcardY] at hfx1

 have hstepB : ∃ (x2 y2 z2:Perm (Fin (6+dY+(t - 1) * 3))) (wZ2:Fin (6+dY+(t - 1) * 3)),
     x2 * y2 * z2=1∧Transitive x2 y2 z2 ∧
     fullCycleType x2=p::ₘ2::ₘMultiset.replicate (1+(dY - (t+j * v+(3 * j+1)))+(t - 1) * 2) 1 ∧
     fullCycleType y2=1::ₘMultiset.replicate (2+t+j * v+(t - 1)) 3 ∧
     fullCycleType z2=2::ₘ(v::ₘMultiset.replicate (3 * j+1) v) ∧
     oL z2 wZ2=2∧oL x2 (y2 wZ2)=2:=by
   by_cases ht1_eq:t=1
   · subst ht1_eq;simp only [Nat.sub_self,zero_mul,add_zero];refine ⟨x1,y1,z1,e1 uZ2,hxyz1,htr1,?_,?_,?_,(hzoL1 uZ2).trans hzu2,(hxoL_o1 uZ2 hnx_y2).1.trans hxu2z⟩
     · rw [hfx1,cons_swap];congr 1;nlinarith only [hp_e1,hv_eq]
     · rw [hfy1]
       calc 3::ₘ((1::ₘ{3})+Multiset.replicate (1+j * v) 3)
           = 1::ₘ(3::ₘ3::ₘMultiset.replicate (1+j * v) 3):=by simp only [← singleton_add];abel
         _=1::ₘMultiset.replicate (2+1+j * v) 3:=by
             rw [← replicate_succ,← replicate_succ];congr 2;omega
     · rw [hfz1,show v=4 by omega]
       simp only [← singleton_add];abel
   · have hstar_t:=_Z (t - 1) 3 (by omega) (by omega)
     have hfz1_sp:fullCycleType z1=4::ₘ(2::ₘMultiset.replicate (3 * j+1) v):=by
       rw [hfz1];simp only [← singleton_add];abel
     rcases _j x1 y1 z1 (e1 uZ4) hxyz1 htr1 hfx1 hfy1 hfz1_sp
         ((hzoL1 uZ4).trans hzu4) ((hxoL_s1 uZ4 hxsc_y4).1.trans (by rw [hcardY])) hstar_t with
       ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,hzoL2,_,hxoL2,_,_,_,_⟩
     have hnz42 : ¬ z1.SameCycle (e1 uZ4) (e1 uZ2):=fun h => by
       have:=_b h;rw [(hzoL1 uZ4).trans hzu4,(hzoL1 uZ2).trans hzu2] at this;omega
     have hnx42 : ¬ x1.SameCycle (y1 (e1 uZ4)) (y1 (e1 uZ2)):=fun h =>
       (hxoL_o1 uZ2 hnx_y2).2 ((hxoL_s1 uZ4 hxsc_y4).2.trans h)
     have hcard_t:(Multiset.replicate (t - 1) 3).card+(0:Multiset ℕ).card=t - 1:=by simp
     have hsub_t:(t - 1) * 3 - (t - 1)=(t - 1) * 2:=by omega
     rw [hcard_t,hsub_t,cons_swap] at hfx2
     refine ⟨x2,y2,z2,finSumFinEquiv (Sum.inl (e1 uZ2)),hxyz2,htr2,?_,?_,?_,
       (hzoL2 (e1 uZ2) hnz42).trans ((hzoL1 uZ2).trans hzu2),
       (hxoL2 (e1 uZ2) hnx42).1.trans ((hxoL_o1 uZ2 hnx_y2).1.trans hxu2z)⟩
     · rw [hfx2];congr 1
       have ht_sub:t - 1+1=t:=by omega
       nlinarith only [hp_e1,hv_eq,ht_sub]
     · rw [hfy2]
       calc 3::ₘ((1::ₘ{3})+Multiset.replicate (t+j * v) 3)+Multiset.replicate (t - 1) 3
           = 1::ₘ(3::ₘ3::ₘ(Multiset.replicate (t+j * v) 3+Multiset.replicate (t - 1) 3)):=by
               simp only [← singleton_add];abel
         _=1::ₘMultiset.replicate (2+t+j * v+(t - 1)) 3:=by
             rw [← replicate_add,← replicate_succ,← replicate_succ];congr 2;omega
     · rw [hfz2,add_zero,show 4+(t - 1) * 3=v by omega]
       simp only [← singleton_add];abel
 rcases hstepB with ⟨x2,y2,z2,wZ2,hxyz2,htr2,hfx2,hfy2,hfz2,hzu2',hxu2'⟩

 set j2:=m - 1 - j;set dZ:=(3 * t - 1)+(3 * j2+1) * v
 have hTZ:_h dZ (Multiset.replicate (2 * t+j2 * v) 3)
     ((3 * t - 1)::ₘMultiset.replicate (3 * j2+1) v):=by
   apply _k (2 * t+j2 * v+(3 * j2+1)+1) (by simp;omega)
     (card_pos.mp (by simp;omega)) cons_ne_zero
     (fun x hx => by rw [mem_replicate] at hx;omega)
     (fun y hy => by rcases mem_cons.mp hy with rfl | hy';omega;rw [mem_replicate] at hy';omega)
     (by simp [dZ,sum_replicate,smul_eq_mul];have h3t1:3 * t - 1+1=3 * t:=by omega
         nlinarith only [hv_eq,h3t1])
     (by simp [dZ,sum_cons,sum_replicate,smul_eq_mul];ring)
   set g:=(Multiset.replicate (2 * t+j2 * v) 3+((3 * t - 1)::ₘMultiset.replicate (3 * j2+1) v)).gcd
   have hg3:g ∣ 3:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
   have hgv:g ∣ v:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩))))
   have hg1:g=1:=Nat.eq_one_of_dvd_one (by
     have:=Nat.dvd_sub hgv (dvd_mul_of_dvd_left hg3 t);rwa [show v - 3 * t=1 by omega] at this)
   have hcardZ0:(Multiset.replicate (2 * t+j2 * v) 3).card+((3 * t - 1)::ₘMultiset.replicate (3 * j2+1) v).card - 1 =
       2 * t+j2 * v+(3 * j2+1):=by simp
   have h3t1:3 * t - 1+1=3 * t:=by omega
   rw [hg1,one_mul,hcardZ0];dsimp [dZ];nlinarith only [hv_eq,h3t1,ht1]
 rcases _j x2 y2 z2 wZ2 hxyz2 htr2 hfx2 hfy2 hfz2 hzu2' hxu2' hTZ with
   ⟨x3,y3,z3,hfx3,hfy3,hfz3,hxyz3,htr3,_,_,_,_,_,_,_,_,_⟩
 have hjj2:j * v+j2 * v=(m - 1) * v:=by rw [← Nat.add_mul,show j+j2=m - 1 by omega]
 have hm_sub:m - 1+1=m:=by omega
 have ht_sub:t - 1+1=t:=by omega
 have h3t1:3 * t - 1+1=3 * t:=by omega
 have hm_v:(m - 1) * v+v=m * v:=by
   calc (m - 1) * v+v=((m - 1)+1) * v:=by ring
     _=m * v:=by rw [hm_sub]
 have hdim:6+dY+(t - 1) * 3+dZ=d:=by
   dsimp [dY,dZ];nlinarith only [hjj2,hm_v,hA_e1,hd_A,hv_eq,ht_sub,h3t1]
 apply _a2 hdim;refine ⟨x3,y3,z3,?_,?_,?_,hxyz3,htr3⟩
 · rw [hfx3]
   have hcardZ:(Multiset.replicate (2 * t+j2 * v) 3).card+(Multiset.replicate (3 * j2+1) v).card =
       2 * t+j2 * v+(3 * j2+1):=by simp
   rw [hcardZ]
   have hq3:2+(2 * t+j2 * v+(3 * j2+1))=q:=by
     have hq':q=2 * t+3+j2 * (v+3):=hq_e1;nlinarith only [hq']
   have hs3:1+(dY - (t+j * v+(3 * j+1)))+(t - 1) * 2 +
       (dZ - (2 * t+j2 * v+(3 * j2+1)))=s:=by
     have h1:t+j * v+(3 * j+1)≤ dY:=by dsimp [dY];nlinarith only [hv_eq,ht1]
     have h2:2 * t+j2 * v+(3 * j2+1)≤ dZ:=by dsimp [dZ];nlinarith only [hv_eq,h3t1,ht1]
     have hp':3+(t+j * v+(3 * j+1))+(t - 1)=p:=by nlinarith only [hp_e1,hv_eq,ht_sub]
     omega
   rw [hq3,hs3]
 · rw [hfy3,hB_tot]
   calc (1::ₘMultiset.replicate (2+t+j * v+(t - 1)) 3)+Multiset.replicate (2 * t+j2 * v) 3
       = 1::ₘ(Multiset.replicate (2+t+j * v+(t - 1)) 3+Multiset.replicate (2 * t+j2 * v) 3):=by
           simp only [← singleton_add];abel
     _=1::ₘMultiset.replicate A 3:=by
         rw [← replicate_add];congr 2;nlinarith only [hjj2,hm_v,hA_e1,hv_eq,ht_sub]
 · rw [hfz3,show 2+(3 * t - 1)=v by omega,hCp_sp]
   calc v::ₘ((v::ₘMultiset.replicate (3 * j+1) v)+Multiset.replicate (3 * j2+1) v)
       = v::ₘ(v::ₘ(Multiset.replicate (3 * j+1) v+Multiset.replicate (3 * j2+1) v)):=by
           simp only [← singleton_add];abel
     _=v::ₘv::ₘMultiset.replicate (3 * m - 1) v:=by
         rw [← replicate_add];congr 3;omega

private lemma _bN {d p q s v A t r : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hd_eq:p+q+s=d)
   (hB_tot:3::ₘBp0=Multiset.replicate A 3) (hd_A:d=1+3 * A)
   (ht1:1≤ t) (hv_eq:v=3 * t+2)
   (hCp_sp:Cp0=v::ₘMultiset.replicate r (3 * t))
   (hA_eq:A=(r+2) * t+1)
   (hfpq:p+q=(r+2) * (t+1)+2)
   (hpr:p≤ r+1) (hp3_t1:p=3→ t=1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0∧x * y * z=1∧Transitive x y z:=by
 set kb:=if p=3 then 2 else p
 have hkb2:2≤ kb:=by by_cases h:p=3 <;> simp only [kb,h,↓reduceIte] <;> omega
 have hkb_le:kb≤ r+1:=by by_cases h:p=3 <;> simp only [kb,h,↓reduceIte] <;> omega
 let L3:=List.replicate (kb - 2) (0,t - 1)
 have hL3_len:L3.length≤ kb - 2:=by simp [L3]
 rcases _az kb hkb2 L3 hL3_len with
   ⟨x0,y0,z0,u41,u42,u21,u22,hxyz0,htr0,hfx0,hfy0,hfz0,
    h41,h42,h4sc,h21,h22,h2sc,h42d,hx41,hx42,hnx4,hx421,hx422⟩
 have hS1_0:(L3.map Prod.fst).sum=0:=by simp [L3]
 have hS2_0:(L3.map Prod.snd).sum=(kb - 2) * (t - 1):=by simp [L3]
 have hS_0:(L3.map (fun q => q.1+q.2)).sum=(kb - 2) * (t - 1):=by simp [L3]
 have hL3_z:(L3.map (fun q => (1+q.1+q.2) * 3):Multiset ℕ)=Multiset.replicate (kb - 2) (3 * t):=by
   have:L3.map (fun q => (1+q.1+q.2) * 3)=List.replicate (kb - 2) (3 * t):=by
     simp only [L3,List.map_replicate];congr 1;clear * - ht1;omega
   rw [this];rfl
 conv_rhs at hfx0 => rw [hS1_0,hS2_0,hS_0,add_zero]
 conv_rhs at hfy0 => rw [hS_0]
 conv_rhs at hx41 => rw [hS1_0,add_zero]
 conv_rhs at hx42 => rw [hS2_0]
 rw [hL3_z,show L3.length=kb - 2 by simp [L3],Nat.sub_self,replicate_zero,add_zero] at hfz0

 let d0:=kb * 3+(L3.map (fun q => q.1+q.2)).sum * 3
 have hd0_eq:d0=kb * 3+(kb - 2) * (t - 1) * 3:=by dsimp [d0];rw [hS_0]
 have hstep1 : ∃ (x1 y1 z1:Perm (Fin (d0+(3 * t - 2)))) (v42:Fin (d0+(3 * t - 2))),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     fullCycleType x1=p::ₘ(kb+(kb - 2) * (t - 1)+(if p=3 then 0 else t)) ::ₘ
       Multiset.replicate (kb+(kb - 2) * (t - 1) * 2+(3 * t - 2 - t)) 1 ∧
     fullCycleType y1=1::ₘMultiset.replicate (kb+(kb - 2) * (t - 1)+(t - 1)) 3 ∧
     fullCycleType z1=4::ₘMultiset.replicate (kb - 1) (3 * t) ∧
     oL z1 v42=4∧oL x1 (y1 v42)=kb+(kb - 2) * (t - 1)+(if p=3 then 0 else t):=by
   have hT_leaf:_h (3 * t - 2) (1::ₘMultiset.replicate (t - 1) 3) {3 * t - 2}:=by
     apply _k (t+1)
       (by simp only [card_cons,card_replicate,card_singleton];clear * - ht1;omega)
       cons_ne_zero (singleton_ne_zero _)
       (fun x hx => by
         rcases mem_cons.mp hx with rfl | hx'
         · decide
         · rw [mem_replicate] at hx';clear * - hx';omega)
       (fun y hy => by rw [mem_singleton.mp hy];clear * - ht1;omega)
       (by simp only [sum_cons,sum_replicate,smul_eq_mul];clear * - ht1;omega)
       (by simp only [sum_singleton])
     have hg1:((1::ₘMultiset.replicate (t - 1) 3)+{3 * t - 2}).gcd=1 :=
       _x (mem_add.mpr (Or.inl (mem_cons_self _ _)))
     rw [hg1,one_mul];simp only [card_cons,card_replicate,card_singleton];clear * - ht1;omega
   have hfz0_sw:fullCycleType z0=2::ₘ(4::ₘMultiset.replicate (kb - 2) (3 * t)):=by
     rw [hfz0,cons_swap]
   by_cases hp3_eq:p=3
   · have ht1_eq:t=1:=hp3_t1 hp3_eq
     have hkb_eq:kb=2:=by simp only [kb,hp3_eq,↓reduceIte]
     have hfx0_sw:fullCycleType x0=(kb+(kb - 2) * (t - 1))::ₘkb ::ₘ
         Multiset.replicate (kb+(kb - 2) * (t - 1) * 2) 1:=by rw [hfx0,cons_swap]
     rcases _j x0 y0 z0 u21 hxyz0 htr0 hfx0_sw hfy0 hfz0_sw h21
         (by rw [← _b hx421,hx41]) hT_leaf with
       ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,_,_,hzoL1,_,hxoL1,_,_,_,_⟩
     have hnz42 : ¬ z0.SameCycle u21 u42:=fun h => h42d (h4sc.symm.trans h.symm);have hnx42 : ¬ x0.SameCycle (y0 u21) (y0 u42):=fun h => hnx4 (hx421.trans h)
     have hcard_l:(1::ₘMultiset.replicate (t - 1) 3).card+(0:Multiset ℕ).card=t:=by
       simp only [card_cons,card_replicate,card_zero,add_zero];clear * - ht1;omega
     rw [hcard_l,cons_swap] at hfx1
     refine ⟨x1,y1,z1,finSumFinEquiv (Sum.inl u42),hxyz1,htr1,?_,?_,?_,
       (hzoL1 u42 hnz42).trans h42,by rw [(hxoL1 u42 hnx42).1.trans hx42,if_pos hp3_eq,add_zero]⟩
     · rw [hfx1,if_pos hp3_eq];simp only [add_zero];congr 1;clear * - hp3_eq ht1_eq hkb_eq;omega
     · rw [hfy1]
       calc Multiset.replicate (kb+(kb - 2) * (t - 1)) 3+(1::ₘMultiset.replicate (t - 1) 3)
           = 1::ₘ(Multiset.replicate (kb+(kb - 2) * (t - 1)) 3+Multiset.replicate (t - 1) 3):=by
               simp only [← singleton_add];abel
         _=1::ₘMultiset.replicate (kb+(kb - 2) * (t - 1)+(t - 1)) 3:=by rw [← replicate_add]
     · rw [hfz1,add_zero,show 2+(3 * t - 2)=3 * t by clear * - ht1;omega,
         cons_swap,← replicate_succ]
       congr 2;clear * - hkb2;omega
   · have hkb_eq:kb=p:=by simp only [kb,hp3_eq,↓reduceIte]
     rcases _j x0 y0 z0 u22 hxyz0 htr0 hfx0 hfy0 hfz0_sw h22
         (by rw [← _b hx422,hx42]) hT_leaf with
       ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,_,_,hzoL1,_,_,hxoL1,_,_,_⟩
     have hnz42 : ¬ z0.SameCycle u22 u42:=fun h => h42d ((h4sc.symm.trans h.symm).trans h2sc)
     have hcard_l:(1::ₘMultiset.replicate (t - 1) 3).card+(0:Multiset ℕ).card=t:=by
       simp only [card_cons,card_replicate,card_zero,add_zero];clear * - ht1;omega
     rw [hcard_l] at hfx1
     refine ⟨x1,y1,z1,finSumFinEquiv (Sum.inl u42),hxyz1,htr1,?_,?_,?_,
       (hzoL1 u42 hnz42).trans h42,by rw [(hxoL1 u42 hx422.symm).1,hcard_l,if_neg hp3_eq]⟩
     · rw [hfx1,if_neg hp3_eq,hkb_eq]
     · rw [hfy1]
       calc Multiset.replicate (kb+(kb - 2) * (t - 1)) 3+(1::ₘMultiset.replicate (t - 1) 3)
           = 1::ₘ(Multiset.replicate (kb+(kb - 2) * (t - 1)) 3+Multiset.replicate (t - 1) 3):=by
               simp only [← singleton_add];abel
         _=1::ₘMultiset.replicate (kb+(kb - 2) * (t - 1)+(t - 1)) 3:=by rw [← replicate_add]
     · rw [hfz1,add_zero,show 2+(3 * t - 2)=3 * t by clear * - ht1;omega,
         cons_swap,← replicate_succ]
       congr 2;clear * - hkb2;omega
 rcases hstep1 with ⟨x1,y1,z1,v42,hxyz1,htr1,hfx1,hfy1,hfz1,hzv42,hxv42⟩

 set rrem:=r+1 - kb;set brem:=2 * t+rrem * t;set drem:=(3 * t - 2)+v+rrem * (3 * t)
 have h3t2:3 * t - 2+2=3 * t:=by clear * - ht1;omega
 have ht_sub:t - 1+1=t:=by clear * - ht1;omega
 have hkb_sub:kb - 2+2=kb:=by clear * - hkb2;omega
 have hk_sub:(kb - 2)+1+rrem=r:=by dsimp only [rrem];clear * - hkb2 hkb_le;omega
 have hmul_3rt:rrem * (3 * t)=3 * (rrem * t):=by ring
 have hmul_r:r * t=(kb - 2) * (t - 1)+(kb - 2)+t+rrem * t:=by
   rw [← hk_sub,← ht_sub];simp only [Nat.add_sub_cancel];ring
 have hmul_r2:(r+2) * t=r * t+2 * t:=by ring
 have hmul_r3:(r+2) * (t+1)=r * t+r+2 * t+2:=by ring
 have hTrem:_h drem (Multiset.replicate brem 3)
     ((3 * t - 2)::ₘv::ₘMultiset.replicate rrem (3 * t)):=by
   apply _k (brem+2+rrem)
     (by simp only [card_replicate,card_cons];clear * -;omega)
     (card_pos.mp (by rw [card_replicate];dsimp only [brem];clear * - ht1;omega))
     cons_ne_zero
     (fun x hx => by rw [mem_replicate] at hx;clear * - hx;omega)
     (fun y hy => by
       rcases mem_cons.mp hy with rfl | hy1
       · clear * - ht1;omega
       · rcases mem_cons.mp hy1 with rfl | hy2
         · clear * - hv_eq ht1;omega
         · rw [mem_replicate] at hy2;clear * - hy2 ht1;omega)
     (by
       rw [sum_replicate,smul_eq_mul];dsimp only [drem,brem]
       have h1:(2 * t+rrem * t) * 3=6 * t+3 * (rrem * t):=by ring
       clear * - h1 hmul_3rt hv_eq h3t2;omega)
     (by simp only [sum_cons,sum_replicate,smul_eq_mul];dsimp only [drem];clear * -;omega)
   set g:=(Multiset.replicate brem 3+((3 * t - 2)::ₘv::ₘMultiset.replicate rrem (3 * t))).gcd
   have hg3:g ∣ 3:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr
     ⟨by dsimp only [brem];clear * - ht1;omega,rfl⟩)))
   have hgv:g ∣ v:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))
   have hg1:g=1:=Nat.eq_one_of_dvd_one (by
     have h2:g ∣ 2:=by
       have:=Nat.dvd_sub hgv (dvd_mul_of_dvd_left hg3 t)
       rwa [show v - 3 * t=2 by clear * - hv_eq;omega] at this
     have:=Nat.dvd_sub hg3 h2;simpa using this)
   have hcard_r0:(Multiset.replicate brem 3).card+((3 * t - 2)::ₘv::ₘMultiset.replicate rrem (3 * t)).card - 1 =
       brem+1+rrem:=by simp only [card_replicate,card_cons];clear * -;omega
   have hrt_ge:rrem≤ rrem * t:=Nat.le_mul_of_pos_right rrem ht1;rw [hg1,one_mul,hcard_r0];dsimp only [drem,brem];clear * - hmul_3rt hrt_ge hv_eq h3t2 ht1;omega
 rcases _j x1 y1 z1 v42 hxyz1 htr1 hfx1 hfy1 hfz1 hzv42 hxv42 hTrem with
   ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 have hdim:d0+(3 * t - 2)+drem=d:=by
   rw [hd0_eq];dsimp only [drem];clear * - hmul_r hmul_r2 hmul_3rt hkb_sub h3t2 hA_eq hd_A hv_eq;omega
 apply _a2 hdim;refine ⟨x2,y2,z2,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2]
   have hcard_r:(Multiset.replicate brem 3).card+(v::ₘMultiset.replicate rrem (3 * t)).card =
       brem+1+rrem:=by simp only [card_replicate,card_cons];clear * -;omega
   rw [hcard_r]
   have hq_ok:kb+(kb - 2) * (t - 1)+(if p=3 then 0 else t)+(brem+1+rrem)=q:=by
     dsimp only [brem]
     by_cases hp3_eq:p=3
     · have ht1_eq:=hp3_t1 hp3_eq;have hkb_eq:kb=2:=by simp only [kb,hp3_eq,↓reduceIte]
       simp only [hp3_eq,↓reduceIte,add_zero]
       have hr1:rrem * t=rrem:=by rw [ht1_eq,mul_one]
       have hr2:r * t=r:=by rw [ht1_eq,mul_one]
       have hkb0:(kb - 2) * (t - 1)=0:=by rw [hkb_eq];simp
       clear * - hk_sub hkb_sub hmul_r3 hfpq hp3_eq ht1_eq hkb_eq hr1 hr2 hkb0;omega
     · have hkb_eq:kb=p:=by simp only [kb,hp3_eq,↓reduceIte]
       simp only [hp3_eq,↓reduceIte];clear * - hk_sub hkb_sub hmul_r hmul_r3 hfpq hkb_eq;omega
   have hs_ok:kb+(kb - 2) * (t - 1) * 2+(3 * t - 2 - t)+(drem - (brem+1+rrem))=s:=by
     have hrt_ge:rrem≤ rrem * t:=Nat.le_mul_of_pos_right rrem ht1
     have hle1:brem+1+rrem≤ drem:=by
       dsimp only [drem,brem];clear * - hmul_3rt hrt_ge hv_eq h3t2 ht1;omega
     have h3tt:3 * t - 2 - t+t=3 * t - 2:=by clear * - ht1;omega
     have hdrem_sub:drem - (brem+1+rrem)+(brem+1+rrem)=drem:=Nat.sub_add_cancel hle1
     have htot_x:p+q+(kb+(kb - 2) * (t - 1) * 2+(3 * t - 2 - t)+(drem - (brem+1+rrem)))=d:=by
       rw [hd0_eq] at hdim
       by_cases hp3_eq:p=3
       · have ht1_eq:=hp3_t1 hp3_eq;have hkb_eq:kb=2:=by simp only [kb,hp3_eq,↓reduceIte]
         simp only [hp3_eq,↓reduceIte,add_zero] at hq_ok
         have hkb0:(kb - 2) * (t - 1)=0:=by rw [hkb_eq];simp
         clear * - hdim hdrem_sub h3tt hq_ok hp3_eq ht1_eq hkb_eq hkb0;omega
       · have hkb_eq:kb=p:=by simp only [kb,hp3_eq,↓reduceIte]
         simp only [hp3_eq,↓reduceIte] at hq_ok;clear * - hdim hdrem_sub h3tt hq_ok hkb_eq;omega
     clear * - htot_x hd_eq;omega
   rw [hq_ok,hs_ok]
 · rw [hfy2,hB_tot]
   calc (1::ₘMultiset.replicate (kb+(kb - 2) * (t - 1)+(t - 1)) 3)+Multiset.replicate brem 3
       = 1::ₘ(Multiset.replicate (kb+(kb - 2) * (t - 1)+(t - 1)) 3+Multiset.replicate brem 3):=by
           simp only [← singleton_add];abel
     _=1::ₘMultiset.replicate A 3:=by
         rw [← replicate_add];congr 2;dsimp only [brem];clear * - hmul_r hmul_r2 hkb_sub ht_sub hA_eq;omega
 · rw [hfz2,show 4+(3 * t - 2)=v by clear * - hv_eq ht1;omega,hCp_sp]
   calc v::ₘ(Multiset.replicate (kb - 1) (3 * t)+(v::ₘMultiset.replicate rrem (3 * t)))
       = v::ₘv::ₘ(Multiset.replicate (kb - 1) (3 * t)+Multiset.replicate rrem (3 * t)):=by
           simp only [← singleton_add];abel
     _=v::ₘv::ₘMultiset.replicate r (3 * t):=by
         rw [← replicate_add];congr 3;clear * - hk_sub hkb2;omega

private lemma _bL {d p q s v A t r : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hd_eq:p+q+s=d)
   (hB_tot:3::ₘBp0=Multiset.replicate A 3) (hd_A:d=1+3 * A)
   (ht1:1≤ t) (hv_eq:v=3 * t+2)
   (hCp_sp:Cp0=v::ₘMultiset.replicate r (3 * t))
   (hA_eq:A=(r+2) * t+1)
   (hfpq:p+q=(r+2) * (t+1)+2)
   (hp_eq:p=r+2) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0∧x * y * z=1∧Transitive x y z:=by
 let L3:=List.replicate r (0,t - 1)
 have hL3_len:L3.length≤ (r+2) - 2:=by simp only [L3,List.length_replicate];clear * -;omega
 rcases _az (r+2) (by clear * -;omega) L3 hL3_len with
   ⟨x0,y0,z0,u41,u42,u21,u22,hxyz0,htr0,hfx0,hfy0,hfz0,
    _,h42,h4sc,_,h22,h2sc,h42d,_,hx42,_,_,hx422⟩
 have ht_sub:t - 1+1=t:=by clear * - ht1;omega
 have hS1_0:(L3.map Prod.fst).sum=0:=by simp [L3]
 have hS2_0:(L3.map Prod.snd).sum=r * (t - 1):=by simp [L3]
 have hS_0:(L3.map (fun q => q.1+q.2)).sum=r * (t - 1):=by simp [L3]
 have hL3_z:(L3.map (fun q => (1+q.1+q.2) * 3):Multiset ℕ)=Multiset.replicate r (3 * t):=by
   have:L3.map (fun q => (1+q.1+q.2) * 3)=List.replicate r (3 * t):=by
     simp only [L3,List.map_replicate];congr 1;clear * - ht1;omega
   rw [this];rfl
 conv_rhs at hfx0 => rw [hS1_0,hS2_0,hS_0,add_zero]
 conv_rhs at hfy0 => rw [hS_0]
 conv_rhs at hx42 => rw [hS2_0]
 rw [hL3_z,show L3.length=r by simp [L3],show r+2 - 2 - r=0 by clear * -;omega,
   replicate_zero,add_zero] at hfz0
 let d0:=(r+2) * 3+(L3.map (fun q => q.1+q.2)).sum * 3
 have hd0_eq:d0=(r+2) * 3+r * (t - 1) * 3:=by dsimp only [d0];rw [hS_0]

 have hT_leaf:_h (3 * t - 2) (1::ₘMultiset.replicate (t - 1) 3) {3 * t - 2}:=by
   apply _k (t+1)
     (by simp only [card_cons,card_replicate,card_singleton];clear * - ht1;omega)
     cons_ne_zero (singleton_ne_zero _)
     (fun x hx => by
       rcases mem_cons.mp hx with rfl | hx'
       · decide
       · rw [mem_replicate] at hx';clear * - hx';omega)
     (fun y hy => by rw [mem_singleton.mp hy];clear * - ht1;omega)
     (by simp only [sum_cons,sum_replicate,smul_eq_mul];clear * - ht1;omega)
     (by simp only [sum_singleton])
   have hg1:((1::ₘMultiset.replicate (t - 1) 3)+{3 * t - 2}).gcd=1 :=
     _x (mem_add.mpr (Or.inl (mem_cons_self _ _)))
   rw [hg1,one_mul];simp only [card_cons,card_replicate,card_singleton];clear * - ht1;omega
 rcases _j x0 y0 z0 u42 hxyz0 htr0 hfx0 hfy0 hfz0 h42 hx42 hT_leaf with
   ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,_,_,hzoL_o1,_,_,hxoL_s1,_,_,_⟩
 have hcard_l:(1::ₘMultiset.replicate (t - 1) 3).card+(0:Multiset ℕ).card=t:=by
   simp only [card_cons,card_replicate,card_zero,add_zero];clear * - ht1;omega
 rw [hcard_l] at hfx1
 rw [add_zero,show 4+(3 * t - 2)=v by clear * - hv_eq ht1;omega,cons_swap] at hfz1
 have hnz22 : ¬ z0.SameCycle u42 u22:=fun h => h42d (h4sc.symm.trans (h.trans h2sc));have hz22_1:oL z1 (finSumFinEquiv (Sum.inl u22))=2:=(hzoL_o1 u22 hnz22).trans h22
 have hx22_1:oL x1 (y1 (finSumFinEquiv (Sum.inl u22)))=r+2+r * (t - 1)+t:=by
   rw [(hxoL_s1 u22 hx422).1,hcard_l]

 have hstar_t:=_Z t 3 ht1 (by decide)
 rcases _j x1 y1 z1 (finSumFinEquiv (Sum.inl u22)) hxyz1 htr1 hfx1 hfy1 hfz1 hz22_1 hx22_1 hstar_t with
   ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 have hcard_t:(Multiset.replicate t 3).card+(0:Multiset ℕ).card=t:=by
   simp only [card_replicate,card_zero,add_zero]
 rw [hcard_t] at hfx2
 have hA_exp:(r+2) * t=r * (t - 1)+r+2 * t:=by
   rw [← ht_sub];simp only [Nat.add_sub_cancel];ring
 have hfpq_exp:(r+2) * (t+1)=r * (t - 1)+2 * r+2 * t+2:=by
   rw [← ht_sub];simp only [Nat.add_sub_cancel];ring
 have hdim:d0+(3 * t - 2)+t * 3=d:=by
   rw [hd0_eq];clear * - hA_exp hA_eq hd_A ht1;omega
 apply _a2 hdim;refine ⟨x2,y2,z2,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2]
   have hq_ok:r+2+r * (t - 1)+t+t=q:=by clear * - hfpq hfpq_exp hp_eq;omega
   have hs_ok:r+2+r * (t - 1) * 2+(3 * t - 2 - t)+(t * 3 - t)=s:=by
     clear * - hd_eq hd_A hA_eq hA_exp hfpq hfpq_exp ht1;omega
   rw [hq_ok,hs_ok,← hp_eq]
 · rw [hfy2,hB_tot]
   calc Multiset.replicate (r+2+r * (t - 1)) 3+(1::ₘMultiset.replicate (t - 1) 3)+Multiset.replicate t 3
       = 1::ₘ(Multiset.replicate (r+2+r * (t - 1)) 3+(Multiset.replicate (t - 1) 3+Multiset.replicate t 3)):=by
           simp only [← singleton_add];abel
     _=1::ₘMultiset.replicate A 3:=by
         rw [← replicate_add,← replicate_add];congr 2;clear * - hA_exp hA_eq ht_sub;omega
 · rw [hfz2,add_zero,show 2+t * 3=v by clear * - hv_eq;omega,hCp_sp]

private lemma _bm {d d2 p q s v A t r n_3s_1 n_z4_1 n_z4_2 n_z2_1 : ℕ}
   {Bp0 Cp0:Multiset ℕ}
   (hd_eq:p+q+s=d)
   (hB_tot:3::ₘBp0=Multiset.replicate A 3) (hd_A:d=1+3 * A)
   (ht_sub:t - 1+1=t) (hv_eq:v=3 * t+2)
   (hCp_sp:Cp0=v::ₘMultiset.replicate r (3 * t))
   (hA_eq:A=(r+2) * t+1)
   (hfpq:p+q=(r+2) * (t+1)+2)
   (h3s_le:n_3s_1≤ r * (t - 1))
   (hz4_sum:n_z4_1+n_z4_2=t - 1) (hn21_le:n_z2_1≤ t)
   (hneed_sum:n_z4_1+n_z2_1+n_3s_1+(r+3)=p)
   (hd2_eq:d2=(r+2) * 3+r * (t - 1) * 3+(1+3 * n_z4_1)+n_z4_2 * 3)
   (x2 y2 z2:Perm (Fin d2)) (w21 w22:Fin d2)
   (hxyz2:x2 * y2 * z2=1) (htr2:Transitive x2 y2 z2)
   (hfx2:fullCycleType x2=(r+2+n_3s_1+(1+n_z4_1))::ₘ(r+2+(r * (t - 1) - n_3s_1)+n_z4_2) ::ₘ
     Multiset.replicate (r+2+r * (t - 1) * 2+(1+3 * n_z4_1 - (1+n_z4_1))+n_z4_2 * 2) 1)
   (hfy2:fullCycleType y2=1::ₘMultiset.replicate (r+2+r * (t - 1)+(t - 1)) 3)
   (hfz2:fullCycleType z2=2::ₘ(v::ₘMultiset.replicate r (3 * t)))
   (h21_2:oL z2 w21=2) (h22_2:oL z2 w22=2) (h2sc_2:z2.SameCycle w22 w21)
   (hx21_2:oL x2 (y2 w21)=r+2+n_3s_1+(1+n_z4_1))
   (hx22_2:oL x2 (y2 w22)=r+2+(r * (t - 1) - n_3s_1)+n_z4_2)
   (hnx2_2 : ¬ x2.SameCycle (y2 w21) (y2 w22)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0∧x * y * z=1∧Transitive x y z:=by
 have hstep3 : ∃ (x3 y3 z3:Perm (Fin (d2+n_z2_1 * 3))) (v22:Fin (d2+n_z2_1 * 3)),
     x3 * y3 * z3=1∧Transitive x3 y3 z3 ∧
     fullCycleType x3=p::ₘ(r+2+(r * (t - 1) - n_3s_1)+n_z4_2) ::ₘ
       Multiset.replicate (r+2+r * (t - 1) * 2+(1+3 * n_z4_1 - (1+n_z4_1))+n_z4_2 * 2+n_z2_1 * 2) 1 ∧
     fullCycleType y3=1::ₘMultiset.replicate (r+2+r * (t - 1)+(t - 1)+n_z2_1) 3 ∧
     fullCycleType z3=(2+n_z2_1 * 3)::ₘ(v::ₘMultiset.replicate r (3 * t)) ∧
     oL z3 v22=2+n_z2_1 * 3∧oL x3 (y3 v22)=r+2+(r * (t - 1) - n_3s_1)+n_z4_2:=by
   by_cases h21_0:n_z2_1=0
   · rw [h21_0];simp only [zero_mul,add_zero]
     refine ⟨x2,y2,z2,w22,hxyz2,htr2,by rw [hfx2];congr 1;clear * - hneed_sum h21_0;omega,
       hfy2,hfz2,h22_2,hx22_2⟩
   · have hstar21:=_Z n_z2_1 3 (by clear * - h21_0;omega) (by decide)
     have hfx2_sw:fullCycleType x2=(r+2+(r * (t - 1) - n_3s_1)+n_z4_2) ::ₘ
         (r+2+n_3s_1+(1+n_z4_1)) ::ₘ
         Multiset.replicate (r+2+r * (t - 1) * 2+(1+3 * n_z4_1 - (1+n_z4_1))+n_z4_2 * 2) 1:=by
       rw [hfx2,cons_swap]
     rcases _j x2 y2 z2 w21 hxyz2 htr2 hfx2_sw hfy2 hfz2 h21_2 hx21_2 hstar21 with
       ⟨x3,y3,z3,hfx3,hfy3,hfz3,hxyz3,htr3,_,_,_,hzoL_s3,hxoL_o3,_,_,_,_⟩
     have hcard21:(Multiset.replicate n_z2_1 3).card+(0:Multiset ℕ).card=n_z2_1:=by
       simp only [card_replicate,card_zero,add_zero]
     have hsub21:n_z2_1 * 3 - n_z2_1=n_z2_1 * 2:=by clear * -;omega
     rw [hcard21,hsub21,cons_swap] at hfx3
     refine ⟨x3,y3,z3,finSumFinEquiv (Sum.inl w22),hxyz3,htr3,
       by rw [hfx3];congr 1;clear * - hneed_sum;omega,?_,
       by rw [hfz3,add_zero],hzoL_s3 w22 h2sc_2.symm,(hxoL_o3 w22 hnx2_2).1.trans hx22_2⟩
     rw [hfy3]
     calc (1::ₘMultiset.replicate (r+2+r * (t - 1)+(t - 1)) 3)+Multiset.replicate n_z2_1 3
         = 1::ₘ(Multiset.replicate (r+2+r * (t - 1)+(t - 1)) 3+Multiset.replicate n_z2_1 3):=by
             simp only [← singleton_add];abel
       _=1::ₘMultiset.replicate (r+2+r * (t - 1)+(t - 1)+n_z2_1) 3:=by rw [← replicate_add]
 rcases hstep3 with ⟨x3,y3,z3,v22,hxyz3,htr3,hfx3,hfy3,hfz3,hzv22,hxv22⟩;set n_z2_2:=t - n_z2_1
 have hz2_sum:n_z2_1+n_z2_2=t:=by dsimp only [n_z2_2];clear * - hn21_le;omega
 have h3s_sub:r * (t - 1) - n_3s_1+n_3s_1=r * (t - 1):=Nat.sub_add_cancel h3s_le
 have h13_sub:1+3 * n_z4_1 - (1+n_z4_1)=2 * n_z4_1:=by clear * -;omega
 have hA_exp:(r+2) * t=r * (t - 1)+r+2 * t:=by
   rw [← ht_sub];simp only [Nat.add_sub_cancel];ring
 have hfpq_exp:(r+2) * (t+1)=r * (t - 1)+2 * r+2 * t+2:=by
   rw [← ht_sub];simp only [Nat.add_sub_cancel];ring
 by_cases h22_0:n_z2_2=0
 · apply _a2 (show d2+n_z2_1 * 3=d by
     clear * - hd2_eq hA_exp hA_eq hd_A ht_sub h22_0 hz4_sum hz2_sum;omega)
   refine ⟨x3,y3,z3,?_,?_,?_,hxyz3,htr3⟩
   · rw [hfx3]
     have hq3:r+2+(r * (t - 1) - n_3s_1)+n_z4_2=q:=by
       clear * - hfpq hfpq_exp hneed_sum h3s_sub h22_0 hz4_sum hz2_sum ht_sub;omega
     have hs3:r+2+r * (t - 1) * 2+(1+3 * n_z4_1 - (1+n_z4_1))+n_z4_2 * 2+n_z2_1 * 2=s:=by
       clear * - hd_eq hd_A hA_eq hA_exp hfpq hfpq_exp h22_0 hz4_sum hz2_sum ht_sub h13_sub;omega
     rw [hq3,hs3]
   · rw [hfy3,hB_tot];congr 2;clear * - hA_eq hA_exp ht_sub h22_0 hz2_sum;omega
   · rw [hfz3,show 2+n_z2_1 * 3=v by clear * - hv_eq hz2_sum h22_0;omega,hCp_sp]
 · have hstar22:=_Z n_z2_2 3 (by clear * - h22_0;omega) (by decide)
   rcases _j x3 y3 z3 v22 hxyz3 htr3 hfx3 hfy3 hfz3 hzv22 hxv22 hstar22 with
     ⟨x4,y4,z4,hfx4,hfy4,hfz4,hxyz4,htr4,_,_,_,_,_,_,_,_,_⟩
   have hcard22:(Multiset.replicate n_z2_2 3).card+(0:Multiset ℕ).card=n_z2_2:=by
     simp only [card_replicate,card_zero,add_zero]
   have hsub22:n_z2_2 * 3 - n_z2_2=n_z2_2 * 2:=by clear * -;omega
   rw [hcard22,hsub22] at hfx4
   apply _a2 (show d2+n_z2_1 * 3+n_z2_2 * 3=d by
     clear * - hd2_eq hA_exp hA_eq hd_A ht_sub hz4_sum hz2_sum;omega)
   refine ⟨x4,y4,z4,?_,?_,?_,hxyz4,htr4⟩
   · rw [hfx4]
     have hq4:r+2+(r * (t - 1) - n_3s_1)+n_z4_2+n_z2_2=q:=by
       clear * - hfpq hfpq_exp hneed_sum h3s_sub hz4_sum hz2_sum ht_sub;omega
     have hs4:r+2+r * (t - 1) * 2+(1+3 * n_z4_1 - (1+n_z4_1))+n_z4_2 * 2+n_z2_1 * 2+n_z2_2 * 2=s:=by
       clear * - hd_eq hd_A hA_eq hA_exp hfpq hfpq_exp hz4_sum hz2_sum ht_sub h13_sub;omega
     rw [hq4,hs4]
   · rw [hfy4,hB_tot]
     calc (1::ₘMultiset.replicate (r+2+r * (t - 1)+(t - 1)+n_z2_1) 3)+Multiset.replicate n_z2_2 3
         = 1::ₘ(Multiset.replicate (r+2+r * (t - 1)+(t - 1)+n_z2_1) 3+Multiset.replicate n_z2_2 3):=by
             simp only [← singleton_add];abel
       _=1::ₘMultiset.replicate A 3:=by
           rw [← replicate_add];congr 2;clear * - hA_eq hA_exp ht_sub hz2_sum;omega
   · rw [hfz4,add_zero,show 2+n_z2_1 * 3+n_z2_2 * 3=v by clear * - hv_eq hz2_sum;omega,hCp_sp]

private lemma _bM {d p q s v A t r : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hpq:p≤ q) (hd_eq:p+q+s=d)
   (hB_tot:3::ₘBp0=Multiset.replicate A 3) (hd_A:d=1+3 * A)
   (ht1:1≤ t) (hv_eq:v=3 * t+2)
   (hCp_sp:Cp0=v::ₘMultiset.replicate r (3 * t))
   (hA_eq:A=(r+2) * t+1)
   (hfpq:p+q=(r+2) * (t+1)+2)
   (hp_gt:r+3≤ p) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0∧x * y * z=1∧Transitive x y z:=by
 have ht_sub:t - 1+1=t:=by clear * - ht1;omega
 set need1:=p - (r+3);set n_z4_1:=min need1 (t - 1);set rem1:=need1 - n_z4_1;set n_z2_1:=min rem1 t;set n_3s_1:=rem1 - n_z2_1
 have h3s_le:n_3s_1≤ r * (t - 1):=by
   have hneed_add:need1+(r+3)=p:=by dsimp only [need1];clear * - hp_gt;omega
   have hfpq_exp:(r+2) * (t+1)=r * (t - 1)+2 * r+2 * t+2:=by
     rw [← ht_sub];simp only [Nat.add_sub_cancel];ring
   have htot:need1≤ (t - 1)+t+r * (t - 1):=by
     clear * - hfpq hfpq_exp hneed_add hpq ht_sub;omega
   dsimp only [n_3s_1,n_z2_1,rem1,n_z4_1];clear * - htot;omega
 rcases _bn r (t - 1) n_3s_1 h3s_le with ⟨L3,hL3_len,hL3_sum,hL3_fst,hL3_snd⟩
 rcases _az (r+2) (by clear * -;omega) L3 (by clear * - hL3_len;omega) with
   ⟨x0,y0,z0,u41,u42,u21,u22,hxyz0,htr0,hfx0,hfy0,hfz0,
    h41,h42,h4sc,h21,h22,h2sc,h42d,hx41,hx42,hnx4,hx421,hx422⟩
 have hL3_tot:(L3.map (fun q => q.1+q.2)).sum=r * (t - 1):=by
   have h1:L3.map (fun q => q.1+q.2)=List.replicate r (t - 1) :=
     List.eq_replicate_iff.mpr ⟨by simp [hL3_len],fun a ha => by
       rcases List.mem_map.mp ha with ⟨q,hq,rfl⟩;exact hL3_sum q hq⟩
   rw [h1];simp
 have hL3_z:(L3.map (fun q => (1+q.1+q.2) * 3):Multiset ℕ)=Multiset.replicate r (3 * t):=by
   have h1:L3.map (fun q => (1+q.1+q.2) * 3)=List.replicate r (3 * t) :=
     List.eq_replicate_iff.mpr ⟨by simp [hL3_len],fun a ha => by
       rcases List.mem_map.mp ha with ⟨q,hq,rfl⟩;have:=hL3_sum q hq;clear * - this ht_sub;omega⟩
   rw [h1];rfl
 conv_rhs at hfx0 => rw [hL3_fst,hL3_snd,hL3_tot]
 conv_rhs at hfy0 => rw [hL3_tot]
 conv_rhs at hx41 => rw [hL3_fst]
 conv_rhs at hx42 => rw [hL3_snd]
 rw [hL3_z,hL3_len,show r+2 - 2 - r=0 by clear * -;omega,replicate_zero,add_zero] at hfz0
 let d0:=(r+2) * 3+(L3.map (fun q => q.1+q.2)).sum * 3
 have hd0_eq:d0=(r+2) * 3+r * (t - 1) * 3:=by dsimp only [d0];rw [hL3_tot]
 have hn41_le:n_z4_1≤ t - 1:=Nat.min_le_right _ _;have hn41_le_need:n_z4_1≤ need1:=Nat.min_le_left _ _;have hn21_le:n_z2_1≤ t:=Nat.min_le_right _ _;have hn21_le_rem:n_z2_1≤ rem1:=Nat.min_le_left _ _
 have hneed_sum:n_z4_1+n_z2_1+n_3s_1+(r+3)=p:=by
   dsimp only [n_3s_1,rem1,need1];clear * - hn41_le_need hn21_le_rem hp_gt;omega

 have hT41:_h (1+3 * n_z4_1) (1::ₘMultiset.replicate n_z4_1 3) {1+3 * n_z4_1}:=by
   apply _k (2+n_z4_1)
     (by simp only [card_cons,card_replicate,card_singleton];clear * -;omega)
     cons_ne_zero (singleton_ne_zero _)
     (fun x hx => by
       rcases mem_cons.mp hx with rfl | hx'
       · decide
       · rw [mem_replicate] at hx';clear * - hx';omega)
     (fun y hy => by rw [mem_singleton.mp hy];clear * -;omega)
     (by simp only [sum_cons,sum_replicate,smul_eq_mul];clear * -;omega)
     (by simp only [sum_singleton])
   have hg1:((1::ₘMultiset.replicate n_z4_1 3)+{1+3 * n_z4_1}).gcd=1 :=
     _x (mem_add.mpr (Or.inl (mem_cons_self _ _)))
   rw [hg1,one_mul];simp only [card_cons,card_replicate,card_singleton];clear * -;omega
 have hfx0_sw:fullCycleType x0=(r+2+(r * (t - 1) - n_3s_1))::ₘ(r+2+n_3s_1) ::ₘ
     Multiset.replicate (r+2+r * (t - 1) * 2) 1:=by rw [hfx0,cons_swap]
 rcases _j x0 y0 z0 u41 hxyz0 htr0 hfx0_sw hfy0 hfz0 h41 hx41 hT41 with
   ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,hzsc1,_,hzoL_o1,hzoL_s1,hxoL_o1,hxoL_s1,hxsc1,_,_⟩
 let e1:Fin d0→ Fin (d0+(1+3 * n_z4_1)):=fun w => finSumFinEquiv (Sum.inl w)
 have hcard41:(1::ₘMultiset.replicate n_z4_1 3).card+(0:Multiset ℕ).card=1+n_z4_1:=by
   simp only [card_cons,card_replicate,card_zero,add_zero];clear * -;omega
 rw [hcard41,cons_swap] at hfx1;rw [add_zero] at hfz1

 set n_z4_2:=t - 1 - n_z4_1
 have hz4_sum:n_z4_1+n_z4_2=t - 1:=by dsimp only [n_z4_2];clear * - hn41_le;omega
 have hstep2 : ∃ (x2 y2 z2:Perm (Fin (d0+(1+3 * n_z4_1)+n_z4_2 * 3)))
     (w21 w22:Fin (d0+(1+3 * n_z4_1)+n_z4_2 * 3)),
     x2 * y2 * z2=1∧Transitive x2 y2 z2 ∧
     fullCycleType x2=(r+2+n_3s_1+(1+n_z4_1))::ₘ(r+2+(r * (t - 1) - n_3s_1)+n_z4_2) ::ₘ
       Multiset.replicate (r+2+r * (t - 1) * 2+(1+3 * n_z4_1 - (1+n_z4_1))+n_z4_2 * 2) 1 ∧
     fullCycleType y2=1::ₘMultiset.replicate (r+2+r * (t - 1)+(t - 1)) 3 ∧
     fullCycleType z2=2::ₘ(v::ₘMultiset.replicate r (3 * t)) ∧
     oL z2 w21=2∧oL z2 w22=2∧z2.SameCycle w22 w21 ∧
     oL x2 (y2 w21)=r+2+n_3s_1+(1+n_z4_1) ∧
     oL x2 (y2 w22)=r+2+(r * (t - 1) - n_3s_1)+n_z4_2 ∧
     ¬ x2.SameCycle (y2 w21) (y2 w22):=by
   have hnz21 : ¬ z0.SameCycle u41 u21:=h42d;have hnz22 : ¬ z0.SameCycle u41 u22:=fun h => h42d (h.trans h2sc);have hnx42 : ¬ x0.SameCycle (y0 u41) (y0 u42):=hnx4;have hnx22 : ¬ x0.SameCycle (y0 u41) (y0 u22):=fun h => hnx4 (h.trans hx422.symm)
   by_cases h42_0:n_z4_2=0
   · rw [h42_0];simp only [zero_mul,add_zero]
     refine ⟨x1,y1,z1,e1 u21,e1 u22,hxyz1,htr1,hfx1,?_,?_,
       (hzoL_o1 u21 hnz21).trans h21,(hzoL_o1 u22 hnz22).trans h22,hzsc1 _ _ h2sc,
       (hxoL_s1 u21 hx421).1.trans (by rw [hcard41]),
       (hxoL_o1 u22 hnx22).1.trans (by rw [← _b hx422,hx42]),
       fun h => (hxoL_o1 u22 hnx22).2 ((hxoL_s1 u21 hx421).2.trans h)⟩
     · rw [hfy1]
       calc Multiset.replicate (r+2+r * (t - 1)) 3+(1::ₘMultiset.replicate n_z4_1 3)
           = 1::ₘ(Multiset.replicate (r+2+r * (t - 1)) 3+Multiset.replicate n_z4_1 3):=by
               simp only [← singleton_add];abel
         _=1::ₘMultiset.replicate (r+2+r * (t - 1)+(t - 1)) 3:=by
             rw [← replicate_add];congr 2;clear * - hz4_sum h42_0;omega
     · rw [hfz1,cons_swap];congr 1;congr 1;clear * - hv_eq ht_sub hz4_sum h42_0;omega
   · have hstar42:=_Z n_z4_2 3 (by clear * - h42_0;omega) (by decide)
     rcases _j x1 y1 z1 (e1 u42) hxyz1 htr1 hfx1 hfy1 hfz1
         (hzoL_s1 u42 h4sc.symm) ((hxoL_o1 u42 hnx42).1.trans hx42) hstar42 with
       ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,hzsc2,_,hzoL2,_,hxoL_o2,hxoL_s2,_,_,_⟩
     have hcard42:(Multiset.replicate n_z4_2 3).card+(0:Multiset ℕ).card=n_z4_2:=by
       simp only [card_replicate,card_zero,add_zero]
     have hsub42:n_z4_2 * 3 - n_z4_2=n_z4_2 * 2:=by clear * -;omega
     rw [hcard42,hsub42] at hfx2
     have hnz4_21 : ¬ z1.SameCycle (e1 u42) (e1 u21):=fun h => by
       have h1:=(hzsc1 _ _ h4sc).symm.trans h;have ho:=_b h1;rw [hzoL_s1 u41 (SameCycle.refl _ _),(hzoL_o1 u21 hnz21).trans h21] at ho;clear * - ho;omega
     have hnz4_22 : ¬ z1.SameCycle (e1 u42) (e1 u22):=fun h => hnz4_21 (h.trans (hzsc1 _ _ h2sc))
     have hnx4_21 : ¬ x1.SameCycle (y1 (e1 u42)) (y1 (e1 u21)):=fun h =>
       (hxoL_o1 u42 hnx42).2 ((hxoL_s1 u21 hx421).2.trans h.symm)
     refine ⟨x2,y2,z2,finSumFinEquiv (Sum.inl (e1 u21)),finSumFinEquiv (Sum.inl (e1 u22)),
       hxyz2,htr2,hfx2,?_,?_,
       (hzoL2 (e1 u21) hnz4_21).trans ((hzoL_o1 u21 hnz21).trans h21),
       (hzoL2 (e1 u22) hnz4_22).trans ((hzoL_o1 u22 hnz22).trans h22),
       hzsc2 _ _ (hzsc1 _ _ h2sc),
       ((hxoL_o2 (e1 u21) hnx4_21).1.trans ((hxoL_s1 u21 hx421).1.trans (by rw [hcard41]))),
       ((hxoL_s2 (e1 u22) (hxsc1 _ _ hx422)).1.trans (by rw [hcard42])),
       fun h => (hxoL_o2 (e1 u21) hnx4_21).2 ((hxoL_s2 (e1 u22) (hxsc1 _ _ hx422)).2.trans h.symm)⟩
     · rw [hfy2]
       calc Multiset.replicate (r+2+r * (t - 1)) 3+(1::ₘMultiset.replicate n_z4_1 3)+Multiset.replicate n_z4_2 3
           = 1::ₘ(Multiset.replicate (r+2+r * (t - 1)) 3+(Multiset.replicate n_z4_1 3+Multiset.replicate n_z4_2 3)):=by
               simp only [← singleton_add];abel
         _=1::ₘMultiset.replicate (r+2+r * (t - 1)+(t - 1)) 3:=by
             rw [← replicate_add,← replicate_add];congr 2;clear * - hz4_sum;omega
     · rw [hfz2,add_zero,cons_swap];congr 1;congr 1;clear * - hv_eq ht_sub hz4_sum;omega
 rcases hstep2 with ⟨x2,y2,z2,w21,w22,hxyz2,htr2,hfx2,hfy2,hfz2,h21_2,h22_2,h2sc_2,hx21_2,hx22_2,hnx2_2⟩
 exact _bm hd_eq hB_tot hd_A ht_sub hv_eq hCp_sp hA_eq hfpq
   h3s_le hz4_sum hn21_le hneed_sum (by rw [hd0_eq]) x2 y2 z2 w21 w22
   hxyz2 htr2 hfx2 hfy2 hfz2 h21_2 h22_2 h2sc_2 hx21_2 hx22_2 hnx2_2

private lemma _bF {d p q s v A rC k1 k2 : ℕ} {Bp0 Cp0 Bp1 Cp1:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hd_eq:p+q+s=d) (hv4:4≤ v)
   (hBp_card2:2≤ Bp0.card) (hA_card:A=Bp0.card+1)
   (hB_tot:3::ₘBp0=Multiset.replicate A 3) (hd_A:d=1+3 * A)
   (hC_sum:v+Cp0.sum=d) (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v)
   (hstar : ¬ (3 * (p - 1)+2≤ v∧3 * (p - 1)+q+1≤ d∧p≤ A))
   (hrC_nd3 : ¬ (3 ∣ rC)) (hrC_min : ∀ y ∈ Cp0,¬ (3 ∣ y)→ rC≤ y)
   (hrC_bd:2≤ rC∧rC≤ v)
   (hCp_eq:Cp0=rC::ₘCp1)
   (hCp1_sub : ∀ y ∈ Cp1,y ∈ Cp0)
   (hCp1_ge : ∀ y ∈ Cp1,v - 2≤ y)
   (hLb_len:(Bp1.sort (· ≤ ·)).length=A - 2)
   (hLc_len:(Cp1.sort (· ≤ ·)).length=Cp1.card)
   (hLb_all3 : ∀ x ∈ Bp1.sort (· ≤ ·),x=3)
   (hLb_sum:1+3+3+(Bp1.sort (· ≤ ·)).sum=d)
   (hLc_sum:v+rC+(Cp1.sort (· ≤ ·)).sum=d)
   (hBC1:(Bp1.sort (· ≤ ·)).length+(Cp1.sort (· ≤ ·)).length=p+q - 5)
   (hk1B:k1 < (Bp1.sort (· ≤ ·)).length)
   (hkc1_pos:1≤ q - 2 - k1) (hkc1_le:q - 2 - k1≤ (Cp1.sort (· ≤ ·)).length)
   (hj1_p:3+_e (Bp1.sort (· ≤ ·)) k1 < 1+_f (Cp1.sort (· ≤ ·)) (q - 2 - k1))
   (hj1_q:(v - 1)+_e (Cp1.sort (· ≤ ·)) (q - 2 - k1 - 1) < 2+_f (Bp1.sort (· ≤ ·)) (k1+1))
   (hk2B:k2 < (Bp1.sort (· ≤ ·)).length)
   (hkc2_pos:1≤ p - 2 - k2) (hkc2_le:p - 2 - k2≤ (Cp1.sort (· ≤ ·)).length)
   (hj2_p:3+_e (Bp1.sort (· ≤ ·)) k2 < 1+_f (Cp1.sort (· ≤ ·)) (p - 2 - k2))
   (hj2_q:(v - 1)+_e (Cp1.sort (· ≤ ·)) (p - 2 - k2 - 1) < 2+_f (Bp1.sort (· ≤ ·)) (k2+1)) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v:=fun y hy => hCp_bd y (hCp1_sub y hy)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hLb_min : ∀ j,j≤ Lb.length→ _f Lb j=3 * j:=fun j hj => by
   rw [_W hLb_all3 hj,mul_comm]
 have hLb_max : ∀ j,j≤ Lb.length→ _e Lb j=3 * j:=fun j hj => by
   rw [_V hLb_all3 hj,mul_comm]
 have hLb0_3:Lb[0]'(by clear * - hk2B;omega)=3:=hLb_all3 _ (getElem_mem (by clear * - hk2B;omega))
 have hdd:=_aT hsort_b hsort_c le_rfl (by clear * - hv4;omega) (by omega) le_rfl hrC_bd.1 hrC_bd.2
   (fun y hy => (hLc_bd y hy).2) hLb_sum hLc_sum hBC1
   hk1B hkc1_pos hkc1_le hj1_p hj1_q hk2B hkc2_pos hkc2_le hj2_p hj2_q
 rcases hdd with ⟨hsum_B,hsum_C,hmc_ge,hdelta,_⟩
 have hrC_eq_v:rC=v:=by clear * - hdelta hrC_bd hLb0_3;omega
 have hmc_eq:_e Lc (q - 2 - k1 - 1)+_e Lc (p - 2 - k2 - 1)=Lc.sum:=by
   clear * - hdelta hmc_ge hrC_eq_v hLb0_3;omega
 have hkc1_ge2:2≤ q - 2 - k1:=by clear * - hsum_C hkc1_le hkc2_le hkc1_pos hkc2_pos;omega
 have hkc2_ge2:2≤ p - 2 - k2:=by clear * - hsum_C hkc1_le hkc2_le hkc1_pos hkc2_pos;omega
 have hLc_const:=_ao hsort_c (by clear * - hkc1_ge2;omega)
   (by clear * - hkc2_ge2;omega) hsum_C hmc_eq
 have hLc_pos:0 < Lc.length:=by clear * - hkc1_pos hkc1_le;omega
 set c0:=Lc[0]'hLc_pos;have hc0_in_Lc:c0 ∈ Lc:=getElem_mem hLc_pos
 have hc0_in_Cp1:c0 ∈ Cp1:=(mem_sort (· ≤ ·)).mp hc0_in_Lc
 have hCp1_all : ∀ y ∈ Cp1,y=c0:=fun y hy => hLc_const y ((mem_sort (· ≤ ·)).mpr hy)
 have hCp1_rep:Cp1=Multiset.replicate Lc.length c0 :=
   eq_replicate.mpr ⟨by clear * - hLc_len;omega,hCp1_all⟩
 have hc0_cases:c0=v∨3 ∣ c0:=by
   by_cases h3:3 ∣ c0
   · exact Or.inr h3
   · left;have hmem:c0 ∈ Cp0:=hCp1_sub c0 hc0_in_Cp1;have hle:=hrC_min c0 hmem h3;have hge:=(hCp_bd c0 hmem).2;clear * - hle hge hrC_eq_v;omega
 set t:=v / 3;have hv_nd3 : ¬ (3 ∣ v):=hrC_eq_v ▸ hrC_nd3
 have hv_mod:v % 3=1∨v % 3=2:=by
   have hlt:=Nat.mod_lt v (by decide:0 < 3)
   have hne0:v % 3≠ 0:=fun h => hv_nd3 (Nat.dvd_of_mod_eq_zero h);clear * - hlt hne0;omega
 have ht1:1≤ t:=by clear * - hv4 t;omega
 rcases hc0_cases with hc0_v | hc0_3
 · rcases hv_mod with he1 | he2
   ·
     have hv_eq:v=3 * t+1:=by have hdm:=(Nat.div_add_mod v 3).symm;clear * - hdm he1 t;omega
     have hL_mod:(Lc.length+2) % 3=1:=by
       have hcs:Lc.sum=Lc.length * v:=by
         rw [← sum_coe,sort_eq,hCp1_rep,sum_replicate,smul_eq_mul,hc0_v]
       have hlin:3 * ((Lc.length+2) * t)+(Lc.length+2)=1+3 * A:=by
         have hexp:Lc.length * v+2 * v=3 * ((Lc.length+2) * t)+(Lc.length+2):=by
           rw [hv_eq];ring
         clear * - hLc_sum hd_A hcs hrC_eq_v hexp;omega
       clear * - hlin;omega
     set m:=(Lc.length+1) / 3
     have hm1:1≤ m:=by clear * - hL_mod hLc_pos m;omega
     have hL_eq:Lc.length=3 * m - 1:=by clear * - hL_mod m;omega
     set kc1:=q - 2 - k1;set kc2:=p - 2 - k2;have hLc_v : ∀ x ∈ Lc,x=v:=fun x hx => (hLc_const x hx).trans hc0_v;have hmin1:_f Lc kc1=kc1 * v:=_W hLc_v hkc1_le
     have hmax1:_e Lc (kc1 - 1)=(kc1 - 1) * v:=_V hLc_v (by clear * - hkc1_le kc1;omega)
     have hmin2:_f Lc kc2=kc2 * v:=_W hLc_v hkc2_le
     have hmax2:_e Lc (kc2 - 1)=(kc2 - 1) * v:=_V hLc_v (by clear * - hkc2_le kc2;omega)
     rw [hLb_max k1 (by clear * - hk1B;omega),hmin1] at hj1_p
     rw [hLb_min (k1+1) (by clear * - hk1B;omega),hmax1] at hj1_q
     rw [hLb_max k2 (by clear * - hk2B;omega),hmin2] at hj2_p
     rw [hLb_min (k2+1) (by clear * - hk2B;omega),hmax2] at hj2_q
     have hA_e1:A=(3 * m+1) * t+m:=by
       have hcs:Lc.sum=(3 * m - 1) * v:=by
         rw [← sum_coe,sort_eq,hCp1_rep,sum_replicate,smul_eq_mul,hc0_v,hL_eq]
       have h3m_sub:3 * m - 1+1=3 * m:=by clear * - hm1;omega
       have h3mv:(3 * m - 1) * v+v=(3 * m) * v:=by
         calc (3 * m - 1) * v+v=((3 * m - 1)+1) * v:=by ring
           _=(3 * m) * v:=by rw [h3m_sub]
       have hexp:(3 * m) * v+v=3 * ((3 * m+1) * t+m)+1:=by rw [hv_eq];ring
       clear * - hd_A hLc_sum hcs h3mv hrC_eq_v hexp;omega
     have hkc_sum:kc1+kc2=3 * m+1:=by clear * - hsum_C hL_eq hkc1_pos hkc2_pos hm1 kc1 kc2;omega
     have hkc2_eq:kc2 * v=3 * k2+5:=by
       have hmul1:(kc1 - 1) * v+v=kc1 * v:=by
         calc (kc1 - 1) * v+v=((kc1 - 1)+1) * v:=by ring
           _=kc1 * v:=by rw [Nat.sub_add_cancel (by clear * - hkc1_pos kc1;omega)]
       have hmul2:(kc2 - 1) * v+v=kc2 * v:=by
         calc (kc2 - 1) * v+v=((kc2 - 1)+1) * v:=by ring
           _=kc2 * v:=by rw [Nat.sub_add_cancel (by clear * - hkc2_pos kc2;omega)]
       have hsum_v:(kc1+kc2) * v=kc1 * v+kc2 * v:=Nat.add_mul _ _ _
       have hprod:(3 * m+1) * v=3 * ((3 * m+1) * t+m)+1:=by rw [hv_eq];ring
       rw [hkc_sum,hprod] at hsum_v
       have hv_sub:v - 1+1=v:=by clear * - hv4;omega
       have hA_sub:A - 2+2=A:=by clear * - hBp_card2 hA_card;omega
       clear * - hj1_p hj1_q hj2_p hj2_q hmul1 hmul2 hsum_v hsum_B hLb_len hA_e1 hv_sub hA_sub;omega
     set j:=(kc2 - 2) / 3
     have hkc2_j:kc2=3 * j+2:=by
       have hmod:(kc2 * v) % 3=2:=by clear * - hkc2_eq;omega
       have hv1:v % 3=1:=he1
       have hkm:kc2 % 3=2:=by rw [Nat.mul_mod,hv1,mul_one,Nat.mod_mod] at hmod;exact hmod
       clear * - hkm hkc2_ge2 kc2 j;omega
     have hjm:j < m:=by clear * - hkc2_j hkc2_le hL_eq hm1;omega
     have hk2_j:k2+1=j * v+2 * t:=by
       have hmul:kc2 * v=3 * (j * v)+2 * v:=by rw [hkc2_j];ring
       clear * - hkc2_eq hmul hv_eq ht1;omega
     have hp_e1:p=2 * t+3+j * (v+3):=by
       have hmul:j * (v+3)=j * v+3 * j:=by ring
       clear * - hk2_j hkc2_j hmul kc2 hkc2_pos;omega
     have hq_e1:q=2 * t+3+(m - 1 - j) * (v+3):=by
       have h1:j * (v+3)+(m - 1 - j) * (v+3)=(m - 1) * (v+3):=by
         rw [← Nat.add_mul,show j+(m - 1 - j)=m - 1 by clear * - hjm hm1;omega]
       have hm_v3:(m - 1) * (v+3)+(v+3)=m * (v+3):=by
         calc (m - 1) * (v+3)+(v+3)=((m - 1)+1) * (v+3):=by ring
           _=m * (v+3):=by rw [Nat.sub_add_cancel hm1]
       have hmv_exp:m * (v+3)=3 * (m * t)+4 * m:=by rw [hv_eq];ring
       have hA_exp:A=3 * (m * t)+t+m:=by rw [hA_e1];ring
       have hCp_c:Cp0.card=3 * m:=by
         rw [hCp_eq,hCp1_rep,hL_eq];simp only [card_cons,card_replicate];clear * - hm1;omega
       have hpq_s:p+q=A+3 * m+2:=by clear * - hCp_c hBC hp3 hA_card;omega
       clear * - h1 hm_v3 hmv_exp hA_exp hpq_s hp_e1 hv_eq;omega
     exact _bT hd_eq hB_tot hd_A ht1 hm1 hv_eq hjm hA_e1 hp_e1 hq_e1
       (by rw [hCp_eq,hrC_eq_v,hCp1_rep,hc0_v,hL_eq])
   ·
     have hv_eq:v=3 * t+2:=by have hdm:=(Nat.div_add_mod v 3).symm;clear * - hdm he2 t;omega
     have hL_mod:(Lc.length+2) % 3=2:=by
       have hcs:Lc.sum=Lc.length * v:=by
         rw [← sum_coe,sort_eq,hCp1_rep,sum_replicate,smul_eq_mul,hc0_v]
       have hlin:3 * ((Lc.length+2) * t)+2 * (Lc.length+2)=1+3 * A:=by
         have hexp:Lc.length * v+2 * v=3 * ((Lc.length+2) * t)+2 * (Lc.length+2):=by
           rw [hv_eq];ring
         clear * - hLc_sum hd_A hcs hrC_eq_v hexp;omega
       clear * - hlin;omega
     set m:=Lc.length / 3
     have hm1:1≤ m:=by clear * - hL_mod hLc_pos m;omega
     have hL_eq:Lc.length=3 * m:=by clear * - hL_mod m;omega
     set kc1:=q - 2 - k1;set kc2:=p - 2 - k2;have hLc_v : ∀ x ∈ Lc,x=v:=fun x hx => (hLc_const x hx).trans hc0_v;have hmin1:_f Lc kc1=kc1 * v:=_W hLc_v hkc1_le
     have hmax1:_e Lc (kc1 - 1)=(kc1 - 1) * v:=_V hLc_v (by clear * - hkc1_le kc1;omega)
     have hmin2:_f Lc kc2=kc2 * v:=_W hLc_v hkc2_le
     have hmax2:_e Lc (kc2 - 1)=(kc2 - 1) * v:=_V hLc_v (by clear * - hkc2_le kc2;omega)
     rw [hLb_max k1 (by clear * - hk1B;omega),hmin1] at hj1_p
     rw [hLb_min (k1+1) (by clear * - hk1B;omega),hmax1] at hj1_q
     rw [hLb_max k2 (by clear * - hk2B;omega),hmin2] at hj2_p
     rw [hLb_min (k2+1) (by clear * - hk2B;omega),hmax2] at hj2_q
     have hA_e2:A=(3 * m+2) * t+2 * m+1:=by
       have hcs:Lc.sum=(3 * m) * v:=by
         rw [← sum_coe,sort_eq,hCp1_rep,sum_replicate,smul_eq_mul,hc0_v,hL_eq]
       have hexp:(3 * m) * v+2 * v=3 * ((3 * m+2) * t+2 * m+1)+1:=by rw [hv_eq];ring
       clear * - hd_A hLc_sum hcs hrC_eq_v hexp;omega
     have hkc_sum:kc1+kc2=3 * m+2:=by clear * - hsum_C hL_eq hkc1_pos hkc2_pos kc1 kc2;omega
     have hkc2_eq:kc2 * v=3 * k2+5:=by
       have hmul1:(kc1 - 1) * v+v=kc1 * v:=by
         calc (kc1 - 1) * v+v=((kc1 - 1)+1) * v:=by ring
           _=kc1 * v:=by rw [Nat.sub_add_cancel (by clear * - hkc1_pos kc1;omega)]
       have hmul2:(kc2 - 1) * v+v=kc2 * v:=by
         calc (kc2 - 1) * v+v=((kc2 - 1)+1) * v:=by ring
           _=kc2 * v:=by rw [Nat.sub_add_cancel (by clear * - hkc2_pos kc2;omega)]
       have hsum_v:(kc1+kc2) * v=kc1 * v+kc2 * v:=Nat.add_mul _ _ _
       have hprod:(3 * m+2) * v=3 * ((3 * m+2) * t+2 * m+1)+1:=by rw [hv_eq];ring
       rw [hkc_sum,hprod] at hsum_v
       have hv_sub:v - 1+1=v:=by clear * - hv4;omega
       have hA_sub:A - 2+2=A:=by clear * - hBp_card2 hA_card;omega
       clear * - hj1_p hj1_q hj2_p hj2_q hmul1 hmul2 hsum_v hsum_B hLb_len hA_e2 hv_sub hA_sub;omega
     set j:=(kc2 - 1) / 3
     have hkc2_j:kc2=3 * j+1:=by
       have hmod:(kc2 * v) % 3=2:=by clear * - hkc2_eq;omega
       have hv2:v % 3=2:=he2
       have hkm:kc2 % 3=1:=by
         rw [Nat.mul_mod,hv2] at hmod
         have hlt:=Nat.mod_lt kc2 (by decide:0 < 3);clear * - hmod hlt;omega
       clear * - hkm hkc2_pos kc2 j;omega
     have hk2_j:k2+1=j * v+t:=by
       have hmul:kc2 * v=3 * (j * v)+v:=by rw [hkc2_j];ring
       clear * - hkc2_eq hmul hv_eq ht1;omega
     have hp_e2:p=t+2+j * (v+3):=by
       have hmul:j * (v+3)=j * v+3 * j:=by ring
       clear * - hk2_j hkc2_j hmul kc2 hkc2_pos;omega
     have hCp_sp:Cp0=Multiset.replicate (3 * m+1) v+Multiset.replicate 0 (3 * t):=by
       rw [hCp_eq,hrC_eq_v,hCp1_rep,hc0_v,hL_eq,replicate_zero,add_zero,← replicate_succ]
     exact _bo hd_eq hB_tot hd_A hC_sum hBC hA_card ht1 hv_eq hCp_sp
       (by clear * - hkc2_j hkc2_le hL_eq;omega) hp_e2
 ·
   have hc0_eq:c0=3 * t:=by
     have h1:v - 2≤ c0:=hCp1_ge c0 hc0_in_Cp1;have h2:c0≤ v:=(hCp1_bd c0 hc0_in_Cp1).2;rcases hc0_3 with ⟨q0,hq0⟩;clear * - h1 h2 hq0 hv_mod t;omega
   have hv_eq:v=3 * t+2:=by
     have hcs:Lc.sum=3 * (Lc.length * t):=by
       rw [← sum_coe,sort_eq,hCp1_rep,sum_replicate,smul_eq_mul,hc0_eq];ring
     clear * - hLc_sum hd_A hcs hrC_eq_v hv_mod t;omega
   set r:=Lc.length
   have hCp_sp:Cp0=v::ₘMultiset.replicate r (3 * t):=by
     rw [hCp_eq,hrC_eq_v,hCp1_rep,hc0_eq]
   have hA_eq:A=(r+2) * t+1:=by
     have hcs:Lc.sum=r * (3 * t):=by
       rw [← sum_coe,sort_eq,hCp1_rep,sum_replicate,smul_eq_mul,hc0_eq]
     have hexp:r * (3 * t)+2 * v=3 * ((r+2) * t+1)+1:=by rw [hv_eq];ring
     clear * - hd_A hLc_sum hcs hrC_eq_v hexp;omega
   have hfpq:p+q=(r+2) * (t+1)+2:=by
     have h1:Cp0.card=r+1:=by rw [hCp_sp];simp only [card_cons,card_replicate]
     have hlin:p+q=A+r+3:=by clear * - h1 hBC hp3 hA_card;omega
     have hexp:(r+2) * (t+1)=(r+2) * t+r+2:=by ring
     clear * - hA_eq hlin hexp;omega
   by_cases hpr:p≤ r+1
   · have hp3_t1:p=3→ t=1:=by
       intro hp3_eq;by_contra ht_ne;have ht2:2≤ t:=by clear * - ht1 ht_ne;omega
       apply hstar;rw [hp3_eq];change 8≤ v∧6+q+1≤ d∧3≤ A
       exact ⟨by clear * - hv_eq ht2;omega,
         by clear * - hA_eq hd_A hfpq hp3_eq ht2;nlinarith only [hA_eq,hd_A,hfpq,hp3_eq,ht2],
         by clear * - hA_eq ht2;nlinarith only [hA_eq,ht2]⟩
     exact _bN hp3 hd_eq hB_tot hd_A ht1 hv_eq hCp_sp hA_eq hfpq hpr hp3_t1
   · by_cases hp_eq:p=r+2
     · exact _bL hd_eq hB_tot hd_A ht1 hv_eq hCp_sp hA_eq hfpq hp_eq
     · exact _bM hpq hd_eq hB_tot hd_A ht1 hv_eq hCp_sp hA_eq hfpq (by clear * - hpr hp_eq;omega)

private lemma _bG {d p q s v : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hv4:4≤ v)
   (hBp_all3 : ∀ x ∈ Bp0,x=3) (hBp_card2:2≤ Bp0.card)
   (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v) (hCp_card2:2≤ Cp0.card)
   (hB_sum:1+3+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (_hCgcd:(v::ₘCp0).gcd=1) (hBCgcd:(Bp0+Cp0).gcd=1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 set A:=Bp0.card+1
 have hBp_rep:Bp0=Multiset.replicate (A - 1) 3:=eq_replicate.mpr ⟨by omega,hBp_all3⟩
 have hB_tot:3::ₘBp0=Multiset.replicate A 3:=by
   rw [hBp_rep,← replicate_succ,Nat.sub_add_cancel (by clear * - A;omega)]
 have hd_A:d=1+3 * A:=by
   have hs:Bp0.sum=(A - 1) * 3:=by rw [hBp_rep,sum_replicate,smul_eq_mul]
   omega

 by_cases hstar:3 * (p - 1)+2≤ v∧3 * (p - 1)+q+1≤ d∧p≤ A
 · have hsp:Multiset.replicate (p - 1) 3+Multiset.replicate (A - (p - 1)) 3=3::ₘBp0:=by
     rw [← replicate_add,Nat.add_sub_cancel' (by omega),hB_tot]
   apply _bD hp3 hpq hd_eq hsp (by simp) (card_pos.mp (by simp;omega))
     (by simp only [card_cons];omega)
     (fun x hx => by rcases mem_cons.mp hx with rfl | h;omega;rw [hBp_all3 x h];omega)
     (fun y hy => (hCp_bd y hy).1) (by simp only [sum_cons];omega) hC_sum
     (by simp [sum_replicate,smul_eq_mul];omega)
     (by simp [sum_replicate,smul_eq_mul];omega)
     ⟨3,mem_replicate.mpr ⟨by omega,rfl⟩,Or.inl le_rfl⟩

 have hex_nd3 : ∃ y ∈ Cp0,¬ (3 ∣ y):=by
   by_contra hall;push Not at hall
   have h3dvd : ∀ z ∈ Bp0+Cp0,3 ∣ z:=fun z hz => by
     rcases mem_add.mp hz with hb | hc;rw [hBp_all3 z hb];exact hall z hc
   have h3g:3 ∣ (Bp0+Cp0).gcd:=Multiset.dvd_gcd.mpr h3dvd;rw [hBCgcd] at h3g;omega
 have hex_min : ∃ rC ∈ Cp0,¬ (3 ∣ rC) ∧ ∀ y ∈ Cp0,¬ (3 ∣ y)→ rC≤ y:=by
   let S:=(Cp0.filter (fun y => ¬ (3 ∣ y))).toFinset
   have hne:S.Nonempty:=by
     rcases hex_nd3 with ⟨y,hy,hnd⟩;exact ⟨y,mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hy,hnd⟩)⟩
   refine ⟨S.min' hne,?_,?_,?_⟩
   · exact (Multiset.mem_filter.mp (mem_toFinset.mp (Finset.min'_mem S hne))).1
   · exact (Multiset.mem_filter.mp (mem_toFinset.mp (Finset.min'_mem S hne))).2
   · intro y hy hnd;exact Finset.min'_le S y (mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hy,hnd⟩))
 rcases hex_min with ⟨rC,hrC_mem,hrC_nd3,hrC_min⟩;have hrC_bd:2≤ rC∧rC≤ v:=hCp_bd rC hrC_mem;set Bp1:=Multiset.replicate (A - 2) 3;set Cp1:=Cp0.erase rC
 have hBp_eq:Bp0=3::ₘBp1:=by rw [hBp_rep,← replicate_succ];congr 1;clear * - hBp_card2 A;omega
 have hCp_eq:Cp0=rC::ₘCp1:=(cons_erase hrC_mem).symm;have hBp1_card:Bp1.card=A - 2:=card_replicate _ _
 have hBp1_sum:Bp1.sum=(A - 2) * 3:=by simp [Bp1,sum_replicate,smul_eq_mul]
 have hCp1_card:Cp1.card+1=Cp0.card:=by simpa [card_cons] using (congrArg Multiset.card hCp_eq).symm
 have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by simpa [sum_cons] using (congrArg Multiset.sum hCp_eq).symm
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_len:Lb.length=A - 2:=by rw [length_sort,hBp1_card]
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLb_all3 : ∀ x ∈ Lb,x=3:=fun x hx => by
   have:=(mem_sort (· ≤ ·)).mp hx;rw [mem_replicate] at this;exact this.2
 have hLb_sum:1+3+3+Lb.sum=d:=by
   have h1:Lb.sum=Bp1.sum:=by rw [← sum_coe,sort_eq]
   clear * - h1 hBp1_sum hd_A hBp_card2 A;omega
 have hLc_sum:v+rC+Lc.sum=d:=by
   have h1:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
   clear * - h1 hCp1_sum hC_sum;omega
 have hBC1:Lb.length+Lc.length=p+q - 5:=by
   clear * - hLb_len hLc_len hCp1_card hBC hBp_card2 hCp_card2 A;omega
 have hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ 3:=fun x hx => by rw [mem_replicate] at hx;omega
 have hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v:=fun y hy => hCp_bd y (mem_of_mem_erase hy)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ 3:=fun x hx => hBp1_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hB_res_eq:1::ₘ3::ₘBp0=1::ₘ3::ₘ({3}+Bp1):=by rw [hBp_eq,singleton_add]
 have hC_res_eq:v::ₘCp0=v::ₘ({rC}+Cp1):=by rw [hCp_eq,singleton_add]

 have hep_p:=_aJ hsort_b hsort_c hp3 hpq hs2 hd_eq le_rfl (by clear * - hv4;omega)
   (by omega) le_rfl hrC_bd.1 hrC_bd.2 hLb_bd hLc_bd hLb_sum hLc_sum hBC1
   (by clear * - hLb_len hBp_card2 A;omega) (by clear * - hLc_len hCp1_card hCp_card2;omega)
 rcases _ay (B_res:={3}) (C_res:={rC}) hsort_b hsort_c hp3 (by clear * - hp3 hpq;omega) hs2 hd_eq
     le_rfl (by clear * - hv4;omega) (by clear * - hv4;omega)
     (by simp only [card_singleton,sum_singleton];clear * - hrC_bd;omega) hLb_bd hLc_bd
     (by simpa using hLb_sum) (by simpa using hLc_sum)
     (by simp only [card_singleton];clear * - hBC1 hp3 hpq;omega)
     (by simp only [card_singleton];clear * - hp3 hpq;omega) hep_p.1 hep_p.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k2,hk2B,hkc2_pos,hkc2_le,hj2_p,hj2_q⟩
 · rw [hB_res_eq,hC_res_eq]
   exact _R hp3 (by clear * - hp3 hpq;omega) hd_eq hv4 (by omega) le_rfl hrC_bd hrC_nd3
     (fun x hx => by rw [mem_replicate] at hx;exact hx.2) hCp1_bd
     (by clear * - hBp1_sum hd_A hBp_card2 A;omega)
     (by clear * - hCp1_sum hC_sum;omega)
     (by clear * - hBp1_card hCp1_card hBC hBp_card2 hCp_card2 A;omega)
     (by rw [hBp1_card,← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov

 have hgc:=_bt hsort_b hsort_c hk2B hkc2_pos hkc2_le hj2_p hj2_q
 have hLb0_3:Lb[0]'(by clear * - hk2B;omega)=3:=hLb_all3 _ (getElem_mem (by clear * - hk2B;omega))
 have hLc0_ge:v - 2≤ Lc[0]'(by clear * - hkc2_pos hkc2_le;omega):=by clear * - hgc hLb0_3;omega
 have hCp1_ge : ∀ y ∈ Cp1,v - 2≤ y:=fun y hy => by
   have hmem:y ∈ Lc:=(mem_sort (· ≤ ·)).mpr hy
   rcases List.mem_iff_getElem.mp hmem with ⟨i,hi,rfl⟩
   by_cases hi0:i=0
   · subst hi0;exact hLc0_ge
   · have:=List.pairwise_iff_getElem.mp hsort_c 0 i (by clear * - hi;omega) hi (by clear * - hi0;omega)
     clear * - this hLc0_ge;omega
 have hLb_min : ∀ j,j≤ Lb.length→ _f Lb j=3 * j:=fun j hj => by
   rw [_W hLb_all3 hj,mul_comm]
 have hLb_max : ∀ j,j≤ Lb.length→ _e Lb j=3 * j:=fun j hj => by
   rw [_V hLb_all3 hj,mul_comm]

 by_cases hQ_ok:Lc.length < q - 2→ rC+2≤ 3+3+_e Lb (p - 3)
 · have hep_q:=_aK hsort_b hsort_c hp3 hpq hs2 hd_eq le_rfl (by clear * - hv4;omega)
     (by omega) le_rfl hrC_bd.1 hrC_bd.2 hLb_bd hLc_bd hLb_sum hLc_sum hBC1
     hk2B hkc2_pos hkc2_le hj2_p hj2_q hQ_ok
   rcases _ay (B_res:={3}) (C_res:={rC}) hsort_b hsort_c (by clear * - hp3 hpq;omega) hp3 hs2
       (by clear * - hd_eq;omega) le_rfl (by clear * - hv4;omega) (by clear * - hv4;omega)
       (by simp only [card_singleton,sum_singleton];clear * - hrC_bd;omega) hLb_bd hLc_bd
       (by simpa using hLb_sum) (by simpa using hLc_sum)
       (by simp only [card_singleton];clear * - hBC1 hp3 hpq;omega)
       (by simp only [card_singleton];clear * - hp3;omega) hep_q.1 hep_q.2 with
     ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k1,hk1B,hkc1_pos,hkc1_le,hj1_p,hj1_q⟩
   · have hswap : ∃ x y z:Perm (Fin d),
         fullCycleType x=q::ₘp::ₘMultiset.replicate s 1 ∧
         fullCycleType y=1::ₘ3::ₘ({3}+Bp1)∧fullCycleType z=v::ₘ({rC}+Cp1) ∧
         x * y * z=1∧Transitive x y z :=
       _R (by clear * - hp3 hpq;omega) hp3 (by clear * - hd_eq;omega) hv4
         (by omega) le_rfl hrC_bd hrC_nd3
         (fun x hx => by rw [mem_replicate] at hx;exact hx.2) hCp1_bd
         (by clear * - hBp1_sum hd_A hBp_card2 A;omega)
         (by clear * - hCp1_sum hC_sum;omega)
         (by clear * - hBp1_card hCp1_card hBC hBp_card2 hCp_card2 A;omega)
         (by rw [hBp1_card,← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
     rcases hswap with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     exact ⟨x,y,z,by rw [hfx,cons_swap],by rwa [hB_res_eq],by rwa [hC_res_eq],hxyz,htr⟩
   · exact _bF hp3 hpq hd_eq hv4 hBp_card2 rfl hB_tot hd_A hC_sum hBC hCp_bd hstar
       hrC_nd3 hrC_min hrC_bd hCp_eq (fun y hy => mem_of_mem_erase hy) hCp1_ge
       hLb_len hLc_len hLb_all3 hLb_sum hLc_sum hBC1
       hk1B hkc1_pos hkc1_le hj1_p hj1_q hk2B hkc2_pos hkc2_le hj2_p hj2_q
 ·
   push Not at hQ_ok;rcases hQ_ok with ⟨hLc_lt,hrC_gt⟩
   have hp3_le:p - 3≤ Lb.length:=by clear * - hBC1 hLc_lt hp3 hpq;omega
   rw [hLb_max (p - 3) hp3_le] at hrC_gt
   rw [hLb_min (k2+1) (by clear * - hk2B;omega)] at hj2_q
   have hk2_eq:k2=p - 3:=by clear * - hrC_gt hrC_bd hj2_q hkc2_pos hp3;omega
   have hv_eq_rC:v=rC:=by clear * - hrC_gt hrC_bd hj2_q hk2_eq hp3;omega
   have hv_val:v=3 * p - 4:=by clear * - hrC_gt hrC_bd hj2_q hk2_eq hp3;omega
   set t:=p - 2
   have ht1:1≤ t:=by clear * - hp3 t;omega
   have hv_3t2:v=3 * t+2:=by clear * - hv_val hp3 t;omega
   have hCp1_in : ∀ y ∈ Cp1,y=3 * t∨y=v:=fun y hy => by
     have h1:=hCp1_ge y hy;have h2:=(hCp1_bd y hy).2
     by_cases h3:3 ∣ y
     · left;rcases h3 with ⟨q0,hq0⟩;clear * - h1 h2 hq0 hv_3t2;omega
     · right;have:=hrC_min y (mem_of_mem_erase hy) h3;clear * - this h2 hv_eq_rC;omega
   set rv:=Multiset.count v Cp1;set r3:=Multiset.count (3 * t) Cp1
   have hCp1_sp:Cp1=Multiset.replicate rv v+Multiset.replicate r3 (3 * t):=by
     apply Multiset.ext.mpr;intro x;rw [count_add,count_replicate,count_replicate]
     by_cases hxv:x=v
     · subst hxv;rw [if_pos rfl,if_neg (by clear * - hv_3t2;omega),add_zero]
     · by_cases hx3:x=3 * t
       · subst hx3;rw [if_neg (by clear * - hv_3t2;omega),if_pos rfl,zero_add]
       · rw [if_neg (Ne.symm hxv),if_neg (Ne.symm hx3),add_zero]
         exact count_eq_zero.mpr (fun hm => by rcases hCp1_in x hm with h | h;exact hx3 h;exact hxv h)
   have hrv_mod:(rv+2) % 3=2:=by
     have h1:=congrArg Multiset.sum hCp1_sp;simp only [sum_add,sum_replicate,smul_eq_mul] at h1
     have hlin:3 * ((rv+2) * t+r3 * t)+2 * (rv+2)=1+3 * A:=by
       nlinarith only [hC_sum,hd_A,h1,hCp1_sum,hv_eq_rC,hv_3t2]
     clear * - hlin;omega
   set m:=rv / 3
   have hrv_eq:rv=3 * m:=by clear * - hrv_mod m;omega
   have hCp_sp:Cp0=Multiset.replicate (3 * m+1) v+Multiset.replicate r3 (3 * t):=by
     rw [hCp_eq,← hv_eq_rC,hCp1_sp,hrv_eq,← cons_add,← replicate_succ]
   exact _bo hd_eq hB_tot hd_A hC_sum hBC rfl ht1 hv_3t2 hCp_sp (Nat.zero_le m) (by clear * - hp3 t;omega)

private lemma _bB {d p q s v : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hv4:4≤ v)
   (hBp_all2 : ∀ x ∈ Bp0,x=2) (hBp_card2:2≤ Bp0.card)
   (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v) (hCp_card2:2≤ Cp0.card)
   (hB_sum:1+3+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hCgcd:(v::ₘCp0).gcd=1) (hBCgcd:(Bp0+Cp0).gcd=1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 set b:=Bp0.card;have hBp_rep:Bp0=Multiset.replicate b 2:=eq_replicate.mpr ⟨rfl,hBp_all2⟩
 have hBp_sum:Bp0.sum=b * 2:=by rw [hBp_rep,sum_replicate,smul_eq_mul]

 by_cases hstar:2 * p≤ v∧2 * (p - 1)+q+1≤ d∧p - 1≤ b
 · have hsp:Multiset.replicate (p - 1) 2+(3::ₘMultiset.replicate (b - (p - 1)) 2)=3::ₘBp0:=by
     calc Multiset.replicate (p - 1) 2+(3::ₘMultiset.replicate (b - (p - 1)) 2)
         = 3::ₘ(Multiset.replicate (p - 1) 2+Multiset.replicate (b - (p - 1)) 2):=by
             simp only [← singleton_add];abel
       _=3::ₘBp0:=by rw [← replicate_add,Nat.add_sub_cancel' hstar.2.2,← hBp_rep]
   apply _bD hp3 hpq hd_eq hsp (by simp) cons_ne_zero
     (by simp only [card_cons];omega)
     (fun x hx => by rcases mem_cons.mp hx with rfl | h;omega;rw [hBp_all2 x h])
     (fun y hy => (hCp_bd y hy).1) (by simp only [sum_cons];omega) hC_sum
     (by simp [sum_replicate,smul_eq_mul];omega)
     (by simp [sum_replicate,smul_eq_mul];omega)
     ⟨3,mem_cons_self _ _,Or.inl le_rfl⟩

 have hex_odd : ∃ y ∈ Cp0,¬ (2 ∣ y):=by
   by_contra hall;push Not at hall
   have h2all : ∀ z ∈ Bp0+Cp0,2 ∣ z:=fun z hz => by
     rcases mem_add.mp hz with hb | hc;rw [hBp_all2 z hb];exact hall z hc
   have h2g:2 ∣ (Bp0+Cp0).gcd:=Multiset.dvd_gcd.mpr h2all;rw [hBCgcd] at h2g;omega
 rcases hex_odd with ⟨rC,hrC_mem,hrC_odd⟩;have hrC_bd:2≤ rC∧rC≤ v:=hCp_bd rC hrC_mem;set Bp1:=Multiset.replicate (b - 1) 2;set Cp1:=Cp0.erase rC
 have hBp_eq:Bp0=2::ₘBp1:=by rw [hBp_rep,← replicate_succ];congr 1;clear * - hBp_card2 b;omega
 have hCp_eq:Cp0=rC::ₘCp1:=(cons_erase hrC_mem).symm;have hBp1_card:Bp1.card=b - 1:=card_replicate _ _
 have hBp1_sum:Bp1.sum=(b - 1) * 2:=by simp [Bp1,sum_replicate,smul_eq_mul]
 have hCp1_card:Cp1.card+1=Cp0.card:=by simpa [card_cons] using (congrArg Multiset.card hCp_eq).symm
 have hCp1_sum:rC+Cp1.sum=Cp0.sum:=by simpa [sum_cons] using (congrArg Multiset.sum hCp_eq).symm
 set Lb:=Bp1.sort (· ≤ ·)
 set Lc:=Cp1.sort (· ≤ ·)
 have hsort_b:Lb.Pairwise (· ≤ ·):=pairwise_sort Bp1 (· ≤ ·)
 have hsort_c:Lc.Pairwise (· ≤ ·):=pairwise_sort Cp1 (· ≤ ·)
 have hLb_len:Lb.length=b - 1:=by rw [length_sort,hBp1_card]
 have hLc_len:Lc.length=Cp1.card:=length_sort (· ≤ ·)
 have hLb_all2 : ∀ x ∈ Lb,x=2:=fun x hx => by
   have:=(mem_sort (· ≤ ·)).mp hx;rw [mem_replicate] at this;exact this.2
 have hLb_sum:1+3+2+Lb.sum=d:=by
   have h1:Lb.sum=Bp1.sum:=by rw [← sum_coe,sort_eq]
   clear * - h1 hBp1_sum hBp_sum hB_sum hBp_card2 b;omega
 have hLc_sum:v+rC+Lc.sum=d:=by
   have h1:Lc.sum=Cp1.sum:=by rw [← sum_coe,sort_eq]
   clear * - h1 hCp1_sum hC_sum;omega
 have hBC1:Lb.length+Lc.length=p+q - 5:=by
   clear * - hLb_len hLc_len hCp1_card hBC hBp_card2 hCp_card2 b;omega
 have hBp1_bd : ∀ x ∈ Bp1,2≤ x∧x≤ 3:=fun x hx => by rw [mem_replicate] at hx;omega
 have hCp1_bd : ∀ y ∈ Cp1,2≤ y∧y≤ v:=fun y hy => hCp_bd y (mem_of_mem_erase hy)
 have hLb_bd : ∀ x ∈ Lb,2≤ x∧x≤ 3:=fun x hx => hBp1_bd x ((mem_sort (· ≤ ·)).mp hx)
 have hLc_bd : ∀ y ∈ Lc,2≤ y∧y≤ v:=fun y hy => hCp1_bd y ((mem_sort (· ≤ ·)).mp hy)
 have hB_res_eq:1::ₘ3::ₘBp0=1::ₘ3::ₘ({2}+Bp1):=by rw [hBp_eq,singleton_add]
 have hC_res_eq:v::ₘCp0=v::ₘ({rC}+Cp1):=by rw [hCp_eq,singleton_add]
 have hLb_min : ∀ j,j≤ Lb.length→ _f Lb j=2 * j:=fun j hj => by
   rw [_W hLb_all2 hj,mul_comm]
 have hLb_max : ∀ j,j≤ Lb.length→ _e Lb j=2 * j:=fun j hj => by
   rw [_V hLb_all2 hj,mul_comm]

 have hep_p:=_aJ hsort_b hsort_c hp3 hpq hs2 hd_eq le_rfl (by clear * - hv4;omega)
   le_rfl (by omega) hrC_bd.1 hrC_bd.2 hLb_bd hLc_bd hLb_sum hLc_sum hBC1
   (by clear * - hLb_len hBp_card2 b;omega) (by clear * - hLc_len hCp1_card hCp_card2;omega)
 rcases _ay (B_res:={2}) (C_res:={rC}) hsort_b hsort_c hp3 (by clear * - hp3 hpq;omega) hs2 hd_eq
     le_rfl (by clear * - hv4;omega) (by clear * - hv4;omega)
     (by simp only [card_singleton,sum_singleton];clear * - hrC_bd;omega) hLb_bd hLc_bd
     (by simpa using hLb_sum) (by simpa using hLc_sum)
     (by simp only [card_singleton];clear * - hBC1 hp3 hpq;omega)
     (by simp only [card_singleton];clear * - hp3 hpq;omega) hep_p.1 hep_p.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k2,hk2B,hkc2_pos,hkc2_le,hj2_p,hj2_q⟩
 · rw [hB_res_eq,hC_res_eq]
   exact _R hp3 (by clear * - hp3 hpq;omega) hd_eq hv4 le_rfl (by omega) hrC_bd hrC_odd
     (fun x hx => by rw [mem_replicate] at hx;exact hx.2) hCp1_bd
     (by clear * - hBp1_sum hBp_sum hB_sum hBp_card2 b;omega)
     (by clear * - hCp1_sum hC_sum;omega)
     (by clear * - hBp1_card hCp1_card hBC hBp_card2 hCp_card2 b;omega)
     (by rw [hBp1_card,← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov

 have hQ_ok:Lc.length < q - 2→ rC+2≤ 3+2+_e Lb (p - 3):=by
   intro hLc_lt
   have hp3_le:p - 3≤ Lb.length:=by clear * - hBC1 hLc_lt hp3 hpq;omega
   rw [hLb_max (p - 3) hp3_le]
   rw [hLb_min (k2+1) (by clear * - hk2B;omega)] at hj2_q
   have hv_le:v≤ 2 * p - 2:=by clear * - hj2_q hkc2_pos hp3;omega
   have hrC_le:rC≤ 2 * p - 3:=by
     by_contra hgt;have:rC=2 * p - 2:=by clear * - hgt hrC_bd hv_le hp3;omega
     exact hrC_odd ⟨p - 1,by clear * - this hp3;omega⟩
   clear * - hrC_le hp3;omega
 have hep_q:=_aK hsort_b hsort_c hp3 hpq hs2 hd_eq le_rfl (by clear * - hv4;omega)
   le_rfl (by omega) hrC_bd.1 hrC_bd.2 hLb_bd hLc_bd hLb_sum hLc_sum hBC1
   hk2B hkc2_pos hkc2_le hj2_p hj2_q hQ_ok
 rcases _ay (B_res:={2}) (C_res:={rC}) hsort_b hsort_c (by clear * - hp3 hpq;omega) hp3 hs2
     (by clear * - hd_eq;omega) le_rfl (by clear * - hv4;omega) (by clear * - hv4;omega)
     (by simp only [card_singleton,sum_singleton];clear * - hrC_bd;omega) hLb_bd hLc_bd
     (by simpa using hLb_sum) (by simpa using hLc_sum)
     (by simp only [card_singleton];clear * - hBC1 hp3 hpq;omega)
     (by simp only [card_singleton];clear * - hp3;omega) hep_q.1 hep_q.2 with
   ⟨k,hkB,hkf,hkcC,hov⟩ | ⟨k1,hk1B,hkc1_pos,hkc1_le,hj1_p,hj1_q⟩
 · have hswap : ∃ x y z:Perm (Fin d),
       fullCycleType x=q::ₘp::ₘMultiset.replicate s 1 ∧
       fullCycleType y=1::ₘ3::ₘ({2}+Bp1)∧fullCycleType z=v::ₘ({rC}+Cp1) ∧
       x * y * z=1∧Transitive x y z :=
     _R (by clear * - hp3 hpq;omega) hp3 (by clear * - hd_eq;omega) hv4
       le_rfl (by omega) hrC_bd hrC_odd
       (fun x hx => by rw [mem_replicate] at hx;exact hx.2) hCp1_bd
       (by clear * - hBp1_sum hBp_sum hB_sum hBp_card2 b;omega)
       (by clear * - hCp1_sum hC_sum;omega)
       (by clear * - hBp1_card hCp1_card hBC hBp_card2 hCp_card2 b;omega)
       (by rw [hBp1_card,← hLb_len];exact hkB) hkf (by rw [← hLc_len];exact hkcC) hov
   rcases hswap with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],by rwa [hB_res_eq],by rwa [hC_res_eq],hxyz,htr⟩

 exfalso
 have hdd:=_aT hsort_b hsort_c le_rfl (by clear * - hv4;omega) le_rfl (by omega) hrC_bd.1 hrC_bd.2
   (fun y hy => (hLc_bd y hy).2) hLb_sum hLc_sum hBC1
   hk1B hkc1_pos hkc1_le hj1_p hj1_q hk2B hkc2_pos hkc2_le hj2_p hj2_q
 rcases hdd with ⟨hsum_B,hsum_C,hmc_ge,hdelta,_⟩
 have hLb0_2:Lb[0]'(by clear * - hk1B;omega)=2:=hLb_all2 _ (getElem_mem (by clear * - hk1B;omega))
 have hrC_eq_v:rC=v:=by clear * - hdelta hrC_bd hLb0_2;omega
 have hmc_eq:_e Lc (q - 2 - k1 - 1)+_e Lc (p - 2 - k2 - 1)=Lc.sum:=by
   clear * - hdelta hmc_ge hrC_eq_v hLb0_2;omega
 have hkc1_ge2:2≤ q - 2 - k1:=by clear * - hsum_C hkc1_le hkc2_le hkc1_pos hkc2_pos;omega
 have hkc2_ge2:2≤ p - 2 - k2:=by clear * - hsum_C hkc1_le hkc2_le hkc1_pos hkc2_pos;omega
 have hLc_const:=_ao hsort_c (by clear * - hkc1_ge2;omega)
   (by clear * - hkc2_ge2;omega) hsum_C hmc_eq
 set c0:=Lc[0]'(by clear * - hkc1_pos hkc1_le;omega)
 have hc0_le:c0≤ v:=(hLc_bd c0 (getElem_mem (by clear * - hkc1_pos hkc1_le;omega))).2
 have hc0_ne_v:c0≠ v:=by
   intro heq
   have hvdvd : ∀ z ∈ v::ₘCp0,v ∣ z:=fun z hz => by
     rcases mem_cons.mp hz with rfl | hcp
     · exact dvd_rfl
     · rw [hCp_eq] at hcp;rcases mem_cons.mp hcp with rfl | hcp1
       · rw [hrC_eq_v]
       · rw [hLc_const z ((mem_sort (· ≤ ·)).mpr hcp1),heq]
   have hvg:=Multiset.dvd_gcd.mpr hvdvd;rw [hCgcd] at hvg;have hle:=Nat.le_of_dvd Nat.one_pos hvg;clear * - hle hv4;omega
 set kc2:=p - 2 - k2;have hmin2:_f Lc kc2=kc2 * c0:=_W hLc_const hkc2_le
 have hmax2:_e Lc (kc2 - 1)=(kc2 - 1) * c0:=_V hLc_const (by clear * - hkc2_le;omega)
 rw [hLb_max k2 (by clear * - hk2B;omega),hmin2] at hj2_p
 rw [hLb_min (k2+1) (by clear * - hk2B;omega),hmax2] at hj2_q
 have hmul:(kc2 - 1) * c0+c0=kc2 * c0:=by
   calc (kc2 - 1) * c0+c0=((kc2 - 1)+1) * c0:=by ring
     _=kc2 * c0:=by rw [Nat.sub_add_cancel (by clear * - hkc2_pos kc2;omega)]
 have hc0_eq:c0=v - 1:=by clear * - hj2_p hj2_q hmul hc0_le hc0_ne_v hv4;omega
 have hpar:kc2 * c0=2 * k2+3:=by clear * - hj2_p hj2_q hmul hc0_eq;omega
 have hc0_even:2 ∣ c0:=by
   have hv_odd : ¬ (2 ∣ v):=hrC_eq_v ▸ hrC_odd
   have hmod:v % 2=1:=by
     have hlt:=Nat.mod_lt v (by decide:0 < 2)
     have hne:v % 2≠ 0:=fun h => hv_odd (Nat.dvd_of_mod_eq_zero h);clear * - hlt hne;omega
   exact ⟨(v - 1) / 2,by clear * - hc0_eq hmod hv4;omega⟩
 have hlhs_even:2 ∣ (kc2 * c0):=dvd_mul_of_dvd_right hc0_even kc2;rw [hpar] at hlhs_even;rcases hlhs_even with ⟨m,hm⟩;clear * - hm;omega

private lemma _bC {d p q s v : ℕ} {Bp0 Cp0:Multiset ℕ}
   (hp3:3≤ p) (hpq:p≤ q) (hs2:2≤ s) (hd_eq:p+q+s=d)
   (hv4:4≤ v)
   (hBp_const:(∀ x ∈ Bp0,x=3)∨(∀ x ∈ Bp0,x=2))
   (hBp_card2:2≤ Bp0.card)
   (hCp_bd : ∀ y ∈ Cp0,2≤ y∧y≤ v) (hCp_card2:2≤ Cp0.card)
   (hB_sum:1+3+Bp0.sum=d) (hC_sum:v+Cp0.sum=d)
   (hBC:Bp0.card+Cp0.card=p+q - 3)
   (hCgcd:(v::ₘCp0).gcd=1) (hBCgcd:(Bp0+Cp0).gcd=1) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ3::ₘBp0 ∧
     fullCycleType z=v::ₘCp0 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hBp_const with hall3 | hall2
 · exact _bG hp3 hpq hs2 hd_eq hv4 hall3 hBp_card2 hCp_bd hCp_card2 hB_sum hC_sum hBC hCgcd hBCgcd
 · exact _bB hp3 hpq hs2 hd_eq hv4 hall2 hBp_card2 hCp_bd hCp_card2 hB_sum hC_sum hBC hCgcd hBCgcd

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2

open OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2 in

theorem OMA.solution:OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2:=by
 intro d p q s v Bp0 Cp0 hp3 hpq hs2 hd hv4 hBp_c hBp_c2 hCp_bd hCp_c3 hBs hCs hBC hCgcd hBCgcd
 exact _bC hp3 hpq hs2 hd hv4 hBp_c hBp_c2 hCp_bd (by omega) hBs hCs hBC hCgcd hBCgcd
