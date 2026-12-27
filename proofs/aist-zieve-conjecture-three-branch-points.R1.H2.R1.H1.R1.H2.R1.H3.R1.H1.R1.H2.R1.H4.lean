import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Leaf H4 of H3.R1.H1.R1.H2.R1 (b1 >= 2, sparse or w = v = 3)
-- Credit: @pokemonlover1234
--
-- Proves H4 of H3.R1.H1.R1.H2.R1: genus-0 one-sided r = 2 multi-leaf triples
-- (A = {p, q, 1^s}, 3 <= p <= q, s >= 2, B.count 1 >= 2, 1 notin C, w, v >= 3,
-- 3 in A -> 2 notin C, non-star-peel, and either w = v = 3 or sparse).
-- 1. (w, v) = (3, 3): cardinality + gcd forces B = {3^{s+1}, 1, 1}, C = {3^{s+1}, 2},
-- closed by a direct 2-edge gluing parity split into T1 (odd face) and T2 (even face).
-- 2. p = 3 (2 notin C, b1 = 2, v >= 4): closed by four direct 2-edge gluing rules
-- (min(C_rem) < w, min(B_rem) + 3 <= v, (w,v)=(3,4), v = w+1) plus a D_2 boosted
-- cycle + HasMultiTree construction for the unique residual B = {w^a, 1, 1}, v = w+2.
-- 3. 4 <= p <= q, w + v >= 7: exact 3-interval 1D Helly on f1 = q splits into
-- (a) valid interval k (closed unconditionally by h4_resolve_valid via discrete IVT
-- and Families E1/E2 without cardinality bounds s + 2 <= |B|, |C|), and
-- (b) (3, 3) jump (delta = minSum Lc j - minSum Lb (k+1) in {0, 1}; delta = 1 and
-- bumpable delta = 0 close via h4_glue_b0_w1 (2,1); rigid w >= 4 and w = 3 with
-- non-multiple of 3 close via 1-vertex digon gluing; rigid B = {3^{tm+t}, 1, 1},
-- C = {3t+2, (3t)^m} closes via a Fin 6 boosted D_2 map glued to two HasMultiTrees).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (add_cons card_add card_cons card_eq_one card_replicate coe_card coe_nil cons_add cons_erase cons_ne_zero cons_swap count_add count_eq_zero count_pos count_replicate eq_replicate_card exists_mem_of_ne_zero gcd_dvd le_sum_of_mem mem_add mem_coe mem_cons mem_erase_of_ne pair_comm replicate_add replicate_succ replicate_zero singleton_add sum_add sum_coe sum_erase)
open List (getElem_drop getElem_mem getElem_take length_cons length_drop length_take mem_iff_getElem mem_of_mem_drop sum_append)
open Finset (card_bij card_product card_univ disjoint_left mem_image mem_union mem_univ)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private lemma _aS {α β : Type*} [DecidableEq β]
   (s : Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h : f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bv {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha : g ∣ a:=hdvd a (Multiset.mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [Multiset.map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [Multiset.map_cons,Multiset.sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _ag {s : Multiset ℕ} (hs : s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,x≤ y:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmin⟩
     by_cases ham : a≤ m
     · refine ⟨a,Multiset.mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans ham (hmin y hyt)
     · refine ⟨m,Multiset.mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmin y hyt

private lemma _a0 {s : Multiset ℕ} (hs : s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmax⟩
     by_cases hma : m≤ a
     · refine ⟨a,Multiset.mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m,Multiset.mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma _h {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (Multiset.mem_cons_self _ _);have ht:=ih (fun x hx => h x (Multiset.mem_cons_of_mem hx));simp only [card_cons,Multiset.sum_cons,Nat.add_mul,one_mul];omega

private lemma _ac {s : Multiset ℕ} (hs : s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0 : s.gcd=0:=by omega
 have hx0 : x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _as {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
   (hb2 : 2≤ b.card) (hc2 : 2≤ c.card)
   (hbsum : b.sum=d) (hcsum : c.sum=d) (hle : b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1 : b.card * x≤ d:=hbsum ▸ _h hxb;have h2 : c.card * x≤ d:=hcsum ▸ _h hxc
 have h3 : (b.card+c.card) * x≤ 2 * d:=by rw [Nat.add_mul];omega
 set u:=b.card+c.card;set f:=d+2 - u
 have hu4 : 4≤ u:=by omega
 have hf1 : 1≤ f:=by omega
 have hd_eq : d=u+f - 2:=by omega
 by_contra hgt
 have hxf : f+1≤ x:=by omega
 have hmul : u * (f+1)≤ u * x:=Nat.mul_le_mul_left u hxf
 have hbound2 : u * (f+1)+4≤ 2 * u+2 * f:=by omega
 zify at hu4 hf1 hbound2
 nlinarith

private lemma _k {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _af {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s≠ 0:=by
 rintro rfl;simp at h

private lemma _f (s : Multiset ℕ) (a : ℕ) : s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _y (a b : ℕ) (s : Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_f,_f,cons_swap]

private lemma _ce {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab : a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _aE {m : Multiset ℕ} {k : ℕ} (hk : k≤ m.count 1) :
   ∃ r : Multiset ℕ,m=Multiset.replicate k 1+r:=by
 induction k generalizing m with
 | zero => exact ⟨m,by simp⟩
 | succ k ih =>
   have h1m : 1 ∈ m:=count_pos.mp (by omega)
   have hk' : k≤ (m.erase 1).count 1:=by
     rw [Multiset.count_erase_self];omega
   rcases ih hk' with ⟨r,hr⟩;refine ⟨r,?_⟩;rw [replicate_succ,cons_add,← hr,cons_erase h1m]

private lemma _a6 {α : Type*} (a : α) (l : List α) :
   ((a :: l : List α) : Multiset α)=a::ₘ(l : Multiset α):=rfl

private lemma _aU {m : Multiset ℕ} {k : ℕ}
   (h : ∀ x ∈ m,x=k) : m=Multiset.replicate m.card k :=
 eq_replicate_card.mpr h

private lemma _aZ {m : Multiset ℕ}
   (hpos : ∀ x ∈ m,0 < x) (hle3 : ∀ x ∈ m,x≤ 3) :
   m.card=m.count 1+m.count 2+m.count 3 ∧
   m.sum=m.count 1+2 * m.count 2+3 * m.count 3:=by
 induction m using Multiset.induction_on with
 | empty => simp
 | cons x s ih =>
   have hxpos : 0 < x:=hpos x (Multiset.mem_cons_self _ _);have hxle : x≤ 3:=hle3 x (Multiset.mem_cons_self _ _)
   have ⟨hcard,hsum⟩:=ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
     (fun y hy => hle3 y (Multiset.mem_cons_of_mem hy))
   have hx123 : x=1∨x=2∨x=3:=by omega
   rcases hx123 with rfl | rfl | rfl <;>
     simp <;> omega

private lemma _V {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L,a≤ x) :
   L.length * a≤ L.sum:=by
 induction L with
 | nil => simp
 | cons x t ih =>
   have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy => h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega

private lemma _Q {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L,x≤ a) :
   L.sum≤ L.length * a:=by
 induction L with
 | nil => simp
 | cons x t ih =>
   have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy => h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega

private lemma _bH (P : ℕ → Prop) [DecidablePred P] {lo hi : ℕ}
   (hlo : lo≤ hi) (hhi : P hi) :
   ∃ k,lo≤ k∧k≤ hi∧P k∧(lo < k→ ¬ P (k - 1)):=by
 induction hi with
 | zero => exact ⟨0,by omega,le_rfl,hhi,by omega⟩
 | succ m ih =>
   by_cases hlt : lo≤ m
   · by_cases hm : P m
     · rcases ih hlt hm with ⟨k,h1,h2,h3,h4⟩
       exact ⟨k,h1,by omega,h3,h4⟩
     · exact ⟨m+1,by omega,le_rfl,hhi,fun _ => by simpa using hm⟩
   · exact ⟨m+1,by omega,le_rfl,hhi,by omega⟩

private def _aB (G : ℕ) (L : List ℕ) : Prop :=
 ∀ i (hi : i+1 < L.length),L[i+1]≤ L[i]+G

private def _a (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def _b (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma _e {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij : i≤ j) (hj : j < L.length) : L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _ap {L : List ℕ} {k : ℕ} (hk : k≤ L.length) :
   (Finset.univ.filter (fun i : Fin L.length => i.val < k)).sum (fun i => L[i.val])=_a L k:=by
 classical
 induction L generalizing k with
 | nil =>
   have hk0 : k=0:=by simpa using hk
   subst hk0;simp [_a]
 | cons a t ih =>
   cases k with
   | zero => simp [_a]
   | succ k' =>
     have hk' : k'≤ t.length:=by simpa using hk
     have hih : (Finset.univ.filter (fun i : Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
         (t.take k').sum:=by
       simpa [_a] using ih hk'
     rw [_a,List.take_succ_cons,List.sum_cons,← hih]
     have h0 : (0 : Fin (a :: t).length) ∈
         Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k'+1):=by simp
     rw [← Finset.add_sum_erase _ (fun i : Fin (a :: t).length => (a :: t)[i.val]) h0]
     congr 1
     let e : Fin t.length ↪ Fin (a :: t).length :=
       ⟨Fin.succ,Fin.succ_injective _⟩
     have heq : (Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k'+1)).erase 0 =
         (Finset.univ.filter (fun i : Fin t.length => i.val < k')).map e:=by
       ext x
       simp only [Finset.mem_erase,Finset.mem_filter,mem_univ,true_and,Finset.mem_map,e];constructor
       · rintro ⟨hx0,hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j,by simpa using hxk,rfl⟩
       · rintro ⟨j,hjk,rfl⟩
         exact ⟨Fin.succ_ne_zero j,by simpa using hjk⟩
     rw [heq,Finset.sum_map];rfl

private lemma _aN {L : List ℕ} {k : ℕ} (hk : k≤ L.length) :
   (Finset.univ.filter (fun i : Fin L.length => L.length - k≤ i.val)).sum (fun i => L[i.val]) =
     _b L k:=by
 classical
 have hcomp : (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k)) ∪
     (Finset.univ.filter (fun i : Fin L.length => L.length - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,Finset.mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj : Disjoint
     (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k))
     (Finset.univ.filter (fun i : Fin L.length => L.length - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [Finset.mem_filter,mem_univ,true_and] at h1 h2;omega
 have htot : (Finset.univ : Finset (Fin L.length)).sum (fun i => L[i.val])=L.sum:=by
   have h1:=_ap (L:=L) (k:=L.length) le_rfl
   have h2 : Finset.univ.filter (fun i : Fin L.length => i.val < L.length)=Finset.univ:=by
     ext i;simp
   rw [h2,_a,List.take_length] at h1;exact h1
 have hsum:=Finset.sum_union hdisj (f:=fun i : Fin L.length => L[i.val])
 rw [hcomp,htot,_ap (by omega : L.length - k≤ L.length)] at hsum
 have htd:=congrArg List.sum (List.take_append_drop (L.length - k) L);rw [sum_append] at htd;rw [_a] at hsum;rw [_b];omega

private lemma _aH {n k : ℕ} (hk : k≤ n) :
   (Finset.univ.filter (fun i : Fin n => i.val < k)).card=k:=by
 induction n generalizing k with
 | zero =>
   have hk0 : k=0:=by omega
   subst hk0;simp
 | succ n ih =>
   cases k with
   | zero => simp
   | succ k' =>
     have hk' : k'≤ n:=by omega
     have h0 : (0 : Fin (n+1)) ∈ Finset.univ.filter (fun i : Fin (n+1) => i.val < k'+1):=by simp
     rw [← Finset.card_erase_add_one h0];let e : Fin n ↪ Fin (n+1):=⟨Fin.succ,Fin.succ_injective _⟩
     have heq : (Finset.univ.filter (fun i : Fin (n+1) => i.val < k'+1)).erase 0 =
         (Finset.univ.filter (fun i : Fin n => i.val < k')).map e:=by
       ext x
       simp only [Finset.mem_erase,Finset.mem_filter,mem_univ,true_and,Finset.mem_map,e];constructor
       · rintro ⟨hx0,hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j,by simpa using hxk,rfl⟩
       · rintro ⟨j,hjk,rfl⟩
         exact ⟨Fin.succ_ne_zero j,by simpa using hjk⟩
     rw [heq,Finset.card_map,ih hk']

private lemma _aG {n k : ℕ} (hk : k≤ n) :
   (Finset.univ.filter (fun i : Fin n => n - k≤ i.val)).card=k:=by
 have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < n - k)) ∪
     (Finset.univ.filter (fun i : Fin n => n - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,Finset.mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj : Disjoint
     (Finset.univ.filter (fun i : Fin n => i.val < n - k))
     (Finset.univ.filter (fun i : Fin n => n - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [Finset.mem_filter,mem_univ,true_and] at h1 h2;omega
 have h:=Finset.card_union_of_disjoint hdisj
 rw [hcomp,card_univ,Fintype.card_fin,_aH (by omega : n - k≤ n)] at h
 omega

private lemma _bz {n k : ℕ} (hk : k≤ n) (S : Finset (Fin n)) (hcard : S.card=k)
   (hne : S≠ Finset.univ.filter (fun i : Fin n => n - k≤ i.val)) :
   ∃ (i : Fin n) (hi : i.val+1 < n),i ∈ S∧⟨i.val+1,hi⟩ ∉ S:=by
 by_contra hall
 push Not at hall
 have hup : ∀ i : Fin n,i ∈ S→ ∀ j : Fin n,i.val≤ j.val→ j ∈ S:=by
   intro i hi j hij
   obtain ⟨d,hd⟩ : ∃ d,j.val=i.val+d:=⟨j.val - i.val,by omega⟩
   induction d generalizing j with
   | zero =>
     have : j=i:=Fin.ext (by omega)
     exact this ▸ hi
   | succ d ih =>
     have hlt : i.val+d < n:=by omega
     have hprev : (⟨i.val+d,hlt⟩ : Fin n) ∈ S:=ih ⟨i.val+d,hlt⟩ (Nat.le_add_right _ _) rfl
     have hnext:=hall ⟨i.val+d,hlt⟩ (by dsimp;omega) hprev
     have : j=⟨i.val+d+1,by omega⟩:=Fin.ext (by omega)
     exact this ▸ hnext
 have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => n - k≤ i.val):=by
   intro i hi;rw [Finset.mem_filter];refine ⟨mem_univ _,?_⟩
   by_contra hlt
   push Not at hlt
   have hge : Finset.univ.filter (fun j : Fin n => i.val≤ j.val) ⊆ S:=by
     intro j hj;exact hup i hi j (Finset.mem_filter.mp hj).2
   have hc1:=Finset.card_le_card hge
   have hc2 : (Finset.univ.filter (fun j : Fin n => i.val≤ j.val)).card=n - i.val:=by
     have:=_aG (n:=n) (k:=n - i.val) (by omega)
     have heq : n - (n - i.val)=i.val:=by omega
     rwa [heq] at this
   rw [hc2,hcard] at hc1;omega
 exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [_aG hk,hcard]))

private lemma _a5 {L : List ℕ} (S : Finset (Fin L.length)) :
   ∃ s₁ s₂ : Multiset ℕ,(L : Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=S.card∧s₁.sum=S.sum (fun i => L[i.val]):=by
 classical
 let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val]);let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val]);refine ⟨s₁,s₂,?_,?_,?_⟩
 · have hval : S.val+(Finset.univ \ S).val=(Finset.univ : Finset (Fin L.length)).val:=by
     have hu : S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff=Finset.univ:=by
       rw [Finset.disjUnion_eq_union,Finset.union_sdiff_of_subset (Finset.subset_univ S)]
     exact congrArg Finset.val hu
   have hmap : s₁ + s₂ = ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]):=by
     dsimp only [s₁,s₂];rw [← Multiset.map_add,hval]
   rw [hmap]
   have hfl : ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val])=(L : Multiset ℕ):=by
     have h1 : (Finset.univ : Finset (Fin L.length)).val=(List.finRange L.length : Multiset (Fin L.length)):=by
       simp [Fin.univ_def]
     have hmap_eq : (List.finRange L.length).map (fun i => L[i.val])=L:=by
       apply List.ext_getElem
       · simp
       · intro i h1 h2;simp
     rw [h1,Multiset.map_coe,hmap_eq]
   exact hfl.symm
 · simp [s₁]
 · rfl

private lemma _Y {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap : _aB G L) (hk : k≤ L.length) (hAB : A≤ B)
   (hmin_le : _a L k≤ B) (hmax_ge : A≤ _b L k)
   (hstep : A≤ _a L k∨_b L k≤ B∨G≤ B - A+1) :
   ∃ s₁ s₂ : Multiset ℕ,(L : Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 classical
 rcases hstep with hlo | hhi | hG
 · let S:=Finset.univ.filter (fun i : Fin L.length => i.val < k);rcases _a5 (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aH hk],by rw [hsum,_ap hk];exact hlo,
     by rw [hsum,_ap hk];exact hmin_le⟩
 · let S:=Finset.univ.filter (fun i : Fin L.length => L.length - k≤ i.val);rcases _a5 (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aG hk],by rw [hsum,_aN hk];exact hmax_ge,
     by rw [hsum,_aN hk];exact hhi⟩
 · have hwalk : ∀ (rem : ℕ) (S : Finset (Fin L.length)),
       S.card=k→ S.sum (fun i => L[i.val])≤ B →
       k * L.length - S.sum (fun i => i.val)≤ rem →
       ∃ T : Finset (Fin L.length),T.card=k ∧
         A≤ T.sum (fun i => L[i.val])∧T.sum (fun i => L[i.val])≤ B:=by
     intro rem
     induction rem with
     | zero =>
       intro S hcard hle hrem
       have hSmax : S.sum (fun i => i.val) < k * L.length∨k=0:=by
         by_cases hk0 : k=0
         · exact Or.inr hk0
         · left
           have : S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
             Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
           simpa [hcard] using this
       rcases hSmax with hlt | rfl
       · omega
       · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard;subst hS0
         have hA0 : A=0:=by
           have:=hmax_ge;simp [_b] at this;omega
         exact ⟨∅,rfl,by simp [hA0],by simp⟩
     | succ rem ih =>
       intro S hcard hle hrem
       by_cases hge : A≤ S.sum (fun i => L[i.val])
       · exact ⟨S,hcard,hge,hle⟩
       · have hne : S≠ Finset.univ.filter (fun i : Fin L.length => L.length - k≤ i.val):=by
           intro heq;rw [heq,_aN hk] at hge;exact hge hmax_ge
         rcases _bz hk S hcard hne with ⟨i,hi,hi_in,hj_not⟩;let j : Fin L.length:=⟨i.val+1,hi⟩;let S':=insert j (S.erase i)
         have hj_ne_i : j≠ i:=by intro h;have:=congrArg Fin.val h;dsimp [j] at this;omega
         have hj_not_er : j ∉ S.erase i:=fun h => hj_not (Finset.mem_of_mem_erase h)
         have hcard' : S'.card=k:=by
           rw [Finset.card_insert_of_notMem hj_not_er,Finset.card_erase_of_mem hi_in,hcard]
           have : 0 < k:=by rw [← hcard];exact Finset.card_pos.mpr ⟨i,hi_in⟩
           omega
         have hsum_er : (S.erase i).sum (fun x => L[x.val])+L[i.val]=S.sum (fun x => L[x.val]) :=
           Finset.sum_erase_add S (fun x => L[x.val]) hi_in
         have hsum' : S'.sum (fun x => L[x.val])=(S.erase i).sum (fun x => L[x.val])+L[i.val+1]:=by
           rw [Finset.sum_insert hj_not_er];dsimp [j];omega
         have hgap_ij : L[i.val+1]≤ L[i.val]+G:=hgap i.val hi
         have hle' : S'.sum (fun x => L[x.val])≤ B:=by omega
         have hidx_er : (S.erase i).sum (fun x => x.val)+i.val=S.sum (fun x => x.val) :=
           Finset.sum_erase_add S (fun x => x.val) hi_in
         have hidx' : S'.sum (fun x => x.val)=S.sum (fun x => x.val)+1:=by
           rw [Finset.sum_insert hj_not_er];dsimp [j];omega
         have hlt_tot : S.sum (fun x => x.val) < k * L.length:=by
           have : S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
             Finset.sum_lt_sum_of_nonempty ⟨i,hi_in⟩ (fun x _ => x.isLt)
           simpa [hcard] using this
         exact ih S' hcard' hle' (by omega)
   let S0:=Finset.univ.filter (fun i : Fin L.length => i.val < k)
   rcases hwalk (k * L.length) S0 (_aH hk) (by rw [_ap hk];exact hmin_le) (by omega)
     with ⟨T,hTcard,hTge,hTle⟩
   rcases _a5 (L:=L) T with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,hTcard],by rw [hsum];exact hTge,by rw [hsum];exact hTle⟩

private lemma _ak {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) {M : ℕ}
   (hle : ∀ x ∈ L,x≤ M) : _aB (M - 1) L:=by
 intro i hi
 have h1 : 1≤ L[i]:=hpos _ (getElem_mem (by omega))
 have h2 : L[i+1]≤ M:=hle _ (getElem_mem hi);omega

private lemma _x (L : List ℕ) {k : ℕ} (hk : k≤ L.length) :
   _a L k+_b L (L.length - k)=L.sum:=by
 rw [_a,_b,show L.length - (L.length - k)=k by omega,
   ← sum_append,List.take_append_drop]

private lemma _aD (L : List ℕ) {j k : ℕ} (hjk : j≤ k) : _a L j≤ _a L k:=by
 rw [_a,_a]
 have h : (L.take k).take j=L.take j:=by rw [List.take_take,Nat.min_eq_left hjk]
 rw [← h];have:=congrArg List.sum (List.take_append_drop j (L.take k));rw [sum_append] at this;omega

private lemma _aC (L : List ℕ) {j k : ℕ} (hjk : j≤ k) : _b L j≤ _b L k:=by
 rw [_b,_b]
 have h : (L.drop (L.length - k)).drop (L.length - j - (L.length - k))=L.drop (L.length - j):=by
   rw [List.drop_drop];congr 1;omega
 rw [← h];have:=congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)));rw [sum_append] at this;omega

private lemma _b2 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k≤ L.length) :
   _a L k≤ _b L k:=by
 have h1 : _a L k=((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum:=by
   rw [_a]
   have ht : L.take k=(List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)):=by
     apply List.ext_getElem
     · simp [length_take,Nat.min_eq_left hk]
     · intro i h1 h2;simp
   rw [ht]
 have h2 : _b L k=((List.finRange k).map (fun i : Fin k => L[L.length - k+i.val]'(by omega))).sum:=by
   rw [_b]
   have hd : L.drop (L.length - k)=(List.finRange k).map (fun i : Fin k => L[L.length - k+i.val]'(by omega)):=by
     apply List.ext_getElem
     · simp [length_drop];omega
     · intro i h1 h2;simp
   rw [hd]
 rw [h1,h2]
 have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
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
   exact _e hsort (by omega) (by omega))

private lemma _av {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) : L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [length_cons,List.sum_cons]
   have ha:=hpos a (by simp)
   have ht:=ih (fun x hx => hpos x (by simp [hx]))
   omega

private lemma _c9 {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) {k : ℕ} (hk : k≤ L.length) :
   k≤ _a L k:=by
 have h:=_av (L:=L.take k) (fun x hx => hpos x (List.mem_of_mem_take hx));rw [length_take,Nat.min_eq_left hk] at h;exact h

private lemma _bO {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) {k : ℕ} (hk : k≤ L.length) :
   k≤ _b L k:=by
 have h:=_av (L:=L.drop (L.length - k))
   (fun x hx => hpos x (mem_of_mem_drop hx))
 rw [length_drop] at h;rw [_b];omega

private lemma _cl {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k≤ L.length) :
   L.length * _a L k≤ k * L.sum:=by
 by_cases hk0 : k=0
 · subst hk0;simp [_a]
 · by_cases hkl : k=L.length
   · subst hkl;simp [_a]
   · set A:=L.take k;set B:=L.drop k
     have hAlen : A.length=k:=by simp [A,length_take,Nat.min_eq_left hk]
     have hBlen : B.length=L.length - k:=by simp [B,length_drop]
     have hAB : A.sum+B.sum=L.sum:=by
       rw [← sum_append,List.take_append_drop]
     have hle : ∀ a ∈ A,∀ b ∈ B,a≤ b:=by
       intro a ha b hb;rcases List.getElem_of_mem ha with ⟨i,hi,rfl⟩;rcases List.getElem_of_mem hb with ⟨j,hj,rfl⟩
       have h1 : A[i]=L[i]'(by omega):=getElem_take
       have h2 : B[j]=L[k+j]'(by omega):=getElem_drop
       rw [h1,h2]
       exact _e hsort (by omega) (by omega)
     have hmid : L[k - 1]'(by omega) ∈ A∧(∀ a ∈ A,a≤ L[k - 1]'(by omega)) ∧
         (∀ b ∈ B,L[k - 1]'(by omega)≤ b):=by
       refine ⟨?_,?_,?_⟩
       · have : A[k - 1]'(by omega)=L[k - 1]'(by omega):=getElem_take
         rw [← this];exact getElem_mem (by omega)
       · intro a ha;rcases List.getElem_of_mem ha with ⟨i,hi,rfl⟩;rw [getElem_take]
         exact _e hsort (by omega) (by omega)
       · intro b hb;rcases List.getElem_of_mem hb with ⟨j,hj,rfl⟩;rw [getElem_drop]
         exact _e hsort (by omega) (by omega)
     have hlist_le : ∀ (l : List ℕ) (m : ℕ),(∀ x ∈ l,x≤ m)→ l.sum≤ l.length * m:=by
       intro l m hm;induction l with
       | nil => simp
       | cons x t ih =>
         simp only [List.sum_cons,length_cons,Nat.succ_mul]
         have:=hm x (by simp);have:=ih (fun y hy => hm y (by simp [hy]));omega
     have hlist_ge : ∀ (l : List ℕ) (m : ℕ),(∀ x ∈ l,m≤ x)→ l.length * m≤ l.sum:=by
       intro l m hm;induction l with
       | nil => simp
       | cons x t ih =>
         simp only [List.sum_cons,length_cons,Nat.succ_mul]
         have:=hm x (by simp);have:=ih (fun y hy => hm y (by simp [hy]));omega
     have hA_le:=hlist_le A (L[k - 1]'(by omega)) hmid.2.1
     have hB_ge:=hlist_ge B (L[k - 1]'(by omega)) hmid.2.2
     rw [hAlen] at hA_le;rw [hBlen] at hB_ge
     have hcross : (L.length - k) * A.sum≤ k * B.sum:=by
       calc (L.length - k) * A.sum
           ≤ (L.length - k) * (k * L[k - 1]'(by omega)):=Nat.mul_le_mul_left _ hA_le
         _=k * ((L.length - k) * L[k - 1]'(by omega)):=by ring
         _≤ k * B.sum:=Nat.mul_le_mul_left _ hB_ge
     have hlen : L.length=(L.length - k)+k:=by omega
     change L.length * A.sum≤ k * L.sum
     calc L.length * A.sum
         = (L.length - k+k) * A.sum:=by rw [← hlen]
       _=(L.length - k) * A.sum+k * A.sum:=Nat.add_mul _ _ _
       _≤ k * B.sum+k * A.sum:=Nat.add_le_add_right hcross _
       _=k * (A.sum+B.sum):=by ring
       _=k * L.sum:=by rw [hAB]

private lemma _ay {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k≤ L.length) :
   k * L.sum≤ L.length * _b L k:=by
 have h1:=_cl hsort (show L.length - k≤ L.length by omega)
 have h2:=_x L (show L.length - k≤ L.length by omega)
 rw [show L.length - (L.length - k)=k by omega] at h2
 have hlen : L.length=(L.length - k)+k:=by omega
 nlinarith only [h1,h2,hlen]

private lemma _bo {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   (hpos : ∀ x ∈ L,1≤ x) {r : ℕ} (hr : r≤ L.length) :
   _a L r≤ r∨_a L r+2 * (L.length - r)≤ L.sum:=by
 by_cases hrl : r=L.length
 · subst hrl;right;rw [_a,List.take_length];omega
 have hrlt : r < L.length:=by omega
 by_cases hLr : L[r]'hrlt=1
 · left
   have htake : ∀ x ∈ L.take r,x≤ 1:=by
     intro x hx;rcases mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;rw [length_take,Nat.min_eq_left hr] at hi;rw [getElem_take]
     have:=_e hsort (show i≤ r by omega) hrlt
     omega
   have hsum_le : ∀ (l : List ℕ),(∀ x ∈ l,x≤ 1)→ l.sum≤ l.length:=by
     intro l hl
     induction l with
     | nil => simp
     | cons a t ih =>
       simp only [List.sum_cons,length_cons]
       have:=hl a (by simp)
       have:=ih (fun x hx => hl x (by simp [hx]))
       omega
   have:=hsum_le (L.take r) htake;rw [length_take,Nat.min_eq_left hr] at this;exact this
 · right
   have hLr2 : 2≤ L[r]'hrlt:=by
     have:=hpos _ (getElem_mem hrlt);omega
   have hdrop2 : ∀ x ∈ L.drop r,2≤ x:=by
     intro x hx;rcases mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;rw [length_drop] at hi;rw [getElem_drop]
     have:=_e hsort (show r≤ r+i by omega) (by omega)
     omega
   have hsum2 : ∀ (l : List ℕ),(∀ x ∈ l,2≤ x)→ 2 * l.length≤ l.sum:=by
     intro l hl
     induction l with
     | nil => simp
     | cons a t ih =>
       simp only [List.sum_cons,length_cons]
       have:=hl a (by simp)
       have:=ih (fun x hx => hl x (by simp [hx]))
       omega
   have hge:=hsum2 (L.drop r) hdrop2;rw [length_drop] at hge;have hsplit:=congrArg List.sum (List.take_append_drop r L);rw [sum_append] at hsplit;rw [_a];omega

private lemma _cp {lo hi : ℕ} (hlohi : lo≤ hi)
   (P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ → Prop)
   (hP_hi : P₁ hi∧P₂ hi∧P₃ hi)
   (hQ_lo : Q₁ lo∧Q₂ lo∧Q₃ lo)
   (hnojump : ∀ k,lo≤ k→ k < hi →
     (¬ P₁ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1)) ∧
     (¬ P₂ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1)) ∧
     (¬ P₃ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1))) :
   ∃ k,lo≤ k∧k≤ hi∧P₁ k∧P₂ k∧P₃ k∧Q₁ k∧Q₂ k∧Q₃ k:=by
 classical
 let P : ℕ → Prop:=fun k => P₁ k∧P₂ k∧P₃ k
 have hex : ∃ n,n≤ hi - lo∧P (lo+n):=⟨hi - lo,le_rfl,by rwa [Nat.add_sub_of_le hlohi]⟩
 let n₀ := Nat.find hex;have hn₀_spec : n₀ ≤ hi - lo∧P (lo+n₀):=Nat.find_spec hex
 have hk_hi : lo+n₀ ≤ hi:=by omega
 by_cases hn0 : n₀ = 0
 · refine ⟨lo,le_rfl,hlohi,?_,?_,?_,hQ_lo.1,hQ_lo.2.1,hQ_lo.2.2⟩
   · have:=hn₀_spec.2.1;rwa [hn0,Nat.add_zero] at this
   · have:=hn₀_spec.2.2.1;rwa [hn0,Nat.add_zero] at this
   · have:=hn₀_spec.2.2.2;rwa [hn0,Nat.add_zero] at this
 · have hlt : n₀ - 1 < n₀ := by omega
   have hnot : ¬ (n₀ - 1≤ hi - lo∧P (lo+(n₀ - 1))):=Nat.find_min hex hlt
   have hnotP : ¬ P (lo+(n₀ - 1)):=fun h => hnot ⟨by omega,h⟩
   have hkm : lo+(n₀ - 1)+1=lo+n₀ := by omega
   have hnj:=hnojump (lo+(n₀ - 1)) (by omega) (by omega)
   have hQ : Q₁ (lo+n₀)∧Q₂ (lo+n₀)∧Q₃ (lo+n₀):=by
     rw [← hkm]
     by_cases h1 : P₁ (lo+(n₀ - 1))
     · by_cases h2 : P₂ (lo+(n₀ - 1))
       · exact hnj.2.2 (fun h3 => hnotP ⟨h1,h2,h3⟩)
       · exact hnj.2.1 h2
     · exact hnj.1 h1
   exact ⟨lo+n₀,by omega,hk_hi,hn₀_spec.2.1,hn₀_spec.2.2.1,hn₀_spec.2.2.2,
     hQ.1,hQ.2.1,hQ.2.2⟩

private lemma _c5 {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
   (hab : a≤ b) (ha : P a) :
   ∃ k,a≤ k∧k≤ b∧P k∧(k < b→ ¬ P (k+1)):=by
 induction b with
 | zero =>
   have ha0 : a=0:=by omega
   subst ha0;exact ⟨0,le_rfl,le_rfl,ha,by omega⟩
 | succ b ih =>
   by_cases hPb : P (b+1)
   · exact ⟨b+1,hab,le_rfl,hPb,by omega⟩
   · by_cases heq : a=b+1
     · subst heq;exact absurd ha hPb
     · rcases ih (by omega) with ⟨k,hak,hkb,hPk,hnext⟩
       refine ⟨k,hak,by omega,hPk,fun hlt => ?_⟩
       by_cases hkb' : k=b
       · subst hkb';exact hPb
       · exact hnext (by omega)

private lemma _at {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {k w : ℕ} (hk : k < L.length) (hle : ∀ x ∈ L,x≤ w) :
   _a L (k+1)≤ _b L k+w:=by
 cases L with
 | nil => simp at hk
 | cons a t =>
   have ha : a≤ w:=hle a (by simp)
   have hk' : k≤ t.length:=by simpa using Nat.lt_succ_iff.mp hk
   have ht_sort : t.Pairwise (· ≤ ·):=(List.pairwise_cons.mp hsort).2
   have hmin : _a (a :: t) (k+1)=a+_a t k:=by simp [_a]
   have hmax : _b (a :: t) k=_b t k:=by
     rw [_b,_b,length_cons]
     have hpos : t.length+1 - k=(t.length - k)+1:=by omega
     rw [hpos,List.drop_succ_cons]
   rw [hmin,hmax];have:=_b2 ht_sort hk';omega

private lemma _a1 {L : List ℕ} (h2 : ∀ x ∈ L,2≤ x) {k : ℕ} (hk : k≤ L.length) :
   2 * k≤ _b L k:=by
 have haux : ∀ (l : List ℕ),(∀ x ∈ l,2≤ x)→ 2 * l.length≤ l.sum:=by
   intro l hl
   induction l with
   | nil => simp
   | cons a t ih =>
     simp only [length_cons,List.sum_cons]
     have ha:=hl a (by simp)
     have ht:=ih (fun x hx => hl x (by simp [hx]))
     omega
 have hdrop:=haux (L.drop (L.length - k)) (fun x hx => h2 x (mem_of_mem_drop hx))
 rw [length_drop,show L.length - (L.length - k)=k by omega] at hdrop
 exact hdrop

private lemma _bl {A B : List ℕ} (hAB : A.length=B.length)
   (hle : ∀ i (hi : i < A.length),A[i]'hi≤ B[i]'(hAB ▸ hi)) : A.sum≤ B.sum:=by
 induction A generalizing B with
 | nil => cases B <;> simp_all
 | cons a as ih =>
   cases B with
   | nil => simp at hAB
   | cons b bs =>
     simp only [List.sum_cons];have h0 : a≤ b:=hle 0 (Nat.zero_lt_succ _);have htl : as.sum≤ bs.sum:=ih (Nat.succ.inj hAB) (fun i hi => hle (i+1) (Nat.succ_lt_succ hi));omega

private lemma _ae {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {k : ℕ} (hk : k < L.length) :
   _a L (k+1)≤ _b L k+L[0]'(by omega):=by
 have htake : L.take (k+1)=L[0]'(by omega) :: (L.tail).take k:=by
   cases L with
   | nil => simp at hk
   | cons a t => simp
 rw [_a,htake,List.sum_cons,_b]
 suffices h : ((L.tail).take k).sum≤ (L.drop (L.length - k)).sum by omega
 have hlen1 : ((L.tail).take k).length=k:=by
   rw [length_take,List.length_tail];omega
 have hlen2 : (L.drop (L.length - k)).length=k:=by
   rw [length_drop];omega
 apply _bl (by omega)
 intro i hi;rw [hlen1] at hi;rw [getElem_take,List.getElem_tail,getElem_drop]
 exact _e hsort (by omega) (by omega)

private lemma _aM {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {w k A B : ℕ} (hw3 : 3≤ w) (h1w : ∀ x ∈ L,x=1∨x=w)
   (hk : k≤ L.length) (hBA : B=A+(w - 3))
   (hmin_le : _a L k≤ B) (hmax_ge : A≤ _b L k)
   (hmod : (B+1 - _a L k) % (w - 1)≠ 0) :
   ∃ s₁ s₂ : Multiset ℕ,(L : Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 let M : Multiset ℕ := (L : Multiset ℕ);let n1:=M.count 1;let nw:=M.count w
 have hM_eq : M=Multiset.replicate n1 1+Multiset.replicate nw w:=by
   apply Multiset.ext.mpr;intro x;rw [count_add,count_replicate,count_replicate]
   by_cases hx1 : x=1
   · subst hx1
     have hne : w≠ 1:=by omega
     simp [n1,hne]
   · by_cases hxw : x=w
     · rw [hxw]
       have hne : (1 : ℕ)≠ w:=by omega
       simp [nw,hne]
     · have h0 : M.count x=0:=count_eq_zero.mpr (fun h => by
         rcases h1w x (mem_coe.mp h) with rfl | rfl <;> contradiction)
       simp [h0,Ne.symm hx1,Ne.symm hxw]
 have hcardM : n1+nw=L.length:=by
   have:=congrArg Multiset.card hM_eq;simp only [M,coe_card,card_add,card_replicate] at this;omega
 have hL_eq : L=List.replicate n1 1 ++ List.replicate nw w:=by
   have hperm : L.Perm (List.replicate n1 1 ++ List.replicate nw w):=by
     rw [← Multiset.coe_eq_coe,← Multiset.coe_add,Multiset.coe_replicate,Multiset.coe_replicate];exact hM_eq
   have hsort2 : (List.replicate n1 1 ++ List.replicate nw w).Pairwise (· ≤ ·):=by
     rw [List.pairwise_append]
     refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
       List.pairwise_replicate.mpr (Or.inr le_rfl),?_⟩
     intro a ha b hb;rw [List.mem_replicate.mp ha |>.2,List.mem_replicate.mp hb |>.2];omega
   exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsort hsort2
 have hmin_eq : _a L k=k+(k - n1) * (w - 1):=by
   rw [_a,hL_eq,List.take_append,sum_append,
     List.take_replicate,List.take_replicate,List.sum_replicate,List.sum_replicate]
   simp only [List.length_replicate,smul_eq_mul,mul_one]
   rw [Nat.min_eq_left (by omega : k - n1≤ nw)]
   have hw_eq : (k - n1) * w=(k - n1)+(k - n1) * (w - 1):=by
     have h:=Nat.mul_add (k - n1) 1 (w - 1)
     rw [mul_one,show 1+(w - 1)=w by omega] at h;exact h
   omega
 have hmax_eq : _b L k=k+min k nw * (w - 1):=by
   have hmin_c : _a L (L.length - k)=(L.length - k)+(L.length - k - n1) * (w - 1):=by
     set r:=L.length - k
     rw [_a,hL_eq,List.take_append,sum_append,
       List.take_replicate,List.take_replicate,List.sum_replicate,List.sum_replicate]
     simp only [List.length_replicate,smul_eq_mul,mul_one]
     rw [Nat.min_eq_left (by omega : r - n1≤ nw)]
     have hw_eq : (r - n1) * w=(r - n1)+(r - n1) * (w - 1):=by
       have h:=Nat.mul_add (r - n1) 1 (w - 1)
       rw [mul_one,show 1+(w - 1)=w by omega] at h;exact h
     omega
   have hsumL : L.sum=n1+nw * w:=by
     rw [hL_eq,sum_append,List.sum_replicate,List.sum_replicate];simp [smul_eq_mul]
   have hcompl : _a L (L.length - k)+_b L k=L.sum:=by
     have h:=_x L (by omega : L.length - k≤ L.length)
     rwa [Nat.sub_sub_self hk] at h
   have haux : (L.length - k - n1)+min k nw=nw:=by omega
   have hw_nw : nw * w=nw+nw * (w - 1):=by
     have h:=Nat.mul_add nw 1 (w - 1)
     rw [mul_one,show 1+(w - 1)=w by omega] at h;exact h
   have hmul_add : (L.length - k - n1) * (w - 1)+min k nw * (w - 1)=nw * (w - 1):=by
     rw [← Nat.add_mul,haux]
   omega
 let q_step:=(B - _a L k) / (w - 1);let r_step:=(B - _a L k) % (w - 1)
 have hqr : q_step * (w - 1)+r_step=B - _a L k:=by
   dsimp only [q_step,r_step];rw [Nat.mul_comm];exact Nat.div_add_mod _ _
 have hr_lt : r_step < w - 1:=Nat.mod_lt _ (by omega)
 have hr_ne : r_step≠ w - 2:=by
   intro heq
   have hmul : (q_step+1) * (w - 1)=q_step * (w - 1)+(w - 1):=by
     rw [Nat.add_mul,one_mul]
   have : B+1 - _a L k=(q_step+1) * (w - 1):=by omega
   rw [this,Nat.mul_mod_left] at hmod;exact hmod rfl
 have hr_le : r_step≤ w - 3:=by omega
 let t:=(k - n1)+q_step
 have ht_sum : k+t * (w - 1)=B - r_step:=by
   have : t * (w - 1)=(k - n1) * (w - 1)+q_step * (w - 1):=Nat.add_mul _ _ _;omega
 have ht_le_min : t≤ min k nw:=by
   by_contra hgt
   have hgt' : min k nw+1≤ t:=by omega
   have : _b L k+(w - 1)≤ k+t * (w - 1):=by
     rw [hmax_eq];have h1:=Nat.mul_le_mul_right (w - 1) hgt';rw [Nat.add_mul,one_mul] at h1;omega
   omega
 have ht_le_k : t≤ k:=le_trans ht_le_min (Nat.min_le_left _ _);have ht_le_nw : t≤ nw:=le_trans ht_le_min (Nat.min_le_right _ _)
 have hkt_le_n1 : k - t≤ n1:=by
   have hkn : k - n1≤ t:=Nat.le_add_right _ _;omega
 refine ⟨Multiset.replicate (k - t) 1+Multiset.replicate t w,
   Multiset.replicate (n1 - (k - t)) 1+Multiset.replicate (nw - t) w,?_,?_,?_,?_⟩
 · change M=_;rw [hM_eq]
   have h1 : Multiset.replicate (k - t) 1+Multiset.replicate (n1 - (k - t)) 1 =
       Multiset.replicate n1 1:=by
     rw [← replicate_add,Nat.add_sub_of_le hkt_le_n1]
   have h2 : Multiset.replicate t w+Multiset.replicate (nw - t) w =
       Multiset.replicate nw w:=by
     rw [← replicate_add,Nat.add_sub_of_le ht_le_nw]
   rw [← h1,← h2];ac_rfl
 · simp only [card_add,card_replicate];omega
 · simp only [sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one]
   have : (k - t)+t * w=k+t * (w - 1):=by
     have h : t * w=t+t * (w - 1):=by
       have h1:=Nat.mul_add t 1 (w - 1);rw [mul_one,show 1+(w - 1)=w by omega] at h1
       exact h1
     omega
   omega
 · simp only [sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one]
   have : (k - t)+t * w=k+t * (w - 1):=by
     have h : t * w=t+t * (w - 1):=by
       have h1:=Nat.mul_add t 1 (w - 1);rw [mul_one,show 1+(w - 1)=w by omega] at h1
       exact h1
     omega
   omega

private lemma _aY {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {w : ℕ} (hw3 : 3≤ w) (hlo : ∀ x ∈ L,1≤ x) (hhi : ∀ x ∈ L,x≤ w) :
   _aB (w - 2) L∨(∀ x ∈ L,x=1∨x=w):=by
 by_cases hgap : _aB (w - 2) L
 · exact Or.inl hgap
 · right
   unfold _aB at hgap
   push Not at hgap;rcases hgap with ⟨i,hi,hlt⟩
   have hi_len : i < L.length:=by omega
   have hLi1 : L[i]'hi_len=1:=by
     have h1:=hlo L[i] (getElem_mem hi_len);have h2:=hhi L[i+1] (getElem_mem hi);omega
   have hLi2 : L[i+1]'hi=w:=by
     have h1:=hlo L[i] (getElem_mem hi_len);have h2:=hhi L[i+1] (getElem_mem hi);omega
   intro x hx;rcases mem_iff_getElem.mp hx with ⟨j,hj,rfl⟩
   by_cases hji : j≤ i
   · left;have h1:=hlo L[j] (getElem_mem hj);have h2:=_e hsort hji hi_len;omega
   · right
     have h1:=_e hsort (by omega : i+1≤ j) hj
     have h2:=hhi L[j] (getElem_mem hj);omega

private lemma _b3 {L : List ℕ} {w : ℕ} (hw3 : 3≤ w)
   (h1w : ∀ x ∈ L,x=1∨x=w) {k : ℕ} (hk : k≤ L.length) :
   _a L k % (w - 1)=k % (w - 1):=by
 have hsub : ∀ (M : List ℕ),(∀ x ∈ M,x=1∨x=w)→ M.sum % (w - 1)=M.length % (w - 1):=by
   intro M hM
   induction M with
   | nil => simp
   | cons a t ih =>
     have ha:=hM a (List.mem_cons_self);have ht:=ih (fun x hx => hM x (List.mem_cons_of_mem a hx));simp only [List.sum_cons,length_cons];rcases ha with ha | ha
     · rw [ha,Nat.add_mod,ht,← Nat.add_mod,Nat.add_comm 1]
     · have hw' : (w+t.sum) % (w - 1)=(1+t.sum) % (w - 1):=by
         have h1 : w+t.sum=(w - 1)+(1+t.sum):=by omega
         rw [h1,Nat.add_mod_left]
       rw [ha,hw',Nat.add_mod,ht,← Nat.add_mod,Nat.add_comm 1]
 rw [_a];have htake : ∀ x ∈ L.take k,x=1∨x=w:=fun x hx => h1w x (List.mem_of_mem_take hx);rw [hsub (L.take k) htake,length_take,Nat.min_eq_left hk]

private lemma _c8 {L : List ℕ} {w : ℕ} (hw3 : 3≤ w)
   (h1w : ∀ x ∈ L,x=1∨x=w) {k : ℕ} (hk : k≤ L.length) :
   _b L k % (w - 1)=k % (w - 1):=by
 have hsub : ∀ (M : List ℕ),(∀ x ∈ M,x=1∨x=w)→ M.sum % (w - 1)=M.length % (w - 1):=by
   intro M hM
   induction M with
   | nil => simp
   | cons a t ih =>
     have ha:=hM a List.mem_cons_self;have ht:=ih (fun x hx => hM x (List.mem_cons_of_mem a hx));simp only [List.sum_cons,length_cons];rcases ha with ha | ha
     · rw [ha,Nat.add_mod,ht,← Nat.add_mod,Nat.add_comm 1]
     · have hw' : (w+t.sum) % (w - 1)=(1+t.sum) % (w - 1):=by
         have h1 : w+t.sum=(w - 1)+(1+t.sum):=by omega
         rw [h1,Nat.add_mod_left]
       rw [ha,hw',Nat.add_mod,ht,← Nat.add_mod,Nat.add_comm 1]
 rw [_b]
 have hdrop : ∀ x ∈ L.drop (L.length - k),x=1∨x=w :=
   fun x hx => h1w x (mem_of_mem_drop hx)
 rw [hsub (L.drop (L.length - k)) hdrop,length_drop,Nat.sub_sub_self hk]

private lemma _bC {L : List ℕ} {k : ℕ} (hk : k < L.length)
   (hlo : ∀ x ∈ L,2≤ x) : _a L k+2≤ _a L (k+1):=by
 have htake : _a L (k+1)=_a L k+L[k]'hk:=by
   simp only [_a,List.take_succ_eq_append_getElem hk,sum_append,List.sum_singleton]
 have hLk : 2≤ L[k]'hk:=hlo L[k] (getElem_mem hk);omega

private lemma _bB {L : List ℕ} {k : ℕ} (hk : k < L.length)
   (hlo : ∀ x ∈ L,2≤ x) : _b L k+2≤ _b L (k+1):=by
 have h1:=_x L (by omega : L.length - (k+1)≤ L.length)
 have h2:=_x L (by omega : L.length - k≤ L.length)
 rw [Nat.sub_sub_self (by omega : k+1≤ L.length)] at h1
 rw [Nat.sub_sub_self (by omega : k≤ L.length)] at h2
 let i:=L.length - (k+1);change _a L i+_b L (k+1)=L.sum at h1
 have hi : i < L.length:=by omega
 have htake : _a L (i+1)=_a L i+L[i]'hi:=by
   simp only [_a,List.take_succ_eq_append_getElem hi,sum_append,List.sum_singleton]
 have hlen_eq : L.length - k=i+1:=by omega
 have hLi : 2≤ L[i]'hi:=hlo L[i] (getElem_mem hi);rw [hlen_eq,htake] at h2;omega

private lemma _aw {a b m : ℕ} (hab : a≤ b) (h : (b - a) % m=0) :
   a % m=b % m:=by
 have hb : b=a+(b - a):=by omega
 rw [hb,Nat.add_mod,h,add_zero,Nat.mod_mod]

private lemma _bm {a b m : ℕ} (hab : a≤ b) (h : a % m=b % m) :
   m ∣ (b - a):=by
 have h1:=Nat.div_add_mod a m;have h2:=Nat.div_add_mod b m;refine ⟨b / m - a / m,?_⟩;rw [Nat.mul_sub_left_distrib];omega

private lemma _bF {a d m : ℕ} (hd1 : 1≤ d) (hdm : d < m) :
   (a+d) % m≠ a % m:=by
 intro heq;rw [Nat.add_mod] at heq;have hdm' : d % m=d:=Nat.mod_eq_of_lt hdm;rw [hdm'] at heq
 have ha : a % m < m:=Nat.mod_lt a (by omega)
 by_cases hlt : a % m+d < m
 · rw [Nat.mod_eq_of_lt hlt] at heq;omega
 · have hsub : a % m+d=(a % m+d - m)+m:=by omega
   rw [hsub,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at heq;omega

private noncomputable def _N {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
 (_N p a).card

private lemma _t {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
   x ∈ _N p a↔p.SameCycle a x:=by
 classical
 simp [_N]

private lemma _cd {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   a ∈ _N p a :=
 _t.mpr (SameCycle.refl p a)

private lemma _bD {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : _N p a=_N p b:=by
 ext x
 simp only [_t];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _bf {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (_N p a) (_N p b):=by
 rw [disjoint_left];intro x ha hb;exact h ((_t.mp ha).trans (_t.mp hb).symm)

private lemma _bh {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a=a) : _N p a={a}:=by
 ext x
 simp only [_t,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _ao {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : _N p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_t,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _ci {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_cd p a⟩

private lemma _G {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc : (p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2 : 2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _ao hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_bh h]

private lemma _al {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_ao h]

private lemma _g {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a=oL p b:=by
 simp [oL,_bD h]

private lemma _an {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb : _N p⁻¹ a=_N p a:=by
   ext x
   simp only [_t]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _aF {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _H {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _S {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _C {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
   (hk : (p ^ k) a=b) : p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _a3 {α : Type*} (p : Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _J {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(swap a b * p).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 classical
 let q : Perm α := swap a b * p
 have hstep : ∀ u : α,∀ n : ℕ,(∀ k < n,(p ^ k) u≠ p⁻¹ a∧(p ^ k) u≠ p⁻¹ b) →
     (q ^ n) u=(p ^ n) u:=by
   intro u n
   induction n with
   | zero => intro _;rfl
   | succ n ih =>
     intro hr;have ihn : (q ^ n) u=(p ^ n) u:=ih (fun k hk => hr k (Nat.lt_succ_of_lt hk));rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ihn]
     have hna : p ((p ^ n) u)≠ a:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_S p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb : p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_S p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1 : (p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_H p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) a=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1 : (p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_H p]
       exact _C h1
   exact _C (by rw [hstep a n hr,hn])
 have hqab : q.SameCycle a b:=by
   have hp : p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1 : q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2 : q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_H p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1 : (p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_H p]
       exact (_C h1).symm
     · intro h
       have h1 : (p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_H p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) b=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _C (by rw [hstep b n hr,hn])
 have hclosed : ∀ u,(p.SameCycle a u∨p.SameCycle b u) →
     (p.SameCycle a (q u)∨p.SameCycle b (q u)):=by
   intro u hu;change p.SameCycle a (swap a b (p u))∨p.SameCycle b (swap a b (p u))
   by_cases h1 : p u=a
   · rw [h1,swap_apply_left];exact Or.inr (SameCycle.refl p b)
   · by_cases h2 : p u=b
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

private lemma _aL {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_C rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _C hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _C (by rw [hpow n,hn])

private lemma _I {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(p * swap a b).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 intro x
 have hconj : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
     (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_H p]
 rw [h1]
 have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
   (_J p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_J p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _aK {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (p * swap a b).SameCycle x y↔p.SameCycle x y:=by
 have hconj : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
     (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_H p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_aL p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _b4 {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb : _N (swap a b * p) a=_N p a ∪ _N p b:=by
   ext x
   simp only [_t,mem_union];exact _J p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bf hab)]

private lemma _a7 {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb : _N (p * swap a b) a=_N p a ∪ _N p b:=by
   ext x
   simp only [_t,mem_union];exact _I p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bf hab)]

private lemma _bp {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb : _N (swap a b * p) x=_N p x:=by
   ext y
   simp only [_t];exact _aL p ha hb
 simp [oL,horb]

private lemma _a2 {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb : _N (p * swap a b) x=_N p x:=by
   ext y
   simp only [_t];exact _aK p ha hb
 simp [oL,horb]

private def _m {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _T {m : ℕ} (p : Perm (Fin m)) : _m p 0=0:=rfl

private lemma _F {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   _m p i.succ=(p i).succ:=rfl

private lemma _c3 {m : ℕ} : _m (1 : Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bj {m : ℕ} (p q : Perm (Fin m)) : _m (p * q)=_m p * _m q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _cq {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
   _m (p ^ k)=(_m p) ^ k:=by
 induction k with
 | zero => exact _c3
 | succ k ih => rw [pow_succ,pow_succ,_bj,ih]

private lemma _E {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
   (_m p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _cq,_F] at hk;exact _C (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _C (by rw [← _cq,_F,hk])

private lemma _s {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   ¬ (_m p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_T p);exact Fin.succ_ne_zero i this.symm

private lemma _aP {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
   (_m p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv : (_m p)⁻¹ = _m p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_T]
   · rw [Perm.inv_eq_iff_eq];simp [_F]
 have hpow : ∀ n : ℤ,(_m p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _F,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_F,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _P {m : ℕ} (p : Perm (Fin m)) : oL (_m p) 0=1 :=
 (_G (_m p) 0).mpr (_T p)

private lemma _A {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   oL (_m p) i.succ=oL p i:=by
 have hbij : _N (_m p) i.succ=(_N p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_t,_s]
   · simp only [_t,mem_image,_E,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _cf {m : ℕ} (p : Perm (Fin m)) :
   (_m p).cycleType=p.cycleType:=by
 let f : Fin m ≃ {x : Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h : _m p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_T]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0 : Fin (m+1))) (by simp)
   · rw [_F]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _u {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (_m p * swap u.succ (0 : Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t : Perm (Fin (m+1)):=swap u.succ 0;let q : Perm (Fin (m+1)):=_m p * t
 have hq0 : q 0=(p u).succ:=by simp [q,t,_F]
 have hqu : q u.succ=0:=by simp [q,t,_T]
 have hqne : ∀ i : Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_F]
 have hstep : ∀ i : Fin m,q.SameCycle i.succ (p i).succ:=by
   intro i
   by_cases hi : i=u
   · rw [hi];refine ⟨(2 : ℕ),?_⟩;rw [zpow_natCast,sq,Perm.mul_apply,hqu,hq0]
   · exact ⟨1,by simp [hqne i hi]⟩
 constructor
 · intro h
   by_contra hne
   have hinv : ∀ v : Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i : Fin m,v=i.succ→ p.SameCycle a i) →
       (q v=0→ p.SameCycle a u)∧(∀ j : Fin m,q v=j.succ→ p.SameCycle a j):=by
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;have hau : p.SameCycle a u:=h0 rfl;rw [hq0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact hau.trans ⟨1,rfl⟩⟩
     · intro _ hs;have hai : p.SameCycle a i:=hs i rfl
       by_cases hi : i=u
       · rw [hi,hqu];exact ⟨fun _ => hi ▸ hai,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · rw [hqne i hi]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨1,rfl⟩⟩
   have hinv_back : ∀ v : Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i : Fin m,v=i.succ→ p.SameCycle a i) →
       (q⁻¹ v=0→ p.SameCycle a u)∧(∀ j : Fin m,q⁻¹ v=j.succ→ p.SameCycle a j):=by
     have hqinv0 : q⁻¹ 0=u.succ:=by rw [Perm.inv_eq_iff_eq];exact hqu.symm
     have hqinvpu : q⁻¹ (p u).succ=0:=by rw [Perm.inv_eq_iff_eq];exact hq0.symm
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;rw [hqinv0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact h0 rfl⟩
     · intro _ hs;have hai : p.SameCycle a i:=hs i rfl
       by_cases hi : i=p u
       · subst hi;rw [hqinvpu]
         exact ⟨fun _ => hai.trans ⟨-1,by simp⟩,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · have hne' : p⁻¹ i≠ u:=fun heq => hi (by rw [← heq];simp)
         have hqinv : q⁻¹ i.succ=(p⁻¹ i).succ:=by
           rw [Perm.inv_eq_iff_eq];rw [hqne (p⁻¹ i) hne'];simp
         rw [hqinv]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨-1,rfl⟩⟩
   rcases h with ⟨k,hk⟩
   have hpred : ∀ n : ℤ,
       ((q ^ n) a.succ=0→ p.SameCycle a u) ∧
       (∀ j : Fin m,(q ^ n) a.succ=j.succ→ p.SameCycle a j):=by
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
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_H] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _v {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (swap u.succ (0 : Fin (m+1)) * _m p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq : (swap u.succ (0 : Fin (m+1)) * _m p)⁻¹ = _m p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _a3,hinv_eq,_u,_a3]

private def _d {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _R {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
   _d p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_d]

private lemma _a9 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
   _d p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_d]

private lemma _bq {d₁ d₂ : ℕ} :
   _d (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_d]

private lemma _bc {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _d (p₁ * q₁) (p₂ * q₂)=_d p₁ p₂ * _d q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_d]

private lemma _aq {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_d p₁ p₂)⁻¹ = _d p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _bc,mul_inv_cancel,mul_inv_cancel,_bq])).symm

private lemma _b5 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i : Fin d₁) :
   (_d p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_R,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _aq,_R,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bw {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j : Fin d₂) :
   (_d p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_a9,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _aq,_a9,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _a4 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₁) :
   (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_b5] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_b5 p₁ p₂ k a⟩

private lemma _b0 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₂) :
   (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bw] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bw p₁ p₂ k a⟩

private lemma _l {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a : Fin d₁) (b : Fin d₂) :
   ¬ (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_b5] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _D {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
   oL (_d p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h : _N (_d p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_N p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_t,mem_image,_a4];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_t,mem_image];constructor
     · intro hsc;exact absurd hsc (_l p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _O {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
   oL (_d p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h : _N (_d p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_N p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_t,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_l p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_t,mem_image,_b0];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _bk {d : ℕ} (p q : Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _n {d : ℕ} (p : Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _L {d d' : ℕ} (h : d=d') {a b c : Multiset ℕ}
   (hr : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _o {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z=1) :
   Transitive x y z ↔ ∀ i j : Fin d,∃ g ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),g i=j:=by
 have heq : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) =
     Subgroup.closure ({y,z} : Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · have hx : u=(y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
       rw [hx]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     · exact subset_closure (by simp)
     · exact subset_closure (by simp)
   · exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl | rfl <;> simp)
 change (∀ i j : Fin d,∃ g ∈ Subgroup.closure ({x,y,z} : Set (Perm (Fin d))),g i=j)↔_;rw [heq]

private lemma _ar {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z=1) :
   Transitive x y z ↔
     ∀ i j : Fin d,∃ g ∈ Subgroup.closure ({x,y} : Set (Perm (Fin d))),g i=j:=by
 have heq : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) =
     Subgroup.closure ({x,y} : Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];have hz : z=(x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz;rw [hz]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
   · exact Subgroup.closure_mono (by
       intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg ⊢;tauto)
 simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive,heq]

private lemma _am {d : ℕ} {a b c : Multiset ℕ}
   (h : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_n,hx],by rw [_n,hz],
   by rw [_n,hy],?_,?_⟩
 · have h1 : y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
   have h2 : z⁻¹ * y⁻¹ = x:=by
     have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 · intro i j;rcases htr i j with ⟨g,hg,hgj⟩;refine ⟨g,?_,hgj⟩
   have hsub : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d))):=by
     rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({u⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({x⁻¹,z⁻¹,u⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({x⁻¹,u⁻¹,y⁻¹} : Set (Perm (Fin d)))))
   exact hsub hg

private lemma _ah {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne : a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_H p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_H p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab : ca.Disjoint cb:=by
   intro x
   by_cases hx : p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_H p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_H p]
 have hdisj_ra : r.Disjoint ca:=by
   intro x
   by_cases hx : p.SameCycle a x
   · exact Or.inl (hr_a x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hdisj_rb : r.Disjoint cb:=by
   intro x
   by_cases hx : p.SameCycle b x
   · exact Or.inl (hr_b x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hp_eq : p=ca * cb * r:=by
   have h1 : ca * cb=cb * ca:=hdisj_ab.commute;have h2 : r * ca=ca * r:=hdisj_ra.commute;have h3 : r * cb=cb * r:=hdisj_rb.commute;have h4 : ca * cb⁻¹ = cb⁻¹ * ca:=hdisj_ab.inv_right.commute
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
 have horb_q : _N q a=_N p a ∪ _N p b:=by
   ext x
   simp only [_t,mem_union];exact _J p hab x
 have hqa_ne : q a≠ a:=by
   intro h;have hqab : q.SameCycle a b:=(_J p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc : qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card : qa.support.card=oL p a+oL p b:=by
   rw [← _ao hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_bf hab)]
   rfl
 have hdisj_qar : qa.Disjoint r:=by
   intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_J p hab x).mp h))
 have hq_eq : q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · have hrx : r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx : q.SameCycle a x:=(_J p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx : r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_J p hab (p x)).mp h with h1 | h2
       · exact hx.1 (sameCycle_apply_right.mp h1)
       · exact hx.2 (sameCycle_apply_right.mp h2)
     have hqapx : qa (p x)=p x:=cycleOf_apply_of_not_sameCycle hnq
     have hqx : q x=p x:=by
       change swap a b (p x)=p x;apply swap_apply_of_ne_of_ne
       · intro h;exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
       · intro h;exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
     change q x=qa (r x);rw [hrx,hqapx,hqx]
 have hq_ct : q.cycleType={oL p a+oL p b}+r.cycleType:=by
   rw [hq_eq,hdisj_qar.cycleType_mul,hqa_cyc.cycleType,hqa_card]
 have hp_ct : p.cycleType=ca.cycleType+cb.cycleType+r.cycleType:=by
   have hdisj_abr : (ca * cb).Disjoint r:=hdisj_ra.symm.mul_left hdisj_rb.symm;rw [hp_eq,hdisj_abr.cycleType_mul,hdisj_ab.cycleType_mul]
 have hunit : ∀ u : Fin d,
     (p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} ∧
     (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
   intro u
   by_cases hu : p u=u
   · have h1 : p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2 : oL p u=1:=(_G p u).mpr hu;simp [hu,h1,h2]
   · have h1 : (p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2 : oL p u=(p.cycleOf u).support.card:=_al hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_aF q;have hple:=_aF p
 have hfix_cnt : (if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
     (d - q.cycleType.sum)=d - p.cycleType.sum:=by
   have h1 : q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [hq_ct];simp
   have h2 : p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by
     rw [hp_ct];simp [add_assoc]
   have h3 : ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=hua.2;have h4 : cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=hub.2;omega
 have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
     (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
     Multiset.replicate (d - q.cycleType.sum) 1:=by
   rw [← hfix_cnt,replicate_add,replicate_add]
   congr 1;congr 1
   · split_ifs <;> simp
   · split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [hrep,hq_ct,hp_ct];have hpair : ({oL p a,oL p b} : Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [hpair,← hua.1,← hub.1];simp only [ca,cb];abel

private lemma _w {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_bk];exact _ah p hab

private lemma _aT {m : ℕ} {p : Perm (Fin m)}
   (hp : fullCycleType p={m}) (u : Fin m) : oL p u=m:=by
 have hpos : 0 < m:=Fin.pos u
 by_cases hm1 : m=1
 · subst hm1;have hpu : p u=u:=Subsingleton.elim _ _;exact (_G p u).mpr hpu
 · have h2 : 2≤ m:=by omega
   have hct : p.cycleType={m}:=by
     have h1 : ∀ k ∈ p.cycleType,2≤ k:=fun k hk => two_le_of_mem_cycleType hk
     have hsub : p.cycleType≤ fullCycleType p:=by simp [fullCycleType]
     rw [hp] at hsub;rcases Multiset.le_singleton.mp hsub with h0 | hfull
     · exfalso
       have hsum : (fullCycleType p).sum=m:=by rw [hp];simp
       have hcard : (fullCycleType p).card=1:=by rw [hp];simp
       simp only [fullCycleType,h0,zero_add,Multiset.sum_zero,Nat.sub_zero,
         card_replicate] at hcard
       omega
     · exact hfull
   have hsupp : p.support.card=m:=by
     rw [← sum_cycleType,hct];simp
   have hsu : p.support=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using hsupp)
   have hne : p u≠ u:=mem_support.mp (hsu ▸ mem_univ u)
   have hcyc : p.IsCycle:=by
     rw [← Equiv.Perm.card_cycleType_eq_one,hct];simp
   have horb : _N p u=Finset.univ:=by
     ext x
     simp only [_t,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _aO {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
   {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p=oL p u::ₘk::ₘrest) :
   ∃ v : Fin m,¬ p.SameCycle u v∧oL p v=k:=by
 classical
 by_cases hk1 : k=1
 · subst hk1
   have hcnt : (fullCycleType p).count 1=(Finset.univ.filter (fun x : Fin m => p x=x)).card:=by
     have hno1 : p.cycleType.count 1=0 :=
       count_eq_zero.mpr (fun h1 => by have:=two_le_of_mem_cycleType h1;omega)
     have hfix_card : (Finset.univ.filter (fun x : Fin m => p x=x)).card=m - p.cycleType.sum:=by
       rw [sum_cycleType]
       have hcompl : (Finset.univ.filter (fun x : Fin m => p x=x))=p.supportᶜ := by
         ext x;simp [mem_support]
       rw [hcompl,Finset.card_compl,Fintype.card_fin]
     simp [fullCycleType,count_add,hno1,hfix_card]
   by_cases hpu : p u=u
   · have hou : oL p u=1:=(_G p u).mpr hpu
     have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x=x)).card:=by
       rw [← hcnt,h,hou];simp
     obtain ⟨v,hv_mem,hvu⟩:=Finset.exists_mem_ne hge2 u;simp only [Finset.mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hvu (hsc.eq_of_left hpu).symm,(_G p v).mpr hv_mem⟩
   · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x=x)).card:=by
       rw [← hcnt,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     obtain ⟨v,hv_mem⟩:=Finset.card_pos.mp hge1;simp only [Finset.mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem),(_G p v).mpr hv_mem⟩
 · have hk_pos : 0 < k:=by
     have hmem : k ∈ fullCycleType p:=by rw [h];simp
     simp only [fullCycleType,mem_add,Multiset.mem_replicate] at hmem;rcases hmem with hct | ⟨_,rfl⟩
     · have:=two_le_of_mem_cycleType hct;omega
     · omega
   have hk2 : 2≤ k:=by omega
   have hct_count : ∀ x,2≤ x→ (fullCycleType p).count x=p.cycleType.count x:=by
     intro x hx
     have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x=0 :=
       count_eq_zero.mpr (fun hm => by
         have:=(Multiset.mem_replicate.mp hm).2;omega)
     simp [fullCycleType,count_add,hrep]
   have hct_def : p.cycleType=p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
     Equiv.Perm.cycleType_def p
   by_cases hkeq : oL p u=k
   · have hpu : p u≠ u:=fun h1 => by have:=(_G p u).mpr h1;omega
     have hge2 : 2≤ p.cycleType.count k:=by
       rw [← hct_count k hk2,h,hkeq];simp
     rw [hct_def,Multiset.count_map] at hge2
     have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
       have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card =
           (Multiset.filter (fun a : Perm (Fin m) => k=a.support.card) p.cycleFactorsFinset.val).card:=by
         change (Multiset.filter (fun c : Perm (Fin m) => c.support.card=k) p.cycleFactorsFinset.val).card=_
         congr 1;apply Multiset.filter_congr;intro c _;exact eq_comm
       omega
     obtain ⟨c,hc_mem,hne_c⟩:=Finset.exists_mem_ne hcard_f (p.cycleOf u);simp only [Finset.mem_filter] at hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega : 0 < c.support.card)
     have hcv : p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
     have hpv : p v≠ v:=by
       have h1 : c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
     refine ⟨v,?_,?_⟩
     · intro hsc
       exact hne_c (by rw [← hcv,hsc.cycleOf_eq])
     · rw [_al hpv,hcv,hc_mem.2]
   · have hge1 : 1≤ p.cycleType.count k:=by
       rw [← hct_count k hk2,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     have hk_mem : k ∈ p.cycleType:=count_pos.mp (by omega)
     rw [hct_def,Multiset.mem_map] at hk_mem;rcases hk_mem with ⟨c,hc_mem,hc_card⟩;have hc_cf : c ∈ p.cycleFactorsFinset:=hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega : 0 < c.support.card)
     have hcv : p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
     have hpv : p v≠ v:=by
       have h1 : c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
     have hov : oL p v=k:=by rw [_al hpv,hcv,hc_card]
     exact ⟨v,fun hsc => hkeq (by rw [_g hsc,hov]),hov⟩

private lemma _U {m : ℕ} (p : Perm (Fin m)) :
   fullCycleType (_m p)=fullCycleType p+{1}:=by
 have hle:=_aF p;simp only [fullCycleType,_cf]
 have hsub : m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _K {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_ci p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u : Fin d => oL p u=1)).card
   have hct : (fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0 : p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt : Finset.univ.filter (fun u : Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_G,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct : (fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1 : 1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aS];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi : Finset.univ.filter (fun u : Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [Finset.mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne : p u≠ u:=fun hfix => by rw [(_G p u).mpr hfix] at ho;omega
       have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _al hu_ne];exact ho
       · rw [Perm.mem_support,Perm.cycleOf_apply_self];exact hu_ne
     · rintro ⟨c,⟨hc_mem,hc_card⟩,hu_in⟩
       have hcu : c u=p u:=(p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
       have hu_ne : p u≠ u:=by rw [← hcu];exact Perm.mem_support.mp hu_in
       have hc_eq : p.cycleOf u=c:=by
         have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
           p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
         by_contra hne
         have hd:=p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u;rcases hd with h0 | h0
         · rw [Perm.cycleOf_apply_self] at h0;exact hu_ne h0
         · exact Perm.mem_support.mp hu_in h0
       rw [_al hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _j {d m : ℕ} {p : Perm (Fin d)}
   (hm : m ∈ fullCycleType p) : ∃ u : Fin d,oL p u=m:=by
 classical
 have hpos : 0 < (fullCycleType p).count m:=count_pos.mpr hm
 have hm_pos : 0 < m:=by
   by_contra h0
   have hm0 : m=0:=by omega
   subst hm0;simp only [fullCycleType,mem_add,Multiset.mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
   rw [← _K];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(Finset.mem_filter.mp hu).2⟩

private lemma _bb {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← count_pos];have h1:=_K p (oL p u)
 have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v=oL p u):=by simp
 have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _ad {d : ℕ} {a b c : Multiset ℕ}
   (h : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=b∧fullCycleType y=c∧fullCycleType z=a ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hxyz' : y * z * x=1:=by
   calc y * z * x=x⁻¹ * (x * y * z) * x:=by group
     _=1:=by rw [hxyz];group
 have htr' : Transitive y z x:=by
   have hset : ({x,y,z} : Set (Perm (Fin d)))={y,z,x}:=by
     ext g;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto
   intro i j;rcases htr i j with ⟨g,hg,hgi⟩;exact ⟨g,hset ▸ hg,hgi⟩
 exact ⟨y,z,x,hfy,hfz,hfx,hxyz',htr'⟩

private lemma _q {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_d p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm : m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p : Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,mem_add,Multiset.mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType hct;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_K,_K,_K]
   have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (_d p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_D]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_O]
       constructor
       · intro hj;right;exact ⟨j,hj,rfl⟩
       · rintro (⟨k,_,hkeq⟩ | ⟨k,hk,hkeq⟩)
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have hdisj : Disjoint
       ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j))):=by
     rw [disjoint_left];intro x hx1 hx2;rcases mem_image.mp hx1 with ⟨i,_,rfl⟩;rcases mem_image.mp hx2 with ⟨j,_,heq⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
   rw [hpart,Finset.card_union_of_disjoint hdisj,
     Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _aj {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_d x₁ x₂ * swap j₁ j₂) * (_d y₁ y₂ * swap i₁ i₂) * _d z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm : swap j₁ j₂ * _d y₁ y₂ = _d y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_R]
     by_cases ha : a=u₁
     · subst ha;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_a9 y₁ y₂ u₂).symm
     · have hne1 : finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2 : finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_R]
   | inr b =>
     simp only [Perm.mul_apply,_a9]
     by_cases hb : b=u₂
     · subst hb;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_R y₁ y₂ u₁).symm
     · have hne1 : finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2 : finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_a9]
 calc (_d x₁ x₂ * swap j₁ j₂) * (_d y₁ y₂ * swap i₁ i₂) * _d z₁ z₂
     = _d x₁ x₂ * (swap j₁ j₂ * _d y₁ y₂) * swap i₁ i₂ * _d z₁ z₂ := by group
   _=_d x₁ x₂ * (_d y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _d z₁ z₂ := by rw [hcomm]
   _=_d x₁ x₂ * _d y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _d z₁ z₂ := by group
   _=_d x₁ x₂ * _d y₁ y₂ * _d z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_bc,_bc]
   _=1:=by rw [hxyz₁,hxyz₂,_bq]

private lemma _a8 {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_d x₁ x₂ * swap j₁ j₂) (_d y₁ y₂ * swap i₁ i₂) (_d z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_aj hxyz₁ hxyz₂ u₁ u₂;rw [_o hxyz'];set y':=_d y₁ y₂ * swap i₁ i₂;set z':=_d z₁ z₂;set G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem : y' ∈ G:=subset_closure (by simp)
 have hz'_mem : z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b : Fin (d₁ + d₂),(_d y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc : y'.SameCycle a b:=by
     by_cases ha1 : (_d y₁ y₂).SameCycle i₁ a
     · have hb1 : (_d y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_I (_d y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_I (_d y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2 : (_d y₁ y₂).SameCycle i₂ a
       · have hb2 : (_d y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_I (_d y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_I (_d y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_aK (_d y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b : Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_o hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_a4 y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_R z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_H] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b : Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_o hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_b0 y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_a9 z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_H] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _d y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_a9]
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
     have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr heqb.symm
     exact ⟨g2 * gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,hbinv,
         show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl,heq2]⟩

private lemma _cx {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let ty:=swap (y u).succ (0 : Fin (m+1));let x':=_m x * ty;let y':=_m y * t;let z':=_m z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e : Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,oL z' e.succ=oL z e∧(∀ f : Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj : _m y * t=ty * _m y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_T,_F]
   · by_cases hi : i=u
     · subst hi;simp [t,ty,_T,_F]
     · have hne1 : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2 : (y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_F,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=_m x * ty * (_m y * t) * _m z:=rfl
     _=_m x * ty * (ty * _m y) * _m z:=by rw [hty_conj]
     _=_m x * (ty * ty) * _m y * _m z:=by group
     _=_m x * _m y * _m z:=by simp [ty]
     _=_m (x * y * z):=by rw [← _bj,← _bj]
     _=1:=by rw [hxyz,_c3]
 have htr' : Transitive x' y' z':=by
   rw [_o hmul];have htr_yz:=(_o hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0y : y' 0=(y u).succ:=by simp [y',t,_F]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau : a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_T,_F]⟩
     · have hne : a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_F]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin m))),
       ∀ a : Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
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
       have h' : g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_S g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_m x).SameCycle (y u).succ 0:=_s x (y u);have hny : ¬ (_m y).SameCycle u.succ 0:=_s y u
 have hfx : fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_w (_m x) hnx;rw [_U,_A,_P] at h;have hpair : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_w (_m y) hny;rw [_U,_A,_P] at h;have hpair : ({oL y u,1} : Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz : fullCycleType z'=fullCycleType z+{1}:=_U z
 have hy_sc0 : y'.SameCycle u.succ 0 :=
   (_I (_m y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0=oL y u+1:=by
   rw [← _g hy_sc0,_a7 (_m y) hny,_A,_P]
 have hoL_z0 : oL z' 0=1:=_P z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_m y).SameCycle u.succ e.succ:=fun h =>
     hne ((_E y u e).mp h)
   have h2 : ¬ (_m y).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _s y e h.symm
   refine ⟨by rw [_a2 (_m y) h1 h2,_A],fun hsc => ?_⟩
   rcases (_I (_m y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_m y).SameCycle u.succ e.succ:=(_E y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (_I (_m y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _g hsc,_a7 (_m y) hny,_A,_P,
     _g hse]
 · intro e;exact ⟨_A z e,fun f => _E z e f⟩

private lemma _aJ {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let ty:=swap (y u).succ (0 : Fin (m+1));let x':=_m x * ty;let y':=_m y;let z':=t * _m z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e : Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,oL y' e.succ=oL y e∧(∀ f : Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj : ty * _m y=_m y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_T,_F]
   · by_cases hi : i=u
     · subst hi;simp [t,ty,_T,_F]
     · have hne1 : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2 : (y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_F,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=_m x * (ty * _m y) * (t * _m z):=by simp [x',y',z',mul_assoc]
     _=_m x * (_m y * t) * (t * _m z):=by rw [hty_conj]
     _=_m x * _m y * (t * t) * _m z:=by group
     _=_m x * _m y * _m z:=by simp [t]
     _=_m (x * y * z):=by rw [← _bj,← _bj]
     _=1:=by rw [hxyz,_c3]
 have htr' : Transitive x' y' z':=by
   rw [_o hmul];have htr_yz:=(_o hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : z' 0=u.succ:=by simp [z',t,_T]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz : z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_F,_T,haz]⟩
     · have hne : (z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_F,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin m))),
       ∀ a : Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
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
       have h' : g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_S g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_m x).SameCycle (y u).succ 0:=_s x (y u);have hnz : ¬ (_m z).SameCycle u.succ 0:=_s z u
 have hfx : fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_w (_m x) hnx;rw [_U,_A,_P] at h;have hpair : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy : fullCycleType y'=fullCycleType y+{1}:=_U y
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_ah (_m z) hnz;rw [_U,_A,_P] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0 : z'.SameCycle u.succ 0 :=
   (_J (_m z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0=1:=_P y
 have hoL_z0 : oL z' 0=oL z u+1:=by
   rw [← _g hz_sc0,_b4 (_m z) hnz,_A,_P]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_m z).SameCycle u.succ e.succ:=fun h =>
     hne ((_E z u e).mp h)
   have h2 : ¬ (_m z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _s z e h.symm
   refine ⟨by rw [_bp (_m z) h1 h2,_A],fun hsc => ?_⟩
   rcases (_J (_m z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_m z).SameCycle u.succ e.succ:=(_E z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_J (_m z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _g hsc,_b4 (_m z) hnz,_A,_P,
     _g hse]
 · intro e;exact ⟨_A y e,fun f => _E y e f⟩

private lemma _bu {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   (∀ e : Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ):=by
 intro t x' y' z'
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=t * _m x * (t * t) * _m y * _m z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_m x * _m y * _m z) * t:=by simp [t,mul_assoc]
     _=t * _m (x * y * z) * t:=by rw [← _bj,← _bj]
     _=1:=by rw [hxyz,_c3,mul_one];simp [t]
 have htr' : Transitive x' y' z':=by
   rw [_o hmul];have htr_yz:=(_o hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : y' 0=u.succ:=by simp [y',t,_T]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay : y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_F,_T,hay]⟩
       · have hne : (y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_F,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau : a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_T,_F]⟩
       · have hne : a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_F]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin m))),
       ∀ a : Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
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
       have h' : g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_S g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_m y).SameCycle u.succ 0:=_s y u;have hnz : ¬ (_m z).SameCycle u.succ 0:=_s z u
 have hfx : fullCycleType x'=fullCycleType x+{1}:=by
   have htinv : t=t⁻¹ := by simp [t]
   rw [show x'=t * _m x * t⁻¹ by rw [← htinv],_bk,_U]
 have hfy : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_ah (_m y) hny;rw [_U,_A,_P] at h;have hpair : ({oL y u,1} : Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_w (_m z) hnz;rw [_U,_A,_P] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_m y).SameCycle u.succ e.succ:=fun h =>
     hne ((_E y u e).mp h)
   have h2 : ¬ (_m y).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _s y e h.symm
   refine ⟨by rw [_bp (_m y) h1 h2,_A],fun hsc => ?_⟩
   rcases (_J (_m y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_m y).SameCycle u.succ e.succ:=(_E y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (_J (_m y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _g hsc,_b4 (_m y) hny,_A,_P,
     _g hse]
 · intro e hne
   have h1 : ¬ (_m z).SameCycle u.succ e.succ:=fun h =>
     hne ((_E z u e).mp h)
   have h2 : ¬ (_m z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _s z e h.symm
   refine ⟨by rw [_a2 (_m z) h1 h2,_A],fun hsc => ?_⟩
   rcases (_I (_m z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_m z).SameCycle u.succ e.succ:=(_E z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_I (_m z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _g hsc,_a7 (_m z) hnz,_A,_P,
     _g hse]

private def _p (d : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (g : Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u : Fin d,∃ w : Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u : Fin d,∃ w : Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _aa {d d' : ℕ} (h : d=d') {b c : Multiset ℕ}
   (ht : _p d b c) : _p d' b c:=by
 subst h;exact ht

private lemma _ab {d : ℕ} {b c : Multiset ℕ}
   (ht : _p d b c) : _p d c b:=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with hs | hs | hs <;> rw [hs]
     · exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨p,hp,hij⟩;exact ⟨p,hsub hp,hij⟩
 have hzi : z⁻¹ = x * y:=by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz,one_mul]
     _=x * y:=by group
 have hface_iff : ∀ w : Fin d,x⁻¹.SameCycle g (z⁻¹ w)↔x.SameCycle g (y w):=by
   intro w;rw [_a3,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv : oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_t];exact _a3 x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_n,hfx,add_comm]
 · rw [_n,hfz]
 · rw [_n,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_a3 z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_a3 y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _c0 : _p 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_bh (rfl : (1 : Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _c1 (r : ℕ) :
   ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
   k≤ d →
   (∃ (x y z : Perm (Fin d)) (g u : Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     (∀ v : Fin d,∃ w : Fin d,y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v : Fin d,∃ w : Fin d,z.SameCycle v w∧x.SameCycle g (y w))) →
   ∃ (x y z : Perm (Fin (d+r))) (g u : Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     (∀ v : Fin (d+r),∃ w : Fin (d+r),y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v : Fin (d+r),∃ w : Fin (d+r),z.SameCycle v w∧x.SameCycle g (y w)):=by
 induction r with
 | zero => intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _bu hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0 : Fin (d+r+1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t;let g':=t g.succ
   have hsc_x' : ∀ a b : Fin (d+r+1),x'.SameCycle a b↔(_m x).SameCycle (t a) (t b):=by
     intro a b
     have hconj : x'=t * _m x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _m x * t⁻¹) ^ n=t * (_m x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _m x * t⁻¹) ^ n=t * (_m x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL' : oL x' g'=k:=by
     have hcard : (_N x' g').card=(_N (_m x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_t] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_t] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_t,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_A,hgoL]
   have hfx'' : fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _m x * t)=_;rw [hfx',hfx]
     have hrep : Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy'' : fullCycleType y'=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy'
     have h1 : fullCycleType y'+{s1+r}=(s1+(r+1))::ₘb+{s1+r}:=by
       rw [hfy',show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hfz'' : fullCycleType z'=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz'
     have h1 : fullCycleType z'+{s2+r}=(s2+(r+1))::ₘc+{s2+r}:=by
       rw [hfz',show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hy_face_lift : ∀ e : Fin (d+r),x.SameCycle g (y e)→ x'.SameCycle g' (y' e.succ):=by
     intro e he;rw [hsc_x']
     have h1 : t g'=g.succ:=by simp [g',t]
     have h2 : t (y' e.succ)=(y e).succ:=by simp [y',t,_F]
     rw [h1,h2,_aP];exact he
   have h0_y : y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_T]⟩
   have h0_z : z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_T]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_v y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_v y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_u z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_u z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _W {d m y0 : ℕ} {b c : Multiset ℕ}
   (hm : 1≤ m) (hmy : m < y0) (hk_le : b.card+c.card≤ d)
   (ht : _p d b ((y0 - m)::ₘc)) :
   _p (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem : y0 - m ∈ fullCycleType z:=by rw [hfz];exact Multiset.mem_cons_self _ _
 rcases _j hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL z u=y0 - m:=by rw [← _g hu_sc,hu0]
 have hxu_oL : oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _g hu_face,hgoL]
 rcases _aJ hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_m x * swap (y u).succ (0 : Fin (d+1));let y1:=_m y;let z1:=swap u.succ (0 : Fin (d+1)) * _m z;let g1 : Fin (d+1):=g.succ
 have hk_eq : b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1 : oL x1 g1=b.card+c.card+1:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_u x (y u) g (y u)).mpr hu_face;rw [_g hsc_gu];have hns : ¬ (_m x).SameCycle (y u).succ 0:=_s x (y u);have ho:=_a7 (_m x) hns;rw [_A,_P,hxu_oL,hk_eq] at ho;exact ho
 have hfx1' : fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL,hk_eq] at hfx1
   have h1 : fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1]
     have hrep : d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
     rw [hrep];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hfy1' : fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1' : fullCycleType z1=(y0 - m+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h1 : fullCycleType z1+{y0 - m}=(y0 - m+1)::ₘc+{y0 - m}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hx1_g0 : x1.SameCycle g1 0:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_u x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_T]⟩
 have hyf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_T] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_aP y e w).mpr hw1,
       by simpa [y1,_F] using (_u x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_T] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_v z u e w).mpr hw1,
       by simpa [y1,_F] using (_u x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d+1))) (g1 u1 : Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _c1 (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim : d+1+(m - 1)=d+m:=by omega
 have h1m : 1+(m - 1)=m:=by omega
 have hy0m : y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq : (m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _aa hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _c4 {d g : ℕ} {b c : Multiset ℕ} (_hd : 1≤ d) (hg : 1≤ g)
   (ht : _p d b c) :
   _p (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
 by_cases hg1 : g=1
 · subst hg1;simp only [mul_one,one_mul,Multiset.map_id'];exact ht
 have hg2 : 2≤ g:=by omega
 rcases ht with ⟨x,y,z,gf,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 let z0 : Fin g:=⟨0,by omega⟩
 let glast : Fin g:=⟨g - 1,by omega⟩
 have hnot0 : ¬ (0 < z0.val):=by change ¬ (0 < 0);omega
 have hnot_glast : ¬ (glast.val+1 < g):=by change ¬ (g - 1+1 < g);omega
 let Xp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if p.2=z0 then (x p.1,z0) else p
     invFun:=fun p => if p.2=z0 then (x⁻¹ p.1,z0) else p
     left_inv:=fun ⟨e,k⟩ => by by_cases hk : k=z0 <;> simp [hk]
     right_inv:=fun ⟨e,k⟩ => by by_cases hk : k=z0 <;> simp [hk] }
 let Yp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (y p.1,z0)
     invFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (y⁻¹ p.1,glast)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_S,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_H,hkz] }
 let Zp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_S,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_H,hkl] }
 have hXYZ : Xp * Yp * Zp=1:=by
   apply Equiv.ext;rintro ⟨e,k⟩;change Xp (Yp (Zp (e,k)))=(e,k)
   by_cases hk : 0 < k.val
   · have hZp_v : Zp (e,k)=(e,⟨k.val - 1,by omega⟩):=by simp [Zp,hk]
     have hlt : k.val - 1+1 < g:=by omega
     have hkeq : (⟨k.val - 1+1,hlt⟩ : Fin g)=k:=Fin.ext (by change k.val - 1+1=k.val;omega)
     have hYp_v : Yp (e,⟨k.val - 1,by omega⟩)=(e,k):=by
       change (if h : k.val - 1+1 < g then (e,⟨k.val - 1+1,h⟩) else (y e,z0))=(e,k);rw [dif_pos hlt,hkeq]
     have hne0 : k≠ z0:=fun h => by have:=congrArg Fin.val h;change k.val=0 at this;omega
     have hXp_v : Xp (e,k)=(e,k):=by simp [Xp,hne0]
     rw [hZp_v,hYp_v,hXp_v]
   · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
     have hZp_v : Zp (e,k)=(z e,glast):=by simp [Zp,hk]
     have hYp_v : Yp (z e,glast)=(y (z e),z0):=by
       change (if h : glast.val+1 < g then (z e,⟨glast.val+1,h⟩) else (y (z e),z0))=_;rw [dif_neg hnot_glast]
     have hXp_v : Xp (y (z e),z0)=(x (y (z e)),z0):=by simp [Xp]
     have hxyz_e : x (y (z e))=e:=by
       have:=congrArg (fun p : Perm (Fin d) => p e) hxyz;simpa [Perm.mul_apply] using this
     rw [hZp_v,hYp_v,hXp_v,hxyz_e,hkz]
 have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g),(Yp ^ j) (e,z0)=(e,⟨j,hj⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [z0]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     simp only [Yp,Equiv.coe_fn_mk,hj,↓reduceDIte]
 have hYp_g : ∀ e : Fin d,(Yp ^ g) (e,z0)=(y e,z0):=by
   intro e
   have hpow : Yp ^ g=Yp * Yp ^ (g - 1):=by rw [← pow_succ',Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply,hYp_pow e (g - 1) (by omega)]
   have hnot : ¬ (g - 1+1 < g):=by omega
   simp only [Yp,Equiv.coe_fn_mk,hnot,↓reduceDIte]
 have hYp_mg : ∀ (e : Fin d) (n : ℤ),(Yp ^ (n * (g : ℤ))) (e,z0)=((y ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2 : (n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hYp_g ((y ^ (n : ℤ)) e)
   | pred n ih =>
     have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_H]
 have hZp_pow_down : ∀ (e : Fin d) (j : ℕ),j < g→ (Zp ^ j) (e,glast)=(e,⟨g - 1 - j,by omega⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [glast]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     have hpos : 0 < g - 1 - j:=by omega
     simp only [Zp,Equiv.coe_fn_mk,hpos,↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1=g - 1 - (j+1);omega))
 have hZp_g : ∀ e : Fin d,(Zp ^ g) (e,z0)=(z e,z0):=by
   intro e
   have hpow : Zp ^ g=Zp ^ (g - 1) * Zp:=by rw [← pow_succ,Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply]
   have hz_step : Zp (e,z0)=(z e,glast):=by
     simp only [Zp,Equiv.coe_fn_mk,hnot0,↓reduceDIte]
   rw [hz_step,hZp_pow_down (z e) (g - 1) (by omega)]
   exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1)=0;omega))
 have hZp_mg : ∀ (e : Fin d) (n : ℤ),(Zp ^ (n * (g : ℤ))) (e,z0)=((z ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2 : (n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hZp_g ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_H]
 have hYp_sc_k : ∀ (e : Fin d) (k : Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e : Fin d) (k : Fin g),Zp.SameCycle (e,glast) (e,k):=fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ),by
     rw [zpow_natCast]
     have h:=hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq : (⟨g - 1 - (g - 1 - k.val),by omega⟩ : Fin g)=k:=Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
     simpa [heq] using h⟩
 have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g),Yp.SameCycle (e1,k1) (e2,k2)↔y.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hred : Yp.SameCycle (e1,k1) (e2,k2)↔Yp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
      fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq : m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0 : 0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg : r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hYp_mg] at hm;have hrn : r=(r.toNat : ℤ):=(Int.toNat_of_nonneg hr0).symm
     rw [hrn,zpow_natCast,hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
     have h1 : (y ^ q) e1=e2:=congrArg Prod.fst hm;exact ⟨q,h1⟩
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hYp_mg,hn]⟩
 have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g),Zp.SameCycle (e1,k1) (e2,k2)↔z.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hsc0 : ∀ (e : Fin d) (k : Fin g),Zp.SameCycle (e,z0) (e,k):=fun e k =>
     (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
   have hred : Zp.SameCycle (e1,k1) (e2,k2)↔Zp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
      fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq : m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0 : 0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg : r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hZp_mg] at hm
     by_cases hr_zero : r=0
     · rw [hr_zero,zpow_zero,Perm.coe_one,id_eq] at hm;exact ⟨q,congrArg Prod.fst hm⟩
     · have hr1 : r=(r.toNat - 1 : ℕ)+1:=by omega
       have hr_lt : r.toNat - 1 < g:=by omega
       rw [hr1,zpow_add_one,Perm.mul_apply] at hm
       have hz_s : Zp ((z ^ q) e1,z0)=(z ((z ^ q) e1),glast):=by simp [Zp,z0]
       rw [hz_s,zpow_natCast,hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm;have h2:=congrArg (fun p : Fin d × Fin g => p.2.val) hm;simp [z0] at h2;omega
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hZp_mg,hn]⟩
 have hXp_pow : ∀ (e : Fin d) (n : ℤ),(Xp ^ n) (e,z0)=((x ^ n) e,z0):=by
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
 have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g),Xp.SameCycle (e1,z0) (e2,k)↔k=z0∧x.SameCycle e1 e2:=by
   intro e1 e2 k;constructor
   · rintro ⟨n,hn⟩;rw [hXp_pow] at hn
     exact ⟨(congrArg Prod.snd hn).symm,⟨n,congrArg Prod.fst hn⟩⟩
   · rintro ⟨rfl,⟨n,hn⟩⟩;exact ⟨n,by rw [hXp_pow,hn]⟩
 have hXp_fix : ∀ (e : Fin d) (k : Fin g),k≠ z0→ Xp (e,k)=(e,k):=fun e k hk => by simp [Xp,hk]
 let φ : Fin d × Fin g ≃ Fin (d * g):=finProdFinEquiv
 let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
   MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext;intro u;simp [Equiv.permCongr_apply])
 have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),Φ P (φ u) = φ (P u):=fun P u => by
   simp [Φ,Equiv.permCongr_apply]
 let X := Φ Xp;let Y := Φ Yp;let Z := Φ Zp
 have hXYZ' : X * Y * Z=1:=by
   change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,hXYZ,map_one]
 have htr' : Transitive X Y Z:=by
   rw [_o hXYZ'];have htr_yz:=(_o hxyz).mp htr;let G:=Subgroup.closure ({Y,Z} : Set (Perm (Fin (d * g))))
   have hY_mem : Y ∈ G:=subset_closure (by simp)
   have hZ_mem : Z ∈ G:=subset_closure (by simp)
   have hlift_k : ∀ (e : Fin d) (k : Fin g),∃ p ∈ G,p (φ (e,z0)) = φ (e,k):=fun e k =>
     ⟨Y ^ k.val,G.pow_mem hY_mem _,by
       change (Φ Yp ^ k.val) (φ (e,z0)) = φ (e,k)
       rw [← map_pow,hΦ_apply,hYp_pow e k.val k.isLt]⟩
   have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),
       ∀ e : Fin d,∃ p ∈ G,p (φ (e,z0)) = φ (p0 e,z0):=by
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
 have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v)↔P.SameCycle u v:=by
   intro P u v;constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply,hn]
 have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
     oL (Φ P) (φ u)=oL P u:=by
   intro P u;simp only [oL];refine card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha;rw [_t] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_t,hsc_congr];exact _t.mp hv
 have hoL_Y : ∀ (e : Fin d) (k : Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb : _N Yp (e,k)=_N y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_t,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e : Fin d) (k : Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb : _N Zp (e,k)=_N z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_t,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e : Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_t,hXp_sc0] at h;exact _t.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_t,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_t.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_t.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e : Fin d) (k : Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_G Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0 : m=0
   · subst hm0
     have h1 : (fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _j h with ⟨u,hu⟩;exact (_ci _ u).ne' hu)
     have h2 : ((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,hq,h0⟩;rcases _j hq with ⟨u,hu⟩;have hq_pos : 0 < q:=hu ▸ _ci p u
       exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_K]
   have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u=m)).card =
       (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=m)).card:=by
     refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu;rw [Finset.mem_filter] at hu ⊢;refine ⟨mem_univ _,?_⟩;have h1:=hoL_P (φ.symm u).1 (φ.symm u).2;rw [Prod.mk.eta] at h1;rw [← h1,← hoL_congr,Equiv.apply_symm_apply];exact hu.2
     · intro u1 _ u2 _ h;exact φ.symm.injective h
     · intro v hv;rw [Finset.mem_filter] at hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [Finset.mem_filter];refine ⟨mem_univ _,?_⟩;rw [hoL_congr,hoL_P];exact hv.2
   rw [hcard_eq]
   by_cases hdvd : g ∣ m
   · rcases hdvd with ⟨q,rfl⟩
     have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=g * q) =
         (Finset.univ.filter (fun e : Fin d => oL p e=q)) ×ˢ Finset.univ:=by
       ext ⟨e,k⟩;simp [Nat.mul_right_inj (by omega : g≠ 0)]
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _K]
     have hcnt : ((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0 : ((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx' : fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add : fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0 : m=0
     · subst hm0
       have h1 : (fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h => by
         rcases _j h with ⟨u,hu⟩;exact (_ci _ u).ne' hu)
       have h2 : (fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _j h with ⟨u,hu⟩;exact (_ci _ u).ne' hu)
       rw [h1,h2]
     have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_K,count_add,mul_add,_K]
     have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u=m)).card =
         (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=m)).card:=by
       refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu;rw [Finset.mem_filter] at hu ⊢
         exact ⟨mem_univ _,by rw [← hoL_congr];simpa using hu.2⟩
       · intro u1 _ u2 _ h;exact φ.symm.injective h
       · intro v hv;rw [Finset.mem_filter] at hv
         exact ⟨φ v,Finset.mem_filter.mpr ⟨mem_univ _,by rw [hoL_congr];exact hv.2⟩,φ.symm_apply_apply v⟩
     rw [hcard_eq]
     by_cases hm1 : m=1
     · subst hm1
       have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=1) =
           ((Finset.univ.filter (fun e : Fin d => oL x e=1)) ×ˢ ({z0} : Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)):=by
         ext ⟨e,k⟩
         simp only [Finset.mem_filter,mem_univ,true_and,mem_union,Finset.mem_product,
           Finset.mem_singleton,Finset.mem_erase]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         Multiset.count_replicate_self,one_mul]
       rw [disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,Finset.mem_singleton,Finset.mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e : Fin d => oL x e=m)) ×ˢ ({z0} : Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [Finset.mem_filter,mem_univ,true_and,Finset.mem_product,Finset.mem_singleton]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← replicate_add]
   congr 1
   have hkd : b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx : (fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one];have:=_aF x;omega
     rw [hsumx] at h1;simp only [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have : d - (b.card+c.card - 1)+d * (g - 1)=d * g - (b.card+c.card - 1):=by
     have hdg : d+d * (g - 1)=d * g:=by
       calc d+d * (g - 1)=d * 1+d * (g - 1):=by ring
         _=d * (1+(g - 1)):=by rw [← Nat.mul_add]
         _=d * g:=by congr 1;omega
     omega
   rw [this]
 have hcard_map : (b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 refine ⟨X,Y,Z,φ (gf,z0),hXYZ',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hcard_map,hoL_congr,hoL_X0,hgoL]
 · rw [hcard_map];exact hfx'
 · rw [← hfy];exact hmap_fct Yp y hoL_Y
 · rw [← hfz];exact hmap_fct Zp z hoL_Z
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hyf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw : Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h : glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hzf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw : Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h : glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩

private lemma _ax {d xb yc : ℕ} {b c : Multiset ℕ}
   (hb3 : 3≤ b.card) (hc3 : 3≤ c.card)
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ x ∈ c,0 < x)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hg1 : (b+c).gcd=1) (hle : b.card+c.card - 1≤ d)
   (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b,xb≤ y) (hxb_c : ∀ y ∈ c,xb≤ y)
   (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
   ∃ y ∈ c,xb < y ∧
     ((b.erase xb)+((y - xb)::ₘ(c.erase y))).gcd * (b.card+c.card - 2)≤ d - xb:=by
 set b_rest:=b.erase xb
 have hbr_sum : b_rest.sum=d - xb:=by
   have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,Multiset.sum_cons] at this;dsimp only [b_rest];omega
 have hbr_card : b_rest.card=b.card - 1:=Multiset.card_erase_of_mem hxb_in;set c1:=(yc - xb)::ₘ(c.erase yc);set g1:=(b_rest+c1).gcd
 by_cases h1 : g1 * (b.card+c.card - 2)≤ d - xb
 · exact ⟨yc,hyc_in,hxb_lt,h1⟩
 · have hxb_gap : xb≤ d+2 - (b.card+c.card) :=
     _as (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2 : 2≤ g1:=by
     have hg1_pos : 0 < g1:=_ac (by simp [c1]) (fun z hz => by
       rcases mem_add.mp hz with h | h
       · exact hbpos z (Multiset.mem_of_mem_erase h)
       · rcases mem_cons.mp h with rfl | h'
         · omega
         · exact hcpos z (Multiset.mem_of_mem_erase h'))
     by_contra hlt;have hg1_1 : g1=1:=by omega
     rw [hg1_1,one_mul] at h1;omega
   have hce_ne : c.erase yc≠ 0:=by
     intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hyc_in] at this;simp at this;omega
   rcases exists_mem_of_ne_zero hce_ne with ⟨y2,hy2_er⟩;have hy2_in : y2 ∈ c:=Multiset.mem_of_mem_erase hy2_er;have hg1_dvd_br : ∀ z ∈ b_rest,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
   have hg1_dvd_c1 : ∀ z ∈ c.erase yc,g1 ∣ z:=fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
   have hg1_dvd_sub1 : g1 ∣ yc - xb:=gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
   have hg1_ndvd_xb : ¬ g1 ∣ xb:=by
     intro hdvd
     have hdvd_yc : g1 ∣ yc:=by
       have : yc=(yc - xb)+xb:=by omega
       rw [this];exact Nat.dvd_add hg1_dvd_sub1 hdvd
     have hall : ∀ z ∈ b+c,g1 ∣ z:=by
       intro z hz;rcases mem_add.mp hz with h | h
       · by_cases hzx : z=xb;rwa [hzx];exact hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h)
       · by_cases hzy : z=yc;rwa [hzy];exact hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h)
     have h1' : g1 ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr hall
     rw [hg1] at h1';have:=Nat.le_of_dvd (by decide) h1';omega
   have hxb_lt2 : xb < y2:=by
     have hle2 : xb≤ y2:=hxb_c y2 hy2_in;have hne2 : y2≠ xb:=fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er);omega
   set c2:=(y2 - xb)::ₘ(c.erase y2);set g2:=(b_rest+c2).gcd
   by_cases h2 : g2 * (b.card+c.card - 2)≤ d - xb
   · exact ⟨y2,hy2_in,hxb_lt2,h2⟩
   · exfalso
     have hg2_ge2 : 2≤ g2:=by
       have hg2_pos : 0 < g2:=_ac (by simp [c2]) (fun z hz => by
         rcases mem_add.mp hz with h | h
         · exact hbpos z (Multiset.mem_of_mem_erase h)
         · rcases mem_cons.mp h with rfl | h'
           · omega
           · exact hcpos z (Multiset.mem_of_mem_erase h'))
       by_contra hlt;have hg2_1 : g2=1:=by omega
       rw [hg2_1,one_mul] at h2;omega
     have hg2_dvd_br : ∀ z ∈ b_rest,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
     have hg2_dvd_c2 : ∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
     have hcop : Nat.Coprime g1 g2:=by
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1 : p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2 : p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc : p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_ce hyc_in hy2_er))
       have hp_xb : p ∣ xb:=by
         have hsub : p ∣ yc - xb:=dvd_trans hp1 hg1_dvd_sub1
         have : xb=yc - (yc - xb):=by omega
         rw [this];exact Nat.dvd_sub hp_yc hsub
       have hall : ∀ z ∈ b+c,p ∣ z:=by
         intro z hz;rcases mem_add.mp hz with h | h
         · by_cases hzx : z=xb;rwa [hzx];exact dvd_trans hp1 (hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h))
         · by_cases hzy : z=yc;rwa [hzy];exact dvd_trans hp1 (hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h))
       rw [← hg1];exact Multiset.dvd_gcd.mpr hall
     have hbr_ge : b_rest.card * (g1 * g2)≤ b_rest.sum:=by
       apply _h;intro z hz;exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card : c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [Multiset.card_erase_of_mem hy2_er,Multiset.card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge : c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _h;intro z hz;have hz1 : z ∈ c.erase yc:=Multiset.mem_of_mem_erase hz;have hzc : z ∈ c:=Multiset.mem_of_mem_erase hz1
       have hz2 : z ∈ c.erase y2:=by
         have h1':=cons_erase hy2_er;have h2':=cons_erase hyc_in
         have h3' : c=y2::ₘyc::ₘc_rem:=by
           rw [← h2',← h1',cons_swap]
         have h4' : c.erase y2=yc::ₘc_rem:=by rw [h3',Multiset.erase_cons_head]
         rw [h4'];exact Multiset.mem_cons_of_mem hz
       exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
     have hcr_sum_le : c_rem.sum+2≤ d - xb:=by
       have h1':=congrArg Multiset.sum (cons_erase hy2_er);have h2':=congrArg Multiset.sum (cons_erase hyc_in);rw [hcsum,Multiset.sum_cons] at h2';rw [Multiset.sum_cons] at h1';have hyc_pos:=hcpos yc hyc_in;dsimp only [c_rem];omega
     have hsum_ineq : (b.card+c.card - 3) * (g1 * g2)+2≤ 2 * (d - xb):=by
       have hA : (b.card - 1) * (g1 * g2)≤ d - xb:=by rwa [hbr_card,hbr_sum] at hbr_ge
       have hB : (c.card - 2) * (g1 * g2)+2≤ d - xb:=by
         rw [hcr_card] at hcr_ge;omega
       have hC : (b.card+c.card - 3) * (g1 * g2)=(b.card - 1) * (g1 * g2)+(c.card - 2) * (g1 * g2):=by
         rw [← Nat.add_mul];congr 1;omega
       omega
     have hne_g : g1≠ g2:=by
       intro heq
       have : g1 ∣ Nat.gcd g1 g1:=by rw [Nat.gcd_self]
       rw [Nat.Coprime,← heq] at hcop;rw [hcop] at this
       have:=Nat.le_of_dvd (by decide) this;omega
     set mn:=min g1 g2
     have hmn_pos : 0 < mn:=by omega
     have h3mn : 3 * mn≤ g1 * g2:=by
       by_cases hle' : g1≤ g2
       · have hmn_eq : mn=g1:=min_eq_left hle'
         have hg2_3 : 3≤ g2:=by omega
         rw [hmn_eq,mul_comm 3 g1];exact Nat.mul_le_mul_left g1 hg2_3
       · have hmn_eq : mn=g2:=min_eq_right (le_of_not_ge hle')
         have hg1_3 : 3≤ g1:=by omega
         rw [hmn_eq];exact Nat.mul_le_mul_right g2 hg1_3
     have hmn_lt : d - xb < mn * (b.card+c.card - 2):=by
       by_cases hle' : g1≤ g2
       · have hmn_eq : mn=g1:=min_eq_left hle';rw [hmn_eq];omega
       · have hmn_eq : mn=g2:=min_eq_right (le_of_not_ge hle');rw [hmn_eq];omega
     have hcontra : 3 * mn * (b.card+c.card - 3) < 2 * mn * (b.card+c.card - 2):=by
       have hL : (b.card+c.card - 3) * (3 * mn)≤ (b.card+c.card - 3) * (g1 * g2) :=
         Nat.mul_le_mul_left _ h3mn
       have hL' : 3 * mn * (b.card+c.card - 3)=(b.card+c.card - 3) * (3 * mn):=by ring
       have hR' : 2 * mn * (b.card+c.card - 2)=2 * (mn * (b.card+c.card - 2)):=by ring
       omega
     have hcontra2 : mn * (3 * (b.card+c.card - 3)) < mn * (2 * (b.card+c.card - 2)):=by
       calc mn * (3 * (b.card+c.card - 3))=3 * mn * (b.card+c.card - 3):=by ring
         _ < 2 * mn * (b.card+c.card - 2):=hcontra
         _=mn * (2 * (b.card+c.card - 2)):=by ring
     have hcontra3 : 3 * (b.card+c.card - 3) < 2 * (b.card+c.card - 2) :=
       Nat.lt_of_mul_lt_mul_left hcontra2
     omega

private lemma _z (n : ℕ) :
   ∀ {d : ℕ} {b c : Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _p d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _p d b c:=by
     intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle;have hb_pos_c : 1≤ b.card:=Multiset.card_pos.mpr hb0;have hc_pos_c : 1≤ c.card:=Multiset.card_pos.mpr hc0
     by_cases hb1 : b.card=1
     · rcases card_eq_one.mp hb1 with ⟨bv,rfl⟩
       have hbv : bv=d:=by simpa using hbsum
       subst bv
       have hn1 : 1+c.card=n:=by simpa using hn
       by_cases hc1 : c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv : cv=d:=by simpa using hcsum
         subst cv
         have hd1 : d=1:=by
           have hdvd : d ∣ ({d}+{d} : Multiset ℕ).gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
             simp only [mem_add,Multiset.mem_singleton] at hx
             rcases hx with rfl | rfl <;> exact dvd_refl _)
           rw [hgcd] at hdvd
           have hd_pos : 0 < d:=hbpos d (by simp)
           have:=Nat.le_of_dvd (by decide) hdvd
           omega
         subst hd1;exact _c0
       · rcases exists_mem_of_ne_zero hc0 with ⟨c0,hc0_in⟩;set c_rest:=c.erase c0
         have hcr_ne : c_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hc0_in] at this;simp at this;omega
         have hcr_pos : ∀ x ∈ c_rest,0 < x:=fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
         have hcr_sum : c_rest.sum=d - c0:=by
           have:=congrArg Multiset.sum (cons_erase hc0_in);rw [hcsum,Multiset.sum_cons] at this;dsimp only [c_rest];omega
         have hc0_lt : c0 < d:=by
           rcases exists_mem_of_ne_zero hcr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hcr_pos z hz;omega
         have hcr_card : c_rest.card=c.card - 1:=Multiset.card_erase_of_mem hc0_in
         have hgd' : ({d - c0}+c_rest).gcd * (({d - c0} : Multiset ℕ).card+c_rest.card - 1)≤ d - c0:=by
           have h1 : c_rest.card * ({d - c0}+c_rest).gcd≤ c_rest.sum :=
             _h (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [Multiset.card_singleton];rw [hcr_sum] at h1
           have : 1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_ab hsub
         have hcr_le : c_rest.card+(0 : Multiset ℕ).card≤ d - c0:=by
           have:=_h (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_W (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_ab (_aa (d':=d) (by omega) hatt)
         rwa [cons_erase hc0_in] at hres
     · by_cases hc1 : c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv : cv=d:=by simpa using hcsum
         subst cv
         have hn1 : b.card+1=n:=by simpa using hn
         rcases exists_mem_of_ne_zero hb0 with ⟨b0,hb0_in⟩;set b_rest:=b.erase b0
         have hbr_ne : b_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hb0_in] at this;simp at this;omega
         have hbr_pos : ∀ x ∈ b_rest,0 < x:=fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
         have hbr_sum : b_rest.sum=d - b0:=by
           have:=congrArg Multiset.sum (cons_erase hb0_in);rw [hbsum,Multiset.sum_cons] at this;dsimp only [b_rest];omega
         have hb0_lt : b0 < d:=by
           rcases exists_mem_of_ne_zero hbr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hbr_pos z hz;omega
         have hbr_card : b_rest.card=b.card - 1:=Multiset.card_erase_of_mem hb0_in
         have hgd' : (b_rest+{d - b0}).gcd * (b_rest.card+({d - b0} : Multiset ℕ).card - 1)≤ d - b0:=by
           have h1 : b_rest.card * (b_rest+{d - b0}).gcd≤ b_rest.sum :=
             _h (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [Multiset.card_singleton];rw [hbr_sum] at h1
           have : b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le : b_rest.card+(0 : Multiset ℕ).card≤ d - b0:=by
           have:=_h (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_W (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_aa (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2 : 2≤ b.card:=by omega
         have hc2 : 2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c' : Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _p d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2} : Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12 : u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'' : 2+c'.card=n:=by simpa using hn'
           have hle'' : 2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne : c'≠ 0:=Multiset.card_pos.mp (by omega)
           rcases _a0 hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
           have hb1_pos : 0 < b1:=hb'pos b1 (by simp)
           have hb2_pos : 0 < b2:=hb'pos b2 (by simp)
           have hb12_sum : b1+b2=d:=by simpa using hb'sum
           by_cases hlt_max : b1 < cmax
           · set c_er:=c'.erase cmax;set c2:=(cmax - b1)::ₘc_er
             have hc2_sum : c2.sum=d - b1:=by
               have:=congrArg Multiset.sum (cons_erase hcmax_in);rw [hc'sum,Multiset.sum_cons] at this;simp only [c2,c_er,Multiset.sum_cons];omega
             have hc2_pos : ∀ z ∈ c2,0 < z:=fun z hz => by
               rcases mem_cons.mp hz with rfl | h'
               · omega
               · exact hc'pos z (Multiset.mem_of_mem_erase h')
             have hc2_card : c2.card=c'.card:=by
               simp only [c2,card_cons,c_er,Multiset.card_erase_of_mem hcmax_in,Nat.pred_eq_sub_one];omega
             have hgd2 : ({b2}+c2).gcd * (({b2} : Multiset ℕ).card+c2.card - 1)≤ d - b1:=by
               have h1 : c2.card * ({b2}+c2).gcd≤ c2.sum :=
                 _h (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [Multiset.card_singleton];rw [hc2_sum] at h1
               have : 1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att : ({b2} : Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_h (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [Multiset.card_singleton];omega
             have hatt:=_W (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_aa (d':=d) (by omega) hatt
             have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _ag hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
             have hcer_ne : c_er≠ 0:=by
               intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hx_in] at this;simp at this;omega
             have hcer_pos : ∀ z ∈ c_er,0 < z:=fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
             have hcer_sum : c_er.sum=d - x:=by
               have:=congrArg Multiset.sum (cons_erase hx_in);rw [hc'sum,Multiset.sum_cons] at this;dsimp only [c_er];omega
             have hcer_card : c_er.card=c'.card - 1:=Multiset.card_erase_of_mem hx_in
             have hx_lt_b2 : x < b2:=by
               by_contra hge
               have hxe : x=b2:=by have:=hx_le cmax hcmax_in;omega
               have hb1e : b1=b2:=by have:=hx_le cmax hcmax_in;omega
               have hcall : ∀ z ∈ c',z=b2:=fun z hz => by
                 have:=hx_le z hz;have:=hcmax_ge z hz;omega
               have hcs : c'.sum=c'.card * b2:=by
                 have h1 : c'=Multiset.replicate c'.card b2:=Multiset.eq_replicate.mpr ⟨rfl,hcall⟩
                 conv_lhs => rw [h1];simp [smul_eq_mul]
               have hgcd_all : b2 ∣ ({b1,b2}+c').gcd:=Multiset.dvd_gcd.mpr (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl
                   · rw [hb1e]
                   · exact dvd_refl _
                 · rw [hcall z h])
               rw [hgcd'] at hgcd_all
               have hb2_1 : b2=1:=by have:=Nat.le_of_dvd (by decide) hgcd_all;omega
               rw [hb2_1] at hb1e hcs hb12_sum hle';simp at hle' hcs hb12_sum;omega
             have hx_le_gap : x≤ d+2 - (2+c'.card) :=
               _as (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _p d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_ab hsub;have hpair_sw : ({b1,b2 - x} : Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_W (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_ab (_aa (d':=d) (by omega) hatt)
               have hbe : (b2::ₘ({b1} : Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x} : Multiset ℕ)+c_er).gcd;have hgd1_gt : d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos : 0 < g1:=_ac (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge : c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _h (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
               have hg1_dvd_sum : g1 ∣ d - x:=by
                 have h1 : g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have h2 : g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have : d - x=b1+(b2 - x):=by omega
                 rw [this];exact Nat.dvd_add h1 h2
               have hcer_eq_g1 : d - x=c_er.card * g1:=by
                 rcases hg1_dvd_sum with ⟨q,hq⟩
                 have hq1 : c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg1_ge) hg1_pos
                 have hq2 : q < c_er.card+1:=by
                   have : g1 * q < g1 * (2+c_er.card - 1):=by rw [← hq];exact hgd1_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hqe : q=c_er.card:=by omega
                 rw [hq,hqe,mul_comm]
               have hall_g1 : ∀ z ∈ c_er,z=g1:=by
                 intro z hz;have hz_ge : g1≤ z:=Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                 by_contra hne
                 have hz_gt : g1+1≤ z:=by omega
                 have hrest:=_h (s:=c_er.erase z) (m:=g1)
                   (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                     (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                 have hs:=congrArg Multiset.sum (cons_erase hz);have hc':=Multiset.card_erase_of_mem hz;rw [hc',Nat.pred_eq_sub_one] at hrest;rw [hcer_sum,hcer_eq_g1,Multiset.sum_cons] at hs
                 have : c_er.card * g1=(c_er.card - 1) * g1+g1:=by
                   have h1 : 1≤ c_er.card:=Multiset.card_pos.mpr hcer_ne
                   conv_lhs => rw [(by omega : c_er.card=(c_er.card - 1)+1)]
                   rw [Nat.add_mul,one_mul]
                 omega
               have hg1_ndvd_x : ¬ g1 ∣ x:=by
                 intro hdx
                 have hdb1 : g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x : g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2 : g1 ∣ b2:=by
                   have : b2=(b2 - x)+x:=by omega
                   rw [this];exact Nat.dvd_add hdb2x hdx
                 have hall : ∀ z ∈ ({b1,b2} : Multiset ℕ)+c',g1 ∣ z:=by
                   intro z hz;rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl
                     · exact hdb1
                     · exact hdb2
                   · by_cases hzx : z=x
                     · rwa [hzx]
                     · exact hg1_dvd_cer z ((mem_erase_of_ne hzx).mpr h)
                 have h1:=Multiset.dvd_gcd.mpr hall;rw [hgcd'] at h1
                 have hg1_1 : g1=1:=by have:=Nat.le_of_dvd (by decide) h1;omega
                 rw [hg1_1,one_mul] at hgd1_gt;omega
               have hx_lt_b1 : x < b1:=by
                 rcases exists_mem_of_ne_zero hcer_ne with ⟨z0,hz0⟩;have hz0_eq : z0=g1:=hall_g1 z0 hz0;have hz0_in : z0 ∈ c':=Multiset.mem_of_mem_erase hz0;have hle1 : x≤ g1:=hz0_eq ▸ hx_le z0 hz0_in;have hne1 : x≠ g1:=fun h => hg1_ndvd_x (h ▸ dvd_refl g1);have hle2 : g1≤ b1:=le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max);omega
               set g2:=(({b2,b1 - x} : Multiset ℕ)+c_er).gcd
               have hgd2 : g2 * (2+c_er.card - 1)≤ d - x:=by
                 by_contra h2
                 have h2_gt : d - x < g2 * (2+c_er.card - 1):=Nat.lt_of_not_le h2;have hg2_dvd_cer : ∀ z ∈ c_er,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
                 have hg2_ge : c_er.card * g2≤ d - x:=by
                   rw [← hcer_sum];exact _h (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum : g2 ∣ d - x:=by
                   have h1 : g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2' : g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have : d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos : 0 < g2:=_ac (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl <;> omega
                   · exact hcer_pos z h)
                 have hq1 : c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg2_ge) hg2_pos
                 have hq2 : q < c_er.card+1:=by
                   have : g2 * q < g2 * (2+c_er.card - 1):=by rw [← hq];exact h2_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hcer_eq_g2 : d - x=c_er.card * g2:=by rw [hq,(by omega : q=c_er.card),mul_comm]
                 have hg12 : g1=g2:=Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                 have hdb2 : g1 ∣ b2:=hg12 ▸ gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x : g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have : x=b2 - (b2 - x):=by omega
                 exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b2,b1 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum
                 (by change g2 * (({b2,b1 - x} : Multiset ℕ).card+c_er.card - 1)≤ d - x;simpa using hgd2)
               have hsub_s:=_ab hsub;have hpair_sw : ({b2,b1 - x} : Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_W (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_ab (_aa (d':=d) (by omega) hatt)
               have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2' : b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2' : c.card=2
           · exact _ab (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3 : 3≤ b.card:=by omega
             have hc3 : 3≤ c.card:=by omega
             rcases _ag hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _ag hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _a0 hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _a0 hb0 with ⟨yb,hyb_in,hyb_ge⟩
             have hnot_all_eq : ¬ (yc≤ xb∧yb≤ xc):=by
               rintro ⟨h1,h2⟩
               have hall : ∀ z ∈ b+c,z=xb:=by
                 intro z hz;rcases mem_add.mp hz with h | h
                 · have:=hxb_le z h;have:=hyb_ge z h;have:=hxc_le yc hyc_in;omega
                 · have:=hxc_le z h;have:=hyc_ge z h;have:=hxb_le yb hyb_in;omega
               have hgd_xb : xb ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
               rw [hgcd] at hgd_xb
               have hxb1 : xb=1:=by
                 have:=hbpos xb hxb_in;have:=Nat.le_of_dvd (by decide) hgd_xb;omega
               have hbs : b.sum=b.card:=by
                 have h1' : b=Multiset.replicate b.card 1:=Multiset.eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inl hz))⟩
                 conv_lhs => rw [h1'];simp
               have hcs : c.sum=c.card:=by
                 have h1' : c=Multiset.replicate c.card 1:=Multiset.eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inr hz))⟩
                 conv_lhs => rw [h1'];simp
               omega
             by_cases hside : xb≤ xc∧xb < yc
             · rcases _ax hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum : b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,Multiset.sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum : ((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
               have hber_card : b_er.card=b.card - 1:=Multiset.card_erase_of_mem hxb_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hy_in
               have hxb_gap : xb≤ d+2 - (b.card+c.card) :=
                 _as hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (Multiset.card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (Multiset.mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega : b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_W (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d : xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_aa (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2 : xc≤ xb∧xc < yb:=by
                 have h1 : xb≤ yb:=hxb_le yb hyb_in;have h2 : xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle' : xb≤ xc
                 · have : yc≤ xb:=by omega
                   omega
                 · omega
               rcases _ax hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum : c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,Multiset.sum_cons] at this;dsimp only [c_er];omega
               have hber_sum : ((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,b_er];omega
               have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hxc_in;have hber_card : b_er.card=b.card - 1:=Multiset.card_erase_of_mem hy_in
               have hxc_gap : xc≤ d+2 - (c.card+b.card) :=
                 _as hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (Multiset.card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (Multiset.mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega : c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_W (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d : xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_ab (_aa (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne : b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos : 0 < (b+c).gcd:=_ac hbc_ne hbc_pos
   have hd_pos : 1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1 : x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bv hg_pos hgb;have hdc:=_bv hg_pos hgc
   have hdg : g ∣ d:=by rw [← hbsum];exact ⟨(b.map (· / g)).sum,by rw [← hdb.2,mul_comm]⟩
   set b':=b.map (· / g);set c':=c.map (· / g);set d':=d / g
   have hb'sum : b'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,hbsum,Nat.div_mul_cancel hdg]
   have hc'sum : c'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
   have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
     rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
   have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
     rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
   have hg'_eq1 : (b'+c').gcd=1:=by
     apply Nat.eq_one_of_dvd_one
     have hdvd_all : ∀ x ∈ b+c,g * (b'+c').gcd ∣ x:=by
       intro x hx;have hgx : g ∣ x:=gcd_dvd hx
       have hx_in : x / g ∈ b'+c':=by
         rcases mem_add.mp hx with h | h
         · exact mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
         · exact mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
       have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
       rwa [Nat.mul_div_cancel' hgx] at h3
     have h5 : g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
     have hpos' : 0 < (b'+c').gcd:=_ac (by simp [b',c',hb0]) (fun y hy => by
       rcases mem_add.mp hy with h | h;exact hb'pos y h;exact hc'pos y h)
     have hle1 : (b'+c').gcd≤ 1:=Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b'+c').gcd≤ g * 1) hg_pos
     have heq1 : (b'+c').gcd=1:=by omega
     rw [heq1]
   have hd'_pos : 1≤ d':=Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
   have hle' : b'.card+c'.card - 1≤ d':=by
     rw [Multiset.card_map,Multiset.card_map]
     have : g * (b.card+c.card - 1)≤ g * d':=by rwa [Nat.mul_div_cancel' hdg]
     exact Nat.le_of_mul_le_mul_left this hg_pos
   have ht':=h_gcd1 (d:=d') (b:=b') (c:=c') (by simp [b',c',hn]) (by simp [b',hb0]) (by simp [c',hc0])
     hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
   have hinf:=_c4 hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _aa (Nat.div_mul_cancel hdg) hinf

private def _i (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _b6 {d d' : ℕ} (h : d=d') {b c : Multiset ℕ} {w v : ℕ}
   (ht : _i d b c w v) : _i d' b c w v:=by
 subst h;exact ht

private lemma _aA {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
   (ht : _i d b c w v) : _i d c b v w:=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d))):=by
     rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp : x⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d)))))
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp : y⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d)))))
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp : z⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d)))))
   intro i j;rcases htr i j with ⟨g,hg,hgi⟩;exact ⟨g,hsub hg,hgi⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,u,hxyz',htr',?_,?_,?_,?_,?_⟩
 · rw [_n,hfx,add_comm c.card b.card]
 · rw [_n,hfz]
 · rw [_n,hfy]
 · rw [_an,hzu]
 · rw [_an,hyu]

private lemma _bJ {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let e₁ := finSumFinEquiv (Sum.inl u₁);let e₂ := finSumFinEquiv (Sum.inr u₂);let τ := swap e₁ e₂
   Transitive (_d x₁ x₂) (_d y₁ y₂ * τ) (τ * _d z₁ z₂):=by
 intro e₁ e₂ τ;let x' : Perm (Fin (d₁ + d₂)):=_d x₁ x₂;let y' : Perm (Fin (d₁ + d₂)):=_d y₁ y₂ * τ;let z' : Perm (Fin (d₁ + d₂)) := τ * _d z₁ z₂
 have hxyz' : x' * y' * z'=1:=by
   calc x' * y' * z'=_d x₁ x₂ * _d y₁ y₂ * (τ * τ) * _d z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _bc]
     _=1:=by rw [hxyz₁,hxyz₂,_bq]
 rw [_ar hxyz'];let H:=Subgroup.closure ({x',y'} : Set (Perm (Fin (d₁ + d₂))));have hx'H : x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H : y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_d y₁ y₂).SameCycle e₁ e₂ := _l y₁ y₂ u₁ u₂
 have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
   (_I (_d y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_I (_d y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _R y₁ y₂ u₁⟩)
 have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_I (_d y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _a9 y₁ y₂ u₂⟩))
 rcases hsc_e1_y1u1 with ⟨k₁,hk₁⟩;rcases hsc_e2_y2u2 with ⟨k₂,hk₂⟩;rcases hsc_e1_e2 with ⟨km,hkm⟩

 let P₁ : Fin d₁ → Prop:=fun i => ∃ g ∈ H,g e₁ = finSumFinEquiv (Sum.inl i);have hP1_u1 : P₁ u₁ := ⟨1,H.one_mem,rfl⟩
 have hP1_all : ∀ i : Fin d₁,P₁ i:=by
   let K₁ : Subgroup (Perm (Fin d₁)):={
     carrier:={ g₁ | ∀ i,P₁ i↔P₁ (g₁ i) }
     mul_mem':=fun ha hb i => (hb i).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha i => by
       have:=(ha (a⁻¹ i)).symm;simpa using this
   }
   have hle₁ : Subgroup.closure ({x₁,y₁} : Set (Perm (Fin d₁)))≤ K₁ := by
     rw [closure_le];intro g₁ hg₁;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg₁;rcases hg₁ with hg₁ | hg₁
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgi,_R]⟩
       · rintro ⟨g,hg,hgi⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_d x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_aq,_R,_S]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi : i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1 : finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2 : finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _d y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_R]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi : i=u₁
         · subst hi;exact hP1_u1
         · have hne1 : finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2 : finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv : y'⁻¹ = τ * _d y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_aq]
           rw [hinv,Perm.mul_apply,_R,_S,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_ar hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

 let P₂ : Fin d₂ → Prop:=fun j => ∃ g ∈ H,g e₂ = finSumFinEquiv (Sum.inr j);have hP2_u2 : P₂ u₂ := ⟨1,H.one_mem,rfl⟩
 have hP2_all : ∀ j : Fin d₂,P₂ j:=by
   let K₂ : Subgroup (Perm (Fin d₂)):={
     carrier:={ g₂ | ∀ j,P₂ j↔P₂ (g₂ j) }
     mul_mem':=fun ha hb j => (hb j).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha j => by
       have:=(ha (a⁻¹ j)).symm;simpa using this
   }
   have hle₂ : Subgroup.closure ({x₂,y₂} : Set (Perm (Fin d₂)))≤ K₂ := by
     rw [closure_le];intro g₂ hg₂;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg₂;rcases hg₂ with hg₂ | hg₂
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_a9]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_d x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_aq,_a9,_S]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj : j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1 : finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2 : finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _d y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_a9]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj : j=u₂
         · subst hj;exact hP2_u2
         · have hne1 : finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2 : finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv : y'⁻¹ = τ * _d y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_aq]
           rw [hinv,Perm.mul_apply,_a9,_S,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_ar hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v : Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_S,hgbe]

private lemma _Z {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂' : Multiset ℕ}
   (ht₁ : _i d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _i d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
   ∃ x y z : Perm (Fin (d₁ + d₂)),
     fullCycleType x =
       ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
       ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1) ∧
     fullCycleType y=(w₁ + w₂)::ₘ(b₁'+b₂') ∧
     fullCycleType z=(v₁ + v₂)::ₘ(c₁'+c₂') ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht₁ with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases ht₂ with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hyu₂,hzu₂⟩;let e₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂);let e₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂);let τ := swap e₁ e₂;let x':=_d x₁ x₂;let y':=_d y₁ y₂ * τ;let z' := τ * _d z₁ z₂
 have hxyz' : x' * y' * z'=1:=by
   calc x' * y' * z'=_d x₁ x₂ * _d y₁ y₂ * (τ * τ) * _d z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _bc]
     _=1:=by rw [hxyz₁,hxyz₂,_bq]
 have htr' : Transitive x' y' z' :=
   _bJ hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx' : fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_q,hfx₁,hfx₂]
   have h1 : (w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2 : (w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy' : fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_w (_d y₁ y₂) (_l y₁ y₂ u₁ u₂);rw [_D,_O,hyu₁,hyu₂,_q,hfy₁,hfy₂] at hmerge
   have hcancel : fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_f,
             cons_add,add_cons,_f]
   exact add_right_cancel hcancel
 have hfz' : fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_ah (_d z₁ z₂) (_l z₁ z₂ u₁ u₂);rw [_D,_O,hzu₁,hzu₂,_q,hfz₁,hfz₂] at hmerge
   have hcancel : fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_f,
             cons_add,add_cons,_f]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _bi {d v : ℕ} {b_rem c_rem : Multiset ℕ}
   (hv2 : 2≤ v) (hf3 : 3≤ b_rem.card+c_rem.card+1)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum : 1+b_rem.sum=d) (hcsum : v+c_rem.sum=d)
   (hle : b_rem.card+c_rem.card+1≤ d) (h1 : 1 ∈ b_rem∨1 ∈ c_rem) :
   _i d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hbr_ne : b_rem≠ 0:=by
   intro h0;subst h0;simp at hbsum;omega
 have hd_pos : 1≤ d:=by omega
 have hgcd : (b_rem+((v - 1)::ₘc_rem)).gcd=1:=by
   apply _k;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl h1b)
   · exact mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
 have hcard_sub : b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 have hmt : _p (d - 1) b_rem ((v - 1)::ₘc_rem):=by
   apply _z (b_rem.card+((v - 1)::ₘc_rem).card) rfl hbr_ne
     (by simp) hbr_pos
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · omega
   · simp only [Multiset.sum_cons];omega
   · rw [hgcd,one_mul,hcard_sub];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _j (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z : oL z₀ u₁ = v - 1:=by rw [← _g hzu₁,hu₀]
 have hoL_x : oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _g hxu₁,hgoL,hcard_sub]
 have hlift:=_aJ hxyz₀ htr₀ u₁;rcases hlift with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq : fullCycleType (_m x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep : d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel : fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card} :=
         _y _ _ _
   exact add_right_cancel hcancel
 have hfy_eq : fullCycleType (_m y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_f]
 have hfz_eq : fullCycleType (swap u₁.succ 0 * _m z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel : fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_y _ _ _
   exact add_right_cancel hcancel
 have hdim : d - 1+1=d:=by omega
 apply _b6 hdim
 refine ⟨_m x₀ * swap (y₀ u₁).succ 0,_m y₀,swap u₁.succ 0 * _m z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq : (1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _aQ {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
   (hw2 : 2≤ w) (hv2 : 2≤ v)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum : w+b_rem.sum=d) (hcsum : v+c_rem.sum=d)
   (hle : b_rem.card+c_rem.card+1≤ d) (h1 : 1 ∈ b_rem∨1 ∈ c_rem)
   (hall1 : ∀ x ∈ b_rem,x=1) :
   _i d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 have hgcd : ((w::ₘb_rem)+(v::ₘc_rem)).gcd=1:=by
   apply _k;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
   · exact mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
 have hcard_eq : (w::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 have hmt : _p d (w::ₘb_rem) (v::ₘc_rem):=by
   apply _z ((w::ₘb_rem).card+(v::ₘc_rem).card) rfl
     (by simp) (by simp)
   · intro x hx;rcases mem_cons.mp hx with rfl | hxb
     · omega
     · exact hbr_pos x hxb
   · intro y hy;rcases mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · simp only [Multiset.sum_cons];exact hbsum
   · simp only [Multiset.sum_cons];exact hcsum
   · rw [hgcd,one_mul,hcard_eq];exact hle
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩;rcases _j (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀,hu₀⟩
 have hex : ∃ u : Fin d,z.SameCycle u₀ u∧oL y u=w:=by
   by_contra hnone
   push Not at hnone
   have hy_fix : ∀ u : Fin d,z.SameCycle u₀ u→ y u=u:=by
     intro u hsc;have hmem : oL y u ∈ w::ₘb_rem:=hfy ▸ _bb y u;rcases mem_cons.mp hmem with heq | hbr
     · exact absurd heq (hnone u hsc)
     · exact (_G y u).mp (hall1 _ hbr)

   let K : Subgroup (Perm (Fin d)):={
     carrier:={ g | ∀ u,z.SameCycle u₀ u↔z.SameCycle u₀ (g u) }
     mul_mem':=fun ha hb u => (hb u).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha u => by have:=(ha (a⁻¹ u)).symm;simpa using this
   }
   have hleK : Subgroup.closure ({y,z} : Set (Perm (Fin d)))≤ K:=by
     rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg
     · rw [hg];intro u;constructor
       · intro hsc;rw [hy_fix u hsc];exact hsc
       · intro hsc;have hyu_fix:=hy_fix (y u) hsc;have : y u=u:=y.injective hyu_fix
         rwa [this] at hsc
     · rw [hg];intro u;constructor
       · intro hsc;exact hsc.trans ⟨1,by simp⟩
       · intro hsc;exact hsc.trans ⟨-1,by simp⟩
   rcases _j (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew,hew⟩;rcases ((_o hxyz).mp htr) u₀ ew with ⟨g,hg,hge⟩;have hsc_ew : z.SameCycle u₀ ew:=hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀);have h1_ew : oL y ew=1:=(_G y ew).mpr (hy_fix ew hsc_ew);omega
 rcases hex with ⟨u,hsc,hyu⟩
 exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,by rw [← _g hsc,hu₀]⟩

private lemma _bn {d : ℕ} {b_rem c_rem : Multiset ℕ}
   (hf4 : 4≤ b_rem.card+c_rem.card+1)
   (hcr_ne : c_rem≠ 0) (h1b : 1 ∈ b_rem)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum : 2+b_rem.sum=d) (hcsum : 2+c_rem.sum=d)
   (hle : b_rem.card+c_rem.card+1≤ d) :
   _i d (2::ₘb_rem) (2::ₘc_rem) 2 2:=by
 let b_sub:=b_rem.erase 1;have hb_eq : 1::ₘb_sub=b_rem:=cons_erase h1b
 have hb_card : b_sub.card+1=b_rem.card:=by
   have:=congrArg Multiset.card hb_eq;simp only [card_cons] at this;omega
 have hb_sum : 1+b_sub.sum=b_rem.sum:=by
   have:=congrArg Multiset.sum hb_eq;simp only [Multiset.sum_cons] at this;omega
 have hgcd : ((1::ₘb_sub)+c_rem).gcd=1 :=
   _k (mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
 have hcard0 : (1::ₘb_sub).card+c_rem.card - 1=b_rem.card+c_rem.card - 1:=by
   simp only [card_cons];omega
 have hmt : _p (d - 2) (1::ₘb_sub) c_rem:=by
   apply _z ((1::ₘb_sub).card+c_rem.card) rfl
     (by simp) hcr_ne
   · intro x hx;exact hbr_pos x (hb_eq ▸ hx)
   · exact hcr_pos
   · rw [hb_eq];omega
   · omega
   · rw [hgcd,one_mul,hcard0];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,hyf₀,_⟩;rcases _j (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀,hu₀⟩;rcases hyf₀ u₀ with ⟨u₁,hyu₁,hxu₁⟩
 have hoL_y1 : oL y₀ u₁ = 1:=by rw [← _g hyu₁,hu₀]
 have hy1_fix : y₀ u₁ = u₁ := (_G y₀ u₁).mp hoL_y1
 have hoL_x1 : oL x₀ (y₀ u₁)=b_rem.card+c_rem.card - 1:=by
   rw [← _g hxu₁,hgoL,hcard0]

 have hW:=_cx hxyz₀ htr₀ u₁;rcases hW with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,_,_,_,_⟩;let x₁ := _m x₀ * swap (y₀ u₁).succ 0;let y₁ := _m y₀ * swap u₁.succ 0;let z₁ := _m z₀
 have hfx₁_eq : fullCycleType x₁ =
     (b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   change fullCycleType x₁ + {oL x₀ (y₀ u₁)}=fullCycleType x₀ + {oL x₀ (y₀ u₁)+1} at hfx₁;rw [hoL_x1,hfx₀,hcard0] at hfx₁
   have hrep : d - 2 - (b_rem.card+c_rem.card - 1)=d - (b_rem.card+c_rem.card+1):=by omega
   have hinc : b_rem.card+c_rem.card - 1+1=b_rem.card+c_rem.card:=by omega
   rw [hrep,hinc] at hfx₁
   have hcancel : fullCycleType x₁ + {b_rem.card+c_rem.card - 1} =
       ((b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card - 1}:=by
     calc fullCycleType x₁ + {b_rem.card+c_rem.card - 1}
         = ((b_rem.card+c_rem.card - 1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=hfx₁
       _=((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card - 1}:=_y _ _ _
   exact add_right_cancel hcancel
 have hfy₁_eq : fullCycleType y₁ = 2::ₘb_sub:=by
   change fullCycleType y₁ + {oL y₀ u₁}=fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁;rw [hoL_y1,hfy₀] at hfy₁
   have hcancel : fullCycleType y₁ + {1}=(2::ₘb_sub)+{1}:=by
     calc fullCycleType y₁ + {1}=(1::ₘb_sub)+{2}:=hfy₁
       _=(2::ₘb_sub)+{1}:=_y _ _ _
   exact add_right_cancel hcancel
 have hfz₁_eq : fullCycleType z₁ = 1::ₘc_rem:=by
   change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁;rw [hfz₁,hfz₀,_f]
 have hy1_apply0 : y₁ 0=u₁.succ:=by
   simp only [y₁,Perm.mul_apply,swap_apply_right,_F,hy1_fix]
 have hoL_x1_y10 : oL x₁ (y₁ 0)=b_rem.card+c_rem.card:=by
   rw [hy1_apply0]
   have hx1_eq : x₁ = _m x₀ * swap u₁.succ 0:=by simp only [x₁,hy1_fix]
   rw [hx1_eq,_a7 (_m x₀) (_s x₀ u₁),
     _A,_P]
   rw [hy1_fix] at hoL_x1;omega

 have hB:=_aJ hxyz₁ htr₁ 0;rcases hB with ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,_,_,_,_,hz2_same,hy2_pres⟩;let x₂ := _m x₁ * swap (y₁ 0).succ 0;let y₂ := _m y₁;let z₂ := swap (0 : Fin (d - 2+1)).succ 0 * _m z₁
 have hfx₂_eq : fullCycleType x₂ =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   change fullCycleType x₂ + {oL x₁ (y₁ 0)}=fullCycleType x₁ + {oL x₁ (y₁ 0)+1} at hfx₂;rw [hoL_x1_y10,hfx₁_eq] at hfx₂
   have hcancel : fullCycleType x₂ + {b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType x₂ + {b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₂
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_y _ _ _
   exact add_right_cancel hcancel
 have hfy₂_eq : fullCycleType y₂ = 2::ₘb_rem:=by
   change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂;rw [hfy₂,hfy₁_eq,← hb_eq,_f,cons_swap]
 have hfz₂_eq : fullCycleType z₂ = 2::ₘc_rem:=by
   change fullCycleType z₂ + {oL z₁ 0}=fullCycleType z₁ + {oL z₁ 0+1} at hfz₂;rw [hz1_0,hfz₁_eq] at hfz₂
   have hcancel : fullCycleType z₂ + {1}=(2::ₘc_rem)+{1}:=by
     calc fullCycleType z₂ + {1}=(1::ₘc_rem)+{2}:=hfz₂
       _=(2::ₘc_rem)+{1}:=_y _ _ _
   exact add_right_cancel hcancel
 have hoL_y2 : oL y₂ (0 : Fin (d - 2+1)).succ=2:=by
   have:=(hy2_pres 0).1;rw [this,hy1_0,hoL_y1]
 have hoL_z2 : oL z₂ (0 : Fin (d - 2+1)).succ=2:=by
   have:=(hz2_same 0 (SameCycle.refl z₁ 0)).1;rw [this,hz1_0]
 have hdim : d - 2+1+1=d:=by omega
 apply _b6 hdim;refine ⟨x₂,y₂,z₂,(0 : Fin (d - 2+1)).succ,hxyz₂,htr₂,?_,hfy₂_eq,hfz₂_eq,hoL_y2,hoL_z2⟩
 have hcard_eq : (2::ₘb_rem).card+(2::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 2+1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx₂_eq

private lemma _r :
   ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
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
   by_cases hw_one : w=1
   · subst hw_one
     exact _bi (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hv_one : v=1
   · subst hv_one
     exact _aA (_bi (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm)
   have hw2 : 2≤ w:=by omega
   have hv2 : 2≤ v:=by omega
   by_cases hall_b : ∀ x ∈ b_rem,x=1
   · exact _aQ hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
   by_cases hall_c : ∀ y ∈ c_rem,y=1
   · exact _aA (_aQ hv2 hw2 hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm hall_c)
   push Not at hall_b hall_c;rcases hall_b with ⟨x_big,hx_big_mem,hx_big_ne1⟩;rcases hall_c with ⟨y_big,hy_big_mem,hy_big_ne1⟩
   have hx_big2 : 2≤ x_big:=by have:=hbr_pos x_big hx_big_mem;omega
   have hy_big2 : 2≤ y_big:=by have:=hcr_pos y_big hy_big_mem;omega
   have hbr_ne : b_rem≠ 0:=_af hx_big_mem;have hcr_ne : c_rem≠ 0:=_af hy_big_mem

   have hf4 : 4≤ b_rem.card+c_rem.card+1:=by
     rcases h1 with h1b | h1c
     · have hne : x_big≠ 1:=by omega
       have hmem2 : x_big ∈ b_rem.erase 1:=(mem_erase_of_ne hne).mpr hx_big_mem
       have hcb : 2≤ b_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1b);simp only [card_cons] at hce;have hcp:=Multiset.card_pos.mpr (_af hmem2);omega
       have hcc : 1≤ c_rem.card:=Multiset.card_pos.mpr hcr_ne;omega
     · have hne : y_big≠ 1:=by omega
       have hmem2 : y_big ∈ c_rem.erase 1:=(mem_erase_of_ne hne).mpr hy_big_mem
       have hcc : 2≤ c_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1c);simp only [card_cons] at hce;have hcp:=Multiset.card_pos.mpr (_af hmem2);omega
       have hcb : 1≤ b_rem.card:=Multiset.card_pos.mpr hbr_ne;omega
   by_cases hs_pos : b_rem.card+c_rem.card+1 < d
   ·
     by_cases hwv5 : 5≤ w+v
     ·
       have hprev : _i (d - 1) ((w - 1)::ₘb_rem) ((v - 1)::ₘc_rem) (w - 1) (v - 1) :=
         ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
           (by omega) (by omega) (by omega) h1
       rcases hprev with ⟨x₀,y₀,z₀,u₀,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu₀,hzu₀⟩;have hA:=_bu hxyz₀ htr₀ u₀;rcases hA with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,hy1_same,_,hz1_same⟩
       have hcard0 : ((w - 1)::ₘb_rem).card+((v - 1)::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hcard1 : (w::ₘb_rem).card+(v::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hfx_eq : fullCycleType (swap u₀.succ 0 * _m x₀ * swap u₀.succ 0) =
           (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
         rw [hfx₁,hfx₀,hcard0]
         have hrep : d - (b_rem.card+c_rem.card+1)=(d - 1 - (b_rem.card+c_rem.card+1))+1:=by omega
         rw [hrep,replicate_add,Multiset.replicate_one,cons_add]
       have hfy_eq : fullCycleType (swap u₀.succ 0 * _m y₀)=w::ₘb_rem:=by
         rw [hyu₀,hfy₀,show w - 1+1=w by omega] at hfy₁
         have hcancel : fullCycleType (swap u₀.succ 0 * _m y₀)+{w - 1}=(w::ₘb_rem)+{w - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _m y₀)+{w - 1}
               = ((w - 1)::ₘb_rem)+{w}:=hfy₁
             _=(w::ₘb_rem)+{w - 1}:=_y _ _ _
         exact add_right_cancel hcancel
       have hfz_eq : fullCycleType (_m z₀ * swap u₀.succ 0)=v::ₘc_rem:=by
         rw [hzu₀,hfz₀,show v - 1+1=v by omega] at hfz₁
         have hcancel : fullCycleType (_m z₀ * swap u₀.succ 0)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
           calc fullCycleType (_m z₀ * swap u₀.succ 0)+{v - 1}
               = ((v - 1)::ₘc_rem)+{v}:=hfz₁
             _=(v::ₘc_rem)+{v - 1}:=_y _ _ _
         exact add_right_cancel hcancel
       have hdim : d - 1+1=d:=by omega
       apply _b6 hdim
       refine ⟨swap u₀.succ 0 * _m x₀ * swap u₀.succ 0,swap u₀.succ 0 * _m y₀,
         _m z₀ * swap u₀.succ 0,u₀.succ,hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · rw [hcard1,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
         exact hfx_eq
       · have:=(hy1_same u₀ (SameCycle.refl y₀ u₀)).1;rw [this,hyu₀];omega
       · have:=(hz1_same u₀ (SameCycle.refl z₀ u₀)).1;rw [this,hzu₀];omega
     ·
       have hw_eq2 : w=2:=by omega
       have hv_eq2 : v=2:=by omega
       subst hw_eq2;subst hv_eq2;rcases h1 with h1b | h1c
       · exact _bn hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
       · exact _aA (_bn (by omega) hbr_ne h1c hcr_pos hbr_pos
           hcsum hbsum (by omega))
   ·
     have hdf : d=b_rem.card+c_rem.card+1:=by omega

     have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
         2≤ w'→ 2≤ v'→ 4≤ br.card+cr.card+1 →
         d=br.card+cr.card+1 →
         (∀ x ∈ br,0 < x)→ (∀ y ∈ cr,0 < y) →
         w'+br.sum=d→ v'+cr.sum=d →
         1 ∈ br→ (∃ y ∈ cr,2≤ y) →
         _i d (w'::ₘbr) (v'::ₘcr) w' v':=by
       intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb,hyb_mem,hyb2⟩;let br_sub:=br.erase 1;let cr_sub:=(yb - 1)::ₘ(cr.erase yb);have hbr_eq : 1::ₘbr_sub=br:=cons_erase h1br;have hcr_eq : yb::ₘ(cr.erase yb)=cr:=cons_erase hyb_mem
       have hbr_card : br_sub.card+1=br.card:=by
         have:=congrArg Multiset.card hbr_eq;simp only [card_cons] at this;omega
       have hcr_card : cr_sub.card=cr.card:=by
         have:=congrArg Multiset.card hcr_eq;simp only [cr_sub,card_cons] at this ⊢;omega
       have hbr_sum : 1+br_sub.sum=br.sum:=by
         have:=congrArg Multiset.sum hbr_eq;simp only [Multiset.sum_cons] at this;omega
       have hcr_sum : cr_sub.sum+1=cr.sum:=by
         have:=congrArg Multiset.sum hcr_eq;simp only [cr_sub,Multiset.sum_cons] at this ⊢;omega

       have h1_sub : 1 ∈ br_sub∨1 ∈ cr_sub:=by
         by_contra hno1
         push Not at hno1
         have hge2_sum : ∀ {s : Multiset ℕ},(∀ x ∈ s,2≤ x)→ 2 * s.card≤ s.sum:=by
           intro s hs
           induction s using Multiset.induction_on with
           | empty => simp
           | cons a t iht =>
             simp only [card_cons,Multiset.sum_cons];have ha:=hs a (Multiset.mem_cons_self _ _);have ht:=iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx));omega
         have hsb2 : 2 * br_sub.card≤ br_sub.sum:=hge2_sum (fun x hx => by
           have hxp:=hbr' x (Multiset.mem_of_mem_erase hx);have hx1 : x≠ 1:=fun h => hno1.1 (h ▸ hx)
           omega)
         have hsc2 : 2 * cr_sub.card≤ cr_sub.sum:=hge2_sum (fun y hy => by
           have hyp : 0 < y:=by
             rcases mem_cons.mp hy with rfl | hy2
             · omega
             · exact hcr' y (Multiset.mem_of_mem_erase hy2)
           have hy1 : y≠ 1:=fun h => hno1.2 (h ▸ hy)
           omega)
         omega
       have hprev : _i (d - 1) (w'::ₘbr_sub) (v'::ₘcr_sub) w' v':=by
         apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
         · intro x hx;exact hbr' x (Multiset.mem_of_mem_erase hx)
         · intro y hy;rcases mem_cons.mp hy with rfl | hy2
           · omega
           · exact hcr' y (Multiset.mem_of_mem_erase hy2)
         · omega
         · omega
         · omega
         · exact h1_sub
       rcases hprev with ⟨x₀,y₀,z₀,u_edge,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu,hzu⟩
       have hcard0 : (w'::ₘbr_sub).card+(v'::ₘcr_sub).card - 1=d - 1:=by
         simp only [card_cons];omega
       have hfx0_sing : fullCycleType x₀ = {d - 1}:=by
         rw [hfx₀,hcard0,Nat.sub_self,replicate_zero];rfl
       have hfz0_form : fullCycleType z₀ = oL z₀ u_edge::ₘ(yb - 1)::ₘ(cr.erase yb):=by
         rw [hzu,hfz₀]
       rcases _aO z₀ u_edge hfz0_form with ⟨u₀,hnot_sc,hu₀⟩;have hoL_x0 : oL x₀ (y₀ u₀)=d - 1:=_aT hfx0_sing (y₀ u₀);have hB:=_aJ hxyz₀ htr₀ u₀;rcases hB with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,_,_,hz1_other,_,hy1_pres⟩
       have hfx_eq : fullCycleType (_m x₀ * swap (y₀ u₀).succ 0)={d}:=by
         rw [hoL_x0,hfx0_sing] at hfx₁
         have hinc : d - 1+1=d:=by omega
         have hcancel : fullCycleType (_m x₀ * swap (y₀ u₀).succ 0)+{d - 1}={d}+{d - 1}:=by
           calc fullCycleType (_m x₀ * swap (y₀ u₀).succ 0)+{d - 1}
               = {d - 1}+{d - 1+1}:=hfx₁
             _={d}+{d - 1}:=by rw [hinc,add_comm]
         exact add_right_cancel hcancel
       have hfy_eq : fullCycleType (_m y₀)=w'::ₘbr:=by
         rw [hfy₁,hfy₀,← hbr_eq,_f,cons_swap]
       have hfz_eq : fullCycleType (swap u₀.succ 0 * _m z₀)=v'::ₘcr:=by
         rw [hu₀,hfz₀,show yb - 1+1=yb by omega] at hfz₁
         have hcancel : fullCycleType (swap u₀.succ 0 * _m z₀)+{yb - 1} =
             (v'::ₘcr)+{yb - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _m z₀)+{yb - 1}
               = (v'::ₘ(yb - 1)::ₘcr.erase yb)+{yb}:=hfz₁
             _=v'::ₘ(((yb - 1)::ₘcr.erase yb)+{yb}):=by rw [cons_add]
             _=v'::ₘ((yb::ₘcr.erase yb)+{yb - 1}):=by rw [_y]
             _=(v'::ₘcr)+{yb - 1}:=by rw [hcr_eq,cons_add]
         exact add_right_cancel hcancel
       have hdim : d - 1+1=d:=by omega
       apply _b6 hdim
       refine ⟨_m x₀ * swap (y₀ u₀).succ 0,_m y₀,swap u₀.succ 0 * _m z₀,u_edge.succ,
         hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · have hcard1 : (w'::ₘbr).card+(v'::ₘcr).card - 1=d:=by
           simp only [card_cons];omega
         rw [hcard1,show d - 1+1 - d=0 by omega,replicate_zero];exact hfx_eq
       · rw [(hy1_pres u_edge).1,hyu]
       · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1,hzu]
     rcases h1 with h1b | h1c
     · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big,hy_big_mem,hy_big2⟩
     · exact _aA (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
         hcsum hbsum h1c ⟨x_big,hx_big_mem,hx_big2⟩)

private lemma _bP {d v : ℕ} {b_rem c_rem : Multiset ℕ}
   (hv2 : 2≤ v) (hd1 : 1≤ d) (hle : b_rem.card+c_rem.card+1≤ d)
   (hmt : _p (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _i d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub : b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _j (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z : oL z₀ u₁ = v - 1:=by rw [← _g hzu₁,hu₀]
 have hoL_x : oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _g hxu₁,hgoL,hcard_sub]
 rcases _aJ hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq : fullCycleType (_m x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep : d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel : fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_m x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_y _ _ _
   exact add_right_cancel hcancel
 have hfy_eq : fullCycleType (_m y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_f]
 have hfz_eq : fullCycleType (swap u₁.succ 0 * _m z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel : fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _m z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_y _ _ _
   exact add_right_cancel hcancel
 have hdim : d - 1+1=d:=by omega
 apply _b6 hdim
 refine ⟨_m x₀ * swap (y₀ u₁).succ 0,_m y₀,swap u₁.succ 0 * _m z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq : (1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _ba {d w : ℕ} {b_rem c_rem : Multiset ℕ}
   (hw2 : 2≤ w) (hd1 : 1≤ d) (hle : b_rem.card+c_rem.card+1≤ d)
   (hmt : _p (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _i d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _aA (_bP hw2 hd1 (by omega) (_ab hmt))

private def _M {d : ℕ} : List (List (Fin d))→ Perm (Fin d)
 | [] => 1
 | l :: ls => l.formPerm * _M ls

private lemma _bI {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
   (hne : _M L x≠ x) : ∃ l ∈ L,x ∈ l:=by
 induction L with
 | nil => simp [_M] at hne
 | cons l ls ih =>
   by_cases hls : _M ls x=x
   · refine ⟨l,by simp,?_⟩
     by_contra hnot
     have hl : l.formPerm x≠ x:=by
       simpa [_M,Perm.mul_apply,hls] using hne
     exact hl (List.formPerm_apply_of_notMem hnot)
   · rcases ih hls with ⟨l',hl',hxl'⟩;exact ⟨l',List.mem_cons_of_mem _ hl',hxl'⟩

private lemma _by {d : ℕ} (L : List (List (Fin d)))
   (hnodup : ∀ l ∈ L,l.Nodup) (hlen : ∀ l ∈ L,2≤ l.length)
   (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1,x ∉ l2)) :
   (_M L).cycleType=(L.map List.length : Multiset ℕ):=by
 induction L with
 | nil => simp [_M]
 | cons l ls ih =>
   rw [List.pairwise_cons] at hdisj
   have hl_nd : l.Nodup:=hnodup l (by simp)
   have hl_len : 2≤ l.length:=hlen l (by simp)
   have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (_M ls):=by
     intro x
     by_cases hx : x ∈ l
     · right;by_contra hne;rcases _bI ls x hne with ⟨l',hl',hxl'⟩;exact hdisj.1 l' hl' x hx hxl'
     · left;exact List.formPerm_apply_of_notMem hx
   have hcyc : l.formPerm.cycleType={l.length}:=by
     have hc:=(List.isCycle_formPerm hl_nd hl_len).cycleType
     have hcard : l.formPerm.support.card=l.length:=by
       rw [List.support_formPerm_of_nodup l hl_nd
         (by intro x hx;have:=congrArg List.length hx;simp at this;omega)]
       exact List.toFinset_card_of_nodup hl_nd
     rw [hc,hcard]
   have hih:=ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
     (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
   simp only [_M,hdisj_perm.cycleType_mul,hcyc,hih,List.map_cons,
     singleton_add]
   rfl

private def _ai {d : ℕ} (y z : Perm (Fin d)) : List Bool→ Perm (Fin d)
 | [] => 1
 | false :: ps => y * _ai y z ps
 | true :: ps => z * _ai y z ps

private def _bs {d : ℕ} (y z : Perm (Fin d)) : List Bool→ Fin d→ Fin d
 | [],v => v
 | false :: ps,v => y (_bs y z ps v)
 | true :: ps,v => z (_bs y z ps v)

private lemma _aV {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) (v : Fin d) :
   _ai y z ps v=_bs y z ps v:=by
 induction ps with
 | nil => rfl
 | cons b ps ih => cases b <;> simp [_ai,_bs,ih]

private lemma _bU {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) :
   _ai y z ps ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))):=by
 induction ps with
 | nil => exact Subgroup.one_mem _
 | cons b ps ih =>
   cases b
   · exact Subgroup.mul_mem _ (subset_closure (by simp)) ih
   · exact Subgroup.mul_mem _ (subset_closure (by simp)) ih

private def _b7 {d : ℕ} (fy fz : Fin d→ Fin d) : List Bool→ Fin d→ Fin d
 | [],v => v
 | false :: ps,v => fy (_b7 fy fz ps v)
 | true :: ps,v => fz (_b7 fy fz ps v)

private lemma _aR {d : ℕ} (y z : Perm (Fin d)) (fy fz : Fin d→ Fin d)
   (hy : ∀ v,y v=fy v) (hz : ∀ v,z v=fz v) (ps : List Bool) (v : Fin d) :
   _bs y z ps v=_b7 fy fz ps v:=by
 induction ps with
 | nil => rfl
 | cons b ps ih => cases b <;> simp [_bs,_b7,hy,hz,ih]

private lemma _B {d : ℕ} (p : Perm (Fin d))
   (L : List (List (Fin d))) (hp : p=_M L)
   (hnodup : ∀ l ∈ L,l.Nodup) (hlen : ∀ l ∈ L,2≤ l.length)
   (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1,x ∉ l2)) :
   fullCycleType p=(L.map List.length : Multiset ℕ) +
     Multiset.replicate (d - (L.map List.length).sum) 1:=by
 subst hp;simp only [fullCycleType,_by L hnodup hlen hdisj,sum_coe]

private def _br (d q p s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=q::ₘp::ₘMultiset.replicate s 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=1∧oL x (y u)=p

private def _c2 (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u₁ u₂ : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u₁ = 1∧oL y u₂ = 1∧u₁ ≠ u₂ ∧
   oL x (y u₁)=p∧oL x (y u₂)=q ∧ ¬ x.SameCycle (y u₁) (y u₂)

private lemma _br.toRealizable {d q p s : ℕ} {b c : Multiset ℕ}
   (h : _br d q p s b c) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩;exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩

private lemma _bA {d₁ d₂ p₁ q₁ s₁ w₂ k₂ : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hk₂ : b₂_rem.card+1+c₂.card - 1=k₂)
   (h1 : _c2 d₁ p₁ q₁ s₁ (1::ₘ1::ₘb₁_rem) c₁)
   (h2 : _p d₂ (w₂ ::ₘ b₂_rem) c₂) :
   _br (d₁ + d₂) (q₁ + k₂) p₁ (s₁ + (d₂ - k₂))
     (1::ₘ(w₂ + 1)::ₘ(b₁_rem+b₂_rem)) (c₁ + c₂):=by
 rcases h1 with ⟨x₁,y₁,z₁,u₁,u₂,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,
   hyu₁,hyu₂,hne_u,hxu₁,hxu₂,hnx_u⟩
 rcases h2 with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hk2_eq : (w₂ ::ₘ b₂_rem).card+c₂.card - 1=k₂ := by simpa using hk₂
 rw [hk2_eq] at hgoL₂ hfx₂;have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂];exact Multiset.mem_cons_self _ _
 rcases _j hw2_mem with ⟨v₂0,hv₂0⟩;rcases hyf₂ v₂0 with ⟨v₂,hyv₂_sc,hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w₂ := by rw [← _g hyv₂_sc,hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂)=k₂ := by rw [← _g hxv₂_sc,hgoL₂]
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₂);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr v₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y₁ u₂));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (y₂ v₂));let x':=_d x₁ x₂ * swap j₁ j₂;let y':=_d y₁ y₂ * swap i₁ i₂;let z':=_d z₁ z₂;have hxyz' : x' * y' * z'=1:=_aj hxyz₁ hxyz₂ u₂ v₂;have htr' : Transitive x' y' z':=_a8 hxyz₁ hxyz₂ htr₁ htr₂ u₂ v₂;have hnot_y : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₂ v₂;have hnot_x : ¬ (_d x₁ x₂).SameCycle j₁ j₂ := _l x₁ x₂ (y₁ u₂) (y₂ v₂)
 have hfy' : fullCycleType y'=1::ₘ(w₂ + 1)::ₘ(b₁_rem+b₂_rem):=by
   have h:=_w (_d y₁ y₂) hnot_y;rw [_q,_D,_O,hfy₁,hfy₂,hyu₂,hyv₂] at h
   have h2 : fullCycleType y'+({1}+{w₂}) =
       (1::ₘ(w₂ + 1)::ₘ(b₁_rem+b₂_rem))+({1}+{w₂}):=by
     calc fullCycleType y'+({1}+{w₂})
         = fullCycleType y'+{1,w₂}:=by rfl
       _=(1::ₘ1::ₘb₁_rem)+(w₂ ::ₘ b₂_rem)+{1+w₂}:=h
       _=(1::ₘ(w₂ + 1)::ₘ(b₁_rem+b₂_rem))+({1}+{w₂}):=by
         rw [show 1+w₂ = w₂ + 1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z'=c₁ + c₂ := by
   rw [show z'=_d z₁ z₂ from rfl,_q,hfz₁,hfz₂]
 have hfx' : fullCycleType x'=(q₁ + k₂)::ₘp₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1:=by
   have h:=_w (_d x₁ x₂) hnot_x;rw [_q,_D,_O,hfx₁,hfx₂,hxu₂,hxv₂] at h
   have h2 : fullCycleType x'+({q₁}+{k₂}) =
       ((q₁ + k₂)::ₘp₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1)+({q₁}+{k₂}):=by
     calc fullCycleType x'+({q₁}+{k₂})
         = fullCycleType x'+{q₁,k₂}:=by rfl
       _=(p₁ ::ₘ q₁ ::ₘ Multiset.replicate s₁ 1) +
           (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1)+{q₁ + k₂}:=h
       _=((q₁ + k₂)::ₘp₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1)+({q₁}+{k₂}):=by
         rw [replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 let u' : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁);have hyu₁_fix : y₁ u₁ = u₁ := (_G y₁ u₁).mp hyu₁;have hyu₂_fix : y₁ u₂ = u₂ := (_G y₁ u₂).mp hyu₂
 have hny1 : ¬ (_d y₁ y₂).SameCycle i₁ u':=by
   rw [_a4];intro hsc;obtain ⟨n,hn⟩:=hsc.exists_nat_pow_eq
   have hfix : ∀ m : ℕ,(y₁ ^ m) u₂ = u₂ := by
     intro m;induction m with
     | zero => simp
     | succ m ih => rw [pow_succ',Perm.mul_apply,ih,hyu₂_fix]
   rw [hfix n] at hn;exact hne_u hn.symm
 have hny2 : ¬ (_d y₁ y₂).SameCycle i₂ u':=fun h =>
   _l y₁ y₂ u₁ v₂ h.symm
 have hyu' : oL y' u'=1:=by
   rw [_a2 (_d y₁ y₂) hny1 hny2,_D,hyu₁]
 have hy'_u' : y' u'=finSumFinEquiv (Sum.inl (y₁ u₁)):=by
   have hne1 : u'≠ i₁ := fun h => hny1 (h ▸ SameCycle.refl _ _);have hne2 : u'≠ i₂ := fun h => hny2 (h ▸ SameCycle.refl _ _);change _d y₁ y₂ (swap i₁ i₂ u')=finSumFinEquiv (Sum.inl (y₁ u₁));rw [swap_apply_of_ne_of_ne hne1 hne2,_R]
 have hnx1 : ¬ (_d x₁ x₂).SameCycle j₁ (y' u'):=by
   rw [hy'_u',_a4];exact fun h => hnx_u h.symm
 have hnx2 : ¬ (_d x₁ x₂).SameCycle j₂ (y' u'):=by
   rw [hy'_u'];exact fun h => _l x₁ x₂ (y₁ u₁) (y₂ v₂) h.symm
 have hxu' : oL x' (y' u')=p₁ := by
   rw [_a2 (_d x₁ x₂) hnx1 hnx2,hy'_u',_D,hxu₁]
 exact ⟨x',y',z',u',hxyz',htr',hfx',hfy',hfz',hyu',hxu'⟩

private lemma _bt {d₁ d₂ q₁ p₁ s₁ w₂ k₂ : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hk₂ : b₂_rem.card+1+c₂.card - 1=k₂)
   (h1 : _br d₁ q₁ p₁ s₁ (1::ₘb₁_rem) c₁)
   (h2 : _p d₂ (w₂ ::ₘ b₂_rem) c₂) :
   ∃ x y z : Perm (Fin (d₁ + d₂)),
     fullCycleType x=q₁ ::ₘ (p₁ + k₂)::ₘMultiset.replicate (s₁ + (d₂ - k₂)) 1 ∧
     fullCycleType y=(w₂ + 1)::ₘ(b₁_rem+b₂_rem) ∧
     fullCycleType z=c₁ + c₂ ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hxu₁⟩;rcases h2 with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hk2_eq : (w₂ ::ₘ b₂_rem).card+c₂.card - 1=k₂ := by simpa using hk₂
 rw [hk2_eq] at hgoL₂ hfx₂;have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂];exact Multiset.mem_cons_self _ _
 rcases _j hw2_mem with ⟨v₂0,hv₂0⟩;rcases hyf₂ v₂0 with ⟨v₂,hyv₂_sc,hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w₂ := by rw [← _g hyv₂_sc,hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂)=k₂ := by rw [← _g hxv₂_sc,hgoL₂]
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr v₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (y₂ v₂));let x':=_d x₁ x₂ * swap j₁ j₂;let y':=_d y₁ y₂ * swap i₁ i₂;let z':=_d z₁ z₂;have hxyz' : x' * y' * z'=1:=_aj hxyz₁ hxyz₂ u₁ v₂;have htr' : Transitive x' y' z':=_a8 hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂;have hnot_y : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ v₂;have hnot_x : ¬ (_d x₁ x₂).SameCycle j₁ j₂ := _l x₁ x₂ (y₁ u₁) (y₂ v₂)
 have hfy' : fullCycleType y'=(w₂ + 1)::ₘ(b₁_rem+b₂_rem):=by
   have h:=_w (_d y₁ y₂) hnot_y;rw [_q,_D,_O,hfy₁,hfy₂,hyu₁,hyv₂] at h
   have h2 : fullCycleType y'+({1}+{w₂}) =
       ((w₂ + 1)::ₘ(b₁_rem+b₂_rem))+({1}+{w₂}):=by
     calc fullCycleType y'+({1}+{w₂})
         = fullCycleType y'+{1,w₂}:=by rfl
       _=(1::ₘb₁_rem)+(w₂ ::ₘ b₂_rem)+{1+w₂}:=h
       _=((w₂ + 1)::ₘ(b₁_rem+b₂_rem))+({1}+{w₂}):=by
         rw [show 1+w₂ = w₂ + 1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z'=c₁ + c₂ := by
   rw [show z'=_d z₁ z₂ from rfl,_q,hfz₁,hfz₂]
 have hfx' : fullCycleType x'=q₁ ::ₘ (p₁ + k₂)::ₘMultiset.replicate (s₁ + (d₂ - k₂)) 1:=by
   have h:=_w (_d x₁ x₂) hnot_x;rw [_q,_D,_O,hfx₁,hfx₂,hxu₁,hxv₂] at h
   have h2 : fullCycleType x'+({p₁}+{k₂}) =
       (q₁ ::ₘ (p₁ + k₂)::ₘMultiset.replicate (s₁ + (d₂ - k₂)) 1)+({p₁}+{k₂}):=by
     calc fullCycleType x'+({p₁}+{k₂})
         = fullCycleType x'+{p₁,k₂}:=by rfl
       _=(q₁ ::ₘ p₁ ::ₘ Multiset.replicate s₁ 1) +
           (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1)+{p₁ + k₂}:=h
       _=(q₁ ::ₘ (p₁ + k₂)::ₘMultiset.replicate (s₁ + (d₂ - k₂)) 1)+({p₁}+{k₂}):=by
         rw [replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _b9 {d : ℕ} (x : Perm (Fin d)) (fx : Fin d→ Fin d)
   (hfx_val : ∀ v : Fin d,x v=fx v)
   (u : Fin d) (r : ℕ) (hr : 0 < r)
   (hcyc : (fx^[r]) u=u)
   (hmin : ∀ k : Fin r,0 < k.val→ (fx^[k.val]) u≠ u) :
   oL x u=r∧_N x u=Finset.univ.image (fun k : Fin r => (x^[k.val]) u):=by
 have hfx_iter : ∀ n v,(x^[n]) v=(fx^[n]) v:=by
   intro n;induction n with
   | zero => intro _;rfl
   | succ n ih => intro v;rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];exact hfx_val _
 have hcyc' : (x^[r]) u=u:=by rw [hfx_iter];exact hcyc
 have hmin' : ∀ k : Fin r,0 < k.val→ (x^[k.val]) u≠ u:=fun k hk => by rw [hfx_iter];exact hmin k hk
 have hinj : Function.Injective (fun k : Fin r => (x^[k.val]) u):=by
   intro a b hab
   by_contra hne
   rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
   · have h1 : (x^[b.val - a.val]) ((x^[a.val]) u)=(x^[a.val]) u:=by
       rw [← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_lt hlt)];exact hab.symm
     have h2 : (x^[a.val]) ((x^[b.val - a.val]) u)=(x^[a.val]) u:=by
       rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply];exact h1
     exact hmin' ⟨b.val - a.val,by omega⟩ (show 0 < b.val - a.val by omega)
       ((x.bijective.iterate a.val).1 h2)
   · have h1 : (x^[a.val - b.val]) ((x^[b.val]) u)=(x^[b.val]) u:=by
       rw [← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_lt hlt)];exact hab
     have h2 : (x^[b.val]) ((x^[a.val - b.val]) u)=(x^[b.val]) u:=by
       rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply];exact h1
     exact hmin' ⟨a.val - b.val,by omega⟩ (show 0 < a.val - b.val by omega)
       ((x.bijective.iterate b.val).1 h2)
 have horb : _N x u=Finset.univ.image (fun k : Fin r => (x^[k.val]) u):=by
   ext v;simp only [_t,mem_image,mem_univ,true_and]
   constructor
   · intro hv;obtain ⟨n,rfl⟩:=hv.exists_nat_pow_eq;refine ⟨⟨n % r,Nat.mod_lt n hr⟩,?_⟩
     have hper : ∀ m : ℕ,(x ^ (r * m)) u=u:=by
       have hrpow : (x ^ r) u=u:=by rw [Equiv.Perm.coe_pow];exact hcyc'
       intro m;induction m with
       | zero => simp
       | succ k ih => rw [Nat.mul_succ,pow_add,Perm.mul_apply,hrpow,ih]
     have hdiv : n=n % r+r * (n / r):=(Nat.mod_add_div n r).symm
     conv_rhs => rw [hdiv,pow_add,Perm.mul_apply,hper]
     rw [Equiv.Perm.coe_pow]
   · rintro ⟨k,rfl⟩
     exact ⟨(k.val : ℤ),by rw [zpow_natCast,Equiv.Perm.coe_pow]⟩
 exact ⟨by rw [oL,horb,Finset.card_image_of_injective _ hinj,card_univ,Fintype.card_fin],horb⟩

private lemma _cr {d : ℕ} (hd : 0 < d) (x y z : Perm (Fin d))
   (fy fz fx : Fin d→ Fin d) (paths : Fin d→ List Bool)
   (hfy_val : ∀ v : Fin d,y v=fy v)
   (hfz_val : ∀ v : Fin d,z v=fz v)
   (hfx_val : ∀ v : Fin d,x v=fx v)
   (hx_eq : ∀ v : Fin d,fy (fz (fx v))=v)
   (hpaths : ∀ v : Fin d,_b7 fy fz (paths v) ⟨0,hd⟩=v) :
   x * y * z=1∧Transitive x y z:=by
 have hmul_yzx : (y * z) * x=1:=Equiv.ext fun v => by
   change y (z (x v))=v;rw [hfx_val,hfz_val,hfy_val];exact hx_eq v
 have hxyz : x * y * z=1:=by
   have hx_inv : x=(y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx;rw [hx_inv,mul_assoc,inv_mul_cancel]
 refine ⟨hxyz,?_⟩;rw [_o hxyz];let u₀ : Fin d:=⟨0,hd⟩;intro i j
 have hgi : _ai y z (paths i) u₀ = i:=by
   rw [_aV,_aR y z fy fz hfy_val hfz_val];exact hpaths i
 have hgj : _ai y z (paths j) u₀ = j:=by
   rw [_aV,_aR y z fy fz hfy_val hfz_val];exact hpaths j
 refine ⟨_ai y z (paths j) * (_ai y z (paths i))⁻¹,
   Subgroup.mul_mem _ (_bU y z (paths j))
     (Subgroup.inv_mem _ (_bU y z (paths i))),?_⟩
 change _ai y z (paths j) ((_ai y z (paths i))⁻¹ i)=j
 have hinv : (_ai y z (paths i))⁻¹ i=u₀ :=
   ((_ai y z (paths i)).symm_apply_eq).mpr hgi.symm
 rw [hinv,hgj]

private def _bQ (v : ℕ) : Prop :=
 ∃ (x y z : Perm (Fin (4 * v))) (u₁ u₂ e₁ e₂ e₃ e₄ : Fin (4 * v)),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(2 * v - 1)::ₘ(2 * v - 1)::ₘMultiset.replicate 2 1 ∧
   fullCycleType y=3::ₘ3::ₘ3::ₘMultiset.replicate (4 * v - 9) 1 ∧
   fullCycleType z=Multiset.replicate 4 v ∧
   oL y u₁ = 1∧oL y u₂ = 1∧u₁ ≠ u₂ ∧
   oL x (y u₁)=2 * v - 1∧oL x (y u₂)=2 * v - 1 ∧ ¬ x.SameCycle (y u₁) (y u₂) ∧
   x.SameCycle (y u₁) (y e₁)∧x.SameCycle (y u₁) (y e₂) ∧
   x.SameCycle (y u₂) (y e₃)∧x.SameCycle (y u₂) (y e₄) ∧
   ¬ z.SameCycle e₁ e₂ ∧ ¬ z.SameCycle e₁ e₃ ∧ ¬ z.SameCycle e₁ e₄ ∧
   ¬ z.SameCycle e₂ e₃ ∧ ¬ z.SameCycle e₂ e₄ ∧ ¬ z.SameCycle e₃ e₄

private lemma _aI {m : ℕ} {x y z : Perm (Fin m)} (_hxyz : x * y * z=1)
   (_htr : Transitive x y z) (u : Fin m) :
   let x':=_m x * swap (y u).succ (0 : Fin (m+1))
   (∀ a b : Fin m,x'.SameCycle a.succ b.succ↔x.SameCycle a b) ∧
   (∀ e : Fin m,x.SameCycle (y u) e→ oL x' e.succ=oL x e+1) ∧
   (∀ e : Fin m,¬ x.SameCycle (y u) e→ oL x' e.succ=oL x e):=by
 intro x';have hdisj : ¬ (_m x).SameCycle (y u).succ (0 : Fin (m+1)):=_s x (y u);refine ⟨fun a b => _u x (y u) a b,?_,?_⟩
 · intro e he
   have hsc : x'.SameCycle (y u).succ e.succ :=
     (_u x (y u) (y u) e).mpr he
   rw [← _g hsc,_a7 (_m x) hdisj,_A,_P,
     _g he]
 · intro e hne
   have h1 : ¬ (_m x).SameCycle (y u).succ e.succ:=by
     rwa [_aP]
   have h2 : ¬ (_m x).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _s x e h.symm
   rw [_a2 (_m x) h1 h2,_A]

private lemma _ch {v : ℕ} (hv3 : 3≤ v) (hb : _bQ v) : _bQ (v+1):=by
 rcases hb with ⟨x,y,z,u₁,u₂,e₁,e₂,e₃,e₄,
   hxyz,htr,hfx,hfy,hfz,hy1,hy2,hu12,hx1,hx2,hnx12,
   hxe1,hxe2,hxe3,hxe4,hz12,hz13,hz14,hz23,hz24,hz34⟩
 have hze : ∀ e : Fin (4 * v),oL z e=v:=fun e => by
   have hm:=_bb z e;rw [hfz] at hm;exact (Multiset.mem_replicate.mp hm).2
 have hL1:=_aJ hxyz htr e₁;have hX1:=_aI hxyz htr e₁;let x₁ := _m x * swap (y e₁).succ 0;let y₁ := _m y;let z₁ := swap e₁.succ 0 * _m z
 have hfx1 : fullCycleType x₁ = (2 * v)::ₘ(2 * v - 1)::ₘMultiset.replicate 2 1:=by
   have h1:=hL1.2.2.1;rw [← _g hxe1,hx1,hfx] at h1
   have h2 : (2 * v - 1)::ₘ(2 * v - 1)::ₘMultiset.replicate 2 1+{2 * v - 1+1} =
       ((2 * v)::ₘ(2 * v - 1)::ₘMultiset.replicate 2 1)+{2 * v - 1}:=by
     rw [_f,_f,show 2 * v - 1+1=2 * v by omega]
     rw [cons_swap]
   rw [h2] at h1;exact add_right_cancel h1
 have hfz1 : fullCycleType z₁ = (v+1)::ₘMultiset.replicate 3 v:=by
   have h1:=hL1.2.2.2.2.1;rw [hze e₁,hfz] at h1
   have h2 : Multiset.replicate 4 v+{v+1}=((v+1)::ₘMultiset.replicate 3 v)+{v}:=by
     rw [_f,_f,show (4 : ℕ)=3+1 from rfl,
       replicate_succ,cons_swap]
   rw [h2] at h1;exact add_right_cancel h1
 have hL2:=_aJ hL1.1 hL1.2.1 e₂.succ;have hX2:=_aI hL1.1 hL1.2.1 e₂.succ;let x₂ := _m x₁ * swap (y₁ e₂.succ).succ 0;let y₂ := _m y₁;let z₂ := swap e₂.succ.succ 0 * _m z₁;have hye1_eq : ∀ a : Fin (4 * v),y₁ a.succ=(y a).succ:=fun a => _F y a
 have hx1_e2 : oL x₁ (y₁ e₂.succ)=2 * v:=by
   rw [hye1_eq,hX1.2.1 (y e₂) (hxe1.symm.trans hxe2),← _g hxe2,hx1];omega
 have hz1_e2 : oL z₁ e₂.succ=v:=by
   rw [(hL1.2.2.2.2.2.2.2.2.1 e₂ hz12).1,hze e₂]
 have hfx2 : fullCycleType x₂ = (2 * v+1)::ₘ(2 * v - 1)::ₘMultiset.replicate 2 1:=by
   have h1:=hL2.2.2.1;rw [hx1_e2,hfx1] at h1
   have h2 : (2 * v)::ₘ(2 * v - 1)::ₘMultiset.replicate 2 1+{2 * v+1} =
       ((2 * v+1)::ₘ(2 * v - 1)::ₘMultiset.replicate 2 1)+{2 * v}:=by
     rw [_f,_f,cons_swap]
   rw [h2] at h1;exact add_right_cancel h1
 have hfz2 : fullCycleType z₂ = (v+1)::ₘ(v+1)::ₘMultiset.replicate 2 v:=by
   have h1:=hL2.2.2.2.2.1;rw [hz1_e2,hfz1] at h1
   have h2 : (v+1)::ₘMultiset.replicate 3 v+{v+1} =
       ((v+1)::ₘ(v+1)::ₘMultiset.replicate 2 v)+{v}:=by
     rw [_f,_f,show (3 : ℕ)=2+1 from rfl,
       replicate_succ]
     simp only [← singleton_add];ac_rfl
   rw [h2] at h1;exact add_right_cancel h1
 have hL3:=_aJ hL2.1 hL2.2.1 e₃.succ.succ;have hX3:=_aI hL2.1 hL2.2.1 e₃.succ.succ;let x₃ := _m x₂ * swap (y₂ e₃.succ.succ).succ 0;let y₃ := _m y₂;let z₃ := swap e₃.succ.succ.succ 0 * _m z₂
 have hye2_eq : ∀ a : Fin (4 * v),y₂ a.succ.succ=(y a).succ.succ:=fun a => by
   simp only [y₂,y₁,_F]
 have hnx_e1_e3 : ¬ x.SameCycle (y e₁) (y e₃):=fun h =>
   hnx12 (hxe1.trans (h.trans hxe3.symm))
 have hnx_e2_e3 : ¬ x.SameCycle (y e₂) (y e₃):=fun h =>
   hnx12 (hxe2.trans (h.trans hxe3.symm))
 have hx2_e3 : oL x₂ (y₂ e₃.succ.succ)=2 * v - 1:=by
   rw [hye2_eq]
   have hne2 : ¬ x₁.SameCycle (y₁ e₂.succ) (y e₃).succ:=by
     rw [hye1_eq,hX1.1];exact hnx_e2_e3
   rw [hX2.2.2 (y e₃).succ hne2,hX1.2.2 (y e₃) hnx_e1_e3,← _g hxe3,hx2]
 have hz2_e3 : oL z₂ e₃.succ.succ=v:=by
   have hnz23' : ¬ z₁.SameCycle e₂.succ e₃.succ:=by
     have h:=_v z e₁ e₂ e₃;exact fun hsc => hz23 (h.mp hsc)
   rw [(hL2.2.2.2.2.2.2.2.2.1 e₃.succ hnz23').1,(hL1.2.2.2.2.2.2.2.2.1 e₃ hz13).1,hze e₃]
 have hfx3 : fullCycleType x₃ = (2 * v+1)::ₘ(2 * v)::ₘMultiset.replicate 2 1:=by
   have h1:=hL3.2.2.1;rw [hx2_e3,hfx2] at h1
   have h2 : (2 * v+1)::ₘ(2 * v - 1)::ₘMultiset.replicate 2 1+{2 * v - 1+1} =
       ((2 * v+1)::ₘ(2 * v)::ₘMultiset.replicate 2 1)+{2 * v - 1}:=by
     rw [_f,_f,show 2 * v - 1+1=2 * v by omega]
     rw [cons_swap (2 * v) (2 * v+1),cons_swap (2 * v - 1) (2 * v+1),
       cons_swap (2 * v) (2 * v - 1)]
   rw [h2] at h1;exact add_right_cancel h1
 have hfz3 : fullCycleType z₃ = (v+1)::ₘ(v+1)::ₘ(v+1)::ₘ{v}:=by
   have h1:=hL3.2.2.2.2.1;rw [hz2_e3,hfz2] at h1
   have h2 : (v+1)::ₘ(v+1)::ₘMultiset.replicate 2 v+{v+1} =
       ((v+1)::ₘ(v+1)::ₘ(v+1)::ₘ{v})+{v}:=by
     rw [_f,_f,
       show Multiset.replicate 2 v=v::ₘ{v} from rfl]
     simp only [← singleton_add];ac_rfl
   rw [h2] at h1;exact add_right_cancel h1
 have hL4:=_aJ hL3.1 hL3.2.1 e₄.succ.succ.succ;have hX4:=_aI hL3.1 hL3.2.1 e₄.succ.succ.succ;let x₄ := _m x₃ * swap (y₃ e₄.succ.succ.succ).succ 0;let y₄ := _m y₃;let z₄ := swap e₄.succ.succ.succ.succ 0 * _m z₃
 have hye3_eq : ∀ a : Fin (4 * v),y₃ a.succ.succ.succ=(y a).succ.succ.succ:=fun a => by
   simp only [y₃,y₂,y₁,_F]
 have hye4_eq : ∀ a : Fin (4 * v),y₄ a.succ.succ.succ.succ=(y a).succ.succ.succ.succ:=fun a => by
   simp only [y₄,y₃,y₂,y₁,_F]
 have hnx_e1_e4 : ¬ x.SameCycle (y e₁) (y e₄):=fun h => hnx12 (hxe1.trans (h.trans hxe4.symm));have hnx_e2_e4 : ¬ x.SameCycle (y e₂) (y e₄):=fun h => hnx12 (hxe2.trans (h.trans hxe4.symm))
 have hx3_e4 : oL x₃ (y₃ e₄.succ.succ.succ)=2 * v:=by
   rw [hye3_eq]
   have hsc34 : x₂.SameCycle (y₂ e₃.succ.succ) (y e₄).succ.succ:=by
     rw [hye2_eq,hX2.1,hX1.1];exact hxe3.symm.trans hxe4
   rw [hX3.2.1 (y e₄).succ.succ hsc34]
   have hne2 : ¬ x₁.SameCycle (y₁ e₂.succ) (y e₄).succ:=by
     rw [hye1_eq,hX1.1];exact hnx_e2_e4
   rw [hX2.2.2 (y e₄).succ hne2,hX1.2.2 (y e₄) hnx_e1_e4,← _g hxe4,hx2];omega
 have hz3_e4 : oL z₃ e₄.succ.succ.succ=v:=by
   have hnz34' : ¬ z₂.SameCycle e₃.succ.succ e₄.succ.succ:=fun h =>
     hz34 ((_v z e₁ e₃ e₄).mp
       ((_v z₁ e₂.succ e₃.succ e₄.succ).mp h))
   have hnz24' : ¬ z₁.SameCycle e₂.succ e₄.succ:=fun h =>
     hz24 ((_v z e₁ e₂ e₄).mp h)
   rw [(hL3.2.2.2.2.2.2.2.2.1 e₄.succ.succ hnz34').1,
     (hL2.2.2.2.2.2.2.2.2.1 e₄.succ hnz24').1,(hL1.2.2.2.2.2.2.2.2.1 e₄ hz14).1,hze e₄]
 have hfx4 : fullCycleType x₄ = (2 * (v+1) - 1)::ₘ(2 * (v+1) - 1)::ₘMultiset.replicate 2 1:=by
   have h1:=hL4.2.2.1;rw [hx3_e4,hfx3] at h1
   have h2 : (2 * v+1)::ₘ(2 * v)::ₘMultiset.replicate 2 1+{2 * v+1} =
       ((2 * v+1)::ₘ(2 * v+1)::ₘMultiset.replicate 2 1)+{2 * v}:=by
     rw [_f,_f];simp only [← singleton_add];ac_rfl
   rw [h2] at h1;have h3:=add_right_cancel h1
   simpa [show 2 * (v+1) - 1=2 * v+1 by omega] using h3
 have hfy4 : fullCycleType y₄ = 3::ₘ3::ₘ3::ₘMultiset.replicate (4 * (v+1) - 9) 1:=by
   rw [hL4.2.2.2.1,hL3.2.2.2.1,hL2.2.2.2.1,hL1.2.2.2.1,hfy]
   have hrep : Multiset.replicate (4 * v - 9) 1+{1}+{1}+{1}+{1} =
       Multiset.replicate (4 * (v+1) - 9) 1:=by
     simp only [_f,← replicate_succ];congr 1;omega
   simp only [cons_add,hrep]
 have hfz4 : fullCycleType z₄ = Multiset.replicate 4 (v+1):=by
   have h1:=hL4.2.2.2.2.1;rw [hz3_e4,hfz3] at h1
   have h2 : (v+1)::ₘ(v+1)::ₘ(v+1)::ₘ{v}+{v+1} =
       Multiset.replicate 4 (v+1)+{v}:=by
     rw [_f,_f,
       show Multiset.replicate 4 (v+1)=(v+1)::ₘ(v+1)::ₘ(v+1)::ₘ{v+1} from rfl]
     simp only [← singleton_add];ac_rfl
   rw [h2] at h1;exact add_right_cancel h1
 have hx4_sc : ∀ a b : Fin (4 * v),
     x₄.SameCycle a.succ.succ.succ.succ b.succ.succ.succ.succ↔x.SameCycle a b:=fun a b => by
   rw [hX4.1,hX3.1,hX2.1,hX1.1]
 have hz4_sc : ∀ a b : Fin (4 * v),
     z₄.SameCycle a.succ.succ.succ.succ b.succ.succ.succ.succ↔z.SameCycle a b:=fun a b => by
   rw [_v,_v,
     _v,_v]
 have hoLy4 : ∀ a : Fin (4 * v),oL y₄ a.succ.succ.succ.succ=oL y a:=fun a => by
   simp only [y₄,y₃,y₂,y₁,_A]
 have hx4_u1 : oL x₄ (y₄ u₁.succ.succ.succ.succ)=2 * (v+1) - 1:=by
   rw [hye4_eq]
   have hne4 : ¬ x₃.SameCycle (y₃ e₄.succ.succ.succ) (y u₁).succ.succ.succ:=by
     rw [hye3_eq,hX3.1,hX2.1,hX1.1];exact fun h => hnx12 (hxe4.trans h).symm
   have hne3 : ¬ x₂.SameCycle (y₂ e₃.succ.succ) (y u₁).succ.succ:=by
     rw [hye2_eq,hX2.1,hX1.1];exact fun h => hnx12 (hxe3.trans h).symm
   have hsc2 : x₁.SameCycle (y₁ e₂.succ) (y u₁).succ:=by
     rw [hye1_eq,hX1.1];exact hxe2.symm
   rw [hX4.2.2 _ hne4,hX3.2.2 _ hne3,hX2.2.1 _ hsc2,hX1.2.1 _ hxe1.symm,hx1];omega
 have hx4_u2 : oL x₄ (y₄ u₂.succ.succ.succ.succ)=2 * (v+1) - 1:=by
   rw [hye4_eq]
   have hsc4 : x₃.SameCycle (y₃ e₄.succ.succ.succ) (y u₂).succ.succ.succ:=by
     rw [hye3_eq,hX3.1,hX2.1,hX1.1];exact hxe4.symm
   have hsc3 : x₂.SameCycle (y₂ e₃.succ.succ) (y u₂).succ.succ:=by
     rw [hye2_eq,hX2.1,hX1.1];exact hxe3.symm
   have hne2 : ¬ x₁.SameCycle (y₁ e₂.succ) (y u₂).succ:=by
     rw [hye1_eq,hX1.1];exact fun h => hnx12 (hxe2.trans h)
   have hne1 : ¬ x.SameCycle (y e₁) (y u₂):=fun h => hnx12 (hxe1.trans h);rw [hX4.2.1 _ hsc4,hX3.2.1 _ hsc3,hX2.2.2 _ hne2,hX1.2.2 _ hne1,hx2];omega
 have hcast_eq : 4 * v+1+1+1+1=4 * (v+1):=by omega
 have htr4:=hL4.2.1;have hxyz4:=hL4.1
 have hsc_e1 : x₄.SameCycle (y₄ u₁.succ.succ.succ.succ) (y₄ e₁.succ.succ.succ.succ):=by
   rw [hye4_eq,hye4_eq,hx4_sc];exact hxe1
 have hsc_e2 : x₄.SameCycle (y₄ u₁.succ.succ.succ.succ) (y₄ e₂.succ.succ.succ.succ):=by
   rw [hye4_eq,hye4_eq,hx4_sc];exact hxe2
 have hsc_e3 : x₄.SameCycle (y₄ u₂.succ.succ.succ.succ) (y₄ e₃.succ.succ.succ.succ):=by
   rw [hye4_eq,hye4_eq,hx4_sc];exact hxe3
 have hsc_e4 : x₄.SameCycle (y₄ u₂.succ.succ.succ.succ) (y₄ e₄.succ.succ.succ.succ):=by
   rw [hye4_eq,hye4_eq,hx4_sc];exact hxe4
 have hnx4_12 : ¬ x₄.SameCycle (y₄ u₁.succ.succ.succ.succ) (y₄ u₂.succ.succ.succ.succ):=by
   rw [hye4_eq,hye4_eq,hx4_sc];exact hnx12
 have hy4_u1 : oL y₄ u₁.succ.succ.succ.succ=1:=by rw [hoLy4];exact hy1
 have hy4_u2 : oL y₄ u₂.succ.succ.succ.succ=1:=by rw [hoLy4];exact hy2
 have hu4_ne : u₁.succ.succ.succ.succ≠ u₂.succ.succ.succ.succ:=fun h =>
   hu12 (Fin.succ_inj.mp (Fin.succ_inj.mp (Fin.succ_inj.mp (Fin.succ_inj.mp h))))
 have hz4_12 : ¬ z₄.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ:=by rw [hz4_sc];exact hz12
 have hz4_13 : ¬ z₄.SameCycle e₁.succ.succ.succ.succ e₃.succ.succ.succ.succ:=by rw [hz4_sc];exact hz13
 have hz4_14 : ¬ z₄.SameCycle e₁.succ.succ.succ.succ e₄.succ.succ.succ.succ:=by rw [hz4_sc];exact hz14
 have hz4_23 : ¬ z₄.SameCycle e₂.succ.succ.succ.succ e₃.succ.succ.succ.succ:=by rw [hz4_sc];exact hz23
 have hz4_24 : ¬ z₄.SameCycle e₂.succ.succ.succ.succ e₄.succ.succ.succ.succ:=by rw [hz4_sc];exact hz24
 have hz4_34 : ¬ z₄.SameCycle e₃.succ.succ.succ.succ e₄.succ.succ.succ.succ:=by rw [hz4_sc];exact hz34
 have hcast : ∀ {m n : ℕ} (hm : m=n) (P : ℕ → Prop),P m→ P n:=fun hm _ h => hm ▸ h
 refine hcast hcast_eq (fun d =>
   ∃ (x y z : Perm (Fin d)) (u₁ u₂ e₁ e₂ e₃ e₄ : Fin d),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(2 * (v+1) - 1)::ₘ(2 * (v+1) - 1)::ₘMultiset.replicate 2 1 ∧
     fullCycleType y=3::ₘ3::ₘ3::ₘMultiset.replicate (4 * (v+1) - 9) 1 ∧
     fullCycleType z=Multiset.replicate 4 (v+1) ∧
     oL y u₁ = 1∧oL y u₂ = 1∧u₁ ≠ u₂ ∧
     oL x (y u₁)=2 * (v+1) - 1∧oL x (y u₂)=2 * (v+1) - 1 ∧
     ¬ x.SameCycle (y u₁) (y u₂) ∧
     x.SameCycle (y u₁) (y e₁)∧x.SameCycle (y u₁) (y e₂) ∧
     x.SameCycle (y u₂) (y e₃)∧x.SameCycle (y u₂) (y e₄) ∧
     ¬ z.SameCycle e₁ e₂ ∧ ¬ z.SameCycle e₁ e₃ ∧ ¬ z.SameCycle e₁ e₄ ∧
     ¬ z.SameCycle e₂ e₃ ∧ ¬ z.SameCycle e₂ e₄ ∧ ¬ z.SameCycle e₃ e₄)
   ⟨x₄,y₄,z₄,u₁.succ.succ.succ.succ,u₂.succ.succ.succ.succ,
     e₁.succ.succ.succ.succ,e₂.succ.succ.succ.succ,e₃.succ.succ.succ.succ,e₄.succ.succ.succ.succ,
     hxyz4,htr4,hfx4,hfy4,hfz4,hy4_u1,hy4_u2,hu4_ne,hx4_u1,hx4_u2,hnx4_12,
     hsc_e1,hsc_e2,hsc_e3,hsc_e4,hz4_12,hz4_13,hz4_14,hz4_23,hz4_24,hz4_34⟩

private lemma _ct : _bQ 3:=by
 let Ly : List (List (Fin 12)):=[[2,4,8],[3,11,7],[6,10,9]];let Lz : List (List (Fin 12)):=[[0,2,1],[3,8,11],[4,7,9],[5,10,6]];let Lx : List (List (Fin 12)):=[[0,1,2,3,4],[5,6,7,8,9]];let fy : Fin 12→ Fin 12 := ![0,1,4,11,8,5,10,3,2,6,9,7];let fz : Fin 12→ Fin 12 := ![2,0,1,8,7,10,5,9,11,4,6,3];let fx : Fin 12→ Fin 12 := ![1,2,3,4,0,6,7,8,9,5,10,11]
 let paths : Fin 12→ List Bool :=
   ![[],[true,true],[true],[false,true,false,true],[false,true],
     [true,false,true,true,false,true],[false,true,true,false,true],
     [true,false,true],[false,false,true],[true,true,false,true],
     [false,false,true,true,false,true],[true,false,false,true]]
 let y:=_M Ly;let z:=_M Lz;let x:=_M Lx
 have hfy_v : ∀ i : Fin 12,y i=fy i:=by intro v;fin_cases v <;> decide
 have hfz_v : ∀ i : Fin 12,z i=fz i:=by intro v;fin_cases v <;> decide
 have hfx_v : ∀ i : Fin 12,x i=fx i:=by intro v;fin_cases v <;> decide
 have hmt:=_cr (by decide : 0 < 12) x y z fy fz fx paths hfy_v hfz_v hfx_v
   (by decide) (by decide)
 have hfx_ct : fullCycleType x=5::ₘ5::ₘMultiset.replicate 2 1:=by
   rw [_B x Lx rfl (by decide) (by decide) (by decide)];decide
 have hfy_ct : fullCycleType y=3::ₘ3::ₘ3::ₘMultiset.replicate 3 1:=by
   rw [_B y Ly rfl (by decide) (by decide) (by decide)];decide
 have hfz_ct : fullCycleType z=Multiset.replicate 4 3:=by
   rw [_B z Lz rfl (by decide) (by decide) (by decide)];decide
 have ho_x0:=_b9 x fx hfx_v (0 : Fin 12) 5 (by decide) (by decide) (by decide)
 have ho_x5:=_b9 x fx hfx_v (5 : Fin 12) 5 (by decide) (by decide) (by decide)
 have ho_z0:=_b9 z fz hfz_v (0 : Fin 12) 3 (by decide) (by decide) (by decide)
 have ho_z8:=_b9 z fz hfz_v (8 : Fin 12) 3 (by decide) (by decide) (by decide)
 have ho_z4:=_b9 z fz hfz_v (4 : Fin 12) 3 (by decide) (by decide) (by decide)
 have hpow_eq : ∀ (p : Perm (Fin 12)) (fp : Fin 12→ Fin 12),(∀ i,p i=fp i) →
     ∀ (k : ℕ) (a : Fin 12),(p^[k]) a=(fp^[k]) a:=by
   intro p fp hp k
   induction k with
   | zero => intro a;rfl
   | succ k ih => intro a;simp only [Function.iterate_succ_apply',ih,hp]
 have hnot_sc : ∀ (p : Perm (Fin 12)) (fp : Fin 12→ Fin 12) (a b : Fin 12) (r : ℕ),
     (∀ i,p i=fp i) →
     _N p a=Finset.univ.image (fun k : Fin r => (p^[k.val]) a) →
     (∀ k : Fin r,(fp^[k.val]) a≠ b)→ ¬ p.SameCycle a b:=by
   intro p fp a b r hp horb hne hsc;have hmem : b ∈ _N p a:=_t.mpr hsc;rw [horb,mem_image] at hmem;rcases hmem with ⟨k,_,hk⟩;rw [hpow_eq p fp hp] at hk;exact hne k hk
 have hsc_pow : ∀ (p : Perm (Fin 12)) (fp : Fin 12→ Fin 12) (a b : Fin 12) (k : ℕ),
     (∀ i,p i=fp i)→ (fp^[k]) a=b→ p.SameCycle a b:=by
   intro p fp a b k hp hk;apply _C (k:=k)
   have h1 : ∀ n : ℕ,(p ^ n) a=(p^[n]) a:=by
     intro n
     induction n with
     | zero => rfl
     | succ n ih => rw [pow_succ',Perm.mul_apply,ih,Function.iterate_succ_apply']
   rw [h1 k,hpow_eq p fp hp,hk]
 refine ⟨x,y,z,0,5,0,8,4,5,hmt.1,hmt.2,hfx_ct,hfy_ct,hfz_ct,
   (_G y 0).mpr (by rw [hfy_v];decide),
   (_G y 5).mpr (by rw [hfy_v];decide),
   by decide,
   by rw [hfy_v];exact ho_x0.1,
   by rw [hfy_v];exact ho_x5.1,
   by rw [hfy_v,hfy_v];exact hnot_sc x fx 0 5 5 hfx_v ho_x0.2 (by decide),
   Perm.SameCycle.refl _ _,
   by rw [hfy_v,hfy_v];exact hsc_pow x fx 0 2 2 hfx_v (by decide),
   by rw [hfy_v,hfy_v];exact hsc_pow x fx 5 8 3 hfx_v (by decide),
   Perm.SameCycle.refl _ _,
   hnot_sc z fz 0 8 3 hfz_v ho_z0.2 (by decide),
   hnot_sc z fz 0 4 3 hfz_v ho_z0.2 (by decide),
   hnot_sc z fz 0 5 3 hfz_v ho_z0.2 (by decide),
   hnot_sc z fz 8 4 3 hfz_v ho_z8.2 (by decide),
   hnot_sc z fz 8 5 3 hfz_v ho_z8.2 (by decide),
   hnot_sc z fz 4 5 3 hfz_v ho_z4.2 (by decide)⟩

private lemma _ck {v : ℕ} (hv3 : 3≤ v) : _bQ v:=by
 induction v,hv3 using Nat.le_induction with
 | base => exact _ct
 | succ k hk ih => exact _ch hk ih

private lemma _bW {f₁ s w v sb sc : ℕ}
   (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (h1 : f₁ ≤ sc+v - 1) (h2 : sc+1≤ f₁ + s)
   (h3 : f₁ ≤ sb+w) (h4 : sb+2≤ f₁ + s)
   (h5 : sc+1≤ sb+w) (h6 : sb+3≤ sc+v)
   (hnot_lo : ¬ (f₁ = sb+w∧f₁ = sc+v - 1))
   (hnot_hi : ¬ (f₁ + s=sb+2∧f₁ + s=sc+1)) :
   ∃ s₁ : ℕ,s₁ ≤ s ∧
     sb+2≤ f₁ + s₁ ∧ f₁ + s₁ ≤ sb+w ∧
     sc+1≤ f₁ + s₁ ∧ f₁ + s₁ ≤ sc+v - 1 ∧
     sb+sc+4≤ 2 * (f₁ + s₁) ∧
     2 * (f₁ + s₁)+3≤ sb+sc+w+v+1:=by
 let lo:=max f₁ (max (sb+2) (sc+1));let hi:=min (f₁ + s) (min (sb+w) (sc+v - 1))
 have hlohi : lo≤ hi:=by simp only [lo,hi];omega
 by_cases h_eq : lo=hi
 · refine ⟨lo - f₁,by simp only [lo,hi] at *;omega,by simp only [lo,hi] at *;omega,
     by simp only [lo,hi] at *;omega,by simp only [lo,hi] at *;omega,
     by simp only [lo,hi] at *;omega,?_,?_⟩
   · simp only [lo,hi] at *;omega
   · simp only [lo,hi] at *;omega
 · by_cases h_lo_ok : sb+sc+4≤ 2 * lo∧2 * lo+3≤ sb+sc+w+v+1
   · refine ⟨lo - f₁,by simp only [lo,hi] at *;omega,by simp only [lo,hi] at *;omega,
       by simp only [lo,hi] at *;omega,by simp only [lo,hi] at *;omega,
       by simp only [lo,hi] at *;omega,by simp only [lo,hi] at *;omega,
       by simp only [lo,hi] at *;omega⟩
   · refine ⟨lo+1 - f₁,by simp only [lo,hi] at *;omega,by simp only [lo,hi] at *;omega,
       by simp only [lo,hi] at *;omega,by simp only [lo,hi] at *;omega,
       by simp only [lo,hi] at *;omega,by simp only [lo,hi] at *;omega,
       by simp only [lo,hi] at *;omega⟩

private lemma _b1 {d p q s w v f₁ s₁ : ℕ}
   {a b c B₁ B₂ C₁ C₂ : Multiset ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hp4 : 4≤ p) (hpq : p≤ q) (_hs2 : 2≤ s) (hd : p+q+s=d)
   (hf1 : f₁ = q∨f₁ = p)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(B₁ + B₂))
   (hc_eq : c=v::ₘ(C₁ + C₂))
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ y ∈ c,0 < y)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hBC : B₁.card+B₂.card+C₁.card+C₂.card=p+q - 4)
   (hcard1 : B₁.card+C₁.card=f₁ - 2)
   (hs1 : s₁ ≤ s)
   (hlo_b : B₁.sum+2≤ f₁ + s₁) (hhi_b : f₁ + s₁ ≤ B₁.sum+w)
   (hlo_c : C₁.sum+1≤ f₁ + s₁) (hhi_c : f₁ + s₁ ≤ C₁.sum+v - 1)
   (hsum_lo : B₁.sum+C₁.sum+4≤ 2 * (f₁ + s₁))
   (hsum_hi : 2 * (f₁ + s₁)+3≤ B₁.sum+C₁.sum+w+v+1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let f₂ := p+q - f₁;let d₁ := f₁ + s₁;let d₂ := f₂ + (s - s₁);let w₁ := d₁ - (B₁.sum+1);let w₂ := w - w₁;let v₁ := d₁ - C₁.sum;let v₂ := v - v₁
 have hb_sum_eq : w+2+B₁.sum+B₂.sum=d:=by
   have:=congrArg Multiset.sum hb_eq;simp only [Multiset.sum_cons,sum_add] at this;omega
 have hc_sum_eq : v+C₁.sum+C₂.sum=d:=by
   have:=congrArg Multiset.sum hc_eq;simp only [Multiset.sum_cons,sum_add] at this;omega
 have hd_split : d₁ + d₂ = d:=by omega
 have hB1_pos : ∀ x ∈ B₁,0 < x:=fun x hx =>
   hbpos x (by rw [hb_eq];exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
     (Multiset.mem_cons_of_mem (mem_add.mpr (Or.inl hx)))))
 have hB2_pos : ∀ x ∈ B₂,0 < x:=fun x hx =>
   hbpos x (by rw [hb_eq];exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
     (Multiset.mem_cons_of_mem (mem_add.mpr (Or.inr hx)))))
 have hC1_pos : ∀ y ∈ C₁,0 < y:=fun y hy =>
   hcpos y (by rw [hc_eq];exact Multiset.mem_cons_of_mem (mem_add.mpr (Or.inl hy)))
 have hC2_pos : ∀ y ∈ C₂,0 < y:=fun y hy =>
   hcpos y (by rw [hc_eq];exact Multiset.mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
 have ht₁ : _i d₁ (w₁ ::ₘ (1::ₘB₁)) (v₁ ::ₘ C₁) w₁ v₁ := by
   apply _r d₁
   · simp only [card_cons];omega
   · omega
   · omega
   · omega
   · intro x hx;rcases mem_cons.mp hx with rfl | hx
     · omega
     · exact hB1_pos x hx
   · exact hC1_pos
   · simp only [Multiset.sum_cons];omega
   · omega
   · simp only [card_cons];omega
   · exact Or.inl (Multiset.mem_cons_self 1 B₁)
 have ht₂ : _i d₂ (w₂ ::ₘ (1::ₘB₂)) (v₂ ::ₘ C₂) w₂ v₂ := by
   apply _r d₂
   · simp only [card_cons];omega
   · omega
   · omega
   · omega
   · intro x hx;rcases mem_cons.mp hx with rfl | hx
     · omega
     · exact hB2_pos x hx
   · exact hC2_pos
   · simp only [Multiset.sum_cons];omega
   · omega
   · simp only [card_cons];omega
   · exact Or.inl (Multiset.mem_cons_self 1 B₂)
 rcases _Z ht₁ ht₂ with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;apply _L hd_split;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,ha]
   have h1 : (1::ₘB₁).card+C₁.card+1=f₁ := by simp only [card_cons];omega
   have h2 : (1::ₘB₂).card+C₂.card+1=f₂ := by simp only [card_cons];omega
   have h3 : d₁ - f₁ = s₁ := by omega
   have h4 : d₂ - f₂ = s - s₁ := by omega
   rw [h1,h2,h3,h4]
   have hrep : Multiset.replicate s₁ 1+Multiset.replicate (s - s₁) 1 =
       Multiset.replicate s 1:=by
     rw [← replicate_add,Nat.add_sub_of_le hs1]
   rcases hf1 with rfl | rfl
   · have hf2_eq : f₂ = p:=by omega
     rw [hf2_eq,cons_add,add_cons,cons_swap,hrep]
   · have hf2_eq : f₂ = q:=by omega
     rw [hf2_eq,cons_add,add_cons,hrep]
 · rw [hfy,hb_eq]
   have hw_eq : w₁ + w₂ = w:=by omega
   rw [hw_eq,cons_add,add_cons]
 · rw [hfz,hc_eq]
   have hv_eq : v₁ + v₂ = v:=by omega
   rw [hv_eq]

private lemma _az {d p q s w v k : ℕ}
   {a b c : Multiset ℕ} {Lb Lc : List ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd : p+q+s=d)
   (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(Lb : Multiset ℕ))
   (hc_eq : c=v::ₘ(Lc : Multiset ℕ))
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ y ∈ c,0 < y)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLb_hi : ∀ x ∈ Lb,x≤ w)
   (hLc_lo : ∀ y ∈ Lc,2≤ y) (hLc_hi : ∀ y ∈ Lc,y≤ v)
   (hk_le : k≤ Lb.length) (hj_le : q - 2 - k≤ Lc.length) (hk_q : k≤ q - 2)
   (hL1 : q≤ _b Lb k+w) (hU1 : _a Lb k+2≤ q+s)
   (hL2_int : _a Lc (q - 2 - k)+2≤ q+s)
   (hU2_int : q≤ _b Lc (q - 2 - k)+v - 2)
   (hL3 : _a Lc (q - 2 - k)+1≤ _b Lb k+w)
   (hU3 : _a Lb k+3≤ _b Lc (q - 2 - k)+v) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let j:=q - 2 - k;let L_sc:=max (q+2 - v) (_a Lb k+3 - v);let R_sc:=min (q+s - 2) (_b Lb k+w - 1)
 have hgap_c : _aB (v - 2) Lc:=by
   intro i hi
   have h1:=hLc_lo Lc[i] (getElem_mem (by omega))
   have h2:=hLc_hi Lc[i+1] (getElem_mem hi);omega
 have hmbM:=_b2 hLb_sort hk_le
 have hLR_c : L_sc≤ R_sc:=by
   dsimp only [L_sc,R_sc]
   exact max_le
     (le_min (by clear * - hs2 hv3;omega) (by clear * - hw3 hv3 hwv7 hL1;omega))
     (le_min (by clear * - hU1 hv3;omega) (by clear * - hw3 hv3 hwv7 hmbM;omega))
 have hmin_c : _a Lc j≤ R_sc:=by
   dsimp only [R_sc,j]
   exact le_min (by clear * - hL2_int;omega) (by clear * - hL3;omega)
 have hmax_c : L_sc≤ _b Lc j:=by
   dsimp only [L_sc,j]
   exact max_le (by clear * - hU2_int hv3;omega) (by clear * - hU3 hv3;omega)
 have hstep_c : L_sc≤ _a Lc j∨_b Lc j≤ R_sc∨v - 2≤ R_sc - L_sc+1:=by
   by_cases hL0 : L_sc=0
   · exact Or.inl (by rw [hL0];exact Nat.zero_le _)
   · right;right;rcases max_choice (q+2 - v) (_a Lb k+3 - v) with hL_eq | hL_eq <;> rcases min_choice (q+s - 2) (_b Lb k+w - 1) with hR_eq | hR_eq
     · change L_sc=q+2 - v at hL_eq;change R_sc=q+s - 2 at hR_eq;rw [hL_eq,hR_eq];rw [hL_eq] at hL0;clear * - hL0 hs2 hv3;omega
     · change L_sc=q+2 - v at hL_eq;change R_sc=_b Lb k+w - 1 at hR_eq;rw [hL_eq,hR_eq];rw [hL_eq] at hL0;clear * - hL0 hw3 hv3 hL1;omega
     · change L_sc=_a Lb k+3 - v at hL_eq;change R_sc=q+s - 2 at hR_eq;rw [hL_eq,hR_eq];rw [hL_eq] at hL0;clear * - hL0 hv3 hU1;omega
     · change L_sc=_a Lb k+3 - v at hL_eq;change R_sc=_b Lb k+w - 1 at hR_eq;rw [hL_eq,hR_eq];rw [hL_eq] at hL0;clear * - hL0 hw3 hv3 hmbM;omega
 rcases _Y hLc_sort hgap_c hj_le hLR_c hmin_c hmax_c hstep_c with
   ⟨C₁,C₂,hC_split,hC_card,hC_lo,hC_hi⟩
 have hC1_lo1 : q+2 - v≤ C₁.sum:=le_trans (le_max_left _ _) hC_lo;have hC1_lo2 : _a Lb k+3 - v≤ C₁.sum:=le_trans (le_max_right _ _) hC_lo;have hC1_hi1 : C₁.sum≤ q+s - 2:=le_trans hC_hi (min_le_left _ _);have hC1_hi2 : C₁.sum≤ _b Lb k+w - 1:=le_trans hC_hi (min_le_right _ _);let A_b:=max (q - w) (C₁.sum+1 - w);let B_b:=min (q+s - 2) (C₁.sum+v - 3);have hgap_b : _aB (w - 1) Lb:=_ak hLb_lo hLb_hi
 have hAB_b : A_b≤ B_b:=by
   dsimp only [A_b,B_b]
   exact max_le
     (le_min (by clear * - hs2 hw3;omega) (by clear * - hw3 hv3 hwv7 hC1_lo1;omega))
     (le_min (by clear * - hw3 hC1_hi1;omega) (by clear * - hw3 hv3 hwv7;omega))
 have hmin_b : _a Lb k≤ B_b:=by
   dsimp only [B_b]
   exact le_min (by clear * - hU1;omega) (by clear * - hC1_lo2 hv3;omega)
 have hmax_b : A_b≤ _b Lb k:=by
   dsimp only [A_b]
   exact max_le (by clear * - hL1;omega) (by clear * - hC1_hi2 hw3;omega)
 have hstep_b : A_b≤ _a Lb k∨_b Lb k≤ B_b∨w - 1≤ B_b - A_b+1:=by
   by_cases hA0 : A_b=0
   · exact Or.inl (by rw [hA0];exact Nat.zero_le _)
   · right;right;rcases max_choice (q - w) (C₁.sum+1 - w) with hA_eq | hA_eq <;> rcases min_choice (q+s - 2) (C₁.sum+v - 3) with hB_eq | hB_eq
     · change A_b=q - w at hA_eq;change B_b=q+s - 2 at hB_eq;rw [hA_eq,hB_eq];rw [hA_eq] at hA0;clear * - hA0 hs2 hw3;omega
     · change A_b=q - w at hA_eq;change B_b=C₁.sum+v - 3 at hB_eq;rw [hA_eq,hB_eq];rw [hA_eq] at hA0;clear * - hA0 hw3 hv3 hC1_lo1;omega
     · change A_b=C₁.sum+1 - w at hA_eq;change B_b=q+s - 2 at hB_eq;rw [hA_eq,hB_eq];rw [hA_eq] at hA0;clear * - hA0 hw3 hC1_hi1;omega
     · change A_b=C₁.sum+1 - w at hA_eq;change B_b=C₁.sum+v - 3 at hB_eq;rw [hA_eq,hB_eq];rw [hA_eq] at hA0;clear * - hA0 hw3 hv3;omega
 rcases _Y hLb_sort hgap_b hk_le hAB_b hmin_b hmax_b hstep_b with
   ⟨B₁,B₂,hB_split,hB_card,hB_lo,hB_hi⟩
 have hB1_lo1 : q - w≤ B₁.sum:=le_trans (le_max_left _ _) hB_lo;have hB1_lo2 : C₁.sum+1 - w≤ B₁.sum:=le_trans (le_max_right _ _) hB_lo;have hB1_hi1 : B₁.sum≤ q+s - 2:=le_trans hB_hi (min_le_left _ _);have hB1_hi2 : B₁.sum≤ C₁.sum+v - 3:=le_trans hB_hi (min_le_right _ _)
 rcases _bW (f₁ := q) (s:=s) (sb:=B₁.sum) (sc:=C₁.sum) hw3 hv3 hwv7
     (by clear * - hp4 hpq hv3 hC1_lo1;omega)
     (by clear * - hp4 hpq hs2 hC1_hi1;omega)
     (by clear * - hw3 hB1_lo1;omega)
     (by clear * - hp4 hpq hs2 hB1_hi1;omega)
     (by clear * - hw3 hB1_lo2;omega)
     (by clear * - hv3 hB1_hi2;omega)
     (by clear * - hp4 hpq hv3 hC1_lo1;omega)
     (by clear * - hp4 hpq hs2 hC1_hi1;omega) with
   ⟨s₁,hs1,hsb_lo,hsb_hi,hsc_lo,hsc_hi,hsum_lo,hsum_hi⟩
 have hb_eq' : b=w::ₘ1::ₘ1::ₘ(B₁ + B₂):=by rw [hb_eq,hB_split]
 have hc_eq' : c=v::ₘ(C₁ + C₂):=by rw [hc_eq,hC_split]
 have hBC' : B₁.card+B₂.card+C₁.card+C₂.card=p+q - 4:=by
   have h1:=congrArg Multiset.card hB_split;have h2:=congrArg Multiset.card hC_split;simp only [coe_card,card_add] at h1 h2;clear * - h1 h2 hBC;omega
 exact _b1 ha hp4 hpq hs2 hd (Or.inl rfl) hb_eq' hc_eq' hbpos hcpos hbsum hcsum hBC'
   (by clear * - hB_card hC_card hk_q;omega)
   hs1 hsb_lo hsb_hi hsc_lo hsc_hi hsum_lo hsum_hi

private lemma _aX {d p q s w v k : ℕ}
   {a b c : Multiset ℕ} {Lb Lc : List ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd : p+q+s=d)
   (_hw3 : 3≤ w) (hv3 : 3≤ v) (_hwv7 : 7≤ w+v)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(Lb : Multiset ℕ))
   (hc_eq : c=v::ₘ(Lc : Multiset ℕ))
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ y ∈ c,0 < y)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (_hLb_sort : Lb.Pairwise (· ≤ ·))
   (_hk_le : k≤ Lb.length) (hj_le : q - 2 - k≤ Lc.length) (hk_q : k≤ q - 2)
   (hMc_eq : _b Lc (q - 2 - k)+v=q+1)
   (hB_hit : ∃ B₁ B₂ : Multiset ℕ,(Lb : Multiset ℕ)=B₁ + B₂ ∧
     B₁.card=k∧q - w+1≤ B₁.sum∧B₁.sum≤ q - 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let j:=q - 2 - k;let S_c:=Finset.univ.filter (fun i : Fin Lc.length => Lc.length - j≤ i.val);rcases _a5 S_c with ⟨C₁,C₂,hC_split,hC_card,hC_sum⟩;rw [_aG hj_le] at hC_card;rw [_aN hj_le] at hC_sum;rcases hB_hit with ⟨B₁,B₂,hB_split,hB_card,hB_lo,hB_hi⟩
 have hb_eq' : b=w::ₘ1::ₘ1::ₘ(B₁ + B₂):=by rw [hb_eq,hB_split]
 have hc_eq' : c=v::ₘ(C₁ + C₂):=by rw [hc_eq,hC_split]
 have hBC' : B₁.card+B₂.card+C₁.card+C₂.card=p+q - 4:=by
   have h1:=congrArg Multiset.card hB_split;have h2:=congrArg Multiset.card hC_split;simp only [coe_card,card_add] at h1 h2;omega
 exact _b1 ha hp4 hpq hs2 hd (Or.inl rfl) hb_eq' hc_eq' hbpos hcpos hbsum hcsum hBC'
   (by omega) (Nat.zero_le s)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma _aW {d p q s w v k : ℕ}
   {a b c : Multiset ℕ} {Lb Lc : List ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd : p+q+s=d)
   (_hw3 : 3≤ w) (hv3 : 3≤ v) (_hwv7 : 7≤ w+v)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(Lb : Multiset ℕ))
   (hc_eq : c=v::ₘ(Lc : Multiset ℕ))
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ y ∈ c,0 < y)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (_hk_le : k≤ Lb.length) (hj_le : q - 2 - k≤ Lc.length) (hk_q : k≤ q - 2)
   (hmc_eq : _a Lc (q - 2 - k)+1=q+s)
   (hB_hit : ∃ B₁ B₂ : Multiset ℕ,(Lb : Multiset ℕ)=B₁ + B₂ ∧
     B₁.card=k∧q+s - w≤ B₁.sum∧B₁.sum≤ q+s - 3) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let j:=q - 2 - k;let S_c:=Finset.univ.filter (fun i : Fin Lc.length => i.val < j);rcases _a5 S_c with ⟨C₁,C₂,hC_split,hC_card,hC_sum⟩;rw [_aH hj_le] at hC_card;rw [_ap hj_le] at hC_sum;rcases hB_hit with ⟨B₁,B₂,hB_split,hB_card,hB_lo,hB_hi⟩
 have hb_eq' : b=w::ₘ1::ₘ1::ₘ(B₁ + B₂):=by rw [hb_eq,hB_split]
 have hc_eq' : c=v::ₘ(C₁ + C₂):=by rw [hc_eq,hC_split]
 have hBC' : B₁.card+B₂.card+C₁.card+C₂.card=p+q - 4:=by
   have h1:=congrArg Multiset.card hB_split;have h2:=congrArg Multiset.card hC_split;simp only [coe_card,card_add] at h1 h2;omega
 exact _b1 ha hp4 hpq hs2 hd (Or.inl rfl) hb_eq' hc_eq' hbpos hcpos hbsum hcsum hBC'
   (by omega) le_rfl
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma _cg {v t : ℕ} (hv4 : 4≤ v) (ht1 : 1≤ t) :
   _p (2 * t * v)
     (2::ₘ(Multiset.replicate (t - 1) 3+Multiset.replicate (2 * t * v - 3 * t+1) 1))
     (Multiset.replicate (2 * t) v):=by
 apply _z (2 * t * v+1)
 · simp only [card_cons,card_add,card_replicate]
   have : 3 * t≤ 2 * t * v:=by nlinarith only [hv4,ht1]
   omega
 · exact cons_ne_zero
 · intro h;have:=congrArg Multiset.card h;simp at this;omega
 · intro x hx;rcases mem_cons.mp hx with rfl | hx
   · omega
   · rcases mem_add.mp hx with hx | hx
     · rw [(Multiset.mem_replicate.mp hx).2];omega
     · rw [(Multiset.mem_replicate.mp hx).2];omega
 · intro y hy;rw [(Multiset.mem_replicate.mp hy).2];omega
 · simp only [Multiset.sum_cons,sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one]
   have : 3 * t≤ 2 * t * v:=by nlinarith only [hv4,ht1]
   omega
 · simp only [Multiset.sum_replicate,smul_eq_mul]
 · have h1m : 1 ∈ (2::ₘ(Multiset.replicate (t - 1) 3+Multiset.replicate (2 * t * v - 3 * t+1) 1)) +
       Multiset.replicate (2 * t) v :=
     mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (mem_add.mpr (Or.inr
       (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩)))))
   rw [_k h1m,one_mul];simp only [card_cons,card_add,card_replicate]
   have : 3 * t≤ 2 * t * v:=by nlinarith only [hv4,ht1]
   omega

private lemma _cm {v r₁ r₂ : ℕ} (hv4 : 4≤ v) (hr1 : 1≤ r₁) (hr2 : 1≤ r₂) :
   ∃ x y z : Perm (Fin (2 * (r₁ + r₂) * v)),
     fullCycleType x=(2 * r₁ * v - 1)::ₘ(2 * r₂ * v - 1)::ₘMultiset.replicate 2 1 ∧
     fullCycleType y=Multiset.replicate (r₁ + r₂ + 1) 3 +
       Multiset.replicate (2 * (r₁ + r₂) * v - 3 * (r₁ + r₂ + 1)) 1 ∧
     fullCycleType z=Multiset.replicate (2 * (r₁ + r₂)) v ∧
     x * y * z=1∧Transitive x y z:=by
 have hbase : _c2 (4 * v) (2 * v - 1) (2 * v - 1) 2
     (1::ₘ1::ₘ(Multiset.replicate 3 3+Multiset.replicate (4 * v - 11) 1))
     (Multiset.replicate 4 v):=by
   rcases _ck (by omega : 3≤ v) with
     ⟨x,y,z,u₁,u₂,_,_,_,_,hxyz,htr,hfx,hfy,hfz,hy1,hy2,hu12,hx1,hx2,hnx12,_⟩
   refine ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,?_,hfz,hy1,hy2,hu12,hx1,hx2,hnx12⟩;rw [hfy]
   have hrep1 : Multiset.replicate (4 * v - 9) 1=1::ₘ1::ₘMultiset.replicate (4 * v - 11) 1:=by
     rw [← replicate_succ,← replicate_succ];congr 1;omega
   rw [hrep1,show Multiset.replicate 3 3=3::ₘ3::ₘ{3} from rfl];simp only [cons_add,singleton_add]
   rw [cons_swap 3 1,cons_swap 3 1,cons_swap 3 1,
     cons_swap 3 1,cons_swap 3 1,cons_swap 3 1]
 let t₁ := r₁ - 1;let t₂ := r₂ - 1
 have hstep1 : _br (4 * v+2 * t₂ * v) (2 * r₂ * v - 1) (2 * v - 1) 2
     (1::ₘ(Multiset.replicate (t₂ + 3) 3+Multiset.replicate (4 * v+2 * t₂ * v - 3 * (t₂ + 3) - 1) 1))
     (Multiset.replicate (4+2 * t₂) v):=by
   by_cases ht2 : t₂ = 0
   · have hr2_eq : r₂ = 1:=by omega
     subst hr2_eq;simp only [ht2,mul_zero,zero_mul,add_zero,zero_add];rcases hbase with ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,hfy,hfz,hy1,_,_,hx1,_,_⟩;refine ⟨x,y,z,u₁,hxyz,htr,?_,?_,?_,hy1,hx1⟩
     · simpa using hfx
     · rw [hfy]
       have hrep : 1::ₘ(Multiset.replicate 3 3+Multiset.replicate (4 * v - 11) 1) =
           Multiset.replicate 3 3+Multiset.replicate (4 * v - 3 * 3 - 1) 1:=by
         rw [← add_cons,← replicate_succ];congr 2;omega
       rw [hrep]
     · simpa using hfz
   · have ht2_ge : 1≤ t₂ := by omega
     have hmt:=_cg hv4 ht2_ge
     have hk2 : (Multiset.replicate (t₂ - 1) 3+Multiset.replicate (2 * t₂ * v - 3 * t₂ + 1) 1).card+1 +
         (Multiset.replicate (2 * t₂) v).card - 1=2 * t₂ * v:=by
       simp only [card_add,card_replicate]
       have : 3 * t₂ ≤ 2 * t₂ * v:=by nlinarith only [hv4,ht2_ge]
       omega
     have hgl:=_bA hk2 hbase hmt;have hsub0 : 2 * t₂ * v - 2 * t₂ * v=0:=Nat.sub_self _
     have hf2_eq : 2 * v - 1+2 * t₂ * v=2 * r₂ * v - 1:=by
       have h : r₂ = t₂ + 1:=by omega
       have hmul : 2 * v+2 * t₂ * v=2 * r₂ * v:=by rw [h];ring
       omega
     have hcz : Multiset.replicate 4 v+Multiset.replicate (2 * t₂) v =
         Multiset.replicate (4+2 * t₂) v:=(replicate_add _ _ _).symm
     have hby : (1::ₘ(2+1) ::ₘ
         ((Multiset.replicate 3 3+Multiset.replicate (4 * v - 11) 1) +
          (Multiset.replicate (t₂ - 1) 3+Multiset.replicate (2 * t₂ * v - 3 * t₂ + 1) 1))) =
         1::ₘ(Multiset.replicate (t₂ + 3) 3 +
           Multiset.replicate (4 * v+2 * t₂ * v - 3 * (t₂ + 3) - 1) 1):=by
       congr 1
       have h3 : (3 : ℕ)::ₘ(Multiset.replicate 3 3+Multiset.replicate (t₂ - 1) 3) =
           Multiset.replicate (t₂ + 3) 3:=by
         rw [← replicate_add,← replicate_succ];congr 1;omega
       have h1 : Multiset.replicate (4 * v - 11) 1+Multiset.replicate (2 * t₂ * v - 3 * t₂ + 1) 1 =
           Multiset.replicate (4 * v+2 * t₂ * v - 3 * (t₂ + 3) - 1) 1:=by
         rw [← replicate_add];congr 1
         have : 3 * t₂ ≤ 2 * t₂ * v:=by nlinarith only [hv4,ht2_ge]
         omega
       rw [show 2+1=3 from rfl,← h3,← h1,cons_add];ac_rfl
     rw [hsub0,add_zero,hf2_eq,hcz,hby] at hgl;exact hgl
 by_cases ht1 : t₁ = 0
 · have hr1_eq : r₁ = 1:=by omega
   subst hr1_eq;rcases hstep1.toRealizable with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   have hd_eq : 4 * v+2 * t₂ * v=2 * (1+r₂) * v:=by
     have : r₂ = t₂ + 1:=by omega
     rw [this];ring
   apply _L hd_eq;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hfx]
   · rw [hfy]
     have h3 : t₂ + 3=1+r₂ + 1:=by omega
     rw [h3,← add_cons,← replicate_succ]
     congr 1;congr 1
     have hge1 : 3 * (1+r₂ + 1)+1≤ 2 * (1+r₂) * v:=by nlinarith only [hv4,hr2]
     rw [hd_eq];omega
   · rw [hfz];congr 1;omega
 · have ht1_ge : 1≤ t₁ := by omega
   have hmt:=_cg hv4 ht1_ge
   have hk2 : (Multiset.replicate (t₁ - 1) 3+Multiset.replicate (2 * t₁ * v - 3 * t₁ + 1) 1).card+1 +
       (Multiset.replicate (2 * t₁) v).card - 1=2 * t₁ * v:=by
     simp only [card_add,card_replicate]
     have : 3 * t₁ ≤ 2 * t₁ * v:=by nlinarith only [hv4,ht1_ge]
     omega
   have hgl:=_bt hk2 hstep1 hmt;rcases hgl with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   have hd_eq : 4 * v+2 * t₂ * v+2 * t₁ * v=2 * (r₁ + r₂) * v:=by
     have h1 : r₁ = t₁ + 1:=by omega
     have h2 : r₂ = t₂ + 1:=by omega
     rw [h1,h2];ring
   apply _L hd_eq;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hfx,cons_swap];have hsub0 : 2 * t₁ * v - 2 * t₁ * v=0:=Nat.sub_self _
     have hf1_eq : 2 * v - 1+2 * t₁ * v=2 * r₁ * v - 1:=by
       have h : r₁ = t₁ + 1:=by omega
       have hmul : 2 * v+2 * t₁ * v=2 * r₁ * v:=by rw [h];ring
       omega
     rw [hsub0,add_zero,hf1_eq]
   · rw [hfy]
     have h3 : (3 : ℕ)::ₘ(Multiset.replicate (t₂ + 3) 3+Multiset.replicate (t₁ - 1) 3) =
         Multiset.replicate (r₁ + r₂ + 1) 3:=by
       rw [← replicate_add,← replicate_succ];congr 1;omega
     have h1 : Multiset.replicate (4 * v+2 * t₂ * v - 3 * (t₂ + 3) - 1) 1 +
         Multiset.replicate (2 * t₁ * v - 3 * t₁ + 1) 1 =
         Multiset.replicate (2 * (r₁ + r₂) * v - 3 * (r₁ + r₂ + 1)) 1:=by
       rw [← replicate_add];congr 1
       have ha1 : 3 * (t₂ + 3)+1≤ 4 * v+2 * t₂ * v:=by nlinarith only [hv4]
       have ha2 : 3 * t₁ ≤ 2 * t₁ * v:=by nlinarith only [hv4,ht1_ge]
       omega
     rw [show 2+1=3 from rfl,← h3,← h1,cons_add];ac_rfl
   · rw [hfz,← replicate_add];congr 1;omega

private lemma _cw {p q s w v : ℕ} {Lb Lc : List ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLc_lo : ∀ y ∈ Lc,2≤ y) :
   let k:=max 0 (q - 2 - Lc.length)
   _a Lb k+2≤ q+s ∧
   q≤ _b Lc (q - 2 - k)+v - 1 ∧
   _a Lb k+3≤ _b Lc (q - 2 - k)+v:=by
 intro k
 have hk_le : k≤ Lb.length:=by simp only [k];omega
 by_cases h0 : q - 2≤ Lc.length
 · have hk0 : k=0:=by simp only [k];omega
   have hj_eq : q - 2 - k=q - 2:=by omega
   have hmc0 : _a Lb k=0:=by rw [hk0,_a];simp
   have hMc : 2 * (q - 2)≤ _b Lc (q - 2):=_a1 hLc_lo h0;rw [hj_eq,hmc0];omega
 · have hj_eq : q - 2 - k=Lc.length:=by simp only [k];omega
   have hMc : _b Lc Lc.length=Lc.sum:=by rw [_b,Nat.sub_self,List.drop_zero]
   have hcompl:=_x Lb hk_le
   have htail : Lb.length - k≤ _b Lb (Lb.length - k) :=
     _bO hLb_lo (Nat.sub_le _ _)
   have hdiff : Lb.length - k=p - 2:=by simp only [k];omega
   rw [hj_eq,hMc];omega

private lemma _cv {p q s w v : ℕ} {Lb Lc : List ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLc_lo : ∀ y ∈ Lc,2≤ y) :
   let k:=min Lb.length (q - 2)
   q≤ _b Lb k+w ∧
   _a Lc (q - 2 - k)+1≤ q+s ∧
   _a Lc (q - 2 - k)+1≤ _b Lb k+w:=by
 intro k
 by_cases h0 : q - 2≤ Lb.length
 · have hk_eq : k=q - 2:=by simp only [k];omega
   have hj0 : q - 2 - k=0:=by omega
   have hmc0 : _a Lc 0=0:=by rw [_a];simp
   have hMb : q - 2≤ _b Lb (q - 2):=_bO hLb_lo h0;rw [hj0,hmc0,hk_eq];omega
 · have hk_eq : k=Lb.length:=by simp only [k];omega
   have hj_le : q - 2 - k≤ Lc.length:=by omega
   have hMb : _b Lb Lb.length=Lb.sum:=by rw [_b,Nat.sub_self,List.drop_zero]
   have hcompl:=_x Lc hj_le
   have htail : 2 * (Lc.length - (q - 2 - k))≤ _b Lc (Lc.length - (q - 2 - k)) :=
     _a1 hLc_lo (Nat.sub_le _ _)
   have hdiff : Lc.length - (q - 2 - k)=p - 2:=by omega
   rw [hk_eq] at hcompl htail hdiff ⊢;rw [hMb];omega

private lemma _bd {p q s w v k : ℕ} {Lb Lc : List ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLc_lo : ∀ y ∈ Lc,2≤ y)
   (hkB : k < Lb.length) (hj1 : 1≤ q - 2 - k) (hjC : q - 2 - k≤ Lc.length)
   (hMb : _b Lb k+w < q) (hMc : _b Lc (q - 2 - k - 1)+v≤ q+1) : False:=by
 let j1:=q - 2 - k - 1;change _b Lc j1+v≤ q+1 at hMc
 have hj1_le : j1≤ Lc.length:=by omega
 have h1:=_ay hLb_sort (by omega : k≤ Lb.length)
 have h2:=_ay hLc_sort hj1_le
 have hB1 : (k : ℤ) * ((p : ℤ)+1)≤ ((Lb.length - k : ℕ) : ℤ) * ((q : ℤ) - 4):=by
   have ha : (k : ℤ) * (Lb.sum : ℤ)≤ (Lb.length : ℤ) * (_b Lb k : ℤ):=by
     exact_mod_cast h1
   have hb : (Lb.length : ℤ)=(k : ℤ)+((Lb.length - k : ℕ) : ℤ):=by omega
   have hc : (p : ℤ)+1≤ (Lb.sum : ℤ) - (_b Lb k : ℤ):=by omega
   have hd : (_b Lb k : ℤ)≤ (q : ℤ) - 4:=by omega
   have hnn1 : (0 : ℤ)≤ k:=by omega
   have hnn2 : (0 : ℤ)≤ ((Lb.length - k : ℕ) : ℤ):=by omega
   nlinarith only [ha,hb,hc,hd,hnn1,hnn2]
 have hC1 : (j1 : ℤ) * ((p : ℤ)+1)≤ ((Lc.length - j1 : ℕ) : ℤ) * ((q : ℤ) - 2):=by
   have ha : (j1 : ℤ) * (Lc.sum : ℤ)≤ (Lc.length : ℤ) * (_b Lc j1 : ℤ):=by
     exact_mod_cast h2
   have hb : (Lc.length : ℤ)=(j1 : ℤ)+((Lc.length - j1 : ℕ) : ℤ):=by omega
   have hc : (p : ℤ)+1≤ (Lc.sum : ℤ) - (_b Lc j1 : ℤ):=by omega
   have hd : (_b Lc j1 : ℤ)≤ (q : ℤ) - 2:=by omega
   have hnn1 : (0 : ℤ)≤ j1:=by omega
   have hnn2 : (0 : ℤ)≤ ((Lc.length - j1 : ℕ) : ℤ):=by omega
   nlinarith only [ha,hb,hc,hd,hnn1,hnn2]
 have hsum_kj : (k : ℤ)+(j1 : ℤ)=(q : ℤ) - 3:=by omega
 have hsum_rem : ((Lb.length - k : ℕ) : ℤ)+((Lc.length - j1 : ℕ) : ℤ)=(p : ℤ) - 1:=by omega
 have hnn_rem : (0 : ℤ)≤ ((Lb.length - k : ℕ) : ℤ):=by omega
 have hp4_z : (4 : ℤ)≤ p:=by omega
 have hpq_z : (p : ℤ)≤ q:=by omega
 have hadd : ((q : ℤ) - 3) * ((p : ℤ)+1)≤ ((p : ℤ) - 1) * ((q : ℤ) - 2):=by
   nlinarith only [hB1,hC1,hsum_kj,hsum_rem,hnn_rem]
 have hq5 : q≤ 5:=by
   have : (q : ℤ)≤ 5:=by nlinarith only [hadd,hp4_z,hpq_z]
   omega
 have hMc_ge : 2 * j1≤ _b Lc j1:=_a1 hLc_lo hj1_le
 by_cases hq4 : q=4
 · have hp4_eq : p=4:=by omega
   have hMb0 : _b Lb k=0:=by omega
   have hk0 : k=0:=by
     by_contra hne
     have h1z : (5 : ℤ)≤ (k : ℤ) * ((p : ℤ)+1):=by
       have hk1 : (1 : ℤ)≤ k:=by omega
       have hp_eq : (p : ℤ)=4:=by omega
       nlinarith only [hk1,hp_eq]
     have h2z : ((Lb.length - k : ℕ) : ℤ) * ((q : ℤ) - 4)=0:=by rw [hq4];ring
     nlinarith only [hB1,h1z,h2z]
   have hj1_eq : j1=1:=by omega
   have hv3_eq : v=3:=by omega
   have hMc2 : _b Lc 1≤ 2:=by rw [← hj1_eq];omega
   have hSC_ge : Lc.sum≥ 7:=by omega
   have hmul : 1 * Lc.sum≤ Lc.length * _b Lc 1:=by simpa [hj1_eq] using h2
   have hC3 : Lc.length≤ 3:=by omega
   nlinarith only [hmul,hMc2,hSC_ge,hC3]
 · have hq5_eq : q=5:=by omega
   have hp5_eq : p=5:=by
     have hqz : (q : ℤ)=5:=by omega
     have : (p : ℤ)=5:=by nlinarith only [hadd,hqz,hp4_z,hpq_z]
     omega
   have hk0 : k=0:=by
     have hrem_le : ((Lb.length - k : ℕ) : ℤ)≤ 4:=by omega
     have hpz : (p : ℤ)=5:=by omega
     have hqz : (q : ℤ)=5:=by omega
     by_contra hne
     have hk1 : (1 : ℤ)≤ k:=by omega
     nlinarith only [hB1,hrem_le,hpz,hqz,hk1]
   have hj1_eq : j1=2:=by omega
   omega

private lemma _co {p q s w v k : ℕ} {Lb Lc : List ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hkB : k < Lb.length) (hj1 : 1≤ q - 2 - k) (hjC : q - 2 - k≤ Lc.length)
   (hMb : _b Lb k+w≤ q) (hMc : _b Lc (q - 2 - k - 1)+v≤ q) : False:=by
 let j1:=q - 2 - k - 1;change _b Lc j1+v≤ q at hMc
 have h1:=_ay hLb_sort (by omega : k≤ Lb.length)
 have h2:=_ay hLc_sort (by omega : j1≤ Lc.length)
 have hB1 : (k : ℤ) * (p : ℤ)≤ ((Lb.length - k : ℕ) : ℤ) * ((q : ℤ) - 3):=by
   have ha : (k : ℤ) * (Lb.sum : ℤ)≤ (Lb.length : ℤ) * (_b Lb k : ℤ):=by exact_mod_cast h1
   have hb : (Lb.length : ℤ)=(k : ℤ)+((Lb.length - k : ℕ) : ℤ):=by omega
   have hc : (p : ℤ)≤ (Lb.sum : ℤ) - (_b Lb k : ℤ):=by omega
   have hd : (_b Lb k : ℤ)≤ (q : ℤ) - 3:=by omega
   have hnn1 : (0 : ℤ)≤ k:=by omega
   have hnn2 : (0 : ℤ)≤ ((Lb.length - k : ℕ) : ℤ):=by omega
   nlinarith only [ha,hb,hc,hd,hnn1,hnn2]
 have hC1 : (j1 : ℤ) * (p : ℤ)≤ ((Lc.length - j1 : ℕ) : ℤ) * ((q : ℤ) - 3):=by
   have ha : (j1 : ℤ) * (Lc.sum : ℤ)≤ (Lc.length : ℤ) * (_b Lc j1 : ℤ):=by exact_mod_cast h2
   have hb : (Lc.length : ℤ)=(j1 : ℤ)+((Lc.length - j1 : ℕ) : ℤ):=by omega
   have hc : (p : ℤ)≤ (Lc.sum : ℤ) - (_b Lc j1 : ℤ):=by omega
   have hd : (_b Lc j1 : ℤ)≤ (q : ℤ) - 3:=by omega
   have hnn1 : (0 : ℤ)≤ j1:=by omega
   have hnn2 : (0 : ℤ)≤ ((Lc.length - j1 : ℕ) : ℤ):=by omega
   nlinarith only [ha,hb,hc,hd,hnn1,hnn2]
 have hsum_kj : (k : ℤ)+(j1 : ℤ)=(q : ℤ) - 3:=by omega
 have hsum_rem : ((Lb.length - k : ℕ) : ℤ)+((Lc.length - j1 : ℕ) : ℤ)=(p : ℤ) - 1:=by omega
 have hq4 : (4 : ℤ)≤ q:=by omega
 have hp4_z : (4 : ℤ)≤ p:=by omega
 nlinarith only [hB1,hC1,hsum_kj,hsum_rem,hq4,hp4_z]

private lemma _au {p q s w v k : ℕ} {Lb Lc : List ℕ}
   (hs2 : 2≤ s) (hwv7 : 7≤ w+v)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·))
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLc_lo : ∀ y ∈ Lc,2≤ y)
   (hkB : k < Lb.length) (hj1 : 1≤ q - 2 - k) (hjC : q - 2 - k≤ Lc.length)
   (hmb : q+s≤ _a Lb (k+1)+2)
   (hsum : 2 * (q+s)≤ _a Lb (k+1)+_a Lc (q - 2 - k)+2) : False:=by
 let j:=q - 2 - k;change j≤ Lc.length at hjC;change 2 * (q+s)≤ _a Lb (k+1)+_a Lc j+2 at hsum
 have hk1_le : k+1≤ Lb.length:=by omega
 have hb_tail : _a Lb (k+1)+2 * (Lb.length - (k+1))≤ Lb.sum:=by
   rcases _bo hLb_sort hLb_lo hk1_le with h1 | h2
   · omega
   · exact h2
 have hc_tail : _a Lc j+2 * (Lc.length - j)≤ Lc.sum:=by
   have hcompl:=_x Lc hjC;have h2:=_a1 hLc_lo (Nat.sub_le Lc.length j);omega
 omega

private lemma _bX {p q s w v : ℕ} {Lb Lc : List ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLb_hi : ∀ x ∈ Lb,x≤ w)
   (hLc_lo : ∀ y ∈ Lc,2≤ y) (hLc_hi : ∀ y ∈ Lc,y≤ v) :
   let lo:=max 0 (q - 2 - Lc.length);let hi:=min Lb.length (q - 2)
   (∃ k,lo≤ k∧k≤ hi ∧
     q≤ _b Lb k+w∧_a Lb k+2≤ q+s ∧
     _a Lc (q - 2 - k)+1≤ q+s∧q≤ _b Lc (q - 2 - k)+v - 1 ∧
     _a Lc (q - 2 - k)+1≤ _b Lb k+w ∧
     _a Lb k+3≤ _b Lc (q - 2 - k)+v) ∨
   (∃ k,lo≤ k∧k < hi ∧
     _a Lb (k+1)+2≤ q+s∧q≤ _b Lc (q - 2 - (k+1))+v - 1 ∧
     _b Lb k+w < _a Lc (q - 2 - k)+1 ∧
     _b Lc (q - 2 - (k+1))+v < _a Lb (k+1)+3):=by
 intro lo hi
 have hlohi : lo≤ hi:=by simp only [lo,hi];omega
 let P₁ := fun k => q≤ _b Lb k+w;let P₂ := fun k => _a Lc (q - 2 - k)+1≤ q+s;let P₃ := fun k => _a Lc (q - 2 - k)+1≤ _b Lb k+w;let Q₁ := fun k => _a Lb k+2≤ q+s;let Q₂ := fun k => q≤ _b Lc (q - 2 - k)+v - 1;let Q₃ := fun k => _a Lb k+3≤ _b Lc (q - 2 - k)+v
 by_cases hjump33 : ∃ k,lo≤ k∧k < hi∧Q₁ (k+1)∧Q₂ (k+1) ∧ ¬ P₃ k ∧ ¬ Q₃ (k+1)
 · right;rcases hjump33 with ⟨k,hklo,hkhi,hQ1,hQ2,hP3,hQ3⟩;exact ⟨k,hklo,hkhi,hQ1,hQ2,Nat.lt_of_not_le hP3,Nat.lt_of_not_le hQ3⟩
 · left;push Not at hjump33;have hP_hi:=_cv hp4 hpq hs2 hw3 hv3 hBC hSB hSC hLb_lo hLc_lo;have hQ_lo:=_cw hp4 hpq hs2 hw3 hv3 hBC hSB hSC hLb_lo hLc_lo
   have hres : ∃ k,lo≤ k∧k≤ hi∧P₁ k∧P₂ k∧P₃ k∧Q₁ k∧Q₂ k∧Q₃ k:=by
     refine _cp hlohi P₁ P₂ P₃ Q₁ Q₂ Q₃ hP_hi hQ_lo ?_;intro k hklo hkhi
     have hkB : k < Lb.length:=by simp only [hi] at hkhi;omega
     have hj1 : 1≤ q - 2 - k:=by simp only [hi] at hkhi;omega
     have hjC : q - 2 - k≤ Lc.length:=by simp only [lo] at hklo;omega
     have hgc_b : _a Lb (k+1)≤ _b Lb k+w :=
       _at hLb_sort hkB hLb_hi
     have hgc_c : _a Lc (q - 2 - k)≤ _b Lc (q - 2 - k - 1)+v:=by
       have h1:=_at hLc_sort (by omega : q - 2 - k - 1 < Lc.length) hLc_hi
       rwa [show q - 2 - k - 1+1=q - 2 - k by omega] at h1
     have hsub_eq : q - 2 - (k+1)=q - 2 - k - 1:=by omega
     refine ⟨?_,?_,?_⟩
     · intro hnp1;have hMb : _b Lb k+w < q:=Nat.lt_of_not_le hnp1
       refine ⟨by omega,?_,?_⟩
       · by_contra hnq2
         exact _bd hp4 hpq hs2 hw3 hv3 hwv7 hBC hSB hSC hLb_sort hLc_sort hLc_lo
           hkB hj1 hjC hMb (by rw [← hsub_eq];omega)
       · by_contra hnq3
         exact _bd hp4 hpq hs2 hw3 hv3 hwv7 hBC hSB hSC hLb_sort hLc_sort hLc_lo
           hkB hj1 hjC hMb (by rw [← hsub_eq];omega)
     · intro hnp2
       have hmc : q+s≤ _a Lc (q - 2 - k):=by
         have:=Nat.lt_of_not_le hnp2;omega
       refine ⟨?_,?_,?_⟩
       · by_contra hnq1
         exact _au hs2 hwv7 hBC hSB hSC hLb_sort hLb_lo hLc_lo hkB hj1 hjC
           (by omega) (by omega)
       · by_contra hnq2
         dsimp only [Q₂] at hnq2;rw [hsub_eq] at hnq2;omega
       · by_contra hnq3
         dsimp only [Q₃] at hnq3;rw [hsub_eq] at hnq3
         exact _au hs2 hwv7 hBC hSB hSC hLb_sort hLb_lo hLc_lo hkB hj1 hjC
           (by omega) (by omega)
     · intro hnp3;have hP3' : _b Lb k+w < _a Lc (q - 2 - k)+1:=Nat.lt_of_not_le hnp3
       have hQ1' : Q₁ (k+1):=by
         by_contra hnq1
         exact _au hs2 hwv7 hBC hSB hSC hLb_sort hLb_lo hLc_lo hkB hj1 hjC
           (by omega) (by omega)
       have hQ2' : Q₂ (k+1):=by
         by_contra hnq2
         dsimp only [Q₂] at hnq2;rw [hsub_eq] at hnq2
         exact _co hp4 hpq hs2 hw3 hv3 hBC hSB hSC hLb_sort hLc_sort hkB hj1 hjC
           (by omega) (by omega)
       exact ⟨hQ1',hQ2',hjump33 k hklo hkhi hQ1' hQ2' hnp3⟩
   rcases hres with ⟨k,h1,h2,hp1,hp2,hp3,hq1,hq2,hq3⟩;exact ⟨k,h1,h2,hp1,hq1,hp2,hq2,hp3,hq3⟩

private lemma _cb {p q s w v k : ℕ} {Lb Lc : List ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hkB : k≤ Lb.length) (hjC : q - 2 - k≤ Lc.length) (hkq : k≤ q - 2)
   (hMb : _b Lb k+w=q) (hMc : _b Lc (q - 2 - k)+v=q+1) : False:=by
 let j:=q - 2 - k;change j≤ Lc.length at hjC;change _b Lc j+v=q+1 at hMc;have h1:=_ay hLb_sort hkB;have h2:=_ay hLc_sort hjC
 have hB1 : (k : ℤ) * (p : ℤ)≤ ((Lb.length - k : ℕ) : ℤ) * ((q : ℤ) - 2):=by
   have ha : (k : ℤ) * (Lb.sum : ℤ)≤ (Lb.length : ℤ) * (_b Lb k : ℤ):=by exact_mod_cast h1
   have hb : (Lb.length : ℤ)=(k : ℤ)+((Lb.length - k : ℕ) : ℤ):=by omega
   have hc : (p : ℤ)≤ (Lb.sum : ℤ) - (_b Lb k : ℤ):=by omega
   have hd : (_b Lb k : ℤ)≤ (q : ℤ) - 2:=by omega
   have hnn1 : (0 : ℤ)≤ k:=by omega
   have hnn2 : (0 : ℤ)≤ ((Lb.length - k : ℕ) : ℤ):=by omega
   nlinarith only [ha,hb,hc,hd,hnn1,hnn2]
 have hC1 : (j : ℤ) * (p : ℤ)≤ ((Lc.length - j : ℕ) : ℤ) * ((q : ℤ) - 2):=by
   have ha : (j : ℤ) * (Lc.sum : ℤ)≤ (Lc.length : ℤ) * (_b Lc j : ℤ):=by exact_mod_cast h2
   have hb : (Lc.length : ℤ)=(j : ℤ)+((Lc.length - j : ℕ) : ℤ):=by omega
   have hc : (p : ℤ)≤ (Lc.sum : ℤ) - (_b Lc j : ℤ):=by omega
   have hd : (_b Lc j : ℤ)≤ (q : ℤ) - 2:=by omega
   have hnn1 : (0 : ℤ)≤ j:=by omega
   have hnn2 : (0 : ℤ)≤ ((Lc.length - j : ℕ) : ℤ):=by omega
   nlinarith only [ha,hb,hc,hd,hnn1,hnn2]
 have hsum_kj : (k : ℤ)+(j : ℤ)=(q : ℤ) - 2:=by omega
 have hsum_rem : ((Lb.length - k : ℕ) : ℤ)+((Lc.length - j : ℕ) : ℤ)=(p : ℤ) - 2:=by omega
 have hq4 : (4 : ℤ)≤ q:=by omega
 nlinarith only [hB1,hC1,hsum_kj,hsum_rem,hq4]

private lemma _ca {p q s w v k : ℕ} {Lb Lc : List ℕ}
   (hs2 : 2≤ s) (hwv7 : 7≤ w+v)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·))
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLc_lo : ∀ y ∈ Lc,2≤ y)
   (hkB : k≤ Lb.length) (hjC : q - 2 - k≤ Lc.length) (hkq : k≤ q - 2)
   (hmb : _a Lb k+2=q+s) (hmc : _a Lc (q - 2 - k)+1=q+s) : False:=by
 let j:=q - 2 - k;change j≤ Lc.length at hjC;change _a Lc j+1=q+s at hmc
 have hq2 : 2≤ q:=by
   by_contra hlt
   have hj0 : j=0:=by omega
   rw [hj0,_a] at hmc;simp at hmc;omega
 have hb_tail : _a Lb k+2 * (Lb.length - k)≤ Lb.sum:=by
   rcases _bo hLb_sort hLb_lo hkB with h1 | h2
   · omega
   · exact h2
 have hc_tail : _a Lc j+2 * (Lc.length - j)≤ Lc.sum:=by
   have hcompl:=_x Lc hjC;have h2:=_a1 hLc_lo (Nat.sub_le Lc.length j);omega
 omega

private lemma _bM {q v k j : ℕ} (hv4 : 4≤ v)
   (hq_eq : q+1=(j+1) * v) (h3k : 3 * k=q+1) (hjk : k+j=q - 2) : False:=by
 have h3j : 2 * (q+1)=3 * (j+1)+6:=by omega
 have hv2 : 3≤ 2 * v:=by omega
 have hq_z : (q : ℤ)+1=((j : ℤ)+1) * (v : ℤ):=by exact_mod_cast hq_eq
 have h3j_z : 2 * ((q : ℤ)+1)=3 * ((j : ℤ)+1)+6:=by exact_mod_cast h3j
 have hprod_z : ((j : ℤ)+1) * (2 * (v : ℤ) - 3)=6:=by nlinarith only [hq_z,h3j_z]
 have hprod : (j+1) * (2 * v - 3)=6:=by zify [hv2];exact hprod_z
 have hj1_ge : 1≤ j+1:=by omega
 have h2v3_ge : 5≤ 2 * v - 3:=by omega
 have hj1_le1 : j+1≤ 1:=by nlinarith only [hprod,hj1_ge,h2v3_ge]
 have hj0 : j=0:=by omega
 rw [hj0] at hprod;omega

private lemma _bL {p v x_rem y_rem : ℕ} (hp4 : 4≤ p) (hv4 : 4≤ v)
   (h3x : 3 * x_rem=p - 2) (hvy : v * (y_rem+1)=p+1) (hxy : x_rem+y_rem=p - 3) :
   False:=by
 have h3y : 3 * y_rem=2 * p - 7:=by omega
 have h3y1 : 3 * (y_rem+1)=2 * p - 4:=by omega
 have hprod : v * (2 * p - 4)=3 * p+3:=by
   have h1 : v * (3 * (y_rem+1))=3 * (v * (y_rem+1)):=by ring
   rw [h3y1,hvy] at h1;omega
 have hp4_le : 2 * p - 4+4=2 * p:=by omega
 nlinarith only [hprod,hv4,hp4,hp4_le]

private lemma _bS {p q s w v k : ℕ} {Lb Lc : List ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLb_hi : ∀ x ∈ Lb,x≤ w)
   (hLc_lo : ∀ y ∈ Lc,2≤ y) (hLc_hi : ∀ y ∈ Lc,y≤ v)
   (h1w : ∀ x ∈ Lb,x=1∨x=w)
   (hk_lo : max 0 (q - 2 - Lc.length)≤ k) (hk_hi : k≤ min Lb.length (q - 2))
   (hU1 : _a Lb k+2≤ q+s)
   (hU3 : _a Lb k+3≤ _b Lc (q - 2 - k)+v)
   (hMc_eq : _b Lc (q - 2 - k)+v=q+1)
   (hMb_gt : q - 2 < _b Lb k)
   (hmod : (q - 1 - _a Lb k) % (w - 1)=0)
   (hmin_valid : max 0 (q - 2 - Lc.length) < k →
     ¬ (q≤ _b Lb (k - 1)+w∧_a Lb (k - 1)+2≤ q+s ∧
        _a Lc (q - 2 - (k - 1))+1≤ q+s∧q≤ _b Lc (q - 2 - (k - 1))+v - 1 ∧
        _a Lc (q - 2 - (k - 1))+1≤ _b Lb (k - 1)+w ∧
        _a Lb (k - 1)+3≤ _b Lc (q - 2 - (k - 1))+v)) : False:=by
 let j:=q - 2 - k;change _a Lb k+3≤ _b Lc j+v at hU3;change _b Lc j+v=q+1 at hMc_eq
 have hk_gt_lo : max 0 (q - 2 - Lc.length) < k:=by
   by_contra hle
   have hkeq : k=max 0 (q - 2 - Lc.length):=by omega
   by_cases h0 : q - 2≤ Lc.length
   · have hk0 : k=0:=by omega
     have hj_eq : j=q - 2:=by omega
     have h2:=_a1 hLc_lo h0;rw [hj_eq] at hMc_eq;omega
   · have hj_eq : j=Lc.length:=by omega
     have hMcC : _b Lc Lc.length=Lc.sum:=by rw [_b,Nat.sub_self,List.drop_zero]
     rw [hj_eq,hMcC] at hMc_eq;omega
 have hkm1_le : k - 1 < Lb.length:=by omega
 have hk_le : k≤ Lb.length:=by omega
 have hj_lt : j < Lc.length:=by omega
 have hj_succ : q - 2 - (k - 1)=j+1:=by omega
 have hgc_c : _a Lc (j+1)≤ _b Lc j+Lc[0]'(by omega) :=
   _ae hLc_sort hj_lt
 have hLc0 : Lc[0]'(by omega)≤ v:=hLc_hi _ (getElem_mem (by omega))
 have hL1_prev : q≤ _b Lb (k - 1)+w:=by
   by_contra hlt
   have hlt' : _b Lb (k - 1)+w < q:=Nat.lt_of_not_le hlt
   exact _bd hp4 hpq hs2 hw3 hv3 hwv7 hBC hSB hSC hLb_sort hLc_sort hLc_lo
     hkm1_le (by omega) (by omega) hlt' (by
       have : q - 2 - (k - 1) - 1=j:=by omega
       rw [this];omega)
 have hL2_prev : _a Lc (j+1)+1≤ q+s:=by omega
 have hU1_prev : _a Lb (k - 1)+2≤ q+s:=by
   have:=_aD Lb (by omega : k - 1≤ k);omega
 have hMc_mono : _b Lc j≤ _b Lc (j+1):=_aC Lc (by omega)
 have hU2_prev : q≤ _b Lc (j+1)+v - 1:=by omega
 have hU3_prev : _a Lb (k - 1)+3≤ _b Lc (j+1)+v:=by
   have h1:=_aD Lb (by omega : k - 1≤ k);omega
 have hL3_prev : _a Lc (j+1)+1≤ _b Lb (k - 1)+w:=by
   have hMb_mod:=_c8 hw3 h1w hk_le;have hmb_mod:=_b3 hw3 h1w hk_le
   have hmod_Mb : _b Lb k % (w - 1)=(q - 1) % (w - 1):=by
     have hmin_le_q : _a Lb k≤ q - 1:=by omega
     exact hMb_mod.trans (hmb_mod.symm.trans (_aw hmin_le_q hmod))
   let idx:=Lb.length - k
   have hidx : idx < Lb.length:=by omega
   have hstep_eq : _b Lb k=_b Lb (k - 1)+Lb[idx]'hidx:=by
     have h1:=_x Lb (by omega : idx≤ Lb.length)
     have h2:=_x Lb (by omega : idx+1≤ Lb.length)
     rw [show Lb.length - idx=k by omega] at h1
     rw [show Lb.length - (idx+1)=k - 1 by omega] at h2
     have htake : _a Lb (idx+1)=_a Lb idx+Lb[idx]'hidx:=by
       simp only [_a,List.take_succ_eq_append_getElem hidx,sum_append,List.sum_singleton]
     omega
   rcases h1w (Lb[idx]'hidx) (getElem_mem hidx) with hidx1 | hidxw
   · by_cases hbig : q+2≤ _b Lb (k - 1)+w
     · omega
     · have hw3_eq : w=3:=by omega
       have hMb_eq : _b Lb k=q - 1:=by omega
       have hmin_idx : _a Lb idx=idx:=by
         have hle1 : ∀ x ∈ Lb.take idx,x≤ 1:=fun x hx => by
           rcases mem_iff_getElem.mp hx with ⟨t,ht,rfl⟩
           have ht' : t < idx:=by rw [length_take] at ht;omega
           have hget : (Lb.take idx)[t]'ht=Lb[t]'(by omega):=getElem_take
           rw [hget]
           have:=_e hLb_sort (by omega : t≤ idx) hidx
           omega
         have hsum_le : (Lb.take idx).sum≤ (Lb.take idx).length * 1:=_Q hle1
         have hsum_ge:=_c9 hLb_lo (by omega : idx≤ Lb.length)
         rw [length_take,Nat.min_eq_left (by omega)] at hsum_le
         rw [_a] at hsum_ge ⊢;omega
       have hcompl:=_x Lb (by omega : idx≤ Lb.length)
       rw [show Lb.length - idx=k by omega,hmin_idx,hMb_eq] at hcompl
       omega
   · have hprev_eq : _b Lb (k - 1)+w=_b Lb k:=by omega
     by_cases hbig : q+2≤ _b Lb k
     · omega
     · have hne_qm1 : _b Lb k≠ q - 1:=by omega
       have hne_q : _b Lb k≠ q:=by
         intro hEq
         have h1 : (q - 1+1) % (w - 1)=(q - 1) % (w - 1):=by
           conv_lhs => rw [show q - 1+1=q by omega,← hEq]
           exact hmod_Mb
         exact _bF (by omega : 1≤ 1) (by omega : 1 < w - 1) h1
       have hMb_eq : _b Lb k=q+1:=by omega
       have hw3_eq : w=3:=by
         by_contra hne3
         have h1 : (q - 1+2) % (w - 1)=(q - 1) % (w - 1):=by
           conv_lhs => rw [show q - 1+2=q+1 by omega,← hMb_eq]
           exact hmod_Mb
         exact _bF (by omega : 1≤ 2) (by omega : 2 < w - 1) h1
       by_cases hok : _a Lc (j+1)+1≤ _b Lb k
       · omega
       · have hmc_eq : _a Lc (j+1)=q+1:=by omega
         have hLc0_eq : Lc[0]'(by omega)=v:=by omega
         have hLc_all_v : ∀ y ∈ Lc,y=v:=fun y hy => by
           rcases mem_iff_getElem.mp hy with ⟨t,ht,rfl⟩;have h1:=_e hLc_sort (Nat.zero_le t) ht;have h2:=hLc_hi Lc[t] (getElem_mem ht);omega
         have hMc_eq_mul : _b Lc j=j * v:=by
           rw [_b]
           have hge : (Lc.drop (Lc.length - j)).length * v≤ (Lc.drop (Lc.length - j)).sum :=
             _V (fun y hy => by rw [hLc_all_v y (mem_of_mem_drop hy)])
           have hle : (Lc.drop (Lc.length - j)).sum≤ (Lc.drop (Lc.length - j)).length * v :=
             _Q (fun y hy => by rw [hLc_all_v y (mem_of_mem_drop hy)])
           rw [length_drop,Nat.sub_sub_self (by omega)] at hge hle
           omega
         have hMb_eq_mul : _b Lb k=k * 3:=by
           rw [_b];have hidx_eq : Lb.length - k=idx:=rfl;rw [hidx_eq]
           have hall3 : ∀ x ∈ Lb.drop idx,x=3:=fun x hx => by
             rcases mem_iff_getElem.mp hx with ⟨t,ht,rfl⟩
             have hlt_len : idx+t < Lb.length:=by rw [length_drop] at ht;omega
             have hget : (Lb.drop idx)[t]'ht=Lb[idx+t]'hlt_len:=getElem_drop;rw [hget];have h1:=_e hLb_sort (Nat.le_add_right idx t) hlt_len;have h2:=hLb_hi _ (getElem_mem hlt_len);omega
           have hge:=_V (L:=Lb.drop idx) (a:=3) (fun x hx => by rw [hall3 x hx])
           have hle:=_Q (L:=Lb.drop idx) (a:=3) (fun x hx => by rw [hall3 x hx])
           rw [length_drop,show Lb.length - idx=k by omega] at hge hle
           omega
         have hv4 : 4≤ v:=by clear * - hw3_eq hwv7;omega
         have hq_eq : q+1=(j+1) * v:=by
           have : _b Lc j+v=(j+1) * v:=by rw [hMc_eq_mul];ring
           clear * - this hMc_eq;omega
         have h3k : 3 * k=q+1:=by clear * - hMb_eq hMb_eq_mul;omega
         have hjk : k+j=q - 2:=by dsimp only [j];clear * - hk_hi;omega
         exact absurd (_bM hv4 hq_eq h3k hjk) id
 exact hmin_valid hk_gt_lo ⟨hL1_prev,hU1_prev,by rwa [hj_succ],by rwa [hj_succ],
   by rwa [hj_succ],by rwa [hj_succ]⟩

private lemma _bR {p q s w v k : ℕ} {Lb Lc : List ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLb_hi : ∀ x ∈ Lb,x≤ w)
   (hLc_lo : ∀ y ∈ Lc,2≤ y) (hLc_hi : ∀ y ∈ Lc,y≤ v)
   (h1w : ∀ x ∈ Lb,x=1∨x=w)
   (hk_lo : max 0 (q - 2 - Lc.length)≤ k) (hk_hi : k≤ min Lb.length (q - 2))
   (hL1 : q≤ _b Lb k+w)
   (hL3 : _a Lc (q - 2 - k)+1≤ _b Lb k+w)
   (hmc_eq : _a Lc (q - 2 - k)+1=q+s)
   (hmb_lt : _a Lb k < q+s - w)
   (hmod : (q+s - 2 - _a Lb k) % (w - 1)=0)
   (hmax_valid : k < min Lb.length (q - 2) →
     ¬ (q≤ _b Lb (k+1)+w∧_a Lb (k+1)+2≤ q+s ∧
        _a Lc (q - 2 - (k+1))+1≤ q+s∧q≤ _b Lc (q - 2 - (k+1))+v - 1 ∧
        _a Lc (q - 2 - (k+1))+1≤ _b Lb (k+1)+w ∧
        _a Lb (k+1)+3≤ _b Lc (q - 2 - (k+1))+v)) : False:=by
 let j:=q - 2 - k;change _a Lc j+1≤ _b Lb k+w at hL3;change _a Lc j+1=q+s at hmc_eq
 have hk_lt_hi : k < min Lb.length (q - 2):=by
   by_contra hge
   have hkeq : k=min Lb.length (q - 2):=by omega
   by_cases h0 : q - 2≤ Lb.length
   · have hk_eq : k=q - 2:=by omega
     have hj0 : j=0:=by omega
     have hmc0 : _a Lc 0=0:=by rw [_a];simp
     rw [hj0,hmc0] at hmc_eq;omega
   · have hk_eq : k=Lb.length:=by omega
     have hj_le : j≤ Lc.length:=by omega
     have hcompl:=_x Lc hj_le;have htail:=_a1 hLc_lo (Nat.sub_le Lc.length j)
     have hdiff : Lc.length - j=p - 2:=by omega
     omega
 have hkB : k < Lb.length:=by omega
 have hj1 : 1≤ j:=by omega
 have hjC : j≤ Lc.length:=by omega
 have hj_pred : q - 2 - (k+1)=j - 1:=by omega
 have hgc_c : _a Lc j≤ _b Lc (j - 1)+Lc[0]'(by omega):=by
   have h:=_ae hLc_sort (by omega : j - 1 < Lc.length)
   rwa [show j - 1+1=j by omega] at h
 have hLc0 : Lc[0]'(by omega)≤ v:=hLc_hi _ (getElem_mem (by omega))
 have hL1_next : q≤ _b Lb (k+1)+w:=by
   have:=_aC Lb (by omega : k≤ k+1);omega
 have hL2_next : _a Lc (j - 1)+1≤ q+s:=by
   have:=_aD Lc (by omega : j - 1≤ j);omega
 have hL3_next : _a Lc (j - 1)+1≤ _b Lb (k+1)+w:=by
   have h1:=_aD Lc (by omega : j - 1≤ j)
   have h2:=_aC Lb (by omega : k≤ k+1)
   omega
 have hU2_next : q≤ _b Lc (j - 1)+v - 1:=by omega
 have htake_k : _a Lb (k+1)=_a Lb k+Lb[k]'hkB:=by
   simp only [_a,List.take_succ_eq_append_getElem hkB,sum_append,List.sum_singleton]
 have hU1_next : _a Lb (k+1)+2≤ q+s:=by
   by_contra hgt
   have hLk : Lb[k]'hkB≤ w:=hLb_hi _ (getElem_mem hkB)
   exact _au hs2 hwv7 hBC hSB hSC hLb_sort hLb_lo hLc_lo hkB hj1 hjC
     (by omega) (by change 2 * (q+s)≤ _a Lb (k+1)+_a Lc j+2;omega)
 have hU3_next : _a Lb (k+1)+3≤ _b Lc (j - 1)+v:=by
   by_contra hlt
   rcases h1w (Lb[k]'hkB) (getElem_mem hkB) with hk1 | hkw
   · have hw3_eq : w=3:=by omega
     have hmb_eq : _a Lb k=q+s - 4:=by omega
     have hle1 : ∀ x ∈ Lb.take k,x≤ 1:=fun x hx => by
       rcases mem_iff_getElem.mp hx with ⟨t,ht,rfl⟩
       have ht' : t < k:=by rw [length_take] at ht;omega
       have hget : (Lb.take k)[t]'ht=Lb[t]'(by omega):=getElem_take
       rw [hget]
       have:=_e hLb_sort (by omega : t≤ k) hkB
       omega
     have hsum_le:=_Q hle1
     rw [length_take,Nat.min_eq_left (by omega)] at hsum_le
     have hmin_le_k : _a Lb k≤ k:=by rw [_a];omega
     have hs2_eq : s=2:=by omega
     have hk_eq : k=q - 2:=by omega
     omega
   · by_cases hbig : q+s≤ _a Lb (k+1)+2
     · have hsub : q+s - 2 - _a Lb k=w:=by rw [hkw] at htake_k;omega
       rw [hsub] at hmod
       have h1 : (w - 1+1) % (w - 1)=0:=by rwa [show w - 1+1=w by omega]
       rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 1 < w - 1)] at h1
       omega
     · have hmb1_eq : _a Lb (k+1)=q+s - 3:=by omega
       have hmb_eq : _a Lb k+w=q+s - 3:=by rw [hkw] at htake_k;omega
       have hw3_eq : w=3:=by
         have hsub : q+s - 2 - _a Lb k=w+1:=by omega
         rw [hsub] at hmod
         have : w+1=(w - 1)+2:=by omega
         rw [this,Nat.add_mod_left] at hmod
         by_contra hne3
         have hw4 : 4≤ w:=by omega
         rw [Nat.mod_eq_of_lt (by omega : 2 < w - 1)] at hmod;omega
       have hMc_eq : _b Lc (j - 1)+v=q+s - 1:=by omega
       have hLc0_eq : Lc[0]'(by omega)=v:=by omega
       have hLc_all_v : ∀ y ∈ Lc,y=v:=fun y hy => by
         rcases mem_iff_getElem.mp hy with ⟨t,ht,rfl⟩;have h1:=_e hLc_sort (Nat.zero_le t) ht;have h2:=hLc_hi _ (getElem_mem ht);omega
       have hLb_tail3 : ∀ x ∈ Lb.drop (k+1),x=3:=fun x hx => by
         rcases mem_iff_getElem.mp hx with ⟨t,ht,rfl⟩
         have hlt_len : k+1+t < Lb.length:=by rw [length_drop] at ht;omega
         have hget : (Lb.drop (k+1))[t]'ht=Lb[k+1+t]'hlt_len:=getElem_drop;rw [hget]
         have h1:=_e hLb_sort (by omega : k≤ k+1+t) hlt_len
         have h2:=hLb_hi _ (getElem_mem hlt_len);omega
       have hcompl_b:=_x Lb (by omega : k+1≤ Lb.length)
       have hMb_tail : _b Lb (Lb.length - (k+1))=(Lb.length - (k+1)) * 3:=by
         rw [_b,Nat.sub_sub_self (by omega : k+1≤ Lb.length)]
         have hge:=_V (L:=Lb.drop (k+1)) (a:=3)
           (fun x hx => by rw [hLb_tail3 x hx])
         have hle:=_Q (L:=Lb.drop (k+1)) (a:=3)
           (fun x hx => by rw [hLb_tail3 x hx])
         rw [length_drop] at hge hle;omega
       have hcompl_c:=_x Lc hjC
       have hMc_tail : _b Lc (Lc.length - j)=(Lc.length - j) * v:=by
         rw [_b,Nat.sub_sub_self hjC]
         have hge:=_V (L:=Lc.drop j) (a:=v)
           (fun y hy => by rw [hLc_all_v y (mem_of_mem_drop hy)])
         have hle:=_Q (L:=Lc.drop j) (a:=v)
           (fun y hy => by rw [hLc_all_v y (mem_of_mem_drop hy)])
         rw [length_drop] at hge hle;omega
       let x_rem:=Lb.length - (k+1);let y_rem:=Lc.length - j;change _a Lc j+_b Lc y_rem=Lc.sum at hcompl_c;change _b Lc y_rem=y_rem * v at hMc_tail
       have h3x : 3 * x_rem=p - 2:=by
         dsimp only [x_rem];clear * - hp4 hpq hs2 hkB hcompl_b hMb_tail hmb1_eq hSB hw3_eq;omega
       have hvy : v * (y_rem+1)=p+1:=by
         have : y_rem * v+v=p+1:=by clear * - hcompl_c hMc_tail hmc_eq hSC;omega
         linarith only [this]
       have hxy : x_rem+y_rem=p - 3:=by
         dsimp only [x_rem,y_rem,j];clear * - hBC hkB hj1 hjC hk_hi;omega
       have hv4 : 4≤ v:=by clear * - hw3_eq hwv7;omega
       exact _bL hp4 hv4 h3x hvy hxy
 exact hmax_valid hk_lt_hi ⟨hL1_next,hU1_next,by rwa [hj_pred],by rwa [hj_pred],
   by rwa [hj_pred],by rwa [hj_pred]⟩

private lemma _bN {d p q s w v k : ℕ}
   {a b c : Multiset ℕ} {Lb Lc : List ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd : p+q+s=d)
   (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(Lb : Multiset ℕ))
   (hc_eq : c=v::ₘ(Lc : Multiset ℕ))
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ y ∈ c,0 < y)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLb_hi : ∀ x ∈ Lb,x≤ w)
   (hLc_lo : ∀ y ∈ Lc,2≤ y) (hLc_hi : ∀ y ∈ Lc,y≤ v)
   (hk_le : k≤ Lb.length) (hj_le : q - 2 - k≤ Lc.length) (hk_q : k≤ q - 2)
   (hL1 : q≤ _b Lb k+w) (hU1 : _a Lb k+2≤ q+s)
   (hL2 : _a Lc (q - 2 - k)+1≤ q+s) (hU2 : q≤ _b Lc (q - 2 - k)+v - 1)
   (hL3 : _a Lc (q - 2 - k)+1≤ _b Lb k+w)
   (hU3 : _a Lb k+3≤ _b Lc (q - 2 - k)+v) :
   (∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) ∨
   ((∀ x ∈ Lb,x=1∨x=w) ∧
     ((_b Lc (q - 2 - k)+v=q+1∧q - 2 < _b Lb k ∧
         (q - 1 - _a Lb k) % (w - 1)=0) ∨
      (_a Lc (q - 2 - k)+1=q+s∧_a Lb k < q+s - w ∧
         (q+s - 2 - _a Lb k) % (w - 1)=0))):=by
 by_cases hint : q≤ _b Lc (q - 2 - k)+v - 2∧_a Lc (q - 2 - k)+2≤ q+s
 · exact Or.inl (_az ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos
     hcpos hbsum hcsum hBC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi hk_le hj_le hk_q
     hL1 hU1 hint.2 hint.1 hL3 hU3)
 · by_cases hlo : _b Lc (q - 2 - k)+v=q+1
   · have hk1 : 1≤ k:=by
       by_contra h0
       have hk0 : k=0:=by omega
       have h2:=_a1 hLc_lo hj_le;rw [hk0,Nat.sub_zero] at h2 hlo;omega
     have hmb1 : 1≤ _a Lb k:=by have:=_c9 hLb_lo hk_le;omega
     have hMb1 : 1≤ _b Lb k:=by have:=_bO hLb_lo hk_le;omega
     have hMb_gt_lo : q - w+1≤ _b Lb k:=by
       by_contra hle
       have hMb_eq : _b Lb k+w=q:=by omega
       exact _cb hp4 hpq hs2 hw3 hv3 hBC hSB hSC hLb_sort hLc_sort hk_le hj_le hk_q
         hMb_eq hlo
     have hmb_le_hi : _a Lb k≤ q - 2:=by omega
     by_cases hgap_or_end : q - w+1≤ _a Lb k∨_b Lb k≤ q - 2∨_aB (w - 2) Lb
     · have hhit : ∃ B₁ B₂ : Multiset ℕ,(Lb : Multiset ℕ)=B₁ + B₂ ∧
           B₁.card=k∧q - w+1≤ B₁.sum∧B₁.sum≤ q - 2:=by
         by_cases h1 : q - w+1≤ _a Lb k
         · exact _Y hLb_sort (_ak hLb_lo hLb_hi) hk_le
             (by omega) hmb_le_hi hMb_gt_lo (Or.inl h1)
         · by_cases h2 : _b Lb k≤ q - 2
           · exact _Y hLb_sort (_ak hLb_lo hLb_hi) hk_le
               (by omega) hmb_le_hi hMb_gt_lo (Or.inr (Or.inl h2))
           · have hg : _aB (w - 2) Lb:=by
               rcases hgap_or_end with h | h | h
               · exact absurd h h1
               · exact absurd h h2
               · exact h
             exact _Y hLb_sort hg hk_le (by omega) hmb_le_hi hMb_gt_lo
               (Or.inr (Or.inr (by omega)))
       exact Or.inl (_aX ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos
         hcpos hbsum hcsum hBC hLb_sort hk_le hj_le hk_q hlo hhit)
     · push Not at hgap_or_end
       have h1w : ∀ x ∈ Lb,x=1∨x=w:=by
         rcases _aY hLb_sort hw3 hLb_lo hLb_hi with hg | h1w
         · exact absurd hg hgap_or_end.2.2
         · exact h1w
       by_cases hmod : (q - 1 - _a Lb k) % (w - 1)=0
       · exact Or.inr ⟨h1w,Or.inl ⟨hlo,hgap_or_end.2.1,hmod⟩⟩
       · have hhit:=_aM hLb_sort hw3 h1w hk_le
           (by omega : q - 2=(q - w+1)+(w - 3)) hmb_le_hi hMb_gt_lo
           (by rwa [show q - 2+1=q - 1 by omega])
         exact Or.inl (_aX ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos
           hcpos hbsum hcsum hBC hLb_sort hk_le hj_le hk_q hlo hhit)
   · have hhi : _a Lc (q - 2 - k)+1=q+s:=by omega
     have hmb_le_hi : _a Lb k≤ q+s - 3:=by
       by_contra hgt
       have hmb_eq : _a Lb k+2=q+s:=by omega
       exact _ca hs2 hwv7 hBC hSB hSC hLb_sort hLb_lo hLc_lo hk_le hj_le hk_q
         hmb_eq hhi
     have hMb_ge_lo : q+s - w≤ _b Lb k:=by omega
     by_cases hgap_or_end : q+s - w≤ _a Lb k∨_b Lb k≤ q+s - 3∨_aB (w - 2) Lb
     · have hhit : ∃ B₁ B₂ : Multiset ℕ,(Lb : Multiset ℕ)=B₁ + B₂ ∧
           B₁.card=k∧q+s - w≤ B₁.sum∧B₁.sum≤ q+s - 3:=by
         by_cases h1 : q+s - w≤ _a Lb k
         · exact _Y hLb_sort (_ak hLb_lo hLb_hi) hk_le
             (by omega) hmb_le_hi hMb_ge_lo (Or.inl h1)
         · by_cases h2 : _b Lb k≤ q+s - 3
           · exact _Y hLb_sort (_ak hLb_lo hLb_hi) hk_le
               (by omega) hmb_le_hi hMb_ge_lo (Or.inr (Or.inl h2))
           · have hg : _aB (w - 2) Lb:=by
               rcases hgap_or_end with h | h | h
               · exact absurd h h1
               · exact absurd h h2
               · exact h
             exact _Y hLb_sort hg hk_le (by omega) hmb_le_hi hMb_ge_lo
               (Or.inr (Or.inr (by omega)))
       exact Or.inl (_aW ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos
         hcpos hbsum hcsum hBC hk_le hj_le hk_q hhi hhit)
     · push Not at hgap_or_end
       have h1w : ∀ x ∈ Lb,x=1∨x=w:=by
         rcases _aY hLb_sort hw3 hLb_lo hLb_hi with hg | h1w
         · exact absurd hg hgap_or_end.2.2
         · exact h1w
       by_cases hmod : (q+s - 2 - _a Lb k) % (w - 1)=0
       · exact Or.inr ⟨h1w,Or.inr ⟨hhi,hgap_or_end.1,hmod⟩⟩
       · have hhit:=_aM hLb_sort hw3 h1w hk_le
           (by omega : q+s - 3=(q+s - w)+(w - 3)) hmb_le_hi hMb_ge_lo
           (by rwa [show q+s - 3+1=q+s - 2 by omega])
         exact Or.inl (_aW ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos
           hcpos hbsum hcsum hBC hk_le hj_le hk_q hhi hhit)

private lemma _bT {d p q s w v k_min k_max : ℕ}
   {a b c : Multiset ℕ} {Lb Lc : List ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd : p+q+s=d)
   (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(Lb : Multiset ℕ))
   (hc_eq : c=v::ₘ(Lc : Multiset ℕ))
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_lo : ∀ x ∈ Lb,1≤ x)
   (hLc_sort : Lc.Pairwise (· ≤ ·)) (hLc_hi : ∀ y ∈ Lc,y≤ v)
   (h1w : ∀ x ∈ Lb,x=1∨x=w)
   (hkmax_eq : k_max=k_min+1) (hkmax_leB : k_max≤ Lb.length) (hkmax_q : k_max≤ q - 2)
   (hjmin_leC : q - 2 - k_min≤ Lc.length)
   (hmin_mc : _a Lc (q - 2 - k_min)+1=q+s)
   (hmin_mb_lt : _a Lb k_min < q+s - w)
   (hmin_mod : (q+s - 2 - _a Lb k_min) % (w - 1)=0)
   (hmax_Mc : _b Lc (q - 2 - k_max)+v=q+1)
   (hmax_mb_le : _a Lb k_max+3≤ _b Lc (q - 2 - k_max)+v)
   (hmax_mod : (q - 1 - _a Lb k_max) % (w - 1)=0) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let jm:=q - 2 - k_max;change _b Lc jm+v=q+1 at hmax_Mc;change _a Lb k_max+3≤ _b Lc jm+v at hmax_mb_le
 have hjm_lt : jm < Lc.length:=by omega
 have hjm_succ : q - 2 - k_min=jm+1:=by omega
 rw [hjm_succ] at hmin_mc
 have hgc_c : _a Lc (jm+1)≤ _b Lc jm+Lc[0]'(by omega) :=
   _ae hLc_sort hjm_lt
 have hLc0 : Lc[0]'(by omega)≤ v:=hLc_hi _ (getElem_mem (by omega))
 have hs2_eq : s=2:=by omega
 have hLc0_eq : Lc[0]'(by omega)=v:=by omega
 have hLc_all_v : ∀ y ∈ Lc,y=v:=fun y hy => by
   rcases mem_iff_getElem.mp hy with ⟨t,ht,rfl⟩;have h1:=_e hLc_sort (Nat.zero_le t) ht;have h2:=hLc_hi _ (getElem_mem ht);omega
 have hmod_min:=_b3 hw3 h1w (by omega : k_min≤ Lb.length)
 have hmod_max:=_b3 hw3 h1w hkmax_leB
 have hdiv1 : (w - 1) ∣ (q - k_min):=by
   have h1 : q+s - 2 - _a Lb k_min=q - _a Lb k_min:=by omega
   rw [h1] at hmin_mod
   have hle : _a Lb k_min≤ q:=by omega
   have hmod_eq:=_aw hle hmin_mod;have hkm_eq : k_min % (w - 1)=q % (w - 1):=hmod_min.symm.trans hmod_eq
   exact _bm (by omega) hkm_eq
 have hdiv2 : (w - 1) ∣ (q - 2 - k_min):=by
   have hle : _a Lb k_max≤ q - 1:=by omega
   have hmod_eq:=_aw hle hmax_mod;have hkm_eq : k_max % (w - 1)=(q - 1) % (w - 1):=hmod_max.symm.trans hmod_eq
   have hdvd:=_bm (by omega : k_max≤ q - 1) hkm_eq
   rwa [show q - 1 - k_max=q - 2 - k_min by omega] at hdvd
 have hdiv_two : (w - 1) ∣ 2:=by
   have hsub : (q - k_min) - (q - 2 - k_min)=2:=by omega
   rw [← hsub];exact Nat.dvd_sub hdiv1 hdiv2
 have hw3_eq : w=3:=by
   have:=Nat.le_of_dvd (by decide) hdiv_two;omega
 have hv4 : 4≤ v:=by omega
 have hMc_eq_mul : _b Lc jm=jm * v:=by
   rw [_b]
   have hge:=_V (L:=Lc.drop (Lc.length - jm)) (a:=v)
     (fun y hy => by rw [hLc_all_v y (mem_of_mem_drop hy)])
   have hle:=_Q (L:=Lc.drop (Lc.length - jm)) (a:=v)
     (fun y hy => by rw [hLc_all_v y (mem_of_mem_drop hy)])
   rw [length_drop,Nat.sub_sub_self (by omega)] at hge hle;omega
 have hSC_eq_mul : Lc.sum=Lc.length * v:=by
   have hge:=_V (L:=Lc) (a:=v) (fun y hy => by rw [hLc_all_v y hy])
   have hle:=_Q (L:=Lc) (a:=v) (fun y hy => by rw [hLc_all_v y hy])
   omega
 let m:=Lc.length+1;let m₂ := jm+1
 have hq_eq : q=m₂ * v - 1:=by
   have h1 : m₂ * v=jm * v+v:=by dsimp only [m₂];ring
   clear * - h1 hMc_eq_mul hmax_Mc;omega
 have hd_eq : d=m * v:=by
   have h1 : m * v=Lc.length * v+v:=by dsimp only [m];ring
   clear * - h1 hSC_eq_mul hSC hd;omega
 have hm2_lt : m₂ < m:=by
   by_contra hge
   have : m * v≤ m₂ * v:=Nat.mul_le_mul_right v (by clear * - hge;omega)
   clear * - this hq_eq hd_eq hd hp4 hs2;omega
 let m₁ := m - m₂
 have hp_eq : p=m₁ * v - 1:=by
   have : m₁ * v+m₂ * v=m * v:=by
     rw [← Nat.add_mul,Nat.sub_add_cancel (by clear * - hm2_lt;omega : m₂ ≤ m)]
   clear * - this hq_eq hd_eq hd hs2_eq hv4 hp4 hpq;omega
 have hm2_even : m₂ % 2=0:=by
   have h2 : 2 ∣ (q - 2 - k_min):=by simpa [hw3_eq] using hdiv2
   rw [show q - 2 - k_min=m₂ by dsimp only [m₂,jm];clear * - hkmax_eq hkmax_q;omega] at h2
   exact Nat.mod_eq_zero_of_dvd h2
 have hLb_sum_parity : (Lb.sum - Lb.length) % 2=0:=by
   have hsub : ∀ (M : List ℕ),(∀ x ∈ M,x=1∨x=3)→ M.sum % 2=M.length % 2:=by
     intro M hM
     induction M with
     | nil => simp
     | cons x t ih =>
       simp only [List.sum_cons,length_cons];have ht:=ih (fun y hy => hM y (List.mem_cons_of_mem x hy));rcases hM x List.mem_cons_self with rfl | rfl <;> omega
   have h:=hsub Lb (by simpa [hw3_eq] using h1w)
   have hge:=_av hLb_lo;clear * - h hge;omega
 have hLb_diff : Lb.sum - Lb.length=m:=by
   dsimp only [m];clear * - hBC hSB hw3_eq hs2_eq hp4 hpq;omega
 have hm_even : m % 2=0:=by clear * - hLb_diff hLb_sum_parity;omega
 have hm1_even : m₁ % 2=0:=by dsimp only [m₁];clear * - hm_even hm2_even hm2_lt;omega
 let r₁ := m₁ / 2;let r₂ := m₂ / 2
 have hr1_ge : 1≤ r₁ := by
   have : 2≤ m₁ := by
     by_contra hlt
     have hm1_0 : m₁ = 0:=by clear * - hlt hm1_even;omega
     rw [hm1_0] at hp_eq;clear * - hp_eq hp4;omega
   dsimp only [r₁];clear * - this;omega
 have hr2_ge : 1≤ r₂ := by
   have : 2≤ m₂ := by
     by_contra hlt
     have hm2_0 : m₂ = 0:=by clear * - hlt hm2_even;omega
     rw [hm2_0] at hq_eq;clear * - hq_eq hp4 hpq;omega
   dsimp only [r₂];clear * - this;omega
 have hm1_eq : m₁ = 2 * r₁ := by dsimp only [r₁];clear * - hm1_even;omega
 have hm2_eq : m₂ = 2 * r₂ := by dsimp only [r₂];clear * - hm2_even;omega
 have hm_2r : m=2 * (r₁ + r₂):=by dsimp only [m₁] at hm1_eq;clear * - hm1_eq hm2_eq hm2_lt;omega
 have hd_e2 : 2 * (r₁ + r₂) * v=d:=by rw [← hm_2r,hd_eq]
 rcases _cm hv4 hr1_ge hr2_ge with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;apply _L hd_e2;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,ha,hs2_eq]
   have h1 : 2 * r₁ * v - 1=p:=by rw [← hm1_eq,hp_eq]
   have h2 : 2 * r₂ * v - 1=q:=by rw [← hm2_eq,hq_eq]
   rw [h1,h2]
 · rw [hfy,hb_eq,hw3_eq]
   have hLb_all : ∀ x ∈ (Lb : Multiset ℕ),x=1∨x=3:=fun x hx =>
     by simpa [hw3_eq] using h1w x (mem_coe.mp hx)
   have hLb_eq : (Lb : Multiset ℕ)=Multiset.replicate ((Lb : Multiset ℕ).count 3) 3 +
       Multiset.replicate ((Lb : Multiset ℕ).count 1) 1:=by
     apply Multiset.ext.mpr;intro t;rw [count_add,count_replicate,count_replicate]
     by_cases ht3 : t=3
     · subst ht3;simp
     · by_cases ht1 : t=1
       · subst ht1;simp
       · have h0 : (Lb : Multiset ℕ).count t=0:=count_eq_zero.mpr (fun h => by
           rcases hLb_all t h with rfl | rfl <;> contradiction)
         simp [h0,Ne.symm ht3,Ne.symm ht1]
   have hcard_Lb : (Lb : Multiset ℕ).count 3+(Lb : Multiset ℕ).count 1=Lb.length:=by
     have:=congrArg Multiset.card hLb_eq;simp only [coe_card,card_add,card_replicate] at this;clear * - this;omega
   have hsum_Lb : 3 * (Lb : Multiset ℕ).count 3+(Lb : Multiset ℕ).count 1=Lb.sum:=by
     have:=congrArg Multiset.sum hLb_eq;simp only [sum_coe,sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one] at this;clear * - this;omega
   have hc3_eq : (Lb : Multiset ℕ).count 3=r₁ + r₂ := by
     clear * - hcard_Lb hsum_Lb hLb_diff hm_2r;omega
   have hbound : 3 * (r₁ + r₂ + 1)+2≤ 2 * (r₁ + r₂) * v:=by
     nlinarith only [hv4,hr1_ge,hr2_ge]
   have hc1_eq : (Lb : Multiset ℕ).count 1=2 * (r₁ + r₂) * v - 3 * (r₁ + r₂ + 1) - 2:=by
     clear * - hsum_Lb hc3_eq hSB hd hd_e2 hw3_eq hbound;omega
   rw [hLb_eq,hc3_eq,hc1_eq]
   have h3 : (3 : ℕ)::ₘMultiset.replicate (r₁ + r₂) 3=Multiset.replicate (r₁ + r₂ + 1) 3 :=
     (replicate_succ 3 _).symm
   have h1 : (1 : ℕ)::ₘ1::ₘMultiset.replicate (2 * (r₁ + r₂) * v - 3 * (r₁ + r₂ + 1) - 2) 1 =
       Multiset.replicate (2 * (r₁ + r₂) * v - 3 * (r₁ + r₂ + 1)) 1:=by
     rw [← replicate_succ,← replicate_succ];congr 1;clear * - hbound;omega
   rw [← h3,← h1];simp only [← singleton_add];ac_rfl
 · rw [hfz,hc_eq]
   have hLc_rep : (Lc : Multiset ℕ)=Multiset.replicate Lc.length v:=by
     have:=_aU (m:=(Lc : Multiset ℕ)) (k:=v)
       (fun y hy => hLc_all_v y (mem_coe.mp hy))
     simpa using this
   rw [hLc_rep,← replicate_succ];congr 1;exact hm_2r.symm

private lemma _c7 {d p q s w v k₀ : ℕ}
   {a b c : Multiset ℕ} {Lb Lc : List ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd : p+q+s=d)
   (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(Lb : Multiset ℕ))
   (hc_eq : c=v::ₘ(Lc : Multiset ℕ))
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ y ∈ c,0 < y)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLb_hi : ∀ x ∈ Lb,x≤ w)
   (hLc_lo : ∀ y ∈ Lc,2≤ y) (hLc_hi : ∀ y ∈ Lc,y≤ v)
   (hk0_lo : max 0 (q - 2 - Lc.length)≤ k₀) (hk0_hi : k₀ ≤ min Lb.length (q - 2))
   (hk0_valid :
     q≤ _b Lb k₀ + w∧_a Lb k₀ + 2≤ q+s ∧
     _a Lc (q - 2 - k₀)+1≤ q+s∧q≤ _b Lc (q - 2 - k₀)+v - 1 ∧
     _a Lc (q - 2 - k₀)+1≤ _b Lb k₀ + w ∧
     _a Lb k₀ + 3≤ _b Lc (q - 2 - k₀)+v) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let lo:=max 0 (q - 2 - Lc.length);let hi:=min Lb.length (q - 2)
 let Valid:=fun k =>
   q≤ _b Lb k+w∧_a Lb k+2≤ q+s ∧
   _a Lc (q - 2 - k)+1≤ q+s∧q≤ _b Lc (q - 2 - k)+v - 1 ∧
   _a Lc (q - 2 - k)+1≤ _b Lb k+w ∧
   _a Lb k+3≤ _b Lc (q - 2 - k)+v
 rcases _bH Valid hk0_lo hk0_valid with
   ⟨k_min,hkmin_lo,hkmin_le0,hkmin_v,hkmin_first⟩
 rcases _c5 (P:=Valid) (by dsimp only [hi];omega : k_min≤ hi) hkmin_v with
   ⟨k_max,hkmax_ge,hkmax_hi,hkmax_v,hkmax_last⟩
 have hkmin_leB : k_min≤ Lb.length:=by clear * - hkmin_le0 hk0_hi;omega
 have hjmin_leC : q - 2 - k_min≤ Lc.length:=by clear * - hkmin_lo;omega
 have hkmin_q : k_min≤ q - 2:=by clear * - hkmin_le0 hk0_hi;omega
 have hkmax_leB : k_max≤ Lb.length:=by dsimp only [hi] at hkmax_hi;clear * - hkmax_hi;omega
 have hjmax_leC : q - 2 - k_max≤ Lc.length:=by clear * - hkmin_lo hkmax_ge;omega
 have hkmax_q : k_max≤ q - 2:=by dsimp only [hi] at hkmax_hi;clear * - hkmax_hi;omega
 rcases _bN ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos hcpos hbsum hcsum hBC
     hSB hSC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi
     hkmin_leB hjmin_leC hkmin_q hkmin_v.1 hkmin_v.2.1 hkmin_v.2.2.1 hkmin_v.2.2.2.1
     hkmin_v.2.2.2.2.1 hkmin_v.2.2.2.2.2 with hreal | ⟨h1w,hmin_obs⟩
 · exact hreal
 have hmin_hi : _a Lc (q - 2 - k_min)+1=q+s∧_a Lb k_min < q+s - w ∧
     (q+s - 2 - _a Lb k_min) % (w - 1)=0:=by
   rcases hmin_obs with ⟨hMc_eq,hMb_gt,hmod⟩ | hhi
   · exfalso
     exact _bS hp4 hpq hs2 hw3 hv3 hwv7 hBC hSB hSC hLb_sort hLc_sort
       hLb_lo hLb_hi hLc_lo hLc_hi h1w hkmin_lo (by clear * - hkmin_le0 hk0_hi;omega)
       hkmin_v.2.1 hkmin_v.2.2.2.2.2 hMc_eq hMb_gt hmod hkmin_first
   · exact hhi
 rcases _bN ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos hcpos hbsum hcsum hBC
     hSB hSC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi
     hkmax_leB hjmax_leC hkmax_q hkmax_v.1 hkmax_v.2.1 hkmax_v.2.2.1 hkmax_v.2.2.2.1
     hkmax_v.2.2.2.2.1 hkmax_v.2.2.2.2.2 with hreal | ⟨_,hmax_obs⟩
 · exact hreal
 have hmax_lo : _b Lc (q - 2 - k_max)+v=q+1∧q - 2 < _b Lb k_max ∧
     (q - 1 - _a Lb k_max) % (w - 1)=0:=by
   rcases hmax_obs with hlo | ⟨hmc_eq,hmb_lt,hmod⟩
   · exact hlo
   · exfalso
     exact _bR hp4 hpq hs2 hw3 hv3 hwv7 hBC hSB hSC hLb_sort hLc_sort
       hLb_lo hLb_hi hLc_lo hLc_hi h1w (by clear * - hkmin_lo hkmax_ge;omega) hkmax_hi
       hkmax_v.1 hkmax_v.2.2.2.2.1 hmc_eq hmb_lt hmod hkmax_last
 have hk_lt : k_min < k_max:=by
   by_contra hge
   have heq : k_min=k_max:=by clear * - hge hkmax_ge;omega
   subst heq;have hle:=_b2 hLc_sort hjmin_leC;clear * - hle hmin_hi hmax_lo hs2 hv3;omega
 by_cases hgap2 : k_min+2≤ k_max
 · let km:=k_min+1
   have hjm_lt : q - 2 - km < Lc.length:=by dsimp only [km];clear * - hjmin_leC hk_lt hkmax_q;omega
   have hmc_step : _a Lc (q - 2 - km)+2≤ _a Lc (q - 2 - k_min):=by
     have h:=_bC hjm_lt hLc_lo
     rwa [show q - 2 - km+1=q - 2 - k_min by dsimp only [km];clear * - hk_lt hkmax_q;omega] at h
   have hMc_step : _b Lc (q - 2 - k_max)+2≤ _b Lc (q - 2 - km):=by
     have h1:=_bB
       (by clear * - hgap2 hjmin_leC hkmax_q;omega : q - 2 - k_max < Lc.length) hLc_lo
     have h2:=_aC Lc
       (by dsimp only [km];clear * - hgap2 hkmax_q;omega : q - 2 - k_max+1≤ q - 2 - km)
     clear * - h1 h2;omega
   have hL1_m : q≤ _b Lb km+w:=by
     have h:=_aC Lb (by dsimp only [km];omega : k_min≤ km)
     clear * - h hkmin_v;omega
   have hU1_m : _a Lb km+2≤ q+s:=by
     have h:=_aD Lb (by dsimp only [km];clear * - hgap2;omega : km≤ k_max)
     clear * - h hkmax_v;omega
   have hL3_m : _a Lc (q - 2 - km)+1≤ _b Lb km+w:=by
     have h1:=_aD Lc (by dsimp only [km];omega : q - 2 - km≤ q - 2 - k_min)
     have h2:=_aC Lb (by dsimp only [km];omega : k_min≤ km)
     clear * - h1 h2 hkmin_v;omega
   have hU3_m : _a Lb km+3≤ _b Lc (q - 2 - km)+v:=by
     have h1:=_aD Lb (by dsimp only [km];clear * - hgap2;omega : km≤ k_max)
     have h2:=_aC Lc (by dsimp only [km];clear * - hgap2 hkmax_q;omega : q - 2 - k_max≤ q - 2 - km)
     clear * - h1 h2 hkmax_v;omega
   have hL2_m : _a Lc (q - 2 - km)+2≤ q+s:=by clear * - hmc_step hmin_hi;omega
   have hU2_m : q≤ _b Lc (q - 2 - km)+v - 2:=by clear * - hMc_step hmax_lo;omega
   exact _az ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos hcpos
     hbsum hcsum hBC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi
     (by dsimp only [km];clear * - hk_lt hkmax_leB;omega)
     (by clear * - hjm_lt;omega)
     (by dsimp only [km];clear * - hk_lt hkmax_q;omega)
     hL1_m hU1_m hL2_m hU2_m hL3_m hU3_m
 · exact _bT ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hBC hSB hSC hLb_lo
     hLc_sort hLc_hi h1w (by clear * - hk_lt hgap2;omega) hkmax_leB hkmax_q hjmin_leC
     hmin_hi.1 hmin_hi.2.1 hmin_hi.2.2 hmax_lo.1 hkmax_v.2.2.2.2.2 hmax_lo.2.2

private lemma _bV {d p q s w v w₁ s₁ : ℕ}
   {a b c B₁ B₂ C₁ C₂ : Multiset ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hp3 : 3≤ p) (hpq : p≤ q) (_hs2 : 2≤ s) (hd : p+q+s=d)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(B₁ + B₂))
   (hc_eq : c=v::ₘ(C₁ + C₂))
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ y ∈ c,0 < y)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hBC : B₁.card+B₂.card+C₁.card+C₂.card=p+q - 4)
   (hw1_lo : 2≤ w₁) (hw1_hi : w₁ + 1≤ w) (hv3 : 3≤ v) (hw2v2 : 3≤ (w - w₁)+(v - 1))
   (hcard1 : B₁.card+C₁.card=q - 1)
   (hs1 : s₁ ≤ s)
   (hsumB1 : w₁ + B₁.sum=q+s₁) (hsumC1 : 1+C₁.sum=q+s₁)
   (hC1_ne : C₁ ≠ 0)
   (hg1 : (((w₁ - 1)::ₘB₁)+C₁).gcd=1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let d₁ := q+s₁;let d₂ := p+(s - s₁);let w₂ := w - w₁;let v₂ := v - 1
 have hb_sum_eq : w+2+B₁.sum+B₂.sum=d:=by
   have:=congrArg Multiset.sum hb_eq;simp only [Multiset.sum_cons,sum_add] at this;omega
 have hc_sum_eq : v+C₁.sum+C₂.sum=d:=by
   have:=congrArg Multiset.sum hc_eq;simp only [Multiset.sum_cons,sum_add] at this;omega
 have hB1_pos : ∀ x ∈ B₁,0 < x:=fun x hx =>
   hbpos x (by rw [hb_eq];exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
     (Multiset.mem_cons_of_mem (mem_add.mpr (Or.inl hx)))))
 have hB2_pos : ∀ x ∈ B₂,0 < x:=fun x hx =>
   hbpos x (by rw [hb_eq];exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
     (Multiset.mem_cons_of_mem (mem_add.mpr (Or.inr hx)))))
 have hC1_pos : ∀ y ∈ C₁,0 < y:=fun y hy =>
   hcpos y (by rw [hc_eq];exact Multiset.mem_cons_of_mem (mem_add.mpr (Or.inl hy)))
 have hC2_pos : ∀ y ∈ C₂,0 < y:=fun y hy =>
   hcpos y (by rw [hc_eq];exact Multiset.mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
 have hmt1 : _p (d₁ - 1) ((w₁ - 1)::ₘB₁) C₁ := by
   apply _z q
   · simp only [card_cons];omega
   · exact cons_ne_zero
   · exact hC1_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx
     · omega
     · exact hB1_pos x hx
   · exact hC1_pos
   · simp only [Multiset.sum_cons];omega
   · omega
   · rw [hg1,one_mul];simp only [card_cons];omega
 have ht₁ : _i d₁ (w₁ ::ₘ B₁) (1::ₘC₁) w₁ 1 :=
   _ba hw1_lo (by omega) (by omega) hmt1
 have ht₂ : _i d₂ (w₂ ::ₘ (1::ₘ1::ₘB₂)) (v₂ ::ₘ C₂) w₂ v₂ := by
   apply _r d₂
   · simp only [card_cons];omega
   · omega
   · omega
   · omega
   · intro x hx
     rcases mem_cons.mp hx with rfl | hx
     · omega
     · rcases mem_cons.mp hx with rfl | hx
       · omega
       · exact hB2_pos x hx
   · exact hC2_pos
   · simp only [Multiset.sum_cons];omega
   · omega
   · simp only [card_cons];omega
   · exact Or.inl (Multiset.mem_cons_self 1 _)
 rcases _Z ht₁ ht₂ with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 apply _L (by omega : d₁ + d₂ = d)
 refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,ha]
   have h1 : B₁.card+C₁.card+1=q:=by omega
   have h2 : (1::ₘ1::ₘB₂).card+C₂.card+1=p:=by simp only [card_cons];omega
   have h3 : d₁ - q=s₁ := by omega
   have h4 : d₂ - p=s - s₁ := by omega
   rw [h1,h2,h3,h4,cons_add,add_cons,cons_swap,
     ← replicate_add,Nat.add_sub_of_le hs1]
 · rw [hfy,hb_eq,show w₁ + w₂ = w by omega]
   simp only [add_cons]
 · rw [hfz,hc_eq,show 1+v₂ = v by omega]

private lemma _cs {d : ℕ} {a : Multiset ℕ}
   (ha : Branch d a) (ha4 : 4≤ a.card)
   (hr2 : (a.filter (2≤ ·)).card=2) (h2na : 2 ∉ a) :
   ∃ p q s : ℕ,3≤ p∧p≤ q∧2≤ s∧a=p::ₘq::ₘMultiset.replicate s 1 ∧
     p+q+s=d∧a.card=s+2:=by
 have hne : a.filter (2≤ ·)≠ 0:=Multiset.card_pos.mp (by omega)
 rcases exists_mem_of_ne_zero hne with ⟨u,huf⟩
 have her_card : ((a.filter (2≤ ·)).erase u).card=1:=by
   rw [Multiset.card_erase_of_mem huf,hr2];rfl
 rcases card_eq_one.mp her_card with ⟨v,hv_eq⟩
 have hvf : v ∈ a.filter (2≤ ·) :=
   Multiset.mem_of_mem_erase (hv_eq ▸ Multiset.mem_singleton_self v)
 have hu3 : 3≤ u:=by
   have hua:=(Multiset.mem_filter.mp huf).1;have hu2:=(Multiset.mem_filter.mp huf).2;have h2 : u≠ 2:=fun h => h2na (h ▸ hua);omega
 have hv3 : 3≤ v:=by
   have hva:=(Multiset.mem_filter.mp hvf).1;have hv2:=(Multiset.mem_filter.mp hvf).2;have h2 : v≠ 2:=fun h => h2na (h ▸ hva);omega
 have hf_eq : a.filter (2≤ ·)=u::ₘ{v}:=by rw [← cons_erase huf,hv_eq]
 have h1_eq : a.filter (fun x => ¬ 2≤ x) =
     Multiset.replicate (a.filter (fun x => ¬ 2≤ x)).card 1:=by
   rw [eq_replicate_card];intro x hx;have hxa:=(Multiset.mem_filter.mp hx).1;have hxn:=(Multiset.mem_filter.mp hx).2;have:=ha.1 x hxa;omega
 set s:=(a.filter (fun x => ¬ 2≤ x)).card
 have ha_uv : a=u::ₘv::ₘMultiset.replicate s 1:=by
   have hpart:=(Multiset.filter_add_not (2≤ ·) a).symm;rw [hf_eq,h1_eq] at hpart;simpa [cons_add] using hpart
 by_cases huv : u≤ v
 · refine ⟨u,v,s,hu3,huv,?_,ha_uv,?_,?_⟩
   · have:=congrArg Multiset.card ha_uv;simp at this;omega
   · have:=congrArg Multiset.sum ha_uv;rw [ha.2.1] at this;simp at this;omega
   · have:=congrArg Multiset.card ha_uv;simp at this;omega
 · have ha_vu : a=v::ₘu::ₘMultiset.replicate s 1:=by rw [ha_uv,cons_swap]
   refine ⟨v,u,s,hv3,by omega,?_,ha_vu,?_,?_⟩
   · have:=congrArg Multiset.card ha_vu;simp at this;omega
   · have:=congrArg Multiset.sum ha_vu;rw [ha.2.1] at this;simp at this;omega
   · have:=congrArg Multiset.card ha_vu;simp at this;omega

private lemma _bx {d : ℕ} {a b c A B C : Multiset ℕ}
   (htrip : ({A,B,C} : Multiset (Multiset ℕ))={a,b,c})
   (h : ∃ x y z : Perm (Fin d),fullCycleType x=A∧fullCycleType y=B ∧
     fullCycleType z=C∧x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d),fullCycleType x=a∧fullCycleType y=b ∧
     fullCycleType z=c∧x * y * z=1∧Transitive x y z:=by
 have hAmem : A ∈ ({a,b,c} : Multiset (Multiset ℕ)):=by
   rw [← htrip];exact Multiset.mem_cons_self _ _
 have hmem_iff : ∀ u v w t : Multiset ℕ,t ∈ ({u,v,w} : Multiset (Multiset ℕ)) →
     t=u∨t=v∨t=w:=fun u v w t ht => by simpa using ht
 have her : ∀ u v w : Multiset ℕ,({u,v,w} : Multiset (Multiset ℕ)).erase u={v,w}:=fun u v w => by
   change (u::ₘ{v,w}).erase u={v,w};exact Multiset.erase_cons_head u _
 have hpair : ∀ u v p q : Multiset ℕ,({u,v} : Multiset (Multiset ℕ))={p,q} →
     (u=p∧v=q)∨(u=q∧v=p):=by
   intro u v p q hpq;have hu : u ∈ ({p,q} : Multiset (Multiset ℕ)):=hpq ▸ Multiset.mem_cons_self _ _
   rcases (by simpa using hu : u=p∨u=q) with rfl | rfl
   · left;refine ⟨rfl,?_⟩;have:=congrArg (Multiset.erase · u) hpq;simp only [Multiset.insert_eq_cons,Multiset.erase_cons_head,Multiset.singleton_inj] at this;exact this
   · right;refine ⟨rfl,?_⟩;have hpq' : ({u,v} : Multiset (Multiset ℕ))={u,p}:=hpq.trans (pair_comm p u);have:=congrArg (Multiset.erase · u) hpq';simp only [Multiset.insert_eq_cons,Multiset.erase_cons_head,Multiset.singleton_inj] at this;exact this
 rcases hmem_iff a b c A hAmem with rfl | rfl | rfl
 · have hBC : ({B,C} : Multiset (Multiset ℕ))={b,c}:=by
     have:=congrArg (Multiset.erase · A) htrip;rwa [her,her] at this
   rcases hpair B C b c hBC with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact h
   · exact _am h
 · have htrip' : ({A,B,C} : Multiset (Multiset ℕ))={A,a,c}:=by
     rw [htrip];change a::ₘA::ₘ{c}=A::ₘa::ₘ{c};exact (cons_swap A a {c}).symm
   have hBC : ({B,C} : Multiset (Multiset ℕ))={a,c}:=by
     have:=congrArg (Multiset.erase · A) htrip';rwa [her,her] at this
   rcases hpair B C a c hBC with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact _ad (_ad (_am h))
   · exact _ad (_ad h)
 · have htrip' : ({A,B,C} : Multiset (Multiset ℕ))={A,a,b}:=by
     rw [htrip];change a::ₘb::ₘ{A}=A::ₘa::ₘ{b};simp only [← singleton_add];abel
   have hBC : ({B,C} : Multiset (Multiset ℕ))={a,b}:=by
     have:=congrArg (Multiset.erase · A) htrip';rwa [her,her] at this
   rcases hpair B C a b hBC with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact _ad h
   · exact _ad (_am h)

private lemma _bZ {d p q s : ℕ} {B C : Multiset ℕ}
   (hB : Branch d B) (hC : Branch d C)
   (hp3 : 3≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd : p+q+s=d)
   (hBC_card : B.card+C.card=p+q) (hA_ge_min : B.card≤ s+2∨C.card≤ s+2)
   (hb1 : 2≤ B.count 1) (h1nC : 1 ∉ C) (h3A : p=3→ 2 ∉ C)
   (hB_le3 : ∀ x ∈ B,x≤ 3) (hC_le3 : ∀ y ∈ C,y≤ 3) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_cs:=_aZ hB.1 hB_le3;have hc_cs:=_aZ hC.1 hC_le3;have hc1_0 : C.count 1=0:=count_eq_zero.mpr h1nC;set b1:=B.count 1;set b2:=B.count 2;set b3:=B.count 3;set c2:=C.count 2;set c3:=C.count 3;have hB_card : B.card=b1+b2+b3:=hb_cs.1;have hB_sum : d=b1+2 * b2+3 * b3:=hB.2.1 ▸ hb_cs.2
 have hC_card : C.card=c2+c3:=by have:=hc_cs.1;omega
 have hC_sum : d=2 * c2+3 * c3:=by have:=hc_cs.2;rw [hC.2.1] at this;omega
 have hc2_pos : 1≤ c2:=by
   by_contra hc20
   have h3dvd : 3 ∣ C.gcd:=by
     rw [Multiset.dvd_gcd];intro y hy;have h1:=hC.1 y hy;have h3:=hC_le3 y hy;have hne1 : y≠ 1:=fun h => h1nC (h ▸ hy)
     have hne2 : y≠ 2:=fun h => by
       have:=count_pos.mpr (h ▸ hy : 2 ∈ C);omega
     have hy3 : y=3:=by omega
     rw [hy3]
   rw [hC.2.2.2] at h3dvd
   exact absurd (Nat.le_of_dvd (by omega) h3dvd) (by omega)
 have hp4 : 4≤ p:=by
   by_contra hp3'
   have hp_eq : p=3:=by omega
   have h2nC:=h3A hp_eq;have : c2=0:=count_eq_zero.mpr h2nC;omega
 have hB_eq : B=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3:=by
   ext m
   simp only [count_add,count_replicate]
   by_cases h1 : m=1
   · subst h1;simp [b1]
   · by_cases h2 : m=2
     · subst h2;simp [b2]
     · by_cases h3 : m=3
       · subst h3;simp [b3]
       · have hmn : m ∉ B:=fun hm => by have:=hB.1 m hm;have:=hB_le3 m hm;omega
         simp [count_eq_zero.mpr hmn,Ne.symm h1,Ne.symm h2,Ne.symm h3]
 have hC_eq : C=Multiset.replicate c2 2+Multiset.replicate c3 3:=by
   ext m
   simp only [count_add,count_replicate]
   by_cases h2 : m=2
   · subst h2;simp [c2]
   · by_cases h3 : m=3
     · subst h3;simp [c3]
     · have hmn : m ∉ C:=fun hm => by
         have:=hC.1 m hm;have:=hC_le3 m hm;have hne1 : m≠ 1:=fun h => h1nC (h ▸ hm);omega
       simp [count_eq_zero.mpr hmn,Ne.symm h2,Ne.symm h3]
 have h_params : b1=2∧b2=0∧b3=s+1∧c2=1∧c3=s+1:=by omega
 rcases h_params with ⟨hb1_eq,hb2_eq,hb3_eq,hc2_eq,hc3_eq⟩
 have hB_fin : B=3::ₘ1::ₘ1::ₘMultiset.replicate s 3:=by
   rw [hB_eq,hb1_eq,hb2_eq,hb3_eq,replicate_zero,add_zero,replicate_succ];simp only [replicate_succ,replicate_zero,← singleton_add];abel
 have hC_fin : C=3::ₘ2::ₘMultiset.replicate s 3:=by
   rw [hC_eq,hc2_eq,hc3_eq,Multiset.replicate_one,replicate_succ];simp only [← singleton_add];abel
 have hbuild : ∀ {fo fe : ℕ},fo+fe=2 * s+5→ Odd fo→ 5≤ fo→ 4≤ fe →
     ∃ x y z : Perm (Fin d),
       fullCycleType x=fo::ₘfe::ₘMultiset.replicate s 1 ∧
       fullCycleType y=B∧fullCycleType z=C ∧
       x * y * z=1∧Transitive x y z:=by
   intro fo fe hsum hodd hfo5 hfe4;rcases hodd with ⟨k,hfo_eq⟩;set m:=(fe - 2) / 2
   have hfe_eq : fe=2 * m+2:=by omega
   have hkm : k+m=s+1:=by omega
   have ht1 : _i (3 * k)
       (2::ₘ(1::ₘMultiset.replicate (k - 1) 3))
       (1::ₘ(2::ₘMultiset.replicate (k - 1) 3)) 2 1:=by
     apply _r (3 * k)
     · simp;omega
     · omega
     · omega
     · omega
     · intro x hx;rcases mem_cons.mp hx with rfl | h
       · omega
       · rw [Multiset.mem_replicate] at h;omega
     · intro y hy;rcases mem_cons.mp hy with rfl | h
       · omega
       · rw [Multiset.mem_replicate] at h;omega
     · simp;omega
     · simp;omega
     · simp;omega
     · exact Or.inl (Multiset.mem_cons_self 1 _)
   have ht2 : _i (3 * m+2)
       (1::ₘ(1::ₘMultiset.replicate m 3))
       (2::ₘMultiset.replicate m 3) 1 2:=by
     apply _r (3 * m+2)
     · simp;omega
     · omega
     · omega
     · omega
     · intro x hx;rcases mem_cons.mp hx with rfl | h
       · omega
       · rw [Multiset.mem_replicate] at h;omega
     · intro y hy;rw [Multiset.mem_replicate] at hy;omega
     · simp;omega
     · simp;omega
     · simp;omega
     · exact Or.inl (Multiset.mem_cons_self 1 _)
   rcases _Z ht1 ht2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   apply _L (by omega : 3 * k+(3 * m+2)=d)
   refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hfx]
     have h1 : (1::ₘMultiset.replicate (k - 1) 3).card +
         (2::ₘMultiset.replicate (k - 1) 3).card+1=fo:=by simp;omega
     have h2 : (1::ₘMultiset.replicate m 3).card +
         (Multiset.replicate m 3).card+1=fe:=by simp;omega
     rw [h1,h2,cons_add,add_cons,← replicate_add,
       show 3 * k - fo+(3 * m+2 - fe)=s by omega]
   · rw [hfy,hB_fin]
     have hrep : Multiset.replicate (k - 1) 3+Multiset.replicate m 3=Multiset.replicate s 3:=by
       rw [← replicate_add,show k - 1+m=s by omega]
     rw [show (2 : ℕ)+1=3 by rfl]
     calc (3 : ℕ)::ₘ((1::ₘMultiset.replicate (k - 1) 3)+(1::ₘMultiset.replicate m 3))
         = 3::ₘ1::ₘ1::ₘ(Multiset.replicate (k - 1) 3+Multiset.replicate m 3):=by
             simp only [← singleton_add];abel
       _=3::ₘ1::ₘ1::ₘMultiset.replicate s 3:=by rw [hrep]
   · rw [hfz,hC_fin]
     have hrep : Multiset.replicate (k - 1) 3+Multiset.replicate m 3=Multiset.replicate s 3:=by
       rw [← replicate_add,show k - 1+m=s by omega]
     rw [show (1 : ℕ)+2=3 by rfl]
     calc (3 : ℕ)::ₘ((2::ₘMultiset.replicate (k - 1) 3)+Multiset.replicate m 3)
         = 3::ₘ2::ₘ(Multiset.replicate (k - 1) 3+Multiset.replicate m 3):=by
             simp only [← singleton_add];abel
       _=3::ₘ2::ₘMultiset.replicate s 3:=by rw [hrep]
 by_cases hp_odd : Odd p
 · exact hbuild (by omega) hp_odd (by rcases hp_odd with ⟨t,rfl⟩;omega) (by omega)
 · have hq_odd : Odd q:=by
     have hp_ev:=Nat.not_odd_iff_even.mp hp_odd
     rcases hp_ev with ⟨t,rfl⟩;exact ⟨s+2 - t,by omega⟩
   rcases hbuild (by omega) hq_odd (by rcases hq_odd with ⟨t,rfl⟩;omega) hp4 with
     ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩

private lemma _X {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
   {B₁ C₁_rem B_t C_t : Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = B₁)
   (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
   (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht : _p d₂ B_t (v_t::ₘC_t)) :
   ∃ (x y z : Perm (Fin (d₁ + d₂))),
     fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
       Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1 ∧
     fullCycleType y=B₁ + B_t ∧
     fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t) ∧
     x * y * z=1∧Transitive x y z ∧
     (∀ w₀ : Fin d₁,¬ z₁.SameCycle u₀ w₀ → ¬ x₁.SameCycle (y₁ u₀) (y₁ w₀) →
       oL z (finSumFinEquiv (Sum.inl w₀))=oL z₁ w₀ ∧
       oL x (y (finSumFinEquiv (Sum.inl w₀)))=oL x₁ (y₁ w₀)):=by
 rcases ht with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,_,hzf₂⟩
 have hv_mem : v_t ∈ fullCycleType z₂ := by rw [hfz₂];exact Multiset.mem_cons_self _ _
 rcases _j hv_mem with ⟨w₂0,hw₂0⟩;rcases hzf₂ w₂0 with ⟨u₂,hzsc₂,hxsc₂⟩
 have hzu₂ : oL z₂ u₂ = v_t:=by rw [← _g hzsc₂,hw₂0]
 have hfT_eq : B_t.card+(v_t::ₘC_t).card - 1=B_t.card+C_t.card:=by simp
 have hxyu₂ : oL x₂ (y₂ u₂)=B_t.card+C_t.card:=by
   rw [← _g hxsc₂,hgoL₂,hfT_eq]
 have hxyz₁' : x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1 : y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have hxyz₂' : x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1:=by
   have h1 : y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁' : Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_o hxyz₁'];rw [_o hxyz₁] at htr₁
   have hle : Subgroup.closure ({y₁,z₁} : Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹} : Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hq_eq | hq'
     · rw [hq_eq,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁];exact Subgroup.inv_mem _ (subset_closure (Set.mem_insert _ _))
   intro a b;rcases htr₁ a b with ⟨g,hg,hab⟩;exact ⟨g,hle hg,hab⟩
 have htr₂' : Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
   rw [_o hxyz₂'];rw [_o hxyz₂] at htr₂
   have hle : Subgroup.closure ({y₂,z₂} : Set (Perm (Fin d₂))) ≤
       Subgroup.closure ({z₂⁻¹,y₂⁻¹} : Set (Perm (Fin d₂))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hq_eq | hq'
     · rw [hq_eq,← inv_inv y₂];exact Subgroup.inv_mem _ (subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₂];exact Subgroup.inv_mem _ (subset_closure (Set.mem_insert _ _))
   intro a b;rcases htr₂ a b with ⟨g,hg,hab⟩;exact ⟨g,hle hg,hab⟩
 let v₁ : Fin d₁ := u₀;let v₂ : Fin d₂ := u₂;let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl v₁);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr v₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (z₁⁻¹ v₁));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (z₂⁻¹ v₂));let x':=_d x₁⁻¹ x₂⁻¹ * swap j₁ j₂;let z':=_d z₁⁻¹ z₂⁻¹ * swap i₁ i₂;let y':=_d y₁⁻¹ y₂⁻¹;have hxyz' : x' * z' * y'=1:=_aj hxyz₁' hxyz₂' v₁ v₂;have htr' : Transitive x' z' y':=_a8 hxyz₁' hxyz₂' htr₁' htr₂' v₁ v₂;have hnot_z : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ := _l z₁⁻¹ z₂⁻¹ v₁ v₂;have hnot_x : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₁ j₂ := _l x₁⁻¹ x₂⁻¹ (z₁⁻¹ v₁) (z₂⁻¹ v₂)
 have hz₁_inv_u0 : z₁⁻¹ u₀ = x₁ (y₁ u₀):=by
   have h1 : x₁ * y₁ = z₁⁻¹ := eq_inv_of_mul_eq_one_left hxyz₁;rw [← h1,Perm.mul_apply]
 have hz₂_inv_u2 : z₂⁻¹ u₂ = x₂ (y₂ u₂):=by
   have h1 : x₂ * y₂ = z₂⁻¹ := eq_inv_of_mul_eq_one_left hxyz₂;rw [← h1,Perm.mul_apply]
 have hfz' : fullCycleType z'=(v₀ + v_t)::ₘ(C₁_rem+C_t):=by
   have h:=_w (_d z₁⁻¹ z₂⁻¹) hnot_z
   rw [_q,_D,_O,
     _n,_n,hfz₁,hfz₂,
     _an,_an,hzu₀,hzu₂] at h
   have h2 : fullCycleType z'+({v₀}+{v_t}) =
       ((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by
     calc fullCycleType z'+({v₀}+{v_t})
         = fullCycleType z'+{v₀,v_t}:=rfl
       _=(v₀ ::ₘ C₁_rem)+(v_t::ₘC_t)+{v₀ + v_t}:=h
       _=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by
           simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy' : fullCycleType y'=B₁ + B_t:=by
   rw [show y'=_d y₁⁻¹ y₂⁻¹ from rfl,_q,
     _n,_n,hfy₁,hfy₂]
 have hfx' : fullCycleType x'=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
     Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1:=by
   have h:=_w (_d x₁⁻¹ x₂⁻¹) hnot_x
   have hx1_sc : oL x₁ (x₁ (y₁ u₀))=f₂ :=
     (_g (_C (k:=1) (p:=x₁) (a:=y₁ u₀) (b:=x₁ (y₁ u₀)) (by simp))).symm.trans hxyu₀
   have hx2_sc : oL x₂ (x₂ (y₂ u₂))=B_t.card+C_t.card :=
     (_g (_C (k:=1) (p:=x₂) (a:=y₂ u₂) (b:=x₂ (y₂ u₂)) (by simp))).symm.trans hxyu₂
   rw [_q,_D,_O,
     _n,_n,hfx₁,hfx₂,hfT_eq,_an,_an,
     hz₁_inv_u0,hx1_sc,hz₂_inv_u2,hx2_sc] at h
   have h2 : fullCycleType x'+({f₂}+{B_t.card+C_t.card}) =
       (f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
         Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1) +
       ({f₂}+{B_t.card+C_t.card}):=by
     calc fullCycleType x'+({f₂}+{B_t.card+C_t.card})
         = fullCycleType x'+{f₂,B_t.card+C_t.card}:=rfl
       _=(f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1) +
           ((B_t.card+C_t.card)::ₘMultiset.replicate (d₂ - (B_t.card+C_t.card)) 1) +
           {f₂ + (B_t.card+C_t.card)}:=h
       _=(f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
             Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1) +
           ({f₂}+{B_t.card+C_t.card}):=by
           rw [replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 let x:=x'⁻¹;let y:=y'⁻¹;let z:=z'⁻¹
 have hxyz : x * y * z=1:=by
   have h1 : z' * y'=x'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz')
   have h2 : y'⁻¹ * z'⁻¹ = x':=by rw [← mul_inv_rev,h1,inv_inv]
   change x'⁻¹ * y'⁻¹ * z'⁻¹ = 1;rw [mul_assoc,h2,inv_mul_cancel]
 have htr : Transitive x y z:=by
   rw [_o hxyz];rw [_o hxyz'] at htr'
   have hle : Subgroup.closure ({z',y'} : Set (Perm (Fin (d₁ + d₂)))) ≤
       Subgroup.closure ({y,z} : Set (Perm (Fin (d₁ + d₂)))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with rfl | hq'
     · rw [← inv_inv z'];exact Subgroup.inv_mem _ (subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv y'];exact Subgroup.inv_mem _ (subset_closure (Set.mem_insert _ _))
   intro a b;rcases htr' a b with ⟨g,hg,hab⟩;exact ⟨g,hle hg,hab⟩
 refine ⟨x,y,z,by rw [_n,hfx'],by rw [_n,hfy'],
   by rw [_n,hfz'],hxyz,htr,?_⟩
 intro w₀ hzw_disj hxw_disj;let w' : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl w₀);constructor
 · change oL z'⁻¹ w'=oL z₁ w₀;rw [_an]
   have hns1 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₁ w':=by
     intro hsc;have:=(_a4 z₁⁻¹ z₂⁻¹ v₁ w₀).mp hsc;exact hzw_disj ((_a3 z₁ v₁ w₀).mp this)
   have hns2 : ¬ (_d z₁⁻¹ z₂⁻¹).SameCycle i₂ w' :=
     fun hsc => _l z₁⁻¹ z₂⁻¹ w₀ v₂ hsc.symm
   rw [_a2 (_d z₁⁻¹ z₂⁻¹) hns1 hns2,_D,_an]
 · have hyw : y w'=finSumFinEquiv (Sum.inl (y₁ w₀)):=by
     change (_d y₁⁻¹ y₂⁻¹)⁻¹ (finSumFinEquiv (Sum.inl w₀))=finSumFinEquiv (Sum.inl (y₁ w₀));rw [_aq,inv_inv,inv_inv,_R]
   rw [hyw];change oL x'⁻¹ (finSumFinEquiv (Sum.inl (y₁ w₀)))=oL x₁ (y₁ w₀);rw [_an]
   have hns1 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w₀))):=by
     intro hsc;have h1:=(_a4 x₁⁻¹ x₂⁻¹ (z₁⁻¹ v₁) (y₁ w₀)).mp hsc;rw [_a3,hz₁_inv_u0] at h1
     have hstep : x₁.SameCycle (y₁ u₀) (x₁ (y₁ u₀)) :=
       _C (k:=1) (p:=x₁) (a:=y₁ u₀) (b:=x₁ (y₁ u₀)) (by simp)
     exact hxw_disj (hstep.trans h1)
   have hns2 : ¬ (_d x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w₀))) :=
     fun hsc => _l x₁⁻¹ x₂⁻¹ (y₁ w₀) (z₂⁻¹ v₂) hsc.symm
   rw [_a2 (_d x₁⁻¹ x₂⁻¹) hns1 hns2,_D,_an]

private lemma _cu :
   ∃ (x y z : Perm (Fin 6)) (u₁ u₂ : Fin 6),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=2::ₘ2::ₘMultiset.replicate 2 1 ∧
     fullCycleType y=3::ₘ{3} ∧
     fullCycleType z=4::ₘ{2} ∧
     oL z u₁ = 4∧oL z u₂ = 2 ∧ ¬ z.SameCycle u₁ u₂ ∧
     oL x (y u₁)=2∧oL x (y u₂)=2 ∧ ¬ x.SameCycle (y u₁) (y u₂):=by
 let x : Perm (Fin 6):=_M [[0,2],[1,3]];let y : Perm (Fin 6):=_M [[0,4,1],[2,3,5]];let z : Perm (Fin 6):=_M [[0,5,3,4],[1,2]]
 have hxyz : x * y * z=1:=by decide
 have htr : Transitive x y z:=by
   rw [_ar hxyz];intro i j
   have h0 : ∀ v : Fin 6,∃ g ∈ Subgroup.closure ({x,y} : Set (Perm (Fin 6))),g 0=v:=by
     intro v;fin_cases v
     · exact ⟨1,Subgroup.one_mem _,rfl⟩
     · exact ⟨y * y,Subgroup.mul_mem _ (subset_closure (by simp))
         (subset_closure (by simp)),by decide⟩
     · exact ⟨x,subset_closure (by simp),by decide⟩
     · exact ⟨y * x,Subgroup.mul_mem _ (subset_closure (by simp))
         (subset_closure (by simp)),by decide⟩
     · exact ⟨y,subset_closure (by simp),by decide⟩
     · exact ⟨y * y * x,Subgroup.mul_mem _ (Subgroup.mul_mem _ (subset_closure (by simp))
         (subset_closure (by simp))) (subset_closure (by simp)),by decide⟩
   rcases h0 i with ⟨g1,hg1,hi⟩;rcases h0 j with ⟨g2,hg2,hj⟩
   exact ⟨g2 * g1⁻¹,Subgroup.mul_mem _ hg2 (Subgroup.inv_mem _ hg1),by
     rw [Perm.mul_apply,← hi,_S,hj]⟩
 have hfx : fullCycleType x=2::ₘ2::ₘMultiset.replicate 2 1:=by
   rw [_B x ([[0,2],[1,3]] : List (List (Fin 6))) rfl
     (by decide) (by decide) (by decide)]
   change ((2 :: 2 :: [] : List ℕ) : Multiset ℕ)+Multiset.replicate 2 1=_;simp only [_a6,coe_nil,cons_add,zero_add]
 have hfy : fullCycleType y=3::ₘ{3}:=by
   rw [_B y ([[0,4,1],[2,3,5]] : List (List (Fin 6))) rfl
     (by decide) (by decide) (by decide)]
   change ((3 :: 3 :: [] : List ℕ) : Multiset ℕ)+0=_;simp only [_a6,coe_nil,add_zero];rfl
 have hfz : fullCycleType z=4::ₘ{2}:=by
   rw [_B z ([[0,5,3,4],[1,2]] : List (List (Fin 6))) rfl
     (by decide) (by decide) (by decide)]
   change ((4 :: 2 :: [] : List ℕ) : Multiset ℕ)+0=_;simp only [_a6,coe_nil,add_zero];rfl
 have hsc_of_ord4 : ∀ (p : Perm (Fin 6)),p ^ 4=1 →
     ∀ a b : Fin 6,p.SameCycle a b ↔ ∃ i : Fin 4,(p ^ i.val) a=b:=by
   intro p hp4 a b;constructor
   · rintro ⟨n,rfl⟩
     have hdiv : n=4 * (n / 4)+n % 4:=by omega
     have hmod : n % 4=0∨n % 4=1∨n % 4=2∨n % 4=3:=by omega
     have hstep : (p ^ n) a=(p ^ (n % 4)) a:=by
       conv_lhs => rw [hdiv,zpow_add,zpow_mul,show p ^ (4 : ℤ)=1 from by exact_mod_cast hp4,
         one_zpow,one_mul]
     rw [hstep];rcases hmod with h | h | h | h
     · exact ⟨0,by rw [h];rfl⟩
     · exact ⟨1,by rw [h];simp⟩
     · exact ⟨2,by rw [h];rfl⟩
     · exact ⟨3,by rw [h];rfl⟩
   · rintro ⟨i,rfl⟩;exact _C rfl
 have hx4 : x ^ 4=1:=by decide
 have hz4 : z ^ 4=1:=by decide
 have hzu1 : oL z 5=4:=by
   have hset : _N z 5=Finset.univ.filter (fun v : Fin 6 => ∃ i : Fin 4,(z ^ i.val) 5=v):=by
     ext v;simp [_t,hsc_of_ord4 z hz4]
   rw [oL,hset];decide
 have hzu2 : oL z 2=2:=by
   have hset : _N z 2=Finset.univ.filter (fun v : Fin 6 => ∃ i : Fin 4,(z ^ i.val) 2=v):=by
     ext v;simp [_t,hsc_of_ord4 z hz4]
   rw [oL,hset];decide
 have hzd : ¬ z.SameCycle 5 2:=by rw [hsc_of_ord4 z hz4];decide
 have hxu1 : oL x (y 5)=2:=by
   have hset : _N x (y 5)=Finset.univ.filter (fun v : Fin 6 => ∃ i : Fin 4,(x ^ i.val) (y 5)=v):=by
     ext v;simp [_t,hsc_of_ord4 x hx4]
   rw [oL,hset];decide
 have hxu2 : oL x (y 2)=2:=by
   have hset : _N x (y 2)=Finset.univ.filter (fun v : Fin 6 => ∃ i : Fin 4,(x ^ i.val) (y 2)=v):=by
     ext v;simp [_t,hsc_of_ord4 x hx4]
   rw [oL,hset];decide
 have hxd : ¬ x.SameCycle (y 5) (y 2):=by rw [hsc_of_ord4 x hx4];decide
 exact ⟨x,y,z,5,2,hxyz,htr,hfx,hfy,hfz,hzu1,hzu2,hzd,hxu1,hxu2,hxd⟩

private lemma _bE {d p q s t m u : ℕ}
   (ht1 : 1≤ t) (hu1 : 1≤ u) (hum : u≤ m) (hp4 : 4≤ p) (hpq : p≤ q)
   (hp_eq : p=(t+1) * u+1) (hq_eq : q=(t+1) * (m+1 - u)+1)
   (hd_eq : p+q+s=d) (hd_val : d=3 * t * (m+1)+2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ1::ₘMultiset.replicate (t * (m+1)) 3 ∧
     fullCycleType z=(3 * t+2)::ₘMultiset.replicate m (3 * t) ∧
     x * y * z=1∧Transitive x y z:=by
 have htu_ge2 : 2≤ t * u:=by
   by_cases ht2 : 2≤ t
   · exact le_trans ht2 (Nat.le_mul_of_pos_right t hu1)
   · have ht_eq : t=1:=by omega
     rw [ht_eq] at hp_eq ⊢;omega
 have htv_ge2 : 2≤ t * (m+1 - u):=by
   by_cases ht2 : 2≤ t
   · exact le_trans ht2 (Nat.le_mul_of_pos_right t (by omega))
   · have ht_eq : t=1:=by omega
     rw [ht_eq] at hq_eq ⊢;omega
 have hp_exp : p=t * u+u+1:=by rw [hp_eq];ring
 have hq_exp : q=t * (m+1 - u)+(m+1 - u)+1:=by rw [hq_eq];ring
 have hsum_tu : t * u+t * (m+1 - u)=t * (m+1):=by
   rw [← Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have hd_exp : d=3 * (t * (m+1))+2:=by rw [hd_val];ring
 have htu_ge_u : u≤ t * u:=Nat.le_mul_of_pos_left u ht1;have htv_ge_v : m+1 - u≤ t * (m+1 - u):=Nat.le_mul_of_pos_left (m+1 - u) ht1;set d_p:=3 * t * u - 2;set d_q:=3 * t * (m+1 - u) - 2
 have hdp_eq : d_p+2=3 * (t * u):=by
   have h1 : 3 * t * u=3 * (t * u):=by ring
   change 3 * t * u - 2+2=3 * (t * u);clear * - h1 htu_ge2;omega
 have hdq_eq : d_q+2=3 * (t * (m+1 - u)):=by
   have h1 : 3 * t * (m+1 - u)=3 * (t * (m+1 - u)):=by ring
   change 3 * t * (m+1 - u) - 2+2=3 * (t * (m+1 - u));clear * - h1 htv_ge2;omega
 have hp_le_dp : p - 2≤ d_p:=by clear * - hp_exp hdp_eq htu_ge2 htu_ge_u hu1;omega
 have hq_le_dq : q - 2≤ d_q:=by clear * - hq_exp hdq_eq htv_ge2 htv_ge_v hum;omega
 set Bp:=1::ₘMultiset.replicate (t * u - 1) 3;set Cp:=(3 * t - 2)::ₘMultiset.replicate (u - 1) (3 * t);set Bq:=1::ₘMultiset.replicate (t * (m+1 - u) - 1) 3;set Cq:=(3 * t - 2)::ₘMultiset.replicate (m - u) (3 * t)
 have hTp : _p d_p Bp Cp:=by
   apply _z (p - 1)
   · simp only [Bp,Cp,card_cons,card_replicate];clear * - hp_exp htu_ge2 hu1;omega
   · exact cons_ne_zero
   · exact cons_ne_zero
   · intro x hx;rcases mem_cons.mp hx with rfl | h
     · omega
     · rw [Multiset.mem_replicate] at h;omega
   · intro y hy;rcases mem_cons.mp hy with rfl | h
     · clear * - ht1;omega
     · rw [Multiset.mem_replicate] at h;clear * - h ht1;omega
   · simp only [Bp,Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul];clear * - hdp_eq htu_ge2;omega
   · simp only [Cp,Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul]
     have hmul : (u - 1) * (3 * t)+3 * t=3 * (t * u):=by
       calc (u - 1) * (3 * t)+3 * t=((u - 1)+1) * (3 * t):=by ring
         _=u * (3 * t):=by rw [Nat.sub_add_cancel hu1]
         _=3 * (t * u):=by ring
     clear * - hmul hdp_eq ht1;omega
   · have hg : (Bp+Cp).gcd=1:=_k (by simp [Bp])
     rw [hg,one_mul];simp only [Bp,Cp,card_cons,card_replicate];clear * - hdp_eq htu_ge2 htu_ge_u hu1;omega
 have hTq : _p d_q Bq Cq:=by
   apply _z (q - 1)
   · simp only [Bq,Cq,card_cons,card_replicate];clear * - hq_exp htv_ge2 hum;omega
   · exact cons_ne_zero
   · exact cons_ne_zero
   · intro x hx;rcases mem_cons.mp hx with rfl | h
     · omega
     · rw [Multiset.mem_replicate] at h;omega
   · intro y hy;rcases mem_cons.mp hy with rfl | h
     · clear * - ht1;omega
     · rw [Multiset.mem_replicate] at h;clear * - h ht1;omega
   · simp only [Bq,Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul];clear * - hdq_eq htv_ge2;omega
   · simp only [Cq,Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul]
     have hmul : (m - u) * (3 * t)+3 * t=3 * (t * (m+1 - u)):=by
       calc (m - u) * (3 * t)+3 * t=((m - u)+1) * (3 * t):=by ring
         _=(m+1 - u) * (3 * t):=by congr 1;omega
         _=3 * (t * (m+1 - u)):=by ring
     clear * - hmul hdq_eq ht1;omega
   · have hg : (Bq+Cq).gcd=1:=_k (by simp [Bq])
     rw [hg,one_mul];simp only [Bq,Cq,card_cons,card_replicate];clear * - hdq_eq htv_ge2 htv_ge_v hum;omega
 rcases _cu with ⟨x0,y0,z0,u1,u2,hxyz0,htr0,hfx0,hfy0,hfz0,hzu1,hzu2,hzd,hxu1,hxu2,hxd⟩
 rcases _X (f₁ := 2) (f₂ := 2) (s₁ := 2) (v₀ := 4) (v_t:=3 * t - 2)
     (C₁_rem:={2}) (C_t:=Multiset.replicate (u - 1) (3 * t))
     x0 y0 z0 u1 hxyz0 htr0 hfx0 hfy0 hfz0 hzu1 hxu1 hTp with
   ⟨x1,y1,z1,hfx1,hfy1,hfz1,hxyz1,htr1,hkeep⟩
 rcases hkeep u2 hzd hxd with ⟨hzw1,hxw1⟩
 have hfz1' : fullCycleType z1=2::ₘ((3 * t+2)::ₘMultiset.replicate (u - 1) (3 * t)):=by
   rw [hfz1,show 4+(3 * t - 2)=3 * t+2 by clear * - ht1;omega]
   simp only [← singleton_add];abel
 have hcard_p : Bp.card+(Multiset.replicate (u - 1) (3 * t)).card=p - 2:=by
   simp only [Bp,card_cons,card_replicate];clear * - hp_exp htu_ge2 hu1;omega
 have hfx1' : fullCycleType x1=p::ₘ2::ₘMultiset.replicate (2+(d_p - (p - 2))) 1:=by
   rw [hfx1,hcard_p,show 2+(p - 2)=p by clear * - hp4;omega,cons_swap]
 rcases _X (f₁ := p) (f₂ := 2) (s₁ := 2+(d_p - (p - 2)))
     (v₀ := 2) (v_t:=3 * t - 2)
     (C₁_rem:=(3 * t+2)::ₘMultiset.replicate (u - 1) (3 * t))
     (C_t:=Multiset.replicate (m - u) (3 * t))
     x1 y1 z1 (finSumFinEquiv (Sum.inl u2)) hxyz1 htr1 hfx1' hfy1 hfz1'
     (by rw [hzw1,hzu2]) (by rw [hxw1,hxu2]) hTq with
   ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_⟩
 have hcard_q : Bq.card+(Multiset.replicate (m - u) (3 * t)).card=q - 2:=by
   simp only [Bq,card_cons,card_replicate];clear * - hq_exp htv_ge2 hum;omega
 have hdim : 6+d_p+d_q=d:=by
   clear * - hdp_eq hdq_eq hsum_tu hd_exp htu_ge2 htv_ge2;omega
 apply _L hdim;refine ⟨x2,y2,z2,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2,hcard_q,show 2+(q - 2)=q by clear * - hp4 hpq;omega,
     show 2+(d_p - (p - 2))+(d_q - (q - 2))=s by
       clear * - hd_eq hdim hp_le_dp hq_le_dq hp4 hpq;omega]
 · rw [hfy2]
   have hrep : (3 : ℕ)::ₘ{3}+(Multiset.replicate (t * u - 1) 3 +
       Multiset.replicate (t * (m+1 - u) - 1) 3)=Multiset.replicate (t * (m+1)) 3:=by
     rw [← replicate_add,show (3 : ℕ)::ₘ{3}=Multiset.replicate 2 3 from rfl,
       ← replicate_add]
     congr 1;omega
   calc (3::ₘ{3})+Bp+Bq
       = 1::ₘ1::ₘ((3::ₘ{3})+(Multiset.replicate (t * u - 1) 3 +
           Multiset.replicate (t * (m+1 - u) - 1) 3)):=by
           simp only [Bp,Bq,← singleton_add];abel
     _=1::ₘ1::ₘMultiset.replicate (t * (m+1)) 3:=by rw [hrep]
 · rw [hfz2,show 2+(3 * t - 2)=3 * t by omega]
   have hrep : (3 * t)::ₘ(Multiset.replicate (u - 1) (3 * t) +
       Multiset.replicate (m - u) (3 * t))=Multiset.replicate m (3 * t):=by
     rw [← replicate_add,← replicate_succ]
     congr 1;omega
   calc (3 * t)::ₘ(((3 * t+2)::ₘMultiset.replicate (u - 1) (3 * t)) +
           Multiset.replicate (m - u) (3 * t))
       = (3 * t+2)::ₘ((3 * t)::ₘ(Multiset.replicate (u - 1) (3 * t) +
           Multiset.replicate (m - u) (3 * t))):=by
           simp only [← singleton_add];abel
     _=(3 * t+2)::ₘMultiset.replicate m (3 * t):=by rw [hrep]

private lemma _be {m : ℕ} {x y : Perm (Fin m)} (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let x':=t * _m x * t;let y':=t * _m y
   (∀ v : Fin m,oL x' (y' v.succ)=oL x (y v)) ∧
   (∀ a b : Fin m,x'.SameCycle (y' a.succ) (y' b.succ)↔x.SameCycle (y a) (y b)):=by
 intro t x' y';have ht2 : t * t=1:=swap_mul_self _ _;have htinv : t⁻¹ = t:=swap_inv _ _
 have htt : ∀ z : Fin (m+1),t (t z)=z:=fun z => by rw [← Perm.mul_apply,ht2];rfl
 have hy_eq : ∀ v : Fin m,y' v.succ=t (y v).succ:=fun v => by
   simp only [y',Perm.mul_apply,_F]
 have hsc_conj : ∀ p q : Fin (m+1),x'.SameCycle (t p) (t q)↔(_m x).SameCycle p q:=by
   intro p q
   have hx'eq : x'=t * _m x * t⁻¹ := by rw [htinv]
   constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt] at hn
     exact t.injective (by simpa [Perm.mul_apply] using hn)
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt,hn]
 constructor
 · intro v;rw [hy_eq v]
   have hcard : oL x' (t (y v).succ)=oL (_m x) (y v).succ:=by
     simp only [oL];refine card_bij (fun w _ => t w) ?_ ?_ ?_
     · intro w hw;rw [_t] at hw ⊢
       have hw' : x'.SameCycle (t (y v).succ) (t (t w)):=by rwa [htt]
       exact (hsc_conj (y v).succ (t w)).mp hw'
     · intro w1 _ w2 _ h;exact t.injective h
     · intro w hw;refine ⟨t w,?_,htt w⟩;rw [_t] at hw ⊢;exact (hsc_conj (y v).succ w).mpr hw
   rw [hcard,_A]
 · intro a b;rw [hy_eq a,hy_eq b,hsc_conj];exact _E x (y a) (y b)

private lemma _cj (w : ℕ) (hw3 : 3≤ w) (δ : ℕ) (hδ : δ ≤ 1) :
   ∃ (x y z : Perm (Fin (2 * w))) (u₁ u₂ : Fin (2 * w)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=2::ₘ2::ₘMultiset.replicate (2 * w - 4) 1 ∧
     fullCycleType y=w::ₘ{w} ∧
     fullCycleType z=(w - δ)::ₘ{w + δ} ∧
     oL z u₁ = w - δ ∧ oL z u₂ = w - δ ∧ z.SameCycle u₁ u₂ ∧
     oL x (y u₁)=2∧oL x (y u₂)=2 ∧ ¬ x.SameCycle (y u₁) (y u₂):=by
 have hstep : ∀ (n₀ n₂ n₁ : ℕ),
     ∃ (x y z : Perm (Fin (4+n₀ + n₂ + n₁))) (a0 a1 a2 a3 : Fin (4+n₀ + n₂ + n₁)),
       x * y * z=1∧Transitive x y z ∧
       fullCycleType x=2::ₘ2::ₘMultiset.replicate (n₀ + n₂ + n₁) 1 ∧
       fullCycleType y=(2+n₀ + n₁)::ₘ{2+n₂} ∧
       fullCycleType z=(2+n₀)::ₘ{2+n₂ + n₁} ∧
       oL y a0=2+n₀ + n₁ ∧ oL y a1=2+n₀ + n₁ ∧ oL y a2=2+n₂ ∧
       y.SameCycle a0 a1 ∧ ¬ y.SameCycle a0 a2 ∧
       oL z a0=2+n₀ ∧ oL z a3=2+n₀ ∧ z.SameCycle a0 a3 ∧
       oL z a1=2+n₂ + n₁ ∧ oL z a2=2+n₂ + n₁ ∧
       z.SameCycle a1 a2 ∧ ¬ z.SameCycle a0 a1 ∧
       oL x (y a3)=2∧oL x (y a0)=2 ∧ ¬ x.SameCycle (y a3) (y a0):=by
   have h0 : ∃ (x y z : Perm (Fin 4)) (a0 a1 a2 a3 : Fin 4),
       x * y * z=1∧Transitive x y z ∧
       fullCycleType x=2::ₘ2::ₘMultiset.replicate 0 1 ∧
       fullCycleType y=2::ₘ{2}∧fullCycleType z=2::ₘ{2} ∧
       oL y a0=2∧oL y a1=2∧oL y a2=2 ∧
       y.SameCycle a0 a1 ∧ ¬ y.SameCycle a0 a2 ∧
       oL z a0=2∧oL z a3=2∧z.SameCycle a0 a3 ∧
       oL z a1=2∧oL z a2=2 ∧
       z.SameCycle a1 a2 ∧ ¬ z.SameCycle a0 a1 ∧
       oL x (y a3)=2∧oL x (y a0)=2 ∧ ¬ x.SameCycle (y a3) (y a0):=by
     let x0 : Perm (Fin 4):=_M [[0,2],[1,3]];let y0 : Perm (Fin 4):=_M [[0,1],[2,3]];let z0 : Perm (Fin 4):=_M [[0,3],[1,2]]
     have hxyz : x0 * y0 * z0=1:=by decide
     have htr : Transitive x0 y0 z0:=by
       rw [_ar hxyz];intro i j
       have hreach : ∀ v : Fin 4,∃ g ∈ Subgroup.closure ({x0,y0} : Set (Perm (Fin 4))),g 0=v:=by
         intro v;fin_cases v
         · exact ⟨1,Subgroup.one_mem _,rfl⟩
         · exact ⟨y0,subset_closure (by simp),by decide⟩
         · exact ⟨x0,subset_closure (by simp),by decide⟩
         · exact ⟨y0 * x0,Subgroup.mul_mem _ (subset_closure (by simp))
             (subset_closure (by simp)),by decide⟩
       rcases hreach i with ⟨g1,hg1,hi⟩;rcases hreach j with ⟨g2,hg2,hj⟩
       exact ⟨g2 * g1⁻¹,Subgroup.mul_mem _ hg2 (Subgroup.inv_mem _ hg1),by
         rw [Perm.mul_apply,← hi,_S,hj]⟩
     have hfx : fullCycleType x0=2::ₘ2::ₘMultiset.replicate 0 1:=by
       rw [_B x0 ([[0,2],[1,3]] : List (List (Fin 4))) rfl
         (by decide) (by decide) (by decide)]
       change ((2 :: 2 :: [] : List ℕ) : Multiset ℕ)+0=2::ₘ2::ₘ0;simp only [_a6,coe_nil,add_zero]
     have hfy : fullCycleType y0=2::ₘ{2}:=by
       rw [_B y0 ([[0,1],[2,3]] : List (List (Fin 4))) rfl
         (by decide) (by decide) (by decide)]
       change ((2 :: 2 :: [] : List ℕ) : Multiset ℕ)+0=_;simp only [_a6,coe_nil,add_zero];rfl
     have hfz : fullCycleType z0=2::ₘ{2}:=by
       rw [_B z0 ([[0,3],[1,2]] : List (List (Fin 4))) rfl
         (by decide) (by decide) (by decide)]
       change ((2 :: 2 :: [] : List ℕ) : Multiset ℕ)+0=_;simp only [_a6,coe_nil,add_zero];rfl
     have hsc_inv : ∀ (p : Perm (Fin 4)),p ^ 2=1→ ∀ a b : Fin 4,
         p.SameCycle a b↔(a=b∨p a=b):=by
       intro p hp2 a b;constructor
       · rintro ⟨n,rfl⟩
         have hdiv : n=2 * (n / 2)+n % 2:=by omega
         have hmod : n % 2=0∨n % 2=1:=by omega
         rw [hdiv,zpow_add,zpow_mul,show p ^ (2 : ℤ)=1 from by exact_mod_cast hp2,
           one_zpow,one_mul]
         rcases hmod with h | h <;> rw [h] <;> simp
       · rintro (rfl | rfl)
         · exact SameCycle.refl _ _
         · exact ⟨1,by simp⟩
     have hoL_inv : ∀ (p : Perm (Fin 4)),p ^ 2=1→ (∀ v,p v≠ v)→ ∀ v,oL p v=2:=by
       intro p hp2 hfix v
       have hset : _N p v={v,p v}:=by
         ext b;rw [_t,hsc_inv p hp2];simp [eq_comm]
       rw [oL,hset,Finset.card_pair (Ne.symm (hfix v))]
     have hx2 : x0 ^ 2=1:=by decide
     have hy2 : y0 ^ 2=1:=by decide
     have hz2 : z0 ^ 2=1:=by decide
     exact ⟨x0,y0,z0,0,1,2,3,hxyz,htr,hfx,hfy,hfz,
       hoL_inv y0 hy2 (by decide) 0,hoL_inv y0 hy2 (by decide) 1,hoL_inv y0 hy2 (by decide) 2,
       (hsc_inv y0 hy2 0 1).mpr (Or.inr (by decide)),by rw [hsc_inv y0 hy2];decide,
       hoL_inv z0 hz2 (by decide) 0,hoL_inv z0 hz2 (by decide) 3,
       (hsc_inv z0 hz2 0 3).mpr (Or.inr (by decide)),
       hoL_inv z0 hz2 (by decide) 1,hoL_inv z0 hz2 (by decide) 2,
       (hsc_inv z0 hz2 1 2).mpr (Or.inr (by decide)),by rw [hsc_inv z0 hz2];decide,
       hoL_inv x0 hx2 (by decide) (y0 3),hoL_inv x0 hx2 (by decide) (y0 0),
       by rw [hsc_inv x0 hx2];decide⟩

   have hstep0 : ∀ n₀ : ℕ,
       ∃ (x y z : Perm (Fin (4+n₀))) (a0 a1 a2 a3 : Fin (4+n₀)),
         x * y * z=1∧Transitive x y z ∧
         fullCycleType x=2::ₘ2::ₘMultiset.replicate n₀ 1 ∧
         fullCycleType y=(2+n₀)::ₘ{2} ∧
         fullCycleType z=(2+n₀)::ₘ{2} ∧
         oL y a0=2+n₀ ∧ oL y a1=2+n₀ ∧ oL y a2=2 ∧
         y.SameCycle a0 a1 ∧ ¬ y.SameCycle a0 a2 ∧
         oL z a0=2+n₀ ∧ oL z a3=2+n₀ ∧ z.SameCycle a0 a3 ∧
         oL z a1=2∧oL z a2=2 ∧
         z.SameCycle a1 a2 ∧ ¬ z.SameCycle a0 a1 ∧
         oL x (y a3)=2∧oL x (y a0)=2 ∧ ¬ x.SameCycle (y a3) (y a0):=by
     intro n₀;induction n₀ with
     | zero => exact h0
     | succ k ih =>
       rcases ih with ⟨x,y,z,a0,a1,a2,a3,hxyz,htr,hfx,hfy,hfz,
         hya0,hya1,hya2,hy01,hy02,hza0,hza3,hz03,hza1,hza2,hz12,hz01,hxa3,hxa0,hxd⟩
       rcases _bu hxyz htr a0 with ⟨h1,h2,h3,h4,h5,hynsc,hysc,hznsc,hzsc⟩;rcases _be (x:=x) (y:=y) a0 with ⟨hx_oL,hx_sc⟩;let t:=swap a0.succ (0 : Fin (4+k+1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t
       have hfx' : fullCycleType x'=2::ₘ2::ₘMultiset.replicate (k+1) 1:=by
         rw [h3,hfx,replicate_succ];simp only [← singleton_add];abel
       have hfy' : fullCycleType y'=(2+(k+1))::ₘ{2}:=by
         rw [hya0,hfy] at h4
         have hc : fullCycleType y'+{2+k}=((2+(k+1))::ₘ{2})+{2+k}:=by
           rw [h4,show 2+k+1=2+(k+1) by omega];simp only [← singleton_add];abel
         exact add_right_cancel hc
       have hfz' : fullCycleType z'=(2+(k+1))::ₘ{2}:=by
         rw [hza0,hfz] at h5
         have hc : fullCycleType z'+{2+k}=((2+(k+1))::ₘ{2})+{2+k}:=by
           rw [h5,show 2+k+1=2+(k+1) by omega];simp only [← singleton_add];abel
         exact add_right_cancel hc
       have hz12' : z'.SameCycle a1.succ a2.succ :=
         (_u z a0 a1 a2).mpr hz12
       refine ⟨x',y',z',a0.succ,a1.succ,a2.succ,a3.succ,h1,h2,hfx',hfy',hfz',
         by rw [(hysc a0 (SameCycle.refl _ _)).1,hya0];omega,
         by rw [(hysc a1 hy01).1,hya1];omega,
         by rw [(hynsc a2 hy02).1,hya2],
         (hysc a1 hy01).2,(hynsc a2 hy02).2,
         by rw [(hzsc a0 (SameCycle.refl _ _)).1,hza0];omega,
         by rw [(hzsc a3 hz03).1,hza3];omega,
         (hzsc a3 hz03).2,
         by rw [(hznsc a1 hz01).1,hza1],
         by rw [(hznsc a2 (fun h => hz01 (h.trans hz12.symm))).1,hza2],
         hz12',(hznsc a1 hz01).2,
         by rw [hx_oL a3,hxa3],by rw [hx_oL a0,hxa0],fun h => hxd ((hx_sc a3 a0).mp h)⟩
   have hstep2 : ∀ n₀ n₂ : ℕ,
       ∃ (x y z : Perm (Fin (4+n₀ + n₂))) (a0 a1 a2 a3 : Fin (4+n₀ + n₂)),
         x * y * z=1∧Transitive x y z ∧
         fullCycleType x=2::ₘ2::ₘMultiset.replicate (n₀ + n₂) 1 ∧
         fullCycleType y=(2+n₀)::ₘ{2+n₂} ∧
         fullCycleType z=(2+n₀)::ₘ{2+n₂} ∧
         oL y a0=2+n₀ ∧ oL y a1=2+n₀ ∧ oL y a2=2+n₂ ∧
         y.SameCycle a0 a1 ∧ ¬ y.SameCycle a0 a2 ∧
         oL z a0=2+n₀ ∧ oL z a3=2+n₀ ∧ z.SameCycle a0 a3 ∧
         oL z a1=2+n₂ ∧ oL z a2=2+n₂ ∧
         z.SameCycle a1 a2 ∧ ¬ z.SameCycle a0 a1 ∧
         oL x (y a3)=2∧oL x (y a0)=2 ∧ ¬ x.SameCycle (y a3) (y a0):=by
     intro n₀ n₂;induction n₂ with
     | zero => simpa using hstep0 n₀
     | succ k ih =>
       rcases ih with ⟨x,y,z,a0,a1,a2,a3,hxyz,htr,hfx,hfy,hfz,
         hya0,hya1,hya2,hy01,hy02,hza0,hza3,hz03,hza1,hza2,hz12,hz01,hxa3,hxa0,hxd⟩
       rcases _bu hxyz htr a2 with ⟨h1,h2,h3,h4,h5,hynsc,hysc,hznsc,hzsc⟩;rcases _be (x:=x) (y:=y) a2 with ⟨hx_oL,hx_sc⟩;let t:=swap a2.succ (0 : Fin (4+n₀ + k+1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t;have hy20 : ¬ y.SameCycle a2 a0:=fun h => hy02 h.symm;have hy21 : ¬ y.SameCycle a2 a1:=fun h => hy02 (hy01.trans h.symm);have hz20 : ¬ z.SameCycle a2 a0:=fun h => hz01 (h.symm.trans hz12.symm);have hz23 : ¬ z.SameCycle a2 a3:=fun h => hz20 (h.trans hz03.symm)
       have hfx' : fullCycleType x'=2::ₘ2::ₘMultiset.replicate (n₀ + (k+1)) 1:=by
         rw [h3,hfx,show n₀ + (k+1)=(n₀ + k)+1 by omega,replicate_succ]
         simp only [← singleton_add];abel
       have hfy' : fullCycleType y'=(2+n₀)::ₘ{2+(k+1)}:=by
         rw [hya2,hfy] at h4
         have hc : fullCycleType y'+{2+k}=((2+n₀)::ₘ{2+(k+1)})+{2+k}:=by
           rw [h4,show 2+k+1=2+(k+1) by omega];simp only [← singleton_add];abel
         exact add_right_cancel hc
       have hfz' : fullCycleType z'=(2+n₀)::ₘ{2+(k+1)}:=by
         rw [hza2,hfz] at h5
         have hc : fullCycleType z'+{2+k}=((2+n₀)::ₘ{2+(k+1)})+{2+k}:=by
           rw [h5,show 2+k+1=2+(k+1) by omega];simp only [← singleton_add];abel
         exact add_right_cancel hc
       have hy01' : y'.SameCycle a0.succ a1.succ :=
         (_v y a2 a0 a1).mpr hy01
       have hz03' : z'.SameCycle a0.succ a3.succ :=
         (_u z a2 a0 a3).mpr hz03
       refine ⟨x',y',z',a0.succ,a1.succ,a2.succ,a3.succ,h1,h2,hfx',hfy',hfz',
         by rw [(hynsc a0 hy20).1,hya0],by rw [(hynsc a1 hy21).1,hya1],
         by rw [(hysc a2 (SameCycle.refl _ _)).1,hya2];omega,
         hy01',fun h => (hynsc a0 hy20).2 h.symm,
         by rw [(hznsc a0 hz20).1,hza0],by rw [(hznsc a3 hz23).1,hza3],hz03',
         by rw [(hzsc a1 hz12.symm).1,hza1];omega,
         by rw [(hzsc a2 (SameCycle.refl _ _)).1,hza2];omega,
         (hzsc a1 hz12.symm).2.symm,
         fun h => (hznsc a0 hz20).2 ((hzsc a1 hz12.symm).2.trans h.symm),
         by rw [hx_oL a3,hxa3],by rw [hx_oL a0,hxa0],fun h => hxd ((hx_sc a3 a0).mp h)⟩
   intro n₀ n₂ n₁;induction n₁ with
   | zero => simpa using hstep2 n₀ n₂
   | succ k ih =>
     rcases ih with ⟨x,y,z,a0,a1,a2,a3,hxyz,htr,hfx,hfy,hfz,
       hya0,hya1,hya2,hy01,hy02,hza0,hza3,hz03,hza1,hza2,hz12,hz01,hxa3,hxa0,hxd⟩
     rcases _bu hxyz htr a1 with ⟨h1,h2,h3,h4,h5,hynsc,hysc,hznsc,hzsc⟩;rcases _be (x:=x) (y:=y) a1 with ⟨hx_oL,hx_sc⟩;let t:=swap a1.succ (0 : Fin (4+n₀ + n₂ + k+1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t;have hy12 : ¬ y.SameCycle a1 a2:=fun h => hy02 (hy01.trans h);have hz10 : ¬ z.SameCycle a1 a0:=fun h => hz01 h.symm;have hz13 : ¬ z.SameCycle a1 a3:=fun h => hz10 (h.trans hz03.symm)
     have hfx' : fullCycleType x'=2::ₘ2::ₘMultiset.replicate (n₀ + n₂ + (k+1)) 1:=by
       rw [h3,hfx,show n₀ + n₂ + (k+1)=(n₀ + n₂ + k)+1 by omega,replicate_succ]
       simp only [← singleton_add];abel
     have hfy' : fullCycleType y'=(2+n₀ + (k+1))::ₘ{2+n₂}:=by
       rw [hya1,hfy] at h4
       have hc : fullCycleType y'+{2+n₀ + k}=((2+n₀ + (k+1))::ₘ{2+n₂})+{2+n₀ + k}:=by
         rw [h4,show 2+n₀ + k+1=2+n₀ + (k+1) by omega];simp only [← singleton_add];abel
       exact add_right_cancel hc
     have hfz' : fullCycleType z'=(2+n₀)::ₘ{2+n₂ + (k+1)}:=by
       rw [hza1,hfz] at h5
       have hc : fullCycleType z'+{2+n₂ + k}=((2+n₀)::ₘ{2+n₂ + (k+1)})+{2+n₂ + k}:=by
         rw [h5,show 2+n₂ + k+1=2+n₂ + (k+1) by omega];simp only [← singleton_add];abel
       exact add_right_cancel hc
     have hz03' : z'.SameCycle a0.succ a3.succ :=
       (_u z a1 a0 a3).mpr hz03
     refine ⟨x',y',z',a0.succ,a1.succ,a2.succ,a3.succ,h1,h2,hfx',hfy',hfz',
       by rw [(hysc a0 hy01.symm).1,hya0];omega,
       by rw [(hysc a1 (SameCycle.refl _ _)).1,hya1];omega,
       by rw [(hynsc a2 hy12).1,hya2],
       (hysc a0 hy01.symm).2.symm,
       fun h => (hynsc a2 hy12).2 ((hysc a0 hy01.symm).2.trans h),
       by rw [(hznsc a0 hz10).1,hza0],by rw [(hznsc a3 hz13).1,hza3],hz03',
       by rw [(hzsc a1 (SameCycle.refl _ _)).1,hza1];omega,
       by rw [(hzsc a2 hz12).1,hza2];omega,
       (hzsc a2 hz12).2,fun h => (hznsc a0 hz10).2 h.symm,
       by rw [hx_oL a3,hxa3],by rw [hx_oL a0,hxa0],fun h => hxd ((hx_sc a3 a0).mp h)⟩
 rcases hstep (w - 2 - δ) (w - 2) δ with
   ⟨x,y,z,a0,_,_,a3,hxyz,htr,hfx,hfy,hfz,_,_,_,_,_,hza0,hza3,hz03,
     _,_,_,_,hxa3,hxa0,hxd⟩
 have hdim : 4+(w - 2 - δ)+(w - 2) + δ = 2 * w:=by omega
 have hgoal : ∀ n,4+(w - 2 - δ)+(w - 2) + δ = n →
     ∃ (x y z : Perm (Fin n)) (u₁ u₂ : Fin n),
       x * y * z=1∧Transitive x y z ∧
       fullCycleType x=2::ₘ2::ₘMultiset.replicate (2 * w - 4) 1 ∧
       fullCycleType y=w::ₘ{w} ∧
       fullCycleType z=(w - δ)::ₘ{w + δ} ∧
       oL z u₁ = w - δ ∧ oL z u₂ = w - δ ∧ z.SameCycle u₁ u₂ ∧
       oL x (y u₁)=2∧oL x (y u₂)=2 ∧ ¬ x.SameCycle (y u₁) (y u₂):=by
   intro n hn;subst hn
   refine ⟨x,y,z,a3,a0,hxyz,htr,?_,?_,?_,by omega,by omega,hz03.symm,hxa3,hxa0,hxd⟩
   · rw [hfx,show (w - 2 - δ)+(w - 2) + δ = 2 * w - 4 by omega]
   · rw [hfy,show 2+(w - 2 - δ) + δ = w by omega,show 2+(w - 2)=w by omega]
   · rw [hfz,show 2+(w - 2 - δ)=w - δ by omega,show 2+(w - 2) + δ = w + δ by omega]
 exact hgoal (2 * w) hdim

private lemma _c6 {d q s : ℕ} {B C : Multiset ℕ}
   (hB : Branch d B) (hC : Branch d C)
   (hq3 : 3≤ q) (hs2 : 2≤ s) (hd : 3+q+s=d)
   (hBC_card : B.card+C.card=3+q) (hB4 : 4≤ B.card) (hC4 : 4≤ C.card)
   (hb1 : 2≤ B.count 1) (h1nC : 1 ∉ C) (h2nC : 2 ∉ C)
   (hB3 : ∃ x ∈ B,3≤ x) (hC3 : ∃ y ∈ C,3≤ y)
   (hno_sp : B.count 1 < 3 ∨ ∀ y ∈ C,y≤ 3) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=3::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hC_ge3 : ∀ y ∈ C,3≤ y:=fun y hy => by
   have h1:=hC.1 y hy;have hn1 : y≠ 1:=fun h => h1nC (h ▸ hy);have hn2 : y≠ 2:=fun h => h2nC (h ▸ hy);omega
 have hC_ne : C≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _a0 hC_ne with ⟨v,hv_mem,hv_max⟩
 have hv4 : 4≤ v:=by
   by_contra hlt
   have hv3 : v=3:=by have:=hC_ge3 v hv_mem;omega
   have h3dvd : 3 ∣ C.gcd:=by
     rw [Multiset.dvd_gcd];intro y hy;have h1:=hC_ge3 y hy;have h2:=hv_max y hy
     have hy3 : y=3:=by omega
     rw [hy3]
   rw [hC.2.2.2] at h3dvd
   exact absurd (Nat.le_of_dvd (by omega) h3dvd) (by omega)
 have hb1_eq2 : B.count 1=2:=by
   rcases hno_sp with hlt | hle
   · omega
   · have:=hle v hv_mem;omega
 have hB_ne : B≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _a0 hB_ne with ⟨w,hw_mem,hw_max⟩
 have hw3 : 3≤ w:=by rcases hB3 with ⟨x,hx,hx3⟩;exact le_trans hx3 (hw_max x hx)
 have h1_er_cnt : 2≤ (B.erase w).count 1:=by
   rw [Multiset.count_erase_of_ne (by omega : (1 : ℕ)≠ w)];omega
 rcases _aE h1_er_cnt with ⟨Br,hBr_eq⟩
 have hB_eq : B=w::ₘ1::ₘ1::ₘBr:=by
   have h1:=(cons_erase hw_mem).symm;rw [h1,hBr_eq,show Multiset.replicate 2 1=1::ₘ{1} from rfl];simp only [cons_add,singleton_add]
 have h1nBr : 1 ∉ Br:=by
   intro hm;have hc:=congrArg (Multiset.count 1) hB_eq;have hp:=count_pos.mpr hm
   simp [Multiset.count_cons_of_ne (by omega : (1 : ℕ)≠ w)] at hc;omega
 set Cr:=C.erase v;have hC_eq : C=v::ₘCr:=(cons_erase hv_mem).symm
 have hBr_card : Br.card+3=B.card:=by have:=congrArg Multiset.card hB_eq;simp at this;omega
 have hCr_card : Cr.card+1=C.card:=by have:=congrArg Multiset.card hC_eq;simp at this;omega
 have hBr_sum : w+2+Br.sum=d:=by
   have:=congrArg Multiset.sum hB_eq;rw [hB.2.1] at this;simp at this;omega
 have hCr_sum : v+Cr.sum=d:=by
   have:=congrArg Multiset.sum hC_eq;rw [hC.2.1] at this;simp at this;omega
 have hBr_bd : ∀ x ∈ Br,2≤ x∧x≤ w:=fun x hx => by
   have hm : x ∈ B:=by rw [hB_eq];simp [hx]
   have h1:=hB.1 x hm;have hne1 : x≠ 1:=fun h => h1nBr (h ▸ hx)
   exact ⟨by omega,hw_max x hm⟩
 have hCr_bd : ∀ y ∈ Cr,3≤ y∧y≤ v:=fun y hy => by
   have hm : y ∈ C:=by rw [hC_eq];simp [hy]
   exact ⟨hC_ge3 y hm,hv_max y hm⟩
 have hBr_ne : Br≠ 0:=Multiset.card_pos.mp (by omega)
 have hCr_ne : Cr≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _ag hBr_ne with ⟨b0,hb0_mem,hb0_min⟩;rcases _ag hCr_ne with ⟨c0,hc0_mem,hc0_min⟩;have hb0_bd:=hBr_bd b0 hb0_mem;have hc0_bd:=hCr_bd c0 hc0_mem

 by_cases hR1 : c0≤ w - 1∧c0+1≤ s+3
 · have hC_sp : C=v::ₘ({c0}+Cr.erase c0):=by
     rw [hC_eq,singleton_add,cons_erase hc0_mem]
   have hB_sp : B=w::ₘ1::ₘ1::ₘ(0+Br):=by rw [zero_add];exact hB_eq
   have ht1 : _i (c0+1) (c0::ₘ{1}) (1::ₘ{c0}) c0 1 :=
     _r (c0+1) (by simp) (by omega) (by omega) (by omega)
       (fun x hx => by simp at hx;omega) (fun y hy => by simp at hy;omega)
       (by simp) (by simp;omega) (by simp;omega) (Or.inl (Multiset.mem_singleton_self 1))
   have ht2 : _i (d - (c0+1)) ((w - c0)::ₘ(1::ₘBr))
       ((v - 1)::ₘCr.erase c0) (w - c0) (v - 1):=by
     apply _r (d - (c0+1))
     · have:=Multiset.card_erase_add_one hc0_mem;simp;omega
     · omega
     · omega
     · omega
     · intro x hx;rcases mem_cons.mp hx with rfl | h
       · omega
       · have:=(hBr_bd x h).1;omega
     · intro y hy;have:=(hCr_bd y (Multiset.mem_of_mem_erase hy)).1;omega
     · simp;omega
     · have:=sum_erase hc0_mem;omega
     · have:=Multiset.card_erase_add_one hc0_mem;simp;omega
     · exact Or.inl (Multiset.mem_cons_self 1 _)
   rcases _Z ht1 ht2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   apply _L (by omega : (c0+1)+(d - (c0+1))=d)
   refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hfx]
     have h1 : ({1} : Multiset ℕ).card+({c0} : Multiset ℕ).card+1=3:=by simp
     have h2 : (1::ₘBr).card+(Cr.erase c0).card+1=q:=by
       have:=Multiset.card_erase_add_one hc0_mem;simp;omega
     rw [h1,h2,cons_add,add_cons,← replicate_add,
       show c0+1 - 3+(d - (c0+1) - q)=s by omega]
   · rw [hfy,hB_eq,show c0+(w - c0)=w by omega,singleton_add]
   · rw [hfz,hC_sp,show 1+(v - 1)=v by omega]

 by_cases hR2 : b0+2≤ v - 1∧b0+2≤ s+3
 · have hB_sp : B=w::ₘ1::ₘ1::ₘ({b0}+Br.erase b0):=by
     rw [hB_eq,singleton_add,cons_erase hb0_mem]
   have ht1 : _i (b0+2) (1::ₘ1::ₘ{b0}) ((b0+2)::ₘ0) 1 (b0+2) :=
     _r (b0+2) (by simp) (by omega) (by omega) (by omega)
       (fun x hx => by simp at hx;rcases hx with rfl | rfl <;> omega)
       (fun _ h => absurd h (Multiset.notMem_zero _))
       (by simp;omega) (by simp) (by simp;omega) (Or.inl (Multiset.mem_cons_self 1 _))
   have ht2 : _i (d - (b0+2)) ((w - 1)::ₘ(1::ₘBr.erase b0))
       ((v - (b0+2))::ₘCr) (w - 1) (v - (b0+2)):=by
     apply _r (d - (b0+2))
     · have:=Multiset.card_erase_add_one hb0_mem;simp;omega
     · omega
     · omega
     · omega
     · intro x hx;rcases mem_cons.mp hx with rfl | h
       · omega
       · have:=(hBr_bd x (Multiset.mem_of_mem_erase h)).1;omega
     · intro y hy;have:=(hCr_bd y hy).1;omega
     · have:=sum_erase hb0_mem;simp;omega
     · omega
     · have:=Multiset.card_erase_add_one hb0_mem;simp;omega
     · exact Or.inl (Multiset.mem_cons_self 1 _)
   rcases _Z ht1 ht2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   apply _L (by omega : (b0+2)+(d - (b0+2))=d)
   refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hfx]
     have h1 : (1::ₘ({b0} : Multiset ℕ)).card+(0 : Multiset ℕ).card+1=3:=by simp
     have h2 : (1::ₘBr.erase b0).card+Cr.card+1=q:=by
       have:=Multiset.card_erase_add_one hb0_mem;simp;omega
     rw [h1,h2,cons_add,add_cons,← replicate_add,
       show b0+2 - 3+(d - (b0+2) - q)=s by omega]
   · rw [hfy,hB_sp,show 1+(w - 1)=w by omega];simp only [← singleton_add];abel
   · rw [hfz,hC_eq,show b0+2+(v - (b0+2))=v by omega,zero_add]

 by_cases hR34 : v=w+1∧w≤ s+3
 · have ht1 : _i w ((w - 2)::ₘ(1::ₘ{1})) (w::ₘ0) (w - 2) w :=
     _r w (by simp) (by omega) (by omega) (by omega)
       (fun x hx => by simp at hx;omega)
       (fun _ h => absurd h (Multiset.notMem_zero _))
       (by simp;omega) (by simp) (by simp;omega) (Or.inl (Multiset.mem_cons_self 1 _))
   have hmt2 : _p (d - w - 1) (1::ₘBr) Cr:=by
     apply _z q
     · simp;omega
     · exact cons_ne_zero
     · exact hCr_ne
     · intro x hx;rcases mem_cons.mp hx with rfl | h
       · omega
       · have:=(hBr_bd x h).1;omega
     · intro y hy;have:=(hCr_bd y hy).1;omega
     · simp;omega
     · omega
     · have hg : ((1::ₘBr)+Cr).gcd=1:=_k (by simp)
       rw [hg,one_mul];simp;omega
   have ht2 : _i (d - w) (2::ₘBr) (1::ₘCr) 2 1 :=
     _ba (by omega) (by omega) (by simp;omega) hmt2
   rcases _Z ht1 ht2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   apply _L (by omega : w+(d - w)=d)
   refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hfx]
     have h1 : (1::ₘ({1} : Multiset ℕ)).card+(0 : Multiset ℕ).card+1=3:=by simp
     have h2 : Br.card+Cr.card+1=q:=by omega
     rw [h1,h2,cons_add,add_cons,← replicate_add,
       show w - 3+(d - w - q)=s by omega]
   · rw [hfy,hB_eq,show w - 2+2=w by omega];simp only [← singleton_add];abel
   · rw [hfz,hC_eq,show w+1=v by omega,zero_add]

 have hC_lb : C.card * c0≤ d:=by
   have h1':=_h (s:=Cr) (m:=c0) hc0_min
   have h2 : C.card * c0=Cr.card * c0+c0:=by
     rw [show C.card=Cr.card+1 by omega,Nat.add_mul,one_mul]
   omega
 have hB_lb : (B.card - 2) * b0+2≤ d:=by
   have h1:=_h (s:=Br) (m:=b0) hb0_min
   have h2 : (B.card - 2) * b0=Br.card * b0+b0:=by
     rw [show B.card - 2=Br.card+1 by omega,Nat.add_mul,one_mul]
   omega
 have hc0_le_s2 : c0≤ s+2∨b0≤ s+1:=by
   by_contra hboth;push Not at hboth
   have h1 : C.card * (s+3)≤ d:=le_trans (Nat.mul_le_mul_left _ (by omega)) hC_lb
   have h2 : (B.card - 2) * (s+2)+2≤ d:=le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 2) hB_lb
   have h3 : (B.card : ℤ) * ((s : ℤ)+2) - 2 * (s : ℤ) - 2≤ (B.card : ℤ)+(C.card : ℤ)+(s : ℤ):=by
     have h2z : ((B.card - 2 : ℕ) : ℤ) * ((s : ℤ)+2)+2≤ (d : ℤ):=by exact_mod_cast h2
     have hbc_z : (B.card : ℤ)+(C.card : ℤ)+(s : ℤ)=(d : ℤ):=by omega
     have hsub : ((B.card - 2 : ℕ) : ℤ)=(B.card : ℤ) - 2:=by omega
     rw [hsub] at h2z;linarith only [h2z,hbc_z]
   have h4 : (C.card : ℤ) * ((s : ℤ)+3)≤ (B.card : ℤ)+(C.card : ℤ)+(s : ℤ):=by
     have h1z : (C.card : ℤ) * ((s : ℤ)+3)≤ (d : ℤ):=by exact_mod_cast h1
     have hbc_z : (B.card : ℤ)+(C.card : ℤ)+(s : ℤ)=(d : ℤ):=by omega
     linarith only [h1z,hbc_z]
   have hB4z : (4 : ℤ)≤ B.card:=by omega
   have hC4z : (4 : ℤ)≤ C.card:=by omega
   have hs2z : (2 : ℤ)≤ s:=by omega
   nlinarith only [h3,h4,hB4z,hC4z,hs2z]
 have hc0_ge_w : w≤ c0:=by
   by_contra hlt
   have hc0_big : s+3≤ c0:=by omega
   have hb0_le : b0≤ s+1:=by rcases hc0_le_s2 with h | h;omega;exact h
   have hv_le : v≤ b0+2:=by omega
   have hall_v : ∀ y ∈ C,y=v:=fun y hy => by
     rcases (show y=v∨y ∈ Cr by rw [hC_eq] at hy;exact mem_cons.mp hy) with rfl | hyr
     · rfl
     · have:=hc0_min y hyr;have:=hv_max y hy;omega
   have hvdvd : v ∣ C.gcd:=by
     rw [Multiset.dvd_gcd];intro y hy;rw [hall_v y hy]
   rw [hC.2.2.2] at hvdvd
   exact absurd (Nat.le_of_dvd (by omega) hvdvd) (by omega)
 have hb0_ge_v2 : v≤ b0+2:=by
   by_contra hlt
   have hb0_big : s+2≤ b0:=by omega
   have hc0_le : c0≤ s+2:=by rcases hc0_le_s2 with h | h;exact h;omega
   have hweq : w=s+2:=by omega
   have hb0eq : b0=s+2:=by omega
   have hc0eq : c0=s+2:=by omega
   have h1 : C.card * (s+2)+1≤ d:=by
     have hcr:=_h (s:=Cr) (m:=s+2) (fun y hy => by have:=hc0_min y hy;omega)
     have hcr_m : C.card * (s+2)=Cr.card * (s+2)+(s+2):=by
       rw [show C.card=Cr.card+1 by omega,Nat.add_mul,one_mul]
     omega
   have h2 : (B.card - 2) * (s+2)+2≤ d:=le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 2) hB_lb
   have hB_ge_C : C.card≤ B.card - 2:=by
     have hB_eq_sum : d=(B.card - 2) * (s+2)+2:=by
       have hall_w : ∀ x ∈ Br,x=s+2:=fun x hx => by
         have:=hb0_min x hx;have:=(hBr_bd x hx).2;omega
       have hbr_s : Br.sum=Br.card * (s+2):=by
         have hlo:=_h (s:=Br) (m:=s+2) (fun x hx => by rw [hall_w x hx])
         have hhi : Br.sum≤ Br.card * (s+2):=by
           have hrep : Br=Multiset.replicate Br.card (s+2):=eq_replicate_card.mpr hall_w;rw [hrep];simp
         omega
       have : (B.card - 2) * (s+2)=Br.card * (s+2)+(s+2):=by
         rw [show B.card - 2=Br.card+1 by omega,Nat.add_mul,one_mul]
       omega
     have hs2_ge : 2≤ s:=by omega
     nlinarith only [h1,hB_eq_sum,hs2_ge]
   have h3 : (C.card : ℤ) * ((s : ℤ)+2)≤ (B.card : ℤ)+(C.card : ℤ)+(s : ℤ):=by
     have h1z : (C.card : ℤ) * ((s : ℤ)+2)≤ (d : ℤ):=by exact_mod_cast (le_trans (Nat.le_succ _) h1)
     have hbc_z : (B.card : ℤ)+(C.card : ℤ)+(s : ℤ)=(d : ℤ):=by omega
     linarith only [h1z,hbc_z]
   have h4 : ((B.card - 2 : ℕ) : ℤ) * ((s : ℤ)+2)+2≤ (B.card : ℤ)+(C.card : ℤ)+(s : ℤ):=by
     have h2z : ((B.card - 2 : ℕ) : ℤ) * ((s : ℤ)+2)+2≤ (d : ℤ):=by exact_mod_cast h2
     have hbc_z : (B.card : ℤ)+(C.card : ℤ)+(s : ℤ)=(d : ℤ):=by omega
     linarith only [h2z,hbc_z]
   have hsub : ((B.card - 2 : ℕ) : ℤ)=(B.card : ℤ) - 2:=by omega
   have hC4z : (4 : ℤ)≤ C.card:=by omega
   have hs2z : (2 : ℤ)≤ s:=by omega
   have hBCz : (C.card : ℤ)≤ (B.card : ℤ) - 2:=by omega
   rw [hsub] at h4;nlinarith only [h3,h4,hC4z,hs2z,hBCz]
 have hv_gt_w : w < v:=by
   by_contra hle
   have hall_v : ∀ y ∈ C,y=v:=fun y hy => by
     rcases (show y=v∨y ∈ Cr by rw [hC_eq] at hy;exact mem_cons.mp hy) with rfl | hyr
     · rfl
     · have:=hc0_min y hyr;have:=hv_max y hy;omega
   have hvdvd : v ∣ C.gcd:=by rw [Multiset.dvd_gcd];intro y hy;rw [hall_v y hy]
   rw [hC.2.2.2] at hvdvd
   exact absurd (Nat.le_of_dvd (by omega) hvdvd) (by omega)
 have hv_ne_w1 : v≠ w+1:=by
   intro hvw1
   have hw_big : s+4≤ w:=by omega
   have h1 : C.card * (s+4)+1≤ d:=by
     have hcr:=_h (s:=Cr) (m:=s+4) (fun y hy => by have:=hc0_min y hy;omega)
     have hcr_m : C.card * (s+4)=Cr.card * (s+4)+(s+4):=by
       rw [show C.card=Cr.card+1 by omega,Nat.add_mul,one_mul]
     omega
   have h2 : (B.card - 2) * (s+2)+2≤ d:=le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 2) hB_lb
   have h3 : (C.card : ℤ) * ((s : ℤ)+4)+1≤ (B.card : ℤ)+(C.card : ℤ)+(s : ℤ):=by
     have h1z : (C.card : ℤ) * ((s : ℤ)+4)+1≤ (d : ℤ):=by exact_mod_cast h1
     have hbc_z : (B.card : ℤ)+(C.card : ℤ)+(s : ℤ)=(d : ℤ):=by omega
     linarith only [h1z,hbc_z]
   have h4 : ((B.card - 2 : ℕ) : ℤ) * ((s : ℤ)+2)+2≤ (B.card : ℤ)+(C.card : ℤ)+(s : ℤ):=by
     have h2z : ((B.card - 2 : ℕ) : ℤ) * ((s : ℤ)+2)+2≤ (d : ℤ):=by exact_mod_cast h2
     have hbc_z : (B.card : ℤ)+(C.card : ℤ)+(s : ℤ)=(d : ℤ):=by omega
     linarith only [h2z,hbc_z]
   have hsub : ((B.card - 2 : ℕ) : ℤ)=(B.card : ℤ) - 2:=by omega
   have hB4z : (4 : ℤ)≤ B.card:=by omega
   have hC4z : (4 : ℤ)≤ C.card:=by omega
   have hs2z : (2 : ℤ)≤ s:=by omega
   rw [hsub] at h4;nlinarith only [h3,h4,hB4z,hC4z,hs2z]
 have hv_eq : v=w+2:=by omega
 have hb0_eq : b0=w:=by omega
 have hc0_lt_v : c0 < v:=by
   by_contra hge
   have hall_v : ∀ y ∈ C,y=v:=fun y hy => by
     rcases (show y=v∨y ∈ Cr by rw [hC_eq] at hy;exact mem_cons.mp hy) with rfl | hyr
     · rfl
     · have:=hc0_min y hyr;have:=hv_max y hy;omega
   have hvdvd : v ∣ C.gcd:=by rw [Multiset.dvd_gcd];intro y hy;rw [hall_v y hy]
   rw [hC.2.2.2] at hvdvd
   exact absurd (Nat.le_of_dvd (by omega) hvdvd) (by omega)

 have hBr_all_w : ∀ x ∈ Br,x=w:=fun x hx => by
   have:=hb0_min x hx;have:=(hBr_bd x hx).2;omega
 have hBr_rep : Br=Multiset.replicate (B.card - 3) w:=by
   rw [show B.card - 3=Br.card by omega];exact eq_replicate_card.mpr hBr_all_w
 set a:=B.card - 2
 have hB_wa : B=1::ₘ1::ₘMultiset.replicate a w:=by
   rw [hB_eq,hBr_rep,show a=(B.card - 3)+1 by omega,replicate_succ]
   simp only [← singleton_add];abel
 have hd_aw : d=a * w+2:=by
   have:=congrArg Multiset.sum hB_wa;rw [hB.2.1] at this;simp at this;omega
 have ha_ge_C : C.card≤ a:=by
   have hcr:=_h (s:=Cr) (m:=w) (fun y hy => by have:=hc0_min y hy;omega)
   have h1 : C.card * w+2≤ d:=by
     have : C.card * w=Cr.card * w+w:=by rw [show C.card=Cr.card+1 by omega,Nat.add_mul,one_mul]
     omega
   have hw_pos : 1≤ w:=by omega
   nlinarith only [h1,hd_aw,hw_pos]
 have ha4 : 4≤ a:=le_trans hC4 ha_ge_C;set δ := c0 - w
 have hδ_le : δ ≤ 1:=by omega
 have hc0_val : c0=w + δ := by omega

 rcases _cj w hw3 δ hδ_le with
   ⟨x0,y0,z0,u1,u2,hxyz0,htr0,hfx0,hfy0,hfz0,hzu1,hzu2,hz12,hxu1,hxu2,hxd⟩
 rcases _aJ hxyz0 htr0 u1 with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,_,_,_,hz1_sc,hy1_pres⟩;let x1:=_m x0 * swap (y0 u1).succ 0;let y1:=_m y0;let z1:=swap u1.succ 0 * _m z0
 have hfx1' : fullCycleType x1=3::ₘ2::ₘMultiset.replicate (2 * w - 4) 1:=by
   rw [hxu1,hfx0] at hfx1
   have hc : fullCycleType x1+{2}=(3::ₘ2::ₘMultiset.replicate (2 * w - 4) 1)+{2}:=by
     rw [hfx1];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfy1' : fullCycleType y1=1::ₘw::ₘ{w}:=by
   rw [hfy1,hfy0];simp only [← singleton_add];abel
 have hfz1' : fullCycleType z1=(w - δ + 1)::ₘ{w + δ}:=by
   rw [hzu1,hfz0] at hfz1
   have hc : fullCycleType z1+{w - δ}=((w - δ + 1)::ₘ{w + δ})+{w - δ}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hzu2' : oL z1 u2.succ=w - δ + 1:=by
   rw [(hz1_sc u2 hz12).1,hzu2]
 have hxu2' : oL x1 (y1 u2.succ)=2:=by
   have hy2 : y1 u2.succ=(y0 u2).succ:=_F y0 u2;rw [hy2]
   have hns1 : ¬ (_m x0).SameCycle (y0 u1).succ (y0 u2).succ :=
     fun h => hxd ((_E x0 _ _).mp h)
   have hns2 : ¬ (_m x0).SameCycle 0 (y0 u2).succ :=
     fun h => _s x0 (y0 u2) h.symm
   rw [_a2 (_m x0) hns1 hns2,_A,hxu2]
 set dq:=d - (2 * w+1)
 have h4w_le_d : 4 * w+2≤ d:=by nlinarith only [hd_aw,ha4]
 have h4w : 4 * (w - 2)≤ s:=by
   have h1 : a * (w - 1)=C.card+s:=by
     have hmul : a * (w - 1)+a=a * w:=by
       calc a * (w - 1)+a=a * ((w - 1)+1):=by ring
         _=a * w:=by rw [Nat.sub_add_cancel (by omega)]
     omega
   have h2 : a * (w - 2)+a=a * (w - 1):=by
     calc a * (w - 2)+a=a * ((w - 2)+1):=by ring
       _=a * (w - 1):=by congr 1;omega
   have h3 : 4 * (w - 2)≤ a * (w - 2):=Nat.mul_le_mul_right (w - 2) ha4;omega
 have hq_le_dq : q - 2≤ dq:=by simp only [dq];omega
 set Bq:=1::ₘMultiset.replicate (a - 2) w;set Cq:=(1 + δ)::ₘCr.erase c0
 have hTq : _p dq Bq Cq:=by
   apply _z (q - 1)
   · have:=Multiset.card_erase_add_one hc0_mem;simp [Bq,Cq];omega
   · exact cons_ne_zero
   · exact cons_ne_zero
   · intro x hx;rcases mem_cons.mp hx with rfl | h
     · omega
     · rw [Multiset.mem_replicate] at h;omega
   · intro y hy;rcases mem_cons.mp hy with rfl | h
     · omega
     · have:=(hCr_bd y (Multiset.mem_of_mem_erase h)).1;omega
   · simp [Bq,dq];rw [hd_aw]
     have hmul : (a - 2) * w+2 * w=a * w:=by
       calc (a - 2) * w+2 * w=((a - 2)+2) * w:=by ring
         _=a * w:=by rw [Nat.sub_add_cancel (by omega)]
     omega
   · have hse:=sum_erase hc0_mem;simp [Cq,dq];omega
   · have hg : (Bq+Cq).gcd=1:=_k (by simp [Bq])
     rw [hg,one_mul]
     have hcard_q : Bq.card+Cq.card - 1=q - 2:=by
       have:=Multiset.card_erase_add_one hc0_mem;simp [Bq,Cq];omega
     rw [hcard_q];exact hq_le_dq
 rcases _X (f₁ := 3) (f₂ := 2) (s₁ := 2 * w - 4) (v₀ := w - δ + 1)
     (v_t:=1 + δ) (C₁_rem:={w + δ}) (C_t:=Cr.erase c0)
     x1 y1 z1 u2.succ hxyz1 htr1 hfx1' hfy1' hfz1' hzu2' hxu2' hTq with
   ⟨x2,y2,z2,hfx2,hfy2,hfz2,hxyz2,htr2,_⟩
 have hcard_qt : Bq.card+(Cr.erase c0).card=q - 2:=by
   have:=Multiset.card_erase_add_one hc0_mem;simp [Bq];omega
 apply _L (by omega : 2 * w+1+dq=d)
 refine ⟨x2,y2,z2,?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2,hcard_qt,show 2+(q - 2)=q by omega,
     show 2 * w - 4+(dq - (q - 2))=s by omega]
 · rw [hfy2,hB_wa]
   have hrep : (w::ₘ{w})+Multiset.replicate (a - 2) w=Multiset.replicate a w:=by
     rw [show w::ₘ{w}=Multiset.replicate 2 w from rfl,← replicate_add]
     congr 1;omega
   calc (1::ₘw::ₘ{w})+Bq
       = 1::ₘ1::ₘ((w::ₘ{w})+Multiset.replicate (a - 2) w):=by
           simp only [Bq,← singleton_add];abel
     _=1::ₘ1::ₘMultiset.replicate a w:=by rw [hrep]
 · rw [hfz2,show w - δ + 1+(1 + δ)=v by omega,← hc0_val,hC_eq]
   rw [singleton_add,cons_erase hc0_mem]

private lemma _b8 (L : List ℕ) (k : ℕ) (hk : k≤ L.length) :
   ((L.take k : List ℕ) : Multiset ℕ)+((L.drop k : List ℕ) : Multiset ℕ)=(L : Multiset ℕ) ∧
   ((L.take k : List ℕ) : Multiset ℕ).card=k ∧
   ((L.take k : List ℕ) : Multiset ℕ).sum=_a L k:=by
 refine ⟨by rw [Multiset.coe_add,List.take_append_drop],?_,?_⟩
 · simp [length_take,Nat.min_eq_left hk]
 · simp [_a]

private lemma _bg {d₁ w₀ v₀ : ℕ} {B₁ C₁ : Multiset ℕ}
   (ht : _i d₁ (w₀ ::ₘ B₁) (v₀ ::ₘ C₁) w₀ v₀) :
   ∃ (x y z : Perm (Fin (d₁ + 1))) (u₀ : Fin (d₁ + 1)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(B₁.card+C₁.card+1)::ₘ1::ₘMultiset.replicate (d₁ - (B₁.card+C₁.card+1)) 1 ∧
     fullCycleType y=(w₀ + 1)::ₘB₁ ∧
     fullCycleType z=(v₀ + 1)::ₘC₁ ∧
     oL z u₀ = v₀ + 1∧oL x (y u₀)=1:=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hcard : (w₀ ::ₘ B₁).card+(v₀ ::ₘ C₁).card - 1=B₁.card+C₁.card+1:=by simp;omega
 rw [hcard] at hfx;rcases _bu hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,_,_,hz_same⟩;let t:=swap u.succ (0 : Fin (d₁ + 1));let x':=t * _m x * t;let y':=t * _m y;let z':=_m z * t
 have hfx_eq : fullCycleType x' =
     (B₁.card+C₁.card+1)::ₘ1::ₘMultiset.replicate (d₁ - (B₁.card+C₁.card+1)) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx';rw [hfx',hfx,cons_add,add_comm (Multiset.replicate _ 1) {1},singleton_add]
 have hfy_eq : fullCycleType y'=(w₀ + 1)::ₘB₁ := by
   change fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} at hfy';rw [hfy,hyu] at hfy'
   have h2 : fullCycleType y'+{w₀}=((w₀ + 1)::ₘB₁)+{w₀}:=by
     rw [hfy'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz_eq : fullCycleType z'=(v₀ + 1)::ₘC₁ := by
   change fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} at hfz';rw [hfz,hzu] at hfz'
   have h2 : fullCycleType z'+{v₀}=((v₀ + 1)::ₘC₁)+{v₀}:=by
     rw [hfz'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hz0 : oL z' 0=v₀ + 1:=by
   have hsc : z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_T]⟩
   rw [← _g hsc,(hz_same u (SameCycle.refl _ _)).1,hzu]
 have hx0 : oL x' (y' 0)=1:=by
   have hy0 : y' 0=u.succ:=by simp [y',t,_T]
   rw [hy0]
   exact (_G x' u.succ).mpr (by simp [x',t,_T])
 exact ⟨x',y',z',0,hxyz',htr',hfx_eq,hfy_eq,hfz_eq,hz0,hx0⟩

private lemma _bG {dR dL : ℕ} {BR CR BL CL : Multiset ℕ}
   (htR : _p dR BR (1::ₘCR))
   (htL : _p dL (1::ₘBL) CL) :
   ∃ (x y z : Perm (Fin (2+dR+dL))) (u₀ : Fin (2+dR+dL)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=(1+(BR.card+CR.card)+(BL.card+CL.card))::ₘ1 ::ₘ
       Multiset.replicate ((dR - (BR.card+CR.card))+(dL - (BL.card+CL.card))) 1 ∧
     fullCycleType y=3::ₘ(BR+BL) ∧
     fullCycleType z=3::ₘ(CR+CL) ∧
     oL z u₀ = 3∧oL x (y u₀)=1:=by
 rcases htR with ⟨xR,yR,zR,gR,hxyzR,htrR,hgoLR,hfxR,hfyR,hfzR,_,hzfR⟩;rcases htL with ⟨xL,yL,zL,gL,hxyzL,htrL,hgoLL,hfxL,hfyL,hfzL,hyfL,_⟩
 have h1R : 1 ∈ fullCycleType zR:=by rw [hfzR];exact Multiset.mem_cons_self _ _
 rcases _j h1R with ⟨uR0,huR0⟩;rcases hzfR uR0 with ⟨uR,hscR,hxfR⟩
 have hzuR : oL zR uR=1:=by rw [← _g hscR,huR0]
 have hzR_fix : zR uR=uR:=(_G zR uR).mp hzuR;have hzR_inv_fix : zR⁻¹ uR=uR:=(Perm.inv_eq_iff_eq.mpr hzR_fix.symm)
 have hfR_card : BR.card+(1::ₘCR).card - 1=BR.card+CR.card:=by simp
 rw [hfR_card] at hfxR hgoLR
 have hxuR : oL xR uR=BR.card+CR.card:=by
   have hxyR : xR (yR uR)=uR:=by
     have h1:=congrArg (fun p : Perm (Fin dR) => p uR) hxyzR;simp only [Perm.mul_apply,Perm.one_apply,hzR_fix] at h1;exact h1
   have hscx : xR.SameCycle (yR uR) uR:=⟨1,by simpa using hxyR⟩
   rw [← _g hscx,← _g hxfR,hgoLR]
 have h1L : 1 ∈ fullCycleType yL:=by rw [hfyL];exact Multiset.mem_cons_self _ _
 rcases _j h1L with ⟨uL0,huL0⟩;rcases hyfL uL0 with ⟨uL,hscL,hxfL⟩
 have hyuL : oL yL uL=1:=by rw [← _g hscL,huL0]
 have hfL_card : (1::ₘBL).card+CL.card - 1=BL.card+CL.card:=by simp
 rw [hfL_card] at hfxL hgoLL
 have hxuL : oL xL (yL uL)=BL.card+CL.card:=by rw [← _g hxfL,hgoLL]

 let e0 : Fin 2:=(0 : Fin 2);let e1 : Fin 2:=(1 : Fin 2);let x0 : Perm (Fin 2):=1;let y0 : Perm (Fin 2):=swap (0 : Fin 2) 1;let z0 : Perm (Fin 2):=swap (0 : Fin 2) 1
 have hxyz0' : x0⁻¹ * z0⁻¹ * y0⁻¹ = 1:=by
   show (1 : Perm (Fin 2))⁻¹ * (swap (0 : Fin 2) 1)⁻¹ * (swap (0 : Fin 2) 1)⁻¹ = 1
   simp
 have htr0' : Transitive x0⁻¹ z0⁻¹ y0⁻¹ := by
   rw [_o hxyz0'];intro a b
   fin_cases a <;> fin_cases b
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨z0⁻¹,subset_closure (by simp),by simp [z0]⟩
   · exact ⟨z0⁻¹,subset_closure (by simp),by simp [z0]⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
 have hxyzR' : xR⁻¹ * zR⁻¹ * yR⁻¹ = 1:=by
   have h1 : yR * zR=xR⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyzR)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htrR' : Transitive xR⁻¹ zR⁻¹ yR⁻¹ := by
   rw [_o hxyzR'];rw [_o hxyzR] at htrR
   have hle : Subgroup.closure ({yR,zR} : Set (Perm (Fin dR))) ≤
       Subgroup.closure ({zR⁻¹,yR⁻¹} : Set (Perm (Fin dR))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv yR];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv zR]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htrR a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hfx0 : fullCycleType x0={1,1}:=by
   show fullCycleType (1 : Perm (Fin 2))={1,1};decide
 have hfy0 : fullCycleType y0={2}:=by
   show fullCycleType (swap (0 : Fin 2) 1)={2};decide
 have hfz0 : fullCycleType z0={2}:=by
   show fullCycleType (swap (0 : Fin 2) 1)={2};decide
 have hoL_z0 : oL z0 e0=2:=by
   show oL (swap (0 : Fin 2) 1) (0 : Fin 2)=2;decide
 have hoL_x0 : oL x0 e1=1:=by
   show oL (1 : Perm (Fin 2)) (1 : Fin 2)=1;decide
 have hz0e0 : z0⁻¹ e0=e1:=by
   show (swap (0 : Fin 2) 1)⁻¹ (0 : Fin 2)=1;simp
 have he01 : e0≠ e1:=by decide

 let i1 : Fin (2+dR):=finSumFinEquiv (Sum.inl e0);let i2 : Fin (2+dR):=finSumFinEquiv (Sum.inr uR);let j1 : Fin (2+dR):=finSumFinEquiv (Sum.inl (z0⁻¹ e0));let j2 : Fin (2+dR):=finSumFinEquiv (Sum.inr (zR⁻¹ uR))
 have hj1_eq : j1=finSumFinEquiv (Sum.inl e1):=by simp [j1,hz0e0]
 have hj2_eq : j2=finSumFinEquiv (Sum.inr uR):=by simp [j2,hzR_inv_fix]
 let X1':=_d x0⁻¹ xR⁻¹ * swap j1 j2;let Z1':=_d z0⁻¹ zR⁻¹ * swap i1 i2;let Y1':=_d y0⁻¹ yR⁻¹;have h1' : X1' * Z1' * Y1'=1:=_aj hxyz0' hxyzR' e0 uR;have htr1' : Transitive X1' Z1' Y1':=_a8 hxyz0' hxyzR' htr0' htrR' e0 uR;let x1:=X1'⁻¹;let y1:=Y1'⁻¹;let z1:=Z1'⁻¹
 have hxyz1 : x1 * y1 * z1=1:=by
   have h1 : Z1' * Y1'=X1'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h1')
   have h2 : Y1'⁻¹ * Z1'⁻¹ = X1':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr1 : Transitive x1 y1 z1:=by
   rw [_o hxyz1];rw [_o h1'] at htr1'
   have hle : Subgroup.closure ({Z1',Y1'} : Set (Perm (Fin (2+dR)))) ≤
       Subgroup.closure ({y1,z1} : Set (Perm (Fin (2+dR)))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with rfl | hq'
     · rw [← inv_inv Z1'];exact Subgroup.inv_mem _ (subset_closure (by simp [z1]))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv Y1']
       exact Subgroup.inv_mem _ (subset_closure (by simp [y1]))
   intro a b;rcases htr1' a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hnot_x1 : ¬ (_d x0⁻¹ xR⁻¹).SameCycle j1 j2 :=
   _l x0⁻¹ xR⁻¹ (z0⁻¹ e0) (zR⁻¹ uR)
 have hnot_z1 : ¬ (_d z0⁻¹ zR⁻¹).SameCycle i1 i2 :=
   _l z0⁻¹ zR⁻¹ e0 uR
 have hfx1 : fullCycleType x1 =
     1::ₘ(1+(BR.card+CR.card))::ₘMultiset.replicate (dR - (BR.card+CR.card)) 1:=by
   have h:=_w (_d x0⁻¹ xR⁻¹) hnot_x1
   rw [_q,_D,_O,_n,_n,
     _an,_an,hfx0,hfxR] at h
   rw [hz0e0,hzR_inv_fix,hoL_x0,hxuR] at h;have hx1_inv : fullCycleType x1=fullCycleType X1':=_n X1';rw [← hx1_inv] at h
   have h2 : fullCycleType x1+({1}+{BR.card+CR.card}) =
       (1::ₘ(1+(BR.card+CR.card))::ₘMultiset.replicate (dR - (BR.card+CR.card)) 1) +
       ({1}+{BR.card+CR.card}):=by
     calc fullCycleType x1+({1}+{BR.card+CR.card})
         = fullCycleType x1+{1,BR.card+CR.card}:=rfl
       _=(1::ₘ({1} : Multiset ℕ))+((BR.card+CR.card)::ₘMultiset.replicate (dR - (BR.card+CR.card)) 1) +
           {1+(BR.card+CR.card)}:=h
       _=(1::ₘ(1+(BR.card+CR.card))::ₘMultiset.replicate (dR - (BR.card+CR.card)) 1) +
           ({1}+{BR.card+CR.card}):=by simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1 : fullCycleType y1=2::ₘBR:=by
   rw [show y1=_d y0 yR by simp [y1,Y1',_aq],_q,hfy0,hfyR,
     singleton_add]
 have hfz1 : fullCycleType z1=3::ₘCR:=by
   have h:=_w (_d z0⁻¹ zR⁻¹) hnot_z1
   rw [_q,_D,_O,_n,_n,
     _an,_an,hfz0,hfzR,hoL_z0,hzuR] at h
   rw [← _n Z1'] at h
   have h2 : fullCycleType z1+({2}+{1})=(3::ₘCR)+({2}+{1}):=by
     calc fullCycleType z1+({2}+{1})
         = fullCycleType z1+{2,1}:=rfl
       _={2}+(1::ₘCR)+{2+1}:=h
       _=(3::ₘCR)+({2}+{1}):=by simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hy1_eq : y1=_d y0 yR:=by simp [y1,Y1',_aq]
 have hy1_i1 : y1 i1=j1:=by
   rw [hy1_eq,hj1_eq];simp only [i1,_R,y0,e0,e1,swap_apply_left]
 have hy1_j1 : y1 j1=i1:=by
   rw [hy1_eq,hj1_eq];simp only [i1,_R,y0,e0,e1,swap_apply_right]
 have hoL_y1_i1 : oL y1 i1=2:=by
   rw [hy1_eq];exact (_D y0 yR e0).trans hoL_z0
 have hoL_x1_j1 : oL x1 j1=1+(BR.card+CR.card):=by
   rw [show oL x1 j1=oL X1' j1 from _an X1' j1];rw [_a7 (_d x0⁻¹ xR⁻¹) hnot_x1,_D,_O,_an,_an];rw [hz0e0,hzR_inv_fix,hoL_x0,hxuR]
 have hx1_i1 : x1 i1=i1:=by
   have hne1 : i1≠ j1:=by rw [hj1_eq];intro h;exact he01 (Sum.inl.inj (finSumFinEquiv.injective h))
   have hne2 : i1≠ j2:=by rw [hj2_eq];intro h;exact Sum.inl_ne_inr (finSumFinEquiv.injective h)
   have hX1i : X1' i1=i1:=by
     simp only [X1',Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,i1,_R];simp [x0]
   exact Perm.inv_eq_iff_eq.mpr hX1i.symm
 have hoL_z1_j1 : oL z1 j1=3:=by
   have hz1_i1 : oL z1 i1=3:=by
     rw [show oL z1 i1=oL Z1' i1 from _an Z1' i1]
     rw [_a7 (_d z0⁻¹ zR⁻¹) hnot_z1,_D,_O,
       _an,_an,hoL_z0,hzuR]
   have hZ1_i1 : Z1' i1=i2:=by
     simp only [Z1',Perm.mul_apply,swap_apply_left,i2,_a9,hzR_inv_fix]
   have hZ1_i2 : Z1' i2=j1:=by
     simp only [Z1',Perm.mul_apply,swap_apply_right,i1,_R,j1]
   have hsc : Z1'.SameCycle i1 j1:=⟨2,by
     rw [show (2 : ℤ)=1+1 by norm_num,zpow_add,zpow_one,Perm.mul_apply,hZ1_i1,hZ1_i2]⟩
   rw [show oL z1 j1=oL Z1' j1 from _an Z1' j1,← _g hsc,← _an,hz1_i1]

 let a1 : Fin (2+dR+dL):=finSumFinEquiv (Sum.inl i1);let a2 : Fin (2+dR+dL):=finSumFinEquiv (Sum.inr uL);let b1 : Fin (2+dR+dL):=finSumFinEquiv (Sum.inl (y1 i1));let b2 : Fin (2+dR+dL):=finSumFinEquiv (Sum.inr (yL uL));let x2:=_d x1 xL * swap b1 b2;let y2:=_d y1 yL * swap a1 a2;let z2:=_d z1 zL;have hxyz2 : x2 * y2 * z2=1:=_aj hxyz1 hxyzL i1 uL;have htr2 : Transitive x2 y2 z2:=_a8 hxyz1 hxyzL htr1 htrL i1 uL
 have hnot_x2 : ¬ (_d x1 xL).SameCycle b1 b2 :=
   _l x1 xL (y1 i1) (yL uL)
 have hnot_y2 : ¬ (_d y1 yL).SameCycle a1 a2 :=
   _l y1 yL i1 uL
 have hfx2 : fullCycleType x2 =
     (1+(BR.card+CR.card)+(BL.card+CL.card))::ₘ1 ::ₘ
       Multiset.replicate ((dR - (BR.card+CR.card))+(dL - (BL.card+CL.card))) 1:=by
   have h:=_w (_d x1 xL) hnot_x2;rw [_q,_D,_O,hfx1,hfxL,hy1_i1,hoL_x1_j1,hxuL] at h
   have h2 : fullCycleType x2+({1+(BR.card+CR.card)}+{BL.card+CL.card}) =
       ((1+(BR.card+CR.card)+(BL.card+CL.card))::ₘ1 ::ₘ
         Multiset.replicate ((dR - (BR.card+CR.card))+(dL - (BL.card+CL.card))) 1) +
       ({1+(BR.card+CR.card)}+{BL.card+CL.card}):=by
     calc fullCycleType x2+({1+(BR.card+CR.card)}+{BL.card+CL.card})
         = fullCycleType x2+{1+(BR.card+CR.card),BL.card+CL.card}:=rfl
       _=(1::ₘ(1+(BR.card+CR.card))::ₘMultiset.replicate (dR - (BR.card+CR.card)) 1) +
           ((BL.card+CL.card)::ₘMultiset.replicate (dL - (BL.card+CL.card)) 1) +
           {1+(BR.card+CR.card)+(BL.card+CL.card)}:=h
       _=((1+(BR.card+CR.card)+(BL.card+CL.card))::ₘ1 ::ₘ
             Multiset.replicate ((dR - (BR.card+CR.card))+(dL - (BL.card+CL.card))) 1) +
           ({1+(BR.card+CR.card)}+{BL.card+CL.card}):=by
           rw [replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy2 : fullCycleType y2=3::ₘ(BR+BL):=by
   have h:=_w (_d y1 yL) hnot_y2;rw [_q,_D,_O,hfy1,hfyL,hoL_y1_i1,hyuL] at h
   have h2 : fullCycleType y2+({2}+{1})=(3::ₘ(BR+BL))+({2}+{1}):=by
     calc fullCycleType y2+({2}+{1})
         = fullCycleType y2+{2,1}:=rfl
       _=(2::ₘBR)+(1::ₘBL)+{2+1}:=h
       _=(3::ₘ(BR+BL))+({2}+{1}):=by simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz2 : fullCycleType z2=3::ₘ(CR+CL):=by
   rw [show z2=_d z1 zL from rfl,_q,hfz1,hfzL];simp only [← singleton_add];abel
 let u_dig : Fin (2+dR+dL):=finSumFinEquiv (Sum.inl j1)
 have hne_j1_i1 : j1≠ i1:=by
   rw [hj1_eq];intro h;exact he01 (Sum.inl.inj (finSumFinEquiv.injective h)).symm
 have hy2_udig : y2 u_dig=a1:=by
   have hne1 : u_dig≠ a1:=fun h => hne_j1_i1 (Sum.inl.inj (finSumFinEquiv.injective h));have hne2 : u_dig≠ a2:=fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);simp only [y2,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,u_dig,_R,hy1_j1,a1]
 have hx2_a1 : x2 a1=a1:=by
   have hne1 : a1≠ b1:=by
     rw [show b1=finSumFinEquiv (Sum.inl j1) by simp [b1,hy1_i1]]
     intro h;exact hne_j1_i1 (Sum.inl.inj (finSumFinEquiv.injective h)).symm
   have hne2 : a1≠ b2:=fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);simp only [x2,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,a1,_R,hx1_i1]
 have hoL_z2_udig : oL z2 u_dig=3:=by
   rw [show z2=_d z1 zL from rfl,show u_dig=finSumFinEquiv (Sum.inl j1) from rfl,
     _D,hoL_z1_j1]
 have hoL_x2_udig : oL x2 (y2 u_dig)=1:=by
   rw [hy2_udig];exact (_G x2 a1).mpr hx2_a1
 exact ⟨x2,y2,z2,u_dig,hxyz2,htr2,hfx2,hfy2,hfz2,hoL_z2_udig,hoL_x2_udig⟩

private lemma _bY {d p q s w v k j : ℕ}
   {a b c B₁ B₂ C₁ C₂ : Multiset ℕ} {Lb Lc : List ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hc_gcd : c.gcd=1)
   (hp4 : 4≤ p) (_hpq : p≤ q) (hd : p+q+s=d)
   (hw4 : 4≤ w) (hv3 : 3≤ v)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(Lb : Multiset ℕ))
   (hc_eq : c=v::ₘ(Lc : Multiset ℕ))
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLc_lo : ∀ y ∈ Lc,2≤ y) (hLc_hi : ∀ y ∈ Lc,y≤ v)
   (hLb_all_w : ∀ x ∈ Lb,x=w)
   (hLc_range : ∀ y ∈ Lc,v - 2≤ y∧y≤ v)
   (hj_def : j=q - 2 - k) (hj1 : 1≤ j) (hjC : j≤ Lc.length)
   (hB_sp : B₁ + B₂ = (Lb : Multiset ℕ)) (hC_sp : C₁ + C₂ = (Lc : Multiset ℕ))
   (hB1_card : B₁.card=k+1) (hB1_sum : B₁.sum=_a Lb (k+1))
   (hC1_card : C₁.card=j) (hC1_sum : C₁.sum=_a Lc j)
   (hB2_card : B₁.card+B₂.card=Lb.length) (hC2_card : C₁.card+C₂.card=Lc.length)
   (hB1_rep : B₁ = Multiset.replicate (k+1) w)
   (hminB_eq : _a Lb (k+1)=(k+1) * w)
   (hdelta0 : _a Lc j=_a Lb (k+1))
   (hU1 : _a Lb (k+1)+2≤ q+s)
   (hbump : ∀ x ∈ C₁,x+1 ∉ C₂)
   (hC1_sub : ∀ y ∈ C₁,y ∈ Lc) (hC2_sub : ∀ y ∈ C₂,y ∈ Lc) (hB2_sub : ∀ x ∈ B₂,x ∈ Lb)
   (hLc0_C1 : Lc[0]'(by clear * - hj1 hjC;omega) ∈ C₁)
   (hLc0_range : v - Lc[0]'(by clear * - hj1 hjC;omega)≤ 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hkw : w+k * w=(k+1) * w:=by ring
 have hBs : B₁.sum+B₂.sum=Lb.sum:=by
   have:=congrArg Multiset.sum hB_sp;rw [sum_add,sum_coe] at this;exact this
 have hCs : C₁.sum+C₂.sum=Lc.sum:=by
   have:=congrArg Multiset.sum hC_sp;rw [sum_add,sum_coe] at this;exact this
 have hB1s : B₁.sum=(k+1) * w:=by rw [hB1_sum,hminB_eq]
 have hC1s : C₁.sum=(k+1) * w:=by rw [hC1_sum,hdelta0,hminB_eq]
 have hB2C2_card : B₂.card+C₂.card+3=p:=by
   clear * - hBC hB1_card hC1_card hB2_card hC2_card hj_def hj1 hp4;omega
 have hd1_le : (k+1) * w+p+2≤ d:=by clear * - hd hU1 hminB_eq;omega
 have hdig_and_ge : (3≤ w - 2∨(∃ y ∈ C₁,3≤ y))∧q+1≤ (k+1) * w:=by
   by_cases hw5 : 5≤ w
   · refine ⟨Or.inl (by clear * - hw5;omega),?_⟩
     have hC1_ge : 2 * j≤ C₁.sum:=by
       have h:=_h (s:=C₁) (m:=2) (fun y hy => hLc_lo y (hC1_sub y hy));rw [hC1_card] at h;omega
     have h5k : 5 * (k+1)≤ (k+1) * w:=by nlinarith only [hw5]
     clear * - hC1s hC1_ge h5k hj_def hj1;omega
   · have hw_eq4 : w=4:=by clear * - hw4 hw5;omega
     have hC1_has3 : ∃ y ∈ C₁,3≤ y:=by
       by_contra hall;push Not at hall
       have hall2 : ∀ y ∈ C₁,y=2:=fun y hy => by
         have h1:=hLc_lo y (hC1_sub y hy);have h2:=hall y hy;clear * - h1 h2;omega
       have hLc0_2 : Lc[0]'(by clear * - hj1 hjC;omega)=2:=hall2 _ hLc0_C1
       have hv_le4 : v≤ 4:=by clear * - hLc0_range hLc0_2;omega
       have h3nC2 : 3 ∉ C₂ := fun h3 => hbump 2 (hLc0_2 ▸ hLc0_C1) h3
       by_cases hv3_eq : v=3
       · have hC2_all2 : ∀ y ∈ C₂,y=2:=fun y hy => by
           have h1:=hLc_lo y (hC2_sub y hy);have h2:=hLc_hi y (hC2_sub y hy);have hne3 : y≠ 3:=fun h => h3nC2 (h ▸ hy);clear * - h1 h2 hne3 hv3_eq;omega
         have hLc_all2 : ∀ y ∈ Lc,y=2:=fun y hy => by
           have hm : y ∈ C₁ + C₂ := by rw [hC_sp];exact mem_coe.mpr hy
           rcases mem_add.mp hm with h | h;exact hall2 y h;exact hC2_all2 y h
         have hLc_s : Lc.sum=2 * Lc.length:=by
           have hrep : (Lc : Multiset ℕ)=Multiset.replicate Lc.length 2:=by
             rw [← coe_card];exact eq_replicate_card.mpr (fun y hy => hLc_all2 y (mem_coe.mp hy))
           have:=congrArg Multiset.sum hrep;simp at this;omega
         have hLb_s : Lb.sum=4 * Lb.length:=by
           have hrep : (Lb : Multiset ℕ)=Multiset.replicate Lb.length 4:=by
             rw [← coe_card];exact eq_replicate_card.mpr (fun x hx => by rw [hLb_all_w x (mem_coe.mp hx),hw_eq4])
           have:=congrArg Multiset.sum hrep;simp at this;omega
         clear * - hLc_s hLb_s hSB hSC hw_eq4 hv3_eq;omega
       · have hv_eq4 : v=4:=by clear * - hv3 hv_le4 hv3_eq;omega
         have h2dvd : 2 ∣ c.gcd:=by
           rw [Multiset.dvd_gcd];intro y hy;rw [hc_eq,← hC_sp] at hy;rcases mem_cons.mp hy with rfl | hy12
           · rw [hv_eq4];decide
           · rcases mem_add.mp hy12 with h1 | h2
             · rw [hall2 y h1]
             · have h1:=hLc_lo y (hC2_sub y h2);have h2':=hLc_hi y (hC2_sub y h2);have hne3 : y≠ 3:=fun h => h3nC2 (h ▸ h2)
               by_cases hy2 : y=2
               · rw [hy2]
               · have hy4 : y=4:=by clear * - h1 h2' hne3 hv_eq4 hy2;omega
                 rw [hy4];decide
         rw [hc_gcd] at h2dvd
         exact absurd (Nat.le_of_dvd (by omega) h2dvd) (by omega)
     refine ⟨Or.inr hC1_has3,?_⟩;rcases hC1_has3 with ⟨y3,hy3_mem,hy3_3⟩
     have hC1_ge : 2 * j+1≤ C₁.sum:=by
       have her:=_h (s:=C₁.erase y3) (m:=2)
         (fun y hy => hLc_lo y (hC1_sub y (Multiset.mem_of_mem_erase hy)))
       have hc:=Multiset.card_erase_add_one hy3_mem;have hs:=sum_erase hy3_mem;clear * - her hc hs hC1_card hy3_3;omega
     rw [hw_eq4] at hC1s ⊢;clear * - hC1s hC1_ge hj_def hj1;omega
 have hdig_cond : 3≤ w - 2∨(∃ y ∈ C₁,3≤ y):=hdig_and_ge.1;have hd1_ge : q+1≤ (k+1) * w:=hdig_and_ge.2
 by_cases hg2 : ((2::ₘw::ₘB₂)+(v::ₘC₂)).gcd=1
 · have hy0_ex : ∃ y0 ∈ C₁,3≤ (w - 3)+(y0 - 1):=by
     rcases hdig_cond with hw5 | ⟨y0,hy0m,hy03⟩
     · refine ⟨Lc[0]'(by clear * - hj1 hjC;omega),hLc0_C1,?_⟩
       have h2:=hLc_lo (Lc[0]'(by clear * - hj1 hjC;omega)) (getElem_mem _)
       clear * - hw5 h2;omega
     · exact ⟨y0,hy0m,by clear * - hw4 hy03;omega⟩
   rcases hy0_ex with ⟨y0,hy0_C1,hy0_sum3⟩;have hy0_ge2 : 2≤ y0:=hLc_lo y0 (hC1_sub y0 hy0_C1)
   have hC1e_card : (C₁.erase y0).card+1=j:=by
     rw [Multiset.card_erase_add_one hy0_C1,hC1_card]
   have hC1e_sum : (C₁.erase y0).sum+y0=(k+1) * w:=by
     have:=sum_erase hy0_C1;clear * - this hC1s;omega
   have hE1 : _i ((k+1) * w - 1)
       ((w - 3)::ₘ(1::ₘ1::ₘMultiset.replicate k w)) ((y0 - 1)::ₘC₁.erase y0) (w - 3) (y0 - 1):=by
     apply _r
     · simp only [card_cons,card_replicate];clear * - hC1e_card hj_def hj1 hp4 _hpq;omega
     · clear * - hw4;omega
     · clear * - hy0_ge2;omega
     · exact hy0_sum3
     · intro x hx;rcases mem_cons.mp hx with rfl | h
       · omega
       · rcases mem_cons.mp h with rfl | h2
         · omega
         · rw [Multiset.mem_replicate] at h2;clear * - h2 hw4;omega
     · intro y hy;have:=hLc_lo y (hC1_sub y (Multiset.mem_of_mem_erase hy));clear * - this;omega
     · simp only [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul];clear * - hkw hw4;omega
     · clear * - hC1e_sum hy0_ge2;omega
     · simp only [card_cons,card_replicate];clear * - hC1e_card hj_def hj1 hd1_ge;omega
     · exact Or.inl (Multiset.mem_cons_self _ _)
   rcases _bg (_aA hE1) with
     ⟨x₁,y₁,z₁,u₀,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hzu₀,hxu₀⟩
   have hT2 : _p (d - (k+1) * w) (v::ₘC₂) (2::ₘw::ₘB₂):=by
     apply _z p
     · simp only [card_cons];clear * - hB2C2_card;omega
     · exact cons_ne_zero
     · exact cons_ne_zero
     · intro y hy;rcases mem_cons.mp hy with rfl | h
       · clear * - hv3;omega
       · have:=hLc_lo y (hC2_sub y h);clear * - this;omega
     · intro x hx;rcases mem_cons.mp hx with rfl | h
       · omega
       · rcases mem_cons.mp h with rfl | h2
         · clear * - hw4;omega
         · have:=hLb_lo x (hB2_sub x h2);clear * - this;omega
     · simp only [Multiset.sum_cons];clear * - hCs hC1s hSC hd hd1_le;omega
     · simp only [Multiset.sum_cons];clear * - hBs hB1s hSB hd hd1_le;omega
     · rw [add_comm,hg2,one_mul];simp only [card_cons];clear * - hB2C2_card hd1_le;omega
   have hcard_f1 : (C₁.erase y0).card+(1::ₘ1::ₘMultiset.replicate k w).card+1=q:=by
     simp only [card_cons,card_replicate];clear * - hC1e_card hj_def hj1;omega
   have hkw_pos : 1≤ (k+1) * w:=by nlinarith only [hw4]
   rw [hcard_f1] at hfx₁
   rcases _X x₁ y₁ z₁ u₀ hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hzu₀ hxu₀ hT2 with
     ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_⟩
   apply _am
   apply _L (by clear * - hd1_le hkw_pos;omega : ((k+1) * w - 1+1)+(d - (k+1) * w)=d)
   refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hfx,ha,cons_swap]
     have hcard_p : 1+((v::ₘC₂).card+(w::ₘB₂).card)=p:=by
       simp only [card_cons];clear * - hB2C2_card;omega
     rw [hcard_p]
     congr 2
     have hsub1 : ((k+1) * w - 1) - q+((d - (k+1) * w) - ((v::ₘC₂).card+(w::ₘB₂).card))=s:=by
       simp only [card_cons];clear * - hd hd1_ge hd1_le hB2C2_card hp4 hw4;omega
     rw [hsub1]
   · rw [hfy,hc_eq,← hC_sp,show y0 - 1+1=y0 by clear * - hy0_ge2;omega]
     have hce:=cons_erase hy0_C1
     calc (y0::ₘC₁.erase y0)+(v::ₘC₂)=v::ₘ((y0::ₘC₁.erase y0)+C₂):=by
           simp only [← singleton_add];abel
       _=v::ₘ(C₁ + C₂):=by rw [hce]
   · rw [hfz,hb_eq,← hB_sp,hB1_rep,show w - 3+1+2=w by clear * - hw4;omega,replicate_succ]
     simp only [← singleton_add];abel
 · have hgeq2 : ((2::ₘw::ₘB₂)+(v::ₘC₂)).gcd=2:=by
     have hdvd : ((2::ₘw::ₘB₂)+(v::ₘC₂)).gcd ∣ 2:=gcd_dvd (by simp)
     have hpos : 0 < ((2::ₘw::ₘB₂)+(v::ₘC₂)).gcd :=
       _ac (by simp) (fun x hx => by
         rcases mem_add.mp hx with h | h
         · rcases mem_cons.mp h with rfl | h';omega;rcases mem_cons.mp h' with rfl | h'';clear * - hw4;omega;exact hLb_lo x (hB2_sub x h'')
         · rcases mem_cons.mp h with rfl | h';clear * - hv3;omega
           have:=hLc_lo x (hC2_sub x h');clear * - this;omega)
     have hle2:=Nat.le_of_dvd (by omega) hdvd
     clear * - hle2 hpos hg2;omega
   have hv_ev : Even v:=even_iff_two_dvd.mpr (hgeq2 ▸ gcd_dvd (by simp))
   have hvm1_C1 : v - 1 ∈ C₁ := by
     have hex_odd : ∃ y ∈ c,Odd y:=by
       by_contra hall;push Not at hall
       have h2dvd : 2 ∣ c.gcd:=by
         rw [Multiset.dvd_gcd];intro y hy;exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (hall y hy))
       rw [hc_gcd] at h2dvd;exact absurd (Nat.le_of_dvd (by omega) h2dvd) (by omega)
     rcases hex_odd with ⟨y,hyc,hy_odd⟩;rw [hc_eq] at hyc;rcases mem_cons.mp hyc with rfl | hyL
     · exact absurd hy_odd (Nat.not_odd_iff_even.mpr hv_ev)
     · have hr:=hLc_range y (mem_coe.mp hyL)
       have hy_eq : y=v - 1:=by rcases hv_ev with ⟨t,rfl⟩;rcases hy_odd with ⟨u,hu⟩;clear * - hr hu;omega
       rw [← hC_sp] at hyL;rcases mem_add.mp hyL with h1 | h2
       · exact hy_eq ▸ h1
       · exfalso
         have h2y : 2 ∣ y:=hgeq2 ▸ gcd_dvd (by simp [h2])
         exact absurd hy_odd (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2y))
   set C₂':=(v - 1)::ₘC₂
   have hC1e_card : (C₁.erase (v - 1)).card+1=j:=by
     rw [Multiset.card_erase_add_one hvm1_C1,hC1_card]
   have hC1e_sum : (C₁.erase (v - 1)).sum+(v - 1)=(k+1) * w:=by
     have:=sum_erase hvm1_C1;clear * - this hC1s;omega
   have hE1 : _i ((k+1) * w)
       ((w - 2)::ₘ(1::ₘ1::ₘMultiset.replicate k w)) ((v - 1)::ₘC₁.erase (v - 1)) (w - 2) (v - 1):=by
     apply _r
     · simp only [card_cons,card_replicate];clear * - hC1e_card hj_def hj1 hp4 _hpq;omega
     · clear * - hw4;omega
     · clear * - hv3;omega
     · clear * - hw4 hv3;omega
     · intro x hx;rcases mem_cons.mp hx with rfl | h
       · omega
       · rcases mem_cons.mp h with rfl | h2
         · omega
         · rw [Multiset.mem_replicate] at h2;clear * - h2 hw4;omega
     · intro y hy;have:=hLc_lo y (hC1_sub y (Multiset.mem_of_mem_erase hy));clear * - this;omega
     · simp only [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul];clear * - hkw hw4;omega
     · clear * - hC1e_sum;omega
     · simp only [card_cons,card_replicate];clear * - hC1e_card hj_def hj1 hd1_ge;omega
     · exact Or.inl (Multiset.mem_cons_self _ _)
   rcases _bg (_aA hE1) with
     ⟨x₁,y₁,z₁,u₀,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hzu₀,hxu₀⟩
   have hT2 : _p (d - ((k+1) * w+1)) C₂' (1::ₘw::ₘB₂):=by
     apply _z p
     · simp only [C₂',card_cons];clear * - hB2C2_card;omega
     · exact cons_ne_zero
     · exact cons_ne_zero
     · intro y hy;rcases mem_cons.mp hy with rfl | h
       · clear * - hv3;omega
       · have:=hLc_lo y (hC2_sub y h);clear * - this;omega
     · intro x hx;rcases mem_cons.mp hx with rfl | h
       · omega
       · rcases mem_cons.mp h with rfl | h2
         · clear * - hw4;omega
         · have:=hLb_lo x (hB2_sub x h2);clear * - this;omega
     · simp only [C₂',Multiset.sum_cons];clear * - hCs hC1s hSC hd hd1_le hv3;omega
     · simp only [Multiset.sum_cons];clear * - hBs hB1s hSB hd hd1_le;omega
     · have hg2' : (C₂'+(1::ₘw::ₘB₂)).gcd=1:=_k (by simp)
       rw [hg2',one_mul];simp only [C₂',card_cons];clear * - hB2C2_card hd1_le;omega
   have hcard_f1 : (C₁.erase (v - 1)).card+(1::ₘ1::ₘMultiset.replicate k w).card+1=q:=by
     simp only [card_cons,card_replicate];clear * - hC1e_card hj_def hj1;omega
   rw [hcard_f1] at hfx₁
   rcases _X x₁ y₁ z₁ u₀ hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hzu₀ hxu₀ hT2 with
     ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_⟩
   apply _am
   apply _L (by clear * - hd1_le;omega : ((k+1) * w+1)+(d - ((k+1) * w+1))=d)
   refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hfx,ha,cons_swap]
     have hcard_p : 1+(C₂'.card+(w::ₘB₂).card)=p:=by
       simp only [C₂',card_cons];clear * - hB2C2_card;omega
     rw [hcard_p]
     congr 2
     have hsub1 : (k+1) * w - q+((d - ((k+1) * w+1)) - (C₂'.card+(w::ₘB₂).card))=s:=by
       simp only [C₂',card_cons];clear * - hd hd1_ge hd1_le hB2C2_card hp4;omega
     rw [hsub1]
   · rw [hfy,hc_eq,← hC_sp,show v - 1+1=v by clear * - hv3;omega]
     have hce:=cons_erase hvm1_C1
     calc (v::ₘC₁.erase (v - 1))+C₂'=v::ₘ(((v - 1)::ₘC₁.erase (v - 1))+C₂):=by
           simp only [C₂',← singleton_add];abel
       _=v::ₘ(C₁ + C₂):=by rw [hce]
   · rw [hfz,hb_eq,← hB_sp,hB1_rep,show w - 2+1+1=w by clear * - hw4;omega,replicate_succ]
     simp only [← singleton_add];abel

private lemma _cn {d p q s w v k j : ℕ}
   {a b c B₁ B₂ C₁ C₂ : Multiset ℕ} {Lb Lc : List ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hp4 : 4≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hw_eq : w=3) (hv4 : 4≤ v)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(Lb : Multiset ℕ))
   (hc_eq : c=v::ₘ(Lc : Multiset ℕ))
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLc_lo : ∀ y ∈ Lc,2≤ y)
   (hLb_all_w : ∀ x ∈ Lb,x=w)
   (hLc_range : ∀ y ∈ Lc,v - 2≤ y∧y≤ v)
   (hj_def : j=q - 2 - k) (hj1 : 1≤ j) (hjC : j≤ Lc.length)
   (hB_sp : B₁ + B₂ = (Lb : Multiset ℕ)) (hC_sp : C₁ + C₂ = (Lc : Multiset ℕ))
   (hB1_card : B₁.card=k+1) (hB1_sum : B₁.sum=_a Lb (k+1))
   (hC1_card : C₁.card=j) (hC1_sum : C₁.sum=_a Lc j)
   (hB2_card : B₁.card+B₂.card=Lb.length) (hC2_card : C₁.card+C₂.card=Lc.length)
   (hB1_rep : B₁ = Multiset.replicate (k+1) w)
   (hminB_eq : _a Lb (k+1)=(k+1) * w)
   (hdelta0 : _a Lc j=_a Lb (k+1))
   (hU1 : _a Lb (k+1)+2≤ q+s)
   (hU3_fail : _b Lc (j - 1)+v < _a Lb (k+1)+3)
   (hbump : ∀ x ∈ C₁,x+1 ∉ C₂)
   (hC1_sub : ∀ y ∈ C₁,y ∈ Lc) (hC2_sub : ∀ y ∈ C₂,y ∈ Lc) (hB2_sub : ∀ x ∈ B₂,x ∈ Lb)
   (hLc0_C1 : Lc[0]'(by clear * - hj1 hjC;omega) ∈ C₁)
   (hLc0_range : v - Lc[0]'(by clear * - hj1 hjC;omega)≤ 2)
   (hv_gt_Lc0 : Lc[0]'(by clear * - hj1 hjC;omega) < v) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hBs : B₁.sum+B₂.sum=Lb.sum:=by
   have:=congrArg Multiset.sum hB_sp;rw [sum_add,sum_coe] at this;exact this
 have hCs : C₁.sum+C₂.sum=Lc.sum:=by
   have:=congrArg Multiset.sum hC_sp;rw [sum_add,sum_coe] at this;exact this
 have hB1s : B₁.sum=3 * (k+1):=by rw [hB1_sum,hminB_eq,hw_eq];ring
 have hC1s : C₁.sum=3 * (k+1):=by rw [hC1_sum,hdelta0,hminB_eq,hw_eq];ring
 have hB2C2_card : B₂.card+C₂.card+3=p:=by
   clear * - hBC hB1_card hC1_card hB2_card hC2_card hj_def hj1 hp4;omega
 have hC1_ge : 2 * j≤ C₁.sum:=by
   have h:=_h (s:=C₁) (m:=2) (fun y hy => hLc_lo y (hC1_sub y hy));rw [hC1_card] at h;omega
 have hq1_le : q+1≤ 3 * (k+2):=by clear * - hC1_ge hC1s hj_def hj1;omega
 have hminB3 : _a Lb (k+1)=3 * (k+1):=by rw [hminB_eq,hw_eq];ring
 have hd1_le : 3 * (k+2)+(p - 1)≤ d:=by clear * - hd hU1 hminB3 hp4;omega
 by_cases hnot3 : ∃ y ∈ C₁,¬ (3 ∣ y)
 · rcases hnot3 with ⟨y0,hy0_mem,hy0_ndvd⟩;have hy0_ge2 : 2≤ y0:=hLc_lo y0 (hC1_sub y0 hy0_mem)
   have hC1e_card : (C₁.erase y0).card+1=j:=by
     rw [Multiset.card_erase_add_one hy0_mem,hC1_card]
   have hC1e_sum : (C₁.erase y0).sum+y0=3 * (k+1):=by
     have:=sum_erase hy0_mem;clear * - this hC1s;omega
   have hC1e_ge : 2 * (C₁.erase y0).card≤ (C₁.erase y0).sum:=by
     have:=_h (s:=C₁.erase y0) (m:=2)
       (fun y hy => hLc_lo y (hC1_sub y (Multiset.mem_of_mem_erase hy)))
     clear * - this;omega
   have hT2 : _p (d - 3 * (k+2)) (1::ₘ1::ₘB₂) ((v - 3)::ₘC₂):=by
     apply _z p
     · simp only [card_cons];clear * - hB2C2_card;omega
     · exact cons_ne_zero
     · exact cons_ne_zero
     · intro x hx;rcases mem_cons.mp hx with rfl | h
       · omega
       · rcases mem_cons.mp h with rfl | h2
         · omega
         · exact hLb_lo x (hB2_sub x h2)
     · intro y hy;rcases mem_cons.mp hy with rfl | h
       · clear * - hv4;omega
       · have:=hLc_lo y (hC2_sub y h);clear * - this;omega
     · simp only [Multiset.sum_cons];clear * - hBs hB1s hSB hd hw_eq hd1_le;omega
     · simp only [Multiset.sum_cons];clear * - hCs hC1s hSC hd hv4 hd1_le;omega
     · have hg2 : ((1::ₘ1::ₘB₂)+((v - 3)::ₘC₂)).gcd=1 :=
         _k (by simp)
       rw [hg2,one_mul];simp only [card_cons];clear * - hB2C2_card hd1_le;omega
   have hdig1 : ∃ (x₁ y₁ z₁ : Perm (Fin (3 * (k+2)))) (u₀ : Fin (3 * (k+2))),
       x₁ * y₁ * z₁ = 1∧Transitive x₁ y₁ z₁ ∧
       fullCycleType x₁ = q::ₘ1::ₘMultiset.replicate (3 * (k+2) - q - 1) 1 ∧
       fullCycleType y₁ = Multiset.replicate (k+2) 3 ∧
       fullCycleType z₁ = 3::ₘC₁ ∧
       oL z₁ u₀ = 3∧oL x₁ (y₁ u₀)=1:=by
     have hmod : y0 % 3=1∨y0 % 3=2:=by
       have h0 : y0 % 3≠ 0:=fun h => hy0_ndvd (Nat.dvd_of_mod_eq_zero h);clear * - h0;omega
     set t:=y0 / 3;rcases hmod with hmod1 | hmod2
     · have hy0_eq : y0=3 * t+1:=by clear * - hmod1;omega
       have ht1 : 1≤ t:=by clear * - hy0_ge2 hy0_eq;omega
       have htk : t≤ k:=by clear * - hC1e_sum hy0_eq;omega
       have htL : _p (3 * t+1) (1::ₘMultiset.replicate t 3) {y0}:=by
         apply _z (t+2)
         · simp
         · exact cons_ne_zero
         · exact Multiset.singleton_ne_zero _
         · intro x hx;rcases mem_cons.mp hx with rfl | h
           · omega
           · rw [Multiset.mem_replicate] at h;clear * - h;omega
         · intro y hy;rw [Multiset.mem_singleton.mp hy];clear * - hy0_ge2;omega
         · simp only [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul];omega
         · simp only [Multiset.sum_singleton];exact hy0_eq
         · have hg : ((1::ₘMultiset.replicate t 3)+{y0}).gcd=1 :=
             _k (by simp)
           rw [hg,one_mul];simp only [card_cons,card_replicate,Multiset.card_singleton];clear * - ht1;omega
       have htR : _p (3 * (k+1 - t)) (Multiset.replicate (k+1 - t) 3) (1::ₘC₁.erase y0):=by
         apply _z ((k+1 - t)+(C₁.erase y0).card+1)
         · simp only [card_replicate,card_cons];omega
         · exact Multiset.card_pos.mp (by simp;clear * - htk;omega)
         · exact cons_ne_zero
         · intro x hx;rw [Multiset.mem_replicate] at hx;clear * - hx;omega
         · intro y hy;rcases mem_cons.mp hy with rfl | h
           · omega
           · have:=hLc_lo y (hC1_sub y (Multiset.mem_of_mem_erase h));clear * - this;omega
         · simp only [Multiset.sum_replicate,smul_eq_mul];omega
         · simp only [Multiset.sum_cons];clear * - hC1e_sum hy0_eq htk;omega
         · have hg : (Multiset.replicate (k+1 - t) 3+(1::ₘC₁.erase y0)).gcd=1 :=
             _k (by simp)
           rw [hg,one_mul];simp only [card_cons,card_replicate];clear * - hC1e_ge hC1e_sum hy0_eq htk;omega
       rcases _bG htR htL with ⟨x₁,y₁,z₁,u₀,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hzu₀,hxu₀⟩
       have hdim : 2+3 * (k+1 - t)+(3 * t+1)=3 * (k+2):=by clear * - htk;omega
       have hf_eq : 1+((Multiset.replicate (k+1 - t) 3).card+(C₁.erase y0).card) +
           ((Multiset.replicate t 3).card+({y0} : Multiset ℕ).card)=q:=by
         simp only [card_replicate,Multiset.card_singleton];clear * - hC1e_card hj_def hj1 htk;omega
       have hrep_eq : (3 * (k+1 - t) - ((Multiset.replicate (k+1 - t) 3).card+(C₁.erase y0).card)) +
           ((3 * t+1) - ((Multiset.replicate t 3).card+({y0} : Multiset ℕ).card)) =
           3 * (k+2) - q - 1:=by
         simp only [card_replicate,Multiset.card_singleton];clear * - hC1e_card hC1e_ge hC1e_sum hy0_eq hj_def hj1 htk ht1;omega
       have hy_eq : 3::ₘ(Multiset.replicate (k+1 - t) 3+Multiset.replicate t 3) =
           Multiset.replicate (k+2) 3:=by
         rw [← replicate_add,← replicate_succ];congr 1;clear * - htk;omega
       have hz_eq : 3::ₘ(C₁.erase y0+{y0})=3::ₘC₁ := by
         rw [add_comm,singleton_add,cons_erase hy0_mem]
       rw [hf_eq,hrep_eq] at hfx₁;rw [hy_eq] at hfy₁;rw [hz_eq] at hfz₁;rw [← hdim] at hfx₁ ⊢;exact ⟨x₁,y₁,z₁,u₀,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hzu₀,hxu₀⟩
     · have hy0_eq : y0=3 * t+2:=by clear * - hmod2;omega
       have htk : t≤ k:=by clear * - hC1e_sum hy0_eq;omega
       have hC1e_ne : C₁.erase y0≠ 0:=by
         intro h0;rw [h0,Multiset.sum_zero] at hC1e_sum;clear * - hC1e_sum hy0_eq;omega
       have htR : _p (3 * (t+1)) (Multiset.replicate (t+1) 3) (1::ₘ{y0}):=by
         apply _z (t+3)
         · simp
         · exact Multiset.card_pos.mp (by simp)
         · exact cons_ne_zero
         · intro x hx;rw [Multiset.mem_replicate] at hx;clear * - hx;omega
         · intro y hy;rcases mem_cons.mp hy with rfl | h
           · omega
           · rw [Multiset.mem_singleton.mp h];clear * - hy0_ge2;omega
         · simp only [Multiset.sum_replicate,smul_eq_mul];omega
         · simp only [Multiset.sum_cons,Multiset.sum_singleton];clear * - hy0_eq;omega
         · have hg : (Multiset.replicate (t+1) 3+(1::ₘ{y0})).gcd=1 :=
             _k (by simp)
           rw [hg,one_mul];simp only [card_cons,card_replicate,Multiset.card_singleton];omega
       have htL : _p (3 * (k - t)+1) (1::ₘMultiset.replicate (k - t) 3) (C₁.erase y0):=by
         apply _z ((k - t)+(C₁.erase y0).card+1)
         · simp only [card_cons,card_replicate];omega
         · exact cons_ne_zero
         · exact hC1e_ne
         · intro x hx;rcases mem_cons.mp hx with rfl | h
           · omega
           · rw [Multiset.mem_replicate] at h;clear * - h;omega
         · intro y hy;have:=hLc_lo y (hC1_sub y (Multiset.mem_of_mem_erase hy));clear * - this;omega
         · simp only [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul];omega
         · clear * - hC1e_sum hy0_eq htk;omega
         · have hg : ((1::ₘMultiset.replicate (k - t) 3)+C₁.erase y0).gcd=1 :=
             _k (by simp)
           rw [hg,one_mul];simp only [card_cons,card_replicate];clear * - hC1e_ge hC1e_sum hy0_eq htk;omega
       rcases _bG htR htL with ⟨x₁,y₁,z₁,u₀,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hzu₀,hxu₀⟩
       have hdim : 2+3 * (t+1)+(3 * (k - t)+1)=3 * (k+2):=by clear * - htk;omega
       have hf_eq : 1+((Multiset.replicate (t+1) 3).card+({y0} : Multiset ℕ).card) +
           ((Multiset.replicate (k - t) 3).card+(C₁.erase y0).card)=q:=by
         simp only [card_replicate,Multiset.card_singleton];clear * - hC1e_card hj_def hj1 htk;omega
       have hrep_eq : (3 * (t+1) - ((Multiset.replicate (t+1) 3).card+({y0} : Multiset ℕ).card)) +
           ((3 * (k - t)+1) - ((Multiset.replicate (k - t) 3).card+(C₁.erase y0).card)) =
           3 * (k+2) - q - 1:=by
         simp only [card_replicate,Multiset.card_singleton];clear * - hC1e_card hC1e_ge hC1e_sum hy0_eq hj_def hj1 htk;omega
       have hy_eq : 3::ₘ(Multiset.replicate (t+1) 3+Multiset.replicate (k - t) 3) =
           Multiset.replicate (k+2) 3:=by
         rw [← replicate_add,← replicate_succ];congr 1;clear * - htk;omega
       have hz_eq : 3::ₘ({y0}+C₁.erase y0)=3::ₘC₁ := by
         rw [singleton_add,cons_erase hy0_mem]
       rw [hf_eq,hrep_eq] at hfx₁;rw [hy_eq] at hfy₁;rw [hz_eq] at hfz₁;rw [← hdim] at hfx₁ ⊢;exact ⟨x₁,y₁,z₁,u₀,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hzu₀,hxu₀⟩
   rcases hdig1 with ⟨x₁,y₁,z₁,u₀,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hzu₀,hxu₀⟩
   rcases _X x₁ y₁ z₁ u₀ hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hzu₀ hxu₀ hT2 with
     ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,_⟩
   apply _L (by clear * - hd1_le;omega : 3 * (k+2)+(d - 3 * (k+2))=d)
   refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hfx,ha,cons_swap]
     have hcard_p : 1+((1::ₘ1::ₘB₂).card+C₂.card)=p:=by
       simp only [card_cons];clear * - hB2C2_card;omega
     rw [hcard_p]
     congr 2
     have hsub1 : (3 * (k+2) - q - 1)+((d - 3 * (k+2)) - ((1::ₘ1::ₘB₂).card+C₂.card))=s:=by
       simp only [card_cons];clear * - hd hq1_le hd1_le hB2C2_card hp4;omega
     rw [hsub1]
   · rw [hfy,hb_eq,← hB_sp,hB1_rep,hw_eq,show k+2=(k+1)+1 by omega,replicate_succ]
     simp only [← singleton_add];abel
   · rw [hfz,hc_eq,← hC_sp,show 3+(v - 3)=v by clear * - hv4;omega]
 · push Not at hnot3;rcases hnot3 _ hLc0_C1 with ⟨t,ht_eq⟩
   have ht1 : 1≤ t:=by
     have h0 : 0 < Lc.length:=by clear * - hj1 hjC;omega
     have h2:=hLc_lo (Lc[0]'h0) (getElem_mem h0);clear * - h2 ht_eq;omega
   have hLc_ge3t : ∀ y ∈ Lc,3 * t≤ y:=fun y hy => by
     rcases mem_iff_getElem.mp hy with ⟨i,hi,rfl⟩;have h1:=_e hLc_sort (Nat.zero_le i) hi;clear * - h1 ht_eq;omega
   have hv_eq : v=3 * t+2:=by
     have h1 : v≤ 3 * t+2:=by clear * - hLc0_range ht_eq;omega
     have h2 : 3 * t < v:=by clear * - hv_gt_Lc0 ht_eq;omega
     by_contra hne
     have hv1 : v=3 * t+1:=by clear * - h1 h2 hne;omega
     have hall3t : ∀ y ∈ Lc,y=3 * t:=fun y hy => by
       have hy_mem : y ∈ C₁ + C₂ := by rw [hC_sp];exact mem_coe.mpr hy
       rcases mem_add.mp hy_mem with h1 | h2
       · rcases hnot3 y h1 with ⟨u,hu⟩;have:=hLc_range y hy;clear * - this hu hv1;omega
       · have hne1 : y≠ 3 * t+1:=fun h => hbump (3 * t) (ht_eq ▸ hLc0_C1) (h ▸ h2);have hge:=hLc_ge3t y hy;have hle:=(hLc_range y hy).2;clear * - hge hle hne1 hv1;omega
     have hLc_sum_eq : Lc.sum=3 * (Lc.length * t):=by
       have hrep : (Lc : Multiset ℕ)=Multiset.replicate Lc.length (3 * t):=by
         rw [← coe_card];exact eq_replicate_card.mpr (fun y hy => hall3t y (mem_coe.mp hy))
       have:=congrArg Multiset.sum hrep;simp at this;rw [this];ring
     have hLb_sum_eq : Lb.sum=Lb.length * 3:=by
       have hrep : (Lb : Multiset ℕ)=Multiset.replicate Lb.length 3:=by
         rw [← coe_card];exact eq_replicate_card.mpr (fun x hx => by rw [hLb_all_w x (mem_coe.mp hx),hw_eq])
       have:=congrArg Multiset.sum hrep;simp at this;exact this
     clear * - hLc_sum_eq hLb_sum_eq hSB hSC hw_eq hv1;omega
   have hC1_all3t : ∀ y ∈ C₁,y=3 * t:=fun y hy => by
     rcases hnot3 y hy with ⟨u,hu⟩;have:=hLc_range y (hC1_sub y hy);clear * - this hu hv_eq;omega
   have hminC_eq : _a Lc j=j * (3 * t):=by
     have hrep : C₁ = Multiset.replicate j (3 * t):=by
       rw [← hC1_card];exact eq_replicate_card.mpr hC1_all3t
     have:=congrArg Multiset.sum hrep;simp at this;rw [← hC1_sum];exact this
   have hk1_eq : k+1=t * j:=by nlinarith only [hdelta0,hminB_eq,hminC_eq,hw_eq]
   have hLc_all3t : ∀ y ∈ Lc,y=3 * t:=by
     intro y hy
     by_contra hne
     have hge : 3 * t+1≤ y:=by have:=hLc_range y hy;clear * - this hv_eq hne;omega
     have hlast_ge : 3 * t+1≤ Lc[Lc.length - 1]'(by clear * - hj1 hjC;omega):=by
       rcases mem_iff_getElem.mp hy with ⟨i,hi,rfl⟩
       have:=_e hLc_sort (by clear * - hi;omega : i≤ Lc.length - 1) (by clear * - hi;omega)
       clear * - this hge;omega
     by_cases hj_ge2 : 2≤ j
     · have hMc_ge : (j - 1) * (3 * t)+1≤ _b Lc (j - 1):=by
         have hdrop_len : (Lc.drop (Lc.length - (j - 1))).length=j - 1:=by simp;clear * - hjC;omega
         have hlast_in : Lc[Lc.length - 1]'(by clear * - hj1 hjC;omega) ∈ Lc.drop (Lc.length - (j - 1)):=by
           rw [mem_iff_getElem]
           refine ⟨j - 2,by rw [hdrop_len];clear * - hj_ge2;omega,?_⟩
           rw [getElem_drop];congr 1;clear * - hj_ge2 hjC;omega
         set Ltail:=(Lc.drop (Lc.length - (j - 1)) : Multiset ℕ)
         have hsum_er:=sum_erase (mem_coe.mpr hlast_in : Lc[Lc.length - 1]'(by clear * - hj1 hjC;omega) ∈ Ltail)
         have hcard_er:=Multiset.card_erase_add_one (mem_coe.mpr hlast_in : Lc[Lc.length - 1]'(by clear * - hj1 hjC;omega) ∈ Ltail)
         have hge_er:=_h (s:=Ltail.erase (Lc[Lc.length - 1]'(by clear * - hj1 hjC;omega))) (m:=3 * t)
           (fun z hz => by
             have hzL:=mem_of_mem_drop (mem_coe.mp (Multiset.mem_of_mem_erase hz))
             have:=hLc_range z hzL;clear * - this hv_eq;omega)
         have hcard_t : Ltail.card=j - 1:=by simp [Ltail,hdrop_len]
         have hsum_t : Ltail.sum=_b Lc (j - 1):=by simp [Ltail,_b]
         nlinarith only [hsum_er,hcard_er,hge_er,hcard_t,hsum_t,hlast_ge]
       have hj_sub : (j - 1)+1=j:=by clear * - hj_ge2;omega
       nlinarith only [hMc_ge,hU3_fail,hminB_eq,hw_eq,hk1_eq,hv_eq,hj_sub]
     · have hj_eq1 : j=1:=by clear * - hj1 hj_ge2;omega
       have hk1_t : k+1=t:=by rw [hj_eq1,mul_one] at hk1_eq;exact hk1_eq
       have hq_t : q=t+2:=by clear * - hj_def hj_eq1 hk1_t;omega
       have hBC_le : Lb.length+Lc.length≤ 2 * t:=by clear * - hBC hpq hq_t hp4;omega
       have hLc_lb : Lc.length * (3 * t)≤ Lc.sum :=
         _V (fun z hz => by have:=hLc_range z hz;clear * - this hv_eq;omega)
       have hLb_s : Lb.sum=Lb.length * 3:=by
         have hrep : (Lb : Multiset ℕ)=Multiset.replicate Lb.length 3:=by
           rw [← coe_card]
           exact eq_replicate_card.mpr (fun x hx => by rw [hLb_all_w x (mem_coe.mp hx),hw_eq])
         have:=congrArg Multiset.sum hrep;simp at this;exact this
       have hLb_ge : t * (Lc.length+1)≤ Lb.length+1:=by
         nlinarith only [hSB,hSC,hLb_s,hLc_lb,hw_eq,hv_eq]
       have hLc_len1 : Lc.length=1:=by
         nlinarith only [hBC_le,hLb_ge,hjC,hj_eq1,ht1]
       have hy_C1 : y ∈ C₁ := by
         have hC2_zero : C₂ = 0:=by
           rw [← Multiset.card_eq_zero];clear * - hC2_card hC1_card hj_eq1 hLc_len1;omega
         have hy_add : y ∈ C₁ + C₂ := by rw [hC_sp];exact mem_coe.mpr hy
         simpa [hC2_zero] using hy_add
       exact hne (hC1_all3t y hy_C1)
   set m:=Lc.length
   have hLc_rep : (Lc : Multiset ℕ)=Multiset.replicate m (3 * t):=by
     rw [show m=(Lc : Multiset ℕ).card by simp [m]]
     exact eq_replicate_card.mpr (fun y hy => hLc_all3t y (mem_coe.mp hy))
   have hLb_rep : (Lb : Multiset ℕ)=Multiset.replicate Lb.length 3:=by
     rw [show Lb.length=(Lb : Multiset ℕ).card by simp]
     exact eq_replicate_card.mpr (fun x hx => by rw [hLb_all_w x (mem_coe.mp hx),hw_eq])
   have hLc_sum_eq : Lc.sum=m * (3 * t):=by
     have:=congrArg Multiset.sum hLc_rep;simp at this;exact this
   have hLb_sum_eq : Lb.sum=Lb.length * 3:=by
     have:=congrArg Multiset.sum hLb_rep;simp at this;exact this
   have hLb_len_eq : Lb.length+1=t * (m+1):=by
     nlinarith only [hSB,hSC,hLb_sum_eq,hLc_sum_eq,hw_eq,hv_eq]
   have hBC_add : Lb.length+m+4=p+q:=by clear * - hBC hp4 hpq;omega
   have hpq_eq : p+q=(t+1) * (m+1)+2:=by
     nlinarith only [hBC_add,hLb_len_eq]
   have hd_val : d=3 * t * (m+1)+2:=by
     nlinarith only [hd,hSC,hLc_sum_eq,hv_eq]
   set kc:=(p - 2) / (t+1);set r:=(p - 2) % (t+1);have hpr : p - 2=(t+1) * kc+r:=(Nat.div_add_mod (p - 2) (t+1)).symm
   have hp2 : p - 2+2=p:=by clear * - hp4;omega
   have hr_le : r≤ t:=by have:=Nat.mod_lt (p - 2) (by clear * - ht1;omega : 0 < t+1);clear * - this;omega
   have hkc_le_m : kc≤ m:=by nlinarith only [hpr,hp2,hp4,hpq,hpq_eq,ht1]
   by_cases hr_lt : r < t
   · set kb:=t * kc+r;have hkb_def : kb=t * kc+r:=rfl
     have hkb_le : kb≤ Lb.length:=by nlinarith only [hkb_def,hkc_le_m,hr_lt,hLb_len_eq,ht1]
     have hd1_le2 : 3 * kb+3≤ d:=by nlinarith only [hd_val,hkb_def,hkc_le_m,hr_lt,ht1]
     have hd2_eq : d - (3 * kb+3)+(3 * kb+3)=d:=Nat.sub_add_cancel hd1_le2;have hLb_sub : (Lb.length - kb)+kb=Lb.length:=Nat.sub_add_cancel hkb_le;have hm_sub : (m - kc)+kc=m:=Nat.sub_add_cancel hkc_le_m
     have hr_sub : (3 * t - 3 * r - 1)+(3 * r+1)=3 * t:=by clear * - hr_lt;omega
     have hp_kbkc : p=kb+kc+2:=by nlinarith only [hpr,hp2,hkb_def]
     have hq_kbkc : q=(Lb.length - kb)+(m - kc)+2:=by
       nlinarith only [hp_kbkc,hBC_add,hLb_sub,hm_sub]
     have hkc_le_kb : kc≤ kb:=by nlinarith only [hkb_def,ht1]
     have hsub_ge : m - kc≤ Lb.length - kb:=by
       nlinarith only [hLb_sub,hm_sub,hkb_def,hLb_len_eq,hr_lt,ht1]
     have hd2_b : 2+(Lb.length - kb) * 3=d - (3 * kb+3):=by
       nlinarith only [hd2_eq,hLb_sub,hLb_len_eq,hd_val]
     have hTree1 : _i (3 * kb+3)
         (2::ₘ(1::ₘMultiset.replicate kb 3))
         ((3 * r+3)::ₘMultiset.replicate kc (3 * t)) 2 (3 * r+3):=by
       apply _r (3 * kb+3)
       · simp only [card_cons,card_replicate];clear * - hp_kbkc hp4;omega
       · omega
       · omega
       · omega
       · intro x hx;rcases mem_cons.mp hx with rfl | h
         · omega
         · rw [Multiset.mem_replicate] at h;clear * - h;omega
       · intro y hy;rw [Multiset.mem_replicate] at hy;clear * - hy ht1;omega
       · simp only [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul];omega
       · simp only [Multiset.sum_replicate,smul_eq_mul];nlinarith only [hkb_def]
       · simp only [card_cons,card_replicate];clear * - hkc_le_kb;omega
       · exact Or.inl (Multiset.mem_cons_self 1 _)
     have hTree2 : _i (d - (3 * kb+3))
         (1::ₘ(1::ₘMultiset.replicate (Lb.length - kb) 3))
         ((3 * t - 3 * r - 1)::ₘMultiset.replicate (m - kc) (3 * t)) 1 (3 * t - 3 * r - 1):=by
       apply _r (d - (3 * kb+3))
       · simp only [card_cons,card_replicate];clear * - hq_kbkc hp4 hpq;omega
       · omega
       · clear * - hr_lt;omega
       · clear * - hr_lt;omega
       · intro x hx;rcases mem_cons.mp hx with rfl | h
         · omega
         · rw [Multiset.mem_replicate] at h;clear * - h;omega
       · intro y hy;rw [Multiset.mem_replicate] at hy;clear * - hy ht1;omega
       · simp only [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul];clear * - hd2_b;omega
       · simp only [Multiset.sum_replicate,smul_eq_mul];nlinarith only [hd2_eq,hm_sub,hr_sub,hkb_def,hd_val]
       · simp only [card_cons,card_replicate];clear * - hsub_ge hd2_b;omega
       · exact Or.inl (Multiset.mem_cons_self 1 _)
     rcases _Z hTree1 hTree2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;apply _L (Nat.add_sub_of_le hd1_le2 : (3 * kb+3)+(d - (3 * kb+3))=d);refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
     · rw [hfx,ha]
       have h1 : (1::ₘMultiset.replicate kb 3).card+(Multiset.replicate kc (3 * t)).card+1=p:=by
         simp only [card_cons,card_replicate];clear * - hp_kbkc;omega
       have h2 : (1::ₘMultiset.replicate (Lb.length - kb) 3).card +
           (Multiset.replicate (m - kc) (3 * t)).card+1=q:=by
         simp only [card_cons,card_replicate];clear * - hq_kbkc;omega
       have hp_le1 : p≤ 3 * kb+3:=by clear * - hp_kbkc hkc_le_kb;omega
       have hq_le2 : q≤ d - (3 * kb+3):=by clear * - hq_kbkc hsub_ge hd2_b;omega
       rw [h1,h2,cons_add,add_cons,← replicate_add,
         show 3 * kb+3 - p+(d - (3 * kb+3) - q)=s by clear * - hd hd1_le2 hp_le1 hq_le2;omega]
     · rw [hfy,hb_eq,hLb_rep,hw_eq]
       have hrep : Multiset.replicate kb 3+Multiset.replicate (Lb.length - kb) 3 =
           Multiset.replicate Lb.length 3:=by rw [← replicate_add,Nat.add_sub_of_le hkb_le]
       rw [show (2 : ℕ)+1=3 by rfl]
       calc (3 : ℕ)::ₘ((1::ₘMultiset.replicate kb 3)+(1::ₘMultiset.replicate (Lb.length - kb) 3))
           = 3::ₘ1::ₘ1::ₘ(Multiset.replicate kb 3+Multiset.replicate (Lb.length - kb) 3):=by
               simp only [← singleton_add];abel
         _=3::ₘ1::ₘ1::ₘMultiset.replicate Lb.length 3:=by rw [hrep]
     · rw [hfz,hc_eq,hLc_rep,hv_eq,show 3 * r+3+(3 * t - 3 * r - 1)=3 * t+2 by clear * - hr_lt;omega,
         ← replicate_add,Nat.add_sub_of_le hkc_le_m]
   · have hr_eq : r=t:=by clear * - hr_le hr_lt;omega
     have hp_tm : p=(t+1) * (kc+1)+1:=by nlinarith only [hpr,hp2,hr_eq]
     have hm_ge : kc+1≤ m:=by nlinarith only [hp_tm,hpq_eq,hp4,hpq,ht1]
     have hq_tm : q=(t+1) * (m+1 - (kc+1))+1:=by
       have hsplit : (t+1) * (kc+1)+(t+1) * (m+1 - (kc+1))=(t+1) * (m+1):=by
         rw [← Nat.mul_add,Nat.add_sub_of_le (by clear * - hm_ge;omega)]
       clear * - hsplit hp_tm hpq_eq;omega
     rcases _bE (u:=kc+1) ht1 (Nat.succ_pos kc) hm_ge hp4 hpq hp_tm hq_tm hd hd_val with
       ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
     refine ⟨x,y,z,by rw [hfx,ha],?_,?_,hxyz,htr⟩
     · rw [hfy,hb_eq,hLb_rep,hw_eq,← hLb_len_eq,replicate_succ];simp only [← singleton_add];abel
     · rw [hfz,hc_eq,hLc_rep,hv_eq]

private lemma _bK {d p q s w v k : ℕ}
   {a b c : Multiset ℕ} {Lb Lc : List ℕ}
   (ha : a=p::ₘq::ₘMultiset.replicate s 1)
   (hc_gcd : c.gcd=1)
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd : p+q+s=d)
   (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hb_eq : b=w::ₘ1::ₘ1::ₘ(Lb : Multiset ℕ))
   (hc_eq : c=v::ₘ(Lc : Multiset ℕ))
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ y ∈ c,0 < y)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hBC : Lb.length+Lc.length=p+q - 4)
   (hSB : Lb.sum+w+2=p+q+s) (hSC : Lc.sum+v=p+q+s)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_lo : ∀ x ∈ Lb,1≤ x) (hLb_hi : ∀ x ∈ Lb,x≤ w)
   (hLc_lo : ∀ y ∈ Lc,2≤ y) (hLc_hi : ∀ y ∈ Lc,y≤ v)
   (hkB : k < Lb.length) (hj1 : 1≤ q - 2 - k) (hjC : q - 2 - k≤ Lc.length)
   (hU1 : _a Lb (k+1)+2≤ q+s)
   (hU2 : q≤ _b Lc (q - 2 - (k+1))+v - 1)
   (hL3_fail : _b Lb k+w < _a Lc (q - 2 - k)+1)
   (hU3_fail : _b Lc (q - 2 - (k+1))+v < _a Lb (k+1)+3) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let j:=q - 2 - k;have hj_def : j=q - 2 - k:=rfl;change 1≤ j at hj1;change j≤ Lc.length at hjC;change _b Lb k+w < _a Lc j+1 at hL3_fail
 have hj_pred : q - 2 - (k+1)=j - 1:=by omega
 rw [hj_pred] at hU2 hU3_fail;have hgc_b:=_ae hLb_sort hkB
 have hgc_c : _a Lc j≤ _b Lc (j - 1)+Lc[0]'(by omega):=by
   have h:=_ae hLc_sort (by omega : j - 1 < Lc.length)
   rwa [show j - 1+1=j by omega] at h
 have hLb0_le : Lb[0]'(by omega)≤ w:=hLb_hi _ (getElem_mem (by omega))
 have hLc0_le : Lc[0]'(by omega)≤ v:=hLc_hi _ (getElem_mem (by omega))
 have hv_gt_Lc0 : Lc[0]'(by omega) < v:=by
   by_contra hge
   have hall_v : ∀ y ∈ c,y=v:=fun y hy => by
     rw [hc_eq] at hy;rcases mem_cons.mp hy with rfl | hyr
     · rfl
     · rcases mem_iff_getElem.mp (mem_coe.mp hyr) with ⟨t,ht,rfl⟩;have h1:=_e hLc_sort (Nat.zero_le t) ht;have h2:=hLc_hi _ (getElem_mem ht);omega
   have hvdvd : v ∣ c.gcd:=by rw [Multiset.dvd_gcd];intro y hy;rw [hall_v y hy]
   rw [hc_gcd] at hvdvd
   exact absurd (Nat.le_of_dvd (by omega) hvdvd) (by omega)
 have hdelta_01 : _a Lc j=_a Lb (k+1)∨_a Lc j=_a Lb (k+1)+1:=by omega
 rcases _b8 Lb (k+1) (by omega) with ⟨hB_sp,hB1_card,hB1_sum⟩
 rcases _b8 Lc j hjC with ⟨hC_sp,hC1_card,hC1_sum⟩;set B₁ : Multiset ℕ := ((Lb.take (k+1) : List ℕ) : Multiset ℕ);set B₂ : Multiset ℕ := ((Lb.drop (k+1) : List ℕ) : Multiset ℕ);set C₁ : Multiset ℕ := ((Lc.take j : List ℕ) : Multiset ℕ);set C₂ : Multiset ℕ := ((Lc.drop j : List ℕ) : Multiset ℕ)
 have hB2_card : B₁.card+B₂.card=Lb.length:=by
   have:=congrArg Multiset.card hB_sp;simp at this;exact this
 have hC2_card : C₁.card+C₂.card=Lc.length:=by
   have:=congrArg Multiset.card hC_sp;simp at this;exact this
 rcases hdelta_01 with hdelta0 | hdelta1
 · have hLb0_eq : Lb[0]'(by omega)=w:=by omega
   have hLc0_range : v - Lc[0]'(by omega)≤ 2:=by omega
   have hLb_all_w : ∀ x ∈ Lb,x=w:=fun x hx => by
     rcases mem_iff_getElem.mp hx with ⟨t,ht,rfl⟩;have h1:=_e hLb_sort (Nat.zero_le t) ht;have h2:=hLb_hi _ (getElem_mem ht);omega
   have hLc_range : ∀ y ∈ Lc,v - 2≤ y∧y≤ v:=fun y hy => by
     rcases mem_iff_getElem.mp hy with ⟨t,ht,rfl⟩;have h1:=_e hLc_sort (Nat.zero_le t) ht;have h2:=hLc_hi _ (getElem_mem ht);omega
   have hB1_rep : B₁ = Multiset.replicate (k+1) w:=by
     rw [← hB1_card];exact eq_replicate_card.mpr (fun x hx => hLb_all_w x (List.mem_of_mem_take (mem_coe.mp hx)))
   have hminB_eq : _a Lb (k+1)=(k+1) * w:=by
     rw [← hB1_sum,hB1_rep];simp;ring
   by_cases hbump : ∃ x ∈ C₁,x+1 ∈ C₂
   · rcases hbump with ⟨x,hx1,hx2⟩;set C₁':=(x+1)::ₘC₁.erase x;set C₂':=x::ₘC₂.erase (x+1)
     have hC_sp' : C₁'+C₂'=(Lc : Multiset ℕ):=by
       rw [← hC_sp];have h1:=cons_erase hx1;have h2:=cons_erase hx2
       calc C₁'+C₂'=(x::ₘC₁.erase x)+((x+1)::ₘC₂.erase (x+1)):=by
             simp only [C₁',C₂',← singleton_add];abel
         _=C₁ + C₂ := by rw [h1,h2]
     have hC1'_card : C₁'.card=j:=by have:=Multiset.card_erase_add_one hx1;simp [C₁'];omega
     have hC2'_card : C₂'.card=C₂.card:=by have:=Multiset.card_erase_add_one hx2;simp [C₂'];omega
     have hC1'_sum : C₁'.sum=_a Lc j+1:=by have:=sum_erase hx1;simp [C₁'];omega
     have hg1 : ((1::ₘB₁)+C₁').gcd=1:=_k (by simp)
     exact _bV ha (by omega) hpq hs2 hd
       (by rw [hb_eq,hB_sp]) (by rw [hc_eq,hC_sp']) hbpos hcpos hbsum hcsum (by omega)
       (w₁ := 2) (s₁ := _a Lb (k+1)+2 - q)
       (by omega) (by omega) hv3 (by omega) (by omega) (by omega) (by omega) (by omega)
       (Multiset.card_pos.mp (by omega)) hg1
   push Not at hbump;have hC1_sub : ∀ y ∈ C₁,y ∈ Lc:=fun y hy => List.mem_of_mem_take (mem_coe.mp hy);have hC2_sub : ∀ y ∈ C₂,y ∈ Lc:=fun y hy => mem_of_mem_drop (mem_coe.mp hy);have hB2_sub : ∀ x ∈ B₂,x ∈ Lb:=fun x hx => mem_of_mem_drop (mem_coe.mp hx)
   have hLc0_C1 : Lc[0]'(by omega) ∈ C₁ := by
     have : Lc[0]'(by omega) ∈ Lc.take j:=by
       rw [mem_iff_getElem];exact ⟨0,by simp [length_take];omega,by simp⟩
     exact mem_coe.mpr this
   by_cases hw4 : 4≤ w
   · exact _bY ha hc_gcd hp4 hpq hd hw4 hv3 hb_eq hc_eq hBC hSB hSC
       hLb_lo hLc_lo hLc_hi hLb_all_w hLc_range hj_def hj1 hjC hB_sp hC_sp
       hB1_card hB1_sum hC1_card hC1_sum hB2_card hC2_card hB1_rep hminB_eq hdelta0 hU1
       hbump hC1_sub hC2_sub hB2_sub hLc0_C1 hLc0_range
   · exact _cn ha hp4 hpq hd (by omega) (by omega) hb_eq hc_eq hBC hSB hSC
       hLc_sort hLb_lo hLc_lo hLb_all_w hLc_range hj_def hj1 hjC hB_sp hC_sp
       hB1_card hB1_sum hC1_card hC1_sum hB2_card hC2_card hB1_rep hminB_eq hdelta0 hU1 hU3_fail
       hbump hC1_sub hC2_sub hB2_sub hLc0_C1 hLc0_range hv_gt_Lc0
 · have hg1 : ((1::ₘB₁)+C₁).gcd=1:=_k (by simp)
   exact _bV ha (by omega) hpq hs2 hd
     (by rw [hb_eq,hB_sp]) (by rw [hc_eq,hC_sp]) hbpos hcpos hbsum hcsum (by omega)
     (w₁ := 2) (s₁ := _a Lb (k+1)+2 - q)
     (by omega) (by omega) hv3 (by omega) (by omega) (by omega) (by omega) (by omega)
     (Multiset.card_pos.mp (by omega)) hg1

private lemma _cc {d : ℕ} {A B C : Multiset ℕ}
   (hA : Branch d A) (hB : Branch d B) (hC : Branch d C)
   (hA4 : 4≤ A.card) (hB4 : 4≤ B.card) (hC4 : 4≤ C.card)
   (hsum : A.card+B.card+C.card=d+2)
   (hA_ge_min : B.card≤ A.card∨C.card≤ A.card)
   (hAr2 : (A.filter (2≤ ·)).card=2) (h2nA : 2 ∉ A)
   (_h1B : 1 ∈ B) (h1nC : 1 ∉ C) (hb1 : 2≤ B.count 1)
   (hB3 : ∃ x ∈ B,3≤ x) (hC3 : ∃ y ∈ C,3≤ y)
   (h3A : 3 ∈ A→ 2 ∉ C)
   (hno_sp : ∀ p q : ℕ,A=p::ₘq::ₘMultiset.replicate (A.count 1) 1→ p≤ q →
     B.count 1 < p ∨ ∀ y ∈ C,y≤ p) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=A∧fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _cs hA hA4 hAr2 h2nA with ⟨p,q,s,hp3,hpq,hs2,hA_eq,hd,hA_card⟩
 have hBC_card : B.card+C.card=p+q:=by omega
 have hs_eq_cnt : A.count 1=s:=by
   have:=congrArg (Multiset.count 1) hA_eq
   simp [Multiset.count_cons_of_ne (by omega : (1 : ℕ)≠ p),
     Multiset.count_cons_of_ne (by omega : (1 : ℕ)≠ q)] at this
   exact this
 by_cases hwv33 : (∀ x ∈ B,x≤ 3)∧(∀ y ∈ C,y≤ 3)
 · rw [hA_eq]
   exact _bZ hB hC hp3 hpq hs2 hd hBC_card (by omega) hb1 h1nC
     (fun hp => h3A (by rw [hA_eq,hp];exact Multiset.mem_cons_self _ _)) hwv33.1 hwv33.2
 · by_cases hp_eq3 : p=3
   · have h2nC : 2 ∉ C:=h3A (by rw [hA_eq,hp_eq3];exact Multiset.mem_cons_self _ _)
     have hsp3:=hno_sp p q (by rw [hs_eq_cnt];exact hA_eq) hpq
     rw [hp_eq3] at hA_eq hpq hd hBC_card hsp3;rw [hA_eq];exact _c6 hB hC hpq hs2 hd hBC_card hB4 hC4 hb1 h1nC h2nC hB3 hC3 hsp3
   · have hp4 : 4≤ p:=by omega
     have hge4 : (∃ x ∈ B,4≤ x)∨(∃ y ∈ C,4≤ y):=by
       push Not at hwv33
       by_cases hb4 : ∃ x ∈ B,4≤ x
       · exact Or.inl hb4
       · push Not at hb4
         rcases hwv33 (fun x hx => by have:=hb4 x hx;omega) with ⟨y,hy,hy4⟩
         exact Or.inr ⟨y,hy,by omega⟩
     have hB_ne : B≠ 0:=Multiset.card_pos.mp (by omega)
     have hC_ne : C≠ 0:=Multiset.card_pos.mp (by omega)
     rcases _a0 hB_ne with ⟨w,hw_mem,hw_max⟩;rcases _a0 hC_ne with ⟨v,hv_mem,hv_max⟩
     have hw3 : 3≤ w:=by rcases hB3 with ⟨x,hx,hx3⟩;exact le_trans hx3 (hw_max x hx)
     have hv3 : 3≤ v:=by rcases hC3 with ⟨y,hy,hy3⟩;exact le_trans hy3 (hv_max y hy)
     have hwv7 : 7≤ w+v:=by
       rcases hge4 with ⟨x,hx,hx4⟩ | ⟨y,hy,hy4⟩
       · have:=hw_max x hx;omega
       · have:=hv_max y hy;omega
     have h1_er_cnt : 2≤ (B.erase w).count 1:=by
       rw [Multiset.count_erase_of_ne (by omega : (1 : ℕ)≠ w)];exact hb1
     rcases _aE h1_er_cnt with ⟨b_rem,hb_rem_eq⟩
     have hb_split : B=w::ₘ1::ₘ1::ₘb_rem:=by
       rw [(cons_erase hw_mem).symm,hb_rem_eq,show Multiset.replicate 2 1=1::ₘ{1} from rfl];simp only [cons_add,singleton_add]
     let c_rem:=C.erase v;have hc_split : C=v::ₘc_rem:=(cons_erase hv_mem).symm;let Lb:=b_rem.sort (· ≤ ·);let Lc:=c_rem.sort (· ≤ ·);have hLb_coe : (Lb : Multiset ℕ)=b_rem:=Multiset.sort_eq b_rem (· ≤ ·);have hLc_coe : (Lc : Multiset ℕ)=c_rem:=Multiset.sort_eq c_rem (· ≤ ·)
     have hb_eq : B=w::ₘ1::ₘ1::ₘ(Lb : Multiset ℕ):=by rw [hLb_coe];exact hb_split
     have hc_eq : C=v::ₘ(Lc : Multiset ℕ):=by rw [hLc_coe];exact hc_split
     have hLb_sort : Lb.Pairwise (· ≤ ·):=Multiset.pairwise_sort b_rem (· ≤ ·);have hLc_sort : Lc.Pairwise (· ≤ ·):=Multiset.pairwise_sort c_rem (· ≤ ·)
     have hLb_lo : ∀ x ∈ Lb,1≤ x:=fun x hx =>
       hB.1 x (by rw [hb_eq];simp [hx])
     have hLb_hi : ∀ x ∈ Lb,x≤ w:=fun x hx =>
       hw_max x (by rw [hb_eq];simp [hx])
     have hLc_lo : ∀ y ∈ Lc,2≤ y:=fun y hy => by
       have hm : y ∈ C:=by rw [hc_eq];simp [hy]
       have h1:=hC.1 y hm;have hne : y≠ 1:=fun h => h1nC (h ▸ hm);omega
     have hLc_hi : ∀ y ∈ Lc,y≤ v:=fun y hy =>
       hv_max y (by rw [hc_eq];simp [hy])
     have hb_card : B.card=Lb.length+3:=by have:=congrArg Multiset.card hb_eq;simp at this;omega
     have hc_card : C.card=Lc.length+1:=by have:=congrArg Multiset.card hc_eq;simp at this;omega
     have hBC : Lb.length+Lc.length=p+q - 4:=by omega
     have hSB : Lb.sum+w+2=p+q+s:=by
       have:=congrArg Multiset.sum hb_eq;simp [hB.2] at this;omega
     have hSC : Lc.sum+v=p+q+s:=by
       have:=congrArg Multiset.sum hc_eq;simp [hC.2] at this;omega
     rcases _bX hp4 hpq hs2 hw3 hv3 hwv7 hBC hSB hSC
         hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi with
       ⟨k₀,hk0_lo,hk0_hi,hk0_v⟩ | ⟨k,hk_lo,hk_hi,hU1,hU2,hL3_f,hU3_f⟩
     · exact _c7 hA_eq hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hB.1 hC.1 hB.2.1 hC.2.1
         hBC hSB hSC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi hk0_lo hk0_hi hk0_v
     · exact _bK hA_eq hC.2.2.2 hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq
         hB.1 hC.1 hB.2.1 hC.2.1 hBC hSB hSC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi
         (by omega) (by omega) (by omega) hU1 hU2 hL3_f hU3_f

private lemma solution_main :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4:=by
 intro d _ a b c ha hb hc ha4 hab hbc hsum _ hra4 _ _ _ _ _ _ ha3 hb3 hc3 hH4 _ _ _ _;rcases hH4 with ⟨A,B,C,htrip,hAr2,h2nA,h1B,h1nC,hb1,_,h3A,hno_sp⟩
 have hmem_abc : ∀ M,M ∈ ({a,b,c} : Multiset (Multiset ℕ)) →
     Branch d M∧4≤ M.card∧(∃ x ∈ M,3≤ x):=by
   intro M hM
   rcases (by simpa using hM : M=a∨M=b∨M=c) with rfl | rfl | rfl
   · exact ⟨ha,ha4,ha3⟩
   · exact ⟨hb,le_trans ha4 hab,hb3⟩
   · exact ⟨hc,le_trans (le_trans ha4 hab) hbc,hc3⟩
 have hA_info:=hmem_abc A (by rw [← htrip];exact Multiset.mem_cons_self _ _)
 have hB_info:=hmem_abc B (by rw [← htrip];exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
 have hC_info:=hmem_abc C (by rw [← htrip];exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))
 have hsum_ABC : A.card+B.card+C.card=d+2:=by
   have:=congrArg (fun S : Multiset (Multiset ℕ) => (S.map Multiset.card).sum) htrip
   simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,
     Multiset.sum_cons,Multiset.sum_singleton] at this
   omega
 have hA_ne_a : A≠ a:=by
   intro hEq;rw [hEq] at hAr2;omega
 have hA_ge_min : B.card≤ A.card∨C.card≤ A.card:=by
   have ha_in : a ∈ ({A,B,C} : Multiset (Multiset ℕ)):=by rw [htrip];exact Multiset.mem_cons_self _ _
   rcases (by simpa using ha_in : a=A∨a=B∨a=C) with h | h | h
   · exact absurd h.symm hA_ne_a
   · left;rw [← h]
     have hA_in : A ∈ ({a,b,c} : Multiset (Multiset ℕ)):=by rw [← htrip];exact Multiset.mem_cons_self _ _
     rcases (by simpa using hA_in : A=a∨A=b∨A=c) with rfl | rfl | rfl <;> omega
   · right;rw [← h]
     have hA_in : A ∈ ({a,b,c} : Multiset (Multiset ℕ)):=by rw [← htrip];exact Multiset.mem_cons_self _ _
     rcases (by simpa using hA_in : A=a∨A=b∨A=c) with rfl | rfl | rfl <;> omega
 exact _bx htrip
   (_cc hA_info.1 hB_info.1 hC_info.1 hA_info.2.1 hB_info.2.1 hC_info.2.1
     hsum_ABC hA_ge_min hAr2 h2nA h1B h1nC hb1 hB_info.2.2 hC_info.2.2 h3A hno_sp)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 :=
 OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4.solution_main
