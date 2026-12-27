import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Proof of H3.R1.H1.R1.H1.R1.H2 (genus-0 r=2 triple-1, w >= 3 and v >= 3)
-- Credit: @pokemonlover1234
--
-- Proves all genus-0 r = 2 triple-1 covers (3 <= p <= q, 5 <= q, 3 <= s) where both
-- non-r2 partitions have max part >= 3 (w >= 3 and v >= 3), across three complete
-- base-map-free regimes:
-- 1. General large-max (w + v >= 7, not both all-equal-plus-one): Dual-Orientation
-- 3-Interval 1D Helly for 3 <= p <= q + Discrete IVT + 2-vertex edge gluing.
-- 2. All-equal-plus-one (B = {w^m, 1}, C = {v^n, 1}, w >= v >= 3): closed-form
-- 2-vertex edge gluing when (W + V) does not divide (q - 1); universal 3-cycle +
-- swap conjugation gluing of two digon units into HasTwoFaceBC when (W + V) | (q - 1).
-- 3. Small-max (w = v = 3): explicit d_2 = 3 / base_7_33 gluing for p = 3, 1D-Helly
-- gluing onto base_7_33 for {1, 3} with Odd p and Odd q, closed-form mod-5 / Helly
-- for {3, 2^n, 1}, and 3-interval 1D Helly on minSum123/maxSum123 otherwise.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (add_cons card_add card_cons card_eq_one card_replicate card_zero coe_card cons_add cons_erase cons_ne_zero cons_swap count_add count_eq_zero count_pos count_replicate exists_mem_of_ne_zero gcd_dvd le_sum_of_mem mem_add mem_coe mem_erase_of_ne mem_replicate pair_comm replicate_add replicate_succ replicate_zero singleton_add sum_add sum_coe sum_replicate)
open List (getElem_mem getElem_of_mem length_cons length_drop length_take sum_append)
open Finset (card_bij card_product card_univ disjoint_left mem_image mem_union mem_univ)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

private lemma _aP {α β : Type*} [DecidableEq β]
   (s : Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h : f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bs {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha : g ∣ a:=hdvd a (Multiset.mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [Multiset.map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [Multiset.map_cons,Multiset.sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _ar {s : Multiset ℕ} (hs : s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,x≤ y:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmin⟩
     by_cases ham : a≤ m
     · refine ⟨a,Multiset.mem_cons_self _ _,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans ham (hmin y hyt)
     · refine ⟨m,Multiset.mem_cons_of_mem hm,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmin y hyt

private lemma _ae {s : Multiset ℕ} (hs : s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmax⟩
     by_cases hma : m≤ a
     · refine ⟨a,Multiset.mem_cons_self _ _,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m,Multiset.mem_cons_of_mem hm,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma _t {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (Multiset.mem_cons_self _ _);have ht:=ih (fun x hx => h x (Multiset.mem_cons_of_mem hx));simp only [card_cons,Multiset.sum_cons,Nat.add_mul,one_mul];omega

private lemma _ai {s : Multiset ℕ} (hs : s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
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
 have h1 : b.card * x≤ d:=hbsum ▸ _t hxb;have h2 : c.card * x≤ d:=hcsum ▸ _t hxc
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

private lemma _T {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _W {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s≠ 0:=by
 rintro rfl;simp at h

private lemma _C (s : Multiset ℕ) (a : ℕ) : s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _w (a b : ℕ) (s : Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_C,_C,cons_swap]

private lemma _c6 {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab : a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _Z {m : Multiset ℕ}
   (h2 : 2 ∈ m) {u : ℕ} (hu : u ∈ m) (hodd : Odd u) : m.gcd=1:=by
 have hd2 : m.gcd ∣ 2:=gcd_dvd h2;have hdu : m.gcd ∣ u:=gcd_dvd hu
 have hle2 : m.gcd≤ 2:=Nat.le_of_dvd (by decide) hd2
 have hne0 : m.gcd≠ 0:=by
   intro h0;rw [h0] at hd2;exact absurd (zero_dvd_iff.mp hd2) (by decide)
 have hne2 : m.gcd≠ 2:=by
   intro h2eq;rw [h2eq] at hdu;rcases hodd with ⟨t,rfl⟩;rcases hdu with ⟨r,hr⟩;omega
 omega

private lemma _aq {m : Multiset ℕ} {k : ℕ}
   (h : ∀ x ∈ m,x=k) : m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h

private lemma _al {m : Multiset ℕ}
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

private lemma _a8 {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L,a≤ x) :
   L.length * a≤ L.sum:=by
 induction L with
 | nil => simp
 | cons x t ih =>
   have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy => h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega

private lemma _aG {m : Multiset ℕ}
   (hpos : ∀ x ∈ m,0 < x) (hle3 : ∀ x ∈ m,x≤ 3) :
   m=Multiset.replicate (m.count 1) 1+Multiset.replicate (m.count 2) 2 +
     Multiset.replicate (m.count 3) 3:=by
 ext x
 simp only [count_add,count_replicate]
 by_cases h1 : x=1
 · subst h1;simp
 · by_cases h2 : x=2
   · subst h2;simp
   · by_cases h3 : x=3
     · subst h3;simp
     · simp only [Ne.symm h1,Ne.symm h2,Ne.symm h3,↓reduceIte,add_zero];rw [count_eq_zero];intro hmem;have:=hpos x hmem;have:=hle3 x hmem;omega

private def _i (n1 n2 _n3 k : ℕ) : ℕ :=
 3 * k - min k n1 - min k (n1+n2)

private def _l (_n1 n2 n3 k : ℕ) : ℕ :=
 k+min k n3+min k (n2+n3)

private lemma _aV {n1 n2 n3 k s : ℕ}
   (hk : k≤ n1+n2+n3)
   (hlo : _i n1 n2 n3 k≤ s) (hhi : s≤ _l n1 n2 n3 k)
   (hpar : 1≤ n2∨(s - k) % 2=0) :
   ∃ a1 a2 a3,a1≤ n1∧a2≤ n2∧a3≤ n3 ∧
     a1+a2+a3=k∧a1+2 * a2+3 * a3=s:=by
 unfold _i at hlo;unfold _l at hhi
 rcases hpar with hn2 | hmod
 · set Δ := s - k;set a3:=max ((Δ - n2+1) / 2) (Δ - k);set a2 := Δ - 2 * a3;set a1:=k - a2 - a3
   exact ⟨a1,a2,a3,by omega,by omega,by omega,by omega,by omega⟩
 · set Δ := s - k
   by_cases hn2 : n2=0
   · exact ⟨k - Δ / 2,0,Δ / 2,by omega,by omega,by omega,by omega,by omega⟩
   · set a3:=max ((Δ - n2+1) / 2) (Δ - k);set a2 := Δ - 2 * a3;set a1:=k - a2 - a3
     exact ⟨a1,a2,a3,by omega,by omega,by omega,by omega,by omega⟩

private lemma _a6 (n k x : ℕ) (hk : k≤ n) :
   Multiset.replicate n x=Multiset.replicate k x+Multiset.replicate (n - k) x:=by
 rw [← replicate_add,Nat.add_sub_of_le hk]

private def _ch (G : ℕ) (L : List ℕ) : Prop :=
 ∀ i (hi : i+1 < L.length),L[i+1]≤ L[i]+G

private def _r (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def _p (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma _x {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij : i≤ j) (hj : j < L.length) : L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _az {L : List ℕ} {k : ℕ} (hk : k≤ L.length) :
   (Finset.univ.filter (fun i : Fin L.length => i.val < k)).sum (fun i => L[i.val])=_r L k:=by
 classical
 induction L generalizing k with
 | nil =>
   have hk0 : k=0:=by simpa using hk
   subst hk0;simp [_r]
 | cons a t ih =>
   cases k with
   | zero => simp [_r]
   | succ k' =>
     have hk' : k'≤ t.length:=by simpa using hk
     have hih : (Finset.univ.filter (fun i : Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
         (t.take k').sum:=by
       simpa [_r] using ih hk'
     rw [_r,List.take_succ_cons,List.sum_cons,← hih]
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

private lemma _ba {L : List ℕ} {k : ℕ} (hk : k≤ L.length) :
   (Finset.univ.filter (fun i : Fin L.length => L.length - k≤ i.val)).sum (fun i => L[i.val]) =
     _p L k:=by
 classical
 have hcomp : (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k)) ∪
     (Finset.univ.filter (fun i : Fin L.length => L.length - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,Finset.mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj : Disjoint
     (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k))
     (Finset.univ.filter (fun i : Fin L.length => L.length - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [Finset.mem_filter,mem_univ,true_and] at h1 h2;omega
 have htot : (Finset.univ : Finset (Fin L.length)).sum (fun i => L[i.val])=L.sum:=by
   have h1:=_az (L:=L) (k:=L.length) le_rfl
   have h2 : Finset.univ.filter (fun i : Fin L.length => i.val < L.length)=Finset.univ:=by
     ext i;simp
   rw [h2,_r,List.take_length] at h1;exact h1
 have hsum:=Finset.sum_union hdisj (f:=fun i : Fin L.length => L[i.val])
 rw [hcomp,htot,_az (by omega : L.length - k≤ L.length)] at hsum
 have htd:=congrArg List.sum (List.take_append_drop (L.length - k) L);rw [sum_append] at htd;rw [_r] at hsum;rw [_p];omega

private lemma _aX {n k : ℕ} (hk : k≤ n) :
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

private lemma _aW {n k : ℕ} (hk : k≤ n) :
   (Finset.univ.filter (fun i : Fin n => n - k≤ i.val)).card=k:=by
 have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < n - k)) ∪
     (Finset.univ.filter (fun i : Fin n => n - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,Finset.mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj : Disjoint
     (Finset.univ.filter (fun i : Fin n => i.val < n - k))
     (Finset.univ.filter (fun i : Fin n => n - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [Finset.mem_filter,mem_univ,true_and] at h1 h2;omega
 have h:=Finset.card_union_of_disjoint hdisj
 rw [hcomp,card_univ,Fintype.card_fin,_aX (by omega : n - k≤ n)] at h
 omega

private lemma _bv {n k : ℕ} (hk : k≤ n) (S : Finset (Fin n)) (hcard : S.card=k)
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
     have:=_aW (n:=n) (k:=n - i.val) (by omega)
     have heq : n - (n - i.val)=i.val:=by omega
     rwa [heq] at this
   rw [hc2,hcard] at hc1;omega
 exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [_aW hk,hcard]))

private lemma _ao {L : List ℕ} (S : Finset (Fin L.length)) :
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

private lemma _bb {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap : _ch G L) (hk : k≤ L.length) (hAB : A≤ B)
   (hmin_le : _r L k≤ B) (hmax_ge : A≤ _p L k)
   (hstep : A≤ _r L k∨_p L k≤ B∨G≤ B - A+1) :
   ∃ s₁ s₂ : Multiset ℕ,(L : Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 classical
 rcases hstep with hlo | hhi | hG
 · let S:=Finset.univ.filter (fun i : Fin L.length => i.val < k);rcases _ao (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aX hk],by rw [hsum,_az hk];exact hlo,
     by rw [hsum,_az hk];exact hmin_le⟩
 · let S:=Finset.univ.filter (fun i : Fin L.length => L.length - k≤ i.val);rcases _ao (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aW hk],by rw [hsum,_ba hk];exact hmax_ge,
     by rw [hsum,_ba hk];exact hhi⟩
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
           have:=hmax_ge;simp [_p] at this;omega
         exact ⟨∅,rfl,by simp [hA0],by simp⟩
     | succ rem ih =>
       intro S hcard hle hrem
       by_cases hge : A≤ S.sum (fun i => L[i.val])
       · exact ⟨S,hcard,hge,hle⟩
       · have hne : S≠ Finset.univ.filter (fun i : Fin L.length => L.length - k≤ i.val):=by
           intro heq;rw [heq,_ba hk] at hge;exact hge hmax_ge
         rcases _bv hk S hcard hne with ⟨i,hi,hi_in,hj_not⟩;let j : Fin L.length:=⟨i.val+1,hi⟩;let S':=insert j (S.erase i)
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
   rcases hwalk (k * L.length) S0 (_aX hk) (by rw [_az hk];exact hmin_le) (by omega)
     with ⟨T,hTcard,hTge,hTle⟩
   rcases _ao (L:=L) T with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,hTcard],by rw [hsum];exact hTge,by rw [hsum];exact hTle⟩

private lemma _bk {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) {M : ℕ}
   (hle : ∀ x ∈ L,x≤ M) : _ch (M - 1) L:=by
 intro i hi
 have h1 : 1≤ L[i]:=hpos _ (getElem_mem (by omega))
 have h2 : L[i+1]≤ M:=hle _ (getElem_mem hi);omega

private lemma _J (L : List ℕ) {k : ℕ} (hk : k≤ L.length) :
   _r L k+_p L (L.length - k)=L.sum:=by
 rw [_r,_p,show L.length - (L.length - k)=k by omega,
   ← sum_append,List.take_append_drop]

private lemma _au {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k≤ L.length) :
   _r L k≤ _p L k:=by
 have h1 : _r L k=((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum:=by
   rw [_r]
   have ht : L.take k=(List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)):=by
     apply List.ext_getElem
     · simp [length_take,Nat.min_eq_left hk]
     · intro i h1 h2;simp
   rw [ht]
 have h2 : _p L k=((List.finRange k).map (fun i : Fin k => L[L.length - k+i.val]'(by omega))).sum:=by
   rw [_p]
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
   exact _x hsort (by omega) (by omega))

private lemma _bx {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) : L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [length_cons,List.sum_cons]
   have ha:=hpos a (by simp)
   have ht:=ih (fun x hx => hpos x (by simp [hx]))
   omega

private lemma _aL {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) {k : ℕ} (hk : k≤ L.length) :
   k≤ _p L k:=by
 have h:=_bx (L:=L.drop (L.length - k))
   (fun x hx => hpos x (List.mem_of_mem_drop hx))
 rw [length_drop] at h;rw [_p];omega

private lemma _cd {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k≤ L.length) :
   L.length * _r L k≤ k * L.sum:=by
 by_cases hk0 : k=0
 · subst hk0;simp [_r]
 · by_cases hkl : k=L.length
   · subst hkl;simp [_r]
   · set A:=L.take k;set B:=L.drop k
     have hAlen : A.length=k:=by simp [A,length_take,Nat.min_eq_left hk]
     have hBlen : B.length=L.length - k:=by simp [B,length_drop]
     have hAB : A.sum+B.sum=L.sum:=by
       rw [← sum_append,List.take_append_drop]
     have hle : ∀ a ∈ A,∀ b ∈ B,a≤ b:=by
       intro a ha b hb;rcases getElem_of_mem ha with ⟨i,hi,rfl⟩;rcases getElem_of_mem hb with ⟨j,hj,rfl⟩
       have h1 : A[i]=L[i]'(by omega):=List.getElem_take
       have h2 : B[j]=L[k+j]'(by omega):=List.getElem_drop
       rw [h1,h2]
       exact _x hsort (by omega) (by omega)
     have hmid : L[k - 1]'(by omega) ∈ A∧(∀ a ∈ A,a≤ L[k - 1]'(by omega)) ∧
         (∀ b ∈ B,L[k - 1]'(by omega)≤ b):=by
       refine ⟨?_,?_,?_⟩
       · have : A[k - 1]'(by omega)=L[k - 1]'(by omega):=List.getElem_take
         rw [← this];exact getElem_mem (by omega)
       · intro a ha;rcases getElem_of_mem ha with ⟨i,hi,rfl⟩;rw [List.getElem_take]
         exact _x hsort (by omega) (by omega)
       · intro b hb;rcases getElem_of_mem hb with ⟨j,hj,rfl⟩;rw [List.getElem_drop]
         exact _x hsort (by omega) (by omega)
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

private lemma _bN {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k≤ L.length) :
   k * L.sum≤ L.length * _p L k:=by
 have h1:=_cd hsort (show L.length - k≤ L.length by omega)
 have h2:=_J L (show L.length - k≤ L.length by omega)
 rw [show L.length - (L.length - k)=k by omega] at h2
 have hlen : L.length=(L.length - k)+k:=by omega
 nlinarith only [h1,h2,hlen]

private lemma _bC {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {k : ℕ} (hk : k < L.length) (h0 : L[0]'(by omega)≤ 2) :
   k * (L.sum - 2)≤ (L.length - 1) * _p L k:=by
 cases L with
 | nil => simp at hk
 | cons a t =>
   have ha : a≤ 2:=by simpa using h0
   have hk' : k≤ t.length:=by simpa using Nat.lt_succ_iff.mp hk
   have ht_sort : t.Pairwise (· ≤ ·):=(List.pairwise_cons.mp hsort).2
   have hmax : _p (a :: t) k=_p t k:=by
     rw [_p,_p,length_cons]
     have hpos : t.length+1 - k=(t.length - k)+1:=by omega
     rw [hpos,List.drop_succ_cons]
   rw [hmax];have h1:=_bN ht_sort hk';simp only [length_cons,List.sum_cons,Nat.add_sub_cancel]
   have hsub : a+t.sum - 2≤ t.sum:=by omega
   exact le_trans (Nat.mul_le_mul_left k hsub) h1

private lemma _an {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   (hpos : ∀ x ∈ L,1≤ x) (hgt : L.length < L.sum) {k : ℕ} (hk1 : 1≤ k) (hk : k≤ L.length) :
   k+1≤ _p L k:=by
 have hne : L≠ []:=by intro h;subst h;simp at hk1 hk;omega
 have hlast_ge2 : 2≤ L[L.length - 1]'(by omega):=by
   by_contra hle1
   have hall1 : ∀ x ∈ L,x≤ 1:=by
     intro x hx;rcases List.mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩
     have:=_x hsort (show i≤ L.length - 1 by omega) (by omega)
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
   have:=hsum_le L hall1;omega
 have hdrop : L.drop (L.length - k) =
     (L.drop (L.length - k)).dropLast ++ [L[L.length - 1]'(by omega)]:=by
   have hdne : L.drop (L.length - k)≠ []:=by
     intro h;have:=congrArg List.length h;simp [length_drop] at this;omega
   have hlast : (L.drop (L.length - k)).getLast hdne=L[L.length - 1]'(by omega):=by
     rw [List.getLast_eq_getElem];simp only [List.getElem_drop,length_drop]
     congr 1;omega
   rw [← hlast,List.dropLast_append_getLast hdne]
 have hdl_len : ((L.drop (L.length - k)).dropLast).length=k - 1:=by
   rw [List.length_dropLast,length_drop];omega
 have hdl_ge : k - 1≤ ((L.drop (L.length - k)).dropLast).sum:=by
   have hpos_dl : ∀ x ∈ (L.drop (L.length - k)).dropLast,1≤ x:=fun x hx =>
     hpos x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
   have hsum_ge : ∀ (l : List ℕ),(∀ x ∈ l,1≤ x)→ l.length≤ l.sum:=by
     intro l hl
     induction l with
     | nil => simp
     | cons a t ih =>
       simp only [List.sum_cons,length_cons]
       have:=hl a (by simp)
       have:=ih (fun x hx => hl x (by simp [hx]))
       omega
   have:=hsum_ge _ hpos_dl;omega
 rw [_p,hdrop,sum_append,List.sum_singleton];omega

private lemma _bo {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   (hpos : ∀ x ∈ L,1≤ x) {r : ℕ} (hr : r≤ L.length) :
   _r L r≤ r∨_r L r+2 * (L.length - r)≤ L.sum:=by
 by_cases hrl : r=L.length
 · subst hrl;right;rw [_r,List.take_length];omega
 have hrlt : r < L.length:=by omega
 by_cases hLr : L[r]'hrlt=1
 · left
   have htake : ∀ x ∈ L.take r,x≤ 1:=by
     intro x hx;rcases List.mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;rw [length_take,Nat.min_eq_left hr] at hi;rw [List.getElem_take]
     have:=_x hsort (show i≤ r by omega) hrlt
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
     intro x hx;rcases List.mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;rw [length_drop] at hi;rw [List.getElem_drop]
     have:=_x hsort (show r≤ r+i by omega) (by omega)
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
   have hge:=hsum2 (L.drop r) hdrop2;rw [length_drop] at hge;have hsplit:=congrArg List.sum (List.take_append_drop r L);rw [sum_append] at hsplit;rw [_r];omega

private lemma _aC {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   (hpos : ∀ x ∈ L,1≤ x) {r : ℕ} (_hr1 : 1≤ r) (hr : r < L.length) :
   _r L r≤ 2 * r∨_r L r+2 * (L.length - r)+1≤ L.sum:=by
 by_cases hLr : L[r]'hr=1
 · left
   have htake : ∀ x ∈ L.take r,x≤ 1:=by
     intro x hx;rcases List.mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩
     rw [length_take,Nat.min_eq_left (by omega)] at hi
     rw [List.getElem_take]
     have:=_x hsort (show i≤ r by omega) hr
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
   have:=hsum_le (L.take r) htake
   rw [length_take,Nat.min_eq_left (by omega)] at this
   rw [_r];omega
 · have hLr2 : 2≤ L[r]'hr:=by have:=hpos _ (getElem_mem hr);omega
   by_cases hall2 : ∀ x ∈ L.drop r,x≤ 2
   · left
     have hLr_le2 : L[r]'hr≤ 2:=hall2 _ (by
       have hmem : L[r]'hr=(L.drop r)[0]'(by simp [length_drop];omega):=by simp
       rw [hmem];exact getElem_mem _)
     have htake2 : ∀ x ∈ L.take r,x≤ 2:=by
       intro x hx;rcases List.mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩
       rw [length_take,Nat.min_eq_left (by omega)] at hi
       rw [List.getElem_take]
       have:=_x hsort (show i≤ r by omega) hr
       omega
     have hsum2 : ∀ (l : List ℕ),(∀ x ∈ l,x≤ 2)→ l.sum≤ 2 * l.length:=by
       intro l hl
       induction l with
       | nil => simp
       | cons b s ih =>
         simp only [List.sum_cons,length_cons]
         have:=hl b (by simp)
         have:=ih (fun x hx => hl x (by simp [hx]))
         omega
     have hle:=hsum2 (L.take r) htake2
     rw [length_take,Nat.min_eq_left (by omega)] at hle
     exact hle
   · right;push Not at hall2;rcases hall2 with ⟨y,hy_drop,hy3⟩
     have hdrop2 : ∀ x ∈ L.drop r,2≤ x:=by
       intro x hx;rcases List.mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;rw [length_drop] at hi;rw [List.getElem_drop]
       have:=_x hsort (show r≤ r+i by omega) (by omega)
       omega
     have hsum_strict : ∀ (l : List ℕ),(∀ x ∈ l,2≤ x)→ (∃ z ∈ l,3≤ z) →
         2 * l.length+1≤ l.sum:=by
       intro l hl ⟨z,hz,hz3⟩
       induction l with
       | nil => simp at hz
       | cons b s ih =>
         simp only [List.sum_cons,length_cons]
         have hb:=hl b (by simp)
         have hsum2 : ∀ (m : List ℕ),(∀ x ∈ m,2≤ x)→ 2 * m.length≤ m.sum:=by
           intro m hm
           induction m with
           | nil => simp
           | cons c u ihu =>
             simp only [List.sum_cons,length_cons]
             have:=hm c (by simp)
             have:=ihu (fun x hx => hm x (by simp [hx]))
             omega
         rcases List.mem_cons.mp hz with rfl | hzs
         · have:=hsum2 s (fun x hx => hl x (by simp [hx]));omega
         · have:=ih (fun x hx => hl x (by simp [hx])) hzs;omega
     have hge:=hsum_strict (L.drop r) hdrop2 ⟨y,hy_drop,by omega⟩
     rw [length_drop] at hge;have hsplit:=congrArg List.sum (List.take_append_drop r L);rw [sum_append] at hsplit;rw [_r];omega

private lemma _bf {lo hi : ℕ} (hlohi : lo≤ hi)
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

private lemma _by {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x)
   {k : ℕ} (hk : k < L.length) :
   _p L k+1≤ _p L (k+1):=by
 have hi : L.length - (k+1) < L.length:=by omega
 have hdrop : L.drop (L.length - (k+1)) =
     L[L.length - (k+1)]'hi :: L.drop (L.length - (k+1)+1) :=
   List.drop_eq_getElem_cons hi
 have hidx : L.length - (k+1)+1=L.length - k:=by omega
 simp only [_p];rw [hdrop,hidx,List.sum_cons];have h1 : 1≤ L[L.length - (k+1)]'hi:=hpos _ (getElem_mem hi);omega

private noncomputable def _a0 {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
 (_a0 p a).card

private lemma _B {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
   x ∈ _a0 p a↔p.SameCycle a x:=by
 classical
 simp [_a0]

private lemma _c2 {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   a ∈ _a0 p a :=
 _B.mpr (SameCycle.refl p a)

private lemma _bz {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : _a0 p a=_a0 p b:=by
 ext x
 simp only [_B];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _b9 {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (_a0 p a) (_a0 p b):=by
 rw [disjoint_left];intro x ha hb;exact h ((_B.mp ha).trans (_B.mp hb).symm)

private lemma _bd {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a=a) : _a0 p a={a}:=by
 ext x
 simp only [_B,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _am {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : _a0 p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_B,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _cc {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_c2 p a⟩

private lemma _u {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc : (p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2 : 2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _am hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_bd h]

private lemma _aj {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_am h]

private lemma _k {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a=oL p b:=by
 simp [oL,_bz h]

private lemma _cj {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb : _a0 p⁻¹ a=_a0 p a:=by
   ext x
   simp only [_B]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _at {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _n {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _F {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _V {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
   (hk : (p ^ k) a=b) : p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _a4 {α : Type*} (p : Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _L {α : Type*} [Fintype α] [DecidableEq α]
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_F p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb : p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_F p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1 : (p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_n p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) a=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1 : (p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_n p]
       exact _V h1
   exact _V (by rw [hstep a n hr,hn])
 have hqab : q.SameCycle a b:=by
   have hp : p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1 : q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2 : q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_n p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1 : (p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_n p]
       exact (_V h1).symm
     · intro h
       have h1 : (p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_n p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) b=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _V (by rw [hstep b n hr,hn])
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

private lemma _aF {α : Type*} [Fintype α] [DecidableEq α]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_V rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _V hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _V (by rw [hpow n,hn])

private lemma _g {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_n p]
 rw [h1]
 have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
   (_L p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_L p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _e {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_n p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_aF p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aD {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb : _a0 (swap a b * p) a=_a0 p a ∪ _a0 p b:=by
   ext x
   simp only [_B,mem_union];exact _L p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_b9 hab)]

private lemma _a1 {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb : _a0 (p * swap a b) a=_a0 p a ∪ _a0 p b:=by
   ext x
   simp only [_B,mem_union];exact _g p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_b9 hab)]

private lemma _bp {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb : _a0 (swap a b * p) x=_a0 p x:=by
   ext y
   simp only [_B];exact _aF p ha hb
 simp [oL,horb]

private lemma _O {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb : _a0 (p * swap a b) x=_a0 p x:=by
   ext y
   simp only [_B];exact _e p ha hb
 simp [oL,horb]

private def _h {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _U {m : ℕ} (p : Perm (Fin m)) : _h p 0=0:=rfl

private lemma _s {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   _h p i.succ=(p i).succ:=rfl

private lemma _br {m : ℕ} : _h (1 : Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _aQ {m : ℕ} (p q : Perm (Fin m)) : _h (p * q)=_h p * _h q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _cg {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
   _h (p ^ k)=(_h p) ^ k:=by
 induction k with
 | zero => exact _br
 | succ k ih => rw [pow_succ,pow_succ,_aQ,ih]

private lemma _A {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
   (_h p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _cg,_s] at hk;exact _V (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _V (by rw [← _cg,_s,hk])

private lemma _o {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   ¬ (_h p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_U p);exact Fin.succ_ne_zero i this.symm

private lemma _bj {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
   (_h p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv : (_h p)⁻¹ = _h p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_U]
   · rw [Perm.inv_eq_iff_eq];simp [_s]
 have hpow : ∀ n : ℤ,(_h p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _s,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_s,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _M {m : ℕ} (p : Perm (Fin m)) : oL (_h p) 0=1 :=
 (_u (_h p) 0).mpr (_U p)

private lemma _y {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   oL (_h p) i.succ=oL p i:=by
 have hbij : _a0 (_h p) i.succ=(_a0 p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_B,_o]
   · simp only [_B,mem_image,_A,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _c7 {m : ℕ} (p : Perm (Fin m)) :
   (_h p).cycleType=p.cycleType:=by
 let f : Fin m ≃ {x : Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h : _h p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_U]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0 : Fin (m+1))) (by simp)
   · rw [_s]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _Q {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (_h p * swap u.succ (0 : Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t : Perm (Fin (m+1)):=swap u.succ 0;let q : Perm (Fin (m+1)):=_h p * t
 have hq0 : q 0=(p u).succ:=by simp [q,t,_s]
 have hqu : q u.succ=0:=by simp [q,t,_U]
 have hqne : ∀ i : Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_s]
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
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_n] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _ah {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (swap u.succ (0 : Fin (m+1)) * _h p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq : (swap u.succ (0 : Fin (m+1)) * _h p)⁻¹ = _h p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _a4,hinv_eq,_Q,_a4]

private def _d {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _R {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
   _d p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_d]

private lemma _X {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
   _d p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_d]

private lemma _b6 {d₁ d₂ : ℕ} :
   _d (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_d]

private lemma _aO {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _d (p₁ * q₁) (p₂ * q₂)=_d p₁ p₂ * _d q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_d]

private lemma _aN {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_d p₁ p₂)⁻¹ = _d p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _aO,mul_inv_cancel,mul_inv_cancel,_b6])).symm

private lemma _aZ {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i : Fin d₁) :
   (_d p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_R,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _aN,_R,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bt {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j : Fin d₂) :
   (_d p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_X,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _aN,_X,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _aB {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₁) :
   (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aZ] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aZ p₁ p₂ k a⟩

private lemma _aU {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₂) :
   (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bt] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bt p₁ p₂ k a⟩

private lemma _m {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a : Fin d₁) (b : Fin d₂) :
   ¬ (_d p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_aZ] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _ab {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
   oL (_d p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h : _a0 (_d p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_a0 p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_B,mem_image,_aB];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_B,mem_image];constructor
     · intro hsc;exact absurd hsc (_m p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _ad {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
   oL (_d p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h : _a0 (_d p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_a0 p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_B,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_m p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_B,mem_image,_aU];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _aw {d : ℕ} (p q : Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _H {d : ℕ} (p : Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _ac {d d' : ℕ} (h : d=d') {a b c : Multiset ℕ}
   (hr : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _E {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z=1) :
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

private lemma _aT {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z=1) :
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

private lemma _ak {d : ℕ} {a b c : Multiset ℕ}
   (h : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_H,hx],by rw [_H,hz],
   by rw [_H,hy],?_,?_⟩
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

private lemma _a7 {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne : a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_n p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_n p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab : ca.Disjoint cb:=by
   intro x
   by_cases hx : p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_n p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_n p]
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
 have horb_q : _a0 q a=_a0 p a ∪ _a0 p b:=by
   ext x
   simp only [_B,mem_union];exact _L p hab x
 have hqa_ne : q a≠ a:=by
   intro h;have hqab : q.SameCycle a b:=(_L p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc : qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card : qa.support.card=oL p a+oL p b:=by
   rw [← _am hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_b9 hab)]
   rfl
 have hdisj_qar : qa.Disjoint r:=by
   intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_L p hab x).mp h))
 have hq_eq : q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · have hrx : r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx : q.SameCycle a x:=(_L p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx : r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_L p hab (p x)).mp h with h1 | h2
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
   · have h1 : p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2 : oL p u=1:=(_u p u).mpr hu;simp [hu,h1,h2]
   · have h1 : (p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2 : oL p u=(p.cycleOf u).support.card:=_aj hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_at q;have hple:=_at p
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

private lemma _v {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_aw];exact _a7 p hab

private lemma _aS {m : ℕ} {p : Perm (Fin m)}
   (hp : fullCycleType p={m}) (u : Fin m) : oL p u=m:=by
 have hpos : 0 < m:=Fin.pos u
 by_cases hm1 : m=1
 · subst hm1;have hpu : p u=u:=Subsingleton.elim _ _;exact (_u p u).mpr hpu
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
   have horb : _a0 p u=Finset.univ:=by
     ext x
     simp only [_B,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _aH {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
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
   · have hou : oL p u=1:=(_u p u).mpr hpu
     have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x=x)).card:=by
       rw [← hcnt,h,hou];simp
     obtain ⟨v,hv_mem,hvu⟩:=Finset.exists_mem_ne hge2 u;simp only [Finset.mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hvu (hsc.eq_of_left hpu).symm,(_u p v).mpr hv_mem⟩
   · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x=x)).card:=by
       rw [← hcnt,h];simp only [Multiset.count_cons]
       split_ifs <;> omega
     obtain ⟨v,hv_mem⟩:=Finset.card_pos.mp hge1;simp only [Finset.mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem),(_u p v).mpr hv_mem⟩
 · have hk_pos : 0 < k:=by
     have hmem : k ∈ fullCycleType p:=by rw [h];simp
     simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,rfl⟩
     · have:=two_le_of_mem_cycleType hct;omega
     · omega
   have hk2 : 2≤ k:=by omega
   have hct_count : ∀ x,2≤ x→ (fullCycleType p).count x=p.cycleType.count x:=by
     intro x hx
     have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x=0 :=
       count_eq_zero.mpr (fun hm => by
         have:=(mem_replicate.mp hm).2;omega)
     simp [fullCycleType,count_add,hrep]
   have hct_def : p.cycleType=p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
     Equiv.Perm.cycleType_def p
   by_cases hkeq : oL p u=k
   · have hpu : p u≠ u:=fun h1 => by have:=(_u p u).mpr h1;omega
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
     · rw [_aj hpv,hcv,hc_mem.2]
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
     have hov : oL p v=k:=by rw [_aj hpv,hcv,hc_card]
     exact ⟨v,fun hsc => hkeq (by rw [_k hsc,hov]),hov⟩

private lemma _G {m : ℕ} (p : Perm (Fin m)) :
   fullCycleType (_h p)=fullCycleType p+{1}:=by
 have hle:=_at p;simp only [fullCycleType,_c7]
 have hsub : m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _N {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_cc p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u : Fin d => oL p u=1)).card
   have hct : (fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0 : p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt : Finset.univ.filter (fun u : Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_u,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct : (fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1 : 1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aP];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi : Finset.univ.filter (fun u : Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [Finset.mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne : p u≠ u:=fun hfix => by rw [(_u p u).mpr hfix] at ho;omega
       have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _aj hu_ne];exact ho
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
       rw [_aj hu_ne,hc_eq,hc_card]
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
   subst hm0;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
   rw [← _N];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(Finset.mem_filter.mp hu).2⟩

private lemma _b5 {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← count_pos];have h1:=_N p (oL p u)
 have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v=oL p u):=by simp
 have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _c3 {d : ℕ} {a : Multiset ℕ} (ha : Branch d a)
   (hr2 : (a.filter (2≤ ·)).card=2) :
   ∃ p q : ℕ,2≤ p∧p≤ q∧a=p::ₘq::ₘMultiset.replicate (a.count 1) 1:=by
 have hne : a.filter (2≤ ·)≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _ar hne with ⟨p,hp_f,hp_le⟩
 have her_card : ((a.filter (2≤ ·)).erase p).card=1:=by
   rw [Multiset.card_erase_of_mem hp_f,hr2];rfl
 rcases card_eq_one.mp her_card with ⟨q,hq_er⟩
 have hfilt_eq : a.filter (2≤ ·)=p::ₘ{q}:=by
   rw [← cons_erase hp_f,hq_er]
 have hq_f : q ∈ a.filter (2≤ ·):=by rw [hfilt_eq];simp
 have ha_lt2 : a.filter (fun x => ¬ 2≤ x)=Multiset.replicate (a.count 1) 1:=by
   ext x;rw [Multiset.count_filter,count_replicate]
   by_cases hx1 : x=1
   · subst hx1;simp
   · simp only [if_neg (Ne.symm hx1)]
     split_ifs with h
     · rfl
     · exact count_eq_zero.mpr (fun hm => by have:=ha.1 x hm;omega)
 refine ⟨p,q,(Multiset.mem_filter.mp hp_f).2,hp_le q hq_f,?_⟩;have h1:=Multiset.filter_add_not (2≤ ·) a;rw [hfilt_eq,ha_lt2] at h1
 conv_lhs => rw [← h1]
 simp only [← singleton_add];abel

private lemma _aI {d : ℕ} {a b c : Multiset ℕ}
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

private lemma _I {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_d p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm : m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p : Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType hct;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_N,_N,_N]
   have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (_d p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_ab]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_ad]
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

private lemma _aY {d₁ d₂ : ℕ}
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
     · subst ha;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_X y₁ y₂ u₂).symm
     · have hne1 : finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2 : finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_R]
   | inr b =>
     simp only [Perm.mul_apply,_X]
     by_cases hb : b=u₂
     · subst hb;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_R y₁ y₂ u₁).symm
     · have hne1 : finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2 : finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_X]
 calc (_d x₁ x₂ * swap j₁ j₂) * (_d y₁ y₂ * swap i₁ i₂) * _d z₁ z₂
     = _d x₁ x₂ * (swap j₁ j₂ * _d y₁ y₂) * swap i₁ i₂ * _d z₁ z₂ := by group
   _=_d x₁ x₂ * (_d y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _d z₁ z₂ := by rw [hcomm]
   _=_d x₁ x₂ * _d y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _d z₁ z₂ := by group
   _=_d x₁ x₂ * _d y₁ y₂ * _d z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_d (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_aO,_aO]
   _=1:=by rw [hxyz₁,hxyz₂,_b6]

private lemma _aM {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_d x₁ x₂ * swap j₁ j₂) (_d y₁ y₂ * swap i₁ i₂) (_d z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_aY hxyz₁ hxyz₂ u₁ u₂;rw [_E hxyz'];set y':=_d y₁ y₂ * swap i₁ i₂;set z':=_d z₁ z₂;set G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem : y' ∈ G:=subset_closure (by simp)
 have hz'_mem : z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _m y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b : Fin (d₁ + d₂),(_d y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc : y'.SameCycle a b:=by
     by_cases ha1 : (_d y₁ y₂).SameCycle i₁ a
     · have hb1 : (_d y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_g (_d y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_g (_d y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2 : (_d y₁ y₂).SameCycle i₂ a
       · have hb2 : (_d y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_g (_d y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_g (_d y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_e (_d y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b : Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_E hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aB y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_R z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_n] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b : Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_E hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aU y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_X z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_n] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _d y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_X]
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

private lemma _ci {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let ty:=swap (y u).succ (0 : Fin (m+1));let x':=_h x * ty;let y':=_h y * t;let z':=_h z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e : Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,oL z' e.succ=oL z e∧(∀ f : Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj : _h y * t=ty * _h y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_U,_s]
   · by_cases hi : i=u
     · subst hi;simp [t,ty,_U,_s]
     · have hne1 : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2 : (y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_s,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=_h x * ty * (_h y * t) * _h z:=rfl
     _=_h x * ty * (ty * _h y) * _h z:=by rw [hty_conj]
     _=_h x * (ty * ty) * _h y * _h z:=by group
     _=_h x * _h y * _h z:=by simp [ty]
     _=_h (x * y * z):=by rw [← _aQ,← _aQ]
     _=1:=by rw [hxyz,_br]
 have htr' : Transitive x' y' z':=by
   rw [_E hmul];have htr_yz:=(_E hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0y : y' 0=(y u).succ:=by simp [y',t,_s]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau : a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_U,_s]⟩
     · have hne : a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_s]⟩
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
       rw [← h',_F g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_h x).SameCycle (y u).succ 0:=_o x (y u);have hny : ¬ (_h y).SameCycle u.succ 0:=_o y u
 have hfx : fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_v (_h x) hnx;rw [_G,_y,_M] at h;have hpair : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_v (_h y) hny;rw [_G,_y,_M] at h;have hpair : ({oL y u,1} : Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz : fullCycleType z'=fullCycleType z+{1}:=_G z
 have hy_sc0 : y'.SameCycle u.succ 0 :=
   (_g (_h y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0=oL y u+1:=by
   rw [← _k hy_sc0,_a1 (_h y) hny,_y,_M]
 have hoL_z0 : oL z' 0=1:=_M z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_h y).SameCycle u.succ e.succ:=fun h =>
     hne ((_A y u e).mp h)
   have h2 : ¬ (_h y).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _o y e h.symm
   refine ⟨by rw [_O (_h y) h1 h2,_y],fun hsc => ?_⟩
   rcases (_g (_h y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_h y).SameCycle u.succ e.succ:=(_A y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (_g (_h y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _k hsc,_a1 (_h y) hny,_y,_M,
     _k hse]
 · intro e;exact ⟨_y z e,fun f => _A z e f⟩

private lemma _bI {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let ty:=swap (y u).succ (0 : Fin (m+1));let x':=_h x * ty;let y':=_h y;let z':=t * _h z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e : Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,oL y' e.succ=oL y e∧(∀ f : Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj : ty * _h y=_h y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_U,_s]
   · by_cases hi : i=u
     · subst hi;simp [t,ty,_U,_s]
     · have hne1 : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2 : (y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_s,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=_h x * (ty * _h y) * (t * _h z):=by simp [x',y',z',mul_assoc]
     _=_h x * (_h y * t) * (t * _h z):=by rw [hty_conj]
     _=_h x * _h y * (t * t) * _h z:=by group
     _=_h x * _h y * _h z:=by simp [t]
     _=_h (x * y * z):=by rw [← _aQ,← _aQ]
     _=1:=by rw [hxyz,_br]
 have htr' : Transitive x' y' z':=by
   rw [_E hmul];have htr_yz:=(_E hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : z' 0=u.succ:=by simp [z',t,_U]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz : z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_s,_U,haz]⟩
     · have hne : (z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_s,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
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
       rw [← h',_F g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_h x).SameCycle (y u).succ 0:=_o x (y u);have hnz : ¬ (_h z).SameCycle u.succ 0:=_o z u
 have hfx : fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_v (_h x) hnx;rw [_G,_y,_M] at h;have hpair : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy : fullCycleType y'=fullCycleType y+{1}:=_G y
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_a7 (_h z) hnz;rw [_G,_y,_M] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0 : z'.SameCycle u.succ 0 :=
   (_L (_h z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0=1:=_M y
 have hoL_z0 : oL z' 0=oL z u+1:=by
   rw [← _k hz_sc0,_aD (_h z) hnz,_y,_M]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_h z).SameCycle u.succ e.succ:=fun h =>
     hne ((_A z u e).mp h)
   have h2 : ¬ (_h z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _o z e h.symm
   refine ⟨by rw [_bp (_h z) h1 h2,_y],fun hsc => ?_⟩
   rcases (_L (_h z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_h z).SameCycle u.succ e.succ:=(_A z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_L (_h z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _k hsc,_aD (_h z) hnz,_y,_M,
     _k hse]
 · intro e;exact ⟨_y y e,fun f => _A y e f⟩

private lemma _ca {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let x':=t * _h x * t;let y':=t * _h y;let z':=_h z * t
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
   calc x' * y' * z'=t * _h x * (t * t) * _h y * _h z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_h x * _h y * _h z) * t:=by simp [t,mul_assoc]
     _=t * _h (x * y * z) * t:=by rw [← _aQ,← _aQ]
     _=1:=by rw [hxyz,_br,mul_one];simp [t]
 have htr' : Transitive x' y' z':=by
   rw [_E hmul];have htr_yz:=(_E hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : y' 0=u.succ:=by simp [y',t,_U]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay : y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_s,_U,hay]⟩
       · have hne : (y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_s,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau : a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_U,_s]⟩
       · have hne : a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_s]⟩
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
       rw [← h',_F g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_h y).SameCycle u.succ 0:=_o y u;have hnz : ¬ (_h z).SameCycle u.succ 0:=_o z u
 have hfx : fullCycleType x'=fullCycleType x+{1}:=by
   have htinv : t=t⁻¹ := by simp [t]
   rw [show x'=t * _h x * t⁻¹ by rw [← htinv],_aw,_G]
 have hfy : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_a7 (_h y) hny;rw [_G,_y,_M] at h;have hpair : ({oL y u,1} : Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_v (_h z) hnz;rw [_G,_y,_M] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_h y).SameCycle u.succ e.succ:=fun h =>
     hne ((_A y u e).mp h)
   have h2 : ¬ (_h y).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _o y e h.symm
   refine ⟨by rw [_bp (_h y) h1 h2,_y],fun hsc => ?_⟩
   rcases (_L (_h y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_h y).SameCycle u.succ e.succ:=(_A y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (_L (_h y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _k hsc,_aD (_h y) hny,_y,_M,
     _k hse]
 · intro e hne
   have h1 : ¬ (_h z).SameCycle u.succ e.succ:=fun h =>
     hne ((_A z u e).mp h)
   have h2 : ¬ (_h z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _o z e h.symm
   refine ⟨by rw [_O (_h z) h1 h2,_y],fun hsc => ?_⟩
   rcases (_g (_h z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_h z).SameCycle u.succ e.succ:=(_A z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_g (_h z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _k hsc,_a1 (_h z) hnz,_y,_M,
     _k hse]

private def _D (d : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (g : Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u : Fin d,∃ w : Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u : Fin d,∃ w : Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _a9 {d d' : ℕ} (h : d=d') {b c : Multiset ℕ}
   (ht : _D d b c) : _D d' b c:=by
 subst h;exact ht

private lemma _aa {d : ℕ} {b c : Multiset ℕ}
   (ht : _D d b c) : _D d c b:=by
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
   intro w;rw [_a4,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv : oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_B];exact _a4 x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_H,hfx,add_comm]
 · rw [_H,hfz]
 · rw [_H,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_a4 z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_a4 y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bO : _D 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_bd (rfl : (1 : Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _bP (r : ℕ) :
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
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _ca hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0 : Fin (d+r+1));let x':=t * _h x * t;let y':=t * _h y;let z':=_h z * t;let g':=t g.succ
   have hsc_x' : ∀ a b : Fin (d+r+1),x'.SameCycle a b↔(_h x).SameCycle (t a) (t b):=by
     intro a b
     have hconj : x'=t * _h x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _h x * t⁻¹) ^ n=t * (_h x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _h x * t⁻¹) ^ n=t * (_h x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL' : oL x' g'=k:=by
     have hcard : (_a0 x' g').card=(_a0 (_h x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_B] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_B] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_B,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_y,hgoL]
   have hfx'' : fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _h x * t)=_;rw [hfx',hfx]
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
     have h2 : t (y' e.succ)=(y e).succ:=by simp [y',t,_s]
     rw [h1,h2,_bj];exact he
   have h0_y : y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_U]⟩
   have h0_z : z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_U]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_ah y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_ah y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_Q z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_Q z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _Y {d m y0 : ℕ} {b c : Multiset ℕ}
   (hm : 1≤ m) (hmy : m < y0) (hk_le : b.card+c.card≤ d)
   (ht : _D d b ((y0 - m)::ₘc)) :
   _D (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem : y0 - m ∈ fullCycleType z:=by rw [hfz];exact Multiset.mem_cons_self _ _
 rcases _j hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL z u=y0 - m:=by rw [← _k hu_sc,hu0]
 have hxu_oL : oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _k hu_face,hgoL]
 rcases _bI hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_h x * swap (y u).succ (0 : Fin (d+1));let y1:=_h y;let z1:=swap u.succ (0 : Fin (d+1)) * _h z;let g1 : Fin (d+1):=g.succ
 have hk_eq : b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1 : oL x1 g1=b.card+c.card+1:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_Q x (y u) g (y u)).mpr hu_face;rw [_k hsc_gu];have hns : ¬ (_h x).SameCycle (y u).succ 0:=_o x (y u);have ho:=_a1 (_h x) hns;rw [_y,_M,hxu_oL,hk_eq] at ho;exact ho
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
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_Q x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_U]⟩
 have hyf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_U] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_bj y e w).mpr hw1,
       by simpa [y1,_s] using (_Q x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_U] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_ah z u e w).mpr hw1,
       by simpa [y1,_s] using (_Q x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d+1))) (g1 u1 : Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _bP (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim : d+1+(m - 1)=d+m:=by omega
 have h1m : 1+(m - 1)=m:=by omega
 have hy0m : y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq : (m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _a9 hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bV {d g : ℕ} {b c : Multiset ℕ} (_hd : 1≤ d) (hg : 1≤ g)
   (ht : _D d b c) :
   _D (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_F,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_n,hkz] }
 let Zp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_F,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_n,hkl] }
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_n]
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_n]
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
   rw [_E hXYZ'];have htr_yz:=(_E hxyz).mp htr;let G:=Subgroup.closure ({Y,Z} : Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_B] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_B,hsc_congr];exact _B.mp hv
 have hoL_Y : ∀ (e : Fin d) (k : Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb : _a0 Yp (e,k)=_a0 y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_B,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e : Fin d) (k : Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb : _a0 Zp (e,k)=_a0 z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_B,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e : Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_B,hXp_sc0] at h;exact _B.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_B,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_B.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_B.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e : Fin d) (k : Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_u Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0 : m=0
   · subst hm0
     have h1 : (fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _j h with ⟨u,hu⟩;exact (_cc _ u).ne' hu)
     have h2 : ((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,hq,h0⟩;rcases _j hq with ⟨u,hu⟩;have hq_pos : 0 < q:=hu ▸ _cc p u
       exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_N]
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
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _N]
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
         rcases _j h with ⟨u,hu⟩;exact (_cc _ u).ne' hu)
       have h2 : (fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _j h with ⟨u,hu⟩;exact (_cc _ u).ne' hu)
       rw [h1,h2]
     have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_N,count_add,mul_add,_N]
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
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_at x;omega
     rw [hsumx] at h1;simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at h1;omega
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

private lemma _aA {d xb yc : ℕ} {b c : Multiset ℕ}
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
     have hg1_pos : 0 < g1:=_ai (by simp [c1]) (fun z hz => by
       rcases mem_add.mp hz with h | h
       · exact hbpos z (Multiset.mem_of_mem_erase h)
       · rcases Multiset.mem_cons.mp h with rfl | h'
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
       have hg2_pos : 0 < g2:=_ai (by simp [c2]) (fun z hz => by
         rcases mem_add.mp hz with h | h
         · exact hbpos z (Multiset.mem_of_mem_erase h)
         · rcases Multiset.mem_cons.mp h with rfl | h'
           · omega
           · exact hcpos z (Multiset.mem_of_mem_erase h'))
       by_contra hlt;have hg2_1 : g2=1:=by omega
       rw [hg2_1,one_mul] at h2;omega
     have hg2_dvd_br : ∀ z ∈ b_rest,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
     have hg2_dvd_c2 : ∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
     have hcop : Nat.Coprime g1 g2:=by
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1 : p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2 : p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc : p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_c6 hyc_in hy2_er))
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
       apply _t;intro z hz;exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card : c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [Multiset.card_erase_of_mem hy2_er,Multiset.card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge : c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _t;intro z hz;have hz1 : z ∈ c.erase yc:=Multiset.mem_of_mem_erase hz;have hzc : z ∈ c:=Multiset.mem_of_mem_erase hz1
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

private lemma _P (n : ℕ) :
   ∀ {d : ℕ} {b c : Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _D d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _D d b c:=by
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
         subst hd1;exact _bO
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
             _t (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [Multiset.card_singleton];rw [hcr_sum] at h1
           have : 1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_aa hsub
         have hcr_le : c_rest.card+(0 : Multiset ℕ).card≤ d - c0:=by
           have:=_t (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_Y (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_aa (_a9 (d':=d) (by omega) hatt)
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
             _t (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [Multiset.card_singleton];rw [hbr_sum] at h1
           have : b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le : b_rest.card+(0 : Multiset ℕ).card≤ d - b0:=by
           have:=_t (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_Y (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_a9 (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2 : 2≤ b.card:=by omega
         have hc2 : 2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c' : Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _D d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2} : Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12 : u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'' : 2+c'.card=n:=by simpa using hn'
           have hle'' : 2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne : c'≠ 0:=Multiset.card_pos.mp (by omega)
           rcases _ae hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
           have hb1_pos : 0 < b1:=hb'pos b1 (by simp)
           have hb2_pos : 0 < b2:=hb'pos b2 (by simp)
           have hb12_sum : b1+b2=d:=by simpa using hb'sum
           by_cases hlt_max : b1 < cmax
           · set c_er:=c'.erase cmax;set c2:=(cmax - b1)::ₘc_er
             have hc2_sum : c2.sum=d - b1:=by
               have:=congrArg Multiset.sum (cons_erase hcmax_in);rw [hc'sum,Multiset.sum_cons] at this;simp only [c2,c_er,Multiset.sum_cons];omega
             have hc2_pos : ∀ z ∈ c2,0 < z:=fun z hz => by
               rcases Multiset.mem_cons.mp hz with rfl | h'
               · omega
               · exact hc'pos z (Multiset.mem_of_mem_erase h')
             have hc2_card : c2.card=c'.card:=by
               simp only [c2,card_cons,c_er,Multiset.card_erase_of_mem hcmax_in,Nat.pred_eq_sub_one];omega
             have hgd2 : ({b2}+c2).gcd * (({b2} : Multiset ℕ).card+c2.card - 1)≤ d - b1:=by
               have h1 : c2.card * ({b2}+c2).gcd≤ c2.sum :=
                 _t (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [Multiset.card_singleton];rw [hc2_sum] at h1
               have : 1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att : ({b2} : Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_t (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [Multiset.card_singleton];omega
             have hatt:=_Y (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_a9 (d':=d) (by omega) hatt
             have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _ar hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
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
             have htry_b2 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _D d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_aa hsub;have hpair_sw : ({b1,b2 - x} : Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_Y (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_aa (_a9 (d':=d) (by omega) hatt)
               have hbe : (b2::ₘ({b1} : Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x} : Multiset ℕ)+c_er).gcd;have hgd1_gt : d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos : 0 < g1:=_ai (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge : c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _t (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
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
                 have hrest:=_t (s:=c_er.erase z) (m:=g1)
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
                   rw [← hcer_sum];exact _t (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum : g2 ∣ d - x:=by
                   have h1 : g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2' : g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have : d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos : 0 < g2:=_ai (by simp) (fun z hz => by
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
               have hsub_s:=_aa hsub;have hpair_sw : ({b2,b1 - x} : Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_Y (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_aa (_a9 (d':=d) (by omega) hatt)
               have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2' : b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2' : c.card=2
           · exact _aa (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3 : 3≤ b.card:=by omega
             have hc3 : 3≤ c.card:=by omega
             rcases _ar hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _ar hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _ae hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _ae hb0 with ⟨yb,hyb_in,hyb_ge⟩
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
             · rcases _aA hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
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
                 (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h';omega;exact hcpos z (Multiset.mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega : b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_Y (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d : xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_a9 (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2 : xc≤ xb∧xc < yb:=by
                 have h1 : xb≤ yb:=hxb_le yb hyb_in;have h2 : xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle' : xb≤ xc
                 · have : yc≤ xb:=by omega
                   omega
                 · omega
               rcases _aA hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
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
                 (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h';omega;exact hbpos z (Multiset.mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega : c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_Y (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d : xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_aa (_a9 (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne : b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos : 0 < (b+c).gcd:=_ai hbc_ne hbc_pos
   have hd_pos : 1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1 : x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bs hg_pos hgb;have hdc:=_bs hg_pos hgc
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
     have hpos' : 0 < (b'+c').gcd:=_ai (by simp [b',c',hb0]) (fun y hy => by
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
   have hinf:=_bV hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _a9 (Nat.div_mul_cancel hdg) hinf

private def _f (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _b0 {d d' : ℕ} (h : d=d') {b c : Multiset ℕ} {w v : ℕ}
   (ht : _f d b c w v) : _f d' b c w v:=by
 subst h;exact ht

private lemma _b1 {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
   (ht : _f d b c w v) : _f d c b v w:=by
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
 · rw [_H,hfx,add_comm c.card b.card]
 · rw [_H,hfz]
 · rw [_H,hfy]
 · rw [_cj,hzu]
 · rw [_cj,hyu]

private lemma _bD {d₁ d₂ : ℕ}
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
         simp only [τ,swap_mul_self,mul_one,← _aO]
     _=1:=by rw [hxyz₁,hxyz₂,_b6]
 rw [_aT hxyz'];let H:=Subgroup.closure ({x',y'} : Set (Perm (Fin (d₁ + d₂))));have hx'H : x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H : y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_d y₁ y₂).SameCycle e₁ e₂ := _m y₁ y₂ u₁ u₂
 have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
   (_g (_d y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_g (_d y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _R y₁ y₂ u₁⟩)
 have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_g (_d y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _X y₁ y₂ u₂⟩))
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
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_d x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_aN,_R,_F]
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
             simp only [y',τ,mul_inv_rev,swap_inv,_aN]
           rw [hinv,Perm.mul_apply,_R,_F,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_aT hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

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
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_X]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_d x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_aN,_X,_F]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj : j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1 : finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2 : finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _d y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_X]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj : j=u₂
         · subst hj;exact hP2_u2
         · have hne1 : finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2 : finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv : y'⁻¹ = τ * _d y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_aN]
           rw [hinv,Perm.mul_apply,_X,_F,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_aT hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v : Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_F,hgbe]

private lemma _a3 {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂' : Multiset ℕ}
   (ht₁ : _f d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _f d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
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
         simp only [τ,swap_mul_self,mul_one,← _aO]
     _=1:=by rw [hxyz₁,hxyz₂,_b6]
 have htr' : Transitive x' y' z' :=
   _bD hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx' : fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_I,hfx₁,hfx₂]
   have h1 : (w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2 : (w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy' : fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_v (_d y₁ y₂) (_m y₁ y₂ u₁ u₂);rw [_ab,_ad,hyu₁,hyu₂,_I,hfy₁,hfy₂] at hmerge
   have hcancel : fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_C,
             cons_add,add_cons,_C]
   exact add_right_cancel hcancel
 have hfz' : fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_a7 (_d z₁ z₂) (_m z₁ z₂ u₁ u₂);rw [_ab,_ad,hzu₁,hzu₂,_I,hfz₁,hfz₂] at hmerge
   have hcancel : fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_C,
             cons_add,add_cons,_C]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _bi {d v : ℕ} {b_rem c_rem : Multiset ℕ}
   (hv2 : 2≤ v) (hf3 : 3≤ b_rem.card+c_rem.card+1)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum : 1+b_rem.sum=d) (hcsum : v+c_rem.sum=d)
   (hle : b_rem.card+c_rem.card+1≤ d) (h1 : 1 ∈ b_rem∨1 ∈ c_rem) :
   _f d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hbr_ne : b_rem≠ 0:=by
   intro h0;subst h0;simp at hbsum;omega
 have hd_pos : 1≤ d:=by omega
 have hgcd : (b_rem+((v - 1)::ₘc_rem)).gcd=1:=by
   apply _T;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl h1b)
   · exact mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
 have hcard_sub : b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 have hmt : _D (d - 1) b_rem ((v - 1)::ₘc_rem):=by
   apply _P (b_rem.card+((v - 1)::ₘc_rem).card) rfl hbr_ne
     (by simp) hbr_pos
   · intro y hy;rcases Multiset.mem_cons.mp hy with rfl | hyc
     · omega
     · exact hcr_pos y hyc
   · omega
   · simp only [Multiset.sum_cons];omega
   · rw [hgcd,one_mul,hcard_sub];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _j (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z : oL z₀ u₁ = v - 1:=by rw [← _k hzu₁,hu₀]
 have hoL_x : oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _k hxu₁,hgoL,hcard_sub]
 have hlift:=_bI hxyz₀ htr₀ u₁;rcases hlift with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq : fullCycleType (_h x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep : d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel : fullCycleType (_h x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_h x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card} :=
         _w _ _ _
   exact add_right_cancel hcancel
 have hfy_eq : fullCycleType (_h y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_C]
 have hfz_eq : fullCycleType (swap u₁.succ 0 * _h z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel : fullCycleType (swap u₁.succ 0 * _h z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _h z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_w _ _ _
   exact add_right_cancel hcancel
 have hdim : d - 1+1=d:=by omega
 apply _b0 hdim
 refine ⟨_h x₀ * swap (y₀ u₁).succ 0,_h y₀,swap u₁.succ 0 * _h z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq : (1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _aJ {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
   (hw2 : 2≤ w) (hv2 : 2≤ v)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum : w+b_rem.sum=d) (hcsum : v+c_rem.sum=d)
   (hle : b_rem.card+c_rem.card+1≤ d) (h1 : 1 ∈ b_rem∨1 ∈ c_rem)
   (hall1 : ∀ x ∈ b_rem,x=1) :
   _f d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 have hgcd : ((w::ₘb_rem)+(v::ₘc_rem)).gcd=1:=by
   apply _T;rcases h1 with h1b | h1c
   · exact mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
   · exact mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
 have hcard_eq : (w::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 have hmt : _D d (w::ₘb_rem) (v::ₘc_rem):=by
   apply _P ((w::ₘb_rem).card+(v::ₘc_rem).card) rfl
     (by simp) (by simp)
   · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hxb
     · omega
     · exact hbr_pos x hxb
   · intro y hy;rcases Multiset.mem_cons.mp hy with rfl | hyc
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
     intro u hsc;have hmem : oL y u ∈ w::ₘb_rem:=hfy ▸ _b5 y u;rcases Multiset.mem_cons.mp hmem with heq | hbr
     · exact absurd heq (hnone u hsc)
     · exact (_u y u).mp (hall1 _ hbr)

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
   rcases _j (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew,hew⟩;rcases ((_E hxyz).mp htr) u₀ ew with ⟨g,hg,hge⟩;have hsc_ew : z.SameCycle u₀ ew:=hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀);have h1_ew : oL y ew=1:=(_u y ew).mpr (hy_fix ew hsc_ew);omega
 rcases hex with ⟨u,hsc,hyu⟩
 exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,by rw [← _k hsc,hu₀]⟩

private lemma _bm {d : ℕ} {b_rem c_rem : Multiset ℕ}
   (hf4 : 4≤ b_rem.card+c_rem.card+1)
   (hcr_ne : c_rem≠ 0) (h1b : 1 ∈ b_rem)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hcr_pos : ∀ y ∈ c_rem,0 < y)
   (hbsum : 2+b_rem.sum=d) (hcsum : 2+c_rem.sum=d)
   (hle : b_rem.card+c_rem.card+1≤ d) :
   _f d (2::ₘb_rem) (2::ₘc_rem) 2 2:=by
 let b_sub:=b_rem.erase 1;have hb_eq : 1::ₘb_sub=b_rem:=cons_erase h1b
 have hb_card : b_sub.card+1=b_rem.card:=by
   have:=congrArg Multiset.card hb_eq;simp only [card_cons] at this;omega
 have hb_sum : 1+b_sub.sum=b_rem.sum:=by
   have:=congrArg Multiset.sum hb_eq;simp only [Multiset.sum_cons] at this;omega
 have hgcd : ((1::ₘb_sub)+c_rem).gcd=1 :=
   _T (mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
 have hcard0 : (1::ₘb_sub).card+c_rem.card - 1=b_rem.card+c_rem.card - 1:=by
   simp only [card_cons];omega
 have hmt : _D (d - 2) (1::ₘb_sub) c_rem:=by
   apply _P ((1::ₘb_sub).card+c_rem.card) rfl
     (by simp) hcr_ne
   · intro x hx;exact hbr_pos x (hb_eq ▸ hx)
   · exact hcr_pos
   · rw [hb_eq];omega
   · omega
   · rw [hgcd,one_mul,hcard0];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,hyf₀,_⟩;rcases _j (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀,hu₀⟩;rcases hyf₀ u₀ with ⟨u₁,hyu₁,hxu₁⟩
 have hoL_y1 : oL y₀ u₁ = 1:=by rw [← _k hyu₁,hu₀]
 have hy1_fix : y₀ u₁ = u₁ := (_u y₀ u₁).mp hoL_y1
 have hoL_x1 : oL x₀ (y₀ u₁)=b_rem.card+c_rem.card - 1:=by
   rw [← _k hxu₁,hgoL,hcard0]

 have hW:=_ci hxyz₀ htr₀ u₁;rcases hW with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy1_0,hz1_0,_,_,_,_⟩;let x₁ := _h x₀ * swap (y₀ u₁).succ 0;let y₁ := _h y₀ * swap u₁.succ 0;let z₁ := _h z₀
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
           {b_rem.card+c_rem.card - 1}:=_w _ _ _
   exact add_right_cancel hcancel
 have hfy₁_eq : fullCycleType y₁ = 2::ₘb_sub:=by
   change fullCycleType y₁ + {oL y₀ u₁}=fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁;rw [hoL_y1,hfy₀] at hfy₁
   have hcancel : fullCycleType y₁ + {1}=(2::ₘb_sub)+{1}:=by
     calc fullCycleType y₁ + {1}=(1::ₘb_sub)+{2}:=hfy₁
       _=(2::ₘb_sub)+{1}:=_w _ _ _
   exact add_right_cancel hcancel
 have hfz₁_eq : fullCycleType z₁ = 1::ₘc_rem:=by
   change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁;rw [hfz₁,hfz₀,_C]
 have hy1_apply0 : y₁ 0=u₁.succ:=by
   simp only [y₁,Perm.mul_apply,swap_apply_right,_s,hy1_fix]
 have hoL_x1_y10 : oL x₁ (y₁ 0)=b_rem.card+c_rem.card:=by
   rw [hy1_apply0]
   have hx1_eq : x₁ = _h x₀ * swap u₁.succ 0:=by simp only [x₁,hy1_fix]
   rw [hx1_eq,_a1 (_h x₀) (_o x₀ u₁),
     _y,_M]
   rw [hy1_fix] at hoL_x1;omega

 have hB:=_bI hxyz₁ htr₁ 0;rcases hB with ⟨hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,_,_,_,_,hz2_same,hy2_pres⟩;let x₂ := _h x₁ * swap (y₁ 0).succ 0;let y₂ := _h y₁;let z₂ := swap (0 : Fin (d - 2+1)).succ 0 * _h z₁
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
           {b_rem.card+c_rem.card}:=_w _ _ _
   exact add_right_cancel hcancel
 have hfy₂_eq : fullCycleType y₂ = 2::ₘb_rem:=by
   change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂;rw [hfy₂,hfy₁_eq,← hb_eq,_C,cons_swap]
 have hfz₂_eq : fullCycleType z₂ = 2::ₘc_rem:=by
   change fullCycleType z₂ + {oL z₁ 0}=fullCycleType z₁ + {oL z₁ 0+1} at hfz₂;rw [hz1_0,hfz₁_eq] at hfz₂
   have hcancel : fullCycleType z₂ + {1}=(2::ₘc_rem)+{1}:=by
     calc fullCycleType z₂ + {1}=(1::ₘc_rem)+{2}:=hfz₂
       _=(2::ₘc_rem)+{1}:=_w _ _ _
   exact add_right_cancel hcancel
 have hoL_y2 : oL y₂ (0 : Fin (d - 2+1)).succ=2:=by
   have:=(hy2_pres 0).1;rw [this,hy1_0,hoL_y1]
 have hoL_z2 : oL z₂ (0 : Fin (d - 2+1)).succ=2:=by
   have:=(hz2_same 0 (SameCycle.refl z₁ 0)).1;rw [this,hz1_0]
 have hdim : d - 2+1+1=d:=by omega
 apply _b0 hdim;refine ⟨x₂,y₂,z₂,(0 : Fin (d - 2+1)).succ,hxyz₂,htr₂,?_,hfy₂_eq,hfz₂_eq,hoL_y2,hoL_z2⟩
 have hcard_eq : (2::ₘb_rem).card+(2::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 2+1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx₂_eq

private lemma _q :
   ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
   3≤ b_rem.card+c_rem.card+1 →
   1≤ w→ 1≤ v→ 3≤ w+v →
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c_rem,0 < y) →
   w+b_rem.sum=d→ v+c_rem.sum=d →
   b_rem.card+c_rem.card+1≤ d →
   (1 ∈ b_rem∨1 ∈ c_rem) →
   _f d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hw_one : w=1
   · subst hw_one
     exact _bi (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
   by_cases hv_one : v=1
   · subst hv_one
     exact _b1 (_bi (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm)
   have hw2 : 2≤ w:=by omega
   have hv2 : 2≤ v:=by omega
   by_cases hall_b : ∀ x ∈ b_rem,x=1
   · exact _aJ hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
   by_cases hall_c : ∀ y ∈ c_rem,y=1
   · exact _b1 (_aJ hv2 hw2 hcr_pos hbr_pos hcsum hbsum
       (by omega) h1.symm hall_c)
   push Not at hall_b hall_c;rcases hall_b with ⟨x_big,hx_big_mem,hx_big_ne1⟩;rcases hall_c with ⟨y_big,hy_big_mem,hy_big_ne1⟩
   have hx_big2 : 2≤ x_big:=by have:=hbr_pos x_big hx_big_mem;omega
   have hy_big2 : 2≤ y_big:=by have:=hcr_pos y_big hy_big_mem;omega
   have hbr_ne : b_rem≠ 0:=_W hx_big_mem;have hcr_ne : c_rem≠ 0:=_W hy_big_mem

   have hf4 : 4≤ b_rem.card+c_rem.card+1:=by
     rcases h1 with h1b | h1c
     · have hne : x_big≠ 1:=by omega
       have hmem2 : x_big ∈ b_rem.erase 1:=(mem_erase_of_ne hne).mpr hx_big_mem
       have hcb : 2≤ b_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1b);simp only [card_cons] at hce;have hcp:=Multiset.card_pos.mpr (_W hmem2);omega
       have hcc : 1≤ c_rem.card:=Multiset.card_pos.mpr hcr_ne;omega
     · have hne : y_big≠ 1:=by omega
       have hmem2 : y_big ∈ c_rem.erase 1:=(mem_erase_of_ne hne).mpr hy_big_mem
       have hcc : 2≤ c_rem.card:=by
         have hce:=congrArg Multiset.card (cons_erase h1c);simp only [card_cons] at hce;have hcp:=Multiset.card_pos.mpr (_W hmem2);omega
       have hcb : 1≤ b_rem.card:=Multiset.card_pos.mpr hbr_ne;omega
   by_cases hs_pos : b_rem.card+c_rem.card+1 < d
   ·
     by_cases hwv5 : 5≤ w+v
     ·
       have hprev : _f (d - 1) ((w - 1)::ₘb_rem) ((v - 1)::ₘc_rem) (w - 1) (v - 1) :=
         ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
           (by omega) (by omega) (by omega) h1
       rcases hprev with ⟨x₀,y₀,z₀,u₀,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu₀,hzu₀⟩;have hA:=_ca hxyz₀ htr₀ u₀;rcases hA with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,hy1_same,_,hz1_same⟩
       have hcard0 : ((w - 1)::ₘb_rem).card+((v - 1)::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hcard1 : (w::ₘb_rem).card+(v::ₘc_rem).card - 1 =
           b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
       have hfx_eq : fullCycleType (swap u₀.succ 0 * _h x₀ * swap u₀.succ 0) =
           (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
         rw [hfx₁,hfx₀,hcard0]
         have hrep : d - (b_rem.card+c_rem.card+1)=(d - 1 - (b_rem.card+c_rem.card+1))+1:=by omega
         rw [hrep,replicate_add,Multiset.replicate_one,cons_add]
       have hfy_eq : fullCycleType (swap u₀.succ 0 * _h y₀)=w::ₘb_rem:=by
         rw [hyu₀,hfy₀,show w - 1+1=w by omega] at hfy₁
         have hcancel : fullCycleType (swap u₀.succ 0 * _h y₀)+{w - 1}=(w::ₘb_rem)+{w - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _h y₀)+{w - 1}
               = ((w - 1)::ₘb_rem)+{w}:=hfy₁
             _=(w::ₘb_rem)+{w - 1}:=_w _ _ _
         exact add_right_cancel hcancel
       have hfz_eq : fullCycleType (_h z₀ * swap u₀.succ 0)=v::ₘc_rem:=by
         rw [hzu₀,hfz₀,show v - 1+1=v by omega] at hfz₁
         have hcancel : fullCycleType (_h z₀ * swap u₀.succ 0)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
           calc fullCycleType (_h z₀ * swap u₀.succ 0)+{v - 1}
               = ((v - 1)::ₘc_rem)+{v}:=hfz₁
             _=(v::ₘc_rem)+{v - 1}:=_w _ _ _
         exact add_right_cancel hcancel
       have hdim : d - 1+1=d:=by omega
       apply _b0 hdim
       refine ⟨swap u₀.succ 0 * _h x₀ * swap u₀.succ 0,swap u₀.succ 0 * _h y₀,
         _h z₀ * swap u₀.succ 0,u₀.succ,hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · rw [hcard1,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
         exact hfx_eq
       · have:=(hy1_same u₀ (SameCycle.refl y₀ u₀)).1;rw [this,hyu₀];omega
       · have:=(hz1_same u₀ (SameCycle.refl z₀ u₀)).1;rw [this,hzu₀];omega
     ·
       have hw_eq2 : w=2:=by omega
       have hv_eq2 : v=2:=by omega
       subst hw_eq2;subst hv_eq2;rcases h1 with h1b | h1c
       · exact _bm hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
       · exact _b1 (_bm (by omega) hbr_ne h1c hcr_pos hbr_pos
           hcsum hbsum (by omega))
   ·
     have hdf : d=b_rem.card+c_rem.card+1:=by omega

     have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
         2≤ w'→ 2≤ v'→ 4≤ br.card+cr.card+1 →
         d=br.card+cr.card+1 →
         (∀ x ∈ br,0 < x)→ (∀ y ∈ cr,0 < y) →
         w'+br.sum=d→ v'+cr.sum=d →
         1 ∈ br→ (∃ y ∈ cr,2≤ y) →
         _f d (w'::ₘbr) (v'::ₘcr) w' v':=by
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
             rcases Multiset.mem_cons.mp hy with rfl | hy2
             · omega
             · exact hcr' y (Multiset.mem_of_mem_erase hy2)
           have hy1 : y≠ 1:=fun h => hno1.2 (h ▸ hy)
           omega)
         omega
       have hprev : _f (d - 1) (w'::ₘbr_sub) (v'::ₘcr_sub) w' v':=by
         apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
         · intro x hx;exact hbr' x (Multiset.mem_of_mem_erase hx)
         · intro y hy;rcases Multiset.mem_cons.mp hy with rfl | hy2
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
       rcases _aH z₀ u_edge hfz0_form with ⟨u₀,hnot_sc,hu₀⟩;have hoL_x0 : oL x₀ (y₀ u₀)=d - 1:=_aS hfx0_sing (y₀ u₀);have hB:=_bI hxyz₀ htr₀ u₀;rcases hB with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,_,_,_,hz1_other,_,hy1_pres⟩
       have hfx_eq : fullCycleType (_h x₀ * swap (y₀ u₀).succ 0)={d}:=by
         rw [hoL_x0,hfx0_sing] at hfx₁
         have hinc : d - 1+1=d:=by omega
         have hcancel : fullCycleType (_h x₀ * swap (y₀ u₀).succ 0)+{d - 1}={d}+{d - 1}:=by
           calc fullCycleType (_h x₀ * swap (y₀ u₀).succ 0)+{d - 1}
               = {d - 1}+{d - 1+1}:=hfx₁
             _={d}+{d - 1}:=by rw [hinc,add_comm]
         exact add_right_cancel hcancel
       have hfy_eq : fullCycleType (_h y₀)=w'::ₘbr:=by
         rw [hfy₁,hfy₀,← hbr_eq,_C,cons_swap]
       have hfz_eq : fullCycleType (swap u₀.succ 0 * _h z₀)=v'::ₘcr:=by
         rw [hu₀,hfz₀,show yb - 1+1=yb by omega] at hfz₁
         have hcancel : fullCycleType (swap u₀.succ 0 * _h z₀)+{yb - 1} =
             (v'::ₘcr)+{yb - 1}:=by
           calc fullCycleType (swap u₀.succ 0 * _h z₀)+{yb - 1}
               = (v'::ₘ(yb - 1)::ₘcr.erase yb)+{yb}:=hfz₁
             _=v'::ₘ(((yb - 1)::ₘcr.erase yb)+{yb}):=by rw [cons_add]
             _=v'::ₘ((yb::ₘcr.erase yb)+{yb - 1}):=by rw [_w]
             _=(v'::ₘcr)+{yb - 1}:=by rw [hcr_eq,cons_add]
         exact add_right_cancel hcancel
       have hdim : d - 1+1=d:=by omega
       apply _b0 hdim
       refine ⟨_h x₀ * swap (y₀ u₀).succ 0,_h y₀,swap u₀.succ 0 * _h z₀,u_edge.succ,
         hxyz₁,htr₁,?_,hfy_eq,hfz_eq,?_,?_⟩
       · have hcard1 : (w'::ₘbr).card+(v'::ₘcr).card - 1=d:=by
           simp only [card_cons];omega
         rw [hcard1,show d - 1+1 - d=0 by omega,replicate_zero];exact hfx_eq
       · rw [(hy1_pres u_edge).1,hyu]
       · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1,hzu]
     rcases h1 with h1b | h1c
     · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big,hy_big_mem,hy_big2⟩
     · exact _b1 (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
         hcsum hbsum h1c ⟨x_big,hx_big_mem,hx_big2⟩)

private lemma _b3 {d v : ℕ} {b_rem c_rem : Multiset ℕ}
   (hv2 : 2≤ v) (hd1 : 1≤ d) (hle : b_rem.card+c_rem.card+1≤ d)
   (hmt : _D (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _f d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub : b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _j (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z : oL z₀ u₁ = v - 1:=by rw [← _k hzu₁,hu₀]
 have hoL_x : oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _k hxu₁,hgoL,hcard_sub]
 rcases _bI hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq : fullCycleType (_h x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep : d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel : fullCycleType (_h x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_h x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_w _ _ _
   exact add_right_cancel hcancel
 have hfy_eq : fullCycleType (_h y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_C]
 have hfz_eq : fullCycleType (swap u₁.succ 0 * _h z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel : fullCycleType (swap u₁.succ 0 * _h z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _h z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_w _ _ _
   exact add_right_cancel hcancel
 have hdim : d - 1+1=d:=by omega
 apply _b0 hdim
 refine ⟨_h x₀ * swap (y₀ u₁).succ 0,_h y₀,swap u₁.succ 0 * _h z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq : (1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _b4 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
   (hw2 : 2≤ w) (hd1 : 1≤ d) (hle : b_rem.card+c_rem.card+1≤ d)
   (hmt : _D (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _f d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _b1 (_b3 hw2 hd1 (by omega) (_aa hmt))

private lemma _bY {f₁ s w v b_off c_off sb sc : ℕ}
   (hf1 : 5≤ f₁) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hbo : b_off≤ 1) (_hco : c_off≤ 1)
   (hsc_lo : f₁ ≤ sc+c_off+v - 2) (hsc_hi : sc+c_off+2≤ f₁ + s)
   (hsb_lo : f₁ + (if f₁ ≤ sc+c_off+1 then sc+c_off+1 - f₁ else 0)≤ sb+b_off+(w - 1))
   (hsb_hi : sb+b_off+1≤ f₁ + min s (sc+c_off+v - 1 - f₁)) :
   ∃ s₁ : ℕ,s₁ ≤ s ∧
     sb+b_off+1≤ f₁ + s₁ ∧ f₁ + s₁ ≤ sb+b_off+(w - 1) ∧
     sc+c_off+1≤ f₁ + s₁ ∧ f₁ + s₁ ≤ sc+c_off+(v - 1) ∧
     sb+sc+b_off+c_off+3≤ 2 * (f₁ + s₁) ∧
     2 * (f₁ + s₁)+3≤ sb+sc+b_off+c_off+w+v:=by
 let s1_lo:=if f₁ ≤ sc+c_off+1 then sc+c_off+1 - f₁ else 0;let s1_hi:=min s (sc+c_off+v - 1 - f₁)
 have hlo_hi : s1_lo+1≤ s1_hi:=by
   simp only [s1_lo,s1_hi];split_ifs <;> omega
 have hhi_le : s1_hi≤ s:=Nat.min_le_left _ _
 have hlo_c_ge : sc+c_off+1≤ f₁ + s1_lo:=by simp only [s1_lo];split_ifs <;> omega
 have hhi_c_le : f₁ + s1_hi≤ sc+c_off+(v - 1):=by simp only [s1_hi];omega
 by_cases h1 : f₁ + s1_lo≤ sb+b_off+(w - 1) ∧
     sb+b_off+1≤ f₁ + s1_lo ∧
     sb+sc+b_off+c_off+3≤ 2 * (f₁ + s1_lo)
 · refine ⟨s1_lo,by omega,h1.2.1,h1.1,hlo_c_ge,by omega,h1.2.2,by omega⟩
 · by_cases h2 : f₁ + s1_hi≤ sb+b_off+(w - 1) ∧
       sb+b_off+1≤ f₁ + s1_hi ∧
       2 * (f₁ + s1_hi)+3≤ sb+sc+b_off+c_off+w+v
   · refine ⟨s1_hi,hhi_le,h2.2.1,h2.1,by omega,hhi_c_le,by omega,h2.2.2⟩
   · by_cases h3 : sb+b_off+1≤ f₁ + (s1_lo+1)
     · refine ⟨s1_lo+1,by omega,h3,by omega,by omega,by omega,by omega,by omega⟩
     · let s1_mid:=sb+b_off+1 - f₁
       by_cases h4 : s1_mid < s1_hi
       · by_cases h5 : sb+sc+b_off+c_off+3≤ 2 * (f₁ + s1_mid)
         · refine ⟨s1_mid,by omega,by omega,by omega,by omega,by omega,h5,by omega⟩
         · refine ⟨s1_mid+1,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
       · exfalso;omega

private lemma _cb {p q s w v B C S_B S_C k j Mb Mc : ℕ}
   (hp5 : 5≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v)
   (hBC : B+C=p+q - 4) (hkj : k+j=q - 3)
   (hkB : k < B) (hjC : j < C)
   (hSB : S_B+w+1=p+q+s)
   (hSC : S_C+v+1=p+q+s)
   (hMb_mean : k * S_B≤ B * Mb)
   (hTMc : j * (S_C - 2)≤ (C - 1) * Mc)
   (hMc : Mc+v≤ q) (hMb : Mb+w≤ q+1) : False:=by
 have h1 : (k : ℤ) * (p : ℤ)≤ ((B - k : ℕ) : ℤ) * ((q : ℤ) - 2):=by
   have h1a : (k : ℤ) * (S_B : ℤ)≤ (B : ℤ) * (Mb : ℤ):=by
     have:=Nat.cast_le (α := ℤ).mpr hMb_mean;push_cast at this;exact this
   have hBsplit : (B : ℤ)=(k : ℤ)+((B - k : ℕ) : ℤ):=by omega
   have hdiff : (p : ℤ)≤ (S_B : ℤ) - (Mb : ℤ):=by omega
   have hMb_le : (Mb : ℤ)≤ (q : ℤ) - 2:=by omega
   have hk0 : (0 : ℤ)≤ k:=by omega
   have hx0 : (0 : ℤ)≤ ((B - k : ℕ) : ℤ):=by omega
   nlinarith only [h1a,hBsplit,hdiff,hMb_le,hk0,hx0]
 have h2 : (j : ℤ) * ((p : ℤ) - 1)≤ ((C - 1 - j : ℕ) : ℤ) * ((q : ℤ) - 3):=by
   have h2a : (j : ℤ) * ((S_C : ℤ) - 2)≤ ((C - 1 : ℕ) : ℤ) * (Mc : ℤ):=by
     have hcast : ((j * (S_C - 2) : ℕ) : ℤ)≤ (((C - 1) * Mc : ℕ) : ℤ):=Nat.cast_le.mpr hTMc
     push_cast at hcast
     have hsub : ((S_C - 2 : ℕ) : ℤ)=(S_C : ℤ) - 2:=by omega
     rwa [hsub] at hcast
   have hCsplit : ((C - 1 : ℕ) : ℤ)=(j : ℤ)+((C - 1 - j : ℕ) : ℤ):=by omega
   have hdiff : (p : ℤ) - 1≤ (S_C : ℤ) - 2 - (Mc : ℤ):=by omega
   have hMc_le : (Mc : ℤ)≤ (q : ℤ) - 3:=by omega
   have hj0 : (0 : ℤ)≤ j:=by omega
   have hy0 : (0 : ℤ)≤ ((C - 1 - j : ℕ) : ℤ):=by omega
   nlinarith only [h2a,hCsplit,hdiff,hMc_le,hj0,hy0]
 have hsum_kj : (k : ℤ)+(j : ℤ)=(q : ℤ) - 3:=by omega
 have hsum_xy : ((B - k : ℕ) : ℤ)+((C - 1 - j : ℕ) : ℤ)=(p : ℤ) - 2:=by omega
 have hle_ky : (q : ℤ)+(k : ℤ)+((C - 1 - j : ℕ) : ℤ)≤ (p : ℤ)+1:=by
   nlinarith only [h1,h2,hsum_kj,hsum_xy]
 have hky1 : k+(C - 1 - j)≤ 1:=by omega
 by_cases hk0 : k=0
 · have hj_eq : (j : ℤ)=(q : ℤ) - 3:=by omega
   have hy_le : ((C - 1 - j : ℕ) : ℤ)≤ 1:=by omega
   have hpz : (5 : ℤ)≤ p:=by omega
   have hqz : (5 : ℤ)≤ q:=by omega
   nlinarith only [h2,hj_eq,hy_le,hpz,hqz]
 · have hk1 : k=1:=by omega
   have hy0 : ((C - 1 - j : ℕ) : ℤ)=0:=by omega
   have hj_ge : (1 : ℤ)≤ j:=by omega
   have hpz : (5 : ℤ)≤ p:=by omega
   nlinarith only [h2,hy0,hj_ge,hpz]

private lemma _cf {p q s w v B C S_B S_C k j mb1 mc1 : ℕ}
   (hp5 : 5≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hBC : B+C=p+q - 4) (hkj : k+j=q - 3)
   (hkB : k < B) (hjC : j < C)
   (hSB : S_B+w+1=p+q+s)
   (hSC : S_C+v+1=p+q+s)
   (hweak_b : mb1≤ k+1∨mb1+2 * (B - (k+1))≤ S_B)
   (hweak_c : mc1≤ j+1∨mc1+2 * (C - (j+1))≤ S_C)
   (hdich_b : k+1 < B→ mb1≤ 2 * (k+1)∨mb1+2 * (B - (k+1))+1≤ S_B)
   (hdich_c : j+1 < C→ mc1≤ 2 * (j+1)∨mc1+2 * (C - (j+1))+1≤ S_C)
   (hmb : q+s≤ mb1+2) (hmc : q+s≤ mc1+1) : False:=by
 have hb_tail : mb1+2 * (B - (k+1))≤ S_B:=by
   rcases hweak_b with h1 | h2
   · omega
   · exact h2
 have hc_tail : mc1+2 * (C - (j+1))≤ S_C:=by
   rcases hweak_c with h1 | h2
   · omega
   · exact h2
 have hB_gap : 2 * (B - (k+1))+w≤ p+1:=by omega
 have hC_gap : 2 * (C - (j+1))+v+1≤ p+1:=by omega
 have hsum_rem : (B - (k+1))+(C - (j+1))=p - 3:=by omega
 have hwv_eq : w+v=7:=by omega
 have hB_lt : k+1 < B:=by omega
 have hC_lt : j+1 < C:=by omega
 have hmb_2k : mb1≤ 2 * (k+1):=by
   rcases hdich_b hB_lt with h1 | h2
   · exact h1
   · omega
 have hmc_2j : mc1≤ 2 * (j+1):=by
   rcases hdich_c hC_lt with h1 | h2
   · exact h1
   · omega
 omega

private def _bq (d q p s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=q::ₘp::ₘMultiset.replicate s 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=1∧oL x (y u)=p

private def _bu (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u_b u_c : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u_b=1∧oL z u_c=1 ∧
   oL x u_b=p∧oL x u_c=q ∧ ¬ x.SameCycle u_b u_c

private lemma _bq.toRealizable {d q p s : ℕ} {b c : Multiset ℕ}
   (h : _bq d q p s b c) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩;exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩

private lemma _ax {d₁ d₂ p₁ q₁ s₁ w₂ k₂ : ℕ}
   {b₁_rem b₂ c₁_rem c₂_rem : Multiset ℕ}
   (hk₂ : c₂_rem.card+1+b₂.card - 1=k₂)
   (h1 : _bu d₁ p₁ q₁ s₁ (1::ₘb₁_rem) (1::ₘc₁_rem))
   (h2 : _D d₂ (w₂ ::ₘ c₂_rem) b₂) :
   _bq (d₁ + d₂) (q₁ + k₂) p₁ (s₁ + (d₂ - k₂))
     (1::ₘ(b₁_rem+b₂)) ((w₂ + 1)::ₘ(c₁_rem+c₂_rem)):=by
 rcases h1 with ⟨x₁,y₁,z₁,u_b,u_c,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,
   hyub,hzuc,hxub,hxuc,hnx_u⟩
 rcases h2 with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hswap_alg : ∀ {d : ℕ} {x y z : Perm (Fin d)},x * y * z=1→ x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   intro d x y z h;have h1 : y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h)
   have h2 : z⁻¹ * y⁻¹ = x:=by
     have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 have hswap_tr : ∀ {d : ℕ} {x y z : Perm (Fin d)},Transitive x y z→ Transitive x⁻¹ z⁻¹ y⁻¹ := by
   intro d x y z htr i j;rcases htr i j with ⟨g,hg,hgj⟩;refine ⟨g,?_,hgj⟩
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
 have hoL_inv : ∀ {d : ℕ} (p : Perm (Fin d)) (u : Fin d),oL p⁻¹ u=oL p u:=by
   intro d p u;simp only [oL];congr 1;ext v;simp only [_B];exact _a4 p u v
 let x₁s:=x₁⁻¹;let y₁s:=z₁⁻¹;let z₁s:=y₁⁻¹;have hxyz₁s : x₁s * y₁s * z₁s=1:=hswap_alg hxyz₁;have htr₁s : Transitive x₁s y₁s z₁s:=hswap_tr htr₁
 have hfx₁s : fullCycleType x₁s=p₁ ::ₘ q₁ ::ₘ Multiset.replicate s₁ 1:=by
   rw [_H,hfx₁]
 have hfy₁s : fullCycleType y₁s=1::ₘc₁_rem:=by rw [_H,hfz₁]
 have hfz₁s : fullCycleType z₁s=1::ₘb₁_rem:=by rw [_H,hfy₁]
 have hy₁s_uc_fix : y₁s u_c=u_c:=by
   have hfix : z₁ u_c=u_c:=(_u z₁ u_c).mp hzuc;exact (z₁.symm_apply_eq).mpr hfix.symm
 have hz₁s_ub_fix : z₁s u_b=u_b:=by
   have hfix : y₁ u_b=u_b:=(_u y₁ u_b).mp hyub;exact (y₁.symm_apply_eq).mpr hfix.symm
 have hy₁s_uc : oL y₁s u_c=1:=(_u y₁s u_c).mpr hy₁s_uc_fix
 have hx₁s_uc : oL x₁s (y₁s u_c)=q₁ := by rw [hy₁s_uc_fix,hoL_inv,hxuc]
 have hk2_eq : (w₂ ::ₘ c₂_rem).card+b₂.card - 1=k₂ := by simpa using hk₂
 rw [hk2_eq] at hgoL₂ hfx₂;have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂];exact Multiset.mem_cons_self _ _
 rcases _j hw2_mem with ⟨v₂0,hv₂0⟩;rcases hyf₂ v₂0 with ⟨v₂,hyv₂_sc,hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w₂ := by rw [← _k hyv₂_sc,hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂)=k₂ := by rw [← _k hxv₂_sc,hgoL₂]
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u_c);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr v₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y₁s u_c));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (y₂ v₂));let x':=_d x₁s x₂ * swap j₁ j₂;let y':=_d y₁s y₂ * swap i₁ i₂;let z':=_d z₁s z₂;have hxyz' : x' * y' * z'=1:=_aY hxyz₁s hxyz₂ u_c v₂;have htr' : Transitive x' y' z':=_aM hxyz₁s hxyz₂ htr₁s htr₂ u_c v₂;have hnot_y : ¬ (_d y₁s y₂).SameCycle i₁ i₂ := _m y₁s y₂ u_c v₂;have hnot_x : ¬ (_d x₁s x₂).SameCycle j₁ j₂ := _m x₁s x₂ (y₁s u_c) (y₂ v₂)
 have hfy' : fullCycleType y'=(w₂ + 1)::ₘ(c₁_rem+c₂_rem):=by
   have h:=_v (_d y₁s y₂) hnot_y;rw [_I,_ab,_ad,hfy₁s,hfy₂,hy₁s_uc,hyv₂] at h
   have h2 : fullCycleType y'+({1}+{w₂}) =
       ((w₂ + 1)::ₘ(c₁_rem+c₂_rem))+({1}+{w₂}):=by
     calc fullCycleType y'+({1}+{w₂})
         = fullCycleType y'+{1,w₂}:=by rfl
       _=(1::ₘc₁_rem)+(w₂ ::ₘ c₂_rem)+{1+w₂}:=h
       _=((w₂ + 1)::ₘ(c₁_rem+c₂_rem))+({1}+{w₂}):=by
         rw [show 1+w₂ = w₂ + 1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z'=1::ₘ(b₁_rem+b₂):=by
   rw [show z'=_d z₁s z₂ from rfl,_I,hfz₁s,hfz₂];simp only [← singleton_add];abel
 have hfx' : fullCycleType x'=(q₁ + k₂)::ₘp₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1:=by
   have h:=_v (_d x₁s x₂) hnot_x;rw [_I,_ab,_ad,hfx₁s,hfx₂,hx₁s_uc,hxv₂] at h
   have h2 : fullCycleType x'+({q₁}+{k₂}) =
       ((q₁ + k₂)::ₘp₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1)+({q₁}+{k₂}):=by
     calc fullCycleType x'+({q₁}+{k₂})
         = fullCycleType x'+{q₁,k₂}:=by rfl
       _=(p₁ ::ₘ q₁ ::ₘ Multiset.replicate s₁ 1) +
           (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1)+{q₁ + k₂}:=h
       _=((q₁ + k₂)::ₘp₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1)+({q₁}+{k₂}):=by
         rw [replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 let u' : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u_b)
 have hz'_u' : z' u'=u':=by
   change _d z₁s z₂ (finSumFinEquiv (Sum.inl u_b))=u';rw [_R,hz₁s_ub_fix]
 have hnx1 : ¬ (_d x₁s x₂).SameCycle j₁ u':=by
   rw [show j₁ = finSumFinEquiv (Sum.inl u_c) by simp [j₁,hy₁s_uc_fix],_aB]
   intro hsc;exact hnx_u ((_a4 x₁ u_c u_b).mp hsc).symm
 have hnx2 : ¬ (_d x₁s x₂).SameCycle j₂ u':=fun h =>
   _m x₁s x₂ u_b (y₂ v₂) h.symm
 have hxu' : oL x' u'=p₁ := by
   rw [_O (_d x₁s x₂) hnx1 hnx2,_ab,hoL_inv,hxub]
 let x'':=x'⁻¹;let y'':=z'⁻¹;let z'':=y'⁻¹;have hy''_u' : y'' u'=u':=(z'.symm_apply_eq).mpr hz'_u'.symm
 refine ⟨x'',y'',z'',u',hswap_alg hxyz',hswap_tr htr',
   by rw [_H,hfx'],by rw [_H,hfz'],by rw [_H,hfy'],
   (_u y'' u').mpr hy''_u',?_⟩
 rw [hy''_u',hoL_inv,hxu']

private lemma _aK {d₁ d₂ q₁ p₁ s₁ w₂ k₂ : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hk₂ : b₂_rem.card+1+c₂.card - 1=k₂)
   (h1 : _bq d₁ q₁ p₁ s₁ (1::ₘb₁_rem) c₁)
   (h2 : _D d₂ (w₂ ::ₘ b₂_rem) c₂) :
   ∃ x y z : Perm (Fin (d₁ + d₂)),
     fullCycleType x=q₁ ::ₘ (p₁ + k₂)::ₘMultiset.replicate (s₁ + (d₂ - k₂)) 1 ∧
     fullCycleType y=(w₂ + 1)::ₘ(b₁_rem+b₂_rem) ∧
     fullCycleType z=c₁ + c₂ ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hxu₁⟩;rcases h2 with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hk2_eq : (w₂ ::ₘ b₂_rem).card+c₂.card - 1=k₂ := by simpa using hk₂
 rw [hk2_eq] at hgoL₂ hfx₂;have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂];exact Multiset.mem_cons_self _ _
 rcases _j hw2_mem with ⟨v₂0,hv₂0⟩;rcases hyf₂ v₂0 with ⟨v₂,hyv₂_sc,hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w₂ := by rw [← _k hyv₂_sc,hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂)=k₂ := by rw [← _k hxv₂_sc,hgoL₂]
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr v₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (y₂ v₂));let x':=_d x₁ x₂ * swap j₁ j₂;let y':=_d y₁ y₂ * swap i₁ i₂;let z':=_d z₁ z₂;have hxyz' : x' * y' * z'=1:=_aY hxyz₁ hxyz₂ u₁ v₂;have htr' : Transitive x' y' z':=_aM hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂;have hnot_y : ¬ (_d y₁ y₂).SameCycle i₁ i₂ := _m y₁ y₂ u₁ v₂;have hnot_x : ¬ (_d x₁ x₂).SameCycle j₁ j₂ := _m x₁ x₂ (y₁ u₁) (y₂ v₂)
 have hfy' : fullCycleType y'=(w₂ + 1)::ₘ(b₁_rem+b₂_rem):=by
   have h:=_v (_d y₁ y₂) hnot_y;rw [_I,_ab,_ad,hfy₁,hfy₂,hyu₁,hyv₂] at h
   have h2 : fullCycleType y'+({1}+{w₂}) =
       ((w₂ + 1)::ₘ(b₁_rem+b₂_rem))+({1}+{w₂}):=by
     calc fullCycleType y'+({1}+{w₂})
         = fullCycleType y'+{1,w₂}:=by rfl
       _=(1::ₘb₁_rem)+(w₂ ::ₘ b₂_rem)+{1+w₂}:=h
       _=((w₂ + 1)::ₘ(b₁_rem+b₂_rem))+({1}+{w₂}):=by
         rw [show 1+w₂ = w₂ + 1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z'=c₁ + c₂ := by
   rw [show z'=_d z₁ z₂ from rfl,_I,hfz₁,hfz₂]
 have hfx' : fullCycleType x'=q₁ ::ₘ (p₁ + k₂)::ₘMultiset.replicate (s₁ + (d₂ - k₂)) 1:=by
   have h:=_v (_d x₁ x₂) hnot_x;rw [_I,_ab,_ad,hfx₁,hfx₂,hxu₁,hxv₂] at h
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

private lemma _ag {d p q s w v B C S_B S_C : ℕ}
   {b c bp_m cp_m : Multiset ℕ} {Lb Lc : List ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hb_decomp : b=w::ₘ1::ₘbp_m) (hc_decomp : c=v::ₘ1::ₘcp_m)
   (hLb_coe : (Lb : Multiset ℕ)=bp_m) (hLc_coe : (Lc : Multiset ℕ)=cp_m)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_pos : ∀ x ∈ Lb,1≤ x) (hLc_pos : ∀ y ∈ Lc,1≤ y)
   (hLb_le : ∀ x ∈ Lb,x≤ w) (hLc_le : ∀ y ∈ Lc,y≤ v)
   (hB_eq : B=Lb.length) (hC_eq : C=Lc.length)
   (hSB_eq : S_B=Lb.sum) (hSC_eq : S_C=Lc.sum)
   (hBC_sum : B+C=p+q - 4)
   (hSB_id : S_B+w+1=p+q+s)
   (hSC_id : S_C+v+1=p+q+s)
   {kb : ℕ} (hkb_lo : (q - 2) - C≤ kb) (hkb_hi : kb≤ min B (q - 2))
   (hP1 : q≤ _p Lb kb+1+w - 2)
   (hP2 : _r Lc ((q - 2) - kb)+2≤ q+s)
   (hP3 : _r Lc ((q - 2) - kb)+2≤ _p Lb kb+1+w)
   (hQ1 : _r Lb kb+3≤ q+s)
   (hQ2 : q≤ _p Lc ((q - 2) - kb)+v - 2)
   (hQ3 : _r Lb kb+3≤ _p Lc ((q - 2) - kb)+v) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hLb_mem : ∀ x,x ∈ Lb↔x ∈ bp_m:=fun x => by rw [← mem_coe,hLb_coe]
 have hLc_mem : ∀ y,y ∈ Lc↔y ∈ cp_m:=fun y => by rw [← mem_coe,hLc_coe]
 obtain ⟨kc,hkc_eq⟩ : ∃ n,n=(q - 2) - kb:=⟨_,rfl⟩;rw [← hkc_eq] at hP2 hP3 hQ2 hQ3
 have hkb_le : kb≤ Lb.length:=by omega
 have hkc_le : kc≤ Lc.length:=by omega
 have hkb_kc : kb+kc=q - 2:=by omega
 obtain ⟨mb_v,hmb_v⟩ : ∃ n,n=_r Lb kb:=⟨_,rfl⟩;obtain ⟨Mb_v,hMb_v⟩ : ∃ n,n=_p Lb kb:=⟨_,rfl⟩;obtain ⟨mc_v,hmc_v⟩ : ∃ n,n=_r Lc kc:=⟨_,rfl⟩;obtain ⟨Mc_v,hMc_v⟩ : ∃ n,n=_p Lc kc:=⟨_,rfl⟩
 have hmb_Mb : mb_v≤ Mb_v:=by rw [hmb_v,hMb_v];exact _au hLb_sort hkb_le
 rw [← hmb_v] at hQ1 hQ3;rw [← hMb_v] at hP1 hP3;rw [← hmc_v] at hP2 hP3;rw [← hMc_v] at hQ2 hQ3;obtain ⟨c_lo_t,hc_lo_t⟩ : ∃ n,n=q+2 - v:=⟨_,rfl⟩;obtain ⟨c_hi_t,hc_hi_t⟩ : ∃ n,n=q+s - 2:=⟨_,rfl⟩;obtain ⟨c_lo_2,hc_lo_2⟩ : ∃ n,n=mb_v+3 - v:=⟨_,rfl⟩;obtain ⟨c_hi_2,hc_hi_2⟩ : ∃ n,n=Mb_v+1+w - 2:=⟨_,rfl⟩;obtain ⟨L_sc,hL_sc⟩ : ∃ n,n=max c_lo_t c_lo_2:=⟨_,rfl⟩;obtain ⟨R_sc,hR_sc⟩ : ∃ n,n=min c_hi_t c_hi_2:=⟨_,rfl⟩
 have hL_le_R : L_sc≤ R_sc:=by
   rw [hL_sc,hR_sc]
   have h11 : c_lo_t≤ c_hi_t:=by clear * - hq5 hs2 hv3 hc_lo_t hc_hi_t;omega
   have h12 : c_lo_t≤ c_hi_2:=by clear * - hq5 hw3 hv3 hP1 hc_lo_t hc_hi_2;omega
   have h21 : c_lo_2≤ c_hi_t:=by clear * - hq5 hs2 hv3 hQ1 hc_lo_2 hc_hi_t;omega
   have h22 : c_lo_2≤ c_hi_2:=by clear * - hw3 hv3 hwv7 hmb_Mb hc_lo_2 hc_hi_2;omega
   exact max_le (le_min h11 h12) (le_min h21 h22)
 have hmin_c_le_R : _r Lc kc≤ R_sc:=by
   rw [← hmc_v,hR_sc]
   exact le_min (by clear * - hs2 hP2 hc_hi_t;omega) (by clear * - hw3 hP3 hc_hi_2;omega)
 have hL_le_max_c : L_sc≤ _p Lc kc:=by
   rw [← hMc_v,hL_sc]
   exact max_le (by clear * - hq5 hv3 hQ2 hc_lo_t;omega) (by clear * - hv3 hQ3 hc_lo_2;omega)
 have hstep_c : L_sc≤ _r Lc kc∨_p Lc kc≤ R_sc∨v - 1≤ R_sc - L_sc+1:=by
   by_cases hL0 : L_sc=0
   · left;rw [hL0];exact Nat.zero_le _
   · right;right
     have hgap : L_sc+(v - 2)≤ R_sc:=by
       rw [hR_sc];rcases le_total c_lo_t c_lo_2 with hle | hle
       · have hLeq : L_sc=c_lo_2:=by rw [hL_sc,max_eq_right hle]
         rw [hLeq] at hL0 ⊢
         exact le_min
           (by clear * - hq5 hs2 hv3 hQ1 hc_lo_2 hc_hi_t hL0;omega)
           (by clear * - hw3 hv3 hwv7 hmb_Mb hc_lo_2 hc_hi_2 hL0;omega)
       · have hLeq : L_sc=c_lo_t:=by rw [hL_sc,max_eq_left hle]
         rw [hLeq] at hL0 ⊢
         exact le_min
           (by clear * - hq5 hs2 hv3 hc_lo_t hc_hi_t hL0;omega)
           (by clear * - hq5 hw3 hv3 hP1 hc_lo_t hc_hi_2 hL0;omega)
     clear * - hv3 hgap;omega
 rcases _bb hLc_sort (_bk hLc_pos hLc_le) hkc_le hL_le_R
     hmin_c_le_R hL_le_max_c hstep_c with
   ⟨Sc1,Sc2,hSc_split,hSc_card,hSc_lo,hSc_hi⟩
 obtain ⟨sc,hsc_eq⟩ : ∃ n,n=Sc1.sum:=⟨_,rfl⟩;rw [← hsc_eq] at hSc_lo hSc_hi
 have hsc_ge_lo1 : c_lo_t≤ sc:=by rw [hL_sc] at hSc_lo;exact le_trans (le_max_left _ _) hSc_lo
 have hsc_ge_lo2 : c_lo_2≤ sc:=by rw [hL_sc] at hSc_lo;exact le_trans (le_max_right _ _) hSc_lo
 have hsc_le_hi1 : sc≤ c_hi_t:=by rw [hR_sc] at hSc_hi;exact le_trans hSc_hi (min_le_left _ _)
 have hsc_le_hi2 : sc≤ c_hi_2:=by rw [hR_sc] at hSc_hi;exact le_trans hSc_hi (min_le_right _ _)
 have hsc_lo : q≤ sc+0+v - 2:=by clear * - hq5 hv3 hc_lo_t hsc_ge_lo1;omega
 have hsc_hi : sc+0+2≤ q+s:=by clear * - hq5 hs2 hc_hi_t hsc_le_hi1;omega
 obtain ⟨s1_lo,hs1_lo⟩ : ∃ n,n=(if q≤ sc+1 then sc+1 - q else 0):=⟨_,rfl⟩;obtain ⟨s1_hi,hs1_hi⟩ : ∃ n,n=min s (sc+v - 1 - q):=⟨_,rfl⟩
 have hs1_gap : s1_lo+1≤ s1_hi:=by
   clear * - hq5 hs2 hv3 hsc_lo hsc_hi hs1_lo hs1_hi;rw [hs1_lo,hs1_hi];split_ifs <;> omega
 obtain ⟨A_b,hA_b⟩ : ∃ n,n=q+s1_lo - w:=⟨_,rfl⟩;obtain ⟨B_b,hB_b⟩ : ∃ n,n=q+s1_hi - 2:=⟨_,rfl⟩
 have hAb_le_Bb : A_b≤ B_b:=by clear * - hq5 hw3 hs1_gap hA_b hB_b;omega
 have hmin_b_le_Bb : _r Lb kb≤ B_b:=by
   rw [← hmb_v];clear * - hq5 hs2 hv3 hQ1 hc_lo_2 hsc_ge_lo2 hsc_lo hs1_hi hB_b;rw [hB_b,hs1_hi];omega
 have hAb_le_max_b : A_b≤ _p Lb kb:=by
   rw [← hMb_v];clear * - hq5 hw3 hP1 hc_hi_2 hsc_le_hi2 hs1_lo hA_b;rw [hA_b,hs1_lo];split_ifs <;> omega
 have hstep_b : A_b≤ _r Lb kb∨_p Lb kb≤ B_b∨w - 1≤ B_b - A_b+1:=by
   by_cases hA0 : A_b=0
   · left;rw [hA0];exact Nat.zero_le _
   · right;right;clear * - hq5 hw3 hs1_gap hA_b hB_b hA0;omega
 rcases _bb hLb_sort (_bk hLb_pos hLb_le) hkb_le hAb_le_Bb
     hmin_b_le_Bb hAb_le_max_b hstep_b with
   ⟨Sb1,Sb2,hSb_split,hSb_card,hSb_lo,hSb_hi⟩
 obtain ⟨sb,hsb_eq⟩ : ∃ n,n=Sb1.sum:=⟨_,rfl⟩;rw [← hsb_eq] at hSb_lo hSb_hi
 have hs1_ex:=_bY (f₁ := q) (s:=s) (w:=w) (v:=v)
   (b_off:=1) (c_off:=0) (sb:=sb) (sc:=sc)
   hq5 hs2 hw3 hv3 hwv7 le_rfl (by omega) hsc_lo hsc_hi
   (by clear * - hq5 hw3 hA_b hs1_lo hSb_lo;simp only [Nat.add_zero];rw [← hs1_lo];omega)
   (by clear * - hq5 hs2 hv3 hB_b hs1_hi hSb_hi;simp only [Nat.add_zero];rw [← hs1_hi];omega)
 rcases hs1_ex with ⟨s₁,hs1_le,hw1_lo,hw1_hi,hv1_lo,hv1_hi,hwv1_lo,hwv1_hi⟩;obtain ⟨d₁,hd₁⟩ : ∃ n,n=q+s₁ := ⟨_,rfl⟩;obtain ⟨d₂,hd₂⟩ : ∃ n,n=p+(s - s₁):=⟨_,rfl⟩;obtain ⟨w₁,hw₁⟩ : ∃ n,n=d₁ - (sb+1):=⟨_,rfl⟩;obtain ⟨w₂,hw₂⟩ : ∃ n,n=w - w₁ := ⟨_,rfl⟩;obtain ⟨v₁,hv₁⟩ : ∃ n,n=d₁ - sc:=⟨_,rfl⟩;obtain ⟨v₂,hv₂⟩ : ∃ n,n=v - v₁ := ⟨_,rfl⟩
 have hSb_m : bp_m=Sb1+Sb2:=by rw [← hLb_coe,hSb_split]
 have hSc_m : cp_m=Sc1+Sc2:=by rw [← hLc_coe,hSc_split]
 have hSb_card_sum : Sb1.card+Sb2.card=B:=by
   have h1:=congrArg Multiset.card hSb_split;rw [coe_card,card_add] at h1;clear * - h1 hB_eq;omega
 have hSc_card_sum : Sc1.card+Sc2.card=C:=by
   have h1:=congrArg Multiset.card hSc_split;rw [coe_card,card_add] at h1;clear * - h1 hC_eq;omega
 have hSb_sum_sum : sb+Sb2.sum=S_B:=by
   have h1:=congrArg Multiset.sum hSb_split;rw [sum_coe,sum_add] at h1;clear * - h1 hSB_eq hsb_eq;omega
 have hSc_sum_sum : sc+Sc2.sum=S_C:=by
   have h1:=congrArg Multiset.sum hSc_split;rw [sum_coe,sum_add] at h1;clear * - h1 hSC_eq hsc_eq;omega
 have hpos_Sb1 : ∀ x ∈ Sb1,0 < x:=fun x hx => by
   have h1:=hLb_pos x ((hLb_mem x).mpr (hSb_m ▸ mem_add.mpr (Or.inl hx)));clear * - h1;omega
 have hpos_Sb2 : ∀ x ∈ Sb2,0 < x:=fun x hx => by
   have h1:=hLb_pos x ((hLb_mem x).mpr (hSb_m ▸ mem_add.mpr (Or.inr hx)));clear * - h1;omega
 have hpos_Sc1 : ∀ y ∈ Sc1,0 < y:=fun y hy => by
   have h1:=hLc_pos y ((hLc_mem y).mpr (hSc_m ▸ mem_add.mpr (Or.inl hy)));clear * - h1;omega
 have hpos_Sc2 : ∀ y ∈ Sc2,0 < y:=fun y hy => by
   have h1:=hLc_pos y ((hLc_mem y).mpr (hSc_m ▸ mem_add.mpr (Or.inr hy)));clear * - h1;omega
 have hf1_eq : (1::ₘSb1).card+Sc1.card+1=q:=by
   simp only [card_cons];clear * - hq5 hSb_card hSc_card hkb_kc;omega
 have hf2_eq : Sb2.card+(1::ₘSc2).card+1=p:=by
   simp only [card_cons];clear * - hp3 hq5 hBC_sum hSb_card hSc_card hSb_card_sum hSc_card_sum hkb_kc;omega
 have hw1_ge : 1≤ w₁ := by clear * - hd₁ hw₁ hw1_lo;omega
 have hv1_ge : 1≤ v₁ := by clear * - hd₁ hv₁ hv1_lo;omega
 have hwv1_ge : 3≤ w₁ + v₁ := by clear * - hd₁ hw₁ hv₁ hw1_lo hv1_lo hwv1_lo;omega
 have hw2_ge : 1≤ w₂ := by clear * - hd₁ hw₁ hw₂ hw1_hi hw3;omega
 have hv2_ge : 1≤ v₂ := by clear * - hd₁ hv₁ hv₂ hv1_hi hv3;omega
 have hwv2_ge : 3≤ w₂ + v₂ := by clear * - hd₁ hw₁ hw₂ hv₁ hv₂ hw1_hi hv1_hi hwv1_hi hw3 hv3;omega
 have hT1 : _f d₁ (w₁ ::ₘ 1::ₘSb1) (v₁ ::ₘ Sc1) w₁ v₁ := by
   apply _q d₁ (by clear * - hq5 hf1_eq;omega) hw1_ge hv1_ge hwv1_ge
   · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | h
     · exact Nat.one_pos
     · exact hpos_Sb1 x h
   · exact hpos_Sc1
   · simp only [Multiset.sum_cons,← hsb_eq];clear * - hd₁ hw₁ hw1_lo;omega
   · rw [← hsc_eq];clear * - hd₁ hv₁ hv1_lo;omega
   · clear * - hd₁ hf1_eq;omega
   · exact Or.inl (Multiset.mem_cons_self 1 Sb1)
 have hT2 : _f d₂ (w₂ ::ₘ Sb2) (v₂ ::ₘ 1::ₘSc2) w₂ v₂ := by
   apply _q d₂ (by clear * - hp3 hf2_eq;omega) hw2_ge hv2_ge hwv2_ge
   · exact hpos_Sb2
   · intro y hy;rcases Multiset.mem_cons.mp hy with rfl | h
     · exact Nat.one_pos
     · exact hpos_Sc2 y h
   · clear * - hd₁ hd₂ hw₁ hw₂ hw1_lo hw1_hi hw3 hs1_le hSB_id hSb_sum_sum;omega
   · simp only [Multiset.sum_cons];clear * - hd₁ hd₂ hv₁ hv₂ hv1_lo hv1_hi hv3 hs1_le hSC_id hSc_sum_sum;omega
   · clear * - hd₂ hf2_eq;omega
   · exact Or.inr (Multiset.mem_cons_self 1 Sc2)
 rcases _a3 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 have hdim : d₁ + d₂ = d:=by clear * - hd_eq hd₁ hd₂ hs1_le;omega
 have hfx' : fullCycleType x=p::ₘq::ₘMultiset.replicate s 1:=by
   rw [hfx,hf1_eq,hf2_eq,show d₁ - q=s₁ by clear * - hd₁;omega,
     show d₂ - p=s - s₁ by clear * - hd₂;omega]
   calc (q::ₘMultiset.replicate s₁ 1)+(p::ₘMultiset.replicate (s - s₁) 1)
       = p::ₘq::ₘ(Multiset.replicate s₁ 1+Multiset.replicate (s - s₁) 1):=by
           rw [cons_add,add_cons,cons_swap]
     _=p::ₘq::ₘMultiset.replicate s 1:=by
           rw [← replicate_add,show s₁ + (s - s₁)=s by clear * - hs1_le;omega]
 have hfy' : fullCycleType y=b:=by
   rw [hfy,show w₁ + w₂ = w by clear * - hd₁ hw₁ hw₂ hw1_hi hw3;omega,hb_decomp,hSb_m,
     cons_add]
 have hfz' : fullCycleType z=c:=by
   rw [hfz,show v₁ + v₂ = v by clear * - hd₁ hv₁ hv₂ hv1_hi hv3;omega,hc_decomp,hSc_m,
     add_cons]
 subst hdim;exact ⟨x,y,z,hfx',hfy',hfz',hxyz,htr⟩

private lemma _av {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
   {k : ℕ} (hk : k < L.length) :
   _r L (k+1)≤ _p L k+L[0]'(by omega):=by
 cases L with
 | nil => simp at hk
 | cons a t =>
   simp only [_r,_p,List.take_succ_cons,List.sum_cons,length_cons,
     List.getElem_cons_zero]
   have hts : t.Pairwise (· ≤ ·):=(List.pairwise_cons.mp hsort).2
   have hle_t : (t.take k).sum≤ (t.drop (t.length - k)).sum :=
     _au hts (by simp at hk;omega)
   have hsub : t.length+1 - k=(t.length - k)+1:=by simp at hk;omega
   rw [hsub,List.drop_succ_cons];omega

private lemma _bn {L : List ℕ} {m : ℕ} (hm : ∀ x ∈ L,m≤ x)
   {k : ℕ} (hk : k≤ L.length) :
   k * m≤ _p L k:=by
 have hlen : (L.drop (L.length - k)).length=k:=by simp;omega
 have h1:=_a8 (L:=L.drop (L.length - k)) (a:=m)
   (fun x hx => hm x (List.mem_of_mem_drop hx))
 rw [hlen] at h1;exact h1

private lemma _bW {p q s w v B C S_B S_C k j Mb Mc : ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v)
   (hBC : B+C=p+q - 4) (hkj : k+j=q - 3)
   (hkB : k < B) (hjC : j < C)
   (hSB : S_B+w+1=p+q+s)
   (hSC : S_C+v+1=p+q+s)
   (hMb_mean : k * S_B≤ B * Mb)
   (hTMc : j * (S_C - 2)≤ (C - 1) * Mc)
   (hMc : Mc+v≤ q) (hMb : Mb+w≤ q+1) : False:=by
 by_cases hp5 : 5≤ p
 · exact _cb hp5 hpq hs2 hw3 hv3 hBC hkj hkB hjC hSB hSC hMb_mean hTMc hMc hMb
 · have h1 : (k : ℤ) * (p : ℤ)≤ ((B - k : ℕ) : ℤ) * ((q : ℤ) - 2):=by
     have h1a : (k : ℤ) * (S_B : ℤ)≤ (B : ℤ) * (Mb : ℤ):=by
       have:=Nat.cast_le (α := ℤ).mpr hMb_mean;push_cast at this;exact this
     have hBsplit : (B : ℤ)=(k : ℤ)+((B - k : ℕ) : ℤ):=by omega
     have hdiff : (p : ℤ)≤ (S_B : ℤ) - (Mb : ℤ):=by omega
     have hMb_le : (Mb : ℤ)≤ (q : ℤ) - 2:=by omega
     have hk0 : (0 : ℤ)≤ k:=by omega
     have hx0 : (0 : ℤ)≤ ((B - k : ℕ) : ℤ):=by omega
     nlinarith only [h1a,hBsplit,hdiff,hMb_le,hk0,hx0]
   have h2 : (j : ℤ) * ((p : ℤ) - 1)≤ ((C - 1 - j : ℕ) : ℤ) * ((q : ℤ) - 3):=by
     have h2a : (j : ℤ) * ((S_C : ℤ) - 2)≤ ((C - 1 : ℕ) : ℤ) * (Mc : ℤ):=by
       have hcast : ((j * (S_C - 2) : ℕ) : ℤ)≤ (((C - 1) * Mc : ℕ) : ℤ):=Nat.cast_le.mpr hTMc
       push_cast at hcast
       have hsub : ((S_C - 2 : ℕ) : ℤ)=(S_C : ℤ) - 2:=by omega
       rwa [hsub] at hcast
     have hCsplit : ((C - 1 : ℕ) : ℤ)=(j : ℤ)+((C - 1 - j : ℕ) : ℤ):=by omega
     have hdiff : (p : ℤ) - 1≤ (S_C : ℤ) - 2 - (Mc : ℤ):=by omega
     have hMc_le : (Mc : ℤ)≤ (q : ℤ) - 3:=by omega
     have hj0 : (0 : ℤ)≤ j:=by omega
     have hy0 : (0 : ℤ)≤ ((C - 1 - j : ℕ) : ℤ):=by omega
     nlinarith only [h2a,hCsplit,hdiff,hMc_le,hj0,hy0]
   have hsum_kj : (k : ℤ)+(j : ℤ)=(q : ℤ) - 3:=by omega
   have hsum_xy : ((B - k : ℕ) : ℤ)+((C - 1 - j : ℕ) : ℤ)=(p : ℤ) - 2:=by omega
   have hle_ky : (q : ℤ)+(k : ℤ)+((C - 1 - j : ℕ) : ℤ)≤ (p : ℤ)+1:=by
     nlinarith only [h1,h2,hsum_kj,hsum_xy]
   have hky : q+k+(C - 1 - j)≤ p+1:=by omega
   by_cases hp3_eq : p=3
   · omega
   · have hp4 : p=4:=by omega
     have hq5_eq : q=5:=by omega
     have hk0 : k=0:=by omega
     have hy0 : ((C - 1 - j : ℕ) : ℤ)=0:=by omega
     have hj2 : (j : ℤ)=2:=by omega
     have hpz : (p : ℤ)=4:=by omega
     nlinarith only [h2,hy0,hj2,hpz]

private lemma _bZ {p q s w v B C S_B S_C : ℕ} {Lb Lc : List ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v)
   (hLb_pos : ∀ x ∈ Lb,1≤ x) (hLc_pos : ∀ y ∈ Lc,1≤ y)
   (hB_eq : B=Lb.length) (hC_eq : C=Lc.length)
   (hSB_eq : S_B=Lb.sum) (hSC_eq : S_C=Lc.sum)
   (hBC_sum : B+C=p+q - 4)
   (hSB_id : S_B+w+1=p+q+s) (hSC_id : S_C+v+1=p+q+s) :
   let K:=q - 2;let hi':=min C K
   q≤ _p Lc hi'+1+v - 2 ∧
   _r Lb (K - hi')+2≤ q+s ∧
   _r Lb (K - hi')+2≤ _p Lc hi'+1+v:=by
 intro K hi';refine ⟨?_,?_,?_⟩
 · by_cases hCK : C≤ K
   · have h1 : hi'=C:=Nat.min_eq_left hCK;rw [h1,hC_eq,_p,Nat.sub_self,List.drop_zero,← hSC_eq];clear * - hp3 hq5 hs2 hv3 hSC_id;omega
   · have h1 : hi'=K:=Nat.min_eq_right (by omega)
     rw [h1]
     have hge:=_aL hLc_pos (k:=K) (by clear * - hC_eq hCK;omega)
     clear * - hq5 hv3 hge;omega
 · by_cases hCK : C≤ K
   · have h1 : hi'=C:=Nat.min_eq_left hCK;rw [h1]
     have hcompl:=_J Lb (k:=K - C)
       (by clear * - hB_eq hp3 hq5 hBC_sum hCK;omega)
     rw [← hB_eq,← hSB_eq] at hcompl
     have hrem : B - (K - C)=p - 2:=by clear * - hp3 hq5 hBC_sum hCK;omega
     rw [hrem] at hcompl
     have hge:=_aL hLb_pos (k:=p - 2)
       (by clear * - hB_eq hp3 hq5 hBC_sum hCK;omega)
     clear * - hp3 hw3 hSB_id hcompl hge;omega
   · have h1 : hi'=K:=Nat.min_eq_right (by omega)
     rw [h1,Nat.sub_self,_r,List.take_zero,List.sum_nil];clear * - hq5 hs2;omega
 · by_cases hCK : C≤ K
   · have h1 : hi'=C:=Nat.min_eq_left hCK;rw [h1]
     have hMc : _p Lc C=S_C:=by
       rw [hC_eq,_p,Nat.sub_self,List.drop_zero,← hSC_eq]
     have hcompl:=_J Lb (k:=K - C)
       (by clear * - hB_eq hp3 hq5 hBC_sum hCK;omega)
     rw [← hB_eq,← hSB_eq] at hcompl
     have hrem : B - (K - C)=p - 2:=by clear * - hp3 hq5 hBC_sum hCK;omega
     rw [hrem] at hcompl
     have hge:=_aL hLb_pos (k:=p - 2)
       (by clear * - hB_eq hp3 hq5 hBC_sum hCK;omega)
     rw [hMc];clear * - hp3 hw3 hv3 hSB_id hSC_id hcompl hge;omega
   · have h1 : hi'=K:=Nat.min_eq_right (by omega)
     rw [h1,Nat.sub_self,_r,List.take_zero,List.sum_nil];clear * - hv3;omega

private lemma _c0 {p q s w v B C S_B S_C : ℕ} {Lb Lc : List ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_pos : ∀ x ∈ Lb,1≤ x) (hLc_pos : ∀ y ∈ Lc,1≤ y)
   (hB_eq : B=Lb.length) (hC_eq : C=Lc.length)
   (hSB_eq : S_B=Lb.sum) (hSC_eq : S_C=Lc.sum)
   (hBC_sum : B+C=p+q - 4)
   (hSB_id : S_B+w+1=p+q+s) (hSC_id : S_C+v+1=p+q+s)
   (hSB_w3 : w=3→ B < S_B) (hSC_v3 : v=3→ C < S_C) :
   let K:=q - 2;let lo':=K - B
   _r Lc lo'+3≤ q+s ∧
   q≤ _p Lb (K - lo')+w - 2 ∧
   _r Lc lo'+3≤ _p Lb (K - lo')+w:=by
 intro K lo';refine ⟨?_,?_,?_⟩
 · by_cases hBK : B≤ K
   · have hcompl:=_J Lc (k:=K - B)
       (by clear * - hC_eq hp3 hq5 hBC_sum hBK;omega)
     rw [← hC_eq,← hSC_eq] at hcompl
     have hrem : C - (K - B)=p - 2:=by clear * - hp3 hq5 hBC_sum hBK;omega
     rw [hrem] at hcompl
     have hge:=_aL hLc_pos (k:=p - 2)
       (by clear * - hC_eq hp3 hq5 hBC_sum hBK;omega)
     by_cases hv4 : 4≤ v
     · dsimp only [lo'];clear * - hp3 hv4 hSC_id hcompl hge;omega
     · have hv_eq3 : v=3:=by clear * - hv3 hv4;omega
       have hge1:=_an hLc_sort hLc_pos
         (by rw [← hC_eq,← hSC_eq];exact hSC_v3 hv_eq3) (k:=p - 2)
         (by clear * - hp3;omega) (by clear * - hC_eq hp3 hq5 hBC_sum hBK;omega)
       dsimp only [lo'];clear * - hp3 hv_eq3 hSC_id hcompl hge1;omega
   · rw [show lo'=0 by clear * - hBK;omega,_r,List.take_zero,List.sum_nil]
     clear * - hq5 hs2;omega
 · by_cases hBK : B≤ K
   · rw [show K - lo'=B by clear * - hBK;omega,hB_eq,_p,Nat.sub_self,
       List.drop_zero,← hSB_eq]
     clear * - hp3 hq5 hs2 hw3 hSB_id;omega
   · rw [show K - lo'=K by clear * - hBK;omega]
     have hge:=_aL hLb_pos (k:=K) (by clear * - hB_eq hBK;omega)
     by_cases hw4 : 4≤ w
     · clear * - hq5 hw4 hge;omega
     · have hw_eq3 : w=3:=by clear * - hw3 hw4;omega
       have hge1:=_an hLb_sort hLb_pos
         (by rw [← hB_eq,← hSB_eq];exact hSB_w3 hw_eq3) (k:=K)
         (by clear * - hq5;omega) (by clear * - hB_eq hBK;omega)
       clear * - hq5 hw_eq3 hge1;omega
 · by_cases hBK : B≤ K
   · have hMb : _p Lb (K - lo')=S_B:=by
       rw [show K - lo'=B by clear * - hBK;omega,hB_eq,_p,Nat.sub_self,
         List.drop_zero,← hSB_eq]
     have hcompl:=_J Lc (k:=K - B)
       (by clear * - hC_eq hp3 hq5 hBC_sum hBK;omega)
     rw [← hC_eq,← hSC_eq] at hcompl
     have hrem : C - (K - B)=p - 2:=by clear * - hp3 hq5 hBC_sum hBK;omega
     rw [hrem] at hcompl
     have hge:=_aL hLc_pos (k:=p - 2)
       (by clear * - hC_eq hp3 hq5 hBC_sum hBK;omega)
     rw [hMb];dsimp only [lo'];clear * - hp3 hw3 hv3 hSB_id hSC_id hcompl hge;omega
   · rw [show lo'=0 by clear * - hBK;omega,_r,List.take_zero,List.sum_nil]
     clear * - hw3;omega

private lemma _c5 {p q s w v B C S_B S_C k j : ℕ} {Lb Lc : List ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hpq : p≤ q) (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hB_eq : B=Lb.length) (hC_eq : C=Lc.length)
   (hSB_eq : S_B=Lb.sum) (hSC_eq : S_C=Lc.sum)
   (hB2 : 2≤ B) (hC2 : 2≤ C)
   (hhead : Lc[0]'(by omega)≤ 2 ∨
     (3≤ Lb[0]'(by omega)∧3≤ Lc[0]'(by omega) ∧
       Lb[0]'(by omega)+Lc[0]'(by omega)≤ w+v - 1))
   (hBC_sum : B+C=p+q - 4) (hkj : k+j=q - 3) (hkB : k < B) (hjC : j < C)
   (hSB_id : S_B+w+1=p+q+s) (hSC_id : S_C+v+1=p+q+s) :
   ¬ (¬ (q≤ _p Lc j+1+v - 2) ∧ ¬ (q≤ _p Lb k+w - 2)):=by
 rintro ⟨hP1',hQ2'⟩
 rcases hhead with hLc2 | ⟨hLb3,hLc3,_⟩
 · have hMb_mean : k * S_B≤ B * _p Lb k:=by
     have:=_bN hLb_sort (show k≤ Lb.length by clear * - hB_eq hkB;omega)
     rwa [← hB_eq,← hSB_eq] at this
   have hTMc : j * (S_C - 2)≤ (C - 1) * _p Lc j:=by
     have:=_bC hLc_sort (show j < Lc.length by clear * - hC_eq hjC;omega) hLc2
     rwa [← hC_eq,← hSC_eq] at this
   exact _bW hp3 hq5 hpq hs2 hw3 hv3 hBC_sum hkj hkB hjC hSB_id hSC_id
     hMb_mean hTMc (by clear * - hq5 hv3 hP1';omega) (by clear * - hq5 hw3 hQ2';omega)
 · have hLb_all3 : ∀ x ∈ Lb,3≤ x:=fun x hx => by
     rcases getElem_of_mem hx with ⟨i,hi,rfl⟩
     cases i with
     | zero => exact hLb3
     | succ m =>
       have hrel:=List.pairwise_iff_getElem.mp hLb_sort 0 (m+1)
         (by clear * - hB_eq hB2;omega) hi (Nat.zero_lt_succ m)
       clear * - hLb3 hrel;omega
   have hLc_all3 : ∀ y ∈ Lc,3≤ y:=fun y hy => by
     rcases getElem_of_mem hy with ⟨i,hi,rfl⟩
     cases i with
     | zero => exact hLc3
     | succ m =>
       have hrel:=List.pairwise_iff_getElem.mp hLc_sort 0 (m+1)
         (by clear * - hC_eq hC2;omega) hi (Nat.zero_lt_succ m)
       clear * - hLc3 hrel;omega
   have hMb3 : k * 3≤ _p Lb k:=_bn hLb_all3 (by clear * - hB_eq hkB;omega)
   have hMc3 : j * 3≤ _p Lc j:=_bn hLc_all3 (by clear * - hC_eq hjC;omega)
   clear * - hq5 hw3 hv3 hkj hP1' hQ2' hMb3 hMc3;omega

private lemma _bS {p q s w v B C S_B S_C k j : ℕ} {Lb Lc : List ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hpq : p≤ q) (hs2 : 2≤ s)
   (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_pos : ∀ x ∈ Lb,1≤ x) (hLc_pos : ∀ y ∈ Lc,1≤ y)
   (hB_eq : B=Lb.length) (hC_eq : C=Lc.length)
   (hSB_eq : S_B=Lb.sum) (hSC_eq : S_C=Lc.sum)
   (hB2 : 2≤ B) (hC2 : 2≤ C)
   (hLb0_le : Lb[0]'(by omega)≤ w)
   (hBC_sum : B+C=p+q - 4) (hkj : k+j=q - 3) (hkB : k < B) (hjC : j < C)
   (hSB_id : S_B+w+1=p+q+s) (hSC_id : S_C+v+1=p+q+s)
   (hSB_w3 : w=3→ B < S_B) (hSC_v3 : v=3→ C < S_C)
   (hP2' : ¬ (_r Lb (k+1)+2≤ q+s))
   (hQ1' : ¬ (_r Lc (j+1)+3≤ q+s)) :
   ∃ kb : ℕ,(q - 2) - C≤ kb∧kb≤ min B (q - 2) ∧
     q≤ _p Lb kb+1+w - 2 ∧
     _r Lc ((q - 2) - kb)+2≤ q+s ∧
     _r Lc ((q - 2) - kb)+2≤ _p Lb kb+1+w ∧
     _r Lb kb+3≤ q+s ∧
     q≤ _p Lc ((q - 2) - kb)+v - 2 ∧
     _r Lb kb+3≤ _p Lc ((q - 2) - kb)+v:=by
 have hwb:=_bo hLb_sort hLb_pos (show k+1≤ Lb.length by clear * - hB_eq hkB;omega)
 have hwc:=_bo hLc_sort hLc_pos (show j+1≤ Lc.length by clear * - hC_eq hjC;omega)
 rw [← hB_eq,← hSB_eq] at hwb;rw [← hC_eq,← hSC_eq] at hwc
 by_cases hp5 : 5≤ p
 · exfalso
   refine _cf hp5 hpq hs2 hv3 hw3 (by clear * - hwv7;omega)
     (by clear * - hBC_sum;omega) (by clear * - hkj;omega) hjC hkB hSC_id hSB_id
     hwc hwb (fun hlt => ?_) (fun hlt => ?_)
     (by clear * - hQ1';omega) (by clear * - hP2';omega)
   · have:=_aC hLc_sort hLc_pos (Nat.succ_pos j)
       (show j+1 < Lc.length by clear * - hC_eq hlt;omega)
     rwa [← hC_eq,← hSC_eq] at this
   · have:=_aC hLb_sort hLb_pos (Nat.succ_pos k)
       (show k+1 < Lb.length by clear * - hB_eq hlt;omega)
     rwa [← hB_eq,← hSB_eq] at this
 · have hb_tail : _r Lb (k+1)+2 * (B - (k+1))≤ S_B:=by
     rcases hwb with h1 | h2
     · clear * - hq5 hkj hs2 hP2' h1;omega
     · exact h2
   have hc_tail : _r Lc (j+1)+2 * (C - (j+1))≤ S_C:=by
     rcases hwc with h1 | h2
     · clear * - hq5 hkj hs2 hQ1' h1;omega
     · exact h2
   have hB_gap : 2 * (B - (k+1))+w≤ p:=by clear * - hb_tail hSB_id hP2';omega
   have hC_gap : 2 * (C - (j+1))+v≤ p+1:=by clear * - hc_tail hSC_id hQ1';omega
   have hsum_rem : (B - (k+1))+(C - (j+1))=p - 3:=by
     clear * - hBC_sum hkj hkB hjC hp3 hq5;omega
   have hBk : B=k+1:=by clear * - hp5 hw3 hB_gap hkB;omega
   have hLb_last : _p Lb 1=S_B - _r Lb (B - 1):=by
     have h1:=_J Lb (k:=B - 1) (by clear * - hB_eq hB2;omega)
     rw [← hB_eq,← hSB_eq,show B - (B - 1)=1 by clear * - hB2;omega] at h1
     clear * - h1;omega
   have hMb_Bm1 : _p Lb (B - 1)=S_B - Lb[0]'(by clear * - hB_eq hB2;omega):=by
     have h1:=_J Lb (k:=1) (by clear * - hB_eq hB2;omega)
     rw [← hB_eq,← hSB_eq] at h1
     have hm1 : _r Lb 1=Lb[0]'(by clear * - hB_eq hB2;omega):=by
       cases Lb with
       | nil => simp at hB_eq;clear * - hB_eq hB2;omega
       | cons a t => simp [_r]
     rw [hm1] at h1;clear * - h1;omega
   by_cases hp3_eq : p=3
   · have hw3_eq : w=3:=by clear * - hp3_eq hw3 hB_gap hBk;omega
     have hCj : C=j+1:=by clear * - hp3_eq hsum_rem hBk hjC;omega
     have hv4_eq : v=4:=by clear * - hp3_eq hw3_eq hwv7 hC_gap hCj;omega
     have hK_Bm1 : (q - 2) - (B - 1)=C:=by clear * - hBk hCj hkj hq5;omega
     have hLb_last2 : 2≤ _p Lb 1:=by
       have h1:=_an hLb_sort hLb_pos
         (by rw [← hB_eq,← hSB_eq];exact hSB_w3 hw3_eq) (k:=1) le_rfl
         (by clear * - hB_eq hB2;omega)
       clear * - h1;omega
     have hMc_C : _p Lc C=S_C:=by
       rw [hC_eq,_p,Nat.sub_self,List.drop_zero,← hSC_eq]
     have hmc_C : _r Lc C=S_C:=by
       rw [hC_eq,_r,List.take_length,← hSC_eq]
     refine ⟨B - 1,by clear * - hK_Bm1 hBk hCj hkj hq5;omega,
       by clear * - hBk hkj hq5;omega,?_,?_,?_,?_,?_,?_⟩
     · rw [hMb_Bm1];clear * - hp3_eq hw3_eq hs2 hSB_id hLb0_le;omega
     · rw [hK_Bm1,hmc_C];clear * - hp3_eq hv4_eq hSC_id;omega
     · rw [hK_Bm1,hmc_C,hMb_Bm1];clear * - hp3_eq hw3_eq hv4_eq hSB_id hSC_id hLb0_le;omega
     · clear * - hp3_eq hw3_eq hSB_id hLb_last hLb_last2;omega
     · rw [hK_Bm1,hMc_C];clear * - hp3_eq hv4_eq hs2 hSC_id;omega
     · rw [hK_Bm1,hMc_C];clear * - hp3_eq hw3_eq hv4_eq hSB_id hSC_id hLb_last hLb_last2;omega
   · have hp4_eq : p=4:=by clear * - hp3 hp5 hp3_eq;omega
     have hCj : C=j+2:=by clear * - hp4_eq hsum_rem hBk hjC;omega
     have hv3_eq : v=3:=by clear * - hp4_eq hv3 hC_gap hCj;omega
     have hw4_eq : w=4:=by clear * - hp4_eq hv3_eq hwv7 hB_gap hBk;omega
     have hK_Bm1 : (q - 2) - (B - 1)=C - 1:=by clear * - hBk hCj hkj hq5;omega
     have hLc_last_le2 : _p Lc 1≤ 2:=by
       have h1:=_J Lc (k:=C - 1) (by clear * - hC_eq hC2;omega)
       rw [← hC_eq,← hSC_eq,show C - (C - 1)=1 by clear * - hC2;omega] at h1
       have hj1 : j+1=C - 1:=by clear * - hCj;omega
       rw [hj1] at hQ1';clear * - h1 hQ1' hSC_id hp4_eq hv3_eq;omega
     have hLc_last_ge2 : 2≤ _p Lc 1:=by
       have h1:=_an hLc_sort hLc_pos
         (by rw [← hC_eq,← hSC_eq];exact hSC_v3 hv3_eq) (k:=1) le_rfl
         (by clear * - hC_eq hC2;omega)
       clear * - h1;omega
     have hmc_Cm1 : _r Lc (C - 1)=S_C - 2:=by
       have h1:=_J Lc (k:=C - 1) (by clear * - hC_eq hC2;omega)
       rw [← hC_eq,← hSC_eq,show C - (C - 1)=1 by clear * - hC2;omega] at h1
       clear * - h1 hLc_last_le2 hLc_last_ge2;omega
     have hm1_c : _r Lc 1=Lc[0]'(by clear * - hC_eq hC2;omega):=by
       cases Lc with
       | nil => simp at hC_eq;clear * - hC_eq hC2;omega
       | cons a t => simp [_r]
     have hMc_Cm1 : _p Lc (C - 1)=S_C - Lc[0]'(by clear * - hC_eq hC2;omega):=by
       have h1:=_J Lc (k:=1) (by clear * - hC_eq hC2;omega)
       rw [← hC_eq,← hSC_eq,hm1_c] at h1;clear * - h1;omega
     have hLc0_le2 : Lc[0]'(by clear * - hC_eq hC2;omega)≤ 2:=by
       have h1:=_au hLc_sort (k:=1) (by clear * - hC_eq hC2;omega)
       clear * - h1 hm1_c hLc_last_le2;omega
     have hSB_gt_B : B < S_B:=by clear * - hSB_id hp4_eq hw4_eq hBk hkj hs2 hq5;omega
     have hLb_last2 : 2≤ _p Lb 1:=by
       have h1:=_an hLb_sort hLb_pos
         (by rw [← hB_eq,← hSB_eq];exact hSB_gt_B) (k:=1) le_rfl
         (by clear * - hB_eq hB2;omega)
       clear * - h1;omega
     refine ⟨B - 1,by clear * - hK_Bm1 hBk hCj hkj hq5;omega,
       by clear * - hBk hkj hq5;omega,?_,?_,?_,?_,?_,?_⟩
     · rw [hMb_Bm1];clear * - hp4_eq hw4_eq hs2 hSB_id hLb0_le;omega
     · rw [hK_Bm1,hmc_Cm1];clear * - hp4_eq hv3_eq hq5 hSC_id;omega
     · rw [hK_Bm1,hmc_Cm1,hMb_Bm1];clear * - hp4_eq hw4_eq hv3_eq hSB_id hSC_id hLb0_le;omega
     · clear * - hp4_eq hw4_eq hSB_id hLb_last hLb_last2;omega
     · rw [hK_Bm1,hMc_Cm1];clear * - hp4_eq hv3_eq hs2 hSC_id hLc0_le2;omega
     · rw [hK_Bm1,hMc_Cm1];clear * - hp4_eq hw4_eq hv3_eq hSB_id hSC_id hLb_last hLb_last2 hLc0_le2;omega

private lemma _bK {q s w v mb Mb mb1 mc1 Mc Mc1 lb0 lc0 : ℕ}
   (hs2 : 2≤ s) (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hlb0 : lb0≤ w) (hlc0 : lc0≤ v) (hsum_heads : lb0+lc0≤ w+v - 1)
   (hGCb : mb1≤ Mb+lb0) (hGCc : mc1≤ Mc+lc0)
   (hMc_inc : Mc+1≤ Mc1) (hmb_inc : mb+1≤ mb1)
   (hmb_le : mb≤ Mb) (hmc_le : mc1≤ Mc1)
   (h12' : ¬ (¬ (q≤ Mc+1+v - 2) ∧ ¬ (q≤ Mb+w - 2)))
   (h21' : ¬ (¬ (mb1+2≤ q+s) ∧ ¬ (mc1+3≤ q+s)))
   (hjump : ¬ ((¬ (q≤ Mc+1+v - 2)→ mc1+3≤ q+s∧q≤ Mb+w - 2∧mc1+3≤ Mb+w) ∧
               (¬ (mb1+2≤ q+s)→ mc1+3≤ q+s∧q≤ Mb+w - 2∧mc1+3≤ Mb+w) ∧
               (¬ (mb1+2≤ Mc+1+v)→ mc1+3≤ q+s∧q≤ Mb+w - 2∧mc1+3≤ Mb+w))) :
   q≤ Mb+1+w - 2 ∧
   mc1+2≤ q+s ∧
   mc1+2≤ Mb+1+w ∧
   mb+3≤ q+s ∧
   q≤ Mc1+v - 2 ∧
   mb+3≤ Mc1+v:=by
 let P1:=q≤ Mc+1+v - 2;let P2:=mb1+2≤ q+s;let P3:=mb1+2≤ Mc+1+v;let Q1:=mc1+3≤ q+s;let Q2:=q≤ Mb+w - 2;let Q3:=mc1+3≤ Mb+w
 have hpair : (¬ P1 ∧ ¬ Q1)∨(¬ P1 ∧ ¬ Q3)∨(¬ P2 ∧ ¬ Q2)∨(¬ P2 ∧ ¬ Q3) ∨
     (¬ P3 ∧ ¬ Q1)∨(¬ P3 ∧ ¬ Q2)∨(P1∧Q1 ∧ ¬ P3 ∧ ¬ Q3):=by
   by_contra h
   apply hjump;refine ⟨fun h1 => ⟨?_,?_,?_⟩,fun h2 => ⟨?_,?_,?_⟩,fun h3 => ⟨?_,?_,?_⟩⟩
   · by_contra hq1;exact h (Or.inl ⟨h1,hq1⟩)
   · by_contra hq2;exact h12' ⟨h1,hq2⟩
   · by_contra hq3;exact h (Or.inr (Or.inl ⟨h1,hq3⟩))
   · by_contra hq1;exact h21' ⟨h2,hq1⟩
   · by_contra hq2;exact h (Or.inr (Or.inr (Or.inl ⟨h2,hq2⟩)))
   · by_contra hq3;exact h (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2,hq3⟩))))
   · by_contra hq1;exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3,hq1⟩)))))
   · by_contra hq2;exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3,hq2⟩))))))
   · by_contra hq3
     by_cases hp1 : P1
     · by_cases hq1 : Q1
       · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp1,hq1,h3,hq3⟩))))))
       · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3,hq1⟩)))))
     · exact h (Or.inr (Or.inl ⟨hp1,hq3⟩))
 rcases hpair with ⟨hP1,hQ1⟩ | ⟨hP1,hQ3⟩ | ⟨hP2,hQ2⟩ | ⟨hP2,hQ3⟩ |
     ⟨hP3,hQ1⟩ | ⟨hP3,hQ2⟩ | ⟨hP1,hQ1,hP3,hQ3⟩
 · have hQ2 : Q2:=by by_contra h;exact h12' ⟨hP1,h⟩
   have hP2 : P2:=by by_contra h;exact h21' ⟨h,hQ1⟩
   dsimp only [P1,P2,Q1,Q2] at hP1 hP2 hQ1 hQ2
   refine ⟨by clear * - hw3 hQ2;omega,
     by clear * - hs2 hv3 hlc0 hGCc hP1;omega,
     by clear * - hv3 hlc0 hGCc hP1 hQ2;omega,
     by clear * - hmb_inc hP2;omega,
     by clear * - hs2 hv3 hmc_le hQ1;omega,
     by clear * - hs2 hv3 hlc0 hGCc hmc_le hmb_inc hP1 hP2 hQ1;omega⟩
 · have hQ2 : Q2:=by by_contra h;exact h12' ⟨hP1,h⟩
   dsimp only [P1,Q2,Q3] at hP1 hQ2 hQ3
   refine ⟨by clear * - hw3 hQ2;omega,
     by clear * - hs2 hv3 hlc0 hGCc hP1;omega,
     by clear * - hv3 hlc0 hGCc hP1 hQ2;omega,
     by clear * - hs2 hw3 hv3 hlc0 hGCc hmb_le hP1 hQ3;omega,
     by clear * - hv3 hmc_le hQ2 hQ3;omega,
     by clear * - hw3 hv3 hlc0 hGCc hmc_le hmb_le hP1 hQ2 hQ3;omega⟩
 · have hP1 : P1:=by by_contra h;exact h12' ⟨h,hQ2⟩
   have hQ1 : Q1:=by by_contra h;exact h21' ⟨hP2,h⟩
   dsimp only [P1,P2,Q1,Q2] at hP1 hP2 hQ1 hQ2
   refine ⟨by clear * - hs2 hw3 hlb0 hGCb hP2;omega,
     by clear * - hQ1;omega,
     by clear * - hs2 hw3 hlb0 hGCb hP2 hQ1;omega,
     by clear * - hs2 hw3 hmb_le hQ2;omega,
     by clear * - hv3 hMc_inc hP1;omega,
     by clear * - hw3 hv3 hMc_inc hmb_le hP1 hQ2;omega⟩
 · have hQ1 : Q1:=by by_contra h;exact h21' ⟨hP2,h⟩
   dsimp only [P2,Q1,Q3] at hP2 hQ1 hQ3
   refine ⟨by clear * - hs2 hw3 hlb0 hGCb hP2;omega,
     by clear * - hQ1;omega,
     by clear * - hlb0 hGCb hP2 hQ1 hQ3;omega,
     by clear * - hw3 hmb_le hQ1 hQ3;omega,
     by clear * - hs2 hw3 hv3 hlb0 hGCb hmc_le hP2 hQ3;omega,
     by clear * - hwv7 hmc_le hmb_le hQ3;omega⟩
 · have hP2 : P2:=by by_contra h;exact h21' ⟨h,hQ1⟩
   dsimp only [P2,P3,Q1] at hP2 hP3 hQ1
   refine ⟨by clear * - hs2 hw3 hv3 hsum_heads hGCb hGCc hP2 hP3 hQ1;omega,
     by clear * - hlc0 hGCc hP2 hP3;omega,
     by clear * - hw3 hv3 hsum_heads hGCb hGCc hP3;omega,
     by clear * - hmb_inc hP2;omega,
     by clear * - hs2 hv3 hmc_le hQ1;omega,
     by clear * - hv3 hlc0 hGCc hmc_le hmb_inc hP2 hP3 hQ1;omega⟩
 · have hP1 : P1:=by by_contra h;exact h12' ⟨h,hQ2⟩
   dsimp only [P1,P3,Q2] at hP1 hP3 hQ2
   refine ⟨by clear * - hw3 hlb0 hGCb hP1 hP3;omega,
     by clear * - hs2 hw3 hv3 hsum_heads hGCb hGCc hP3 hQ2;omega,
     by clear * - hw3 hv3 hsum_heads hGCb hGCc hP3;omega,
     by clear * - hs2 hw3 hmb_le hQ2;omega,
     by clear * - hv3 hMc_inc hP1;omega,
     by clear * - hw3 hv3 hMc_inc hmb_le hP1 hQ2;omega⟩
 · dsimp only [P1,P3,Q1,Q3] at hP1 hP3 hQ1 hQ3
   refine ⟨by clear * - hw3 hv3 hlb0 hGCb hP1 hP3;omega,
     by clear * - hQ1;omega,
     by clear * - hw3 hv3 hsum_heads hGCb hGCc hP3;omega,
     by clear * - hw3 hmb_le hQ1 hQ3;omega,
     by clear * - hv3 hMc_inc hP1;omega,
     by clear * - hwv7 hmc_le hmb_le hQ3;omega⟩

private lemma _bc {p q s w v B C S_B S_C : ℕ}
   {Lb Lc : List ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hpq : p≤ q) (hs2 : 2≤ s)
   (hw3 : 3≤ w) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hLb_pos : ∀ x ∈ Lb,1≤ x) (hLc_pos : ∀ y ∈ Lc,1≤ y)
   (hLb_le : ∀ x ∈ Lb,x≤ w) (hLc_le : ∀ y ∈ Lc,y≤ v)
   (hB_eq : B=Lb.length) (hC_eq : C=Lc.length)
   (hSB_eq : S_B=Lb.sum) (hSC_eq : S_C=Lc.sum)
   (hB2 : 2≤ B) (hC2 : 2≤ C)
   (hhead : Lc[0]'(by omega)≤ 2 ∨
     (3≤ Lb[0]'(by omega)∧3≤ Lc[0]'(by omega) ∧
       Lb[0]'(by omega)+Lc[0]'(by omega)≤ w+v - 1))
   (hBC_sum : B+C=p+q - 4)
   (hSB_id : S_B+w+1=p+q+s)
   (hSC_id : S_C+v+1=p+q+s)
   (hSB_w3 : w=3→ B < S_B) (hSC_v3 : v=3→ C < S_C) :
   (∃ jc : ℕ,(q - 2) - B≤ jc∧jc≤ min C (q - 2) ∧
     q≤ _p Lc jc+1+v - 2 ∧
     _r Lb ((q - 2) - jc)+2≤ q+s ∧
     _r Lb ((q - 2) - jc)+2≤ _p Lc jc+1+v ∧
     _r Lc jc+3≤ q+s ∧
     q≤ _p Lb ((q - 2) - jc)+w - 2 ∧
     _r Lc jc+3≤ _p Lb ((q - 2) - jc)+w) ∨
   (∃ kb : ℕ,(q - 2) - C≤ kb∧kb≤ min B (q - 2) ∧
     q≤ _p Lb kb+1+w - 2 ∧
     _r Lc ((q - 2) - kb)+2≤ q+s ∧
     _r Lc ((q - 2) - kb)+2≤ _p Lb kb+1+w ∧
     _r Lb kb+3≤ q+s ∧
     q≤ _p Lc ((q - 2) - kb)+v - 2 ∧
     _r Lb kb+3≤ _p Lc ((q - 2) - kb)+v):=by
 let K:=q - 2;let lo':=K - B;let hi':=min C K
 have hlohi' : lo'≤ hi':=by clear * - hp3 hq5 hBC_sum;simp only [lo',hi',K];omega
 let P₁' : ℕ → Prop:=fun j => q≤ _p Lc j+1+v - 2;let P₂' : ℕ → Prop:=fun j => _r Lb (K - j)+2≤ q+s;let P₃' : ℕ → Prop:=fun j => _r Lb (K - j)+2≤ _p Lc j+1+v;let Q₁' : ℕ → Prop:=fun j => _r Lc j+3≤ q+s;let Q₂' : ℕ → Prop:=fun j => q≤ _p Lb (K - j)+w - 2;let Q₃' : ℕ → Prop:=fun j => _r Lc j+3≤ _p Lb (K - j)+w
 by_cases hcb : ∃ j,lo'≤ j∧j≤ hi'∧P₁' j∧P₂' j∧P₃' j∧Q₁' j∧Q₂' j∧Q₃' j
 · exact Or.inl hcb
 · right
   have hP_hi' : P₁' hi'∧P₂' hi'∧P₃' hi' :=
     _bZ hp3 hq5 hs2 hw3 hv3 hLb_pos hLc_pos hB_eq hC_eq hSB_eq hSC_eq
       hBC_sum hSB_id hSC_id
   have hQ_lo' : Q₁' lo'∧Q₂' lo'∧Q₃' lo' :=
     _c0 hp3 hq5 hs2 hw3 hv3 hLb_sort hLc_sort hLb_pos hLc_pos hB_eq hC_eq
       hSB_eq hSC_eq hBC_sum hSB_id hSC_id hSB_w3 hSC_v3
   have hex_jump : ∃ j,lo'≤ j∧j < hi' ∧
       ¬ ((¬ P₁' j→ Q₁' (j+1)∧Q₂' (j+1)∧Q₃' (j+1)) ∧
          (¬ P₂' j→ Q₁' (j+1)∧Q₂' (j+1)∧Q₃' (j+1)) ∧
          (¬ P₃' j→ Q₁' (j+1)∧Q₂' (j+1)∧Q₃' (j+1))):=by
     by_contra hnone
     push Not at hnone;exact hcb (_bf hlohi' P₁' P₂' P₃' Q₁' Q₂' Q₃' hP_hi' hQ_lo' hnone)
   rcases hex_jump with ⟨j,hj_lo,hj_hi,hjump⟩
   have hjC : j < C:=by clear * - hj_hi;simp only [hi'] at hj_hi;omega
   obtain ⟨k,hk_eq⟩ : ∃ n,n=K - (j+1):=⟨_,rfl⟩
   have hkB : k < B:=by clear * - hj_lo hj_hi hk_eq;simp only [lo',hi',K] at hj_lo hj_hi;omega
   have hkj : k+j=q - 3:=by clear * - hq5 hj_hi hk_eq;simp only [hi',K] at hj_hi;omega
   have hKj : K - j=k+1:=by clear * - hj_hi hk_eq;simp only [hi',K] at hj_hi;omega
   have hKjj : K - (j+1)=k:=hk_eq.symm
   have hKk : (q - 2) - k=j+1:=by clear * - hq5 hkj;omega
   have hLb0_le : Lb[0]'(by clear * - hB_eq hB2;omega)≤ w :=
     hLb_le _ (getElem_mem (by clear * - hB_eq hB2;omega))
   have hLc0_le : Lc[0]'(by clear * - hC_eq hC2;omega)≤ v :=
     hLc_le _ (getElem_mem (by clear * - hC_eq hC2;omega))
   have h12' : ¬ (¬ P₁' j ∧ ¬ Q₂' (j+1)):=by
     simp only [P₁',Q₂',hKjj]
     exact _c5 hp3 hq5 hpq hs2 hw3 hv3 hLb_sort hLc_sort hB_eq hC_eq hSB_eq hSC_eq
       hB2 hC2 hhead hBC_sum hkj hkB hjC hSB_id hSC_id
   by_cases h21_hit : ¬ P₂' j ∧ ¬ Q₁' (j+1)
   · rcases h21_hit with ⟨hP2',hQ1'⟩;simp only [P₂',Q₁',hKj] at hP2' hQ1'
     exact _bS hp3 hq5 hpq hs2 hw3 hv3 hwv7 hLb_sort hLc_sort hLb_pos hLc_pos
       hB_eq hC_eq hSB_eq hSC_eq hB2 hC2 hLb0_le hBC_sum hkj hkB hjC hSB_id hSC_id
       hSB_w3 hSC_v3 hP2' hQ1'
   · have hsum_heads : Lb[0]'(by clear * - hB_eq hB2;omega) +
         Lc[0]'(by clear * - hC_eq hC2;omega)≤ w+v - 1:=by
       rcases hhead with hLc2 | ⟨_,_,hsum⟩
       · clear * - hv3 hLb0_le hLc2;omega
       · exact hsum
     have hGCb : _r Lb (k+1)≤ _p Lb k+Lb[0]'(by clear * - hB_eq hB2;omega) :=
       _av hLb_sort (by clear * - hB_eq hkB;omega)
     have hGCc : _r Lc (j+1)≤ _p Lc j+Lc[0]'(by clear * - hC_eq hC2;omega) :=
       _av hLc_sort (by clear * - hC_eq hjC;omega)
     have hMc_inc : _p Lc j+1≤ _p Lc (j+1) :=
       _by hLc_pos (by clear * - hC_eq hjC;omega)
     have hmb_inc : _r Lb k+1≤ _r Lb (k+1):=by
       have hklt : k < Lb.length:=by clear * - hB_eq hkB;omega
       simp only [_r,List.take_add_one,List.getElem?_eq_getElem hklt,
         Option.toList_some,sum_append,List.sum_singleton]
       have hpos:=hLb_pos Lb[k] (getElem_mem hklt);clear * - hpos;omega
     have hmb_le : _r Lb k≤ _p Lb k :=
       _au hLb_sort (by clear * - hB_eq hkB;omega)
     have hmc_le : _r Lc (j+1)≤ _p Lc (j+1) :=
       _au hLc_sort (by clear * - hC_eq hjC;omega)
     simp only [P₁',P₂',P₃',Q₁',Q₂',Q₃',hKj,hKjj] at h12' h21_hit hjump
     have hres:=_bK hs2 hw3 hv3 hwv7 hLb0_le hLc0_le hsum_heads
       hGCb hGCc hMc_inc hmb_inc hmb_le hmc_le h12' h21_hit hjump
     refine ⟨k,by clear * - hq5 hkj hjC;omega,by clear * - hq5 hkj hkB;omega,?_,?_,?_,?_,?_,?_⟩
     · exact hres.1
     · rw [hKk];exact hres.2.1
     · rw [hKk];exact hres.2.2.1
     · exact hres.2.2.2.1
     · rw [hKk];exact hres.2.2.2.2.1
     · rw [hKk];exact hres.2.2.2.2.2

private lemma _bg {d p q s w v : ℕ} {b c : Multiset ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hb : Branch d b) (hc : Branch d c)
   (hbc_card : b.card+c.card=p+q) (hb4 : 4≤ b.card) (hc4 : 4≤ c.card)
   (h1b : 1 ∈ b) (h1c : 1 ∈ c)
   (hw_mem : w ∈ b) (hw_max : ∀ x ∈ b,x≤ w) (hw3 : 3≤ w)
   (hv_mem : v ∈ c) (hv_max : ∀ y ∈ c,y≤ v) (hv3 : 3≤ v) (hwv7 : 7≤ w+v)
   (hbr2 : 2≤ (b.filter (2≤ ·)).card) (hcr2 : 2≤ (c.filter (2≤ ·)).card)
   (hnot_eq : (∃ x ∈ (b.erase w).erase 1,x < w)∨(∃ y ∈ (c.erase v).erase 1,y < v)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have h1b' : 1 ∈ b.erase w:=(mem_erase_of_ne (by omega)).mpr h1b
 have h1c' : 1 ∈ c.erase v:=(mem_erase_of_ne (by omega)).mpr h1c
 set bp_m:=(b.erase w).erase 1;set cp_m:=(c.erase v).erase 1
 have hb_dec : b=w::ₘ1::ₘbp_m:=by
   rw [cons_erase h1b',cons_erase hw_mem]
 have hc_dec : c=v::ₘ1::ₘcp_m:=by
   rw [cons_erase h1c',cons_erase hv_mem]
 set Lb:=bp_m.sort (· ≤ ·);set Lc:=cp_m.sort (· ≤ ·);have hLb_coe : (Lb : Multiset ℕ)=bp_m:=bp_m.sort_eq (· ≤ ·);have hLc_coe : (Lc : Multiset ℕ)=cp_m:=cp_m.sort_eq (· ≤ ·);have hLb_sort : Lb.Pairwise (· ≤ ·):=Multiset.pairwise_sort _ _;have hLc_sort : Lc.Pairwise (· ≤ ·):=Multiset.pairwise_sort _ _
 have hLb_pos : ∀ x ∈ Lb,1≤ x:=fun x hx => by
   have hx' : x ∈ b:=Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (hLb_coe ▸ mem_coe.mpr hx));have:=hb.1 x hx';omega
 have hLc_pos : ∀ y ∈ Lc,1≤ y:=fun y hy => by
   have hy' : y ∈ c:=Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (hLc_coe ▸ mem_coe.mpr hy));have:=hc.1 y hy';omega
 have hLb_le : ∀ x ∈ Lb,x≤ w:=fun x hx =>
   hw_max x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (hLb_coe ▸ mem_coe.mpr hx)))
 have hLc_le : ∀ y ∈ Lc,y≤ v:=fun y hy =>
   hv_max y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (hLc_coe ▸ mem_coe.mpr hy)))
 have hB_card : Lb.length+2=b.card:=by
   have h1:=congrArg Multiset.card hb_dec;rw [← hLb_coe,card_cons,card_cons,coe_card] at h1;omega
 have hC_card : Lc.length+2=c.card:=by
   have h1:=congrArg Multiset.card hc_dec;rw [← hLc_coe,card_cons,card_cons,coe_card] at h1;omega
 have hSB_id : Lb.sum+w+1=p+q+s:=by
   have h1:=congrArg Multiset.sum hb_dec;rw [hb.2.1,← hLb_coe,Multiset.sum_cons,Multiset.sum_cons,sum_coe] at h1;omega
 have hSC_id : Lc.sum+v+1=p+q+s:=by
   have h1:=congrArg Multiset.sum hc_dec;rw [hc.2.1,← hLc_coe,Multiset.sum_cons,Multiset.sum_cons,sum_coe] at h1;omega
 have hB2 : 2≤ Lb.length:=by omega
 have hC2 : 2≤ Lc.length:=by omega
 have hSB_w3 : w=3→ Lb.length < Lb.sum:=fun _ => by
   have hfil : (b.filter (2≤ ·)).card=1+(bp_m.filter (2≤ ·)).card:=by
     rw [hb_dec,Multiset.filter_cons_of_pos _ (by omega),Multiset.filter_cons_of_neg _ (by omega),
       card_cons];omega
   have hbp_ge2 : (bp_m.filter (2≤ ·))≠ 0:=by
     intro h0;rw [h0,card_zero] at hfil;omega
   rcases exists_mem_of_ne_zero hbp_ge2 with ⟨x,hx⟩;have hx_mem : x ∈ Lb:=mem_coe.mp (hLb_coe.symm ▸ (Multiset.mem_filter.mp hx).1);have hx2 : 2≤ x:=(Multiset.mem_filter.mp hx).2;rcases List.append_of_mem hx_mem with ⟨l1,l2,hl⟩
   have h1:=_a8 (L:=l1) (a:=1) (fun z hz => hLb_pos z (by rw [hl];simp [hz]))
   have h2:=_a8 (L:=l2) (a:=1) (fun z hz => hLb_pos z (by rw [hl];simp [hz]))
   rw [hl];simp only [List.length_append,length_cons,sum_append,List.sum_cons];omega
 have hSC_v3 : v=3→ Lc.length < Lc.sum:=fun _ => by
   have hfil : (c.filter (2≤ ·)).card=1+(cp_m.filter (2≤ ·)).card:=by
     rw [hc_dec,Multiset.filter_cons_of_pos _ (by omega),Multiset.filter_cons_of_neg _ (by omega),
       card_cons];omega
   have hcp_ge2 : (cp_m.filter (2≤ ·))≠ 0:=by
     intro h0;rw [h0,card_zero] at hfil;omega
   rcases exists_mem_of_ne_zero hcp_ge2 with ⟨y,hy⟩;have hy_mem : y ∈ Lc:=mem_coe.mp (hLc_coe.symm ▸ (Multiset.mem_filter.mp hy).1);have hy2 : 2≤ y:=(Multiset.mem_filter.mp hy).2;rcases List.append_of_mem hy_mem with ⟨l1,l2,hl⟩
   have h1:=_a8 (L:=l1) (a:=1) (fun z hz => hLc_pos z (by rw [hl];simp [hz]))
   have h2:=_a8 (L:=l2) (a:=1) (fun z hz => hLc_pos z (by rw [hl];simp [hz]))
   rw [hl];simp only [List.length_append,length_cons,sum_append,List.sum_cons];omega
 have hLb0_lt : (∃ x ∈ bp_m,x < w)→ Lb[0]'(by omega) < w:=by
   rintro ⟨x,hx,hxw⟩
   have hxL : x ∈ Lb:=mem_coe.mp (hLb_coe.symm ▸ hx);rcases getElem_of_mem hxL with ⟨i,hi,rfl⟩
   cases i with
   | zero => exact hxw
   | succ m =>
     have hrel:=List.pairwise_iff_getElem.mp hLb_sort 0 (m+1) (by omega) hi (by omega)
     omega
 have hLc0_lt : (∃ y ∈ cp_m,y < v)→ Lc[0]'(by omega) < v:=by
   rintro ⟨y,hy,hyv⟩
   have hyL : y ∈ Lc:=mem_coe.mp (hLc_coe.symm ▸ hy);rcases getElem_of_mem hyL with ⟨i,hi,rfl⟩
   cases i with
   | zero => exact hyv
   | succ m =>
     have hrel:=List.pairwise_iff_getElem.mp hLc_sort 0 (m+1) (by omega) hi (by omega)
     omega
 have hLb0_le : Lb[0]'(by omega)≤ w:=hLb_le _ (getElem_mem (by omega))
 have hLc0_le : Lc[0]'(by omega)≤ v:=hLc_le _ (getElem_mem (by omega))
 have hsum_lt : Lb[0]'(by omega)+Lc[0]'(by omega)≤ w+v - 1:=by
   rcases hnot_eq with h1 | h2
   · have:=hLb0_lt h1;omega
   · have:=hLc0_lt h2;omega
 by_cases hLc2 : Lc[0]'(by omega)≤ 2∨3≤ Lb[0]'(by omega)
 · have hhead : Lc[0]'(by omega)≤ 2 ∨
       (3≤ Lb[0]'(by omega)∧3≤ Lc[0]'(by omega) ∧
         Lb[0]'(by omega)+Lc[0]'(by omega)≤ w+v - 1):=by
     rcases hLc2 with h | h
     · exact Or.inl h
     · by_cases h2 : Lc[0]'(by omega)≤ 2
       · exact Or.inl h2
       · exact Or.inr ⟨h,by omega,hsum_lt⟩
   rcases _bc hp3 hq5 hpq hs2 hw3 hv3 hwv7 hLb_sort hLc_sort hLb_pos hLc_pos
       hLb_le hLc_le rfl rfl rfl rfl hB2 hC2 hhead (by omega) hSB_id hSC_id hSB_w3 hSC_v3 with
     ⟨jc,hlo,hhi,h1,h2,h3,h4,h5,h6⟩ | ⟨kb,hlo,hhi,h1,h2,h3,h4,h5,h6⟩
   · exact _ak (_ag hp3 hq5 hs2 hd_eq hv3 hw3 (by omega)
       hc_dec hb_dec hLc_coe hLb_coe hLc_sort hLb_sort hLc_pos hLb_pos hLc_le hLb_le
       rfl rfl rfl rfl (by omega) hSC_id hSB_id hlo hhi h1 h2 h3 h4 h5 h6)
   · exact _ag hp3 hq5 hs2 hd_eq hw3 hv3 hwv7
       hb_dec hc_dec hLb_coe hLc_coe hLb_sort hLc_sort hLb_pos hLc_pos hLb_le hLc_le
       rfl rfl rfl rfl (by omega) hSB_id hSC_id hlo hhi h1 h2 h3 h4 h5 h6
 · have hLb2 : Lb[0]'(by omega)≤ 2:=by omega
   rcases _bc hp3 hq5 hpq hs2 hv3 hw3 (by omega) hLc_sort hLb_sort hLc_pos hLb_pos
       hLc_le hLb_le rfl rfl rfl rfl hC2 hB2 (Or.inl hLb2) (by omega) hSC_id hSB_id hSC_v3 hSB_w3 with
     ⟨kb,hlo,hhi,h1,h2,h3,h4,h5,h6⟩ | ⟨jc,hlo,hhi,h1,h2,h3,h4,h5,h6⟩
   · exact _ag hp3 hq5 hs2 hd_eq hw3 hv3 hwv7
       hb_dec hc_dec hLb_coe hLc_coe hLb_sort hLc_sort hLb_pos hLc_pos hLb_le hLc_le
       rfl rfl rfl rfl (by omega) hSB_id hSC_id hlo hhi h1 h2 h3 h4 h5 h6
   · exact _ak (_ag hp3 hq5 hs2 hd_eq hv3 hw3 (by omega)
       hc_dec hb_dec hLc_coe hLb_coe hLc_sort hLb_sort hLc_pos hLb_pos hLc_le hLb_le
       rfl rfl rfl rfl (by omega) hSC_id hSB_id hlo hhi h1 h2 h3 h4 h5 h6)

private lemma _bH {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let x':=_h x;let y':=_h y * t;let z':=t * _h z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   x' 0=0∧y' u.succ=0∧y' 0=(y u).succ∧z' 0=u.succ ∧
   oL y' 0=oL y u+1∧oL z' 0=oL z u+1 ∧
   (∀ e : Fin m,oL x' e.succ=oL x e) ∧
   (∀ e : Fin m,y' e.succ=if e=u then 0 else (y e).succ) ∧
   (∀ e : Fin m,x e=e→ x' e.succ=e.succ):=by
 intro t x' y' z'
 have hxyz' : x' * y' * z'=1:=by
   calc x' * y' * z'=_h x * _h y * (t * t) * _h z:=by
         simp only [x',y',z',mul_assoc]
     _=_h (x * y * z):=by
         simp only [t,swap_mul_self,mul_one,← _aQ]
     _=1:=by rw [hxyz,_br]

 rcases _ca hxyz htr u with ⟨_,htrA,_,_,_,_,_,_,_⟩
 have htr' : Transitive x' y' z':=by
   have ht2 : t * t=1:=swap_mul_self _ _;intro i j;rcases htrA (t i) (t j) with ⟨g,hg,hgi⟩;refine ⟨t * g * t,?_,?_⟩
   · have hsub : Subgroup.closure ({t * _h x * t,t * _h y,_h z * t} : Set (Perm (Fin (m+1)))) ≤
         Subgroup.comap (MulAut.conj t).toMonoidHom
           (Subgroup.closure ({x',y',z'} : Set (Perm (Fin (m+1))))):=by
       rw [closure_le];intro p hp;change t * p * t⁻¹ ∈ Subgroup.closure ({x',y',z'} : Set (Perm (Fin (m+1))));rw [swap_inv];simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp;rcases hp with rfl | rfl | rfl
       · have heq : t * (t * _h x * t) * t=x':=by
           calc t * (t * _h x * t) * t=(t * t) * _h x * (t * t):=by group
             _=x':=by rw [ht2,one_mul,mul_one]
         rw [heq];exact subset_closure (by simp)
       · have heq : t * (t * _h y) * t=y':=by
           calc t * (t * _h y) * t=(t * t) * (_h y * t):=by group
             _=y':=by rw [ht2,one_mul]
         rw [heq];exact subset_closure (by simp)
       · have heq : t * (_h z * t) * t=z':=by
           calc t * (_h z * t) * t=(t * _h z) * (t * t):=by group
             _=z':=by rw [ht2,mul_one]
         rw [heq];exact subset_closure (by simp)
     have hmem : t * g * t⁻¹ ∈ Subgroup.closure ({x',y',z'} : Set (Perm (Fin (m+1)))) :=
       hsub hg
     rwa [swap_inv] at hmem
   · simp only [Perm.mul_apply,hgi,t,swap_apply_self]
 have hfx' : fullCycleType x'=fullCycleType x+{1}:=by
   rw [show x'=_h x from rfl,_G]
 have hny : ¬ (_h y).SameCycle u.succ 0:=_o y u;have hnz : ¬ (_h z).SameCycle u.succ 0:=_o z u
 have hfy' : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_v (_h y) hny;rw [_y,_M,_G] at h
   have h2 : fullCycleType y'+{oL y u}+{1}=(fullCycleType y+{oL y u+1})+{1}:=by
     calc fullCycleType y'+{oL y u}+{1}
         = fullCycleType y'+{oL y u,1}:=by
           rw [show ({oL y u,1} : Multiset ℕ)={oL y u}+{1} from rfl,add_assoc]
       _=fullCycleType y+{1}+{oL y u+1}:=h
       _=(fullCycleType y+{oL y u+1})+{1}:=by abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_a7 (_h z) hnz;rw [_y,_M,_G] at h
   have h2 : fullCycleType z'+{oL z u}+{1}=(fullCycleType z+{oL z u+1})+{1}:=by
     calc fullCycleType z'+{oL z u}+{1}
         = fullCycleType z'+{oL z u,1}:=by
           rw [show ({oL z u,1} : Multiset ℕ)={oL z u}+{1} from rfl,add_assoc]
       _=fullCycleType z+{1}+{oL z u+1}:=h
       _=(fullCycleType z+{oL z u+1})+{1}:=by abel
   exact add_right_cancel h2
 have hy_u : y' u.succ=0:=by
   simp only [y',t,Perm.mul_apply,swap_apply_left,_U]
 have hy_0 : y' 0=(y u).succ:=by
   simp only [y',t,Perm.mul_apply,swap_apply_right,_s]
 have hz_0 : z' 0=u.succ:=by
   simp only [z',t,Perm.mul_apply,_U,swap_apply_right]
 have hoy0 : oL y' 0=oL y u+1:=by
   have hsc : y'.SameCycle u.succ 0:=⟨1,by rw [zpow_one];exact hy_u⟩
   rw [← _k hsc,_a1 (_h y) hny,_y,_M]
 have hoz0 : oL z' 0=oL z u+1:=by
   have hsc : z'.SameCycle u.succ 0 :=
     Equiv.Perm.SameCycle.symm ⟨1,by rw [zpow_one];exact hz_0⟩
   rw [← _k hsc,_aD (_h z) hnz,_y,_M]
 refine ⟨hxyz',htr',hfx',hfy',hfz',_U x,hy_u,hy_0,hz_0,hoy0,hoz0,?_,?_,?_⟩
 · intro e;exact _y x e
 · intro e
   by_cases he : e=u
   · subst he;simp [hy_u]
   · simp only [he,↓reduceIte,y',t,Perm.mul_apply];rw [swap_apply_of_ne_of_ne (fun h => he (Fin.succ_inj.mp h)) (Fin.succ_ne_zero e),_s]
 · intro e hfix;simp [x',_s,hfix]

private def _be (d f : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (a v : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=f::ₘMultiset.replicate (d - f) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   x a=a∧x v=v∧y a=v∧a≠ v∧y v≠ a∧y v≠ v ∧
   oL x (y v)=f∧(f=1→ y v≠ a∧y v≠ v)

private def _bl (d f : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=f::ₘMultiset.replicate (d - f) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL x u=f∧x (y u)=y u∧u≠ y u

private lemma _ap {d₁ d₂ f₁ f₂ : ℕ} {b₁ c₁ b₂ c₂ : Multiset ℕ}
   (h1 : _be d₁ f₁ b₁ c₁) (h2 : _bl d₂ f₂ b₂ c₂)
   (_hf1 : 1≤ f₁) (_hf2 : 1≤ f₂) (hd1 : f₁ + 2≤ d₁) (hd2 : f₂ + 1≤ d₂) :
   _bu (d₁ + d₂ + 1) (f₂ + 2) (f₁ + 2) ((d₁ - f₁)+(d₂ - f₂) - 3)
     (1::ₘ(b₁ + b₂)) (1::ₘ(c₁ + c₂)):=by
 rcases h1 with ⟨x₁,y₁,z₁,a₁,v₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,
   hxa₁,hxv₁,hyav₁,hav₁,hyva₁,hyvv₁,hox₁,_⟩
 rcases h2 with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hox₂,hxdu₂,hu2ne⟩;let N:=d₁ + d₂ + 1;let inl' : Fin d₁ → Fin N:=fun i => (finSumFinEquiv (Sum.inl i : Fin d₁ ⊕ Fin d₂)).succ;let inr' : Fin d₂ → Fin N:=fun j => (finSumFinEquiv (Sum.inr j : Fin d₁ ⊕ Fin d₂)).succ;let x₀ : Perm (Fin N):=_h (_d x₁ x₂);let y₀ : Perm (Fin N):=_h (_d y₁ y₂);let z₀ : Perm (Fin N):=_h (_d z₁ z₂)
 have hxyz₀ : x₀ * y₀ * z₀ = 1:=by
   simp only [x₀,y₀,z₀,← _aQ,← _aO,hxyz₁,hxyz₂,_b6,_br]
 let a : Fin N:=inl' a₁;let v : Fin N:=inl' v₁;let w : Fin N:=inl' (y₁ v₁);let b : Fin N:=inr' u₂;let c : Fin N:=inr' (y₂ u₂);let zr : Fin N:=0
 have hinl_inj : Function.Injective inl':=fun _ _ h =>
   Sum.inl.inj (finSumFinEquiv.injective (Fin.succ_inj.mp h))
 have hinr_inj : Function.Injective inr':=fun _ _ h =>
   Sum.inr.inj (finSumFinEquiv.injective (Fin.succ_inj.mp h))
 have hlr_ne : ∀ i j,inl' i≠ inr' j:=fun i j h =>
   Sum.inl_ne_inr (finSumFinEquiv.injective (Fin.succ_inj.mp h))
 have h_av : a≠ v:=fun h => hav₁ (hinl_inj h);have h_wa : w≠ a:=fun h => hyva₁ (hinl_inj h);have h_wv : w≠ v:=fun h => hyvv₁ (hinl_inj h);have h_bc : b≠ c:=fun h => hu2ne (hinr_inj h);have h_az : a≠ zr:=Fin.succ_ne_zero _;have h_vz : v≠ zr:=Fin.succ_ne_zero _;have h_wz : w≠ zr:=Fin.succ_ne_zero _;have h_bz : b≠ zr:=Fin.succ_ne_zero _;have h_cz : c≠ zr:=Fin.succ_ne_zero _;have h_ab : a≠ b:=hlr_ne _ _;have h_ac : a≠ c:=hlr_ne _ _;have h_vb : v≠ b:=hlr_ne _ _;have h_vc : v≠ c:=hlr_ne _ _;have h_wb : w≠ b:=hlr_ne _ _;have h_wc : w≠ c:=hlr_ne _ _

 have hy0_a : y₀ a=v:=by simp only [y₀,a,v,inl',_s,_R,hyav₁]
 have hy0_v : y₀ v=w:=by simp only [y₀,v,w,inl',_s,_R]
 have hy0_b : y₀ b=c:=by simp only [y₀,b,c,inr',_s,_X]
 have hy0_z : y₀ zr=zr:=_U _
 have hz1_v : z₁ v₁ = a₁ := by
   have h1 : x₁ (y₁ (z₁ v₁))=v₁ := by
     have:=congrArg (fun p : Perm (Fin d₁) => p v₁) hxyz₁;simpa [Perm.mul_apply] using this
   have h2 : y₁ (z₁ v₁)=v₁ := x₁.injective (by rw [h1,hxv₁])
   exact y₁.injective (by rw [h2,hyav₁])
 have hz0_v : z₀ v=a:=by simp only [z₀,v,a,inl',_s,_R,hz1_v]
 have hz0_z : z₀ zr=zr:=_U _
 have hx0_a : x₀ a=a:=by simp only [x₀,a,inl',_s,_R,hxa₁]
 have hx0_v : x₀ v=v:=by simp only [x₀,v,inl',_s,_R,hxv₁]
 have hx0_c : x₀ c=c:=by simp only [x₀,c,inr',_s,_X,hxdu₂]
 have hx0_z : x₀ zr=zr:=_U _

 let σ : Perm (Fin N):=swap a zr * swap a b;let ρ : Perm (Fin N):=swap v zr;let y' : Perm (Fin N) := σ * y₀ * σ⁻¹;let z' : Perm (Fin N) := ρ * z₀ * ρ;let x' : Perm (Fin N):=x₀ * swap w v * swap v c * swap a b * swap a zr
 have hσ_inv : σ⁻¹ = swap a b * swap a zr:=by simp [σ,mul_inv_rev,swap_inv]
 have hxyz' : x' * y' * z'=1:=by
   have hstep1 : z₀ * ρ * z₀⁻¹ = swap a zr:=by
     have h1 : z₀ * swap v zr * z₀⁻¹ = swap (z₀ v) (z₀ zr):=by
       ext r
       rw [Perm.mul_apply,Perm.mul_apply]
       by_cases hr1 : r=z₀ v
       · subst hr1;rw [_F,swap_apply_left,swap_apply_left]
       · by_cases hr2 : r=z₀ zr
         · subst hr2;rw [_F,swap_apply_right,swap_apply_right]
         · have hne1 : z₀⁻¹ r≠ v:=fun h => hr1 (by rw [← h,_n])
           have hne2 : z₀⁻¹ r≠ zr:=fun h => hr2 (by rw [← h,_n])
           rw [swap_apply_of_ne_of_ne hne1 hne2,_n,swap_apply_of_ne_of_ne hr1 hr2]
     simpa [ρ,hz0_v,hz0_z] using h1
   have hstep2 : ρ * z₀ * ρ = ρ * swap a zr * z₀ := by
     calc ρ * z₀ * ρ = ρ * (z₀ * ρ * z₀⁻¹) * z₀ := by group
       _ = ρ * swap a zr * z₀ := by rw [hstep1]
   have hstep3 : swap a zr * ρ * swap a zr=swap v a:=by
     ext q;simp only [Perm.mul_apply,ρ]
     by_cases hq1 : q=v
     · subst hq1;rw [swap_apply_of_ne_of_ne h_av.symm h_vz,swap_apply_left,swap_apply_right,swap_apply_left]
     · by_cases hq2 : q=a
       · subst hq2;rw [swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne h_av.symm h_vz,swap_apply_right]
       · by_cases hq3 : q=zr
         · subst hq3;rw [swap_apply_right,swap_apply_of_ne_of_ne h_av h_az,swap_apply_left,swap_apply_of_ne_of_ne h_vz.symm h_az.symm]
         · rw [swap_apply_of_ne_of_ne hq2 hq3,swap_apply_of_ne_of_ne hq1 hq3,
             swap_apply_of_ne_of_ne hq2 hq3,swap_apply_of_ne_of_ne hq1 hq2]
   have hstep4 : y₀ * (swap a b * swap v a) * y₀⁻¹ = swap v c * swap w v:=by
     have hconj : ∀ (p q : Fin N),y₀ * swap p q * y₀⁻¹ = swap (y₀ p) (y₀ q):=fun p q => by
       ext r
       rw [Perm.mul_apply,Perm.mul_apply]
       by_cases hr1 : r=y₀ p
       · subst hr1;rw [_F,swap_apply_left,swap_apply_left]
       · by_cases hr2 : r=y₀ q
         · subst hr2;rw [_F,swap_apply_right,swap_apply_right]
         · have hne1 : y₀⁻¹ r≠ p:=fun h => hr1 (by rw [← h,_n])
           have hne2 : y₀⁻¹ r≠ q:=fun h => hr2 (by rw [← h,_n])
           rw [swap_apply_of_ne_of_ne hne1 hne2,_n,swap_apply_of_ne_of_ne hr1 hr2]
     calc y₀ * (swap a b * swap v a) * y₀⁻¹
         = (y₀ * swap a b * y₀⁻¹) * (y₀ * swap v a * y₀⁻¹):=by group
       _=swap (y₀ a) (y₀ b) * swap (y₀ v) (y₀ a):=by rw [hconj,hconj]
       _=swap v c * swap w v:=by rw [hy0_a,hy0_b,hy0_v]
   have hyz_eq : y' * z' = σ * swap v c * swap w v * (y₀ * z₀):=by
     calc y' * z' = σ * y₀ * σ⁻¹ * (ρ * z₀ * ρ):=by simp only [y',z',mul_assoc]
       _ = σ * y₀ * (swap a b * swap a zr) * (ρ * swap a zr * z₀):=by rw [hσ_inv,hstep2]
       _ = σ * y₀ * swap a b * (swap a zr * ρ * swap a zr) * z₀ := by simp only [mul_assoc]
       _ = σ * (y₀ * (swap a b * swap v a) * y₀⁻¹) * (y₀ * z₀):=by rw [hstep3];group
       _ = σ * swap v c * swap w v * (y₀ * z₀):=by rw [hstep4];simp only [mul_assoc]
   calc x' * y' * z'=x' * (y' * z'):=by rw [mul_assoc]
     _=(x₀ * swap w v * swap v c * swap a b * swap a zr) *
           ((swap a zr * swap a b) * swap v c * swap w v * (y₀ * z₀)):=by
           rw [hyz_eq]
     _=x₀ * y₀ * z₀ := by
           simp only [mul_assoc]
           rw [← mul_assoc (swap a zr) (swap a zr),swap_mul_self,one_mul,
             ← mul_assoc (swap a b) (swap a b),swap_mul_self,one_mul,
             ← mul_assoc (swap v c) (swap v c),swap_mul_self,one_mul,
             ← mul_assoc (swap w v) (swap w v),swap_mul_self,one_mul]
     _=1:=hxyz₀

 have hfy' : fullCycleType y'=1::ₘ(b₁ + b₂):=by
   rw [show y' = σ * y₀ * σ⁻¹ from rfl,_aw,
     show y₀ = _h (_d y₁ y₂) from rfl,_G,_I,
     hfy₁,hfy₂,_C]
 have hfz' : fullCycleType z'=1::ₘ(c₁ + c₂):=by
   have hρ : z' = ρ * z₀ * ρ⁻¹ := by simp only [z',ρ,swap_inv]
   rw [hρ,_aw,show z₀ = _h (_d z₁ z₂) from rfl,_G,
     _I,hfz₁,hfz₂,_C]

 have hy'_a : y' a=a:=by
   have hσz : σ zr=a:=by
     simp only [σ,Perm.mul_apply,swap_apply_of_ne_of_ne h_az.symm h_bz.symm,swap_apply_right]
   have hσia : σ⁻¹ a=zr:=by
     simp only [hσ_inv,Perm.mul_apply,swap_apply_left,
       swap_apply_of_ne_of_ne h_az.symm h_bz.symm]
   simp only [y',Perm.mul_apply,hσia,hy0_z,hσz]
 have hz'_v : z' v=v:=by
   simp only [z',ρ,Perm.mul_apply,swap_apply_left,hz0_z,swap_apply_right]

 have hoL_x0_inl : ∀ i : Fin d₁,oL x₀ (inl' i)=oL x₁ i:=fun i => by
   rw [show x₀ = _h (_d x₁ x₂) from rfl,
     show inl' i=(finSumFinEquiv (Sum.inl i : Fin d₁ ⊕ Fin d₂)).succ from rfl,
     _y,_ab]
 have hoL_x0_inr : ∀ j : Fin d₂,oL x₀ (inr' j)=oL x₂ j:=fun j => by
   rw [show x₀ = _h (_d x₁ x₂) from rfl,
     show inr' j=(finSumFinEquiv (Sum.inr j : Fin d₁ ⊕ Fin d₂)).succ from rfl,
     _y,_ad]
 have hfix_sc : ∀ (p : Perm (Fin N)) (r q : Fin N),p r=r→ (p.SameCycle r q↔q=r):=by
   intro p r q hfix;constructor
   · intro hsc;obtain ⟨n,hn⟩:=hsc.exists_nat_pow_eq
     have hpow : ∀ m : ℕ,(p ^ m) r=r:=by
       intro m;induction m with
       | zero => simp
       | succ m ih => rw [pow_succ',Perm.mul_apply,ih,hfix]
     rw [hpow n] at hn;exact hn.symm
   · rintro rfl;exact SameCycle.refl _ _
 have hsc0_fix : ∀ (r q : Fin N),x₀ r=r→ (x₀.SameCycle r q↔q=r):=hfix_sc x₀
 have hox0_w : oL x₀ w=f₁ := by rw [hoL_x0_inl,hox₁]
 have hox0_b : oL x₀ b=f₂ := by rw [hoL_x0_inr,hox₂]
 have hox0_v : oL x₀ v=1:=(_u x₀ v).mpr hx0_v;have hox0_c : oL x₀ c=1:=(_u x₀ c).mpr hx0_c;have hox0_a : oL x₀ a=1:=(_u x₀ a).mpr hx0_a;have hox0_z : oL x₀ zr=1:=(_u x₀ zr).mpr hx0_z

 let p₁ := x₀ * swap w v;let p₂ := p₁ * swap v c;let p₃ := p₂ * swap a b;have h1_disj : ¬ x₀.SameCycle w v:=fun h => h_wv ((hsc0_fix v w hx0_v).mp h.symm)
 have h2_disj : ¬ p₁.SameCycle v c:=by
   intro h;have hsc1 : p₁.SameCycle w c:=((_g x₀ h1_disj v).mpr (Or.inr (SameCycle.refl _ _))).trans h;rcases (_g x₀ h1_disj c).mp hsc1 with hwc | hvc
   · exact h_wc ((hsc0_fix c w hx0_c).mp hwc.symm)
   · exact h_vc ((hsc0_fix c v hx0_c).mp hvc.symm)
 have hp2_not_wv_a : ¬ p₂.SameCycle w a ∧ ¬ p₂.SameCycle v a:=by
   have hsc_wv : p₁.SameCycle w v:=(_g x₀ h1_disj v).mpr (Or.inr (SameCycle.refl _ _))
   have h_p1_na : ¬ p₁.SameCycle w a:=by
     intro h;rcases (_g x₀ h1_disj a).mp h with h1 | h2
     · exact h_wa ((hsc0_fix a w hx0_a).mp h1.symm)
     · exact h_av ((hsc0_fix a v hx0_a).mp h2.symm).symm
   have h_p1_va : ¬ p₁.SameCycle v a:=fun h => h_p1_na (hsc_wv.trans h)
   have h_p1_ca : ¬ p₁.SameCycle c a:=by
     have hna : ¬ x₀.SameCycle w c:=fun h => h_wc ((hsc0_fix c w hx0_c).mp h.symm);have hnb : ¬ x₀.SameCycle v c:=fun h => h_vc ((hsc0_fix c v hx0_c).mp h.symm);rw [_e x₀ hna hnb];exact fun h => h_ac ((hsc0_fix a c hx0_a).mp h.symm).symm
   have h2v : ¬ p₂.SameCycle v a:=by
     intro h;rcases (_g p₁ h2_disj a).mp h with h1 | h2
     · exact h_p1_va h1
     · exact h_p1_ca h2
   have hsc2_wv : p₂.SameCycle w v:=by
     have:=(_g p₁ h2_disj w).mpr (Or.inl hsc_wv.symm);exact this.symm
   exact ⟨fun h => h2v (hsc2_wv.symm.trans h),h2v⟩
 have hp2_not_vc_b : ¬ p₁.SameCycle v b ∧ ¬ p₁.SameCycle c b:=by
   have hsc_wv : p₁.SameCycle w v:=(_g x₀ h1_disj v).mpr (Or.inr (SameCycle.refl _ _))
   have hwb0 : ¬ x₀.SameCycle w b:=by
     simp only [x₀,w,b,inl',inr',_A];exact _m x₁ x₂ _ _
   have hvb0 : ¬ x₀.SameCycle v b:=fun h => h_vb ((hsc0_fix v b hx0_v).mp h).symm
   have h1 : ¬ p₁.SameCycle w b:=by
     intro h;rcases (_g x₀ h1_disj b).mp h with ha | hb
     · exact hwb0 ha
     · exact hvb0 hb
   have h2 : ¬ p₁.SameCycle c b:=by
     have hna : ¬ x₀.SameCycle w c:=fun h => h_wc ((hsc0_fix c w hx0_c).mp h.symm);have hnb : ¬ x₀.SameCycle v c:=fun h => h_vc ((hsc0_fix c v hx0_c).mp h.symm);rw [_e x₀ hna hnb];exact fun h => h_bc ((hsc0_fix c b hx0_c).mp h)
   exact ⟨fun h => h1 (hsc_wv.trans h),h2⟩
 have hp2_not_vc_a : ¬ p₁.SameCycle v a ∧ ¬ p₁.SameCycle c a:=by
   have hsc_wv : p₁.SameCycle w v:=(_g x₀ h1_disj v).mpr (Or.inr (SameCycle.refl _ _));have hna : ¬ x₀.SameCycle w a:=fun h => h_wa ((hsc0_fix a w hx0_a).mp h.symm);have hnb : ¬ x₀.SameCycle v a:=fun h => h_av ((hsc0_fix a v hx0_a).mp h.symm).symm
   have h1 : ¬ p₁.SameCycle w a:=by
     intro h;rcases (_g x₀ h1_disj a).mp h with h1 | h2
     · exact hna h1
     · exact hnb h2
   have h2 : ¬ p₁.SameCycle c a:=by
     have hwc0 : ¬ x₀.SameCycle w c:=fun h => h_wc ((hsc0_fix c w hx0_c).mp h.symm);have hvc0 : ¬ x₀.SameCycle v c:=fun h => h_vc ((hsc0_fix c v hx0_c).mp h.symm);rw [_e x₀ hwc0 hvc0];exact fun h => h_ac ((hsc0_fix a c hx0_a).mp h.symm).symm
   exact ⟨fun h => h1 (hsc_wv.trans h),h2⟩
 have hp2_not_vc_z : ¬ p₁.SameCycle v zr ∧ ¬ p₁.SameCycle c zr:=by
   have hsc_wv : p₁.SameCycle w v:=(_g x₀ h1_disj v).mpr (Or.inr (SameCycle.refl _ _))
   have h1 : ¬ p₁.SameCycle w zr:=by
     intro h;rcases (_g x₀ h1_disj zr).mp h with h1 | h2
     · exact h_wz ((hsc0_fix zr w hx0_z).mp h1.symm)
     · exact h_vz ((hsc0_fix zr v hx0_z).mp h2.symm)
   have h2 : ¬ p₁.SameCycle c zr:=by
     have hwc0 : ¬ x₀.SameCycle w c:=fun h => h_wc ((hsc0_fix c w hx0_c).mp h.symm);have hvc0 : ¬ x₀.SameCycle v c:=fun h => h_vc ((hsc0_fix c v hx0_c).mp h.symm);rw [_e x₀ hwc0 hvc0];exact fun h => h_cz ((hsc0_fix zr c hx0_z).mp h.symm)
   exact ⟨fun h => h1 (hsc_wv.trans h),h2⟩
 have h3_disj : ¬ p₂.SameCycle a b:=by
   rw [_e p₁ hp2_not_vc_a.1 hp2_not_vc_a.2];have hwa0 : ¬ x₀.SameCycle w a:=fun h => h_wa ((hsc0_fix a w hx0_a).mp h.symm);have hva0 : ¬ x₀.SameCycle v a:=fun h => h_av ((hsc0_fix a v hx0_a).mp h.symm).symm;rw [_e x₀ hwa0 hva0];exact fun h => h_ab ((hsc0_fix a b hx0_a).mp h).symm
 have h4_disj : ¬ p₃.SameCycle a zr:=by
   intro h;rcases (_g p₂ h3_disj zr).mp h with ha | hb
   · rw [_e p₁ hp2_not_vc_a.1 hp2_not_vc_a.2] at ha;have hwa0 : ¬ x₀.SameCycle w a:=fun h => h_wa ((hsc0_fix a w hx0_a).mp h.symm);have hva0 : ¬ x₀.SameCycle v a:=fun h => h_av ((hsc0_fix a v hx0_a).mp h.symm).symm;rw [_e x₀ hwa0 hva0] at ha;exact h_az ((hsc0_fix a zr hx0_a).mp ha).symm
   · rw [_e p₁ hp2_not_vc_b.1 hp2_not_vc_b.2] at hb
     have hwb0 : ¬ x₀.SameCycle w b:=by
       simp only [x₀,w,b,inl',inr',_A];exact _m x₁ x₂ _ _
     have hvb0 : ¬ x₀.SameCycle v b:=fun h => h_vb ((hsc0_fix v b hx0_v).mp h).symm;rw [_e x₀ hwb0 hvb0] at hb;exact h_bz ((hsc0_fix zr b hx0_z).mp hb.symm)

 have ho_p1_v : oL p₁ v=f₁ + 1:=by
   have hsc : p₁.SameCycle w v:=(_g x₀ h1_disj v).mpr (Or.inr (SameCycle.refl _ _));rw [← _k hsc,_a1 x₀ h1_disj,hox0_w,hox0_v]
 have ho_p1_c : oL p₁ c=1:=by
   rw [_O x₀ (fun h => h_wc ((hsc0_fix c w hx0_c).mp h.symm))
     (fun h => h_vc ((hsc0_fix c v hx0_c).mp h.symm)),hox0_c]
 have ho_p2_v : oL p₂ v=f₁ + 2:=by
   rw [_a1 p₁ h2_disj,ho_p1_v,ho_p1_c]
 have ho_p2_a : oL p₂ a=1:=by
   rw [_O p₁ hp2_not_vc_a.1 hp2_not_vc_a.2,
     _O x₀ (fun h => h_wa ((hsc0_fix a w hx0_a).mp h.symm))
       (fun h => h_av ((hsc0_fix a v hx0_a).mp h.symm).symm),hox0_a]
 have ho_p2_b : oL p₂ b=f₂ := by
   have hwb0 : ¬ x₀.SameCycle w b:=by
     simp only [x₀,w,b,inl',inr',_A];exact _m x₁ x₂ _ _
   have hvb0 : ¬ x₀.SameCycle v b:=fun h => h_vb ((hsc0_fix v b hx0_v).mp h).symm;rw [_O p₁ hp2_not_vc_b.1 hp2_not_vc_b.2,_O x₀ hwb0 hvb0,hox0_b]
 have ho_p2_z : oL p₂ zr=1:=by
   rw [_O p₁ hp2_not_vc_z.1 hp2_not_vc_z.2,
     _O x₀ (fun h => h_wz ((hsc0_fix zr w hx0_z).mp h.symm))
       (fun h => h_vz ((hsc0_fix zr v hx0_z).mp h.symm)),hox0_z]
 have ho_p3_a : oL p₃ a=f₂ + 1:=by
   rw [_a1 p₂ h3_disj,ho_p2_a,ho_p2_b,Nat.add_comm]
 have ho_p3_z : oL p₃ zr=1:=by
   have haz : ¬ p₂.SameCycle a zr:=by
     rw [_e p₁ hp2_not_vc_a.1 hp2_not_vc_a.2];have hwa0 : ¬ x₀.SameCycle w a:=fun h => h_wa ((hsc0_fix a w hx0_a).mp h.symm);have hva0 : ¬ x₀.SameCycle v a:=fun h => h_av ((hsc0_fix a v hx0_a).mp h.symm).symm;rw [_e x₀ hwa0 hva0];exact fun h => h_az ((hsc0_fix a zr hx0_a).mp h).symm
   have hbz : ¬ p₂.SameCycle b zr:=by
     rw [_e p₁ hp2_not_vc_b.1 hp2_not_vc_b.2]
     have hwb0 : ¬ x₀.SameCycle w b:=by
       simp only [x₀,w,b,inl',inr',_A];exact _m x₁ x₂ _ _
     have hvb0 : ¬ x₀.SameCycle v b:=fun h => h_vb ((hsc0_fix v b hx0_v).mp h).symm;rw [_e x₀ hwb0 hvb0];exact fun h => h_bz ((hsc0_fix zr b hx0_z).mp h.symm)
   rw [_O p₂ haz hbz,ho_p2_z]
 have hx'_a : oL x' a=f₂ + 2:=by
   rw [show x'=p₃ * swap a zr from rfl,_a1 p₃ h4_disj,ho_p3_a,ho_p3_z]
 have hp2_not_ab_v : ¬ p₂.SameCycle a v ∧ ¬ p₂.SameCycle b v:=by
   refine ⟨fun h => hp2_not_wv_a.2 h.symm,?_⟩;rw [_e p₁ hp2_not_vc_b.1 hp2_not_vc_b.2];exact fun h => hp2_not_vc_b.1 h.symm
 have hp3_not_az_v : ¬ p₃.SameCycle a v ∧ ¬ p₃.SameCycle zr v:=by
   have h1 : ¬ p₃.SameCycle a v:=by
     intro h;rcases (_g p₂ h3_disj v).mp h with ha | hb
     · exact hp2_not_ab_v.1 ha
     · exact hp2_not_ab_v.2 hb
   have h2 : ¬ p₃.SameCycle zr v:=by
     have haz : ¬ p₂.SameCycle a zr:=by
       rw [_e p₁ hp2_not_vc_a.1 hp2_not_vc_a.2];have hwa0 : ¬ x₀.SameCycle w a:=fun h => h_wa ((hsc0_fix a w hx0_a).mp h.symm);have hva0 : ¬ x₀.SameCycle v a:=fun h => h_av ((hsc0_fix a v hx0_a).mp h.symm).symm;rw [_e x₀ hwa0 hva0];exact fun h => h_az ((hsc0_fix a zr hx0_a).mp h).symm
     have hbz : ¬ p₂.SameCycle b zr:=by
       rw [_e p₁ hp2_not_vc_b.1 hp2_not_vc_b.2]
       have hwb0 : ¬ x₀.SameCycle w b:=by
         simp only [x₀,w,b,inl',inr',_A];exact _m x₁ x₂ _ _
       have hvb0 : ¬ x₀.SameCycle v b:=fun h => h_vb ((hsc0_fix v b hx0_v).mp h).symm;rw [_e x₀ hwb0 hvb0];exact fun h => h_bz ((hsc0_fix zr b hx0_z).mp h.symm)
     rw [_e p₂ haz hbz];rw [_e p₁ hp2_not_vc_z.1 hp2_not_vc_z.2];exact fun h => hp2_not_vc_z.1 h.symm
   exact ⟨h1,h2⟩
 have hx'_v : oL x' v=f₁ + 2:=by
   rw [show x'=p₃ * swap a zr from rfl,_O p₃ hp3_not_az_v.1 hp3_not_az_v.2,
     _O p₂ hp2_not_ab_v.1 hp2_not_ab_v.2,ho_p2_v]
 have hnot_sc_av : ¬ x'.SameCycle a v:=by
   rw [show x'=p₃ * swap a zr from rfl,_g p₃ h4_disj v]
   rintro (h | h)
   · exact hp3_not_az_v.1 h
   · exact hp3_not_az_v.2 h
 have hfx' : fullCycleType x'=(f₂ + 2)::ₘ(f₁ + 2) ::ₘ
     Multiset.replicate ((d₁ - f₁)+(d₂ - f₂) - 3) 1:=by
   have hm1:=_v x₀ h1_disj;have hm2:=_v p₁ h2_disj;have hm3:=_v p₂ h3_disj;have hm4:=_v p₃ h4_disj;rw [hox0_w,hox0_v] at hm1;rw [ho_p1_v,ho_p1_c] at hm2;rw [ho_p2_a,ho_p2_b] at hm3;rw [ho_p3_a,ho_p3_z] at hm4
   have hx0_ct : fullCycleType x₀ = f₁ ::ₘ f₂ ::ₘ
       Multiset.replicate ((d₁ - f₁)+(d₂ - f₂)+1) 1:=by
     rw [show x₀ = _h (_d x₁ x₂) from rfl,_G,_I,
       hfx₁,hfx₂,show (d₁ - f₁)+(d₂ - f₂)+1=((d₁ - f₁)+(d₂ - f₂))+1 from rfl,
       replicate_succ,replicate_add]
     simp only [← singleton_add];abel
   have hrep_split : Multiset.replicate ((d₁ - f₁)+(d₂ - f₂)+1) 1 =
       1::ₘ1::ₘ1::ₘ1::ₘMultiset.replicate ((d₁ - f₁)+(d₂ - f₂) - 3) 1:=by
     have h4 : (d₁ - f₁)+(d₂ - f₂)+1=((d₁ - f₁)+(d₂ - f₂) - 3)+4:=by
       clear * - hd1 hd2;omega
     rw [h4,replicate_add,show Multiset.replicate 4 1=1::ₘ1::ₘ1::ₘ{1} from rfl];simp only [← singleton_add];abel
   have hcancel : fullCycleType x'+({f₁}+{1}+{f₁ + 1}+{1}+{1}+{f₂}+{f₂ + 1}+{1}) =
       ((f₂ + 2)::ₘ(f₁ + 2)::ₘMultiset.replicate ((d₁ - f₁)+(d₂ - f₂) - 3) 1) +
       ({f₁}+{1}+{f₁ + 1}+{1}+{1}+{f₂}+{f₂ + 1}+{1}):=by
     have hsum4 : fullCycleType x'+{f₂ + 1,1}+{1,f₂}+{f₁ + 1,1}+{f₁,1} =
         fullCycleType x₀ + {f₁ + 1}+{f₁ + 1+1}+{1+f₂}+{f₂ + 1+1}:=by
       calc fullCycleType x'+{f₂ + 1,1}+{1,f₂}+{f₁ + 1,1}+{f₁,1}
           = fullCycleType p₃ + {f₂ + 1+1}+{1,f₂}+{f₁ + 1,1}+{f₁,1}:=by rw [hm4]
         _=(fullCycleType p₃ + {1,f₂})+{f₂ + 1+1}+{f₁ + 1,1}+{f₁,1}:=by abel
         _=fullCycleType p₂ + {1+f₂}+{f₂ + 1+1}+{f₁ + 1,1}+{f₁,1}:=by rw [hm3]
         _=(fullCycleType p₂ + {f₁ + 1,1})+{1+f₂}+{f₂ + 1+1}+{f₁,1}:=by abel
         _=fullCycleType p₁ + {f₁ + 1+1}+{1+f₂}+{f₂ + 1+1}+{f₁,1}:=by rw [hm2]
         _=(fullCycleType p₁ + {f₁,1})+{f₁ + 1+1}+{1+f₂}+{f₂ + 1+1}:=by abel
         _=fullCycleType x₀ + {f₁ + 1}+{f₁ + 1+1}+{1+f₂}+{f₂ + 1+1}:=by rw [hm1]
     rw [hx0_ct,hrep_split] at hsum4;have hpair : ∀ m n : ℕ,({m,n} : Multiset ℕ)={m}+{n}:=fun _ _ => rfl
     simp only [hpair,Nat.add_comm 1 f₂,show f₁ + 1+1=f₁ + 2 from rfl,
       show f₂ + 1+1=f₂ + 2 from rfl] at hsum4
     calc fullCycleType x'+({f₁}+{1}+{f₁ + 1}+{1}+{1}+{f₂}+{f₂ + 1}+{1})
         = fullCycleType x'+({f₂ + 1}+{1})+({1}+{f₂})+({f₁ + 1}+{1})+({f₁}+{1}):=by abel
       _=(f₁ ::ₘ f₂ ::ₘ 1::ₘ1::ₘ1::ₘ1::ₘMultiset.replicate ((d₁ - f₁)+(d₂ - f₂) - 3) 1) +
             {f₁ + 1}+{f₁ + 2}+{f₂ + 1}+{f₂ + 2}:=hsum4
       _=((f₂ + 2)::ₘ(f₁ + 2)::ₘMultiset.replicate ((d₁ - f₁)+(d₂ - f₂) - 3) 1) +
             ({f₁}+{1}+{f₁ + 1}+{1}+{1}+{f₂}+{f₂ + 1}+{1}):=by
             simp only [← singleton_add];abel
   exact add_right_cancel hcancel

 have htr' : Transitive x' y' z':=by
   rw [_E hxyz'];let H:=Subgroup.closure ({y',z'} : Set (Perm (Fin N)))
   have hyH : y' ∈ H:=subset_closure (by simp)
   have hzH : z' ∈ H:=subset_closure (by simp)
   have hσ_a : σ a=b:=by simp [σ,swap_apply_of_ne_of_ne h_ab.symm h_bz]
   have hσ_b : σ b=zr:=by simp [σ,swap_apply_left]
   have hσ_z : σ zr=a:=by simp [σ,swap_apply_of_ne_of_ne h_az.symm h_bz.symm]
   have hσ_other : ∀ q,q≠ a→ q≠ b→ q≠ zr→ σ q=q:=fun q h1 h2 h3 => by
     simp [σ,swap_apply_of_ne_of_ne h1 h2,swap_apply_of_ne_of_ne h1 h3]
   have hσi_a : σ⁻¹ a=zr:=by simp [hσ_inv,swap_apply_of_ne_of_ne h_az.symm h_bz.symm]
   have hσi_b : σ⁻¹ b=a:=by simp [hσ_inv,swap_apply_of_ne_of_ne h_ab.symm h_bz]
   have hσi_z : σ⁻¹ zr=b:=by simp [hσ_inv,swap_apply_left]
   have hσi_other : ∀ q,q≠ a→ q≠ b→ q≠ zr→ σ⁻¹ q=q:=fun q h1 h2 h3 => by
     simp [hσ_inv,swap_apply_of_ne_of_ne h1 h3,swap_apply_of_ne_of_ne h1 h2]
   have hz2_c : z₂ (y₂ u₂)=u₂ := by
     have h1 : x₂ (y₂ (z₂ (y₂ u₂)))=y₂ u₂ := by
       have:=congrArg (fun p : Perm (Fin d₂) => p (y₂ u₂)) hxyz₂;simpa [Perm.mul_apply] using this
     have h2 : y₂ (z₂ (y₂ u₂))=y₂ u₂ := x₂.injective (by rw [h1,hxdu₂])
     exact y₂.injective h2

   have hy'_z : y' zr=c:=by
     simp only [y',Perm.mul_apply,hσi_z,hy0_b];exact hσ_other c h_ac.symm h_bc.symm h_cz
   have hz'_inr : ∀ j : Fin d₂,z' (inr' j)=inr' (z₂ j):=fun j => by
     have h1 : inr' j≠ v:=(hlr_ne _ _).symm;have h2 : inr' j≠ zr:=Fin.succ_ne_zero _;have h3 : inr' (z₂ j)≠ v:=(hlr_ne _ _).symm;have h4 : inr' (z₂ j)≠ zr:=Fin.succ_ne_zero _;simp only [z',ρ,Perm.mul_apply,swap_apply_of_ne_of_ne h1 h2]
     have hz0j : z₀ (inr' j)=inr' (z₂ j):=by simp only [z₀,inr',_s,_X]
     rw [hz0j,swap_apply_of_ne_of_ne h3 h4]
   let P₂ : Fin d₂ → Prop:=fun j => ∃ g ∈ H,g zr=inr' j;have hP2_c : P₂ (y₂ u₂):=⟨y',hyH,hy'_z⟩
   have hP2_b : P₂ u₂ := ⟨z' * y',H.mul_mem hzH hyH,by
     rw [Perm.mul_apply,hy'_z,show c=inr' (y₂ u₂) from rfl,hz'_inr,hz2_c]⟩
   have hy'_prev_b : y' (inr' (y₂⁻¹ u₂))=zr:=by
     have hne_a : inr' (y₂⁻¹ u₂)≠ a:=(hlr_ne _ _).symm;have hne_b : inr' (y₂⁻¹ u₂)≠ b:=fun h => hu2ne (y₂.symm_apply_eq.mp (hinr_inj h));have hne_z : inr' (y₂⁻¹ u₂)≠ zr:=Fin.succ_ne_zero _;simp only [y',Perm.mul_apply,hσi_other _ hne_a hne_b hne_z]
     have : y₀ (inr' (y₂⁻¹ u₂))=b:=by
       simp only [y₀,b,inr',_s,_X,_n]
     rw [this,hσ_b]
   have hP2_prev_b : P₂ (y₂⁻¹ u₂):=⟨y'⁻¹,H.inv_mem hyH,by
     exact (y'.symm_apply_eq).mpr hy'_prev_b.symm⟩
   have hP2_all : ∀ j : Fin d₂,P₂ j:=by
     let K₂ : Subgroup (Perm (Fin d₂)):={
       carrier:={ g₂ | ∀ j,P₂ j↔P₂ (g₂ j) }
       mul_mem':=fun ha hb j => (hb j).trans (ha _)
       one_mem':=fun _ => Iff.rfl
       inv_mem':=fun {p} hp j => by simpa using (hp (p⁻¹ j)).symm
     }
     have hle₂ : Subgroup.closure ({y₂,z₂} : Set (Perm (Fin d₂)))≤ K₂ := by
       rw [closure_le];intro g₂ hg₂;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg₂;rcases hg₂ with hg₂ | hg₂
       · rw [hg₂];intro j
         by_cases hj1 : j=u₂
         · subst hj1;exact ⟨fun _ => hP2_c,fun _ => hP2_b⟩
         · by_cases hj2 : j=y₂⁻¹ u₂
           · subst hj2;simp only [_n];exact ⟨fun _ => hP2_b,fun _ => hP2_prev_b⟩
           · have hy'j : y' (inr' j)=inr' (y₂ j):=by
               have h1 : inr' j≠ a:=(hlr_ne _ _).symm;have h2 : inr' j≠ b:=fun h => hj1 (hinr_inj h);have h3 : inr' j≠ zr:=Fin.succ_ne_zero _;have h4 : inr' (y₂ j)≠ a:=(hlr_ne _ _).symm
               have h5 : inr' (y₂ j)≠ b:=fun h =>
                 hj2 (by have:=hinr_inj h;rw [← this,_F])
               have h6 : inr' (y₂ j)≠ zr:=Fin.succ_ne_zero _;simp only [y',Perm.mul_apply,hσi_other _ h1 h2 h3]
               have hy0j : y₀ (inr' j)=inr' (y₂ j):=by
                 simp only [y₀,inr',_s,_X]
               rw [hy0j,hσ_other _ h4 h5 h6]
             constructor
             · rintro ⟨g,hg,hgj⟩;exact ⟨y' * g,H.mul_mem hyH hg,by rw [Perm.mul_apply,hgj,hy'j]⟩
             · rintro ⟨g,hg,hgj⟩
               exact ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hyH) hg,by
                 rw [Perm.mul_apply,hgj];exact (y'.symm_apply_eq).mpr hy'j.symm⟩
       · rw [hg₂];intro j;constructor
         · rintro ⟨g,hg,hgj⟩;exact ⟨z' * g,H.mul_mem hzH hg,by rw [Perm.mul_apply,hgj,hz'_inr]⟩
         · rintro ⟨g,hg,hgj⟩
           exact ⟨z'⁻¹ * g,H.mul_mem (H.inv_mem hzH) hg,by
             rw [Perm.mul_apply,hgj];exact (z'.symm_apply_eq).mpr (hz'_inr j).symm⟩
     intro j;rcases ((_E hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_b

   let P₁ : Fin d₁ → Prop:=fun i => ∃ g ∈ H,g zr=inl' i
   have hz'_z : z' zr=a:=by simp [z',ρ,hz0_v,swap_apply_of_ne_of_ne h_av h_az]
   have hP1_a : P₁ a₁ := ⟨z',hzH,hz'_z⟩
   have hy'_b : y' b=v:=by
     simp only [y',Perm.mul_apply,hσi_b,hy0_a];exact hσ_other v h_av.symm h_vb h_vz
   have hP1_v : P₁ v₁ := by
     rcases hP2_b with ⟨g,hg,hgb⟩
     exact ⟨y' * g,H.mul_mem hyH hg,by rw [Perm.mul_apply,hgb,hy'_b]⟩
   have hy'_prev_a : y' (inl' (y₁⁻¹ a₁))=b:=by
     have hne_a : inl' (y₁⁻¹ a₁)≠ a:=fun h => hav₁ (by
       have:=hinl_inj h;have:=(y₁.symm_apply_eq.mp this).symm;rw [hyav₁] at this;exact this.symm)
     have hne_b : inl' (y₁⁻¹ a₁)≠ b:=hlr_ne _ _;have hne_z : inl' (y₁⁻¹ a₁)≠ zr:=Fin.succ_ne_zero _;simp only [y',Perm.mul_apply,hσi_other _ hne_a hne_b hne_z]
     have : y₀ (inl' (y₁⁻¹ a₁))=a:=by
       simp only [y₀,a,inl',_s,_R,_n]
     rw [this,hσ_a]
   have hP1_prev_a : P₁ (y₁⁻¹ a₁):=by
     rcases hP2_b with ⟨g,hg,hgb⟩
     exact ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hyH) hg,by
       rw [Perm.mul_apply,hgb];exact (y'.symm_apply_eq).mpr hy'_prev_a.symm⟩
   have hz'_prev_v : z' (inl' (z₁⁻¹ v₁))=zr:=by
     have hne_v : inl' (z₁⁻¹ v₁)≠ v:=fun h => hav₁ (by
       have:=hinl_inj h;have:=(z₁.symm_apply_eq.mp this).symm;rw [hz1_v] at this;exact this)
     have hne_z : inl' (z₁⁻¹ v₁)≠ zr:=Fin.succ_ne_zero _;simp only [z',ρ,Perm.mul_apply,swap_apply_of_ne_of_ne hne_v hne_z]
     have : z₀ (inl' (z₁⁻¹ v₁))=v:=by
       simp only [z₀,v,inl',_s,_R,_n]
     rw [this,swap_apply_left]
   have hP1_prev_v : P₁ (z₁⁻¹ v₁):=⟨z'⁻¹,H.inv_mem hzH,(z'.symm_apply_eq).mpr hz'_prev_v.symm⟩
   have hP1_all : ∀ i : Fin d₁,P₁ i:=by
     let K₁ : Subgroup (Perm (Fin d₁)):={
       carrier:={ g₁ | ∀ i,P₁ i↔P₁ (g₁ i) }
       mul_mem':=fun ha hb i => (hb i).trans (ha _)
       one_mem':=fun _ => Iff.rfl
       inv_mem':=fun {p} hp i => by simpa using (hp (p⁻¹ i)).symm
     }
     have hle₁ : Subgroup.closure ({y₁,z₁} : Set (Perm (Fin d₁)))≤ K₁ := by
       rw [closure_le];intro g₁ hg₁;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg₁;rcases hg₁ with hg₁ | hg₁
       · rw [hg₁];intro i
         by_cases hi1 : i=a₁
         · subst hi1;rw [hyav₁];exact ⟨fun _ => hP1_v,fun _ => hP1_a⟩
         · by_cases hi2 : i=y₁⁻¹ a₁
           · subst hi2;simp only [_n];exact ⟨fun _ => hP1_a,fun _ => hP1_prev_a⟩
           · have hy'i : y' (inl' i)=inl' (y₁ i):=by
               have h1 : inl' i≠ a:=fun h => hi1 (hinl_inj h);have h2 : inl' i≠ b:=hlr_ne _ _;have h3 : inl' i≠ zr:=Fin.succ_ne_zero _
               have h4 : inl' (y₁ i)≠ a:=fun h =>
                 hi2 (by have:=hinl_inj h;rw [← this,_F])
               have h5 : inl' (y₁ i)≠ b:=hlr_ne _ _;have h6 : inl' (y₁ i)≠ zr:=Fin.succ_ne_zero _;simp only [y',Perm.mul_apply,hσi_other _ h1 h2 h3]
               have hy0i : y₀ (inl' i)=inl' (y₁ i):=by
                 simp only [y₀,inl',_s,_R]
               rw [hy0i,hσ_other _ h4 h5 h6]
             constructor
             · rintro ⟨g,hg,hgi⟩;exact ⟨y' * g,H.mul_mem hyH hg,by rw [Perm.mul_apply,hgi,hy'i]⟩
             · rintro ⟨g,hg,hgi⟩
               exact ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hyH) hg,by
                 rw [Perm.mul_apply,hgi];exact (y'.symm_apply_eq).mpr hy'i.symm⟩
       · rw [hg₁];intro i
         by_cases hi1 : i=v₁
         · subst hi1;rw [hz1_v];exact ⟨fun _ => hP1_a,fun _ => hP1_v⟩
         · by_cases hi2 : i=z₁⁻¹ v₁
           · subst hi2;simp only [_n];exact ⟨fun _ => hP1_v,fun _ => hP1_prev_v⟩
           · have hz'i : z' (inl' i)=inl' (z₁ i):=by
               have h1 : inl' i≠ v:=fun h => hi1 (hinl_inj h);have h2 : inl' i≠ zr:=Fin.succ_ne_zero _
               have h3 : inl' (z₁ i)≠ v:=fun h =>
                 hi2 (by have:=hinl_inj h;rw [← this,_F])
               have h4 : inl' (z₁ i)≠ zr:=Fin.succ_ne_zero _;simp only [z',ρ,Perm.mul_apply,swap_apply_of_ne_of_ne h1 h2]
               have hz0i : z₀ (inl' i)=inl' (z₁ i):=by
                 simp only [z₀,inl',_s,_R]
               rw [hz0i,swap_apply_of_ne_of_ne h3 h4]
             constructor
             · rintro ⟨g,hg,hgi⟩;exact ⟨z' * g,H.mul_mem hzH hg,by rw [Perm.mul_apply,hgi,hz'i]⟩
             · rintro ⟨g,hg,hgi⟩
               exact ⟨z'⁻¹ * g,H.mul_mem (H.inv_mem hzH) hg,by
                 rw [Perm.mul_apply,hgi];exact (z'.symm_apply_eq).mpr hz'i.symm⟩
     intro i;rcases ((_E hxyz₁).mp htr₁) a₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ a₁).mp hP1_a
   have hfrom_z : ∀ q : Fin N,∃ g ∈ H,g zr=q:=by
     intro q
     cases q using Fin.cases with
     | zero => exact ⟨1,H.one_mem,rfl⟩
     | succ s =>
       obtain ⟨e,he⟩:=finSumFinEquiv.surjective s;rw [← he]
       cases e with
       | inl i => exact hP1_all i
       | inr j => exact hP2_all j
   intro i j;rcases hfrom_z i with ⟨gi,hgi,hgie⟩;rcases hfrom_z j with ⟨gj,hgj,hgje⟩;refine ⟨gj * gi⁻¹,H.mul_mem hgj (H.inv_mem hgi),?_⟩;rw [Perm.mul_apply,← hgie,_F,hgje]
 exact ⟨x',y',z',a,v,hxyz',htr',hfx',hfy',hfz',
   (_u y' a).mpr hy'_a,(_u z' v).mpr hz'_v,
   hx'_a,hx'_v,hnot_sc_av⟩

private lemma _b2 {d : ℕ} (p : Perm (Fin d)) :
   (fullCycleType p).sum=d:=by
 have hle:=_at p;simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];omega

private lemma _bh {v : ℕ} (hv3 : 3≤ v) :
   _be v 1 {v} {v}∧_bl v 1 {v} {v}:=by
 have hv0 : 0 < v:=by omega
 have : NeZero v:=⟨by omega⟩
 let y : Perm (Fin v):=finRotate v;let z : Perm (Fin v):=y⁻¹;let x : Perm (Fin v):=1
 have hxyz : x * y * z=1:=by simp [x,z]
 have h1val : (1 : Fin v).val=1:=by
   rw [Fin.val_one' v,Nat.mod_eq_of_lt (by omega : 1 < v)]
 have hy_step : ∀ k : ℕ,(y ^ k) ⟨0,hv0⟩=⟨k % v,Nat.mod_lt k hv0⟩:=by
   intro k;induction k with
   | zero => exact Fin.ext (by simp)
   | succ k ih =>
     rw [pow_succ',Perm.mul_apply,ih];apply Fin.ext;change (finRotate v ⟨k % v,Nat.mod_lt k hv0⟩).val=(k+1) % v;rw [finRotate_apply,Fin.val_add,h1val,Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
 have htr : Transitive x y z:=by
   rw [_E hxyz];let H:=Subgroup.closure ({y,z} : Set (Perm (Fin v)))
   have hyH : y ∈ H:=subset_closure (by simp)
   intro i j
   have hi : (y ^ i.val) ⟨0,hv0⟩=i:=by
     rw [hy_step i.val];exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
   have hj : (y ^ j.val) ⟨0,hv0⟩=j:=by
     rw [hy_step j.val];exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
   refine ⟨y ^ j.val * (y ^ i.val)⁻¹,
     H.mul_mem (Subgroup.pow_mem H hyH _) (H.inv_mem (Subgroup.pow_mem H hyH _)),?_⟩
   have hinv : (y ^ i.val)⁻¹ i=⟨0,hv0⟩:=by
     calc (y ^ i.val)⁻¹ i=(y ^ i.val)⁻¹ ((y ^ i.val) ⟨0,hv0⟩):=congrArg _ hi.symm
       _=⟨0,hv0⟩:=_F _ _
   rw [Perm.mul_apply,hinv,hj]
 have hfx : fullCycleType x=1::ₘMultiset.replicate (v - 1) 1:=by
   have h1 : fullCycleType x=Multiset.replicate v 1:=by
     simp [fullCycleType,x]
   have h2 : Multiset.replicate v (1 : ℕ)=1::ₘMultiset.replicate (v - 1) 1:=by
     calc Multiset.replicate v (1 : ℕ)=Multiset.replicate ((v - 1)+1) 1 :=
           congrArg (fun n => Multiset.replicate n (1 : ℕ)) (by omega)
       _=1::ₘMultiset.replicate (v - 1) 1:=replicate_succ _ _
   exact h1.trans h2
 have hfy : fullCycleType y={v}:=by
   have hcyc : y.IsCycle:=isCycle_finRotate_of_le (by omega)
   have hsupp : y.support=Finset.univ:=by
     ext i;simp only [Equiv.Perm.mem_support,mem_univ,iff_true]
     intro hfix
     have h1 : (i.val+1) % v=i.val:=by
       have:=congrArg Fin.val hfix
       rwa [show y i=i+1 from finRotate_apply i,Fin.val_add,h1val] at this
     have hilt:=i.isLt
     by_cases hlt : i.val+1 < v
     · rw [Nat.mod_eq_of_lt hlt] at h1;omega
     · have heq : i.val+1=v:=by omega
       rw [heq,Nat.mod_self] at h1;omega
   have hct : y.cycleType={v}:=by
     rw [hcyc.cycleType,hsupp,card_univ,Fintype.card_fin]
   simp [fullCycleType,hct]
 have hfz : fullCycleType z={v}:=by rw [show z=y⁻¹ from rfl,_H,hfy]
 let a : Fin v:=⟨0,hv0⟩
 let b : Fin v:=⟨1,by omega⟩
 let c : Fin v:=⟨2,by omega⟩
 have hya : y a=b:=by
   have h:=hy_step 1;rw [pow_one] at h
   exact h.trans (Fin.ext (by simp [b,Nat.mod_eq_of_lt (by omega : 1 < v)]))
 have hyb : y b=c:=by
   have h:=hy_step 2;rw [pow_succ',pow_one,Perm.mul_apply,hya] at h
   exact h.trans (Fin.ext (by simp [c,Nat.mod_eq_of_lt (by omega : 2 < v)]))
 have hox : ∀ q : Fin v,oL x q=1:=fun q => (_u x q).mpr rfl
 refine ⟨⟨x,y,z,a,b,hxyz,htr,hfx,hfy,hfz,rfl,rfl,hya,
     by simp [a,b,Fin.ext_iff],by rw [hyb];simp [c,a,Fin.ext_iff],
     by rw [hyb];simp [c,b,Fin.ext_iff],hox _,fun _ =>
       ⟨by rw [hyb];simp [c,a,Fin.ext_iff],by rw [hyb];simp [c,b,Fin.ext_iff]⟩⟩,
   ⟨x,y,z,a,hxyz,htr,hfx,hfy,hfz,hox _,rfl,by rw [hya];simp [a,b,Fin.ext_iff]⟩⟩

private lemma _bR {d₀ w₀ f : ℕ} {b_rem c_rem : Multiset ℕ}
   (hf : b_rem.card+c_rem.card+1=f) (hf1 : 1≤ f) (_hw0 : 1≤ w₀)
   (he : _f d₀ (w₀ ::ₘ b_rem) (1::ₘc_rem) w₀ 1) :
   ∀ r : ℕ,2≤ r →
     _be (d₀ + r) f ((w₀ + r)::ₘb_rem) ((1+r)::ₘc_rem) ∧
     _bl (d₀ + r) f ((w₀ + r)::ₘb_rem) ((1+r)::ₘc_rem):=by

 suffices hinv : ∀ r : ℕ,1≤ r →
     ∃ (x y z : Perm (Fin (d₀ + r))) (u₀ d_last : Fin (d₀ + r)),
       x * y * z=1∧Transitive x y z ∧
       fullCycleType x=f::ₘMultiset.replicate (d₀ + r - f) 1 ∧
       fullCycleType y=(w₀ + r)::ₘb_rem ∧
       fullCycleType z=(1+r)::ₘc_rem ∧
       oL x u₀ = f∧x (y u₀)=y u₀ ∧ u₀ ≠ y u₀ ∧
       x d_last=d_last∧oL x (y d_last)=f ∧
       oL y d_last=w₀ + r∧oL z d_last=1+r ∧
       y d_last≠ d_last ∧
       (2≤ r→ ∃ d_prev : Fin (d₀ + r),
         x d_prev=d_prev∧y d_prev=d_last∧d_prev≠ d_last∧y d_last≠ d_prev) by
   intro r hr2
   rcases hinv r (by clear * - hr2;omega) with ⟨x,y,z,u₀,d_last,hxyz,htr,hfx,hfy,hfz,
     hou0,hx_yu0,hu0_ne,hxd,hox_yd,_,_,hyd_ne,hprev⟩
   rcases hprev hr2 with ⟨d_prev,hxp,hyp,hpne,hyd_np⟩
   exact ⟨⟨x,y,z,d_prev,d_last,hxyz,htr,hfx,hfy,hfz,hxp,hxd,hyp,hpne,
       hyd_np,hyd_ne,hox_yd,fun _ => ⟨hyd_np,hyd_ne⟩⟩,
     ⟨x,y,z,u₀,hxyz,htr,hfx,hfy,hfz,hou0,hx_yu0,hu0_ne⟩⟩
 intro r hr1
 induction r with
 | zero => omega
 | succ k ih =>
   by_cases hk0 : k=0
   · subst hk0;rcases he with ⟨x₀,y₀,z₀,u,hxyz₀,htr₀,hfx₀,hfy₀,hfz₀,hyu₀,hzu₀⟩
     have hcard0 : (w₀ ::ₘ b_rem).card+(1::ₘc_rem).card - 1=f:=by
       simp only [card_cons];omega
     rw [hcard0] at hfx₀;have hzfix : z₀ u=u:=(_u z₀ u).mp hzu₀
     have hsc_u_yu : x₀.SameCycle u (y₀ u):=by
       have h1 : x₀ (y₀ u)=u:=by
         have:=congrArg (fun p : Perm (Fin d₀) => p u) hxyz₀;simpa [Perm.mul_apply,hzfix] using this
       exact Equiv.Perm.SameCycle.symm ⟨1,by rw [zpow_one];exact h1⟩
     have hf_le_d0 : f≤ d₀ := by
       have hsum:=congrArg Multiset.sum hfx₀;have htot : (fullCycleType x₀).sum=d₀ := _b2 x₀;rw [htot,Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at hsum;omega

     have hou : oL x₀ u=f:=by
       have hmem : oL x₀ u ∈ fullCycleType x₀ := _b5 x₀ u;rw [hfx₀,Multiset.mem_cons,mem_replicate] at hmem;rcases hmem with heq | ⟨_,h1⟩
       · exact heq
       · have hxfix : x₀ u=u:=(_u x₀ u).mp h1
         have hyfix : y₀ u=u:=by
           have h1 : x₀ (y₀ u)=u:=by
             have:=congrArg (fun p : Perm (Fin d₀) => p u) hxyz₀;simpa [Perm.mul_apply,hzfix] using this
           exact x₀.injective (by rw [h1,hxfix])
         have hall : ∀ q : Fin d₀,q=u:=by
           intro q;rcases ((_E hxyz₀).mp htr₀) u q with ⟨g,hg,rfl⟩
           let K : Subgroup (Perm (Fin d₀)):={
             carrier:={p | p u=u}
             mul_mem':=fun {a b} (ha : a u=u) (hb : b u=u) => by
               show (a * b) u=u;rw [Perm.mul_apply,hb,ha]
             one_mem':=rfl
             inv_mem':=fun {p} (hp : p u=u) => by
               show p⁻¹ u=u;exact (p.symm_apply_eq).mpr hp.symm }
           have hsub : Subgroup.closure ({y₀,z₀} : Set (Perm (Fin d₀)))≤ K:=by
             rw [closure_le];intro p hp;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp;rcases hp with rfl | rfl <;> assumption
           exact hsub hg
         have hd0_1 : d₀ = 1:=by
           have hcard : Fintype.card (Fin d₀)=1:=by
             rw [Fintype.card_eq_one_iff];exact ⟨u,hall⟩
           simpa using hcard
         omega
     have hoyu : oL x₀ (y₀ u)=f:=by rw [← _k hsc_u_yu,hou]
     rcases _bH hxyz₀ htr₀ u with
       ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hx0,hyu1,hy0,_,hoy0,hoz0,hox_s,_,_⟩
     refine ⟨_h x₀,_h y₀ * swap u.succ 0,swap u.succ 0 * _h z₀,u.succ,0,
       hxyz1,htr1,?_,?_,?_,?_,?_,?_,hx0,?_,?_,?_,?_,fun h => by omega⟩
     · rw [hfx1,hfx₀,show d₀ + 1 - f=(d₀ - f)+1 by omega,replicate_succ]
       simp only [← singleton_add];abel
     · rw [hyu₀,hfy₀] at hfy1
       have hcancel : fullCycleType (_h y₀ * swap u.succ 0)+{w₀}=((w₀ + 1)::ₘb_rem)+{w₀}:=by
         rw [hfy1];simp only [← singleton_add];abel
       exact add_right_cancel hcancel
     · rw [hzu₀,hfz₀] at hfz1
       have hcancel : fullCycleType (swap u.succ 0 * _h z₀)+{1}=((1+1)::ₘc_rem)+{1}:=by
         rw [hfz1];simp only [← singleton_add];abel
       exact add_right_cancel hcancel
     · rw [hox_s,hou]
     · rw [hyu1,hx0]
     · rw [hyu1];exact Fin.succ_ne_zero u
     · rw [hy0,hox_s,hoyu]
     · rw [hoy0,hyu₀]
     · rw [hoz0,hzu₀]
     · rw [hy0];exact Fin.succ_ne_zero _
   · rcases ih (by omega) with ⟨xk,yk,zk,u₀,d_last,hxyzk,htrk,hfxk,hfyk,hfzk,
       hou0,hx_yu0,hu0_ne,hxd,hox_yd,hoy_d,hoz_d,hyd_ne,_⟩
     have hf_le_dk : f≤ d₀ + k:=by
       have hsum:=congrArg Multiset.sum hfxk;have htot : (fullCycleType xk).sum=d₀ + k:=_b2 xk;rw [htot,Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at hsum;omega
     rcases _bH hxyzk htrk d_last with
       ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hx0,hyd1,hy0,_,hoy0,hoz0,hox_s,hy_s,hfix_s⟩

     refine ⟨_h xk,_h yk * swap d_last.succ 0,swap d_last.succ 0 * _h zk,u₀.succ,0,
       hxyz1,htr1,?_,?_,?_,?_,?_,?_,hx0,?_,?_,?_,?_,?_⟩
     · rw [hfx1,hfxk,show d₀ + (k+1) - f=(d₀ + k - f)+1 by omega,replicate_succ]
       simp only [← singleton_add];abel
     · rw [hoy_d,hfyk] at hfy1
       have hcancel : fullCycleType (_h yk * swap d_last.succ 0)+{w₀ + k} =
           ((w₀ + (k+1))::ₘb_rem)+{w₀ + k}:=by
         rw [hfy1,show w₀ + k+1=w₀ + (k+1) by omega];simp only [← singleton_add];abel
       exact add_right_cancel hcancel
     · rw [hoz_d,hfzk] at hfz1
       have hcancel : fullCycleType (swap d_last.succ 0 * _h zk)+{1+k} =
           ((1+(k+1))::ₘc_rem)+{1+k}:=by
         rw [hfz1,show 1+k+1=1+(k+1) by omega];simp only [← singleton_add];abel
       exact add_right_cancel hcancel
     · rw [hox_s,hou0]
     · rw [hy_s u₀];split_ifs
       · exact hx0
       · exact hfix_s _ hx_yu0
     · rw [hy_s u₀];split_ifs
       · exact Fin.succ_ne_zero _
       · exact fun h => hu0_ne (Fin.succ_inj.mp h)
     · rw [hy0,hox_s,hox_yd]
     · rw [hoy0,hoy_d];omega
     · rw [hoz0,hoz_d];omega
     · rw [hy0];exact Fin.succ_ne_zero _
     · intro _;refine ⟨d_last.succ,hfix_s _ hxd,hyd1,Fin.succ_ne_zero _,?_⟩;rw [hy0];exact fun h => hyd_ne (Fin.succ_inj.mp h)

private lemma _c4 {w v g W V : ℕ}
   (hwv : v≤ w) (hv3 : 3≤ v) (hg : g=Nat.gcd w v) (hW : W=w / g) (hV : V=v / g) :
   _be (V * w) (W+V - 1) (Multiset.replicate V w) (Multiset.replicate W v) ∧
   _bl (V * w) (W+V - 1) (Multiset.replicate V w) (Multiset.replicate W v):=by
 have hg_pos : 0 < g:=Nat.pos_of_ne_zero (by
   rw [hg];intro h;have:=(Nat.gcd_eq_zero_iff.mp h).2;omega)
 have hWg : g * W=w:=by rw [hW,hg];exact Nat.mul_div_cancel' (Nat.gcd_dvd_left w v)
 have hVg : g * V=v:=by rw [hV,hg];exact Nat.mul_div_cancel' (Nat.gcd_dvd_right w v)
 have hV_pos : 1≤ V:=by nlinarith only [hg_pos,hVg,hv3]
 have hW_ge_V : V≤ W:=by nlinarith only [hg_pos,hWg,hVg,hwv]
 by_cases hWV : W=V
 · have hcop : Nat.Coprime W V:=by rw [hW,hV,hg];exact Nat.coprime_div_gcd_div_gcd (hg ▸ hg_pos)
   have hV1 : V=1:=by
     have : V ∣ 1:=by rw [← hcop.gcd_eq_one,hWV,Nat.gcd_self]
     exact Nat.eq_one_of_dvd_one this
   have hW1 : W=1:=by omega
   have hw_eq : w=v:=by nlinarith only [hWg,hVg,hV1,hW1]
   subst hw_eq;simpa [hV1,hW1] using _bh hv3
 · have hW_gt : V < W:=by omega
   have hW2 : 2≤ W:=by omega
   have hVw_eq : V * w=W * v:=by
     calc V * w=V * (g * W):=by rw [hWg]
       _=W * (g * V):=by ring
       _=W * v:=by rw [hVg]
   have hw_gt : v < w:=by nlinarith only [hg_pos,hWg,hVg,hW_gt]
   have hVw_ge_2v : 2 * v≤ V * w:=by nlinarith only [hVw_eq,hW2]
   set b_rem:=Multiset.replicate (V - 1) w;set c_rem:=Multiset.replicate (W - 1) v
   have hU0 : _D (V * w - v) ((w - v)::ₘb_rem) c_rem:=by
     apply _P (((w - v)::ₘb_rem).card+c_rem.card) rfl
       cons_ne_zero
       (by intro h0;have hcard:=congrArg Multiset.card h0
           simp only [c_rem,card_replicate,card_zero] at hcard
           clear * - hcard hW2;omega)
     · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx'
       · clear * - hw_gt;omega
       · rw [mem_replicate] at hx';clear * - hx' hwv hv3;omega
     · intro y hy;rw [mem_replicate] at hy;clear * - hy hv3;omega
     · simp only [b_rem,Multiset.sum_cons,sum_replicate,smul_eq_mul]
       have h1 : (V - 1) * w+w=V * w:=by
         rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hV_pos]
       clear * - h1 hw_gt hVw_ge_2v;omega
     · simp only [c_rem,sum_replicate,smul_eq_mul]
       have h1 : (W - 1) * v+v=W * v:=by
         rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by clear * - hW2;omega)]
       clear * - h1 hVw_eq hVw_ge_2v;omega
     · have hgcd_le : (((w - v)::ₘb_rem)+c_rem).gcd≤ g:=by
         have hdvd_w : (((w - v)::ₘb_rem)+c_rem).gcd ∣ w:=by
           have hd1 : (((w - v)::ₘb_rem)+c_rem).gcd ∣ w - v :=
             gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
           have hd2 : (((w - v)::ₘb_rem)+c_rem).gcd ∣ v :=
             gcd_dvd (mem_add.mpr (Or.inr
               (mem_replicate.mpr ⟨by clear * - hW2;omega,rfl⟩)))
           have:=Nat.dvd_add hd1 hd2
           rwa [Nat.sub_add_cancel (by clear * - hw_gt;omega)] at this
         have hdvd_v : (((w - v)::ₘb_rem)+c_rem).gcd ∣ v :=
           gcd_dvd (mem_add.mpr (Or.inr
             (mem_replicate.mpr ⟨by clear * - hW2;omega,rfl⟩)))
         have hdvd_g : (((w - v)::ₘb_rem)+c_rem).gcd ∣ g:=by
           rw [hg];exact Nat.dvd_gcd hdvd_w hdvd_v
         exact Nat.le_of_dvd hg_pos hdvd_g
       have hcard_u0 : ((w - v)::ₘb_rem).card+c_rem.card - 1=W+V - 2:=by
         simp only [b_rem,c_rem,card_cons,card_replicate];clear * - hV_pos hW2;omega
       rw [hcard_u0]
       have hWV_ineq : W+V - 2≤ (W - 1) * V:=by
         have hV_eq : V=(V - 1)+1:=(Nat.sub_add_cancel hV_pos).symm
         have h1 : (W - 1) * V=(W - 1) * (V - 1)+(W - 1):=by
           calc (W - 1) * V=(W - 1) * ((V - 1)+1):=congrArg ((W - 1) * ·) hV_eq
             _=(W - 1) * (V - 1)+(W - 1):=by rw [mul_add,mul_one]
         have h2 : V - 1≤ (W - 1) * (V - 1):=Nat.le_mul_of_pos_left _ (by clear * - hW2;omega)
         clear * - h1 h2 hW2 hV_pos;omega
       have hmul : g * (W+V - 2)≤ V * w - v:=by
         have h1 : g * ((W - 1) * V)=(W - 1) * (g * V):=by ring
         rw [hVg] at h1
         have h2 : (W - 1) * v=V * w - v:=by
           have : (W - 1) * v+v=W * v:=by
             rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by clear * - hW2;omega)]
           clear * - this hVw_eq;omega
         calc g * (W+V - 2)≤ g * ((W - 1) * V):=Nat.mul_le_mul_left g hWV_ineq
           _=V * w - v:=by rw [h1,h2]
       exact le_trans (Nat.mul_le_mul_right _ hgcd_le) hmul
   have hE : _f (V * w - (v - 1)) ((w - v+1)::ₘb_rem) (1::ₘc_rem) (w - v+1) 1:=by
     have hsub1 : V * w - (v - 1) - 1=V * w - v:=by clear * - hVw_ge_2v hv3;omega
     have hcard_le : (V - 1)+(W - 1)+1≤ V * w - (v - 1):=by
       have h1 : (W - 1) * v+v=W * v:=by
         rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by clear * - hW2;omega)]
       have h2 : (W - 1) * 3≤ (W - 1) * v:=Nat.mul_le_mul_left _ hv3;clear * - h1 h2 hVw_eq hW2 hV_pos hW_gt hv3;omega
     apply _b4 (by clear * - hw_gt;omega) (by clear * - hVw_ge_2v hv3;omega)
     · simp only [b_rem,c_rem,card_replicate];exact hcard_le
     · rw [show w - v+1 - 1=w - v by clear * - hw_gt;omega,hsub1]
       exact hU0
   have hcard_f : b_rem.card+c_rem.card+1=W+V - 1:=by
     simp only [b_rem,c_rem,card_replicate];clear * - hV_pos hW2;omega
   have hres:=_bR hcard_f (by clear * - hW2 hV_pos;omega)
     (by clear * - hw_gt;omega) hE (v - 1) (by clear * - hv3;omega)
   have hdim : V * w - (v - 1)+(v - 1)=V * w:=by clear * - hVw_ge_2v hv3;omega
   have hbw : (w - v+1+(v - 1))::ₘb_rem=Multiset.replicate V w:=by
     rw [show w - v+1+(v - 1)=w by clear * - hw_gt hv3;omega,
       show V=(V - 1)+1 by clear * - hV_pos;omega,replicate_succ]
   have hcv : (1+(v - 1))::ₘc_rem=Multiset.replicate W v:=by
     rw [show 1+(v - 1)=v by clear * - hv3;omega,
       show W=(W - 1)+1 by clear * - hW2;omega,replicate_succ]
   rw [hdim,hbw,hcv] at hres;exact hres

private lemma _bX {d p q s w v m n Q kc bo co w₁ v₁ : ℕ}
   (hp3 : 3≤ p) (hq3 : 3≤ q) (hd_eq : p+q+s=d) (hw3 : 3≤ w) (hv3 : 3≤ v)
   (hmn : m+n+2=p+q) (hdm : m * w+1=d) (hdn : n * v+1=d)
   (hQ_le : Q≤ m - 1) (hkc_le : kc≤ n - 1) (hQkc : Q+kc=q - 2)
   (hbc_o : (bo=1∧co=0)∨(bo=0∧co=1))
   (hw1_lo : 1≤ w₁) (hw1_hi : w₁ ≤ w - 1) (hv1_lo : 1≤ v₁) (hv1_hi : v₁ ≤ v - 1)
   (hwv1_lo : 3≤ w₁ + v₁) (hwv1_hi : w₁ + v₁ ≤ w+v - 3)
   (hbal : Q * w+bo+w₁ = kc * v+co+v₁) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate m w ∧
     fullCycleType z=1::ₘMultiset.replicate n v ∧
     x * y * z=1∧Transitive x y z:=by
 have hm1 : 1≤ m:=by
   by_contra h;have hm0 : m=0:=by omega
   rw [hm0,zero_mul] at hdm;omega
 have hn1 : 1≤ n:=by
   by_contra h;have hn0 : n=0:=by omega
   rw [hn0,zero_mul] at hdn;omega
 set d₁ := Q * w+bo+w₁;set d₂ := d - d₁;set w₂ := w - w₁;set v₂ := v - v₁
 have hQ_mw : (m - 1 - Q) * w+Q * w+w=m * w:=by
   calc (m - 1 - Q) * w+Q * w+w=(m - 1 - Q+Q+1) * w:=by ring
     _=m * w:=by rw [show m - 1 - Q+Q+1=m by clear * - hQ_le hm1;omega]
 have hkc_nv : (n - 1 - kc) * v+kc * v+v=n * v:=by
   calc (n - 1 - kc) * v+kc * v+v=(n - 1 - kc+kc+1) * v:=by ring
     _=n * v:=by rw [show n - 1 - kc+kc+1=n by clear * - hkc_le hn1;omega]
 have hbo_co : bo+co=1:=by rcases hbc_o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
 have hd1_ge : q≤ d₁ := by
   have hQw : Q * 3≤ Q * w:=Nat.mul_le_mul_left Q hw3;have hkcv : kc * 3≤ kc * v:=Nat.mul_le_mul_left kc hv3;clear * - hQw hkcv hQkc hq3 hbo_co hwv1_lo hbal;omega
 have hd1_le : d₁ ≤ d:=by clear * - hQ_mw hdm hbo_co hw1_hi hw3;omega
 have hd2_ge : p≤ d₂ := by
   have hQw2 : (m - 1 - Q) * 3≤ (m - 1 - Q) * w:=Nat.mul_le_mul_left _ hw3;have hkcv2 : (n - 1 - kc) * 3≤ (n - 1 - kc) * v:=Nat.mul_le_mul_left _ hv3
   clear * - hQw2 hkcv2 hQ_mw hkc_nv hdm hdn hmn hQkc hQ_le hkc_le hm1 hn1 hp3 hq3
     hbo_co hw1_hi hv1_hi hwv1_hi hw3 hv3 hbal;omega
 rcases hbc_o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · have hT1 : _f d₁ (w₁ ::ₘ 1::ₘMultiset.replicate Q w)
       (v₁ ::ₘ Multiset.replicate kc v) w₁ v₁ := by
     apply _q d₁
       (by simp only [card_cons,card_replicate];clear * - hQkc hq3;omega)
       hw1_lo hv1_lo hwv1_lo
     · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx'
       · exact Nat.one_pos
       · rw [mem_replicate] at hx';clear * - hx' hw3;omega
     · intro y hy;rw [mem_replicate] at hy;clear * - hy hv3;omega
     · simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul];clear * -;omega
     · simp only [sum_replicate,smul_eq_mul];clear * - hbal;omega
     · simp only [card_cons,card_replicate];clear * - hQkc hq3 hd1_ge;omega
     · exact Or.inl (Multiset.mem_cons_self _ _)
   have hT2 : _f d₂ (w₂ ::ₘ Multiset.replicate (m - 1 - Q) w)
       (v₂ ::ₘ 1::ₘMultiset.replicate (n - 1 - kc) v) w₂ v₂ := by
     apply _q d₂
       (by simp only [card_cons,card_replicate]
           clear * - hmn hQkc hQ_le hkc_le hm1 hn1 hp3 hq3;omega)
       (by clear * - hw1_hi hw3;omega) (by clear * - hv1_hi hv3;omega)
       (by clear * - hwv1_hi hw1_hi hv1_hi hw3 hv3;omega)
     · intro x hx;rw [mem_replicate] at hx;clear * - hx hw3;omega
     · intro y hy;rcases Multiset.mem_cons.mp hy with rfl | hy'
       · exact Nat.one_pos
       · rw [mem_replicate] at hy';clear * - hy' hv3;omega
     · simp only [sum_replicate,smul_eq_mul];clear * - hQ_mw hdm hw1_hi hw3;omega
     · simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul];clear * - hkc_nv hdn hbal hv1_hi hv3;omega
     · simp only [card_cons,card_replicate];clear * - hmn hQkc hQ_le hkc_le hm1 hn1 hp3 hq3 hd2_ge;omega
     · exact Or.inr (Multiset.mem_cons_self _ _)
   rcases _a3 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   have hdim : d₁ + d₂ = d:=by clear * - hd1_le;omega
   refine _ac hdim ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · have hf1 : (1::ₘMultiset.replicate Q w).card+(Multiset.replicate kc v).card+1=q:=by
       simp only [card_cons,card_replicate];clear * - hQkc hq3;omega
     have hf2 : (Multiset.replicate (m - 1 - Q) w).card +
         (1::ₘMultiset.replicate (n - 1 - kc) v).card+1=p:=by
       simp only [card_cons,card_replicate];clear * - hmn hQkc hQ_le hkc_le hm1 hn1 hq3;omega
     rw [hfx,hf1,hf2,cons_add,add_cons,cons_swap,
       ← replicate_add,show (d₁ - q)+(d₂ - p)=s by clear * - hdim hd_eq hd1_ge hd2_ge;omega]
   · rw [hfy,show w₁ + w₂ = w by clear * - hw1_hi hw3;omega,cons_add,cons_swap,
       ← replicate_add,← replicate_succ,show Q+(m - 1 - Q)+1=m by clear * - hQ_le hm1;omega]
   · rw [hfz,show v₁ + v₂ = v by clear * - hv1_hi hv3;omega,add_cons,cons_swap,
       ← replicate_add,← replicate_succ,show kc+(n - 1 - kc)+1=n by clear * - hkc_le hn1;omega]
 · have hT1 : _f d₁ (w₁ ::ₘ Multiset.replicate Q w)
       (v₁ ::ₘ 1::ₘMultiset.replicate kc v) w₁ v₁ := by
     apply _q d₁
       (by simp only [card_cons,card_replicate];clear * - hQkc hq3;omega)
       hw1_lo hv1_lo hwv1_lo
     · intro x hx;rw [mem_replicate] at hx;clear * - hx hw3;omega
     · intro y hy;rcases Multiset.mem_cons.mp hy with rfl | hy'
       · exact Nat.one_pos
       · rw [mem_replicate] at hy';clear * - hy' hv3;omega
     · simp only [sum_replicate,smul_eq_mul];clear * -;omega
     · simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul];clear * - hbal;omega
     · simp only [card_cons,card_replicate];clear * - hQkc hq3 hd1_ge;omega
     · exact Or.inr (Multiset.mem_cons_self _ _)
   have hT2 : _f d₂ (w₂ ::ₘ 1::ₘMultiset.replicate (m - 1 - Q) w)
       (v₂ ::ₘ Multiset.replicate (n - 1 - kc) v) w₂ v₂ := by
     apply _q d₂
       (by simp only [card_cons,card_replicate]
           clear * - hmn hQkc hQ_le hkc_le hm1 hn1 hp3 hq3;omega)
       (by clear * - hw1_hi hw3;omega) (by clear * - hv1_hi hv3;omega)
       (by clear * - hwv1_hi hw1_hi hv1_hi hw3 hv3;omega)
     · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx'
       · exact Nat.one_pos
       · rw [mem_replicate] at hx';clear * - hx' hw3;omega
     · intro y hy;rw [mem_replicate] at hy;clear * - hy hv3;omega
     · simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul];clear * - hQ_mw hdm hw1_hi hw3;omega
     · simp only [sum_replicate,smul_eq_mul];clear * - hkc_nv hdn hbal hv1_hi hv3;omega
     · simp only [card_cons,card_replicate];clear * - hmn hQkc hQ_le hkc_le hm1 hn1 hp3 hq3 hd2_ge;omega
     · exact Or.inl (Multiset.mem_cons_self _ _)
   rcases _a3 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   have hdim : d₁ + d₂ = d:=by clear * - hd1_le;omega
   refine _ac hdim ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · have hf1 : (Multiset.replicate Q w).card+(1::ₘMultiset.replicate kc v).card+1=q:=by
       simp only [card_cons,card_replicate];clear * - hQkc hq3;omega
     have hf2 : (1::ₘMultiset.replicate (m - 1 - Q) w).card +
         (Multiset.replicate (n - 1 - kc) v).card+1=p:=by
       simp only [card_cons,card_replicate];clear * - hmn hQkc hQ_le hkc_le hm1 hn1 hq3;omega
     rw [hfx,hf1,hf2,cons_add,add_cons,cons_swap,
       ← replicate_add,show (d₁ - q)+(d₂ - p)=s by clear * - hdim hd_eq hd1_ge hd2_ge;omega]
   · rw [hfy,show w₁ + w₂ = w by clear * - hw1_hi hw3;omega,add_cons,cons_swap,
       ← replicate_add,← replicate_succ,show Q+(m - 1 - Q)+1=m by clear * - hQ_le hm1;omega]
   · rw [hfz,show v₁ + v₂ = v by clear * - hv1_hi hv3;omega,cons_add,cons_swap,
       ← replicate_add,← replicate_succ,show kc+(n - 1 - kc)+1=n by clear * - hkc_le hn1;omega]

private lemma _bE {d p q s w v m n g W V t : ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hd_eq : p+q+s=d)
   (hwv : v≤ w) (hv3 : 3≤ v) (hmn : m+n+2=p+q) (hdm : m * w+1=d)
   (hg : g=Nat.gcd w v) (hW : W=w / g) (hV : V=v / g)
   (hWg : g * W=w) (hVg : g * V=v)
   (hV_pos : 1≤ V) (hW_ge_V : V≤ W) (ht_m : m=V * t) (ht_n : n=W * t)
   (hdvd : (W+V) ∣ (q - 1)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate m w ∧
     fullCycleType z=1::ₘMultiset.replicate n v ∧
     x * y * z=1∧Transitive x y z:=by
 have hVw_eq : V * w=W * v:=by
   calc V * w=V * (g * W):=by rw [hWg]
     _=W * (g * V):=by ring
     _=W * v:=by rw [hVg]
 rcases hdvd with ⟨b_cnt,hb_cnt⟩
 have hsum_pq : p+q=t * (W+V)+2:=by
   have : m+n=t * (W+V):=by rw [ht_m,ht_n];ring
   omega
 have hb_pos : 1≤ b_cnt:=by
   by_contra h0;have : b_cnt=0:=by omega
   rw [this,mul_zero] at hb_cnt;omega
 have hb_lt_t : b_cnt < t:=by
   by_contra hge
   have hmul : (W+V) * t≤ q - 1:=by
     rw [hb_cnt];exact Nat.mul_le_mul_left _ (by omega)
   rw [mul_comm] at hmul;omega
 set a_cnt:=t - b_cnt
 have ha_pos : 1≤ a_cnt:=by omega
 have hp_eq : p=(W+V) * a_cnt+1:=by
   have : (W+V) * a_cnt+(W+V) * b_cnt=t * (W+V):=by
     rw [← Nat.mul_add,show a_cnt+b_cnt=t by omega,mul_comm]
   omega
 have hq_eq : q=(W+V) * b_cnt+1:=by omega
 rcases _c4 hwv hv3 hg hW hV with ⟨hU2,hU1⟩
 have hVw_ge_raw : W+V+1≤ V * w:=by nlinarith only [hVw_eq,hv3,hV_pos,hW_ge_V]
 have hVw_ge : W+V - 1+2≤ V * w:=by clear * - hVw_ge_raw hV_pos hW_ge_V;omega
 have hbase0:=_ap hU2 hU1
   (by clear * - hV_pos hW_ge_V;omega) (by clear * - hV_pos hW_ge_V;omega)
   hVw_ge (by clear * - hVw_ge hV_pos hW_ge_V;omega)
 have hf_add2 : W+V - 1+2=W+V+1:=by clear * - hV_pos hW_ge_V;omega
 have hrep_b : Multiset.replicate V w+Multiset.replicate V w=Multiset.replicate (2 * V) w:=by
   rw [← replicate_add,show V+V=2 * V by omega]
 have hrep_c : Multiset.replicate W v+Multiset.replicate W v=Multiset.replicate (2 * W) v:=by
   rw [← replicate_add,show W+W=2 * W by omega]
 rw [hf_add2,hrep_b,hrep_c] at hbase0
 have hT_q : ∀ r : ℕ,1≤ r →
     _D (r * (V * w)) ((v - 1)::ₘ(1::ₘMultiset.replicate (r * W - 1) v))
       (Multiset.replicate (r * V) w):=by
   intro r hr
   apply _P
     (((v - 1)::ₘ1::ₘMultiset.replicate (r * W - 1) v).card+(Multiset.replicate (r * V) w).card)
     rfl cons_ne_zero
     (by intro h0;have hcard:=congrArg Multiset.card h0
         simp only [card_replicate,card_zero] at hcard
         nlinarith only [hcard,hr,hV_pos])
   · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx1
     · clear * - hv3;omega
     · rcases Multiset.mem_cons.mp hx1 with rfl | hx2
       · exact Nat.one_pos
       · rw [mem_replicate] at hx2;clear * - hx2 hv3;omega
   · intro y hy;rw [mem_replicate] at hy;clear * - hy hwv hv3;omega
   · simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul]
     have hrW : 1≤ r * W:=by nlinarith only [hr,hV_pos,hW_ge_V]
     have h1 : (r * W - 1) * v+v=r * W * v:=by
       rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hrW]
     have h2 : r * W * v=r * (V * w):=by rw [hVw_eq];ring
     clear * - h1 h2 hv3;omega
   · simp only [sum_replicate,smul_eq_mul];ring
   · have h1mem : 1 ∈ ((v - 1)::ₘ1::ₘMultiset.replicate (r * W - 1) v) +
         Multiset.replicate (r * V) w :=
       mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
     have hgcd1 : (((v - 1)::ₘ1::ₘMultiset.replicate (r * W - 1) v) +
         Multiset.replicate (r * V) w).gcd=1 :=
       Nat.eq_one_of_dvd_one (gcd_dvd h1mem)
     rw [hgcd1,one_mul];simp only [card_cons,card_replicate]
     have hrW : 1≤ r * W:=by nlinarith only [hr,hV_pos,hW_ge_V]
     have hle_mul : r * (W+V)≤ r * (V * w) :=
       Nat.mul_le_mul_left r (by clear * - hVw_ge_raw;omega)
     have hr_eq : r * (W+V)=r * W+r * V:=mul_add r W V;clear * - hrW hle_mul hr_eq;omega
 have hT_p : ∀ r : ℕ,1≤ r →
     _D (r * (V * w)) ((w - 1)::ₘ(1::ₘMultiset.replicate (r * V - 1) w))
       (Multiset.replicate (r * W) v):=by
   intro r hr
   apply _P
     (((w - 1)::ₘ1::ₘMultiset.replicate (r * V - 1) w).card+(Multiset.replicate (r * W) v).card)
     rfl cons_ne_zero
     (by intro h0;have hcard:=congrArg Multiset.card h0
         simp only [card_replicate,card_zero] at hcard
         nlinarith only [hcard,hr,hV_pos,hW_ge_V])
   · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx1
     · clear * - hwv hv3;omega
     · rcases Multiset.mem_cons.mp hx1 with rfl | hx2
       · exact Nat.one_pos
       · rw [mem_replicate] at hx2;clear * - hx2 hwv hv3;omega
   · intro y hy;rw [mem_replicate] at hy;clear * - hy hv3;omega
   · simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul]
     have hrV : 1≤ r * V:=by nlinarith only [hr,hV_pos]
     have h1 : (r * V - 1) * w+w=r * V * w:=by
       rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hrV]
     have h2 : r * V * w=r * (V * w):=by ring
     clear * - h1 h2 hwv hv3;omega
   · simp only [sum_replicate,smul_eq_mul];rw [hVw_eq];ring
   · have h1mem : 1 ∈ ((w - 1)::ₘ1::ₘMultiset.replicate (r * V - 1) w) +
         Multiset.replicate (r * W) v :=
       mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
     have hgcd1 : (((w - 1)::ₘ1::ₘMultiset.replicate (r * V - 1) w) +
         Multiset.replicate (r * W) v).gcd=1 :=
       Nat.eq_one_of_dvd_one (gcd_dvd h1mem)
     rw [hgcd1,one_mul];simp only [card_cons,card_replicate]
     have hrV : 1≤ r * V:=by nlinarith only [hr,hV_pos]
     have hle_mul : r * (V+W)≤ r * (V * w) :=
       Nat.mul_le_mul_left r (by clear * - hVw_ge_raw;omega)
     have hr_eq : r * (V+W)=r * V+r * W:=mul_add r V W;clear * - hrV hle_mul hr_eq;omega
 have hface_q : _bq ((1+b_cnt) * (V * w)+1) q (W+V+1)
     ((1+b_cnt) * (V * w)+1 - q - (W+V+1))
     (1::ₘMultiset.replicate ((1+b_cnt) * V) w)
     (1::ₘMultiset.replicate ((1+b_cnt) * W) v):=by
   by_cases hb1 : b_cnt=1
   · subst hb1;rcases hbase0 with ⟨x,y,z,ub,uc,hxyz,htr,hfx,hfy,hfz,hyub,_,hxub,hxuc,_⟩;have hyub_fix : y ub=ub:=(_u y ub).mp hyub
     have hdim_q : (1+1) * (V * w)+1=V * w+V * w+1:=by ring
     have hq1 : q=W+V+1:=by clear * - hq_eq;omega
     have hs_eq : (1+1) * (V * w)+1 - q - (W+V+1) =
         (V * w - (W+V - 1))+(V * w - (W+V - 1)) - 3:=by
       clear * - hq1 hVw_ge hV_pos hW_ge_V;omega
     rw [hs_eq,hdim_q,hq1]
     exact ⟨x,y,z,ub,hxyz,htr,hfx,hfy,hfz,hyub,by rw [hyub_fix,hxub]⟩
   · have hbm1 : 1≤ b_cnt - 1:=by clear * - hb_pos hb1;omega
     have hgl:=_ax (k₂ := (b_cnt - 1) * (W+V))
       (by simp only [card_cons,card_replicate]
           have h1 : 1≤ (b_cnt - 1) * W:=by nlinarith only [hbm1,hV_pos,hW_ge_V]
           have h2 : (b_cnt - 1) * (W+V)=(b_cnt - 1) * W+(b_cnt - 1) * V:=mul_add _ _ _
           clear * - h1 h2;omega) hbase0 (hT_q (b_cnt - 1) hbm1)
     have hdim_eq : V * w+V * w+1+(b_cnt - 1) * (V * w)=(1+b_cnt) * (V * w)+1:=by
       have : (b_cnt - 1) * (V * w)+2 * (V * w)=(1+b_cnt) * (V * w):=by
         rw [← Nat.add_mul,show b_cnt - 1+2=1+b_cnt by clear * - hb_pos;omega]
       clear * - this;omega
     have hq_add : W+V+1+(b_cnt - 1) * (W+V)=q:=by
       have : (b_cnt - 1) * (W+V)+(W+V)=(W+V) * b_cnt:=by
         rw [mul_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hb_pos]
       clear * - this hq_eq;omega
     have hs_add : (V * w - (W+V - 1))+(V * w - (W+V - 1)) - 3 +
         ((b_cnt - 1) * (V * w) - (b_cnt - 1) * (W+V)) =
         (1+b_cnt) * (V * w)+1 - q - (W+V+1):=by
       have h1 : (b_cnt - 1) * (W+V)≤ (b_cnt - 1) * (V * w) :=
         Nat.mul_le_mul_left _ (by clear * - hVw_ge_raw;omega)
       clear * - h1 hdim_eq hq_add hVw_ge hV_pos hW_ge_V;omega
     have hb_add : Multiset.replicate (2 * V) w+Multiset.replicate ((b_cnt - 1) * V) w =
         Multiset.replicate ((1+b_cnt) * V) w:=by
       rw [← replicate_add]
       congr 1;rw [← Nat.add_mul,show 2+(b_cnt - 1)=1+b_cnt by clear * - hb_pos;omega]
     have hc_add : (v - 1+1)::ₘ(Multiset.replicate (2 * W) v +
         (1::ₘMultiset.replicate ((b_cnt - 1) * W - 1) v)) =
         1::ₘMultiset.replicate ((1+b_cnt) * W) v:=by
       have hv_eq : v - 1+1=v:=by clear * - hv3;omega
       have hW_eq : 2 * W+((b_cnt - 1) * W - 1)+1=(1+b_cnt) * W:=by
         have h1 : 1≤ (b_cnt - 1) * W:=by nlinarith only [hbm1,hV_pos,hW_ge_V]
         have h2 : 2 * W+(b_cnt - 1) * W=(1+b_cnt) * W:=by
           rw [← Nat.add_mul,show 2+(b_cnt - 1)=1+b_cnt by clear * - hb_pos;omega]
         clear * - h1 h2;omega
       rw [hv_eq,add_cons,cons_swap,← replicate_add,
         ← replicate_succ,hW_eq]
     rw [hdim_eq,hq_add,hs_add,hb_add,hc_add] at hgl;exact hgl
 by_cases ha1 : a_cnt=1
 · have hdim : (1+b_cnt) * (V * w)+1=d:=by
     have ht_eq : 1+b_cnt=t:=by clear * - ha1 hb_lt_t;omega
     rw [ht_eq,← mul_assoc,mul_comm t V,← ht_m,hdm]
   have hp1 : W+V+1=p:=by rw [hp_eq,ha1,mul_one]
   have hs1 : (1+b_cnt) * (V * w)+1 - q - (W+V+1)=s:=by clear * - hdim hp1 hd_eq;omega
   have hm1 : (1+b_cnt) * V=m:=by
     have ht_eq : 1+b_cnt=t:=by clear * - ha1 hb_lt_t;omega
     rw [ht_eq,mul_comm,ht_m]
   have hn1 : (1+b_cnt) * W=n:=by
     have ht_eq : 1+b_cnt=t:=by clear * - ha1 hb_lt_t;omega
     rw [ht_eq,mul_comm,ht_n]
   rw [hs1,hdim,hp1,hm1,hn1] at hface_q;exact hface_q.toRealizable
 · have ham1 : 1≤ a_cnt - 1:=by clear * - ha_pos ha1;omega
   have hgl2:=_aK (k₂ := (a_cnt - 1) * (W+V))
     (by simp only [card_cons,card_replicate]
         have h1 : 1≤ (a_cnt - 1) * V:=by nlinarith only [ham1,hV_pos]
         have h2 : (a_cnt - 1) * (W+V)=(a_cnt - 1) * W+(a_cnt - 1) * V:=mul_add _ _ _
         clear * - h1 h2;omega)
     hface_q (hT_p (a_cnt - 1) ham1)
   have hdim : (1+b_cnt) * (V * w)+1+(a_cnt - 1) * (V * w)=d:=by
     have ht_eq : (1+b_cnt)+(a_cnt - 1)=t:=by clear * - ha_pos hb_lt_t;omega
     calc (1+b_cnt) * (V * w)+1+(a_cnt - 1) * (V * w)
         = ((1+b_cnt)+(a_cnt - 1)) * (V * w)+1:=by ring
       _=t * (V * w)+1:=by rw [ht_eq]
       _=(V * t) * w+1:=by ring
       _=m * w+1:=by rw [← ht_m]
       _=d:=hdm
   have hp_add : W+V+1+(a_cnt - 1) * (W+V)=p:=by
     have : (a_cnt - 1) * (W+V)+(W+V)=(W+V) * a_cnt:=by
       rw [mul_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ha_pos]
     clear * - this hp_eq;omega
   have hs_add : (1+b_cnt) * (V * w)+1 - q - (W+V+1) +
       ((a_cnt - 1) * (V * w) - (a_cnt - 1) * (W+V))=s:=by
     have h1 : (a_cnt - 1) * (W+V)≤ (a_cnt - 1) * (V * w) :=
       Nat.mul_le_mul_left _ (by clear * - hVw_ge_raw;omega)
     have h2 : q+(W+V+1)≤ (1+b_cnt) * (V * w)+1:=by
       nlinarith only [hq_eq,hVw_ge_raw,hb_pos,hV_pos,hW_ge_V]
     clear * - h1 h2 hdim hp_add hd_eq;omega
   have hb_add : (w - 1+1)::ₘ(Multiset.replicate ((1+b_cnt) * V) w +
       (1::ₘMultiset.replicate ((a_cnt - 1) * V - 1) w))=1::ₘMultiset.replicate m w:=by
     have hw_eq : w - 1+1=w:=by clear * - hwv hv3;omega
     have hm_eq : (1+b_cnt) * V+((a_cnt - 1) * V - 1)+1=m:=by
       have h1 : 1≤ (a_cnt - 1) * V:=by nlinarith only [ham1,hV_pos]
       have h2 : (1+b_cnt) * V+(a_cnt - 1) * V=t * V:=by
         rw [← Nat.add_mul,show 1+b_cnt+(a_cnt - 1)=t by clear * - ha_pos hb_lt_t;omega]
       rw [ht_m,mul_comm V t];clear * - h1 h2;omega
     rw [hw_eq,add_cons,cons_swap,← replicate_add,
       ← replicate_succ,hm_eq]
   have hc_add : (1::ₘMultiset.replicate ((1+b_cnt) * W) v) +
       Multiset.replicate ((a_cnt - 1) * W) v=1::ₘMultiset.replicate n v:=by
     have hn_eq : (1+b_cnt) * W+(a_cnt - 1) * W=n:=by
       rw [← Nat.add_mul,show 1+b_cnt+(a_cnt - 1)=t by clear * - ha_pos hb_lt_t;omega,
         mul_comm,← ht_n]
     rw [cons_add,← replicate_add,hn_eq]
   rcases hgl2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine _ac hdim ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · rw [hfx,hp_add,hs_add,cons_swap]
   · rw [hfy,hb_add]
   · rw [hfz,hc_add]

private lemma _bA {d p q s w v m n g W V : ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hd_eq : p+q+s=d)
   (hwv : v≤ w) (hv3 : 3≤ v) (hmn : m+n+2=p+q)
   (hdm : m * w+1=d) (hdn : n * v+1=d)
   (hg_pos : 0 < g) (hWg : g * W=w) (hVg : g * V=v) (hcop : Nat.Coprime W V)
   (hndvd : ¬ (W+V) ∣ (q - 1)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate m w ∧
     fullCycleType z=1::ₘMultiset.replicate n v ∧
     x * y * z=1∧Transitive x y z:=by
 set K:=q - 2;set Q:=((q - 1) * v) / (w+v);set r:=((q - 1) * v) % (w+v)
 have hdiv : Q * (w+v)+r=(q - 1) * v:=by
   simpa [Q,r,mul_comm] using Nat.div_add_mod ((q - 1) * v) (w+v)
 have hr_lt : r < w+v:=Nat.mod_lt _ (by omega)
 have hr_pos : 1≤ r:=by
   by_contra h0
   have hr0 : r=0:=by omega
   have hdvd1 : (w+v) ∣ (q - 1) * v:=⟨Q,by rw [mul_comm];linarith only [hdiv,hr0]⟩
   have hwg_eq : w+v=g * (W+V):=by rw [← hWg,← hVg];ring
   rw [hwg_eq,← hVg,show (q - 1) * (g * V)=g * ((q - 1) * V) by ring] at hdvd1
   have hdvd2 : (W+V) ∣ (q - 1) * V:=(Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd1
   have hcop2 : Nat.Coprime (W+V) V:=by
     simpa [Nat.coprime_add_self_right] using hcop
   exact hndvd (hcop2.dvd_of_dvd_mul_right hdvd2)
 have hmw_nv : m * w=n * v:=by omega
 have hQ_le_m : Q≤ m - 1:=by
   have hqm : (q - 1)+2≤ m+n:=by omega
   have h2 : ((q - 1)+2) * v≤ (m+n) * v:=Nat.mul_le_mul_right v hqm
   have h3 : m * (w+v)=(m+n) * v:=by
     calc m * (w+v)=m * w+m * v:=by ring
       _=n * v+m * v:=by rw [hmw_nv]
       _=(m+n) * v:=by ring
   have h1 : Q * (w+v) < m * (w+v):=by nlinarith only [h2,h3,hdiv,hr_pos,hv3]
   have hQm : Q < m:=lt_of_mul_lt_mul_right h1 (Nat.zero_le _);omega
 have hQ_le_K : Q≤ K:=by
   have h1 : Q * (w+v) < (q - 1) * v:=by omega
   have h2 : Q < q - 1:=by nlinarith only [h1,hwv,hv3]
   omega
 have hKQ_le_n : K - Q≤ n - 1:=by
   have hQ_le_q : Q≤ q - 1:=by omega
   have h1 : (q - 1) * w+r=(q - 1 - Q) * (w+v):=by
     have ha : (q - 1 - Q) * (w+v)+Q * (w+v)=(q - 1) * (w+v):=by
       rw [← Nat.add_mul,Nat.sub_add_cancel hQ_le_q]
     have hb : (q - 1) * (w+v)=(q - 1) * w+(q - 1) * v:=mul_add _ _ _;clear * - ha hb hdiv;omega
   have hqm : (q - 1)+2≤ m+n:=by omega
   have h3 : ((q - 1)+2) * w≤ (m+n) * w:=Nat.mul_le_mul_right w hqm
   have h4 : n * (w+v)=(m+n) * w:=by
     calc n * (w+v)=n * w+n * v:=by ring
       _=n * w+m * w:=by rw [← hmw_nv]
       _=(m+n) * w:=by ring
   have h2 : (q - 1) * w+r < n * (w+v):=by nlinarith only [h3,h4,hr_lt,hwv]
   have hq1Q : q - 1 - Q < n :=
     lt_of_mul_lt_mul_right (by linarith only [h1,h2] : (q - 1 - Q) * (w+v) < n * (w+v))
       (Nat.zero_le _)
   omega
 set kc:=K - Q
 have hQkc : Q+kc=q - 2:=by omega
 have hbal_id : kc * v+v=Q * w+r:=by
   have h1 : (kc+1+Q) * v=(q - 1) * v:=by rw [show kc+1+Q=q - 1 by omega]
   have h2 : (kc+1+Q) * v=kc * v+v+Q * v:=by ring
   have h3 : Q * (w+v)+r=Q * w+Q * v+r:=by ring
   clear * - h1 h2 h3 hdiv;omega
 have hcore:=fun (bo co w₁ v₁ : ℕ) h1 h2 h3 h4 h5 h6 h7 h8 =>
   _bX (bo:=bo) (co:=co) (w₁ := w₁) (v₁ := v₁)
     hp3 (by clear * - hq5;omega) hd_eq (by clear * - hwv hv3;omega) hv3
     hmn hdm hdn hQ_le_m hKQ_le_n hQkc h1 h2 h3 h4 h5 h6 h7 h8
 by_cases hr2 : r≤ 2
 · by_cases hr1 : r=1
   · exact hcore 0 1 1 (v - 1) (Or.inr ⟨rfl,rfl⟩) le_rfl (by clear * - hwv hv3;omega)
       (by clear * - hv3;omega) le_rfl (by clear * - hv3;omega) (by clear * - hwv hv3;omega)
       (by clear * - hbal_id hr1 hv3;omega)
   · have hw4 : 4≤ w:=by
       by_contra hw3_c
       have hw3_eq : w=3:=by clear * - hwv hv3 hw3_c;omega
       have hv3_eq : v=3:=by clear * - hwv hv3 hw3_c;omega
       have hr6 : r=((q - 1) * 3) % 6:=by simp [r,hw3_eq,hv3_eq]
       clear * - hr6 hr2 hr1 hr_pos;omega
     exact hcore 0 1 2 (v - 1) (Or.inr ⟨rfl,rfl⟩) (by omega) (by clear * - hw4;omega)
       (by clear * - hv3;omega) le_rfl (by clear * - hv3;omega) (by clear * - hw4 hv3;omega)
       (by clear * - hbal_id hr2 hr1 hr_pos hv3;omega)
 · by_cases hrv : r≤ v
   · exact hcore 1 0 1 (v+2 - r) (Or.inl ⟨rfl,rfl⟩) le_rfl (by clear * - hwv hv3;omega)
       (by clear * - hrv;omega) (by clear * - hr2 hrv;omega)
       (by clear * - hrv;omega) (by clear * - hr2 hwv hv3;omega)
       (by clear * - hbal_id hr2 hrv hv3;omega)
   · by_cases hrv1 : r=v+1
     · have hw4 : 4≤ w:=by
         by_contra hw3_c
         have hw3_eq : w=3:=by clear * - hwv hv3 hw3_c;omega
         have hv3_eq : v=3:=by clear * - hwv hv3 hw3_c;omega
         have hr6 : r=((q - 1) * 3) % 6:=by simp [r,hw3_eq,hv3_eq]
         clear * - hr6 hrv1 hv3_eq;omega
       exact hcore 1 0 2 2 (Or.inl ⟨rfl,rfl⟩) (by omega) (by clear * - hw4;omega)
         (by omega) (by clear * - hv3;omega) (by omega) (by clear * - hw4 hv3;omega)
         (by clear * - hbal_id hrv1;omega)
     · exact hcore 1 0 (r - v) 1 (Or.inl ⟨rfl,rfl⟩) (by clear * - hrv hrv1;omega)
         (by clear * - hr_lt;omega) le_rfl (by clear * - hv3;omega)
         (by clear * - hrv hrv1;omega) (by clear * - hr_lt hwv hv3;omega)
         (by clear * - hbal_id hrv hrv1;omega)

private lemma _b7 {d p q s w v m n : ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hd_eq : p+q+s=d)
   (hwv : v≤ w) (hv3 : 3≤ v) (hmn : m+n+2=p+q)
   (hdm : m * w+1=d) (hdn : n * v+1=d) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘMultiset.replicate m w ∧
     fullCycleType z=1::ₘMultiset.replicate n v ∧
     x * y * z=1∧Transitive x y z:=by
 set g:=Nat.gcd w v;set W:=w / g;set V:=v / g
 have hg_pos : 0 < g:=Nat.pos_of_ne_zero (by
   intro h;have:=(Nat.gcd_eq_zero_iff.mp h).2;omega)
 have hWg : g * W=w:=Nat.mul_div_cancel' (Nat.gcd_dvd_left w v);have hVg : g * V=v:=Nat.mul_div_cancel' (Nat.gcd_dvd_right w v);have hcop : Nat.Coprime W V:=Nat.coprime_div_gcd_div_gcd hg_pos
 have hV_pos : 1≤ V:=by nlinarith only [hg_pos,hVg,hv3]
 have hW_ge_V : V≤ W:=by nlinarith only [hg_pos,hWg,hVg,hwv]
 have hmW_eq : m * W=n * V:=by
   have : g * (m * W)=g * (n * V):=by
     calc g * (m * W)=m * (g * W):=by ring
       _=m * w:=by rw [hWg]
       _=n * v:=by omega
       _=n * (g * V):=by rw [hVg]
       _=g * (n * V):=by ring
   exact Nat.eq_of_mul_eq_mul_left hg_pos this
 have hV_dvd_m : V ∣ m:=hcop.symm.dvd_of_dvd_mul_right ⟨n,by rw [hmW_eq,mul_comm]⟩
 rcases hV_dvd_m with ⟨t,ht_m⟩
 have ht_n : n=W * t:=by
   have : V * n=V * (W * t):=by
     calc V * n=n * V:=mul_comm V n
       _=m * W:=hmW_eq.symm
       _=(V * t) * W:=by rw [ht_m]
       _=V * (W * t):=by ring
   exact Nat.eq_of_mul_eq_mul_left (by omega) this
 by_cases hdvd : (W+V) ∣ (q - 1)
 · exact _bE hp3 hq5 hd_eq hwv hv3 hmn hdm rfl rfl rfl
     hWg hVg hV_pos hW_ge_V ht_m ht_n hdvd
 · exact _bA hp3 hq5 hd_eq hwv hv3 hmn hdm hdn
     hg_pos hWg hVg hcop hdvd

private lemma _ce :
   _bu 7 3 3 1 (1::ₘMultiset.replicate 2 3) (1::ₘMultiset.replicate 2 3):=by
 rcases _bh (v:=3) (by omega) with ⟨h2,h1⟩
 have hgl:=_ap h2 h1 le_rfl le_rfl (by omega) (by omega)
 have hrep : ({3} : Multiset ℕ)+{3}=Multiset.replicate 2 3:=rfl;simpa only [hrep] using hgl

private lemma _bQ {d q s : ℕ} {B C : Multiset ℕ}
   (hq5 : 5≤ q) (hs3 : 3≤ s) (hd_eq : 3+q+s=d)
   (hB_pos : ∀ x ∈ B,1≤ x) (hC_pos : ∀ y ∈ C,1≤ y)
   (hB_le3 : ∀ x ∈ B,x≤ 3) (hC_le3 : ∀ y ∈ C,y≤ 3)
   (hB3 : 3 ∈ B) (hC3 : 3 ∈ C) (hB1 : 1 ∈ B) (hC1 : 1 ∈ C)
   (hB5 : 5≤ B.card) (hC5 : 5≤ C.card)
   (hBC_card : B.card+C.card=3+q)
   (hB_sum : B.sum=d) (hC_sum : C.sum=d) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=3::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have h2_left : ∀ (B' C' : Multiset ℕ),
     (∀ x ∈ B',1≤ x)→ (∀ y ∈ C',1≤ y) →
     3 ∈ B'→ 3 ∈ C'→ 1 ∈ B'→ 1 ∈ C'→ 2 ∈ B' →
     B'.card+C'.card=3+q→ B'.sum=d→ C'.sum=d →
     ∃ x y z : Perm (Fin d),
       fullCycleType x=3::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=B'∧fullCycleType z=C' ∧
       x * y * z=1∧Transitive x y z:=by
   intro B' C' hBp hCp hB3' hC3' hB1' hC1' hB2' hcard' hBs' hCs'
   have h1_in_e3 : 1 ∈ B'.erase 3:=(mem_erase_of_ne (by omega)).mpr hB1'
   have h2_in_e31 : 2 ∈ (B'.erase 3).erase 1 :=
     (mem_erase_of_ne (by omega)).mpr ((mem_erase_of_ne (by omega)).mpr hB2')
   set bp:=((B'.erase 3).erase 1).erase 2
   have hB'_eq : B'=3::ₘ1::ₘ2::ₘbp:=by
     rw [cons_erase h2_in_e31,cons_erase h1_in_e3,cons_erase hB3']
   have h1c_in_e3 : 1 ∈ C'.erase 3:=(mem_erase_of_ne (by omega)).mpr hC1'
   set cp:=(C'.erase 3).erase 1
   have hC'_eq : C'=3::ₘ1::ₘcp:=by
     rw [cons_erase h1c_in_e3,cons_erase hC3']
   have hbp_pos : ∀ x ∈ bp,0 < x:=fun x hx => by
     have : x ∈ B':=by rw [hB'_eq];exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
     have:=hBp x this;omega
   have hcp_pos : ∀ y ∈ cp,0 < y:=fun y hy => by
     have : y ∈ C':=by rw [hC'_eq];exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy)
     have:=hCp y this;omega
   have hbp_card : bp.card+3=B'.card:=by rw [hB'_eq];simp
   have hcp_card : cp.card+2=C'.card:=by rw [hC'_eq];simp
   have hbp_sum : bp.sum+6=d:=by rw [← hBs',hB'_eq];simp;omega
   have hcp_sum : cp.sum+4=d:=by rw [← hCs',hC'_eq];simp;omega
   have hT1 : _f (q+s) (2::ₘ1::ₘbp) (1::ₘcp) 2 1:=by
     apply _q (q+s)
       (by simp only [card_cons];omega) (by omega) le_rfl (by omega)
     · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx'
       · omega
       · exact hbp_pos x hx'
     · exact hcp_pos
     · simp only [Multiset.sum_cons];omega
     · omega
     · simp only [card_cons];omega
     · exact Or.inl (Multiset.mem_cons_self _ _)
   have hT2 : _f 3 (1::ₘ{2}) (2::ₘ{1}) 1 2:=by
     apply _q 3 (by simp) le_rfl (by omega) (by omega)
     · intro x hx;simp at hx;omega
     · intro y hy;simp at hy;omega
     · simp
     · simp
     · simp
     · exact Or.inr (Multiset.mem_singleton_self _)
   rcases _a3 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   refine _ac (by omega : q+s+3=d) ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · have hf1 : (1::ₘbp).card+cp.card+1=q:=by simp only [card_cons];omega
     have hf2 : ({2} : Multiset ℕ).card+({1} : Multiset ℕ).card+1=3:=by simp
     rw [hfx,hf1,hf2,show q+s - q=s by omega,show 3 - 3=0 by omega,
       replicate_zero,add_cons,add_zero]
   · rw [hfy,hB'_eq];simp only [← singleton_add];abel
   · rw [hfz,hC'_eq];simp only [← singleton_add];abel
 by_cases h2B : 2 ∈ B
 · exact h2_left B C hB_pos hC_pos hB3 hC3 hB1 hC1 h2B hBC_card hB_sum hC_sum
 · by_cases h2C : 2 ∈ C
   · exact _ak
       (h2_left C B hC_pos hB_pos hC3 hB3 hC1 hB1 h2C (by omega) hC_sum hB_sum)
   · have hBcs:=_al (fun x hx => by have:=hB_pos x hx;omega) hB_le3
     have hCcs:=_al (fun y hy => by have:=hC_pos y hy;omega) hC_le3
     have hB2_0 : B.count 2=0:=count_eq_zero.mpr h2B;have hC2_0 : C.count 2=0:=count_eq_zero.mpr h2C;set a:=B.count 3;set b:=B.count 1;set c:=C.count 3;set e:=C.count 1
     have hB_eq : B=Multiset.replicate a 3+Multiset.replicate b 1:=by
       have h:=_aG (fun x hx => by have:=hB_pos x hx;omega) hB_le3
       rw [hB2_0,replicate_zero,add_zero] at h;rw [h,add_comm]
     have hC_eq : C=Multiset.replicate c 3+Multiset.replicate e 1:=by
       have h:=_aG (fun y hy => by have:=hC_pos y hy;omega) hC_le3
       rw [hC2_0,replicate_zero,add_zero] at h;rw [h,add_comm]
     have hb1 : 1≤ b:=count_pos.mpr hB1;have he1 : 1≤ e:=count_pos.mpr hC1
     have ha_card : a+b=B.card:=by clear * - hBcs hB2_0;omega
     have hc_card : c+e=C.card:=by clear * - hCcs hC2_0;omega
     have ha_sum : 3 * a+b=d:=by clear * - hBcs hB2_0 hB_sum;omega
     have hc_sum : 3 * c+e=d:=by clear * - hCcs hC2_0 hC_sum;omega
     have ha4 : 4≤ a:=by clear * - hq5 hs3 hd_eq hBC_card hB5 hC5 ha_card hc_card ha_sum hc_sum hb1 he1;omega
     have hc4 : 4≤ c:=by clear * - hq5 hs3 hd_eq hBC_card hB5 hC5 ha_card hc_card ha_sum hc_sum hb1 he1;omega
     have hTq_card : (c - 3)+e+(a - 2)+(b - 1)=q - 3:=by
       clear * - hq5 hs3 hd_eq hBC_card ha_card hc_card ha4 hc4 hb1 he1;omega
     have hTq_sum1 : 2+(c - 3) * 3+e=d - 7:=by
       clear * - hq5 hs3 hd_eq hc_sum hc4;omega
     have hTq_sum2 : (a - 2) * 3+(b - 1)=d - 7:=by
       clear * - hq5 hs3 hd_eq ha_sum ha4 hb1;omega
     have hTq_le : q - 3≤ d - 7:=by clear * - hq5 hs3 hd_eq;omega
     have hTq : _D (d - 7)
         (2::ₘ(Multiset.replicate (c - 3) 3+Multiset.replicate e 1))
         (Multiset.replicate (a - 2) 3+Multiset.replicate (b - 1) 1):=by
       apply _P
         ((2::ₘ(Multiset.replicate (c - 3) 3+Multiset.replicate e 1)).card +
           (Multiset.replicate (a - 2) 3+Multiset.replicate (b - 1) 1).card)
         rfl cons_ne_zero
         (by intro h0;have:=congrArg Multiset.card h0;simp only [card_add,card_replicate,card_zero] at this;clear * - this ha4;omega)
       · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx1
         · exact Nat.zero_lt_two
         · rcases mem_add.mp hx1 with h3 | h1
           · rw [mem_replicate] at h3;clear * - h3;omega
           · rw [mem_replicate] at h1;clear * - h1;omega
       · intro y hy;rcases mem_add.mp hy with h3 | h1
         · rw [mem_replicate] at h3;clear * - h3;omega
         · rw [mem_replicate] at h1;clear * - h1;omega
       · simp only [Multiset.sum_cons,sum_add,sum_replicate,smul_eq_mul,mul_one];clear * - hTq_sum1;omega
       · simp only [sum_add,sum_replicate,smul_eq_mul,mul_one];clear * - hTq_sum2;omega
       · have h1m : 1 ∈ (2::ₘ(Multiset.replicate (c - 3) 3+Multiset.replicate e 1)) +
             (Multiset.replicate (a - 2) 3+Multiset.replicate (b - 1) 1) :=
           mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
             (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - he1;omega,rfl⟩)))))
         rw [_T h1m,one_mul];simp only [card_cons,card_add,card_replicate];clear * - hTq_card hTq_le;omega
     have hgl:=_ax (k₂ := q - 3)
       (by simp only [card_add,card_replicate];clear * - hTq_card;omega) _ce hTq
     have hdim : 7+(d - 7)=d:=by clear * - hq5 hs3 hd_eq;omega
     have hq_eq : 3+(q - 3)=q:=by clear * - hq5;omega
     have hs_eq : 1+(d - 7 - (q - 3))=s:=by clear * - hq5 hs3 hd_eq;omega
     have hb_gl : 1::ₘ(Multiset.replicate 2 3 +
         (Multiset.replicate (a - 2) 3+Multiset.replicate (b - 1) 1))=B:=by
       rw [hB_eq,← add_assoc,← replicate_add,show 2+(a - 2)=a by clear * - ha4;omega,
         ← add_cons,← replicate_succ,show b - 1+1=b by clear * - hb1;omega]
     have hc_gl : (2+1)::ₘ(Multiset.replicate 2 3 +
         (Multiset.replicate (c - 3) 3+Multiset.replicate e 1))=C:=by
       rw [show (2+1)=3 from rfl,hC_eq,← add_assoc,← replicate_add,
         show 2+(c - 3)=c - 1 by clear * - hc4;omega,
         ← cons_add,← replicate_succ,show c - 1+1=c by clear * - hc4;omega]
     rw [hdim,hq_eq,hs_eq,hb_gl,hc_gl] at hgl;exact hgl.toRealizable

private lemma _ay {n1 n2 n3 k : ℕ} (hk : k≤ n1+n2+n3) :
   _i n1 n2 n3 k≤ _l n1 n2 n3 k:=by
 simp only [_i,_l]
 rcases le_total k n1 with h1 | h1 <;> rcases le_total k (n1+n2) with h2 | h2 <;>
   rcases le_total k n3 with h3 | h3 <;> rcases le_total k (n2+n3) with h4 | h4
 all_goals
   try rw [Nat.min_eq_left h1]
   try rw [Nat.min_eq_right h1]
   try rw [Nat.min_eq_left h2]
   try rw [Nat.min_eq_right h2]
   try rw [Nat.min_eq_left h3]
   try rw [Nat.min_eq_right h3]
   try rw [Nat.min_eq_left h4]
   try rw [Nat.min_eq_right h4]
   omega

private lemma _a5 {n1 n2 n3 k : ℕ}
   (hn2 : 1≤ n2) (hk1 : 1≤ k) (hk_lt : k < n1+n2+n3) (hnot_all2 : ¬ (n1=0∧n3=0)) :
   _i n1 n2 n3 k < _l n1 n2 n3 k:=by
 simp only [_i,_l]
 rcases le_total k n1 with h1 | h1 <;> rcases le_total k (n1+n2) with h2 | h2 <;>
   rcases le_total k n3 with h3 | h3 <;> rcases le_total k (n2+n3) with h4 | h4
 all_goals
   try rw [Nat.min_eq_left h1]
   try rw [Nat.min_eq_right h1]
   try rw [Nat.min_eq_left h2]
   try rw [Nat.min_eq_right h2]
   try rw [Nat.min_eq_left h3]
   try rw [Nat.min_eq_right h3]
   try rw [Nat.min_eq_left h4]
   try rw [Nat.min_eq_right h4]
   omega

private lemma _K (n1 n3 k : ℕ) :
   _i n1 0 n3 k % 2=_l n1 0 n3 k % 2 ∧
   _i n1 0 n3 k % 2=k % 2:=by
 simp only [_i,_l,add_zero,zero_add];rcases le_total k n1 with h1 | h1 <;> rcases le_total k n3 with h2 | h2
 · rw [Nat.min_eq_left h1,Nat.min_eq_left h2];omega
 · rw [Nat.min_eq_left h1,Nat.min_eq_right h2];omega
 · rw [Nat.min_eq_right h1,Nat.min_eq_left h2];omega
 · rw [Nat.min_eq_right h1,Nat.min_eq_right h2];omega

private lemma _af {n1 n2 n3 k : ℕ} (hk : k < n1+n2+n3) :
   _i n1 n2 n3 (k+1)≤ _l n1 n2 n3 k+(if n1+n2=0 then 3 else 2):=by
 simp only [_i,_l]
 split_ifs with h0
 · have h1 : n1=0:=by omega
   have h2 : n2=0:=by omega
   subst h1;subst h2;simp only [add_zero,zero_add,Nat.min_zero,Nat.sub_zero]
   rw [Nat.min_eq_left (by omega : k≤ n3)];omega
 · rcases le_total (k+1) n1 with h1 | h1 <;> rcases le_total (k+1) (n1+n2) with h2 | h2 <;>
     rcases le_total k n3 with h3 | h3 <;> rcases le_total k (n2+n3) with h4 | h4
   all_goals
     try rw [Nat.min_eq_left h1]
     try rw [Nat.min_eq_right h1]
     try rw [Nat.min_eq_left h2]
     try rw [Nat.min_eq_right h2]
     try rw [Nat.min_eq_left h3]
     try rw [Nat.min_eq_right h3]
     try rw [Nat.min_eq_left h4]
     try rw [Nat.min_eq_right h4]
     omega

private lemma _bw {M N s a' b c' e : ℕ}
   (hM1 : 1≤ M) (hN1 : 1≤ N) (hs3 : 3≤ s) (ha'1 : 1≤ a') (hc'1 : 1≤ c')
   (hb1 : 1≤ b) (he1 : 1≤ e)
   (htot' : a'+b+c'+e=2 * M+2 * N)
   (ha'_id : 2 * a'=c'+e+s - 3)
   (hc'_id : 2 * c'=a'+b+s - 3) :
   let lo:=2 * M - (c'+e);let hi:=min (a'+b - 1) (2 * M - 1)
   lo≤ hi ∧
   (2 * M≤ hi+2+2 * min hi a' ∧
     (2 * M - hi)+2 * ((2 * M - hi) - e)≤ 2 * M+s - 1 ∧
     (2 * M - hi)+2 * ((2 * M - hi) - e)≤ hi+2+2 * min hi a') ∧
   (lo+2+2 * (lo - b)≤ 2 * M+s - 1 ∧
     2 * M≤ (2 * M - lo)+2 * min (2 * M - lo) c' ∧
     lo+2+2 * (lo - b)≤ (2 * M - lo)+2 * min (2 * M - lo) c'):=by
 refine ⟨?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
 · rcases le_total (a'+b - 1) (2 * M - 1) with h1 | h1
   · rw [Nat.min_eq_left h1];clear * - hM1 hN1 ha'1 hb1 htot' h1;omega
   · rw [Nat.min_eq_right h1];clear * - hM1 hc'1 he1 h1;omega
 · rcases le_total (a'+b - 1) (2 * M - 1) with h1 | h1
   · rw [Nat.min_eq_left h1,Nat.min_eq_right (show a'≤ a'+b - 1 by clear * - hb1;omega)]
     clear * - hM1 hN1 hs3 htot' ha'_id hb1 h1;omega
   · rw [Nat.min_eq_right h1];clear * - hM1;omega
 · rcases le_total (a'+b - 1) (2 * M - 1) with h1 | h1
   · rw [Nat.min_eq_left h1];clear * - hM1 hN1 hs3 htot' hc'_id hb1 he1 h1;omega
   · rw [Nat.min_eq_right h1];clear * - hM1 hs3 he1;omega
 · rcases le_total (a'+b - 1) (2 * M - 1) with h1 | h1
   · rw [Nat.min_eq_left h1,Nat.min_eq_right (show a'≤ a'+b - 1 by clear * - hb1;omega)]
     clear * - hM1 hN1 hs3 htot' ha'_id hc'_id hb1 he1 h1;omega
   · rw [Nat.min_eq_right h1];clear * - hM1 he1;omega
 · clear * - hM1 hN1 hs3 htot' ha'_id hb1 he1;omega
 · by_cases h1 : c'+e≤ 2 * M
   · rw [show 2 * M - (2 * M - (c'+e))=c'+e by clear * - h1;omega,
       Nat.min_eq_right (show c'≤ c'+e by omega)]
     clear * - hM1 hN1 hs3 htot' hc'_id h1;omega
   · rw [show 2 * M - (c'+e)=0 by clear * - h1;omega,Nat.sub_zero];omega
 · by_cases h1 : c'+e≤ 2 * M
   · rw [show 2 * M - (2 * M - (c'+e))=c'+e by clear * - h1;omega,
       Nat.min_eq_right (show c'≤ c'+e by omega)]
     clear * - hM1 hN1 hs3 htot' ha'_id hc'_id hb1 he1 h1;omega
   · rw [show 2 * M - (c'+e)=0 by clear * - h1;omega,Nat.sub_zero];clear * - hM1;omega

private lemma _bM {M N s a' b c' e X : ℕ}
   (hM1 : 1≤ M) (hN1 : 1≤ N) (hs3 : 3≤ s) (hb1 : 1≤ b) (he1 : 1≤ e)
   (htot' : a'+b+c'+e=2 * M+2 * N)
   (ha'_id : 2 * a'=c'+e+s - 3)
   (hc'_id : 2 * c'=a'+b+s - 3)
   (hX_le_ab : X≤ a'+b - 1) (hX_lt_2M : X+1≤ 2 * M - 1) (hY_le_ce : 2 * M - X≤ c'+e) :
   let P₁ : ℕ → Prop:=fun t => 2 * M≤ t+2+2 * min t a';let P₂ : ℕ → Prop:=fun t => (2 * M - t)+2 * ((2 * M - t) - e)≤ 2 * M+s - 1;let P₃ : ℕ → Prop:=fun t => (2 * M - t)+2 * ((2 * M - t) - e)≤ t+2+2 * min t a';let Q₁ : ℕ → Prop:=fun t => t+2+2 * (t - b)≤ 2 * M+s - 1;let Q₂ : ℕ → Prop:=fun t => 2 * M≤ (2 * M - t)+2 * min (2 * M - t) c';let Q₃ : ℕ → Prop:=fun t => t+2+2 * (t - b)≤ (2 * M - t)+2 * min (2 * M - t) c'
   (¬ P₁ X→ Q₁ (X+1)∧Q₂ (X+1)∧Q₃ (X+1)) ∧
   (¬ P₂ X→ Q₁ (X+1)∧Q₂ (X+1)∧Q₃ (X+1)) ∧
   (¬ P₃ X→ Q₁ (X+1)∧Q₂ (X+1)∧Q₃ (X+1)):=by
 intro P₁ P₂ P₃ Q₁ Q₂ Q₃
 have hIb : X+1+2+2 * (X+1 - b)≤ X+2+2 * min X a'+1:=by
   rcases le_total X a' with hXa | haX
   · rw [Nat.min_eq_left hXa];clear * - hXa hb1;omega
   · rw [Nat.min_eq_right haX];clear * - haX hX_le_ab hb1;omega
 have hIc : (2 * M - X)+2 * ((2 * M - X) - e) ≤
     (2 * M - (X+1))+2 * min (2 * M - (X+1)) c'+1:=by
   rcases le_total (2 * M - (X+1)) c' with hYc | hcY
   · rw [Nat.min_eq_left hYc];clear * - hYc hX_lt_2M he1;omega
   · rw [Nat.min_eq_right hcY];clear * - hcY hY_le_ce hX_lt_2M he1;omega
 have h12 : ¬ (¬ P₁ X ∧ ¬ Q₂ (X+1)):=by
   rintro ⟨h1,h2⟩;simp only [P₁,Q₂] at h1 h2
   rcases le_total X a' with hXa | haX <;>
     rcases le_total (2 * M - (X+1)) c' with hYc | hcY
   · rw [Nat.min_eq_left hXa] at h1;rw [Nat.min_eq_left hYc] at h2;clear * - h1 h2 hX_lt_2M hM1;omega
   · rw [Nat.min_eq_left hXa] at h1;rw [Nat.min_eq_right hcY] at h2;clear * - h2 hXa hX_lt_2M hs3 hb1 hc'_id;omega
   · rw [Nat.min_eq_right haX] at h1;rw [Nat.min_eq_left hYc] at h2;clear * - h1 hYc hX_lt_2M hs3 he1 ha'_id;omega
   · rw [Nat.min_eq_right haX] at h1;rw [Nat.min_eq_right hcY] at h2;clear * - h1 h2 hX_lt_2M hM1 hN1 hs3 htot' ha'_id hc'_id;omega
 have h21 : ¬ (¬ P₂ X ∧ ¬ Q₁ (X+1)):=by
   rintro ⟨h1,h2⟩;simp only [P₂,Q₁] at h1 h2
   clear * - h1 h2 hX_lt_2M hM1 hN1 hs3 htot' ha'_id hc'_id;omega
 have h33 : ¬ (¬ P₃ X ∧ ¬ Q₃ (X+1)):=by
   rintro ⟨h1,h2⟩;simp only [P₃,Q₃] at h1 h2
   have hpar : ((2 * M - X)+2 * ((2 * M - X) - e)) % 2=(X+2+2 * min X a') % 2:=by
     clear * - hX_lt_2M;omega
   clear * - h1 h2 hIb hIc hpar;omega
 refine ⟨fun h => ⟨by_contra fun hq => by simp only [P₁,Q₁] at h hq;clear * - h hq hIb hs3;omega,
     by_contra fun hq => h12 ⟨h,hq⟩,
     by_contra fun hq => by
       by_cases hQ2 : Q₂ (X+1)
       · simp only [P₁,Q₂,Q₃] at h hq hQ2;clear * - h hq hQ2 hIb;omega
       · exact h12 ⟨h,hQ2⟩⟩,
   fun h => ⟨by_contra fun hq => h21 ⟨h,hq⟩,
     by_contra fun hq => by simp only [P₂,Q₂] at h hq;clear * - h hq hIc hs3;omega,
     by_contra fun hq => by
       by_cases hQ1 : Q₁ (X+1)
       · by_cases hQ2 : Q₂ (X+1)
         · simp only [P₂,Q₁,Q₂,Q₃] at h hq hQ1 hQ2;clear * - h hq hQ1 hQ2 hIc;omega
         · simp only [P₂,Q₂] at h hQ2;clear * - h hQ2 hIc hs3;omega
       · exact h21 ⟨h,hQ1⟩⟩,
   fun h => ⟨by_contra fun hq => by
       by_cases hP2 : P₂ X
       · simp only [P₂,P₃,Q₁] at h hq hP2;clear * - h hq hP2 hIb;omega
       · exact h21 ⟨hP2,hq⟩,
     by_contra fun hq => by
       by_cases hP1 : P₁ X
       · simp only [P₁,P₃,Q₂] at h hq hP1;clear * - h hq hP1 hIc;omega
       · exact h12 ⟨hP1,hq⟩,
     by_contra fun hq => h33 ⟨h,hq⟩⟩⟩

private lemma _bL {M N s a' b c' e : ℕ}
   (hM1 : 1≤ M) (hN1 : 1≤ N) (hs3 : 3≤ s) (ha'1 : 1≤ a') (hc'1 : 1≤ c')
   (hb1 : 1≤ b) (he1 : 1≤ e)
   (htot' : a'+b+c'+e=2 * M+2 * N)
   (ha'_id : 2 * a'=c'+e+s - 3)
   (hc'_id : 2 * c'=a'+b+s - 3) :
   ∃ X dp : ℕ,X≤ a'+b - 1∧X≤ 2 * M - 1∧2 * M - X≤ c'+e ∧
     dp % 2=X % 2∧2 * M≤ dp∧dp≤ 2 * M+s - 1 ∧
     X+2+2 * (X - b)≤ dp∧dp≤ X+2+2 * min X a' ∧
     (2 * M - X)+2 * ((2 * M - X) - e)≤ dp ∧
     dp≤ (2 * M - X)+2 * min (2 * M - X) c':=by
 rcases _bw hM1 hN1 hs3 ha'1 hc'1 hb1 he1 htot' ha'_id hc'_id with
   ⟨hlohi,hPhi,hQlo⟩
 let P₁ : ℕ → Prop:=fun X => 2 * M≤ X+2+2 * min X a';let P₂ : ℕ → Prop:=fun X => (2 * M - X)+2 * ((2 * M - X) - e)≤ 2 * M+s - 1;let P₃ : ℕ → Prop:=fun X => (2 * M - X)+2 * ((2 * M - X) - e)≤ X+2+2 * min X a';let Q₁ : ℕ → Prop:=fun X => X+2+2 * (X - b)≤ 2 * M+s - 1;let Q₂ : ℕ → Prop:=fun X => 2 * M≤ (2 * M - X)+2 * min (2 * M - X) c';let Q₃ : ℕ → Prop:=fun X => X+2+2 * (X - b)≤ (2 * M - X)+2 * min (2 * M - X) c'
 rcases _bf hlohi P₁ P₂ P₃ Q₁ Q₂ Q₃ hPhi hQlo (fun X hXlo hXhi =>
     _bM hM1 hN1 hs3 hb1 he1 htot' ha'_id hc'_id
       (le_trans (le_of_lt hXhi) (Nat.min_le_left _ _))
       (by have:=lt_of_lt_of_le hXhi (Nat.min_le_right _ _);clear * - this;omega)
       (by clear * - hXlo;omega)) with
   ⟨X,hXlo,hXhi,hP1,hP2,hP3,hQ1,hQ2,hQ3⟩
 simp only [P₁,P₂,P₃,Q₁,Q₂,Q₃] at hP1 hP2 hP3 hQ1 hQ2 hQ3;have hX_le_ab : X≤ a'+b - 1:=le_trans hXhi (Nat.min_le_left _ _);have hX_le_2M : X≤ 2 * M - 1:=le_trans hXhi (Nat.min_le_right _ _)
 have hY_le_ce : 2 * M - X≤ c'+e:=by clear * - hXlo;omega
 let dp:=max (2 * M+X % 2) (max (X+2+2 * (X - b)) ((2 * M - X)+2 * ((2 * M - X) - e)))
 have hdp_par : dp % 2=X % 2:=by
   simp only [dp];rcases le_total (X+2+2 * (X - b)) ((2 * M - X)+2 * ((2 * M - X) - e)) with h1 | h1
   · rw [Nat.max_eq_right h1];rcases le_total (2 * M+X % 2) ((2 * M - X)+2 * ((2 * M - X) - e)) with h2 | h2
     · rw [Nat.max_eq_right h2];clear * - hX_le_2M;omega
     · rw [Nat.max_eq_left h2];clear * -;omega
   · rw [Nat.max_eq_left h1];rcases le_total (2 * M+X % 2) (X+2+2 * (X - b)) with h2 | h2
     · rw [Nat.max_eq_right h2];clear * -;omega
     · rw [Nat.max_eq_left h2];clear * -;omega
 refine ⟨X,dp,hX_le_ab,hX_le_2M,hY_le_ce,hdp_par,
   le_trans (by clear * -;omega) (le_max_left _ _),
   max_le (by clear * - hs3;omega) (max_le hQ1 hP2),
   le_trans (le_max_left _ _) (le_max_right _ _),
   max_le (by clear * - hP1 hX_le_2M;omega) (max_le (by clear * - hX_le_ab hb1;omega) hP3),
   le_trans (le_max_right _ _) (le_max_right _ _),
   max_le (by clear * - hQ2 hX_le_2M;omega) (max_le hQ3 (by clear * - hY_le_ce he1;omega))⟩

private lemma _bB {d p q s a b c e : ℕ}
   (hp5 : 5≤ p) (hpq : p≤ q) (hs3 : 3≤ s) (hd_eq : p+q+s=d)
   (hp_odd : Odd p) (hq_odd : Odd q)
   (ha4 : 4≤ a) (hc4 : 4≤ c) (hb1 : 1≤ b) (he1 : 1≤ e)
   (hcard : a+b+c+e=p+q) (hBs : 3 * a+b=d) (hCs : 3 * c+e=d) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Multiset.replicate a 3+Multiset.replicate b 1 ∧
     fullCycleType z=Multiset.replicate c 3+Multiset.replicate e 1 ∧
     x * y * z=1∧Transitive x y z:=by
 obtain ⟨M,hp_eq⟩ : ∃ M,p=2 * M+3:=by rcases hp_odd with ⟨t,rfl⟩;exact ⟨t - 1,by omega⟩
 obtain ⟨N,hq_eq⟩ : ∃ N,q=2 * N+3:=by rcases hq_odd with ⟨t,rfl⟩;exact ⟨t - 1,by omega⟩
 have hM1 : 1≤ M:=by clear * - hp5 hp_eq;omega
 have hN1 : 1≤ N:=by clear * - hp5 hpq hq_eq;omega
 obtain ⟨a',ha'⟩ : ∃ a',a'=a - 3:=⟨_,rfl⟩;obtain ⟨c',hc'⟩ : ∃ c',c'=c - 3:=⟨_,rfl⟩
 have htot' : a'+b+c'+e=2 * M+2 * N:=by
   clear * - ha' hc' ha4 hc4 hcard hp_eq hq_eq;omega
 rcases _bL hM1 hN1 hs3 (by clear * - ha' ha4;omega) (by clear * - hc' hc4;omega) hb1 he1 htot'
     (by clear * - ha' hc' ha4 hc4 hcard hBs hd_eq hp_eq hq_eq;omega)
     (by clear * - ha' hc' ha4 hc4 hcard hCs hd_eq hp_eq hq_eq;omega) with
   ⟨X,dp,hX_le_ab,hX_le_2M,hY_le_ce,hdp_par,hdp_ge_2M,hdp_le_hi,
     hdp_b_lo,hdp_b_hi,hdp_c_lo,hdp_c_hi⟩
 obtain ⟨Y,hY_eq⟩ : ∃ Y,Y=2 * M - X:=⟨_,rfl⟩
 have hXY : X+Y=2 * M:=by clear * - hY_eq hX_le_2M hM1;omega
 have hY1 : 1≤ Y:=by clear * - hY_eq hX_le_2M hM1;omega
 have hdp_b_hi_a' : dp≤ X+2+2 * a':=le_trans hdp_b_hi (by have:=Nat.min_le_right X a';omega)
 have hdp_b_hi_X : dp≤ X+2+2 * X:=le_trans hdp_b_hi (by have:=Nat.min_le_left X a';omega)
 have hdp_c_hi_c' : dp≤ Y+2 * c':=by rw [← hY_eq] at hdp_c_hi;exact le_trans hdp_c_hi (by have:=Nat.min_le_right Y c';omega)
 have hdp_c_hi_Y : dp≤ Y+2 * Y:=by rw [← hY_eq] at hdp_c_hi;exact le_trans hdp_c_hi (by have:=Nat.min_le_left Y c';omega)
 have hdp_c_lo' : Y+2 * (Y - e)≤ dp:=by rwa [← hY_eq] at hdp_c_lo
 obtain ⟨a_p,ha_p⟩ : ∃ a_p,a_p=(dp - X - 2) / 2:=⟨_,rfl⟩;obtain ⟨b_p,hb_p⟩ : ∃ b_p,b_p=X - a_p:=⟨_,rfl⟩;obtain ⟨c_p,hc_p⟩ : ∃ c_p,c_p=(dp - Y) / 2:=⟨_,rfl⟩;obtain ⟨e_p,he_p⟩ : ∃ e_p,e_p=Y - c_p:=⟨_,rfl⟩
 have hap_le : a_p≤ a':=by clear * - ha_p hdp_b_hi_a';omega
 have hbp_le : b_p≤ b:=by clear * - ha_p hb_p hdp_b_lo;omega
 have hcp_le : c_p≤ c':=by clear * - hc_p hdp_c_hi_c';omega
 have hep_le : e_p≤ e:=by clear * - hc_p he_p hdp_c_lo';omega
 have hap_bp : a_p+b_p=X:=by clear * - ha_p hb_p hdp_b_hi_X;omega
 have hcp_ep : c_p+e_p=Y:=by clear * - hc_p he_p hdp_c_hi_Y;omega
 have hTp_b_sum : 2+3 * a_p+b_p=dp:=by clear * - ha_p hb_p hdp_b_lo hdp_b_hi_X hdp_par;omega
 have hTp_c_sum : 3 * c_p+e_p=dp:=by clear * - hc_p he_p hdp_c_lo' hdp_c_hi_Y hdp_par hXY;omega
 obtain ⟨dq,hdq_eq⟩ : ∃ dq,dq=d - 7 - dp:=⟨_,rfl⟩
 have hdq_ge_2N : 2 * N≤ dq:=by clear * - hdq_eq hd_eq hp_eq hq_eq hdp_le_hi hs3;omega
 have hTq_c_sum : 2+3 * (c' - c_p)+(e - e_p)=dq:=by
   clear * - hdq_eq hc' hc4 hCs hTp_c_sum hcp_le hep_le hdp_le_hi hd_eq hp_eq hq_eq hs3;omega
 have hTq_b_sum : 3 * (a' - a_p)+(b - b_p)=dq:=by
   clear * - hdq_eq ha' ha4 hBs hTp_b_sum hap_le hbp_le hdp_le_hi hd_eq hp_eq hq_eq hs3;omega
 have hTq_card : (c' - c_p)+(e - e_p)+((a' - a_p)+(b - b_p))=2 * N:=by
   clear * - htot' hap_le hbp_le hcp_le hep_le hap_bp hcp_ep hXY;omega
 have hTq_b_pos : 1≤ (a' - a_p)+(b - b_p):=by
   clear * - hX_le_ab hap_le hbp_le hap_bp hb1;omega
 have hTq : _D dq
     (2::ₘ(Multiset.replicate (c' - c_p) 3+Multiset.replicate (e - e_p) 1))
     (Multiset.replicate (a' - a_p) 3+Multiset.replicate (b - b_p) 1):=by
   apply _P
     ((2::ₘ(Multiset.replicate (c' - c_p) 3+Multiset.replicate (e - e_p) 1)).card +
       (Multiset.replicate (a' - a_p) 3+Multiset.replicate (b - b_p) 1).card)
     rfl cons_ne_zero
     (by intro h0;have:=congrArg Multiset.card h0;simp only [card_add,card_replicate,card_zero] at this;clear * - this hTq_b_pos;omega)
   · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx1
     · exact Nat.zero_lt_two
     · rcases mem_add.mp hx1 with h3 | h1
       · rw [mem_replicate] at h3;clear * - h3;omega
       · rw [mem_replicate] at h1;clear * - h1;omega
   · intro y hy;rcases mem_add.mp hy with h3 | h1
     · rw [mem_replicate] at h3;clear * - h3;omega
     · rw [mem_replicate] at h1;clear * - h1;omega
   · simp only [Multiset.sum_cons,sum_add,sum_replicate,smul_eq_mul,mul_one];clear * - hTq_c_sum;omega
   · simp only [sum_add,sum_replicate,smul_eq_mul,mul_one];clear * - hTq_b_sum;omega
   · have h2m : 2 ∈ (2::ₘ(Multiset.replicate (c' - c_p) 3+Multiset.replicate (e - e_p) 1)) +
         (Multiset.replicate (a' - a_p) 3+Multiset.replicate (b - b_p) 1) :=
       mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
     have hgcd1 : ((2::ₘ(Multiset.replicate (c' - c_p) 3+Multiset.replicate (e - e_p) 1)) +
         (Multiset.replicate (a' - a_p) 3+Multiset.replicate (b - b_p) 1)).gcd=1:=by
       by_cases haq : 1≤ a' - a_p
       · exact _Z h2m
           (mem_add.mpr (Or.inr (mem_add.mpr (Or.inl
             (mem_replicate.mpr ⟨by clear * - haq;omega,rfl⟩))))) ⟨1,rfl⟩
       · exact _Z h2m
           (mem_add.mpr (Or.inr (mem_add.mpr (Or.inr
             (mem_replicate.mpr ⟨by clear * - haq hTq_b_pos;omega,rfl⟩))))) ⟨0,rfl⟩
     rw [hgcd1,one_mul];simp only [card_cons,card_add,card_replicate];clear * - hTq_card hdq_ge_2N;omega
 have hTp_c_pos : 1≤ c_p+e_p:=by clear * - hY1 hcp_ep;omega
 have hTp_card : a_p+b_p+(c_p+e_p)=2 * M:=by clear * - hap_bp hcp_ep hXY;omega
 have hTp : _D dp
     (2::ₘ(Multiset.replicate a_p 3+Multiset.replicate b_p 1))
     (Multiset.replicate c_p 3+Multiset.replicate e_p 1):=by
   apply _P
     ((2::ₘ(Multiset.replicate a_p 3+Multiset.replicate b_p 1)).card +
       (Multiset.replicate c_p 3+Multiset.replicate e_p 1).card)
     rfl cons_ne_zero
     (by intro h0;have:=congrArg Multiset.card h0;simp only [card_add,card_replicate,card_zero] at this;clear * - this hTp_c_pos;omega)
   · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx1
     · exact Nat.zero_lt_two
     · rcases mem_add.mp hx1 with h3 | h1
       · rw [mem_replicate] at h3;clear * - h3;omega
       · rw [mem_replicate] at h1;clear * - h1;omega
   · intro y hy;rcases mem_add.mp hy with h3 | h1
     · rw [mem_replicate] at h3;clear * - h3;omega
     · rw [mem_replicate] at h1;clear * - h1;omega
   · simp only [Multiset.sum_cons,sum_add,sum_replicate,smul_eq_mul,mul_one];clear * - hTp_b_sum;omega
   · simp only [sum_add,sum_replicate,smul_eq_mul,mul_one];clear * - hTp_c_sum;omega
   · have h2m : 2 ∈ (2::ₘ(Multiset.replicate a_p 3+Multiset.replicate b_p 1)) +
         (Multiset.replicate c_p 3+Multiset.replicate e_p 1) :=
       mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
     have hgcd1 : ((2::ₘ(Multiset.replicate a_p 3+Multiset.replicate b_p 1)) +
         (Multiset.replicate c_p 3+Multiset.replicate e_p 1)).gcd=1:=by
       by_cases hcp1 : 1≤ c_p
       · exact _Z h2m
           (mem_add.mpr (Or.inr (mem_add.mpr (Or.inl
             (mem_replicate.mpr ⟨by clear * - hcp1;omega,rfl⟩))))) ⟨1,rfl⟩
       · exact _Z h2m
           (mem_add.mpr (Or.inr (mem_add.mpr (Or.inr
             (mem_replicate.mpr ⟨by clear * - hcp1 hTp_c_pos;omega,rfl⟩))))) ⟨0,rfl⟩
     rw [hgcd1,one_mul];simp only [card_cons,card_add,card_replicate];clear * - hTp_card hdp_ge_2M;omega
 have hface:=_ax (k₂ := 2 * N)
   (by simp only [card_add,card_replicate];clear * - hTq_card;omega) _ce hTq
 have hgl:=_aK (k₂ := 2 * M)
   (by simp only [card_add,card_replicate];clear * - hTp_card;omega) hface hTp
 rcases hgl with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 refine _ac (by clear * - hdq_eq hd_eq hp_eq hq_eq hdp_le_hi hs3;omega : 7+dq+dp=d)
   ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,show 3+2 * N=q by clear * - hq_eq;omega,
     show 3+2 * M=p by clear * - hp_eq;omega,
     show 1+(dq - 2 * N)+(dp - 2 * M)=s by clear * - hdq_eq hd_eq hp_eq hq_eq hdq_ge_2N hdp_ge_2M hdp_le_hi hs3;omega,
     cons_swap]
 · rw [hfy,show (2+1)=3 from rfl]
   have ha_eq : 2+(a' - a_p)+a_p+1=a:=by clear * - ha' ha4 hap_le;omega
   have hb_eq : (b - b_p)+b_p=b:=by clear * - hbp_le;omega
   calc 3::ₘ(Multiset.replicate 2 3 +
         (Multiset.replicate (a' - a_p) 3+Multiset.replicate (b - b_p) 1) +
         (Multiset.replicate a_p 3+Multiset.replicate b_p 1))
       = (3::ₘ(Multiset.replicate 2 3+Multiset.replicate (a' - a_p) 3+Multiset.replicate a_p 3)) +
         (Multiset.replicate (b - b_p) 1+Multiset.replicate b_p 1):=by
         simp only [← singleton_add];abel
     _=Multiset.replicate a 3+Multiset.replicate b 1:=by
         rw [← replicate_add,← replicate_add,← replicate_succ,
           ← replicate_add,ha_eq,hb_eq]
 · rw [hfz,show (2+1)=3 from rfl]
   have hc_eq : 2+(c' - c_p)+c_p+1=c:=by clear * - hc' hc4 hcp_le;omega
   have he_eq : (e - e_p)+e_p=e:=by clear * - hep_le;omega
   calc 3::ₘ(Multiset.replicate 2 3 +
         (Multiset.replicate (c' - c_p) 3+Multiset.replicate (e - e_p) 1)) +
         (Multiset.replicate c_p 3+Multiset.replicate e_p 1)
       = (3::ₘ(Multiset.replicate 2 3+Multiset.replicate (c' - c_p) 3+Multiset.replicate c_p 3)) +
         (Multiset.replicate (e - e_p) 1+Multiset.replicate e_p 1):=by
         simp only [← singleton_add];abel
     _=Multiset.replicate c 3+Multiset.replicate e 1:=by
         rw [← replicate_add,← replicate_add,← replicate_succ,
           ← replicate_add,hc_eq,he_eq]

private lemma _a2 {d f1 f2 s b1 b2 b3 c1 c2 c3 a1 a2 a3 e1 e2 e3 bo co w1 v1 : ℕ}
   (hf1 : 3≤ f1) (hf2 : 3≤ f2) (hd_eq : f1+f2+s=d)
   (hcard : (b1+b2+b3)+(c1+c2+c3)+4=f1+f2)
   (hBs : b1+2 * b2+3 * b3+4=d) (hCs : c1+2 * c2+3 * c3+4=d)
   (ha1 : a1≤ b1) (ha2 : a2≤ b2) (ha3 : a3≤ b3)
   (he1 : e1≤ c1) (he2 : e2≤ c2) (he3 : e3≤ c3)
   (hbc_o : (bo=1∧co=0)∨(bo=0∧co=1)∨(bo=1∧co=1))
   (hwv1 : (w1=1∧v1=2)∨(w1=2∧v1=1))
   (hK : (a1+a2+a3)+(e1+e2+e3)+bo+co+1=f1)
   (hbal : (a1+2 * a2+3 * a3)+bo+w1=(e1+2 * e2+3 * e3)+co+v1)
   (hd1_ge : f1≤ (a1+2 * a2+3 * a3)+bo+w1)
   (hd2_ge : f2≤ d - ((a1+2 * a2+3 * a3)+bo+w1)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=3::ₘ1::ₘ(Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3) ∧
     fullCycleType z=3::ₘ1::ₘ(Multiset.replicate c1 1+Multiset.replicate c2 2+Multiset.replicate c3 3) ∧
     x * y * z=1∧Transitive x y z:=by
 set sb:=a1+2 * a2+3 * a3;set sc:=e1+2 * e2+3 * e3;set d₁ := sb+bo+w1;set d₂ := d - d₁;set w2:=3 - w1;set v2:=3 - v1;set mb1:=Multiset.replicate a1 1+Multiset.replicate a2 2+Multiset.replicate a3 3;set mb2:=Multiset.replicate (b1 - a1) 1+Multiset.replicate (b2 - a2) 2+Multiset.replicate (b3 - a3) 3;set mc1:=Multiset.replicate e1 1+Multiset.replicate e2 2+Multiset.replicate e3 3;set mc2:=Multiset.replicate (c1 - e1) 1+Multiset.replicate (c2 - e2) 2+Multiset.replicate (c3 - e3) 3
 have hmb_add : mb1+mb2=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3:=by
   simp only [mb1,mb2]
   calc Multiset.replicate a1 1+Multiset.replicate a2 2+Multiset.replicate a3 3 +
         (Multiset.replicate (b1 - a1) 1+Multiset.replicate (b2 - a2) 2+Multiset.replicate (b3 - a3) 3)
       = (Multiset.replicate a1 1+Multiset.replicate (b1 - a1) 1) +
         (Multiset.replicate a2 2+Multiset.replicate (b2 - a2) 2) +
         (Multiset.replicate a3 3+Multiset.replicate (b3 - a3) 3):=by abel
     _=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3:=by
         rw [← _a6 b1 a1 1 ha1,← _a6 b2 a2 2 ha2,
           ← _a6 b3 a3 3 ha3]
 have hmc_add : mc1+mc2=Multiset.replicate c1 1+Multiset.replicate c2 2+Multiset.replicate c3 3:=by
   simp only [mc1,mc2]
   calc Multiset.replicate e1 1+Multiset.replicate e2 2+Multiset.replicate e3 3 +
         (Multiset.replicate (c1 - e1) 1+Multiset.replicate (c2 - e2) 2+Multiset.replicate (c3 - e3) 3)
       = (Multiset.replicate e1 1+Multiset.replicate (c1 - e1) 1) +
         (Multiset.replicate e2 2+Multiset.replicate (c2 - e2) 2) +
         (Multiset.replicate e3 3+Multiset.replicate (c3 - e3) 3):=by abel
     _=Multiset.replicate c1 1+Multiset.replicate c2 2+Multiset.replicate c3 3:=by
         rw [← _a6 c1 e1 1 he1,← _a6 c2 e2 2 he2,
           ← _a6 c3 e3 3 he3]
 have hmb1_p : ∀ x ∈ mb1,0 < x:=fun x hx => by
   simp only [mb1,mem_add,mem_replicate] at hx;rcases hx with (⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩ <;> omega
 have hmb2_p : ∀ x ∈ mb2,0 < x:=fun x hx => by
   simp only [mb2,mem_add,mem_replicate] at hx;rcases hx with (⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩ <;> omega
 have hmc1_p : ∀ y ∈ mc1,0 < y:=fun y hy => by
   simp only [mc1,mem_add,mem_replicate] at hy;rcases hy with (⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩ <;> omega
 have hmc2_p : ∀ y ∈ mc2,0 < y:=fun y hy => by
   simp only [mc2,mem_add,mem_replicate] at hy;rcases hy with (⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩ <;> omega
 have hmb1_c : mb1.card=a1+a2+a3:=by simp [mb1]
 have hmb2_c : mb2.card=(b1 - a1)+(b2 - a2)+(b3 - a3):=by simp [mb2]
 have hmc1_c : mc1.card=e1+e2+e3:=by simp [mc1]
 have hmc2_c : mc2.card=(c1 - e1)+(c2 - e2)+(c3 - e3):=by simp [mc2]
 have hmb1_s : mb1.sum=sb:=by simp only [mb1,sb,sum_add,sum_replicate,smul_eq_mul];omega
 have hmb2_s : mb2.sum=d - 4 - sb:=by
   simp only [mb2,sb,sum_add,sum_replicate,smul_eq_mul];clear * - hBs ha1 ha2 ha3;omega
 have hmc1_s : mc1.sum=sc:=by simp only [mc1,sc,sum_add,sum_replicate,smul_eq_mul];omega
 have hmc2_s : mc2.sum=d - 4 - sc:=by
   simp only [mc2,sc,sum_add,sum_replicate,smul_eq_mul];clear * - hCs he1 he2 he3;omega
 have hdim : d₁ + d₂ = d:=by clear * - hf2 hd2_ge;omega
 have hwv_sum : w1+w2=3∧v1+v2=3:=by clear * - hwv1;omega
 rcases hbc_o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · have hT1 : _f d₁ (w1::ₘ1::ₘmb1) (v1::ₘmc1) w1 v1:=by
     apply _q d₁ (by simp only [card_cons,hmb1_c,hmc1_c];clear * - hf1 hK;omega)
       (by clear * - hwv1;omega) (by clear * - hwv1;omega) (by clear * - hwv1;omega)
       (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hx';exact Nat.one_pos;exact hmb1_p x hx')
       hmc1_p (by simp only [Multiset.sum_cons,hmb1_s];clear * -;omega)
       (by rw [hmc1_s];clear * - hbal;omega)
       (by simp only [card_cons,hmb1_c,hmc1_c];clear * - hK hd1_ge;omega)
       (Or.inl (Multiset.mem_cons_self _ _))
   have hT2 : _f d₂ (w2::ₘmb2) (v2::ₘ1::ₘmc2) w2 v2:=by
     apply _q d₂
       (by simp only [card_cons,hmb2_c,hmc2_c];clear * - hf2 hcard hK ha1 ha2 ha3 he1 he2 he3;omega)
       (by clear * - hwv1;omega) (by clear * - hwv1;omega) (by clear * - hwv1;omega)
       hmb2_p (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hy';exact Nat.one_pos;exact hmc2_p y hy')
       (by rw [hmb2_s];clear * - hBs ha1 ha2 ha3 hwv1;omega)
       (by simp only [Multiset.sum_cons,hmc2_s];clear * - hCs he1 he2 he3 hbal hwv1;omega)
       (by simp only [card_cons,hmb2_c,hmc2_c];clear * - hcard hK hd2_ge ha1 ha2 ha3 he1 he2 he3;omega)
       (Or.inr (Multiset.mem_cons_self _ _))
   rcases _a3 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine _ac hdim ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · have hf1' : (1::ₘmb1).card+mc1.card+1=f1:=by simp only [card_cons,hmb1_c,hmc1_c];clear * - hK;omega
     have hf2' : mb2.card+(1::ₘmc2).card+1=f2:=by simp only [card_cons,hmb2_c,hmc2_c];clear * - hcard hK ha1 ha2 ha3 he1 he2 he3;omega
     rw [hfx,hf1',hf2',cons_add,add_cons,← replicate_add,
       show (d₁ - f1)+(d₂ - f2)=s by clear * - hdim hd_eq hd1_ge hd2_ge;omega]
   · rw [hfy,hwv_sum.1,cons_add,hmb_add]
   · rw [hfz,hwv_sum.2,add_cons,hmc_add]
 · have hT1 : _f d₁ (w1::ₘmb1) (v1::ₘ1::ₘmc1) w1 v1:=by
     apply _q d₁ (by simp only [card_cons,hmb1_c,hmc1_c];clear * - hf1 hK;omega)
       (by clear * - hwv1;omega) (by clear * - hwv1;omega) (by clear * - hwv1;omega)
       hmb1_p (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hy';exact Nat.one_pos;exact hmc1_p y hy')
       (by rw [hmb1_s];clear * -;omega)
       (by simp only [Multiset.sum_cons,hmc1_s];clear * - hbal;omega)
       (by simp only [card_cons,hmb1_c,hmc1_c];clear * - hK hd1_ge;omega)
       (Or.inr (Multiset.mem_cons_self _ _))
   have hT2 : _f d₂ (w2::ₘ1::ₘmb2) (v2::ₘmc2) w2 v2:=by
     apply _q d₂
       (by simp only [card_cons,hmb2_c,hmc2_c];clear * - hf2 hcard hK ha1 ha2 ha3 he1 he2 he3;omega)
       (by clear * - hwv1;omega) (by clear * - hwv1;omega) (by clear * - hwv1;omega)
       (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hx';exact Nat.one_pos;exact hmb2_p x hx')
       hmc2_p (by simp only [Multiset.sum_cons,hmb2_s];clear * - hBs ha1 ha2 ha3 hwv1;omega)
       (by rw [hmc2_s];clear * - hCs he1 he2 he3 hbal hwv1;omega)
       (by simp only [card_cons,hmb2_c,hmc2_c];clear * - hcard hK hd2_ge ha1 ha2 ha3 he1 he2 he3;omega)
       (Or.inl (Multiset.mem_cons_self _ _))
   rcases _a3 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine _ac hdim ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · have hf1' : mb1.card+(1::ₘmc1).card+1=f1:=by simp only [card_cons,hmb1_c,hmc1_c];clear * - hK;omega
     have hf2' : (1::ₘmb2).card+mc2.card+1=f2:=by simp only [card_cons,hmb2_c,hmc2_c];clear * - hcard hK ha1 ha2 ha3 he1 he2 he3;omega
     rw [hfx,hf1',hf2',cons_add,add_cons,← replicate_add,
       show (d₁ - f1)+(d₂ - f2)=s by clear * - hdim hd_eq hd1_ge hd2_ge;omega]
   · rw [hfy,hwv_sum.1,add_cons,hmb_add]
   · rw [hfz,hwv_sum.2,cons_add,hmc_add]
 · have hT1 : _f d₁ (w1::ₘ1::ₘmb1) (v1::ₘ1::ₘmc1) w1 v1:=by
     apply _q d₁ (by simp only [card_cons,hmb1_c,hmc1_c];clear * - hf1 hK;omega)
       (by clear * - hwv1;omega) (by clear * - hwv1;omega) (by clear * - hwv1;omega)
       (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hx';exact Nat.one_pos;exact hmb1_p x hx')
       (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hy';exact Nat.one_pos;exact hmc1_p y hy')
       (by simp only [Multiset.sum_cons,hmb1_s];clear * -;omega)
       (by simp only [Multiset.sum_cons,hmc1_s];clear * - hbal;omega)
       (by simp only [card_cons,hmb1_c,hmc1_c];clear * - hK hd1_ge;omega)
       (Or.inl (Multiset.mem_cons_self _ _))
   have hT2 : _f d₂ (w2::ₘmb2) (v2::ₘmc2) w2 v2:=by
     rcases hwv1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · have hw2_eq : w2=2:=rfl;have hv2_eq : v2=1:=rfl;rw [hw2_eq,hv2_eq]
       apply _b4 (by omega) (by clear * - hf2 hd2_ge;omega)
         (by rw [hmb2_c,hmc2_c];clear * - hcard hK hd2_ge ha1 ha2 ha3 he1 he2 he3;omega)
       apply _P ((1::ₘmb2).card+mc2.card) rfl cons_ne_zero
         (by intro h0;have:=congrArg Multiset.sum h0;rw [hmc2_s] at this;clear * - this hCs he1 he2 he3 hbal hf2 hd2_ge;simp at this;omega)
         (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hx';exact Nat.one_pos;exact hmb2_p x hx')
         hmc2_p
         (by simp only [Multiset.sum_cons,hmb2_s];clear * - hBs ha1 ha2 ha3 hf2 hd2_ge;omega)
         (by rw [hmc2_s];clear * - hCs he1 he2 he3 hbal hf2 hd2_ge;omega)
         (by rw [_T (mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))),one_mul]
             simp only [card_cons,hmb2_c,hmc2_c];clear * - hcard hK hd2_ge ha1 ha2 ha3 he1 he2 he3;omega)
     · have hw2_eq : w2=1:=rfl;have hv2_eq : v2=2:=rfl;rw [hw2_eq,hv2_eq]
       apply _b3 (by omega) (by clear * - hf2 hd2_ge;omega)
         (by rw [hmb2_c,hmc2_c];clear * - hcard hK hd2_ge ha1 ha2 ha3 he1 he2 he3;omega)
       apply _P (mb2.card+(1::ₘmc2).card) rfl
         (by intro h0;have:=congrArg Multiset.sum h0;rw [hmb2_s] at this;clear * - this hBs ha1 ha2 ha3 hf2 hd2_ge;simp at this;omega)
         cons_ne_zero
         hmb2_p
         (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hy';exact Nat.one_pos;exact hmc2_p y hy')
         (by rw [hmb2_s];clear * - hBs ha1 ha2 ha3 hf2 hd2_ge;omega)
         (by simp only [Multiset.sum_cons,hmc2_s];clear * - hCs he1 he2 he3 hbal hf2 hd2_ge;omega)
         (by rw [_T (mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))),one_mul]
             simp only [card_cons,hmb2_c,hmc2_c];clear * - hcard hK hd2_ge ha1 ha2 ha3 he1 he2 he3;omega)
   rcases _a3 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine _ac hdim ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
   · have hf1' : (1::ₘmb1).card+(1::ₘmc1).card+1=f1:=by simp only [card_cons,hmb1_c,hmc1_c];clear * - hK;omega
     have hf2' : mb2.card+mc2.card+1=f2:=by rw [hmb2_c,hmc2_c];clear * - hcard hK ha1 ha2 ha3 he1 he2 he3;omega
     rw [hfx,hf1',hf2',cons_add,add_cons,← replicate_add,
       show (d₁ - f1)+(d₂ - f2)=s by clear * - hdim hd_eq hd1_ge hd2_ge;omega]
   · rw [hfy,hwv_sum.1,cons_add,hmb_add]
   · rw [hfz,hwv_sum.2,cons_add,hmc_add]

private lemma _bJ {d p q s b3 c2 : ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs3 : 3≤ s) (hd_eq : p+q+s=d)
   (hcard : b3+c2+4=p+q) (hBs : 3 * b3+4=d) (hCs : 2 * c2+4=d) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=3::ₘ1::ₘ(Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate b3 3) ∧
     fullCycleType z=3::ₘ1::ₘ(Multiset.replicate 0 1+Multiset.replicate c2 2+Multiset.replicate 0 3) ∧
     x * y * z=1∧Transitive x y z:=by
 have hmain : ∀ f1 f2 : ℕ,4≤ f1→ 4≤ f2→ f1+f2=p+q→ f1 % 5≠ 4 →
     ∃ x y z : Perm (Fin d),
       fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
       fullCycleType y=3::ₘ1::ₘ(Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate b3 3) ∧
       fullCycleType z=3::ₘ1::ₘ(Multiset.replicate 0 1+Multiset.replicate c2 2+Multiset.replicate 0 3) ∧
       x * y * z=1∧Transitive x y z:=by
   intro f1 f2 hf1 hf2 hsum hmod;set t:=f1 / 5;set r:=f1 % 5
   have hdiv : f1=5 * t+r:=by omega
   have h5b : 5 * b3+8=2 * (p+q):=by omega
   have h5c : 5 * c2+12=3 * (p+q):=by omega
   by_cases hr0 : r=0
   · exact _a2 (a1:=0) (a2:=0) (a3:=2 * t - 1) (e1:=0) (e2:=3 * t - 2) (e3:=0)
       (bo:=1) (co:=1) (w1:=1) (v1:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
       le_rfl le_rfl (by omega) le_rfl (by omega) le_rfl
       (Or.inr (Or.inr ⟨rfl,rfl⟩)) (Or.inl ⟨rfl,rfl⟩) (by omega) (by omega) (by omega) (by omega)
   · by_cases hr1 : r=1
     · exact _a2 (a1:=0) (a2:=0) (a3:=2 * t) (e1:=0) (e2:=3 * t - 1) (e3:=0)
         (bo:=0) (co:=1) (w1:=1) (v1:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
         le_rfl le_rfl (by omega) le_rfl (by omega) le_rfl
         (Or.inr (Or.inl ⟨rfl,rfl⟩)) (Or.inl ⟨rfl,rfl⟩) (by omega) (by omega) (by omega) (by omega)
     · by_cases hr2 : r=2
       · exact _a2 (a1:=0) (a2:=0) (a3:=2 * t) (e1:=0) (e2:=3 * t) (e3:=0)
           (bo:=1) (co:=0) (w1:=1) (v1:=2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           le_rfl le_rfl (by omega) le_rfl (by omega) le_rfl
           (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by omega) (by omega) (by omega) (by omega)
       · exact _a2 (a1:=0) (a2:=0) (a3:=2 * t) (e1:=0) (e2:=3 * t+1) (e3:=0)
           (bo:=1) (co:=0) (w1:=2) (v1:=1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           le_rfl le_rfl (by omega) le_rfl (by omega) le_rfl
           (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) (by omega) (by omega) (by omega) (by omega)
 by_cases hq4 : q % 5≠ 4
 · rcases hmain q p (by omega) hp4 (by omega) hq4 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩
 · have hp_mod : p % 5=0:=by omega
   exact hmain p q hp4 (by omega) rfl (by omega)

private lemma _bT {p q s b1 b2 b3 c2 : ℕ}
   (hp4 : 4≤ p) (hq5 : 5≤ q) (hpq : p≤ q) (hs3 : 3≤ s)
   (hcard : (b1+b2+b3)+c2+4=p+q)
   (hBs : b1+2 * b2+3 * b3+4=p+q+s) (hCs : 2 * c2+4=p+q+s)
   (hnot0 : ¬ (b1=0∧b2=0)) :
   ∃ kb : ℕ,kb≤ b1+b2+b3∧(q - 2) - kb≤ c2 ∧
     q - 2≤ 2 * ((q - 2) - kb)∧2 * ((q - 2) - kb)≤ q+s - 2 ∧
     2 * ((q - 2) - kb)≤ _l b1 b2 b3 kb+2 ∧
     _i b1 b2 b3 kb≤ 2 * ((q - 2) - kb)+2:=by
 let B:=b1+b2+b3;let K:=q - 2;let lo:=max (K - c2) (K - (q+s - 2) / 2);let hi:=min B (K - (q - 1) / 2)
 have hlo_le_hi : lo≤ hi:=by simp only [lo,hi,B,K];omega
 let P : ℕ → Prop:=fun kb => 2 * (K - kb)≤ _l b1 b2 b3 kb+2;let Q : ℕ → Prop:=fun kb => _i b1 b2 b3 kb≤ 2 * (K - kb)+2
 have hPhi : P hi:=by
   simp only [P,hi,B,K,_l];rcases le_total (b1+b2+b3) (q - 2 - (q - 1) / 2) with h1 | h1
   · rw [Nat.min_eq_left h1,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)];omega
   · rw [Nat.min_eq_right h1]
     rcases le_total (q - 2 - (q - 1) / 2) b3 with h2 | h2 <;>
       rcases le_total (q - 2 - (q - 1) / 2) (b2+b3) with h3 | h3
     · rw [Nat.min_eq_left h2,Nat.min_eq_left h3];omega
     · rw [Nat.min_eq_left h2,Nat.min_eq_right h3];omega
     · rw [Nat.min_eq_right h2,Nat.min_eq_left h3];omega
     · rw [Nat.min_eq_right h2,Nat.min_eq_right h3];omega
 have hQlo : Q lo:=by
   simp only [Q,lo,K,_i];rcases le_total (q - 2 - c2) (q - 2 - (q+s - 2) / 2) with h1 | h1
   · rw [Nat.max_eq_right h1]
     rcases le_total (q - 2 - (q+s - 2) / 2) b1 with h2 | h2 <;>
       rcases le_total (q - 2 - (q+s - 2) / 2) (b1+b2) with h3 | h3
     · rw [Nat.min_eq_left h2,Nat.min_eq_left h3];omega
     · rw [Nat.min_eq_left h2,Nat.min_eq_right h3];omega
     · rw [Nat.min_eq_right h2,Nat.min_eq_left h3];omega
     · rw [Nat.min_eq_right h2,Nat.min_eq_right h3];omega
   · rw [Nat.max_eq_left h1]
     rcases le_total (q - 2 - c2) b1 with h2 | h2 <;>
       rcases le_total (q - 2 - c2) (b1+b2) with h3 | h3
     · rw [Nat.min_eq_left h2,Nat.min_eq_left h3];omega
     · rw [Nat.min_eq_left h2,Nat.min_eq_right h3];omega
     · rw [Nat.min_eq_right h2,Nat.min_eq_left h3];omega
     · rw [Nat.min_eq_right h2,Nat.min_eq_right h3];omega
 have hstep_PQ : ∀ kb,lo≤ kb→ kb < hi→ ¬ P kb→ Q (kb+1):=by
   intro kb _hlo hhi hP;have hkb_lt_B : kb < b1+b2+b3:=lt_of_lt_of_le hhi (Nat.min_le_left _ _);have hkb_lt_K : kb < K - (q - 1) / 2:=lt_of_lt_of_le hhi (Nat.min_le_right _ _);have hmin_step:=_af hkb_lt_B
   rw [if_neg (by clear * - hnot0;omega)] at hmin_step
   simp only [P,Q] at hP ⊢;clear * - hP hmin_step hkb_lt_K;omega
 rcases _bf hlo_le_hi P P P Q Q Q ⟨hPhi,hPhi,hPhi⟩ ⟨hQlo,hQlo,hQlo⟩
     (fun k h1 h2 => ⟨fun h => ⟨hstep_PQ k h1 h2 h,hstep_PQ k h1 h2 h,hstep_PQ k h1 h2 h⟩,
       fun h => ⟨hstep_PQ k h1 h2 h,hstep_PQ k h1 h2 h,hstep_PQ k h1 h2 h⟩,
       fun h => ⟨hstep_PQ k h1 h2 h,hstep_PQ k h1 h2 h,hstep_PQ k h1 h2 h⟩⟩) with
   ⟨kb,hkb_lo,hkb_hi,hPkb,_,_,hQkb,_,_⟩
 exact ⟨kb,le_trans hkb_hi (Nat.min_le_left _ _),by simp only [lo,K] at hkb_lo;omega,
   by simp only [hi,K] at hkb_hi;omega,by simp only [lo,K] at hkb_lo;omega,hPkb,hQkb⟩

private lemma _S {d p q s b1 b2 b3 c2 kb' kc' bo co w1 v1 sb : ℕ}
   (hp4 : 4≤ p) (hq5 : 5≤ q) (hd_eq : p+q+s=d)
   (hcard : (b1+b2+b3)+c2+4=p+q)
   (hBs : b1+2 * b2+3 * b3+4=d) (hCs : 2 * c2+4=d)
   (hkb' : kb'≤ b1+b2+b3) (hkc' : kc'≤ c2) (hK' : kb'+kc'+bo+co+1=q)
   (hlo' : _i b1 b2 b3 kb'≤ sb) (hhi' : sb≤ _l b1 b2 b3 kb')
   (hpar' : 1≤ b2∨(sb - kb') % 2=0)
   (hbc' : (bo=1∧co=0)∨(bo=0∧co=1)∨(bo=1∧co=1))
   (hwv' : (w1=1∧v1=2)∨(w1=2∧v1=1))
   (hbal' : sb+bo+w1=2 * kc'+co+v1)
   (hd1' : q≤ sb+bo+w1) (hd2' : p≤ d - (sb+bo+w1)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=3::ₘ1::ₘ(Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3) ∧
     fullCycleType z=3::ₘ1::ₘ(Multiset.replicate 0 1+Multiset.replicate c2 2+Multiset.replicate 0 3) ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _aV hkb' hlo' hhi' hpar' with ⟨a1,a2,a3,ha1,ha2,ha3,hac,has⟩
 rcases _a2 (d:=d) (f1:=q) (f2:=p) (s:=s)
   (b1:=b1) (b2:=b2) (b3:=b3) (c1:=0) (c2:=c2) (c3:=0)
   (a1:=a1) (a2:=a2) (a3:=a3)
   (e1:=0) (e2:=kc') (e3:=0) (bo:=bo) (co:=co) (w1:=w1) (v1:=v1)
   (by clear * - hq5;omega) (by clear * - hp4;omega) (by clear * - hd_eq;omega)
   (by clear * - hcard;omega) hBs (by clear * - hCs;omega)
   ha1 ha2 ha3 le_rfl hkc' le_rfl hbc' hwv'
   (by clear * - hK' hac;omega) (by clear * - hbal' has;omega)
   (by clear * - hd1' has;omega) (by clear * - hd2' has;omega) with
   ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩

private lemma _b8 {d p q s b1 b2 b3 c2 : ℕ}
   (hp4 : 4≤ p) (hq5 : 5≤ q) (hpq : p≤ q) (hs3 : 3≤ s) (hd_eq : p+q+s=d)
   (hcard : (b1+b2+b3)+c2+4=p+q)
   (hBs : b1+2 * b2+3 * b3+4=d) (hCs : 2 * c2+4=d) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=3::ₘ1::ₘ(Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3) ∧
     fullCycleType z=3::ₘ1::ₘ(Multiset.replicate 0 1+Multiset.replicate c2 2+Multiset.replicate 0 3) ∧
     x * y * z=1∧Transitive x y z:=by
 by_cases h0 : b1=0∧b2=0
 · rcases h0 with ⟨rfl,rfl⟩
   exact _bJ hp4 hpq hs3 hd_eq (by omega) (by omega) hCs
 · set B:=b1+b2+b3;set K:=q - 2
   rcases _bT hp4 hq5 hpq hs3 hcard (by omega) (by omega) h0 with
     ⟨kb,hkb_le_B,hkc_le_c2,hsc_lo,hsc_hi,hPkb,hQkb⟩
   set sc:=2 * (K - kb);set mb:=_i b1 b2 b3 kb;set Mb:=_l b1 b2 b3 kb;have hmb_le_Mb : mb≤ Mb:=_ay hkb_le_B
   by_cases hpar_ok : 1≤ b2∨kb % 2=0
   · by_cases hsc_in : mb≤ sc∧sc≤ Mb
     · exact _S hp4 hq5 hd_eq hcard hBs hCs hkb_le_B hkc_le_c2
         (by clear * - hq5 hsc_lo;omega) hsc_in.1 hsc_in.2
         (by rcases hpar_ok with h | h;exact Or.inl h;exact Or.inr (by clear * - h;omega))
         (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by clear * -;omega)
         (by clear * - hsc_lo hq5;omega) (by clear * - hsc_hi hd_eq hq5 hs3;omega)
     · by_cases hhi_c : Mb < sc
       · have hsc_ge_qm1 : q - 1≤ sc:=by
           by_contra hlt_q
           have hsc_eq : sc=q - 2:=by clear * - hsc_lo hlt_q;omega
           have h2kb : 2 * kb=q - 2:=by clear * - hsc_eq hq5;omega
           have hkb_ge2 : 2≤ kb:=by clear * - h2kb hq5;omega
           have hb3_ge : b1+2 * s=b3:=by clear * - hcard hBs hCs hd_eq;omega
           have hMb_gt : sc < Mb:=by
             simp only [Mb,_l];rcases le_total kb b3 with h3' | h3' <;> rcases le_total kb (b2+b3) with h23' | h23'
             · rw [Nat.min_eq_left h3',Nat.min_eq_left h23'];clear * - hsc_eq h2kb hkb_ge2;omega
             · rw [Nat.min_eq_left h3',Nat.min_eq_right h23'];clear * - hsc_eq h2kb h3' h23' hs3 hb3_ge;omega
             · rw [Nat.min_eq_right h3',Nat.min_eq_left h23'];clear * - hsc_eq h2kb hs3 hb3_ge;omega
             · rw [Nat.min_eq_right h3',Nat.min_eq_right h23'];clear * - hsc_eq h2kb hkb_le_B hs3 hb3_ge;omega
           clear * - hhi_c hMb_gt;omega
         by_cases h2 : sc=Mb+2
         · exact _S hp4 hq5 hd_eq hcard hBs hCs hkb_le_B hkc_le_c2
             (by clear * - hq5 hsc_lo;omega) hmb_le_Mb le_rfl
             (by rcases hpar_ok with h | h;exact Or.inl h;exact Or.inr (by clear * - h h2;omega))
             (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) (by clear * - h2;omega)
             (by clear * - h2 hsc_ge_qm1 hq5;omega) (by clear * - h2 hsc_hi hd_eq hq5 hs3;omega)
         · have hb2_pos : 1≤ b2:=by
             by_cases hb2p : 1≤ b2
             · exact hb2p
             · exfalso
               have hb2_0 : b2=0:=by clear * - hb2p;omega
               have hkb_ev : kb % 2=0:=hpar_ok.resolve_left hb2p;have hpe:=_K b1 b3 kb;rw [← hb2_0] at hpe;clear * - hpe hkb_ev h2 hhi_c hPkb;omega
           by_cases hlt : mb < Mb
           · exact _S (sb:=Mb - 1) hp4 hq5 hd_eq hcard hBs hCs hkb_le_B hkc_le_c2
               (by clear * - hq5 hsc_lo;omega) (by clear * - hlt;omega) (by clear * - hlt;omega)
               (Or.inl hb2_pos) (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
               (by clear * - h2 hhi_c hPkb hlt;omega)
               (by clear * - h2 hhi_c hPkb hlt hsc_ge_qm1 hq5;omega)
               (by clear * - h2 hhi_c hPkb hlt hsc_hi hd_eq hq5 hs3;omega)
           · exfalso
             have hkb_pos : 1≤ kb:=by
               by_contra h0';have hk0 : kb=0:=by omega
               simp only [Mb,hk0,_l] at hhi_c hPkb;clear * - hhi_c hPkb hsc_lo hq5;omega
             have hkb_lt : kb < B:=by
               by_contra hge;have hkeq : kb=B:=by omega
               simp only [Mb,_l,hkeq,B] at hhi_c
               rw [Nat.min_eq_right (show b3≤ b1+b2+b3 by omega),
                 Nat.min_eq_right (show b2+b3≤ b1+b2+b3 by omega)] at hhi_c
               clear * - hhi_c hsc_hi hBs hd_eq hp4;omega
             by_cases hall2 : b1=0∧b3=0
             · rcases hall2 with ⟨hb10,hb30⟩;simp only [Mb,_l,hb30,add_zero] at hhi_c hPkb h2
               rw [Nat.min_zero,Nat.min_eq_left (by clear * - hkb_le_B hb10 hb30;omega)] at hhi_c hPkb h2
               clear * - hhi_c hPkb h2;omega
             · exact hlt (_a5 hb2_pos hkb_pos hkb_lt hall2)
       · by_cases h2 : mb=sc+2
         · by_cases hsc_top : sc≤ q+s - 3
           · exact _S hp4 hq5 hd_eq hcard hBs hCs hkb_le_B hkc_le_c2
               (by clear * - hq5 hsc_lo;omega) le_rfl hmb_le_Mb
               (by rcases hpar_ok with h | h;exact Or.inl h;exact Or.inr (by clear * - h h2;omega))
               (Or.inr (Or.inl ⟨rfl,rfl⟩)) (Or.inl ⟨rfl,rfl⟩) (by clear * - h2;omega)
               (by clear * - h2 hsc_lo hq5;omega) (by clear * - h2 hsc_top hd_eq hq5 hs3;omega)
           · exfalso
             have h2kb : 2 * kb=q - s - 2:=by clear * - hsc_hi hsc_top hq5 hs3;omega
             simp only [mb,_i] at h2;rcases le_total kb b1 with h1 | h1 <;> rcases le_total kb (b1+b2) with h2' | h2'
             · rw [Nat.min_eq_left h1,Nat.min_eq_left h2'] at h2;clear * - h2 h2kb hsc_hi hsc_top hq5 hs3;omega
             · rw [Nat.min_eq_left h1,Nat.min_eq_right h2'] at h2;clear * - h2 h2kb hsc_hi hsc_top hq5 hs3 h1 h2';omega
             · rw [Nat.min_eq_right h1,Nat.min_eq_left h2'] at h2;clear * - h2 h2kb hsc_hi hsc_top hq5 hs3;omega
             · rw [Nat.min_eq_right h1,Nat.min_eq_right h2'] at h2;clear * - h2 h2kb hsc_hi hsc_top hp4 hq5 hs3 hd_eq hcard hBs hCs;omega
         · have hb2_pos : 1≤ b2:=by
             by_cases hb2p : 1≤ b2
             · exact hb2p
             · exfalso
               have hb2_0 : b2=0:=by clear * - hb2p;omega
               have hkb_ev : kb % 2=0:=hpar_ok.resolve_left hb2p;have hpe:=_K b1 b3 kb;rw [← hb2_0] at hpe;clear * - hpe hkb_ev h2 hsc_in hhi_c hQkb;omega
           have hsc_lt_top : sc≤ q+s - 3:=by
             by_contra htop
             have h2kb : 2 * kb=q - s - 2:=by clear * - hsc_hi htop hq5 hs3;omega
             have hmb_gt : sc < mb:=by clear * - hsc_in hhi_c;omega
             simp only [mb,_i] at hmb_gt;rcases le_total kb b1 with h1 | h1 <;> rcases le_total kb (b1+b2) with h2' | h2'
             · rw [Nat.min_eq_left h1,Nat.min_eq_left h2'] at hmb_gt;clear * - hmb_gt h2kb hsc_hi htop hq5 hs3;omega
             · rw [Nat.min_eq_left h1,Nat.min_eq_right h2'] at hmb_gt;clear * - hmb_gt h2kb hsc_hi htop hq5 hs3 h1 h2';omega
             · rw [Nat.min_eq_right h1,Nat.min_eq_left h2'] at hmb_gt;clear * - hmb_gt h2kb hsc_hi htop hq5 hs3;omega
             · rw [Nat.min_eq_right h1,Nat.min_eq_right h2'] at hmb_gt;clear * - hmb_gt h2kb hsc_hi htop hp4 hq5 hs3 hd_eq hcard hBs hCs;omega
           by_cases hlt : mb < Mb
           · exact _S (sb:=mb+1) hp4 hq5 hd_eq hcard hBs hCs hkb_le_B hkc_le_c2
               (by clear * - hq5 hsc_lo;omega) (by clear * -;omega) (by clear * - hlt;omega)
               (Or.inl hb2_pos) (Or.inr (Or.inl ⟨rfl,rfl⟩)) (Or.inl ⟨rfl,rfl⟩)
               (by clear * - h2 hsc_in hhi_c hQkb;omega)
               (by clear * - h2 hsc_in hhi_c hQkb hsc_lo hq5;omega)
               (by clear * - h2 hsc_in hhi_c hQkb hsc_lt_top hd_eq hq5 hs3;omega)
           · exfalso
             have hkb_pos : 1≤ kb:=by
               by_contra h0';have hk0 : kb=0:=by omega
               simp only [mb,hk0,_i] at hsc_in hhi_c;clear * - hsc_in hhi_c;omega
             have hkb_lt : kb < B:=by
               by_contra hge;have hkeq : kb=B:=by omega
               simp only [mb,_i,hkeq,B] at hQkb
               rw [Nat.min_eq_right (show b1≤ b1+b2+b3 by omega),
                 Nat.min_eq_right (show b1+b2≤ b1+b2+b3 by omega)] at hQkb
               clear * - hQkb hsc_lt_top hBs hd_eq hp4 hq5;omega
             by_cases hall2 : b1=0∧b3=0
             · rcases hall2 with ⟨hb10,hb30⟩
               have hmb_2k : mb=2 * kb:=by
                 simp only [mb,_i,hb10,zero_add,Nat.min_zero,Nat.sub_zero]
                 rw [Nat.min_eq_left (by clear * - hkb_le_B hb10 hb30;omega)];omega
               clear * - hsc_in hhi_c hQkb h2 hmb_2k;omega
             · exact hlt (_a5 hb2_pos hkb_pos hkb_lt hall2)
   · have hb2_0 : b2=0:=by omega
     have hb1_pos : 1≤ b1:=by clear * - h0 hb2_0;omega
     have hkb_odd : kb % 2=1:=by omega
     have hpar_b:=_K b1 b3 kb
     have hmb_odd : mb % 2=1:=by
       simp only [mb,hb2_0];clear * - hpar_b hkb_odd;omega
     have hMb_odd : Mb % 2=1:=by
       simp only [Mb,hb2_0];clear * - hpar_b hkb_odd;omega
     by_cases h1 : mb≤ sc - 1∧q - 1≤ sc
     · have hsb_le : sc - 1≤ Mb:=by clear * - hPkb hMb_odd;omega
       exact _S (kc':=K - kb - 1) (sb:=sc - 1)
         hp4 hq5 hd_eq hcard hBs hCs hkb_le_B (by clear * - hkc_le_c2;omega)
         (by clear * - hq5 h1;omega) h1.1 hsb_le (Or.inr (by clear * - hkb_odd h1 hq5;omega))
         (Or.inr (Or.inr ⟨rfl,rfl⟩)) (Or.inl ⟨rfl,rfl⟩)
         (by clear * - h1 hq5;omega) (by clear * - h1 hq5;omega)
         (by clear * - hsc_hi hd_eq hq5 hs3 h1;omega)
     · by_cases h2 : sc=q - 2
       · have hkb1 : 1≤ kb:=by clear * - hkb_odd;omega
         have hkc_lt : K - kb+1≤ c2:=by clear * - h2 hCs hd_eq hp4 hq5 hs3;omega
         have hmb_prev : _i b1 0 b3 (kb - 1)≤ sc:=by
           simp only [_i,add_zero];simp only [mb,_i,hb2_0,add_zero] at hQkb;rcases le_total (kb - 1) b1 with h3 | h3 <;> rcases le_total kb b1 with h4 | h4
           · rw [Nat.min_eq_left h3];rw [Nat.min_eq_left h4] at hQkb;clear * - hQkb hkb1 hkb_odd;omega
           · rw [Nat.min_eq_left h3];rw [Nat.min_eq_right h4] at hQkb;clear * - hQkb h3 h4 hkb1 hkb_odd;omega
           · rw [Nat.min_eq_right h3];rw [Nat.min_eq_left h4] at hQkb;clear * - hQkb hkb1 h3 h4;omega
           · rw [Nat.min_eq_right h3];rw [Nat.min_eq_right h4] at hQkb;clear * - hQkb hkb1 h3 h4;omega
         by_cases hsc_in_prev : sc≤ _l b1 0 b3 (kb - 1)
         · exact _S (kb':=kb - 1) (kc':=K - kb+1) (sb:=sc)
             hp4 hq5 hd_eq hcard hBs hCs (by clear * - hkb_le_B;omega) hkc_lt
             (by clear * - hkb1 hq5 h2;omega) (by simpa [hb2_0] using hmb_prev)
             (by simpa [hb2_0] using hsc_in_prev) (Or.inr (by clear * - hkb_odd h2;omega))
             (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
             (by clear * - h2;omega) (by clear * - h2 hq5;omega) (by clear * - h2 hd_eq hq5 hs3;omega)
         · exfalso;simp only [_l,zero_add] at hsc_in_prev;rcases le_total (kb - 1) b3 with h3 | h3
           · rw [Nat.min_eq_left h3] at hsc_in_prev;clear * - hsc_in_prev h2 hq5 hkb_odd;omega
           · rw [Nat.min_eq_right h3] at hsc_in_prev;clear * - hsc_in_prev h2 hp4 hq5 hs3 hd_eq hcard hBs hCs hb2_0 hkb1;omega
       · have hkb1 : 1≤ kb:=by clear * - hkb_odd;omega
         have hmb_eq : mb=sc+1:=by clear * - h1 h2 hsc_lo hQkb hmb_odd;omega
         have hkc_lt : K - kb+1≤ c2:=by
           clear * - hsc_hi hCs hd_eq hp4 hq5 hs3;omega
         have hsc_le_top : sc≤ q+s - 3:=by
           by_contra htop
           have h2kb : 2 * kb=q - s - 2:=by clear * - hsc_hi htop hq5 hs3;omega
           simp only [mb,_i,hb2_0,add_zero] at hmb_eq;rcases le_total kb b1 with h3 | h3
           · rw [Nat.min_eq_left h3] at hmb_eq;clear * - hmb_eq h2kb hsc_hi htop hq5 hs3;omega
           · rw [Nat.min_eq_right h3] at hmb_eq;clear * - hmb_eq h2kb hsc_hi htop hp4 hq5 hs3 hd_eq hcard hBs hCs hb2_0;omega
         have hmb_prev : _i b1 0 b3 (kb - 1)≤ sc:=by
           simp only [_i,add_zero];simp only [mb,_i,hb2_0,add_zero] at hmb_eq;rcases le_total (kb - 1) b1 with h3 | h3 <;> rcases le_total kb b1 with h4 | h4
           · rw [Nat.min_eq_left h3];rw [Nat.min_eq_left h4] at hmb_eq;clear * - hmb_eq hkb1;omega
           · rw [Nat.min_eq_left h3];rw [Nat.min_eq_right h4] at hmb_eq;clear * - hmb_eq h3 h4 hkb1;omega
           · rw [Nat.min_eq_right h3];rw [Nat.min_eq_left h4] at hmb_eq;clear * - hmb_eq hkb1 h3 h4;omega
           · rw [Nat.min_eq_right h3];rw [Nat.min_eq_right h4] at hmb_eq;clear * - hmb_eq hkb1 h3 h4;omega
         have hMb_prev : sc≤ _l b1 0 b3 (kb - 1):=by
           simp only [_l,zero_add];simp only [mb,_i,hb2_0,add_zero] at hmb_eq;rcases le_total (kb - 1) b3 with h3 | h3 <;> rcases le_total kb b1 with h4 | h4
           · rw [Nat.min_eq_left h3];rw [Nat.min_eq_left h4] at hmb_eq;clear * - hmb_eq hkb1;omega
           · rw [Nat.min_eq_left h3];rw [Nat.min_eq_right h4] at hmb_eq;clear * - hmb_eq hkb1 hb1_pos h4;omega
           · rw [Nat.min_eq_right h3];rw [Nat.min_eq_left h4] at hmb_eq;clear * - hmb_eq hkb1;omega
           · rw [Nat.min_eq_right h3];rw [Nat.min_eq_right h4] at hmb_eq;clear * - hmb_eq hkb1 hsc_le_top hp4 hq5 hs3 hd_eq hBs hb2_0 hkb_le_B;omega
         exact _S (kb':=kb - 1) (kc':=K - kb+1) (sb:=sc)
           hp4 hq5 hd_eq hcard hBs hCs (by clear * - hkb_le_B;omega) hkc_lt
           (by clear * - hkb1 hq5 hsc_lo;omega) (by simpa [hb2_0] using hmb_prev)
           (by simpa [hb2_0] using hMb_prev) (Or.inr (by clear * - hkb_odd;omega))
           (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
           (by clear * -;omega) (by clear * - hsc_lo hq5;omega) (by clear * - hsc_le_top hd_eq hq5 hs3;omega)

private lemma _aR {f1 s mb Mb mc Mc : ℕ}
   (hf1 : 4≤ f1) (hs3 : 3≤ s)
   (hmb_le : mb≤ Mb) (hmc_le : mc≤ Mc)
   (hP1 : f1 - 2≤ Mb) (hP2 : mc≤ f1+s - 2) (hP3 : mc≤ Mb+2)
   (hQ1 : mb≤ f1+s - 2) (hQ2 : f1 - 2≤ Mc) (hQ3 : mb≤ Mc+2)
   (hpar_c : mc % 2=Mc % 2)
   (hgap_b : mb < Mb∨(mb % 2=mc % 2∧Mb % 2=mc % 2)) :
   ∃ sb sc : ℕ,mb≤ sb∧sb≤ Mb∧mc≤ sc∧sc≤ Mc∧sc % 2=mc % 2 ∧
     ((sb=sc∧f1 - 2≤ sb∧sb≤ f1+s - 2) ∨
      (sc=sb+2∧f1 - 3≤ sb∧sb≤ f1+s - 3) ∨
      (sb=sc+2∧f1 - 3≤ sc∧sc≤ f1+s - 3)):=by
 set L:=max mb (f1 - 2);set R:=min Mb (f1+s - 2)
 have hLR : L≤ R:=by simp only [L,R];omega
 by_cases hov : mc≤ R∧L≤ Mc
 · set A:=max mc L;set Z:=min Mc R
   have hAZ : A≤ Z:=by simp only [A,Z];omega
   by_cases hlt : A < Z
   · by_cases hp : A % 2=mc % 2
     · exact ⟨A,A,by simp only [A,L] at *;omega,by simp only [A,Z,R] at *;omega,
         le_max_left _ _,by simp only [A,Z] at *;omega,hp,Or.inl ⟨rfl,by simp only [A,L] at *;omega,
           by simp only [A,Z,R] at *;omega⟩⟩
     · exact ⟨A+1,A+1,by simp only [A,L] at *;omega,by simp only [A,Z,R] at *;omega,
         by simp only [A] at *;omega,by simp only [A,Z] at *;omega,by omega,
         Or.inl ⟨rfl,by simp only [A,L] at *;omega,by simp only [A,Z,R] at *;omega⟩⟩
   · have hAZ_eq : A=Z:=by omega
     by_cases hp : A % 2=mc % 2
     · exact ⟨A,A,by simp only [A,L] at *;omega,by simp only [A,Z,R] at *;omega,
         le_max_left _ _,by simp only [A,Z] at *;omega,hp,Or.inl ⟨rfl,by simp only [A,L] at *;omega,
           by simp only [A,Z,R] at *;omega⟩⟩
     · have hmc_lt : mc < A:=by have : mc≤ A:=le_max_left _ _;omega
       have hA_lt : A < Mc:=by have : Z≤ Mc:=Nat.min_le_left _ _;omega
       rcases hgap_b with hmb_lt | ⟨hp1,hp2⟩
       · by_cases h1 : mb < A
         · by_cases h2 : f1 - 1≤ A
           · exact ⟨A - 1,A - 1,by omega,by simp only [A,Z,R] at *;omega,by omega,by omega,
               by omega,Or.inl ⟨rfl,by omega,by simp only [A,Z,R] at *;omega⟩⟩
           · exact ⟨A - 1,A+1,by omega,by simp only [A,Z,R] at *;omega,by omega,by omega,
               by omega,Or.inr (Or.inl ⟨by omega,by simp only [A,L] at *;omega,by omega⟩)⟩
         · have hA_lt_Mb : A < Mb:=by omega
           by_cases h2 : A+1≤ f1+s - 2
           · exact ⟨A+1,A+1,by omega,by omega,by omega,by omega,by omega,
               Or.inl ⟨rfl,by simp only [A,L] at *;omega,h2⟩⟩
           · exact ⟨A+1,A - 1,by omega,by omega,by omega,by omega,by omega,
               Or.inr (Or.inr ⟨by omega,by simp only [A,L] at *;omega,by simp only [A,Z,R] at *;omega⟩)⟩
       · exfalso;simp only [A,Z,L,R] at hAZ_eq hp;omega
 · by_cases hR : R < mc
   · have hR_eq : R=Mb:=by simp only [R] at hR ⊢;omega
     by_cases h2 : mc=Mb+2
     · exact ⟨Mb,mc,hmb_le,le_rfl,le_rfl,hmc_le,rfl,Or.inr (Or.inl ⟨h2,by omega,by omega⟩)⟩
     · have h1 : mc=Mb+1:=by omega
       rcases hgap_b with hmb_lt | ⟨_,hp2⟩
       · exact ⟨Mb - 1,mc,by omega,by omega,le_rfl,hmc_le,rfl,Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)⟩
       · omega
   · have hMc_lt : Mc < L:=by omega
     have hL_eq : L=mb:=by simp only [L] at hMc_lt ⊢;omega
     by_cases h2 : mb=Mc+2
     · exact ⟨mb,Mc,le_rfl,hmb_le,hmc_le,le_rfl,hpar_c.symm,Or.inr (Or.inr ⟨h2,by omega,by omega⟩)⟩
     · have h1 : mb=Mc+1:=by omega
       rcases hgap_b with hmb_lt | ⟨hp1,_⟩
       · exact ⟨mb+1,Mc,by omega,by omega,hmc_le,le_rfl,hpar_c.symm,Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)⟩
       · omega

private lemma _bG {f1 f2 s b1 b2 b3 c1 c2 c3 : ℕ}
   (hf1 : 4≤ f1) (hf2 : 4≤ f2) (hs3 : 3≤ s)
   (hcard : (b1+b2+b3)+(c1+c2+c3)+4=f1+f2)
   (hBs : b1+2 * b2+3 * b3+4=f1+f2+s)
   (hCs : c1+2 * c2+3 * c3+4=f1+f2+s) :
   let lo:=(f1 - 2) - (c1+c2+c3);let hi:=min (b1+b2+b3) (f1 - 2)
   lo≤ hi ∧
   (f1 - 2≤ _l b1 b2 b3 hi ∧
     _i c1 c2 c3 ((f1 - 2) - hi)≤ f1+s - 2 ∧
     _i c1 c2 c3 ((f1 - 2) - hi)≤ _l b1 b2 b3 hi+2) ∧
   (_i b1 b2 b3 lo≤ f1+s - 2 ∧
     f1 - 2≤ _l c1 c2 c3 ((f1 - 2) - lo) ∧
     _i b1 b2 b3 lo≤ _l c1 c2 c3 ((f1 - 2) - lo)+2):=by
 refine ⟨?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
 · rcases le_total (b1+b2+b3) (f1 - 2) with h | h
   · rw [Nat.min_eq_left h];clear * - hf1 hf2 hcard h;omega
   · rw [Nat.min_eq_right h];clear * -;omega
 · simp only [_l];rcases le_total (b1+b2+b3) (f1 - 2) with h | h
   · rw [Nat.min_eq_left h,
       Nat.min_eq_right (show b3≤ b1+b2+b3 by omega),
       Nat.min_eq_right (show b2+b3≤ b1+b2+b3 by omega)]
     clear * - hf1 hf2 hs3 hBs;omega
   · rw [Nat.min_eq_right h];clear * -;omega
 · simp only [_i];rcases le_total (b1+b2+b3) (f1 - 2) with h | h
   · rw [Nat.min_eq_left h]
     rcases le_total (f1 - 2 - (b1+b2+b3)) c1 with h1 | h1 <;>
       rcases le_total (f1 - 2 - (b1+b2+b3)) (c1+c2) with h2 | h2
     · rw [Nat.min_eq_left h1,Nat.min_eq_left h2];clear * - hf1 hs3;omega
     · rw [Nat.min_eq_left h1,Nat.min_eq_right h2];clear * - hf1 hs3 h1 h2;omega
     · rw [Nat.min_eq_right h1,Nat.min_eq_left h2];clear * - hf1 hf2 hs3 hcard hCs h h1 h2;omega
     · rw [Nat.min_eq_right h1,Nat.min_eq_right h2];clear * - hf1 hf2 hs3 hcard hCs h;omega
   · rw [Nat.min_eq_right h,Nat.sub_self];clear * -;omega
 · simp only [_i,_l];rcases le_total (b1+b2+b3) (f1 - 2) with h | h
   · rw [Nat.min_eq_left h,
       Nat.min_eq_right (show b3≤ b1+b2+b3 by omega),
       Nat.min_eq_right (show b2+b3≤ b1+b2+b3 by omega)]
     rcases le_total (f1 - 2 - (b1+b2+b3)) c1 with h1 | h1 <;>
       rcases le_total (f1 - 2 - (b1+b2+b3)) (c1+c2) with h2 | h2
     · rw [Nat.min_eq_left h1,Nat.min_eq_left h2];clear * - hf1 hf2 hs3 hBs h;omega
     · rw [Nat.min_eq_left h1,Nat.min_eq_right h2];clear * - hf1 hf2 hs3 hBs h h1 h2;omega
     · rw [Nat.min_eq_right h1,Nat.min_eq_left h2];omega
     · rw [Nat.min_eq_right h1,Nat.min_eq_right h2];clear * - hf1 hf2 hs3 hcard hBs hCs h;omega
   · rw [Nat.min_eq_right h,Nat.sub_self];clear * -;omega
 · simp only [_i];rcases le_total (c1+c2+c3) (f1 - 2) with h | h
   · rcases le_total (f1 - 2 - (c1+c2+c3)) b1 with h1 | h1 <;>
       rcases le_total (f1 - 2 - (c1+c2+c3)) (b1+b2) with h2 | h2
     · rw [Nat.min_eq_left h1,Nat.min_eq_left h2];clear * - hf1 hs3;omega
     · rw [Nat.min_eq_left h1,Nat.min_eq_right h2];clear * - hf1 hs3 h1 h2;omega
     · rw [Nat.min_eq_right h1,Nat.min_eq_left h2];clear * - hf1 hf2 hs3 hcard hBs h h1 h2;omega
     · rw [Nat.min_eq_right h1,Nat.min_eq_right h2];clear * - hf1 hf2 hs3 hcard hBs h;omega
   · rw [show f1 - 2 - (c1+c2+c3)=0 by clear * - h;omega];clear * -;omega
 · simp only [_l];rcases le_total (c1+c2+c3) (f1 - 2) with h | h
   · rw [show f1 - 2 - (f1 - 2 - (c1+c2+c3))=c1+c2+c3 by clear * - h;omega,
       Nat.min_eq_right (show c3≤ c1+c2+c3 by omega),
       Nat.min_eq_right (show c2+c3≤ c1+c2+c3 by omega)]
     clear * - hf1 hf2 hs3 hCs;omega
   · rw [show f1 - 2 - (c1+c2+c3)=0 by clear * - h;omega,Nat.sub_zero];clear * -;omega
 · simp only [_i,_l];rcases le_total (c1+c2+c3) (f1 - 2) with h | h
   · rw [show f1 - 2 - (f1 - 2 - (c1+c2+c3))=c1+c2+c3 by clear * - h;omega,
       Nat.min_eq_right (show c3≤ c1+c2+c3 by omega),
       Nat.min_eq_right (show c2+c3≤ c1+c2+c3 by omega)]
     rcases le_total (f1 - 2 - (c1+c2+c3)) b1 with h1 | h1 <;>
       rcases le_total (f1 - 2 - (c1+c2+c3)) (b1+b2) with h2 | h2
     · rw [Nat.min_eq_left h1,Nat.min_eq_left h2];clear * - hf1 hf2 hs3 hCs h;omega
     · rw [Nat.min_eq_left h1,Nat.min_eq_right h2];clear * - hf1 hf2 hs3 hCs h h1 h2;omega
     · rw [Nat.min_eq_right h1,Nat.min_eq_left h2];omega
     · rw [Nat.min_eq_right h1,Nat.min_eq_right h2];clear * - hf1 hf2 hs3 hcard hBs hCs h;omega
   · rw [show f1 - 2 - (c1+c2+c3)=0 by clear * - h;omega,Nat.sub_zero];clear * -;omega

private lemma _c8 {f1 f2 s b1 b2 b3 c1 c2 c3 kb kc : ℕ}
   (hf1 : 4≤ f1) (hf2 : 4≤ f2) (hs3 : 3≤ s)
   (hcard : (b1+b2+b3)+(c1+c2+c3)+4=f1+f2)
   (hBs : b1+2 * b2+3 * b3+4=f1+f2+s)
   (hCs : c1+2 * c2+3 * c3+4=f1+f2+s)
   (hsum_k : kb+kc=f1 - 2) (hkc1 : 1≤ kc)
   (h1 : ¬ (f1 - 2≤ _l b1 b2 b3 kb))
   (h2 : ¬ (f1 - 2≤ _l c1 c2 c3 (kc - 1))) : False:=by
 simp only [_l] at h1 h2
 rcases le_total kb b3 with hb3' | hb3' <;> rcases le_total kb (b2+b3) with hb23' | hb23' <;>
   rcases le_total (kc - 1) c3 with hc3' | hc3' <;> rcases le_total (kc - 1) (c2+c3) with hc23' | hc23'
 all_goals
   try rw [Nat.min_eq_left hb3'] at h1
   try rw [Nat.min_eq_right hb3'] at h1
   try rw [Nat.min_eq_left hb23'] at h1
   try rw [Nat.min_eq_right hb23'] at h1
   try rw [Nat.min_eq_left hc3'] at h2
   try rw [Nat.min_eq_right hc3'] at h2
   try rw [Nat.min_eq_left hc23'] at h2
   try rw [Nat.min_eq_right hc23'] at h2
   omega

private lemma _c9 {f1 f2 s b1 b2 b3 c1 c2 c3 kb kc : ℕ}
   (hf1 : 4≤ f1) (hf2 : 4≤ f2) (hs3 : 3≤ s)
   (hcard : (b1+b2+b3)+(c1+c2+c3)+4=f1+f2)
   (hBs : b1+2 * b2+3 * b3+4=f1+f2+s)
   (hCs : c1+2 * c2+3 * c3+4=f1+f2+s)
   (hsum_k : kb+kc=f1 - 2) (hkbB : kb < b1+b2+b3) (_hkcC : kc≤ c1+c2+c3)
   (h1 : ¬ (_i c1 c2 c3 kc≤ f1+s - 2))
   (h2 : ¬ (_i b1 b2 b3 (kb+1)≤ f1+s - 2)) : False:=by
 simp only [_i] at h1 h2
 rcases le_total kc c1 with hc1' | hc1' <;> rcases le_total kc (c1+c2) with hc12' | hc12' <;>
   rcases le_total (kb+1) b1 with hb1' | hb1' <;> rcases le_total (kb+1) (b1+b2) with hb12' | hb12'
 all_goals
   try rw [Nat.min_eq_left hc1'] at h1
   try rw [Nat.min_eq_right hc1'] at h1
   try rw [Nat.min_eq_left hc12'] at h1
   try rw [Nat.min_eq_right hc12'] at h1
   try rw [Nat.min_eq_left hb1'] at h2
   try rw [Nat.min_eq_right hb1'] at h2
   try rw [Nat.min_eq_left hb12'] at h2
   try rw [Nat.min_eq_right hb12'] at h2
   omega

private lemma _bU {f1 f2 s b1 b2 b3 c1 c2 c3 : ℕ}
   (hf1 : 4≤ f1) (hf2 : 4≤ f2) (hs3 : 3≤ s)
   (hcard : (b1+b2+b3)+(c1+c2+c3)+4=f1+f2)
   (hBs : b1+2 * b2+3 * b3+4=f1+f2+s)
   (hCs : c1+2 * c2+3 * c3+4=f1+f2+s)
   (hnot_alleq : ¬ (b1=0∧b2=0∧c1=0∧c2=0)) :
   ∃ kb : ℕ,(f1 - 2) - (c1+c2+c3)≤ kb∧kb≤ min (b1+b2+b3) (f1 - 2) ∧
     f1 - 2≤ _l b1 b2 b3 kb ∧
     _i c1 c2 c3 ((f1 - 2) - kb)≤ f1+s - 2 ∧
     _i c1 c2 c3 ((f1 - 2) - kb)≤ _l b1 b2 b3 kb+2 ∧
     _i b1 b2 b3 kb≤ f1+s - 2 ∧
     f1 - 2≤ _l c1 c2 c3 ((f1 - 2) - kb) ∧
     _i b1 b2 b3 kb≤ _l c1 c2 c3 ((f1 - 2) - kb)+2:=by
 rcases _bG hf1 hf2 hs3 hcard hBs hCs with ⟨hlohi,hPhi,hQlo⟩;let K:=f1 - 2;let P₁ : ℕ → Prop:=fun kb => f1 - 2≤ _l b1 b2 b3 kb;let P₂ : ℕ → Prop:=fun kb => _i c1 c2 c3 (K - kb)≤ f1+s - 2;let P₃ : ℕ → Prop:=fun kb => _i c1 c2 c3 (K - kb)≤ _l b1 b2 b3 kb+2;let Q₁ : ℕ → Prop:=fun kb => _i b1 b2 b3 kb≤ f1+s - 2;let Q₂ : ℕ → Prop:=fun kb => f1 - 2≤ _l c1 c2 c3 (K - kb);let Q₃ : ℕ → Prop:=fun kb => _i b1 b2 b3 kb≤ _l c1 c2 c3 (K - kb)+2
 have hnojump : ∀ kb,(f1 - 2) - (c1+c2+c3)≤ kb→ kb < min (b1+b2+b3) (f1 - 2) →
     (¬ P₁ kb→ Q₁ (kb+1)∧Q₂ (kb+1)∧Q₃ (kb+1)) ∧
     (¬ P₂ kb→ Q₁ (kb+1)∧Q₂ (kb+1)∧Q₃ (kb+1)) ∧
     (¬ P₃ kb→ Q₁ (kb+1)∧Q₂ (kb+1)∧Q₃ (kb+1)):=by
   intro kb hlo hhi;have hkbB : kb < b1+b2+b3:=lt_of_lt_of_le hhi (Nat.min_le_left _ _);have hkbK : kb < f1 - 2:=lt_of_lt_of_le hhi (Nat.min_le_right _ _);obtain ⟨kc,hkc_eq⟩ : ∃ kc,kc=K - kb:=⟨_,rfl⟩
   have hsum_k : kb+kc=f1 - 2:=by clear * - hkc_eq hkbK;omega
   have hkcC : kc≤ c1+c2+c3:=by clear * - hkc_eq hlo;omega
   have hkc1 : 1≤ kc:=by clear * - hkc_eq hkbK;omega
   have hKnext : K - (kb+1)=kc - 1:=by clear * - hkc_eq hkbK;omega
   have hstep_b:=_af hkbB
   have hstep_c : _i c1 c2 c3 kc≤ _l c1 c2 c3 (kc - 1)+(if c1+c2=0 then 3 else 2):=by
     have h:=_af (n1:=c1) (n2:=c2) (n3:=c3) (k:=kc - 1) (by clear * - hkc1 hkcC;omega)
     rwa [show kc - 1+1=kc by clear * - hkc1;omega] at h
   have h12 : ¬ (¬ P₁ kb ∧ ¬ Q₂ (kb+1)):=fun ⟨h1,h2⟩ =>
     _c8 hf1 hf2 hs3 hcard hBs hCs hsum_k hkc1 h1 (by simpa only [Q₂,hKnext] using h2)
   have h21 : ¬ (¬ P₂ kb ∧ ¬ Q₁ (kb+1)):=fun ⟨h1,h2⟩ =>
     _c9 hf1 hf2 hs3 hcard hBs hCs hsum_k hkbB hkcC (by simpa only [P₂,← hkc_eq] using h1) h2
   have h33 : ¬ (¬ P₃ kb ∧ ¬ Q₃ (kb+1)):=by
     rintro ⟨h1,h2⟩;simp only [P₃,Q₃,hKnext,← hkc_eq] at h1 h2
     clear * - h1 h2 hstep_b hstep_c hnot_alleq;split_ifs at hstep_b hstep_c <;> omega
   refine ⟨fun h => ⟨by_contra fun hq => by simp only [P₁,Q₁] at h hq;split_ifs at hstep_b <;> clear * - h hq hstep_b hs3 <;> omega,
       by_contra fun hq => h12 ⟨h,hq⟩,
       by_contra fun hq => by
         by_cases hQ2 : Q₂ (kb+1)
         · simp only [P₁,Q₂,Q₃,hKnext] at h hq hQ2;split_ifs at hstep_b <;> clear * - h hq hQ2 hstep_b <;> omega
         · exact h12 ⟨h,hQ2⟩⟩,
     fun h => ⟨by_contra fun hq => h21 ⟨h,hq⟩,
       by_contra fun hq => by simp only [P₂,Q₂,hKnext,← hkc_eq] at h hq;split_ifs at hstep_c <;> clear * - h hq hstep_c hs3 <;> omega,
       by_contra fun hq => by
         by_cases hQ1 : Q₁ (kb+1)
         · simp only [P₂,Q₁,Q₃,hKnext,← hkc_eq] at h hq hQ1;split_ifs at hstep_c <;> clear * - h hq hQ1 hstep_c <;> omega
         · exact h21 ⟨h,hQ1⟩⟩,
     fun h => ⟨by_contra fun hq => by
         by_cases hP2 : P₂ kb
         · simp only [P₂,P₃,Q₁] at h hq hP2;split_ifs at hstep_b <;> clear * - h hq hP2 hstep_b <;> omega
         · exact h21 ⟨hP2,hq⟩,
       by_contra fun hq => by
         by_cases hP1 : P₁ kb
         · simp only [P₁,P₃,Q₂,hKnext,← hkc_eq] at h hq hP1;split_ifs at hstep_c <;> clear * - h hq hP1 hstep_c <;> omega
         · exact h12 ⟨hP1,hq⟩,
       by_contra fun hq => h33 ⟨h,hq⟩⟩⟩
 exact _bf hlohi P₁ P₂ P₃ Q₁ Q₂ Q₃ hPhi hQlo hnojump

private lemma _bF {d p q s b1 b2 b3 c1 c2 c3 : ℕ}
   (hp4 : 4≤ p) (hq5 : 5≤ q) (_hpq : p≤ q) (hs3 : 3≤ s) (hd_eq : p+q+s=d)
   (hcard : (b1+b2+b3)+(c1+c2+c3)+4=p+q)
   (hBs : b1+2 * b2+3 * b3+4=d) (hCs : c1+2 * c2+3 * c3+4=d)
   (hnot_odd13 : ¬ (b2=0∧c2=0∧Odd p∧Odd q))
   (hnot_alleq : ¬ (b1=0∧b2=0∧c1=0∧c2=0))
   (hnot_all2_b : ¬ (b1=0∧b3=0))
   (hnot_all2_c : ¬ (c1=0∧c3=0)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=3::ₘ1::ₘ(Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3) ∧
     fullCycleType z=3::ₘ1::ₘ(Multiset.replicate c1 1+Multiset.replicate c2 2+Multiset.replicate c3 3) ∧
     x * y * z=1∧Transitive x y z:=by
 have hmain : ∀ f1 f2 : ℕ,4≤ f1→ 4≤ f2→ f1+f2=p+q →
     (b2=0→ c2=0→ f1 % 2=0) →
     ∃ x y z : Perm (Fin d),
       fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
       fullCycleType y=3::ₘ1::ₘ(Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3) ∧
       fullCycleType z=3::ₘ1::ₘ(Multiset.replicate c1 1+Multiset.replicate c2 2+Multiset.replicate c3 3) ∧
       x * y * z=1∧Transitive x y z:=by
   intro f1 f2 hf1 hf2 hsum hpar_f1;set B:=b1+b2+b3;set C:=c1+c2+c3;set K:=f1 - 2
   rcases _bU (b1:=b1) (b2:=b2) (b3:=b3) (c1:=c1) (c2:=c2) (c3:=c3)
       hf1 hf2 hs3 (by clear * - hcard hsum;omega) (by clear * - hBs hd_eq hsum;omega)
       (by clear * - hCs hd_eq hsum;omega) hnot_alleq with
     ⟨kb,hkb_lo,hkb_hi,hP1,hP2,hP3,hQ1,hQ2,hQ3⟩
   have hkb_le_B : kb≤ B:=le_trans hkb_hi (Nat.min_le_left _ _);set kc:=K - kb
   have hkc_le_C : kc≤ C:=by clear * - hkb_lo;omega
   have hkb_kc : kb+kc=K:=by have:=le_trans hkb_hi (Nat.min_le_right _ _);clear * - this;omega
   have hkb_pos : 1≤ kb:=by
     by_contra h0;have : kb=0:=by omega
     simp only [this,_l] at hP1;clear * - hP1 hf1;omega
   have hkc_pos : 1≤ kc:=by
     by_contra h0;have : kc=0:=by omega
     simp only [this,_l] at hQ2;clear * - hQ2 hf1;omega
   have hkb_lt_B : kb < B:=by
     by_contra hge;have hkeq : kb=B:=by omega
     simp only [hkeq,B,_i] at hQ1
     rw [Nat.min_eq_right (show b1≤ b1+b2+b3 by omega),
       Nat.min_eq_right (show b1+b2≤ b1+b2+b3 by omega)] at hQ1
     clear * - hQ1 hBs hd_eq hsum hf1 hf2;omega
   have hkc_lt_C : kc < C:=by
     by_contra hge;have hkeq : kc=C:=by omega
     simp only [hkeq,C,_i] at hP2
     rw [Nat.min_eq_right (show c1≤ c1+c2+c3 by omega),
       Nat.min_eq_right (show c1+c2≤ c1+c2+c3 by omega)] at hP2
     clear * - hP2 hCs hd_eq hsum hf1 hf2;omega
   have hmb_le_Mb : _i b1 b2 b3 kb≤ _l b1 b2 b3 kb:=_ay hkb_le_B;have hmc_le_Mc : _i c1 c2 c3 kc≤ _l c1 c2 c3 kc:=_ay hkc_le_C
   have hfin_pair : ∀ sb sc : ℕ,
       _i b1 b2 b3 kb≤ sb→ sb≤ _l b1 b2 b3 kb→ (1≤ b2∨(sb - kb) % 2=0) →
       _i c1 c2 c3 kc≤ sc→ sc≤ _l c1 c2 c3 kc→ (1≤ c2∨(sc - kc) % 2=0) →
       ((sb=sc∧f1 - 2≤ sb∧sb≤ f1+s - 2) ∨
        (sc=sb+2∧f1 - 3≤ sb∧sb≤ f1+s - 3) ∨
        (sb=sc+2∧f1 - 3≤ sc∧sc≤ f1+s - 3)) →
       ∃ x y z : Perm (Fin d),
         fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
         fullCycleType y=3::ₘ1::ₘ(Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3) ∧
         fullCycleType z=3::ₘ1::ₘ(Multiset.replicate c1 1+Multiset.replicate c2 2+Multiset.replicate c3 3) ∧
         x * y * z=1∧Transitive x y z:=by
     intro sb sc hsb1 hsb2 hpb hsc1 hsc2 hpc hrel;rcases _aV hkb_le_B hsb1 hsb2 hpb with ⟨a1,a2,a3,ha1,ha2,ha3,hac,has⟩;rcases _aV hkc_le_C hsc1 hsc2 hpc with ⟨e1,e2,e3,he1,he2,he3,hec,hes⟩
     have hcard' : (b1+b2+b3)+(c1+c2+c3)+4=f1+f2:=by clear * - hcard hsum;omega
     have hd_eq' : f1+f2+s=d:=by clear * - hd_eq hsum;omega
     rcases hrel with ⟨heq,hlo',hhi'⟩ | ⟨h2,hlo',hhi'⟩ | ⟨h2,hlo',hhi'⟩
     · exact _a2 (f1:=f1) (f2:=f2) (bo:=1) (co:=0) (w1:=1) (v1:=2)
         (by clear * - hf1;omega) (by clear * - hf2;omega) hd_eq' hcard' hBs hCs
         ha1 ha2 ha3 he1 he2 he3 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
         (by clear * - hac hec hkb_kc hf1;omega) (by clear * - has hes heq;omega)
         (by clear * - has hlo' hf1;omega) (by clear * - has hhi' hd_eq' hf1 hs3;omega)
     · exact _a2 (f1:=f1) (f2:=f2) (bo:=1) (co:=0) (w1:=2) (v1:=1)
         (by clear * - hf1;omega) (by clear * - hf2;omega) hd_eq' hcard' hBs hCs
         ha1 ha2 ha3 he1 he2 he3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
         (by clear * - hac hec hkb_kc hf1;omega) (by clear * - has hes h2;omega)
         (by clear * - has hlo' hf1;omega) (by clear * - has hhi' hd_eq' hf1 hs3;omega)
     · exact _a2 (f1:=f1) (f2:=f2) (bo:=0) (co:=1) (w1:=1) (v1:=2)
         (by clear * - hf1;omega) (by clear * - hf2;omega) hd_eq' hcard' hBs hCs
         ha1 ha2 ha3 he1 he2 he3 (Or.inr (Or.inl ⟨rfl,rfl⟩)) (Or.inl ⟨rfl,rfl⟩)
         (by clear * - hac hec hkb_kc hf1;omega) (by clear * - has hes h2;omega)
         (by clear * - has h2 hlo' hf1;omega) (by clear * - has h2 hhi' hd_eq' hf1 hs3;omega)
   by_cases hb2_pos : 1≤ b2
   · have hmb_lt : _i b1 b2 b3 kb < _l b1 b2 b3 kb :=
       _a5 hb2_pos hkb_pos hkb_lt_B hnot_all2_b
     by_cases hc2_pos : 1≤ c2
     · set mb:=_i b1 b2 b3 kb;set Mb:=_l b1 b2 b3 kb;set mc:=_i c1 c2 c3 kc;set Mc:=_l c1 c2 c3 kc;set L:=max mb (f1 - 2);set R:=min Mb (f1+s - 2)
       by_cases hov : mc≤ R∧L≤ Mc
       · set t:=max mc L
         exact hfin_pair t t (by simp only [t,L];clear * -;omega) (by simp only [t,R] at hov ⊢;clear * - hov hP1 hQ1 hmb_le_Mb;omega)
           (Or.inl hb2_pos) (le_max_left _ _) (by simp only [t] at hov ⊢;clear * - hov hmc_le_Mc;omega) (Or.inl hc2_pos)
           (Or.inl ⟨rfl,by simp only [t,L];clear * -;omega,by simp only [t,R] at hov ⊢;clear * - hov hP1 hQ1 hmb_le_Mb;omega⟩)
       · by_cases hR : R < mc
         · have hR_eq : R=Mb:=by simp only [R] at hR ⊢;clear * - hR hP2;omega
           by_cases h2 : mc=Mb+2
           · exact hfin_pair Mb mc hmb_le_Mb le_rfl (Or.inl hb2_pos) le_rfl hmc_le_Mc
               (Or.inl hc2_pos) (Or.inr (Or.inl ⟨h2,by clear * - hP1 hf1;omega,by clear * - h2 hP2 hf1 hs3;omega⟩))
           · exact hfin_pair (Mb - 1) mc (by clear * - hmb_lt;omega) (by clear * -;omega) (Or.inl hb2_pos) le_rfl hmc_le_Mc
               (Or.inl hc2_pos) (Or.inr (Or.inl ⟨by clear * - hR hR_eq hP3 h2 hmb_lt;omega,by clear * - hP1 hf1;omega,by clear * - hR hR_eq hP2 hP3 hf1 hs3;omega⟩))
         · have hL_eq : L=mb:=by simp only [L] at hov hR ⊢;clear * - hov hR hQ2;omega
           by_cases h2 : mb=Mc+2
           · exact hfin_pair mb Mc le_rfl hmb_le_Mb (Or.inl hb2_pos) hmc_le_Mc le_rfl
               (Or.inl hc2_pos) (Or.inr (Or.inr ⟨h2,by clear * - hQ2 hf1;omega,by clear * - h2 hQ1 hf1 hs3;omega⟩))
           · exact hfin_pair (mb+1) Mc (by clear * -;omega) (by clear * - hmb_lt;omega) (Or.inl hb2_pos) hmc_le_Mc le_rfl
               (Or.inl hc2_pos) (Or.inr (Or.inr ⟨by clear * - hov hR hL_eq hQ3 h2;omega,by clear * - hQ2 hf1;omega,by clear * - hov hR hL_eq hQ1 hQ3 hf1 hs3;omega⟩))
     · have hc2_0 : c2=0:=by omega
       have hpar_c:=_K c1 c3 kc;rw [← hc2_0] at hpar_c
       rcases _aR hf1 hs3 hmb_le_Mb hmc_le_Mc hP1 hP2 hP3 hQ1 hQ2 hQ3
         hpar_c.1 (Or.inl hmb_lt) with ⟨sb,sc,h1,h2,h3,h4,hpar_sc,hrel⟩
       exact hfin_pair sb sc h1 h2 (Or.inl hb2_pos) h3 h4 (Or.inr (by clear * - hpar_sc hpar_c;omega)) hrel
   · have hb2_0 : b2=0:=by omega
     have hpar_b:=_K b1 b3 kb;rw [← hb2_0] at hpar_b
     by_cases hc2_pos : 1≤ c2
     · have hmc_lt : _i c1 c2 c3 kc < _l c1 c2 c3 kc :=
         _a5 hc2_pos hkc_pos hkc_lt_C hnot_all2_c
       rcases _aR hf1 hs3 hmc_le_Mc hmb_le_Mb hQ2 hQ1 hQ3 hP2 hP1 hP3
         hpar_b.1 (Or.inl hmc_lt) with ⟨sc,sb,h1,h2,h3,h4,hpar_sb,hrel⟩
       refine hfin_pair sb sc h3 h4 (Or.inr (by clear * - hpar_sb hpar_b;omega)) h1 h2 (Or.inl hc2_pos) ?_
       rcases hrel with ⟨heq,ha,hb⟩ | ⟨h2,ha,hb⟩ | ⟨h2,ha,hb⟩
       · exact Or.inl ⟨heq.symm,heq ▸ ha,heq ▸ hb⟩
       · exact Or.inr (Or.inr ⟨h2,ha,hb⟩)
       · exact Or.inr (Or.inl ⟨h2,ha,hb⟩)
     · have hc2_0 : c2=0:=by omega
       have hf1_ev : f1 % 2=0:=hpar_f1 hb2_0 hc2_0;have hpar_c:=_K c1 c3 kc;rw [← hc2_0] at hpar_c
       rcases _aR hf1 hs3 hmb_le_Mb hmc_le_Mc hP1 hP2 hP3 hQ1 hQ2 hQ3
         hpar_c.1 (Or.inr ⟨by clear * - hpar_b hpar_c hkb_kc hf1 hf1_ev;omega,
           by clear * - hpar_b hpar_c hkb_kc hf1 hf1_ev;omega⟩) with ⟨sb,sc,h1,h2,h3,h4,hpar_sc,hrel⟩
       exact hfin_pair sb sc h1 h2 (Or.inr (by clear * - hpar_b hpar_c hpar_sc hkb_kc hf1 hf1_ev hrel;rcases hrel with ⟨heq,_,_⟩ | ⟨h2',_,_⟩ | ⟨h2',_,_⟩ <;> omega))
         h3 h4 (Or.inr (by clear * - hpar_sc hpar_c;omega)) hrel
 by_cases hswap : b2=0∧c2=0∧q % 2=1
 · have hp_ev : p % 2=0:=by
     by_contra hodd;exact hnot_odd13 ⟨hswap.1,hswap.2.1,Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr hswap.2.2⟩
   exact hmain p q hp4 (by omega) rfl (fun _ _ => hp_ev)
 · rcases hmain q p (by omega) hp4 (by omega) (fun hb2 hc2 => by omega) with
     ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩

private lemma _c1 {d p q s : ℕ} {B C : Multiset ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hpq : p≤ q) (hs3 : 3≤ s) (hd_eq : p+q+s=d)
   (hB_pos : ∀ x ∈ B,1≤ x) (hC_pos : ∀ y ∈ C,1≤ y)
   (hB_le3 : ∀ x ∈ B,x≤ 3) (hC_le3 : ∀ y ∈ C,y≤ 3)
   (hB3 : 3 ∈ B) (hC3 : 3 ∈ C) (hB1 : 1 ∈ B) (hC1 : 1 ∈ C)
   (hB5 : 5≤ B.card) (hC5 : 5≤ C.card)
   (hBC_card : B.card+C.card=p+q)
   (hB_sum : B.sum=d) (hC_sum : C.sum=d)
   (hnot_alleq : ¬ (B.count 3=B.card - 1∧C.count 3=C.card - 1)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 by_cases hp3_eq : p=3
 · subst hp3_eq
   exact _bQ hq5 hs3 hd_eq hB_pos hC_pos hB_le3 hC_le3 hB3 hC3 hB1 hC1
     hB5 hC5 hBC_card hB_sum hC_sum
 · have hp4 : 4≤ p:=by omega
   have hBcs:=_al (fun x hx => by have:=hB_pos x hx;omega) hB_le3
   have hCcs:=_al (fun y hy => by have:=hC_pos y hy;omega) hC_le3
   have hB_eq123:=_aG (fun x hx => by have:=hB_pos x hx;omega) hB_le3
   have hC_eq123:=_aG (fun y hy => by have:=hC_pos y hy;omega) hC_le3
   set b1:=B.count 1 - 1;set b2:=B.count 2;set b3:=B.count 3 - 1;set c1:=C.count 1 - 1;set c2:=C.count 2;set c3:=C.count 3 - 1;have hB1_pos : 1≤ B.count 1:=count_pos.mpr hB1;have hB3_pos : 1≤ B.count 3:=count_pos.mpr hB3;have hC1_pos : 1≤ C.count 1:=count_pos.mpr hC1;have hC3_pos : 1≤ C.count 3:=count_pos.mpr hC3
   have hB_decomp : B=3::ₘ1::ₘ(Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3):=by
     rw [hB_eq123,show B.count 1=b1+1 by omega,show B.count 3=b3+1 by omega,
       replicate_succ,replicate_succ]
     simp only [← singleton_add];abel
   have hC_decomp : C=3::ₘ1::ₘ(Multiset.replicate c1 1+Multiset.replicate c2 2+Multiset.replicate c3 3):=by
     rw [hC_eq123,show C.count 1=c1+1 by omega,show C.count 3=c3+1 by omega,
       replicate_succ,replicate_succ]
     simp only [← singleton_add];abel
   by_cases hodd13 : b2=0∧c2=0∧Odd p∧Odd q
   · rcases hodd13 with ⟨hb2_0,hc2_0,hp_odd,hq_odd⟩
     have hp5 : 5≤ p:=by rcases hp_odd with ⟨t,rfl⟩;omega
     have hB_13 : B=Multiset.replicate (B.count 3) 3+Multiset.replicate (B.count 1) 1:=by
       conv_lhs => rw [hB_eq123]
       rw [hb2_0,replicate_zero,add_zero,add_comm]
     have hC_13 : C=Multiset.replicate (C.count 3) 3+Multiset.replicate (C.count 1) 1:=by
       conv_lhs => rw [hC_eq123]
       rw [hc2_0,replicate_zero,add_zero,add_comm]
     rw [hB_13,hC_13]
     exact _bB hp5 hpq hs3 hd_eq hp_odd hq_odd (by omega) (by omega)
       hB1_pos hC1_pos (by omega) (by omega) (by omega)
   · by_cases hall2_c : c1=0∧c3=0
     · rcases hall2_c with ⟨hc1_0,hc3_0⟩;rw [hB_decomp,hC_decomp,hc1_0,hc3_0]
       exact _b8 hp4 hq5 hpq hs3 hd_eq (by omega) (by omega) (by omega)
     · by_cases hall2_b : b1=0∧b3=0
       · rcases hall2_b with ⟨hb1_0,hb3_0⟩;rw [hB_decomp,hC_decomp,hb1_0,hb3_0]
         exact _ak
           (_b8 hp4 hq5 hpq hs3 hd_eq (by omega) (by omega) (by omega))
       · rw [hB_decomp,hC_decomp]
         exact _bF hp4 hq5 hpq hs3 hd_eq (by omega) (by omega) (by omega)
           hodd13 (by intro ⟨h1,h2,h3,h4⟩;exact hnot_alleq ⟨by omega,by omega⟩)
           hall2_b hall2_c

private lemma _aE {d p q s : ℕ} {B C : Multiset ℕ}
   (hp3 : 3≤ p) (hq5 : 5≤ q) (hpq : p≤ q) (hs3 : 3≤ s) (hd_eq : p+q+s=d)
   (hB : Branch d B) (hC : Branch d C)
   (hB5 : 5≤ B.card) (hC5 : 5≤ C.card) (hBC_card : B.card+C.card=p+q)
   (hB1 : 1 ∈ B) (hC1 : 1 ∈ C)
   (hB3 : ∃ x ∈ B,3≤ x) (hC3 : ∃ y ∈ C,3≤ y)
   (hrB2 : 2≤ (B.filter (2≤ ·)).card) (hrC2 : 2≤ (C.filter (2≤ ·)).card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=B∧fullCycleType z=C ∧
     x * y * z=1∧Transitive x y z:=by
 have hB_pos : ∀ x ∈ B,1≤ x:=fun x hx => by have:=hB.1 x hx;omega
 have hC_pos : ∀ y ∈ C,1≤ y:=fun y hy => by have:=hC.1 y hy;omega
 rcases _ae (_W hB1) with ⟨w,hwB,hw_max⟩;rcases _ae (_W hC1) with ⟨v,hvC,hv_max⟩
 have hw3 : 3≤ w:=by rcases hB3 with ⟨x,hx,hx3⟩;exact le_trans hx3 (hw_max x hx)
 have hv3 : 3≤ v:=by rcases hC3 with ⟨y,hy,hy3⟩;exact le_trans hy3 (hv_max y hy)
 have halleq_case : B.count w=B.card - 1→ C.count v=C.card - 1 →
     ∃ x y z : Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=B∧fullCycleType z=C ∧
       x * y * z=1∧Transitive x y z:=by
   intro hBcnt hCcnt
   have hB_eq : B=1::ₘMultiset.replicate (B.card - 1) w:=by
     have hsub : Multiset.replicate (B.card - 1) w≤ B :=
       Multiset.le_iff_count.mpr (fun a => by
         rw [count_replicate];split_ifs with h
         · subst h;omega
         · exact Nat.zero_le _)
     have hcard1 : (B - Multiset.replicate (B.card - 1) w).card=1:=by
       rw [Multiset.card_sub hsub,card_replicate];omega
     have h1mem : 1 ∈ B - Multiset.replicate (B.card - 1) w:=by
       rw [← count_pos,Multiset.count_sub,count_replicate,if_neg (by omega),Nat.sub_zero]
       exact count_pos.mpr hB1
     rcases card_eq_one.mp hcard1 with ⟨u,hu⟩
     have hu1 : u=1:=by rw [hu,Multiset.mem_singleton] at h1mem;exact h1mem.symm
     have hadd:=Multiset.sub_add_cancel hsub;rw [hu,hu1,singleton_add] at hadd;exact hadd.symm
   have hC_eq : C=1::ₘMultiset.replicate (C.card - 1) v:=by
     have hsub : Multiset.replicate (C.card - 1) v≤ C :=
       Multiset.le_iff_count.mpr (fun a => by
         rw [count_replicate];split_ifs with h
         · subst h;omega
         · exact Nat.zero_le _)
     have hcard1 : (C - Multiset.replicate (C.card - 1) v).card=1:=by
       rw [Multiset.card_sub hsub,card_replicate];omega
     have h1mem : 1 ∈ C - Multiset.replicate (C.card - 1) v:=by
       rw [← count_pos,Multiset.count_sub,count_replicate,if_neg (by omega),Nat.sub_zero]
       exact count_pos.mpr hC1
     rcases card_eq_one.mp hcard1 with ⟨u,hu⟩
     have hu1 : u=1:=by rw [hu,Multiset.mem_singleton] at h1mem;exact h1mem.symm
     have hadd:=Multiset.sub_add_cancel hsub;rw [hu,hu1,singleton_add] at hadd;exact hadd.symm
   have hdm : (B.card - 1) * w+1=d:=by
     have:=congrArg Multiset.sum hB_eq;rw [hB.2.1] at this;simp at this;omega
   have hdn : (C.card - 1) * v+1=d:=by
     have:=congrArg Multiset.sum hC_eq;rw [hC.2.1] at this;simp at this;omega
   rw [hB_eq,hC_eq]
   by_cases hwv : v≤ w
   · exact _b7 hp3 hq5 hd_eq hwv hv3 (by omega) hdm hdn
   · exact _ak (_b7 hp3 hq5 hd_eq (by omega) hw3 (by omega) hdn hdm)
 by_cases halleq : B.count w=B.card - 1∧C.count v=C.card - 1
 · exact halleq_case halleq.1 halleq.2
 · by_cases hwv6 : w=3∧v=3
   · rcases hwv6 with ⟨rfl,rfl⟩
     exact _c1 hp3 hq5 hpq hs3 hd_eq hB_pos hC_pos hw_max hv_max
       hwB hvC hB1 hC1 hB5 hC5 hBC_card hB.2.1 hC.2.1 halleq
   · have hwv7 : 7≤ w+v:=by omega
     have hnot_eq : (∃ x ∈ (B.erase w).erase 1,x < w)∨(∃ y ∈ (C.erase v).erase 1,y < v):=by
       by_contra hnone
       push Not at hnone;rcases hnone with ⟨hallB,hallC⟩
       have hallB' : ∀ x ∈ (B.erase w).erase 1,x=w:=fun x hx =>
         le_antisymm (hw_max x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))) (hallB x hx)
       have hallC' : ∀ y ∈ (C.erase v).erase 1,y=v:=fun y hy =>
         le_antisymm (hv_max y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy))) (hallC y hy)
       apply halleq;constructor
       · have h1B' : 1 ∈ B.erase w:=(mem_erase_of_ne (by omega)).mpr hB1
         have hBeq : B=w::ₘ1::ₘ(B.erase w).erase 1:=by
           rw [cons_erase h1B',cons_erase hwB]
         have hrep:=_aq hallB'
         have hc : ((B.erase w).erase 1).card=B.card - 2:=by
           have:=congrArg Multiset.card hBeq;simp only [card_cons] at this;omega
         conv_lhs => rw [hBeq,hrep,hc]
         rw [Multiset.count_cons_self,Multiset.count_cons_of_ne (by omega),
           Multiset.count_replicate_self];omega
       · have h1C' : 1 ∈ C.erase v:=(mem_erase_of_ne (by omega)).mpr hC1
         have hCeq : C=v::ₘ1::ₘ(C.erase v).erase 1:=by
           rw [cons_erase h1C',cons_erase hvC]
         have hrep:=_aq hallC'
         have hc : ((C.erase v).erase 1).card=C.card - 2:=by
           have:=congrArg Multiset.card hCeq;simp only [card_cons] at this;omega
         conv_lhs => rw [hCeq,hrep,hc]
         rw [Multiset.count_cons_self,Multiset.count_cons_of_ne (by omega),
           Multiset.count_replicate_self];omega
     exact _bg hp3 hq5 hpq (by omega) hd_eq hB hC
       hBC_card (by omega) (by omega) hB1 hC1 hwB hw_max hw3 hvC hv_max hv3 hwv7
       hrB2 hrC2 hnot_eq

private lemma solution_main :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2:=by
 intro d _hd10 a b c ha hb hc _ha4 hab hbc hcard _hcd hra4 hrb2 hrc2 hror h2nb h2nc
   h1a h1b h1c ha3 hb3 hc3 _ _ _ _
 have ha5 : 5≤ a.card:=by
   have hsplit:=Multiset.filter_add_not (2≤ ·) a
   have h1mem : 1 ∈ a.filter (fun x => ¬ 2≤ x):=Multiset.mem_filter.mpr ⟨h1a,by omega⟩
   have h1card : 1≤ (a.filter (fun x => ¬ 2≤ x)).card :=
     Multiset.card_pos.mpr (_W h1mem)
   have:=congrArg Multiset.card hsplit;rw [card_add] at this;omega
 have hb5 : 5≤ b.card:=le_trans ha5 hab;have hc5 : 5≤ c.card:=le_trans hb5 hbc;rcases hror with hrb_eq | hrc_eq
 · have h2nb' : 2 ∉ b:=h2nb hrb_eq;rcases _c3 hb hrb_eq with ⟨p,q,hp2,hpq,hb_eq⟩
   have hp3 : 3≤ p:=by
     have hp_mem : p ∈ b:=by rw [hb_eq];exact Multiset.mem_cons_self _ _
     by_contra hlt;have hp_eq2 : p=2:=by omega
     subst hp_eq2;exact h2nb' hp_mem
   set s:=b.count 1
   have hb_card : b.card=s+2:=by
     have:=congrArg Multiset.card hb_eq;simp only [card_cons,card_replicate] at this;omega
   have hs3 : 3≤ s:=by omega
   have hd_eq : p+q+s=d:=by
     have:=congrArg Multiset.sum hb_eq;rw [hb.2.1] at this;simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at this;omega
   have hac_card : c.card+a.card=p+q:=by omega
   have hq5 : 5≤ q:=by omega
   have hres:=_aE hp3 hq5 hpq hs3 hd_eq hc ha hc5 ha5 hac_card
     h1c h1a hc3 ha3 hrc2 (by omega)
   rw [← hb_eq] at hres;exact _aI (_aI hres)
 · have h2nc' : 2 ∉ c:=h2nc hrc_eq;rcases _c3 hc hrc_eq with ⟨p,q,hp2,hpq,hc_eq⟩
   have hp3 : 3≤ p:=by
     have hp_mem : p ∈ c:=by rw [hc_eq];exact Multiset.mem_cons_self _ _
     by_contra hlt;have hp_eq2 : p=2:=by omega
     subst hp_eq2;exact h2nc' hp_mem
   set s:=c.count 1
   have hc_card : c.card=s+2:=by
     have:=congrArg Multiset.card hc_eq;simp only [card_cons,card_replicate] at this;omega
   have hs3 : 3≤ s:=by omega
   have hd_eq : p+q+s=d:=by
     have:=congrArg Multiset.sum hc_eq;rw [hc.2.1] at this;simp only [Multiset.sum_cons,sum_replicate,smul_eq_mul,mul_one] at this;omega
   have hab_card : a.card+b.card=p+q:=by omega
   have hq5 : 5≤ q:=by omega
   have hres:=_aE hp3 hq5 hpq hs3 hd_eq ha hb ha5 hb5 hab_card
     h1a h1b ha3 hb3 (by omega) hrb2
   rw [← hc_eq] at hres;exact _aI hres

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 :=
 OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2.solution_main
