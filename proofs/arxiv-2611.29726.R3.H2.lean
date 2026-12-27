import OMAReductions.R_arxiv_2611_29726_R3
import Mathlib

/-
Step H2 of 4 of the reduction arxiv-2611.29726.R3. About the reduction and its four steps together:
This proves the formal statement as written (Schrijver's bound, Conjecture B of arXiv 2611.29726, proved by J. Wang,
Zenodo 10.5281/zenodo.25162974, CC BY 4.0). It does not address the c_d conjecture described in the site's problem text.

Ported from the Lean 4 archive "Schrijver" by Jianfeng Wang, version 1.0.0,
https://doi.org/10.5281/zenodo.25162974,
https://github.com/yukiiqwq245/Math/tree/29ad0b81f62f2312db6718788caa52daaf7c6e17/Schrijver
Licence: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Changes: only the declarations this step uses, joined in one file, names shortened, the
score-table certificates replaced by a verified counting recursion, and a bridge to the
statement of the reduction added.
-/
noncomputable section
noncomputable section
open Finset
open scoped Classical
namespace ab
variable {V W : Type} [Fintype V] [Fintype W]
def bk (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)
def deg (G : SimpleGraph V) (v : V) : ℕ := (bk G v).card
@[simp] lemma aC {G : SimpleGraph V} {v w : V} : w ∈ bk G v ↔ G.Adj v w := by
 simp [bk]
lemma lb (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
  deg G v = G.degree v := by
 have h : bk G v = G.neighborFinset v := by ext; simp
 rw [deg, h, G.card_neighborFinset_eq_degree]
structure av (G : SimpleGraph V) (p : V → Finset V) : Prop where
 cover : ∀ v w, G.Adj v w ↔ w ∈ p v ∨ v ∈ p w
 disjoint : ∀ v w, w ∈ p v → v ∉ p w
def Balanced (G : SimpleGraph V) (p : V → Finset V) : Prop :=
 ∀ v, 2 * (p v).card = deg G v
abbrev EO (G : SimpleGraph V) := {p : V → Finset V // av G p ∧ Balanced G p}
def epsilon (G : SimpleGraph V) : ℕ := Nat.card (EO G)
lemma cI (G : SimpleGraph V) [Fintype (EO G)] : epsilon G = Fintype.card (EO G) :=
 Nat.card_eq_fintype_card
def K (n : ℕ) : SimpleGraph (Fin n) := ⊤
def ar (n : ℕ) : ℕ := epsilon (K n)
def ag (G : SimpleGraph V) : Prop := ∀ v, Even (deg G v)
variable {G : SimpleGraph V} {p : V → Finset V} {i j : V}
omit [Fintype V] in
lemma av.adj (h : av G p) (hx : j ∈ p i) : G.Adj i j :=
 (h.cover i j).2 (Or.inl hx)
omit [Fintype V] in
lemma av.reverse (h : av G p) (e : G.Adj i j) :
  j ∈ p i ↔ i ∉ p j :=
 ⟨h.disjoint i j, fun h0 => ((h.cover i j).1 e).resolve_right h0⟩
lemma av.sub (h : av G p) (i : V) : p i ⊆ bk G i :=
 fun _ hj => aC.mpr (h.adj hj)
lemma gX (v : V) : deg (⊤ : SimpleGraph V) v = Fintype.card V - 1 := by
 have h : bk (⊤ : SimpleGraph V) v = univ.erase v := by
  ext w
  simp [SimpleGraph.top_adj, ne_comm]
 simp [deg, h]
@[simp] lemma xt {n : ℕ} (v : Fin n) : deg (K n) v = n-1 := by
 simp [K, gX]
lemma xc (G : SimpleGraph V) (v : V) : deg G v < Fintype.card V := by
 rw [lb]
 exact G.degree_lt_card_verts v
end ab
end
namespace ab.aw
open Real Finset
open scoped Classical
variable {V : Type} {S T : Finset V} {p : V → V} {i j : V}
structure aB (S : Finset V) (p : V → V) : Prop where
 inv : Function.Involutive p
 move : ∀ x, p x ≠ x ↔ x ∈ S
def au (p : V → V) (T : Finset V) : Prop := ∀ x, p x ∈ T ↔ x ∈ T
lemma aB.fL (h : aB S p) (hi : i ∉ S) : p i = i := by
 by_contra e
 exact hi ((h.move i).mp e)
lemma aB.cU (h : aB S p) : au p S := by
 intro i
 rw [← h.move,← h.move,h.inv,ne_comm]
lemma aB.bY (h : aB S p) (hi : i ∈ S) : p i ∈ S := (h.cU _).2 hi
lemma aB.other (h : aB S p) (hi : i ∈ S) : p i ∈ S.erase i :=
 mem_erase.mpr ⟨(h.move _).mpr hi,h.bY hi⟩
lemma au.diff {A B : Finset V} (ha : au p A) (hb : au p B) :
  au p (A \ B) := by
 intro i
 simp only [mem_sdiff,ha i,hb i]
lemma au.union {A B : Finset V} (ha : au p A) (hb : au p B) :
  au p (A ∪ B) := by
 intro i
 simp only [mem_union,ha i,hb i]
def jj (A : Finset V) (p : V → V) (i : V) := if i ∈ A then p i else i
def join (A : Finset V) (p q : V → V) (i : V) := if i ∈ A then p i else q i
lemma aB.restrict (h : aB S p) (ht : T ⊆ S) (hs : au p T) :
  aB T (jj T p) := by
 constructor
 ·intro i
  by_cases hi : i ∈ T
  ·simp only [jj,if_pos hi,if_pos ((hs _).mpr hi),h.inv i]
  ·simp [jj,hi]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [jj,hi,(h.move i).mpr (ht hi)]
  ·simp [jj,hi]
lemma ip {q : V → V} (ht : T ⊆ S) (hp : aB T p) (hq : aB (S \ T) q) :
  aB S (join T p q) ∧ au (join T p q) T := by
 have hn {i : V} (hi : i ∉ T) : q i ∉ T := by
  by_cases hs : i ∈ S
  ·exact (mem_sdiff.mp (hq.bY (mem_sdiff.mpr ⟨hs,hi⟩))).2
  ·rwa [hq.fL (fun h => hs (mem_sdiff.mp h).1)]
 refine ⟨⟨?_,?_⟩,?_⟩
 ·intro i
  by_cases hi : i ∈ T
  ·simp only [join,if_pos hi,if_pos (hp.bY hi),hp.inv i]
  ·simp only [join,if_neg hi,if_neg (hn hi),hq.inv i]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [join,hi,ht hi,(hp.move i).mpr hi]
  ·simp [join,hi,hq.move]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [join,hi,hp.bY hi]
  ·simp [join,hi,hn hi]
variable [Fintype V]
def all (S : Finset V) := univ.filter (aB S)
def keep (S A : Finset V) := (all S).filter fun p => au p A
@[simp] lemma cD : p ∈ all S ↔ aB S p := by simp [all]
@[simp] lemma fN : p ∈ keep S T ↔ aB S p ∧ au p T := by simp [keep]
lemma om (ht : T ⊆ S) (f : (V → V) → ℝ) :
  ∑ p ∈ keep S T, f p =
   ∑ x ∈ all T ×ˢ all (S \ T), f (join T x.1 x.2) := by
 symm
 apply sum_bij' (fun x _ => join T x.1 x.2) (fun p _ => (jj T p,jj (S \ T) p))
 ·intro x h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  exact fN.mpr (ip ht (cD.mp hp) (cD.mp hq))
 ·intro p h
  obtain ⟨hp,hk⟩ := fN.mp h
  exact mem_product.mpr ⟨cD.mpr (hp.restrict ht hk),
   cD.mpr (hp.restrict sdiff_subset (hp.cU.diff hk))⟩
 ·rintro ⟨p,q⟩ h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  have h1 : aB T p := cD.mp hp
  have h2 : aB (S \ T) q := cD.mp hq
  apply Prod.ext
  ·ext i
   by_cases hi : i ∈ T
   ·simp [jj,join,hi]
   ·simp [jj,hi,h1.fL hi]
  ·ext i
   by_cases hi : i ∈ S \ T
   ·simp only [jj,join,if_pos hi,if_neg (mem_sdiff.mp hi).2]
   ·simp [jj,hi,h2.fL hi]
 ·intro p h
  have hp := (fN.mp h).1
  ext i
  by_cases hi : i ∈ S
  ·by_cases hk : i ∈ T <;> simp [jj,join,hi,hk]
  ·simp [jj,join,hi,hp.fL hi]
 ·intro _ _; rfl
lemma iA (ht : T ⊆ S) :
  (keep S T).card = (all T).card * (all (S \ T)).card := by
 have h := om ht (fun _ => 1)
 simp only [sum_const,nsmul_eq_mul,mul_one,card_product] at h
 exact_mod_cast h
end ab.aw
namespace ab.aw
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S A : Finset V} {i j : V} {p : V → V}
omit [Fintype V] in
lemma aB.pair (h : aB S p) (hi : i ∈ S) (_hij : i ≠ j) :
  au p {i,j} ↔ p i = j := by
 constructor
 ·intro hs
  have hh : p i ∈ ({i,j} : Finset V) := (hs i).mpr (by simp)
  exact mem_singleton.mp ((mem_insert.mp hh).resolve_left ((h.move i).mpr hi))
 ·intro he x
  have hj : p j = i := by rw [← he,h.inv]
  have h1 : p x = i ↔ x = j := by rw [← hj,h.inv.injective.eq_iff]
  have h2 : p x = j ↔ x = i := by rw [← he,h.inv.injective.eq_iff]
  simp only [mem_insert,mem_singleton,h1,h2,or_comm]
lemma vf (hi : i ≠ j) : (all ({i,j} : Finset V)).card = 1 := by
 rw [card_eq_one]
 refine ⟨Equiv.swap i j,?_⟩
 ext p
 rw [cD,mem_singleton]
 constructor
 ·intro h
  have he := (h.pair (by simp) hi).mp h.cU
  have he' : p j = i := by rw [← he,h.inv]
  ext x
  by_cases h1 : x = i
  ·subst x; simp [he]
  by_cases h2 : x = j
  ·subst x; simp [he']
  rw [h.fL (by simp [h1,h2]),Equiv.swap_apply_of_ne_of_ne h1 h2]
 ·rintro rfl
  refine ⟨fun x => Equiv.swap_apply_self i j x,fun x => ?_⟩
  by_cases h1 : x = i
  ·subst x; simp [hi.symm]
  by_cases h2 : x = j
  ·subst x; simp [hi]
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2,h1,h2]
lemma mg (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
  ((all S).filter fun p => p i = j).card = (all (S \ {i,j})).card := by
 have he : (all S).filter (fun p => p i = j) = keep S {i,j} := by
  ext p
  rw [mem_filter,cD,fN]
  exact and_congr_right fun h => (h.pair hi hne).symm
 have hs : ({i,j} : Finset V) ⊆ S := by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl <;> assumption
 rw [he,iA hs,vf hne,one_mul]
end ab.aw
namespace ab.aw
open Real Finset
open scoped Classical
def count : ℕ → ℕ
 | 0 => 1
 | 1 => 0
 | n+2 => (n+1)*count n
@[simp] lemma count_zero : count 0 = 1 := rfl
@[simp] lemma count_one : count 1 = 0 := rfl
lemma ct (n : ℕ) : count (n+2) = (n+1)*count n := rfl
lemma q5 (n : ℕ) : 0 < count (n+n) := by
 induction n with
 | zero => decide
 | succ n ih =>
  rw [show n+1+(n+1)=n+n+2 by omega,ct]
  exact Nat.mul_pos (by omega) ih
lemma tL (n : ℕ) : count (n+n+1) = 0 := by
 induction n with
 | zero => decide
 | succ n ih =>
  rw [show n+1+(n+1)+1=n+n+1+2 by omega,ct,ih,mul_zero]
lemma count_pos {d : ℕ} : 0 < count d ↔ Even d := by
 constructor
 ·intro h
  by_cases he : d = d/2+d/2
  ·exact ⟨d/2,he⟩
  rw [show d=d/2+d/2+1 by omega,tL] at h
  omega
 ·rintro ⟨k,rfl⟩
  exact q5 k
variable {V : Type} [Fintype V] {S T : Finset V}
lemma card_zero : (all (∅ : Finset V)).card = 1 := by
 rw [card_eq_one]
 refine ⟨id,?_⟩
 ext p
 rw [cD,mem_singleton]
 constructor
 ·intro h
  funext i
  exact h.fL (by simp)
 ·rintro rfl
  exact ⟨fun _ => rfl,fun _ => by simp⟩
lemma dc (S : Finset V) : (all S).card = count S.card := by
 induction S using Finset.strongInductionOn with
 | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  ·rw [card_zero,card_empty,count_zero]
  have hi' : 0 < S.card := card_pos.mpr ⟨i,hi⟩
  have hh := sum_fiberwise_of_maps_to (s:=all S) (t:=S.erase i) (g:=fun p => p i)
   (fun p hp => (cD.mp hp).other hi) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hh
  rw [← hh]
  calc
   _ = ∑ _j ∈ S.erase i, count (S.card-2) := by
    refine sum_congr rfl (fun j hj => ?_)
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hs : ({i,j} : Finset V) ⊆ S := by
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl <;> assumption
    have hlt : S \ {i,j} ⊂ S :=
          ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 (by simp)⟩
    rw [mg hi hj hne.symm,ih _ hlt,card_sdiff_of_subset hs,card_pair hne.symm]
   _ = count S.card := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hi]
    generalize S.card = n at hi' ⊢
    rcases n with _|(_|m)
    ·omega
    ·simp
    ·rfl
lemma qL (hs : T ⊆ S) :
  (keep S T).card = count T.card*count (S.card-T.card) := by
 rw [iA hs,dc,dc,card_sdiff_of_subset hs]
lemma cu {p : V → V} (hp : aB S p) (hs : T ⊆ S) (he : au p T) :
  Even T.card := by
 have hh : 0 < (all T).card := card_pos.mpr ⟨_,cD.mpr (hp.restrict hs he)⟩
 rwa [dc,count_pos] at hh
end ab.aw
namespace ab.aw
open Real Finset
open scoped Classical
variable {V : Type} {S T A B Y : Finset V} {p q : V → V}
def classes (S : Finset V) (p : V → V) :=
 S.powerset.filter (au p)
@[simp] lemma al : T ∈ classes S p ↔ T ⊆ S ∧ au p T := by
 simp [classes]
lemma au.inter (ha : au p A) (hb : au p B) :
  au p (A ∩ B) := by
 intro x
 simp only [mem_inter,ha x,hb x]
lemma au.aS (ha : au p A) (hb : au p B) :
  au p (symmDiff A B) := by
 intro x
 simp only [mem_symmDiff,ha x,hb x]
lemma fD (ha : A ∈ classes S p) (hb : B ∈ classes S p) :
  symmDiff A B ∈ classes S p := by
 obtain ⟨ha,ha'⟩ := al.mp ha
 obtain ⟨hb,hb'⟩ := al.mp hb
 refine al.mpr ⟨?_,ha'.aS hb'⟩
 intro x h
 rw [mem_symmDiff] at h
 exact h.elim (fun h => ha h.1) (fun h => hb h.1)
def character (A B : Finset V) : ℝ := (-1:ℝ)^(A ∩ B).card
lemma th (A B : Finset V) : character A B = character B A := by
 rw [character,character,inter_comm]
lemma kM (A B : Finset V) :
  (-1:ℝ)^(symmDiff A B).card = (-1:ℝ)^A.card * (-1:ℝ)^B.card := by
 have he : symmDiff A B = (A \ B) ∪ (B \ A) := by
  ext i; simp [mem_symmDiff]
 have hd : Disjoint (A \ B) (B \ A) :=
  disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
 have hc : A.card+B.card = (symmDiff A B).card+(A ∩ B).card*2 := by
  rw [he,card_union_of_disjoint hd]
  have h := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h
  have h' := card_sdiff_add_card_inter A B
  omega
 rw [← pow_add,hc,pow_add,Nat.mul_comm _ 2,pow_mul]
 norm_num
lemma sB (A B Y : Finset V) :
  character (symmDiff A B) Y = character A Y * character B Y := by
 have hs : symmDiff A B ∩ Y = symmDiff (A ∩ Y) (B ∩ Y) := by
  ext i
  simp only [mem_inter,mem_symmDiff]
  tauto
 rw [character,character,character,hs,kM]
end ab.aw
noncomputable section
open Real Set
namespace ab
namespace a6
lemma aQ {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
  (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
 have m : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  ·intro x hx
   obtain ⟨d,hd,_⟩ := h x hx
   exact hd.continuousAt.continuousWithinAt
  ·intro x hx
   obtain ⟨d,hd,_⟩ := h x (interior_subset hx)
   exact hd.differentiableAt.differentiableWithinAt
  ·intro x hx
   obtain ⟨d,hd,hn⟩ := h x (interior_subset hx)
   rwa [hd.deriv]
 exact m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
def odds (x : ℝ) := Real.log (1+x) - Real.log (1-x)
lemma kv {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
  HasDerivAt odds (2 / (1-x^2)) x := by
 have ha : 0 < 1+x := by linarith
 have hb : 0 < 1-x := by linarith
 have hp : 1-x^2 = (1+x)*(1-x) := by ring
 have id := hasDerivAt_id' x
 have hd := ((id.const_add 1).log ha.ne').sub ((id.const_sub 1).log hb.ne')
 unfold odds
 convert! hd using 1
 rw [hp]; field_simp; ring
lemma vE {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : 2*t ≤ odds t := by
 have h := aQ (f:=fun u => odds u - 2*u) ht (by
  intro x hx
  have h1 := hx.2.trans_lt hu
  have hz : 0 < 1-x^2 := by nlinarith [hx.1]
  refine ⟨_,(kv hx.1 h1).sub ((hasDerivAt_id' x).const_mul 2),?_⟩
  rw [sub_nonneg, le_div_iff₀ hz]
  nlinarith)
 simp only [odds, add_zero, sub_zero, log_one, mul_zero] at h
 unfold odds
 linarith
lemma lower {x : ℝ} (h : 1 ≤ x) : 2*(x-1)/(x+1) ≤ Real.log x := by
 have hx : 0 < x := zero_lt_one.trans_le h
 let y := (x-1)/(x+1)
 have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr h) (by positivity)
 have lt : y < 1 := (div_lt_one (by positivity)).mpr (by linarith)
 have he : odds y = Real.log x := by
  rw [odds, ← Real.log_div (by linarith) (by linarith)]
  congr 1
  rw [div_eq_iff (by linarith)]
  dsimp [y]
  field_simp
  ring
 rw [← he, mul_div_assoc]
 exact vE hy lt
def oG (x : ℝ) := 2*x*(15-4*x^2)/(3*(5-3*x^2))
lemma i5 {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
  HasDerivAt (fun t => odds t - oG t)
   (8*x^6/((1-x^2)*(5-3*x^2)^2)) x := by
 have hq : 0 < 1-x^2 := by nlinarith
 have hd : 0 < 5-3*x^2 := by linarith
 have z := hasDerivAt_id' x
 have zz := z.pow 2
 have num := (z.const_mul 2).mul ((zz.const_mul 4).const_sub 15)
 have den := ((zz.const_mul 3).const_sub 5).const_mul 3
 have h := (kv hx hu).sub (num.div den (by dsimp; positivity))
 unfold oG
 convert! h using 1
 norm_num [Pi.pow_apply, Pi.mul_apply]
 rw [div_eq_iff (mul_pos hq (pow_pos hd 2)).ne']
 rw [sub_mul]
 field_simp [hd.ne',hq.ne']
 rw [eq_div_iff (by linarith : 5-x^2*3 ≠ 0)]
 ring
lemma bracket {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/10) :
  oG t ≤ odds t ∧ odds t ≤ oG t + t^7/20 := by
 have h (x : ℝ) (hx : x ∈ Icc 0 t) :
   0 ≤ 8*x^6/((1-x^2)*(5-3*x^2)^2) ∧
   8*x^6/((1-x^2)*(5-3*x^2)^2) ≤ 7*x^6/20 := by
  have he : x^2 ≤ 1/100 := by nlinarith [hx.1, hx.2]
  have ha : (99:ℝ)/100 ≤ 1-x^2 := by linarith
  have hb : (497:ℝ)/100 ≤ 5-3*x^2 := by linarith
  have hc : (24:ℝ) ≤ (1-x^2)*(5-3*x^2)^2 := calc
   _ ≤ (99:ℝ)/100 * (497/100)^2 := by norm_num
   _ ≤ _ := by gcongr
  constructor
  ·exact div_nonneg (by positivity) (by linarith)
  ·rw [div_le_iff₀ (by linarith : 0 < (1-x^2)*(5-3*x^2)^2)]
   have hx6 : 0 ≤ x^6 := by positivity
   linarith only [mul_le_mul_of_nonneg_left hc hx6, hx6]
 have hl := aQ (f:=fun u => odds u-oG u) ht (by
  intro x hx
  exact ⟨_,i5 hx.1 (by linarith [hx.2]),(h x hx).1⟩)
 have hr := aQ (f:=fun u => u^7/20-(odds u-oG u)) ht (by
  intro x hx
  refine ⟨_,(((hasDerivAt_id' x).pow 7).div_const 20).sub
   (i5 hx.1 (by linarith [hx.2])),?_⟩
  norm_num
  linarith [(h x hx).2])
 have h0 : odds 0 = 0 := by simp [odds]
 have p0 : oG 0 = 0 := by simp [oG]
 rw [h0,p0] at hl hr
 constructor <;> linarith
end a6
end ab
end
open Real
namespace ab
structure Box where
 lo : ℚ
 hi : ℚ
namespace Box
def Has (r : Box) (x : ℝ) : Prop := (r.lo:ℝ) ≤ x ∧ x ≤ r.hi
def point (x : ℚ) : Box := ⟨x,x⟩
def add (r s : Box) : Box := ⟨r.lo+s.lo, r.hi+s.hi⟩
def sub (r s : Box) : Box := ⟨r.lo-s.hi, r.hi-s.lo⟩
def scale (a : ℚ) (r : Box) : Box :=
 if 0 ≤ a then ⟨a*r.lo,a*r.hi⟩ else ⟨a*r.hi,a*r.lo⟩
variable {x y : ℝ} {r s : Box}
lemma tJ (a : ℚ) : (point a).Has a := ⟨le_rfl,le_rfl⟩
lemma Has.plus (hr : r.Has x) (hs : s.Has y) : (r.add s).Has (x+y) := by
 simp only [Has, add, Rat.cast_add]
 exact ⟨add_le_add hr.1 hs.1,add_le_add hr.2 hs.2⟩
lemma Has.minus (hr : r.Has x) (hs : s.Has y) : (r.sub s).Has (x-y) := by
 simp only [Has, sub, Rat.cast_sub]
 exact ⟨sub_le_sub hr.1 hs.2,sub_le_sub hr.2 hs.1⟩
lemma Has.times (hr : r.Has x) (a : ℚ) : (scale a r).Has ((a:ℝ)*x) := by
 by_cases h : 0 ≤ a
 ·have h' : (0:ℝ) ≤ a := Rat.cast_nonneg.mpr h
  simp only [Has,scale,if_pos h,Rat.cast_mul]
  exact ⟨mul_le_mul_of_nonneg_left hr.1 h',mul_le_mul_of_nonneg_left hr.2 h'⟩
 ·have h' : (a:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
  simp only [Has,scale,if_neg h,Rat.cast_mul]
  exact ⟨mul_le_mul_of_nonpos_left hr.2 h',mul_le_mul_of_nonpos_left hr.1 h'⟩
lemma Has.xT (hr : r.Has x) (h : s.lo ≤ r.lo ∧ r.hi ≤ s.hi) :
  s.Has x :=
 ⟨le_trans (Rat.cast_le.mpr h.1) hr.1,le_trans hr.2 (Rat.cast_le.mpr h.2)⟩
lemma Has.lt (hr : r.Has x) (hs : s.Has y) (h : r.hi < s.lo) : x < y :=
 lt_of_le_of_lt hr.2 (lt_of_lt_of_le (Rat.cast_lt.mpr h) hs.1)
lemma Has.upper (hr : r.Has x) {a : ℚ} (h : r.hi < a) : x < (a:ℝ) :=
 hr.2.trans_lt (Rat.cast_lt.mpr h)
lemma Has.lower (hr : r.Has x) {a : ℚ} (h : a < r.lo) : (a:ℝ) < x :=
 (Rat.cast_lt.mpr h).trans_le hr.1
def short (u : ℚ) : Box :=
 let t := (u-1)/(u+1)
 let b := 2*t*(15-4*t^2)/(3*(5-3*t^2))
 ⟨b,b+t^7/20⟩
lemma l4 {u : ℚ} (hu : 1 ≤ u ∧ u ≤ 11/9) : (short u).Has (log (u:ℝ)) := by
 have ha : 1 ≤ (u:ℝ) := by exact_mod_cast hu.1
 have hb : (u:ℝ) ≤ 11/9 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hu.2
 let t := ((u:ℝ)-1)/(u+1)
 have hd : (0:ℝ) < u+1 := by linarith
 have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
 have he : t ≤ 1/10 := (div_le_iff₀ hd).mpr (by linarith)
 have eq : a6.odds t = log (u : ℝ) := by
  rw [a6.odds,← log_div (by linarith) (by linarith)]
  congr 1
  rw [div_eq_iff (by linarith)]
  dsimp [t]
  field_simp
  ring
 rw [← eq]
 simp only [Has,short]
 push_cast
 exact a6.bracket ht he
def alpha : Box := ⟨6931471803/10000000000,6931471808/10000000000⟩
def beta : Box := short (9/8)
lemma sK : alpha.Has (log 2) := by
 norm_num [alpha,Has]
 constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
lemma u0 : beta.Has (log ((9:ℝ)/8)) := by
 simpa [beta] using l4 (u:=9/8) (by norm_num)
def tF (x : ℚ) (b : ℤ) (k : ℕ) := x / (2^b*(9/8)^k)
def uy (x : ℚ) (b : ℤ) (k : ℕ) : Box :=
 ((alpha.scale b).add (beta.scale k)).add (short (tF x b k))
def n3 (x : ℚ) (b : ℤ) (k : ℕ) : Prop :=
 1 ≤ tF x b k ∧ tF x b k ≤ 11/9
instance (x : ℚ) (b : ℤ) (k : ℕ) : Decidable (n3 x b k) :=
 inferInstanceAs (Decidable (_ ∧ _))
lemma rJ (x : ℚ) (b : ℤ) (k : ℕ) (h : n3 x b k) :
  (uy x b k).Has (log (x:ℝ)) := by
 have ht := ((sK.times b).plus (u0.times k)).plus (l4 h)
 have hm : (1:ℝ) ≤ (tF x b k:ℝ) := by exact_mod_cast h.1
 have h2 : (0:ℝ) < 2^b := by positivity
 have h9 : (0:ℝ) < (9/8)^k := by positivity
 have hw : (x:ℝ) = 2^b*(9/8)^k*(tF x b k:ℝ) := by
  simp only [tF, Rat.cast_div, Rat.cast_mul, Rat.cast_zpow, Rat.cast_pow, Rat.cast_ofNat]
  rw [mul_div_cancel₀ _ (mul_pos h2 h9).ne']
 push_cast at ht
 rw [hw, log_mul (mul_pos h2 h9).ne' (by linarith), log_mul h2.ne' h9.ne',
  log_zpow, log_pow]
 exact ht
def narrow (r : Box) (l h : ℚ) : Prop := l ≤ r.lo ∧ r.hi ≤ h
instance (r : Box) (l h : ℚ) : Decidable (r.narrow l h) :=
 inferInstanceAs (Decidable (_ ∧ _))
end Box
end ab
namespace ab
open Real
namespace Box
def binary (x : ℚ) : ℤ :=
 let z := (x.num.natAbs.log2 : ℤ) - (x.den.log2 : ℤ)
 if x < 2^z then z-1 else z
def steps (y : ℚ) : ℕ :=
 if y < 9/8 then 0 else if y < (9/8)^2 then 1 else if y < (9/8)^3 then 2
 else if y < (9/8)^4 then 3 else if y < (9/8)^5 then 4 else 5
def ig (x : ℚ) : Box := ⟨-(|x|⁻¹),|x|⟩
lemma rm (x : ℚ) : (ig x).Has (log (x:ℝ)) := by
 by_cases hz : x = 0
 ·subst x; simp [Has,ig]
 have hp : 0 < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
 have a := log_le_sub_one_of_pos hp
 have b := log_le_sub_one_of_pos (inv_pos.mpr hp)
 rw [Real.log_inv, Real.log_abs] at b
 rw [Real.log_abs] at a
 simp only [Has,ig,Rat.cast_neg, Rat.cast_inv, Rat.cast_abs]
 constructor <;> linarith
def automatic (x : ℚ) : Box :=
 let b := binary x
 let k := steps (x/2^b)
 if n3 x b k then uy x b k else ig x
lemma cO (x : ℚ) : (automatic x).Has (log (x:ℝ)) := by
 unfold automatic
 dsimp only
 split
 ·exact rJ _ _ _ (by assumption)
 ·exact rm x
def kr : Box := ⟨22579135/100000000,22579136/100000000⟩
lemma jX : kr.Has (log (π/2)/2) := by
 let l : ℚ := 314159265/200000000
 let u : ℚ := 314159266/200000000
 have a := (cO l).times (1/2)
 have b := (cO u).times (1/2)
 have ha : 0 < (l:ℝ) := by norm_num [l]
 have hl : (l:ℝ) ≤ π/2 := by norm_num [l]; linarith [pi_gt_d20]
 have hu : π/2 ≤ (u:ℝ) := by norm_num [u]; linarith [pi_lt_d20]
 have ll : kr.lo ≤ (scale (1/2) (automatic l)).lo := by decide +kernel
 have uu : (scale (1/2) (automatic u)).hi ≤ kr.hi := by decide +kernel
 refine ⟨le_trans (Rat.cast_le.mpr ll) (le_trans a.1 ?_),
  le_trans (le_trans ?_ b.2) (Rat.cast_le.mpr uu)⟩
 ·push_cast; linarith [log_le_log ha hl]
 ·push_cast; linarith [log_le_log (by positivity) hu]
end Box
noncomputable section
structure Bound where
 val : ℝ
 box : Box
 sound : box.Has val
namespace Bound
def cp (x : ℚ) : Bound := ⟨x, Box.point x, Box.tJ x⟩
def gE (x : ℚ) : Bound := ⟨log (x:ℝ), Box.automatic x, Box.cO x⟩
def C : Bound := ⟨log (π/2)/2, Box.kr, Box.jX⟩
def plus (x y : Bound) : Bound := ⟨x.val+y.val, x.box.add y.box, x.sound.plus y.sound⟩
def minus (x y : Bound) : Bound := ⟨x.val-y.val, x.box.sub y.box, x.sound.minus y.sound⟩
def times (a : ℚ) (x : Bound) : Bound := ⟨(a:ℝ)*x.val, x.box.scale a, x.sound.times a⟩
lemma lt {x y : Bound} (h : x.box.hi < y.box.lo) : x.val < y.val := x.sound.lt y.sound h
lemma kC {x y : ℚ} (h : (Box.automatic x).hi < y) : log (x:ℝ) < (y:ℝ) :=
 (Box.cO x).upper h
lemma kA {x y : ℚ} (h : y < (Box.automatic x).lo) : (y:ℝ) < log (x:ℝ) :=
 (Box.cO x).lower h
end Bound
end
end ab
namespace ab.aj
def h (d : ℕ) : ℚ := (Nat.choose d (d/2) : ℚ) / (2^d)
def z (d : ℕ) : ℚ := ((d:ℚ)-2)/(2*(d-1:ℚ))
def g (d j : ℕ) : ℚ := (j:ℚ)*(j-1)/(((d:ℚ)-1)^2*(d+1-j:ℚ))
def prod (d : ℕ) : ℚ := ((List.range d).map fun j => 1 - g d j).prod
def I (d : ℕ) : ℚ :=
 ((List.range (d/2+1)).map fun j => h (2*j) * h (d-2*j) * z d ^ j).sum / h d
def xR (d N : ℕ) : ℚ := (N:ℚ) / (2^(d/2*(d+1)))
noncomputable section
open _root_.ab.Bound
def L (d N : ℕ) : Bound :=
 let m := (d:ℚ)+1
 if d ≤ 12 then Bound.times (1/m) (gE (xR d N)) else
  Bound.minus (Bound.minus (Bound.plus (Bound.times (1/m) (Bound.minus (Bound.plus (gE m) C) (cp (1/2)))) (cp (1/(8*m^2)))) C) (Bound.times (1/2) (gE m))
def P (d N : ℕ) := Bound.minus (L d N) (gE (h d))
def T (d : ℕ) := Bound.times (-1/2) (gE (prod d))
def b (d N : ℕ) := Bound.minus (P d N) (Bound.times (1/(d:ℚ)) (T d))
def a (d N : ℕ) := Bound.minus (Bound.times (-1) (L d N)) (Bound.times (d:ℚ) (b d N))
def A (d N : ℕ) := Bound.times (d:ℚ) (a d N)
def B (d N : ℕ) := Bound.times (d:ℚ) (b d N)
def G (d : ℕ) := Bound.times (1/2) (gE (2*((d:ℚ)-1)/d))
def r (d : ℕ) := Bound.times (1/((d:ℚ)-1)) (Bound.minus (G d) (Bound.times (1/(d:ℚ)) (T d)))
def X (d : ℕ) := gE d
def pI (d : ℕ) := Bound.times (1/2) (X d)
def uR (d : ℕ) := Bound.minus (Bound.plus (pI d) C) (Bound.times (1/(2*(d:ℚ))) (Bound.minus (Bound.times (3:ℚ) (X d)) (cp 2)))
def u1 (d : ℕ) := Bound.plus (pI d) C
end
end ab.aj
namespace ab.Binomial
open Finset Real aj
def c (j : ℕ) : ℝ := (h (2*j) : ℝ)
lemma vU (j : ℕ) : c j = (j.centralBinom : ℝ) / 4^j := by
 simp only [c,h,Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
  ← Nat.centralBinom_eq_two_mul_choose, pow_mul, Rat.cast_div,Rat.cast_natCast,
  Rat.cast_pow,Rat.cast_ofNat]
 norm_num
@[simp] lemma c_zero : c 0 = 1 := by norm_num [vU,Nat.centralBinom]
lemma r4 (j : ℕ) : 0 < c j := by
 rw [vU]
 exact div_pos (by exact_mod_cast Nat.centralBinom_pos j) (by positivity)
lemma qM (j : ℕ) :
  2 * (j+1 : ℝ) * c (j+1) = (2*(j:ℝ)+1)*c j := by
 have h : ((j:ℝ)+1) * ((j+1).centralBinom : ℝ) = 2*(2*(j:ℝ)+1)*j.centralBinom :=
  by exact_mod_cast Nat.succ_mul_centralBinom_succ j
 rw [vU,vU,pow_succ]
 field_simp
 linarith
def S (m : ℕ) (z : ℝ) := ∑ j ∈ range (m+1), c j * z^j
def J (m : ℕ) (z : ℝ) := ∑ j ∈ range (m+1), (j:ℝ) * c j * z^j
lemma xp (m : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < S m z := by
 apply sum_pos'
 ·intro i _
  exact mul_nonneg (r4 _).le (pow_nonneg hz _)
 ·exact ⟨0,by simp,by simp⟩
lemma poly (m : ℕ) (z : ℝ) :
  ∃ u : ℝ, HasDerivAt (S m) u z ∧ J m z = z*u ∧
   2*(1-z)*u = S m z - (2*(m:ℝ)+1)*c m*z^m := by
 induction m with
 | zero =>
  refine ⟨0,?_,by simp [J],by simp [S]⟩
  rw [show S 0 = fun _ => (1:ℝ) by funext x; simp [S]]
  exact hasDerivAt_const _ _
 | succ m ih =>
  obtain ⟨u,hu,hj,he⟩ := ih
  have hs : S (m+1) = fun t => S m t + c (m+1)*t^(m+1) := by
   funext t
   rw [S,S,sum_range_succ]
  have hd := hu.add (((hasDerivAt_id' z).pow (m+1)).const_mul (c (m+1)))
  rw [hs]
  refine ⟨_,hd,?_,?_⟩
  ·unfold J at hj
   rw [J,sum_range_succ,hj]
   simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
   ring
  ·simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
   linear_combination he + z^m * qM m
lemma normalized (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
  √(1-z) * S m z ≤ 1 := by
 let f (x : ℝ) := (x-1) * (S m x)^2
 have hf : f 0 ≤ f z := by
  apply a6.aQ hz
  intro x hx
  obtain ⟨u,hd,_,he⟩ := poly m x
  have hh := ((hasDerivAt_id' x).sub_const 1).mul (hd.pow 2)
  refine ⟨_,hh,?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one,Pi.pow_apply]
  have hs := xp m hx.1
  have hh0 := r4 m
  have hx0 := hx.1
  have eq : 1*S m x ^ 2 + (x-1)*(2*S m x*u) =
    S m x * ((2*(m:ℝ)+1)*c m*x^m) := by
   linear_combination -S m x * he
  rw [eq]
  positivity
 have hs : S m 0 = 1 := by
  unfold S
  rw [sum_eq_single_of_mem 0 (by simp)]
  ·simp
  ·intro b _ hb
   rw [zero_pow hb,mul_zero]
 dsimp only [f] at hf
 rw [hs] at hf
 have hx : 0 < 1-z := by linarith
 have he : (√(1-z) * S m z)^2 ≤ 1 := by
  rw [mul_pow,sq_sqrt hx.le]
  linarith
 nlinarith
end ab.Binomial
namespace ab.Angle
open Real Finset MeasureTheory
open Binomial
def mean (f : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..π, f t) / π
def H (d : ℕ) : ℝ := mean fun t => sin t ^ d
def c8 (p j : ℕ) : ℝ := mean fun t => sin t ^ p * cos t ^ (2*j)
lemma gs (a : ℝ) : mean (fun _ => a) = a := by
 simp [mean,intervalIntegral.integral_const,smul_eq_mul,pi_ne_zero]
lemma cP (a : ℝ) (f : ℝ → ℝ) :
  mean (fun t => a*f t) = a*mean f := by
 rw [mean,mean,intervalIntegral.integral_const_mul,mul_div_assoc]
lemma uU {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
  mean (fun t => f t - g t) = mean f - mean g := by
 rw [mean,mean,mean,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
  (hg.intervalIntegrable _ _),sub_div]
lemma ot {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
  mean (fun t => f t + g t) = mean f + mean g := by
 rw [mean,mean,mean,intervalIntegral.integral_add (hf.intervalIntegrable _ _)
  (hg.intervalIntegrable _ _),add_div]
lemma gV {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
  (hf : ∀ i, Continuous (f i)) :
  mean (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, mean (f i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [gs]
 | @insert i s hi ih =>
  simp only [sum_insert hi]
  rw [ot (hf i) (continuous_finsetSum _ (fun j _ => hf j)),ih]
lemma c5 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
  (h : ∀ x ∈ Set.Ioo 0 π, f x ≤ g x) : mean f ≤ mean g :=
 div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le
  (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h) pi_pos.le
@[simp] lemma H_zero : H 0 = 1 := by simp [H,gs]
lemma dP (d : ℕ) : 0 < H d :=
 div_pos (integral_sin_pow_pos _) pi_pos
lemma kb (d : ℕ) : H (d+2) = ((d:ℝ)+1)/(d+2:ℝ)*H d := by
 rw [H,mean,H,mean,integral_sin_pow]
 simp only [sin_zero,sin_pi,zero_pow (Nat.succ_ne_zero d),zero_mul,sub_zero,
  zero_div,zero_add,mul_div_assoc]
lemma uO (m : ℕ) : H (2*m) = c m := by
 induction m with
 | zero => simp
 | succ m ih =>
  rw [Nat.mul_succ,kb,ih]
  push_cast
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  linarith only [qM m]
lemma wC : H 1 = 2/π := by
 norm_num [H,mean,integral_sin]
@[simp] lemma wP (p : ℕ) : c8 p 0 = H p := by simp [c8,H]
lemma kH (p j : ℕ) :
  ((p:ℝ)+1)*c8 p (j+1) = (2*(j:ℝ)+1)*c8 (p+2) j := by
 let f := fun t : ℝ => sin t ^ (p+1) * cos t ^ (2*j+1)
 let a := fun t : ℝ => ((p:ℝ)+1)*(sin t^p * cos t^(2*(j+1)))
 let b := fun t : ℝ => (2*(j:ℝ)+1)*(sin t^(p+2) * cos t^(2*j))
 have h1 : Continuous a := by unfold a; fun_prop
 have h2 : Continuous b := by unfold b; fun_prop
 have h : ∀ x ∈ Set.uIcc 0 π, HasDerivAt f (a x-b x) x := by
  intro x _
  have hh := ((hasDerivAt_sin x).pow (p+1)).mul ((hasDerivAt_cos x).pow (2*j+1))
  unfold f a b
  convert! hh using 1
  simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
   Nat.cast_ofNat,Nat.mul_succ,pow_add,pow_one]
  ring
 have he : mean (fun t => a t - b t) = 0 := by
  rw [mean, intervalIntegral.integral_eq_sub_of_hasDerivAt h ((h1.sub h2).intervalIntegrable _ _)]
  simp [f]
 rw [uU h1 h2] at he
 unfold a b at he
 rw [cP,cP] at he
 exact sub_eq_zero.mp he
end ab.Angle
namespace ab.aw
open Real Finset
open scoped Classical
def mu (d k : ℕ) : ℝ := count k * (count (d-k):ℝ) / count d
lemma db {d : ℕ} (he : Even d) : mu d 0 = 1 := by
 have hp : 0 < (count d:ℝ) := by exact_mod_cast count_pos.mpr he
 simp [mu,hp.ne']
lemma wB (d k : ℕ) : 0 ≤ mu d k := by unfold mu; positivity
lemma vT (p j : ℕ) :
  ((p:ℝ)+1)*mu (p+2*(j+1)) (2*(j+1)) =
    (2*(j:ℝ)+1)*mu (p+2+2*j) (2*j) := by
 unfold mu
 rw [Nat.add_sub_cancel,Nat.add_sub_cancel,ct p,Nat.mul_succ,ct (2*j),
  show p+(2*j+2) = p+2+2*j by omega]
 push_cast
 ring
lemma qk {d j : ℕ} (he : Even d) (hj : 2*j ≤ d) :
  Angle.H d * mu d (2*j) = Angle.c8 (d-2*j) j := by
 induction j generalizing d with
 | zero => simp [db he]
 | succ j ih =>
  let a := d-2*(j+1)
  have ha : d = a+2*(j+1) := by dsimp [a]; omega
  have hb : d = a+2+2*j := by omega
  have h := ih he (by omega)
  rw [show d-2*j = a+2 by omega] at h
  have hh := vT a j
  rw [← ha,← hb] at hh
  apply mul_left_cancel₀ (by positivity : (a:ℝ)+1 ≠ 0)
  change _ = ((a:ℝ)+1)*Angle.c8 a (j+1)
  rw [Angle.kH]
  linear_combination Angle.H d * hh + (2*(j:ℝ)+1)*h
lemma oH {d k : ℕ} (he : Even d) (hk : Even k) (h : k ≤ d) :
  Angle.H d * mu d k = Angle.mean (fun x => sin x^(d-k)*|cos x|^k) := by
 obtain ⟨j,hj⟩ := hk
 have heq : k = 2*j := by omega
 rw [heq] at h ⊢
 rw [qk he h]
 unfold Angle.c8
 congr 1
 ext x
 rw [pow_mul (cos x),pow_mul |cos x|,sq_abs]
variable {V : Type} [Fintype V] {A S : Finset V}
lemma wa (he : Even S.card) (ha : A ⊆ S) :
  ((keep S A).card:ℝ) = (all S).card * mu S.card A.card := by
 have hp : 0 < (count S.card:ℝ) := by exact_mod_cast count_pos.mpr he
 rw [qL ha,dc,mu,mul_div_cancel₀ _ hp.ne',Nat.cast_mul]
end ab.aw
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
def aH (g : A → V) (T : Finset A) (i : V) := T.filter fun a => g a = i
def cT (g : A → V) (T : Finset A) (i : V) := (aH g T i).card
def bu (i u : V) : ℕ := if i = u then 1 else 0
def marks (i j u : V) := bu i u + bu j u
def reduce (c : V → ℕ) (i u : V) := c u - 2 * bu i u
structure b9 (p : A → A) (E : Finset A) : Prop where
 inv : Function.Involutive p
 closed : au p E
 ne : ∀ b ∈ E, p b ≠ b
omit [Fintype V] in
@[simp] lemma aM : b ∈ aH g T i ↔ b ∈ T ∧ g b = i := by simp [aH]
omit [Fintype V] in
@[simp] lemma f7 (i : V) : bu i i = 1 := if_pos rfl
omit [Fintype V] in
lemma gW (h : i ≠ u) : bu i u = 0 := if_neg h
omit [Fintype V] in
lemma gY (g : A → V) (h : T ⊆ E) (i : V) : cT g T i ≤ cT g E i :=
 card_le_card (filter_subset_filter _ h)
omit [Fintype V] in
lemma iD (g : A → V) (h : Disjoint T R) (i : V) :
  cT g (T ∪ R) i = cT g T i + cT g R i := by
 rw [cT,aH,filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]
 rfl
omit [Fintype V] in
lemma qS (g : A → V) (h : b ∉ T) (i : V) :
  cT g (insert b T) i = cT g T i + bu (g b) i := by
 simp only [cT,aH,filter_insert,bu]
 split
 ·rw [card_insert_of_notMem (by simp [h])]
 ·simp
def pair (p : A → A) (b : A) := ({b,p b} : Finset A)
def cL (p : A → A) (E : Finset A) (b : A) := E \ pair p b
namespace b9
variable (h : b9 p E)
include h
lemma part (hb : b ∈ E) : pair p b ⊆ E :=
 insert_subset hb (singleton_subset_iff.mpr ((h.closed _).mpr hb))
lemma fA (b : A) : au p (pair p b) := by
 intro a
 have hh : p a = b ↔ a = p b :=
  ⟨fun he => (h.inv a).symm.trans (congrArg p he),fun he => he ▸ h.inv b⟩
 simp only [pair,mem_insert,mem_singleton,hh,h.inv.injective.eq_iff,or_comm]
lemma smaller (b : A) : b9 p (cL p E b) :=
 ⟨h.inv,h.closed.diff (h.fA b),fun _ ha => h.ne _ (mem_sdiff.mp ha).1⟩
omit [Fintype V] in
lemma p8 (hb : b ∈ E) (g : A → V) (i : V) :
  cT g (pair p b) i = marks (g b) (g (p b)) i := by
 rw [pair,qS _ (by simpa using (h.ne _ hb).symm),marks,add_comm]
 simp [cT,aH,bu,filter_singleton]
 split <;> simp
omit [Fintype V] in
lemma ks (hb : b ∈ E) (g : A → V) (i : V) :
  cT g (cL p E b) i + marks (g b) (g (p b)) i = cT g E i := by
 rw [← h.p8 hb,cL,← iD _ sdiff_disjoint,sdiff_union_of_subset (h.part hb)]
end b9
def wt (c r : V → ℕ) := ∏ i, mu (c i) (r i)
def mass (g : A → V) (c : V → ℕ) (p : A → A) (E : Finset A) :=
 ∑ T ∈ classes E p, wt c (cT g T)
def source (g : A → V) (c : V → ℕ) (p : A → A) (E : Finset A) (i j : V) :=
 ∑ T ∈ classes E p, wt c (cT g T + marks i j)
lemma wz (c r : V → ℕ) : 0 ≤ wt c r := prod_nonneg fun _ _ => wB _ _
lemma nv (g : A → V) (c : V → ℕ) (p : A → A) (E : Finset A) :
  0 ≤ mass g c p E := sum_nonneg fun _ _ => wz _ _
lemma ss (g : A → V) (c : V → ℕ) (p : A → A) (h : T ⊆ E) :
  mass g c p T ≤ mass g c p E := by
 apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => wz _ _)
 exact fun X hx => al.mpr ⟨(al.mp hx).1.trans h,(al.mp hx).2⟩
end ab.ak
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
namespace b9
variable (h : b9 p E)
include h
lemma lE (hb : b ∈ E) {T : Finset A} (ht : T ∈ classes E p) :
  b ∈ T ↔ pair p b ⊆ T := by
 have := h.ne _ hb
 exact ⟨fun h1 => insert_subset h1 (singleton_subset_iff.mpr (((al.mp ht).2 b).mpr h1)),
  fun h1 => h1 (by simp [pair])⟩
lemma gA (hb : b ∈ E) :
  (classes E p).filter (fun T => b ∉ T) = classes (cL p E b) p := by
 have := h.ne _ hb
 ext T
 rw [mem_filter,al,al]
 refine ⟨fun ⟨⟨hs,ht⟩,hn⟩ => ⟨fun a ha => mem_sdiff.mpr ⟨hs ha,?_⟩,ht⟩,
  fun ⟨hs,ht⟩ => ⟨⟨hs.trans sdiff_subset,ht⟩,fun h' => (mem_sdiff.mp (hs h')).2 (by simp [pair])⟩⟩
 simp only [pair,mem_insert,mem_singleton]
 rintro (rfl|rfl)
 ·exact hn ha
 ·exact hn ((ht _).mp ha)
lemma gB (hb : b ∈ E) (f : Finset A → ℝ) :
  (∑ T ∈ (classes E p).filter (fun T => b ∈ T), f T) =
    ∑ T ∈ classes (cL p E b) p, f (T ∪ pair p b) := by
 symm
 apply sum_bij' (fun T _ => T ∪ pair p b) (fun T _ => T \ pair p b)
 ·intro T ht
  obtain ⟨hs,ht⟩ := al.mp ht
  exact mem_filter.mpr ⟨al.mpr ⟨union_subset (hs.trans sdiff_subset) (h.part hb),
   ht.union (h.fA b)⟩,by simp [pair]⟩
 ·intro T ht
  obtain ⟨hs,_⟩ := mem_filter.mp ht
  obtain ⟨hs,ht⟩ := al.mp hs
  exact al.mpr ⟨sdiff_subset_sdiff hs le_rfl,ht.diff (h.fA b)⟩
 ·intro T ht
  have hd : Disjoint T (pair p b) := sdiff_disjoint.mono_left (al.mp ht).1
  ext x
  simp only [mem_sdiff,mem_union]
  exact ⟨fun hh => hh.1.resolve_right hh.2, fun hx => ⟨.inl hx,disjoint_left.mp hd hx⟩⟩
 ·intro T ht
  obtain ⟨hu,hb'⟩ := mem_filter.mp ht
  exact sdiff_union_of_subset ((h.lE hb hu).mp hb')
 ·intro T _
  rfl
omit [Fintype V] in
lemma jP (hb : b ∈ E) (ht : T ∈ classes (cL p E b) p) (g : A → V) :
  cT g (T ∪ pair p b) = cT g T + marks (g b) (g (p b)) := by
 funext i
 exact (iD g (sdiff_disjoint.mono_left (al.mp ht).1) i).trans
  (congrArg (cT g T i + ·) (h.p8 hb g i))
lemma rp (hb : b ∈ E) (g : A → V) (c : V → ℕ) :
  mass g c p E = mass g c p (cL p E b) +
   source g c p (cL p E b) (g b) (g (p b)) := by
 rw [mass,← sum_filter_add_sum_filter_not (classes E p) (fun T => b ∈ T),add_comm,
  h.gA hb,h.gB hb,mass,source]
 congr 1
 exact sum_congr rfl fun T ht => by rw [h.jP hb ht]
end b9
end ab.ak
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
abbrev aP (V : Type) := V → Finset V
abbrev cY (V : Type) := V → V → V
def aE (G : SimpleGraph V) (S : Finset V) (i : V) :=
 if i ∈ S then bk G i ∩ S else ∅
def size (G : SimpleGraph V) (S : Finset V) (i : V) := (aE G S i).card
def aF (G : SimpleGraph V) := Fintype.piFinset fun i => aw.all (bk G i)
def accepts (X : aP V) (m : cY V) := ∀ i, aw.au (m i) (X i)
structure ax (G : SimpleGraph V) (S : Finset V) (X : aP V) : Prop where
 sub : ∀ i, X i ⊆ aE G S i
 sym : ∀ i j, j ∈ X i ↔ i ∈ X j
def bn (G : SimpleGraph V) (S : Finset V) := univ.filter (ax G S)
def hZ (G : SimpleGraph V) (S : Finset V) (m : cY V) :=
 (bn G S).filter fun X => accepts X m
def b3 (G : SimpleGraph V) (S : Finset V) (m : cY V) := ((hZ G S m).card:ℝ)
def total (G : SimpleGraph V) (S : Finset V) := ∑ m ∈ aF G, b3 G S m
def F (G : SimpleGraph V) (S : Finset V) := total G S / (aF G).card
def used (G : SimpleGraph V) (X : aP V) := Fintype.piFinset fun i => aw.keep (bk G i) (X i)
variable {m : cY V} {X : aP V} {i j : V}
@[simp] lemma ai : j ∈ aE G S i ↔ i ∈ S ∧ j ∈ S ∧ G.Adj i j := by
 by_cases hi : i ∈ S <;> simp [aE,hi,and_comm]
@[simp] lemma xh (G : SimpleGraph V) (i : V) : aE G univ i = bk G i := by
 ext; simp
lemma eH (G : SimpleGraph V) (S : Finset V) (i : V) : aE G S i ⊆ bk G i :=
 fun _ h => aC.mpr (ai.mp h).2.2
lemma cv : j ∈ aE G S i ↔ i ∈ aE G S j := by
 rw [ai,ai]
 exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩,fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩⟩
lemma cQ (G : SimpleGraph V) (S : Finset V) (i : V) : i ∉ aE G S i :=
 fun h => (ai.mp h).2.2.ne rfl
lemma size_le (G : SimpleGraph V) (S : Finset V) (i : V) : size G S i ≤ deg G i :=
 card_le_card (eH G S i)
@[simp] lemma c9 : m ∈ aF G ↔ ∀ i, aB (bk G i) (m i) := by
 simp [aF,Fintype.mem_piFinset]
@[simp] lemma ay : X ∈ bn G S ↔ ax G S X := by simp [bn]
@[simp] lemma bJ : X ∈ hZ G S m ↔ ax G S X ∧ accepts X m := by
 simp [hZ]
@[simp] lemma jZ : m ∈ used G X ↔ m ∈ aF G ∧ accepts X m := by
 simp [used,Fintype.mem_piFinset,accepts,forall_and]
lemma ax.es (h : ax G S X) (i : V) : X i ⊆ bk G i :=
 (h.sub i).trans (eH G S i)
lemma nR (G : SimpleGraph V) (S : Finset V) (m : cY V) : 1 ≤ b3 G S m := by
 have h : (fun _ : V => (∅ : Finset V)) ∈ hZ G S m := by
  rw [bJ]
  exact ⟨⟨fun _ => empty_subset _,fun _ _ => by simp⟩,fun _ _ => by simp⟩
 unfold b3
 exact_mod_cast (show 1 ≤ (hZ G S m).card from card_pos.mpr ⟨_,h⟩)
lemma eu (h : ag G) : 0 < (aF G).card := by
 rw [aF,Fintype.card_piFinset]
 exact prod_pos (fun i _ => by rw [dc]; exact count_pos.mpr (h i))
lemma s7 (h : ag G) (S : Finset V) : 0 < total G S :=
 sum_pos (fun _ _ => zero_lt_one.trans_le (nR _ _ _)) (card_pos.mp (eu h))
lemma fq (h : ag G) (S : Finset V) : 0 < F G S :=
 div_pos (s7 h _) (by exact_mod_cast eu h)
end ab.an
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
variable {W : Finset V}
def bQ (g : A → V) (E : Finset A) (p : A → A) (u j : V) :=
 (aH g E u).filter (fun b => g (p b) = j)
omit [Fintype V] in
lemma tQ (g : A → V) (p : A → A) (u j : V) (h : T ⊆ E) :
  bQ g T p u j ⊆ bQ g E p u j :=
 filter_subset_filter _ (filter_subset_filter _ h)
structure kO (g : A → V) (c : V → ℕ) (p : A → A) (E : Finset A)
  (W : Finset V) (i j : V) (l z : ℕ) : Prop extends b9 p E where
 start : i ∈ W
 target : j ∈ W
 d6 : ∀ b ∈ E, g b ∈ W
 free : ∀ u ∈ W, cT g E u + l + marks i j u ≤ c u
 mult : ∀ u ∈ W, u ≠ j → (bQ g E p u j).card ≤ z
namespace kO
variable (h : kO g c p E W i j l z)
include h
omit [Fintype V] in
lemma here : cT g E i + l + 1 + bu j i ≤ c i := by
 have hh := h.free _ h.start
 simp only [marks,f7] at hh
 omega
omit [Fintype V] in
lemma advance (hb : b ∈ aH g E i) :
  kO g (reduce c i) p (cL p E b) W (g (p b)) j l z := by
 obtain ⟨hb,hg⟩ := aM.mp hb
 refine ⟨h.tob9.smaller b,h.d6 _ ((h.closed _).mpr hb),h.target,
  fun _ hx => h.d6 _ (mem_sdiff.mp hx).1,?_,?_⟩
 ·intro u hu
  have hh := h.free u hu
  have hs := h.tob9.ks hb g u
  rw [hg] at hs
  simp only [marks,reduce] at hh hs ⊢
  omega
 ·exact fun u hu hn => (card_le_card (tQ _ _ _ _ sdiff_subset)).trans (h.mult u hu hn)
end kO
def bS (l : ℕ) : ℝ := 1/((l:ℝ)+1)
def a7 (l z : ℕ) : ℝ := z/(((l:ℝ)+z)*(l+1))
def eB (l z : ℕ) (i j : V) := if i = j then bS l else a7 l z
lemma kR (l z : ℕ) : 0 ≤ a7 l z := by unfold a7; positivity
lemma mM (hl : 1 ≤ l) (z : ℕ) : a7 l z ≤ bS l := by
 have hp : 0 < (l:ℝ) := by exact_mod_cast hl
 rw [a7,bS,div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith
lemma ph (hl : 1 ≤ l) (z : ℕ) :
  (z:ℝ)*(bS l-a7 l z) = l*a7 l z := by
 have hp : 0 < (l:ℝ) := by exact_mod_cast hl
 rw [a7,bS]
 field_simp
 ring
omit [Fintype V] in
lemma vA (hl : 1 ≤ l) (z : ℕ) (i j : V) : eB l z i j ≤ bS l := by
 unfold eB
 split
 ·exact le_rfl
 ·exact mM hl z
end ab.ak
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
omit [Fintype V] in
lemma tV (hl : 1 ≤ l) {f : A → ℝ} {M : ℝ} (hm : 0 ≤ M)
  (hf : ∀ b ∈ aH g E i, f b ≤ M)
  (hz : (bQ g E p i j).card ≤ z) :
  (∑ b ∈ aH g E i, eB l z (g (p b)) j * f b) ≤
    a7 l z * (∑ b ∈ aH g E i, f b) + l*a7 l z*M := by
 have hh : (∑ b ∈ aH g E i, eB l z (g (p b)) j * f b) =
   a7 l z * (∑ b ∈ aH g E i, f b) +
    (bS l-a7 l z)*(∑ b ∈ bQ g E p i j, f b) := by
  rw [bQ,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases he : g (p b) = j <;> simp [eB,he]
  ring
 have hu : ∑ b ∈ bQ g E p i j, f b ≤ (z:ℝ)*M := by
  refine (sum_le_sum (g:=fun _ => M) (fun b hb => hf b (mem_filter.mp hb).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) hm
 rw [hh,← ph hl z]
 have he := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (mM hl z))
 linarith only [he]
omit [Fintype V] in
lemma qu (hl : 1 ≤ l) {f : A → ℝ} {M a : ℝ} (hm : 0 ≤ M)
  (ha : (l:ℝ)+bu j i ≤ a)
  (hf : ∀ b ∈ aH g E i, 0 ≤ f b ∧ f b ≤ M)
  (hz : i ≠ j → (bQ g E p i j).card ≤ z) :
  (bu j i:ℝ)*M + (∑ b ∈ aH g E i, eB l z (g (p b)) j * f b) ≤
    eB l z i j * (a*M+∑ b ∈ aH g E i, f b) := by
 by_cases he : i = j
 ·subst j
  simp only [f7,Nat.cast_one,one_mul,eB,if_true] at ha ⊢
  have h1 : M ≤ bS l * (a*M) := by
   rw [bS,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
   exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right ha hm)
  rw [mul_add,mul_sum]
  refine add_le_add h1 (sum_le_sum fun b hb => ?_)
  exact mul_le_mul_of_nonneg_right (vA hl z (g (p b)) i) (hf b hb).1
 ·have hx := tV (f:=f) hl hm (fun _ h => (hf _ h).2) (hz he)
  rw [show eB l z i j = a7 l z from if_neg he,gW (Ne.symm he),Nat.cast_zero,zero_mul,zero_add]
  rw [gW (Ne.symm he),Nat.cast_zero,add_zero] at ha
  linarith only [hx,mul_le_mul_of_nonneg_right ha (mul_nonneg (kR l z) hm)]
end ab.ak
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
lemma uT {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hu : k ≤ d) :
  ((d:ℝ)-1)*mu d k = ((k:ℝ)-1)*mu (d-2) (k-2) := by
 obtain ⟨m,rfl⟩ : ∃ m, d = m+2 := ⟨d-2,by omega⟩
 rcases k with _|(_|n)
 ·omega
 ·simp [mu]
 rw [show n+1+1=n+2 by rfl,mu,mu,Nat.add_sub_cancel,Nat.add_sub_cancel,
  show m+2-(n+2)=m-n by omega,ct m,ct n]
 push_cast
 rw [show (m:ℝ)+2-1=m+1 by ring,show (n:ℝ)+2-1=n+1 by ring,div_eq_mul_inv,mul_inv_rev]
 field_simp
lemma vI {d k : ℕ} (hd : 2 ≤ d) (hk : k < d) :
  ((d:ℝ)-1)*mu d k = ((d:ℝ)-1-k)*mu (d-2) k := by
 have he (a b : ℕ) (h : b ≤ a) : mu a b = mu a (a-b) := by
  rw [mu,mu,Nat.sub_sub_self h,mul_comm]
 rw [he _ _ hk.le,uT hd (by omega) (by omega)]
 by_cases hu : k ≤ d-2
 ·rw [he (d-2) k hu,show d-k-2=d-2-k by omega,Nat.cast_sub hk.le]
  ring
 ·have h : (k:ℝ)+1 = d := by exact_mod_cast (by omega : k+1=d)
  rw [show d-k=1 by omega,Nat.cast_one]
  rw [show (d:ℝ)-1-k=0 by linarith]
  ring
lemma jf {r r' : V → ℕ} {a b : ℝ} (h : ∀ u, u ≠ i → r u = r' u)
  (he : a * mu (c i) (r i) = b * mu (c i-2) (r' i)) :
  a * wt c r = b * wt (reduce c i) r' := by
 rw [wt,wt,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ (mem_univ i),← mul_assoc,
  ← mul_assoc,show reduce c i i = c i-2 by simp [reduce],he]
 congr 1
 exact prod_congr rfl fun u hu => by
  have hne := (mem_erase.mp hu).1
  simp only [reduce,h u hne,gW hne.symm,mul_zero,Nat.sub_zero]
lemma oA {r : V → ℕ} (hd : 2 ≤ c i) (hk : r i < c i) :
  ((c i:ℝ)-1)*wt c r = ((c i:ℝ)-1-r i)*wt (reduce c i) r :=
 jf (fun _ _ => rfl) (vI hd hk)
end ab.ak
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
def shift (r : V → ℕ) (i j u : V) := (r u + bu j u) - bu i u
omit [Fintype V] in
@[simp] lemma uW (r : V → ℕ) (i : V) : shift r i i = r := by
 funext u
 exact Nat.add_sub_cancel _ _
omit [Fintype V] in
lemma tN {r : V → ℕ} (i j u : V) :
  shift (r + marks i u) i j = r + marks u j := by
 funext a
 simp only [shift,marks,Pi.add_apply]
 omega
lemma tk {r : V → ℕ} (hd : 2 ≤ c i) (hk : r i + 1 + bu j i ≤ c i) :
  ((c i:ℝ)-1)*wt c (r + marks i j) =
  ((r i:ℝ)+bu j i)*wt (reduce c i) (shift r i j) := by
 apply jf
 ·intro u hu
  simp [marks,shift,gW hu.symm]
 ·simp only [Pi.add_apply,shift,marks,f7]
  have hh := uT hd (by omega : 1 ≤ r i + 1 + bu j i) hk
  rw [show r i+1+bu j i-2=r i+bu j i-1 by omega,Nat.cast_add,Nat.cast_add,
   Nat.cast_one,show (r i:ℝ)+1+bu j i-1=r i+bu j i by ring] at hh
  rwa [← Nat.add_assoc]
omit [Fintype V] in
lemma gk (g : A → V) (i : V) (E : Finset A) (p : A → A) (f : Finset A → ℝ) :
  (∑ T ∈ classes E p, (cT g T i:ℝ)*f T) =
    ∑ b ∈ aH g E i, ∑ T ∈ (classes E p).filter (fun T => b ∈ T), f T := by
 simp_rw [sum_filter]
 rw [sum_comm (s:=aH g E i)]
 refine sum_congr rfl fun T ht => ?_
 rw [← sum_filter]
 have hh : (aH g E i).filter (fun b => b ∈ T) = aH g T i := by
  ext b
  simp only [mem_filter,aM]
  have hf : b ∈ T → b ∈ E := fun h => (al.mp ht).1 h
  tauto
 rw [hh,sum_const,nsmul_eq_mul]
 rfl
omit [Fintype V] in
lemma rj (g : A → V) (i : V) (E : Finset A) (p : A → A) (f : Finset A → ℝ) :
  (∑ T ∈ classes E p, ((cT g E i:ℝ)-cT g T i)*f T) =
    ∑ b ∈ aH g E i, ∑ T ∈ (classes E p).filter (fun T => b ∉ T), f T := by
 simp only [sub_mul,sum_sub_distrib,gk]
 rw [← mul_sum,sub_eq_iff_eq_add]
 rw [← sum_add_distrib]
 rw [show (cT g E i:ℝ) * (∑ T ∈ classes E p, f T) =
  ∑ _ ∈ aH g E i, ∑ T ∈ classes E p, f T by rw [sum_const,nsmul_eq_mul]; rfl]
 refine sum_congr rfl fun a _ => ?_
 rw [add_comm,sum_filter_add_sum_filter_not]
end ab.ak
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
namespace b9
variable (h : b9 p E)
include h
lemma uC (hd : 2 ≤ c i) (hl : cT g E i < c i) :
  ((c i:ℝ)-1)*mass g c p E =
    ((c i:ℝ)-1-cT g E i)*mass g (reduce c i) p E +
    ∑ b ∈ aH g E i, mass g (reduce c i) p (cL p E b) := by
 let f := fun T => wt (reduce c i) (cT g T)
 have h1 : (∑ b ∈ aH g E i, mass g (reduce c i) p (cL p E b)) =
   ∑ T ∈ classes E p, ((cT g E i:ℝ)-cT g T i)*f T := by
  rw [rj]
  exact sum_congr rfl fun _ hb => by rw [h.gA (aM.mp hb).1]; rfl
 rw [h1,mass,mass,mul_sum,mul_sum,← sum_add_distrib]
 refine sum_congr rfl fun T ht => ?_
 have h2 := (gY g (al.mp ht).1 i).trans_lt hl
 dsimp [f]
 rw [oA hd h2]
 ring
lemma vS (hd : 2 ≤ c i) (hl : cT g E i + 1 + bu j i ≤ c i) :
  ((c i:ℝ)-1)*source g c p E i j =
    (bu j i:ℝ)*mass g (reduce c i) p E +
    ∑ b ∈ aH g E i, source g (reduce c i) p (cL p E b) (g (p b)) j := by
 let f := fun T => wt (reduce c i) (shift (cT g T) i j)
 have h1 : (∑ b ∈ aH g E i, source g (reduce c i) p (cL p E b) (g (p b)) j) =
   ∑ T ∈ classes E p, (cT g T i:ℝ)*f T := by
  rw [gk]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hb,hg⟩ := aM.mp hb
  rw [h.gB hb,source]
  refine sum_congr rfl fun T ht => ?_
  dsimp [f]
  rw [h.jP hb ht,hg,tN]
 rw [h1,source,mass,mul_sum,mul_sum,← sum_add_distrib]
 refine sum_congr rfl fun T ht => ?_
 have hs := gY g (al.mp ht).1 i
 dsimp [f]
 rw [tk (j:=j) hd (by omega)]
 by_cases hij : j = i
 ·simp only [hij,uW]
  ring
 ·simp only [gW hij,Nat.cast_zero,zero_mul,add_zero,zero_add]
end b9
end ab.ak
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
variable {W : Finset V}
lemma xD (hl : 1 ≤ l) (h : kO g c p E W i j l z) :
  source g c p E i j ≤ eB l z i j * mass g c p E := by
 induction E using Finset.strongInductionOn generalizing c i with
 | _ E ih =>
  have hh := h.here
  have hd : 2 ≤ c i := by omega
  have hq : (1:ℝ) < c i := by exact_mod_cast (by omega : 1 < c i)
  have h1 := h.tob9.vS (j:=j) (g:=g) hd (by omega)
  have h2 := h.tob9.uC (g:=g) hd (by omega)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq)
  rw [h1,mul_left_comm _ (eB _ _ _ _),h2]
  refine le_trans (add_le_add le_rfl (sum_le_sum (fun b hb =>
   ih (cL p E b) ?_ (h.advance hb)))) ?_
  ·exact ⟨sdiff_subset,fun hs =>
    (mem_sdiff.mp (hs (aM.mp hb).1)).2 (by simp [pair])⟩
  have ht : (l:ℝ)+bu j i ≤ (c i:ℝ)-1-cT g E i := by
   rw [le_sub_iff_add_le,le_sub_iff_add_le]
   exact_mod_cast (by omega : l+bu j i+cT g E i+1 ≤ c i)
  exact qu (g:=g) (E:=E) (p:=p) (f:=fun b => mass g (reduce c i) p (cL p E b))
   hl (nv _ _ _ _) ht (fun _ _ =>
    ⟨nv _ _ _ _,ss _ _ _ sdiff_subset⟩) (h.mult i h.start)
lemma w8 (hl : 1 ≤ l) (h : b9 p E) (hb : b ∈ E)
  (hr : kO g c p (cL p E b) W (g b) (g (p b)) l z) :
  mass g c p E ≤ exp (eB l z (g b) (g (p b))) * mass g c p (cL p E b) := by
 rw [h.rp hb]
 have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (eB l z (g b) (g (p b))))
  (nv g c p (cL p E b))
 linarith only [hh,xD hl hr]
end ab.ak
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
variable {W : Finset V}
structure fh (g : A → V) (c : V → ℕ) (p : A → A) (E J : Finset A)
  (W : Finset V) (l z : ℕ) : Prop extends b9 p (E ∪ J) where
 sep : Disjoint E J
 added : au p J
 d6 : ∀ b ∈ E ∪ J, g b ∈ W
 free : ∀ u ∈ W, cT g (E ∪ J) u + l ≤ c u
 simple : ∀ i j, i ≠ j → (bQ g E p i j).card ≤ 1
 extra : ∀ u ∈ W, cT g J u ≤ z
omit [Fintype V] in
lemma qt (g : A → V) (p : A → A) (i j : V) (E J : Finset A) :
  bQ g (E ∪ J) p i j = bQ g E p i j ∪ bQ g J p i j := by
 ext
 simp only [bQ,mem_filter,aM,mem_union]
 tauto
omit [Fintype V] in
lemma tC (g : A → V) (i j : V) (h : b9 p J) :
  (bQ g J p i j).card ≤ cT g J j := by
 rw [cT,← card_image_of_injective (bQ g J p i j) h.inv.injective]
 apply card_le_card
 intro a ha
 obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
 obtain ⟨hb,he⟩ := mem_filter.mp hb
 exact aM.mpr ⟨(h.closed _).mpr (aM.mp hb).1,he⟩
namespace fh
variable (h : fh g c p E J W l z)
include h
omit [Fintype V] in
lemma parts : b9 p J :=
 ⟨h.inv,h.added,fun _ hb => h.ne _ (mem_union_right _ hb)⟩
omit [Fintype V] in
lemma jj (hb : b ∈ J) : cL p (E ∪ J) b = E ∪ cL p J b := by
 have hd := h.sep.mono_right (h.parts.part hb)
 rw [cL,cL,union_sdiff_distrib,sdiff_eq_self_of_disjoint hd]
omit [Fintype V] in
lemma step (hb : b ∈ J) : fh g c p E (cL p J b) W l z := by
 have hs : E ∪ cL p J b ⊆ E ∪ J := union_subset_union le_rfl sdiff_subset
 have hh := h.tob9.smaller b
 rw [h.jj hb] at hh
 exact ⟨hh,h.sep.mono_right sdiff_subset,(h.parts.smaller b).closed,
  fun _ hx => h.d6 _ (hs hx),fun u hu =>
   (Nat.add_le_add_right (gY g hs u) l).trans (h.free u hu),h.simple,
  fun u hu => (gY g sdiff_subset u).trans (h.extra u hu)⟩
omit [Fintype V] in
lemma before (hb : b ∈ J) :
  kO g c p (cL p (E ∪ J) b) W (g b) (g (p b)) l z := by
 have h0 : b ∈ E ∪ J := mem_union_right _ hb
 have h1 := h.d6 b h0
 have h2 := h.d6 (p b) ((h.closed b).mpr h0)
 refine ⟨h.tob9.smaller b,h1,h2,fun _ hx => h.d6 _ (mem_sdiff.mp hx).1,?_,?_⟩
 ·intro u hu
  have hv := h.free u hu
  have hx := h.tob9.ks h0 g u
  omega
 ·intro u _ hn
  rw [h.jj hb,qt]
  have ht := h.parts.ks hb g (g (p b))
  rw [marks,f7] at ht
  have hv := h.extra _ h2
  have hx := tC g u (g (p b)) (h.parts.smaller b)
  exact (card_union_le _ _).trans (by have := h.simple _ _ hn; omega)
end fh
end ab.ak
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
variable {W : Finset V}
def bq (g : A → V) (p : A → A) (J : Finset A) (l z : ℕ) :=
 (∑ b ∈ J, eB l z (g b) (g (p b)))/2
def dG (g : A → V) (p : A → A) (J : Finset A) :=
 J.filter fun b => g b = g (p b)
omit [Fintype V] in
lemma tg (l z : ℕ) (i j : V) : eB l z i j = eB l z j i := by
 simp only [eB,eq_comm]
omit [Fintype V] in
lemma nT (g : A → V) (p : A → A) (J : Finset A) (l z : ℕ) :
  bq g p J l z =
  J.card * a7 l z / 2 + (dG g p J).card * (bS l-a7 l z) / 2 := by
 have he : ∑ b ∈ J, eB l z (g b) (g (p b)) =
   (∑ _ ∈ J, a7 l z) + ∑ _ ∈ dG g p J, (bS l-a7 l z) := by
  rw [dG,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold eB
  split <;> ring
 rw [bq,he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
 ring
omit [Fintype V] in
lemma oi (g : A → V) (l z : ℕ) (hp : b9 p J) (hb : b ∈ J) :
  bq g p J l z = eB l z (g b) (g (p b)) + bq g p (cL p J b) l z := by
 have hs := sum_sdiff (hp.part hb) (f:=fun b => eB l z (g b) (g (p b)))
 rw [pair,sum_insert (by simpa using (hp.ne _ hb).symm),sum_singleton,hp.inv,
  tg l z (g (p b))] at hs
 rw [bq,bq,cL,pair]
 linarith only [hs]
lemma fh.bound (h : fh g c p E J W l z) (hl : 1 ≤ l) :
  mass g c p (E ∪ J) ≤ exp (bq g p J l z) * mass g c p E := by
 induction J using Finset.strongInductionOn with
 | _ J ih =>
  rcases J.eq_empty_or_nonempty with rfl|⟨b,hb⟩
  ·simp [bq]
  have hx : cL p J b ⊂ J :=
   ⟨sdiff_subset,fun hs => (mem_sdiff.mp (hs hb)).2 (by simp [pair])⟩
  have hh := w8 hl h.tob9 (mem_union_right E hb) (h.before hb)
  rw [h.jj hb] at hh
  rw [oi g l z h.parts hb,exp_add,mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (ih _ hx (h.step hb)) (exp_pos _).le)
end ab.ak
namespace ab.aw
open Real Finset
open scoped Classical
variable {V : Type} {S A : Finset V} {p : V → V} {x : V}
structure cM (S A : Finset V) (p : V → V) : Prop extends aB S p where
 flip : ∀ x ∈ S, (p x ∈ A ↔ x ∉ A)
lemma cM.vN (h : cM S A p) (ha : A ⊆ S) (hx : x ∈ A) : p x ∈ S \ A :=
 mem_sdiff.mpr ⟨h.bY (ha hx),fun he => (h.flip x (ha hx)).mp he hx⟩
lemma cM.vc (h : cM S A p) (hx : x ∈ S \ A) : p x ∈ A :=
 (h.flip x (mem_sdiff.mp hx).1).mpr (mem_sdiff.mp hx).2
def cM.toEquiv (h : cM S A p) (ha : A ⊆ S) : (↥A ≃ ↥(S \ A)) where
 toFun x := ⟨p x,h.vN ha x.property⟩
 invFun y := ⟨p y,h.vc y.property⟩
 left_inv _ := Subtype.ext (h.inv _)
 right_inv _ := Subtype.ext (h.inv _)
lemma cM.balance (h : cM S A p) (ha : A ⊆ S) : 2*A.card = S.card := by
 have he := Fintype.card_congr (h.toEquiv ha)
 rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset ha] at he
 have := card_le_card ha
 omega
def bZ (e : ↥A ≃ ↥(S \ A)) (x : V) : V :=
 if h : x ∈ A then e ⟨x,h⟩ else if h : x ∈ S \ A then e.symm ⟨x,h⟩ else x
lemma eF (e : ↥A ≃ ↥(S \ A)) (hx : x ∈ A) :
  bZ (S:=S) (A:=A) e x = (e ⟨x,hx⟩).val := by
 rw [bZ,dif_pos hx]
lemma eN (e : ↥A ≃ ↥(S \ A)) (hx : x ∈ S \ A) :
  bZ (S:=S) (A:=A) e x = (e.symm ⟨x,hx⟩).val := by
 rw [bZ,dif_neg (mem_sdiff.mp hx).2,dif_pos hx]
lemma oE (ha : A ⊆ S) (e : ↥A ≃ ↥(S \ A)) :
  cM S A (bZ e) := by
 have ho (x : V) (hx : x ∉ S) : bZ e x = x := by
  rw [bZ,dif_neg (fun h => hx (ha h)),dif_neg (fun h => hx (mem_sdiff.mp h).1)]
 have hf (x : V) (hx : x ∈ S) : bZ e x ∈ A ↔ x ∉ A := by
  by_cases h : x ∈ A
  ·rw [eF e h]
   exact iff_of_false (mem_sdiff.mp (e ⟨x,h⟩).property).2 (not_not.mpr h)
  ·have hh := mem_sdiff.mpr ⟨hx,h⟩
   rw [eN e hh]
   exact iff_of_true (e.symm ⟨x,hh⟩).property h
 refine ⟨⟨?_,?_⟩,hf⟩
 ·intro x
  by_cases hx : x ∈ S
  ·by_cases h : x ∈ A
   ·rw [eF e h,eN e (e ⟨x,h⟩).property]
    simp
   ·have hh := mem_sdiff.mpr ⟨hx,h⟩
    rw [eN e hh,eF e (e.symm ⟨x,hh⟩).property]
    simp
  ·rw [ho x hx,ho x hx]
 ·intro x
  constructor
  ·intro hn
   by_contra hx
   exact hn (ho x hx)
  ·intro hx h
   have h1 := hf x hx
   rw [h] at h1
   exact iff_not_self h1
end ab.aw
namespace ab.aw
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S A : Finset V} {p : V → V}
def cross (S A : Finset V) := univ.filter (cM S A)
@[simp] lemma f0 : p ∈ cross S A ↔ cM S A p := by simp [cross]
def rQ (ha : A ⊆ S) : ↥(cross S A) ≃ (↥A ≃ ↥(S \ A)) where
 toFun p := (f0.mp p.property).toEquiv ha
 invFun e := ⟨bZ e,f0.mpr (oE ha e)⟩
 left_inv p := by
  have h := f0.mp p.property
  apply Subtype.ext
  funext i
  change bZ (h.toEquiv ha) i = p.val i
  by_cases hi : i ∈ A
  ·rw [eF _ hi]; rfl
  by_cases hs : i ∈ S
  ·rw [eN _ (mem_sdiff.mpr ⟨hs,hi⟩)]; rfl
  rw [bZ,dif_neg hi,dif_neg (fun h => hs (mem_sdiff.mp h).1),h.fL hs]
 right_inv e := by
  ext x
  exact eF e x.property
lemma rA (ha : A ⊆ S) (hb : 2*A.card = S.card) :
  (cross S A).card = (S.card/2).factorial := by
 have h : Fintype.card ↥A = Fintype.card ↥(S \ A) := by
  rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset ha]
  omega
 obtain ⟨e⟩ := Fintype.card_eq.mp h
 have hh := Fintype.card_congr (rQ ha)
 rw [Fintype.card_equiv e,Fintype.card_coe,Fintype.card_coe,show A.card=S.card/2 by omega] at hh
 exact hh
end ab.aw
namespace ab.aw
open Real Finset
open scoped Classical
variable {V : Type} {p q : V → V} {S : Finset V}
def orbit (f : V → V) (x : V) : Set V :=
 {y | ∃ i : ℕ, (f^[i]) x = y ∨ (f^[i]) y = x}
lemma q4 (f : V → V) (x : V) : x ∈ orbit f x := ⟨0,Or.inl rfl⟩
lemma qo {f : V → V} (hf : Function.Injective f) (x : V) :
  orbit f (f x) = orbit f x := by
 ext y
 constructor
 ·rintro ⟨n,h|h⟩
  ·exact ⟨n+1,Or.inl (by rw [Function.iterate_succ_apply,h])⟩
  ·cases n with
   | zero =>
    have hh : y = f x := h
    exact ⟨1,Or.inl hh.symm⟩
   | succ n =>
    rw [Function.iterate_succ_apply'] at h
    exact ⟨n,Or.inr (hf h)⟩
 ·rintro ⟨n,h|h⟩
  ·cases n with
   | zero =>
    have hh : x = y := h
    exact ⟨1,Or.inr (congrArg f hh.symm)⟩
   | succ n =>
    rw [Function.iterate_succ_apply] at h
    exact ⟨n,Or.inl h⟩
  ·exact ⟨n+1,Or.inr (by rw [Function.iterate_succ_apply',h])⟩
lemma mH (hp : aB S p) (hq : aB S q) (n : ℕ) {x : V} (hx : x ∈ S) :
  ((p ∘ q)^[n]) x ≠ q x := by
 induction n using Nat.strong_induction_on generalizing x with
 | h n ih =>
  rcases n with _|(_|m)
  ·exact ((hq.move x).mpr hx).symm
  ·exact (hp.move _).mpr (hq.bY hx)
  ·intro h
   rw [Function.iterate_succ_apply',Function.comp_apply,
    Function.iterate_succ_apply] at h
   have h1 := congrArg p h
   rw [hp.inv] at h1
   have h2 := congrArg q h1
   rw [hq.inv] at h2
   exact ih m (by omega) (hp.bY (hq.bY hx)) h2
lemma vl (hp : aB S p) (hq : aB S q) {x : V} (hx : x ∈ S) :
  orbit (p ∘ q) x ≠ orbit (p ∘ q) (q x) := by
 intro he
 have hu := q4 (p ∘ q) (q x)
 rw [← he] at hu
 obtain ⟨n,h|h⟩ := hu
 ·exact mH hp hq n hx h
 ·exact mH hp hq n (hq.bY hx) (h.trans (hq.inv x).symm)
def select (s : Set (Set V)) : Set V :=
 if h : ∃ c, c ∈ s then Classical.choose h else ∅
def eO (a b : Set V) : Prop := select {a,b} = a
lemma kF {a b : Set V} (h : a ≠ b) : eO b a ↔ ¬eO a b := by
 unfold eO
 have hm : select {a,b} ∈ ({a,b} : Set (Set V)) := by
  have hh : ∃ c : Set V, c ∈ ({a,b} : Set (Set V)) := ⟨a,by simp⟩
  rw [select,dif_pos hh]
  exact Classical.choose_spec hh
 rw [Set.pair_comm b a]
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
 rcases hm with he|he
 ·simp [he,h]
 ·simp [he,h.symm]
lemma kI (hp : aB S p) (hq : aB S q) :
  ∃ c : V → Prop, ∀ x ∈ S, (c (p x) ↔ ¬c x) ∧ (c (q x) ↔ ¬c x) := by
 let f := p ∘ q
 have hi : Function.Injective f := hp.inv.injective.comp hq.inv.injective
 refine ⟨fun x => eO (orbit f x) (orbit f (q x)),?_⟩
 intro x hx
 have hh := kF (vl hp hq hx)
 have he (y : V) : orbit f (p y) = orbit f (q y) := by
  have h := qo hi (q y)
  rwa [show f (q y) = p y by simp only [f,Function.comp_apply,hq.inv y]] at h
 dsimp only
 rw [← he (p x),hp.inv,hq.inv,he x]
 exact ⟨hh,hh⟩
end ab.aw
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : cY V} {X : aP V}
def flags (G : SimpleGraph V) : Finset (V × V) := univ.filter fun x => G.Adj x.1 x.2
def reverse (G : SimpleGraph V) (x : V × V) := if G.Adj x.1 x.2 then x.swap else x
def ck (m : cY V) (x : V × V) := (x.1, m x.1 x.2)
def oC (G : SimpleGraph V) (X : aP V) (m : cY V) := ∀ i, cM (bk G i) (X i) (m i)
def directed (G : SimpleGraph V) := univ.filter (av G)
def compatible (G : SimpleGraph V) (m : cY V) := (directed G).filter fun X => oC G X m
@[simp] lemma b6 : X ∈ directed G ↔ av G X := by simp [directed]
@[simp] lemma d8 : X ∈ compatible G m ↔ av G X ∧ oC G X m := by
 simp [compatible]
@[simp] lemma dq {i j : V} : (i,j) ∈ flags G ↔ G.Adj i j := by simp [flags]
lemma ej (G : SimpleGraph V) : aB (flags G) (reverse G) := by
 constructor
 ·rintro ⟨i,j⟩
  by_cases h : G.Adj i j
  ·simp [reverse,h,h.symm]
  ·simp [reverse,h]
 ·rintro ⟨i,j⟩
  by_cases h : G.Adj i j
  ·simp [reverse,h,h.ne']
  ·simp [reverse,h]
lemma fO (hm : m ∈ aF G) : aB (flags G) (ck m) := by
 have h := c9.mp hm
 constructor
 ·rintro ⟨i,j⟩
  exact Prod.ext rfl ((h i).inv j)
 ·rintro ⟨i,j⟩
  simp [ck,(h i).move]
lemma iu (hm : m ∈ aF G) : (compatible G m).Nonempty := by
 obtain ⟨c,hc⟩ := kI (fO hm) (ej G)
 let X := fun i => (bk G i).filter (fun j => c (i,j))
 have hx (i j : V) : j ∈ X i ↔ G.Adj i j ∧ c (i,j) := by simp [X]
 have hr (i j : V) (e : G.Adj i j) : c (j,i) ↔ ¬c (i,j) := by
  simpa only [reverse,if_pos e,Prod.swap_prod_mk] using (hc _ (dq.mpr e)).2
 refine ⟨X,d8.mpr ⟨⟨?_,?_⟩,?_⟩⟩
 ·intro i j
  rw [hx,hx]
  refine ⟨fun e => ?_,fun h => h.elim And.left (fun he => he.1.symm)⟩
  by_cases h : c (i,j)
  ·exact Or.inl ⟨e,h⟩
  ·exact Or.inr ⟨e.symm,(hr i j e).mpr h⟩
 ·intro i j h1 h2
  rw [hx] at h1 h2
  exact (hr i j h1.1).mp h2.2 h1.2
 ·intro i
  have h := c9.mp hm i
  refine ⟨h,fun j hj => ?_⟩
  have h1 := (hc (i,j) (dq.mpr (aC.mp hj))).1
  rw [hx,hx,and_iff_right (aC.mp (h.bY hj)),and_iff_right (aC.mp hj)]
  exact h1
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : cY V} {X Y : aP V}
def aS (X Y : aP V) := fun i => symmDiff (Y i) (X i)
omit [Fintype V] in
lemma cG (X Y : aP V) : aS X (aS X Y) = Y := by
 funext i
 exact symmDiff_symmDiff_cancel_right _ _
lemma gz (hx : ∀ i, X i ⊆ bk G i) (hy : ∀ i, Y i ⊆ bk G i) (i : V) :
  aS X Y i ⊆ bk G i := by
 intro j h
 rw [aS,mem_symmDiff] at h
 exact h.elim (fun h => hy i h.1) (fun h => hx i h.1)
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {X Y : aP V} {m : cY V} {T U : Finset (V × V)} {i j : V}
def bits (X : aP V) := univ.filter (fun x : V × V => x.2 ∈ X x.1)
def aK (T : Finset (V × V)) := fun i => univ.filter (fun j => (i,j) ∈ T)
@[simp] lemma aN : (i,j) ∈ bits X ↔ j ∈ X i := by simp [bits]
@[simp] lemma aT : j ∈ aK T i ↔ (i,j) ∈ T := by simp [aK]
@[simp] lemma cm (T : Finset (V × V)) : bits (aK T) = T := by
 ext ⟨i,j⟩; simp
@[simp] lemma cC (X : aP V) : aK (bits X) = X := by
 ext i j; simp
lemma dx (T : Finset (V × V)) (i : V) :
  (T.filter (fun x => x.1 = i)).card = (aK T i).card := by
 refine card_bij' (fun x _ => x.2) (fun j _ => (i,j)) ?_ ?_ ?_ ?_
 ·rintro ⟨a,b⟩ h
  obtain ⟨h,e⟩ := mem_filter.mp h
  change a = i at e
  subst a
  exact aT.mpr h
 ·intro j h
  exact mem_filter.mpr ⟨aT.mp h,rfl⟩
 ·rintro ⟨a,b⟩ h
  exact Prod.ext (mem_filter.mp h).2.symm rfl
 ·intro _ _; rfl
lemma kW {T : Finset (V × V)} (hi : Set.InjOn Prod.fst (↑T : Set (V × V))) (i : V) :
  (aK T i).card ≤ 1 := by
 apply card_le_one.mpr
 intro a ha b hb
 exact congrArg Prod.snd (hi (aT.mp ha) (aT.mp hb) rfl)
lemma ov : bits X ⊆ bits Y ↔ ∀ i, X i ⊆ Y i := by
 constructor
 ·intro h i j hj
  exact aN.mp (h (aN.mpr hj))
 ·rintro h ⟨i,j⟩ hj
  exact aN.mpr (h _ (aN.mp hj))
lemma b8 (h : ∀ i, X i ⊆ bk G i) : bits X ⊆ flags G := by
 rintro ⟨i,j⟩ h1
 exact dq.mpr (aC.mp (h _ (aN.mp h1)))
lemma bm : accepts X m ↔ au (ck m) (bits X) := by
 constructor
 ·rintro h ⟨i,j⟩
  exact aN.trans ((h i j).trans aN.symm)
 ·intro h i j
  exact aN.symm.trans ((h (i,j)).trans aN)
lemma ax.even (h : ax G S X) : Even (bits X).card := by
 apply cu (ej G) (b8 h.es)
 rintro ⟨i,j⟩
 by_cases he : G.Adj i j
 ·simpa only [reverse,if_pos he,Prod.swap_prod_mk,aN] using (h.sym j i)
 ·simp [reverse,he]
lemma ax.diff (hx : ax G S X) (hy : ax G S Y) :
  ax G S (fun i => X i \ Y i) := by
 refine ⟨fun i => sdiff_subset.trans (hx.sub i),?_⟩
 intro i j
 simp only [mem_sdiff,hx.sym i j,hy.sym i j]
lemma ax.aS (hx : ax G S X) (hy : ax G S Y) :
  ax G S (an.aS X Y) := by
 constructor
 ·intro i j hj
  rw [an.aS,mem_symmDiff] at hj
  exact hj.elim (fun h => hy.sub i h.1) (fun h => hx.sub i h.1)
 ·intro i j
  simp only [an.aS,mem_symmDiff,hx.sym i j,hy.sym i j]
end ab.an
namespace ab.aw
open Real Finset
open scoped Classical
variable {V : Type} {S T A B Y : Finset V} {p q : V → V}
lemma ng (hp : aB S p) (hy : ¬ au p Y) :
  ∃ B ∈ classes S p, character B Y = -1 := by
 unfold au at hy
 obtain ⟨x,hx⟩ := not_forall.mp hy
 have hs : x ∈ S := by
  by_contra h
  exact hx (by rw [hp.fL h])
 have hb : {x,p x} ∈ classes S p := by
  refine al.mpr ⟨insert_subset hs (singleton_subset_iff.mpr (hp.bY hs)),?_⟩
  intro y
  have h1 : p y = x ↔ y = p x := ⟨fun h => by rw [← h,hp.inv],fun h => by rw [h,hp.inv]⟩
  simp only [mem_insert,mem_singleton,hp.inv.injective.eq_iff,h1,or_comm]
 refine ⟨_,hb,?_⟩
 by_cases h : x ∈ Y
 ·have h1 : p x ∉ Y := fun h' => hx (iff_of_true h' h)
  have h2 : {x,p x} ∩ Y = {x} := by
   ext y; simp only [mem_singleton,mem_insert,mem_inter]; grind
  simp [character,h2]
 ·have h1 : p x ∈ Y := by by_contra he; exact hx (iff_of_false he h)
  have h2 : {x,p x} ∩ Y = {p x} := by
   ext y; simp only [mem_singleton,mem_insert,mem_inter]; grind
  simp [character,h2]
lemma gb [Fintype V] (hp : aB S p) (Y : Finset V) :
  (∑ A ∈ classes S p, character A Y) =
    if au p Y then ((classes S p).card:ℝ) else 0 := by
 split
 next hy =>
  have he (A) (ha : A ∈ classes S p) : character A Y = 1 := by
   obtain ⟨hs,hp'⟩ := al.mp ha
   exact (cu hp (inter_subset_left.trans hs) (hp'.inter hy)).neg_one_pow
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]
 next hy =>
  obtain ⟨B,hb,hh⟩ := ng hp hy
  have he : (∑ A ∈ classes S p, character A Y) =
    ∑ A ∈ classes S p, - character A Y := by
   refine sum_nbij' (fun A => symmDiff A B) (fun A => symmDiff A B)
    (fun _ h => fD h hb) (fun _ h => fD h hb)
    (fun _ _ => symmDiff_symmDiff_cancel_right _ _)
    (fun _ _ => symmDiff_symmDiff_cancel_right _ _) (fun A _ => ?_)
   simp [sB,hh]
  rw [sum_neg_distrib] at he
  linarith
lemma qc [Fintype V] (hp : aB S p) (hq : aB T q) :
  (classes S p).card * (((classes T q).filter (au p)).card:ℝ) =
  (classes T q).card * (((classes S p).filter (au q)).card:ℝ) := by
 have he : (∑ Y ∈ classes T q, ∑ A ∈ classes S p, character A Y) =
   ∑ A ∈ classes S p, ∑ Y ∈ classes T q, character Y A := by
  rw [sum_comm]
  exact sum_congr rfl fun A _ => sum_congr rfl fun Y _ => th _ _
 simp only [gb hp,gb hq,← sum_filter,sum_const,nsmul_eq_mul] at he
 linarith only [he]
end ab.aw
namespace ab.aw
open Real Finset
open scoped Classical
variable {V : Type} {S T A B Y : Finset V} {p q : V → V}
def saturate (S : Finset V) (p : V → V) (T : Finset V) :=
 S.filter fun i => i ∈ T ∨ p i ∈ T
@[simp] lemma e8 {i : V} :
  i ∈ saturate S p T ↔ i ∈ S ∧ (i ∈ T ∨ p i ∈ T) := by simp [saturate]
lemma aB.m9 (hp : aB S p) (T : Finset V) :
  saturate S p T ∈ classes S p := by
 refine al.mpr ⟨filter_subset _ _,fun i => ?_⟩
 simp only [e8,hp.cU i,hp.inv i,or_comm]
lemma cM.mZ (ha : cM S A p) (hs : A ⊆ S) :
  (classes S p).card = 2^(S.card/2) := by
 have hh := ha.balance hs
 rw [show S.card / 2 = A.card by omega,← card_powerset A]
 refine card_bij' (fun T _ => A ∩ T) (fun T _ => saturate S p T)
  (fun T _ => mem_powerset.mpr inter_subset_left)
  (fun T _ => ha.toaB.m9 T) ?_ ?_
 ·intro T ht
  obtain ⟨ht,hp⟩ := al.mp ht
  ext i
  rw [e8,mem_inter,mem_inter,hp i]
  by_cases hi : i ∈ S
  ·rw [ha.flip i hi]; tauto
  ·have hn : i ∉ T := fun h => hi (ht h)
   tauto
 ·intro T ht
  have ht' := mem_powerset.mp ht
  ext i
  rw [mem_inter,e8]
  constructor
  ·rintro ⟨hi,hi',hx|hx⟩
   ·exact hx
   ·exact ((ha.flip i hi').mp (ht' hx) hi).elim
  ·intro h
   exact ⟨ht' h,hs (ht' h),Or.inl h⟩
lemma aB.gw [Fintype V] (hp : aB S p) :
  (classes S p).card = 2^(S.card/2) := by
 obtain ⟨c,hc⟩ := kI hp hp
 have h : cM S (S.filter c) p := by
  refine ⟨hp,fun i hi => ?_⟩
  simp [hp.bY hi,hi,(hc i hi).1]
 exact h.mZ (filter_subset _ _)
end ab.aw
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {m : cY V} {i j : V} {d : ℕ}
def inside (G : SimpleGraph V) (S : Finset V) : Finset (V × V) := bits (aE G S)
def br (G : SimpleGraph V) (S : Finset V) :=
 aw.jj (inside G S) (reverse G)
@[simp] lemma dy : (i,j) ∈ inside G S ↔ j ∈ aE G S i := aN
lemma rd (G : SimpleGraph V) (S : Finset V) :
  inside G S ⊆ flags G := b8 (eH G S)
lemma fE (h : j ∈ aE G S i) :
  br G S (i,j) = (j,i) := by
 simp [br,aw.jj,h,reverse,(ai.mp h).2.2]
lemma e7 (G : SimpleGraph V) (S : Finset V) :
  aB (inside G S) (br G S) := by
 apply (ej G).restrict (rd G S)
 rintro ⟨i,j⟩
 by_cases h : G.Adj i j
 ·simp only [reverse,if_pos h,Prod.swap_prod_mk,dy]
  exact cv
 ·simp [reverse,h]
lemma gf : au (br G S) (bits X) ↔
  ∀ i j, j ∈ aE G S i → (j ∈ X i ↔ i ∈ X j) := by
 constructor
 ·intro h i j e
  have hh := h (i,j)
  rw [fE e,aN,aN] at hh
  exact hh.symm
 ·rintro h ⟨i,j⟩
  by_cases e : j ∈ aE G S i
  ·rw [fE e,aN,aN]
   exact (h i j e).symm
  ·rw [(e7 G S).fL (mt dy.mp e)]
lemma d4 : bits X ∈ classes (inside G S) (br G S) ↔ ax G S X := by
 rw [al,gf,inside,ov]
 constructor
 ·rintro ⟨h,k⟩
  refine ⟨h,fun i j => ?_⟩
  by_cases e : j ∈ aE G S i
  ·exact k _ _ e
  exact iff_of_false (fun hv => e (h i hv)) (fun hb => e (cv.mp (h j hb)))
 ·exact fun h => ⟨h.sub,fun i j _ => h.sym i j⟩
lemma tj (G : SimpleGraph V) (S : Finset V) (m : cY V) :
  ((classes (inside G S) (br G S)).filter (au (ck m))).card =
     (hZ G S m).card := by
 symm
 refine card_bij' (fun X _ => bits X) (fun Y _ => aK Y) ?_ ?_
  (fun _ _ => cC _) (fun _ _ => cm _)
 ·intro X hx
  rwa [mem_filter,d4,← bm,← bJ]
 ·intro Y hy
  rwa [bJ,← d4,bm,cm,← mem_filter]
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {X : aP V}
def weight (G : SimpleGraph V) (X : aP V) := ∏ i, mu (deg G i) (X i).card
lemma dt (G : SimpleGraph V) (X : aP V) : 0 ≤ weight G X :=
 prod_nonneg fun _ _ => wB _ _
lemma iN (he : ag G) (h : ∀ i, X i ⊆ bk G i) :
  ((used G X).card:ℝ) = (aF G).card * weight G X := by
 rw [used,aF,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,
  weight,← prod_mul_distrib]
 exact prod_congr rfl fun i _ => wa (he i) (h i)
lemma fu (G : SimpleGraph V) (X : aP V) :
  (aF G).filter (accepts X) = used G X := by
 ext; simp only [jZ,mem_filter]
lemma eD (G : SimpleGraph V) (S : Finset V) (f : cY V → ℝ) :
  ∑ m ∈ aF G, b3 G S m*f m =
   ∑ X ∈ bn G S, ∑ m ∈ used G X, f m := by
 have hh (m : cY V) : b3 G S m*f m =
   ∑ X ∈ bn G S, if accepts X m then f m else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
 simp_rw [hh]
 rw [sum_comm]
 exact sum_congr rfl fun X _ => by rw [← sum_filter,fu]
lemma weights (he : ag G) (S : Finset V) :
  total G S = (aF G).card * ∑ X ∈ bn G S, weight G X := by
 have hh := eD G S (fun _ => 1)
 simp only [mul_one,sum_const,nsmul_eq_mul] at hh
 rw [total,hh,mul_sum]
 exact sum_congr rfl fun X h => iN he (ay.mp h).es
lemma expansion (he : ag G) (S : Finset V) :
  F G S = ∑ X ∈ bn G S, weight G X := by
 have hp : 0 < ((aF G).card : ℝ) := by exact_mod_cast eu he
 rw [F,weights he S,mul_div_cancel_left₀ _ hp.ne']
lemma F_ge (he : ag G) (S : Finset V) : 1 ≤ F G S := by
 have h : (fun _ : V => (∅ : Finset V)) ∈ bn G S :=
  ay.mpr ⟨fun _ => empty_subset _,fun _ _ => by simp⟩
 rw [expansion he]
 refine le_trans ?_ (single_le_sum (f:=weight G) (fun _ _ => dt _ _) h)
 have hz (i : V) : mu (deg G i) (∅ : Finset V).card = 1 := db (he i)
 simp only [weight,hz,prod_const_one,le_refl]
lemma r6 (he : ag G) : F G ∅ = 1 := by
 let X := fun _ : V => (∅ : Finset V)
 have hx : bn G ∅ = {X} := by
  ext Y
  rw [ay,mem_singleton]
  constructor
  ·intro h
   funext i
   exact subset_empty.mp (by simpa [aE] using h.sub i)
  ·rintro rfl
   exact ⟨fun _ => empty_subset _,fun _ _ => by simp [X]⟩
 rw [expansion he,hx,sum_singleton,weight]
 exact prod_eq_one fun i _ => db (he i)
end ab.an
namespace ab.ak
open Real Finset aw
open scoped Classical
open an
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
@[simp] lemma t6 (X : aP V) (i : V) :
  cT Prod.fst (bits X) i = (X i).card := by
 rw [cT,aH,dx,cC]
lemma nM (G : SimpleGraph V) (X : aP V) :
  wt (deg G) (cT Prod.fst (bits X)) = weight G X := by
 simp [wt,weight]
lemma rF (he : ag G) (S : Finset V) :
  mass Prod.fst (deg G) (br G S) (inside G S) = F G S := by
 rw [expansion he]
 symm
 refine sum_bij' (fun X _ => bits X) (fun T _ => aK T) ?_ ?_
  (fun X _ => cC _) (fun T _ => cm _)
  (fun X _ => (nM G X).symm)
 ·intro X hx
  rwa [d4,← ay]
 ·intro T ht
  rwa [ay,← d4,cm]
lemma hY {A : Type} {E : Finset A} {a f : A → A}
  (ha : au a E) (hf : au f E) (h : ∀ b ∈ E, a b = f b) :
  classes E a = classes E f := by
 ext T
 simp only [al]
 refine and_congr_right fun hs => ?_
 apply forall_congr'
 intro b
 by_cases hb : b ∈ E
 ·rw [h b hb]
 ·have h1 : a b ∉ T := fun hh => hb ((ha _).mp (hs hh))
  have h2 : f b ∉ T := fun hh => hb ((hf _).mp (hs hh))
  simp only [h1,h2]
lemma nP (h : ∀ b ∈ inside G S, p b = br G S b) (i j : V) :
  (bQ Prod.fst (inside G S) p i j).card ≤ 1 := by
 have ht : bQ Prod.fst (inside G S) p i j ⊆ {(i,j)} := by
  rintro ⟨u,v⟩ hx
  obtain ⟨hx,hj⟩ := mem_filter.mp hx
  obtain ⟨hb,hi⟩ := aM.mp hx
  rw [h _ hb,fE (dy.mp hb)] at hj
  exact mem_singleton.mpr (Prod.ext hi hj)
 exact (card_le_card ht).trans_eq (card_singleton _)
local instance : DecidableEq (V × V) := Classical.typeDecidableEq _
def a9 (G : SimpleGraph V) (S : Finset V) (J : Finset (V × V))
  (p : V × V → V × V) :=
 ∑ X ∈ bn G S, ∑ R ∈ classes J p, wt (deg G)
  (cT Prod.fst (bits X ∪ R))
lemma fl (G : SimpleGraph V) (X : aP V) (R : Finset (V × V)) :
  wt (deg G) (cT Prod.fst (bits X ∪ R)) = weight G (fun i => X i ∪ aK R i) := by
 rw [wt,weight]
 refine prod_congr rfl fun i _ => ?_
 rw [cT,aH,dx]
 congr 2
 ext j
 simp
end ab.ak
namespace ab.Binomial
open Real Finset
def w (n : ℕ) : ℕ → ℝ
 | 0 => 1
 | j+1 => w n j * ((n:ℝ)-2*j)/(2*((j:ℝ)+1))
def T (n m : ℕ) (x : ℝ) := ∑ j ∈ range (m+1), w n j*x^j
lemma xg (n j : ℕ) :
  2*((j:ℝ)+1)*w n (j+1) = ((n:ℝ)-2*j)*w n j := by
 rw [w]
 field_simp
lemma xQ {n m : ℕ} (hm : 2*m ≤ n+1) : 0 ≤ w n m := by
 induction m with
 | zero => simp [w]
 | succ j ih =>
  have ht := ih (by omega)
  have hz : 0 ≤ (n:ℝ)-2*j := sub_nonneg.mpr (by exact_mod_cast (by omega : 2*j ≤ n))
  rw [w]
  positivity
lemma xG {n m : ℕ} (hm : 2*m ≤ n+1) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T n m x := by
 apply sum_nonneg
 intro i hi
 have h := mem_range.mp hi
 exact mul_nonneg (xQ (by omega)) (by positivity)
lemma differential (n m : ℕ) (x : ℝ) :
  ∃ u : ℝ, HasDerivAt (T n m) u x ∧
   2*(1+x)*u = n*T n m x + (2*(m:ℝ)-n)*w n m*x^m := by
 induction m with
 | zero =>
  refine ⟨0,?_,?_⟩
  ·rw [show T n 0 = fun _ => (1:ℝ) by funext z; simp [T,w]]
   exact hasDerivAt_const _ _
  ·simp [T,w]
 | succ j ih =>
  obtain ⟨u,hu,he⟩ := ih
  have hs : T n (j+1) = fun t => T n j t + w n (j+1)*t^(j+1) := by
   funext t
   rw [T,T,sum_range_succ]
  rw [hs]
  refine ⟨_,hu.add (((hasDerivAt_id' x).pow (j+1)).const_mul (w n (j+1))),?_⟩
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
  linear_combination he + x^j * xg n j
lemma T_zero (n m : ℕ) : T n m 0 = 1 := by
 unfold T
 rw [sum_eq_single_of_mem 0 (by simp)]
 ·simp [w]
 ·intro b _ hb
  rw [zero_pow hb,mul_zero]
lemma vd {n m : ℕ} (hn : 1 ≤ n) (ha : n ≤ 2*m) (hb : 2*m ≤ n+1)
  {z : ℝ} (hz : 0 ≤ z) :
  (√(1+z))^n ≤ T n m z := by
 let f (x : ℝ) := (T n m x)^2/(1+x)^n
 have hf : f 0 ≤ f z := by
  apply a6.aQ hz
  intro x hx
  have hp := hx.1
  have hx0 : 0 < 1+x := by positivity
  obtain ⟨u,hu,he⟩ := differential n m x
  have hd := (hu.pow 2).div (((hasDerivAt_id' x).const_add 1).pow n)
   (pow_ne_zero _ hx0.ne')
  refine ⟨_,hd,?_⟩
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  apply div_nonneg _ (sq_nonneg _)
  have hm : 0 ≤ 2*(m:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast ha)
  have hw := xQ hb
  have ht := xG hb hp
  rw [show (1+x)^n = (1+x)^(n-1)*(1+x) by rw [← pow_succ,Nat.sub_add_cancel hn]]
  have hpos : 0 ≤ T n m x * ((2*(m:ℝ)-n)*w n m*x^m) * (1+x)^(n-1) := by positivity
  linarith only [hpos,congrArg (fun t => T n m x * t * (1+x)^(n-1)) he]
 simp only [f,T_zero,one_pow,add_zero,div_one] at hf
 rw [le_div_iff₀ (by positivity),one_mul] at hf
 apply (pow_le_pow_iff_left₀ (by positivity) (xG hb hz) (by decide : 2 ≠ 0)).mp
 rw [← pow_mul,mul_comm,pow_mul,sq_sqrt (by positivity)]
 exact hf
end ab.Binomial
namespace ab.Angle
open Binomial Real Finset
lemma nh {d j : ℕ} (hd : 2*(j+1) ≤ d) :
  c8 (d-2*(j+1)) (j+1) =
   ((2*(j:ℝ)+1)/((d:ℝ)-1-2*j))*c8 (d-2*j) j := by
 have hs := kH (d-2*(j+1)) j
 rw [show d-2*(j+1)+2 = d-2*j by omega, Nat.cast_sub hd] at hs
 push_cast at hs
 have hd' : 2*((j:ℝ)+1) ≤ d := by exact_mod_cast hd
 rw [div_mul_eq_mul_div,eq_div_iff (by linarith : (d:ℝ)-1-2*j ≠ 0)]
 linarith only [hs]
lemma rD {n d j : ℕ} (hn : 1 ≤ n) (hd : n < d) (hj : 2*j ≤ n+1) :
  w n j * c8 (d-2*j) j ≤ H d * c j * ((n:ℝ)/(d-1:ℝ))^j := by
 have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
 have h1 : (n:ℝ)+1 ≤ d := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 induction j with
 | zero => simp [w]
 | succ j ih =>
  have ha : 2*j ≤ n+1 := by omega
  have hb : 2*(j+1) ≤ d := by omega
  have he : 2*((j:ℝ)+1) ≤ n+1 := by exact_mod_cast hj
  have hq : 0 < (d:ℝ)-1-2*j := by linarith
  have hm : 0 ≤ (n:ℝ)-2*j := by linarith
  have hv : ((n:ℝ)-2*j)/((d:ℝ)-1-2*j) ≤ (n:ℝ)/(d-1:ℝ) := by
   rw [div_le_div_iff₀ hq hp]
   nlinarith
  let b := (2*(j:ℝ)+1)/(2*((j:ℝ)+1))
  have hb0 : 0 < b := by unfold b; positivity
  have hc : c (j+1) = c j*b := by
   unfold b
   rw [← mul_div_assoc,eq_div_iff (by positivity)]
   linarith only [qM j]
  rw [nh hb, w, hc, pow_succ]
  calc
   _ = (w n j * c8 (d-2*j) j) * b * (((n:ℝ)-2*j)/((d:ℝ)-1-2*j)) := by
    unfold b; ring
   _ ≤ (H d * c j * ((n:ℝ)/(d-1:ℝ))^j)*b*((n:ℝ)/(d-1:ℝ)) := by
    have hh := dP d
    have hhp := r4 j
    exact mul_le_mul (mul_le_mul_of_nonneg_right (ih ha) hb0.le) hv
     (by positivity) (by positivity)
   _ = _ := by ring
end ab.Angle
namespace ab.Open
open Real
def G (x : ℝ) : ℝ := - log (1-x) / 2
@[simp] lemma rU : G 0 = 0 := by simp [G]
lemma r9 {x : ℝ} (hx : x < 1) :
  HasDerivAt G (1/(2*(1-x))) x := by
 have hp : 0 < 1-x := by linarith
 have hg := ((((hasDerivAt_id' x).const_sub 1).log hp.ne').neg.div_const 2)
 unfold G
 convert! hg using 1
 field_simp
lemma tangent {x y : ℝ} (hx : x < 1) (hy : y < 1) :
  2*(G x-G y) ≤ (x-y)/(1-x) := by
 have hp : 0 < 1-x := by linarith
 have hq : 0 < 1-y := by linarith
 have h := log_le_sub_one_of_pos (div_pos hq hp)
 rw [log_div hq.ne' hp.ne',div_sub_one hp.ne'] at h
 rw [show 1-y-(1-x) = x-y by ring] at h
 unfold G
 linarith
lemma support {x y : ℝ} (hx : x < 1) (hy : y < 1) :
  (x-y)/(1-y) ≤ 2*(G x-G y) := by
 have h := tangent hy hx
 rw [show y-x = -(x-y) by ring,neg_div] at h
 linarith
lemma inc {x y : ℝ} (h : x ≤ y) (hy : y < 1) : G x ≤ G y := by
 have hp : 0 < 1-x := by linarith
 unfold G
 linarith [log_le_log (by linarith : 0 < 1-y) (by linarith : 1-y ≤ 1-x)]
lemma nn {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) : 0 ≤ G x :=
 rU ▸ inc hx hu
lemma positive {x : ℝ} (hx : 0 < x) (hu : x < 1) : 0 < G x := by
 have := support hu zero_lt_one
 rw [rU,sub_zero,sub_zero,div_one] at this
 linarith
lemma lower {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) : x/(2-x) ≤ G x := by
 have hp : 0 < 1-x := by linarith
 have h := a6.lower (show 1 ≤ (1-x)⁻¹ by rw [one_le_inv₀ hp]; linarith)
 have eq : 2*((1-x)⁻¹-1)/((1-x)⁻¹+1) = 2*(x/(2-x)) := by
  have hu' : 0 < 2-x := by linarith
  field_simp
  ring
 rw [eq,log_inv] at h
 unfold G
 linarith
lemma mA {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) :
  y*G x ≤ x*G y := by
 have h1 := tangent (h.trans_lt hy) zero_lt_one
 rw [rU,sub_zero,sub_zero] at h1
 have h2 := support hy (h.trans_lt hy)
 have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h)
 have h4 := mul_le_mul_of_nonneg_left h2 hx
 rw [← mul_div_assoc,mul_comm (y-x) x] at h3
 rw [← mul_div_assoc] at h4
 linarith only [h3,h4]
def F (r x : ℝ) := G x-G (r*x)
lemma difference {r x u : ℝ} (hx : x < 1) (hu : u < 1) (hrx : r*x < 1)
  (hru : r*u < 1) :
  2*(F r x-F r u) = log (((1-u)*(1-r*x))/((1-x)*(1-r*u))) := by
 have a : 0 < 1-x := by linarith
 have b : 0 < 1-u := by linarith
 have c : 0 < 1-r*x := by linarith
 have d : 0 < 1-r*u := by linarith
 rw [log_div (mul_pos b c).ne' (mul_pos a d).ne',log_mul b.ne' c.ne',log_mul a.ne' d.ne']
 unfold F G
 ring
lemma sn {r x u : ℝ} (hx : x < 1) (hu : u < 1) (hrx : r*x < 1)
  (hru : r*u < 1) :
  2*(F r x-F r u) ≤ (1-r)*(x-u)/((1-x)*(1-r*u)) := by
 have a : 0 < 1-x := by linarith
 have b : 0 < 1-u := by linarith
 have c : 0 < 1-r*x := by linarith
 have d : 0 < 1-r*u := by linarith
 rw [difference hx hu hrx hru]
 refine (log_le_sub_one_of_pos (by positivity)).trans ?_
 rw [div_sub_one (mul_pos a d).ne']
 exact le_of_eq (by ring)
lemma r5 {r x u : ℝ} (hx : x < 1) (hu : u < 1) (hrx : r*x < 1)
  (hru : r*u < 1) :
  (1-r)*(x-u)/((1-u)*(1-r*x)) ≤ 2*(F r x-F r u) := by
 have h := sn hu hx hru hrx
 rw [show u-x = -(x-u) by ring,mul_neg,neg_div] at h
 linarith only [h]
lemma cE {r x : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (hx : x < 1) : r*x < 1 := by
 rcases hr.eq_or_lt with e|h
 ·rw [← e,zero_mul]; norm_num
 exact (mul_lt_of_lt_one_right h hx).trans_le hs
lemma wm {x u r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (h : u ≤ x) (hx : x < 1) :
  F r u ≤ F r x := by
 have hu := h.trans_lt hx
 have ha := cE hr hs hx
 have h0 : 0 ≤ (1-r)*(x-u)/((1-u)*(1-r*x)) :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h))
   (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr ha.le))
 linarith only [h0,r5 hx hu ha (cE hr hs hu)]
end ab.Open
namespace ab.Wallis
open Real Angle
def C := log (π/2) / 2
def se (n : ℕ) : ℝ := log (H n) + C + log n/2
def err (n : ℕ) := se n + 1/(4*(n:ℝ))
lemma kL : Antitone H := by
 intro a b h
 exact div_le_div_of_nonneg_right (integral_sin_pow_antitone h) pi_pos.le
lemma product (n : ℕ) :
  H n * H (n+1) = 2/(π*((n:ℝ)+1)) := by
 induction n with
 | zero => simp [wC]
 | succ n ih =>
  rw [kb n,mul_left_comm (H (n+1)),mul_comm (H (n+1)),ih]
  push_cast
  have := pi_pos
  field_simp
  ring
lemma iW (n : ℕ) :
  log (H n) + log (H (n+1)) = -2*C-log ((n:ℝ)+1) := by
 rw [← log_mul (dP _).ne' (dP _).ne',product,C,log_div (by norm_num) (by positivity),
  log_mul pi_pos.ne' (by positivity),log_div pi_pos.ne' (by norm_num)]
 ring
lemma xS {n : ℕ} (hn : 1 ≤ n) : -(1/(2*(n:ℝ))) ≤ se n ∧ se n ≤ 0 := by
 have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
 have hl := iW n
 have hm := log_le_log (dP _) (kL (Nat.le_succ n))
 have hh := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
 rw [log_div (by positivity) hn0.ne',div_sub_one hn0.ne',
  show (n:ℝ)+1-n = 1 by ring] at hh
 constructor
 ·rw [se,show (1:ℝ)/(2*n) = (1/n)/2 by ring]
  linarith
 ·have hu := iW (n-1)
  rw [Nat.sub_add_cancel hn,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel] at hu
  have h := log_le_log (dP _) (kL (Nat.sub_le n 1))
  unfold se
  linarith
lemma increment {n : ℕ} (hn : 1 ≤ n) :
  se (n+2)-se n = log (1+1/((n:ℝ)*(n+2)))/2 := by
 have hp : 0 < (n:ℝ) := by exact_mod_cast hn
 have he : 1+1/((n:ℝ)*(n+2)) = ((n:ℝ)+1)^2/(n*((n:ℝ)+2)) := by
  field_simp
  ring
 rw [se,se,kb,log_mul (by positivity) (dP _).ne',
  log_div (by positivity) (by positivity),he,log_div (by positivity) (by positivity),
  log_pow,log_mul (by positivity) (by positivity)]
 push_cast
 ring
lemma g5 {n : ℕ} (hn : 1 ≤ n) :
  -(1/(2*(n:ℝ))) ≤ err n ∧ err n ≤ 1/(2*(n:ℝ)) := by
 have h := xS hn
 have hp : 0 < (n:ℝ) := by exact_mod_cast hn
 have hc : 0 < 1/(4*(n:ℝ)) := by positivity
 rw [err, show (1:ℝ)/(2*n)=2*(1/(4*n)) by ring]
 rw [show (1:ℝ)/(2*n)=2*(1/(4*n)) by ring] at h
 constructor <;> linarith
lemma rO {n : ℕ} (hn : 1 ≤ n) :
  err (n+2) ≤ err n ∧
  err n - err (n+2) ≤ 1/(24*(n:ℝ)^3) - 1/(24*((n:ℝ)+2)^3) := by
 have hp : 0 < (n:ℝ) := by exact_mod_cast hn
 let y := 1/((n:ℝ)*(n+2))
 have hy : 0 < y := by unfold y; positivity
 have h1 : err n-err (n+2) = (y-log (1+y))/2 := by
  have hh : se (n+2)-se n = log (1+y)/2 := increment hn
  rw [err,err,show se (n+2) = se n+log (1+y)/2 by linarith only [hh]]
  push_cast
  unfold y
  field_simp
  ring
 have h2 := log_le_sub_one_of_pos (by positivity : 0 < 1+y)
 have h3 := a6.lower (by linarith : 1 ≤ 1+y)
 have h4 : y-y^2/2 ≤ log (1+y) := by
  refine le_trans ?_ h3
  field_simp
  nlinarith [pow_pos hy 3]
 constructor
 ·linarith
 ·have he : 1/(24*(n:ℝ)^3) - 1/(24*((n:ℝ)+2)^3) = y^2/4 + y^3/3 := by
   unfold y
   field_simp
   ring
  linarith [pow_pos hy 3]
end ab.Wallis
namespace ab.Wallis
def R (n : ℕ) := 1/(24*(n:ℝ)^3)
lemma compare {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
  err (n+2*k) ≤ err n ∧ err n - R n ≤ err (n+2*k) - R (n+2*k) := by
 induction k with
 | zero => simp
 | succ k ih =>
  have hs := rO (show 1 ≤ n+2*k by omega)
  rw [Nat.mul_succ,← Nat.add_assoc]
  refine ⟨hs.1.trans ih.1,ih.2.trans ?_⟩
  rw [R,R,Nat.cast_add (n+2*k),Nat.cast_ofNat]
  linarith only [hs.2]
lemma xI (n : ℕ) {a : ℝ} (h : 0 < a) :
  ∃ k : ℕ, 1/(2*(((n+2*k:ℕ):ℝ))) < a := by
 obtain ⟨k,hk⟩ := exists_nat_gt (1/a)
 have hk' : 0 < (k:ℝ) := (by positivity : 0 < 1/a).trans hk
 refine ⟨k,?_⟩
 push_cast
 rw [div_lt_iff₀ (by positivity)]
 rw [div_lt_iff₀ h] at hk
 nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h.le]
lemma ur {n : ℕ} (hn : 1 ≤ n) :
  0 ≤ err n ∧ err n ≤ 1/(24*(n:ℝ)^3) := by
 constructor
 ·by_contra! h
  obtain ⟨k,hk⟩ := xI n (neg_pos.mpr h)
  have hp := (g5 (show 1 ≤ n+2*k by omega)).1
  linarith only [hp,hk,(compare hn k).1]
 ·change err n ≤ R n
  by_contra! h
  obtain ⟨k,hk⟩ := xI n (sub_pos.mpr h)
  have hp := (g5 (show 1 ≤ n+2*k by omega)).2
  have hr : 0 ≤ R (n+2*k) := by unfold R; positivity
  linarith only [hp,hk,hr,(compare hn k).2]
end ab.Wallis
namespace ab.dD
open Real Wallis
lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
  log x - log y ≤ (x-y)/y := by
 have h := log_le_sub_one_of_pos (div_pos hx hy)
 rwa [log_div hx.ne' hy.ne', div_sub_one hy.ne'] at h
lemma support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
  (x-y)/x ≤ log x - log y := by
 have h := tangent hy hx
 rw [show y-x = -(x-y) by ring,neg_div] at h
 linarith
lemma tE {x : ℝ} (hx : 0 ≤ x) : x-x^2/2 ≤ log (1+x) := by
 refine le_trans ?_ (a6.lower (by linarith : 1 ≤ 1+x))
 field_simp
 nlinarith [pow_nonneg hx 3]
lemma wA {x : ℝ} (hx : 0 ≤ x) :
  log (1+x) ≤ x-x^2/2+x^3/3 := by
 have hh := a6.aQ (f := fun u => u-u^2/2+u^3/3-log (1+u)) hx (by
  intro t ht
  have h := ht.1
  have h0 : 0 < 1+t := by positivity
  have hi := hasDerivAt_id' t
  have hd := ((hi.sub ((hi.pow 2).div_const 2)).add ((hi.pow 3).div_const 3)).sub
   ((hi.const_add 1).log h0.ne')
  refine ⟨_,hd,?_⟩
  norm_num
  field_simp
  nlinarith [pow_nonneg h 3])
 norm_num at hh
 linarith
lemma sm {x : ℝ} (hx : 0 ≤ x) :
  x-x^2/2+x^3/3-x^4/4 ≤ log (1+x) := by
 have hh := a6.aQ
  (f := fun u => log (1+u) - (u-u^2/2+u^3/3-u^4/4)) hx (by
  intro t ht
  have h := ht.1
  have h0 : 0 < 1+t := by positivity
  have hi := hasDerivAt_id' t
  have hd := ((hi.const_add 1).log h0.ne').sub
   (((hi.sub ((hi.pow 2).div_const 2)).add ((hi.pow 3).div_const 3)).sub
     ((hi.pow 4).div_const 4))
  refine ⟨_,hd,?_⟩
  norm_num
  field_simp
  nlinarith [pow_nonneg h 4])
 norm_num at hh
 linarith
lemma cq : 225/1000 < C ∧ C < 226/1000 := by
 have hh := Box.jX
 simp only [Box.Has,Box.kr] at hh
 push_cast at hh
 unfold C
 constructor <;> linarith
lemma o7 : (289:ℝ)/100 < log 18 ∧ log 18 < 3 := by
 have hl := _root_.ab.Bound.kA
  (by decide +kernel : (289:ℚ)/100 < (Box.automatic 18).lo)
 have hu := _root_.ab.Bound.kC
  (by decide +kernel : (Box.automatic 18).hi < 3)
 push_cast at hl hu
 exact ⟨hl,hu⟩
lemma n7 : (299:ℝ)/100 < log 20 ∧ log 20 < 3 := by
 have hl := _root_.ab.Bound.kA
  (by decide +kernel : (299:ℚ)/100 < (Box.automatic 20).lo)
 have hu := _root_.ab.Bound.kC
  (by decide +kernel : (Box.automatic 20).hi < 3)
 push_cast at hl hu
 exact ⟨hl,hu⟩
lemma dT {d : ℝ} (hd : 18 ≤ d) :
  289/100 < log d ∧ log d ≤ 3+(d-18)/18 := by
 have hp : 0 < d := by linarith
 exact ⟨o7.1.trans_le (log_le_log (by norm_num) hd),
  by linarith [tangent hp (by norm_num : (0:ℝ) < 18),o7.2]⟩
lemma e3 {d : ℝ} (hd : 20 ≤ d) :
  299/100+(d-20)/d < log d ∧ log d ≤ 3+(d-20)/20 := by
 have hp : 0 < d := by linarith
 have hh : (0:ℝ) < 20 := by norm_num
 exact ⟨by linarith [support hp hh,n7.1],by linarith [tangent hp hh,n7.2]⟩
end ab.dD
namespace ab.aG
open Real Finset aw
open scoped Classical
variable {A I : Type} {H T U R D : Finset A} {a b : A} {q p : A → A}
lemma ju [Fintype A] (he : Even T.card) : ∃ p, aB T p := by
 have hc : 0 < (aw.all T).card := by rw [dc,count_pos]; exact he
 obtain ⟨p,hp⟩ := card_pos.mp hc
 exact ⟨p,cD.mp hp⟩
structure ea (P : Finset A → Prop) : Prop where
 even : ∀ D, P D → Even D.card
 diff : ∀ D R, P D → P R → P (D \ R)
namespace ea
variable {P : Finset A → Prop} (h : ea P)
include h
lemma vF (hd : P D) (hr : P R) : P (D ∩ R) := by
 have ht : D \ (D \ R) = D ∩ R := by
  ext
  simp only [mem_sdiff,mem_inter]
  tauto
 rw [← ht]
 exact h.diff D _ hd (h.diff _ _ hd hr)
lemma extend [Fintype A] (he : Even T.card) : ∃ p, aB T p ∧ ∀ D ⊆ T, P D → au p D := by
 induction T using Finset.strongInductionOn with
 | _ T ih =>
  by_cases ht : ∃ R ⊂ T, P R ∧ R.Nonempty
  ·obtain ⟨R,hR,hp,hn⟩ := ht
   have hr := h.even R hp
   have hu : Even (T \ R).card := by
    rw [card_sdiff_of_subset hR.1]
    obtain ⟨a,ha⟩ := he
    obtain ⟨b,hb⟩ := hr
    exact ⟨a-b,by omega⟩
   have hs : T \ R ⊂ T := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hR.1 hx))).2 hx⟩
   obtain ⟨p,h1,h2⟩ := ih R hR hr
   obtain ⟨q,h3,h4⟩ := ih _ hs hu
   refine ⟨join R p q,(ip hR.1 h1 h3).1,?_⟩
   intro D hd hf x
   by_cases hx : x ∈ R
   ·have h0 := h2 _ inter_subset_right (h.vF hf hp) x
    simpa [join,hx,h1.bY hx] using h0
   ·have hq : q x ∉ R := by
     by_cases hy : x ∈ T
     ·exact (mem_sdiff.mp (h3.bY (mem_sdiff.mpr ⟨hy,hx⟩))).2
     ·rwa [h3.fL (fun h => hy (mem_sdiff.mp h).1)]
    have h0 := h4 _ (sdiff_subset_sdiff hd le_rfl) (h.diff _ _ hf hp) x
    simpa [join,hx,hq] using h0
  ·obtain ⟨p,hp⟩ := ju he
   refine ⟨p,hp,?_⟩
   intro D hd hf
   rcases D.eq_empty_or_nonempty with rfl|hn
   ·intro x; simp
   have heq : D = T := by
    by_contra hne
    exact ht ⟨D,Finset.ssubset_iff_subset_ne.mpr ⟨hd,hne⟩,hf,hn⟩
   rw [heq]
   exact hp.cU
end ea
end ab.aG
namespace ab.af
open Real Finset aw an ak Sum
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
abbrev Node (V : Type) := V ⊕ (V × V)
abbrev aU (U : Finset V) (J : Finset (V × V)) : Finset (Node V) := (U.image inl) ∪ J.image inr
omit [Fintype V] in
@[simp] lemma fR : inl i ∈ aU U J ↔ i ∈ U := by simp [aU]
omit [Fintype V] in
@[simp] lemma ext_r : inr b ∈ aU U J ↔ b ∈ J := by simp [aU]
def edge (G : SimpleGraph V) (U : Finset V) (J : Finset (V × V)) (p : V × V → V × V) :
  Node V → Node V → Prop
 | inl i,inl j => i ∈ U ∧ j ∈ U ∧ G.Adj i j
 | inl i,inr b => b ∈ J ∧ b.1 = i
 | inr b,inl i => b ∈ J ∧ b.1 = i
 | inr a,inr b => a ∈ J ∧ p a = b
def graph (G : SimpleGraph V) (U : Finset V) (hp : aB J p) : SimpleGraph (Node V) where
 Adj := edge G U J p
 symm := by
  constructor
  rintro (i|a) (j|b) h
  ·exact ⟨h.2.1,h.1,h.2.2.symm⟩
  ·exact h
  ·exact h
  ·obtain ⟨ha,hb⟩ := h
   subst b
   exact ⟨hp.bY ha,hp.inv a⟩
 loopless := by
  constructor
  rintro (i|b) h
  ·exact h.2.2.ne rfl
  ·exact (hp.move _).mpr h.1 h.2
variable (hp : aB J p)
omit [Fintype V] in
@[simp] lemma ll : (graph G U hp).Adj (inl i) (inl j) ↔ i ∈ U ∧ j ∈ U ∧ G.Adj i j := .rfl
omit [Fintype V] in
@[simp] lemma lr : (graph G U hp).Adj (inl i) (inr b) ↔ b ∈ J ∧ b.1 = i := .rfl
omit [Fintype V] in
@[simp] lemma rl : (graph G U hp).Adj (inr b) (inl i) ↔ b ∈ J ∧ b.1 = i := .rfl
omit [Fintype V] in
@[simp] lemma rr {a : V × V} : (graph G U hp).Adj (inr a) (inr b) ↔ a ∈ J ∧ p a = b := .rfl
lemma xX (G : SimpleGraph V) (U : Finset V) (i : V) :
  bk (graph G U hp) (inl i) = aU (aE G U i) (aH Prod.fst J i) := by
 ext (j|a) <;> simp
lemma wj (G : SimpleGraph V) (U : Finset V) (hb : b ∈ J) :
  bk (graph G U hp) (inr b) = {inl b.1,inr (p b)} := by
 ext (i|a) <;> simp [hb,eq_comm]
lemma vk (G : SimpleGraph V) (U : Finset V) (hb : b ∉ J) :
  bk (graph G U hp) (inr b) = ∅ := by
 ext (i|a) <;> simp [hb]
omit [Fintype V] in
lemma kt (U : Finset V) (J : Finset (V × V)) :
  (aU U J).card = U.card + J.card := by
 rw [aU,card_union_of_disjoint,card_image_of_injective _ Sum.inl_injective,
  card_image_of_injective _ Sum.inr_injective]
 exact disjoint_left.mpr fun x h1 h2 => by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h1
  simp at h2
lemma wv (G : SimpleGraph V) (U : Finset V) (i : V) :
  deg (graph G U hp) (inl i) = size G U i + cT Prod.fst J i := by
 rw [deg,xX,kt]
 rfl
lemma mB (G : SimpleGraph V) (U : Finset V) (hb : b ∈ J) :
  deg (graph G U hp) (inr b) = 2 := by
 rw [deg,wj hp G U hb,card_pair (by simp)]
lemma deg_zero (G : SimpleGraph V) (U : Finset V) (hb : b ∉ J) :
  deg (graph G U hp) (inr b) = 0 := by
 rw [deg,vk hp G U hb,card_empty]
end ab.af
namespace ab.af
open Real Finset aw an ak Sum
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
variable {Y' : aP (Node V)}
def aO (p : V × V → V × V) (X : aP V) (R : Finset (V × V)) : aP (Node V)
 | inl i => aU (X i) (aH Prod.fst R i)
 | inr b => if b ∈ R then {inl b.1,inr (p b)} else ∅
def project (Y : aP (Node V)) : aP V := fun i => univ.filter fun j => inl j ∈ Y (inl i)
def extra (Y : aP (Node V)) : Finset (V × V) := univ.filter fun b => inl b.1 ∈ Y (inr b)
omit [Fintype V] in
@[simp] lemma jA : inl j ∈ aO p X R (inl i) ↔ j ∈ X i := fR
omit [Fintype V] in
@[simp] lemma jF : inr b ∈ aO p X R (inl i) ↔ b ∈ R ∧ b.1 = i :=
 ext_r.trans aM
omit [Fintype V] in
@[simp] lemma jG : inl i ∈ aO p X R (inr b) ↔ b ∈ R ∧ b.1 = i := by
 by_cases h : b ∈ R <;> simp [aO,h,eq_comm]
omit [Fintype V] in
@[simp] lemma jw {a : V × V} : inr b ∈ aO p X R (inr a) ↔
  a ∈ R ∧ p a = b := by
 by_cases h : a ∈ R <;> simp [aO,h,eq_comm]
@[simp] lemma aJ : j ∈ project Y' i ↔ inl j ∈ Y' (inl i) := by simp [project]
@[simp] lemma lU : b ∈ extra Y' ↔ inl b.1 ∈ Y' (inr b) := by simp [extra]
@[simp] lemma jW (p : V × V → V × V) (X : aP V) (R : Finset (V × V)) :
  project (aO p X R) = X := by ext; simp
@[simp] lemma n5 (p : V × V → V × V) (X : aP V) (R : Finset (V × V)) :
  extra (aO p X R) = R := by ext; simp
lemma k5 (hp : aB J p) (hu : S ⊆ U)
  (hl : ∀ b ∈ J, b.1 ∈ S) (hx : ax G S X) (hr : R ∈ classes J p) :
  ax (graph G U hp) (aU S J) (aO p X R) := by
 obtain ⟨hs,hk⟩ := al.mp hr
 constructor
 ·rintro (i|a) (j|b) he
  ·obtain ⟨hi,hj,e⟩ := ai.mp (hx.sub i (jA.mp he))
   exact ai.mpr ⟨fR.mpr hi,fR.mpr hj,⟨hu hi,hu hj,e⟩⟩
  ·obtain ⟨hb,rfl⟩ := jF.mp he
   exact ai.mpr ⟨fR.mpr (hl _ (hs hb)),ext_r.mpr (hs hb),⟨hs hb,rfl⟩⟩
  ·obtain ⟨ha,rfl⟩ := jG.mp he
   exact ai.mpr ⟨ext_r.mpr (hs ha),fR.mpr (hl _ (hs ha)),⟨hs ha,rfl⟩⟩
  ·obtain ⟨ha,rfl⟩ := jw.mp he
   exact ai.mpr ⟨ext_r.mpr (hs ha),ext_r.mpr (hp.bY (hs ha)),⟨hs ha,rfl⟩⟩
 ·rintro (i|a) (j|b)
  ·exact jA.trans ((hx.sym i j).trans jA.symm)
  ·exact jF.trans jG.symm
  ·exact jG.trans jF.symm
  ·rw [jw,jw]
   exact ⟨fun ⟨h,e⟩ => e ▸ ⟨(hk _).mpr h,hp.inv a⟩,
    fun ⟨h,e⟩ => e ▸ ⟨(hk _).mpr h,hp.inv b⟩⟩
end ab.af
namespace ab.af
open Real Finset aw an ak Sum
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
variable {Y' : aP (Node V)}
variable {hp : aB J p}
def rT (H : SimpleGraph (Node V)) (Y : aP (Node V)) :=
 ∀ b : V × V, Y (inr b) = ∅ ∨ Y (inr b) = bk H (inr b)
lemma oO (G : SimpleGraph V) (U : Finset V) (hp : aB J p)
  (X : aP V) (hr : R ∈ classes J p) :
  rT (graph G U hp) (aO p X R) := by
 intro b
 by_cases hb : b ∈ R
 ·exact Or.inr (by rw [aO,if_pos hb,wj hp G U ((al.mp hr).1 hb)])
 ·exact Or.inl (if_neg hb)
lemma uX (hy : ax (graph G U hp) (aU S J) Y')
  (hn : ¬ rT (graph G U hp) Y') : weight (graph G U hp) Y' = 0 := by
 unfold rT at hn
 push Not at hn
 obtain ⟨b,h1,h2⟩ := hn
 have hs := hy.es (inr b)
 have hc : (Y' (inr b)).card < deg (graph G U hp) (inr b) :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,h2⟩)
 have hb : b ∈ J := by
  by_contra hh
  rw [deg_zero hp G U hh] at hc
  omega
 rw [mB hp G U hb] at hc
 have ho := card_pos.mpr h1
 apply prod_eq_zero (mem_univ (inr b))
 rw [mB hp G U hb,show (Y' (inr b)).card = 1 by omega]
 simp [mu]
lemma jv (hy : ax (graph G U hp) (aU S J) Y') :
  ax G S (project Y') := by
 constructor
 ·intro i j hx
  obtain ⟨h1,h2,h3⟩ := ai.mp (hy.sub _ (aJ.mp hx))
  exact ai.mpr ⟨fR.mp h1,fR.mp h2,((ll hp).mp h3).2.2⟩
 ·intro i j
  exact aJ.trans ((hy.sym _ _).trans aJ.symm)
lemma gq (_hy : ax (graph G U hp) (aU S J) Y')
  (hg : rT (graph G U hp) Y') {a b : V × V} :
  inr b ∈ Y' (inr a) ↔ a ∈ extra Y' ∧ p a = b := by
 rcases hg a with ha|ha
 ·simp [ha]
 ·rw [lU,ha,aC,aC,rl,rr]
  simp
lemma nN (hy : ax (graph G U hp) (aU S J) Y')
  (hg : rT (graph G U hp) Y') : extra Y' ∈ classes J p := by
 rw [al]
 constructor
 ·intro b hb
  have he := ai.mp (hy.sub _ (lU.mp hb))
  exact ext_r.mp he.1
 intro b
 have hh := hy.sym (inr b) (inr (p b))
 rw [gq hy hg,gq hy hg,hp.inv] at hh
 simpa using hh.symm
lemma kx (hy : ax (graph G U hp) (aU S J) Y')
  (hg : rT (graph G U hp) Y') :
  aO p (project Y') (extra Y') = Y' := by
 have ha (i : V) (b : V × V) : inl i ∈ Y' (inr b) ↔ b ∈ extra Y' ∧ b.1 = i := by
  have hh : inl i ∈ Y' (inr b) → b.1 = i :=
   fun he => ((rl hp).mp (ai.mp (hy.sub _ he)).2.2).2
  by_cases h : b.1 = i
  ·subst i
   simp
  ·exact iff_of_false (mt hh h) (fun e => h e.2)
 funext x
 ext y
 cases x <;> cases y
 ·rw [jA,aJ]
 ·rw [jF,hy.sym,ha]
 ·rw [jG,ha]
 ·rw [jw,gq hy hg]
end ab.af
namespace ab.af
open Real Finset aw an ak Sum
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
variable {Y' : aP (Node V)}
structure Frame (G : SimpleGraph V) (U : Finset V) (J : Finset (V × V)) : Prop where
 d6 : ∀ b ∈ J, b.1 ∈ U
 out : ∀ b ∈ J, b.2 ∉ U
 cJ : ∀ i ∈ U, size G U i + cT Prod.fst J i = deg G i
namespace Frame
variable (h : Frame G U J)
include h
lemma left (hp : aB J p) (hi : i ∈ U) :
  deg (graph G U hp) (inl i) = deg G i := by rw [wv,h.cJ _ hi]
lemma tu (hi : i ∉ U) : aH Prod.fst J i = ∅ := by
 apply eq_empty_of_forall_notMem
 intro b hb
 have he := aM.mp hb
 exact hi (he.2 ▸ h.d6 _ he.1)
lemma oP (hp : aB J p) (hi : i ∉ U) :
  deg (graph G U hp) (inl i) = 0 := by
 simp [wv,cT,h.tu hi,size,aE,hi]
lemma even (hp : aB J p) (he : ag G) : ag (graph G U hp) := by
 rintro (i|b)
 ·by_cases hi : i ∈ U
  ·rw [h.left hp hi]
   exact he i
  ·rw [h.oP hp hi]
   decide
 ·by_cases hb : b ∈ J
  ·rw [mB hp G U hb]
   decide
  ·rw [deg_zero hp G U hb]
   decide
lemma ti (hu : S ⊆ U) : Disjoint (inside G S) J := by
 apply disjoint_left.mpr
 rintro ⟨i,j⟩ hi hj
 exact h.out _ hj (hu (ai.mp (dy.mp hi)).2.1)
lemma sJ (hu : S ⊆ U) (hx : ax G S X) (hr : R ⊆ J) (i : V) :
  Disjoint (X i) (aK R i) := by
 apply disjoint_left.mpr
 intro j hj hv
 exact h.out _ (hr (aT.mp hv)) (hu (ai.mp (hx.sub _ hj)).2.1)
lemma w5 (hp : aB J p) (he : ag G) (hu : S ⊆ U)
  (hx : ax G S X) (hr : R ⊆ J) (i : V) :
  mu (deg (graph G U hp) (inl i)) (aO p X R (inl i)).card =
   mu (deg G i) (X i ∪ aK R i).card := by
 have hc : (aH Prod.fst R i).card = (aK R i).card := dx R i
 rw [aO,kt,card_union_of_disjoint (h.sJ hu hx hr i),hc]
 by_cases hi : i ∈ U
 ·rw [h.left hp hi]
 have h1 : X i = ∅ := eq_empty_of_forall_notMem fun _ hj =>
  hi (hu (ai.mp (hx.sub i hj)).1)
 have h2 : aK R i = ∅ := eq_empty_of_forall_notMem fun _ hj =>
  hi (h.d6 _ (hr (aT.mp hj)))
 rw [h.oP hp hi,h1,h2,card_empty,add_zero,db (he i),db (by decide)]
end Frame
lemma wS (hp : aB J p) (hr : R ⊆ J) (X : aP V) (G : SimpleGraph V)
  (U : Finset V) (b : V × V) :
  mu (deg (graph G U hp) (inr b)) (aO p X R (inr b)).card = 1 := by
 by_cases hb : b ∈ R
 ·rw [mB hp G U (hr hb),aO,if_pos hb,card_pair (by simp)]
  norm_num [mu,count]
 rw [aO,if_neg hb,card_empty]
 by_cases ha : b ∈ J
 ·rw [mB hp G U ha]
  exact db (by decide)
 rw [deg_zero hp G U ha]
 exact db (by decide)
end ab.af
namespace ab.af
open Real Finset aw an ak Sum
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
variable {Y' : aP (Node V)}
namespace Frame
variable (h : Frame G U J)
include h
lemma lG (hp : aB J p) (he : ag G) (hu : S ⊆ U)
  (hx : ax G S X) (hr : R ⊆ J) :
  weight (graph G U hp) (aO p X R) = weight G (fun i => X i ∪ aK R i) := by
 rw [weight,Fintype.prod_sum_type,prod_eq_one (fun b _ => wS hp hr X G U b),mul_one,weight]
 exact prod_congr rfl (fun i _ => h.w5 hp he hu hx hr i)
lemma fx (hp : aB J p) (he : ag G) (hu : S ⊆ U)
  (hl : ∀ b ∈ J, b.1 ∈ S) :
  F (graph G U hp) (aU S J) = a9 G S J p := by
 rw [expansion (h.even hp he),a9,← sum_product']
 let H := graph G U hp
 let C := (bn H (aU S J)).filter (rT H)
 have hcut : (∑ Y ∈ C, weight H Y) = ∑ Y ∈ bn H (aU S J), weight H Y := by
  refine sum_subset (filter_subset _ _) (fun Y hy hn => ?_)
  exact uX (ay.mp hy) (fun hh => hn (mem_filter.mpr ⟨hy,hh⟩))
 rw [← hcut]
 symm
 refine sum_bij' (fun x _ => aO p x.1 x.2) (fun Y _ => (project Y,extra Y))
  ?_ ?_ ?_ ?_ ?_
 ·intro x hx
  obtain ⟨hx,hr⟩ := mem_product.mp hx
  exact mem_filter.mpr ⟨ay.mpr (k5 hp hu hl (ay.mp hx) hr),
   oO G U hp _ hr⟩
 ·intro Y hy
  obtain ⟨hy,hg⟩ := mem_filter.mp hy
  exact mem_product.mpr ⟨ay.mpr (jv (ay.mp hy)),
   nN (ay.mp hy) hg⟩
 ·intro x _
  simp only [jW,n5]
 ·intro Y hy
  obtain ⟨hy,hg⟩ := mem_filter.mp hy
  exact kx (ay.mp hy) hg
 ·intro x hx
  obtain ⟨hx,hr⟩ := mem_product.mp hx
  exact (fl G _ _).trans
   (h.lG hp he hu (ay.mp hx) (al.mp hr).1).symm
end Frame
end ab.af
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {X Y : aP V} {B : Finset V} {v i j : V}
def drop (v : V) (X : aP V) := fun i => if i = v then ∅ else (X i).erase v
def extend (v : V) (B : Finset V) (Y : aP V) :=
 fun i => if i = v then B else if i ∈ B then insert v (Y i) else Y i
omit [Fintype V] in
lemma fI : j ∈ drop v X i ↔ i ≠ v ∧ j ≠ v ∧ j ∈ X i := by
 by_cases h : i = v <;> simp [drop,h]
lemma ax.delete (h : ax G S X) (v : V) : ax G (S.erase v) (drop v X) := by
 constructor
 ·intro i j hj
  obtain ⟨hi,hj,he⟩ := fI.mp hj
  obtain ⟨a,b,c⟩ := ai.mp (h.sub _ he)
  exact ai.mpr ⟨mem_erase.mpr ⟨hi,a⟩,mem_erase.mpr ⟨hj,b⟩,c⟩
 ·intro i j
  rw [fI,fI,h.sym i j]
  tauto
lemma ax.qs (h : ax G (S.erase v) X) (i : V) : v ∉ X i :=
 fun hx => (mem_erase.mp (ai.mp (h.sub i hx)).2.1).1 rfl
lemma ax.q1 (h : ax G (S.erase v) X) : X v = ∅ :=
 eq_empty_of_forall_notMem fun i hx => h.qs i ((h.sym _ _).mp hx)
lemma cz (hb : B ⊆ aE G S v) (hy : ax G (S.erase v) Y) :
  j ∈ extend v B Y i ↔ (i=v ∧ j∈B) ∨ (j=v ∧ i∈B) ∨ j∈Y i := by
 have hv : v ∉ B := fun h => cQ G S v (hb h)
 by_cases hi : i = v
 ·simp [hi,extend,hv,hy.q1]
 ·by_cases hx : i ∈ B <;> simp [extend,hi,hx]
lemma ax.lift (h : ax G (S.erase v) Y) (hb : B ⊆ aE G S v) :
  ax G S (extend v B Y) := by
 constructor
 ·intro i j hj
  rcases (cz hb h).mp hj with ⟨rfl,hb1⟩|⟨rfl,hi⟩|hy1
  ·exact hb hb1
  ·exact cv.mpr (hb hi)
  ·obtain ⟨hi,hj,e⟩ := ai.mp (h.sub _ hy1)
   exact ai.mpr ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,e⟩
 ·intro i j
  rw [cz hb h,cz hb h,h.sym i j]
  tauto
lemma o8 (h : ax G S X) (v : V) :
  extend v (X v) (drop v X) = X := by
 ext i j
 rw [cz (h.sub _) (h.delete v),fI]
 by_cases hi : i = v
 ·subst i
  have hx : v ∉ X v := fun hv => cQ G S v (h.sub v hv)
  tauto
 by_cases hj : j = v
 ·simp [hi,hj,h.sym i v]
 ·simp [hi,hj]
lemma oQ (h : ax G (S.erase v) Y) (hb : B ⊆ aE G S v) :
  drop v (extend v B Y) = Y := by
 ext i j
 rw [fI,cz hb h]
 by_cases hi : i = v
 ·simp [hi,h.q1]
 by_cases hj : j = v
 ·simp [hj,h.qs]
 ·simp [hi,hj]
lemma o9 (G : SimpleGraph V) (S : Finset V) (v : V) (f : aP V → ℝ) :
  ∑ X ∈ bn G S, f X =
  ∑ Y ∈ bn G (S.erase v), ∑ B ∈ (aE G S v).powerset, f (extend v B Y) := by
 rw [← sum_product (f:=fun z : aP V × Finset V => f (extend v z.2 z.1))]
 symm
 refine sum_bij' (fun z _ => extend v z.2 z.1) (fun X _ => (drop v X,X v)) ?_ ?_ ?_ ?_ ?_
 ·intro z hz
  obtain ⟨hy,hb⟩ := mem_product.mp hz
  exact ay.mpr ((ay.mp hy).lift (mem_powerset.mp hb))
 ·intro X hx
  exact mem_product.mpr ⟨ay.mpr ((ay.mp hx).delete v),
   mem_powerset.mpr ((ay.mp hx).sub _)⟩
 ·rintro ⟨Y,B⟩ h
  obtain ⟨hy,hb⟩ := mem_product.mp h
  exact Prod.ext (oQ (ay.mp hy) (mem_powerset.mp hb)) (by simp [extend])
 ·intro X hx
  exact o8 (ay.mp hx) v
 ·intro _ _; rfl
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v i j : V}
 {X Y : aP V} {T U : Finset (V × V)} {m : cY V}
def free (G : SimpleGraph V) (S : Finset V) (v i : V) := bk G i \ aE G (S.erase v) i
def q (G : SimpleGraph V) (S : Finset V) (v i : V) := (free G S v i).card
def slots (G : SimpleGraph V) (S : Finset V) (v : V) :=
 univ.filter fun x : V × V => x.1 ∈ aE G S v ∧ x.2 ∈ free G S v x.1
def iH (T : Finset (V × V)) := Set.InjOn Prod.fst (↑T : Set (V × V))
def bA (Y : aP V) (T : Finset (V × V)) : aP V := fun i => Y i ∪ aK T i
def bW (T : Finset (V × V)) := T.image Prod.fst
def dk (G : SimpleGraph V) (S : Finset V) (v : V) :=
 (slots G S v).powerset.filter iH
@[simp] lemma dn : (i,j) ∈ slots G S v ↔ i ∈ aE G S v ∧ j ∈ free G S v i := by
 simp [slots]
@[simp] lemma a0 : T ∈ dk G S v ↔ T ⊆ slots G S v ∧ iH T := by
 simp [dk]
lemma k3 (G : SimpleGraph V) (S : Finset V) (v i : V) :
  free G S v i ⊆ bk G i := sdiff_subset
lemma u5 (h : i ∈ aE G S v) : v ∈ free G S v i := by
 have he := (ai.mp h).2.2.symm
 exact mem_sdiff.mpr ⟨aC.mpr he,fun h' => (mem_erase.mp (ai.mp h').2.1).1 rfl⟩
lemma q_pos (h : i ∈ aE G S v) : 0 < q G S v i :=
 card_pos.mpr ⟨v,u5 h⟩
lemma q_le (G : SimpleGraph V) (S : Finset V) (v i : V) : q G S v i ≤ deg G i :=
 card_le_card (k3 G S v i)
lemma kz (h : i ∈ aE G S v) : aE G (S.erase v) i = (aE G S i).erase v := by
 have hi : i ≠ v := fun e => cQ G S v (e ▸ h)
 ext j
 simp only [ai,mem_erase]
 tauto
lemma uq (h : i ∈ aE G S v) : q G S v i + size G S i = deg G i+1 := by
 have he : 0 < (aE G S i).card := card_pos.mpr ⟨v,cv.mp h⟩
 rw [q,free,card_sdiff_of_subset (eH G _ i),kz h,
  card_erase_of_mem (cv.mp h)]
 have hh := size_le G S i
 unfold deg size at *
 omega
lemma pc (h : T ⊆ slots G S v) (i : V) : aK T i ⊆ free G S v i :=
 fun _ hj => (dn.mp (h (aT.mp hj))).2
lemma gK (h : T ⊆ slots G S v) : bW T ⊆ aE G S v := by
 intro a ha
 obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ha
 exact (dn.mp (h hij)).1
omit [Fintype V] in
lemma iH.card_eq (h : iH T) : (bW T).card = T.card := card_image_of_injOn h
lemma e5 : i ∈ bW T ↔ (aK T i).Nonempty := by
 constructor
 ·intro h
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
  exact ⟨_,aT.mpr hab⟩
 ·rintro ⟨j,hj⟩
  exact mem_image.mpr ⟨(i,j),aT.mp hj,rfl⟩
lemma iH.ps (h : iH T) (i : V) :
  (aK T i).card = if i ∈ bW T then 1 else 0 := by
 by_cases hi : i ∈ bW T
 ·rw [if_pos hi]
  exact le_antisymm (kW h i) (card_pos.mpr (e5.mp hi))
 ·rw [if_neg hi,not_nonempty_iff_eq_empty.mp (mt e5.mpr hi),card_empty]
lemma j9 (hy : ax G (S.erase v) Y) (ht : T ⊆ slots G S v) :
  Disjoint (bits Y) T := by
 apply disjoint_left.mpr
 rintro ⟨i,j⟩ hj ht'
 exact (mem_sdiff.mp (dn.mp (ht ht')).2).2 (hy.sub i (aN.mp hj))
lemma iX (Y : aP V) (T : Finset (V × V)) :
  bits (bA Y T) = bits Y ∪ T := by
 ext ⟨i,j⟩; simp [bA]
lemma kU (hy : ax G (S.erase v) Y) (ht : T ⊆ slots G S v) (i : V) :
  bA Y T i ⊆ bk G i :=
 union_subset (hy.es i) ((pc ht i).trans (k3 _ _ _ _))
end ab.an
noncomputable section
open Finset
open scoped Classical
namespace ab
variable {V W : Type} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W}
structure Inclusion (H : SimpleGraph W) (G : SimpleGraph V) where
 f : W → V
 inj : Function.Injective f
 adj : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)
 closed : ∀ i j, G.Adj (f i) j → ∃ t, f t = j
namespace Inclusion
variable (e : Inclusion H G)
def pre (s : Finset V) : Finset W := univ.filter fun w => e.f w ∈ s
omit [Fintype V] in
@[simp] lemma cB (s : Finset V) (w : W) : w ∈ e.pre s ↔ e.f w ∈ s := by
 simp [pre]
lemma ga (i : W) (s : Finset V) (hs : s ⊆ bk G (e.f i)) :
  (e.pre s).image e.f = s := by
 ext j
 simp only [mem_image, cB]
 constructor
 ·rintro ⟨w,h,rfl⟩
  exact h
 ·intro h
  obtain ⟨w,rfl⟩ := e.closed _ _ (aC.mp (hs h))
  exact ⟨w,h,rfl⟩
lemma ku (i : W) (s : Finset V) (hs : s ⊆ bk G (e.f i)) :
  (e.pre s).card = s.card := by
 rw [← card_image_of_injective _ e.inj,e.ga i s hs]
lemma cK (i : W) : deg H i = deg G (e.f i) := by
 have he : bk H i = e.pre (bk G (e.f i)) := by
  ext j; simp only [cB,aC,e.adj]
 rw [deg, deg, he]
 exact e.ku i _ (Subset.refl _)
def restrict (u : EO G) : EO H := by
 refine ⟨fun w => e.pre (u.val (e.f w)), ⟨?_,?_⟩,?_⟩
 ·intro i j; rw [e.adj, cB, cB, u.property.1.cover]
 ·intro i j; rw [cB, cB]; exact u.property.1.disjoint _ _
 ·intro i
  rw [e.ku i _ (u.property.1.sub _),u.property.2,e.cK]
@[simp] lemma mem_restrict (u : EO G) (i j : W) :
  j ∈ (e.restrict u).val i ↔ e.f j ∈ u.val (e.f i) := e.cB _ _
lemma wL {u v : EO G} (hu : e.restrict u = e.restrict v) (i : W) :
  u.val (e.f i) = v.val (e.f i) := by
 have he (p : EO G) : ((e.restrict p).val i).image e.f = p.val (e.f i) :=
  e.ga i _ (p.property.1.sub _)
 rw [← he u,← he v, hu]
lemma injective (h : Function.Surjective e.f) : Function.Injective e.restrict := by
 intro u v he
 apply Subtype.ext
 funext i
 obtain ⟨j,rfl⟩ := h i
 exact e.wL he j
end Inclusion
def ofEquiv (f : W ≃ V) (h : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) :
  Inclusion H G :=
 ⟨f, f.injective, h, fun _ j _ => f.surjective j⟩
lemma ld (f : W ≃ V)
  (h : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) : epsilon H = epsilon G := by
 have h' : ∀ i j, G.Adj i j ↔ H.Adj (f.symm i) (f.symm j) := by
  intro i j; rw [h]; simp
 rw [cI,cI]
 exact le_antisymm
  (Fintype.card_le_of_injective _ ((ofEquiv f.symm h').injective f.symm.surjective))
  (Fintype.card_le_of_injective _ ((ofEquiv f h).injective f.surjective))
lemma iZ (V : Type) [Fintype V] :
  epsilon (⊤ : SimpleGraph V) = ar (Fintype.card V) := by
 exact ld (Fintype.equivFin V) (G := K _) (by
  intro i j; simp [K, SimpleGraph.top_adj])
end ab
end
namespace ab.Score
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
abbrev ba (t : V → ℕ) :=
 {p : V → Finset V // av ⊤ p ∧ ∀ i, (p i).card = t i}
def count (t : V → ℕ) : ℕ := Nat.card (ba t)
omit [Fintype V] in
lemma eV (t : V → ℕ) [Fintype (ba t)] :
  count t = Fintype.card (ba t) := Nat.card_eq_fintype_card
lemma regular (k : ℕ) (h : Fintype.card V = k+k+1) :
  count (fun _ : V => k) = ar (k+k+1) := by
 rw [← h, ← iZ V]
 have hp : (fun p : V → Finset V => av ⊤ p ∧ ∀ i, (p i).card = k) =
   (fun p => av ⊤ p ∧ Balanced ⊤ p) := by
  funext p
  apply propext
  simp only [Balanced,gX,h,Nat.add_sub_cancel,← two_mul]
  simp
 unfold count ba epsilon EO
 rw [hp]
def pull (e : W ≃ V) (t : W → ℕ) (s : V → ℕ) (hs : ∀ i, t i = s (e i))
  (u : ba s) : ba t := by
 let f : Inclusion (⊤ : SimpleGraph W) (⊤ : SimpleGraph V) := ofEquiv e (by simp [SimpleGraph.top_adj])
 refine ⟨fun i => f.pre (u.val (f.f i)),⟨?_,?_⟩,?_⟩
 ·intro i j
  rw [f.adj, Inclusion.cB, Inclusion.cB, u.property.1.cover]
 ·intro i j
  rw [Inclusion.cB, Inclusion.cB]
  exact u.property.1.disjoint _ _
 ·intro i
  rw [f.ku i _ (u.property.1.sub _),u.property.2,hs]
  rfl
lemma count_le (e : W ≃ V) (t : W → ℕ) (s : V → ℕ) (hs : ∀ i, t i = s (e i)) :
  count s ≤ count t := by
 rw [eV,eV]
 apply Fintype.card_le_of_injective (pull e t s hs)
 intro u v huv
 apply Subtype.ext
 funext i
 ext j
 obtain ⟨a,rfl⟩ := e.surjective i
 obtain ⟨b,rfl⟩ := e.surjective j
 let f : Inclusion (⊤ : SimpleGraph W) (⊤ : SimpleGraph V) := ofEquiv e (by simp [SimpleGraph.top_adj])
 change f.f b ∈ u.val (f.f a) ↔ f.f b ∈ v.val (f.f a)
 rw [← f.cB,← f.cB]
 change b ∈ (pull e t s hs u).val a ↔ b ∈ (pull e t s hs v).val a
 rw [huv]
lemma fT (e : W ≃ V) {t : W → ℕ} {s : V → ℕ} (hs : ∀ i, t i = s (e i)) :
  count t = count s := by
 exact le_antisymm (count_le e.symm s t (fun i => by rw [hs, Equiv.apply_symm_apply]))
  (count_le e t s hs)
def tS (b : V → Bool) := univ.filter fun i => b i = true
def gF (b : V → Bool) := (tS b).card
def front (k : ℕ) (s : V → ℕ) : Option V → ℕ
 | none => k
 | some i => s i
def eW (a : Finset V) (b : Bool) : Finset (Option V) :=
 if b then a.image some else insert none (a.image some)
@[simp] lemma xU {b : V → Bool} {i : V} : i ∈ tS b ↔ b i = true := by
 simp [tS]
omit [Fintype V] in
@[simp] lemma xi (a : Finset V) (b : Bool) (i : V) :
  some i ∈ eW a b ↔ i ∈ a := by
 cases b <;> simp [eW]
omit [Fintype V] in
@[simp] lemma xj (a : Finset V) (b : Bool) :
  none ∈ eW a b ↔ b = false := by
 cases b <;> simp [eW]
omit [Fintype V] in
lemma lT (a : Finset V) (b : Bool) :
  (eW a b).card = a.card + (if b then 0 else 1) := by
 cases b <;> simp [eW,card_image_of_injective _ (Option.some_injective V)]
def extend (b : V → Bool) (p : V → Finset V) : Option V → Finset (Option V)
 | none => (tS b).image some
 | some i => eW (p i) (b i)
@[simp] lemma xk (b : V → Bool) (p : V → Finset V) (i : V) :
  some i ∈ extend b p none ↔ b i = true := by simp [extend]
lemma jO (b : V → Bool) {p : V → Finset V} (hp : av ⊤ p) :
  av ⊤ (extend b p) := by
 constructor
 ·rintro (_|i) (_|j)
  ·simp [extend]
  ·simp [extend,SimpleGraph.top_adj]
  ·simp [extend,SimpleGraph.top_adj]
  ·simpa [extend,SimpleGraph.top_adj] using hp.cover i j
 ·rintro (_|i) (_|j)
  ·simp [extend]
  ·simp [extend]
  ·simp [extend]
  ·simpa [extend] using hp.disjoint i j
def tail (p : Option V → Finset (Option V)) (i : V) : Finset V :=
 univ.filter fun j => some j ∈ p (some i)
def bits (p : Option V → Finset (Option V)) (i : V) : Bool :=
 decide (some i ∈ p none)
@[simp] lemma xw (p : Option V → Finset (Option V)) (i j : V) :
  j ∈ tail p i ↔ some j ∈ p (some i) := by simp [tail]
lemma mY {p : Option V → Finset (Option V)} (hp : av ⊤ p) :
  av ⊤ (tail p) := by
 constructor
 ·intro i j
  simpa [SimpleGraph.top_adj] using hp.cover (some i) (some j)
 ·intro i j
  simpa using hp.disjoint (some i) (some j)
@[simp] lemma jh (b : V → Bool) (p : V → Finset V) :
  bits (extend b p) = b := by ext; simp [bits]
@[simp] lemma ou (b : V → Bool) (p : V → Finset V) :
  tail (extend b p) = p := by ext; simp [extend]
lemma i6 {p : Option V → Finset (Option V)} (hp : av ⊤ p) :
  extend (bits p) (tail p) = p := by
 funext i
 ext j
 cases i <;> cases j
 ·have hn : none ∉ p none := fun h => hp.disjoint _ _ h h
  simp [extend,hn]
 ·simp [bits]
 ·simp [extend,bits, hp.reverse (show (⊤ : SimpleGraph (Option V)).Adj (some _) none
   by simp [SimpleGraph.top_adj])]
 ·simp [extend]
def df (b : Bool) : ℕ := if b then 0 else 1
def allowed (s : V → ℕ) (b : V → Bool) := ∀ i, df (b i) ≤ s i
def lower (s : V → ℕ) (b : V → Bool) (i : V) := s i - df (b i)
abbrev Slice (k : ℕ) (s : V → ℕ) (b : V → Bool) :=
 {p : V → Finset V // av ⊤ p ∧ gF b = k ∧
  ∀ i, (p i).card + df (b i) = s i}
lemma cz (k : ℕ) (s : V → ℕ) (b : V → Bool) (p : V → Finset V) :
  (∀ i, (extend b p i).card = front k s i) ↔
  gF b = k ∧ ∀ i, (p i).card + df (b i) = s i := by
 have hc : (extend b p none).card = gF b :=
  card_image_of_injective _ (Option.some_injective V)
 constructor
 ·intro h
  refine ⟨hc ▸ h none, fun i => ?_⟩
  simpa only [extend,lT,front,df] using h (some i)
 ·rintro ⟨h,g⟩ (_|i)
  ·exact hc.trans h
  ·exact (lT _ _).trans (g i)
def jj (k : ℕ) (s : V → ℕ) (u : ba (front k s)) :
  Σ b : V → Bool, Slice k s b :=
 ⟨bits u.val, tail u.val, mY u.property.1, (cz _ _ _ _).mp (by
   rw [i6 u.property.1]
   exact u.property.2)⟩
def put (k : ℕ) (s : V → ℕ) (u : Σ b : V → Bool, Slice k s b) :
  ba (front k s) :=
 ⟨extend u.1 u.2.val, jO _ u.2.property.1,
   (cz _ _ _ _).mpr u.2.property.2⟩
lemma tn {k : ℕ} {s : V → ℕ} {a b : V → Bool} {u : Slice k s a} {v : Slice k s b}
  (h : a = b) (he : u.val = v.val) : HEq u v := by
 subst b
 exact heq_of_eq (Subtype.ext he)
def t7 (k : ℕ) (s : V → ℕ) :
  ba (front k s) ≃ Σ b : V → Bool, Slice k s b where
 toFun := jj k s
 invFun := put k s
 left_inv u := Subtype.ext (i6 u.property.1)
 right_inv u := by
  rcases u with ⟨b,p,h⟩
  exact Sigma.ext (jh b p) (tn (jh b p) (ou b p))
lemma rh (k : ℕ) (s : V → ℕ) (b : V → Bool) :
  Nat.card (Slice k s b) =
   if gF b = k ∧ allowed s b then count (lower s b) else 0 := by
 split
 next h =>
  have hp : (fun p : V → Finset V => av ⊤ p ∧ gF b = k ∧
                   ∀ i, (p i).card + df (b i) = s i) =
           (fun p => av ⊤ p ∧ ∀ i, (p i).card = lower s b i) := by
   funext p
   apply propext
   rw [and_iff_right h.1]
   apply and_congr_right
   intro _
   apply forall_congr'
   intro i
   unfold lower
   have := h.2 i
   omega
  unfold Slice count ba
  rw [hp]
 next h =>
  have _: IsEmpty (Slice k s b) := ⟨fun p => h ⟨p.property.2.1, fun i => by
   have := p.property.2.2 i
   omega⟩⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]
lemma q7 (k : ℕ) (s : V → ℕ) :
  count (front k s) = ∑ b : V → Bool,
   if gF b = k ∧ allowed s b then count (lower s b) else 0 := by
 rw [count, Nat.card_congr (t7 k s),Nat.card_eq_fintype_card,Fintype.card_sigma]
 apply sum_congr rfl
 intro b _
 rw [← Nat.card_eq_fintype_card]
 apply rh
end ab.Score
namespace ab.Score
open Finset
open scoped Classical
def b3 (l : List ℕ) := count l.get
lemma j3 {n : ℕ} (s : Fin n → ℕ) :
  b3 (List.ofFn s) = count s := by
 apply fT (finCongr (List.length_ofFn (f := s)))
 intro i
 simp [finCongr]
 rfl
lemma rC {l r : List ℕ} (h : List.Perm l r) :
  ∃ e : Fin l.length ≃ Fin r.length, ∀ i, l.get i = r.get (e i) := by
 induction h with
 | nil => exact ⟨Equiv.refl _,fun i => rfl⟩
 | cons a h ih =>
  obtain ⟨e,he⟩ := ih
  refine ⟨((finSuccEquiv _).trans e.optionCongr).trans (finSuccEquiv _).symm,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ j => simpa using he j
 | swap a b l =>
  let f := (finSuccEquiv (l.length+1)).trans (finSuccEquiv l.length).optionCongr
  let g : Equiv.Perm (Option (Option (Fin l.length))) := Equiv.swap none (some none)
  refine ⟨(f.trans g).trans f.symm,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simp [f,g,← Equiv.optionCongr_symm]
  | succ j =>
   cases j using Fin.cases with
   | zero =>
    simp only [f,g,Equiv.trans_apply,Equiv.symm_trans_apply,← Equiv.optionCongr_symm,
     finSuccEquiv_succ,finSuccEquiv_zero,Equiv.optionCongr_apply,Option.map_some,
     Equiv.swap_apply_right,Option.map_none,finSuccEquiv_symm_none]
    rfl
   | succ k => simp [f,g,← Equiv.optionCongr_symm,Equiv.swap_apply_def]
 | trans _ _ h i =>
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := i
  exact ⟨e.trans f, fun x => (he x).trans (hf _)⟩
lemma iR {l r : List ℕ} (h : List.Perm l r) : b3 l = b3 r := by
 obtain ⟨e,he⟩ := rC h
 exact fT e he
lemma np (k : ℕ) : b3 (List.replicate (k+k+1) k) = ar (k+k+1) := by
 have h : List.replicate (k+k+1) k = List.ofFn (fun _ : Fin (k+k+1) => k) := by
  simp [List.replicate_succ]
 rw [h,j3,regular k (Fintype.card_fin _)]
lemma qQ : b3 [] = 1 := by
 let u : ba ([] : List ℕ).get := ⟨fun _ => ∅,
  ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
 rw [b3,eV,Fintype.card_eq_one_iff]
 exact ⟨u, fun x => Subtype.ext (funext fun i => Fin.elim0 i)⟩
lemma tW {l : List ℕ} {a : ℕ} (ha : a ∈ l) (hl : l.length ≤ a) : b3 l = 0 := by
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
 have _ : IsEmpty (ba l.get) := ⟨fun u => by
  have h := card_le_univ (u.val i)
  have hs := card_le_card (u.property.1.sub i)
  rw [u.property.2,hi] at hs
  have ht := xc (⊤ : SimpleGraph (Fin l.length)) i
  rw [deg,Fintype.card_fin] at ht
  omega⟩
 rw [b3,eV,Fintype.card_eq_zero]
def bc {α : Type} {n : ℕ} (a : α) (s : Fin n → α) : Fin (n+1) → α :=
 Fin.cons a s
@[simp] lemma vV {α : Type} {n : ℕ} (a : α) (s : Fin n → α) :
  bc a s 0 = a := rfl
@[simp] lemma vZ {α : Type} {n : ℕ} (a : α) (s : Fin n → α) (i : Fin n) :
  bc a s i.succ = s i := by simp [bc]
@[simp] lemma v5 {α : Type} {n : ℕ} (a : α) (s : Fin n → α) :
  List.ofFn (bc a s) = a :: List.ofFn s := by simp [List.ofFn_succ]
lemma fe {n : ℕ} (x : Bool) (b : Fin n → Bool) :
  gF (bc x b) = (if x then 1 else 0) + gF b := by
 have hw {m : ℕ} (c : Fin m → Bool) : gF c = ∑ i, if c i then (1:ℕ) else 0 := by
  simp [gF,tS]
 rw [hw,hw,Fin.sum_univ_succ]
 cases x <;> simp
lemma dK {n : ℕ} (a : ℕ) (s : Fin n → ℕ) (x : Bool) (b : Fin n → Bool) :
  allowed (bc a s) (bc x b) ↔ df x ≤ a ∧ allowed s b := by
 simp [allowed,Fin.forall_fin_succ]
lemma gm {n : ℕ} (a : ℕ) (s : Fin n → ℕ) (x : Bool) (b : Fin n → Bool) :
  lower (bc a s) (bc x b) = bc (a-df x) (lower s b) := by
 funext i
 cases i using Fin.cases <;> simp [lower]
end ab.Score
namespace ab.Score
def aK : List ℕ → ℕ → List (List ℕ)
 | [], k => if k = 0 then [[]] else []
 | a :: l, k =>
  (if k = 0 then [] else (aK l (k - 1)).map (a :: ·)) ++
  (if a = 0 then [] else (aK l k).map ((a - 1) :: ·))
noncomputable section
open Finset
open scoped Classical
def eb (F : List ℕ → ℕ) {n : ℕ} (s : Fin n → ℕ) (k : ℕ) :=
 ∑ b : Fin n → Bool, if gF b = k ∧ allowed s b then F (List.ofFn (lower s b)) else 0
lemma n1 (F : List ℕ → ℕ) {n : ℕ} (s : Fin n → ℕ) (a k : ℕ) :
  eb F (bc a s) k =
  (if k = 0 then 0 else eb (fun t => F (a::t)) s (k-1)) +
  (if a = 0 then 0 else eb (fun t => F ((a-1)::t)) s k) := by
 unfold eb
 rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
 change (∑ b : Fin n → Bool, if gF (bc true b) = k ∧ allowed (bc a s) (bc true b)
           then F (List.ofFn (lower (bc a s) (bc true b))) else 0) +
     (∑ b : Fin n → Bool, if gF (bc false b) = k ∧ allowed (bc a s) (bc false b)
           then F (List.ofFn (lower (bc a s) (bc false b))) else 0) = _
 congr 1
 ·cases k with
  | zero => simp [fe]
  | succ t => simp [fe,dK,gm,df,Nat.add_comm 1]
 ·cases a with
  | zero => simp [dK,df]
  | succ a => simp [fe,dK,gm,df]
lemma oa (l : List ℕ) (k : ℕ) (F : List ℕ → ℕ) :
  eb F l.get k = ((aK l k).map F).sum := by
 induction l generalizing k F with
 | nil =>
  have hw (b : Fin 0 → Bool) : gF b = 0 := by simp [gF,tS]
  have ha (b : Fin 0 → Bool) : allowed ([] : List ℕ).get b := fun i => Fin.elim0 i
  cases k <;> simp [eb, hw, ha, aK]
 | cons a l ih =>
  have he : (a :: l).get = bc a l.get := by
   funext i
   cases i using Fin.cases <;> simp
  rw [he,n1,ih,ih,aK,List.map_append,List.sum_append]
  simp only [apply_ite (List.map F),apply_ite List.sum,List.map_nil,List.sum_nil,
   List.map_map,Function.comp_def]
lemma mG (k : ℕ) (l : List ℕ) :
  b3 (k::l) = ((aK l k).map b3).sum := by
 rw [← oa,b3]
 have ht : count (k :: l).get = count (front k l.get) := by
  apply fT (finSuccEquiv l.length)
  intro i
  cases i using Fin.cases <;> simp [front]
 rw [ht, q7, eb]
 simp only [j3]
 congr 1
 ext b
 simp
end
end ab.Score
namespace ab.Score
open Finset
open scoped Classical
def pending (t q : List ℕ) (k : ℕ) : ℕ :=
 ((aK t k).map fun r => b3 (r ++ q)).sum
lemma mX (t : List ℕ) {q q' : List ℕ} (hp : q.Perm q') (k : ℕ) :
  pending t q k = pending t q' k := by
 apply congrArg List.sum
 apply List.map_congr_left
 exact fun r _ => iR (hp.append_left r)
lemma lv (t q : List ℕ) (a k : ℕ) :
  (((aK t k).map (a :: ·)).map fun r => b3 (r ++ q)).sum =
    pending t (a::q) k := by
 rw [List.map_map]
 apply congrArg List.sum
 apply List.map_congr_left
 intro r _
 exact iR List.perm_middle.symm
lemma eU (t q : List ℕ) (a k : ℕ) :
  pending (a::t) q k =
   (if k = 0 then 0 else pending t (a::q) (k-1)) +
   (if a = 0 then 0 else pending t ((a-1)::q) k) := by
 rw [pending,aK,List.map_append,List.sum_append]
 by_cases hk : k = 0 <;> by_cases ha : a = 0 <;>
  simp only [hk,ha,if_false,if_true,List.map_nil,List.sum_nil,lv]
lemma qV (n : ℕ) (f : ℕ → ℕ) :
  (∑ i ∈ range (n+2), (n+1).choose i * f i) =
    (∑ i ∈ range (n+1), n.choose i * f (i+1)) +
      ∑ i ∈ range (n+1), n.choose i * f i := by
 rw [sum_range_succ' _ (n+1)]
 simp only [Nat.choose_succ_succ,Nat.choose_zero_right,one_mul,add_mul,sum_add_distrib]
 have ht := sum_range_succ' (fun i => n.choose i * f i) (n+1)
 rw [sum_range_succ _ (n+1),Nat.choose_eq_zero_of_lt (by omega : n < n+1),
  zero_mul,add_zero,Nat.choose_zero_right,one_mul] at ht
 rw [add_assoc,← ht]
end ab.Score
namespace ab.Score
open Finset
open scoped Classical
def assign (a c i : ℕ) (q : List ℕ) : List ℕ :=
 List.replicate i a ++ (List.replicate (c-i) (a-1) ++ q)
def bV (a c : ℕ) (t q : List ℕ) (k i : ℕ) : ℕ :=
 if i ≤ k ∧ (a ≠ 0 ∨ i = c) then pending t (assign a c i q) (k-i) else 0
lemma sI (a c : ℕ) (t q : List ℕ) (k i : ℕ) :
  bV a (c+1) t q k (i+1) =
   if k = 0 then 0 else bV a c t (a::q) (k-1) i := by
 cases k with
 | zero => simp [bV]
 | succ k =>
  simp only [bV,Nat.succ_le_succ_iff,Nat.succ.injEq,Nat.succ_ne_zero,if_false,
   Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  split
  ·apply mX
   unfold assign
   rw [Nat.succ_sub_succ_eq_sub,List.replicate_succ,List.cons_append,
    ← List.append_assoc,← List.append_assoc]
   exact List.perm_middle.symm
  ·rfl
lemma q9 (a c : ℕ) (t q : List ℕ) (k i : ℕ) (hi : i ≤ c) :
  bV a (c+1) t q k i =
   if a = 0 then 0 else bV a c t ((a-1)::q) k i := by
 by_cases ha : a = 0
 ·simp [bV,ha,show i ≠ c+1 by omega]
 ·simp [bV,ha,assign,show c+1-i = c-i+1 by omega,
   List.replicate_succ' (n:=c-i) (a:=a-1)]
lemma mR (a c : ℕ) (t q : List ℕ) (k : ℕ) :
  pending (List.replicate c a ++ t) q k =
   ∑ i ∈ range (c+1), c.choose i * bV a c t q k i := by
 induction c generalizing q k with
 | zero => simp [bV,assign]
 | succ c ih =>
  rw [List.replicate_succ,List.cons_append,eU,ih,ih,qV]
  congr 1
  ·by_cases hk : k = 0 <;> simp [sI,hk]
  ·rw [sum_congr rfl (show ∀ i ∈ range (c+1), c.choose i * bV a (c+1) t q k i =
          c.choose i * (if a = 0 then 0 else bV a c t ((a-1)::q) k i) from
           fun i hi => by rw [q9 _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))])]
   by_cases ha : a = 0 <;> simp [ha]
end ab.Score
namespace ab.Cnt
open ab.Score
open Finset
open scoped Classical
def bG : List ℕ → ℕ
 | [] => 0
 | a::t => 32^a + bG t
def force {α : Type} (x : Nat) (f : Nat → α) : α :=
 Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) x
def lp (g : Nat → Nat) (n : Nat) : Nat :=
 Nat.rec (motive := fun _ => Nat) 0 (fun t r => Nat.add (g t) r) n
def ch (c i : Nat) : Nat :=
 Nat.mod (Nat.div (Nat.pow 4294967297 c) (Nat.pow 4294967296 i)) 4294967296
def go (T : Nat → Nat) (f : Nat) : (Q P s k acc : Nat) → Nat :=
 Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat) (fun _ _ _ _ _ => 0)
  (fun _ r Q P s k acc =>
    Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat)
          (force (Nat.mod Q 32) fun c =>
            force (Nat.sub k (Nat.sub s c)) fun lo =>
            lp (fun t => force (Nat.add lo t) fun i =>
                Nat.mul (ch c i) (r (Nat.div Q 32) (Nat.mul P 32) (Nat.sub s c) (Nat.sub k i)
                  (Nat.add acc (Nat.mul P (Nat.add (Nat.sub c i) (Nat.mul 32 i))))))
             (Nat.sub (Nat.succ (Nat.min c k)) lo))
          (T (Nat.add acc (Nat.mul Q (Nat.mul P 32))))
          (Nat.beq k s))
        (T (Nat.add acc (Nat.mul Q P)))
        (Nat.beq k 0)) f
def low (h : Nat → Nat → Nat) (f : Nat) : (a Q : Nat) → Nat :=
 Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
  (fun _ r a Q => Bool.rec (motive := fun _ => Nat) (h a Q) (r (Nat.succ a) (Nat.div Q 32))
    (Nat.beq (Nat.mod Q 32) 0)) f
def V (m : Nat) : Nat → Nat :=
 Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
  (fun m r K => low (fun a Q =>
    let T := fun K => Bool.rec (motive := fun _ => Nat) 0 (force K r) (Nat.blt K (Nat.pow 32 m))
    Bool.rec (motive := fun _ => Nat)
        (go T 32 (Nat.sub Q 1) (Nat.pow 32 (Nat.sub a 1)) m a 0)
        (Bool.rec (motive := fun _ => Nat) 0 (T (Nat.div Q 32)) (Nat.beq (Nat.mod Q 32) 1))
        (Nat.beq a 0)) 32 0 K) m
def R (k : Nat) : Nat := V (k+k+1) ((k+k+1) * 32^k)
lemma oW {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl
lemma xq (g : ℕ → ℕ) (n : ℕ) : lp g n = ∑ t ∈ range n, g t := by
 induction n with
 | zero => rfl
 | succ n ih => rw [sum_range_succ, ← ih]; exact Nat.add_comm (g n) _
lemma xu : ∀ c < 32, ∀ i < 32, ch c i = c.choose i := by decide +kernel
def ex (b : ℕ) : List ℕ → List ℕ
 | [] => []
 | c::t => List.replicate c b ++ ex (b+1) t
def ky : List ℕ → ℕ
 | [] => 0
 | c::t => c + 32 * ky t
lemma hJ (l r : List ℕ) : bG (l ++ r) = bG l + bG r := by
 induction l with
 | nil => simp [bG]
 | cons a l ih => simp [bG, ih, add_assoc]
lemma jB (c a : ℕ) : bG (List.replicate c a) = c * 32^a := by
 induction c with
 | zero => simp [bG]
 | succ c ih => simp [List.replicate_succ, bG, ih]; ring
lemma rW (b : ℕ) (l : List ℕ) : bG (ex b l) = 32^b * ky l := by
 induction l generalizing b with
 | nil => simp [ex, ky, bG]
 | cons c l ih => rw [ex, hJ, jB, ih, ky, pow_succ]; ring
lemma vh {b x : ℕ} {l : List ℕ} (h : x ∈ ex b l) : b ≤ x := by
 induction l generalizing b with
 | nil => simp [ex] at h
 | cons c l ih =>
  rw [ex, List.mem_append] at h
  rcases h with h | h
  ·exact (List.eq_of_mem_replicate h).ge
  ·exact (Nat.le_succ b).trans (ih h)
lemma jx (b : ℕ) (l : List ℕ) : (ex (b+1) l).map (· - 1) = ex b l := by
 induction l generalizing b with
 | nil => rfl
 | cons c l ih => simp [ex, ih]
lemma bump (x b : ℕ) (cs : List ℕ) (h : x < cs.length) : ∃ ds : List ℕ,
  ds.length = cs.length ∧ ky ds = ky cs + 32^x ∧ (ex b ds).Perm ((b+x) :: ex b cs) := by
 induction x generalizing b cs with
 | zero =>
  cases cs with
  | nil => simp at h
  | cons c cs => exact ⟨(c+1)::cs, by simp, by simp [ky]; ring, by simp [ex, List.replicate_succ]⟩
 | succ x ih =>
  cases cs with
  | nil => simp at h
  | cons c cs =>
   obtain ⟨ds, h1, h2, h3⟩ := ih (b+1) cs (by simpa using h)
   refine ⟨c::ds, by simp [h1], by simp only [ky, h2, pow_succ]; ring, ?_⟩
   rw [ex, ex]
   refine (h3.append_left _).trans ?_
   rw [show b+1+x = b+(x+1) by ring]
   exact List.perm_middle
lemma digits (n : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < n) : ∃ cs : List ℕ,
  cs.length = n ∧ ky cs = bG l ∧ (ex 0 cs).Perm l := by
 induction l with
 | nil =>
  refine ⟨List.replicate n 0, by simp, ?_, ?_⟩
  ·induction n with
   | zero => rfl
   | succ n ih => simp [List.replicate_succ, ky, bG, ih (by simp)]
  ·have : ∀ n b, ex b (List.replicate n 0) = [] := by
    intro n
    induction n with
    | zero => intro b; rfl
    | succ n ih => intro b; simp [List.replicate_succ, ex, ih]
   rw [this]
 | cons a l ih =>
  obtain ⟨cs, h1, h2, h3⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  obtain ⟨ds, h4, h5, h6⟩ := bump a 0 cs (h1 ▸ h a List.mem_cons_self)
  refine ⟨ds, h4.trans h1, by rw [h5, h2, bG, add_comm], h6.trans ?_⟩
  rw [zero_add]
  exact h3.cons a
lemma tK (t q : List ℕ) (k : ℕ) (hk : t.length < k) : pending t q k = 0 := by
 induction t generalizing q k with
 | nil => simp [pending,aK,show k ≠ 0 by simpa using (Nat.ne_of_gt hk)]
 | cons a t ih =>
  rw [List.length_cons] at hk
  rw [eU,ih _ _ (by omega),ih _ _ (by omega)]
  simp
lemma l8 (t q : List ℕ) (h : ∀ x ∈ t, 1 ≤ x) :
  pending t q 0 = b3 (t.map (· - 1) ++ q) := by
 have : aK t 0 = [t.map (· - 1)] := by
  induction t with
  | nil => simp [aK]
  | cons a t ih =>
   have := h a List.mem_cons_self
   rw [aK, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
   simp [show a ≠ 0 by omega]
 simp [pending, this]
lemma ub (t q : List ℕ) : pending t q t.length = b3 (t ++ q) := by
 have h1 : ∀ (t : List ℕ) k, t.length < k → aK t k = [] := by
  intro t
  induction t with
  | nil => intro k h; simp [aK, show k ≠ 0 by simpa using (Nat.ne_of_gt h)]
  | cons a t ih =>
   intro k h
   rw [List.length_cons] at h
   rw [aK, ih _ (by omega), ih _ (by omega)]
   simp
 have : aK t t.length = [t] := by
  induction t with
  | nil => simp [aK]
  | cons a t ih => simp [aK, ih, h1 t (t.length+1) (by omega)]
 simp [pending, this]
lemma go_s (T : ℕ → ℕ) (f Q P s k acc : ℕ) : go T (f+1) Q P s k acc =
  Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ)
   (force (Q%32) fun c => force (k-(s-c)) fun lo => lp (fun t => force (lo+t) fun i =>
     ch c i * go T f (Q/32) (P*32) (s-c) (k-i) (acc+P*(c-i+32*i))) (min c k+1-lo))
   (T (acc+Q*(P*32))) (Nat.beq k s)) (T (acc+Q*P)) (Nat.beq k 0) := rfl
lemma vs {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
 Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)
lemma xP {T : ℕ → ℕ} {M : ℕ} (hT : ∀ l : List ℕ, l.length = M → T (bG l) = b3 l)
  (f : ℕ) : ∀ (cs q : List ℕ) (b k s : ℕ), cs.length < f → k ≤ s → s = (ex (b+1) cs).length →
  s ≤ 31 → s + q.length = M →
  go T f (ky cs) (32^b) s k (bG q) = pending (ex (b+1) cs) q k := by
 induction f with
 | zero => intro cs q b k s h; omega
 | succ f ih =>
  intro cs q b k s hf hk hs h31 hM
  rw [go_s]
  by_cases h0 : k = 0
  ·subst h0
   change T _ = _
   rw [l8 _ _ fun x hx => (Nat.le_add_left 1 b).trans (vh hx), jx,
    ← hT _ (by have := congrArg List.length (jx b cs)
               rw [List.length_map] at this
               rw [List.length_append, ← this, ← hs, hM]), hJ, rW]
   congr 1
   exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))
  rw [vs h0]
  by_cases h1 : k = s
  ·rw [show Nat.beq k s = true by simpa using h1]
   change T _ = _
   rw [h1, hs, ub, ← hT _ (by rw [List.length_append, ← hs, hM]), hJ, rW]
   congr 1
   refine (add_comm _ _).trans (congrArg (· + _) ?_)
   ring
  rw [vs h1]
  cases cs with
  | nil => simp [ex] at hs; omega
  | cons c cs =>
   rw [ex, List.length_append, List.length_replicate] at hs
   have hc : c < 32 := by omega
   have hm : ky (c::cs) % 32 = c := by rw [ky]; omega
   have hd : ky (c::cs) / 32 = ky cs := by rw [ky]; omega
   simp only [oW, xq, hm, hd]
   rw [ex, mR]
   change ∑ t ∈ range (min c k + 1 - (k-(s-c))), ch c (k-(s-c)+t) *
    go T f (ky cs) (32^b*32) (s-c) (k-(k-(s-c)+t))
     (bG q + 32^b*(c-(k-(s-c)+t)+32*(k-(s-c)+t))) = _
   have hz : ∀ i ∈ range (c+1), i ∉ Ico (k-(s-c)) (min c k+1) →
     c.choose i * bV (b+1) c (ex (b+1+1) cs) q k i = 0 := by
    intro i hi hn
    rw [mem_range] at hi
    rw [mem_Ico, not_and_or] at hn
    rw [bV]
    split
    ·rw [tK _ _ _ (by omega), mul_zero]
    ·rw [mul_zero]
   rw [← sum_subset (fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega) hz,
    sum_Ico_eq_sum_range]
   refine sum_congr rfl fun t ht => ?_
   rw [mem_range] at ht
   set i := k-(s-c)+t
   have hi : i ≤ c ∧ i ≤ k ∧ k - i ≤ s - c := by omega
   rw [xu c hc i (by omega), bV, if_pos ⟨hi.2.1, Or.inl (Nat.succ_ne_zero b)⟩, ← pow_succ]
   congr 1
   rw [← ih cs _ (b+1) (k-i) (s-c) (by simpa using hf) hi.2.2 (by omega) (by omega)
    (by simp [assign]; omega)]
   congr 1
   rw [assign, hJ, hJ, jB, jB, Nat.add_sub_cancel, pow_succ]
   ring
lemma wG {h : ℕ → ℕ → ℕ} (f : ℕ) : ∀ (cs : List ℕ) (a : ℕ), cs.length < f → ex a cs ≠ [] →
  (ex a cs).length ≤ 31 → (∀ x ∈ ex a cs, x ≤ 31) →
  (∀ b c ds, ds.length < cs.length → ex b ((c+1)::ds) = ex a cs → h b (ky ((c+1)::ds)) = b3 (ex a cs)) →
  low h f a (ky cs) = b3 (ex a cs) := by
 induction f with
 | zero => intro cs a hf; omega
 | succ f ih =>
  intro cs a hf hn hl hx hh
  cases cs with
  | nil => exact absurd rfl hn
  | cons c cs =>
   change Bool.rec (motive := fun _ => ℕ) _ _ (Nat.beq (Nat.mod (ky (c::cs)) 32) 0) = _
   have hm : Nat.mod (ky (c::cs)) 32 = c := by
    rw [ex, List.length_append, List.length_replicate] at hl
    change (c + 32 * ky cs) % 32 = c
    omega
   rw [hm]
   cases c with
   | zero =>
    have he : ex a (0::cs) = ex (a+1) cs := by simp [ex]
    rw [he] at hn hl hx hh ⊢
    have hd : Nat.div (ky (0::cs)) 32 = ky cs := by
     change (0 + 32 * ky cs) / 32 = _
     omega
    change low h f (a+1) (Nat.div (ky (0::cs)) 32) = _
    rw [hd]
    exact ih cs (a+1) (by simpa using hf) hn hl hx fun b c ds h => hh b c ds (by simp; omega)
   | succ c => exact hh a c cs (by simp) rfl
lemma V_s (m K : ℕ) : V (m+1) K = low (fun a Q =>
   let T := fun K => Bool.rec (motive := fun _ => ℕ) 0 (force K (V m)) (Nat.blt K (Nat.pow 32 m))
   Bool.rec (motive := fun _ => ℕ)
    (go T 32 (Nat.sub Q 1) (Nat.pow 32 (Nat.sub a 1)) m a 0)
    (Bool.rec (motive := fun _ => ℕ) 0 (T (Nat.div Q 32)) (Nat.beq (Nat.mod Q 32) 1))
    (Nat.beq a 0)) 32 0 K := rfl
lemma V_ok (m : ℕ) (hm : m ≤ 31) (l : List ℕ) (hl : l.length = m) (hx : ∀ x ∈ l, x < m) :
  V m (bG l) = b3 l := by
 induction m generalizing l with
 | zero => rw [List.length_eq_zero_iff.mp hl]; exact qQ.symm
 | succ m ih =>
  obtain ⟨cs, h1, h2, h3⟩ := digits (m+1) l hx
  rw [← h2, ← iR h3]
  have hle := h3.length_eq.trans hl
  let T := fun K => Bool.rec (motive := fun _ => ℕ) 0 (force K (V m)) (Nat.blt K (Nat.pow 32 m))
  have hT : ∀ l : List ℕ, l.length = m → T (bG l) = b3 l := by
   intro l hl
   change Bool.rec (motive := fun _ => ℕ) 0 (force (bG l) (V m)) (Nat.blt (bG l) (32^m)) = _
   rw [oW]
   by_cases hb : ∀ x ∈ l, x < m
   ·have : bG l < 32^m := by
     cases m with
     | zero => rw [List.length_eq_zero_iff.mp hl]; decide
     | succ m =>
            have : bG l ≤ l.length * 32^m := by
             clear hl
             induction l with
             | nil => simp [bG]
             | cons a l ih' =>
              have h1 := ih' fun x hx => hb x (List.mem_cons_of_mem _ hx)
              have h2 : 32^a ≤ 32^m := Nat.pow_le_pow_right (by decide)
               (Nat.le_of_lt_succ (hb a List.mem_cons_self))
              rw [bG, List.length_cons, add_mul, one_mul]
              omega
            refine this.trans_lt ?_
            rw [hl, pow_succ, mul_comm]
            exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    rw [show Nat.blt (bG l) (32^m) = true by simpa [Nat.blt_eq] using this]
    exact ih (by omega) l hl hb
   ·push Not at hb
    obtain ⟨x, hx, hb⟩ := hb
    rw [tW hx (hl.trans_le hb)]
    have : 32^m ≤ bG l := by
     clear hl
     induction l with
     | nil => simp at hx
     | cons a l ih' =>
            rw [bG]
            rcases List.mem_cons.mp hx with rfl | hx
            ·exact (Nat.pow_le_pow_right (by decide) hb).trans (Nat.le_add_right _ _)
            ·exact (ih' hx).trans (Nat.le_add_left _ _)
    rw [show Nat.blt (bG l) (32^m) = false by
     rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; omega]
  rw [V_s]
  refine wG 32 cs 0 (by omega) (fun h => by simp [h] at hle) (by omega) (fun x hx' => ?_) ?_
  ·have := hx x (h3.mem_iff.mp hx'); omega
  intro b c ds hlt he
  have hb : b ≤ m := by
   have : b ∈ ex 0 cs := by rw [← he]; simp [ex]
   have := hx b (h3.mem_iff.mp this)
   omega
  rw [← he]
  rw [← he, ex, List.length_append, List.length_replicate] at hle
  cases b with
  | zero =>
   have hm' : Nat.mod (ky ((c+1)::ds)) 32 = c+1 := by
    change (c+1 + 32 * ky ds) % 32 = c+1
    omega
   have hd : Nat.div (ky ((c+1)::ds)) 32 = ky ds := by
    change (c+1 + 32 * ky ds) / 32 = _
    omega
   change Bool.rec (motive := fun _ => ℕ) 0 (T (Nat.div (ky ((c+1)::ds)) 32))
    (Nat.beq (Nat.mod (ky ((c+1)::ds)) 32) 1) = _
   rw [hm', hd]
   have hw : b3 (ex 0 ((c+1)::ds)) = pending (List.replicate c 0 ++ ex 1 ds) [] 0 := by
    rw [ex, List.replicate_succ, List.cons_append, mG]
    simp [pending]
   rw [hw]
   cases c with
   | zero =>
    change T (ky ds) = _
    rw [List.replicate_zero, List.nil_append, l8 _ _ fun x hx => vh hx, jx,
     List.append_nil, ← hT, rW, pow_zero, one_mul]
    have := congrArg List.length (jx 0 ds)
    rw [List.length_map] at this
    rw [zero_add] at this hle
    omega
   | succ c =>
    change 0 = _
    rw [List.replicate_succ, List.cons_append, eU]
    simp
  | succ b =>
   have h1' : Nat.sub (ky ((c+1)::ds)) 1 = ky (c::ds) := by
    change c+1 + 32 * ky ds - 1 = c + 32 * ky ds
    omega
   change go T 32 (Nat.sub (ky ((c+1)::ds)) 1) (32^b) m (b+1) 0 = _
   have hlen : m = (ex (b+1) (c::ds)).length := by
    rw [ex, List.length_append, List.length_replicate]; omega
   have hds : (c::ds).length < 32 := by rw [List.length_cons]; omega
   rw [h1', ← show bG [] = 0 from rfl, xP hT 32 (c::ds) [] b (b+1) m hds hb hlen
    (by omega) (by simp), ex, ex, List.replicate_succ, List.cons_append, mG]
   simp [pending]
lemma tp (k : ℕ) (hk : k ≤ 15) : R k = ar (k+k+1) := by
 rw [← np, ← V_ok (k+k+1) (by omega) _ (by simp)
  fun x hx => by rw [List.eq_of_mem_replicate hx]; omega, jB]
 rfl
end ab.Cnt
namespace ab.gC
open ab.Score ab.Cnt
lemma c3 : ar 3 = 2 :=
 (tp 1 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma dE : ar 5 = 24 :=
 (tp 2 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma dI : ar 7 = 2640 :=
 (tp 3 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma dH : ar 9 = 3230080 :=
 (tp 4 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma dg : ar 11 = 48251508480 :=
 (tp 5 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma dh : ar 13 = 9307700611292160 :=
 (tp 6 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
end ab.gC
namespace ab.gJ
lemma c3 : ar 3 = 2 := gC.c3
lemma dE : ar 5 = 24 := gC.dE
lemma dI : ar 7 = 2640 := gC.dI
lemma dH : ar 9 = 3230080 := gC.dH
lemma dg : ar 11 = 48251508480 := gC.dg
lemma dh : ar 13 = 9307700611292160 := gC.dh
end ab.gJ
namespace ab.Score
lemma c3 : ar 3 = 2 := gJ.c3
lemma dE : ar 5 = 24 := gJ.dE
lemma dI : ar 7 = 2640 := gJ.dI
lemma dH : ar 9 = 3230080 := gJ.dH
lemma dg : ar 11 = 48251508480 := gJ.dg
lemma dh : ar 13 = 9307700611292160 := gJ.dh
end ab.Score
namespace ab.aj
noncomputable section
open _root_.ab.Bound
def bH : ℕ → ℕ
 | 2 => 2
 | 4 => 24
 | 6 => 2640
 | 8 => 3230080
 | 10 => 48251508480
 | 12 => 9307700611292160
 | _ => 0
def sa : ℕ → ℕ
 | 4 => 285
 | 6 => 481
 | 8 => 623
 | 10 => 735
 | 12 => 827
 | 14 => 1038
 | 16 => 1105
 | 18 => 1165
 | _ => 0
def w4 (d : ℕ) : Box :=
 ⟨(2*(sa d:ℚ)-1)/2000,(2*(sa d:ℚ)+1)/2000⟩
abbrev g0 (d : ℕ) : Prop :=
 (A d (bH d)).box.narrow (w4 d).lo (w4 d).hi
lemma row4 : g0 4 := by decide +kernel
lemma row6 : g0 6 := by decide +kernel
lemma row8 : g0 8 := by decide +kernel
lemma xW : g0 10 := by decide +kernel
lemma xA : g0 12 := by decide +kernel
lemma xC : g0 14 := by decide +kernel
lemma xN : g0 16 := by decide +kernel
lemma xM : g0 18 := by decide +kernel
lemma w1 {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : g0 d := by
 obtain ⟨_,_,k,hk⟩ := h
 have : d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
 rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact row4
 ·exact row6
 ·exact row8
 ·exact xW
 ·exact xA
 ·exact xC
 ·exact xN
 ·exact xM
def lZ (d : ℕ) : Bound :=
 ⟨(A d (bH d)).val,
   if 4 ≤ d ∧ d ≤ 18 ∧ Even d then w4 d else (A d (bH d)).box,
   by
    split
    next h => exact (A d (bH d)).sound.xT (w1 h)
    next => exact (A d (bH d)).sound⟩
def aa (d : ℕ) := Bound.times (1/(d:ℚ)) (lZ d)
def BB (d : ℕ) := Bound.minus (Bound.times (-1) (L d (bH d))) (aa d)
def bb (d : ℕ) := Bound.times (1/(d:ℚ)) (BB d)
def PP (d : ℕ) := P d (bH d)
def rr (d : ℕ) := Bound.times (1/((d:ℚ)-1)) (Bound.plus (Bound.minus (G d) (PP d)) (bb d))
lemma wx {d : ℕ} (hd : 0 < d) : (aa d).val = (a d (bH d)).val := by
 change (↑((1:ℚ)/d):ℝ) * ((↑(d:ℚ):ℝ) * (a d (bH d)).val) = _
 push_cast
 field_simp
lemma wy {d : ℕ} (hd : 0 < d) : (BB d).val = (B d (bH d)).val := by
 change (↑(-1:ℚ):ℝ) * (L d (bH d)).val - (aa d).val = _
 rw [wx hd]
 change _ - ((↑(-1:ℚ):ℝ) * (L d (bH d)).val -
  (↑(d:ℚ):ℝ) * (b d (bH d)).val) = (↑(d:ℚ):ℝ) * (b d (bH d)).val
 ring
lemma wu {d : ℕ} (hd : 0 < d) : (bb d).val = (b d (bH d)).val := by
 change (↑((1:ℚ)/d):ℝ)*(BB d).val = _
 rw [wy hd]
 change _ * ((↑(d:ℚ):ℝ) * (b d (bH d)).val) = _
 push_cast
 field_simp
lemma xH {d : ℕ} (hd : 0 < d) : (rr d).val = (r d).val := by
 change (↑((1:ℚ)/((d:ℚ)-1)):ℝ) * ((G d).val - (PP d).val + (bb d).val) = _
 rw [wu hd]
 simp only [r, b, PP, Bound.times, Bound.minus]
 ring
end
end ab.aj
namespace ab.aj
noncomputable section
open _root_.ab.Bound
def delta (d : ℕ) : Bound := Bound.minus (bb (d-2)) (bb d)
abbrev separated (x y : Bound) := x.box.hi < y.box.lo
def mx (x y : Bound) := x.val < y.val
abbrev rL (R : Bound → Bound → Prop) (d : ℕ) :=
 R (cp 0) (bb d) ∧
 R (Bound.plus (bb d) (rr d)) (Bound.plus (bb (d-2)) (rr (d-2))) ∧
 R (Bound.minus (Bound.times (-2) C) (gE (h d))) (Bound.times ((d:ℚ)-1) (bb (d-2))) ∧
 R (Bound.times (3/2) (lZ d)) (Bound.times ((d:ℚ)^2) (delta d)) ∧
 R (cp (7/12)) (Bound.times (d:ℚ) (Bound.minus (Bound.minus (Bound.plus (bb (d-2)) (Bound.times (1/2) (delta d))) (rr d)) (Bound.times (1/2) (aa d)))) ∧
 R (cp (4/9)) (Bound.times (d:ℚ) (Bound.minus (Bound.plus (bb (d-2)) (delta d)) (aa d))) ∧
 R (Bound.minus (X d) (cp (153/100))) (Bound.times ((d:ℚ)^2 / 2) (Bound.minus (PP (d-2)) (PP d))) ∧
 R (rr d) (aa d) ∧
 R (cp (1/(9*((d:ℚ)-1)))) (aa d) ∧
 R (Bound.minus (Bound.plus (Bound.times (2:ℚ) (aa d)) (bb d)) (rr d)) (cp (23/80)) ∧
 R (Bound.times (2:ℚ) (Bound.minus (Bound.plus (aa d) (bb d)) (rr d))) (cp (23/80 + 4/(9*((d:ℚ)-1)))) ∧
 R (cp (7/12)) (Bound.plus (Bound.minus (BB d) (lZ d)) (Bound.times (d:ℚ) (rr d))) ∧
 R (Bound.times (2:ℚ) (PP d)) (BB d)
abbrev cross (d : ℕ) : Prop :=
 let t : ℚ := 7/(12*(d:ℚ))
 0 < I d ∧ ((1-z d)*(I d)^2 < (1+t+t^2/2)^2)
abbrev e9 (d : ℕ) := rL separated d ∧ cross d
lemma xK : e9 4 := by decide +kernel
lemma xo : e9 6 := by decide +kernel
lemma xV : e9 8 := by decide +kernel
lemma xd : e9 10 := by decide +kernel
lemma w6 : e9 12 := by decide +kernel
lemma wH : e9 14 := by decide +kernel
lemma w2 : e9 16 := by decide +kernel
lemma xb : e9 18 := by decide +kernel
lemma ud {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : e9 d := by
 obtain ⟨_,_,k,hk⟩ := h
 have : d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
 rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact xK
 ·exact xo
 ·exact xV
 ·exact xd
 ·exact w6
 ·exact wH
 ·exact w2
 ·exact xb
lemma checked {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : rL mx d := by
 obtain ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩ := (ud h).1
 exact ⟨lt a,lt b,lt c,lt e,lt f,lt g,lt i,lt j,lt k,lt l,lt m,lt n,lt p⟩
end
end ab.aj
namespace ab.aj
open Score Real _root_.ab.Bound
noncomputable section
lemma sD {d : ℕ} (h : 2 ≤ d ∧ d ≤ 12 ∧ Even d) :
  bH d = ar (d+1) := by
 obtain ⟨_,_,k,hk⟩ := h
 have : d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 := by omega
 rcases this with rfl|rfl|rfl|rfl|rfl|rfl
 ·exact c3.symm
 ·exact dE.symm
 ·exact dI.symm
 ·exact dH.symm
 ·exact dg.symm
 ·exact dh.symm
def dS (d : ℕ) : ℝ :=
 log ((ar (d+1) : ℝ)/2^(d/2*(d+1))) / (d+1:ℝ)
def rx (d : ℕ) : ℝ :=
 let m := (d:ℝ)+1
 if d ≤ 12 then dS d else
  (log m + log (π/2)/2 - 1/2)/m + 1/(8*m^2) - log (π/2)/2 - log m/2
def ao (d : ℕ) : ℝ := rx d - log (h d : ℝ)
def aY (d : ℕ) : ℝ := - log (prod d : ℝ) / 2
def beta (d : ℕ) : ℝ := ao d - aY d / d
def alpha (d : ℕ) : ℝ := - rx d - d * beta d
def a3 (d : ℕ) : ℝ := (log (2*((d:ℝ)-1)/d)/2 - aY d / d) / ((d:ℝ)-1)
def vx (d : ℕ) : ℝ := beta (d-2) - beta d
lemma uE {d : ℕ} (h : 2 ≤ d ∧ Even d) : (L d (bH d)).val = rx d := by
 unfold L rx
 dsimp only
 split
 next hd =>
  rw [sD ⟨h.1,hd,h.2⟩]
  simp only [times,gE,dS,xR]
  push_cast
  ring
 next =>
  simp only [times,plus,minus,cp,gE,C]
  push_cast
  ring
lemma T_eq (d : ℕ) : (T d).val = aY d := by
 simp only [T,times,gE,aY]
 push_cast
 ring
lemma wJ {d : ℕ} (h : 2 ≤ d ∧ Even d) : (PP d).val = ao d := by
 simp only [PP,P,minus,gE,ao,uE h]
lemma nJ {d : ℕ} (h : 2 ≤ d ∧ Even d) : (b d (bH d)).val = beta d := by
 change (PP d).val - (↑((1:ℚ)/d) : ℝ)*(T d).val = _
 rw [wJ h,T_eq,beta]
 push_cast
 ring
lemma iI {d : ℕ} (h : 2 ≤ d ∧ Even d) : (bb d).val = beta d :=
 (wu (by omega)).trans (nJ h)
lemma oR {d : ℕ} (h : 2 ≤ d ∧ Even d) : (a d (bH d)).val = alpha d := by
 simp only [a,minus,times,uE h,nJ h,alpha]
 push_cast
 ring
lemma jU {d : ℕ} (h : 2 ≤ d ∧ Even d) : (aa d).val = alpha d :=
 (wx (by omega)).trans (oR h)
lemma vq {d : ℕ} (h : 2 ≤ d ∧ Even d) : (lZ d).val = d*alpha d := by
 change (↑(d:ℚ):ℝ) * (a d (bH d)).val = _
 rw [oR h]
 push_cast
 rfl
lemma uc {d : ℕ} (h : 2 ≤ d ∧ Even d) : (BB d).val = d*beta d := by
 rw [wy (by omega : 0 < d)]
 change (↑(d:ℚ):ℝ) * (b d (bH d)).val = _
 rw [nJ h]
 push_cast
 rfl
lemma ug {d : ℕ} (h : 2 ≤ d) : (rr d).val = a3 d := by
 rw [xH (by omega : 0 < d)]
 simp only [r,times,minus,G,gE,a3,T_eq]
 push_cast
 ring
end
end ab.aj
namespace ab.Binomial
open Finset Real aj
lemma qn (n : ℕ) (f : ℕ → ℚ) :
  (((List.range n).map f).sum : ℚ) = ∑ j ∈ range n, f j := by
 induction n with
 | zero => simp
 | succ n ih => simp [List.range_succ,sum_range_succ,ih]
end ab.Binomial
namespace ab.aj
open Real
open _root_.ab.Bound
structure oN (d : ℕ) : Prop where
 pos : 0 < beta d
 fall : beta d + a3 d < beta (d-2) + a3 (d-2)
 iC : -2 * (log (π/2)/2) - log (aj.h d:ℝ) < ((d:ℝ)-1)*beta (d-2)
 diff : 3/2 * (d*alpha d) < (d:ℝ)^2 * vx d
 second : 7/12 < (d:ℝ)*(beta (d-2) + 1/2*vx d - a3 d - 1/2*alpha d)
 third : 4/9 < (d:ℝ)*(beta (d-2) + vx d - alpha d)
 k9 : log (d:ℝ) - 153/100 < (d:ℝ)^2/2 * (ao (d-2) - ao d)
 order : a3 d < alpha d
 scale : 1/(9*((d:ℝ)-1)) < alpha d
 pair : 2*alpha d + beta d - a3 d < 23/80
 mix : 2*(alpha d + beta d - a3 d) < 23/80 + 4/(9*((d:ℝ)-1))
 endpt : 7/12 < (d:ℝ)*beta d - d*alpha d + d*a3 d
 wk : 2*ao d < d*beta d
lemma d1 {d : ℕ} (hd : 4 ≤ d) (he : Even d) : 2 ≤ d-2 ∧ Even (d-2) := by
 obtain ⟨k,hk⟩ := he
 exact ⟨by omega, k-1,by omega⟩
lemma nw {d : ℕ} (hd : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : oN d := by
 have ha : 2 ≤ d ∧ Even d := ⟨by omega,hd.2.2⟩
 have hp := d1 hd.1 hd.2.2
 have hh := checked hd
 simp only [rL,mx,delta,minus,plus,times,cp,gE,C,X,
  jU ha,iI ha,iI hp,ug ha.1,ug hp.1,
  vq ha,uc ha,wJ ha,wJ hp] at hh
 push_cast at hh
 obtain ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩ := hh
 exact ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩
lemma at_two :
  alpha 2 = 0 ∧ a3 2 = 0 ∧ beta 2 = log 2/3 ∧ ao 2 = log 2/3 := by
 have hg : prod 2 = 1 := by decide +kernel
 have hh : h 2 = 1/2 := by decide +kernel
 have hl : rx 2 = -(2*log 2)/3 := by
  change log ((ar 3:ℝ)/2^3)/((2:ℕ)+1:ℝ) = _
  rw [Score.c3]
  push_cast
  rw [log_div (by norm_num) (by norm_num), log_pow]
  push_cast
  ring
 have hp : ao 2 = log 2/3 := by
  rw [ao,hh,hl]
  push_cast
  rw [one_div,log_inv]
  ring
 have ht : aY 2 = 0 := by simp [aY,hg]
 simp only [alpha,beta,a3,hp,ht,hl]
 norm_num
 ring
lemma oN.nonneg {d : ℕ} (h : oN d) (hd : 4 ≤ d) :
  0 < alpha d ∧ 0 < vx d := by
 have hl : (4:ℝ) ≤ d := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have h1 := lt_trans (by positivity) h.scale
 exact ⟨h1,pos_of_mul_pos_right (lt_trans (by positivity) h.diff) (sq_nonneg _)⟩
end ab.aj
namespace ab.aj
noncomputable section
open Real
open _root_.ab.Bound
def uL (n : ℕ) : ℚ :=
 ((List.range n).map fun i : ℕ => 1/((i:ℚ)+1)).sum
abbrev iv (d : ℕ) : Prop :=
 separated (cp (1/4)) (Bound.minus (pI d) (lZ d)) ∧
 separated (Bound.minus (pI d) (lZ d)) (cp (1/3)) ∧
 separated (uR d) (BB d) ∧ separated (BB d) (u1 d) ∧
 separated (aa d) (cp (7/100)) ∧ separated (Bound.times (6:ℚ) (bb d)) (cp (57/100))
lemma w3 : iv 16 := by decide +kernel
lemma wQ : iv 18 := by decide +kernel
structure aL (d : ℕ) : Prop where
 AV : 1/4 < log d/2 - d*alpha d
 VA : log d/2 - d*alpha d < 1/3
 lower : log d/2+log (π/2)/2-(3*log d-2)/(2*d) < d*beta d
 upper : d*beta d < log d/2 + log (π/2)/2
lemma boundary {d : ℕ} (hd : d = 16 ∨ d = 18) :
  aL d ∧ alpha d < 7/100 ∧ 6*beta d < 57/100 := by
 have ha : 2 ≤ d ∧ Even d := by rcases hd with rfl|rfl <;> decide
 have h : iv d := by rcases hd with rfl|rfl; exact w3; exact wQ
 obtain ⟨a,b,c,e,f,g⟩ := h
 have ru := And.intro (Bound.lt a) (And.intro (Bound.lt b) (And.intro (Bound.lt c)
  (And.intro (Bound.lt e) (And.intro (Bound.lt f) (Bound.lt g)))))
 simp only [uR,u1,pI,X,gE,C,times,minus,plus,cp,jU ha,iI ha,
  vq ha,uc ha] at ru
 push_cast at ru
 obtain ⟨a1,a2,b1,b2,f1,g1⟩ := ru
 refine ⟨⟨by linarith only [a1],by linarith only [a2],?_,by linarith only [b2]⟩,f1,g1⟩
 rw [div_eq_mul_one_div (3*log (d:ℝ)-2)]
 linarith only [b1]
end
end ab.aj
namespace ab.hH
open Real aj
lemma iQ {x : ℝ} (h : 1 ≤ x) : log x ≤ (x-1/x)/2 := by
 have h0 := a6.aQ (f:=fun y => (y-y⁻¹)/2-log y) h (by
  intro y hy
  have hp := zero_lt_one.trans_le hy.1
  have hi := hasDerivAt_id' y
  have h1 := ((hi.sub (hi.inv hp.ne')).div_const 2).sub (Real.hasDerivAt_log hp.ne')
  refine ⟨_,h1,?_⟩
  field_simp
  nlinarith [sq_nonneg (y-1)])
 norm_num at h0
 rw [one_div]
 linarith
end ab.hH
namespace ab.Harmonic
open Real Finset aj
def H (D : ℕ) : ℝ := ∑ i ∈ range D, 1/((i:ℝ)+1)
def Q (D : ℕ) : ℝ := ∑ i ∈ range D, 1/((i:ℝ)+1)^2
def di (D : ℕ) : ℝ := H D - log ((D:ℝ)+1) + 1/(2*(D+1:ℝ))
def ob (D : ℕ) : ℝ := di D + 1/(8*((D:ℝ)+1)^2)
lemma xx (D : ℕ) : H D = (uL D:ℝ) := by
 rw [uL,Binomial.qn,H]
 push_cast
 rfl
lemma uz (D : ℕ) : H (D+1) = H D + 1/((D:ℝ)+1) := by
 rw [H,H,sum_range_succ]
lemma xE (D : ℕ) : Q (D+1) = Q D + 1/((D:ℝ)+1)^2 := by
 rw [Q,Q,sum_range_succ]
lemma gl {u : ℝ} (hu : 0 < u) :
  0 ≤ 1/u - log ((u+1)/u) + 1/(2*(u+1)) - 1/(2*u) ∧
  1/u - log ((u+1)/u) + 1/(2*(u+1)) - 1/(2*u) ≤ 1/(8*u^2) - 1/(8*(u+1)^2) := by
 have hr : 1 ≤ (u+1)/u := by rw [le_div_iff₀ hu]; linarith
 have ha := hH.iQ hr
 have hb := a6.lower hr
 have he : 1/u + 1/(2*(u+1)) - 1/(2*u) = ((u+1)/u-1/((u+1)/u))/2 := by
  field_simp
  ring
 have hs : 2*((u+1)/u-1)/((u+1)/u+1) = 2/(2*u+1) := by
  field_simp
  ring
 rw [hs] at hb
 have hh : 1/u-2/(2*u+1)+1/(2*(u+1))-1/(2*u) ≤ 1/(8*u^2)-1/(8*(u+1)^2) := by
  field_simp
  ring_nf
  linarith
 constructor <;> linarith only [ha,hb,he,hh]
lemma tY : Monotone di := by
 apply monotone_nat_of_le_succ
 intro D
 have h := (gl (by positivity : 0 < (D:ℝ)+1)).1
 rw [log_div (by positivity) (by positivity)] at h
 rw [di,di,uz,Nat.cast_add,Nat.cast_one]
 linarith only [h]
lemma vD : Antitone ob := by
 apply antitone_nat_of_succ_le
 intro D
 have h := (gl (by positivity : 0 < (D:ℝ)+1)).2
 rw [log_div (by positivity) (by positivity)] at h
 rw [ob,ob,di,di,uz,Nat.cast_add,Nat.cast_one]
 linarith only [h]
lemma r7 : 576/1000 < di 17 ∧ ob 17 < 578/1000 := by
 have hu : (uL 17:ℝ) = 42142223/12252240 := by
  rw [show uL 17 = 42142223/12252240 by decide +kernel]
  push_cast
  rfl
 have h1 : (289037:ℝ)/100000 < log 18 := by
  have h : (↑((289037:ℚ)/100000):ℝ) < log (↑(18:ℚ):ℝ) :=
   Bound.kA (by decide +kernel)
  push_cast at h
  exact h
 have h2 : log 18 < (289038:ℝ)/100000 := by
  have h : log (↑(18:ℚ):ℝ) < (↑((289038:ℚ)/100000):ℝ) :=
   Bound.kC (by decide +kernel)
  push_cast at h
  exact h
 unfold ob di
 rw [xx,hu]
 norm_num
 constructor <;> linarith
lemma cd {D : ℕ} (hD : 17 ≤ D) :
  576/1000 < di D ∧ di D < 578/1000 ∧ 34/10 < H D := by
 have hup : di D ≤ ob D := le_add_of_nonneg_right (by positivity)
 have hh : Monotone H := monotone_nat_of_le_succ (fun i => by
  rw [uz]; exact le_add_of_nonneg_right (by positivity))
 refine ⟨r7.1.trans_le (tY hD),
  (hup.trans (vD hD)).trans_lt r7.2,lt_of_lt_of_le ?_ (hh hD)⟩
 rw [xx]
 have hs := (Rat.cast_lt (K:=ℝ)).mpr (by decide +kernel : (34:ℚ)/10 < uL 17)
 push_cast at hs
 exact hs
lemma uJ {D : ℕ} (hd : 7 ≤ D) : 3/2 < Q D ∧ Q D < 17/10 := by
 have hh : 3/2 < Q D ∧ Q D + 1/(D:ℝ) < 17/10 := by
  induction D,hd using Nat.le_induction with
  | base => norm_num [Q,sum_range_succ]
  | succ m hm ih =>
   have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
   have he : 1/((m:ℝ)+1)^2 + 1/((m:ℝ)+1) ≤ 1/(m:ℝ) := by
    field_simp
    nlinarith
   rw [xE,Nat.cast_succ]
   exact ⟨ih.1.trans_le (le_add_of_nonneg_right (by positivity)),by linarith only [he,ih.2]⟩
 exact ⟨hh.1,lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hh.2⟩
end ab.Harmonic
namespace ab.aL
open Harmonic Finset
def X (y i : ℝ) := (2-1/i)*y - (i-1)*y^2
def Xs (D j : ℕ) := X (1/(D:ℝ)) ((j:ℝ)+1)
def SX (D : ℕ) := ∑ j ∈ range D, Xs D j
def SQ (D : ℕ) := ∑ j ∈ range D, Xs D j ^ 2
lemma gu (D : ℕ) :
  (∑ j ∈ range D, (j:ℝ)) = D*((D:ℝ)-1)/2 := by
 induction D with
 | zero => simp
 | succ d ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
lemma v3 (D : ℕ) :
  (∑ j ∈ range D, (j:ℝ)^2) = D*((D:ℝ)-1)*(2*D-1)/6 := by
 induction D with
 | zero => simp
 | succ d ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
lemma wq {D : ℕ} (hd : 0 < (D:ℝ)) :
  SX D = 3/2+(1/2-H D)*(1/(D:ℝ)) := by
 let y := 1/(D:ℝ)
 have he (j : ℕ) : Xs D j = 2*y-y*(1/((j:ℝ)+1))-y^2*j := by
  unfold Xs X
  rw [add_sub_cancel_right]
  unfold y
  ring
 unfold SX
 simp only [he,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,gu]
 rw [← H]
 unfold y
 field_simp
 ring
lemma square (y j : ℝ) (hj : 0 ≤ j) :
  X y (j+1)^2 = y^2*(4-4*(1/(j+1))+1/(j+1)^2) -
   2*y^3*(2*j-1+1/(j+1)) + y^4*j^2 := by
 unfold X
 field_simp
 ring
lemma xL {D : ℕ} (hd : 0 < (D:ℝ)) :
  SQ D = 7/3*(1/(D:ℝ))+(7/2-4*H D+Q D)*(1/(D:ℝ))^2+
   (1/6-2*H D)*(1/(D:ℝ))^3 := by
 unfold SQ Xs
 simp only [square _ _ (Nat.cast_nonneg _),sum_add_distrib,sum_sub_distrib,← mul_sum,
  sum_const,card_range,nsmul_eq_mul,gu,v3]
 rw [← H,← Q]
 field_simp
 ring
lemma q0 {D i : ℝ} (hi : 1 ≤ i) (hd : i ≤ D) :
  0 ≤ X (1/D) i ∧ X (1/D) i ≤ (1/D)*(2-i*(1/D)) := by
 have hi0 : 0 < i := by linarith
 have hd0 : 0 < D := by linarith
 unfold X
 constructor
 ·field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0 ≤ 2*i-1)]
 ·field_simp
  linarith
lemma fG {D j : ℕ} (hj : j ∈ range D) :
  0 ≤ Xs D j ∧ Xs D j ≤ (1/(D:ℝ))*(2-((j:ℝ)+1)*(1/D)) :=
 q0 (by simp) (by exact_mod_cast mem_range.mp hj)
end ab.aL
namespace ab.Open
open Finset Real
def Z (D j : ℝ) := (j-1)/(D*(D+2-j))
def arg (D j : ℝ) := j*Z D j/D
def row (D j : ℝ) := G (arg D j)
def b0 (D n z : ℝ) := G (n*z/D) / n
def tot (D : ℝ) (n : ℕ) := ∑ i ∈ range n, row D (i+1)
def iY (D : ℝ) (n : ℕ) := tot D n / (n+1:ℝ)
def step (D : ℝ) (n : ℕ) := iY D n - iY D (n-1)
def avg (D : ℝ) (n : ℕ) := tot D n / ((n:ℝ)*(n+1))
def bz (D : ℝ) (n : ℕ) (z : ℝ) := b0 D n z - avg D n
@[simp] lemma xm (D : ℝ) : Z D 1 = 0 := by simp [Z]
@[simp] lemma arg_one (D : ℝ) : arg D 1 = 0 := by simp [arg]
@[simp] lemma r3 (D : ℝ) : row D 1 = 0 := by simp [row]
@[simp] lemma xF (D : ℝ) : tot D 0 = 0 := by simp [tot]
@[simp] lemma tot_one (D : ℝ) : tot D 1 = 0 := by simp [tot]
lemma jI (D : ℝ) (n : ℕ) : tot D (n+1) = tot D n + row D (n+1) := by
 rw [tot,tot,sum_range_succ]
lemma nj (D : ℝ) (n : ℕ) : avg D n = iY D n / n := by
 unfold avg iY
 simp only [div_eq_mul_inv, mul_inv_rev]
 ring
lemma diag (D : ℝ) {n : ℕ} (hn : 1 ≤ n) :
  bz D n (Z D n) = step D n := by
 obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
 unfold bz step b0 avg iY
 rw [jI,Nat.succ_sub_one,row,arg]
 push_cast
 field_simp
 ring
lemma nI {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ Z D j := by
 have hd0 : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 exact div_nonneg (sub_nonneg.mpr hj) (by positivity)
lemma n2 {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
  Z D j ≤ 1/(D+2-j) := by
 have hd0 : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 unfold Z
 field_simp
 linarith
lemma eG {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
  Z D j ≤ 1/2 := by
 refine (n2 hj hd).trans ?_
 exact one_div_le_one_div_of_le (by norm_num) (by linarith)
lemma qh {D B j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) (hb : D ≤ B) :
  Z B j ≤ Z D j := by
 have hd0 : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 unfold Z
 apply div_le_div_of_nonneg_left (sub_nonneg.mpr hj) (by positivity)
 exact mul_le_mul hb (by linarith) hq.le (by linarith)
lemma cn (D j : ℝ) : arg D j = j*(j-1)/(D^2*(D+2-j)) := by
 unfold arg Z
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
lemma ik {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ arg D j := by
 exact div_nonneg (mul_nonneg (by linarith) (nI hj hd)) (by linarith)
lemma eh {D j z : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) (hz : 0 ≤ z) :
  j*z/D ≤ z := by
 rw [div_le_iff₀ (by linarith : 0 < D),mul_comm]
 exact mul_le_mul_of_nonneg_left hd hz
lemma dw {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : arg D j < 1 :=
 ((eh hj hd (nI hj hd)).trans (eG hj hd)).trans_lt (by norm_num)
lemma jH {D i j : ℝ} (hi : 1 ≤ i) (h : i ≤ j) (hd : j ≤ D) :
  arg D i ≤ arg D j := by
 have hh : 0 < D := by linarith
 have h0 : 0 ≤ i-1 := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [cn,cn]
 have hj0 : 0 ≤ j-1 := by linarith
 have hj1 : 0 ≤ j := by linarith
 gcongr
lemma vJ {D i j : ℝ} (hi : 1 ≤ i) (h : i ≤ j) (hd : j ≤ D) :
  row D i ≤ row D j := inc (jH hi h hd) (dw (hi.trans h) hd)
lemma mT {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ row D j :=
 nn (ik hj hd) (dw hj hd)
lemma kS {D : ℝ} {n : ℕ} (hd : (n:ℝ) ≤ D) : 0 ≤ tot D n := by
 apply sum_nonneg
 intro i hi
 have h : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
 exact mT (by simp) (h.trans hd)
lemma qE {D : ℝ} {n : ℕ} (hd : (n:ℝ) ≤ D) : 0 ≤ iY D n :=
 div_nonneg (kS hd) (by positivity)
end ab.Open
namespace ab.Open
lemma oB (a b c : ℝ) : a/(b*c) = a/b/c := by
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
lemma wd {j x u r b : ℝ} (hj : 0 ≤ j) (h0 : 0 ≤ u) (hx : x < 1)
  (hu : u ≤ x) (hb : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
  (h : r*x-r*b ≤ j*((1-r)*(x-u))) :
  G x - G (r*b) ≤ (j+1)*F r x - j*F r u := by
 have h1 := cE hr hr' hx
 have h2 := cE hr hr' hb
 have h3 := cE hr hr' (hu.trans_lt hx)
 have hu' : 0 < 1-u := by linarith
 have h4 := r5 hx (hu.trans_lt hx) h1 h3
 have h5 := tangent h1 h2
 have h6 : (r*x-r*b)/(1-r*x) ≤ j * (2*(F r x-F r u)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hj)
  rw [← mul_div_assoc, oB]
  exact div_le_div_of_nonneg_right (h.trans (le_div_iff₀ hu' |>.mpr
   (mul_le_of_le_one_right (mul_nonneg hj (mul_nonneg (sub_nonneg.mpr hr')
     (sub_nonneg.mpr hu))) (by linarith)))) (by linarith)
 unfold F at *
 linarith only [h5,h6]
lemma vO {j x v r b : ℝ} (hj : 0 ≤ j) (hx : x < 1)
  (hv : v < 1) (hb : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
  (h : j*((1-r)*(b-v)) ≤ (x-b)*(1-r*v)) :
  (j+1)*F r b - j*F r v ≤ G x - G (r*b) := by
 have h1 := cE hr hr' hv
 have h2 := cE hr hr' hb
 have h3 := sn hb hv h2 h1
 have h4 := support hx hb
 have h5 : j * (2*(F r b-F r v)) ≤ (x-b)/(1-b) := by
  refine (mul_le_mul_of_nonneg_left h3 hj).trans ?_
  rw [← mul_div_assoc,mul_comm (1-b),oB]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < 1-r*v)).mpr h)
   (by linarith)
 unfold F at *
 linarith only [h4,h5]
def ratio (D : ℝ) := D/(D+1)
def b5 (D j : ℝ) := j * Z (D+1) j / D
lemma kK {D : ℝ} (hd : 0 < D) : 0 ≤ ratio D := by
 unfold ratio
 positivity
lemma kG {D : ℝ} (hd : 0 < D) : ratio D ≤ 1 := by
 rw [ratio,div_le_iff₀ (by positivity)]
 linarith
lemma ratio_mul {D : ℝ} (hd : 0 < D) (j z : ℝ) :
  ratio D * (j*z/D) = j*z/(D+1) := by
 unfold ratio
 field_simp
lemma kJ {D : ℝ} (hd : 0 < D) (j : ℝ) :
  ratio D * b5 D j = arg (D+1) j := ratio_mul hd j _
lemma jz {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
  b5 D j ≤ arg D j := by
 exact div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left (qh hj hd (by linarith : D ≤ D+1)) (by linarith))
  (by linarith)
end ab.Open
namespace ab.Open
lemma tc {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
  ratio D * arg D j - ratio D * b5 D j ≤
   j*((1-ratio D)*(arg D j-arg D (j-1))) := by
 have hD : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [kJ hD, cn, cn, cn,
  show D+2-(j-1) = (D+2-j)+1 by ring,
  show D+1+2-j = (D+2-j)+1 by ring, ratio]
 have h0 : 0 < j := by linarith
 have h1 : 0 < j-1 := by linarith
 field_simp
 rw [← sub_nonneg]
 obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
 obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hj
 ring_nf
 positivity
lemma tf {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
  j*((1-ratio D)*(b5 D j-b5 D (j-1))) ≤
   (arg D j-b5 D j)*(1-ratio D * b5 D (j-1)) := by
 have hD : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 have hl := (jz (by linarith : 1 ≤ j) hd)
 have hu : ratio D * b5 D (j-1) ≤ 1/(D+2-j+2) := by
  rw [kJ hD]
  have hp : j-1 ≤ D+1 := by linarith
  have h2 : 1 ≤ j-1 := by linarith
  apply (eh h2 hp (nI h2 hp)).trans
  simpa only [show D+1+2-(j-1) = D+2-j+2 by ring] using n2 h2 hp
 refine le_trans (b:=(arg D j-b5 D j)*((D+2-j+1)/(D+2-j+2))) ?_ ?_
 ·rw [cn]
  unfold b5 Z ratio
  rw [show D+1+2-j = D+2-j+1 by ring,show D+1+2-(j-1) = D+2-j+2 by ring]
  have h0 : 0 < j := by linarith
  have h1 : 0 < j-1 := by linarith
  field_simp
  rw [← sub_nonneg]
  obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
  obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hj
  ring_nf
  positivity
 ·apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hl)
  have he : (D+2-j+1)/(D+2-j+2) = 1 - 1/(D+2-j+2) := by
   field_simp
   ring
  linarith
end ab.Open
namespace ab.Open
lemma nc {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
  (j+1)*F (ratio D) (b5 D j) - j*F (ratio D) (b5 D (j-1)) ≤
    row D j - row (D+1) j ∧
  row D j - row (D+1) j ≤
   (j+1)*F (ratio D) (arg D j) - j*F (ratio D) (arg D (j-1)) := by
 have h0 : 0 < D := by linarith
 have h1 : 1 ≤ j := by linarith
 have h2 : 1 ≤ j-1 := by linarith
 have h3 : j-1 ≤ j := by linarith
 have h4 : j-1 ≤ D := by linarith
 have hx := dw h1 hd
 have hu := dw h2 h4
 have hb := (jz h1 hd).trans_lt hx
 have hv := (jz h2 h4).trans_lt hu
 have hr := kK h0
 have hs := kG h0
 rw [row,row,← kJ h0]
 exact ⟨vO (by linarith) hx hv hb hr hs (tf hj hd),
  wd (by linarith) (ik h2 h4) hx (jH h2 h3 hd) hb hr hs (tc hj hd)⟩
lemma vr {D : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D) :
  ((n:ℝ)+1)*F (ratio D) (b5 D n) ≤ tot D n - tot (D+1) n ∧
  tot D n - tot (D+1) n ≤ ((n:ℝ)+1)*F (ratio D) (arg D n) := by
 induction n,hn using Nat.le_induction with
 | base => simp [b5,F]
 | succ n h ih =>
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast h
  push_cast at hd ⊢
  obtain ⟨hl,hu⟩ := ih (by linarith)
  obtain ⟨h2,h3⟩ := nc (by linarith : 2 ≤ (n:ℝ)+1) hd
  rw [add_sub_cancel_right] at h2 h3
  rw [jI,jI]
  constructor <;> linarith only [hl,hu,h2,h3]
lemma ms {D n z : ℝ} (hd : 0 < D) :
  b0 D n z - b0 (D+1) n z = F (ratio D) (n*z/D)/n := by
 rw [b0,b0,F,ratio_mul hd,sub_div]
lemma sV {D z : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D)
  (hz : z ≤ Z (D+1) n) :
  bz D n z ≤ bz (D+1) n z := by
 have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hn0 : 0 < (n:ℝ) := by linarith
 have hp : 0 < D := by linarith
 have ht := (vr hn hd).1
 have hf : F (ratio D) ((n:ℝ)*z/D) ≤ F (ratio D) (b5 D n) :=
  wm (kK hp) (kG hp)
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hn0.le) hp.le)
   ((jz hn' hd).trans_lt (dw hn' hd))
 unfold bz avg
 suffices hh : b0 D n z - b0 (D+1) n z ≤
   (tot D n - tot (D+1) n)/((n:ℝ)*(n+1)) by
  rw [sub_div] at hh
  linarith only [hh]
 rw [ms hp]
 field_simp
 linarith only [ht,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)+1)]
lemma ra {D z : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D)
  (hz : Z D n ≤ z) (hu : z < 1) :
  bz (D+1) n z ≤ bz D n z := by
 have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hn0 : 0 < (n:ℝ) := by linarith
 have hp : 0 < D := by linarith
 have ht := (vr hn hd).2
 have hf : F (ratio D) (arg D n) ≤ F (ratio D) ((n:ℝ)*z/D) :=
  wm (kK hp) (kG hp)
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hn0.le) hp.le)
   ((eh hn' hd ((nI hn' hd).trans hz)).trans_lt hu)
 unfold bz avg
 suffices hh : (tot D n - tot (D+1) n)/((n:ℝ)*(n+1)) ≤
   b0 D n z - b0 (D+1) n z by
  rw [sub_div] at hh
  linarith only [hh]
 rw [ms hp]
 field_simp
 linarith only [ht,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)+1)]
end ab.Open
namespace ab.Open
lemma td {n D B : ℕ} (hn : 1 ≤ n) (hd : n ≤ D) (hb : n ≤ B) :
  bz D n (Z B n) ≤ step B n := by
 rw [← diag B hn]
 have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hb' : (n:ℝ) ≤ B := by exact_mod_cast hb
 rcases le_total D B with le|le
 ·suffices h : ∀ j : ℕ, D ≤ j → j ≤ B → bz D n (Z B n) ≤ bz j n (Z B n) from
   h B le le_rfl
  intro j h hj
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
   refine (ih (by omega)).trans ?_
   rw [Nat.cast_succ]
   apply sV hn (by exact_mod_cast hd.trans h)
   apply qh hn' _ (by exact_mod_cast hj)
   exact_mod_cast (by omega : n ≤ j+1)
 ·have hu : Z B n < 1 := (eG hn' hb').trans_lt (by norm_num)
  induction D,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
   rw [Nat.cast_succ]
   refine le_trans ?_ (ih (by omega))
   apply ra hn (by exact_mod_cast hb.trans h) _ hu
   exact qh hn' hb' (by exact_mod_cast h)
end ab.Open
namespace ab.Open
open Finset Real
lemma uj (n : ℕ) :
  (∑ i ∈ range n, ((i:ℝ)+1)*i) = (n:ℝ)*(n+1)*(n-1)/3 := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
lemma sg {D q x : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ) ≤ D)
  (hq : 0 < q) (hq' : q ≤ D+2-m) (hx : 0 < x) (hu : x < 1)
  (ha : arg D m ≤ x) :
  tot D m ≤ (m:ℝ)*(m+1)*(m-1)/3 * (G x/(D^2*q*x)) := by
 have h0 : 0 < D := by linarith
 rw [← uj,sum_mul]
 apply sum_le_sum
 intro i hi
 have h1 : (i:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hi
 have h2 : (i:ℝ)+1 ≤ D := h1.trans hd
 have h3 : 1 ≤ (i:ℝ)+1 := by simp
 have hs := mA (ik h3 h2) ((jH h3 h1 hd).trans ha) hu
 have hb : arg D (i+1) ≤ ((i:ℝ)+1)*i/(D^2*q) := by
  rw [cn,add_sub_cancel_right]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
   (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
 apply le_of_mul_le_mul_left _ hx
 refine hs.trans ((mul_le_mul_of_nonneg_right hb (nn hx.le hu)).trans (le_of_eq ?_))
 field_simp
lemma tO {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  tot D m ≤ ((m:ℝ)-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1)) * row D (m+1) := by
 let q := D+2-((m:ℝ)+1)
 have h0 : 0 < D := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hq : 0 < q := by unfold q; linarith
 have h1 : 1 ≤ (m:ℝ)+1 := by simp
 have he : arg D (m+1) = ((m:ℝ)+1)*m/(D^2*q) := by rw [cn,add_sub_cancel_right]
 have hx : 0 < arg D (m+1) := by rw [he]; positivity
 have hh := sg hm (by linarith : (m:ℝ) ≤ D) (by positivity : 0 < q+1)
  (by unfold q; linarith) hx (dw h1 hd) (jH hm (by linarith) hd)
 refine hh.trans_eq ?_
 change _ = ((m:ℝ)-1)*q/(3*(q+1)) * G (arg D (m+1))
 rw [he]
 field_simp
lemma tI {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  avg (D-1) m ≤ G (1/(D+2-(m+1)))*((m:ℝ)-1)/(3*(D-1)^2) := by
 let q := D+2-((m:ℝ)+1)
 have hq : 2 ≤ q := by unfold q; linarith
 have hq0 : 0 < q := by linarith
 have h0 : 0 < D-1 := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hm1 : (m:ℝ) ≤ D-1 := by linarith
 have hx : 1/q < 1 := (div_lt_one hq0).mpr (by linarith)
 have he : arg (D-1) m ≤ 1/q := by
  refine (eh hm hm1 (nI hm hm1)).trans ?_
  rw [show q = (D-1)+2-m by unfold q; ring]
  exact n2 hm hm1
 have hh := sg hm hm1 hq0 (by unfold q; linarith)
  (by positivity : 0 < 1/q) hx he
 rw [avg]
 refine (div_le_div_of_nonneg_right hh (by positivity)).trans_eq ?_
 change _ = G (1/q)*((m:ℝ)-1)/(3*(D-1)^2)
 field_simp
end ab.Open
namespace ab.Open
lemma rB {D z m : ℝ} (hm : 1 ≤ m) (hd : m+1 ≤ D) (hz : 0 ≤ z)
  (hu : z ≤ Z D (m+1)) :
  (m+1)*m*(b0 D (m+1) z-b0 D m z) ≤
    arg D (m+1) / (2*(1-arg D (m+1))) * row D (m+1) := by
 let t := (m+1)*z/D
 let v := m*z/D
 let x := arg D (m+1)
 have hp : 0 < D := by linarith
 have hm0 : 0 < m := by linarith
 have h1 : 1 ≤ m+1 := by linarith
 have ht : 0 ≤ t := by unfold t; positivity
 have hv : v ≤ t := by unfold v t; gcongr; linarith
 have htx : t ≤ x := by unfold t x arg; gcongr
 have hx : x < 1 := dw h1 hd
 have ht' := htx.trans_lt hx
 have hi : 0 < 1-t := by linarith
 have hj : 0 < 1-x := by linarith
 have hc : (m+1)*(t-v) = t := by unfold t v; ring
 have h2 := mul_le_mul_of_nonneg_left (tangent ht' (hv.trans_lt ht')) (by linarith : 0 ≤ m+1)
 rw [← mul_div_assoc,hc] at h2
 have h3 := (div_le_iff₀ (by linarith : 0 < 2-t)).mp (lower ht ht')
 have h4 : t/(1-t)-2*G t ≤ t/(1-t)*G t := by
  rw [sub_le_iff_le_add]
  field_simp
  linarith
 have h5 : t/(1-t)*G t ≤ x/(1-x)*G x := by
  apply mul_le_mul _ (inc htx hx) (nn ht ht') (div_nonneg (ht.trans htx) hj.le)
  have h0 : 0 ≤ x := ht.trans htx
  gcongr
 have he : (m+1)*m*(b0 D (m+1) z-b0 D m z) = m*G t-(m+1)*G v := by
  change (m+1)*m*(G t/(m+1)-G v/m) = _
  field_simp
 rw [he,row]
 change _ ≤ x/(2*(1-x))*G x
 rw [show x/(2*(1-x)) = x/(1-x)/2 by field_simp]
 linarith only [h2,h4,h5]
lemma kZ {m q : ℝ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
  (m+2)*m/(2*((m+1)*q-m)) ≤ m - 2*(m-1)*q/(3*(q+1)) := by
 have hp : 0 < q := by linarith
 have hv : 0 < (m+1)*q-m := by nlinarith
 field_simp
 rw [← sub_nonneg]
 obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hm
 obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hq
 ring_nf
 positivity
lemma nm {D m : ℝ} (hm : 1 ≤ m) (hd : m+1 ≤ D) :
  (m+2)*(arg D (m+1)/(2*(1-arg D (m+1)))) ≤
    m-2*(m-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1)) := by
 let q := D+2-(m+1)
 let x := arg D (m+1)
 have hp : 0 < m := by linarith
 have hv : 0 < D := by linarith
 have hq : 2 ≤ q := by unfold q; linarith
 have hq' : 0 < q := by linarith
 have hx : x < 1 := dw (by linarith) hd
 have h0 : 0 < (m+1)*q-m := by nlinarith
 have hr : x*((m+1)*q) ≤ m := by
  unfold x
  rw [cn,add_sub_cancel_right]
  change ((m+1)*m/(D^2*q))*((m+1)*q) ≤ m
  field_simp
  nlinarith
 refine le_trans ?_ (kZ hm hq)
 rw [← mul_div_assoc,div_le_div_iff₀ (by linarith : 0 < 2*(1-x)) (by positivity)]
 change (m+2)*x*(2*((m+1)*q-m)) ≤ (m+2)*m*(2*(1-x))
 linarith only [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ m+2)]
lemma down {D z : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D)
  (hz : 0 ≤ z) (hu : z ≤ Z D (m+1)) :
  bz D (m+1) z ≤ bz D m z := by
 have hp : 0 < (m:ℝ) := by linarith
 have h1 := mul_le_mul_of_nonneg_left (rB hm hd hz hu) (by positivity : 0 ≤ (m:ℝ)+2)
 have h2 := mul_le_mul_of_nonneg_right (nm hm hd) (mT (by simp) hd)
 have h3 := tO hm hd
 rw [bz,bz,avg,avg,jI]
 push_cast
 have h4 : ((m:ℝ)+1)*m*((m:ℝ)+2)*(b0 D (m+1) z-b0 D m z) ≤
   (m:ℝ)*row D (m+1)-2*tot D m := by
  have hs : (m:ℝ)-2*((m:ℝ)-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1)) =
    (m:ℝ)-2*(((m:ℝ)-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1))) := by ring
  rw [hs] at h2
  linarith only [h1,h2,h3]
 rw [show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
 field_simp
 linarith only [h4]
end ab.Open
namespace ab.Open
open Finset Real
lemma hF {D j m : ℝ} (hj : 1 ≤ j) (h : j ≤ m) (hd : m+1 ≤ D) :
  arg (D-1) j ≤ arg D (j+1) ∧
  (D-2)*(m+2)*arg (D-1) j ≤ D*m*arg D (j+1) := by
 have h0 : 0 < D := by linarith
 have hm : 0 < m := by linarith
 have hj0 : 0 < j := by linarith
 have hp : 0 < D-1 := by linarith
 have hq : 0 < D-1+2-j := by linarith
 rw [cn,cn,show D+2-(j+1) = D-1+2-j by ring,add_sub_cancel_right]
 constructor
 ·field_simp
  rw [← sub_nonneg]
  obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
  obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp h
  obtain ⟨c,hc,rfl⟩ := le_iff_exists_nonneg_add.mp hj
  ring_nf
  positivity
 ·field_simp
  rw [← sub_nonneg]
  obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
  obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp h
  obtain ⟨c,hc,rfl⟩ := le_iff_exists_nonneg_add.mp hj
  ring_nf
  positivity
lemma n0 {D j m : ℝ} (hj : 1 ≤ j) (h : j ≤ m) (hd : m+1 ≤ D) :
  (D-2)*(m+2)*row (D-1) j ≤ D*m*row D (j+1) := by
 have h0 : 0 < D := by linarith
 have hm : 0 < m := by linarith
 have hj0 : 0 < j := by linarith
 have hq : 0 < D+2-(j+1) := by linarith
 have hx : 0 < arg D (j+1) := by rw [cn,add_sub_cancel_right]; positivity
 have hu := dw (by linarith : 1 ≤ j+1) (by linarith : j+1 ≤ D)
 have hy := ik hj (by linarith : j ≤ D-1)
 obtain ⟨ha,hb⟩ := hF hj h hd
 have hc := mul_le_mul_of_nonneg_left (mA hy ha hu)
  (show 0 ≤ (D-2)*(m+2) from mul_nonneg (by linarith) (by linarith))
 have he := mul_le_mul_of_nonneg_right hb (nn hx.le hu)
 rw [row,row]
 apply le_of_mul_le_mul_left _ hx
 linarith only [hc,he]
lemma sR {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  avg (D-1) m - avg D (m+1) ≤ 2/D * avg (D-1) m := by
 have hp : 0 < D := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hs : (D-2)*((m:ℝ)+2)*tot (D-1) m ≤ D*m*tot D (m+1) := by
  rw [tot,tot,sum_range_succ',Nat.cast_zero,zero_add,r3,add_zero,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  push_cast
  exact n0 (by simp) (by exact_mod_cast mem_range.mp hi) hd
 rw [avg,avg]
 push_cast
 rw [show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
 field_simp
 linarith only [hs]
end ab.Open
namespace ab.Open
open Real
def weight (q : ℝ) : ℝ := (2*q-1)/(3*(q-1))
lemma weight_pos {q : ℝ} (hq : 2 ≤ q) : 0 < weight q := by
 exact div_pos (by linarith) (by linarith)
lemma uN {q : ℝ} (hq : 2 ≤ q) : 4*q*G (1/q)/3 ≤ weight q := by
 have hp : 0 < q := by linarith
 have h1 : 0 < q-1 := by linarith
 have hx : 1 ≤ q/(q-1) := by rw [le_div_iff₀ h1]; linarith
 have ht := hH.iQ hx
 have he : 1-1/q = (q/(q-1))⁻¹ := by field_simp
 rw [G,he,log_inv,neg_neg]
 refine le_trans (b:=4*q*((q/(q-1)-1/(q/(q-1)))/2/2)/3) ?_ ?_
 ·gcongr
 ·rw [weight]
  field_simp
  linarith
lemma jM {D n : ℝ} (h : 2 ≤ n) (hd : n ≤ D) :
  (D+2*(D+2-n)-1)*Z D n ≤ D := by
 let q := D+2-n
 have hq : 2 ≤ q := by unfold q; linarith
 have hq' : q ≤ D := by unfold q; linarith
 have hp : 0 < D := by linarith
 have hq0 : 0 < q := by linarith
 change (D+2*q-1)*((n-1)/(D*q)) ≤ D
 rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
 have he : (D+2*q-1)*(n-1) = D^2+q*D-(2*q-1)*(q-1) := by unfold q; ring
 rw [he]
 linarith only [mul_le_mul_of_nonneg_right hq' hp.le,
  mul_le_mul_of_nonneg_right hq (sq_nonneg D),
  mul_nonneg (show 0 ≤ 2*q-1 by linarith) (show 0 ≤ q-1 by linarith)]
lemma pH {D n t : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
  (ht : t ≤ Z D n) : weight (D+2-n)*(D-n*t) ≤ D*(1-t) := by
 let q := D+2-n
 have hq : 2 ≤ q := by unfold q; linarith
 have hh : (D+2*q-1)*t ≤ D :=
  (mul_le_mul_of_nonneg_left ht (by linarith)).trans (jM hn hd)
 have hq0 : 0 < q-1 := by linarith
 change ((2*q-1)/(3*(q-1)))*(D-n*t) ≤ D*(1-t)
 rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 have he : D*(1-t)*(3*(q-1)) - (2*q-1)*(D-n*t) = (q-2)*(D-(D+2*q-1)*t) := by
  unfold q
  ring
 exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hh))
lemma jK {D n t : ℝ} (hn : 1 ≤ n) (hd : n ≤ D)
  (ht : 0 ≤ t) (hu : t < 1) :
  HasDerivAt (b0 D n) (1/(2*(D-n*t))) t := by
 have h0 : 0 < D := by linarith
 have hn0 : 0 < n := by linarith
 have hx := (eh hn hd ht).trans_lt hu
 have hp : 0 < 1-n*t/D := by linarith
 have hq : 0 < D-n*t := by nlinarith
 have hf := (((r9 hx).comp t (((hasDerivAt_id' t).const_mul n).div_const D)).div_const n)
 unfold b0
 convert! hf using 1
 rw [show 1-n*t/D = (D-n*t)/D by field_simp]
 field_simp
lemma slope {D n t : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
  (ht : 0 ≤ t) (hu : t < 1) :
  HasDerivAt (fun x => b0 (D-1) (n-1) x - b0 D n x)
   ((1-t)/(2*(D-n*t)*(D-1-(n-1)*t))) t := by
 have h0 : 0 < D-n*t := by nlinarith
 have h1 : 0 < D-1-(n-1)*t := by nlinarith
 have hf := (jK (by linarith : 1 ≤ n-1) (by linarith : n-1 ≤ D-1) ht hu).sub
  (jK (by linarith : 1 ≤ n) hd ht hu)
 convert! hf using 1
 have hfr (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
   (a-b)/(2*a*b) = 1/(2*b)-1/(2*a) := by field_simp
 rw [show 1-t = (D-n*t)-(D-1-(n-1)*t) by ring]
 exact hfr _ _ h0 h1
end ab.Open
namespace ab.Open
lemma su {D n z : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
  (hu : z < 1) (hz : Z D n ≤ z) :
  weight (D+2-n) * Z D n / (2*D*(D-1)) ≤ b0 (D-1) (n-1) z - b0 D n z := by
 let c := Z D n
 let w := weight (D+2-n)
 have hp : 0 < D := by linarith
 have hp' : 0 < D-1 := by linarith
 have hc : 0 ≤ c := nI (by linarith) hd
 have hw : 0 < w := weight_pos (by linarith)
 let f := fun t => b0 (D-1) (n-1) t - b0 D n t
 have inc : f c ≤ f z := by
  apply a6.aQ hz
  intro t ht
  have ht0 : 0 ≤ t := hc.trans ht.1
  have ht1 := ht.2.trans_lt hu
  have h1 : 0 < D-n*t := by nlinarith
  have h2 : 0 < D-1-(n-1)*t := by nlinarith
  exact ⟨_,slope hn hd ht0 ht1,
   div_nonneg (by linarith) (by positivity)⟩
 have lin : f 0 - w/(2*D*(D-1))*0 ≤ f c - w/(2*D*(D-1))*c := by
  apply a6.aQ (f := fun t => f t - w/(2*D*(D-1))*t) hc
  intro t ht
  have ht0 := ht.1
  have ht1 := (ht.2.trans hz).trans_lt hu
  have h1 : 0 < D-n*t := by nlinarith
  have h2 : 0 < D-1-(n-1)*t := by nlinarith
  refine ⟨_, (slope hn hd ht0 ht1).sub ((hasDerivAt_id' t).const_mul
   (w/(2*D*(D-1)))),?_⟩
  rw [mul_one,sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : w*(D-n*t) ≤ D*(1-t) := pH hn hd ht.2
  have hv : D-1-(n-1)*t ≤ D-1 := by nlinarith
  have hs := mul_le_mul he hv h2.le (mul_nonneg hp.le (by linarith))
  linarith only [hs]
 have h0 : f 0 = 0 := by simp [f,b0]
 change w*c/(2*D*(D-1)) ≤ f z
 rw [← div_mul_eq_mul_div]
 linarith only [h0,lin,inc]
lemma tx {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  avg (D-1) m - avg D (m+1) ≤
   weight (D+2-(m+1)) * Z D (m+1) / (2*D*(D-1)) := by
 let q := D+2-((m:ℝ)+1)
 have hq : 2 ≤ q := by unfold q; linarith
 have hq0 : 0 < q := by linarith
 have hp : 0 < D := by linarith
 have hp' : 0 < D-1 := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hg := nn (by positivity : 0 ≤ 1/q) ((div_lt_one hq0).mpr (by linarith))
 refine (sR hm hd).trans ((mul_le_mul_of_nonneg_left
  (tI hm hd) (by positivity : 0 ≤ 2/D)).trans ?_)
 rw [Z, add_sub_cancel_right]
 change 2/D*(G (1/q)*((m:ℝ)-1)/(3*(D-1)^2)) ≤ weight q*(m/(D*q))/(2*D*(D-1))
 have hs : D*((m:ℝ)-1) ≤ m*(D-1) := by linarith
 have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*q*G (1/q) by positivity)
 have h2 := mul_le_mul_of_nonneg_right (uN hq)
  (show 0 ≤ (m:ℝ)*(D-1) by positivity)
 field_simp
 linarith only [h1,h2]
lemma shift {D z : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D)
  (hu : z < 1) (hz : Z D (m+1) ≤ z) :
  bz D (m+1) z ≤ bz (D-1) m z := by
 have ha := (tx hm hd).trans (su (by linarith) hd hu hz)
 rw [add_sub_cancel_right] at ha
 rw [bz,bz,Nat.cast_succ]
 linarith only [ha]
end ab.Open
namespace ab.Open
lemma uD {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
  bz D n (Z B s) ≤ step B s := by
 have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
 have hb' : (s:ℝ) ≤ B := by exact_mod_cast hb
 have hz := nI hs' hb'
 have hu := (eG hs' hb').trans_lt (by norm_num : (1:ℝ)/2 < 1)
 induction n, hn using Nat.le_induction generalizing D with
 | base => exact td hs hd hb
 | succ n h ih =>
  have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast hs.trans h
  have hd' : (n:ℝ)+1 ≤ D := by exact_mod_cast hd
  rcases le_total (Z B s) (Z D (n+1)) with he|he
  ·exact (down hn0 hd' hz he).trans (ih (by omega))
  ·have hh := shift hn0 hd' hu he
   rw [show (D:ℝ)-1 = ((D-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one]] at hh
   exact hh.trans (ih (by omega))
lemma vertex {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
  G (n*Z B s/D)/n ≤ iY D n/n + step B s := by
 have h := uD hs hn hd hb
 rw [bz,nj,b0] at h
 linarith only [h]
lemma nq {n D : ℕ} (hn : 1 ≤ n) :
  G (n*Z D n/D)/n = iY D n/n + step D n := by
 have h := diag D hn
 rw [bz,nj,b0] at h
 linarith only [h]
end ab.Open
namespace ab.aj
open Real Finset
lemma uV (d j : ℕ) : (g d j:ℝ) = Open.arg ((d:ℝ)-1) j := by
 rw [g,Open.cn]
 push_cast
 rw [show (d:ℝ)-1+2-j = d+1-j by ring]
lemma tR (d : ℕ) :
  (prod d:ℝ) = ∏ j ∈ range d, (1 - Open.arg ((d:ℝ)-1) j) := by
 have aux (n : ℕ) :
   ((((List.range n).map fun j => 1-g d j).prod:ℚ):ℝ) =
     ∏ j ∈ range n, (1 - Open.arg ((d:ℝ)-1) j) := by
  induction n with
  | zero => simp
  | succ n ih =>
   rw [List.range_succ,List.map_append,List.prod_append,Finset.prod_range_succ]
   simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Rat.cast_mul,Rat.cast_sub,Rat.cast_one,ih,uV]
 exact aux d
lemma sx {D j : ℕ} (hj : j ≤ D) : Open.arg D j < 1 := by
 rcases j with _|j
 ·simp [Open.arg]
 ·apply Open.dw _ (by exact_mod_cast hj)
  exact_mod_cast (by omega : 1 ≤ j+1)
lemma d9 (D : ℕ) : aY (D+1) = Open.tot D D := by
 rw [aY,tR,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
  Real.log_prod (by
   intro j hj
   exact (sub_pos.mpr (sx (Nat.le_of_lt_succ (mem_range.mp hj)))).ne'),
  sum_range_succ',Open.tot]
 simp only [Nat.cast_zero,Open.arg,Nat.cast_add,Nat.cast_one,zero_mul,zero_div,sub_zero,
  log_one,add_zero,Open.row,Open.G]
 rw [← Finset.sum_neg_distrib]
 simp_rw [div_eq_mul_inv]
 rw [sum_mul]
lemma uS {D : ℕ} : Open.iY D D = aY (D+1)/(D+1:ℝ) := by
 rw [Open.iY,d9]
lemma pr (D : ℕ) :
  ao (D+1) - Open.iY D D = beta (D+1) := by
 rw [uS,beta,Nat.cast_add,Nat.cast_one]
end ab.aj
namespace ab.aL
open Real Finset Harmonic
def residual (u : ℝ) := log (1+u)-u+u^2/2
def fB (D : ℕ) := ∑ j ∈ range D, residual (Xs D j)
def ft (D : ℕ) := fB D / (2*(1/(D:ℝ))^2)
def J (D : ℕ) := (7/2 + Q D) / 4
lemma sN {D j : ℕ} (hj : j ∈ range D) :
  Open.row D ((↑(D-1-j:ℕ):ℝ)+1) =
   (log ((j:ℝ)+1+1)-log ((j:ℝ)+1)- log (1+Xs D j))/2 := by
 have hv := mem_range.mp hj
 have h0 : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hn := (fG hj).1
 have hp : 0 < (j:ℝ)+1 := by positivity
 have he : 1-Open.arg D ((↑(D-1-j:ℕ):ℝ)+1) =
   (((j:ℝ)+1)/(j+1+1:ℝ))*(1+Xs D j) := by
  rw [Open.cn, Nat.cast_sub (by omega : j ≤ D-1),
   Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one,
   show (D:ℝ)+2-(D-1-j+1) = (j:ℝ)+1+1 by ring]
  unfold Xs X
  field_simp
  ring
 rw [Open.row,Open.G,he,log_mul (by positivity) (by positivity),log_div hp.ne' (by positivity)]
 ring
lemma p3 (D : ℕ) :
  (∑ j ∈ range D, (log ((j:ℝ)+1+1)-log ((j:ℝ)+1))) = log ((D:ℝ)+1) := by
 induction D with
 | zero => simp
 | succ D ih =>
  rw [sum_range_succ,ih,Nat.cast_succ]
  ring
lemma factorization (D : ℕ) :
  aj.aY (D+1) =
   (log ((D:ℝ)+1) - SX D + SQ D/2 - fB D) / 2 := by
 rw [aj.d9,Open.tot,
  ← sum_range_reflect (fun j : ℕ => Open.row D (j+1)) D]
 have he : (∑ j ∈ range D, Open.row D ((↑(D-1-j:ℕ):ℝ)+1)) =
   ∑ j ∈ range D, (log ((j:ℝ)+1+1)-log ((j:ℝ)+1)-Xs D j+Xs D j^2*(1/2)
    -residual (Xs D j))*(1/2) := by
  apply sum_congr rfl
  intro j hj
  rw [sN hj,residual]
  ring
 rw [he,← sum_mul,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,p3,← sum_mul]
 unfold SX SQ fB
 ring
lemma mE {D : ℕ} (hp : 0 < (D:ℝ)) :
  let y : ℝ := 1/(D:ℝ)
  aj.aY (D+1) = log ((D:ℝ)+1)/2-3/4+(H D/2+1/3)*y+
   (J D-H D-ft D)*y^2+(1/24-H D/2)*y^3 := by
 dsimp only
 have h : fB D = ft D*(2*(1/(D:ℝ))^2) := by
  rw [ft,div_mul_cancel₀ _ (by positivity)]
 rw [factorization,wq hp,xL hp,h,J]
 ring
end ab.aL
namespace ab.aL
open Real Finset Harmonic
lemma ny {x a : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2/15) (ha : 0 ≤ a) :
  (3/10)*(3*a^2*x-2*a^3) ≤ residual x := by
 have hc : 0 ≤ (x-a)^2*(x+2*a) := by positivity
 have hv := mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr hu)
 rw [residual]
 linarith only [hc,hv,dD.sm hx]
lemma lx {x y t : ℝ} (hx : 0 ≤ x) (hu : x ≤ y*(2-t))
  (hy : 0 ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
  residual x ≤ y^3/3*(8-7*t) := by
 have hc : (2-t)^3 ≤ 8-7*t := by
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
   (by linarith : 0 ≤ 5-t)]
 have ht3 := pow_le_pow_left₀ hx hu 3
 rw [mul_pow] at ht3
 rw [residual]
 linarith only [dD.wA hx,ht3,mul_le_mul_of_nonneg_left hc (pow_nonneg hy 3)]
lemma xf {D : ℕ} (h : 17 ≤ D) : 5/4 ≤ SX D := by
 have hd : 17 ≤ (D:ℝ) := by exact_mod_cast h
 have hp : 0 < (D:ℝ) := by linarith
 have ht := (cd h).2.1
 rw [di] at ht
 have hx := (dD.dT (by linarith : 18 ≤ (D:ℝ)+1)).2
 have hf : 0 < 1/(2*((D:ℝ)+1)) := by positivity
 rw [wq hp]
 field_simp
 linarith
lemma jd {D : ℕ} (h : 17 ≤ D) : 7/24 < ft D := by
 let y := 1/(D:ℝ)
 let a := 5/4*y
 have hd : 17 ≤ (D:ℝ) := by exact_mod_cast h
 have hp : 0 < (D:ℝ) := by linarith
 have hy : 0 < y := by unfold y; positivity
 have ha : 0 < a := by unfold a; positivity
 have hv : y ≤ 1/15 := one_div_le_one_div_of_le (by norm_num) (by linarith)
 have hh : (3/10)*(3*a^2*SX D-2*a^3*D) ≤ fB D := by
  calc
   _ = ∑ j ∈ range D, (3/10)*(3*a^2*Xs D j-2*a^3) := by
    rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,SX]
    ring
   _ ≤ _ := by
    apply sum_le_sum
    intro j hj
    have hu := fG hj
    apply ny hu.1 _ ha.le
    have hl : 0 ≤ ((j:ℝ)+1)*y := by positivity
    apply hu.2.trans
    change y*(2-((j:ℝ)+1)*y) ≤ _
    linarith only [hv,mul_nonneg hy.le hl]
 have hm := mul_le_mul_of_nonneg_left (xf h) (show 0 ≤ 3*a^2 by positivity)
 have he : a^3*(D:ℝ) = (5/4)^3*y^2 := by
  unfold a y
  field_simp
 rw [mul_assoc 2 (a^3),he] at hh
 change 7/24 < fB D/(2*y^2)
 rw [lt_div_iff₀ (by positivity)]
 unfold a at hh hm
 linarith only [hh,hm,pow_pos hy 2]
lemma oY {D : ℕ} (h : 17 ≤ D) : ft D ≤ 3/4 := by
 let y := 1/(D:ℝ)
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hy : 0 < y := by unfold y; positivity
 have hh : fB D ≤ ∑ j ∈ range D, y^3/3*(8-7*((j:ℝ)+1)*y) := by
  apply sum_le_sum
  intro j hj
  rw [mul_assoc 7]
  obtain ⟨hl,hu⟩ := fG hj
  refine lx hl hu hy.le (by positivity) ?_
  rw [← div_eq_mul_one_div]
  exact (div_le_one hp).mpr (by exact_mod_cast mem_range.mp hj)
 rw [← mul_sum, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_add_distrib,gu,
   sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hh
 change fB D/(2*y^2) ≤ 3/4
 rw [div_le_iff₀ (by positivity)]
 apply hh.trans
 unfold y
 field_simp
 nlinarith
end ab.aL
namespace ab.aL
open Real aj
def base (d : ℕ) : ℝ :=
 d*(-(d:ℝ)*log (h d:ℝ)+(d+1:ℝ)*rx d - log d/2+3/4)
def dN (x : ℝ) :=
 (log x + Wallis.C - 1/2)/x + 1/(8*x^2) - Wallis.C - log x/2
lemma dm {d : ℕ} (h : 12 < d) : rx d = dN ((d:ℝ)+1) := by
 simp only [rx,if_neg (not_le.mpr h),dN,Wallis.C]
lemma og {d : ℕ} (he : Even d) :
  Wallis.err d = log (h d:ℝ) + Wallis.C + log d/2 + 1/(4*(d:ℝ)) := by
 obtain ⟨m,hm⟩ := he
 rw [Wallis.err,Wallis.se,show d=2*m by omega,Angle.uO]
 rfl
lemma nr {d : ℕ} (hd : 12 < d) (he : Even d) :
  base d =
  d*(1/2-((d:ℝ)-1)*log (1+1/(d:ℝ))/2 + 1/(8*(d+1:ℝ))) - (d:ℝ)^2*Wallis.err d := by
 have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
 have hl : log (1+1/(d:ℝ)) = log ((d:ℝ)+1)-log d := by
  rw [show 1+1/(d:ℝ) = (d+1:ℝ)/d by field_simp,log_div (by positivity) hp.ne']
 rw [base,dm hd,dN,og he,hl]
 field_simp
 ring
lemma vb {d : ℝ} (h : 18 ≤ d) :
  7/8 - 7/(12*d) <
  d*(1/2-(d-1)*(1/d-(1/d)^2/2+(1/d)^3/3)/2+1/(8*(d+1))) -
   d^2*(1/(24*d^3)) := by
 have hp : 0 < d := by linarith
 field_simp
 rw [← sub_pos]
 ring_nf
 positivity
lemma tw {d : ℝ} (h : 18 ≤ d) :
  d*(1/2-(d-1)*(1/d-(1/d)^2/2+(1/d)^3/3-(1/d)^4/4)/2+1/(8*(d+1))) <
   7/8-1/(2*d) := by
 have hp : 0 < d := by linarith
 field_simp
 rw [← sub_pos]
 obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp h
 ring_nf
 positivity
lemma ow {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  7/8-7/(12*(d:ℝ)) < base d ∧ base d < 7/8-1/(2*(d:ℝ)) := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have hq : 0 < (d:ℝ)-1 := by linarith
 obtain ⟨hl,hu⟩ := Wallis.ur (by omega : 1 ≤ d)
 have hv := mul_nonneg hp.le hq.le
 have hx := mul_le_mul_of_nonneg_left (dD.wA (by positivity : 0 ≤ 1/(d:ℝ))) hv
 have hy := mul_le_mul_of_nonneg_left (dD.sm (by positivity : 0 ≤ 1/(d:ℝ))) hv
 rw [nr (by omega : 12 < d) he]
 constructor
 ·linarith only [vb h,hx,mul_le_mul_of_nonneg_left hu (sq_nonneg (d:ℝ))]
 ·linarith only [tw h,hy,mul_nonneg (sq_nonneg (d:ℝ)) hl]
end ab.aL
namespace ab.aL
open Real Harmonic aj
def V (d : ℕ) : ℝ := log d/2 - d*alpha d
lemma qP {d : ℕ} (hp : 0 < (d:ℝ)) :
  d*alpha d = d*(aY d + d*log (h d:ℝ) - (d+1:ℝ)*rx d) := by
 rw [alpha, beta, ao]
 field_simp
 ring
lemma eP (d : ℕ) : (d:ℝ)*beta d = -rx d-alpha d := by
 unfold alpha
 ring
lemma vL {d : ℕ} (hp : 0 < (d:ℝ)) :
  V d = base d + log d/2 - d*(aY d-log d/2+3/4) := by
 rw [V,qP hp,base]
 ring
lemma lW {D : ℕ} (hp : 0 < (D:ℝ)) :
  let y := 1/(D:ℝ)
  V (D+1) = (base (D+1)+1/(4*((D:ℝ)+1))) - di D/2 - 1/3 +
   y*(H D/2+ft D-J D-1/3) +
   y^2*(3*H D/2+ft D-J D-1/24)+y^3*(H D/2-1/24) := by
 dsimp only
 rw [vL (by positivity),mE hp,di,Nat.cast_add,Nat.cast_one]
 field_simp
 ring
lemma vg {D : ℕ} (hd : 17 ≤ D) :
  5/4 < J D ∧ J D < 13/10 := by
 have hh := uJ (by omega : 7 ≤ D)
 unfold J
 constructor <;> linarith
lemma gh {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
  7/8-(1/(D:ℝ))/3 < base (D+1)+1/(4*((D:ℝ)+1)) ∧
  base (D+1)+1/(4*((D:ℝ)+1)) < 7/8-23/100*(1/(D:ℝ)) := by
 obtain ⟨hl,hu⟩ := ow (by omega : 18 ≤ D+1) he
 have hx : 17 ≤ (D:ℝ) := by exact_mod_cast hd
 have hp : 0 < (D:ℝ) := by linarith
 push_cast at hl hu
 constructor
 ·refine lt_of_le_of_lt ?_ (add_lt_add_left hl (1/(4*((D:ℝ)+1))))
  field_simp
  linarith
 ·refine lt_of_lt_of_le (add_lt_add_left hu (1/(4*((D:ℝ)+1)))) ?_
  field_simp
  linarith
lemma sb {D : ℕ} (hd : 17 ≤ D) : H D < log ((D:ℝ)+1)+578/1000 := by
 have h := (cd hd).2.1
 have hp : 0 < 1/(2*((D:ℝ)+1)) := by positivity
 rw [di] at h
 linarith
lemma vX {D : ℕ} (hd : 17 ≤ D) :
  aj.aY (D+1) ≤ log ((D:ℝ)+1)/2-3/4+
   (log ((D:ℝ)+1)/2+623/1000)/(D:ℝ) := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hh := (cd hd).2.2
 have hj := (vg hd).2
 have hk := jd hd
 rw [mE hp]
 have h1 : J D-H D-ft D ≤ 0 := by linarith
 have h2 : 1/24-H D/2 ≤ 0 := by linarith
 have h3 : H D/2+1/3 ≤ log ((D:ℝ)+1)/2+623/1000 := by linarith [sb hd]
 rw [div_eq_mul_one_div (log ((D:ℝ)+1)/2+623/1000)]
 linarith only [mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg (1/(D:ℝ))),
  mul_nonpos_of_nonpos_of_nonneg h2 (by positivity : 0 ≤ (1/(D:ℝ))^3),
  mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1/(D:ℝ))]
end ab.aL
namespace ab.aL
open Real Harmonic
lemma xv {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
  1/4 < V (D+1) := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 obtain ⟨_,ht,hh⟩ := cd hd
 have hj := (vg hd).2
 have hk := jd hd
 let y := 1/(D:ℝ)
 have hy : 0 < y := by unfold y; positivity
 have h1 : y*(1/3) ≤ y*(H D/2+ft D-J D-1/3) :=
  mul_le_mul_of_nonneg_left (by linarith) hy.le
 have h2 : 0 ≤ y^2*(3*H D/2+ft D-J D-1/24) :=
  mul_nonneg (sq_nonneg _) (by linarith)
 have h3 : 0 ≤ y^3*(H D/2-1/24) := mul_nonneg (by positivity) (by linarith)
 unfold y at h1 h2 h3
 rw [lW hp]
 linarith only [h1,h2,h3,ht,(gh hd he).1]
lemma wR {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
  let x := log ((D:ℝ)+1)
  let y := 1/(D:ℝ)
  V (D+1) < 26/100+(x/2-3/4)*y+2*(x+6/10)*y^2 := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hd' : 17 ≤ (D:ℝ) := by exact_mod_cast hd
 obtain ⟨ht,_,hh⟩ := cd hd
 have hj := (vg hd).1
 have hk := oY hd
 have hx := sb hd
 let x := log ((D:ℝ)+1)
 let y := 1/(D:ℝ)
 have hy : 0 < y := by unfold y; positivity
 have hy1 : y ≤ 1 := (div_le_one hp).mpr (by linarith)
 have h1 : y*(H D/2+ft D-J D-1/3) ≤ y*(x/2-3/4+23/100) := by
  apply mul_le_mul_of_nonneg_left _ hy.le
  unfold x
  linarith
 have h2 : y^2*(3*H D/2+ft D-J D-1/24) ≤ y^2*(3*H D/2) :=
  mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
 have h3 : y^3*(H D/2-1/24) ≤ y^2*(H D/2) := by
  rw [pow_succ y 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_of_le_one_left (by linarith) hy1).trans (by linarith)
 have h4 := mul_le_mul_of_nonneg_left hx.le (sq_nonneg y)
 unfold x at h1
 unfold y at h1 h2 h3 h4
 dsimp only
 rw [lW hp]
 linarith only [h1,h2,h3,h4,ht,(gh hd he).2,sq_nonneg (1/(D:ℝ))]
lemma ui {D : ℝ} (hd : 17 ≤ D) :
  let x := log (D+1)
  let y := 1/D
  26/100+(x/2-3/4)*y+2*(x+6/10)*y^2 < 1/3 := by
 have hp : 0 < D := by linarith
 have hx := (dD.dT (by linarith : 18 ≤ D+1)).2
 dsimp only
 let u := 3+(D+1-18)/18
 refine lt_of_le_of_lt (b:=26/100+(u/2-3/4)*(1/D)+2*(u+6/10)*(1/D)^2) ?_ ?_
 ·gcongr
 ·unfold u
  field_simp
  rw [← sub_pos]
  obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
  ring_nf
  positivity
lemma hU {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  1/4 < V d ∧ V d < 1/3 := by
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 have h : 17 ≤ D := by omega
 exact ⟨xv h he,(wR h he).trans (ui (by exact_mod_cast h : 17 ≤ (D:ℝ)))⟩
end ab.aL
namespace ab.aL
open Real aj Wallis
lemma k0 {d : ℝ} (hp : 0 < d) :
  1/d-1/(2*d^2) ≤ log (d+1) - log d ∧ log (d+1)-log d ≤ 1/d := by
 have h := dD.tE (by positivity : 0 ≤ 1/d)
 rw [show 1+1/d = (d+1)/d by field_simp,log_div (by positivity) hp.ne'] at h
 have hh := dD.tangent (by positivity : 0 < d+1) hp
 rw [show d+1-d = 1 by ring] at hh
 refine ⟨?_,hh⟩
 refine le_trans (le_of_eq ?_) h
 ring
lemma correction {d : ℝ} (hd : 18 ≤ d) :
  (log (d+1)+C-1/2)/(d+1) ≤ (log d+C-1/2)/d := by
 have hp : 0 < d := by linarith
 have ht := (le_div_iff₀ hp).mp (k0 hp).2
 rw [div_le_div_iff₀ (by positivity) hp]
 linarith only [ht,dD.cq.1,(dD.dT hd).1]
lemma jD {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  log d/2+C-(3*log d-2)/(2*d) < (d:ℝ)*beta d := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have ha := (hU hd he).1
 rw [V] at ha
 have hu : alpha d < (log d/2-1/4)/d := by rw [lt_div_iff₀ hp]; linarith
 have hf : 1/(8*((d:ℝ)+1)^2) ≤ 1/(8*(d:ℝ)^2) := by gcongr; linarith
 have hv : 0 < (1/4-C)-3/(8*(d:ℝ)) := by
  have hx : 3/(8*(d:ℝ)) ≤ 3/(8*18) := by gcongr
  linarith [dD.cq.2]
 have hr : log d/2+C-(3*log d-2)/(2*d) <
   log d/2+C+(1/d-1/(2*(d:ℝ)^2))/2 -
   (log d+C-1/2)/d-1/(8*(d:ℝ)^2) - (log d/2-1/4)/d := by
  have hh := div_pos hv hp
  field_simp at hh ⊢
  linarith only [hh]
 rw [eP,dm (by omega : 12 < d),dN]
 linarith only [hr,hu,hf,correction h,(k0 hp).1]
lemma r2 {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  (d:ℝ)*beta d < log d/2+C := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have ha := (hU hd he).2
 rw [V] at ha
 have hu : (1/(d:ℝ))/2 < alpha d := by
  rw [div_right_comm,div_lt_iff₀ hp]
  linarith [(dD.dT h).1]
 have ht : 0 ≤ log ((d:ℝ)+1)+C-1/2 := by
  linarith [dD.cq.1,(dD.dT (by linarith : 18 ≤ (d:ℝ)+1)).1]
 have hf : 0 ≤ (log ((d:ℝ)+1)+C-1/2)/(d+1) := div_nonneg ht (by positivity)
 rw [eP,dm (by omega : 12 < d),dN]
 linarith only [hu,hf,(k0 hp).2,(by positivity : 0 ≤ 1/(8*((d:ℝ)+1)^2))]
lemma gD {d : ℕ} (hd : 16 ≤ d) (he : Even d) : aj.aL d := by
 by_cases h : 18 ≤ d
 ·exact ⟨(hU h he).1,(hU h he).2,jD h he,r2 h he⟩
 ·obtain ⟨m,hm⟩ := he
  exact (boundary (by omega : d = 16 ∨ d = 18)).1
end ab.aL
namespace ab.aL
open Real aj Wallis
lemma oh {d : ℝ} (hp : 1 < d) :
  log (d+1) - log (d-1) ≤ 2*d/((d-1)*(d+1)) := by
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 have ht := hH.iQ (show 1 ≤ (d+1)/(d-1) by
  rw [le_div_iff₀ hn]; linarith)
 rw [log_div hm.ne' hn.ne'] at ht
 refine ht.trans_eq ?_
 field_simp
 ring
lemma jc {d : ℝ} (hp : 1 < d) :
  dN (d-1)-dN (d+1) =
   (d-1)/(2*(d+1))*(log (d+1)-log (d-1)) +
   2*(log (d-1)+C-1/2)/((d-1)*(d+1)) + d/(2*((d-1)*(d+1))^2) := by
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 unfold dN
 field_simp
 ring
lemma pu {d : ℝ} (hd : 20 ≤ d) :
  d*(dN (d-1)-dN (d+1)) < 6/5 := by
 have hp : 0 < d := by linarith
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 have hu : log (d-1) ≤ log d-1/d := by
  have hh := dD.tangent hn hp
  rw [show d-1-d = -1 by ring, neg_div] at hh
  linarith
 rw [jc (by linarith : 1 < d)]
 calc
  _ ≤ d*((d-1)/(2*(d+1)) * (2*d/((d-1)*(d+1))) +
    2*(log d-1/d+C-1/2)/((d-1)*(d+1)) + d/(2*((d-1)*(d+1))^2)) := by
   gcongr
   exact oh (by linarith)
  _ = 1+2*d*(log d+C-3/2)/((d-1)*(d+1)) + 1/(d+1)^2 +
    d^2/(2*((d-1)*(d+1))^2) := by field_simp; ring
  _ ≤ 1+2*d*((3+(d-20)/20)+226/1000-3/2)/((d-1)*(d+1)) + 1/(d+1)^2 +
    d^2/(2*((d-1)*(d+1))^2) := by
   gcongr
   ·exact (dD.e3 hd).2
   ·exact dD.cq.2.le
  _ < 6/5 := by
   field_simp
   rw [← sub_pos]
   obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
   ring_nf
   positivity
lemma qd {d : ℝ} (hd : 1 < d) :
  -(1/((d-1)*(d+1))) ≤ log (d-1)+log (d+1)-2*log d := by
 have hp : 0 < d := by linarith
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 have h := dD.support (mul_pos hn hm) (pow_pos hp 2)
 rw [log_mul hn.ne' hm.ne',log_pow,Nat.cast_ofNat] at h
 rwa [show (d-1)*(d+1)-d^2 = -1 by ring, neg_div] at h
end ab.aL
namespace ab.aL
open Real aj Wallis
lemma oo {d : ℝ} (hd : 20 ≤ d) :
  log d-153/100 < d^2/2*(dN (d-1)-dN (d+1)+log (d-1)-log d) := by
 have h1 : 1 < d := by linarith
 have hp : 0 < d := by linarith
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 let R := (d-1)*(d+1)
 have hR : 0 < R := mul_pos hn hm
 have hl : log d-1/(d-1) ≤ log (d-1) := by
  have h := dD.tangent hp hn
  rw [show d-(d-1)=1 by ring] at h
  linarith
 have hlt : 0 < log d-153/100 := by linarith [(dD.dT (by linarith : 18 ≤ d)).1]
 have hdiff : 0 ≤ (d/4-2)/R := div_nonneg (by linarith) hR.le
 calc
  _ ≤ d^2/R*(log d-153/100) := le_mul_of_one_le_left hlt.le (by
   rw [le_div_iff₀ hR]; dsimp [R]; nlinarith)
  _ < d^2/R*(log d+C-7/4+(d/4-2)/R) := by
   apply mul_lt_mul_of_pos_left _ (by positivity)
   linarith [dD.cq.1]
  _ = d^2/2*(-(1/R)/2-(2*d/R)/(d+1) +
    2*(log d-1/(d-1)+C-1/2)/R+d/(2*R^2)) := by
   unfold R
   field_simp
   ring
  _ ≤ d^2/2*((log (d-1)+log (d+1)-2*log d)/2-(log (d+1)-log (d-1))/(d+1) +
    2*(log (d-1)+C-1/2)/R+d/(2*R^2)) := by
   have hu : log (d+1) - log (d-1) ≤ 2*d/R := oh h1
   have hh : -(1/R) ≤ log (d-1)+log (d+1)-2*log d := qd h1
   gcongr
  _ = _ := by
   rw [jc h1]
   unfold R
   field_simp
   ring
lemma mh {d : ℕ} (he : Even d) : (h d:ℝ) = Angle.H d := by
 obtain ⟨k,hk⟩ := he
 rw [show d=2*k by omega,Angle.uO]
 rfl
lemma j0 {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  log d-153/100 < (d:ℝ)^2/2*(ao (d-2)-ao d) := by
 obtain ⟨a,rfl⟩ : ∃ a : ℕ, d = a+2 := ⟨d-2,by omega⟩
 have ha := (d1 (by omega : 4 ≤ a+2) he).2
 rw [ao,ao,dm (by omega : 12 < a+2-2),dm (by omega : 12 < a+2),
  mh ha,mh he,Nat.add_sub_cancel,Angle.kb,
  log_mul (by positivity) (Angle.dP _).ne',log_div (by positivity) (by positivity)]
 have hh := oo (show (20:ℝ) ≤ (↑(a+2:ℕ) : ℝ) by exact_mod_cast hd)
 push_cast at hh ⊢
 rw [show (a:ℝ)+2-1=a+1 by ring] at hh
 linarith only [hh]
end ab.aL
namespace ab.aL
open Real aj Finset
lemma T_nonneg {d : ℕ} (hp : 1 ≤ d) : 0 ≤ aY d := by
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 rw [d9]
 exact Open.kS le_rfl
lemma jr (D : ℕ) : Open.tot D D ≤ Open.tot (D+1:ℝ) (D+1) := by
 rw [Open.tot,Open.tot,sum_range_succ',Nat.cast_zero,zero_add,Open.r3,add_zero]
 apply sum_le_sum
 intro j hj
 have hl : (j:ℝ)+1 ≤ D := by exact_mod_cast mem_range.mp hj
 have hd : (j:ℝ)+1+1 ≤ D+1 := by linarith
 have h := (Open.hF (by simp : 1 ≤ (j:ℝ)+1) hl (le_refl ((D:ℝ)+1))).1
 rw [add_sub_cancel_right] at h
 push_cast
 exact Open.inc h (Open.dw (by linarith) hd)
lemma w7 {d a : ℕ} (ha : 1 ≤ a) (h : a ≤ d) : aY a ≤ aY d := by
 induction d,h using Nat.le_induction with
 | base => exact le_rfl
 | succ d hd ih =>
  refine ih.trans ?_
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [d9,d9,Nat.cast_succ]
  exact jr D
lemma vw {d : ℕ} (hd : 18 ≤ d) :
  aY d ≤ log d/2-3/4 + (log d/2+623/1000)/((d:ℝ)-1) := by
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 rw [Nat.cast_succ,add_sub_cancel_right]
 exact vX (by omega)
lemma nk {d : ℕ} (hd : 18 ≤ d) :
  aY d / ((d:ℝ)-1) < 1/20 ∧ aY d < log d/2 := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have hh : log (18:ℝ) < 29/10 := by
  have ht := _root_.ab.Bound.kC
   (by decide +kernel : (Box.automatic 18).hi < 29/10)
  push_cast at ht
  exact ht
 have hx := dD.tangent (by linarith : 0 < (d:ℝ)) (by norm_num : (0:ℝ) < 18)
 have hu : (log d/2+623/1000)/((d:ℝ)-1) ≤ 1/8 := by
  rw [div_le_iff₀ hp]
  linarith
 rw [div_lt_iff₀ hp]
 constructor <;> linarith only [h,hx,hh,hu,vw hd]
lemma tv {d : ℕ} (hd : 2 ≤ d) :
  let u := 2*((d:ℝ)-1)/d
  d*a3 d = log u/u - aY d/((d:ℝ)-1) := by
 have h : 2 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have hp' : 0 < (d:ℝ) := by linarith
 dsimp only [a3]
 field_simp
lemma uv {u : ℝ} (hl : 17/9 ≤ u) (hu : u ≤ 2) :
  1/3 < log u/u ∧ log u/u < 35/100 := by
 have hp : 0 < u := by linarith
 have hlo := dD.support hp (by norm_num : (0:ℝ) < 2)
 have hhi := dD.tangent hp (by norm_num : (0:ℝ) < 2)
 rw [div_le_iff₀ hp] at hlo
 rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
 constructor
 ·have hs : (69:ℝ)/100 < log 2 := by linarith [log_two_gt_d9]
  nlinarith only [hlo,mul_lt_mul_of_pos_right hs hp,hl,
   mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
 ·linarith only [hhi,hu,log_two_lt_d9]
lemma fW {d : ℕ} (hd : 18 ≤ d) :
  17/60 < d*a3 d ∧ d*a3 d < 35/100 := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 let u := 2*((d:ℝ)-1)/d
 have hl : 17/9 ≤ u := (le_div_iff₀ hp).mpr (by linarith)
 have hu : u ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
 have ht : 0 ≤ aY d / ((d:ℝ)-1) :=
  div_nonneg (T_nonneg (by omega)) (by linarith)
 rw [tv (by omega : 2 ≤ d)]
 change 17/60 < log u/u - _ ∧ log u/u - _ < 35/100
 constructor <;> linarith only [ht,(nk hd).1,(uv hl hu).1,(uv hl hu).2]
end ab.aL
namespace ab.aL
open Real aj
def eQ (x : ℝ) := log (2*(x-1)/x)/2
lemma wb {a : ℝ} (ha : 18 ≤ a) :
  (a-1)*(eQ (a+2)-eQ a) ≤ 1/(a+2) := by
 have h0 : 0 < a := by linarith
 have h1 : 0 < a-1 := by linarith
 have h2 : 0 < a+2-1 := by linarith
 have ht := dD.tangent (by positivity : 0 < 2*(a+2-1)/(a+2))
  (by positivity : 0 < 2*(a-1)/a)
 unfold eQ
 rw [← sub_div]
 refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht
  (by norm_num : (0:ℝ) ≤ 2)) h1.le).trans_eq ?_
 field_simp
 ring
lemma vY {a b v : ℝ} (ha : 18 ≤ a) (hb : b ≤ v)
  (hp : 0 ≤ b) (hu : b < log a/2) :
  (a-1)*(b/a - v/(a+2)) ≤ log a/(a+2) := by
 have h0 : 0 < a := by linarith
 have h1 : 0 < a-1 := by linarith
 refine le_trans (b:=(a-1)*(b/a-b/(a+2))) ?_ ?_
 ·gcongr
 ·field_simp
  linarith only [hp,mul_lt_mul_of_pos_right hu h0]
lemma r_pos {a : ℕ} (ha : 18 ≤ a) : 0 < a3 a := by
 have hp := (fW ha).1
 exact pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 17/60) hp) (by positivity)
lemma wW {a : ℕ} (ha : 18 ≤ a) : a3 (a+2) < a3 a := by
 have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hp : 0 < (a:ℝ)-1 := by linarith
 have ht := vY h (w7 (by omega : 1 ≤ a) (by omega : a ≤ a+2))
  (T_nonneg (by omega)) (nk ha).2
 have h1 : (1+log a)/((a:ℝ)+2) < 1/4 := by
  rw [div_lt_iff₀ (by linarith : 0 < (a:ℝ)+2)]
  linarith [(dD.dT h).2]
 rw [add_div] at h1
 have hr : 1/4 < ((a:ℝ)-1)*a3 a := by
  have hl := (fW ha).1
  have hx := mul_nonneg (sub_nonneg.mpr h) (r_pos ha).le
  linarith
 have h2 : ((a:ℝ)-1)*a3 a = eQ a-aY a/a := by
  rw [a3,eQ,mul_div_cancel₀ _ hp.ne']
 have h3 : ((a:ℝ)+1)*a3 (a+2) = eQ (a+2)-aY (a+2)/(a+2) := by
  rw [a3,Nat.cast_add,Nat.cast_ofNat,eQ,
   show (a:ℝ)+2-1 = a+1 by ring,mul_div_cancel₀ _ (by linarith : (a:ℝ)+1 ≠ 0)]
 have h4 : ((a:ℝ)-1)*(((a:ℝ)+1)*a3 (a+2)-((a:ℝ)-1)*a3 a) < 1/4 := by
  rw [h2,h3]
  linarith only [wb h,ht,h1]
 apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((a:ℝ)-1)*((a:ℝ)+1))
 linarith only [h4,hr]
end ab.aL
namespace ab.aL
open Real aj Wallis
lemma oq {x : ℝ} (hx : 18 ≤ x) : log x < 29/10+(x-18)/18 := by
 have ht := _root_.ab.Bound.kC
  (by decide +kernel : (Box.automatic 18).hi < 29/10)
 push_cast at ht
 linarith [dD.tangent (by linarith : 0 < x) (by norm_num : (0:ℝ) < 18)]
lemma qJ {a : ℕ} (ha : 18 ≤ a) (he : Even a) :
  log a/2+38/1000 < (a:ℝ)*beta a := by
 have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hp : 0 < (a:ℝ) := by linarith
 have hl : (3*log a-2)/(2*(a:ℝ)) < 187/1000 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith [oq h]
 linarith only [hl,jD ha he,dD.cq.1]
lemma uY {a : ℕ} (ha : 18 ≤ a) (he : Even a) : 0 < beta a := by
 have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hh : 0 < (a:ℝ)*beta a := by linarith [qJ ha he,(dD.dT h).1]
 exact pos_of_mul_pos_right hh (by positivity)
lemma si {d a : ℝ} (ha : 18 ≤ a) (hd : d = a+2) :
  2/d ≤ log d-log a ∧ log d-log a ≤ 2/a := by
 have hp : 0 < d := by linarith
 have hq : 0 < a := by linarith
 simpa only [show d-a=2 by linarith] using And.intro (dD.support hp hq) (dD.tangent hp hq)
lemma iC {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  -2*C-log (h d:ℝ) < ((d:ℝ)-1)*beta (d-2) := by
 have hx : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have ha : 18 ≤ d-2 := by omega
 have ha' : 18 ≤ (↑(d-2:ℕ):ℝ) := by exact_mod_cast ha
 have hh : (d:ℝ) = ↑(d-2:ℕ)+2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
 have he' := (d1 (by omega) he).2
 have hb : (d:ℝ)-1 = ↑(d-2:ℕ)+1 := by linarith
 have hw := (ur (by omega : 1 ≤ d)).1
 rw [og he] at hw
 have hu : 1/(4*(d:ℝ)) ≤ 1/(4*20) := by gcongr
 have hv : 2/(↑(d-2:ℕ):ℝ) ≤ 2/18 := by gcongr
 rw [hb]
 linarith only [hw,hu,hv,dD.cq.1,qJ ha he',uY ha he',(si ha' hh).2]
end ab.aL
namespace ab.aL
open Real aj
lemma wT {d a : ℝ} (hp : 0 < a) (hd : d = a+2)
  {v w b c L M : ℝ} (h : d*b = -L-v) (g : a*c = -M-w) :
  d^2*(c-b) = 2*(a*c)-d*(M-L) + (d*v-a*w) + 2*(2*(a*c)-a*w)/a := by
 subst d
 field_simp
 linear_combination -(a+2)*h+(a+2)*g
lemma wh {a d x y A V B L : ℝ} (ha : 18 ≤ a) (hd : d = a+2)
  (hy : 289/100 < y) (hi : y/2+38/1000 < B) (hl : L < 6/5)
  (hv : 1/4 < y/2-V) (hA : x/2-A < 1/3)
  (hdiff : 2/d ≤ x-y ∧ x-y ≤ 2/a) :
  x-121/100+5/(2*d) < 2*B - L + (A-V) + 2*(2*B-V)/a := by
 have h0 : 0 < a := by linarith
 have h1 : 0 < d := by linarith
 have h2 : 3/(2*d) ≤ 3/(2*a) := by gcongr; linarith
 have h3 : 2/a+3/(2*a) < 2*(2*B-V)/a := by
  field_simp
  linarith only [hy,hi,hv]
 rw [show 5/(2*d)= (2/d)/2+3/(2*d) by ring]
 linarith only [h2,h3,hi,hl,hv,hA,hdiff.1,hdiff.2]
lemma nB {d A : ℝ} (hd : 20 ≤ d) (hA : 1/4 < log d/2-A) :
  3/2*A < log d-121/100+5/(2*d) := by
 have hp : 0 < d := by linarith
 have h : 121/100 < (299/100+(d-20)/d)/4+3/8+5/(2*d) := by
  field_simp
  linarith
 linarith only [h,hA,(dD.e3 hd).1]
lemma l6 {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  3/2*(d*alpha d) < (d:ℝ)^2*vx d := by
 let a := d-2
 have ha : 18 ≤ a := by dsimp [a]; omega
 have he' : Even a := (d1 (by omega) he).2
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have h' : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hh : (d:ℝ) = (a:ℝ)+2 := by exact_mod_cast (by dsimp [a]; omega : d=a+2)
 have hL : d*(rx a-rx d) < 6/5 := by
  rw [dm (by omega : 12 < a),dm (by omega : 12 < d),
   show (a:ℝ)+1 = (d:ℝ)-1 by linarith]
  exact pu h
 have h1 := gD (by omega : 16 ≤ d) he
 have h2 := gD (by omega : 16 ≤ a) he'
 rw [vx,wT (by linarith : 0 < (a:ℝ)) hh (eP d) (eP a)]
 exact (nB h h1.AV).trans
  (wh h' hh (dD.dT h').1 (qJ ha he') hL h2.AV h1.VA (si h' hh))
end ab.aL
namespace ab.aL
open Real aj Wallis
lemma jJ {d : ℝ} (hd : 20 ≤ d) : (299:ℝ)/100 < log d := by
 exact dD.n7.1.trans_le (log_le_log (by norm_num) hd)
lemma iT {d A B : ℝ} (hd : 20 ≤ d)
  (ha : 1/4 < log d/2-A) (hb : log d/2+C-(3*log d-2)/(2*d) < B) :
  log d/2+1/20 < B ∧ 3/10 < B-A := by
 have hp : 0 < d := by linarith
 have ht : (3*log d-2)/(2*d) ≤ 7/40 := by
  rw [div_le_iff₀ (by positivity)]
  linarith [(dD.e3 hd).2]
 constructor <;> linarith only [ht,ha,hb,dD.cq.1]
lemma nC {d A B r : ℝ} (hd : 20 ≤ d)
  (ha : 1/4 < log d/2-A) (ha' : log d/2-A < 1/3)
  (hb : log d/2+C-(3*log d-2)/(2*d) < B) (hr : r < 35/100) :
  7/12 < B-A/2-r+9*A/(4*d) := by
 have hp : 0 < d := by linarith
 have ht : (3*log d-2)/(2*d)-9*A/(4*d) < 1/20 := by
  field_simp
  linarith only [ha',(dD.e3 hd).2,hd]
 linarith only [ht,hr,ha,hb,dD.cq.1,jJ hd]
lemma pz {d A B : ℝ} (hd : 20 ≤ d)
  (ha : 1/4 < log d/2-A) (ha' : log d/2-A < 1/3)
  (hb : log d/2+C-(3*log d-2)/(2*d) < B) :
  4/9 < B-A+3*A/d := by
 have hp : 0 < d := by linarith
 have ht : (3*log d-2)/(2*d) < 3*A/d := by
  field_simp
  linarith only [ha']
 linarith only [ht,hb,ha,dD.cq.1]
lemma extra {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  7/12 < (d:ℝ)*(beta (d-2)+1/2*vx d-a3 d-1/2*alpha d) ∧
  4/9 < (d:ℝ)*(beta (d-2)+vx d-alpha d) := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have hh := gD (by omega : 16 ≤ d) he
 have h0 := l6 hd he
 have h1 := nC h hh.AV hh.VA hh.lower (fW (by omega : 18 ≤ d)).2
 have h2 := pz h hh.AV hh.VA hh.lower
 have h3 : 3/2*alpha d < (d:ℝ)*vx d := by
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h0]
 rw [show 9*((d:ℝ)*alpha d)/(4*d) = 9*alpha d/4 by field_simp] at h1
 rw [show 3*((d:ℝ)*alpha d)/d = 3*alpha d by field_simp] at h2
 unfold vx at h3 ⊢
 constructor <;> linarith only [h1,h2,h3]
end ab.aL
namespace ab.Angle
open Real MeasureTheory
def rad (x t : ℝ) := √(sin t^2+x*cos t^2)
lemma px (x : ℝ) : Continuous (rad x) := by unfold rad; fun_prop
end ab.Angle
namespace ab.Angle
open Binomial Real Finset
def kernel (d n : ℕ) (z t : ℝ) :=
 (sin t)^(d-n)*(√((sin t)^2+z*(cos t)^2))^n
def bt (d n : ℕ) (z : ℝ) := mean (kernel d n z)
def bV (d n j : ℕ) (z t : ℝ) :=
 (w n j*z^j)*(sin t^(d-2*j)*cos t^(2*j))
lemma el (d n : ℕ) (z : ℝ) : Continuous (kernel d n z) := by
 unfold kernel
 fun_prop
lemma qK (d n j : ℕ) (z : ℝ) : Continuous (bV d n j z) := by
 unfold bV
 fun_prop
lemma ey {d n : ℕ} {z t : ℝ} (hd : n ≤ d) (ht : t ∈ Set.Ioo 0 π) :
  kernel d n z t = sin t^d * (√(1+z*(cos t)^2/(sin t)^2))^n := by
 have hs := sin_pos_of_mem_Ioo ht
 have he : sin t^2+z*cos t^2 = sin t^2*(1+z*cos t^2/sin t^2) := by field_simp
 unfold kernel
 rw [he,sqrt_mul (sq_nonneg _),sqrt_sq hs.le,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]
lemma vi {d n j : ℕ} {z t : ℝ} (hd : 2*j ≤ d) (ht : t ∈ Set.Ioo 0 π) :
  sin t^d*(w n j*(z*(cos t)^2/(sin t)^2)^j) = bV d n j z t := by
 have hs := sin_pos_of_mem_Ioo ht
 unfold bV
 rw [div_pow,mul_pow,← pow_mul,← pow_mul,
  show sin t^d = sin t^(d-2*j)*sin t^(2*j) by rw [← pow_add,Nat.sub_add_cancel hd]]
 field_simp
lemma nG {d n m : ℕ} (hn : 1 ≤ n) (hd : n < d) (ha : n ≤ 2*m)
  (hb : 2*m ≤ n+1) {z t : ℝ} (hz : 0 ≤ z) (ht : t ∈ Set.Ioo 0 π) :
  kernel d n z t ≤ ∑ j ∈ range (m+1), bV d n j z t := by
 have hs := sin_pos_of_mem_Ioo ht
 rw [ey hd.le ht]
 refine (mul_le_mul_of_nonneg_left
  (vd hn ha hb (by positivity : 0 ≤ z*cos t^2/sin t^2)) (by positivity :
    0 ≤ sin t^d)).trans_eq ?_
 rw [T,mul_sum]
 apply sum_congr rfl
 intro j hj
 have := mem_range.mp hj
 exact vi (by omega) ht
lemma qX {d n m : ℕ} (hn : 1 ≤ n) (hd : n < d) (ha : n ≤ 2*m)
  (hb : 2*m ≤ n+1) {z : ℝ} (hz : 0 ≤ z) :
  bt d n z ≤ H d * S m (n*z/((d:ℝ)-1)) := by
 let s := range (m+1)
 let f := fun j : ℕ => bV d n j z
 have hc : ∀ j, Continuous (f j) := fun j => qK _ _ _ _
 have hf : Continuous (fun t => ∑ j ∈ s, f j t) := continuous_finsetSum _ (fun j _ => hc j)
 refine (c5 (el _ _ _) hf (fun _ ht => nG hn hd ha hb hz ht)).trans ?_
 rw [gV s f hc,S,mul_sum]
 apply sum_le_sum
 intro j hj
 have hj' : j < m+1 := mem_range.mp hj
 have hm : 2*j ≤ n+1 := by omega
 change mean (fun t => (w n j*z^j)*(sin t^(d-2*j)*cos t^(2*j))) ≤ _
 rw [cP]
 change w n j*z^j*c8 (d-2*j) j ≤ _
 rw [show (n:ℝ)*z/((d:ℝ)-1) = ((n:ℝ)/(d-1:ℝ))*z by ring,mul_pow]
 linarith only [mul_le_mul_of_nonneg_right (rD hn hd hm) (pow_nonneg hz j)]
lemma fJ {d n : ℕ} (hd : n ≤ d) {z : ℝ} (hz : 0 ≤ z) :
  0 < bt d n z := by
 refine (dP d).trans_le (c5 (by fun_prop) (el _ _ _) ?_)
 intro t ht
 have hs := sin_pos_of_mem_Ioo ht
 rw [ey hd ht]
 apply le_mul_of_one_le_right (by positivity)
 apply one_le_pow₀
 rw [← Real.sqrt_one]
 exact Real.sqrt_le_sqrt (by simp; positivity)
end ab.Angle
namespace ab.Angle
open Binomial Real Finset
lemma lA (m : ℕ) {x : ℝ} (hx : 0 < x) (hu : x < 1) :
  √(1-x) * S m x < 1 := by
 have h : S m x < S (m+1) x := by
  conv_rhs => rw [S,sum_range_succ]
  rw [S]
  exact lt_add_of_pos_right _ (mul_pos (r4 _) (by positivity))
 exact (mul_lt_mul_of_pos_left h (sqrt_pos_of_pos (by linarith : 0 < 1-x))).trans_le
  (normalized _ hx.le hu)
lemma mD {d n : ℕ} (hn : 1 ≤ n) (hd : n < d) {z : ℝ} (hz : 0 ≤ z)
  (hu : z < 1) :
  log (bt d n z/H d) ≤ Open.G (n*z/((d:ℝ)-1)) ∧
  (0 < z → log (bt d n z/H d) < Open.G (n*z/((d:ℝ)-1))) := by
 let m := (n+1)/2
 let x := (n:ℝ)*z/((d:ℝ)-1)
 have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hd1 : (n:ℝ) ≤ (d:ℝ)-1 := by
  have h : (n:ℝ)+1 ≤ d := by exact_mod_cast hd
  linarith
 have hdp : 0 < (d:ℝ)-1 := by linarith
 have hx : 0 ≤ x := by unfold x; positivity
 have hx' : x < 1 := (Open.eh hn1 hd1 hz).trans_lt hu
 have hs : 0 < 1-x := by linarith
 have hS : 0 < √(1-x) := by positivity
 have hp := dP d
 have hat := fJ hd.le hz
 have hb : bt d n z/H d ≤ S m x := by
  rw [div_le_iff₀ hp,mul_comm]
  exact qX hn hd (by unfold m; omega) (by unfold m; omega) hz
 have hm := mul_le_mul_of_nonneg_left hb hS.le
 let a := √(1-x)*(bt d n z/H d)
 have ha : 0 < a := by unfold a; positivity
 have he : log a = -Open.G x + log (bt d n z/H d) := by
  unfold a Open.G
  rw [log_mul hS.ne' (div_pos hat hp).ne',log_sqrt hs.le]
  ring
 change log _ ≤ Open.G x ∧ (0 < z → log _ < Open.G x)
 constructor
 ·have hh : a ≤ 1 := hm.trans (normalized m hx hx')
  linarith only [he, log_nonpos ha.le hh]
 ·intro hz'
  have hh : a < 1 := hm.trans_lt (lA m
   (by unfold x; exact div_pos (mul_pos (by linarith) hz') hdp) hx')
  linarith only [he, log_neg ha hh]
lemma comparison {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
  log (bt (D+1) n (Open.Z B s)/H (D+1))/n ≤
   Open.iY D n / n + Open.step B s ∧
  (1 < s → log (bt (D+1) n (Open.Z B s)/H (D+1))/n <
    Open.iY D n / n + Open.step B s) := by
 have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
 have hn0 : 0 < (n:ℝ) := by exact_mod_cast hs.trans hn
 have hb1 : (s:ℝ) ≤ B := by exact_mod_cast hb
 have hv := Open.vertex hs hn hd hb
 have hm := mD (hs.trans hn) (Nat.lt_succ_of_le hd)
  (Open.nI hs1 hb1) ((Open.eG hs1 hb1).trans_lt (by norm_num))
 rw [Nat.cast_succ,add_sub_cancel_right] at hm
 refine ⟨(div_le_div_of_nonneg_right hm.1 hn0.le).trans hv,?_⟩
 intro h
 have hh : 1 < (s:ℝ) := by exact_mod_cast h
 have hz : 0 < Open.Z B s :=
  div_pos (by linarith) (mul_pos (by linarith) (by linarith))
 exact (div_lt_div_of_pos_right (hm.2 hz) hn0).trans_le hv
end ab.Angle
namespace ab.Open
open Finset Real
lemma wg {D : ℝ} {n : ℕ} (hn : 2 ≤ n) (hd : (n:ℝ) ≤ D) :
  0 < iY D n := by
 apply div_pos _ (by positivity)
 apply sum_pos'
 ·intro j hj
  have hj1 : (j:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hj
  exact mT (by simp) (hj1.trans hd)
 ·have ht : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < D := by linarith
  refine ⟨1,mem_range.mpr hn,?_⟩
  push_cast
  rw [row]
  apply positive _ (dw (by norm_num) (by linarith))
  rw [cn]
  norm_num
  positivity
@[simp] lemma step_one (B : ℝ) : step B 1 = 0 := by
 simp [step,iY]
lemma vQ {B : ℝ} {s : ℕ} (hs : 1 ≤ s) (hb : (s:ℝ) ≤ B) :
  0 ≤ step B s := by
 have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
 have hi : tot B s ≤ s * row B s := by
  unfold tot
  calc
   _ ≤ ∑ _i ∈ range s, row B s :=
    sum_le_sum fun i hi => vJ (by simp) (by exact_mod_cast mem_range.mp hi) hb
   _ = _ := by simp
 have hh := mT hs' hb
 have ht : iY B s ≤ row B s := by
  rw [iY,div_le_iff₀ (by positivity)]
  linarith
 rw [← diag B hs, bz, nj, b0, ← arg]
 exact sub_nonneg.mpr (div_le_div_of_nonneg_right ht (by positivity))
end ab.Open
namespace ab.Angle
open Real
lemma nf {n d : ℕ} (hd : n ≤ d) : bt d n 0 = H d := by
 have eq : ∀ x ∈ Set.Ioo 0 π, kernel d n 0 x = sin x^d := by
  intro x hx
  rw [ey hd hx]
  simp
 exact le_antisymm
  (c5 (el _ _ _) (by fun_prop) (fun x hx => (eq x hx).le))
  (c5 (by fun_prop) (el _ _ _) (fun x hx => (eq x hx).ge))
lemma ia {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D)
  (hb : s ≤ B) (hn' : 2 ≤ n) :
  log (bt (D+1) n (Open.Z B s)/H (D+1))/n <
   Open.iY D n / n + Open.step B s := by
 rcases hs.eq_or_lt with e|h
 ·subst s
  have hh := Open.wg hn' (by exact_mod_cast hd : (n:ℝ) ≤ D)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Nat.cast_one,Open.xm,nf (by omega),Open.step_one,
   div_self (dP _).ne',log_one,zero_div,add_zero]
  exact div_pos hh hn0
 ·exact (comparison hs hn hd hb).2 h
end ab.Angle
namespace ab.Angle
open Real
def oJ (w f : ℝ → ℝ) (n : ℕ) := mean fun t => w t * f t ^ n
structure iz (w f : ℝ → ℝ) : Prop where
 wc : Continuous w
 fc : Continuous f
 wn : ∀ t ∈ Set.Ioo 0 π, 0 ≤ w t
 fn : ∀ t ∈ Set.Ioo 0 π, 0 ≤ f t
 pos : ∀ n, 0 < oJ w f n
lemma square {w f : ℝ → ℝ} (h : iz w f) (k : ℕ) :
  (oJ w f (k+1))^2 ≤ oJ w f k * oJ w f (k+2) := by
 let X := oJ w f k
 let Y := oJ w f (k+1)
 have hw := h.wc
 have hf := h.fc
 have ha : mean (fun t => (2*X*Y)*(w t*f t^(k+1))) ≤
   mean (fun t => X^2*(w t*f t^(k+2)) + Y^2*(w t*f t^k)) := by
  apply c5 (by fun_prop) (by fun_prop)
  intro t ht
  have h0 := mul_nonneg (h.wn _ ht) (pow_nonneg (h.fn _ ht) k)
  simp only [pow_add,pow_one]
  linarith only [mul_nonneg h0 (sq_nonneg (X*f t - Y))]
 rw [cP,ot (by fun_prop) (by fun_prop),cP,cP] at ha
 change 2*X*Y*Y ≤ X^2*oJ w f (k+2) + Y^2*X at ha
 change Y^2 ≤ X*oJ w f (k+2)
 apply le_of_mul_le_mul_left _ (h.pos k : 0 < X)
 linarith only [ha]
lemma s3 {w f : ℝ → ℝ} (h : iz w f) (k : ℕ) :
  2*log (oJ w f (k+1)) ≤ log (oJ w f k)+log (oJ w f (k+2)) := by
 have hv := log_le_log (pow_pos (h.pos _) _) (square h k)
 rw [log_pow,log_mul (h.pos k).ne' (h.pos _).ne'] at hv
 norm_num at hv
 exact hv
end ab.Angle
namespace ab.Angle
open Real
lemma qF {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : sin t ≤ rad x t := by
 unfold rad
 apply le_sqrt_of_sq_le
 exact le_add_of_nonneg_right (by positivity)
def one (_ : ℝ) := (1:ℝ)
lemma ts {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, sin t ≤ f t) :
  iz one f := by
 refine ⟨continuous_const,hf,fun _ _ => zero_le_one,
  fun t ht => (sin_pos_of_mem_Ioo ht).le.trans (h t),?_⟩
 intro n
 refine (dP n).trans_le (c5 (by fun_prop) (by unfold one; fun_prop) ?_)
 intro t ht
 rw [one,one_mul]
 exact pow_le_pow_left₀ (sin_pos_of_mem_Ioo ht).le (h t) _
end ab.Angle
namespace ab.aL
open Real aj
lemma qT {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  a3 d < alpha d ∧ 1/(9*((d:ℝ)-1)) < alpha d ∧
  2*alpha d+beta d-a3 d < 23/80 ∧
  2*(alpha d+beta d-a3 d) < 23/80+4/(9*((d:ℝ)-1)) := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have hn : 0 < (d:ℝ)-1 := by linarith
 have ha := gD (by omega : 16 ≤ d) he
 have hb := r2 (by omega : 18 ≤ d) he
 have hr := fW (by omega : 18 ≤ d)
 have h1 : 1 < d*alpha d := by linarith [ha.VA,jJ h]
 have h2 : (d:ℝ)*(1/(9*((d:ℝ)-1))) < 1 := by field_simp; linarith
 have h3 : (d:ℝ)*(2*alpha d+beta d-a3 d) < d*(23/80:ℝ) := by
  linarith only [ha.AV,hb,hr.1,dD.cq.2,(dD.e3 h).2,h]
 have h4 : (d:ℝ)*(2*(alpha d+beta d-a3 d)) < d*(23/80:ℝ) := by
  linarith only [ha.AV,hb,hr.1,dD.cq.2,(dD.e3 h).2,h]
 exact ⟨lt_of_mul_lt_mul_left (by linarith [hr.2] : d*a3 d < (d:ℝ)*alpha d) hp.le,
  lt_of_mul_lt_mul_left (h2.trans h1) hp.le,lt_of_mul_lt_mul_left h3 hp.le,
  (lt_of_mul_lt_mul_left h4 hp.le).trans (lt_add_of_pos_right _ (by positivity))⟩
lemma sE {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  2*ao d < d*beta d := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have h1 := (iT h (gD (by omega) he).AV (jD (by omega) he)).1
 have ht := (nk (by omega : 18 ≤ d)).2
 have hb := uY (by omega) he
 have hu : 4*beta d ≤ d*beta d := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ (d:ℝ)) hb.le
 have hx : ao d = beta d+aY d/d := by unfold beta; ring
 have hv : aY d/d < beta d := (div_lt_iff₀ hp).mpr (by linarith)
 linarith only [hu,hx,hv]
lemma high {d : ℕ} (hd : 20 ≤ d) (he : Even d) : oN d := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have h0 : 18 ≤ d := by omega
 have hp : 0 < (d:ℝ) := by linarith
 have ha := gD (by omega : 16 ≤ d) he
 have hV := (iT h ha.AV (jD h0 he)).2
 have hr := fW h0
 have hg := l6 hd he
 have hl := extra hd he
 have hu := qT hd he
 refine ⟨uY h0 he,?_,iC hd he,hg,hl.1,hl.2,j0 hd he,
  hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,?_,sE hd he⟩
 ·have h1 : 0 < (d:ℝ)*alpha d := by linarith only [jJ h,ha.VA]
  have h2 := pos_of_mul_pos_right (lt_trans (mul_pos (by norm_num) h1) hg) (sq_nonneg _)
  have h3 := wW (by omega : 18 ≤ d-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ d)] at h3
  rw [vx] at h2
  linarith only [h2,h3]
 ·linarith only [hV,hr.1]
end ab.aL
namespace ab.aj
lemma oX {d : ℕ} (hd : 4 ≤ d) (he : Even d) : oN d := by
 by_cases hh : d ≤ 18
 ·exact nw ⟨hd,hh,he⟩
 ·refine _root_.ab.aL.high ?_ he
  obtain ⟨k,hk⟩ := he
  omega
end ab.aj
namespace ab.aj
open Real
lemma q2 {f : ℕ → ℝ} (step : ∀ k : ℕ, 4 ≤ k → Even k → f k < f (k-2))
  {d a : ℕ} (ha : 2 ≤ a) (had : a ≤ d) (he : Even a) (hd : Even d) :
  f d ≤ f a := by
 obtain ⟨m,hm⟩ := he
 obtain ⟨n,hn⟩ := hd
 have h : m ≤ n := by omega
 subst d
 clear had
 induction n,h using Nat.le_induction with
 | base => exact hm ▸ le_rfl
 | succ n hn ih =>
  have hs := step (n+1+(n+1)) (by omega) ⟨n+1,rfl⟩
  rw [show n+1+(n+1)-2 = n+n by omega] at hs
  exact hs.le.trans ih
lemma ix {d a : ℕ} (ha : 2 ≤ a) (had : a ≤ d) (he : Even a) (hd : Even d) :
  beta d ≤ beta a :=
 q2 (fun _ hk he' => sub_pos.mp ((oX hk he').nonneg hk).2) ha had he hd
lemma sign {d : ℕ} (hd : 2 ≤ d) (he : Even d) : 0 ≤ alpha d ∧ 0 < beta d := by
 by_cases h : 4 ≤ d
 ·exact ⟨((oX h he).nonneg h).1.le,(oX h he).pos⟩
 obtain ⟨m,hm⟩ := he
 have hd' : d = 2 := by omega
 rw [hd',at_two.1,at_two.2.2.1]
 exact ⟨le_rfl,by linarith [log_two_gt_d9]⟩
end ab.aj
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : cY V} {X : aP V}
lemma uF (G : SimpleGraph V) (X : aP V) :
  (aF G).filter (oC G X) = Fintype.piFinset (fun i => cross (bk G i) (X i)) := by
 ext m
 rw [mem_filter,c9,Fintype.mem_piFinset]
 simp only [f0]
 exact ⟨And.right,fun h => ⟨fun i => (h i).toaB,h⟩⟩
def multiplicity (G : SimpleGraph V) := ∏ i, ((deg G i/2).factorial : ℝ)
lemma multiplicity_pos (G : SimpleGraph V) : 0 < multiplicity G :=
 prod_pos (fun _ _ => by exact_mod_cast Nat.factorial_pos _)
lemma vB (G : SimpleGraph V) :
  ((directed G).filter (Balanced G)).card = epsilon G := by
 rw [cI]
 have he : (directed G).filter (Balanced G) =
   univ.filter (fun X : aP V => av G X ∧ Balanced G X) := by
  ext; simp
 rw [he,Fintype.card_subtype]
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
lemma oc (a : ℕ) :
  (count (2*a) : ℝ) = a.factorial * (2:ℝ)^a * Angle.H (2*a) := by
 induction a with
 | zero => simp
 | succ a ih =>
  rw [Nat.mul_succ,ct,Angle.kb,Nat.factorial_succ,pow_succ]
  push_cast
  rw [ih]
  field_simp
def scale (d : ℕ) := (2:ℝ)^(d/2)*Angle.H d
lemma tA (d : ℕ) : 0 < scale d := mul_pos (by positivity) (Angle.dP d)
lemma count_eq {d : ℕ} (he : Even d) :
  (count d:ℝ) = (d/2).factorial*scale d := by
 obtain ⟨k,hk⟩ := he
 rw [scale,show d=2*k by omega,oc,Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
  mul_assoc]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {X : aP V}
lemma n9 (he : ag G) :
  ((aF G).card:ℝ) = multiplicity G * ∏ i, scale (deg G i) := by
 rw [aF,Fintype.card_piFinset,Nat.cast_prod,multiplicity,← prod_mul_distrib]
 refine prod_congr rfl fun i _ => ?_
 rw [dc]
 exact count_eq (he i)
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj
def term (p : ℕ → ℝ) (d n : ℕ) : ℝ :=
 if n = d then p d else Open.iY (↑(d-1:ℕ)) n
def fv (d s : ℕ) :=
 if s = d then beta d else Open.step (↑(d-1:ℕ)) s
lemma il {p : ℕ → ℝ} {s d : ℕ} (hp : ao d ≤ p d) (hs : 1 ≤ s) (hd : s ≤ d) :
  fv d s ≤ term p d s-term p d (s-1) := by
 rw [term,term,fv,if_neg (by omega : s-1 ≠ d)]
 by_cases hh : s = d
 ·subst s
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [if_true,Nat.succ_eq_add_one,Nat.add_sub_cancel]
  linarith only [pr D,hp]
 ·simp [hh,Open.step]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i : V}
def c4 (G : SimpleGraph V) (p : ℕ → ℝ) := ∀ i, ao (deg G i) ≤ p (deg G i)
def Full (G : SimpleGraph V) (S : Finset V) (i : V) := size G S i = deg G i
def coeff (G : SimpleGraph V) (S : Finset V) (i : V) := fv (deg G i) (size G S i)
def bC (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :=
 ∑ i ∈ S, term p (deg G i) (size G S i)
def bU (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :=
 bC G p S - log (F G S)
def jl (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) (v : V) :=
 bU G p S - bU G p (S.erase v)
def b0 (G : SimpleGraph V) (S : Finset V) (v : V) :=
 log (F G S) - log (F G (S.erase v))
lemma jg (G : SimpleGraph V) : c4 G ao := fun _ => le_rfl
lemma size_pos (h : i ∈ aE G S v) : 0 < size G S i :=
 card_pos.mpr ⟨v,cv.mp h⟩
lemma size_drop (h : i ∈ aE G S v) : size G (S.erase v) i = size G S i-1 := by
 rw [size,size,kz h,card_erase_of_mem (cv.mp h)]
lemma te (hi : i ≠ v) (h : i ∉ aE G S v) :
  size G (S.erase v) i = size G S i := by
 have hh : aE G (S.erase v) i = aE G S i := by
  ext j
  by_cases hj : j = v
  ·subst j
   exact iff_of_false (fun x => (mem_erase.mp (ai.mp x).2.1).1 rfl) (mt cv.mp h)
  ·simp [hi,hj]
 rw [size,hh]; rfl
lemma vW (hp : c4 G p) (S : Finset V) (v : V) :
  term ao (deg G v) (size G S v) ≤ term p (deg G v) (size G S v) := by
 unfold term
 split
 ·exact hp v
 ·exact le_rfl
lemma erase_sub (G : SimpleGraph V) (S : Finset V) (v : V) :
  aE G S v ⊆ S.erase v := by
 intro i hi
 obtain ⟨_,h,e⟩ := ai.mp hi
 exact mem_erase.mpr ⟨e.ne',h⟩
lemma reduction (hp : c4 G p) (hv : v ∈ S) :
  term ao (deg G v) (size G S v) + ∑ i ∈ aE G S v, coeff G S i ≤
   bC G p S - bC G p (S.erase v) := by
 let f := fun i => term p (deg G i) (size G S i)-term p (deg G i) (size G (S.erase v) i)
 have hs : (∑ i ∈ aE G S v, coeff G S i) ≤ ∑ i ∈ S.erase v, f i := by
  rw [← sum_subset (erase_sub G S v) (f:=f) (by
   intro i hi hn
   simp only [f,te (mem_erase.mp hi).1 hn,sub_self])]
  apply sum_le_sum
  intro i hi
  rw [coeff]
  dsimp only [f]
  rw [size_drop hi]
  exact il (hp _) (size_pos hi) (size_le _ _ _)
 dsimp only [f] at hs
 rw [sum_sub_distrib] at hs
 rw [bC,bC,← add_sum_erase _ _ hv]
 linarith only [hs,vW hp S v]
lemma mV (hp : c4 G p) (hv : v ∈ S) :
  term ao (deg G v) (size G S v) + (∑ i ∈ aE G S v, coeff G S i) - b0 G S v ≤
   jl G p S v := by
 rw [jl,bU,bU,b0]
 linarith only [reduction hp hv]
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {d a j : ℕ}
def cj (d j : ℕ) := term ao d (d-j)
def change (d j : ℕ) := cj d j - cj d (j+1)
def di (d a : ℕ) : ℝ := ((d:ℝ)-a)/(2*((d:ℝ)-1)^2*((a:ℝ)-1))
def de (t : ℕ) : ℝ := ∑ j ∈ range t, (j:ℝ)/(j+1)
def d3 (d t : ℕ) := ao d - cj d t
def Q (d t a : ℕ) := d3 a t - d3 d t + di d a*de t
lemma l2 (d : ℕ) : cj d 0 = ao d := by simp [cj,term]
lemma dX (d : ℕ) (hd : 1 ≤ d) (hj : 1 ≤ j) :
  cj d j = Open.iY (↑(d-1:ℕ)) (d-j) := by
 rw [cj,term,if_neg (by omega : d-j ≠ d)]
lemma i1 (hd : 1 ≤ d) : change d 0 = beta d := by
 rw [change,l2,dX d hd (by omega)]
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 simp only [zero_add]
 exact pr D
lemma i0 (hd : 1 ≤ d) (hj : 1 ≤ j) :
  change d j = Open.step (↑(d-1:ℕ)) (d-j) := by
 rw [change,dX d hd hj,dX d hd (by omega),Open.step,Nat.sub_sub]
lemma w0 (d a : ℕ) : Q d 0 a = 0 := by
 simp [Q,de,d3,l2]
lemma uf (d a j : ℕ) :
  Q d (j+1) a = Q d j a + (change a j-change d j+di d a*(j:ℝ)/(j+1)) := by
 unfold Q d3 change de
 rw [sum_range_succ]
 ring
lemma xr (hd : 1 ≤ d) (ha : 1 ≤ a) : Q d 1 a = beta a - beta d := by
 rw [uf d a 0,w0,i1 hd,i1 ha]
 simp
lemma all_eq (d j : ℕ) : change d j - change d j + di d d*(j:ℝ)/(j+1) = 0 := by
 simp [di]
lemma ir (t : ℕ) : de t = (t:ℝ) - aj.uL t := by
 induction t with
 | zero => simp [de,aj.uL]
 | succ t ih =>
  have hh : aj.uL (t+1) = aj.uL t + 1/((t:ℚ)+1) := by
   simp only [aj.uL,List.range_succ,List.map_append,List.sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [de,sum_range_succ,← de,ih,hh]
  push_cast
  field_simp
  ring
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {a d t : ℕ}
lemma wM {x : ℝ} (hx : 8 ≤ x) : 1/2 < log x - 153/100 := by
 have h := Real.log_le_log (by norm_num : (0:ℝ) < 8) hx
 rw [show (8:ℝ) = 2^3 by norm_num, log_pow] at h
 push_cast at h
 linarith only [h,log_two_gt_d9]
lemma jk {x y : ℝ} (hx : 8 ≤ x) (hy : x ≤ y) :
  x^2*(log y-153/100) ≤ y^2*(log x-153/100) := by
 have hp : 0 < x := by linarith
 have hl := (le_div_iff₀ hp).mp (dD.tangent (hp.trans_le hy) hp)
 have hu := mul_le_mul_of_nonneg_left (wM hx).le
  (sub_nonneg.mpr (show x^2 ≤ y^2 by gcongr))
 linarith only [hu,mul_le_mul_of_nonneg_left hl hp.le,sq_nonneg (y-x)]
lemma qO (ha : 8 ≤ a) (he : Even a) (hd : a ≤ d) :
  2*(log d-153/100) ≤ (d:ℝ)^2*(ao (a-2)-ao a) := by
 have hp : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
 have hl := jk (by exact_mod_cast ha : 8 ≤ (a:ℝ))
  (by exact_mod_cast hd : (a:ℝ) ≤ d)
 have hu := (oX (by omega : 4 ≤ a) he).k9
 apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
 linarith only [hl,mul_le_mul_of_nonneg_left hu.le (sq_nonneg (d:ℝ))]
lemma pJ (ha : 6 ≤ a) (he : Even a) (hd : a ≤ d) (he' : Even d) :
  ((d:ℝ)-a)*(log d-153/100) ≤ (d:ℝ)^2*(ao a-ao d) := by
 suffices ht : ∀ b, a ≤ b → b ≤ d → Even b →
   ((b:ℝ)-a)*(log d-153/100) ≤ (d:ℝ)^2*(ao a-ao b) from
  ht d hd le_rfl he'
 intro b
 induction b using Nat.strong_induction_on with
 | h b ih =>
  intro hb hu he''
  by_cases hl : a = b
  ·simp [hl]
  have hs : a ≤ b-2 ∧ 8 ≤ b := by
   obtain ⟨m,hm⟩ := he
   obtain ⟨j,hj⟩ := he''
   omega
  have ht := ih (b-2) (by omega) hs.1 (by omega) (d1 (by omega : 4 ≤ b) he'').2
  rw [Nat.cast_sub (by omega : 2 ≤ b),Nat.cast_ofNat] at ht
  linarith only [ht,qO hs.2 he'' hu]
end ab.an
namespace ab.Open
open Real Finset
open scoped Classical
def gy (x : ℝ) := G x - x/2
@[simp] lemma s0 : gy 0 = 0 := by simp [gy]
lemma gG {x : ℝ} (hx : x < 1) :
  HasDerivAt gy (x/(2*(1-x))) x := by
 unfold gy
 convert! (r9 hx).sub ((hasDerivAt_id' x).div_const 2) using 1
 have hp := sub_pos.mpr hx
 field_simp
 ring
lemma oS {x y : ℝ} (hx : 0 ≤ x) (hh : x ≤ y) (hy : y < 1) :
  gy x ≤ gy y := by
 refine a6.aQ hh ?_
 intro z hz
 exact ⟨_,gG (hz.2.trans_lt hy),div_nonneg (hx.trans hz.1)
  (mul_nonneg (by norm_num) (sub_nonneg.mpr (hz.2.trans hy.le)))⟩
lemma vR {x : ℝ} (hx : 0 ≤ x) (hy : x < 1) : 0 ≤ gy x :=
 s0 ▸ oS le_rfl hx hy
lemma qH {r x : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (hx : 0 ≤ x) (hu : x < 1) :
  gy (r*x) ≤ r^2*gy x := by
 let f := fun t => r^2*gy t - gy (r*t)
 have hh : f 0 ≤ f x := by
  apply a6.aQ hx
  intro t ht
  have hm := ht.2.trans_lt hu
  have hn := cE hr hs hm
  have hp := (gG hn).comp t ((hasDerivAt_id' t).const_mul r)
  refine ⟨_,((gG hm).const_mul (r^2)).sub hp,sub_nonneg.mpr ?_⟩
  change (r*t / (2*(1-r*t)))*(r*1) ≤ r^2*(t/(2*(1-t)))
  rw [show (r*t / (2*(1-r*t)))*(r*1) = r^2*t/(2*(1-r*t)) by ring,
   ← mul_div_assoc]
  have h0 := ht.1
  have h1 := sub_pos.mpr hm
  gcongr
  exact mul_le_of_le_one_left h0 hs
 simpa [f] using hh
lemma qm {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x < 1)
  (hr : 0 ≤ r) (hs : r ≤ 1) (hh : y ≤ r*x) : gy y ≤ r^2*gy x :=
 (oS hy hh (cE hr hs hu)).trans (qH hr hs hx hu)
end ab.Open
namespace ab.Open
open Real Finset
open scoped Classical
variable {D n j : ℝ}
lemma i2 (_hd : 1 ≤ D) (hn : 1 ≤ n) (hh : 3*n ≤ 2*D) :
  1-2/n ≤ (1-1/D)^3 := by
 have hp : 0 < D := by linarith
 have ha : 0 < n := by linarith
 have hz : 1/D ≤ 1 := by rw [div_le_iff₀ hp]; linarith
 have hl : 3/D ≤ 2/n := (div_le_div_iff₀ hp ha).mpr hh
 have hx : 0 ≤ (1/D)^2*(3-1/D) :=
  mul_nonneg (sq_nonneg _) (by linarith)
 linear_combination hl + hx
lemma jo (hd : 1 ≤ D) (hn : 1 ≤ n) (hh : 3*n ≤ 2*D)
  (hj : 1 ≤ j) (hs : j ≤ n) :
  1-3/j ≤ (1-1/n)*(1-1/D)^3 := by
 have hv : 1/n ≤ 1 := (div_le_iff₀ (by linarith : 0 < n)).mpr (by linarith)
 have ht : 3/n ≤ 3/j := by gcongr
 have hm := mul_le_mul_of_nonneg_left (i2 hd hn hh) (sub_nonneg.mpr hv)
 linear_combination ht + hm + 2 * sq_nonneg (1/n)
lemma ij (hd : 1 ≤ D) (hn : 1 ≤ n) (hh : 3*n ≤ 2*D)
  (hj : 1 ≤ j) (hs : j ≤ n) :
  1-2/j ≤ (1-1/(2*n))*(1-1/D)^2 := by
 have hp : 0 < D := by linarith
 have ha : 0 < n := by linarith
 have hx : 1/(2*n) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
 have hv : 2/D ≤ (3/2)/n := (div_le_div_iff₀ hp ha).mpr (by linarith)
 have ht : 2/n ≤ 2/j := by gcongr
 have hm := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (1/D))
 have hu : 0 ≤ 1/n * (1/D) := by positivity
 linear_combination hv + ht + hm + hu
lemma fS (hn : 1 ≤ n) :
  (n+1)*(1-1/n) ≤ n ∧ (n+1)*(1-1/(2*n))^2 ≤ n := by
 have hp : 0 < n := by linarith
 constructor <;> field_simp <;> linarith
end ab.Open
namespace ab.Open
open Real Finset
open scoped Classical
variable {D n j : ℝ}
def small (D j : ℝ) := j*(j-1)/(2*D^3)
def middle (D j : ℝ) := j*(j-1)*(j-2)/(2*D^3*(D+2-j))
def eA (D j : ℝ) := row D j - small D j
lemma l0 (hj : 1 ≤ j) (hd : j ≤ D) :
  eA D j = middle D j + gy (arg D j) := by
 have hp : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [eA,middle,gy,small,row,cn]
 field_simp
 ring
lemma s4 (hj : 2 ≤ j) (hd : j ≤ D) :
  arg (D-1) (j-1)*(1-1/D)^2 = (1-2/j)*arg D j := by
 have hp : 0 < D := by linarith
 have hp' : 0 < D-1 := by linarith
 have hj' : 0 < j := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [cn,cn,show D-1+2-(j-1) = D+2-j by ring,one_sub_div hp.ne']
 field_simp
 ring
lemma na (hj : 2 ≤ j) (hd : j ≤ D) :
  middle (D-1) (j-1)*(1-1/D)^3 = (1-3/j)*middle D j := by
 have hp : 0 < D := by linarith
 have hp' : 0 < D-1 := by linarith
 have hj' : 0 < j := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [middle,middle,show D-1+2-(j-1) = D+2-j by ring,one_sub_div hp.ne']
 field_simp
 ring
lemma mL (hj : 2 ≤ j) (hs : j ≤ n) (hh : 3*n ≤ 2*D) :
  (n+1)*eA (D-1) (j-1) ≤ n*eA D j := by
 have ht : j ≤ D := by linarith
 have ht' : j-1 ≤ D-1 := by linarith
 have h1 : 1 ≤ j := by linarith
 have h2 : 1 ≤ j-1 := by linarith
 have hd : 1 ≤ D := by linarith
 have hn : 1 ≤ n := by linarith
 have hn' : 0 < n := by linarith
 have hp : 0 < 1-1/D := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < D)).mpr (by linarith))
 have hx := ik h1 ht
 have hx' := ik h2 ht'
 have hu := dw h1 ht
 have hi : 0 ≤ middle D j := by
  have : 0 ≤ j-2 := by linarith
  have : 0 < j-1 := by linarith
  have : 0 < D+2-j := by linarith
  unfold middle
  positivity
 have hb : middle (D-1) (j-1) ≤ (1-1/n)*middle D j := by
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  rw [na hj ht,mul_right_comm _ (middle D j)]
  exact mul_le_mul_of_nonneg_right (jo hd hn hh h1 hs) hi
 have ha : arg (D-1) (j-1) ≤ (1-1/(2*n))*arg D j := by
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [s4 hj ht,mul_right_comm _ (arg D j)]
  exact mul_le_mul_of_nonneg_right (ij hd hn hh h1 hs) hx
 have hr : 0 ≤ 1-1/(2*n) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
 have hv := qm hx hx' hu hr (sub_le_self _ (by positivity)) ha
 rw [l0 h1 ht,l0 h2 ht',mul_add,mul_add]
 refine add_le_add ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ n+1)).trans ?_)
  ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ n+1)).trans ?_)
 ·rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (fS hn).1 hi
 ·rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (fS hn).2 (vR hx hu)
end ab.Open
namespace ab.Open
open Real Finset
open scoped Classical
variable {D : ℝ} {n : ℕ}
lemma small_sum (D : ℝ) (n : ℕ) :
  (∑ j ∈ range n, small D (j+1)) =
    ((n:ℝ)+1)*n*(n-1)/(6*D^3) := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [sum_range_succ,ih,small,Nat.cast_succ]
  ring
lemma partition (D : ℝ) (n : ℕ) :
  tot D n = ((n:ℝ)+1)*n*(n-1)/(6*D^3) +
   ∑ j ∈ range n, eA D (j+1) := by
 rw [← small_sum,← sum_add_distrib]
 simp [eA,tot]
lemma qZ (hh : 3*((n:ℝ)+1) ≤ 2*D) :
  ((n:ℝ)+2)*(∑ j ∈ range n, eA (D-1) (j+1)) ≤
    ((n:ℝ)+1)*(∑ j ∈ range (n+1), eA D (j+1)) := by
 rw [sum_range_succ',show eA D ((0:ℕ)+1) = 0 by simp [eA,small],add_zero,
  mul_sum,mul_sum]
 refine sum_le_sum fun j hj => ?_
 have he : (j:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hj
 have ht := mL (by simp : (2:ℝ) ≤ j+2)
  (by linarith : (j:ℝ)+2 ≤ (n:ℝ)+1) hh
 rw [Nat.cast_succ,show (j:ℝ)+1+1 = j+2 by ring]
 rwa [show (n:ℝ)+1+1=n+2 by ring,show (j:ℝ)+2-1=j+1 by ring] at ht
lemma o2 {n : ℝ} (hn : 1 ≤ n) (hd : 1 < D) (hh : 3*n ≤ 2*D) :
  (n-1)*(n-2)/(6*(D-1)^3) ≤ n*(n-1)/(6*D^3) := by
 have hp : 0 < D := by linarith
 have hp' := sub_pos.mpr hd
 have h0 := i2 hd.le hn hh
 have hm : 0 < n := by linarith
 rw [one_sub_div hm.ne',one_sub_div hp.ne',div_pow,div_le_div_iff₀ hm (by positivity)] at h0
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 have hn1 := sub_nonneg.mpr hn
 linear_combination 6*(n-1) * h0
lemma tz (hd : 1 < D) (hh : 3*((n:ℝ)+1) ≤ 2*D) :
  iY (D-1) n ≤ iY D (n+1) := by
 have h1 := qZ hh
 have h2 := o2 (by simp : 1 ≤ (n:ℝ)+1) hd hh
 simp only [iY,partition,Nat.cast_succ,add_div]
 rw [show (n:ℝ)+1+1=n+2 by ring]
 refine add_le_add ?_ ?_
 ·rw [show (n:ℝ)+1-1=n by ring,show (n:ℝ)+1-2=n-1 by ring] at h2
  have h3 : 0 < (n:ℝ)+1 := by positivity
  have h4 : 0 < (n:ℝ)+2 := by positivity
  rwa [show (n:ℝ)+1-1=n by ring,div_right_comm _ _ ((n:ℝ)+1),
   div_right_comm _ _ ((n:ℝ)+2),mul_assoc,mul_div_cancel_left₀ _ h3.ne',
   mul_assoc,mul_div_cancel_left₀ _ h4.ne']
 ·rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((n:ℝ)+2),
   mul_comm _ ((n:ℝ)+1)]
  exact h1
end ab.Open
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {a d t : ℕ}
lemma q8 (ht2 : 2 ≤ t) (ha : t ≤ a) (hd : a ≤ d)
  (hh : 3*(d-t) ≤ 2*(d-1)) : cj a t ≤ cj d t := by
 have ht : 1 ≤ t := by omega
 induction d,hd using Nat.le_induction with
 | base => exact le_rfl
 | succ d hd ih =>
  have hh' : 3*(d-t) ≤ 2*(d-1) := by omega
  refine (ih hh').trans ?_
  rw [dX _ (by omega : 1 ≤ d) ht,dX _ (by omega : 1 ≤ d+1) ht,
   Nat.add_sub_cancel,show d+1-t = d-t+1 by omega,Nat.cast_sub (by omega : 1 ≤ d),
   Nat.cast_one]
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (by omega : 1 < d)
  apply Open.tz hd'
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add]
  exact_mod_cast (by omega : 3*(d-t+1) ≤ 2*d)
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj
variable {a d t : ℕ}
lemma n6 (ht : 7 ≤ t) : 7*t/8-7/4 ≤ de t := by
 induction t,ht using Nat.le_induction with
 | base =>
  rw [ir]
  have h := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : (7:ℚ)*7/8-7/4 ≤ 7-uL 7)
  push_cast at h ⊢
  exact h
 | succ t ht ih =>
  have hv : 7/8 ≤ (t:ℝ)/(t+1) := by
   rw [le_div_iff₀ (by positivity)]
   linarith only [show (7:ℝ) ≤ t by exact_mod_cast ht]
  rw [de,sum_range_succ,← de,Nat.cast_succ]
  linarith only [ih,hv]
def cc (d : ℝ) := d^2/(2*(d-1)^2*(d-3))
def gU (d y : ℝ) := log d-153/100 + cc d*(7*(d+1-y)/8-7/4)
lemma pV (ht : 7 ≤ t) (ha : t ≤ a) (hu : a ≤ d-2) :
  ((d:ℝ)-a)*cc d*(7*t/8-7/4) ≤ (d:ℝ)^2*(di d a*de t) := by
 have hd : (9:ℝ) ≤ d := by exact_mod_cast (by omega : 9 ≤ d)
 have hh : (7:ℝ) ≤ t := by exact_mod_cast ht
 have hl : (t:ℝ) ≤ a := by exact_mod_cast ha
 have hb : (a:ℝ)+2 ≤ d := by exact_mod_cast (by omega : a+2 ≤ d)
 have he := n6 ht
 have hv : 0 ≤ 7*(t:ℝ)/8-7/4 := by linarith
 have hp : 0 < (a:ℝ)-1 := by linarith
 have hw : 0 < (d:ℝ)-1 := by linarith
 have hx : 0 ≤ (d:ℝ)-a := by linarith
 rw [cc,show ((d:ℝ)-a) * (d^2/(2*(d-1)^2*(d-3))) =
  d^2 * (((d:ℝ)-a)/(2*(d-1)^2*(d-3))) by ring,mul_assoc,di]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 apply mul_le_mul _ he hv (by positivity)
 apply div_le_div_of_nonneg_left hx (by positivity)
 exact mul_le_mul_of_nonneg_left (by linarith : (a:ℝ)-1 ≤ d-3) (by positivity)
lemma vt (ht : 7 ≤ t) (ha : t ≤ a) (hu : a ≤ d-2) (he : Even a)
  (he' : Even d) (hh : 3*(d-t) ≤ 2*(d-1)) :
  ((d:ℝ)-a)*gU d ((d:ℝ)+1-t) ≤ (d:ℝ)^2*Q d t a := by
 have h1 := pJ (by omega : 6 ≤ a) he (by omega : a ≤ d) he'
 have h2 := mul_le_mul_of_nonneg_left (q8 (d:=d) (by omega) ha (by omega) hh)
  (sq_nonneg (d:ℝ))
 rw [gU,show (d:ℝ)+1-(d+1-t)=t by ring,Q,d3,d3]
 linarith only [h1,h2,pV ht ha hu]
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj
variable {d x k v R : ℝ}
lemma qB (hd : 20 ≤ d) :
  299/100 < log d ∧ 399/100-20/d < log d := by
 have h := (dD.e3 hd).1
 have hp : 0 < d := by linarith
 rw [sub_div,div_self hp.ne'] at h
 exact ⟨aL.jJ hd,by linarith only [h]⟩
lemma tH (hd : 20 ≤ d) :
  0 < cc d ∧ d*cc d < 1 ∧ 7/24*(1+3/d) ≤ cc d*(7*(d-2)/12) := by
 have h0 : 0 < d := by linarith
 have hp : 0 < d-1 := by linarith
 have hq : 0 < d-3 := by linarith
 have hm := sub_nonneg.mpr hd
 rw [cc]
 refine ⟨by positivity,?_,?_⟩
 ·field_simp
  linarith only [pow_nonneg hm 3,sq_nonneg (d-20),hd]
 ·field_simp
  linarith only [sq_nonneg (d-20),hd]
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v i : V}
 {T : Finset (V × V)}
def ff (F : Finset V) (useIt : Prop) [Decidable useIt] :=
 if useIt then F.image (fun j => ({j} : Finset V)) else {∅}
omit [Fintype V] in
lemma mP (F : Finset V) (b : Prop) [Decidable b] :
  (ff F b).card = if b then F.card else 1 := by
 by_cases h : b
 ·rw [ff,if_pos h,if_pos h]
  exact card_image_of_injOn (fun i _ j _ he => by simpa using he)
 ·rw [ff,if_neg h,if_neg h,card_singleton]
omit [Fintype V] in
lemma nD {F R : Finset V} {b : Prop} [Decidable b] :
  R ∈ ff F b ↔ R ⊆ F ∧ R.card = if b then 1 else 0 := by
 by_cases h : b
 ·rw [ff,if_pos h,if_pos h,mem_image,card_eq_one]
  constructor
  ·rintro ⟨x,hx,rfl⟩
   exact ⟨singleton_subset_iff.mpr hx,x,rfl⟩
  ·rintro ⟨ha,x,rfl⟩
   exact ⟨x,singleton_subset_iff.mp ha,rfl⟩
 ·rw [ff,if_neg h,if_neg h,mem_singleton,card_eq_zero]
  exact ⟨fun he => ⟨by rw [he]; exact empty_subset _,he⟩,And.right⟩
def sh (G : SimpleGraph V) (S : Finset V) (v : V) (B : Finset V) :=
 Fintype.piFinset fun i => ff (free G S v i) (i ∈ B)
lemma pM (hb : B ⊆ aE G S v) :
  aK T ∈ sh G S v B ↔ T ∈ dk G S v ∧ bW T = B := by
 simp only [sh,Fintype.mem_piFinset,nD,a0]
 constructor
 ·intro h
  have he : bW T = B := by
   ext i
   rw [e5,← card_pos,(h i).2]
   by_cases hi : i ∈ B <;> simp [hi]
  refine ⟨⟨?_,?_⟩,he⟩
  ·rintro ⟨i,j⟩ hij
   have hi : i ∈ bW T := e5.mpr ⟨j,aT.mpr hij⟩
   exact dn.mpr ⟨hb (he ▸ hi),(h i).1 (aT.mpr hij)⟩
  ·rintro ⟨i,j⟩ hij ⟨a,b⟩ hab ha
   change i = a at ha
   subst a
   have hc : (aK T i).card ≤ 1 := by rw [(h i).2]; split <;> omega
   exact Prod.ext rfl (card_le_one.mp hc j (aT.mpr hij) b (aT.mpr hab))
 ·rintro ⟨⟨hu,hi⟩,rfl⟩ i
  exact ⟨pc hu i,hi.ps i⟩
lemma ly (hb : B ⊆ aE G S v) :
  ((dk G S v).filter (fun T => bW T = B)).card = ∏ i ∈ B, q G S v i := by
 have he : ((dk G S v).filter (fun T => bW T = B)).card = (sh G S v B).card := by
  refine card_bij' (fun T _ => aK T) (fun X _ => bits X) ?_ ?_ ?_ ?_
  ·exact fun _ ht => (pM hb).mpr (mem_filter.mp ht)
  ·intro X hx
   exact mem_filter.mpr ((pM hb).mp (by rw [cC]; exact hx))
  ·exact fun _ _ => cm _
  ·exact fun _ _ => cC _
 rw [he,sh,Fintype.card_piFinset]
 simp_rw [mP]
 rw [← prod_filter (fun i => i ∈ B) (fun i => (free G S v i).card)]
 have h : univ.filter (fun i => i ∈ B) = B := by ext; simp
 rw [h]; rfl
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v : V}
 {T : Finset (V × V)} {Y : aP V}
lemma i7 (hy : ax G (S.erase v) Y) (ht : T ∈ dk G S v) (i : V) :
  (bA Y T i).card = (Y i).card + if i ∈ bW T then 1 else 0 := by
 have hd : Disjoint (Y i) (aK T i) := by
  apply disjoint_left.mpr
  intro j hj ht'
  exact disjoint_left.mp (j9 hy (a0.mp ht).1) (aN.mpr hj) (aT.mp ht')
 rw [bA,card_union_of_disjoint hd,(a0.mp ht).2.ps]
lemma kV (he : ag G) (hy : ax G (S.erase v) Y)
  (ht : T ∈ dk G S v) :
  weight G (extend v (bW T) Y) = mu (deg G v) T.card * weight G (bA Y T) := by
 have hg := gK (a0.mp ht).1
 have hv : v ∉ bW T := fun h => cQ G S v (hg h)
 have hz : (bA Y T v).card = 0 := by
  rw [i7 hy ht,hy.q1,card_empty,if_neg hv]
 unfold weight
 rw [← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _ (fun i =>
  mu (deg G i) (bA Y T i).card) (mem_univ v),hz,db (he v),one_mul]
 have hx : (extend v (bW T) Y v).card = T.card := by
  simp [extend,(a0.mp ht).2.card_eq]
 rw [hx]
 congr 1
 refine prod_congr rfl (fun i hi => ?_)
 rw [i7 hy ht,extend,if_neg (mem_erase.mp hi).1]
 split
 ·rw [card_insert_of_notMem (hy.qs i)]
 ·rw [Nat.add_zero]
def dV (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) :=
 mu (deg G v) T.card * ∏ i ∈ bW T, 1/(q G S v i : ℝ)
lemma nY (he : ag G) (hy : ax G (S.erase v) Y) :
  ∑ B ∈ (aE G S v).powerset, weight G (extend v B Y) =
  ∑ T ∈ dk G S v, dV G S v T * weight G (bA Y T) := by
 have hm (T : Finset (V × V)) (ht : T ∈ dk G S v) :
   bW T ∈ (aE G S v).powerset := mem_powerset.mpr (gK (a0.mp ht).1)
 rw [← sum_fiberwise_of_maps_to hm]
 apply sum_congr rfl
 intro B hb
 have hB := mem_powerset.mp hb
 have hw (T : Finset (V × V)) (ht : T ∈ (dk G S v).filter (fun T => bW T = B)) :
   dV G S v T * weight G (bA Y T) =
    weight G (extend v B Y) * ∏ i ∈ B, 1/(q G S v i:ℝ) := by
  obtain ⟨ht1,rfl⟩ := mem_filter.mp ht
  rw [dV,kV he hy ht1]
  ring
 have hp : 0 < ∏ i ∈ B, (q G S v i:ℝ) :=
  prod_pos fun _ hi => by exact_mod_cast q_pos (hB hi)
 rw [sum_congr rfl hw,sum_const,ly hB,nsmul_eq_mul,Nat.cast_prod,
  prod_div_distrib,prod_const_one]
 field_simp
end ab.an
namespace ab.bl
open Real Finset
open scoped Classical
lemma qD {a b c A B C : ℝ}
  (hc : 0 ≤ c) (hC : 0 ≤ C) (h : c^2 = a^2+b^2) (h' : C^2 = A^2+B^2) :
  a*A+b*B ≤ c*C := by
 have hs : (a*A+b*B)^2 ≤ (c*C)^2 := by
  rw [mul_pow,h,h']
  linarith only [sq_nonneg (a*B-b*A)]
 nlinarith only [hs,mul_nonneg hc hC]
lemma pY {α : Type} {s : Finset α} {a b c : α → ℝ}
  (hs : 1 < s.card) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
  (hc : ∀ i ∈ s, 0 ≤ c i) (he : ∀ i ∈ s, (c i)^2 = (a i)^2+(b i)^2) :
  (∏ i ∈ s, a i)+(∏ i ∈ s, b i) ≤ ∏ i ∈ s, c i := by
 obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
 have hsub : ({x,y} : Finset α) ⊆ s := by
  intro i hi
  rcases mem_insert.mp hi with rfl|h
  ·exact hx
  ·rwa [mem_singleton.mp h]
 have hh := qD (hc x hx) (hc y hy) (he x hx) (he y hy)
 let r := s \ {x,y}
 have hr : r ⊆ s := sdiff_subset
 have hx0 := prod_le_prod (s:=r) (f:=a) (g:=c) (fun i hi => ha i (hr hi))
  (fun i hi => by nlinarith only [he i (hr hi),hc i (hr hi),sq_nonneg (b i)])
 have hy0 := prod_le_prod (s:=r) (f:=b) (g:=c) (fun i hi => hb i (hr hi))
  (fun i hi => by nlinarith only [he i (hr hi),hc i (hr hi),sq_nonneg (a i)])
 rw [← prod_sdiff (f:=a) hsub,← prod_sdiff (f:=b) hsub,← prod_sdiff (f:=c) hsub]
 simp only [prod_pair hxy]
 linarith only [mul_le_mul_of_nonneg_right hx0 (mul_nonneg (ha x hx) (ha y hy)),
  mul_le_mul_of_nonneg_right hy0 (mul_nonneg (hb x hx) (hb y hy)),
  mul_le_mul_of_nonneg_left hh (prod_nonneg (s:=r) (fun i hi => hc i (hr hi)))]
end ab.bl
namespace ab.bl
open Real Finset
open scoped Classical
variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α} {g : α → ι}
def Valid (P : Finset (Finset α)) (g : α → ι) : Prop :=
 (∀ D ∈ P, Even D.card ∧ Set.InjOn g (↑D : Set α)) ∧
 ∀ D ∈ P, ∀ B ∈ P, D \ B ∈ P
def wE (P : Finset (Finset α)) (U : Finset α) : Finset (Finset α) :=
 P.filter (fun D => D ⊆ U)
@[simp] lemma eo : A ∈ wE P U ↔ A ∈ P ∧ A ⊆ U := by simp [wE]
lemma Valid.shrink (h : Valid P g) (U : Finset α) : Valid (wE P U) g := by
 constructor
 ·intro D hd
  exact h.1 D (eo.mp hd).1
 ·intro D hd B hb
  have hd' := eo.mp hd
  exact eo.mpr ⟨h.2 D hd'.1 B (eo.mp hb).1,sdiff_subset.trans hd'.2⟩
lemma Valid.size (h : Valid P g) (ha : A ∈ P) (hn : A.Nonempty) : 1 < A.card := by
 obtain ⟨k,hk⟩ := (h.1 _ ha).1
 have hh := card_pos.mpr hn
 omega
def Atom (P : Finset (Finset α)) (A : Finset α) : Prop :=
 A ∈ P ∧ A.Nonempty ∧ ∀ B ∈ P, Disjoint B A ∨ A ⊆ B
lemma Valid.atom (h : Valid P g) (hh : ∃ A ∈ P, A.Nonempty) : ∃ A, Atom P A := by
 have he : (P.filter (fun A => A.Nonempty)).Nonempty := by
  obtain ⟨A,ha,hn⟩ := hh
  exact ⟨A,mem_filter.mpr ⟨ha,hn⟩⟩
 obtain ⟨A,ha,hm⟩ := exists_min_image _ Finset.card he
 obtain ⟨ha,hn⟩ := mem_filter.mp ha
 refine ⟨A,ha,hn,?_⟩
 intro B hb
 by_cases hx : (A \ B).Nonempty
 ·have hsub : A \ B ⊆ A := sdiff_subset
  have heq := eq_of_subset_of_card_le hsub (hm _ (mem_filter.mpr ⟨h.2 _ ha _ hb,hx⟩))
  left
  exact disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (heq.symm ▸ hz)).2 hy
 ·right
  intro x hx'
  by_contra hn'
  exact hx ⟨x,mem_sdiff.mpr ⟨hx',hn'⟩⟩
def mass (P : Finset (Finset α)) (w : α → ℝ) := ∑ A ∈ P, ∏ x ∈ A, w x
def loc (g : α → ι) (U : Finset α) (w : α → ℝ) (i : ι) :=
 √(1+∑ x ∈ U with g x = i, w x ^ 2)
lemma ro (g : α → ι) (U : Finset α) (w : α → ℝ) (i : ι) :
  loc g U w i ^ 2 = 1+∑ x ∈ U with g x = i, w x^2 := sq_sqrt (by positivity)
lemma wF (g : α → ι) (U : Finset α) (w : α → ℝ) (i : ι) : 1 ≤ loc g U w i := by
 have hh := ro g U w i
 have hl : 0 ≤ ∑ x ∈ U with g x = i, w x^2 := by positivity
 have hi : 0 ≤ loc g U w i := sqrt_nonneg _
 nlinarith
def avoid (g : α → ι) (U A : Finset α) := U.filter fun x => g x ∉ A.image g
lemma A_lt {A U : Finset α} (ha : A ⊆ U) (hn : A.Nonempty) : U \ A ⊂ U := by
 refine ⟨sdiff_subset,?_⟩
 obtain ⟨x,hx⟩ := hn
 exact fun h => (mem_sdiff.mp (h (ha hx))).2 hx
lemma mI (g : α → ι) (U A : Finset α) : avoid g U A ⊆ U \ A := by
 intro x hx
 obtain ⟨h1,h2⟩ := mem_filter.mp hx
 exact mem_sdiff.mpr ⟨h1,fun h => h2 (mem_image_of_mem g h)⟩
end ab.bl
namespace ab.bl
open Real Finset
open scoped Classical
variable {α ι : Type} {U A : Finset α} {g : α → ι} {w : α → ℝ}
lemma ry {U V : Finset α} {i : ι} (h : ∀ x, g x = i → (x ∈ U ↔ x ∈ V)) :
  loc g U w i = loc g V w i := by
 have hh : (U.filter (fun x => g x = i)) = V.filter (fun x => g x = i) := by
  ext x
  by_cases hx : g x = i
  ·simp only [mem_filter,h x hx,hx]
  ·simp [hx]
 rw [loc,loc,hh]
lemma vn (hs : A ⊆ U) (hi : Set.InjOn g (↑A : Set α)) (w : α → ℝ)
  {x : α} (hx : x ∈ A) : loc g U w (g x)^2 = loc g (U \ A) w (g x)^2 + w x ^ 2 := by
 have h : (U.filter (fun y => g y = g x)) =
   insert x ((U \ A).filter (fun y => g y = g x)) := by
  ext y
  by_cases he : y = x
  ·subst y; simp [hs hx]
  by_cases hg : g y = g x
  ·have hn : y ∉ A := fun h => he (hi h hx hg)
   simp [he,hg,hn]
  ·simp [he,hg]
 rw [ro,ro,h,sum_insert (by simp [hx])]
 ring
variable [Fintype ι]
def bound (g : α → ι) (U : Finset α) (w : α → ℝ) := ∏ i, loc g U w i
lemma tZ (g : α → ι) (U : Finset α) (w : α → ℝ) : 1 ≤ bound g U w := by
 simpa only [bound,prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : ι => (1:ℝ)) (g:=loc g U w)
  (fun _ _ => zero_le_one) (fun i _ => wF g U w i)
lemma rY (hs : A ⊆ U) (hi : Set.InjOn g (↑A : Set α)) (hn : 1 < A.card)
  (hw : ∀ x ∈ U, 0 ≤ w x) :
  bound g (U \ A) w + (∏ x ∈ A, w x)*bound g (avoid g U A) w ≤ bound g U w := by
 let I := A.image g
 have he (i : ι) (h : i ∈ Iᶜ) : loc g (U \ A) w i = loc g U w i := by
  apply ry
  intro x hx
  have hn : x ∉ A := fun h' => mem_compl.mp h (mem_image.mpr ⟨x,h',hx⟩)
  simp [hn]
 have hf (i : ι) (h : i ∈ Iᶜ) : loc g (avoid g U A) w i = loc g U w i := by
  apply ry
  intro x hx
  have hn : i ∉ A.image g := mem_compl.mp h
  simp only [avoid,mem_filter,hx,hn,not_false_eq_true,and_true]
 have h1 : (∏ i ∈ I, loc g (avoid g U A) w i) = 1 := by
  apply prod_eq_one
  intro i h
  have hh : loc g (avoid g U A) w i = loc g ∅ w i := by
   apply ry
   intro x hx
   simp only [avoid,mem_filter,hx,show i ∈ A.image g from h,not_true_eq_false,and_false,notMem_empty]
  rw [hh]; simp [loc]
 have hd := pY (a:=fun x => loc g (U \ A) w (g x)) (b:=w)
  (c:=fun x => loc g U w (g x)) hn (fun _ _ => sqrt_nonneg _) (fun i h => hw i (hs h))
  (fun _ _ => sqrt_nonneg _) (fun _ h => vn hs hi w h)
 unfold bound
 rw [← prod_mul_prod_compl I (loc g (U \ A) w),← prod_mul_prod_compl I (loc g (avoid g U A) w),
  ← prod_mul_prod_compl I (loc g U w),h1,one_mul,prod_congr rfl he,prod_congr rfl hf]
 rw [show I = A.image g from rfl,prod_image hi,prod_image hi,← add_mul]
 exact mul_le_mul_of_nonneg_right hd (prod_nonneg fun _ _ => sqrt_nonneg _)
end ab.bl
namespace ab.bl
open Real Finset
open scoped Classical
variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α}
 {g : α → ι} {w : α → ℝ}
lemma support (P : Finset (Finset α)) (U : Finset α) : ∀ D ∈ wE P U, D ⊆ U :=
 fun _ hd => (eo.mp hd).2
lemma sW (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
  (ha : Atom P A) (hw : ∀ x ∈ U, 0 ≤ w x) :
  mass P w ≤ mass (wE P (U \ A)) w + (∏ x ∈ A, w x)*mass (wE P (avoid g U A)) w := by
 let T := P.filter fun D => A ⊆ D
 have hb : P \ T = wE P (U \ A) := by
  ext D
  rw [mem_sdiff,eo]
  constructor
  ·rintro ⟨hd,ht⟩
   have hi := (ha.2.2 D hd).resolve_right fun h => ht (mem_filter.mpr ⟨hd,h⟩)
   exact ⟨hd,fun x hx => mem_sdiff.mpr ⟨hs D hd hx,disjoint_left.mp hi hx⟩⟩
  ·rintro ⟨hd,hu⟩
   refine ⟨hd,fun ht => ?_⟩
   obtain ⟨x,hx⟩ := ha.2.1
   exact (mem_sdiff.mp (hu ((mem_filter.mp ht).2 hx))).2 hx
 have hsub : T.image (fun D => D \ A) ⊆ wE P (avoid g U A) := by
  intro B hB
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hB
  obtain ⟨hd,had⟩ := mem_filter.mp hd
  refine eo.mpr ⟨hp.2 D hd A ha.1,?_⟩
  intro x hx
  obtain ⟨hx,hxa⟩ := mem_sdiff.mp hx
  refine mem_filter.mpr ⟨hs D hd hx,fun h => ?_⟩
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  exact hxa (((hp.1 _ hd).2 (had hy) hx he) ▸ hy)
 have hinj : Set.InjOn (fun D => D \ A) (↑T : Set (Finset α)) := by
  intro B hB D hD he
  rw [← sdiff_union_of_subset (mem_filter.mp hB).2,
   ← sdiff_union_of_subset (mem_filter.mp hD).2,show B \ A = D \ A from he]
 unfold mass
 rw [← sum_sdiff (show T ⊆ P from filter_subset _ _),hb]
 apply add_le_add_right
 calc
  _ = (∏ x ∈ A, w x)*∑ D ∈ T.image (fun D => D \ A), ∏ x ∈ D, w x := by
   rw [sum_image hinj,mul_sum]
   refine sum_congr rfl (fun D hd => ?_)
   rw [mul_comm,prod_sdiff (mem_filter.mp hd).2]
  _ ≤ _ := by
   apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x hx => hw x (hs _ ha.1 hx)))
   exact sum_le_sum_of_subset_of_nonneg hsub (fun D hd _ =>
    prod_nonneg (fun x hx => hw x (hs _ (eo.mp hd).1 hx)))
lemma qi [Fintype ι] (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
  (hw : ∀ x ∈ U, 0 ≤ w x) : mass P w ≤ bound g U w := by
 induction U using Finset.strongInductionOn generalizing P with
 | _ U ih =>
  by_cases h : ∃ A ∈ P, A.Nonempty
  ·obtain ⟨A,ha⟩ := hp.atom h
   have hA := hs _ ha.1
   have h1 := A_lt hA ha.2.1
   have h2 : avoid g U A ⊂ U := ⟨(mI _ _ _).trans h1.1,fun h => h1.2 (h.trans (mI _ _ _))⟩
   refine (sW hp hs ha hw).trans (le_trans ?_
    (rY hA (hp.1 _ ha.1).2 (hp.size ha.1 ha.2.1) hw))
   apply add_le_add
   ·exact ih _ h1 (hp.shrink _) (support _ _) (fun x hx => hw x (h1.1 hx))
   ·exact mul_le_mul_of_nonneg_left
     (ih _ h2 (hp.shrink _) (support _ _) (fun x hx => hw x (h2.1 hx)))
     (prod_nonneg fun x hx => hw x (hA hx))
  ·refine le_trans ?_ (tZ _ _ _)
   have h0 : P ⊆ {∅} := by
    intro A ha
    exact mem_singleton.mpr (not_nonempty_iff_eq_empty.mp fun hn => h ⟨A,ha,hn⟩)
   have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun D => ∏ x ∈ D, w x) h0
    (by intro D hd _; rw [mem_singleton.mp hd,prod_empty]; norm_num)
   simpa [mass] using h1
end ab.bl
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {X Y : aP V} {T U : Finset (V × V)} {m : cY V}
def aV (G : SimpleGraph V) (S : Finset V) (v : V) (m : cY V) (T : Finset (V × V)) :=
 (bn G (S.erase v)).filter fun Y => accepts (bA Y T) m
def bP (G : SimpleGraph V) (S : Finset V) (v : V) (m : cY V) :=
 (dk G S v).filter fun T => (aV G S v m T).Nonempty
@[simp] lemma a4 : Y ∈ aV G S v m T ↔
  ax G (S.erase v) Y ∧ au (ck m) (bits Y ∪ T) := by
 simp only [aV,mem_filter,ay,bm,iX]
@[simp] lemma bj : T ∈ bP G S v m ↔
  T ∈ dk G S v ∧ (aV G S v m T).Nonempty := by
 simp only [bP,mem_filter]
lemma lX (hm : m ∈ aF G) (ht : T ∈ bP G S v m) : Even T.card := by
 obtain ⟨ht,⟨Y,hy⟩⟩ := bj.mp ht
 have hs := (a0.mp ht).1
 obtain ⟨hy,h⟩ := a4.mp hy
 have hb := b8 (kU hy hs)
 rw [iX] at hb
 have he := cu (fO hm) hb h
 rw [card_union_of_disjoint (j9 hy hs)] at he
 obtain ⟨a,ha⟩ := hy.even
 obtain ⟨b,hb'⟩ := he
 exact ⟨b-a,by omega⟩
lemma sT (ht : T ∈ bP G S v m) (hu : U ∈ bP G S v m) :
  T \ U ∈ bP G S v m := by
 obtain ⟨ht,⟨X,hx⟩⟩ := bj.mp ht
 obtain ⟨hu,⟨Y,hy⟩⟩ := bj.mp hu
 obtain ⟨ht,hi⟩ := a0.mp ht
 obtain ⟨hu,_⟩ := a0.mp hu
 obtain ⟨hx,hp⟩ := a4.mp hx
 obtain ⟨hy,hq⟩ := a4.mp hy
 refine bj.mpr ⟨a0.mpr ⟨sdiff_subset.trans ht,
  fun _ ha _ hb => hi (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1⟩,?_⟩
 refine ⟨fun i => X i \ Y i,a4.mpr ⟨hx.diff hy,?_⟩⟩
 have he : bits (fun i => X i \ Y i) ∪ (T \ U) = (bits X ∪ T) \ (bits Y ∪ U) := by
  ext ⟨i,j⟩
  have h1 : (i,j) ∈ bits X → (i,j) ∉ U := fun h => disjoint_left.mp (j9 hx hu) h
  have h2 : (i,j) ∈ bits Y → (i,j) ∉ T := fun h => disjoint_left.mp (j9 hy ht) h
  simp only [aN,mem_sdiff,mem_union] at h1 h2 ⊢
  tauto
 rw [he]
 convert! hp.diff hq using 1
 ext x; simp only [mem_sdiff]
lemma valid (hm : m ∈ aF G) (S : Finset V) (v : V) :
  bl.Valid (bP G S v m) Prod.fst :=
 ⟨fun _ ht => ⟨lX hm ht,(a0.mp (bj.mp ht).1).2⟩,
   fun _ ht _ hu => by
    convert! sT ht hu using 1
    ext x; simp only [mem_sdiff]⟩
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {X Y : aP V} {T U : Finset (V × V)} {m : cY V}
lemma fH (X Y : aP V) :
  bits (aS X Y) = symmDiff (bits Y) (bits X) := by
 ext ⟨i,j⟩
 simp only [aN,aS,mem_symmDiff]
lemma fF {L : Type} [DecidableEq L] {A B : Finset L} {p : L → L}
  (ha : au p A) (hb : au p B) : au p (symmDiff A B) := by
 intro x
 simp only [mem_symmDiff,ha x,hb x]
lemma m2 (ht : T ∈ dk G S v)
  (hx : X ∈ aV G S v m T) (hy : Y ∈ aV G S v m T) :
  aS X Y ∈ hZ G (S.erase v) m := by
 obtain ⟨hx,hp⟩ := a4.mp hx
 obtain ⟨hy,hq⟩ := a4.mp hy
 refine bJ.mpr ⟨hx.aS hy,bm.mpr ?_⟩
 have ha : bits (aS X Y) = symmDiff (bits Y ∪ T) (bits X ∪ T) := by
  rw [fH]
  ext i
  have h1 : i ∈ bits X → i ∉ T := fun h => disjoint_left.mp (j9 hx (a0.mp ht).1) h
  have h2 : i ∈ bits Y → i ∉ T := fun h => disjoint_left.mp (j9 hy (a0.mp ht).1) h
  simp only [mem_symmDiff,mem_union]
  tauto
 rw [ha]
 exact fF hq hp
lemma pC (ht : T ∈ dk G S v)
  (hx : X ∈ aV G S v m T) (hy : Y ∈ hZ G (S.erase v) m) :
  aS X Y ∈ aV G S v m T := by
 obtain ⟨hx,hp⟩ := a4.mp hx
 obtain ⟨hy,hq⟩ := bJ.mp hy
 refine a4.mpr ⟨hx.aS hy,?_⟩
 have ha : bits (aS X Y) ∪ T = symmDiff (bits Y) (bits X ∪ T) := by
  rw [fH]
  ext i
  have h2 : i ∈ bits Y → i ∉ T := fun h => disjoint_left.mp (j9 hy (a0.mp ht).1) h
  simp only [mem_symmDiff,mem_union]
  tauto
 rw [ha]
 exact fF (bm.mp hq) hp
lemma nL (ht : T ∈ bP G S v m) :
  ((aV G S v m T).card:ℝ) = b3 G (S.erase v) m := by
 obtain ⟨ht,⟨X,hx⟩⟩ := bj.mp ht
 have he : (aV G S v m T).card = (hZ G (S.erase v) m).card :=
  card_bij' (fun Y _ => aS X Y) (fun Y _ => aS X Y)
   (fun _ hy => m2 ht hx hy) (fun _ hy => pC ht hx hy)
   (fun _ _ => cG _ _) (fun _ _ => cG _ _)
 rw [he,b3]
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {T : Finset (V × V)} {m : cY V}
def bR (G : SimpleGraph V) (S : Finset V) (v : V) (m : cY V) :=
 ∑ T ∈ bP G S v m, dV G S v T
lemma nO (he : ag G) (ht : T ∈ dk G S v) :
  (aF G).card * ∑ Y ∈ bn G (S.erase v), weight G (bA Y T) =
  ∑ m ∈ aF G, ((aV G S v m T).card:ℝ) := by
 have h (Y : aP V) (hy : Y ∈ bn G (S.erase v)) :
   (aF G).card*weight G (bA Y T) =
     ∑ m ∈ aF G, if accepts (bA Y T) m then (1:ℝ) else 0 := by
  rw [← sum_filter,fu,sum_const,nsmul_eq_mul,mul_one,
   iN he (kU (ay.mp hy) (a0.mp ht).1)]
 rw [mul_sum,sum_congr rfl h,sum_comm]
 refine sum_congr rfl fun m _ => ?_
 rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
lemma fx (G : SimpleGraph V) (S : Finset V) (v : V) (m : cY V) :
  ∑ T ∈ dk G S v, dV G S v T * ((aV G S v m T).card:ℝ) =
  b3 G (S.erase v) m * bR G S v m := by
 rw [bR,mul_sum]
 calc
  _ = ∑ T ∈ bP G S v m, dV G S v T * ((aV G S v m T).card:ℝ) := by
   symm
   apply sum_subset (filter_subset _ _)
   intro T ht hn
   have h0 : ¬(aV G S v m T).Nonempty :=
    fun h => hn (bj.mpr ⟨ht,h⟩)
   simp [not_nonempty_iff_eq_empty.mp h0]
  _ = _ := sum_congr rfl fun T ht => by rw [nL ht,mul_comm]
lemma vo (he : ag G) (S : Finset V) (v : V) :
  total G S = ∑ m ∈ aF G, b3 G (S.erase v) m * bR G S v m := by
 have h (Y : aP V) (hy : Y ∈ bn G (S.erase v)) := nY he (ay.mp hy)
 rw [weights he,o9 G S v,sum_congr rfl h,sum_comm,mul_sum]
 have hw (T : Finset (V × V)) (ht : T ∈ dk G S v) :
   (aF G).card * (∑ Y ∈ bn G (S.erase v), dV G S v T*weight G (bA Y T)) =
   ∑ m ∈ aF G, dV G S v T*((aV G S v m T).card:ℝ) := by
  rw [← mul_sum,mul_left_comm,nO he ht,← mul_sum]
 rw [sum_congr rfl hw,sum_comm]
 exact sum_congr rfl fun m _ => fx G S v m
lemma mn (ht : T ∈ dk G S v) : T.card ≤ deg G v := by
 obtain ⟨hu,hi⟩ := a0.mp ht
 rw [← hi.card_eq]
 exact (card_le_card (gK hu)).trans (size_le G S v)
end ab.an
namespace ab.aw
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S F A : Finset V} {x y : V}
def jC (F : Finset V) (p : V → V) := F.filter fun x => p x ∉ F
def cH (F : Finset V) (p : V → V) := ((jC F p).card:ℝ)
omit [Fintype V] in
lemma rb (F : Finset V) (p : V → V) : 0 ≤ cH F p := by
 unfold cH; positivity
lemma mO (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
  ((S.card:ℝ)-1) * ∑ p ∈ all S, (if p x = y then (1:ℝ) else 0) = (all S).card := by
 have hs : ({x,y} : Finset V) ⊆ S := by
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl <;> assumption
 have h0 := card_le_card hs
 rw [card_pair hne] at h0
 rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,mg hx hy hne,dc,dc,
  card_sdiff_of_subset hs,card_pair hne]
 generalize S.card = n at h0 ⊢
 obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
 rw [ct,Nat.add_sub_cancel]
 push_cast
 ring
lemma jt (hf : F ⊆ S) :
  ((S.card:ℝ)-1) * ∑ p ∈ all S, cH F p =
    F.card*((S.card:ℝ)-F.card)*(all S).card := by
 have he (p : V → V) (hp : p ∈ all S) :
   cH F p = ∑ x ∈ F, ∑ y ∈ S \ F, if p x = y then (1:ℝ) else 0 := by
  calc
   _ = ∑ x ∈ F, if p x ∉ F then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
   _ = _ := by
    apply sum_congr rfl
    intro x hx
    rw [sum_ite_eq]
    simp [(cD.mp hp).bY (hf hx)]
 rw [sum_congr rfl he,sum_comm,mul_sum]
 have hz (x : V) (hx : x ∈ F) :
   ((S.card:ℝ)-1) * (∑ p ∈ all S, ∑ y ∈ S \ F, if p x = y then (1:ℝ) else 0) =
     ((S.card:ℝ)-F.card)*(all S).card := by
  rw [sum_comm,mul_sum]
  have hi (y : V) (hy : y ∈ S \ F) :=
   mO (hf hx) (mem_sdiff.mp hy).1 (fun h => (mem_sdiff.mp hy).2 (h ▸ hx))
  rw [sum_congr rfl hi,sum_const,nsmul_eq_mul,card_sdiff_of_subset hf,Nat.cast_sub (card_le_card hf)]
 rw [sum_congr rfl hz,sum_const,nsmul_eq_mul,mul_assoc]
lemma m7 (ha : A ⊆ S) (hf : F ⊆ S \ A) :
  (((S \ A).card:ℝ)-1) * ∑ p ∈ keep S A, cH F p =
    F.card*(((S \ A).card:ℝ)-F.card)*(keep S A).card := by
 have h (p q : V → V) : cH F (join A p q) = cH F q := by
  unfold cH jC
  congr 2
  refine filter_congr fun x hx => ?_
  rw [join,if_neg (mem_sdiff.mp (hf hx)).2]
 rw [om ha,sum_product,iA ha]
 simp only [h,sum_const,nsmul_eq_mul,Nat.cast_mul]
 linear_combination (↑(all A).card : ℝ)*jt hf
end ab.aw
namespace ab.aw
open Real Finset
open scoped Classical
def z (d q : ℕ) : ℝ := ((d:ℝ)-q)/(q*(d-1:ℝ))
lemma z_nn {d q : ℕ} (h : q ≤ d) (hq : 1 ≤ q) : 0 ≤ z d q := by
 have h1 : (q:ℝ) ≤ d := by exact_mod_cast h
 have h2 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
 exact div_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))
lemma kj {d a q : ℝ} (hq : 1 ≤ q) (ha : 1 < a) (hd : a ≤ d) :
  (a-q)/(a-1) ≤ (d-q)/(d-1) := by
 rw [div_le_div_iff₀ (by linarith) (by linarith)]
 linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hd)]
variable {V : Type} [Fintype V] {S F A : Finset V}
lemma conditional (ha : A ⊆ S) (hf : F ⊆ S \ A) (hq : F.Nonempty) :
  ∑ p ∈ keep S A, cH F p ≤ (keep S A).card * (F.card:ℝ)^2*z S.card F.card := by
 rcases (keep S A).eq_empty_or_nonempty with h|⟨p,hp⟩
 ·simp [h]
 obtain ⟨hp,hs⟩ := fN.mp hp
 have h1 := cu hp sdiff_subset (hp.cU.diff hs)
 have h2 : 1 ≤ F.card := card_pos.mpr hq
 have h3 := card_le_card hf
 have h4 : 2 ≤ (S \ A).card := by obtain ⟨m,hm⟩ := h1; omega
 have h5 : 1 ≤ (F.card:ℝ) := by exact_mod_cast h2
 have h6 : 1 < ((S \ A).card:ℝ) := by exact_mod_cast (by omega : 1 < (S \ A).card)
 have h7 : ((S \ A).card:ℝ) ≤ S.card := by exact_mod_cast card_le_card sdiff_subset
 have h8 : 0 < (F.card:ℝ) := by linarith
 have h9 : 0 < ((S \ A).card:ℝ)-1 := by linarith
 have h10 : 0 < (S.card:ℝ)-1 := by linarith
 calc
  _ = ((keep S A).card:ℝ)*F.card*((((S \ A).card:ℝ)-F.card)/(((S \ A).card:ℝ)-1)) := by
   rw [← mul_div_assoc,eq_div_iff h9.ne']
   linarith only [m7 ha hf]
  _ ≤ ((keep S A).card:ℝ)*F.card*(((S.card:ℝ)-F.card)/((S.card:ℝ)-1)) :=
   mul_le_mul_of_nonneg_left (kj h5 h6 h7) (by positivity)
  _ = _ := by unfold z; field_simp
end ab.aw
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
 {T : Finset (V × V)} {m : cY V}
def d6 (G : SimpleGraph V) (S : Finset V) (v : V) (m : cY V) :=
 (slots G S v).filter (fun x => m x.1 x.2 ∉ free G S v x.1)
lemma sQ (h : i ∈ aE G S v) (m : cY V) :
  aK (d6 G S v m) i = jC (free G S v i) (m i) := by
 ext j
 simp only [aT,d6,mem_filter,dn,h,true_and,jC]
lemma uB (G : SimpleGraph V) (S : Finset V) (v : V) (m : cY V) :
  d6 G S v m ⊆ slots G S v := filter_subset _ _
lemma lC (hm : m ∈ aF G) (ht : T ∈ bP G S v m) :
  T ⊆ d6 G S v m := by
 obtain ⟨ht,⟨X,hx⟩⟩ := bj.mp ht
 obtain ⟨hu,hi⟩ := a0.mp ht
 obtain ⟨hx,hp⟩ := a4.mp hx
 rintro ⟨i,j⟩ hij
 have he := hu hij
 have h1 := (dn.mp he).2
 have hn : m i j ≠ j := ((c9.mp hm i).move _).mpr (k3 _ _ _ _ h1)
 refine mem_filter.mpr ⟨he,fun h => ?_⟩
 have hh : (i,m i j) ∈ bits X ∪ T := (hp (i,j)).mpr (mem_union_right _ hij)
 rcases mem_union.mp hh with h2|h2
 ·exact (mem_sdiff.mp h).2 (hx.sub i (aN.mp h2))
 ·exact hn (congrArg Prod.snd (hi h2 hij rfl))
def values (G : SimpleGraph V) (S : Finset V) (v : V) (t : ℝ) (x : V × V) :=
 t / (q G S v x.1:ℝ)
def ob (G : SimpleGraph V) (S : Finset V) (v i : V) (p : V → V) (t : ℝ) :=
 √(1+cH (free G S v i) p*(t/q G S v i)^2)
lemma ve (h : i ∈ aE G S v) (m : cY V) (t : ℝ) :
  bl.loc Prod.fst (d6 G S v m) (values G S v t) i = ob G S v i (m i) t := by
 have h1 (x : V × V) (hx : x ∈ (d6 G S v m).filter (fun x => x.1=i)) :
   values G S v t x ^ 2 = (t/q G S v i)^2 := by
  rw [values,(mem_filter.mp hx).2]
 rw [bl.loc,sum_congr rfl h1,sum_const,nsmul_eq_mul,dx,sQ h,ob,cH]
lemma wV (h : i ∉ aE G S v) (m : cY V) (w : V × V → ℝ) :
  bl.loc Prod.fst (d6 G S v m) w i = 1 := by
 have hx : (d6 G S v m).filter (fun x => x.1 = i) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ hu
  obtain ⟨hu,ha⟩ := mem_filter.mp hu
  change a = i at ha
  subst a
  exact h (dn.mp (uB _ _ _ _ hu)).1
 rw [bl.loc,hx,sum_empty,add_zero,sqrt_one]
lemma kX (hm : m ∈ aF G) (S : Finset V) (v : V) {t : ℝ} (ht : 0 ≤ t) :
  bl.mass (bP G S v m) (values G S v t) ≤
  ∏ i ∈ aE G S v, ob G S v i (m i) t := by
 refine (bl.qi (valid hm S v) (fun _ h => lC hm h)
  (show ∀ x ∈ d6 G S v m, 0 ≤ values G S v t x from fun _ _ => by unfold values; positivity)).trans_eq ?_
 rw [bl.bound,← prod_subset (subset_univ (aE G S v)) (fun i _ hi => wV hi m (values G S v t))]
 exact prod_congr rfl fun _ hi => ve hi _ _
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {m : cY V}
def kd (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) (x : ℝ) :=
 (∏ i ∈ bW T, 1/(q G S v i:ℝ)) * (sin x^(deg G v-T.card)*|cos x|^T.card)
def cy (G : SimpleGraph V) (S : Finset V) (v : V) (m : cY V) (x : ℝ) :=
 ∑ T ∈ bP G S v m, kd G S v T x
lemma my (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) :
  Continuous (kd G S v T) := by unfold kd; fun_prop
lemma gp (G : SimpleGraph V) (S : Finset V) (v : V) (m : cY V) :
  Continuous (cy G S v m) :=
 continuous_finsetSum _ fun _ _ => my _ _ _ _
lemma kg (he : ag G) (hm : m ∈ aF G) (S : Finset V) (v : V) :
  Angle.mean (cy G S v m) = Angle.H (deg G v)*bR G S v m := by
 unfold cy
 rw [Angle.gV _ _ (fun _ => my _ _ _ _),bR,mul_sum]
 refine sum_congr rfl fun T ht => ?_
 have h := oH (he v) (lX hm ht) (mn (bj.mp ht).1)
 unfold kd dV
 rw [Angle.cP,← h]
 ring
def slope (x : ℝ) := |cos x|/sin x
lemma tU {x : ℝ} (hx : x ∈ Set.Ioo 0 π) : 0 ≤ slope x :=
 div_nonneg (abs_nonneg _) (sin_pos_of_mem_Ioo hx).le
lemma u9 (G : SimpleGraph V) (S : Finset V) (v : V) (m : cY V) {x : ℝ}
  (hx : x ∈ Set.Ioo 0 π) :
  cy G S v m x = sin x ^ deg G v *
   bl.mass (bP G S v m) (values G S v (slope x)) := by
 have hp := sin_pos_of_mem_Ioo hx
 rw [cy,bl.mass,mul_sum]
 refine sum_congr rfl fun T ht => ?_
 have hu := (bj.mp ht).1
 have hi := (a0.mp hu).2
 have hw : (∏ p ∈ T, values G S v (slope x) p) =
   (slope x)^T.card * ∏ i ∈ bW T, 1/(q G S v i:ℝ) := by
  rw [bW,prod_image (show Set.InjOn Prod.fst (↑T : Set (V × V)) from hi),
   ← prod_const,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by rw [values,mul_one_div]
 rw [hw,kd,slope,div_pow,show sin x^(deg G v-T.card)=sin x^deg G v/sin x^T.card by
  rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (mn hu)]]
 ring
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
lemma pA {V W : Type} [Fintype V] (N : Finset V) (P : V → Finset W)
  (w : V → W → ℝ) (g : V → ℝ)
  (hn : ∀ i ∈ N, ∀ j ∈ P i, 0 ≤ w i j)
  (hb : ∀ i ∈ N, ∑ j ∈ P i, w i j ≤ (P i).card*g i) :
  ∑ m ∈ Fintype.piFinset P, ∏ i ∈ N, w i (m i) ≤
  (Fintype.piFinset P).card*∏ i ∈ N, g i := by
 let h := fun i j => if i ∈ N then w i j else (1:ℝ)
 let k := fun i => if i ∈ N then g i else (1:ℝ)
 have h1 (m : V → W) : (∏ i ∈ N, w i (m i)) = ∏ i, h i (m i) := by
  have he := prod_filter (s:=univ) (fun i => i ∈ N) (fun i => w i (m i))
  have hh : univ.filter (fun i => i ∈ N) = N := by ext; simp
  rw [hh] at he
  exact he
 have h2 : (∏ i ∈ N, g i) = ∏ i, k i := by
  have he := prod_filter (s:=univ) (fun i => i ∈ N) g
  have hh : univ.filter (fun i => i ∈ N) = N := by ext; simp
  rw [hh] at he
  exact he
 simp_rw [h1]
 rw [← prod_univ_sum P h,Fintype.card_piFinset,Nat.cast_prod,h2,← prod_mul_distrib]
 apply prod_le_prod
 ·intro i _
  apply sum_nonneg
  intro j hj
  by_cases hi : i ∈ N
  ·simpa [h,hi] using hn i hi j hj
  ·simp [h,hi]
 ·intro i _
  by_cases hi : i ∈ N
  ·simpa [h,k,hi] using hb i hi
  ·simp [h,k,hi]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
lemma integrate (he : ag G) {K : ℝ → ℝ} (hk : Continuous K)
  (hb : ∀ Y ∈ bn G (S.erase v), ∀ x ∈ Set.Ioo 0 π,
    ∑ m ∈ used G Y, cy G S v m x ≤ (used G Y).card*K x) :
  Angle.H (deg G v)*F G S ≤ F G (S.erase v)*Angle.mean K := by
 have h (Y : aP V) (hy : Y ∈ bn G (S.erase v)) :
   ∑ m ∈ used G Y, Angle.H (deg G v)*bR G S v m ≤
    ∑ _m ∈ used G Y, Angle.mean K := by
  have hc : Continuous (fun x => ∑ m ∈ used G Y, cy G S v m x) :=
   continuous_finsetSum _ fun _ _ => gp _ _ _ _
  have hi := Angle.c5 hc (by fun_prop) (hb Y hy)
  rw [Angle.gV _ _ (fun _ => gp _ _ _ _),Angle.cP] at hi
  have hf (m : cY V) (hm : m ∈ used G Y) := kg he (jZ.mp hm).1 S v
  rw [sum_congr rfl hf] at hi
  rw [sum_const,nsmul_eq_mul]
  exact hi
 have hl := sum_le_sum h
 rw [← eD G (S.erase v) (fun m => Angle.H (deg G v)*bR G S v m),
  ← eD G (S.erase v) (fun _ => Angle.mean K)] at hl
 have h1 (m : cY V) : b3 G (S.erase v) m * (Angle.H (deg G v) * bR G S v m) =
   Angle.H (deg G v)*(b3 G (S.erase v) m*bR G S v m) := by ring
 simp_rw [h1] at hl
 rw [← mul_sum,← vo he,← sum_mul] at hl
 rw [F,F,← mul_div_assoc,div_mul_eq_mul_div]
 exact div_le_div_of_nonneg_right hl (by positivity)
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
lemma qU {A : Type} {P : Finset A} {f : A → ℝ} {b : ℝ} (hb : 0 < b)
  (hh : ∑ x ∈ P, (f x)^2 ≤ P.card*b^2) : ∑ x ∈ P, f x ≤ P.card*b := by
 have hl : ∑ x ∈ P, 2*b*f x ≤ ∑ x ∈ P, ((f x)^2+b^2) :=
  sum_le_sum (fun x _ => by linarith only [sq_nonneg (f x-b)])
 rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hl
 apply le_of_mul_le_mul_left _ hb
 linarith only [hh,hl]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
 {Y : aP V} {x : ℝ}
def bo (G : SimpleGraph V) (S : Finset V) (v i : V) :=
 aw.z (deg G i) (q G S v i)
def vz (G : SimpleGraph V) (S : Finset V) (v i : V) (x : ℝ) (p : V → V) :=
 sin x * ob G S v i p (slope x)
lemma wX (G : SimpleGraph V) (S : Finset V) (v i : V) (hx : x ∈ Set.Ioo 0 π)
  (p : V → V) : 0 ≤ vz G S v i x p :=
 mul_nonneg (sin_pos_of_mem_Ioo hx).le (sqrt_nonneg _)
lemma dU (h : i ∈ aE G S v) : 0 ≤ bo G S v i :=
 aw.z_nn (q_le _ _ _ _) (q_pos h)
lemma wU (G : SimpleGraph V) (S : Finset V) (v i : V) (hx : x ∈ Set.Ioo 0 π)
  (p : V → V) :
  vz G S v i x p ^ 2 =
   sin x^2 + cH (free G S v i) p * (cos x/q G S v i)^2 := by
 have hp := sin_pos_of_mem_Ioo hx
 have hh := rb (free G S v i) p
 rw [vz,mul_pow,ob,sq_sqrt (by positivity),slope,div_pow,div_pow,sq_abs,div_pow]
 field_simp
lemma jV (hy : ax G (S.erase v) Y) (i : V) :
  free G S v i ⊆ bk G i \ Y i := by
 intro j hj
 obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
 exact mem_sdiff.mpr ⟨h1,fun h => h2 (hy.sub i h)⟩
lemma nV (hy : ax G (S.erase v) Y) (h : i ∈ aE G S v) :
  ∑ p ∈ keep (bk G i) (Y i), cH (free G S v i) p ≤
   (keep (bk G i) (Y i)).card * (q G S v i:ℝ)^2*bo G S v i :=
 conditional (hy.es i) (jV hy i) ⟨v,u5 h⟩
lemma o4 (hy : ax G (S.erase v) Y) (h : i ∈ aE G S v)
  (hx : x ∈ Set.Ioo 0 π) :
  ∑ p ∈ keep (bk G i) (Y i), vz G S v i x p ≤
   (keep (bk G i) (Y i)).card * Angle.rad (bo G S v i) x := by
 have hz := dU h
 have hp := sin_pos_of_mem_Ioo hx
 have hq : 0 < (q G S v i : ℝ) := by exact_mod_cast q_pos h
 apply qU (by unfold Angle.rad; positivity)
 simp_rw [wU _ _ _ _ hx]
 rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,Angle.rad,sq_sqrt (by positivity)]
 have hm := mul_le_mul_of_nonneg_right (nV hy h) (sq_nonneg (cos x/q G S v i))
 field_simp at hm ⊢
 linarith only [hm]
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {v : V} {m : cY V} {x : ℝ}
def f5 (G : SimpleGraph V) (S : Finset V) (v : V) (g : V → ℝ → ℝ) (x : ℝ) :=
 sin x^(deg G v-size G S v) * ∏ i ∈ aE G S v, g i x
lemma p4 (hm : m ∈ aF G) (S : Finset V) (v : V) (hx : x ∈ Set.Ioo 0 π) :
  cy G S v m x ≤ sin x^(deg G v-size G S v) *
   ∏ i ∈ aE G S v, vz G S v i x (m i) := by
 have hp := sin_pos_of_mem_Ioo hx
 rw [u9 _ _ _ _ hx]
 refine (mul_le_mul_of_nonneg_left (kX hm S v (tU hx))
  (pow_nonneg hp.le _)).trans_eq ?_
 simp only [vz]
 rw [prod_mul_distrib,prod_const,← mul_assoc,← pow_add,show (aE G S v).card=size G S v from rfl,
  Nat.sub_add_cancel (size_le G S v)]
lemma nE (he : ag G) {g : V → ℝ → ℝ}
  (hc : ∀ i ∈ aE G S v, Continuous (g i))
  (hb : ∀ Y, ax G (S.erase v) Y → ∀ i ∈ aE G S v, ∀ x ∈ Set.Ioo 0 π,
    ∑ p ∈ keep (bk G i) (Y i), vz G S v i x p ≤
     (keep (bk G i) (Y i)).card * g i x) :
  Angle.H (deg G v)*F G S ≤ F G (S.erase v)*Angle.mean (f5 G S v g) := by
 refine integrate he (Continuous.mul (by fun_prop) (continuous_finsetProd _ hc)) ?_
 intro Y hy x hx
 have hv := ay.mp hy
 have hp := sin_pos_of_mem_Ioo hx
 let c := sin x^(deg G v-size G S v)
 calc
  _ ≤ ∑ m ∈ used G Y, c*∏ i ∈ aE G S v, vz G S v i x (m i) :=
   sum_le_sum (fun m hm => p4 (jZ.mp hm).1 S v hx)
  _ = c*∑ m ∈ used G Y, ∏ i ∈ aE G S v, vz G S v i x (m i) := by rw [mul_sum]
  _ ≤ c*((used G Y).card*∏ i ∈ aE G S v, g i x) := by
   apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le _)
   exact pA _ (fun i => keep (bk G i) (Y i)) (fun i => vz G S v i x)
    (fun i => g i x) (fun i _ p _ => wX _ _ _ _ hx p) (fun i hi => hb Y hv i hi x hx)
  _ = _ := by rw [f5]; exact mul_left_comm _ _ _
lemma basic (he : ag G) (S : Finset V) (v : V) :
  Angle.H (deg G v)*F G S ≤ F G (S.erase v)*
   Angle.mean (f5 G S v (fun i => Angle.rad (bo G S v i))) :=
 nE he (fun _ _ => Angle.px _) (fun _ hy _ hi _ hx => o4 hy hi hx)
end ab.an
namespace ab.Angle
open Real Finset
open scoped Classical
variable {ι : Type} {N : Finset ι} {z : ι → ℝ} {p : ℝ}
lemma t4 (hp : 0 < p) (hz : ∀ i ∈ N, 0 < z i)
  (h : (N.card:ℝ)*log p = ∑ i ∈ N, log (z i)) :
  (N.card:ℝ)*p ≤ ∑ i ∈ N, z i := by
 have hh (i : ι) (hi : i ∈ N) :
   p*(log (z i)-log p) ≤ z i - p := by
  have hu := log_le_sub_one_of_pos (div_pos (hz i hi) hp)
  rw [log_div (hz _ hi).ne' hp.ne',div_sub_one hp.ne',le_div_iff₀ hp] at hu
  linarith only [hu]
 have he := sum_le_sum hh
 rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
  ← h,sub_self,mul_zero] at he
 exact sub_nonneg.mp he
lemma rK {w : ℝ} {a M : ι → ℝ} (hn : N.Nonempty)
  (hw : 0 < w) (ha : ∀ i ∈ N, 0 < a i) (hm : ∀ i ∈ N, 0 < M i) :
  (N.card:ℝ)*((w*∏ i ∈ N, a i)/exp ((∑ i ∈ N, log (M i))/N.card)) ≤
  ∑ i ∈ N, (w*a i^N.card)/(M i) := by
 have ht : 0 < (N.card:ℝ) := by exact_mod_cast card_pos.mpr hn
 have hp := prod_pos ha
 refine t4 (by positivity) (fun i hi => div_pos (mul_pos hw (pow_pos (ha i hi) _)) (hm _ hi)) ?_
 have h (i : ι) (hi : i ∈ N) :
   log (w*a i^N.card/M i) = log w+(N.card:ℝ)*log (a i)-log (M i) := by
  rw [log_div (mul_pos hw (pow_pos (ha i hi) _)).ne' (hm i hi).ne',
   log_mul hw.ne' (pow_pos (ha i hi) _).ne',log_pow]
 rw [log_div (by positivity) (by positivity),log_exp,log_mul hw.ne' hp.ne',
  log_prod (fun i hi => (ha i hi).ne'),sum_congr rfl h,sum_sub_distrib,
  sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
 field_simp
lemma pW {f : ℝ → ℝ} (c : ℝ) :
  mean (fun x => f x / c) = mean f / c := by
 simp only [div_eq_inv_mul,cP]
lemma holder {w : ℝ → ℝ} {f : ι → ℝ → ℝ} (hn : N.Nonempty)
  (hc : Continuous w) (hw : ∀ x ∈ Set.Ioo 0 π, 0 < w x)
  (hf : ∀ i, Continuous (f i))
  (hp : ∀ i ∈ N, ∀ x ∈ Set.Ioo 0 π, 0 < f i x)
  (hm : ∀ i ∈ N, 0 < oJ w (f i) N.card) :
  mean (fun x => w x * ∏ i ∈ N, f i x) ≤
   exp ((∑ i ∈ N, log (oJ w (f i) N.card))/N.card) := by
 let M (i : ι) := oJ w (f i) N.card
 let b := exp ((∑ i ∈ N, log (M i))/N.card)
 have hb : 0 < b := exp_pos _
 have ht : 0 < (N.card:ℝ) := by exact_mod_cast card_pos.mpr hn
 have hh (i : ι) :
   Continuous (fun x => w x*(f i x)^N.card / M i) :=
  (hc.mul ((hf i).pow _)).div_const _
 have hu : Continuous (fun x => (N.card:ℝ)*((w x*∏ i ∈ N, f i x)/b)) :=
  continuous_const.mul ((hc.mul (continuous_finsetProd _ (fun i _ => hf i))).div_const _)
 have h := c5 hu (continuous_finsetSum _ (fun i _ => hh i))
  (fun x hx => rK hn (hw x hx) (fun i hi => hp i hi x hx) hm)
 rw [cP,pW,gV _ _ hh] at h
 have h1 (i : ι) (hi : i ∈ N) : mean (fun x => w x*(f i x)^N.card/M i) = 1 := by
  rw [pW]
  exact div_self (hm i hi).ne'
 rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one] at h
 exact (div_le_one hb).mp (le_of_mul_le_mul_left (by simpa only [mul_one] using h) ht)
end ab.Angle
namespace ab.an
open Real Finset aw
open scoped Classical
open ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S N : Finset V} {v i : V}
lemma m3 (he : ag G) {L : ℝ}
  (h : H (deg G v)*F G S ≤ F G (S.erase v)*L) :
  b0 G S v + log (H (deg G v)) ≤ log L := by
 have h1 := dP (deg G v)
 have h2 := fq he S
 have h3 := fq he (S.erase v)
 have h4 := pos_of_mul_pos_right ((mul_pos h1 h2).trans_le h) h3.le
 have hh := log_le_log (mul_pos h1 h2) h
 rw [log_mul h1.ne' h2.ne',log_mul h3.ne' h4.ne'] at hh
 rw [b0]
 linarith only [hh]
lemma fy (he : ag G) (hi : i ∈ aE G S v)
  (hf : Full G S i) : bo G S v i = 1 := by
 have h1 := uq hi
 have h2 := size_pos hi
 unfold Full at hf
 obtain ⟨k,hk⟩ := he i
 have h3 : q G S v i = 1 := by omega
 have hp : 1 < (deg G i:ℝ) := by exact_mod_cast (by omega : 1 < deg G i)
 rw [bo,h3,aw.z,Nat.cast_one,one_mul,div_self (by linarith)]
lemma en {a : ℕ} (hi : i ∈ aE G S v) (hd : deg G i = a+1) :
  bo G S v i = Open.Z (a:ℝ) (size G S i) := by
 have h : (q G S v i:ℝ)+size G S i = (a:ℝ)+1+1 := by
  exact_mod_cast (uq hi).trans (congrArg Nat.succ hd)
 rw [bo,hd,aw.z,Open.Z,Nat.cast_succ,
  show (q G S v i:ℝ) = a+2-size G S i by linarith,
  show (a:ℝ)+1-(a+2-size G S i) = size G S i-1 by ring,add_sub_cancel_right,mul_comm]
lemma fb (he : ag G) (hs : N ⊆ aE G S v)
  (hf : ∀ i ∈ aE G S v, i ∉ N → Full G S i) :
  H (deg G v)*F G S ≤ F G (S.erase v)*
   mean (fun x => sin x^(deg G v-size G S v)*∏ i ∈ N, rad (bo G S v i) x) := by
 refine (basic he S v).trans_eq ?_
 congr 2
 funext x
 rw [f5]
 congr 1
 symm
 refine prod_subset hs (fun i hi hn => ?_)
 rw [fy he hi (hf i hi hn),rad,one_mul,sin_sq_add_cos_sq,sqrt_one]
lemma oI (he : ag G) (hs : N ⊆ aE G S v)
  (hf : ∀ i ∈ aE G S v, i ∉ N → Full G S i) (hn : N.Nonempty) :
  b0 G S v + log (H (deg G v)) ≤
   (∑ i ∈ N, log (bt (deg G v-size G S v+N.card) N.card (bo G S v i))) / N.card := by
 let w := fun x : ℝ => sin x^(deg G v-size G S v)
 let f := fun i => rad (bo G S v i)
 have hid (i : V) : oJ w (f i) N.card =
   bt (deg G v-size G S v+N.card) N.card (bo G S v i) := by
  unfold oJ bt kernel
  rw [Nat.add_sub_cancel]
  rfl
 have hh := holder (w:=w) (f:=f) hn (by unfold w; fun_prop)
  (fun _ hx => pow_pos (sin_pos_of_mem_Ioo hx) _) (fun _ => px _)
  (fun _ hi x hx => (sin_pos_of_mem_Ioo hx).trans_le (qF (dU (hs hi)) x))
  (fun i hi => by rw [hid]; exact fJ (by omega) (dU (hs hi)))
 simp_rw [hid] at hh
 have hu := m3 he ((fb he hs hf).trans
  (mul_le_mul_of_nonneg_left hh (fq he _).le))
 rwa [log_exp] at hu
lemma lg (he : ag G) (h : Full G S v)
  (hf : ∀ i ∈ aE G S v, Full G S i) : b0 G S v + log (H (deg G v)) ≤ 0 := by
 have h1 := m3 he (fb (N:=∅) he (empty_subset _) (fun i hi _ => hf i hi))
 simpa only [show size G S v = deg G v from h,Nat.sub_self,pow_zero,prod_empty,one_mul,
  gs,log_one] using h1
end ab.an
namespace ab.Angle
open Real Finset
open scoped Classical
open aj
lemma u7 (k : ℕ) :
  2*log (H (k+1)) ≤ log (H k)+log (H (k+2)) := by
 have h := s3 (ts continuous_sin (fun _ => le_rfl)) k
 simpa only [oJ,one,one_mul,H] using h
lemma ta {u : ℕ → ℝ} (hc : ∀ j, 2*u (j+1) ≤ u j+u (j+2))
  {a b i : ℕ} (ha : u a < 0) (hb : u b ≤ 0) (hl : a ≤ i) (hr : i < b) : u i < 0 := by
 have up : ∀ j, a ≤ j → 0 ≤ u j → u j < u (j+1) := by
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact fun h => (ha.not_ge h).elim
  | succ j _ ih =>
   intro h
   have h0 : u j < u (j+1) := by
    rcases lt_or_ge (u j) 0 with h1|h1
    ·exact h1.trans_le h
    ·exact ih h1
   linarith only [hc j,h0]
 by_contra! hp
 have h : ∀ j, i+1 ≤ j → 0 < u j := by
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact hp.trans_lt (up i hl hp)
  | succ j h ih => exact ih.trans (up j (by omega) ih.le)
 exact hb.not_gt (h b hr)
lemma va {d n : ℕ} (hd : 4 ≤ d) (he : Even d) (hn : 1 ≤ n) (hu : n < d) :
  log (H (d-n)) - log (H d) < n*beta (d-2) := by
 let u := fun j : ℕ => log (H j)-log (H d)-((d:ℝ)-j)*beta (d-2)
 have hc (j : ℕ) : 2*u (j+1) ≤ u j+u (j+2) := by
  unfold u
  push_cast
  linarith only [u7 j]
 have h1 : log (H 1) = -2 * (log (π/2)/2) := by
  rw [wC,log_div (by norm_num) pi_pos.ne',log_div pi_pos.ne' (by norm_num)]
  ring
 have ha : u 1 < 0 := by
  dsimp only [u]
  rw [h1,Nat.cast_one,← _root_.ab.aL.mh he]
  exact sub_neg.mpr (oX hd he).iC
 have hh := ta hc ha (show u d ≤ 0 by simp [u])
  (by omega : 1 ≤ d-n) (by omega)
 unfold u at hh
 rw [Nat.cast_sub hu.le,sub_sub_cancel] at hh
 exact sub_neg.mp hh
end ab.Angle
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
lemma nW (h : ¬Full G S v) : size G S v < deg G v :=
 lt_of_le_of_ne (size_le _ _ _) h
lemma da (he : ag G) (hi : i ∈ aE G S v) : 2 ≤ deg G i := by
 have h := size_pos hi
 have h1 := size_le G S i
 obtain ⟨k,hk⟩ := he i
 omega
lemma gI (h : Full G S i) : coeff G S i = beta (deg G i) := by
 unfold Full at h
 rw [coeff,fv,if_pos h]
lemma k8 (h : ¬Full G S i) :
  coeff G S i = Open.step (↑(deg G i-1:ℕ)) (size G S i) := by
 unfold Full at h
 rw [coeff,fv,if_neg h]
lemma os {d n : ℕ} : bt d n 1 = H (d-n) := by
 unfold bt H
 congr 1
 funext x
 simp only [ab.Angle.kernel,one_mul,sin_sq_add_cos_sq,sqrt_one,one_pow,mul_one]
def bg (G : SimpleGraph V) (S : Finset V) (v i : V) :=
 log (bt (deg G v) (size G S v) (bo G S v i)/H (deg G v))/size G S v
lemma ji (he : ag G) (hv : ¬Full G S v) (hi : i ∈ aE G S v)
  (hf : Full G S i) (hd : size G S i ≤ size G S v) :
  bg G S v i < coeff G S i := by
 have h1 := da he hi
 have h2 := nW hv
 have h3 := he v
 have h4 := he i
 have hl : deg G i ≤ deg G v-2 ∧ 4 ≤ deg G v := by
  obtain ⟨a,ha⟩ := h3
  obtain ⟨b,hb⟩ := h4
  unfold Full at hf
  omega
 have hn : 1 ≤ size G S v := by unfold Full at hf; omega
 have hp : 0 < (size G S v:ℝ) := by exact_mod_cast hn
 have hh := ix h1 hl.1 h4 (d1 hl.2 h3).2
 rw [bg,fy he hi hf,os,
  log_div (dP _).ne' (dP _).ne',gI hf,div_lt_iff₀ hp]
 linarith only [va hl.2 h3 hn h2,mul_le_mul_of_nonneg_left hh hp.le]
lemma er (he : ag G) (hv : ¬Full G S v) (hi : i ∈ aE G S v)
  (hd : size G S i ≤ size G S v) :
  let b := term ao (deg G v) (size G S v)/size G S v + coeff G S i
  bg G S v i ≤ b ∧ (2 ≤ size G S v → bg G S v i < b) := by
 have h1 := da he hi
 have h2 := nW hv
 have h3 := size_pos hi
 have h4 : size G S v ≤ deg G v-1 := by omega
 dsimp only
 have hv' : size G S v ≠ deg G v := hv
 rw [term,if_neg hv']
 by_cases hf : Full G S i
 ·have hn : 0 ≤ Open.iY (↑(deg G v-1:ℕ)) (size G S v)/size G S v :=
   div_nonneg (Open.qE (by exact_mod_cast h4)) (by positivity)
  have hu := ji he hv hi hf hd
  exact ⟨by linarith,fun _ => by linarith⟩
 ·have hi' : size G S i ≤ deg G i - 1 := by have := nW hf; omega
  have hd' : deg G v - 1+1 = deg G v := by omega
  have hq := en hi (show deg G i = deg G i-1+1 by omega)
  have h := (comparison h3 hd h4 hi').1
  rw [hd'] at h
  rw [bg,hq,k8 hf]
  refine ⟨h,fun hn => ?_⟩
  have h' := ia h3 hd h4 hi' hn
  rwa [hd'] at h'
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma mr (he : ag G) (S : Finset V) (v : V) :
  b0 G S v ≤ ∑ i ∈ aE G S v, bg G S v i := by
 by_cases hn : (aE G S v).Nonempty
 ·have h1 := oI he (Subset.refl (aE G S v)) (fun _ hi hn' => (hn' hi).elim) hn
  have h2 : (0:ℝ) < size G S v := by exact_mod_cast card_pos.mpr hn
  have h3 : deg G v - size G S v + (aE G S v).card = deg G v :=
   Nat.sub_add_cancel (size_le _ _ _)
  rw [h3] at h1
  have hh (i) (hi : i ∈ aE G S v) : bg G S v i =
    (log (bt (deg G v) (size G S v) (bo G S v i))-log (H (deg G v))) /
          size G S v := by
   rw [bg,log_div (fJ (size_le _ _ _) (dU hi)).ne' (dP _).ne']
  rw [sum_congr rfl hh, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul,sub_div]
  rw [show (aE G S v).card = size G S v from rfl] at *
  rw [mul_div_cancel_left₀ _ h2.ne']
  linarith only [h1]
 ·have h1 := not_nonempty_iff_eq_empty.mp hn
  have ht := m3 he (fb (G:=G) (S:=S) (v:=v) (N:=∅) he
   (empty_subset _) (fun i hi => by simp [h1] at hi))
  simp only [size,h1,card_empty,Nat.sub_zero,prod_empty,mul_one] at ht
  rw [h1,sum_empty]
  change b0 G S v + log (H (deg G v)) ≤ log (H (deg G v)) at ht
  linarith only [ht]
lemma sU (he : ag G) (hp : c4 G p) (hv : v ∈ S)
  (ho : ¬Full G S v) (hd : ∀ i ∈ aE G S v, size G S i ≤ size G S v) :
  0 ≤ jl G p S v ∧ (2 ≤ size G S v → 0 < jl G p S v) := by
 let t := term ao (deg G v) (size G S v)
 let f := fun i => t/size G S v + coeff G S i
 have hs : (∑ i ∈ aE G S v, f i) = t + ∑ i ∈ aE G S v, coeff G S i := by
  by_cases hn : size G S v = 0
  ·have hz : t = 0 := by
    have hm : size G S v ≠ deg G v := ho
    unfold t
    rw [term,if_neg hm,hn]
    simp only [Open.iY,Open.tot,range_zero,sum_empty,zero_div]
   simp [f,hz]
  ·have hp' : (size G S v:ℝ) ≠ 0 := by exact_mod_cast hn
   simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,
    show (aE G S v).card = size G S v from rfl, mul_div_cancel₀ _ hp']
 have h1 : (∑ i ∈ aE G S v, f i) - b0 G S v ≤ jl G p S v := by
  rw [hs]
  exact mV hp hv
 have h2 := mr he S v
 constructor
 ·have h3 := sum_le_sum (s:=aE G S v) (f:=bg G S v) (g:=f)
   (fun i hi => (er he ho hi (hd i hi)).1)
  linarith only [h1,h2,h3]
 ·intro hn
  have h3 := sum_lt_sum_of_nonempty (f:=bg G S v) (g:=f)
   (show (aE G S v).Nonempty from card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hn))
   (fun i hi => (er he ho hi (hd i hi)).2 hn)
  linarith only [h1,h2,h3]
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma vP (he : ag G) (hp : c4 G p) (hv : v ∈ S) (hf : Full G S v) :
  -alpha (deg G v) - (b0 G S v + log (H (deg G v))) +
   ∑ i ∈ aE G S v, (coeff G S i - beta (deg G v)) ≤ jl G p S v := by
 have h := mV hp hv
 have hn : (aE G S v).card = deg G v := hf
 unfold Full at hf
 rw [term, if_pos hf, ao, aL.mh (he v)] at h
 rw [alpha,sum_sub_distrib,sum_const,nsmul_eq_mul,hn]
 linarith only [h]
lemma pD (he : ag G) (hi : i ∈ aE G S v)
  (hf : Full G S i) (hd : deg G i ≤ deg G v) :
  0 ≤ coeff G S i - beta (deg G v) := by
 rw [gI hf]
 exact sub_nonneg.mpr (ix (da he hi) hd (he i) (he v))
lemma oL (he : ag G) (hp : c4 G p) (hv : v ∈ S)
  (hf : Full G S v) {N : Finset V} (hs : N ⊆ aE G S v)
  (hm : ∀ i ∈ aE G S v, i ∉ N → Full G S i ∧ deg G i ≤ deg G v) :
  -alpha (deg G v) - (b0 G S v + log (H (deg G v))) +
   ∑ i ∈ N, (coeff G S i - beta (deg G v)) ≤ jl G p S v := by
 refine le_trans (add_le_add le_rfl ?_) (vP he hp hv hf)
 exact sum_le_sum_of_subset_of_nonneg hs
  (fun i hi hn => pD he hi (hm i hi hn).1 (hm i hi hn).2)
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def Clean (G : SimpleGraph V) (S : Finset V) (u : V) :=
 ∀ i ∈ aE G S u, Full G S i ∧ deg G i ≤ deg G u
end ab.an
noncomputable section
open Finset
open scoped Classical
namespace ab
section
variable (m : ℕ)
abbrev jb (m : ℕ) := Fin (m+m+1)
def kn : Finset (jb m) := Ioc 0 ⟨m, by omega⟩
@[simp] lemma tq : (kn m).card = m := by simp [kn, Fin.card_Ioc]
lemma gR (x : jb m) : x ∈ kn m ↔ 0 < x.val ∧ x.val ≤ m := by
 rw [kn, mem_Ioc]
 rfl
lemma la (x : jb m) (h : x ∈ kn m) : -x ∉ kn m := by
 have hx : x ≠ 0 := (mem_Ioc.mp h).1.ne'
 rw [gR] at h
 rw [gR, Fin.val_neg, if_neg hx]
 omega
lemma rZ (x : jb m) (hx : x ≠ 0) : x ∈ kn m ∨ -x ∈ kn m := by
 have ht : x.val ≠ 0 := fun h => hx (Fin.ext h)
 rw [gR, gR, Fin.val_neg, if_neg hx]
 omega
def eJ (i : jb m) : Finset (jb m) := (kn m).image (fun x => x+i)
@[simp] lemma dA (i j : jb m) : j ∈ eJ m i ↔ j-i ∈ kn m := by
 simp only [eJ,mem_image]
 constructor
 ·rintro ⟨x,hx,rfl⟩
  simpa
 ·intro h
  exact ⟨_,h,sub_add_cancel _ _⟩
lemma jT : av (K (m+m+1)) (eJ m) := by
 refine ⟨?_,?_⟩
 ·intro i j
  rw [K, SimpleGraph.top_adj, dA, dA, ← neg_sub j i]
  constructor
  ·exact fun h => rZ m _ (sub_ne_zero.mpr h.symm)
  ·rintro h rfl
   simp [kn] at h
 ·intro i j
  rw [dA,dA,← neg_sub j i]
  exact la m _
lemma oy (i : jb m) : (eJ m i).card = m := by
 exact (card_image_of_injective _ (add_left_injective i)).trans (tq m)
def uH : EO (K (m+m+1)) :=
 ⟨eJ m, jT m, fun i => by rw [oy, xt]; omega⟩
lemma n4 : 1 ≤ ar (m+m+1) := by
 rw [ar, cI]
 exact Fintype.card_pos_iff.mpr ⟨uH m⟩
end
end ab
end
noncomputable section
open Finset
open scoped Classical
namespace ab
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s : V → Prop}
abbrev part (G : SimpleGraph V) (s : V → Prop) : SimpleGraph {x // s x} :=
 G.induce {x | s x}
def bh (G : SimpleGraph V) (s : V → Prop) : Prop :=
 ∀ ⦃i j⦄, G.Adj i j → s i → s j
namespace bh
variable (h : bh G s)
omit [Fintype V] in
lemma comp (h : bh G s) : bh G (fun i => ¬s i) :=
 fun _ _ he hn ht => hn (h he.symm ht)
variable [DecidablePred s]
def inc (h : bh G s) : Inclusion (part G s) G :=
 ⟨Subtype.val, Subtype.val_injective, fun _ _ => Iff.rfl, fun i j e => ⟨⟨j,h e i.property⟩,rfl⟩⟩
lemma oU (h : bh G s) (i : {i // s i}) :
  deg (part G s) i = deg G i :=
 h.inc.cK i
variable (a : EO (part G s)) (b : EO (part G fun i => ¬s i))
def aK (a : EO (part G s)) (b : EO (part G fun i => ¬s i)) (i : V) : Finset V :=
 if hi : s i then (a.val ⟨i,hi⟩).image Subtype.val
 else (b.val ⟨i,hi⟩).image Subtype.val
lemma fK {i j : V} (hi : s i) (hj : s j) :
  j ∈ aK a b i ↔ (⟨j,hj⟩ : Subtype s) ∈ a.val ⟨i,hi⟩ := by
 rw [aK, dif_pos hi]
 rw [mem_image]
 constructor
 ·rintro ⟨x,hx,rfl⟩
  exact hx
 ·intro z; exact ⟨⟨j,hj⟩,z,rfl⟩
lemma eK {i j : V} (hi : ¬s i) (hj : ¬s j) :
  j ∈ aK a b i ↔ (⟨j,hj⟩ : {x // ¬ s x}) ∈ b.val ⟨i,hi⟩ := by
 rw [aK, dif_neg hi]
 rw [mem_image]
 constructor
 ·rintro ⟨x,hx,rfl⟩
  exact hx
 ·intro z; exact ⟨⟨j,hj⟩,z,rfl⟩
lemma cR {i j : V} (hi : s i) (hj : ¬ s j) :
  j ∉ aK a b i ∧ i ∉ aK a b j := by
 rw [aK,aK,dif_pos hi,dif_neg hj]
 constructor
 ·intro z; obtain ⟨w,_,rfl⟩ := mem_image.mp z; exact hj w.property
 ·intro z; obtain ⟨w,_,rfl⟩ := mem_image.mp z; exact w.property hi
def join (h : bh G s) (a : EO (part G s)) (b : EO (part G fun i => ¬s i)) :
  EO G := by
 refine ⟨aK a b,⟨?_,?_⟩,?_⟩
 ·intro i j
  by_cases hi : s i <;> by_cases hj : s j
  ·rw [fK a b hi hj, fK a b hj hi]
   exact a.property.1.cover ⟨i,hi⟩ ⟨j,hj⟩
  ·have hz := cR a b hi hj
   exact iff_of_false (fun e => hj (h e hi)) (fun e => e.elim hz.1 hz.2)
  ·have hz := cR a b hj hi
   exact iff_of_false (fun e => hi (h e.symm hj)) (fun e => e.elim hz.2 hz.1)
  ·rw [eK a b hi hj, eK a b hj hi]
   exact b.property.1.cover ⟨i,hi⟩ ⟨j,hj⟩
 ·intro i j
  by_cases hi : s i <;> by_cases hj : s j
  ·rw [fK a b hi hj, fK a b hj hi]
   exact a.property.1.disjoint _ _
  ·exact fun z => ((cR a b hi hj).1 z).elim
  ·exact fun z => ((cR a b hj hi).2 z).elim
  ·rw [eK a b hi hj, eK a b hj hi]
   exact b.property.1.disjoint _ _
 ·intro i
  by_cases hi : s i
  ·rw [aK, dif_pos hi, card_image_of_injective _ Subtype.val_injective, a.property.2,
    h.oU]
  ·rw [aK, dif_neg hi, card_image_of_injective _ Subtype.val_injective, b.property.2]
   exact h.comp.oU ⟨i,hi⟩
def split (h : bh G s) :
  EO G ≃ EO (part G s) × EO (part G fun i => ¬s i) where
 toFun p := (h.inc.restrict p, h.comp.inc.restrict p)
 invFun x := h.join x.1 x.2
 left_inv p := by
  apply Subtype.ext
  funext i
  change aK _ _ i = p.val i
  by_cases hi : s i
  ·rw [aK,dif_pos hi]
   exact h.inc.ga ⟨i,hi⟩ _ (p.property.1.sub _)
  ·rw [aK,dif_neg hi]
   exact h.comp.inc.ga ⟨i,hi⟩ _ (p.property.1.sub _)
 right_inv x := by
  apply Prod.ext
  ·apply Subtype.ext
   funext i
   ext j
   exact (h.inc.mem_restrict _ i j).trans (fK _ _ i.property j.property)
  ·apply Subtype.ext
   funext i
   ext j
   exact (h.comp.inc.mem_restrict _ i j).trans (eK _ _ i.property j.property)
lemma lu (h : bh G s) :
  epsilon G = epsilon (part G s) * epsilon (part G fun i => ¬s i) := by
 simp only [cI, ← Fintype.card_prod]
 exact Fintype.card_congr h.split
end bh
end ab
end
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma nF (hf : Full G S v) : aE G S v = bk G v :=
 eq_of_subset_of_card_le (eH G S v) (le_of_eq hf.symm)
lemma gS (hf : Full G S v) (h : G.Adj v i) : i ∈ aE G S v := by
 rw [nF hf]
 exact aC.mpr h
def kY (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) : Prop :=
 ∃ T : Finset V, T.card < S.card ∧ bU G p T ≤ bU G p S ∧
  (S = univ → bU G p T < bU G p S)
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
omit [Fintype V] in
lemma propagate {s : V → Prop} (hc : G.Preconnected) (h : bh G s)
  (hv : s v) (i : V) : s i := by
 have hr := hc v i
 rw [SimpleGraph.reachable_iff_reflTransGen] at hr
 induction hr with
 | refl => exact hv
 | tail _ a ih => exact h a ih
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def tX (G : SimpleGraph V) (S : Finset V) (d : ℕ) (i : V) :=
 i ∈ S ∧ size G S i = d
variable {d : ℕ}
lemma uw (hf : Full G S v) (hv : tX G S d v) : deg G v = d :=
 Eq.trans (Eq.symm hf) hv.2
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def row (G : SimpleGraph V) (S B : Finset V) (i : V) := aE G S i \ B
@[simp] lemma aM {B : Finset V} :
  i ∈ row G S B v ↔ i ∈ aE G S v ∧ i ∉ B := mem_sdiff
structure Block (G : SimpleGraph V) (S B : Finset V) (d : ℕ) : Prop where
 members : B.Nonempty
 td : ∀ i ∈ B, tX G S d i
 full : ∀ i ∈ B, Full G S i
 kN : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → G.Adj i j
 dC : ∀ i ∈ B, ∀ j ∈ row G S B i, Full G S j ∧ deg G j < d
variable {B : Finset V} {d : ℕ}
namespace Block
lemma cK (h : Block G S B d) (hv : v ∈ B) : deg G v = d :=
 uw (h.full _ hv) (h.td _ hv)
lemma sub (h : Block G S B d) : B ⊆ S := fun _ hi => (h.td _ hi).1
lemma inside (h : Block G S B d) (hv : v ∈ B) :
  aE G S v ∩ B = B.erase v := by
 ext i
 rw [mem_inter,mem_erase]
 exact ⟨fun ⟨hi,hb⟩ => ⟨(ai.mp hi).2.2.ne',hb⟩,
  fun ⟨hn,hb⟩ => ⟨gS (h.full _ hv) (h.kN _ hv _ hb hn.symm),hb⟩⟩
lemma kW (h : Block G S B d) (hv : v ∈ B) :
  (row G S B v).card + B.card = d+1 := by
 have h1 := card_sdiff_add_card_inter (aE G S v) B
 rw [h.inside hv,card_erase_of_mem hv,show (aE G S v).card = d from (h.td _ hv).2] at h1
 have h2 := card_pos.mpr h.members
 rw [row]
 omega
end Block
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ}
namespace Block
lemma clean (h : Block G S B d) (hv : v ∈ B) : Clean G S v := by
 intro i hi
 rw [h.cK hv]
 by_cases hb : i ∈ B
 ·exact ⟨h.full _ hb,(h.cK hb).le⟩
 have hm := h.dC _ hv i (aM.mpr ⟨hi,hb⟩)
 exact ⟨hm.1,hm.2.le⟩
lemma even (h : Block G S B d) (he : ag G) : Even d := by
 obtain ⟨v,hv⟩ := h.members
 rw [← h.cK hv]
 exact he v
lemma vG (h : Block G S B d) (he : ag G) (hv : v ∈ B)
  (hi : i ∈ row G S B v) :
  2 ≤ deg G i ∧ deg G i ≤ d-2 ∧ 4 ≤ d := by
 have h1 := da he (aM.mp hi).1
 have h2 := (h.dC _ hv i hi).2
 obtain ⟨m,hm⟩ := h.even he
 obtain ⟨n,hn⟩ := he i
 omega
end Block
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ} {w : V}
namespace Block
variable (h : Block G S B d)
include h
lemma o1 (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
  v ∈ aE G S u := gS (h.full _ hu) (h.kN _ hu _ hv hne)
end Block
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def dj (d : ℕ) := dS d - log (H d)
def iM (d : ℕ) := rx d ≤ dS d
lemma qY {d : ℕ} (hd : d ≤ 12) : iM d := by
 simp [iM,rx,hd]
lemma p6 {d : ℕ} (he : Even d) (h : iM d) : ao d ≤ dj d := by
 rw [ao,aL.mh he,dj]
 exact sub_le_sub h le_rfl
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
structure aA (G : SimpleGraph V) (S B W : Finset V) (d : ℕ) : Prop
  extends Block G S B d where
 aK : ∀ i ∈ B, row G S B i = W
 cV : 3 ≤ W.card
namespace aA
variable (h : aA G S B W d)
include h
lemma total : W.card + B.card = d+1 := by
 obtain ⟨v,hv⟩ := h.members
 rw [← h.aK _ hv]
 exact h.toBlock.kW hv
lemma g4 (hv : v ∈ B) (hi : i ∈ W) : i ∈ aE G S v :=
 (aM.mp (show i ∈ row G S B v by rwa [h.aK _ hv])).1
lemma f8 : W ⊆ S := by
 obtain ⟨v,hv⟩ := h.members
 exact fun i hi => (ai.mp (h.g4 hv hi)).2.1
lemma mS (hi : i ∈ W) : i ∉ B := by
 obtain ⟨v,hv⟩ := h.members
 rw [← h.aK _ hv] at hi
 exact (aM.mp hi).2
lemma sep : Disjoint B W := disjoint_left.mpr fun _ hb hw => h.mS hw hb
lemma sub (hi : i ∈ W) : B ⊆ bk G i :=
 fun _ hv => aC.mpr (ai.mp (h.g4 hv hi)).2.2.symm
lemma bf (he : ag G) (hi : i ∈ W) :
  Full G S i ∧ B.card ≤ deg G i ∧ deg G i ≤ d-2 := by
 obtain ⟨v,hv⟩ := h.members
 have hm : i ∈ row G S B v := by rwa [h.aK _ hv]
 exact ⟨(h.dC _ hv _ hm).1,card_le_card (h.sub hi),(h.toBlock.vG he hv hm).2.1⟩
lemma j1 (hv : v ∈ B) :
  aE G S v = B.erase v ∪ W := by
 rw [← h.aK _ hv,← h.toBlock.inside hv,row]
 ext x
 simp only [mem_inter,mem_union,mem_sdiff]
 tauto
lemma bK (hv : v ∈ B) :
  insert v (bk G v) = B ∪ W := by
 rw [← nF (h.full _ hv),h.j1 hv,← insert_union,insert_erase hv]
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
lemma lV (h : i ∉ U) : aE G (S \ U) i = aE G S i \ U := by
 ext j
 simp [h]
 tauto
lemma mi (hf : Full G S i) (hs : U ⊆ aE G S i) :
  size G (S \ U) i = deg G i - U.card := by
 rw [size,lV (fun hi => cQ _ _ _ (hs hi)),card_sdiff_of_subset hs]
 exact congrArg (fun k => k-U.card) hf
namespace aA
variable (h : aA G S B W d)
include h
lemma after (hu : U ⊆ B) (hv : v ∈ B \ U) :
  aE G (S \ U) v = (B \ U).erase v ∪ W := by
 obtain ⟨hb,hn⟩ := mem_sdiff.mp hv
 rw [lV hn,h.j1 hb]
 ext i
 simp only [mem_sdiff,mem_union,mem_erase]
 have hx : i ∈ W → i ∉ U := fun hi hj => h.mS hi (hu hj)
 tauto
lemma changes (hu : U ⊆ B) (hv : v ∈ B \ U) :
  size G (S \ U) v = d - U.card := by
 obtain ⟨hb,hn⟩ := mem_sdiff.mp hv
 rw [← h.toBlock.cK hb]
 apply mi (h.full _ hb)
 intro i hi
 exact h.toBlock.o1 hb (hu hi) (fun e => hn (e.symm ▸ hi))
lemma pR (he : ag G) (hu : U ⊆ B) (hi : i ∈ W) :
  size G (S \ U) i = deg G i - U.card := by
 apply mi (h.bf he hi).1
 exact fun j hj => cv.mp (h.g4 (hu hj) hi)
lemma pg (he : ag G) (hp : c4 G p) (hv : v ∈ B) :
  -alpha d + (∑ i ∈ W, (beta (deg G i) - beta d)) ≤ jl G p S v := by
 have hl := oL he hp (h.toBlock.sub hv) (h.full _ hv) (N:=W)
  (fun _ hi => h.g4 hv hi) (fun i hi _ => h.toBlock.clean hv i hi)
 have hs := lg he (h.full _ hv) (fun i hi => (h.toBlock.clean hv i hi).1)
 rw [h.toBlock.cK hv] at hl hs
 have eq (i) (hi : i ∈ W) : coeff G S i - beta d = beta (deg G i) - beta d := by
  rw [gI (h.bf he hi).1]
 rw [sum_congr rfl eq] at hl
 linarith only [hl,hs]
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {d a j : ℕ}
def cW (a j : ℕ) := Open.Z (↑(a-1:ℕ)) (↑(a-j:ℕ))
lemma l1 (hj : 1 ≤ j) (ha : j < a) :
  cW a j = ((a:ℝ)-j-1)/(((a:ℝ)-1)*(j+1)) := by
 rw [cW,Open.Z,Nat.cast_sub ha.le,Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one,
  show (a:ℝ)-1+2-(a-j)=j+1 by ring]
lemma e4 (hj : 1 ≤ j) (ha : j < a) :
  0 ≤ cW a j ∧ cW a j < 1 := by
 have h1 : (1:ℝ) ≤ (↑(a-j:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ a-j)
 have h2 : (↑(a-j:ℕ):ℝ) ≤ (↑(a-1:ℕ):ℝ) := by exact_mod_cast (by omega : a-j ≤ a-1)
 exact ⟨Open.nI h1 h2,(Open.eG h1 h2).trans_lt (by norm_num)⟩
lemma v7 (ha : 2 ≤ a) (hd : a ≤ d) : 0 ≤ di d a := by
 have h1 : (2:ℝ) ≤ a := by exact_mod_cast ha
 exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hd))
  (mul_nonneg (by positivity) (by linarith))
lemma jS (hj : 1 ≤ j) (ha : j < a) (hd : a ≤ d) :
  (cW d j - cW a j)/(2*((d:ℝ)-1)) = di d a*(j:ℝ)/(j+1) := by
 have hp : (1:ℝ) < a := by exact_mod_cast (by omega : 1 < a)
 have hq : (1:ℝ) < d := by exact_mod_cast (by omega : 1 < d)
 have h1 := sub_pos.mpr hp
 have h2 := sub_pos.mpr hq
 rw [l1 hj (by omega : j < d),l1 hj ha,di]
 field_simp
 ring
lemma wI {x y : ℝ} (hx : 0 ≤ x) (hy : y < 1) (hh : x ≤ y) :
  (y-x)/2 ≤ Open.G y - Open.G x := by
 have hp := sub_pos.mpr (hh.trans_lt hy)
 have hm := (le_div_iff₀ hp).mpr (show (y-x)*(1-x) ≤ y-x by
  linarith only [mul_nonneg (sub_nonneg.mpr hh) hx])
 linarith only [hm.trans (Open.support hy (hh.trans_lt hy))]
lemma qW (hj : 1 ≤ j) (ha : j < a) (hd : a ≤ d) :
  di d a*(j:ℝ)/(j+1) ≤
   (Open.G (↑(d-j:ℕ)*cW d j/((d:ℝ)-1)) -
    Open.G (↑(d-j:ℕ)*cW a j/((d:ℝ)-1)))/(↑(d-j:ℕ):ℝ) := by
 obtain ⟨ha0,ha1⟩ := e4 hj ha
 obtain ⟨hd0,hd1⟩ := e4 hj (by omega : j < d)
 have hn : (1:ℝ) ≤ (↑(d-j:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ d-j)
 have hn0 : (0:ℝ) < (↑(d-j:ℕ):ℝ) := by linarith
 have hn1 : (↑(d-j:ℕ):ℝ) ≤ (d:ℝ)-1 := by
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ d)]
  exact_mod_cast (by omega : d-j ≤ d-1)
 have hp : 0 < (d:ℝ)-1 := hn0.trans_le hn1
 have hdiff : cW a j ≤ cW d j := by
  have hx := v7 (by omega : 2 ≤ a) hd
  have hz : 0 ≤ (cW d j - cW a j)/(2*((d:ℝ)-1)) := by
   rw [jS hj ha hd]
   positivity
  rw [le_div_iff₀ (by positivity),zero_mul] at hz
  exact sub_nonneg.mp hz
 have hu := (Open.eh hn hn1 hd0).trans_lt hd1
 have h := wI (show 0 ≤ (↑(d-j:ℕ):ℝ)*cW a j/((d:ℝ)-1) by positivity) hu
  (by gcongr)
 rw [← jS hj ha hd,le_div_iff₀ hn0]
 refine le_trans (le_of_eq ?_) h
 field_simp
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {d a j : ℕ}
lemma m8 (hj : 1 ≤ j) (ha : j < a) (hd : a ≤ d) :
  change a j - change d j + di d a*(j:ℝ)/(j+1) ≤
   cj d j / (↑(d-j:ℕ):ℝ) + change a j -
   log (bt d (d-j) (cW a j)/H d)/(↑(d-j:ℕ):ℝ) := by
 obtain ⟨h1,h2⟩ := e4 hj ha
 have hn : 1 ≤ d-j := by omega
 have h0 : (0:ℝ) < (↑(d-j:ℕ):ℝ) := by exact_mod_cast hn
 have hl := (mD hn (by omega : d-j < d) h1 h2).1
 have hh := Open.nq (D:=d-1) hn
 rw [show Open.Z (↑(d-1:ℕ)) (↑(d-j:ℕ)) = cW d j from rfl,
  ← dX d (by omega) hj,← i0 (by omega : 1 ≤ d) hj,
  Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at hh
 have hc := qW hj ha hd
 rw [sub_div] at hc
 linarith only [hc,hh,div_le_div_of_nonneg_right hl h0.le]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
lemma iV (hj : 1 ≤ j) (hv : deg G v = d)
  (hn : size G S v = d-j) (hi : i ∈ aE G S v)
  (hs : size G S i = deg G i-j) (hd : deg G i ≤ d) :
  change (deg G i) j - change d j + di d (deg G i)*(j:ℝ)/(j+1) ≤
   term ao (deg G v) (size G S v)/size G S v + coeff G S i - bg G S v i := by
 have hp := size_pos hi
 have ha : j < deg G i := by omega
 have ho : ¬Full G S i := by unfold Full; omega
 rw [bg,hv,hn,k8 ho,en (a:=deg G i-1) hi (by omega),hs,
  ← i0 (by omega : 1 ≤ deg G i) hj]
 exact m8 hj ha hd
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
def share (G : SimpleGraph V) (S : Finset V) (v i : V) :=
 term ao (deg G v) (size G S v)/size G S v + coeff G S i - bg G S v i
lemma sw (he : ag G) (hp : c4 G p) (hv : v ∈ S)
  (hn : 0 < size G S v) :
  (∑ i ∈ aE G S v, share G S v i) ≤ jl G p S v := by
 have h0 : (size G S v:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
 simp only [share,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
  show (aE G S v).card = size G S v from rfl,mul_div_cancel₀ _ h0]
 linarith only [mV hp hv,mr he S v]
namespace aA
variable (h : aA G S B W d)
include h
lemma pa (he : ag G) (hp : c4 G p) (hu : U ⊆ B) (hj : U.Nonempty)
  (hv : v ∈ B \ U) :
  (∑ i ∈ W, (Q d (U.card+1) (deg G i)-Q d U.card (deg G i))) ≤
    jl G p (S \ U) v := by
 have h1 := (mem_sdiff.mp hv).1
 have h2 := h.toBlock.cK h1
 have h3 := h.changes hu hv
 have h4 : v ∈ S \ U := mem_sdiff.mpr ⟨h.toBlock.sub h1,(mem_sdiff.mp hv).2⟩
 have hs : W ⊆ aE G (S \ U) v := by rw [h.after hu hv]; exact subset_union_right
 have hn : 0 < size G (S \ U) v :=
  lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 3) h.cV) (card_le_card hs)
 have hh := sw he hp h4 hn
 refine le_trans ?_ hh
 refine le_trans (b:=(∑ i ∈ W, share G (S \ U) v i)) (sum_le_sum ?_) ?_
 ·intro i hi
  obtain ⟨_,_,hl⟩ := h.bf he hi
  rw [uf,add_sub_cancel_left]
  exact iV (card_pos.mpr hj) h2 h3 (hs hi) (h.pR he hu hi)
   (hl.trans (Nat.sub_le _ _))
 ·apply sum_le_sum_of_subset_of_nonneg hs
  intro i hi ho
  have hi' := hi
  rw [h.after hu hv] at hi'
  have hm := (mem_erase.mp ((mem_union.mp hi').resolve_right ho)).2
  have hh' := h.toBlock.cK (mem_sdiff.mp hm).1
  have hb := iV (card_pos.mpr hj) h2 h3 hi
   ((h.changes hu hm).trans (by rw [hh'])) hh'.le
  rw [hh',all_eq] at hb
  exact hb
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
namespace aA
variable (h : aA G S B W d)
include h
lemma nb (he : ag G) (hp : c4 G p) (hu : U ⊆ B) (hn : U.Nonempty) :
  -alpha d + (∑ i ∈ W, Q d U.card (deg G i)) ≤ bU G p S - bU G p (S \ U) := by
 induction U using Finset.induction_on with
 | empty => exact (not_nonempty_empty hn).elim
 | @insert v U hv ih =>
  obtain ⟨hv',hu'⟩ := insert_subset_iff.mp hu
  have hd : 1 ≤ d := by have := h.total; have := h.cV; omega
  have hs : S \ insert v U = (S \ U).erase v := by
   ext i
   simp only [mem_sdiff,mem_insert,mem_erase]
   tauto
  rw [hs,card_insert_of_notMem hv]
  by_cases h0 : U.Nonempty
  ·have h1 := ih hu' h0
   have h2 := h.pa he hp hu' h0 (mem_sdiff.mpr ⟨hv',hv⟩)
   rw [sum_sub_distrib,jl] at h2
   linarith only [h1,h2]
  ·rw [not_nonempty_iff_eq_empty.mp h0,card_empty,sdiff_empty]
   have h1 (i) (hi : i ∈ W) : Q d 1 (deg G i) = beta (deg G i)-beta d :=
    xr hd (by have := (h.bf he hi).2.1; have := card_pos.mpr h.members; omega)
   rw [Nat.zero_add,sum_congr rfl h1]
   exact h.pg he hp hv'
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
def dB (G : SimpleGraph V) (W : Finset V) (d : ℕ) :=
 ∑ i ∈ W, (d - deg G i)
namespace aA
variable (h : aA G S B W d)
include h
lemma nA (he : ag G) : Even (dB G W d) := by
 apply Finset.even_sum
 intro i hi
 obtain ⟨m,hm⟩ := h.toBlock.even he
 obtain ⟨k,hk⟩ := he i
 exact ⟨m-k,by omega⟩
lemma nS (he : ag G) :
  (dB G W d:ℝ) = ∑ i ∈ W, ((d:ℝ)-deg G i) := by
 rw [dB,Nat.cast_sum]
 exact sum_congr rfl fun i hi => Nat.cast_sub ((h.bf he hi).2.2.trans (Nat.sub_le _ _))
lemma lI (he : ag G) (hd : 20 ≤ d) (hh : d+3 < 3*B.card) :
  (dB G W d:ℝ) * gU d W.card ≤
    (d:ℝ)^2 * ∑ i ∈ W, Q d B.card (deg G i) := by
 have hv := h.total
 have heq : (W.card:ℝ) + B.card = d+1 := by exact_mod_cast hv
 rw [h.nS he,sum_mul,mul_sum]
 refine sum_le_sum fun i hi => ?_
 obtain ⟨_,ha,hu⟩ := h.bf he hi
 have ht := vt (by omega : 7 ≤ B.card) ha hu (he i) (h.toBlock.even he) (by omega)
 rwa [show (d:ℝ)+1-B.card=W.card by linarith only [heq]] at ht
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {m : cY V} {i j : V} {d : ℕ}
structure Partial (G : SimpleGraph V) (S : Finset V) (X : aP V) : Prop where
 sub : ∀ i, X i ⊆ bk G i
 rev : ∀ i j, j ∈ aE G S i → (j ∈ X i ↔ i ∉ X j)
def d0 (G : SimpleGraph V) (S : Finset V) :=
 univ.filter (Partial G S)
def admissible (G : SimpleGraph V) (S : Finset V) :=
 (d0 G S).filter (Balanced G)
def dO (G : SimpleGraph V) (S : Finset V) (m : cY V) :=
 (d0 G S).filter fun X => oC G X m
@[simp] lemma lL : X ∈ d0 G S ↔ Partial G S X := by simp [d0]
@[simp] lemma fX : X ∈ admissible G S ↔ Partial G S X ∧ Balanced G X :=
 by simp [admissible]
@[simp] lemma mf : X ∈ dO G S m ↔ Partial G S X ∧ oC G X m :=
 by simp [dO]
lemma jQ : bits X ⊆ flags G ↔ ∀ i, X i ⊆ bk G i :=
 ⟨fun h _ _ hx => aC.mpr (dq.mp (h (aN.mpr hx))),b8⟩
def dY (G : SimpleGraph V) (S : Finset V) (m : cY V) :=
 (classes (flags G) (ck m)).filter (au (br G S))
lemma mJ : bits X ∈ dY G S m ↔
  (∀ i, X i ⊆ bk G i) ∧ accepts X m ∧
  ∀ i j, j ∈ aE G S i → (j ∈ X i ↔ i ∈ X j) := by
 rw [dY,mem_filter,al,jQ,← bm,gf,and_assoc]
lemma lj (hx : X ∈ compatible G m) (hy : Y ∈ dO G S m) :
  bits (aS X Y) ∈ dY G S m := by
 obtain ⟨hx,hp⟩ := d8.mp hx
 obtain ⟨hy,hq⟩ := mf.mp hy
 refine mJ.mpr ⟨gz hx.sub hy.sub,?_,?_⟩
 ·intro i j
  by_cases hj : j ∈ bk G i
  ·rw [aS,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,(hq i).flip j hj]
   tauto
  ·rw [(hp i).fL hj]
 ·intro i j e
  rw [aS,aS,mem_symmDiff,mem_symmDiff,hy.rev _ _ e,hx.reverse (ai.mp e).2.2]
  tauto
lemma oT (hx : X ∈ compatible G m) (hy : bits Y ∈ dY G S m) :
  aS X Y ∈ dO G S m := by
 obtain ⟨hx,hp⟩ := d8.mp hx
 obtain ⟨hs,hq,hr⟩ := mJ.mp hy
 refine mf.mpr ⟨⟨gz hx.sub hs,?_⟩,?_⟩
 ·intro i j e
  rw [aS,aS,mem_symmDiff,mem_symmDiff,hr _ _ e,hx.reverse (ai.mp e).2.2]
  tauto
 ·intro i
  refine ⟨(hp i).toaB,fun j hj => ?_⟩
  rw [aS,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,hq i j]
  tauto
lemma qz (hm : m ∈ aF G) (S : Finset V) :
  (dY G S m).card = (dO G S m).card := by
 obtain ⟨X,hx⟩ := iu hm
 symm
 refine card_bij' (fun Y _ => bits (aS X Y)) (fun A _ => aS X (aK A))
  (fun _ hy => lj hx hy) (fun A ha => oT hx ?_)
  (fun _ _ => by rw [cC,cG]) (fun _ _ => by rw [cG,cm])
 rwa [cm]
end ab.an
namespace ab.cS
open Real Finset
open scoped Classical
abbrev cX (V : Type) := Finset V × Finset V
def family {V : Type} (S : Finset V) (a b : ℕ) :=
 S.powersetCard a ×ˢ S.powersetCard b
def mass {V : Type} (S : Finset V) (a b : ℕ) (Z : cX V → ℝ) :=
 ∑ P ∈ family S a b, Z P
variable {V : Type} {S : Finset V} {P : cX V} {a b : ℕ} {x y : V}
@[simp] lemma aX :
  P ∈ family S a b ↔ (P.1 ⊆ S ∧ P.1.card = a) ∧ (P.2 ⊆ S ∧ P.2.card = b) := by
 simp [family]
def both (P : cX V) := P.1 ∩ P.2
def left (P : cX V) := P.1 \ P.2
def right (P : cX V) := P.2 \ P.1
def emptyAt (S : Finset V) (P : cX V) := S \ (P.1 ∪ P.2)
def bI (P : cX V) (x : V) : cX V := (insert x P.1,P.2.erase x)
def cf (P : cX V) (x : V) : cX V := (P.1.erase x, insert x P.2)
lemma oF (h : P ∈ family S a b) :
  (left P).card + (both P).card = a :=
 (card_sdiff_add_card_inter _ _).trans (aX.mp h).1.2
lemma mc (h : P ∈ family S a b) :
  (right P).card + (both P).card = b := by
 rw [right,both,inter_comm,card_sdiff_add_card_inter,(aX.mp h).2.2]
lemma iB (h : P ∈ family S a b) :
  ((left P).card:ℝ) = a - (both P).card :=
 eq_sub_of_add_eq (by exact_mod_cast oF h)
lemma kh (h : P ∈ family S a b) :
  ((right P).card:ℝ) = b - (both P).card :=
 eq_sub_of_add_eq (by exact_mod_cast mc h)
lemma oj (h : P ∈ family S a (b+1)) (hx : x ∈ right P) :
  bI P x ∈ family S (a+1) b ∧ x ∈ left (bI P x) := by
 obtain ⟨⟨hl,ha⟩,hr,hb⟩ := aX.mp h
 obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
 refine ⟨aX.mpr ⟨⟨insert_subset (hr h1) hl,?_⟩,erase_subset _ _ |>.trans hr,?_⟩,?_⟩
 ·rw [bI,card_insert_of_notMem h2,ha]
 ·rw [bI,card_erase_of_mem h1,hb]; rfl
 ·simp [left,bI]
lemma gx (h : P ∈ family S (a+1) b) (hx : x ∈ left P) :
  cf P x ∈ family S a (b+1) ∧ x ∈ right (cf P x) := by
 obtain ⟨⟨hl,ha⟩,hr,hb⟩ := aX.mp h
 obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
 refine ⟨aX.mpr ⟨⟨(erase_subset _ _).trans hl,?_⟩,insert_subset (hl h1) hr,?_⟩,?_⟩
 ·rw [cf,card_erase_of_mem h1,ha]; rfl
 ·rw [cf,card_insert_of_notMem h2,hb]
 ·simp [right,cf]
lemma fU (hx : x ∈ right P) : cf (bI P x) x = P := by
 obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
 simp [bI,cf,erase_insert h2,insert_erase h1]
lemma dM (hx : x ∈ left P) : bI (cf P x) x = P := by
 obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
 simp [bI,cf,erase_insert h2,insert_erase h1]
lemma oz (hx : x ∈ right P) : both (bI P x) = both P := by
 obtain ⟨_,h2⟩ := mem_sdiff.mp hx
 ext i
 simp only [both,bI,mem_inter,mem_insert,mem_erase]
 grind
end ab.cS
namespace ab.cS
open Real Finset
open scoped Classical
lemma eC {α β : Type} (D E : Finset α) (p : α → Finset β)
  (q : α → Finset β) (f : α → ℝ) (g : α → ℝ)
  (u : α → β → α) (v : α → β → α)
  (hf : ∀ A ∈ D, ∀ x ∈ p A, u A x ∈ E ∧ x ∈ q (u A x))
  (hg : ∀ B ∈ E, ∀ y ∈ q B, v B y ∈ D ∧ y ∈ p (v B y))
  (hl : ∀ A ∈ D, ∀ x ∈ p A, v (u A x) x = A)
  (hr : ∀ B ∈ E, ∀ y ∈ q B, u (v B y) y = B)
  (h : ∀ A ∈ D, ∀ x ∈ p A, f A ≤ g (u A x)) :
  (∑ A ∈ D, (p A).card * f A) ≤ ∑ B ∈ E, (q B).card * g B := by
 have he : (∑ A ∈ D, ∑ x ∈ p A, g (u A x)) = ∑ B ∈ E, ∑ _ ∈ q B, g B := by
  rw [sum_sigma',sum_sigma']
  refine sum_nbij' (fun t => ⟨u t.1 t.2,t.2⟩) (fun t => ⟨v t.1 t.2,t.2⟩)
   (fun _ ht => mem_sigma.mpr (hf _ (mem_sigma.mp ht).1 _ (mem_sigma.mp ht).2))
   (fun _ ht => mem_sigma.mpr (hg _ (mem_sigma.mp ht).1 _ (mem_sigma.mp ht).2))
   ?_ ?_ (fun _ _ => rfl)
  ·rintro ⟨A,x⟩ ht
   obtain ⟨ha,hx⟩ := mem_sigma.mp ht
   simp only [hl A ha x hx]
  ·rintro ⟨B,y⟩ ht
   obtain ⟨hb,hy⟩ := mem_sigma.mp ht
   simp only [hr B hb y hy]
 have hb : (∑ A ∈ D, ∑ _ ∈ p A, f A) ≤ ∑ A ∈ D, ∑ x ∈ p A, g (u A x) :=
  sum_le_sum (fun A ha => sum_le_sum (h A ha))
 simpa only [sum_const,nsmul_eq_mul] using hb.trans_eq he
end ab.cS
namespace ab.cS
open Real Finset
open scoped Classical
variable {V : Type} {S : Finset V} {P : cX V} {a b : ℕ} {x y : V}
variable {Z : cX V → ℝ}
def fC (S : Finset V) (a b : ℕ) (Z : cX V → ℝ) :=
 ∀ P ∈ family S a (b+1), ∀ x ∈ right P, Z P = Z (bI P x)
def rem (a : ℕ) (P : cX V) : ℝ := (a:ℝ) + 1 - (both P).card
lemma vy (h : P ∈ family S (a+1) b) : rem a P = (left P).card := by
 rw [iB h,rem,Nat.cast_succ]
lemma nX (h : P ∈ family S a b) : 0 < rem a P := by
 have h0 : 0 ≤ ((left P).card:ℝ) := by positivity
 rw [iB h] at h0
 rw [rem]
 linarith
lemma uK (hab : b ≤ a) (h : P ∈ family S (a+1) b) : 0 < rem a P := by
 rw [vy h]
 have := oF h
 have := mc h
 exact_mod_cast (show 0 < (left P).card by omega)
lemma kq (hab : b ≤ a) (hz : fC S a b Z) :
  mass S (a+1) b Z =
   ∑ P ∈ family S a (b+1), (right P).card * (Z P / rem a P) := by
 let f := fun P => Z P / rem a P
 have h1 (P) (hp : P ∈ family S a (b+1)) (x) (hx : x ∈ right P) :
   f P = f (bI P x) := by
  simp only [f,rem,oz hx,← hz P hp x hx]
 have h2 (P) (hp : P ∈ family S (a+1) b) (x) (hx : x ∈ left P) :
   f P = f (cf P x) := by
  obtain ⟨h,h'⟩ := gx hp hx
  have hh := h1 _ h _ h'
  rw [dM hx] at hh
  exact hh.symm
 have he : (∑ P ∈ family S a (b+1), (right P).card * f P) =
   ∑ P ∈ family S (a+1) b, (left P).card * f P := by
  apply le_antisymm
  ·exact eC _ _ _ _ _ _ bI cf
    (fun _ h _ hx => oj h hx) (fun _ h _ hx => gx h hx)
    (fun _ _ _ hx => fU hx) (fun _ _ _ hx => dM hx)
    (fun P h x hx => (h1 P h x hx).le)
  ·exact eC _ _ _ _ _ _ cf bI
    (fun _ h _ hx => gx h hx) (fun _ h _ hx => oj h hx)
    (fun _ _ _ hx => dM hx) (fun _ _ _ hx => fU hx)
    (fun P h x hx => (h2 P h x hx).le)
 rw [show (∑ P ∈ family S a (b+1), (right P).card * (Z P / rem a P)) = _ from he]
 refine sum_congr rfl fun P h => ?_
 dsimp only [f]
 rw [← vy h,mul_div_cancel₀ _ (uK hab h).ne']
lemma sO (hab : b ≤ a) (hz : fC S a b Z) (hn : ∀ P, 0 ≤ Z P) :
  mass S (a+1) b Z ≤ mass S a (b+1) Z := by
 rw [kq hab hz]
 apply sum_le_sum
 intro P h
 have hp := nX h
 have hh : ((right P).card:ℝ) ≤ rem a P := by
  rw [kh h,rem,Nat.cast_succ]
  linarith only [show (b:ℝ) ≤ a by exact_mod_cast hab]
 calc
  _ ≤ rem a P * (Z P / rem a P) := mul_le_mul_of_nonneg_right hh (div_nonneg (hn _) hp.le)
  _ = Z P := mul_div_cancel₀ _ hp.ne'
end ab.cS
namespace ab.cS
open Real Finset
open scoped Classical
variable {V : Type} {S : Finset V} {P : cX V} {a b : ℕ} {x y : V}
def send (P : cX V) (xy : V × V) : cX V := (P.1,insert xy.2 (P.2.erase xy.1))
def back (P : cX V) (xy : V × V) : cX V := send P xy.swap
def source (S : Finset V) (P : cX V) := both P ×ˢ emptyAt S P
def target (P : cX V) := left P ×ˢ right P
variable {z : V × V}
lemma c1 : z ∈ source S P ↔
  (z.1 ∈ P.1 ∧ z.1 ∈ P.2) ∧ z.2 ∈ S ∧ z.2 ∉ P.1 ∧ z.2 ∉ P.2 := by
 simp [source,both,emptyAt]
lemma gv : z ∈ target P ↔
  (z.1 ∈ P.1 ∧ z.1 ∉ P.2) ∧ z.2 ∈ P.2 ∧ z.2 ∉ P.1 := by
 simp [target,left,right]
lemma vC (h : P ∈ family S a b) (hz : z ∈ source S P) :
  send P z ∈ family S a b ∧ z ∈ target (send P z) := by
 obtain ⟨hl,hr,hb⟩ := aX.mp h
 obtain ⟨⟨h1,h2⟩,h3,h4,h5⟩ := c1.mp hz
 have h6 : z.1 ≠ z.2 := fun e => h4 (e ▸ h1)
 refine ⟨aX.mpr ⟨hl,insert_subset h3 ((erase_subset _ _).trans hr),?_⟩,?_⟩
 ·have hh := card_pos.mpr (show P.2.Nonempty from ⟨_,h2⟩)
  rw [send,card_insert_of_notMem (by simp [h5] : z.2 ∉ P.2.erase z.1),
   card_erase_of_mem h2]
  omega
 ·simp [gv,send,h1,h6,h4]
lemma v9 (h : P ∈ family S a b) (hz : z ∈ target P) :
  back P z ∈ family S a b ∧ z ∈ source S (back P z) := by
 obtain ⟨hl,hr,hb⟩ := aX.mp h
 obtain ⟨⟨h1,h2⟩,h3,h4⟩ := gv.mp hz
 have h6 : z.2 ≠ z.1 := fun e => h4 (e.symm ▸ h1)
 refine ⟨aX.mpr ⟨hl,insert_subset (hl.1 h1) ((erase_subset _ _).trans hr),?_⟩,?_⟩
 ·have hh := card_pos.mpr (show P.2.Nonempty from ⟨_,h3⟩)
  change (insert z.1 (P.2.erase z.2)).card = b
  rw [card_insert_of_notMem (by simp [h2] : z.1 ∉ P.2.erase z.2),card_erase_of_mem h3]
  omega
 ·simp [c1,back,send,h1,h6,h4,hr h3]
lemma s9 (hz : z ∈ source S P) : back (send P z) z = P := by
 obtain ⟨⟨_,h2⟩,_,_,h5⟩ := c1.mp hz
 have hn : z.2 ∉ P.2.erase z.1 := fun he => h5 (mem_erase.mp he).2
 simp [send,back,erase_insert hn,insert_erase h2]
lemma sC (hz : z ∈ target P) : send (back P z) z = P := by
 obtain ⟨⟨_,h2⟩,h3,_⟩ := gv.mp hz
 have hn : z.1 ∉ P.2.erase z.2 := fun he => h2 (mem_erase.mp he).2
 simp [send,back,erase_insert hn,insert_erase h3]
lemma sv (hz : z ∈ source S P) :
  left (send P z) = insert z.1 (left P) := by
 obtain ⟨⟨h1,h2⟩,_,h4,h5⟩ := c1.mp hz
 ext x
 simp only [left,send,mem_sdiff,mem_insert,mem_erase]
 grind
end ab.cS
namespace ab.cS
open Real Finset
open scoped Classical
variable {V : Type} {S : Finset V} {P : cX V} {a b : ℕ} {x y : V}
variable {Z : cX V → ℝ}
def Smooth (S : Finset V) (a b : ℕ) (Z : cX V → ℝ) :=
 ∀ P ∈ family S a b, ∀ z ∈ source S P, Z P ≤ Z (send P z)
lemma oV (h : P ∈ family S a b) {z : V × V} (hz : z ∈ source S P) :
  ((left (send P z)).card:ℝ) = rem a P := by
 have h2 := (c1.mp hz).1.2
 have hn : z.1 ∉ left P := fun he => (mem_sdiff.mp he).2 h2
 rw [sv hz,card_insert_of_notMem hn,Nat.cast_succ,iB h,rem]
 ring
lemma rN (h : P ∈ family S a b) :
  ((emptyAt S P).card:ℝ) = S.card - a - b + (both P).card := by
 obtain ⟨⟨hl,ha⟩,hr,hb⟩ := aX.mp h
 have h1 : ((emptyAt S P).card:ℝ) + (P.1 ∪ P.2).card = S.card := by
  exact_mod_cast card_sdiff_add_card_eq_card (union_subset hl hr)
 have h2 : ((P.1 ∪ P.2).card:ℝ) + (both P).card = a + (b:ℝ) := by
  rw [← ha,← hb,both]
  exact_mod_cast card_union_add_card_inter P.1 P.2
 linarith only [h1,h2]
lemma nK (hz : Smooth S a b Z) (hn : ∀ P, 0 ≤ Z P) :
  (∑ P ∈ family S a b,
    ((both P).card:ℝ) * (emptyAt S P).card * (Z P / rem a P)) ≤
    ∑ P ∈ family S a b, (right P).card * Z P := by
 have h1 := eC (family S a b) (family S a b) (source S) target
  (fun P => Z P / rem a P) (fun P => Z P / (left P).card)
  send back (fun _ h _ hx => vC h hx) (fun _ h _ hx => v9 h hx)
  (fun _ _ _ hx => s9 hx) (fun _ _ _ hx => sC hx) (by
    intro P hp z hz'
    rw [oV hp hz']
    exact div_le_div_of_nonneg_right (hz P hp z hz') (nX hp).le)
 simp only [source,target,card_product,Nat.cast_mul] at h1
 refine h1.trans (sum_le_sum (fun P _ => ?_))
 by_cases hh : (left P).card = 0
 ·simp only [hh,Nat.cast_zero,zero_mul]
  exact mul_nonneg (by positivity) (hn P)
 ·have hq : ((left P).card:ℝ) ≠ 0 := by exact_mod_cast hh
  exact le_of_eq (by field_simp)
end ab.cS
namespace ab.cS
open Real Finset
open scoped Classical
variable {V : Type} {S : Finset V} {P : cX V} {a b : ℕ} {x y : V}
variable {Z : cX V → ℝ}
lemma lN {z : ℝ} (h : P ∈ family S a (b+1)) :
  ((a:ℝ)+1)*(S.card-(b:ℝ))*((right P).card * (z / rem a P)) -
     ((b:ℝ)+1)*(S.card-(a:ℝ))*z =
    ((a:ℝ)-b) * ((right P).card*z -
      ((both P).card:ℝ)*(emptyAt S P).card*(z / rem a P)) := by
 rw [kh h,rN h,Nat.cast_succ]
 have hp := (nX h).ne'
 field_simp
 unfold rem
 ring
lemma j4 (hab : b ≤ a) (hx : fC S a b Z)
  (hz : Smooth S a (b+1) Z) (hn : ∀ P, 0 ≤ Z P) :
  ((b:ℝ)+1)*(S.card-(a:ℝ))*mass S a (b+1) Z ≤
    ((a:ℝ)+1)*(S.card-(b:ℝ))*mass S (a+1) b Z := by
 rw [kq hab hx,mass,← sub_nonneg,mul_sum,mul_sum,← sum_sub_distrib]
 rw [sum_congr rfl (fun P h => lN (z:=Z P) h),← mul_sum,sum_sub_distrib]
 exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) (sub_nonneg.mpr (nK hz hn))
lemma gn (n a : ℕ) (ha : a ≤ n) :
  ((n.choose (a+1)):ℝ)*((a:ℝ)+1) = n.choose a*((n:ℝ)-a) := by
 have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n a)
 rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_add,Nat.cast_one] at h
 exact h
lemma sZ (hab : b ≤ a) (ha : a < S.card) (hx : fC S a b Z)
  (hz : Smooth S a (b+1) Z) (hn : ∀ P, 0 ≤ Z P) :
  (S.card.choose (a+1):ℝ) * S.card.choose b * mass S a (b+1) Z ≤
    (S.card.choose a:ℝ) * S.card.choose (b+1) * mass S (a+1) b Z := by
 have hp : (0:ℝ) < (S.card:ℝ) - b :=
  sub_pos.mpr (by exact_mod_cast hab.trans_lt ha)
 have hu : 0 < ((a:ℝ)+1)*((S.card:ℝ)-b) := by positivity
 have he : ((a:ℝ)+1)*(S.card-(b:ℝ)) *
   ((S.card.choose (a+1):ℝ) * S.card.choose b) =
   ((b:ℝ)+1)*(S.card-(a:ℝ)) * ((S.card.choose a:ℝ) * S.card.choose (b+1)) := by
  linear_combination ((S.card:ℝ)-b)*(S.card.choose b) * gn S.card a ha.le -
   (S.card.choose a)*((S.card:ℝ)-a) * gn S.card b (hab.trans ha.le)
 apply le_of_mul_le_mul_left _ hu
 rw [← mul_assoc _ _ (mass S a _ _),he]
 simpa only [mul_assoc,mul_left_comm,mul_comm] using
  mul_le_mul_of_nonneg_left (j4 hab hx hz hn)
   (show 0 ≤ (S.card.choose a:ℝ)*S.card.choose (b+1) by positivity)
end ab.cS
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
def d7 (G : SimpleGraph V) (r : V → ℕ) :=
 (directed G).filter (fun X => ∀ i, (X i).card = r i)
def count (G : SimpleGraph V) (r : V → ℕ) : ℝ := (d7 G r).card
@[simp] lemma a8 :
  X ∈ d7 G r ↔ av G X ∧ ∀ i, (X i).card = r i := by simp [d7]
lemma pe (G : SimpleGraph V) (r : V → ℕ) : 0 ≤ count G r :=
 Nat.cast_nonneg _
def project (G : SimpleGraph V) (X : aP V) : aP V := fun i => X i ∩ bk G i
@[simp] lemma aJ : j ∈ project G X i ↔ j ∈ X i ∧ G.Adj i j := by
 simp [project]
lemma iS (hl : H ≤ G) (hx : av G X) : av H (project H X) := by
 constructor
 ·intro i j
  rw [aJ,aJ]
  constructor
  ·intro h
   exact ((hx.cover _ _).mp (hl h)).imp (fun e => ⟨e,h⟩) (fun e => ⟨e,h.symm⟩)
  ·exact fun h => h.elim And.right (fun h => h.2.symm)
 ·intro i j ha hb
  exact hx.disjoint _ _ (aJ.mp ha).1 (aJ.mp hb).1
def others (u v i : V) := i ≠ u ∧ i ≠ v
def bd (G : SimpleGraph V) (u v : V) : SimpleGraph V where
 Adj i j := G.Adj i j ∧ others u v i ∧ others u v j
 symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
 loopless := ⟨fun _ h => h.1.ne rfl⟩
omit [Fintype V] in
@[simp] lemma r8 :
  (bd G u v).Adj i j ↔ G.Adj i j ∧ others u v i ∧ others u v j := Iff.rfl
omit [Fintype V] in
lemma jL (G : SimpleGraph V) (u v : V) : bd G u v ≤ G :=
 fun _ _ h => h.1
structure bx (G : SimpleGraph V) (u v : V) : Prop where
 ne : u ≠ v
 js : ∀ i, others u v i → (G.Adj u i ↔ G.Adj v i)
def dL (u v : V) (X : aP V) : cX V := ((X u).image (Equiv.swap u v),X v)
omit [Fintype V] in
lemma c0 {A : Finset V} :
  i ∈ A.image (Equiv.swap u v) ↔ Equiv.swap u v i ∈ A := by
 rw [mem_image]
 constructor
 ·rintro ⟨j,hj,rfl⟩; rwa [Equiv.swap_apply_self]
 ·exact fun h => ⟨_,h,Equiv.swap_apply_self _ _ _⟩
omit [Fintype V] in
lemma bx.switch (h : bx G u v) (i : V) :
  G.Adj u (Equiv.swap u v i) ↔ G.Adj v i := by
 by_cases hi : i = u
 ·subst i
  rw [Equiv.swap_apply_left]
  exact SimpleGraph.adj_comm G _ _
 by_cases hi' : i = v
 ·subst i; simp
 rw [Equiv.swap_apply_of_ne_of_ne hi hi',h.js i ⟨hi,hi'⟩]
lemma bx.qj (h : bx G u v) (hx : av G X) (hu : (X u).card = a)
  (hv : (X v).card = b) : dL u v X ∈ family (bk G v) a b := by
 rw [aX,dL]
 refine ⟨⟨?_,(card_image_of_injective _ (Equiv.swap u v).injective).trans hu⟩,hx.sub _,hv⟩
 exact fun i hi => aC.mpr ((h.switch _).mp (hx.adj (c0.mp hi)))
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
def k6 (G : SimpleGraph V) (u v : V) (P : cX V) :=
 G.Adj u v → (u ∈ P.1 ↔ u ∉ P.2)
def ez (S : Finset V) (P : cX V) (i : V) : ℕ :=
 (if i ∈ S \ P.1 then 1 else 0) + (if i ∈ S \ P.2 then 1 else 0)
def iP (S : Finset V) (u v : V) (P : cX V) (i : V) : Finset V :=
 (if i ∈ S \ P.1 then {u} else ∅) ∪
 (if i ∈ S \ P.2 then {v} else ∅)
def bE (G : SimpleGraph V) (u v : V) (P : cX V) (Y : aP V) : aP V :=
 fun i => if i = u then P.1.image (Equiv.swap u v) else if i = v then P.2
  else Y i ∪ iP (bk G v) u v P i
def bX (G : SimpleGraph V) (u v : V) (r : V → ℕ) (P : cX V) :=
 (directed (bd G u v)).filter (fun Y =>
   k6 G u v P ∧ ∀ i, others u v i → (Y i).card + ez (bk G v) P i = r i)
def weight (G : SimpleGraph V) (u v : V) (r : V → ℕ) (P : cX V) : ℝ :=
 (bX G u v r P).card
@[simp] lemma bT : Y ∈ bX G u v r P ↔
  av (bd G u v) Y ∧ k6 G u v P ∧
  ∀ i, others u v i → (Y i).card + ez (bk G v) P i = r i :=
 by simp [bX]
lemma fM (G : SimpleGraph V) (u v : V) (P : cX V) (Y : aP V) :
  bE G u v P Y u = P.1.image (Equiv.swap u v) := if_pos rfl
lemma d5 (hne : u ≠ v) (G : SimpleGraph V) (P : cX V) (Y : aP V) :
  bE G u v P Y v = P.2 := by simp [bE,hne.symm]
lemma l5 (hi : others u v i) (G : SimpleGraph V) (P : cX V) (Y : aP V) :
  bE G u v P Y i = Y i ∪ iP (bk G v) u v P i := by
 simp [bE,hi.1,hi.2]
omit [Fintype V] in
lemma mF {S : Finset V} : j ∈ iP S u v P i ↔
  (j = u ∧ i ∈ S \ P.1) ∨ (j = v ∧ i ∈ S \ P.2) := by
 unfold iP
 split <;> split <;> simp_all
lemma b4 (hi : others u v i) :
  j ∈ bE G u v P Y i ↔
   j ∈ Y i ∨ (j = u ∧ i ∈ bk G v \ P.1) ∨ (j = v ∧ i ∈ bk G v \ P.2) := by
 rw [l5 hi,mem_union,mF]
lemma ic (h : bx G u v) (hy : av (bd G u v) Y)
  (hi : others u v i) (P : cX V) :
  (bE G u v P Y i).card = (Y i).card + ez (bk G v) P i := by
 have hd : Disjoint (Y i) (iP (bk G v) u v P i) := by
  apply disjoint_left.mpr
  intro j hj hz
  obtain ⟨h1,h2⟩ := (hy.adj hj).2.2
  rw [mF] at hz
  exact hz.elim (fun a => h1 a.1) (fun a => h2 a.1)
 rw [l5 hi,card_union_of_disjoint hd]
 congr 1
 unfold iP ez
 split <;> split <;> simp [h.ne]
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
omit [Fintype V] in
lemma jE (h1 : ∀ i j, j ∈ X i → G.Adj i j)
  (h2 : ∀ i j, G.Adj i j → (j ∈ X i ↔ i ∉ X j)) : av G X := by
 constructor
 ·intro i j
  refine ⟨fun he => ?_,fun h => h.elim (h1 i j) (fun h' => (h1 j i h').symm)⟩
  exact or_iff_not_imp_right.mpr ((h2 i j he).mpr)
 ·intro i j h
  exact (h2 i j (h1 _ _ h)).mp h
lemma bx.edge (h : bx G u v) (hp : P ∈ family (bk G v) a b)
  (hy : av (bd G u v) Y)
  (hj : j ∈ bE G u v P Y i) : G.Adj i j := by
 have hh := aX.mp hp
 by_cases h1 : i = u
 ·subst i
  rw [fM,c0] at hj
  have hh' := (h.switch (Equiv.swap u v j)).mpr (aC.mp (hh.1.1 hj))
  rwa [Equiv.swap_apply_self] at hh'
 by_cases h2 : i = v
 ·subst i
  rw [d5 h.ne] at hj
  exact aC.mp (hh.2.1 hj)
 rw [b4 ⟨h1,h2⟩] at hj
 rcases hj with hh'|⟨rfl,hh'⟩|⟨rfl,hh'⟩
 ·exact (hy.adj hh').1
 ·exact ((h.js _ ⟨h1,h2⟩).mpr (aC.mp (mem_sdiff.mp hh').1)).symm
 ·exact (aC.mp (mem_sdiff.mp hh').1).symm
lemma bx.iy (h : bx G u v) (hl : k6 G u v P)
  (hy : av (bd G u v) Y) (e : G.Adj u j) :
  j ∈ bE G u v P Y u ↔ u ∉ bE G u v P Y j := by
 rw [fM,c0]
 by_cases hj : j = v
 ·subst j
  rw [Equiv.swap_apply_right,d5 h.ne,hl e]
 have hj' : others u v j := ⟨e.ne',hj⟩
 have hn : u ∉ Y j := fun h' => (hy.adj h').2.2.1 rfl
 have hm : j ∈ bk G v := aC.mpr ((h.js j hj').mp e)
 rw [Equiv.swap_apply_of_ne_of_ne e.ne' hj,b4 hj']
 simp [hn,hm,h.ne]
lemma bx.j2 (h : bx G u v) (hl : k6 G u v P)
  (hy : av (bd G u v) Y) (e : G.Adj v j) :
  j ∈ bE G u v P Y v ↔ v ∉ bE G u v P Y j := by
 by_cases hj : j = u
 ·subst j
  have hh := h.iy hl hy e.symm
  tauto
 have hj' : others u v j := ⟨hj,e.ne'⟩
 have hn : v ∉ Y j := fun h' => (hy.adj h').2.2.2 rfl
 rw [d5 h.ne,b4 hj']
 simp [hn,e,h.ne.symm]
lemma bx.pn (h : bx G u v) (hp : P ∈ family (bk G v) a b)
  (hl : k6 G u v P) (hy : av (bd G u v) Y) :
  av G (bE G u v P Y) := by
 refine jE (fun _ _ => h.edge hp hy) (fun i j e => ?_)
 by_cases h1 : i = u
 ·subst i; exact h.iy hl hy e
 by_cases h2 : i = v
 ·subst i; exact h.j2 hl hy e
 by_cases h3 : j = u
 ·subst j; have := h.iy hl hy e.symm; tauto
 by_cases h4 : j = v
 ·subst j; have := h.j2 hl hy e.symm; tauto
 rw [b4 ⟨h1,h2⟩,b4 ⟨h3,h4⟩]
 have hr := hy.reverse (show (bd G u v).Adj i j from ⟨e,⟨h1,h2⟩,⟨h3,h4⟩⟩)
 simp only [h1,h2,h3,h4,false_and,or_false,hr]
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
omit [Fintype V] in
lemma oD (hx : av G X) (i j : V) :
  j ∈ X i ↔ G.Adj j i ∧ i ∉ X j :=
 ⟨fun h => ⟨(hx.adj h).symm,hx.disjoint _ _ h⟩,fun h => (hx.reverse h.1.symm).mpr h.2⟩
omit [Fintype V] in
lemma je (A : Finset V) (u v : V) :
  (A.image (Equiv.swap u v)).image (Equiv.swap u v) = A := by
 ext i
 rw [c0,c0,Equiv.swap_apply_self]
lemma qC (h : bx G u v) (P : cX V) (Y : aP V) :
  dL u v (bE G u v P Y) = P := by
 rw [dL,fM,d5 h.ne,je]
lemma pF (P : cX V) (hy : av (bd G u v) Y) :
  project (bd G u v) (bE G u v P Y) = Y := by
 ext i j
 rw [aJ]
 constructor
 ·rintro ⟨h1,h2⟩
  rw [b4 h2.2.1] at h1
  rcases h1 with hh|hh|hh
  ·exact hh
  ·exact (h2.2.2.1 hh.1).elim
  ·exact (h2.2.2.2 hh.1).elim
 ·intro hj
  have ha := hy.adj hj
  exact ⟨(b4 ha.2.1).mpr (Or.inl hj),ha⟩
lemma bx.recover (h : bx G u v) (hx : av G X) :
  bE G u v (dL u v X) (project (bd G u v) X) = X := by
 funext i
 by_cases hi : i = u
 ·subst i; rw [fM,dL,je]
 by_cases hi' : i = v
 ·subst i; rw [d5 h.ne]; rfl
 have ho : others u v i := ⟨hi,hi'⟩
 ext j
 rw [b4 ho,aJ,r8]
 by_cases hj : j = u
 ·subst j
  simp only [dL,mem_sdiff,aC,c0,Equiv.swap_apply_of_ne_of_ne hi hi',
   others,ne_eq,not_true_eq_false,false_and,and_false,false_or,or_false,h.ne,not_false_eq_true,
   true_and,← h.js i ho]
  exact (oD hx _ _).symm
 by_cases hj' : j = v
 ·subst j
  simp only [dL,mem_sdiff,aC,others,ne_eq,not_true_eq_false,false_and,and_false,
   false_or,h.ne.symm,not_false_eq_true,true_and]
  exact (oD hx _ _).symm
 simp only [hj,hj',false_and,or_false,ho,show others u v j from ⟨hj,hj'⟩,
  and_true]
 exact and_iff_left_of_imp (fun h => hx.adj h)
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
omit [Fintype V] in
lemma pb (hx : av G X) (u v : V) : k6 G u v (dL u v X) := by
 intro e
 simp only [dL,c0,Equiv.swap_apply_left,hx.reverse e]
lemma bx.xB (h : bx G u v) (hx : X ∈ d7 G r) :
  project (bd G u v) X ∈ bX G u v r (dL u v X) := by
 obtain ⟨hx,hs⟩ := a8.mp hx
 have hy := iS (jL G u v) hx
 refine bT.mpr ⟨hy,pb hx u v,fun i hi => ?_⟩
 rw [← ic h hy hi,h.recover hx,hs]
lemma bx.glue (h : bx G u v) (hp : P ∈ family (bk G v) (r u) (r v))
  (hy : Y ∈ bX G u v r P) : bE G u v P Y ∈ d7 G r := by
 obtain ⟨hy,hl,hs⟩ := bT.mp hy
 refine a8.mpr ⟨h.pn hp hl hy,fun i => ?_⟩
 by_cases hi : i = u
 ·subst i
  rw [fM,card_image_of_injective _ (Equiv.swap u v).injective,(aX.mp hp).1.2]
 by_cases hi' : i = v
 ·subst i; rw [d5 h.ne,(aX.mp hp).2.2]
 rw [ic h hy ⟨hi,hi'⟩,hs i ⟨hi,hi'⟩]
lemma bx.split (h : bx G u v) (r : V → ℕ) :
  count G r = mass (bk G v) (r u) (r v) (weight G u v r) := by
 have he : (d7 G r).card =
   ((family (bk G v) (r u) (r v)).sigma (bX G u v r)).card := by
  refine card_bij' (fun X _ => ⟨dL u v X,project (bd G u v) X⟩)
   (fun t _ => bE G u v t.1 t.2) ?_ ?_ ?_ ?_
  ·intro X hx
   obtain ⟨hd,hr⟩ := a8.mp hx
   exact mem_sigma.mpr ⟨h.qj hd (hr u) (hr v),h.xB hx⟩
  ·intro t ht
   exact h.glue (mem_sigma.mp ht).1 (mem_sigma.mp ht).2
  ·intro X hx
   exact h.recover (a8.mp hx).1
  ·rintro ⟨P,Y⟩ ht
   have hy : av (bd G u v) Y := (bT.mp (mem_sigma.mp ht).2).1
   simp only [qC h,pF _ hy]
 rw [count,he,card_sigma,Nat.cast_sum]
 rfl
lemma kB {s : V → ℕ} (h : ∀ i, others u v i → r i = s i) :
  weight G u v r = weight G u v s := by
 funext P
 have he : bX G u v r P = bX G u v s P := by
  ext Y
  rw [bT,bT]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i =>
   forall_congr' (fun hi => ?_)
  rw [h i hi]
 rw [weight,weight,he]
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
omit [Fintype V] in
lemma lh (hx : x ∈ right P) :
  k6 G u v P ↔ k6 G u v (bI P x) := by
 obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
 by_cases hu : u = x
 ·subst u; simp [k6,bI,h2,h1]
 ·simp [k6,bI,hu]
omit [Fintype V] in
lemma lJ (S : Finset V) (hx : x ∈ right P) (i : V) :
  ez S P i = ez S (bI P x) i := by
 obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
 by_cases he : i = x
 ·subst i; simp [ez,bI,h1,h2,add_comm]
 ·simp [ez,bI,he]
lemma fm (G : SimpleGraph V) (u v : V) (r : V → ℕ) (a b : ℕ) :
  fC (bk G v) a b (weight G u v r) := by
 intro P _ x hx
 have he : bX G u v r P = bX G u v r (bI P x) := by
  ext Y
  simp only [bT,lh hx,lJ _ hx]
 rw [weight,weight,he]
lemma dt (G : SimpleGraph V) (u v : V) (r : V → ℕ) (P : cX V) :
  0 ≤ weight G u v r P := Nat.cast_nonneg _
lemma bx.balance (h : bx G u v) {s : V → ℕ} (hu : r u = a+1) (hv : r v = b)
  (hu' : s u = a) (hv' : s v = b+1) (hab : b ≤ a)
  (ho : ∀ i, others u v i → r i = s i) : count G r ≤ count G s := by
 rw [h.split r,h.split s,kB (G:=G) ho,hu,hv,hu',hv']
 exact sO hab (fm _ _ _ _ _ _) (dt _ _ _ _)
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
def remaining (G : SimpleGraph V) (u v : V) (r : V → ℕ) (P : cX V) (i : V) :=
 if others u v i then r i - ez (bk G v) P i else 0
lemma c7 (h : others u v i) :
  remaining G u v r P i = r i - ez (bk G v) P i := if_pos h
lemma fo (hn : ¬ G.Adj u v) (h2 : ∀ i ∈ bk G v, 2 ≤ r i) (P : cX V) :
  weight G u v r P = count (bd G u v) (remaining G u v r P) := by
 have h3 (i : V) : ez (bk G v) P i ≤ r i := by
  by_cases hi : i ∈ bk G v
  ·have := h2 i hi
   unfold ez
   split <;> split <;> omega
  ·simp [ez,hi]
 have he : bX G u v r P = d7 (bd G u v) (remaining G u v r P) := by
  ext Y
  rw [bT,a8]
  refine and_congr_right fun hy => ?_
  have hl : k6 G u v P := fun hh => (hn hh).elim
  rw [and_iff_right hl]
  constructor
  ·intro h i
   by_cases hi : others u v i
   ·rw [c7 hi,← h i hi,Nat.add_sub_cancel]
   have hs : Y i = ∅ :=
    eq_empty_of_forall_notMem (fun j hj => hi (hy.adj hj).2.1)
   rw [remaining,if_neg hi,hs,card_empty]
  ·intro h i hi
   rw [h i,c7 hi,Nat.sub_add_cancel (h3 _)]
 rw [weight,count,he]
omit [Fintype V] in
lemma qg {z : V × V} {S : Finset V} (hi : others z.1 z.2 i) :
  ez S P i = ez S (send P z) i := by
 simp [ez,send,hi.1,hi.2]
omit [Fintype V] in
lemma od {z : V × V} {S : Finset V} (hz : z ∈ source S P) (hp : P.1 ⊆ S) :
  ez S P z.1 = 0 ∧ ez S P z.2 = 2 ∧
   ez S (send P z) z.1 = 1 ∧ ez S (send P z) z.2 = 1 := by
 obtain ⟨⟨h1,h2⟩,h3,h4,h5⟩ := c1.mp hz
 have h6 : z.1 ≠ z.2 := fun e => h4 (e ▸ h1)
 simp [ez,send,h1,h2,h3,h4,h5,h6,hp h1]
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {m : ℕ}
lemma ml (hn : ¬G.Adj u v) (hi : i ∈ bk G v) : others u v i :=
 ⟨fun h => hn (h ▸ (aC.mp hi).symm),(aC.mp hi).ne'⟩
lemma smooth (hn : ¬ G.Adj u v) (hm : 2 ≤ m) (he : ∀ i ∈ bk G v, r i = m)
  (hc : ∀ x ∈ bk G v, ∀ y ∈ bk G v, x ≠ y → bx (bd G u v) x y) (a b : ℕ) :
  Smooth (bk G v) a b (weight G u v r) := by
 intro P hp z hz
 have h2 (i) (hi : i ∈ bk G v) : 2 ≤ r i := (he i hi).symm ▸ hm
 rw [fo hn h2,fo hn h2]
 have hx := (aX.mp hp).1.1
 obtain ⟨h1,h2,h3,h4⟩ := od hz hx
 obtain ⟨⟨ht,_⟩,hs,hs',_⟩ := c1.mp hz
 have ht' := hx ht
 have ha := ml hn ht'
 have hb := ml hn hs
 have H := hc z.1 ht' z.2 hs (fun he => hs' (he ▸ ht))
 refine H.balance (a:=m-1) (b:=m-2) ?_ ?_ ?_ ?_ (by omega) ?_
 ·rw [c7 ha,he _ ht',h1]; omega
 ·rw [c7 hb,he _ hs,h2]
 ·rw [c7 ha,he _ ht',h3]
 ·rw [c7 hb,he _ hs,h4]; omega
 intro i hi
 rw [remaining,remaining,qg hi]
lemma bx.tP (h : bx G u v) {s : V → ℕ} (hu : r u = a+1) (hv : r v = b)
  (hu' : s u = a) (hv' : s v = b+1) (hab : b ≤ a) (ha : a < deg G v)
  (ho : ∀ i, others u v i → r i = s i)
  (hn : ¬ G.Adj u v) (hm : 2 ≤ m) (he : ∀ i ∈ bk G v, s i = m)
  (hc : ∀ x ∈ bk G v, ∀ y ∈ bk G v, x ≠ y → bx (bd G u v) x y) :
  count G r ≤ count G s ∧
  ((deg G v).choose (a+1):ℝ) * (deg G v).choose b * count G s ≤
    ((deg G v).choose a:ℝ) * (deg G v).choose (b+1) * count G r := by
 refine ⟨h.balance hu hv hu' hv' hab ho,?_⟩
 rw [h.split r,h.split s,kB (G:=G) ho,hu,hv,hu',hv']
 exact sZ hab ha (fm _ _ _ _ _ _) (smooth hn hm he hc _ _)
  (dt _ _ _ _)
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
structure eL (G : SimpleGraph V) (B W : Finset V) : Prop where
 sep : Disjoint B W
 row : ∀ i ∈ W, bk G i = B
 js : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → bx G i j
lemma eL.iG (h : eL G B W) (hi : i ∈ W) (j : V) :
  G.Adj i j ↔ j ∈ B := by rw [← aC,h.row i hi]
lemma eL.independent (h : eL G B W) (hi : i ∈ W) (hj : j ∈ W) :
  ¬ G.Adj i j := fun he => disjoint_left.mp h.sep ((h.iG hi _).mp he) hj
lemma eL.xJ (h : eL G B W) (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) :
  bx G u v :=
 ⟨hne,fun j _ => (h.iG hu j).trans (h.iG hv j).symm⟩
lemma eL.stay (h : eL G B W) (hu : u ∈ W) (hv : v ∈ W)
  (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) : bx (bd G u v) x y := by
 have ho (z) (hz : z ∈ B) : others u v z :=
  ⟨fun e => disjoint_left.mp h.sep hz (e.symm ▸ hu),
    fun e => disjoint_left.mp h.sep hz (e.symm ▸ hv)⟩
 refine ⟨hne,fun i hi => ?_⟩
 simp only [r8,ho _ hx,ho _ hy,(h.js x hx y hy hne).js i hi]
def b7 (W : Finset V) (t : V → ℕ) :=
 ∀ i ∈ W, ∀ j ∈ W, t i ≤ t j + 1
def eI (u v : V) (r : V → ℕ) (i : V) :=
 if i = u then r i - 1 else if i = v then r i + 1 else r i
omit [Fintype V] in
lemma dv (r : V → ℕ) (u v : V) : eI u v r u = r u - 1 := if_pos rfl
omit [Fintype V] in
lemma dF (r : V → ℕ) (hne : u ≠ v) : eI u v r v = r v + 1 :=
 by simp [eI,hne.symm]
omit [Fintype V] in
lemma cr (r : V → ℕ) (hi : others u v i) : eI u v r i = r i := by
 simp [eI,hi.1,hi.2]
omit [Fintype V] in
lemma sj (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) (r : V → ℕ) :
  (∑ i ∈ W, r i) = r u + r v + ∑ i ∈ W \ {u,v}, r i := by
 have hs : {u,v} ⊆ W := insert_subset hu (singleton_subset_iff.mpr hv)
 rw [← sum_sdiff hs,sum_insert (by simpa using hne),sum_singleton,add_comm]
omit [Fintype V] in
lemma mw (hi : i ∈ W \ {u,v}) : i ∈ W ∧ others u v i := by
 simpa [others] using hi
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
def distance (W : Finset V) (r t : V → ℕ) := ∑ i ∈ W, (r i - t i)
def normal (W : Finset V) (l : ℕ) (r : V → ℕ) := ∏ i ∈ W, (l.choose (r i):ℝ)
omit [Fintype V] in
lemma e6 (h : ∀ i ∈ W, r i ≤ a) : 0 < normal W a r :=
 prod_pos (fun i hi => by exact_mod_cast Nat.choose_pos (h i hi))
omit [Fintype V] in
lemma hN (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) (l : ℕ) (r : V → ℕ) :
  normal W l r = (l.choose (r u):ℝ) * l.choose (r v) * normal (W \ {u,v}) l r := by
 have hs : {u,v} ⊆ W := insert_subset hu (singleton_subset_iff.mpr hv)
 rw [normal,← prod_sdiff hs,prod_insert (by simpa using hne),prod_singleton,mul_comm]
 rfl
structure Match (W : Finset V) (l : ℕ) (t r : V → ℕ) : Prop where
 sum : (∑ i ∈ W, r i) = ∑ i ∈ W, t i
 js : ∀ i ∉ W, r i = t i
 ob : ∀ i ∈ W, r i ≤ l
structure u2 (W : Finset V) (t r : V → ℕ) (u v : V) : Prop where
 hi : u ∈ W
 lo : v ∈ W
 above : t u < r u
 below : r v < t v
variable {l : ℕ}
omit [Fintype V] in
lemma Match.step (h : Match W l t r) (hne : r ≠ t) :
  ∃ u v, u2 W t r u v := by
 have h1 : ∃ u ∈ W, t u < r u := by
  by_contra! hc
  have he := (sum_eq_sum_iff_of_le hc).mp h.sum
  exact hne (funext fun i => if hi : i ∈ W then he i hi else h.js i hi)
 have h2 : ∃ v ∈ W, r v < t v := by
  by_contra! hc
  have he := (sum_eq_sum_iff_of_le hc).mp h.sum.symm
  exact hne (funext fun i => if hi : i ∈ W then (he i hi).symm else h.js i hi)
 obtain ⟨u,hu,hu'⟩ := h1
 obtain ⟨v,hv,hv'⟩ := h2
 exact ⟨u,v,hu,hv,hu',hv'⟩
namespace u2
variable (p : u2 W t r u v)
include p
omit [Fintype V]
lemma ne : u ≠ v := by
 rintro rfl
 exact p.above.not_ge p.below.le
lemma comparison (ht : b7 W t) : r v ≤ r u-1 := by
 have := ht v p.lo u p.hi
 have := p.above
 have := p.below
 omega
lemma drop : distance W (eI u v r) t < distance W r t := by
 refine sum_lt_sum (fun i hi => ?_) ⟨u,p.hi,?_⟩
 ·by_cases h : i = u
  ·subst i; rw [dv]; omega
  by_cases h' : i = v
  ·subst i; rw [dF _ p.ne]; have := p.below; omega
  rw [cr _ ⟨h,h'⟩]
 ·rw [dv]; have := p.above; omega
lemma update (h : Match W l t r) (hc : ∀ i ∈ W, t i ≤ l) : Match W l t (eI u v r) := by
 constructor
 ·rw [← h.sum,sj p.hi p.lo p.ne,sj p.hi p.lo p.ne r,dv,dF _ p.ne,
   sum_congr (s₁:=W \ {u,v}) rfl (fun i hi => cr r (mw hi).2)]
  have := p.above
  omega
 ·intro i hi
  rw [cr _ (show others u v i from
   ⟨fun e => hi (e.symm ▸ p.hi),fun e => hi (e.symm ▸ p.lo)⟩),h.js i hi]
 intro i hi
 by_cases h1 : i = u
 ·subst i
  rw [dv]
  exact (Nat.sub_le _ _).trans (h.ob u p.hi)
 by_cases h2 : i = v
 ·subst i
  rw [dF _ p.ne]
  exact p.below.trans_le (hc v p.lo)
 rw [cr _ ⟨h1,h2⟩]
 exact h.ob i hi
end u2
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
lemma eL.wO (h : eL G B W) (ht : b7 W t)
  (hc : Match W B.card t r) (he : ∀ i ∈ B, t i = m) (hm : 2 ≤ m)
  (p : u2 W t r u v) :
  count G r ≤ count G (eI u v r) ∧
  normal W B.card r * count G (eI u v r) ≤
   normal W B.card (eI u v r) * count G r := by
 have ho (i : V) (hi : i ∈ B) : others u v i :=
  ⟨fun e => disjoint_left.mp h.sep hi (e.symm ▸ p.hi),
    fun e => disjoint_left.mp h.sep hi (e.symm ▸ p.lo)⟩
 have hh := h.xJ p.hi p.lo p.ne
 have hd : deg G v = B.card := by rw [deg,h.row _ p.lo]
 have hl : r u = r u - 1 + 1 := by have := p.above; omega
 have hu : r u - 1 < deg G v := by rw [hd]; have := hc.ob u p.hi; omega
 have hx (i) (hi : i ∈ bk G v) : eI u v r i = m := by
  rw [h.row _ p.lo] at hi
  rw [cr _ (ho _ hi),hc.js i (disjoint_left.mp h.sep hi),he _ hi]
 have hy : ∀ x ∈ bk G v, ∀ y ∈ bk G v, x ≠ y → bx (bd G u v) x y := by
  rw [h.row _ p.lo]
  exact fun _ hx _ hy hne => h.stay p.hi p.lo hx hy hne
 obtain ⟨h1,h2⟩ := hh.tP hl rfl (dv r u v) (dF r p.ne)
  (p.comparison ht) hu (fun _ hi => (cr _ hi).symm)
  (h.independent p.hi p.lo) hm hx hy
 refine ⟨h1,?_⟩
 have h3 : normal (W \ {u,v}) B.card (eI u v r) = normal (W \ {u,v}) B.card r := by
  apply prod_congr rfl
  intro i hi
  rw [cr _ (mw hi).2]
 rw [hd,← hl] at h2
 rw [hN p.hi p.lo p.ne _ r,hN p.hi p.lo p.ne _ (eI u v r),
  h3,dv,dF _ p.ne]
 have h4 := mul_le_mul_of_nonneg_right h2
  (show 0 ≤ normal (W \ {u,v}) B.card r from prod_nonneg fun _ _ => by positivity)
 linarith only [h4]
lemma eL.t9 (h : eL G B W) (ht : b7 W t)
  (hcap : ∀ i ∈ W, t i ≤ B.card) (he : ∀ i ∈ B, t i = m) (hm : 2 ≤ m)
  (hr : Match W B.card t r) :
  count G r ≤ count G t ∧
  normal W B.card r * count G t ≤ normal W B.card t * count G r := by
 induction hs : distance W r t using Nat.strong_induction_on generalizing r with
 | h n ih =>
  by_cases h0 : r = t
  ·subst r; exact ⟨le_rfl,le_rfl⟩
  obtain ⟨u,v,p⟩ := hr.step h0
  have hn := p.update hr hcap
  obtain ⟨ha,hb⟩ := h.wO ht hr he hm p
  obtain ⟨hc,hd⟩ := ih _ (p.drop.trans_eq hs) hn rfl
  refine ⟨ha.trans hc,?_⟩
  apply le_of_mul_le_mul_left _ (e6 hn.ob)
  linarith only [mul_le_mul_of_nonneg_left hd (e6 hr.ob).le,
   mul_le_mul_of_nonneg_left hb (e6 hcap).le]
end ab.aq
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {m : cY V} {i j : V} {d : ℕ}
def edges (G : SimpleGraph V) (S : Finset V) := (inside G S).card / 2
lemma gQ (hm : m ∈ aF G) (S : Finset V) :
  (2:ℝ)^((flags G).card/2) * b3 G S m =
    2^(edges G S) * (dO G S m).card := by
 have hh := qc (fO hm) (e7 G S)
 rw [(fO hm).gw,(e7 G S).gw,tj,
  ← dY,qz hm S] at hh
 push_cast at hh
 exact hh
lemma lf (hx : Partial G S X) :
  ∑ m ∈ aF G, (if oC G X m then (1:ℝ) else 0) =
   if Balanced G X then multiplicity G else 0 := by
 rw [← sum_filter]
 by_cases hb : Balanced G X
 ·rw [if_pos hb,uF,sum_const,nsmul_eq_mul,mul_one,Fintype.card_piFinset,Nat.cast_prod]
  exact prod_congr rfl fun i _ => by rw [rA (hx.sub i) (hb i)]; rfl
 ·have h : (aF G).filter (oC G X) = ∅ := by
   apply eq_empty_of_forall_notMem
   exact fun _ hm => hb (fun i => ((mem_filter.mp hm).2 i).balance (hx.sub i))
  rw [if_neg hb,h,sum_empty]
lemma tD (G : SimpleGraph V) (S : Finset V) :
  (∑ m ∈ aF G, ((dO G S m).card:ℝ)) =
    (admissible G S).card * multiplicity G := by
 have hh (m : cY V) (_ : m ∈ aF G) :
   ((dO G S m).card:ℝ) =
     ∑ X ∈ d0 G S, if oC G X m then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
 rw [sum_congr rfl hh,sum_comm]
 have ht (X) (hx : X ∈ d0 G S) := lf (lL.mp hx)
 rw [sum_congr rfl ht,← sum_filter,sum_const,nsmul_eq_mul]
 rfl
lemma o3 (G : SimpleGraph V) (S : Finset V) :
  (2:ℝ)^((flags G).card/2) * total G S =
    2^(edges G S) * (admissible G S).card * multiplicity G := by
 rw [total,mul_sum,sum_congr rfl (fun _ hm => gQ hm S),
  ← mul_sum,tD,mul_assoc]
lemma fi (he : ag G) (S : Finset V) :
  2^(edges G S) * ((admissible G S).card:ℝ) =
   F G S * (2:ℝ)^((flags G).card/2) * ∏ i, scale (deg G i) := by
 apply mul_right_cancel₀ (multiplicity_pos G).ne'
 rw [← o3,F,n9 he]
 have hp := multiplicity_pos G
 have hq : 0 < ∏ i, scale (deg G i) := prod_pos fun _ _ => tA _
 field_simp
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {m : cY V} {i j : V} {d : ℕ}
structure Local (G : SimpleGraph V) (S : Finset V) (X : aP V) : Prop where
 sub : ∀ i, X i ⊆ bk G i
 bal : ∀ i ∈ S, 2*(X i).card = deg G i
 off : ∀ i ∉ S, X i = ∅
structure State (G : SimpleGraph V) (S : Finset V) (X : aP V) : Prop
  extends Local G S X where
 flip : ∀ i j, j ∈ aE G S i → (j ∈ X i ↔ i ∉ X j)
def locals (G : SimpleGraph V) (S : Finset V) : Finset (aP V) :=
 univ.filter (Local G S)
def bs (G : SimpleGraph V) (S : Finset V) : Finset (aP V) :=
 univ.filter (State G S)
@[simp] lemma eZ : X ∈ locals G S ↔ Local G S X := by simp [locals]
@[simp] lemma cZ : X ∈ bs G S ↔ State G S X := by simp [bs]
def trim (S : Finset V) (X : aP V) : aP V :=
 fun i => if i ∈ S then X i else ∅
def patch (S : Finset V) (X Y : aP V) : aP V :=
 fun i => if i ∈ S then X i else Y i
omit [Fintype V] in
@[simp] lemma eX (hi : i ∈ S) (X : aP V) : trim S X i = X i := if_pos hi
omit [Fintype V] in
@[simp] lemma pO (hi : i ∉ S) (X : aP V) : trim S X i = ∅ := if_neg hi
omit [Fintype V] in
@[simp] lemma hO (hi : i ∈ S) (X Y : aP V) : patch S X Y i = X i := if_pos hi
omit [Fintype V] in
@[simp] lemma lY (hi : i ∉ S) (X Y : aP V) : patch S X Y i = Y i := if_neg hi
lemma gM (hs : ∀ i, X i ⊆ bk G i)
  (hb : ∀ i ∈ S, 2*(X i).card = deg G i) : Local G S (trim S X) := by
 refine ⟨fun i => ?_,fun i hi => by rw [eX hi]; exact hb i hi,fun _ hi => pO hi _⟩
 by_cases hi : i ∈ S
 ·rw [eX hi]; exact hs _
 ·rw [pO hi]; exact empty_subset _
lemma State.restrict (h : State G S X) (ht : T ⊆ S) : State G T (trim T X) := by
 refine ⟨gM h.sub (fun i hi => h.bal i (ht hi)),fun i j hh => ?_⟩
 obtain ⟨hi,hj,e⟩ := ai.mp hh
 rw [eX hi,eX hj]
 exact h.flip i j (ai.mpr ⟨ht hi,ht hj,e⟩)
lemma jn (hx : X ∈ admissible G S) :
  trim S X ∈ bs G S ∧ trim (univ \ S) X ∈ locals G (univ \ S) := by
 obtain ⟨hp,hb⟩ := fX.mp hx
 refine ⟨cZ.mpr ⟨gM hp.sub (fun i _ => hb i),?_⟩,
  eZ.mpr (gM hp.sub (fun i _ => hb i))⟩
 intro i j e
 rw [eX (ai.mp e).1,eX (ai.mp e).2.1]
 exact hp.rev i j e
lemma lM (hx : State G S X) (hy : Local G (univ \ S) Y) :
  patch S X Y ∈ admissible G S := by
 refine fX.mpr ⟨⟨fun i => ?_,fun i j e => ?_⟩,fun i => ?_⟩
 ·by_cases hi : i ∈ S
  ·rw [hO hi]; exact hx.sub i
  ·rw [lY hi]; exact hy.sub i
 ·rw [hO (ai.mp e).1,hO (ai.mp e).2.1]
  exact hx.flip _ _ e
 ·by_cases hi : i ∈ S
  ·rw [hO hi]; exact hx.bal i hi
  ·rw [lY hi]; exact hy.bal i (by simp [hi])
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {m : cY V} {i j : V} {d : ℕ}
lemma fj (G : SimpleGraph V) (S : Finset V) :
  (admissible G S).card = (bs G S).card * (locals G (univ \ S)).card := by
 rw [← card_product]
 refine card_bij' (fun X _ => (trim S X,trim (univ \ S) X))
  (fun p _ => patch S p.1 p.2) (fun X h => mem_product.mpr (jn h)) ?_ ?_ ?_
 ·rintro ⟨X,Y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  exact lM (cZ.mp hx) (eZ.mp hy)
 ·intro X _
  funext i
  by_cases hi : i ∈ S <;> simp [patch,trim,hi]
 ·rintro ⟨X,Y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have ha : State G S X := cZ.mp hx
  have hb : Local G (univ \ S) Y := eZ.mp hy
  apply Prod.ext
  ·funext i
   by_cases hi : i ∈ S
   ·simp [hi]
   ·simp [hi,ha.off i hi]
  ·funext i
   by_cases hi : i ∈ S
   ·have hn : i ∉ univ \ S := by simp [hi]
    simp [hi,hb.off i hn]
   ·simp [hi]
def central (d : ℕ) := d.choose (d/2)
lemma pk (he : ag G) (S : Finset V) :
  locals G S = Fintype.piFinset (fun i => if i ∈ S then
   (bk G i).powersetCard (deg G i/2) else {∅}) := by
 ext X
 rw [eZ,Fintype.mem_piFinset]
 constructor
 ·intro h i
  by_cases hi : i ∈ S
  ·rw [if_pos hi,mem_powersetCard]
   exact ⟨h.sub i,by have := h.bal i hi; omega⟩
  ·simp [hi,h.off i hi]
 ·intro hh
  constructor
  ·intro i
   have hx := hh i
   split at hx
   ·exact (mem_powersetCard.mp hx).1
   ·rw [mem_singleton.mp hx]; exact empty_subset _
  ·intro i hi
   have hx := hh i
   rw [if_pos hi,mem_powersetCard] at hx
   obtain ⟨a,ha⟩ := he i
   omega
  ·intro i hi
   have hx := hh i
   simpa [hi] using hx
lemma i4 (he : ag G) (S : Finset V) :
  (locals G S).card = ∏ i ∈ S, central (deg G i) := by
 rw [pk he,Fintype.card_piFinset]
 refine (prod_congr rfl (g:=fun i => if i ∈ S then central (deg G i) else 1) ?_).trans ?_
 ·intro i _
  by_cases hi : i ∈ S
  ·rw [if_pos hi,if_pos hi,card_powersetCard]; rfl
  ·simp [hi]
 ·rw [← prod_filter]
  simp
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {m : cY V} {i j : V} {d : ℕ}
def norm (G : SimpleGraph V) (S : Finset V) := ∏ i ∈ S, (central (deg G i):ℝ)
lemma ek (d : ℕ) : 0 < central d := Nat.choose_pos (Nat.div_le_self _ _)
lemma norm_pos (G : SimpleGraph V) (S : Finset V) : 0 < norm G S :=
 prod_pos fun _ _ => by exact_mod_cast ek _
lemma ki (h : T ⊆ S) : norm G S = norm G (S \ T) * norm G T :=
 (prod_sdiff h).symm
lemma o5 (G : SimpleGraph V) : (bs G ∅).card = 1 := by
 rw [card_eq_one]
 refine ⟨fun _ => ∅,?_⟩
 ext X
 rw [cZ,mem_singleton]
 constructor
 ·intro h
  exact funext fun i => h.off _ (by simp)
 ·rintro rfl
  exact ⟨⟨fun _ => empty_subset _,by simp,fun _ _ => rfl⟩,by simp⟩
lemma mU (he : ag G) :
  (2:ℝ)^((flags G).card/2) * (∏ i, scale (deg G i)) = norm G univ := by
 have h := fi he ∅
 have hz : edges G ∅ = 0 := by simp [edges,inside,bits]
 rw [hz,r6 he,fj,o5,i4 he,sdiff_empty,
  pow_zero,one_mul,one_mul,one_mul,Nat.cast_prod] at h
 exact h.symm
lemma ee (he : ag G) (S : Finset V) :
  (2:ℝ)^(edges G S) * (bs G S).card = F G S * norm G S := by
 have h := fi he S
 rw [fj,i4 he,Nat.cast_mul,Nat.cast_prod,mul_assoc (F G S),
  mU he,ki (G:=G) (subset_univ S)] at h
 apply mul_right_cancel₀ (norm_pos G (univ \ S)).ne'
 change (2:ℝ)^(edges G S) * ((bs G S).card * norm G (univ \ S)) =
  F G S * (norm G (univ \ S) * norm G S) at h
 linarith only [h]
end ab.an
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
def a5 (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
 Adj i j := i ∈ S ∧ j ∈ S ∧ G.Adj i j
 symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
 loopless := ⟨fun _ h => h.2.2.ne rfl⟩
def ah (S : Finset V) := a5 ⊤ S
def core (B W : Finset V) : SimpleGraph V where
 Adj i j := (ah (B ∪ W)).Adj i j ∧ (i ∈ B ∨ j ∈ B)
 symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
 loopless := ⟨fun _ h => h.1.ne rfl⟩
omit [Fintype V] in
@[simp] lemma j7 : (a5 G S).Adj i j ↔ i ∈ S ∧ j ∈ S ∧ G.Adj i j := Iff.rfl
omit [Fintype V] in
@[simp] lemma bO :
  (ah S).Adj i j ↔ i ∈ S ∧ j ∈ S ∧ i ≠ j := by
 rw [ah,j7,SimpleGraph.top_adj]
omit [Fintype V] in
@[simp] lemma j8 : (core B W).Adj i j ↔
  (i ∈ B ∪ W ∧ j ∈ B ∪ W ∧ i ≠ j) ∧ (i ∈ B ∨ j ∈ B) := by
 change (ah (B ∪ W)).Adj i j ∧ _ ↔ _
 rw [bO]
lemma cF (hi : i ∈ U) : deg (ah U) i = U.card - 1 := by
 have he : bk (ah U) i = U.erase i := by
  ext j
  simp [hi,ne_comm,and_comm]
 rw [deg,he,card_erase_of_mem hi]
lemma fa (hi : i ∉ U) : deg (ah U) i = 0 := by
 have he : bk (ah U) i = ∅ := by ext; simp [hi]
 rw [deg,he,card_empty]
lemma lR (hu : U.card = d+1) (hd : Even d) :
  ag (ah U) := by
 intro i
 by_cases hi : i ∈ U
 ·rwa [cF hi,hu,Nat.add_sub_cancel]
 ·simp [fa hi]
lemma gH (h : Disjoint B W) : eL (core B W) B W := by
 refine ⟨h,?_,?_⟩
 ·intro i hi
  have hn : i ∉ B := disjoint_right.mp h hi
  ext j
  rw [aC,j8]
  refine ⟨fun hh => hh.2.resolve_left hn,fun hj => ?_⟩
  exact ⟨⟨mem_union_right _ hi,mem_union_left _ hj,fun e => hn (e.symm ▸ hj)⟩,Or.inr hj⟩
 ·intro i hi j hj hn
  refine ⟨hn,fun x hx => ?_⟩
  simp [hi,hj,hx.1.symm,hx.2.symm]
omit [Fintype V] in
lemma ke (B W : Finset V) (i j : V) :
  (ah (B ∪ W)).Adj i j ↔ (core B W).Adj i j ∨ (ah W).Adj i j := by
 simp only [bO,j8,mem_union]
 tauto
omit [Fintype V] in
lemma cR (h : Disjoint B W) (he : (core B W).Adj i j) :
  ¬(ah W).Adj i j := by
 intro hx
 exact he.2.elim (fun hh => disjoint_left.mp h hh hx.1)
  (fun hh => disjoint_left.mp h hh hx.2.1)
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
lemma eY (X : aP V) : (bits X).card = ∑ i, (X i).card := by
 have h := sum_fiberwise_of_maps_to (s:=bits X) (t:=univ) (g:=Prod.fst)
  (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
 simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,dx,cC] at h
 exact h.symm
lemma dz (G : SimpleGraph V) (S : Finset V) :
  flags (a5 G S) = inside G S := by
 ext ⟨i,j⟩
 rw [dq,dy,ai,j7]
lemma pK (G : SimpleGraph V) : flags G = bits (bk G) := by
 ext ⟨i,j⟩; simp
lemma qN (G : SimpleGraph V) : (flags G).card = ∑ i, deg G i := by
 rw [pK,eY]; rfl
lemma kQ (hx : av G X) :
  2*(∑ i, (X i).card) = (flags G).card := by
 have hp : aw.cM (flags G) (bits X) (reverse G) := by
  refine ⟨ej _,?_⟩
  rintro ⟨i,j⟩ h
  have he := dq.mp h
  simp only [reverse,if_pos he,Prod.swap_prod_mk,aN,hx.reverse he.symm]
 rw [← eY]
 exact hp.balance (b8 hx.sub)
lemma ja (G : SimpleGraph V) (S : Finset V) :
  2 * edges G S = (inside G S).card := by
 have hp : Even (inside G S).card :=
  aw.cu (e7 G S) le_rfl (e7 G S).cU
 rw [edges,Nat.mul_div_cancel' (even_iff_two_dvd.mp hp)]
lemma dQ (U : Finset V) :
  (flags (ah U)).card = U.card * (U.card-1) := by
 rw [qN,← sum_subset (subset_univ U) (fun i _ hi => fa hi),
  sum_congr rfl (fun _ hi => cF hi),sum_const,nsmul_eq_mul,Nat.cast_id]
lemma po (h : an.State G S X) :
  av (a5 G S) (project (a5 G S) X) := by
 apply jE (fun _ _ h => (aJ.mp h).2)
 intro i j e
 rw [aJ,aJ,and_iff_left e,and_iff_left e.symm]
 exact h.flip i j (ai.mpr e)
lemma nQ (h : an.State (ah (B ∪ W)) W X) :
  av (ah W) (project (ah W) X) := by
 have he : a5 (ah (B ∪ W)) W = ah W := by
  ext i j
  simp only [j7,bO,mem_union]
  tauto
 have hh := po h
 rwa [he] at hh
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
lemma uZ (V : Type) [Fintype V] : epsilon (⊥ : SimpleGraph V) = 1 := by
 have he : ∀ i, bk (⊥ : SimpleGraph V) i = ∅ := by intro i; ext; simp
 let hs : EO (⊥ : SimpleGraph V) := by
  refine ⟨fun _ => ∅,⟨?_,?_⟩,?_⟩
  ·simp
  ·simp
  ·simp [Balanced,deg,he]
 rw [cI,Fintype.card_eq_one_iff]
 refine ⟨hs,fun Y => ?_⟩
 apply Subtype.ext
 funext i
 have h := Y.property.1.sub i
 rw [he] at h
 exact subset_empty.mp h
lemma j6 (U : Finset V) :
  epsilon (ah U) = ar U.card := by
 have h : bh (ah U) (fun i => i ∈ U) := fun _ _ e _ => e.2.1
 have h1 : part (ah U) (fun i => i ∈ U) = ⊤ := by
  ext i j
  change (ah U).Adj i.val j.val ↔ _
  rw [bO,SimpleGraph.top_adj]
  simp only [i.property,j.property,true_and,ne_eq,Subtype.val_inj]
 have h2 : part (ah U) (fun i => i ∉ U) = ⊥ := by
  ext i j
  change (ah U).Adj i.val j.val ↔ _
  simp [i.property]
 rw [h.lu,h1,h2,uZ,mul_one,iZ]
 rw [Fintype.card_subtype]
 simp
def gZ (X Y : aP V) : aP V := fun i => X i ∪ Y i
omit [Fintype V] in
lemma pl (hb : Disjoint B W) (hx : av (core B W) X) (hy : av (ah W) Y) :
  av (ah (B ∪ W)) (gZ X Y) := by
 constructor
 ·intro i j
  rw [ke,hx.cover,hy.cover,gZ,gZ,mem_union,mem_union]
  tauto
 intro i j hi hj
 rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
 ·exact hx.disjoint _ _ hi hj
 ·exact cR hb (hx.adj hi) (hy.adj hj).symm
 ·exact cR hb (hx.adj hj) (hy.adj hi).symm
 ·exact hy.disjoint _ _ hi hj
omit [Fintype V] in
lemma gN (hb : Disjoint B W) (hx : av (core B W) X)
  (hy : av (ah W) Y) (i : V) :
  (gZ X Y i).card = (X i).card + (Y i).card :=
 card_union_of_disjoint (disjoint_left.mpr fun _ h h' => cR hb (hx.adj h) (hy.adj h'))
lemma mK (hb : Disjoint B W) (hx : av (core B W) X)
  (hy : av (ah W) Y) :
  project (core B W) (gZ X Y) = X := by
 ext i j
 rw [aJ,gZ,mem_union]
 exact ⟨fun h => h.1.resolve_right (fun h' => cR hb h.2 (hy.adj h')),
  fun h => ⟨Or.inl h,hx.adj h⟩⟩
lemma qI (hb : Disjoint B W) (hx : av (core B W) X)
  (hy : av (ah W) Y) :
  project (ah W) (gZ X Y) = Y := by
 ext i j
 rw [aJ,gZ,mem_union]
 exact ⟨fun h => h.1.resolve_left (fun h' => cR hb (hx.adj h') h.2),
  fun h => ⟨Or.inr h,hy.adj h⟩⟩
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
def cb (B W : Finset V) (m : ℕ) (Y : aP V) (i : V) :=
 if i ∈ W then m-(Y i).card else if i ∈ B then m else 0
def dr (B W : Finset V) (Y : aP V) :=
 (bs (ah (B ∪ W)) W).filter (fun X => project (ah W) X = Y)
def cJ (B W : Finset V) (Y : aP V) :=
 ((directed (ah (B ∪ W))).filter (Balanced (ah (B ∪ W)))).filter
   (fun X => project (ah W) X = Y)
@[simp] lemma ei : X ∈ dr B W Y ↔
  an.State (ah (B ∪ W)) W X ∧ project (ah W) X = Y := by
 simp [dr]
@[simp] lemma rf : X ∈ cJ B W Y ↔
  (av (ah (B ∪ W)) X ∧ Balanced (ah (B ∪ W)) X) ∧
    project (ah W) X = Y := by
 simp [cJ]
def toB (B : Finset V) (X : aP V) : aP V := fun i => X i ∩ B
lemma fw (hb : Disjoint B W) (hx : X ∈ dr B W Y) (hi : i ∈ W) :
  X i = toB B X i ∪ Y i ∧ Disjoint (toB B X i) (Y i) := by
 obtain ⟨hs,rfl⟩ := ei.mp hx
 constructor
 ·ext j
  rw [mem_union,toB,mem_inter,aJ,bO]
  have h : j ∈ X i → (i ∈ B ∪ W ∧ j ∈ B ∪ W ∧ i ≠ j) :=
   fun h => bO.mp (aC.mp (hs.sub i h))
  simp only [mem_union] at h
  tauto
 ·exact disjoint_left.mpr fun j hj hy =>
   disjoint_left.mp hb (mem_inter.mp hj).2 (aJ.mp hy).2.2.1
lemma dR (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
  (hx : X ∈ dr B W Y) (hi : i ∈ W) :
  (toB B X i).card = cb B W m Y i ∧ (Y i).card ≤ m := by
 have h := (ei.mp hx).1.bal i hi
 obtain ⟨he,hs⟩ := fw hb hx hi
 rw [he,card_union_of_disjoint hs,cF (mem_union_right B hi),hd] at h
 rw [cb,if_pos hi]
 omega
lemma rM (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
  (hx : (dr B W Y).Nonempty) (i : V) (hi : i ∈ W) : cb B W m Y i ≤ B.card := by
 obtain ⟨X,hX⟩ := hx
 rw [← (dR hb hd hX hi).1]
 exact card_le_card inter_subset_right
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
lemma nd (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1) (Y : aP V) :
  ((dr B W Y).card:ℝ) ≤ normal W B.card (cb B W m Y) := by
 let L := fun i : V => if i ∈ W then B.powersetCard (cb B W m Y i) else {∅}
 have hs : (dr B W Y).card ≤ (Fintype.piFinset L).card := by
  apply card_le_card_of_injOn (toB B)
  ·intro X hx
   refine Fintype.mem_piFinset.mpr (fun i => ?_)
   by_cases hi : i ∈ W
   ·rw [show L i = _ from if_pos hi,mem_powersetCard]
    exact ⟨inter_subset_right,(dR hb hd hx hi).1⟩
   ·simp [L,hi,toB,(ei.mp hx).1.off i hi]
  ·intro X hx Z hz he
   funext i
   by_cases hi : i ∈ W
   ·rw [(fw hb hx hi).1,(fw hb hz hi).1,he]
   ·rw [(ei.mp hx).1.off i hi,(ei.mp hz).1.off i hi]
 apply (Nat.cast_le.mpr hs).trans_eq
 rw [Fintype.card_piFinset,Nat.cast_prod,normal,← prod_subset (subset_univ W) (f:=fun i => ((L i).card:ℝ))
  (by intro i _ hi; simp [L,hi])]
 exact prod_congr rfl fun i hi => by simp [L,hi]
omit [Fintype V] in
lemma uo (hy : av (ah W) Y) (hi : i ∉ W) : Y i = ∅ :=
 eq_empty_of_forall_notMem (fun _ h => hi (hy.adj h).1)
lemma s5 (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
  (hy : av (ah W) Y) (h0 : (dr B W Y).Nonempty)
  (hx : X ∈ d7 (core B W) (cb B W m Y)) :
  gZ X Y ∈ cJ B W Y := by
 obtain ⟨hx,hs⟩ := a8.mp hx
 refine rf.mpr ⟨⟨pl hb hx hy,fun i => ?_⟩,qI hb hx hy⟩
 rw [gN hb hx hy,hs,cb]
 by_cases hi : i ∈ W
 ·obtain ⟨Z,hz⟩ := h0
  rw [if_pos hi,Nat.sub_add_cancel (dR hb hd hz hi).2,
   cF (mem_union_right B hi),hd,Nat.add_sub_cancel]
 rw [if_neg hi,uo hy hi,card_empty,add_zero]
 by_cases hi' : i ∈ B
 ·rw [if_pos hi',cF (mem_union_left W hi'),hd,Nat.add_sub_cancel]
 rw [if_neg hi',fa (show i ∉ B ∪ W by simp [hi,hi']),mul_zero]
lemma ni (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
  (hy : av (ah W) Y) (h0 : (dr B W Y).Nonempty) :
  count (core B W) (cb B W m Y) ≤ ((cJ B W Y).card:ℝ) := by
 apply Nat.cast_le.mpr
 refine card_le_card_of_injOn (fun X => gZ X Y)
  (fun _ hx => s5 hb hd hy h0 hx) ?_
 intro X hx Z hz he
 change gZ X Y = gZ Z Y at he
 rw [← mK hb (a8.mp hx).1 hy,← mK hb (a8.mp hz).1 hy,he]
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
lemma pU (hx : av (ah U) X) (hd : U.card = 2*m+1) :
  (∑ i ∈ U, (X i).card) = U.card * m := by
 have h := kQ hx
 rw [dQ,← sum_subset (subset_univ U) (f:=fun i => (X i).card)
  (fun i _ hi => by rw [uo hx hi,card_empty]),hd,Nat.add_sub_cancel] at h
 rw [hd]
 apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
 rw [h]
 ring
lemma pP (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
  (ht : ∀ i ∈ B, t i = m) (hx : X ∈ d7 (core B W) t)
  (hy : av (ah W) Y) :
  (∑ i ∈ W, (t i + (Y i).card)) = W.card * m := by
 obtain ⟨hx,hs⟩ := a8.mp hx
 have hh := pU (pl hb hx hy) hd
 have h1 (i) (hi : i ∈ B) : (gZ X Y i).card = m := by
  rw [gN hb hx hy,hs,ht _ hi,uo hy (disjoint_left.mp hb hi),card_empty,add_zero]
 rw [sum_union hb,sum_congr rfl h1,sum_const,nsmul_eq_mul,Nat.cast_id,
  sum_congr rfl (show ∀ i ∈ W, (gZ X Y i).card = t i + (Y i).card from
   fun _ _ => by rw [gN hb hx hy,hs]),card_union_of_disjoint hb,add_mul] at hh
 exact Nat.add_left_cancel hh
lemma kP (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
  (ht : ∀ i ∈ B, t i = m) (hx : X ∈ d7 (core B W) t)
  (hy : av (ah W) Y) (h0 : (dr B W Y).Nonempty) :
  Match W B.card t (cb B W m Y) := by
 refine ⟨?_,?_,rM hb hd h0⟩
 ·have h1 := pP hb hd ht hx hy
  obtain ⟨Z,hz⟩ := h0
  have h2 (i) (hi : i ∈ W) : cb B W m Y i + (Y i).card = m := by
   rw [cb,if_pos hi,Nat.sub_add_cancel (dR hb hd hz hi).2]
  have hh := sum_congr rfl h2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← h1,sum_add_distrib] at hh
  exact Nat.add_right_cancel hh
 intro i hi
 rw [cb,if_neg hi]
 by_cases hi' : i ∈ B
 ·rw [if_pos hi',ht i hi']
 have hh : X i = ∅ := eq_empty_of_forall_notMem fun j hj =>
  (show i ∉ B ∪ W by simp [hi,hi']) ((a8.mp hx).1.adj hj).1.1
 rw [if_neg hi',← (a8.mp hx).2,hh,card_empty]
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
lemma pT (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
  (hm : 2 ≤ m) (ht : ∀ i ∈ B, t i = m) (he : b7 W t)
  (hy : av (ah W) Y) :
  ((dr B W Y).card:ℝ) * count (core B W) t ≤
    normal W B.card t * (cJ B W Y).card := by
 have hpos : 0 ≤ normal W B.card t * ((cJ B W Y).card:ℝ) :=
  mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
 by_cases h0 : (dr B W Y).Nonempty
 ·by_cases hx : (d7 (core B W) t).Nonempty
  ·obtain ⟨X,hX⟩ := hx
   have h1 := kP hb hd ht hX hy h0
   have h2 (i) (hi : i ∈ W) : t i ≤ B.card := by
    have hh := card_le_card ((a8.mp hX).1.sub i)
    rwa [(gH hb).row i hi,(a8.mp hX).2] at hh
   exact le_trans (mul_le_mul_of_nonneg_right (nd hb hd Y) (pe _ _))
    (le_trans ((gH hb).t9 he h2 ht hm h1).2
          (mul_le_mul_of_nonneg_left (ni hb hd hy h0) (e6 h2).le))
  ·rw [count,not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero,mul_zero]
   exact hpos
 ·rw [not_nonempty_iff_eq_empty.mp h0,card_empty,Nat.cast_zero,zero_mul]
  exact hpos
lemma rH (B W : Finset V) :
  (∑ Y ∈ directed (ah W), ((dr B W Y).card:ℝ)) =
    (bs (ah (B ∪ W)) W).card := by
 have hh := sum_fiberwise_of_maps_to (s:=bs (ah (B ∪ W)) W)
  (t:=directed (ah W)) (g:=project (ah W))
  (fun _ h => b6.mpr (nQ (cZ.mp h))) (fun _ => (1:ℝ))
 simp only [sum_const,nsmul_eq_mul,mul_one] at hh
 exact hh
lemma rV (B W : Finset V) :
  (∑ Y ∈ directed (ah W), ((cJ B W Y).card:ℝ)) =
    ar (B ∪ W).card := by
 have hl : ah W ≤ ah (B ∪ W) := by
  intro i j e
  exact ⟨mem_union_right _ e.1,mem_union_right _ e.2.1,e.2.2⟩
 have hh := sum_fiberwise_of_maps_to
  (s:=(directed (ah (B ∪ W))).filter (Balanced (ah (B ∪ W))))
  (t:=directed (ah W)) (g:=project (ah W))
  (fun _ h => b6.mpr (iS hl (b6.mp (mem_filter.mp h).1)))
  (fun _ => (1:ℝ))
 simp only [sum_const,nsmul_eq_mul,mul_one,vB,j6] at hh
 exact hh
lemma qb (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
  (hm : 2 ≤ m) (ht : ∀ i ∈ B, t i = m) (he : b7 W t) :
  ((bs (ah (B ∪ W)) W).card:ℝ) * count (core B W) t ≤
    normal W B.card t * ar (B ∪ W).card := by
 rw [← rH,← rV B W,sum_mul,mul_sum]
 exact sum_le_sum (fun _ h => pT hb hd hm ht he (b6.mp h))
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
def aZ (W : Finset V) := W.card * (W.card-1) / 2
lemma hE (B W : Finset V) :
  edges (ah (B ∪ W)) W = aZ W := by
 have he : a5 (ah (B ∪ W)) W = ah W := by
  ext i j
  simp only [j7,bO,mem_union]
  tauto
 rw [edges,← dz,he,dQ]
 rfl
lemma eT (W : Finset V) : 2*aZ W = W.card*(W.card-1) := by
 have he := ja (ah (W ∪ W)) W
 have ht : a5 (ah (W ∪ W)) W = ah W := by
  ext i j; simp; tauto
 rwa [hE,← dz,ht,dQ] at he
lemma lD (hs : W ⊆ U) (hd : U.card = d+1) :
  an.norm (ah U) W = (central d:ℝ)^W.card := by
 have he (i) (hi : i ∈ W) : deg (ah U) i = d := by
  rw [cF (hs hi),hd,Nat.add_sub_cancel]
 rw [an.norm]
 simp only [prod_congr rfl (show ∀ i ∈ W, (central (deg (ah U) i):ℝ) =
  (central d:ℝ) from fun i hi => by rw [he i hi]),prod_const]
lemma m4 (hd : (B ∪ W).card = 2*m+1) :
  (central (2*m):ℝ)^W.card ≤
    (2:ℝ)^(aZ W) * (bs (ah (B ∪ W)) W).card := by
 have he := lR hd (even_two_mul _)
 rw [← hE B W, ee he,lD subset_union_right hd]
 exact le_mul_of_one_le_left (by positivity) (F_ge he _)
lemma qG (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
  (hm : 2 ≤ m) (ht : ∀ i ∈ B, t i = m) (he : b7 W t) :
  (central (2*m):ℝ)^W.card * count (core B W) t ≤
    (2:ℝ)^(aZ W) * normal W B.card t * ar (B ∪ W).card := by
 apply le_trans (mul_le_mul_of_nonneg_right (m4 hd) (pe _ _))
 rw [mul_assoc,mul_assoc]
 exact mul_le_mul_of_nonneg_left (qb hb hd hm ht he) (by positivity)
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
variable {c l : ℕ}
lemma m6 (hc : Even c) (hl : l ≤ c) (hu : c ≤ l+1)
  (h1 : a ≤ c/2) (h2 : c/2 ≤ a+(c-l)) :
  2^(c-l)*l.choose a = central c := by
 unfold central
 by_cases he : c = l
 ·have ha : a = c/2 := by omega
  simp [ha,he]
 obtain ⟨m,hm⟩ := hc
 obtain ⟨j,hj⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
 have h : l = j+(j+1) := by omega
 have heq : l.choose j = l.choose (j+1) := Nat.choose_symm_of_eq_add h
 have he' : c = l+1 := by omega
 rw [show c-l = 1 by omega,show c/2 = j+1 by omega,he',Nat.choose_succ_succ,heq,pow_one,
  two_mul]
 rcases (show a = j ∨ a = j+1 by omega) with rfl|rfl
 ·rw [heq]
 ·rfl
structure c2 (W : Finset V) (l c : ℕ) (t : V → ℕ) : Prop where
 even : Even c
 low : l ≤ c
 high : c ≤ l+1
 range : ∀ i ∈ W, t i ≤ c/2 ∧ c/2 ≤ t i+(c-l)
omit [Fintype V] in
lemma c2.balanced (h : c2 W l c t) : b7 W t := by
 intro i hi j hj
 have h1 := (h.range i hi).1
 have h2 := (h.range j hj).2
 have h3 := h.high
 omega
omit [Fintype V] in
lemma c2.eval (h : c2 W l c t) :
  (2:ℝ)^((c-l)*W.card) * normal W l t = (central c:ℝ)^W.card := by
 rw [normal,pow_mul,← prod_const,← prod_mul_distrib,← prod_const]
 apply prod_congr rfl
 intro i hi
 exact_mod_cast m6 h.even h.low h.high (h.range i hi).1 (h.range i hi).2
lemma ql (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
  (hm : 2 ≤ m) (ht : ∀ i ∈ B, t i = m) (he : c2 W B.card c t) :
  (2:ℝ)^((c-B.card)*W.card) * (central (2*m):ℝ)^W.card * count (core B W) t ≤
    (2:ℝ)^(aZ W) * (central c:ℝ)^W.card * ar (B ∪ W).card := by
 rw [← he.eval]
 linarith only [mul_le_mul_of_nonneg_left (qG hb hd hm ht he.balanced)
  (show 0 ≤ (2:ℝ)^((c-B.card)*W.card) by positivity)]
end ab.aq
namespace ab.aq
open Real Finset
open scoped Classical
open an cS
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
 {X Y : aP V} {P : cX V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
lemma qA (hx : av G X) (hy : av G Y) :
  bits (aS X Y) ∈ aw.classes (flags G) (reverse G) := by
 refine aw.al.mpr ⟨b8 (gz hx.sub hy.sub),?_⟩
 rintro ⟨i,j⟩
 by_cases h : G.Adj i j
 ·simp only [reverse,if_pos h,Prod.swap_prod_mk,aN,aS,mem_symmDiff,
   hx.reverse h,hy.reverse h]
  tauto
 ·simp [reverse,h]
lemma u3 (G : SimpleGraph V) :
  (directed G).card ≤ 2^((flags G).card/2) := by
 rw [← (ej G).gw]
 rcases (directed G).eq_empty_or_nonempty with he|⟨X,hx⟩
 ·simp [he]
 refine card_le_card_of_injOn (fun Y => bits (aS X Y))
  (fun _ hy => qA (b6.mp hx) (b6.mp hy)) ?_
 intro Y _ Z _ he
 have hh := congrArg (fun A => aS X (aK A)) he
 simpa only [cC,cG] using hh
lemma uA (G : SimpleGraph V) (W : Finset V) :
  (directed (a5 G W)).card ≤ 2^(edges G W) := by
 rw [edges,← dz]
 exact u3 _
end ab.aq
namespace ab.an
open Real Finset aw
open scoped Classical
open aq aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
 {i j u v : V} {X Y Z D : aP V} {d m c : ℕ}
namespace aA
variable (h : aA G S B W d)
include h
lemma ef : B ∪ W ⊆ S := union_subset h.toBlock.sub h.f8
lemma order : (B ∪ W).card = d+1 := by
 rw [card_union_of_disjoint h.sep,add_comm,h.total]
lemma j5 (he : ag G) (hi : i ∈ B ∪ W) : Full G S i :=
 (mem_union.mp hi).elim (h.full i) (fun hi => (h.bf he hi).1)
lemma kE (hi : i ∈ B) : bk (core B W) i = bk G i := by
 ext j
 have hs := h.bK hi
 rw [aC,j8,← hs]
 simp only [hi,true_or,and_true,mem_insert,aC,true_and]
 have hh : G.Adj i j → i ≠ j := fun e => e.ne
 grind
lemma ua : core B W ≤ G := by
 intro i j e
 rcases e.2 with hi|hj
 ·exact aC.mp (show j ∈ bk G i by rw [← h.kE hi]; exact aC.mpr e)
 exact (aC.mp (show i ∈ bk G j by rw [← h.kE hj]; exact aC.mpr e.symm)).symm
lemma qa : core B W ≤ a5 G S :=
 fun _ _ e => ⟨h.ef e.1.1,h.ef e.1.2.1,h.ua e⟩
lemma lQ (hx : State G S X) :
  av (core B W) (project (core B W) X) := by
 refine aq.jE (fun _ _ h => (aJ.mp h).2) ?_
 intro i j e
 rw [aJ,aJ,and_iff_left e,and_iff_left e.symm]
 exact hx.flip _ _ (ai.mpr (h.qa e))
lemma ie (hx : State G S X) (hi : i ∈ B) :
  project (core B W) X i = X i := by
 rw [project,h.kE hi,inter_eq_left.mpr (hx.sub i)]
lemma dd (X : aP V) (hi : i ∈ W) :
  project (core B W) X i = X i ∩ B := by
 rw [project,(gH h.sep).row _ hi]
lemma eR (hx : State G S X) (i : V) (hi : i ∈ B) :
  (project (core B W) X i).card = d/2 := by
 rw [h.ie hx hi]
 have ht := hx.bal i (h.toBlock.sub hi)
 rw [h.toBlock.cK hi] at ht
 omega
lemma pB (he : ag G) (hx : State G S X) (hi : i ∈ W) :
  (project (core B W) X i).card ≤ deg G i / 2 ∧
  deg G i / 2 ≤ (project (core B W) X i).card + (deg G i - B.card) := by
 rw [h.dd X hi]
 have hz := hx.bal i (h.f8 hi)
 have ha := (h.bf he hi).2.1
 have hs : X i \ B ⊆ bk G i \ B := fun j hh =>
  mem_sdiff.mpr ⟨hx.sub i (mem_sdiff.mp hh).1,(mem_sdiff.mp hh).2⟩
 have hc := card_le_card hs
 rw [card_sdiff_of_subset (h.sub hi),← deg] at hc
 have hh := card_sdiff_add_card_inter (X i) B
 omega
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
def fP (G : SimpleGraph V) (B W : Finset V) (i : V) := bk G i \ (B ∪ W)
def ko (G : SimpleGraph V) (W : Finset V) (i : V) := W.erase i \ bk G i
namespace aA
variable (h : aA G S B W d)
include h
lemma vM (hi : i ∈ W) :
  (B ∪ W) \ bk G i = insert i (ko G W i) := by
 ext j
 by_cases he : j = i
 ·subst j
  simp [hi]
 have hb : j ∈ B → j ∈ bk G i := fun hj => h.sub hi hj
 simp only [mem_sdiff,mem_union,mem_insert,he,ko,mem_erase]
 tauto
lemma qR (hi : i ∈ W) :
  (ko G W i).card + deg G i = d + (fP G B W i).card := by
 have h1 := card_sdiff_add_card_inter (B ∪ W) (bk G i)
 have h2 := card_sdiff_add_card_inter (bk G i) (B ∪ W)
 rw [h.vM hi,card_insert_of_notMem (by simp [ko]),h.order] at h1
 rw [inter_comm (bk G i),← deg,← fP] at h2
 omega
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aq aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
 {i j u v : V} {X Y Z D : aP V} {d m c : ℕ}
def boundary (G : SimpleGraph V) (S B W : Finset V) (X : aP V) :=
 (trim (S \ (B ∪ W)) X,project (a5 G W) X)
def slice (G : SimpleGraph V) (S B W : Finset V) (p : aP V × aP V) :=
 (bs G S).filter fun X => boundary G S B W X = p
variable {p : aP V × aP V}
@[simp] lemma mem_slice : X ∈ slice G S B W p ↔
  State G S X ∧ boundary G S B W X = p := by simp [slice]
lemma fQ (hx : X ∈ slice G S B W p) (hz : Z ∈ slice G S B W p)
  (hi : i ∉ B ∪ W) : X i = Z i := by
 obtain ⟨hx,h1⟩ := mem_slice.mp hx
 obtain ⟨hz,h2⟩ := mem_slice.mp hz
 by_cases hs : i ∈ S
 ·have hh := congrFun (congrArg Prod.fst (h1.trans h2.symm)) i
  have ht : i ∈ S \ (B ∪ W) := mem_sdiff.mpr ⟨hs,hi⟩
  simpa only [boundary,eX ht] using hh
 rw [hx.off _ hs,hz.off _ hs]
lemma ox (hx : X ∈ slice G S B W p) (hz : Z ∈ slice G S B W p)
  (hi : i ∈ W) (hj : j ∈ W) (e : G.Adj i j) : j ∈ X i ↔ j ∈ Z i := by
 have hh := congrFun (congrArg Prod.snd
  ((mem_slice.mp hx).2.trans (mem_slice.mp hz).2.symm)) i
 change project (a5 G W) X i = project (a5 G W) Z i at hh
 have h1 := congrArg (fun A => j ∈ A) hh
 simpa [hi,hj,e] using Iff.of_eq h1
namespace aA
variable (h : aA G S B W d)
include h
lemma jY (hx : X ∈ bs G S) :
  boundary G S B W X ∈ bs G (S \ (B ∪ W)) ×ˢ directed (a5 G W) := by
 have hs := cZ.mp hx
 refine mem_product.mpr ⟨cZ.mpr (hs.restrict sdiff_subset),b6.mpr ?_⟩
 apply aq.jE (fun _ _ ha => (aJ.mp ha).2)
 intro i j e
 rw [aJ,aJ,and_iff_left e,and_iff_left e.symm]
 exact hs.flip _ _ (ai.mpr ⟨h.f8 e.1,h.f8 e.2.1,e.2.2⟩)
lemma i3 (he : ag G) (hx : X ∈ slice G S B W p)
  (hz : Z ∈ slice G S B W p) (hi : i ∈ W) : X i \ B = Z i \ B := by
 ext j
 rw [mem_sdiff,mem_sdiff]
 by_cases hj : j ∈ B
 ·simp [hj]
 have h1 := (mem_slice.mp hx).1
 have h2 := (mem_slice.mp hz).1
 by_cases e : G.Adj i j
 ·by_cases hw : j ∈ W
  ·rw [ox hx hz hi hw e]
  have hn : j ∈ aE G S i := gS (h.bf he hi).1 e
  rw [h1.flip _ _ hn,h2.flip _ _ hn,
   fQ hx hz (show j ∉ B ∪ W by simp [hj,hw])]
 have h3 : j ∉ X i := fun u => e (aC.mp (h1.sub _ u))
 have h4 : j ∉ Z i := fun u => e (aC.mp (h2.sub _ u))
 simp [h3,h4]
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aq aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
 {i j u v : V} {X Y Z D : aP V} {d m c : ℕ}
variable {p : aP V × aP V}
namespace aA
variable (h : aA G S B W d)
include h
lemma lk (he : ag G) (hx : X ∈ slice G S B W p)
  (hz : Z ∈ slice G S B W p) (i : V) :
  (project (core B W) X i).card = (project (core B W) Z i).card := by
 have h1 := (mem_slice.mp hx).1
 have h2 := (mem_slice.mp hz).1
 by_cases hi : i ∈ B
 ·rw [h.eR h1 i hi,h.eR h2 i hi]
 by_cases hi' : i ∈ W
 ·rw [h.dd _ hi',h.dd _ hi']
  have h3 := card_sdiff_add_card_inter (X i) B
  have h4 := card_sdiff_add_card_inter (Z i) B
  rw [h.i3 he hx hz hi'] at h3
  have h5 := h1.bal _ (h.f8 hi')
  have h6 := h2.bal _ (h.f8 hi')
  omega
 rw [project,project,fQ hx hz (show i ∉ B ∪ W by simp [hi,hi'])]
lemma hQ (he : ag G) (p : aP V × aP V) :
  Set.InjOn (project (core B W)) (↑(slice G S B W p) : Set (aP V)) := by
 intro X hx Z hz hh
 funext i
 have hi := congrFun hh i
 by_cases hb : i ∈ B
 ·rwa [h.ie (mem_slice.mp hx).1 hb,h.ie (mem_slice.mp hz).1 hb] at hi
 by_cases hw : i ∈ W
 ·rw [h.dd _ hw,h.dd _ hw] at hi
  rw [← sdiff_union_inter (X i) B,h.i3 he hx hz hw,hi,sdiff_union_inter]
 exact fQ hx hz (by simp [hb,hw])
lemma pv (he : ag G) (hx : X ∈ slice G S B W p) :
  ((slice G S B W p).card:ℝ) ≤
    aq.count (core B W) (fun i => (project (core B W) X i).card) := by
 apply Nat.cast_le.mpr
 exact card_le_card_of_injOn _ (fun _ hz => a8.mpr
  ⟨h.lQ (mem_slice.mp hz).1,h.lk he hz hx⟩) (h.hQ he p)
lemma pS (he : ag G) (hm : 4 ≤ d)
  (hc : ∀ i ∈ W, deg G i = c) (hu : c ≤ B.card+1) (p : aP V × aP V) :
  (2:ℝ)^((c-B.card)*W.card) * (central d:ℝ)^W.card * (slice G S B W p).card ≤
    (2:ℝ)^(aZ W) * (central c:ℝ)^W.card * ar (d+1) := by
 rcases (slice G S B W p).eq_empty_or_nonempty with hs|⟨X,hx⟩
 ·rw [hs,card_empty,Nat.cast_zero,mul_zero]
  positivity
 have hm' : d = 2*(d/2) := by obtain ⟨n,hn⟩ := h.toBlock.even he; omega
 have hd : (B ∪ W).card = 2*(d/2)+1 := by rw [h.order,← hm']
 have hp := (mem_slice.mp hx).1
 have hr : c2 W B.card c (fun i => (project (core B W) X i).card) := by
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) h.cV)
  refine ⟨(hc w hw) ▸ he w,(h.bf he hw).2.1.trans_eq (hc w hw),hu,?_⟩
  intro i hi
  rw [← hc i hi]
  exact h.pB he hp hi
 have hh := ql h.sep hd (by omega) (h.eR hp) hr
 rw [h.order,← hm'] at hh
 exact (mul_le_mul_of_nonneg_left (h.pv he hx) (by positivity)).trans hh
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aq aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
 {i j u v : V} {X Y Z D : aP V} {d m c : ℕ}
namespace aA
variable (h : aA G S B W d)
include h
lemma tb :
  (∑ p ∈ bs G (S \ (B ∪ W)) ×ˢ directed (a5 G W),
    ((slice G S B W p).card:ℝ)) = (bs G S).card := by
 have hh := sum_fiberwise_of_maps_to (s:=bs G S)
  (t:=bs G (S \ (B ∪ W)) ×ˢ directed (a5 G W)) (g:=boundary G S B W)
  (fun _ hv => h.jY hv) (fun _ => (1:ℝ))
 simp only [sum_const,nsmul_eq_mul,mul_one] at hh
 exact hh
lemma rS (he : ag G) (hm : 4 ≤ d)
  (hc : ∀ i ∈ W, deg G i = c) (hu : c ≤ B.card+1) :
  (2:ℝ)^((c-B.card)*W.card) * (central d:ℝ)^W.card * (bs G S).card ≤
    (bs G (S \ (B ∪ W))).card * (2:ℝ)^(edges G W) *
      (2^(aZ W) * (central c:ℝ)^W.card * ar (d+1)) := by
 rw [← h.tb,mul_sum]
 refine (sum_le_sum (fun p _ => h.pS he hm hc hu p)).trans ?_
 rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
 refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  (by positivity)
 exact_mod_cast uA G W
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aq aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
 {i j u v : V} {X Y Z D : aP V} {d m c : ℕ}
def bQ (G : SimpleGraph V) (B W : Finset V) :=
 ∑ i ∈ B, ∑ j ∈ W, if G.Adj i j then (1:ℕ) else 0
omit [Fintype V] in
lemma iJ (G : SimpleGraph V) (B W : Finset V) :
  bQ G B W = bQ G W B := by
 rw [bQ,bQ,sum_comm]
 refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
 rw [G.adj_comm]
omit [Fintype V] in
lemma g3 (G : SimpleGraph V) (S : Finset V) (hs : Disjoint B W) :
  bQ G S (B ∪ W) = bQ G S B + bQ G S W := by
 simp only [bQ,sum_union hs,sum_add_distrib]
lemma gT (G : SimpleGraph V) (h : B ⊆ S) :
  bQ G B S = ∑ i ∈ B, size G S i := by
 refine sum_congr rfl fun i hi => ?_
 have hn : aE G S i = S.filter (G.Adj i) := by
  ext j
  simp [h hi]
 rw [size,hn,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
lemma ed (G : SimpleGraph V) (S : Finset V) :
  bQ G S S = 2 * edges G S := by
 rw [gT G le_rfl,ja,inside,eY]
 exact sum_subset (subset_univ S) (fun i _ hi => by simp [size,aE,hi])
lemma kD (G : SimpleGraph V) (hs : Disjoint B W) :
  edges G (B ∪ W) + edges G B = edges G W + bQ G B (B ∪ W) := by
 have hh := ed G (B ∪ W)
 rw [g3 _ _ hs,iJ G (B ∪ W) B,iJ G (B ∪ W) W,
  g3 _ B hs,g3 _ W hs,iJ G W B,ed,ed] at hh
 rw [g3 _ B hs,ed]
 omega
lemma nU (G : SimpleGraph V) (hs : B ⊆ S) :
  edges G S + edges G B = edges G (S \ B) + ∑ i ∈ B, size G S i := by
 have hh := kD (B:=B) (W:=S \ B) G (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
 rwa [union_sdiff_of_subset hs,gT _ hs] at hh
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aq aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
 {i j u v : V} {X Y Z D : aP V} {d m c : ℕ}
namespace aA
variable (h : aA G S B W d)
include h
lemma oM : edges G B = aZ B := by
 have hk : a5 G B = ah B := by
  ext i j
  rw [j7,bO]
  exact ⟨fun ⟨a,b,e⟩ => ⟨a,b,e.ne⟩,fun ⟨a,b,e⟩ => ⟨a,b,h.kN _ a _ b e⟩⟩
 rw [edges,← dz,hk,dQ]
 rfl
lemma tB (hi : i ∈ B) : size G (B ∪ W) i = d := by
 have hn : aE G (B ∪ W) i = bk G i := by
  ext j
  rw [ai,← h.bK hi]
  simp only [mem_insert,aC]
  tauto
 rw [size,hn,← deg,h.toBlock.cK hi]
lemma sA : edges G (B ∪ W) + aZ B = edges G W + B.card*d := by
 have hh := kD G h.sep
 rwa [h.oM,gT _ subset_union_left,
  sum_congr rfl (fun _ hi => h.tB hi),sum_const,nsmul_eq_mul,Nat.cast_id] at hh
lemma g8 (he : ag G) :
  edges G S + edges G W = edges G (S \ (B ∪ W)) + aZ B + ∑ i ∈ W, deg G i := by
 have hh := nU G h.ef
 rw [sum_congr rfl (fun _ hi => h.j5 he hi),sum_union h.sep,
  sum_congr rfl (fun _ hi => h.toBlock.cK hi),sum_const,
  nsmul_eq_mul,Nat.cast_id] at hh
 have := h.sA
 omega
lemma sy : aZ (B ∪ W) = aZ B + aZ W + B.card*W.card := by
 have eq (T : Finset V) : 2*aZ T + T.card = T.card*T.card := by
  rw [eT]
  cases T.card <;> simp [mul_add]
 have hh := eq (B ∪ W)
 rw [card_union_of_disjoint h.sep] at hh
 nlinarith only [hh,eq B,eq W]
lemma powers (he : ag G) (hc : ∀ i ∈ W, deg G i = c) :
  edges G S + edges G W + aZ W =
   edges G (S \ (B ∪ W)) + aZ (B ∪ W) + (c-B.card)*W.card := by
 obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) h.cV)
 have hl := (h.bf he hw).2.1.trans_eq (hc w hw)
 have hh := h.g8 he
 rw [sum_congr rfl hc,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm W.card,
  ← Nat.sub_add_cancel hl,add_mul] at hh
 rw [h.sy]
 omega
lemma uM (hc : ∀ i ∈ W, deg G i = c) :
  norm G S = norm G (S \ (B ∪ W)) * ((central d:ℝ)^B.card * (central c:ℝ)^W.card) := by
 rw [ki h.ef,norm,norm,prod_union h.sep]
 simp only [prod_congr (s₁:=B) rfl (fun _ hi => congrArg (fun x => (central x:ℝ))
   (h.toBlock.cK hi)),prod_congr (s₁:=W) rfl
   (fun i hi => congrArg (fun x => (central x:ℝ)) (hc i hi)),prod_const]
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aq aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
 {i j u v : V} {X Y Z D : aP V} {d m c : ℕ}
namespace aA
variable (h : aA G S B W d)
include h
lemma pQ (he : ag G) (hm : 4 ≤ d)
  (hc : ∀ i ∈ W, deg G i = c) (hu : c ≤ B.card+1) :
  F G S * (central d:ℝ)^(d+1) ≤
   F G (S \ (B ∪ W)) * (2^(aZ (B ∪ W)) * ar (d+1)) := by
 let R := S \ (B ∪ W)
 let p := (2:ℝ)^((c-B.card)*W.card)
 have hh : 0 < (central c:ℝ) := by exact_mod_cast ek c
 have hp : 0 < p := pow_pos (by norm_num) _
 have hn := norm_pos G R
 have hx : (2:ℝ)^(edges G S) * 2^(edges G W) * 2^(aZ W) =
   2^(edges G R)*2^(aZ (B ∪ W))*p := by
  rw [← pow_add,← pow_add,h.powers he hc,pow_add,pow_add]
 apply (mul_le_mul_iff_of_pos_left (show 0 < p * norm G R * (central c:ℝ)^W.card by
  positivity)).mp
 calc
  _ = (2:ℝ)^(edges G S) *
    (p * (central d:ℝ)^W.card * (bs G S).card) := by
   rw [← h.total,pow_add]
   rw [show (2:ℝ)^(edges G S) * (p * (central d:ℝ)^W.card * (bs G S).card) =
    (p * (central d:ℝ)^W.card) * (2^(edges G S) * (bs G S).card) by ring,
    ee he,h.uM hc]
   dsimp only [R]
   ring
  _ ≤ _ := mul_le_mul_of_nonneg_left (h.rS he hm hc hu) (by positivity)
  _ = ((2:ℝ)^(edges G S) * 2^(edges G W) * 2^(aZ W)) *
    ((bs G R).card * (central c:ℝ)^W.card * ar (d+1)) := by
   dsimp only [R]
   ring
  _ = p * norm G R * (central c:ℝ)^W.card *
    (F G R * (2^(aZ (B ∪ W)) * ar (d+1))) := by
   rw [hx]
   have hn' := ee he R
   linear_combination p * 2^(aZ (B ∪ W)) * (central c:ℝ)^W.card *
    (ar (d+1):ℝ) * hn'
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aq aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
 {i j u v : V} {X Y Z D : aP V} {d m c : ℕ}
lemma iE (he : Even d) : 0 < (ar (d+1):ℝ) := by
 obtain ⟨m,rfl⟩ := he
 exact_mod_cast (show 0 < ar (m+m+1) from n4 m)
lemma p9 (he : Even d) (ht : T.card = d+1) :
  log (2^(aZ T) * (ar (d+1):ℝ)) - log ((central d:ℝ)^(d+1)) =
   ((d:ℝ)+1)*dj d := by
 have hn : 0 < (central d:ℝ) := by exact_mod_cast ek d
 have hh : Angle.H d = (central d:ℝ)/2^d := by
  rw [← aL.mh he]
  simp [aj.h,central]
 have hd : 2*(d/2) = d := Nat.mul_div_cancel' (even_iff_two_dvd.mp he)
 have hk : aZ T = d/2*(d+1) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [eT,ht,Nat.add_sub_cancel,← mul_assoc,hd,mul_comm]
 rw [hk,dj,dS,hh,log_mul (by positivity) (iE he).ne',
  log_div (iE he).ne' (by positivity),log_div hn.ne' (by positivity),log_pow,
  log_pow,log_pow]
 have hx : 2*(↑(d/2:ℕ):ℝ) = d := by exact_mod_cast hd
 push_cast
 field_simp
 rw [← hx]
 ring
namespace aA
variable (h : aA G S B W d)
include h
lemma sH (he : ag G) (hm : 4 ≤ d)
  (hc : ∀ i ∈ W, deg G i = c) (hu : c ≤ B.card+1) :
  log (F G S) - log (F G (S \ (B ∪ W))) ≤ ((d:ℝ)+1)*dj d := by
 have ht := iE (h.toBlock.even he)
 have hn : 0 < (central d:ℝ) := by exact_mod_cast ek d
 have hh := Real.log_le_log (mul_pos (fq he _) (by positivity))
  (h.pQ he hm hc hu)
 rw [log_mul (fq he _).ne' (by positivity),log_mul (fq he _).ne' (by positivity)] at hh
 rw [← p9 (h.toBlock.even he) h.order]
 linarith only [hh]
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aq aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
 {i j u v : V} {X Y Z D : aP V} {d m c : ℕ}
variable {p : ℕ → ℝ}
lemma f9 {a b : ℕ} (he : Even d) (hp : ao d ≤ p d)
  (hs : a ≤ b) (hd : b ≤ d) : term p d a ≤ term p d b := by
 induction b,hs using Nat.le_induction with
 | base => exact le_rfl
 | succ b _ ih =>
  refine (ih (by omega)).trans ?_
  have hh := il hp (show 1 ≤ b+1 by omega) hd
  have hn : 0 ≤ fv d (b+1) := by
   rw [fv]
   split
   ·have hb : 2 ≤ d := by obtain ⟨k,hk⟩ := he; omega
    exact (aj.sign hb he).2.le
   ·exact Open.vQ (by omega) (by exact_mod_cast (by omega : b+1 ≤ d-1))
  rw [Nat.add_sub_cancel] at hh
  exact sub_nonneg.mp (hn.trans hh)
lemma rk (he : ag G) (hp : c4 G p) (hs : T ⊆ S)
  (hf : ∀ i ∈ T, Full G S i) :
  ∑ i ∈ T, p (deg G i) ≤ bC G p S - bC G p (S \ T) := by
 rw [le_sub_iff_add_le',bC,bC,← sum_sdiff hs]
 have hq : ∀ i ∈ T, term p (deg G i) (size G S i) = p (deg G i) :=
  fun i hi => if_pos (show size G S i = deg G i from hf i hi)
 rw [sum_congr rfl hq]
 apply add_le_add_left
 apply sum_le_sum
 intro i _
 apply f9 (he i) (hp i) _ (size_le G S i)
 apply card_le_card
 intro j hj
 obtain ⟨hi,hj,e⟩ := ai.mp hj
 exact ai.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1,e⟩
namespace aA
variable (h : aA G S B W d)
include h
lemma p5 (he : ag G) (hp : c4 G p) :
  B.card * p d + (∑ i ∈ W, p (deg G i)) ≤
   bC G p S - bC G p (S \ (B ∪ W)) := by
 have hh := rk he hp h.ef (fun _ hi => h.j5 he hi)
 rwa [sum_union h.sep,sum_congr rfl (fun _ hi => congrArg p (h.toBlock.cK hi)),
  sum_const,nsmul_eq_mul] at hh
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
structure bD (G : SimpleGraph V) (S B W : Finset V) (d : ℕ) : Prop
  extends aA G S B W d where
 eM : 20 ≤ d
 top : ∀ i ∈ S, size G S i ≤ d
 narrow : 3*W.card ≤ d
 few : 3*dB G W d ≤ 2*d
 outer : ∀ i ∈ W, (fP G B W i).card ≤ d - deg G i
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
open aq
def aW (G : SimpleGraph V) (B W : Finset V) :=
 ∑ i ∈ W, (fP G B W i).card
def eg (G : SimpleGraph V) (B W : Finset V) :=
 W.biUnion (fP G B W)
lemma mb (G : SimpleGraph V) (B : Finset V) (hi : i ∈ W) :
  (fP G B W i).card ≤ (eg G B W).card :=
 card_le_card fun _ hj => mem_biUnion.mpr ⟨i,hi,hj⟩
lemma iF (G : SimpleGraph V) (hi : i ∈ W) :
  (ko G W i).card + size G W i = W.card - 1 := by
 have h := card_sdiff_add_card_inter (W.erase i) (bk G i)
 have hn : W.erase i ∩ bk G i = aE G W i := by
  ext j
  rw [ai,mem_inter,mem_erase,aC]
  exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨hi,a,b⟩,fun ⟨_,a,b⟩ => ⟨⟨b.ne',a⟩,b⟩⟩
 rwa [hn,card_erase_of_mem hi] at h
namespace aA
variable (h : aA G S B W d)
include h
lemma vu (he : ag G) :
  dB G W d + aW G B W + 2*edges G W = 2*aZ W := by
 rw [dB,aW,← ed,gT G (show W ⊆ W from le_rfl),
  ← sum_add_distrib,← sum_add_distrib,eT,← smul_eq_mul,← sum_const]
 refine sum_congr rfl fun i hi => ?_
 have h1 := h.qR hi
 have h2 := iF G hi
 have h3 := (h.bf he hi).2.2
 omega
lemma pd (he : ag G) : Even (aW G B W) := by
 obtain ⟨m,hm⟩ := h.nA he
 have := h.vu he
 exact ⟨aZ W - edges G W - m,by omega⟩
lemma pj (hc : G.Preconnected) (hz : aW G B W = 0) :
  B ∪ W = univ ∧ S = univ ∧ Fintype.card V = d+1 := by
 have hh : bh G (fun i => i ∈ B ∪ W) := by
  intro i j e hi
  rcases mem_union.mp hi with hB | hW
  ·rw [← h.bK hB]
   exact mem_insert_of_mem (aC.mpr e)
  ·by_contra hj
   have hn : (fP G B W i).Nonempty := ⟨j,mem_sdiff.mpr ⟨aC.mpr e,hj⟩⟩
   have hf : (fP G B W i).card ≤ aW G B W :=
    single_le_sum (f:=fun i => (fP G B W i).card) (fun _ _ => Nat.zero_le _) hW
   exact (card_pos.mpr hn).not_ge (hf.trans_eq hz)
 obtain ⟨v,hv⟩ := h.members
 have hu : B ∪ W = univ := eq_univ_iff_forall.mpr fun j =>
  propagate (v:=v) hc hh (mem_union_left _ hv) j
 exact ⟨hu,eq_univ_of_forall (fun j => h.ef (hu ▸ mem_univ j)),
  by rw [← card_univ,← hu,h.order]⟩
end aA
end ab.an
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
open aq
namespace bD
variable (h : bD G S B W d)
include h
lemma jL : aW G B W ≤ dB G W d :=
 sum_le_sum fun _ hi => h.outer _ hi
lemma kT (he : ag G) (hc : G.Preconnected) :
  (aW G B W = 0 ∧ B ∪ W = univ ∧ S = univ ∧ Fintype.card V = d+1) ∨
  (2 ≤ aW G B W ∧ aW G B W ≤ dB G W d ∧
    0 < (eg G B W).card ∧ (eg G B W).card ≤ aW G B W) := by
 by_cases hz : aW G B W = 0
 ·exact Or.inl ⟨hz,h.pj hc hz⟩
 obtain ⟨a,ha⟩ := h.pd he
 refine Or.inr ⟨by omega,h.jL,?_,card_biUnion_le⟩
 by_contra! h0
 apply hz
 exact sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero ((mb G B hi).trans h0)
lemma md : 2*d+3 ≤ 3*B.card := by
 have := h.total
 have := h.narrow
 omega
end bD
end ab.an
namespace ab.ak
open Real Finset aw
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
lemma lH (hd : Disjoint E J) (hp : au p E) (hj : au p J)
  (f : Finset A → ℝ) :
  (∑ Y ∈ classes (E ∪ J) p, f Y) =
    ∑ X ∈ classes E p, ∑ T ∈ classes J p, f (X ∪ T) := by
 rw [← sum_product']
 symm
 refine sum_bij' (fun x _ => x.1 ∪ x.2) (fun Y _ => (Y ∩ E,Y ∩ J)) ?_ ?_ ?_ ?_
  (fun _ _ => rfl)
 ·intro x hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  obtain ⟨ha,h1⟩ := al.mp ha
  obtain ⟨hb,h2⟩ := al.mp hb
  exact al.mpr ⟨union_subset_union ha hb,h1.union h2⟩
 ·intro Y hy
  have h := (al.mp hy).2
  exact mem_product.mpr ⟨al.mpr ⟨inter_subset_right,h.inter hp⟩,
   al.mpr ⟨inter_subset_right,h.inter hj⟩⟩
 ·rintro ⟨X,T⟩ h
  obtain ⟨hx,ht⟩ := mem_product.mp h
  have ha : X ⊆ E := (al.mp hx).1
  have hb : T ⊆ J := (al.mp ht).1
  apply Prod.ext <;> ext x <;> simp only [mem_inter,mem_union]
  ·exact ⟨fun hh => hh.1.resolve_right (fun h1 => disjoint_left.mp hd hh.2 (hb h1)),
    fun hx => ⟨.inl hx,ha hx⟩⟩
  ·exact ⟨fun hh => hh.1.resolve_left (fun h1 => disjoint_left.mp hd (ha h1) hh.2),
    fun ht => ⟨.inr ht,hb ht⟩⟩
 ·intro Y hy
  ext x
  have hh : x ∈ Y → x ∈ E ∨ x ∈ J := fun h => mem_union.mp ((al.mp hy).1 h)
  simp only [mem_inter,mem_union]
  tauto
end ab.ak
namespace ab.ak
open Real Finset aw
open scoped Classical
open an
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
local instance : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
def combine (G : SimpleGraph V) (S : Finset V) (p : V × V → V × V) :=
 join (inside G S) (br G S) p
lemma eE (hp : aB J p) (hd : Disjoint (inside G S) J) :
  aB (inside G S ∪ J) (combine G S p) ∧ au (combine G S p) (inside G S) ∧
  au (combine G S p) J := by
 have hs : (inside G S ∪ J) \ inside G S = J := by
  ext x
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_right.mp hd h⟩⟩
 have hh := ip (show inside G S ⊆ inside G S ∪ J from subset_union_left)
  (e7 G S) (q:=p) (by erw [hs]; exact hp)
 exact ⟨hh.1,hh.2,by rw [← hs]; exact hh.1.cU.diff hh.2⟩
lemma g9 (G : SimpleGraph V) (S : Finset V) (p : V × V → V × V)
  (hb : b ∈ inside G S) : combine G S p b = br G S b :=
 if_pos hb
lemma gg (hd : Disjoint (inside G S) J) (p : V × V → V × V) (hb : b ∈ J) :
  combine G S p b = p b := if_neg (disjoint_right.mp hd hb)
lemma mj (hp : aB J p) (hd : Disjoint (inside G S) J) :
  classes (inside G S) (combine G S p) = classes (inside G S) (br G S) :=
 hY (eE hp hd).2.1 (e7 G S).cU (fun _ => g9 G S p)
lemma lK (hp : aB J p) (hd : Disjoint (inside G S) J) :
  mass Prod.fst (deg G) (combine G S p) (inside G S ∪ J) = a9 G S J p := by
 obtain ⟨_,ha,hb⟩ := eE hp hd
 erw [mass,lH hd ha hb,mj hp hd,
  hY hb hp.cU (fun _ => gg hd p)]
 symm
 refine sum_bij' (fun X _ => bits X) (fun T _ => aK T) ?_ ?_
  (fun X _ => cC _) (fun T _ => cm _) (fun _ _ => rfl)
 ·intro X hx
  rwa [d4,← ay]
 ·intro T ht
  rwa [ay,← d4,cm]
lemma kp (he : ag G) (hp : aB J p) (hl : 1 ≤ l)
  (hd : Disjoint (inside G S) J) (hw : ∀ b ∈ J, b.1 ∈ S)
  (hc : ∀ i ∈ S, size G S i + cT Prod.fst J i + l ≤ deg G i)
  (hz : ∀ i ∈ S, cT Prod.fst J i ≤ z) :
  a9 G S J p ≤ exp (bq Prod.fst p J l z) * F G S := by
 obtain ⟨h,_,hb⟩ := eE hp hd
 have hf : fh Prod.fst (deg G) (combine G S p) (inside G S) J S l z := by
  refine ⟨⟨h.inv,h.cU,fun b hb => (h.move b).mpr hb⟩,hd,hb,?_,?_,
   fun i j _ => nP (fun _ => g9 G S p) i j,hz⟩
  ·rintro ⟨i,j⟩ h
   exact (mem_union.mp h).elim (fun hi => (ai.mp (dy.mp hi)).1)
    (hw _)
  ·intro i hi
   rw [iD _ hd,inside,t6]
   exact hc i hi
 have hh := hf.bound hl
 erw [lK hp hd] at hh
 have h0 : mass Prod.fst (deg G) (combine G S p) (inside G S) = F G S := by
  rw [← rF he S,mass,mass,mj hp hd]
 have ht : bq Prod.fst (combine G S p) J l z = bq Prod.fst p J l z := by
  rw [bq,bq]
  congr 1
  exact sum_congr rfl fun b hb => by rw [gg hd p hb]
 rwa [h0,ht] at hh
end ab.ak
namespace ab.af
open Real Finset aw an ak Sum
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
variable {Y' : aP (Node V)}
def boundary (G : SimpleGraph V) (U : Finset V) :=
 (flags G).filter fun b => b.1 ∈ U ∧ b.2 ∉ U
@[simp] lemma bw : (i,j) ∈ boundary G U ↔ G.Adj i j ∧ i ∈ U ∧ j ∉ U :=
 by simp [boundary]
lemma dW (G : SimpleGraph V) (hi : i ∈ U) :
  aK (boundary G U) i = bk G i \ U := by
 ext j
 simp [hi]
lemma iK (J : Finset (V × V)) (i : V) : cT Prod.fst J i = (aK J i).card :=
 dx J i
lemma bB (G : SimpleGraph V) (U : Finset V) : Frame G U (boundary G U) := by
 refine ⟨fun _ h => (mem_filter.mp h).2.1,fun _ h => (mem_filter.mp h).2.2,?_⟩
 intro i hi
 rw [size,aE,if_pos hi,iK,dW _ hi,add_comm,card_sdiff_add_card_inter]
 rfl
namespace cw
variable (h : aA G S B W d)
include h
lemma ma (hb : b ∈ boundary G (B ∪ W)) : b.1 ∈ W := by
 obtain ⟨e,h1,h2⟩ := mem_filter.mp hb
 refine (mem_union.mp h1).resolve_left (fun hx => h2 ?_)
 rw [← h.bK hx]
 exact mem_insert_of_mem (aC.mpr (dq.mp e))
lemma capacity (hi : i ∈ W) :
  size G W i + cT Prod.fst (boundary G (B ∪ W)) i + B.card = deg G i := by
 have hh := (bB G (B ∪ W)).cJ i (mem_union_right _ hi)
 have hv : aE G (B ∪ W) i = B ∪ aE G W i := by
  ext j
  have ht : j ∈ B → G.Adj i j := fun hj => aC.mp (h.sub hi hj)
  simp only [ai,mem_union,hi]
  tauto
 have hd : Disjoint B (aE G W i) :=
  h.sep.mono_right (fun _ hx => (ai.mp hx).2.1)
 rw [size,hv,card_union_of_disjoint hd,← size] at hh
 omega
lemma width (hi : i ∈ W) :
  cT Prod.fst (boundary G (B ∪ W)) i ≤ (eg G B W).card := by
 have := h.total
 rw [iK,dW G (mem_union_right B hi)]
 exact mb G B hi
lemma kw : (boundary G (B ∪ W)).card = aW G B W := by
 let J := boundary G (B ∪ W)
 have ht : J.card = ∑ i, (aK J i).card := by rw [← aq.eY,cm]
 have hh : ∑ i ∈ W, (aK J i).card = ∑ i, (aK J i).card := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  rw [eq_empty_of_forall_notMem (s:=aK J i) (fun j hj => hi (ma h (aT.mp hj))),card_empty]
 rw [ht,← hh,aW]
 exact sum_congr rfl fun i hi => congrArg card (dW G (mem_union_right B hi))
end cw
end ab.af
namespace ab.af
open Real Finset aw an ak Sum
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
variable {Y' : aP (Node V)}
lemma gr (hp : aB J p) (hi : i ∈ U) :
  Full (graph G U hp) (aU U J) (inl i) := by
 rw [Full,size,deg]
 congr 1
 ext (j|a) <;> simp [hi]
lemma qf (hp : aB J p) (hb : b ∈ J) (hi : b.1 ∈ T) :
  Full (graph G U hp) (aU T J) (inr b) := by
 rw [Full,size,deg]
 congr 1
 ext (j|a) <;> simp [hb] <;> rintro rfl
 ·exact hi
 ·exact hp.bY hb
namespace cw
variable (h : aA G S B W d)
include h
lemma me (hp : aB (boundary G (B ∪ W)) p) (hi : i ∈ B) :
  row (graph G (B ∪ W) hp) (aU (B ∪ W) (boundary G (B ∪ W)))
   (B.image inl) (inl i) = W.image inl := by
 ext (j|a)
 ·have hi' := h.aK _ hi
  have hr : j ∈ W ↔ G.Adj i j ∧ j ∉ B := by
   rw [← hi',an.aM,nF (h.full _ hi),aC]
  simp only [an.aM,ai,ll,mem_union,hi,mem_image,inl.injEq,exists_eq_right]
  tauto
 ·have hv : a ∈ boundary G (B ∪ W) → a.1 ≠ i :=
   fun ha he => h.mS (ma h ha) (he ▸ hi)
  simp only [an.aM,ai,lr,mem_image,reduceCtorEq, and_false,exists_false]
  tauto
lemma rI (hp : aB (boundary G (B ∪ W)) p) :
  aA (graph G (B ∪ W) hp) (aU (B ∪ W) (boundary G (B ∪ W)))
   (B.image inl) (W.image inl) d := by
 have hf := bB G (B ∪ W)
 refine ⟨⟨h.members.image _,?_,?_,?_,?_⟩,?_,?_⟩
 ·intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have hv' := mem_union_left W hv
  exact ⟨fR.mpr hv',(gr hp hv').trans ((hf.left hp hv').trans (h.toBlock.cK hv))⟩
 ·intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact gr hp (mem_union_left _ hv)
 ·intro x hx y hy hn
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact (ll hp).mpr ⟨mem_union_left _ hu,mem_union_left _ hv,
   h.kN _ hu _ hv (fun he => hn (congrArg _ he))⟩
 ·intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  rw [me h hp hv] at hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have hi' := mem_union_right B hi
  refine ⟨gr hp hi',?_⟩
  rw [hf.left hp hi']
  exact (h.dC _ hv _ (by rwa [h.aK _ hv])).2
 ·intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact me h hp hv
 ·rw [card_image_of_injective _ Sum.inl_injective]
  exact h.cV
end cw
end ab.af
namespace ab.af
open Real Finset aw an ak Sum
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
variable {Y' : aP (Node V)}
open aj
omit [Fintype V] in
lemma s8 (T : Finset V) (J : Finset (V × V)) (f : Node V → ℝ) :
  ∑ v ∈ aU T J, f v =
   (∑ i ∈ T, f (inl i)) + ∑ b ∈ J, f (inr b) := by
 have hd : Disjoint (T.image (@inl V (V × V))) (J.image inr) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  simp at hy
 rw [aU,sum_union hd,sum_image Sum.inl_injective.injOn,sum_image Sum.inr_injective.injOn]
lemma uQ (hp : aB J p) (hu : T ⊆ U) (hi : i ∈ T) :
  size (graph G U hp) (aU T J) (inl i) = size G T i + cT Prod.fst J i := by
 have hn : aE (graph G U hp) (aU T J) (inl i) =
   aU (aE G T i) (aH Prod.fst J i) := by
  ext (j|a)
  ·have hh : j ∈ T → j ∈ U := fun hj => hu hj
   simp only [ai,fR,ll,hi,hu hi]
   tauto
  ·simp [hi]
 rw [size,hn,kt]; rfl
namespace Frame
variable (h : Frame G U J)
include h
lemma gd (hp : aB J p) (hu : T ⊆ U)
  (hl : ∀ b ∈ J, b.1 ∈ T) :
  bC (graph G U hp) ao (aU T J) =
  (∑ i ∈ T, term ao (deg G i) (size G T i+cT Prod.fst J i)) +
    J.card * ao 2 := by
 rw [bC,s8]
 congr 1
 ·refine sum_congr rfl fun i hi => ?_
  rw [h.left hp (hu hi),uQ hp hu hi]
 ·rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun b hb => ?_
  rw [show size (graph G U hp) (aU T J) (inr b) = deg (graph G U hp) (inr b)
   from qf hp hb (hl b hb),mB hp G U hb,term,if_pos rfl]
lemma oZ (hp : aB J p) :
  bC (graph G U hp) ao (aU U J) =
   (∑ i ∈ U, ao (deg G i)) + J.card * ao 2 := by
 rw [h.gd hp le_rfl h.d6]
 congr 1
 exact sum_congr rfl fun i hi => by rw [h.cJ i hi,term,if_pos rfl]
end Frame
end ab.af
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
lemma sG (he : ag G) (hp : c4 G p)
  (ho : ∀ i ∈ S, size G S i < deg G i) : log (F G S) ≤ bC G p S := by
 induction S using Finset.strongInductionOn with
 | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|hs
  ·simp [r6 he,bC]
  obtain ⟨i,hi,hm⟩ := exists_max_image S (size G S) hs
  have hx := (sU he hp hi (ho i hi).ne (fun j hj => hm j (ai.mp hj).2.1)).1
  have ht : ∀ j ∈ S.erase i, size G (S.erase i) j < deg G j := by
   intro j hj
   refine lt_of_le_of_lt (card_le_card ?_) (ho j (mem_erase.mp hj).2)
   intro a ha
   obtain ⟨h1,h2,e⟩ := ai.mp ha
   exact ai.mpr ⟨(mem_erase.mp h1).2,(mem_erase.mp h2).2,e⟩
  have hy := ih _ (erase_ssubset hi) ht
  rw [jl,bU,bU] at hx
  linarith only [hy,hx]
end ab.an
namespace ab.af
open Real Finset aw an ak Sum
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
variable {Y' : aP (Node V)}
open aj
lemma rz (he : ag G) (hh : aA G S B W d)
  (ht : ∀ i, i ∈ T ↔ i ∈ S ∧ i ∉ B) :
  -alpha d + (∑ i ∈ W, Q d B.card (deg G i)) ≤
   bU G ao S - bU G ao T := by
 have h0 : S \ B = T := by ext i; rw [ht,mem_sdiff]
 have h1 := hh.nb he (jg G) le_rfl hh.members
 rwa [h0] at h1
omit [Fintype V] in
lemma qw (hd : Disjoint B W) (J : Finset (V × V)) :
  aU (B ∪ W) J \ (B.image inl) = aU W J := by
 ext (i|a)
 ·rw [mem_sdiff,fR,fR,mem_union]
  have hh : inl i ∈ B.image (@inl V (V × V)) ↔ i ∈ B := by simp
  rw [hh]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_right.mp hd h⟩⟩
 ·rw [mem_sdiff,ext_r,ext_r]
  simp
namespace cw
variable (h : aA G S B W d)
include h
lemma uh (hp : aB (boundary G (B ∪ W)) p) (he : ag G) :
  -alpha d + (∑ i ∈ W, Q d B.card (deg G i)) ≤
  bU (graph G (B ∪ W) hp) ao (aU (B ∪ W) (boundary G (B ∪ W))) -
  bU (graph G (B ∪ W) hp) ao (aU W (boundary G (B ∪ W))) := by
 have hf := bB G (B ∪ W)
 have hu (v : Node V) :
   v ∈ aU W (boundary G (B ∪ W)) ↔
   v ∈ aU (B ∪ W) (boundary G (B ∪ W)) ∧ v ∉ B.image inl := by
  rw [← mem_sdiff,qw h.sep]
 have ht := rz (hf.even hp he) (rI h hp) hu
 rw [card_image_of_injective _ Sum.inl_injective,
  sum_image Sum.inl_injective.injOn] at ht
 have hq (i) (hi : i ∈ W) : Q d B.card (deg (graph G (B ∪ W) hp) (inl i)) =
   Q d B.card (deg G i) := by rw [hf.left hp (mem_union_right _ hi)]
 rwa [sum_congr rfl hq] at ht
lemma comparison (he : ag G) :
  log (F G W) ≤ ∑ i ∈ W, term ao (deg G i)
   (size G W i+cT Prod.fst (boundary G (B ∪ W)) i) := by
 have hx := card_pos.mpr h.members
 have hh : ∀ i ∈ W, size G W i < deg G i := by
  intro i hi
  have := capacity h hi
  omega
 refine (sG he (jg G) hh).trans (sum_le_sum fun i hi => ?_)
 exact f9 (he i) le_rfl (Nat.le_add_right _ _) (by have := capacity h hi; omega)
end cw
end ab.af
namespace ab.af
open Real Finset aw an ak Sum
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
variable {Y' : aP (Node V)}
open aj
def fee (G : SimpleGraph V) (B W : Finset V) (p : V × V → V × V) :=
 bq Prod.fst p (boundary G (B ∪ W)) B.card (eg G B W).card
def cA (G : SimpleGraph V) (U : Finset V) := ∑ i ∈ U, ao (deg G i)
namespace cw
variable (h : aA G S B W d)
include h
lemma after (hp : aB (boundary G (B ∪ W)) p) (he : ag G) :
  log (F (graph G (B ∪ W) hp) (aU W (boundary G (B ∪ W)))) ≤
   fee G B W p + ∑ i ∈ W, term ao (deg G i)
    (size G W i+cT Prod.fst (boundary G (B ∪ W)) i) := by
 have hf := bB G (B ∪ W)
 have hr : W ⊆ B ∪ W := subset_union_right
 have hh := kp he hp (card_pos.mpr h.members) (hf.ti hr)
  (fun _ hb => ma h hb) (fun _ hi => (capacity h hi).le) (fun _ hi => width h hi)
 rw [← hf.fx hp he hr (fun _ hb => ma h hb)] at hh
 have ht := log_le_log (fq (hf.even hp he) _) hh
 rw [log_mul (exp_pos _).ne' (fq he _).ne',log_exp] at ht
 exact ht.trans (add_le_add le_rfl (comparison h he))
lemma sF (hp : aB (boundary G (B ∪ W)) p) (he : ag G) :
  log (a9 G (B ∪ W) (boundary G (B ∪ W)) p) ≤
   cA G (B ∪ W) + alpha d - (∑ i ∈ W, Q d B.card (deg G i)) + fee G B W p := by
 have hf := bB G (B ∪ W)
 have hh := uh h hp he
 rw [bU,bU,hf.oZ hp,hf.gd hp subset_union_right
  (fun _ hb => ma h hb)] at hh
 rw [← hf.fx hp he le_rfl hf.d6,cA]
 linarith only [hh,after h hp he]
lemma lP (hp : aB (boundary G (B ∪ W)) p) (he : ag G) :
  0 < a9 G (B ∪ W) (boundary G (B ∪ W)) p := by
 have hf := bB G (B ∪ W)
 have := h.total
 rw [← hf.fx hp he le_rfl hf.d6]
 exact fq (hf.even hp he) _
end cw
end ab.af
namespace ab.aD
open Real Finset aj an ak af
open scoped Classical
variable {d a b l E z x : ℝ}
lemma ib (hd : 16 ≤ d) :
  277/100 < log d ∧ 377/100-16/d < log d ∧ log d < 278/100+(d-16)/16 := by
 have hp : 0 < d := by linarith
 have he : log (16:ℝ) = 4*log 2 := by
  rw [show (16:ℝ)=2^4 by norm_num,log_pow]
  norm_num
 have h1 := dD.support hp (by norm_num : (0:ℝ) < 16)
 rw [sub_div,div_self hp.ne'] at h1
 exact ⟨by linarith only [log_le_log (by norm_num) hd,he,log_two_gt_d9],
  by linarith only [h1,he,log_two_gt_d9],
  by linarith only [dD.tangent hp (by norm_num : (0:ℝ) < 16),he,log_two_lt_d9]⟩
lemma rn (hd : 16 ≤ d)
  (hb : log d/2+Wallis.C-(3*log d-2)/(2*d) < b) : log d/2+1/40 < b := by
 have h1 : (3*log d-2)/(2*d) ≤ 1/5 := by
  rw [div_le_iff₀ (by linarith : 0 < 2*d)]
  linarith only [hd,(ib hd).2.2]
 linarith only [dD.cq.1,h1,hb]
lemma sf (hd : 16 ≤ d) : log d ≤ 2+d/20 := by
 have hp : 0 < d := by linarith
 linarith only [dD.tangent hp (by norm_num : (0:ℝ) < 20),dD.n7.2]
lemma rt (hd : 16 ≤ d)
  (hb : d*b < log d/2+Wallis.C) : b < 21/200 := by
 apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ d)
 linarith only [dD.cq.2,hb,sf hd,hd]
lemma wZ (hd : 16 ≤ d) (ha : 1/4 < log d/2-a)
  (hb : log d/2+1/40 < b) :
  69/40 < b*(1+6/d) ∧ 39/20 < (2*b-a)*(1+6/d) ∧
   69/20 < (2*b-a+2/3*(log d-153/100))*(1+6/d) := by
 have hp : 0 < d := by linarith
 have h1 := (ib hd).1
 have h2 := (ib hd).2.1
 rw [show (16:ℝ)/d=8/3*(6/d) by ring] at h2
 have h3 : 6/d ≤ 3/8 := (div_le_iff₀ hp).mpr (by linarith)
 have h4 := mul_le_mul_of_nonneg_right ha.le (div_nonneg (show (0:ℝ) ≤ 6 by norm_num) hp.le)
 have h5 := mul_le_mul_of_nonneg_right hb.le (div_nonneg (show (0:ℝ) ≤ 6 by norm_num) hp.le)
 have h6 := mul_le_mul_of_nonneg_right h1.le (div_nonneg (show (0:ℝ) ≤ 6 by norm_num) hp.le)
 have h7 : 0 ≤ 6/d := by positivity
 refine ⟨?_,?_,?_⟩ <;>
  linarith only [ha,hb,h1,h2,h3,h4,h5,h6,h7]
lemma sP (hd : 16 ≤ d) (ha : 1/4 < log d/2-a)
  (hb : log d/2+1/40 < b) (hz : 2 ≤ z) (hx : 0 ≤ x) (hu : x ≤ 2/3) :
  a-(log d-153/100)*x+z*(39/40+9*x/8)/(1+6/d) < z*b := by
 have hp : 0 < d := by linarith
 have h0 : 0 < 1+6/d := by positivity
 obtain ⟨h1,h2,h3⟩ := wZ hd ha hb
 have h4 : 39/40+9*x/8 < b*(1+6/d) := by linarith only [hu,h1]
 have h5 : 2*(39/40+9*x/8) < (2*b-a+(log d-153/100)*x)*(1+6/d) := by
  have hq : 0 < 1-3*x/2 ∨ 0 < 3*x/2 := by
   by_cases hh : 0 < x
   ·right; linarith
   ·left; linarith
  have he : 0 ≤ 1-3*x/2 := by linarith
  have hf : 0 ≤ 3*x/2 := by positivity
  rcases hq with hy|hy
  ·linarith only [mul_lt_mul_of_pos_right h2 hy,mul_le_mul_of_nonneg_right h3.le hf]
  ·linarith only [mul_le_mul_of_nonneg_right h2.le he,mul_lt_mul_of_pos_right h3 hy]
 rw [← lt_sub_iff_add_lt',div_lt_iff₀ h0]
 linarith only [h5,mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr h4.le)]
end ab.aD
namespace ab.aD
open Real Finset aj an ak af
open scoped Classical
variable {d a b l E z x : ℝ}
lemma o6 (hd : 16 ≤ d) (hl : 2*d+3 ≤ 3*l) (hz : 2 ≤ z) (he : 0 ≤ E) :
  d*(E*(z/((l+z)*(l+1)))/2+13/20*(1/(l+1)-z/((l+z)*(l+1)))*z)
   ≤ z*(39/40+9*(E/d)/8)/(1+6/d) := by
 have hp : 0 < d := by linarith
 have hq : 0 < l := by linarith
 have hr : 0 < z := by linarith
 have hu : E/l ≤ 3/2*(E/d) := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hl he,he]
 have hv : 2*d/3*(1+6/d) ≤ (l+z)*(l+1)/l := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hl hq.le,mul_le_mul_of_nonneg_right hz hq.le,hr]
 calc
  _ = z*d/2*((E/l+13/10)/((l+z)*(l+1)/l)) := by field_simp; ring
  _ ≤ z*d/2*((3/2*(E/d)+13/10)/(2*d/3*(1+6/d))) := by gcongr
  _ = _ := by field_simp; ring
lemma single (hd : 16 ≤ d) (hl : 2*d+3 ≤ 3*l) :
  d^2*(1/((l+1)*(l+1)))/2 < log d-153/100 := by
 have hp : 0 < d := by linarith
 have hq : 0 < l := by linarith
 refine lt_of_le_of_lt (b:=9/8) ?_ (by linarith only [(ib hd).1])
 field_simp
 nlinarith only [sq_le_sq₀ hp.le (show 0 ≤ 3*(l+1)/2 by positivity) |>.mpr
  (show d ≤ 3*(l+1)/2 by linarith)]
lemma ig (hd : 16 ≤ d) (ha : 1/4 < log d/2 - d*a)
  (hl : 2*d+3 ≤ 3*l) (he : 3*E ≤ 2*d) :
  a+E*(1/(l+1))/2 < 21/40 := by
 have hp : 0 < d := by linarith
 have hq : 0 < l := by linarith
 have h1 : a < 1/40+3/(4*d) := by
  field_simp
  linarith only [ha,sf hd]
 have h2 : E*(1/(l+1))/2 ≤ 1/2-3/(4*d) := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*d-3 by linarith),
   mul_le_mul_of_nonneg_left he hp.le,hd]
 linarith only [h1,h2]
end ab.aD
namespace ab.aD
open Real Finset aj an ak af
open scoped Classical
variable {d l E z : ℕ}
def cN (l z : ℕ) := bS l-a7 l z
def plain (d l z E : ℕ) :=
 alpha d - (log d-153/100)*(E:ℝ)/d^2 + E*a7 l z/2
def ca (z : ℕ) := if z = 1 then 0 else z
def mid (d l z E : ℕ) :=
 plain d l z E + 13/20*cN l z*(ca z:ℝ)
def f4 (d l z E : ℕ) :=
 min (alpha d + E*bS l/2) (mid d l z E)
structure Data (d l z E : ℕ) : Prop where
 eM : 16 ≤ d
 even : Even d
 width : 2*d+3 ≤ 3*l
 pos : 1 ≤ z
 jj : 3*E ≤ 2*d
namespace Data
variable (h : Data d l z E)
include h
lemma xO : (0:ℝ) < d := by exact_mod_cast (by have := h.eM; omega : 0 < d)
lemma bL : aj.aL d := aL.gD h.eM h.even
lemma rg : alpha d + E*bS l/2 < 21/40 :=
 ig (by exact_mod_cast h.eM) h.bL.AV
  (by exact_mod_cast h.width) (by exact_mod_cast h.jj)
lemma beta : (log d)/2+1/40 < d*aj.beta d :=
 rn (by exact_mod_cast h.eM) h.bL.lower
lemma vv : aj.beta d < 21/200 :=
 rt (by exact_mod_cast h.eM) h.bL.upper
lemma rv (hz : z = 1) : mid d l z E < z*aj.beta d := by
 have hd := h.xO
 have hb := h.beta
 have hh := h.bL.AV
 have h1 : alpha d < aj.beta d := by
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hb,hh]
 have h2 : (d:ℝ)^2*a7 l 1/2 < log d-153/100 := by
  simp only [a7,Nat.cast_one]
  exact single (by exact_mod_cast h.eM) (by exact_mod_cast h.width)
 have h3 : E*a7 l 1/2 ≤ (log d-153/100)*E/(d:ℝ)^2 := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (α:=ℝ) E)]
 simp only [mid,hz,ca,if_true,Nat.cast_zero,Nat.cast_one,plain]
 linarith only [h1,h3]
lemma u6 (hz : 2 ≤ z) : mid d l z E < z*aj.beta d := by
 have hd := h.xO
 have hd' : (16:ℝ) ≤ d := by exact_mod_cast h.eM
 have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
 have hu : (E:ℝ)/d ≤ 2/3 := by
  rw [div_le_iff₀ hd]
  linarith only [show 3*(E:ℝ) ≤ 2*d by exact_mod_cast h.jj]
 have hh := sP hd' h.bL.AV h.beta hz' (by positivity : (0:ℝ) ≤ E/d) hu
 have hx := o6 hd' (show 2*(d:ℝ)+3 ≤ 3*l by exact_mod_cast h.width)
  hz' (Nat.cast_nonneg (α:=ℝ) E)
 rw [mid,plain,ca,if_neg (by omega : z ≠ 1),cN]
 apply lt_of_mul_lt_mul_left _ hd.le
 have he : (d:ℝ)*((log d-153/100)*E/(d:ℝ)^2) =
   (log d-153/100)*(E/(d:ℝ)) := by field_simp
 rw [a7,bS]
 linarith only [hh,hx,he]
lemma limit : f4 d l z E < z*aj.beta d ∧ f4 d l z E < 21/40 := by
 have := h.pos
 refine ⟨lt_of_le_of_lt (min_le_right _ _) ?_,lt_of_le_of_lt (min_le_left _ _) h.rg⟩
 by_cases hz : z = 1
 ·exact h.rv hz
 ·exact h.u6 (by omega)
end Data
end ab.aD
namespace ab.aD
open Real Finset aj an ak af
open scoped Classical
variable {x t : ℝ}
lemma mA (ht : 0 ≤ t) (hu : t ≤ 1) (x : ℝ) :
  exp (t*x) ≤ 1-t+t*exp x := by
 have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (0-t*x))
  (show 0 ≤ (1-t)*exp (t*x) by have : 0 ≤ 1-t := sub_nonneg.mpr hu; positivity)
 have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (x-t*x))
  (show 0 ≤ t*exp (t*x) by positivity)
 rw [mul_assoc (1-t) _ (exp _),← exp_add,show t*x+(0-t*x)=0 by ring,exp_zero] at h1
 rw [mul_assoc t _ (exp _),← exp_add,show t*x+(x-t*x)=x by ring] at h2
 linarith only [h1,h2]
lemma q3 (ht : 0 ≤ t) (hu : t ≤ 1/2) : exp t ≤ 1+13/10*t := by
 have hl := Bound.kA (by decide +kernel : (1:ℚ)/2 < (Box.automatic (33/20)).lo)
 push_cast at hl
 have hh := (exp_lt_exp.mpr hl).trans_eq (exp_log (by norm_num : (0:ℝ) < 33/20))
 have hx := mA (by positivity : 0 ≤ 2*t) (by linarith) (1/2)
 rw [show 2*t*(1/2:ℝ) = t by ring] at hx
 linarith only [hx,mul_le_mul_of_nonneg_left hh.le ht]
def decay : ℝ := 17/24
lemma jy : 0 < decay := by norm_num [decay]
lemma wN : decay ≤ 1 := by norm_num [decay]
lemma wK : 1/2 ≤ decay^2 := by norm_num [decay]
lemma u8 :
  exp (21/40) + exp (21/40+5*log decay) < 2 := by
 have hh := Bound.kA (by decide +kernel : (21:ℚ)/40 < (Box.automatic (100/59)).lo)
 push_cast at hh
 have hu := (exp_lt_exp.mpr hh).trans_eq (exp_log (by norm_num : (0:ℝ) < 100/59))
 rw [exp_add,show (5:ℝ) = (5:ℕ) by norm_num,exp_nat_mul,exp_log jy]
 norm_num [decay]
 linarith only [hu]
lemma pX (ht : 0 ≤ t) (hu : t ≤ 5) :
  exp (21/200*t)+exp (21/200*t+t*log decay) ≤ 2 := by
 have h0 : 0 ≤ t/5 := by positivity
 have h5 : t/5 ≤ 1 := by linarith
 have h1 := mA h0 h5 (21/40)
 have h2 := mA h0 h5 (21/40+5*log decay)
 rw [show t/5*(21/40)=21/200*t by ring] at h1
 rw [show t/5*(21/40+5*log decay)=21/200*t+t*log decay by ring] at h2
 linarith only [h1,h2,mul_le_mul_of_nonneg_left u8.le h0]
lemma tG (o : ℕ) (h1 : x < 21/200*(o:ℝ)) (h2 : x < 21/40) :
  (1+decay^o)/2*exp x < 1 := by
 let t := min (o:ℝ) 5
 have ht : 0 ≤ t := by unfold t; positivity
 have hq : t ≤ 5 := min_le_right _ _
 have hu : x < 21/200*t := by
  unfold t
  rcases le_total (o:ℝ) 5 with hl|hl
  ·rwa [min_eq_left hl]
  ·rw [min_eq_right hl]; linarith only [h2]
 have hy : x+o*log decay < 21/200*t+t*log decay :=
  add_lt_add_of_lt_of_le hu (mul_le_mul_of_nonpos_right (min_le_left _ _)
   (log_nonpos jy.le wN))
 have hz := exp_lt_exp.mpr hy
 rw [exp_add x,exp_nat_mul,exp_log jy] at hz
 linarith only [exp_lt_exp.mpr hu,hz,pX ht hq]
end ab.aD
namespace ab.aD
open Real Finset aj an ak af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z E : ℕ} {J R : Finset (V × V)}
 {p : V × V → V × V}
namespace Data
variable (h : Data d l z E)
include h
lemma iL : 0 ≤ cN l z ∧ cN l z*E/2 ≤ 1/2 := by
 have hl : 1 ≤ l := by have := h.width; omega
 have hl' : (E:ℝ) ≤ l := by
  exact_mod_cast (by have := h.jj; have := h.width; omega : E ≤ l)
 have ht : (1/((l:ℝ)+1))*E ≤ 1 := by
  rw [one_div,← div_eq_inv_mul,div_le_one (by positivity)]
  linarith only [hl']
 exact ⟨sub_nonneg.mpr (mM hl z),by
  rw [cN,bS]
  linarith only [ht,mul_nonneg (kR l z) (Nat.cast_nonneg (α:=ℝ) E)]⟩
lemma sY {L : ℕ} (hL : L ≤ E) :
  plain d l z E + L * cN l z / 2 ≤ alpha d + E*bS l/2 := by
 have ht : 0 < log (d:ℝ)-153/100 :=
  by linarith only [(ib (by exact_mod_cast h.eM : 16 ≤ (d:ℝ))).1]
 have hv : 0 ≤ (log (d:ℝ)-153/100)*E/(d:ℝ)^2 := by positivity
 have hw := mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ E by exact_mod_cast hL) h.iL.1
 rw [cN] at hw
 rw [plain,cN]
 linarith only [hv,hw]
lemma vK {L : ℕ} (hL : L ≤ E) :
  exp ((L:ℝ)*cN l z/2) ≤ 1+13/20*cN l z*L := by
 obtain ⟨hn,hu⟩ := h.iL
 have hx : (L:ℝ)*cN l z/2 ≤ 1/2 := by
  linarith only [hu,mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ E by exact_mod_cast hL) hn]
 linarith only [q3 (by positivity) hx]
lemma jq {f o : ℕ} (ht : z = f+o) :
  (1+decay^o)/2 * exp (f4 d l z E) < exp (f*aj.beta d) := by
 rw [← div_lt_one (exp_pos _),mul_div_assoc,← exp_sub]
 apply tG
 ·have hq : (z:ℝ) = (f:ℝ)+o := by exact_mod_cast ht
  have hh := h.limit.1
  rw [hq] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left h.vv.le (Nat.cast_nonneg (α:=ℝ) o)]
 ·have hb := (aj.sign (by have := h.eM; omega : 2 ≤ d) h.even).2.le
  linarith only [h.limit.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) f) hb]
end Data
end ab.aD
namespace ab.aD
open Real Finset aj an ak af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z E : ℕ} {J R : Finset (V × V)}
 {p : V × V → V × V}
open aw af.cw
def multiplicity (G : SimpleGraph V) (B W : Finset V) :=
 (eg G B W).card
def penalty (G : SimpleGraph V) (B W : Finset V) (d : ℕ) :=
 f4 d B.card (multiplicity G B W) (aW G B W)
def f3 (G : SimpleGraph V) (B W : Finset V) (p : V × V → V × V) :=
 a9 G (B ∪ W) (af.boundary G (B ∪ W)) p
def fZ (G : SimpleGraph V) (B W : Finset V) (p : V × V → V × V) :=
 (dG Prod.fst p (af.boundary G (B ∪ W))).card
namespace Block
variable (h : bD G S B W d)
include h
lemma params (he : ag G) (hc : G.Preconnected) (hz : aW G B W ≠ 0) :
  Data d B.card (multiplicity G B W) (aW G B W) := by
 have h0 := h.eM
 have h1 := ((h.kT he hc).resolve_left (fun hh => hz hh.1)).2.2.1
 exact ⟨by omega,h.toBlock.even he,h.md,h1,by have := h.few; have := h.jL; omega⟩
lemma qy (he : ag G) :
  (log (d:ℝ)-153/100)*aW G B W/(d:ℝ)^2 ≤ ∑ i ∈ W, Q d B.card (deg G i) := by
 have hd := h.eM
 have hb := h.md
 have hn := h.narrow
 have h1 := h.lI he hd (by omega)
 have hr : (20:ℝ) ≤ d := by exact_mod_cast hd
 have hz : 3*(W.card:ℝ) ≤ d := by exact_mod_cast hn
 have ha : 0 ≤ log (d:ℝ)-153/100 := by linarith only [(qB hr).1]
 have h2 : log (d:ℝ)-153/100 ≤ gU d W.card := by
  rw [gU]
  exact le_add_of_nonneg_right (mul_nonneg (tH hr).1.le (by linarith))
 have hp : (0:ℝ) < d := by linarith
 rw [div_le_iff₀ (by positivity),mul_comm (∑ _ ∈ _, _),mul_comm]
 exact le_trans (mul_le_mul (by exact_mod_cast h.jL) h2 ha (by positivity)) h1
lemma vj (p : V × V → V × V) : fZ G B W p ≤ aW G B W :=
 (card_le_card (filter_subset _ _)).trans_eq (kw h.toaA)
lemma pw (he : ag G) (hp : aB (af.boundary G (B ∪ W)) p) :
  log (f3 G B W p) ≤ cA G (B ∪ W) +
   (plain d B.card (multiplicity G B W) (aW G B W) +
    fZ G B W p*cN B.card (multiplicity G B W)/2) := by
 have h1 := sF h.toaA hp he
 rw [fee,nT,kw h.toaA] at h1
 rw [f3,plain,fZ,cN,multiplicity]
 linarith only [h1,qy h he]
end Block
end ab.aD
namespace ab.aD
open Real Finset aj an ak af aw
open scoped Classical
variable {A : Type} {d l E z : ℕ} {s : Finset A} {w : A → ℝ} {L : A → ℕ} {v : ℝ}
lemma t8 (h : Data d l z E)
  (hw : ∀ i ∈ s, w i ≤ exp (v + (plain d l z E + L i*cN l z/2)))
  (hs : ∀ i ∈ s, L i ≤ E)
  (hl : ∑ i ∈ s, (L i:ℝ) ≤ s.card*(ca z:ℝ)) :
  ∑ i ∈ s, w i ≤ (s.card:ℝ)*exp (v+f4 d l z E) := by
 rw [f4,min_def]
 split
 ·rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => (hw _ hi).trans (exp_le_exp.mpr ?_)
  exact add_le_add le_rfl (h.sY (hs i hi))
 have h1 : (∑ i ∈ s, w i) ≤ ∑ i ∈ s, exp (v+plain d l z E) *
   (1+13/20*cN l z*L i) := by
  refine sum_le_sum fun i hi => (hw _ hi).trans ?_
  rw [← add_assoc,exp_add]
  exact mul_le_mul_of_nonneg_left (h.vK (hs i hi)) (exp_pos _).le
 rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h1
 apply h1.trans
 rw [mid,← add_assoc,exp_add (v+plain d l z E),mul_left_comm]
 refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
 have hg := mul_le_mul_of_nonneg_left hl
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 13/20) h.iL.1)
 have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (13/20*cN l z*ca z))
  (Nat.cast_nonneg (α:=ℝ) s.card)
 linarith only [hg,hu]
end ab.aD
namespace ab.aD
open Real Finset aj an ak af aw
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : aP V} {i j v : V} {d l z E : ℕ} {J R : Finset (V × V)}
 {p : V × V → V × V}
lemma Block.mean {A : Type} {s : Finset A} {p : A → V × V → V × V}
  (h : bD G S B W d) (he : ag G) (hc : G.Preconnected)
  (hz : aW G B W ≠ 0)
  (hp : ∀ i ∈ s, aB (af.boundary G (B ∪ W)) (p i))
  (hm : ∑ i ∈ s, (fZ G B W (p i):ℝ) ≤ s.card*(ca (multiplicity G B W):ℝ)) :
  ∑ i ∈ s, f3 G B W (p i) ≤
   (s.card:ℝ)*exp (cA G (B ∪ W) + penalty G B W d) := by
 refine t8 (Block.params h he hc hz) ?_ (fun _ _ => Block.vj h _) hm
 intro i hi
 exact (Real.log_le_iff_le_exp
  (cw.lP h.toaA (hp i hi) he)).mp
    (Block.pw h he (hp i hi))
end ab.aD
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {A I : Type} {H T U R D : Finset A} {a b : A} {q p : A → A}
structure Injection (T H : Finset A) (κ : A → A) : Prop where
 xY : ∀ a ∈ T, κ a ∈ H
 one : Set.InjOn κ (↑T : Set A)
variable {κ : A → A}
lemma Injection.on_subset (hk : Injection T H κ) (hd : D ⊆ T) :
  D.image κ ⊆ H := image_subset_iff.mpr fun _ ha => hk.xY _ (hd ha)
lemma Injection.image_diff (hk : Injection T H κ) (hd : D ⊆ T) (hr : R ⊆ T) :
  (D \ R).image κ = D.image κ \ R.image κ := by
 ext a
 constructor
 ·intro ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
  refine mem_sdiff.mpr ⟨mem_image_of_mem κ hb,?_⟩
  intro ht
  obtain ⟨c,hc,h⟩ := mem_image.mp ht
  exact hn ((hk.one (hr hc) (hd hb) h) ▸ hc)
 ·intro ha
  obtain ⟨ha,h⟩ := mem_sdiff.mp ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun hh => h (mem_image_of_mem κ hh)⟩,rfl⟩
lemma lB [Fintype A] (hk : Injection T H κ) (hq : aB H q) :
  ea (fun D => D ⊆ T ∧ au q (D.image κ)) := by
 constructor
 ·rintro D ⟨hd,hs⟩
  have h := cu hq (hk.on_subset hd) hs
  rwa [card_image_of_injOn (hk.one.mono hd)] at h
 ·rintro D R ⟨hd,hs⟩ ⟨hr,ht⟩
  refine ⟨sdiff_subset.trans hd,?_⟩
  rw [hk.image_diff hd hr]
  exact hs.diff ht
lemma tl [Fintype A] (he : Even T.card) (hk : Injection T H κ) (hq : aB H q) :
  ∃ p, aB T p ∧ ∀ D ⊆ T, au q (D.image κ) → au p D := by
 obtain ⟨p,hp,ht⟩ := (lB hk hq).extend he
 exact ⟨p,hp,fun D hd hs => ht D hd ⟨hd,hs⟩⟩
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {A I : Type} {H T U R D : Finset A} {a b : A} {q p : A → A}
def factor (P : Prop) : ℝ := if P then 1 else 1/2
lemma lO (P : Prop) : 0 ≤ factor P := by unfold factor; split <;> norm_num
lemma rX (hp : aB T p) {P : Finset A → Prop} {w : Finset A → ℝ}
  (hw : ∀ D ⊆ T, 0 ≤ w D)
  (ho : ∀ D ⊆ T, w D = w (T \ D))
  (hs : ∀ D ⊆ T, P D → au p D)
  (hj : ∀ D ⊆ T, P D → P (T \ D) → P T) :
  ∑ D ∈ T.powerset, (if P D then w D else 0) ≤
   factor (P T) * ∑ D ∈ classes T p, w D := by
 let f (D : Finset A) := if P D then w D else 0
 have he : ∑ D ∈ T.powerset, f D = ∑ D ∈ classes T p, f D := by
  symm
  apply sum_subset (filter_subset _ _)
  intro D hd hh
  exact if_neg (fun ht => hh (al.mpr ⟨mem_powerset.mp hd,hs _ (mem_powerset.mp hd) ht⟩))
 change ∑ D ∈ T.powerset, f D ≤ _
 rw [he]
 have hc (D) (h : D ∈ classes T p) : T \ D ∈ classes T p :=
  al.mpr ⟨sdiff_subset,hp.cU.diff (al.mp h).2⟩
 have hi (D) (h : D ∈ classes T p) : T \ (T \ D) = D := by
  ext x
  have ha : x ∈ D → x ∈ T := fun h' => (al.mp h).1 h'
  simp only [mem_sdiff]
  tauto
 have ht : ∑ D ∈ classes T p, f D = ∑ D ∈ classes T p, f (T \ D) :=
  (sum_bij' (fun D _ => T \ D) (fun D _ => T \ D) hc hc hi hi
    (fun _ _ => rfl) : ∑ D ∈ classes T p, f (T \ D) = ∑ D ∈ classes T p, f D).symm
 apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
 rw [two_mul,ht]
 conv_lhs => rhs; rw [← ht]
 rw [← sum_add_distrib,← mul_assoc,mul_sum]
 refine sum_le_sum fun D hd => ?_
 have hd' := (al.mp hd).1
 have h0 := hw D hd'
 have hc' := hj D hd'
 simp only [f,← ho D hd',factor]
 split_ifs <;> first | linarith | tauto
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
 {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open ak
def targets (g : A → V) (H : Finset A) (b : V → ℕ) :=
 H.powerset.filter fun K => ∀ i, cT g K i = b i
lemma target_mem : K ∈ targets g H b ↔ K ⊆ H ∧ ∀ i, cT g K i = b i := by
 simp [targets]
omit [Fintype V] in
lemma l9 (h : ∀ i, aH g K i = aH g D i) : K = D := by
 ext a
 simpa using (show a ∈ aH g K (g a) ↔ a ∈ aH g D (g a) by rw [h])
lemma pG (g : A → V) (H : Finset A) (b : V → ℕ) :
  (targets g H b).card = ∏ i, (cT g H i).choose (b i) := by
 let r := fun i => powersetCard (b i) (aH g H i)
 have hh : (targets g H b).card = (Fintype.piFinset r).card := by
  refine card_bij (fun K _ => aH g K) ?_ ?_ ?_
  ·intro K hK
   obtain ⟨hs,hc⟩ := target_mem.mp hK
   refine Fintype.mem_piFinset.mpr fun i => mem_powersetCard.mpr ⟨?_,hc i⟩
   exact filter_subset_filter _ hs
  ·intro K _ D _ he
   exact l9 (congrFun he)
  ·intro f hf
   have h (i) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hf i)
   let K := univ.biUnion f
   have hu (i) : aH g K i = f i := by
    ext a
    rw [ak.aM]
    constructor
    ·rintro ⟨ha,he⟩
     obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
     have hij := (ak.aM.mp ((h j).1 hj)).2.symm.trans he
     rwa [← hij]
    ·intro ha
     exact ⟨mem_biUnion.mpr ⟨i,mem_univ _,ha⟩,(ak.aM.mp ((h i).1 ha)).2⟩
   refine ⟨K,target_mem.mpr ⟨?_,fun i => by rw [cT,hu]; exact (h i).2⟩,funext hu⟩
   intro a ha
   obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
   exact (ak.aM.mp ((h i).1 hi)).1
 rw [hh,Fintype.card_piFinset]
 exact prod_congr rfl (fun _ _ => card_powersetCard _ _)
end ab.aG
namespace ab.Closure
open Real Finset aw ak aG
open scoped Classical
variable {A : Type} {E K D X Y : Finset A} {p : A → A} {a : A} {b : ℕ}
def admissible (p : A → A) (E : Finset A) (b : ℕ) (X : Finset A) :=
 (powersetCard b E).filter fun D =>
   (∀ a ∈ E, p a ∈ E → (a ∈ D ↔ p a ∈ D)) ∧
   (∀ a ∈ E, p a ∉ E → (a ∈ D ↔ a ∈ X))
lemma et : D ∈ admissible p E b X ↔ (D ⊆ E ∧ D.card = b) ∧
  (∀ a ∈ E, p a ∈ E → (a ∈ D ↔ p a ∈ D)) ∧
  (∀ a ∈ E, p a ∉ E → (a ∈ D ↔ a ∈ X)) := by
 simp [admissible]
variable [Fintype A]
def ew (p : A → A) (E : Finset A) (a : A) : Prop :=
 p a ∉ E ∨ Fintype.equivFin A a < Fintype.equivFin A (p a)
lemma l3 (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a)
  (ha : a ∈ E) (hp : p a ∈ E) : ew p E (p a) ↔ ¬ ew p E a := by
 have hc : Fintype.equivFin A (p a) ≠ Fintype.equivFin A a :=
  fun h => hn _ ha ((Fintype.equivFin A).injective h)
 simp only [ew,hi a,ha,hp,not_true_eq_false,false_or,not_lt]
 exact lt_iff_le_and_ne.trans (and_iff_left hc)
lemma i8 (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a)
  (hd : D ∈ admissible p E b X) (ha : a ∈ E) :
  ∃ x ∈ E, ew p E x ∧ (x ∈ D ↔ a ∈ D) := by
 by_cases h : ew p E a
 ·exact ⟨a,ha,h,Iff.rfl⟩
 have hp : p a ∈ E := by by_contra ht; exact h (.inl ht)
 exact ⟨p a,hp,(l3 hi hn ha hp).mpr h,((et.mp hd).2.1 a ha hp).symm⟩
lemma mz (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a)
  (hd : D ∈ admissible p E b X) (hk : K ∈ admissible p E b X)
  (hs : ∀ x ∈ E, ¬ew p E x → (x ∈ D ↔ x ∈ K)) : D = K := by
 obtain ⟨⟨hd,_⟩,h1,h2⟩ := et.mp hd
 obtain ⟨⟨hk,_⟩,k1,k2⟩ := et.mp hk
 ext x
 by_cases hx : x ∈ E
 ·by_cases hp : p x ∈ E
  ·by_cases h : ew p E x
   ·exact (h1 x hx hp).trans ((hs _ hp (fun h' => (l3 hi hn hx hp).mp h' h)).trans
          (k1 x hx hp).symm)
   exact hs x hx h
  exact (h2 x hx hp).trans (k2 x hx hp).symm
 exact iff_of_false (fun h => hx (hd h)) (fun h => hx (hk h))
end ab.Closure
namespace ab.Closure
open Real Finset aw ak aG
open scoped Classical
variable {A : Type} {E K D X Y : Finset A} {p : A → A} {a : A} {b : ℕ}
variable [Fintype A]
lemma qe (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a)
  (h0 : 0 < b) (hb : b < E.card) (hd : D ∈ admissible p E b X) :
  ∃ K ∈ powersetCard b E, K ≠ D ∧ ∀ x ∈ E, ¬ew p E x → (x ∈ K ↔ x ∈ D) := by
 obtain ⟨hs,hc⟩ := (et.mp hd).1
 obtain ⟨a,ha⟩ := card_pos.mp (hc.symm ▸ h0 : 0 < D.card)
 obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < (E \ D).card by rw [card_sdiff_of_subset hs,hc]; omega)
 obtain ⟨hc',hc0⟩ := mem_sdiff.mp hc'
 obtain ⟨u,_,hu,hu'⟩ := i8 hi hn hd (hs ha)
 obtain ⟨v,hv,hv',hv''⟩ := i8 hi hn hd hc'
 have he := hu'.mpr ha
 have hm : v ∉ D := fun h => hc0 (hv''.mp h)
 refine ⟨insert v (D.erase u),mem_powersetCard.mpr ⟨insert_subset hv
  ((erase_subset _ _).trans hs),?_⟩,?_,?_⟩
 ·rw [card_insert_of_notMem (fun h => hm (mem_erase.mp h).2),card_erase_of_mem he]
  omega
 ·intro h
  exact hm (h ▸ mem_insert_self _ _ : v ∈ D)
 ·intro x _ hx
  have h1 : x ≠ v := by rintro rfl; contradiction
  have h2 : x ≠ u := by rintro rfl; contradiction
  simp [h1,h2]
lemma q6 (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a)
  (h0 : 0 < b) (hb : b < E.card) (X : Finset A) :
  2 * (admissible p E b X).card ≤ E.card.choose b := by
 choose! f hf hne he using fun D (hd : D ∈ admissible p E b X) => qe hi hn h0 hb hd
 have hinj : Set.InjOn f (↑(admissible p E b X) : Set (Finset A)) := by
  intro D hd K hk h
  apply mz hi hn hd hk
  intro x hx hn
  rw [← he D hd x hx hn,← he K hk x hx hn,h]
 have dis : Disjoint ((admissible p E b X).image f) (admissible p E b X) := by
  apply disjoint_left.mpr
  intro K hk hk'
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hk
  exact hne _ hd (mz hi hn hk' hd (he _ hd))
 have h := card_le_card (union_subset (image_subset_iff.mpr hf)
  (show admissible p E b X ⊆ powersetCard b E from
    fun _ hd => mem_powersetCard.mpr (et.mp hd).1))
 rw [card_union_of_disjoint dis,card_image_of_injOn hinj,card_powersetCard] at h
 rwa [two_mul]
end ab.Closure
namespace ab.Closure
open Real Finset aw ak aG
open scoped Classical
variable {A : Type} {E K D X Y : Finset A} {p : A → A} {a : A} {b : ℕ}
def dO (p : A → A) (E : Finset A) := E.filter fun a => p a ∉ E
def val (p : A → A) (E : Finset A) (b : ℕ) (X : Finset A) : ℝ :=
 (admissible p E b X).card
lemma qr (p : A → A) (E : Finset A) (b : ℕ) :
  ∑ X ∈ (dO p E).powerset, val p E b X ≤ E.card.choose b := by
 let t (D : Finset A) := D ∩ dO p E
 have hh (X) (hx : X ∈ (dO p E).powerset) :
   admissible p E b X ⊆ (powersetCard b E).filter fun D => t D = X := by
  intro D hd
  obtain ⟨hs,_,ht⟩ := et.mp hd
  refine mem_filter.mpr ⟨mem_powersetCard.mpr hs,?_⟩
  ext a
  rw [show t D = D ∩ dO p E from rfl,mem_inter]
  constructor
  ·rintro ⟨hd,he⟩
   obtain ⟨ha,hn⟩ := mem_filter.mp he
   exact (ht a ha hn).mp hd
  ·intro h
   have he := mem_powerset.mp hx h
   obtain ⟨ha,hn⟩ := mem_filter.mp he
   exact ⟨(ht a ha hn).mpr h,he⟩
 unfold val
 rw [← Nat.cast_sum,Nat.cast_le]
 refine (sum_le_sum (fun X hx => card_le_card (hh X hx))).trans ?_
 rw [sum_card_fiberwise_eq_card_filter,← card_powersetCard]
 exact card_filter_le _ _
def ep (q b : ℕ) : ℝ := if 0 < b ∧ b < q then √(1/2) else 1
lemma we (q b : ℕ) : 0 ≤ ep q b := by unfold ep; split <;> positivity
variable [Fintype A]
lemma u4 (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a) (b : ℕ) (X : Finset A) :
  val p E b X ≤ ep E.card b ^ 2 * E.card.choose b := by
 rw [val,ep]
 split
 ·rename_i h
  rw [sq_sqrt (by norm_num)]
  have ht : 2 * ((admissible p E b X).card : ℝ) ≤ E.card.choose b :=
   by exact_mod_cast q6 hi hn h.1 h.2 X
  linarith
 ·rw [one_pow,one_mul,Nat.cast_le,← card_powersetCard]
  exact card_le_card (fun _ hd => mem_powersetCard.mpr (et.mp hd).1)
lemma t3 (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a) (b : ℕ) :
  √(∑ X ∈ (dO p E).powerset, val p E b X ^ 2) ≤
    ep E.card b * E.card.choose b := by
 apply sqrt_le_iff.mpr
 refine ⟨mul_nonneg (we _ _) (Nat.cast_nonneg _),?_⟩
 have hh (X) : val p E b X ^ 2 ≤ ep E.card b ^ 2 * E.card.choose b * val p E b X := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (u4 hi hn b X) (Nat.cast_nonneg _)
 refine (sum_le_sum (fun X _ => hh X)).trans ?_
 rw [← mul_sum,mul_pow,mul_assoc,sq ((E.card.choose b:ℕ):ℝ)]
 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (qr p E b)
  (Nat.cast_nonneg _)) (sq_nonneg _)
end ab.Closure
namespace ab.Closure
open Real Finset aw ak aG
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
 {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open ak
variable {E : Finset A} {f : V → Finset A → ℝ}
lemma uG (x y z w : ℝ) :
  x*z + y*w ≤ √(x^2+y^2)*√(z^2+w^2) := by
 rw [← sqrt_mul (by positivity)]
 apply le_sqrt_of_sq_le
 nlinarith [sq_nonneg (x*w-y*z)]
lemma t5 (h : i ≠ j) (x y z : V → ℝ) (hn : ∀ u, 0 ≤ x u)
  (he : ∀ u, u ≠ i → u ≠ j → x u = y u ∧ x u = z u)
  (hi : z i = √(x i^2+y i^2)) (hj : z j = √(x j^2+y j^2)) :
  (∏ u, x u) + ∏ u, y u ≤ ∏ u, z u := by
 let T := (univ.erase i).erase j
 have h2 : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
 have hh (u) (hu : u ∈ T) := he u (mem_erase.mp (mem_erase.mp hu).2).1 (mem_erase.mp hu).1
 have h1 : ∏ u ∈ T, y u = ∏ u ∈ T, x u := prod_congr rfl fun u hu => (hh u hu).1.symm
 have h3 : ∏ u ∈ T, z u = ∏ u ∈ T, x u := prod_congr rfl fun u hu => (hh u hu).2.symm
 have ht (r : V → ℝ) : ∏ u, r u = r i*r j*∏ u ∈ T, r u := by
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ h2,mul_assoc]
 rw [ht x,ht y,ht z,h1,h3,hi,hj,← add_mul]
 exact mul_le_mul_of_nonneg_right (uG _ _ _ _) (prod_nonneg (fun u _ => hn u))
def shrink (g : A → V) (p : A → A) (a : A) (f : V → Finset A → ℝ) (i : V) (X : Finset A) :=
 if i = g a ∨ i = g (p a) then
  √(f i X ^2 + f i (X ∪ aH g (pair p a) i) ^2) else f i X
omit [Fintype V] in
lemma g6 (g : A → V) (E D : Finset A) (i : V) :
  aH g (E ∪ D) i = aH g E i ∪ aH g D i := filter_union _ _ _
lemma vH (ha : g a ≠ g (p a)) (hn : ∀ i X, 0 ≤ f i X) (D : Finset A) :
  (∏ i, f i (aH g D i)) + ∏ i, f i (aH g (D ∪ pair p a) i) ≤
    ∏ i, shrink g p a f i (aH g D i) := by
 apply t5 ha _ _ _ (fun i => hn _ _)
 ·intro i hi hj
  have he : aH g (pair p a) i = ∅ := by
   simp [aH,pair,filter_insert,hi.symm,hj.symm]
  simp [shrink,hi,hj,g6,he]
 ·simp [shrink,g6]
 ·simp [shrink,g6]
end ab.Closure
namespace ab.Closure
open Real Finset aw ak aG
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
 {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open ak
variable {E : Finset A} {f : V → Finset A → ℝ}
omit [Fintype V] in
lemma sS {x : A} (hx : x ∉ E) (w : Finset A → ℝ) :
  ∑ D ∈ (insert x E).powerset, w D = ∑ D ∈ E.powerset, (w D + w (D ∪ {x})) := by
 rw [powerset_insert, sum_union, sum_add_distrib]
 ·rw [sum_image]
  ·simp [union_singleton]
  ·intro D hd K hk h
   have h1 : x ∉ D := fun hh => hx (mem_powerset.mp hd hh)
   have h2 : x ∉ K := fun hh => hx (mem_powerset.mp hk hh)
   simpa [h1,h2] using congrArg (fun S : Finset A => S.erase x) h
 ·apply disjoint_left.mpr
  intro D hd h
  obtain ⟨K,hk,rfl⟩ := mem_image.mp h
  exact hx (mem_powerset.mp hd (mem_insert_self _ _))
omit [Fintype V] in
lemma s6 (h : b9 p E) (ha : a ∈ E) (hc : g a ≠ g (p a))
  (f : V → Finset A → ℝ) (i : V) :
  ∑ D ∈ (aH g (cL p E a) i).powerset, shrink g p a f i D ^ 2 =
   ∑ D ∈ (aH g E i).powerset, f i D ^ 2 := by
 have hj : aH g E i =
   aH g (cL p E a) i ∪ aH g (pair p a) i := by
  rw [← g6,cL,sdiff_union_of_subset (h.part ha)]
 by_cases ht : i = g a ∨ i = g (p a)
 ·have hs : ∃ x, aH g (pair p a) i = {x} := by
   rcases ht with rfl|rfl
   ·exact ⟨a,by
          ext b
          simp only [ak.aM,pair,mem_insert,mem_singleton]
          exact ⟨fun ⟨hb,he⟩ => hb.resolve_right (fun heq => hc (he.symm.trans (congrArg g heq))),
           fun hb => ⟨.inl hb,congrArg g hb⟩⟩⟩
   ·exact ⟨p a,by simp [aH,pair,filter_insert,hc]⟩
  obtain ⟨x,hx⟩ := hs
  have hn : x ∉ aH g (cL p E a) i := by
   have h1 : x ∈ aH g (pair p a) i := hx.symm ▸ mem_singleton_self _
   exact fun h2 => (mem_sdiff.mp (ak.aM.mp h2).1).2 (ak.aM.mp h1).1
  rw [hj,hx,union_singleton,sS hn]
  refine sum_congr rfl fun D _ => ?_
  rw [shrink,if_pos ht,hx,sq_sqrt (by positivity)]
 ·have h0 : aH g (pair p a) i = ∅ := by
   push Not at ht
   simp [aH,pair,filter_insert,ht.1.symm,ht.2.symm]
  rw [hj,h0,union_empty]
  exact sum_congr rfl fun D _ => by rw [shrink,if_neg ht]
end ab.Closure
namespace ab.Closure
open Real Finset aw ak aG
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
 {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open ak
variable {E : Finset A} {f : V → Finset A → ℝ}
lemma rR (h : b9 p E) (hc : ∀ a ∈ E, g a ≠ g (p a))
  (hn : ∀ i X, 0 ≤ f i X) :
  (∑ D ∈ classes E p, ∏ i, f i (aH g D i)) ≤
    ∏ i, √(∑ D ∈ (aH g E i).powerset, f i D ^ 2) := by
 induction E using Finset.strongInductionOn generalizing f with
 | _ E ih =>
  rcases E.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  ·have h0 : classes (∅ : Finset A) p = {∅} := by
    have hh : au p ∅ := fun _ => by simp
    simp [classes,hh]
   simp [h0,aH,sqrt_sq (hn _ _)]
  have hs : cL p E a ⊂ E := by
   exact ⟨sdiff_subset,fun ht => (mem_sdiff.mp (ht ha)).2 (by simp [pair])⟩
  have h1 : ∀ i X, 0 ≤ shrink g p a f i X := by
   intro i X
   unfold shrink
   split
   ·exact sqrt_nonneg _
   ·exact hn _ _
  have h2 := ih _ hs (h.smaller a) (fun x hx => hc _ (hs.1 hx)) h1
  simp_rw [s6 h ha (hc a ha)] at h2
  refine le_trans ?_ h2
  rw [← sum_filter_add_sum_filter_not (classes E p) (fun D => a ∈ D),add_comm,
   h.gA ha,h.gB ha,← sum_add_distrib]
  exact sum_le_sum fun D _ => vH (hc _ ha) hn D
end ab.Closure
namespace ab.Closure
open Real Finset aw ak aG
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
 {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open ak
variable {E : Finset A} {f : V → Finset A → ℝ}
def cx (g : A → V) (p : A → A) (H : Finset A) :=
 H.filter fun a => g a ≠ g (p a)
omit [Fintype V] in
lemma dZ : a ∈ cx g p H ↔ a ∈ H ∧ g a ≠ g (p a) := by simp [cx]
omit [Fintype V] in
lemma g7 (hp : aB H p) (g : A → V) : b9 p (cx g p H) := by
 refine ⟨hp.inv,fun a => ?_,fun a ha => (hp.move _).mpr (dZ.mp ha).1⟩
 rw [dZ,dZ,hp.cU,hp.inv,ne_comm]
omit [Fintype V] in
lemma sL (hp : aB H p) (g : A → V) (i : V) :
  aH g (cx g p H) i = dO p (aH g H i) := by
 ext a
 rw [ak.aM,dZ,dO,mem_filter,ak.aM,ak.aM,hp.cU]
 by_cases ht : g a = i
 ·rw [ht,ne_comm]; tauto
 ·tauto
def closed (g : A → V) (H : Finset A) (b : V → ℕ) (p : A → A) :=
 (targets g H b).filter (au p)
lemma jN : K ∈ closed g H b p ↔ (K ⊆ H ∧ ∀ i, cT g K i = b i) ∧ au p K := by
 simp only [closed,mem_filter,target_mem]
lemma kl (hp : aB H p) (hk : K ∈ closed g H b p) :
  K ∩ cx g p H ∈ classes (cx g p H) p :=
 al.mpr ⟨inter_subset_right,(jN.mp hk).2.inter (g7 hp g).closed⟩
lemma nH (hp : aB H p) (hk : K ∈ closed g H b p) (i : V) :
  aH g K i ∈ admissible p (aH g H i) (b i) (aH g (K ∩ cx g p H) i) := by
 obtain ⟨⟨hs,hb⟩,hd⟩ := jN.mp hk
 refine et.mpr ⟨⟨filter_subset_filter _ hs,hb i⟩,?_,?_⟩
 ·intro a ha hc
  simp only [ak.aM,(ak.aM.mp ha).2,(ak.aM.mp hc).2,hd a]
 ·intro a ha hc
  obtain ⟨ha,hi⟩ := ak.aM.mp ha
  have he : a ∈ cx g p H := dZ.mpr
   ⟨ha,fun h => hc (ak.aM.mpr ⟨hp.bY ha,h.symm.trans hi⟩)⟩
  simp only [ak.aM,mem_inter,he,and_true]
lemma lq (hp : aB H p) (g : A → V) (b : V → ℕ) :
  ((closed g H b p).card:ℝ) ≤
    ∑ D ∈ classes (cx g p H) p, ∏ i, val p (aH g H i) (b i) (aH g D i) := by
 have hc := card_eq_sum_card_fiberwise (s:=closed g H b p)
  (t:=classes (cx g p H) p) (f:=fun K => K ∩ cx g p H)
  (fun _ hk => kl hp hk)
 rw [hc,Nat.cast_sum]
 apply sum_le_sum
 intro D _
 let r := fun i => admissible p (aH g H i) (b i) (aH g D i)
 have hu : ∏ i, val p (aH g H i) (b i) (aH g D i) =
   ((Fintype.piFinset r).card:ℝ) := by rw [Fintype.card_piFinset,Nat.cast_prod]; rfl
 rw [hu,Nat.cast_le]
 apply card_le_card_of_injOn (aH g)
 ·intro K h
  obtain ⟨hK,rfl⟩ := mem_filter.mp h
  exact Fintype.mem_piFinset.mpr (nH hp hK)
 ·exact fun _ _ _ _ he => l9 (congrFun he)
end ab.Closure
namespace ab.Closure
open Real Finset aw ak aG
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
 {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open ak
variable {E : Finset A} {f : V → Finset A → ℝ}
def c6 (g : A → V) (H : Finset A) (b : V → ℕ) :=
 univ.filter fun i => 0 < b i ∧ b i < cT g H i
variable [Fintype A]
lemma mN (hp : aB H p) (g : A → V) (b : V → ℕ) :
  ((closed g H b p).card:ℝ) ≤
    (√(1/2))^(c6 g H b).card * (targets g H b).card := by
 refine (lq hp g b).trans ?_
 let r := fun i => val p (aH g H i) (b i)
 have h0 : ∀ i X, 0 ≤ r i X := fun _ _ => Nat.cast_nonneg _
 refine (rR (g7 hp g) (fun _ ha => (dZ.mp ha).2) h0).trans ?_
 have h1 : ∏ i, ep (cT g H i) (b i) = √(1/2)^(c6 g H b).card := by
  simp only [ep,prod_ite,prod_const,one_pow,mul_one,c6]
 rw [← h1,pG,Nat.cast_prod,← prod_mul_distrib]
 apply prod_le_prod (fun _ _ => sqrt_nonneg _)
 intro i _
 rw [sL hp]
 exact t3 hp.inv (fun a ha => (hp.move a).mpr (ak.aM.mp ha).1) (b i)
lemma qv (hp : aB H p) (g : A → V) (b : V → ℕ) :
  ∑ K ∈ targets g H b, aG.factor (au p K) ≤
   (targets g H b).card * ((1+aD.decay^(c6 g H b).card)/2) := by
 have h1 : (√(1/2):ℝ) ≤ aD.decay := sqrt_le_iff.mpr ⟨aD.jy.le,aD.wK⟩
 have h2 := (mN hp g b).trans (mul_le_mul_of_nonneg_right
  (pow_le_pow_left₀ (sqrt_nonneg _) h1 _) (Nat.cast_nonneg _))
 have h3 (K : Finset A) : aG.factor (au p K) =
   1/2 + (if au p K then (1:ℝ) else 0)/2 := by
  unfold aG.factor
  split <;> norm_num
 simp_rw [h3]
 rw [sum_add_distrib,← sum_div,← sum_div,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
 unfold closed at h2
 linarith
end ab.Closure
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {T D : Finset (V × V)} {a b c : V × V}
 {p : V × V → V × V} {σ τ : Equiv.Perm (V × V)} {i : V}
def aI (T : Finset (V × V)) :=
 univ.filter fun σ : Equiv.Perm (V × V) => au σ T ∧ ∀ x, (σ x).2 = x.2
lemma aR : σ ∈ aI T ↔ au σ T ∧ ∀ x, (σ x).2 = x.2 := by
 simp [aI]
lemma oe (T : Finset (V × V)) : 0 < (aI T).card :=
 card_pos.mpr ⟨Equiv.refl _,aR.mpr ⟨fun _ => Iff.rfl,fun _ => rfl⟩⟩
lemma ux (ha : a ∈ T) (hb : b ∈ T) (hab : a.2 = b.2) :
  Equiv.swap a b ∈ aI T := by
 rw [aR,au]
 constructor <;> intro x <;> by_cases h1 : x = a
 all_goals try subst x; simp [ha,hb,hab]
 all_goals by_cases h2 : x = b
 all_goals try subst x; simp [ha,hb,hab]
 all_goals rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
lemma mo (hs : σ ∈ aI T) (ht : τ ∈ aI T) :
  σ.trans τ ∈ aI T := by
 obtain ⟨h1,h2⟩ := aR.mp hs
 obtain ⟨h3,h4⟩ := aR.mp ht
 exact aR.mpr ⟨fun x => (h3 _).trans (h1 x),
  fun x => (h4 _).trans (h2 x)⟩
lemma dJ (hs : σ ∈ aI T) : σ.symm ∈ aI T := by
 obtain ⟨h1,h2⟩ := aR.mp hs
 exact aR.mpr ⟨fun x => by simpa using (h1 (σ.symm x)).symm,
  fun x => by simpa using (h2 (σ.symm x)).symm⟩
lemma gj (hs : σ ∈ aI T) : T.image σ = T := by
 ext x
 constructor
 ·rintro h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact ((aR.mp hs).1 a).mpr ha
 ·intro hx
  exact mem_image.mpr ⟨σ.symm x,((aR.mp (dJ hs)).1 x).mpr hx,
   σ.apply_symm_apply x⟩
def transport (p : V × V → V × V) (σ : Equiv.Perm (V × V)) (x : V × V) :=
 σ (p (σ.symm x))
omit [Fintype V] in
lemma fk (p : V × V → V × V) (σ : Equiv.Perm (V × V)) (a : V × V) :
  transport p σ (σ a) = σ (p a) := by simp [transport]
lemma fp (hp : aB T p) (hs : σ ∈ aI T) :
  aB T (transport p σ) := by
 refine ⟨fun x => ?_,fun x => ?_⟩
 ·simp only [transport,Equiv.symm_apply_apply,hp.inv _,Equiv.apply_symm_apply]
 ·obtain ⟨a,rfl⟩ := σ.surjective x
  rw [fk,Ne,σ.injective.eq_iff,← Ne,hp.move,(aR.mp hs).1]
omit [Fintype V] in
lemma iw (h : au p (D.image σ.symm)) : au (transport p σ) D := by
 intro x
 rw [transport]
 have hh (a : V × V) : a ∈ D.image σ.symm ↔ σ a ∈ D := by
  rw [mem_image]
  simp [Equiv.symm_apply_eq]
 simpa only [hh,Equiv.apply_symm_apply] using h (σ.symm x)
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {T D : Finset (V × V)} {a b c : V × V}
 {p : V × V → V × V} {σ τ : Equiv.Perm (V × V)} {i : V}
def group (T : Finset (V × V)) (i : V) := T.filter fun a => a.2 = i
def collision (a c : V × V) (σ : Equiv.Perm (V × V)) : ℝ :=
 if (σ a).1 = (σ c).1 then 1 else 0
lemma m1 (ha : a ∈ T) (hb : b ∈ T) (hab : a.2 = b.2) (hac : a.2 ≠ c.2) :
  ∑ σ ∈ aI T, collision a c σ = ∑ σ ∈ aI T, collision b c σ := by
 let τ := Equiv.swap a b
 have ht : τ ∈ aI T := ux ha hb hab
 have hc : τ c = c := Equiv.swap_apply_of_ne_of_ne
  (fun h => hac (congrArg Prod.snd h.symm))
  (fun h => hac (hab.trans (congrArg Prod.snd h.symm)))
 have he (σ : Equiv.Perm (V × V)) : τ.trans (τ.trans σ) = σ := by
  ext x : 1
  simp [τ]
 refine sum_bij' (fun σ _ => τ.trans σ) (fun σ _ => τ.trans σ)
  (fun _ h => mo ht h) (fun _ h => mo ht h)
  (fun σ _ => he σ) (fun σ _ => he σ) ?_
 intro σ _
 simp only [collision,Equiv.trans_apply,hc,show τ b = a from Equiv.swap_apply_right a b]
lemma pq (hs : σ ∈ aI T) (c : V × V) (i : V) :
  ∑ a ∈ group T i, collision a c σ ≤ 1 := by
 let x : V × V := σ.symm ((σ c).1,i)
 have ht : ∑ a ∈ group T i, collision a c σ =
   ∑ a ∈ group T i, if a = x then (1:ℝ) else 0 := by
  apply sum_congr rfl
  intro a ha
  have he : (σ a).2 = i := ((aR.mp hs).2 a).trans (mem_filter.mp ha).2
  have hx : (σ a).1 = (σ c).1 ↔ a = x := by
   conv_rhs => rw [← σ.injective.eq_iff,show σ x = ((σ c).1,i) from σ.apply_symm_apply _]
   exact ⟨fun h => Prod.ext h he,fun h => by rw [h]⟩
  simp only [collision,hx]
 rw [ht,sum_ite_eq']
 split <;> norm_num
lemma lS (hp : aB T p) (ha : a ∈ T) :
  ((group T a.2).card:ℝ)*(∑ σ ∈ aI T, collision a (p a) σ) ≤ (aI T).card := by
 by_cases hh : a.2 = (p a).2
 ·have h0 : ∀ σ ∈ aI T, collision a (p a) σ = 0 := by
   intro σ hs
   refine if_neg ?_
   intro hx
   exact (hp.move a).mpr ha (σ.injective (Prod.ext hx (by rw [(aR.mp hs).2,
    (aR.mp hs).2,hh])).symm)
  rw [sum_eq_zero h0,mul_zero]
  exact Nat.cast_nonneg _
 rw [← nsmul_eq_mul,← sum_const]
 calc
  _ = ∑ b ∈ group T a.2, ∑ σ ∈ aI T, collision b (p a) σ := by
   refine sum_congr rfl fun b hb => m1 ha (mem_filter.mp hb).1
    (mem_filter.mp hb).2.symm hh
  _ ≤ _ := by
   rw [sum_comm]
   simpa using sum_le_sum (s:=aI T) (fun σ hs => pq hs (p a) a.2)
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {T D : Finset (V × V)} {a b c : V × V}
 {p : V × V → V × V} {σ τ : Equiv.Perm (V × V)} {i : V}
lemma sM (hp : aB T p) (hi : i ∈ T.image Prod.snd) :
  ∑ a ∈ group T i, ∑ σ ∈ aI T, collision a (p a) σ ≤ (aI T).card := by
 have h0 : (0:ℝ) < (group T i).card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact_mod_cast card_pos.mpr (show (group T a.2).Nonempty from
   ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)
 apply le_of_mul_le_mul_left _ h0
 rw [mul_sum]
 have hb (a) (ha : a ∈ group T i) :
   (↑(group T i).card:ℝ) * ∑ σ ∈ aI T, collision a (p a) σ ≤ (aI T).card :=
  (mem_filter.mp ha).2 ▸ lS hp (mem_filter.mp ha).1
 simpa [nsmul_eq_mul] using sum_le_sum hb
lemma o0 (hp : aB T p) :
  ∑ a ∈ T, ∑ σ ∈ aI T, collision a (p a) σ ≤
   (aI T).card * (ca (T.image Prod.snd).card:ℝ) := by
 rw [ca]
 split
 ·rename_i hz
  obtain ⟨i,hi⟩ := card_eq_one.mp hz
  have hv (a) (ha : a ∈ T) : a.2 = i :=
   mem_singleton.mp (hi ▸ mem_image_of_mem Prod.snd ha : a.2 ∈ ({i} : Finset V))
  have h0 (a) (ha : a ∈ T) (σ) (hs : σ ∈ aI T) : collision a (p a) σ = 0 := by
   refine if_neg ?_
   intro hx
   exact (hp.move a).mpr ha (σ.injective (Prod.ext hx (by rw [(aR.mp hs).2,
    (aR.mp hs).2,hv a ha,hv _ (hp.bY ha)])).symm)
  rw [sum_eq_zero (fun a ha => sum_eq_zero (h0 a ha)),Nat.cast_zero,mul_zero]
 rw [← sum_fiberwise_of_maps_to (s:=T) (t:=T.image Prod.snd) (g:=Prod.snd)
  (fun _ ha => mem_image_of_mem Prod.snd ha)]
 simpa only [group,sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (s:=T.image Prod.snd) (fun _ hi => sM hp hi)
lemma um (hp : aB T p) :
  ∑ σ ∈ aI T, ((ak.dG Prod.fst (transport p σ) T).card:ℝ) ≤
   (aI T).card * (ca (T.image Prod.snd).card:ℝ) := by
 refine le_trans (le_of_eq ?_) (o0 hp)
 conv_rhs => rw [sum_comm]
 apply sum_congr rfl
 intro σ hs
 have hd : (↑(ak.dG Prod.fst (transport p σ) T).card:ℝ) =
   ∑ _ ∈ ak.dG Prod.fst (transport p σ) T, (1:ℝ) := by simp
 rw [hd,ak.dG,sum_filter]
 nth_rw 1 [← gj hs]
 rw [sum_image σ.injective.injOn]
 simp only [fk,collision]
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
lemma gP (h : aA G S B W d) :
  (af.boundary G (B ∪ W)).image Prod.snd = eg G B W := by
 ext i
 constructor
 ·intro hi
  obtain ⟨⟨j,i⟩,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨he,_,hn⟩ := bw.mp hj
  exact mem_biUnion.mpr ⟨j,cw.ma h hj,mem_sdiff.mpr ⟨aC.mpr he,hn⟩⟩
 ·intro hi
  obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hi
  obtain ⟨he,hn⟩ := mem_sdiff.mp hh
  exact mem_image.mpr ⟨(j,i),bw.mpr
   ⟨aC.mp he,mem_union_right _ hj,hn⟩,rfl⟩
lemma lF (h : bD G S B W d) (he : ag G) (hc : G.Preconnected)
  (hz : aW G B W ≠ 0) (hp : aB (af.boundary G (B ∪ W)) p) :
  ∑ σ ∈ aI (af.boundary G (B ∪ W)), f3 G B W (transport p σ) ≤
   ((aI (af.boundary G (B ∪ W))).card:ℝ) *
   exp (cA G (B ∪ W) + penalty G B W d) := by
 refine aD.Block.mean h he hc hz (fun _ hs => fp hp hs) ?_
 rw [aD.multiplicity,← gP h.toaA]
 exact um hp
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
local instance : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
def qx (G : SimpleGraph V) (S : Finset V) (m : cY V) (D : Finset (V × V)) :=
 D ⊆ af.boundary G S ∧ ∃ X, ax G S X ∧ au (ck m) (bits X ∪ D)
lemma mv (hx : ax G S X) (hd : D ⊆ af.boundary G S) :
  Disjoint (bits X) D := by
 apply disjoint_left.mpr
 rintro ⟨i,j⟩ hi hj
 exact (bw.mp (hd hj)).2.2 (ai.mp (hx.sub i (aN.mp hi))).2.1
lemma ln (X : aP V) (D : Finset (V × V)) :
  bits (fun i => X i ∪ aK D i) = bits X ∪ D := by
 ext ⟨i,j⟩; simp
lemma mC (hx : ax G S X) (hd : D ⊆ af.boundary G S) :
  bits X ∪ D ⊆ flags G := union_subset (b8 hx.es) (hd.trans (filter_subset _ _))
lemma possible (hm : m ∈ aF G) : ea (qx G S m) := by
 constructor
 ·rintro D ⟨hd,X,hx,h⟩
  have he := cu (fO hm) (mC hx hd) h
  rw [card_union_of_disjoint (mv hx hd)] at he
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hx.even
  exact ⟨a-b,by omega⟩
 ·rintro D K ⟨hd,X,hx,h⟩ ⟨hk,Y,hy,h'⟩
  refine ⟨sdiff_subset.trans hd,_,hx.diff hy,?_⟩
  have ht : bits (fun i => X i \ Y i) ∪ (D \ K) = (bits X ∪ D) \ (bits Y ∪ K) := by
   ext ⟨i,j⟩
   have h1 : j ∈ X i → (i,j) ∉ K := fun a => disjoint_left.mp (mv hx hk) (aN.mpr a)
   have h2 : j ∈ Y i → (i,j) ∉ D := fun a => disjoint_left.mp (mv hy hd) (aN.mpr a)
   simp only [aN,mem_union,mem_sdiff]
   tauto
  rw [ht]
  exact h.diff h'
lemma mq (G : SimpleGraph V) (S : Finset V) : ax G S (aE G S) :=
 ⟨fun _ => le_rfl,fun _ _ => cv⟩
lemma mQ (hm : m ∈ aF G) : qx G S m (af.boundary G S) := by
 refine ⟨le_rfl,aE G S,mq G S,?_⟩
 rintro ⟨i,j⟩
 have hv (a : V) : (i,a) ∈ bits (aE G S) ∪ af.boundary G S ↔ i ∈ S ∧ a ∈ bk G i := by
  simp only [mem_union,aN,ai,bw,aC]
  tauto
 rw [ck,hv,hv,(c9.mp hm i).cU]
lemma w9 (hm : m ∈ aF G) :
  ∃ q, aB (af.boundary G S) q ∧ ∀ D, qx G S m D → au q D := by
 have h := possible (S:=S) hm
 obtain ⟨q,hq,ht⟩ := h.extend (h.even _ (mQ hm))
 exact ⟨q,hq,fun D hd => ht D hd.1 hd⟩
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
def response (G : SimpleGraph V) (S : Finset V) (D : Finset (V × V)) :=
 ∑ X ∈ bn G S, weight G (fun i => X i ∪ aK D i)
lemma iU (G : SimpleGraph V) (S : Finset V) (D : Finset (V × V)) :
  0 ≤ response G S D := sum_nonneg fun _ _ => dt _ _
lemma v8 (G : SimpleGraph V) (S : Finset V) (T : Finset (V × V)) (p) :
  ak.a9 G S T p = ∑ D ∈ classes T p, response G S D := by
 unfold ak.a9 response
 rw [sum_comm]
 exact sum_congr rfl fun D _ => sum_congr rfl fun X _ => ak.fl G X D
def fibre (G : SimpleGraph V) (S : Finset V) (m : cY V) (D : Finset (V × V)) :=
 (bn G S).filter fun X => au (ck m) (bits X ∪ D)
lemma f6 : X ∈ fibre G S m D ↔ ax G S X ∧ au (ck m) (bits X ∪ D) :=
 by simp [fibre]
lemma uP (hd : D ⊆ af.boundary G S) :
  ((fibre G S m D).card:ℝ) ≤ b3 G S m := by
 rw [b3,Nat.cast_le]
 rcases (fibre G S m D).eq_empty_or_nonempty with h0 | ⟨X,hx⟩
 ·rw [h0,card_empty]; exact Nat.zero_le _
 obtain ⟨hx,hp⟩ := f6.mp hx
 refine card_le_card_of_injOn (aS X) ?_ (Function.Involutive.injective
  (show Function.Involutive (aS X) from fun Y => cG X Y)).injOn
 intro Y hy
 obtain ⟨hy,hq⟩ := f6.mp hy
 refine bJ.mpr ⟨hx.aS hy,bm.mpr ?_⟩
 have ha : bits (aS X Y) = symmDiff (bits Y ∪ D) (bits X ∪ D) := by
  rw [fH]
  ext i
  have h1 : i ∈ bits X → i ∉ D := fun h => disjoint_left.mp (mv hx hd) h
  have h2 : i ∈ bits Y → i ∉ D := fun h => disjoint_left.mp (mv hy hd) h
  simp only [mem_symmDiff,mem_union]
  tauto
 rw [ha]
 exact fF hq hp
lemma pZ (he : ag G) (hd : D ⊆ af.boundary G S) :
  (aF G).card * response G S D =
    ∑ m ∈ aF G, ((fibre G S m D).card:ℝ) := by
 have hf (m) : ((fibre G S m D).card:ℝ) =
   ∑ X ∈ bn G S, if accepts (fun i => X i ∪ aK D i) m then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have ha (X : aP V) : bits (fun i => X i ∪ aK D i) = bits X ∪ D := by
   ext ⟨i,j⟩; simp
  congr 2
  ext X
  simp only [f6,mem_filter,ay,bm,ha]
 simp_rw [hf]
 rw [response,mul_sum]
 conv_rhs => rw [sum_comm]
 apply sum_congr rfl
 intro X hx
 rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,fu,iN he]
 rw [← ov,ln,← aq.pK]
 exact mC (ay.mp hx) hd
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
lemma g2 (hx : ax G S X) (hd : D ⊆ af.boundary G S) (i : V) :
  (X i ∪ aK D i).card = (X i).card + (aK D i).card := by
 apply card_union_of_disjoint
 exact disjoint_left.mpr fun j hj hh =>
  disjoint_left.mp (mv hx hd) (aN.mpr hj) (aT.mp hh)
lemma pE (hd : D ⊆ af.boundary G S) (hk : K ⊆ af.boundary G S)
  (hh : ∀ i, (aK D i).card = (aK K i).card) :
  response G S D = response G S K := by
 apply sum_congr rfl
 intro X hx
 apply prod_congr rfl
 intro i _
 rw [g2 (ay.mp hx) hd,g2 (ay.mp hx) hk,hh]
def opposite (G : SimpleGraph V) (S : Finset V) (X : aP V) := fun i => aE G S i \ X i
lemma kk (hx : X ∈ bn G S) : opposite G S X ∈ bn G S :=
 ay.mpr ((mq G S).diff (ay.mp hx))
lemma l7 (hx : X ∈ bn G S) : opposite G S (opposite G S X) = X := by
 funext i
 ext j
 have hh : j ∈ X i → j ∈ aE G S i := fun a => (ay.mp hx).sub i a
 simp only [opposite,mem_sdiff]
 tauto
lemma ri (hx : X ∈ bn G S) (hd : D ⊆ af.boundary G S) :
  weight G (fun i => X i ∪ aK D i) =
   weight G (fun i => opposite G S X i ∪ aK (af.boundary G S \ D) i) := by
 apply prod_congr rfl
 intro i _
 rw [g2 (ay.mp hx) hd,g2 (ay.mp (kk hx)) sdiff_subset]
 have ht : aK (af.boundary G S \ D) i = aK (af.boundary G S) i \ aK D i := by
  ext j; simp
 have hs : aK D i ⊆ aK (af.boundary G S) i := by
  intro j hj; exact aT.mpr (hd (aT.mp hj))
 rw [opposite,ht,card_sdiff_of_subset ((ay.mp hx).sub i),card_sdiff_of_subset hs]
 by_cases hi : i ∈ S
 ·have ha := (bB G S).cJ i hi
  rw [iK,size] at ha
  have hb := card_le_card ((ay.mp hx).sub i)
  have hc := card_le_card hs
  rw [mu,mu,show deg G i - ((X i).card + (aK D i).card) = _ from
   (show deg G i - ((X i).card + (aK D i).card) =
   ((aE G S i).card-(X i).card + ((aK (af.boundary G S) i).card - (aK D i).card)) by omega),
   show deg G i - ((aE G S i).card-(X i).card +
    ((aK (af.boundary G S) i).card-(aK D i).card)) = (X i).card+(aK D i).card by omega,
   mul_comm]
 ·have hz : aK (af.boundary G S) i = ∅ := by ext j; simp [hi]
  have hh : aE G S i = ∅ := by simp [aE,hi]
  have h1 : aK D i = ∅ := Subset.antisymm (hz ▸ hs) (empty_subset _)
  have h2 : X i = ∅ := Subset.antisymm (hh ▸ (ay.mp hx).sub i) (empty_subset _)
  simp [hz,hh,h1,h2]
lemma m0 (hd : D ⊆ af.boundary G S) :
  response G S D = response G S (af.boundary G S \ D) :=
 sum_bij' (fun X _ => opposite G S X) (fun X _ => opposite G S X)
  (fun _ h => kk h) (fun _ h => kk h)
  (fun _ h => l7 h) (fun _ h => l7 h) (fun _ h => ri h hd)
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
local instance xl : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
lemma i9 (hs : σ ∈ aI T) : T.image σ = T := by
 convert! gj hs using 1
 ext x
 simp
omit [Fintype V] in
lemma pL (h : au p (D.image σ.symm)) : au (transport p σ) D := by
 apply iw
 convert! h using 1
 ext x
 simp
def fY (G : SimpleGraph V) (U : Finset V) (q κ : V × V → V × V) :=
 ∑ D ∈ (af.boundary G U).powerset, if au q (D.image κ) then response G U D else 0
lemma rE (hp : aB (af.boundary G U) p)
  (hs : ∀ D ⊆ af.boundary G U, au q (D.image κ) → au p D) :
  fY G U q κ ≤ factor (au q ((af.boundary G U).image κ)) *
   ak.a9 G U (af.boundary G U) p := by
 rw [v8]
 refine rX hp (P:=fun D => au q (D.image κ)) (fun _ _ => iU _ _ _)
  (fun D hd => ?_) hs (fun D hd h1 h2 => ?_)
 ·have ho := m0 hd
  convert! ho using 2
  ext x
  simp
 ·have h0 : D ∪ (af.boundary G U \ D) = af.boundary G U := by
   ext x
   have hh : x ∈ D → x ∈ af.boundary G U := fun h => hd h
   simp only [mem_union,mem_sdiff]
   tauto
  have hj := h1.union h2
  rw [← image_union,h0] at hj
  exact hj
def reflect (κ : V × V → V × V) (σ : Equiv.Perm (V × V)) (a : V × V) := κ (σ.symm a)
lemma n8 (hp : aB (af.boundary G U) p)
  (hs : ∀ D ⊆ af.boundary G U, au q (D.image κ) → au p D)
  (hσ : σ ∈ aI (af.boundary G U)) :
  fY G U q (reflect κ σ) ≤ factor (au q ((af.boundary G U).image κ)) *
   ak.a9 G U (af.boundary G U) (transport p σ) := by
 have h0 : (af.boundary G U).image (reflect κ σ) = (af.boundary G U).image κ := by
  rw [show reflect κ σ = κ ∘ σ.symm from rfl,← image_image,i9 (dJ hσ)]
 have h1 (D) (hd : D ⊆ af.boundary G U) (hh : au q (D.image (reflect κ σ))) :
   au (transport p σ) D := by
  refine pL (hs _ ?_ ?_)
  ·exact (image_mono σ.symm hd).trans (i9 (dJ hσ)).le
  ·rwa [image_image]
 simpa only [h0] using rE (fp hp hσ) h1
lemma m5 (h : bD G S B W d) (he : ag G) (hc : G.Preconnected)
  (hz : aW G B W ≠ 0) (hq : aB H q) (hk : Injection (af.boundary G (B ∪ W)) H κ) :
  ∑ σ ∈ aI (af.boundary G (B ∪ W)), fY G (B ∪ W) q (reflect κ σ) ≤
   factor (au q ((af.boundary G (B ∪ W)).image κ)) *
   ((aI (af.boundary G (B ∪ W))).card *
     exp (cA G (B ∪ W) + penalty G B W d)) := by
 have ht : Even (af.boundary G (B ∪ W)).card := by
  rw [cw.kw h.toaA]
  exact h.pd he
 obtain ⟨p,hp,hs⟩ := tl ht hk hq
 exact (sum_le_sum (fun _ hσ => n8 hp hs hσ)).trans (by
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (lF h he hc hz hp) (lO _))
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
local instance : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
def bV (G : SimpleGraph V) (U : Finset V) (X : aP V) := fun i => X i ∩ aE G U i
def p7 (G : SimpleGraph V) (U : Finset V) (X : aP V) := bits X ∩ af.boundary G U
def bF (U : Finset V) (X : aP V) := fun i => if i ∈ U then X i else ∅
lemma oK (hx : ax G S X) (U : Finset V) : bV G U X ∈ bn G U := by
 refine ay.mpr ⟨fun _ => inter_subset_right,fun i j => ?_⟩
 exact mem_inter.trans ((and_congr (hx.sym i j) cv).trans mem_inter.symm)
lemma ka (hx : ax G S X) :
  (i,j) ∈ p7 G U X ↔ j ∈ X i ∧ i ∈ U ∧ j ∉ U := by
 simp only [p7,mem_inter,aN,bw]
 exact and_congr_right fun h => ⟨fun a => a.2,fun a => ⟨aC.mp (hx.es i h),a⟩⟩
lemma ec (hx : ax G S X) (U : Finset V) :
  (fun i => bV G U X i ∪ aK (p7 G U X) i) = bF U X := by
 ext i j
 have hh : j ∈ X i → G.Adj i j := fun h => aC.mp (hx.es i h)
 by_cases hi : i ∈ U <;>
  simp [bV,bF,hi,ka hx]
 tauto
lemma iq (hx : ax G (U ∪ R) X) (hs : Disjoint U R) :
  (p7 G U X).image Prod.swap = p7 G R X := by
 ext ⟨i,j⟩
 have he : (i,j) ∈ (p7 G U X).image Prod.swap ↔ (j,i) ∈ p7 G U X := by
  constructor
  ·intro h
   obtain ⟨⟨a,b⟩,ha,hb⟩ := mem_image.mp h
   cases hb
   exact ha
  ·exact fun h => mem_image.mpr ⟨(j,i),h,rfl⟩
 rw [he,ka hx,ka hx,hx.sym j i]
 refine and_congr_right fun h => ?_
 obtain ⟨h1,h2,_⟩ := ai.mp (hx.sub i h)
 rw [mem_union] at h1 h2
 have h3 : i ∈ U → i ∉ R := fun h => disjoint_left.mp hs h
 have h4 : j ∈ U → j ∉ R := fun h => disjoint_left.mp hs h
 tauto
lemma jR (he : ag G) (hx : ax G (U ∪ R) X) (hs : Disjoint U R) :
  weight G X = weight G (bF U X) * weight G (bF R X) := by
 rw [weight,weight,weight,← prod_mul_distrib]
 apply prod_congr rfl
 intro i _
 by_cases hi : i ∈ U
 ·simp [bF,hi,disjoint_left.mp hs hi,db (he i)]
 by_cases hj : i ∈ R
 ·simp [bF,hi,hj,db (he i)]
 have h0 : X i = ∅ := eq_empty_of_forall_notMem fun j hj' =>
  (mem_union.mp (ai.mp (hx.sub i hj')).1).elim hi hj
 simp [bF,hi,hj,h0,db (he i)]
lemma assemble (hx : ax G (U ∪ R) X) :
  X = fun i => bF U X i ∪ bF R X i := by
 ext i j
 have hh : j ∈ X i → i ∈ U ∨ i ∈ R := fun h => mem_union.mp (ai.mp (hx.sub i h)).1
 by_cases hi : i ∈ U <;> by_cases hj : i ∈ R <;> simp [bF,hi,hj]
 tauto
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
local instance : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
def triple (G : SimpleGraph V) (U R : Finset V) (X : aP V) :=
 (p7 G U X,bV G U X,bV G R X)
lemma rP (hs : Disjoint U R) :
  Set.InjOn (triple G U R) (↑(bn G (U ∪ R)) : Set (aP V)) := by
 intro X hx Y hy hh
 have ha := ay.mp hx
 have hb := ay.mp hy
 simp only [triple,Prod.mk.injEq] at hh
 have hu : bF U X = bF U Y := by
  rw [← ec ha,← ec hb,hh.1,hh.2.1]
 have hr : bF R X = bF R Y := by
  rw [← ec ha,← ec hb,← iq ha hs,← iq hb hs,hh.1,hh.2.2]
 exact (assemble ha).trans ((show (fun i => bF U X i ∪ bF R X i) =
  (fun i => bF U Y i ∪ bF R Y i) by rw [hu,hr]).trans (assemble hb).symm)
lemma kc (he : ag G) (hs : Disjoint U R) :
  F G (U ∪ R) ≤ ∑ D ∈ (af.boundary G U).powerset,
   response G U D * response G R (D.image Prod.swap) := by
 let T := ((af.boundary G U).powerset ×ˢ (bn G U ×ˢ bn G R))
 let w (D : Finset (V × V) × aP V × aP V) :=
  weight G (fun i => D.2.1 i ∪ aK D.1 i) *
   weight G (fun i => D.2.2 i ∪ aK (D.1.image Prod.swap) i)
 have ht : (bn G (U ∪ R)).image (triple G U R) ⊆ T := by
  intro x h
  obtain ⟨X,hX,rfl⟩ := mem_image.mp h
  have ha := ay.mp hX
  exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
   mem_product.mpr ⟨oK ha U,oK ha R⟩⟩
 have h1 : F G (U ∪ R) = ∑ D ∈ (bn G (U ∪ R)).image (triple G U R), w D := by
  rw [expansion he,sum_image (rP hs)]
  refine sum_congr rfl fun X hx => ?_
  have ha := ay.mp hx
  simp only [w,triple,iq ha hs,ec ha,← jR he ha hs]
 rw [h1]
 refine (sum_le_sum_of_subset_of_nonneg ht (f:=w)
  (fun _ _ _ => mul_nonneg (dt _ _) (dt _ _))).trans_eq ?_
 simp only [T,sum_product,w,response,sum_mul_sum]
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
local instance : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
structure du (T H : Finset (V × V)) (κ : V × V → V × V) : Prop
  extends Injection T H κ where
 side : ∀ a ∈ T, (κ a).1 = a.2
lemma du.reverse (h : du T H κ) (hs : σ ∈ aI T) :
  du T H (reflect κ σ) := by
 have ht (a) (ha : a ∈ T) : σ.symm a ∈ T := ((aR.mp (dJ hs)).1 a).mpr ha
 exact ⟨⟨fun a ha => h.xY _ (ht _ ha),fun a ha b hb he =>
  σ.symm.injective (h.one (ht _ ha) (ht _ hb) he)⟩,fun a ha =>
   (h.side _ (ht _ ha)).trans ((aR.mp (dJ hs)).2 _)⟩
lemma du.change (h : du T H κ) (hd : D ⊆ T) (i : V) :
  (aK (D.image κ) i).card = (group D i).card := by
 rw [← dx]
 have hf : ((D.image κ).filter fun a => a.1 = i) = (group D i).image κ := by
  ext a
  constructor
  ·intro ha
   obtain ⟨ha,hh⟩ := mem_filter.mp ha
   obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
   exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,(h.side _ (hd hb)).symm.trans hh⟩,rfl⟩
  ·intro ha
   obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
   obtain ⟨hb,he⟩ := mem_filter.mp hb
   exact mem_filter.mpr ⟨mem_image_of_mem κ hb,(h.side _ (hd hb)).trans he⟩
 rw [hf,card_image_of_injOn (h.one.mono (show ↑(group D i) ⊆ (↑T : Set (V × V))
  from fun _ ha => hd (mem_filter.mp ha).1))]
lemma du.bL (h : du T H κ) (i : V) :
  (aK (T.image κ) i).card = (group T i).card := h.change le_rfl i
structure Division (G : SimpleGraph V) (U R : Finset V) : Prop where
 sep : Disjoint U R
 cJ : ∀ i ∈ U, ∀ j ∈ bk G i, j ∈ U ∪ R
lemma Division.swap (h : Division G U R) :
  du (af.boundary G U) (af.boundary G R) Prod.swap := by
 refine ⟨⟨?_,(show Function.Injective (@Prod.swap V V) from fun a b he => by simpa using congrArg Prod.swap he).injOn⟩,fun a _ => rfl⟩
 rintro ⟨i,j⟩ hh
 obtain ⟨he,hi,hj⟩ := bw.mp hh
 exact bw.mpr ⟨he.symm,
  (mem_union.mp (h.cJ i hi j (aC.mpr he))).resolve_left hj,
  disjoint_left.mp h.sep hi⟩
lemma Division.place (h : Division G U R) (he : ag G)
  (hk : du (af.boundary G U) (af.boundary G R) κ) :
  F G (U ∪ R) ≤ ∑ D ∈ (af.boundary G U).powerset,
   response G U D * response G R (D.image κ) := by
 refine (kc he h.sep).trans_eq ?_
 refine sum_congr rfl fun D hd => ?_
 have hh := mem_powerset.mp hd
 rw [pE (h.swap.toInjection.on_subset hh) (hk.toInjection.on_subset hh)
  (fun i => (h.swap.change hh i).trans (hk.change hh i).symm)]
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
local instance denDec : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
def eS (G : SimpleGraph V) (R : Finset V) (m : cY V) : V × V → V × V :=
 if hm : m ∈ aF G then Classical.choose (w9 (S:=R) hm) else id
lemma pN (hm : m ∈ aF G) (R : Finset V) :
  aB (af.boundary G R) (eS G R m) := by
 rw [eS,dif_pos hm]
 exact (Classical.choose_spec (w9 (S:=R) hm)).1
lemma k4 (hm : m ∈ aF G) (hd : D ⊆ af.boundary G R) (w : ℝ) (hw : 0 ≤ w) :
  w * (fibre G R m D).card ≤
   b3 G R m * (if au (eS G R m) D then w else 0) := by
 split
 ·rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (uP hd) hw
 ·rename_i h
  have hh : fibre G R m D = ∅ := by
   rw [eS,dif_pos hm] at h
   apply eq_empty_of_forall_notMem
   intro X hx
   obtain ⟨hx,h1⟩ := f6.mp hx
   apply h
   apply (Classical.choose_spec (w9 (S:=R) hm)).2 D
   refine ⟨hd,X,hx,?_⟩
   convert! h1 using 1
   ext x
   simp
  rw [hh,card_empty,Nat.cast_zero,mul_zero,mul_zero]
lemma Division.xe (h : Division G U R) (he : ag G)
  (hk : du (af.boundary G U) (af.boundary G R) κ) :
  (aF G).card * F G (U ∪ R) ≤
    ∑ m ∈ aF G, b3 G R m * fY G U (eS G R m) κ := by
 refine (mul_le_mul_of_nonneg_left (h.place he hk) (Nat.cast_nonneg _)).trans ?_
 rw [mul_sum]
 simp only [fY,mul_sum]
 conv_rhs => rw [sum_comm]
 apply sum_le_sum
 intro D hD
 have hd := hk.toInjection.on_subset (mem_powerset.mp hD)
 rw [mul_left_comm,pZ he hd,mul_sum]
 exact sum_le_sum fun _ hm => k4 hm hd _ (iU _ _ _)
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
local instance xZ : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
open ak
def bL (T : Finset (V × V)) := fun i => (group T i).card
lemma du.uI (h : du T H κ) : T.image κ ∈ targets Prod.fst H (aG.bL T) :=
 target_mem.mpr ⟨h.toInjection.on_subset le_rfl,fun i => by rw [iK,h.bL]; rfl⟩
lemma realize (hk : K ∈ targets Prod.fst H (aG.bL T)) :
  ∃ κ, du T H κ ∧ T.image κ = K := by
 obtain ⟨hk,h⟩ := target_mem.mp hk
 have he (i) : (group T i).card = (aK K i).card := by
  rw [← iK,h]; rfl
 let e := fun i => Finset.equivOfCardEq (he i)
 have ht (a : V × V) (ha : a ∈ T) : a ∈ group T a.2 := mem_filter.mpr ⟨ha,rfl⟩
 let κ := fun a : V × V => if ha : a ∈ T then (a.2,(e a.2 ⟨a,ht a ha⟩).val) else a
 have hm (a) (ha : a ∈ T) : κ a ∈ K := by
  simp only [κ,dif_pos ha]
  exact aT.mp (e a.2 ⟨a,ht a ha⟩).property
 have hi : Set.InjOn κ (↑T : Set (V × V)) := by
  rintro ⟨a,i⟩ ha ⟨b,j⟩ hb heq
  change (a,i) ∈ T at ha
  change (b,j) ∈ T at hb
  simp only [κ,dif_pos ha,dif_pos hb,Prod.mk.injEq] at heq
  obtain ⟨rfl,h'⟩ := heq
  exact congrArg Subtype.val ((e i).injective (Subtype.ext h'))
 refine ⟨κ,⟨⟨fun a ha => hk (hm a ha),hi⟩,fun a ha => by simp [κ,ha]⟩,?_⟩
 apply Subset.antisymm (image_subset_iff.mpr hm)
 rintro ⟨i,j⟩ hj
 obtain ⟨⟨⟨a,t⟩,ha⟩,heq⟩ := (e i).surjective ⟨j,aT.mpr hj⟩
 obtain ⟨ha,hti⟩ := mem_filter.mp ha
 change t = i at hti
 subst t
 refine mem_image.mpr ⟨(a,i),ha,?_⟩
 simp only [κ,dif_pos ha]
 exact Prod.ext rfl (congrArg Subtype.val heq)
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
local instance assnDec : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
def d2 (G : SimpleGraph V) (B W : Finset V) (d : ℕ) :=
 exp (cA G (B ∪ W) + penalty G B W d)
def positions (G : SimpleGraph V) (U R : Finset V) :=
 targets Prod.fst (af.boundary G R) (bL (af.boundary G U))
lemma Division.pos (h : Division G U R) : 0 < (positions G U R).card :=
 card_pos.mpr ⟨_,h.swap.uI⟩
lemma km (h : bD G S B W d)
  (hr : Division G (B ∪ W) R) (he : ag G) (hc : G.Preconnected)
  (hz : aW G B W ≠ 0) (hk : K ∈ positions G (B ∪ W) R) :
  (aF G).card * F G (B ∪ W ∪ R) ≤
    ∑ m ∈ aF G, b3 G R m * (factor (au (eS G R m) K) * d2 G B W d) := by
 obtain ⟨κ,hκ,rfl⟩ := realize hk
 let P := aI (af.boundary G (B ∪ W))
 have h0 : (0:ℝ) < P.card := by exact_mod_cast oe (af.boundary G (B ∪ W))
 apply le_of_mul_le_mul_left _ h0
 rw [← nsmul_eq_mul,← sum_const,mul_sum]
 refine (sum_le_sum fun _ hσ => hr.xe he (hκ.reverse hσ)).trans ?_
 rw [sum_comm]
 refine sum_le_sum fun m hm => ?_
 have h1 := m5 h he hc hz (pN hm R) hκ.toInjection
 rw [← mul_sum]
 exact (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans (nR G R m))).trans_eq
  (by unfold d2; change _ = (P.card:ℝ) * _; dsimp [P]; ring)
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
def c8 (G : SimpleGraph V) (U R : Finset V) :=
 Closure.c6 Prod.fst (af.boundary G R) (bL (af.boundary G U))
def nx (G : SimpleGraph V) (U R : Finset V) :=
 (1+decay^(c8 G U R).card)/2
lemma iO (h : bD G S B W d) (hr : Division G (B ∪ W) R)
  (he : ag G) (hc : G.Preconnected) (hz : aW G B W ≠ 0) :
  F G (B ∪ W ∪ R) ≤ F G R * (nx G (B ∪ W) R * d2 G B W d) := by
 let T := positions G (B ∪ W) R
 have h0 : (0:ℝ) < T.card := by exact_mod_cast hr.pos
 have h1 : (0:ℝ) < (aF G).card := by exact_mod_cast eu he
 apply le_of_mul_le_mul_left _ h1
 rw [← mul_assoc (↑(aF G).card : ℝ) (F G R),show (aF G).card * F G R = total G R by
  rw [F,mul_div_cancel₀ _ h1.ne']]
 apply le_of_mul_le_mul_left _ h0
 rw [← nsmul_eq_mul,← sum_const,total,sum_mul,mul_sum]
 refine (sum_le_sum fun K hK => km h hr he hc hz hK).trans ?_
 rw [sum_comm]
 refine sum_le_sum fun m hm => ?_
 have ha : 0 ≤ d2 G B W d := (exp_pos _).le
 have h2 : ∑ K ∈ T, factor (au (eS G R m) K) ≤ T.card * nx G (B ∪ W) R :=
  Closure.qv (pN hm R) Prod.fst (bL (af.boundary G (B ∪ W)))
 rw [← mul_sum,← sum_mul]
 exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 ha)
  (zero_le_one.trans (nR G R m))).trans_eq (by ring)
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
local instance decPast : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)
def seen (G : SimpleGraph V) (U : Finset V) := (af.boundary G U).image Prod.snd
def gO (G : SimpleGraph V) (U R : Finset V) := seen G U \ c8 G U R
lemma nZ :
  i ∈ seen G U ↔ 0 < bL (af.boundary G U) i := by
 rw [seen,mem_image,bL,card_pos,group,filter_nonempty_iff]
lemma mm : i ∈ c8 G U R ↔
  i ∈ seen G U ∧ bL (af.boundary G U) i < ak.cT Prod.fst (af.boundary G R) i := by
 simp only [c8,Closure.c6,mem_filter,mem_univ,true_and,nZ]
lemma nt (G : SimpleGraph V) (U R : Finset V) :
  (seen G U).card = (gO G U R).card + (c8 G U R).card := by
 have hs : c8 G U R ⊆ seen G U := fun _ hi => (mm.mp hi).1
 exact (card_sdiff_add_card_eq_card hs).symm
namespace Division
variable (h : Division G U R)
include h
lemma dC (hi : i ∈ seen G U) :
  i ∈ R ∧ ∃ j ∈ U, j ∈ aE G (U ∪ R) i := by
 obtain ⟨⟨j,i⟩,hj,rfl⟩ := mem_image.mp hi
 obtain ⟨he,hj,hn⟩ := bw.mp hj
 have ht := h.cJ j hj _ (aC.mpr he)
 exact ⟨(mem_union.mp ht).resolve_left hn,j,hj,
  ai.mpr ⟨ht,mem_union_left _ hj,he.symm⟩⟩
lemma smaller (hi : i ∈ seen G U) : size G R i < size G (U ∪ R) i := by
 obtain ⟨_,j,hj,hj'⟩ := h.dC hi
 apply card_lt_card
 constructor
 ·intro j hx
  obtain ⟨h1,h2,h3⟩ := ai.mp hx
  exact ai.mpr ⟨mem_union_right _ h1,mem_union_right _ h2,h3⟩
 ·exact fun hf => disjoint_left.mp h.sep hj (ai.mp (hf hj')).2.1
lemma py (hi : i ∈ gO G U R) : Full G (U ∪ R) i := by
 obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
 have hr := (h.dC hi).1
 have hz := le_of_not_gt (fun ht => hn (mm.mpr ⟨hi,ht⟩))
 have he : aK (af.boundary G R) i = aK ((af.boundary G U).image Prod.swap) i := by
  symm
  apply eq_of_subset_of_card_le
  ·intro j hj
   exact aT.mpr (h.swap.toInjection.on_subset le_rfl (aT.mp hj))
  ·rw [h.swap.bL,← iK]
   exact hz
 rw [Full,size,deg]
 apply le_antisymm (card_le_card (eH _ _ _))
 apply card_le_card
 intro j hj
 refine ai.mpr ⟨mem_union_right _ hr,?_,aC.mp hj⟩
 by_cases hR : j ∈ R
 ·exact mem_union_right _ hR
 have hx : j ∈ aK ((af.boundary G U).image Prod.swap) i := by
  rw [← he,dW _ hr]
  exact mem_sdiff.mpr ⟨hj,hR⟩
 obtain ⟨⟨x,y⟩,hh,heq⟩ := mem_image.mp (aT.mp hx)
 cases heq
 exact mem_union_left _ (bw.mp hh).2.1
end Division
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
open aj
variable {r : ℕ → ℝ}
lemma mW (h : Division G U R) (he : ag G) (hp : c4 G r)
  (hd : Even d) (ht : ∀ i ∈ R, size G (U ∪ R) i ≤ d)
  (hi : i ∈ gO G U R) :
  beta d ≤ term r (deg G i) (size G (U ∪ R) i) - term r (deg G i) (size G R i) := by
 have hf := h.py hi
 have hv := h.smaller (mem_sdiff.mp hi).1
 have hh := ht i (h.dC (mem_sdiff.mp hi).1).1
 unfold Full at hf
 rw [hf] at hv hh ⊢
 have hi' : 2 ≤ deg G i := by obtain ⟨k,hk⟩ := he i; omega
 have h1 := il (hp i) (show 1 ≤ deg G i by omega) le_rfl
 rw [fv,if_pos rfl] at h1
 exact (ix hi' hh (he i) hd).trans (h1.trans (sub_le_sub_left
  (f9 (he i) (hp i) (by omega : size G R i ≤ deg G i-1) (by omega)) _))
lemma jm (h : Division G U R) (he : ag G) (hp : c4 G r)
  (hd : Even d) (ht : ∀ i ∈ R, size G (U ∪ R) i ≤ d) :
  cA G U + (gO G U R).card * beta d ≤
   bC G r (U ∪ R) - bC G r R := by
 have h1 (i) (hi : i ∈ U) : ao (deg G i) ≤ term r (deg G i) (size G (U ∪ R) i) := by
  have hf : size G (U ∪ R) i = deg G i := by
   apply congrArg card
   ext j
   simp only [ai,aC,mem_union_left R hi,true_and]
   exact ⟨And.right,fun e => ⟨h.cJ i hi j (aC.mpr e),e⟩⟩
  rw [term,if_pos hf]
  exact hp i
 have h2 : gO G U R ⊆ R := fun i hi => (h.dC (mem_sdiff.mp hi).1).1
 rw [bC,bC,sum_union h.sep,add_sub_assoc,← sum_sub_distrib]
 refine add_le_add (sum_le_sum h1) ?_
 rw [← nsmul_eq_mul,← sum_const]
 refine (sum_le_sum (fun i hi => mW h he hp hd ht hi)).trans ?_
 apply sum_le_sum_of_subset_of_nonneg h2
 intro i _ _
 apply sub_nonneg.mpr
 apply f9 (he i) (hp i) _ (size_le _ _ _)
 apply card_le_card
 intro j hj
 obtain ⟨h1,h2,h3⟩ := ai.mp hj
 exact ai.mpr ⟨mem_union_right _ h1,mem_union_right _ h2,h3⟩
end ab.aG
namespace ab.aG
open Real Finset aw an aD af
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
 {X Y : aP V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
 {m : cY V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}
open aj
variable {r : ℕ → ℝ}
lemma tT (h : aA G S B W d) (he : ag G) :
  Division G (B ∪ W) (S \ (B ∪ W)) := by
 refine ⟨sdiff_disjoint.symm,?_⟩
 intro i hi j hj
 rw [union_sdiff_of_subset h.ef]
 exact (ai.mp (gS (h.j5 he hi) (aC.mp hj))).2.1
lemma k7 (h : bD G S B W d) (he : ag G)
  (hc : G.Preconnected) (hz : aW G B W ≠ 0) (R : Finset V) :
  nx G (B ∪ W) R * d2 G B W d <
   exp (cA G (B ∪ W) + (gO G (B ∪ W) R).card * beta d) := by
 have heq : aD.multiplicity G B W =
   (gO G (B ∪ W) R).card+(c8 G (B ∪ W) R).card := by
  unfold aD.multiplicity
  rw [← gP h.toaA]
  exact nt _ _ _
 rw [nx,d2,exp_add,exp_add,mul_left_comm]
 exact mul_lt_mul_of_pos_left ((aD.Block.params h he hc hz).jq heq) (exp_pos _)
lemma lz (h : bD G S B W d) (he : ag G) (hp : c4 G r)
  (hc : G.Preconnected) (hz : aW G B W ≠ 0) : kY G r S := by
 let U := B ∪ W
 let R := S \ U
 have hd := tT h.toaA he
 have hs : B ∪ W ∪ R = S := union_sdiff_of_subset h.ef
 have htop : ∀ i ∈ R, size G (B ∪ W ∪ R) i ≤ d := fun i hi => by
  rw [hs]
  exact h.top i (mem_sdiff.mp hi).1
 have h1 := iO h hd he hc hz
 have h2 := (k7 h he hc hz R).trans_le
  (exp_le_exp.mpr (jm hd he hp (h.toBlock.even he) htop))
 have h3 := h1.trans_lt (mul_lt_mul_of_pos_left h2 (fq he _))
 rw [hs] at h3
 have hr : R.card < S.card := by
  obtain ⟨i,hi⟩ := h.members
  have hi' : i ∈ U := mem_union_left _ hi
  exact card_lt_card ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh (h.ef hi'))).2 hi'⟩
 have hu : bU G r R < bU G r S := by
  have hh := log_lt_log (fq he S) h3
  rw [log_mul (fq he _).ne' (exp_pos _).ne',log_exp] at hh
  unfold bU
  change log (F G S) < log (F G R) + (bC G r S - bC G r R) at hh
  linarith
 exact ⟨R,hr,hu.le,fun _ => hu⟩
end ab.aG
namespace ab.an
open Real Finset aw
open scoped Classical
open aj ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
namespace aA
variable (h : aA G S B W d)
include h
lemma rG (he : ag G) (hp : c4 G p)
  (hm : 4 ≤ d) (hk : W.card ≤ 4) (hx : dj d ≤ p d) (hy : dj d < p (d-2)) :
  kY G p S := by
 have hs := h.total
 have hc (i : V) (hi : i ∈ W) : deg G i = d-2 := by
  obtain ⟨_,ha,hb⟩ := h.bf he hi
  obtain ⟨k,hk⟩ := he i
  obtain ⟨m,hm⟩ := h.toBlock.even he
  omega
 have ha := h.p5 he hp
 have hb := h.sH he hm hc (by omega)
 have hk : 0 < W.card := lt_of_lt_of_le (by decide : 0<3) h.cV
 have hs : (W.card:ℝ) + B.card = d+1 := by exact_mod_cast h.total
 have hh : W.card * dj d < W.card * p (d-2) :=
  mul_lt_mul_of_pos_left hy (by exact_mod_cast hk)
 rw [sum_congr rfl (fun _ hi => congrArg p (hc _ hi)),sum_const,nsmul_eq_mul] at ha
 rw [← hs] at hb
 have h1 : bU G p (S \ (B ∪ W)) < bU G p S := by
  rw [bU,bU]
  linarith only [ha,hb,hh,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) B.card)]
 have h2 : (S \ (B ∪ W)).card < S.card := by
  rw [card_sdiff_of_subset h.ef,h.order]
  have hv := card_le_card h.ef
  rw [h.order] at hv
  omega
 exact ⟨_,h2,h1.le,fun _ => h1⟩
end aA
end ab.an
namespace Br
open ab ab.an ab.Angle ab.aj
open OMA.S_arxiv_2611_29726 OMA.R_arxiv_2611_29726_R3
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}
lemma gL (G : SimpleGraph V) (v : V) : degree G v = deg G v := by
 rw [degree, deg, bk, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
 rfl
lemma r0 (h : ∀ v, Even (degree G v)) : ag G := fun v => gL G v ▸ h v
lemma ue (G : SimpleGraph V) : orientationCount G = epsilon G := by
 have hc (F : V → Bool) : Nat.card {w // F w = true} = #{w | F w = true} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
 have key (D : V → V → Bool) (h1 : ∀ v w, D v w = true ↔ G.Adj v w ∧ D w v = false) (v : V) :
   deg G v = #{w | D v w = true} + #{w | D w v = true} := by
  rw [deg, bk, ← card_union_of_disjoint]
  ·congr 1
   ext w
   simp only [mem_filter, mem_univ, true_and, mem_union]
   constructor
   ·intro h
    by_cases hw : D w v = true
    ·exact .inr hw
    ·exact .inl ((h1 v w).mpr ⟨h, by simpa using hw⟩)
   ·rintro (h | h)
    ·exact ((h1 v w).mp h).1
    ·exact ((h1 w v).mp h).1.symm
  ·rw [disjoint_left]
   intro w hw hw'
   simp only [mem_filter, mem_univ, true_and] at hw hw'
   simp [((h1 v w).mp hw).2] at hw'
 refine Nat.card_congr ⟨fun D => ⟨fun v => {w | D.1 v w = true}, ⟨?_, ?_⟩, ?_⟩,
  fun p => ⟨fun v w => decide (w ∈ p.1 v), ?_, ?_⟩, ?_, ?_⟩
 ·intro v w
  have h1 := D.2.1 v w
  have h2 := D.2.1 w v
  simp only [mem_filter, mem_univ, true_and]
  constructor
  ·intro h
   by_cases hw : D.1 w v = true
   ·exact .inr hw
   ·exact .inl (h1.mpr ⟨h, by simpa using hw⟩)
  ·rintro (h | h)
   ·exact (h1.mp h).1
   ·exact (h2.mp h).1.symm
 ·intro v w h
  simp only [mem_filter, mem_univ, true_and] at h ⊢
  simp [((D.2.1 v w).mp h).2]
 ·intro v
  have h1 := key D.1 D.2.1 v
  have h2 := D.2.2 v
  rw [hc, hc (fun w => D.1 w v)] at h2
  rw [h1, two_mul]
  exact congrArg _ h2
 ·intro v w
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨fun h => ⟨(p.2.1.cover v w).mpr (.inl h), p.2.1.disjoint v w h⟩,
   fun h => ((p.2.1.cover v w).mp h.1).resolve_right h.2⟩
 ·intro v
  have h1 : ∀ v w, decide (w ∈ p.1 v) = true ↔ G.Adj v w ∧ decide (v ∈ p.1 w) = false := by
   intro v w
   simp only [decide_eq_true_eq, decide_eq_false_iff_not]
   exact ⟨fun h => ⟨(p.2.1.cover v w).mpr (.inl h), p.2.1.disjoint v w h⟩,
    fun h => ((p.2.1.cover v w).mp h.1).resolve_right h.2⟩
  have h2 := key (fun v w => decide (w ∈ p.1 v)) h1 v
  have h3 := p.2.2 v
  have h4 : #{w | decide (w ∈ p.1 v) = true} = #(p.1 v) := by congr 1; ext; simp
  beta_reduce at h2
  rw [h4] at h2
  rw [hc, hc (fun w => decide (v ∈ p.1 w)), h4]
  omega
 ·intro D; ext v w; simp
 ·intro p; ext v w; simp
lemma wY (n : ℕ) : orientationCount (⊤ : SimpleGraph (Fin n)) = ar n := ue _
lemma wD (d : ℕ) :
  log (orientationCount (⊤ : SimpleGraph (Fin (d+1)))/2^(d/2*(d+1)))/(d+1) = dS d := by
 rw [wY, dS]
lemma f2 {S : Finset V} {i : V} (hi : i ∈ S) : #{j ∈ S | G.Adj i j} = size G S i := by
 rw [size, aE, if_pos hi]
 congr 1
 ext j
 simp [and_comm]
lemma sX {d : ℕ} (hd : 12 < d) :
  (let m : ℝ := d+1
  (log m+log (π/2)/2-1/2)/m+1/(8*m^2)-log (π/2)/2-log m/2 ≤ dS d) ↔ iM d := by
 rw [iM, rx, if_neg (not_le.mpr hd)]
lemma F_br (G : SimpleGraph V) (S : Finset V) :
  F G S = Nat.card {q : {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x} ×
   SimpleGraph V // q.2 ≤ G ∧ ∀ i x, (q.2.Adj i (q.1.1 i x) ↔ q.2.Adj i x) ∧
   (q.2.Adj i x → i ∈ S)} /
   Nat.card {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x} := by
 have hm (m : V → V → V) : m ∈ aF G ↔ ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x := by
  rw [c9]
  exact forall_congr' fun i => ⟨fun h => ⟨h.inv, fun x => (h.move x).trans aC⟩,
   fun h => ⟨h.1, fun x => (h.2 x).trans aC.symm⟩⟩
 rw [F]
 congr 1
 ·rw [total]
  simp only [b3]
  rw [← Nat.cast_sum, ← card_sigma]
  norm_cast
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨fun q => ⟨⟨⟨q.1.1, (hm _).mp (mem_sigma.mp q.2).1⟩,
    ⟨fun i j => j ∈ q.1.2 i, ?_, ?_⟩⟩, ?_, ?_⟩,
   fun q => ⟨⟨q.1.1.1, fun i => {j | q.1.2.Adj i j}⟩, ?_⟩, ?_, ?_⟩
  ·constructor
   intro i j h
   exact ((bJ.mp (mem_sigma.mp q.2).2).1.sym i j).mp h
  ·constructor
   intro i h
   have := ai.mp ((bJ.mp (mem_sigma.mp q.2).2).1.sub i h)
   exact this.2.2.ne rfl
  ·intro i j h
   exact (ai.mp ((bJ.mp (mem_sigma.mp q.2).2).1.sub i h)).2.2
  ·intro i x
   exact ⟨(bJ.mp (mem_sigma.mp q.2).2).2 i x, fun h =>
    (ai.mp ((bJ.mp (mem_sigma.mp q.2).2).1.sub i h)).1⟩
  ·rw [mem_sigma, bJ]
   refine ⟨(hm _).mpr q.1.1.2, ⟨fun i j h => ?_, fun i j => ?_⟩, fun i x => ?_⟩
   ·have h : q.1.2.Adj i j := by simpa using h
    exact ai.mpr ⟨(q.2.2 i j).2 h, (q.2.2 j i).2 h.symm, q.2.1 h⟩
   ·simpa using ⟨fun h => h.symm, fun h => h.symm⟩
   ·simpa using (q.2.2 i x).1
  ·intro q; ext <;> simp
  ·intro q; ext <;> simp
 ·norm_cast
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight hm)
lemma vm (G : SimpleGraph V) (T : Finset V) :
  ∑ i ∈ T, (if #{j ∈ T | G.Adj i j} = degree G i then
   log (orientationCount (⊤ : SimpleGraph (Fin (degree G i+1)))/2^(degree G i/2*(degree G i+1)))/
    (degree G i+1) - log ((∫ t in (0:ℝ)..π, sin t^degree G i)/π) else
   (∑ j ∈ range #{j ∈ T | G.Adj i j}, -log (1-(j+1)*j/((degree G i-1)^2*(degree G i-j))))/
     (2*(#{j ∈ T | G.Adj i j}+1))) -
  log (Nat.card {q : {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x} ×
   SimpleGraph V // q.2 ≤ G ∧ ∀ i x, (q.2.Adj i (q.1.1 i x) ↔ q.2.Adj i x) ∧
   (q.2.Adj i x → i ∈ T)} /
   Nat.card {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x}) =
  bU G dj T := by
 rw [bU, bC, F_br]
 congr 1
 refine sum_congr rfl fun i hi => ?_
 rw [f2 hi, gL, term]
 split_ifs with h
 ·rw [dj, wD]; rfl
 ·have h0 : 1 ≤ deg G i := by
   by_contra h0
   have : size G T i ≤ deg G i := by
    rw [← f2 hi]; exact card_le_card fun j => by simp
   omega
  rw [Open.iY, Open.tot, mul_comm (2:ℝ), ← div_div, div_right_comm, sum_div]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Open.row, Open.G, Open.arg, Open.Z]
  push_cast [Nat.cast_sub h0]
  congr 3
  rw [mul_div_assoc', div_div]
  congr 1 <;> ring
lemma tM (he : ag G) (hp : c4 G dj) (hc : G.Preconnected)
  {S B W : Finset V} {d : ℕ} (hB : B.Nonempty) (hW : 3 ≤ #W)
  (hb : ∀ i ∈ B, i ∈ S ∧ #{j ∈ S | G.Adj i j} = d ∧ degree G i = d ∧
    (∀ j ∈ B, i ≠ j → G.Adj i j) ∧ ∀ j, j ∈ W ↔ j ∈ S ∧ G.Adj i j ∧ j ∉ B)
  (hw : ∀ j ∈ W, #{k ∈ S | G.Adj j k} = degree G j ∧ degree G j < d)
  (h : #W ≤ 4 ∧ 4 ≤ d ∧ dj d < dj (d-2) ∨ 20 ≤ d ∧ (∀ i ∈ S, #{j ∈ S | G.Adj i j} ≤ d) ∧
    3*#W ≤ d ∧ 3*∑ i ∈ W, (d-degree G i) ≤ 2*d ∧
    (∀ i ∈ W, #{j | G.Adj i j ∧ j ∉ B ∪ W} ≤ d-degree G i) ∧
    ∃ i ∈ W, ∃ j ∉ B ∪ W, G.Adj i j) : kY G dj S := by
 have hr : ∀ i ∈ B, ab.an.row G S B i = W := by
  intro i hi
  ext j
  rw [(hb i hi).2.2.2.2 j, aM, ai]
  have := (hb i hi).1
  tauto
 have hs : ∀ j ∈ W, j ∈ S := by
  obtain ⟨i, hi⟩ := hB
  exact fun j hj => (((hb i hi).2.2.2.2 j).mp hj).1
 have ht : aA G S B W d :=
  { members := hB
    td := fun i hi => ⟨(hb i hi).1, f2 (hb i hi).1 ▸ (hb i hi).2.1⟩
    full := fun i hi => by
     rw [Full, ← f2 (hb i hi).1, ← gL, (hb i hi).2.1, (hb i hi).2.2.1]
    kN := fun i hi => (hb i hi).2.2.2.1
    dC := fun i hi j hj => by
     rw [hr i hi] at hj
     exact ⟨by rw [Full, ← f2 (hs j hj), ← gL]; exact (hw j hj).1,
          gL G j ▸ (hw j hj).2⟩
    aK := hr
    cV := hW }
 rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, i, hi, j, hj, hij⟩
 ·exact ht.rG he hp h2 h1 le_rfl h3
 ·have hx (i : V) : fP G B W i = ({j | G.Adj i j ∧ j ∉ B ∪ W} : Finset V) := by
   ext; simp [fP]
  refine aG.lz (B := B) (W := W) (d := d)
   { toaA := ht
     eM := h1
     top := fun i hi => f2 hi ▸ h2 i hi
     narrow := h3
     few := by simpa only [dB, ← gL] using h4
     outer := fun i hi => by rw [hx, ← gL]; exact h5 i hi } he hp hc ?_
  rw [aW]
  refine (sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi, card_pos.mpr ⟨j, ?_⟩⟩).ne'
  rw [hx]
  simpa using ⟨hij, by simpa using hj⟩
lemma uk (he : ag G) (h : ∀ d : ℕ, Even d → 12 < d → iM d) :
  c4 G dj := fun i => p6 (he i) (by
 by_cases h1 : 12 < deg G i
 ·exact h _ (he i) h1
 ·exact qY (not_lt.mp h1))
lemma t2 : H2 := by
 intro V _ G S B W d D s L P M l hc he h0 ⟨h1, h2, h3, h4, h5⟩
 have hL : ∀ d, L d = dS d := wD
 have hP : ∀ d, P d = dj d := fun d => by rw [dj, ← hL]; rfl
 have hl : ∀ T, l T = bU G dj T := vm G
 simp only [hl]
 rw [hP, hP] at h5
 exact tM (r0 he) (uk (r0 he) fun d he hd =>
  (sX hd).mp (hL d ▸ h0 d he hd)) hc h1 h2 h3 h4 h5
end Br
end
theorem OMA.solution : OMA.R_arxiv_2611_29726_R3.H2 := Br.t2
