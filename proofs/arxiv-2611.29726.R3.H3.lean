import OMAReductions.R_arxiv_2611_29726_R3
import Mathlib

/-
Step H3 of 4 of the reduction arxiv-2611.29726.R3. About the reduction and its four steps together:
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
def cS (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)
def deg (G : SimpleGraph V) (v : V) : ℕ := (cS G v).card
@[simp] lemma aV {G : SimpleGraph V} {v w : V} : w ∈ cS G v ↔ G.Adj v w := by
 simp [cS]
lemma kd (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
  deg G v = G.degree v := by
 have h : cS G v = G.neighborFinset v := by ext; simp
 rw [deg, h, G.card_neighborFinset_eq_degree]
structure aY (G : SimpleGraph V) (p : V → Finset V) : Prop where
 cover : ∀ v w, G.Adj v w ↔ w ∈ p v ∨ v ∈ p w
 disjoint : ∀ v w, w ∈ p v → v ∉ p w
def Balanced (G : SimpleGraph V) (p : V → Finset V) : Prop :=
 ∀ v, 2 * (p v).card = deg G v
abbrev EO (G : SimpleGraph V) := {p : V → Finset V // aY G p ∧ Balanced G p}
def epsilon (G : SimpleGraph V) : ℕ := Nat.card (EO G)
lemma cq (G : SimpleGraph V) [Fintype (EO G)] : epsilon G = Fintype.card (EO G) :=
 Nat.card_eq_fintype_card
def K (n : ℕ) : SimpleGraph (Fin n) := ⊤
def ai (n : ℕ) : ℕ := epsilon (K n)
def factor (d : ℕ) : ℝ := (ai (d+1) : ℝ) ^ (((d:ℝ) + 1)⁻¹)
def target (G : SimpleGraph V) : ℝ := ∏ v, factor (deg G v)
def af (G : SimpleGraph V) : Prop := ∀ v, Even (deg G v)
def ar (G : SimpleGraph V) : Prop :=
 ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j
def gB (G : SimpleGraph V) : Prop :=
 (epsilon G : ℝ) ≤ target G ∧ ((epsilon G : ℝ) = target G ↔ ar G)
lemma oN (d : ℕ) : factor d ^ (d+1) = (ai (d+1) : ℝ) := by
 unfold factor
 rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
 push_cast
 rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]
variable {G : SimpleGraph V} {p : V → Finset V} {i j : V}
omit [Fintype V] in
lemma aY.adj (h : aY G p) (hx : j ∈ p i) : G.Adj i j :=
 (h.cover i j).2 (Or.inl hx)
omit [Fintype V] in
lemma aY.reverse (h : aY G p) (e : G.Adj i j) :
  j ∈ p i ↔ i ∉ p j :=
 ⟨h.disjoint i j, fun h0 => ((h.cover i j).1 e).resolve_right h0⟩
lemma aY.sub (h : aY G p) (i : V) : p i ⊆ cS G i :=
 fun _ hj => aV.mpr (h.adj hj)
lemma eD (v : V) : deg (⊤ : SimpleGraph V) v = Fintype.card V - 1 := by
 have h : cS (⊤ : SimpleGraph V) v = univ.erase v := by
  ext w
  simp [SimpleGraph.top_adj, ne_comm]
 simp [deg, h]
@[simp] lemma mJ {n : ℕ} (v : Fin n) : deg (K n) v = n-1 := by
 simp [K, eD]
lemma rP (G : SimpleGraph V) (v : V) : deg G v < Fintype.card V := by
 rw [kd]
 exact G.degree_lt_card_verts v
lemma jA (i : V) (hd : deg G i + 1 = Fintype.card V) (j : V) (h : i ≠ j) :
  G.Adj i j := by
 have he : cS G i = univ.erase i := by
  apply eq_of_subset_of_card_le
  ·intro x hx
   exact mem_erase.mpr ⟨(aV.mp hx).ne',mem_univ _⟩
  ·rw [card_erase_of_mem (mem_univ i),card_univ, ← hd]
   exact le_rfl
 exact aV.mp (he.symm ▸ mem_erase.mpr ⟨h.symm,mem_univ _⟩)
end ab
end
namespace ab.av
open Real Finset
open scoped Classical
variable {V : Type} {S T : Finset V} {p : V → V} {i j : V}
structure bf (S : Finset V) (p : V → V) : Prop where
 inv : Function.Involutive p
 move : ∀ x, p x ≠ x ↔ x ∈ S
def cj (p : V → V) (T : Finset V) : Prop := ∀ x, p x ∈ T ↔ x ∈ T
lemma bf.ip (h : bf S p) (hi : i ∉ S) : p i = i := by
 by_contra e
 exact hi ((h.move i).mp e)
lemma bf.lk (h : bf S p) : cj p S := by
 intro i
 rw [← h.move,← h.move,h.inv,ne_comm]
lemma bf.bZ (h : bf S p) (hi : i ∈ S) : p i ∈ S := (h.lk _).2 hi
lemma bf.other (h : bf S p) (hi : i ∈ S) : p i ∈ S.erase i :=
 mem_erase.mpr ⟨(h.move _).mpr hi,h.bZ hi⟩
lemma cj.diff {A B : Finset V} (ha : cj p A) (hb : cj p B) :
  cj p (A \ B) := by
 intro i
 simp only [mem_sdiff,ha i,hb i]
def oA (A : Finset V) (p : V → V) (i : V) := if i ∈ A then p i else i
def join (A : Finset V) (p q : V → V) (i : V) := if i ∈ A then p i else q i
lemma bf.restrict (h : bf S p) (ht : T ⊆ S) (hs : cj p T) :
  bf T (oA T p) := by
 constructor
 ·intro i
  by_cases hi : i ∈ T
  ·simp only [oA,if_pos hi,if_pos ((hs _).mpr hi),h.inv i]
  ·simp [oA,hi]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [oA,hi,(h.move i).mpr (ht hi)]
  ·simp [oA,hi]
lemma ql {q : V → V} (ht : T ⊆ S) (hp : bf T p) (hq : bf (S \ T) q) :
  bf S (join T p q) ∧ cj (join T p q) T := by
 have hn {i : V} (hi : i ∉ T) : q i ∉ T := by
  by_cases hs : i ∈ S
  ·exact (mem_sdiff.mp (hq.bZ (mem_sdiff.mpr ⟨hs,hi⟩))).2
  ·rwa [hq.ip (fun h => hs (mem_sdiff.mp h).1)]
 refine ⟨⟨?_,?_⟩,?_⟩
 ·intro i
  by_cases hi : i ∈ T
  ·simp only [join,if_pos hi,if_pos (hp.bZ hi),hp.inv i]
  ·simp only [join,if_neg hi,if_neg (hn hi),hq.inv i]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [join,hi,ht hi,(hp.move i).mpr hi]
  ·simp [join,hi,hq.move]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [join,hi,hp.bZ hi]
  ·simp [join,hi,hn hi]
variable [Fintype V]
def all (S : Finset V) := univ.filter (bf S)
def keep (S A : Finset V) := (all S).filter fun p => cj p A
@[simp] lemma cB : p ∈ all S ↔ bf S p := by simp [all]
@[simp] lemma d9 : p ∈ keep S T ↔ bf S p ∧ cj p T := by simp [keep]
lemma na (ht : T ⊆ S) (f : (V → V) → ℝ) :
  ∑ p ∈ keep S T, f p =
   ∑ x ∈ all T ×ˢ all (S \ T), f (join T x.1 x.2) := by
 symm
 apply sum_bij' (fun x _ => join T x.1 x.2) (fun p _ => (oA T p,oA (S \ T) p))
 ·intro x h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  exact d9.mpr (ql ht (cB.mp hp) (cB.mp hq))
 ·intro p h
  obtain ⟨hp,hk⟩ := d9.mp h
  exact mem_product.mpr ⟨cB.mpr (hp.restrict ht hk),
   cB.mpr (hp.restrict sdiff_subset (hp.lk.diff hk))⟩
 ·rintro ⟨p,q⟩ h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  have h1 : bf T p := cB.mp hp
  have h2 : bf (S \ T) q := cB.mp hq
  apply Prod.ext
  ·ext i
   by_cases hi : i ∈ T
   ·simp [oA,join,hi]
   ·simp [oA,hi,h1.ip hi]
  ·ext i
   by_cases hi : i ∈ S \ T
   ·simp only [oA,join,if_pos hi,if_neg (mem_sdiff.mp hi).2]
   ·simp [oA,hi,h2.ip hi]
 ·intro p h
  have hp := (d9.mp h).1
  ext i
  by_cases hi : i ∈ S
  ·by_cases hk : i ∈ T <;> simp [oA,join,hi,hk]
  ·simp [oA,join,hi,hp.ip hi]
 ·intro _ _; rfl
lemma g6 (ht : T ⊆ S) :
  (keep S T).card = (all T).card * (all (S \ T)).card := by
 have h := na ht (fun _ => 1)
 simp only [sum_const,nsmul_eq_mul,mul_one,card_product] at h
 exact_mod_cast h
end ab.av
namespace ab.av
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S A : Finset V} {i j : V} {p : V → V}
omit [Fintype V] in
lemma bf.pair (h : bf S p) (hi : i ∈ S) (_hij : i ≠ j) :
  cj p {i,j} ↔ p i = j := by
 constructor
 ·intro hs
  have hh : p i ∈ ({i,j} : Finset V) := (hs i).mpr (by simp)
  exact mem_singleton.mp ((mem_insert.mp hh).resolve_left ((h.move i).mpr hi))
 ·intro he x
  have hj : p j = i := by rw [← he,h.inv]
  have h1 : p x = i ↔ x = j := by rw [← hj,h.inv.injective.eq_iff]
  have h2 : p x = j ↔ x = i := by rw [← he,h.inv.injective.eq_iff]
  simp only [mem_insert,mem_singleton,h1,h2,or_comm]
lemma sB (hi : i ≠ j) : (all ({i,j} : Finset V)).card = 1 := by
 rw [card_eq_one]
 refine ⟨Equiv.swap i j,?_⟩
 ext p
 rw [cB,mem_singleton]
 constructor
 ·intro h
  have he := (h.pair (by simp) hi).mp h.lk
  have he' : p j = i := by rw [← he,h.inv]
  ext x
  by_cases h1 : x = i
  ·subst x; simp [he]
  by_cases h2 : x = j
  ·subst x; simp [he']
  rw [h.ip (by simp [h1,h2]),Equiv.swap_apply_of_ne_of_ne h1 h2]
 ·rintro rfl
  refine ⟨fun x => Equiv.swap_apply_self i j x,fun x => ?_⟩
  by_cases h1 : x = i
  ·subst x; simp [hi.symm]
  by_cases h2 : x = j
  ·subst x; simp [hi]
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2,h1,h2]
lemma la (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
  ((all S).filter fun p => p i = j).card = (all (S \ {i,j})).card := by
 have he : (all S).filter (fun p => p i = j) = keep S {i,j} := by
  ext p
  rw [mem_filter,cB,d9]
  exact and_congr_right fun h => (h.pair hi hne).symm
 have hs : ({i,j} : Finset V) ⊆ S := by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl <;> assumption
 rw [he,g6 hs,sB hne,one_mul]
end ab.av
namespace ab.av
open Real Finset
open scoped Classical
def count : ℕ → ℕ
 | 0 => 1
 | 1 => 0
 | n+2 => (n+1)*count n
@[simp] lemma count_zero : count 0 = 1 := rfl
@[simp] lemma count_one : count 1 = 0 := rfl
lemma c5 (n : ℕ) : count (n+2) = (n+1)*count n := rfl
lemma o2 (n : ℕ) : 0 < count (n+n) := by
 induction n with
 | zero => decide
 | succ n ih =>
  rw [show n+1+(n+1)=n+n+2 by omega,c5]
  exact Nat.mul_pos (by omega) ih
lemma qK (n : ℕ) : count (n+n+1) = 0 := by
 induction n with
 | zero => decide
 | succ n ih =>
  rw [show n+1+(n+1)+1=n+n+1+2 by omega,c5,ih,mul_zero]
lemma count_pos {d : ℕ} : 0 < count d ↔ Even d := by
 constructor
 ·intro h
  by_cases he : d = d/2+d/2
  ·exact ⟨d/2,he⟩
  rw [show d=d/2+d/2+1 by omega,qK] at h
  omega
 ·rintro ⟨k,rfl⟩
  exact o2 k
variable {V : Type} [Fintype V] {S T : Finset V}
lemma card_zero : (all (∅ : Finset V)).card = 1 := by
 rw [card_eq_one]
 refine ⟨id,?_⟩
 ext p
 rw [cB,mem_singleton]
 constructor
 ·intro h
  funext i
  exact h.ip (by simp)
 ·rintro rfl
  exact ⟨fun _ => rfl,fun _ => by simp⟩
lemma dj (S : Finset V) : (all S).card = count S.card := by
 induction S using Finset.strongInductionOn with
 | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  ·rw [card_zero,card_empty,count_zero]
  have hi' : 0 < S.card := card_pos.mpr ⟨i,hi⟩
  have hh := sum_fiberwise_of_maps_to (s:=all S) (t:=S.erase i) (g:=fun p => p i)
   (fun p hp => (cB.mp hp).other hi) (fun _ => (1:ℕ))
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
    rw [la hi hj hne.symm,ih _ hlt,card_sdiff_of_subset hs,card_pair hne.symm]
   _ = count S.card := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hi]
    generalize S.card = n at hi' ⊢
    rcases n with _|(_|m)
    ·omega
    ·simp
    ·rfl
lemma po (hs : T ⊆ S) :
  (keep S T).card = count T.card*count (S.card-T.card) := by
 rw [g6 hs,dj,dj,card_sdiff_of_subset hs]
lemma fv {p : V → V} (hp : bf S p) (hs : T ⊆ S) (he : cj p T) :
  Even T.card := by
 have hh : 0 < (all T).card := card_pos.mpr ⟨_,cB.mpr (hp.restrict hs he)⟩
 rwa [dj,count_pos] at hh
end ab.av
noncomputable section
open Real Set
namespace ab
namespace aJ
lemma aD {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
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
lemma jB {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
  HasDerivAt odds (2 / (1-x^2)) x := by
 have ha : 0 < 1+x := by linarith
 have hb : 0 < 1-x := by linarith
 have hp : 1-x^2 = (1+x)*(1-x) := by ring
 have id := hasDerivAt_id' x
 have hd := ((id.const_add 1).log ha.ne').sub ((id.const_sub 1).log hb.ne')
 unfold odds
 convert! hd using 1
 rw [hp]; field_simp; ring
lemma pT {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : 2*t ≤ odds t := by
 have h := aD (f:=fun u => odds u - 2*u) ht (by
  intro x hx
  have h1 := hx.2.trans_lt hu
  have hz : 0 < 1-x^2 := by nlinarith [hx.1]
  refine ⟨_,(jB hx.1 h1).sub ((hasDerivAt_id' x).const_mul 2),?_⟩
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
 exact pT hy lt
def nD (x : ℝ) := 2*x*(15-4*x^2)/(3*(5-3*x^2))
lemma iC {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
  HasDerivAt (fun t => odds t - nD t)
   (8*x^6/((1-x^2)*(5-3*x^2)^2)) x := by
 have hq : 0 < 1-x^2 := by nlinarith
 have hd : 0 < 5-3*x^2 := by linarith
 have z := hasDerivAt_id' x
 have zz := z.pow 2
 have num := (z.const_mul 2).mul ((zz.const_mul 4).const_sub 15)
 have den := ((zz.const_mul 3).const_sub 5).const_mul 3
 have h := (jB hx hu).sub (num.div den (by dsimp; positivity))
 unfold nD
 convert! h using 1
 norm_num [Pi.pow_apply, Pi.mul_apply]
 rw [div_eq_iff (mul_pos hq (pow_pos hd 2)).ne']
 rw [sub_mul]
 field_simp [hd.ne',hq.ne']
 rw [eq_div_iff (by linarith : 5-x^2*3 ≠ 0)]
 ring
lemma bracket {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/10) :
  nD t ≤ odds t ∧ odds t ≤ nD t + t^7/20 := by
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
 have hl := aD (f:=fun u => odds u-nD u) ht (by
  intro x hx
  exact ⟨_,iC hx.1 (by linarith [hx.2]),(h x hx).1⟩)
 have hr := aD (f:=fun u => u^7/20-(odds u-nD u)) ht (by
  intro x hx
  refine ⟨_,(((hasDerivAt_id' x).pow 7).div_const 20).sub
   (iC hx.1 (by linarith [hx.2])),?_⟩
  norm_num
  linarith [(h x hx).2])
 have h0 : odds 0 = 0 := by simp [odds]
 have p0 : nD 0 = 0 := by simp [nD]
 rw [h0,p0] at hl hr
 constructor <;> linarith
end aJ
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
lemma rd (a : ℚ) : (point a).Has a := ⟨le_rfl,le_rfl⟩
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
lemma Has.uQ (hr : r.Has x) (h : s.lo ≤ r.lo ∧ r.hi ≤ s.hi) :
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
lemma kE {u : ℚ} (hu : 1 ≤ u ∧ u ≤ 11/9) : (short u).Has (log (u:ℝ)) := by
 have ha : 1 ≤ (u:ℝ) := by exact_mod_cast hu.1
 have hb : (u:ℝ) ≤ 11/9 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hu.2
 let t := ((u:ℝ)-1)/(u+1)
 have hd : (0:ℝ) < u+1 := by linarith
 have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
 have he : t ≤ 1/10 := (div_le_iff₀ hd).mpr (by linarith)
 have eq : aJ.odds t = log (u : ℝ) := by
  rw [aJ.odds,← log_div (by linarith) (by linarith)]
  congr 1
  rw [div_eq_iff (by linarith)]
  dsimp [t]
  field_simp
  ring
 rw [← eq]
 simp only [Has,short]
 push_cast
 exact aJ.bracket ht he
def alpha : Box := ⟨6931471803/10000000000,6931471808/10000000000⟩
def beta : Box := short (9/8)
lemma pZ : alpha.Has (log 2) := by
 norm_num [alpha,Has]
 constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
lemma sF : beta.Has (log ((9:ℝ)/8)) := by
 simpa [beta] using kE (u:=9/8) (by norm_num)
def qd (x : ℚ) (b : ℤ) (k : ℕ) := x / (2^b*(9/8)^k)
def rV (x : ℚ) (b : ℤ) (k : ℕ) : Box :=
 ((alpha.scale b).add (beta.scale k)).add (short (qd x b k))
def mm (x : ℚ) (b : ℤ) (k : ℕ) : Prop :=
 1 ≤ qd x b k ∧ qd x b k ≤ 11/9
instance (x : ℚ) (b : ℤ) (k : ℕ) : Decidable (mm x b k) :=
 inferInstanceAs (Decidable (_ ∧ _))
lemma oD (x : ℚ) (b : ℤ) (k : ℕ) (h : mm x b k) :
  (rV x b k).Has (log (x:ℝ)) := by
 have ht := ((pZ.times b).plus (sF.times k)).plus (kE h)
 have hm : (1:ℝ) ≤ (qd x b k:ℝ) := by exact_mod_cast h.1
 have h2 : (0:ℝ) < 2^b := by positivity
 have h9 : (0:ℝ) < (9/8)^k := by positivity
 have hw : (x:ℝ) = 2^b*(9/8)^k*(qd x b k:ℝ) := by
  simp only [qd, Rat.cast_div, Rat.cast_mul, Rat.cast_zpow, Rat.cast_pow, Rat.cast_ofNat]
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
def lE (x : ℚ) : Box := ⟨-(|x|⁻¹),|x|⟩
lemma o5 (x : ℚ) : (lE x).Has (log (x:ℝ)) := by
 by_cases hz : x = 0
 ·subst x; simp [Has,lE]
 have hp : 0 < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
 have a := log_le_sub_one_of_pos hp
 have b := log_le_sub_one_of_pos (inv_pos.mpr hp)
 rw [Real.log_inv, Real.log_abs] at b
 rw [Real.log_abs] at a
 simp only [Has,lE,Rat.cast_neg, Rat.cast_inv, Rat.cast_abs]
 constructor <;> linarith
def automatic (x : ℚ) : Box :=
 let b := binary x
 let k := steps (x/2^b)
 if mm x b k then rV x b k else lE x
lemma cx (x : ℚ) : (automatic x).Has (log (x:ℝ)) := by
 unfold automatic
 dsimp only
 split
 ·exact oD _ _ _ (by assumption)
 ·exact o5 x
def jT : Box := ⟨22579135/100000000,22579136/100000000⟩
lemma jf : jT.Has (log (π/2)/2) := by
 let l : ℚ := 314159265/200000000
 let u : ℚ := 314159266/200000000
 have a := (cx l).times (1/2)
 have b := (cx u).times (1/2)
 have ha : 0 < (l:ℝ) := by norm_num [l]
 have hl : (l:ℝ) ≤ π/2 := by norm_num [l]; linarith [pi_gt_d20]
 have hu : π/2 ≤ (u:ℝ) := by norm_num [u]; linarith [pi_lt_d20]
 have ll : jT.lo ≤ (scale (1/2) (automatic l)).lo := by decide +kernel
 have uu : (scale (1/2) (automatic u)).hi ≤ jT.hi := by decide +kernel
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
def aQ (x : ℚ) : Bound := ⟨x, Box.point x, Box.rd x⟩
def dv (x : ℚ) : Bound := ⟨log (x:ℝ), Box.automatic x, Box.cx x⟩
def C : Bound := ⟨log (π/2)/2, Box.jT, Box.jf⟩
def plus (x y : Bound) : Bound := ⟨x.val+y.val, x.box.add y.box, x.sound.plus y.sound⟩
def minus (x y : Bound) : Bound := ⟨x.val-y.val, x.box.sub y.box, x.sound.minus y.sound⟩
def times (a : ℚ) (x : Bound) : Bound := ⟨(a:ℝ)*x.val, x.box.scale a, x.sound.times a⟩
lemma lt {x y : Bound} (h : x.box.hi < y.box.lo) : x.val < y.val := x.sound.lt y.sound h
lemma jv {x y : ℚ} (h : (Box.automatic x).hi < y) : log (x:ℝ) < (y:ℝ) :=
 (Box.cx x).upper h
lemma oT {x y : ℚ} (h : y < (Box.automatic x).lo) : (y:ℝ) < log (x:ℝ) :=
 (Box.cx x).lower h
end Bound
end
end ab
namespace ab.ag
def h (d : ℕ) : ℚ := (Nat.choose d (d/2) : ℚ) / (2^d)
def z (d : ℕ) : ℚ := ((d:ℚ)-2)/(2*(d-1:ℚ))
def g (d j : ℕ) : ℚ := (j:ℚ)*(j-1)/(((d:ℚ)-1)^2*(d+1-j:ℚ))
def prod (d : ℕ) : ℚ := ((List.range d).map fun j => 1 - g d j).prod
def I (d : ℕ) : ℚ :=
 ((List.range (d/2+1)).map fun j => h (2*j) * h (d-2*j) * z d ^ j).sum / h d
def sT (d N : ℕ) : ℚ := (N:ℚ) / (2^(d/2*(d+1)))
noncomputable section
open _root_.ab.Bound
def L (d N : ℕ) : Bound :=
 let m := (d:ℚ)+1
 if d ≤ 12 then Bound.times (1/m) (dv (sT d N)) else
  Bound.minus (Bound.minus (Bound.plus (Bound.times (1/m) (Bound.minus (Bound.plus (dv m) C) (aQ (1/2)))) (aQ (1/(8*m^2)))) C) (Bound.times (1/2) (dv m))
def P (d N : ℕ) := Bound.minus (L d N) (dv (h d))
def T (d : ℕ) := Bound.times (-1/2) (dv (prod d))
def b (d N : ℕ) := Bound.minus (P d N) (Bound.times (1/(d:ℚ)) (T d))
def a (d N : ℕ) := Bound.minus (Bound.times (-1) (L d N)) (Bound.times (d:ℚ) (b d N))
def A (d N : ℕ) := Bound.times (d:ℚ) (a d N)
def B (d N : ℕ) := Bound.times (d:ℚ) (b d N)
def G (d : ℕ) := Bound.times (1/2) (dv (2*((d:ℚ)-1)/d))
def r (d : ℕ) := Bound.times (1/((d:ℚ)-1)) (Bound.minus (G d) (Bound.times (1/(d:ℚ)) (T d)))
def X (d : ℕ) := dv d
def mE (d : ℕ) := Bound.times (1/2) (X d)
def rI (d : ℕ) := Bound.minus (Bound.plus (mE d) C) (Bound.times (1/(2*(d:ℚ))) (Bound.minus (Bound.times (3:ℚ) (X d)) (aQ 2)))
def rH (d : ℕ) := Bound.plus (mE d) C
end
end ab.ag
namespace ab.Binomial
open Finset Real ag
def c (j : ℕ) : ℝ := (h (2*j) : ℝ)
lemma sn (j : ℕ) : c j = (j.centralBinom : ℝ) / 4^j := by
 simp only [c,h,Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
  ← Nat.centralBinom_eq_two_mul_choose, pow_mul, Rat.cast_div,Rat.cast_natCast,
  Rat.cast_pow,Rat.cast_ofNat]
 norm_num
@[simp] lemma sJ : c 0 = 1 := by norm_num [sn,Nat.centralBinom]
lemma cU (j : ℕ) : 0 < c j := by
 rw [sn]
 exact div_pos (by exact_mod_cast Nat.centralBinom_pos j) (by positivity)
lemma dP (j : ℕ) :
  2 * (j+1 : ℝ) * c (j+1) = (2*(j:ℝ)+1)*c j := by
 have h : ((j:ℝ)+1) * ((j+1).centralBinom : ℝ) = 2*(2*(j:ℝ)+1)*j.centralBinom :=
  by exact_mod_cast Nat.succ_mul_centralBinom_succ j
 rw [sn,sn,pow_succ]
 field_simp
 linarith
def S (m : ℕ) (z : ℝ) := ∑ j ∈ range (m+1), c j * z^j
def J (m : ℕ) (z : ℝ) := ∑ j ∈ range (m+1), (j:ℝ) * c j * z^j
lemma u7 (m : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < S m z := by
 apply sum_pos'
 ·intro i _
  exact mul_nonneg (cU _).le (pow_nonneg hz _)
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
   linear_combination he + z^m * dP m
lemma normalized (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
  √(1-z) * S m z ≤ 1 := by
 let f (x : ℝ) := (x-1) * (S m x)^2
 have hf : f 0 ≤ f z := by
  apply aJ.aD hz
  intro x hx
  obtain ⟨u,hd,_,he⟩ := poly m x
  have hh := ((hasDerivAt_id' x).sub_const 1).mul (hd.pow 2)
  refine ⟨_,hh,?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one,Pi.pow_apply]
  have hs := u7 m hx.1
  have hh0 := cU m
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
lemma moment (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
  √(1-z) * J m z ≤ z/(2*(1-z)) := by
 obtain ⟨u,_,hj,he⟩ := poly m z
 have h0 : 0 < 1-z := by linarith
 have hc := cU m
 have hh : 2*(1-z)*u ≤ S m z := by
  rw [he]
  exact sub_le_self _ (by positivity)
 rw [hj,le_div_iff₀ (by positivity)]
 calc
  _ = z * (√(1-z)*(2*(1-z)*u)) := by ring
  _ ≤ z * 1 := by
   apply mul_le_mul_of_nonneg_left _ hz
   exact (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)).trans (normalized m hz hu)
  _ = z := by ring
end ab.Binomial
namespace ab.Angle
open Real Finset MeasureTheory
open Binomial
def mean (f : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..π, f t) / π
def H (d : ℕ) : ℝ := mean fun t => sin t ^ d
def cT (p j : ℕ) : ℝ := mean fun t => sin t ^ p * cos t ^ (2*j)
lemma c0 (a : ℝ) : mean (fun _ => a) = a := by
 simp [mean,intervalIntegral.integral_const,smul_eq_mul,pi_ne_zero]
lemma ba (a : ℝ) (f : ℝ → ℝ) :
  mean (fun t => a*f t) = a*mean f := by
 rw [mean,mean,intervalIntegral.integral_const_mul,mul_div_assoc]
lemma jM {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
  mean (fun t => f t - g t) = mean f - mean g := by
 rw [mean,mean,mean,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
  (hg.intervalIntegrable _ _),sub_div]
lemma ea {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
  mean (fun t => f t + g t) = mean f + mean g := by
 rw [mean,mean,mean,intervalIntegral.integral_add (hf.intervalIntegrable _ _)
  (hg.intervalIntegrable _ _),add_div]
lemma fi {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
  (hf : ∀ i, Continuous (f i)) :
  mean (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, mean (f i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [c0]
 | @insert i s hi ih =>
  simp only [sum_insert hi]
  rw [ea (hf i) (continuous_finsetSum _ (fun j _ => hf j)),ih]
lemma bu {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
  (h : ∀ x ∈ Set.Ioo 0 π, f x ≤ g x) : mean f ≤ mean g :=
 div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le
  (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h) pi_pos.le
@[simp] lemma uz : H 0 = 1 := by simp [H,c0]
lemma cA (d : ℕ) : 0 < H d :=
 div_pos (integral_sin_pow_pos _) pi_pos
lemma fj (d : ℕ) : H (d+2) = ((d:ℝ)+1)/(d+2:ℝ)*H d := by
 rw [H,mean,H,mean,integral_sin_pow]
 simp only [sin_zero,sin_pi,zero_pow (Nat.succ_ne_zero d),zero_mul,sub_zero,
  zero_div,zero_add,mul_div_assoc]
lemma jK (m : ℕ) : H (2*m) = c m := by
 induction m with
 | zero => simp
 | succ m ih =>
  rw [Nat.mul_succ,fj,ih]
  push_cast
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  linarith only [dP m]
lemma tQ : H 1 = 2/π := by
 norm_num [H,mean,integral_sin]
lemma rQ : H 2 = 1/2 := by
 rw [show 2 = 0+2 by rfl,fj,uz]
 norm_num
@[simp] lemma uA (p : ℕ) : cT p 0 = H p := by simp [cT,H]
lemma f7 (p j : ℕ) :
  ((p:ℝ)+1)*cT p (j+1) = (2*(j:ℝ)+1)*cT (p+2) j := by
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
 rw [jM h1 h2] at he
 unfold a b at he
 rw [ba,ba] at he
 exact sub_eq_zero.mp he
end ab.Angle
namespace ab.av
open Real Finset
open scoped Classical
def mu (d k : ℕ) : ℝ := count k * (count (d-k):ℝ) / count d
lemma lf {d : ℕ} (he : Even d) : mu d 0 = 1 := by
 have hp : 0 < (count d:ℝ) := by exact_mod_cast count_pos.mpr he
 simp [mu,hp.ne']
lemma tG (p j : ℕ) :
  ((p:ℝ)+1)*mu (p+2*(j+1)) (2*(j+1)) =
    (2*(j:ℝ)+1)*mu (p+2+2*j) (2*j) := by
 unfold mu
 rw [Nat.add_sub_cancel,Nat.add_sub_cancel,c5 p,Nat.mul_succ,c5 (2*j),
  show p+(2*j+2) = p+2+2*j by omega]
 push_cast
 ring
lemma pw {d j : ℕ} (he : Even d) (hj : 2*j ≤ d) :
  Angle.H d * mu d (2*j) = Angle.cT (d-2*j) j := by
 induction j generalizing d with
 | zero => simp [lf he]
 | succ j ih =>
  let a := d-2*(j+1)
  have ha : d = a+2*(j+1) := by dsimp [a]; omega
  have hb : d = a+2+2*j := by omega
  have h := ih he (by omega)
  rw [show d-2*j = a+2 by omega] at h
  have hh := tG a j
  rw [← ha,← hb] at hh
  apply mul_left_cancel₀ (by positivity : (a:ℝ)+1 ≠ 0)
  change _ = ((a:ℝ)+1)*Angle.cT a (j+1)
  rw [Angle.f7]
  linear_combination Angle.H d * hh + (2*(j:ℝ)+1)*h
lemma mS {d k : ℕ} (he : Even d) (hk : Even k) (h : k ≤ d) :
  Angle.H d * mu d k = Angle.mean (fun x => sin x^(d-k)*|cos x|^k) := by
 obtain ⟨j,hj⟩ := hk
 have heq : k = 2*j := by omega
 rw [heq] at h ⊢
 rw [pw he h]
 unfold Angle.cT
 congr 1
 ext x
 rw [pow_mul (cos x),pow_mul |cos x|,sq_abs]
variable {V : Type} [Fintype V] {A S : Finset V}
lemma tC (he : Even S.card) (ha : A ⊆ S) :
  ((keep S A).card:ℝ) = (all S).card * mu S.card A.card := by
 have hp : 0 < (count S.card:ℝ) := by exact_mod_cast count_pos.mpr he
 rw [po ha,dj,mu,mul_div_cancel₀ _ hp.ne',Nat.cast_mul]
end ab.av
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
abbrev eH (V : Type) := V → Finset V
abbrev dW (V : Type) := V → V → V
def ak (G : SimpleGraph V) (S : Finset V) (i : V) :=
 if i ∈ S then cS G i ∩ S else ∅
def size (G : SimpleGraph V) (S : Finset V) (i : V) := (ak G S i).card
def ax (G : SimpleGraph V) := Fintype.piFinset fun i => av.all (cS G i)
def accepts (X : eH V) (m : dW V) := ∀ i, av.cj (m i) (X i)
structure aB (G : SimpleGraph V) (S : Finset V) (X : eH V) : Prop where
 sub : ∀ i, X i ⊆ ak G S i
 sym : ∀ i j, j ∈ X i ↔ i ∈ X j
def dk (G : SimpleGraph V) (S : Finset V) := univ.filter (aB G S)
def fl (G : SimpleGraph V) (S : Finset V) (m : dW V) :=
 (dk G S).filter fun X => accepts X m
def b6 (G : SimpleGraph V) (S : Finset V) (m : dW V) := ((fl G S m).card:ℝ)
def total (G : SimpleGraph V) (S : Finset V) := ∑ m ∈ ax G, b6 G S m
def F (G : SimpleGraph V) (S : Finset V) := total G S / (ax G).card
def used (G : SimpleGraph V) (X : eH V) := Fintype.piFinset fun i => av.keep (cS G i) (X i)
variable {m : dW V} {X : eH V} {i j : V}
@[simp] lemma au : j ∈ ak G S i ↔ i ∈ S ∧ j ∈ S ∧ G.Adj i j := by
 by_cases hi : i ∈ S <;> simp [ak,hi,and_comm]
@[simp] lemma k6 (G : SimpleGraph V) (i : V) : ak G univ i = cS G i := by
 ext; simp
lemma en (G : SimpleGraph V) (S : Finset V) (i : V) : ak G S i ⊆ cS G i :=
 fun _ h => aV.mpr (au.mp h).2.2
lemma bx : j ∈ ak G S i ↔ i ∈ ak G S j := by
 rw [au,au]
 exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩,fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩⟩
lemma cy (G : SimpleGraph V) (S : Finset V) (i : V) : i ∉ ak G S i :=
 fun h => (au.mp h).2.2.ne rfl
lemma size_le (G : SimpleGraph V) (S : Finset V) (i : V) : size G S i ≤ deg G i :=
 card_le_card (en G S i)
@[simp] lemma dg : m ∈ ax G ↔ ∀ i, bf (cS G i) (m i) := by
 simp [ax,Fintype.mem_piFinset]
@[simp] lemma bh : X ∈ dk G S ↔ aB G S X := by simp [dk]
@[simp] lemma bG : X ∈ fl G S m ↔ aB G S X ∧ accepts X m := by
 simp [fl]
@[simp] lemma e4 : m ∈ used G X ↔ m ∈ ax G ∧ accepts X m := by
 simp [used,Fintype.mem_piFinset,accepts,forall_and]
lemma aB.gw (h : aB G S X) (i : V) : X i ⊆ cS G i :=
 (h.sub i).trans (en G S i)
lemma s9 (G : SimpleGraph V) (S : Finset V) (m : dW V) : 1 ≤ b6 G S m := by
 have h : (fun _ : V => (∅ : Finset V)) ∈ fl G S m := by
  rw [bG]
  exact ⟨⟨fun _ => empty_subset _,fun _ _ => by simp⟩,fun _ _ => by simp⟩
 unfold b6
 exact_mod_cast (show 1 ≤ (fl G S m).card from card_pos.mpr ⟨_,h⟩)
lemma e5 (h : af G) : 0 < (ax G).card := by
 rw [ax,Fintype.card_piFinset]
 exact prod_pos (fun i _ => by rw [dj]; exact count_pos.mpr (h i))
lemma qJ (h : af G) (S : Finset V) : 0 < total G S :=
 sum_pos (fun _ _ => zero_lt_one.trans_le (s9 _ _ _)) (card_pos.mp (e5 h))
lemma nb (h : af G) (S : Finset V) : 0 < F G S :=
 div_pos (qJ h _) (by exact_mod_cast e5 h)
end ab.aj
namespace ab.av
open Real Finset
open scoped Classical
variable {V : Type} {S A : Finset V} {p : V → V} {x : V}
structure du (S A : Finset V) (p : V → V) : Prop extends bf S p where
 flip : ∀ x ∈ S, (p x ∈ A ↔ x ∉ A)
lemma du.s6 (h : du S A p) (ha : A ⊆ S) (hx : x ∈ A) : p x ∈ S \ A :=
 mem_sdiff.mpr ⟨h.bZ (ha hx),fun he => (h.flip x (ha hx)).mp he hx⟩
lemma du.r7 (h : du S A p) (hx : x ∈ S \ A) : p x ∈ A :=
 (h.flip x (mem_sdiff.mp hx).1).mpr (mem_sdiff.mp hx).2
def du.toEquiv (h : du S A p) (ha : A ⊆ S) : (↥A ≃ ↥(S \ A)) where
 toFun x := ⟨p x,h.s6 ha x.property⟩
 invFun y := ⟨p y,h.r7 y.property⟩
 left_inv _ := Subtype.ext (h.inv _)
 right_inv _ := Subtype.ext (h.inv _)
lemma du.balance (h : du S A p) (ha : A ⊆ S) : 2*A.card = S.card := by
 have he := Fintype.card_congr (h.toEquiv ha)
 rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset ha] at he
 have := card_le_card ha
 omega
def bL (e : ↥A ≃ ↥(S \ A)) (x : V) : V :=
 if h : x ∈ A then e ⟨x,h⟩ else if h : x ∈ S \ A then e.symm ⟨x,h⟩ else x
lemma ec (e : ↥A ≃ ↥(S \ A)) (hx : x ∈ A) :
  bL (S:=S) (A:=A) e x = (e ⟨x,hx⟩).val := by
 rw [bL,dif_pos hx]
lemma eS (e : ↥A ≃ ↥(S \ A)) (hx : x ∈ S \ A) :
  bL (S:=S) (A:=A) e x = (e.symm ⟨x,hx⟩).val := by
 rw [bL,dif_neg (mem_sdiff.mp hx).2,dif_pos hx]
lemma n0 (ha : A ⊆ S) (e : ↥A ≃ ↥(S \ A)) :
  du S A (bL e) := by
 have ho (x : V) (hx : x ∉ S) : bL e x = x := by
  rw [bL,dif_neg (fun h => hx (ha h)),dif_neg (fun h => hx (mem_sdiff.mp h).1)]
 have hf (x : V) (hx : x ∈ S) : bL e x ∈ A ↔ x ∉ A := by
  by_cases h : x ∈ A
  ·rw [ec e h]
   exact iff_of_false (mem_sdiff.mp (e ⟨x,h⟩).property).2 (not_not.mpr h)
  ·have hh := mem_sdiff.mpr ⟨hx,h⟩
   rw [eS e hh]
   exact iff_of_true (e.symm ⟨x,hh⟩).property h
 refine ⟨⟨?_,?_⟩,hf⟩
 ·intro x
  by_cases hx : x ∈ S
  ·by_cases h : x ∈ A
   ·rw [ec e h,eS e (e ⟨x,h⟩).property]
    simp
   ·have hh := mem_sdiff.mpr ⟨hx,h⟩
    rw [eS e hh,ec e (e.symm ⟨x,hh⟩).property]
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
end ab.av
namespace ab.av
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S A : Finset V} {p : V → V}
def cross (S A : Finset V) := univ.filter (du S A)
@[simp] lemma fD : p ∈ cross S A ↔ du S A p := by simp [cross]
def oj (ha : A ⊆ S) : ↥(cross S A) ≃ (↥A ≃ ↥(S \ A)) where
 toFun p := (fD.mp p.property).toEquiv ha
 invFun e := ⟨bL e,fD.mpr (n0 ha e)⟩
 left_inv p := by
  have h := fD.mp p.property
  apply Subtype.ext
  funext i
  change bL (h.toEquiv ha) i = p.val i
  by_cases hi : i ∈ A
  ·rw [ec _ hi]; rfl
  by_cases hs : i ∈ S
  ·rw [eS _ (mem_sdiff.mpr ⟨hs,hi⟩)]; rfl
  rw [bL,dif_neg hi,dif_neg (fun h => hs (mem_sdiff.mp h).1),h.ip hs]
 right_inv e := by
  ext x
  exact ec e x.property
lemma pg (ha : A ⊆ S) (hb : 2*A.card = S.card) :
  (cross S A).card = (S.card/2).factorial := by
 have h : Fintype.card ↥A = Fintype.card ↥(S \ A) := by
  rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset ha]
  omega
 obtain ⟨e⟩ := Fintype.card_eq.mp h
 have hh := Fintype.card_congr (oj ha)
 rw [Fintype.card_equiv e,Fintype.card_coe,Fintype.card_coe,show A.card=S.card/2 by omega] at hh
 exact hh
end ab.av
namespace ab.av
open Real Finset
open scoped Classical
variable {V : Type} {p q : V → V} {S : Finset V}
def orbit (f : V → V) (x : V) : Set V :=
 {y | ∃ i : ℕ, (f^[i]) x = y ∨ (f^[i]) y = x}
lemma pu (f : V → V) (x : V) : x ∈ orbit f x := ⟨0,Or.inl rfl⟩
lemma oL {f : V → V} (hf : Function.Injective f) (x : V) :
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
lemma kT (hp : bf S p) (hq : bf S q) (n : ℕ) {x : V} (hx : x ∈ S) :
  ((p ∘ q)^[n]) x ≠ q x := by
 induction n using Nat.strong_induction_on generalizing x with
 | h n ih =>
  rcases n with _|(_|m)
  ·exact ((hq.move x).mpr hx).symm
  ·exact (hp.move _).mpr (hq.bZ hx)
  ·intro h
   rw [Function.iterate_succ_apply',Function.comp_apply,
    Function.iterate_succ_apply] at h
   have h1 := congrArg p h
   rw [hp.inv] at h1
   have h2 := congrArg q h1
   rw [hq.inv] at h2
   exact ih m (by omega) (hp.bZ (hq.bZ hx)) h2
lemma sC (hp : bf S p) (hq : bf S q) {x : V} (hx : x ∈ S) :
  orbit (p ∘ q) x ≠ orbit (p ∘ q) (q x) := by
 intro he
 have hu := pu (p ∘ q) (q x)
 rw [← he] at hu
 obtain ⟨n,h|h⟩ := hu
 ·exact kT hp hq n hx h
 ·exact kT hp hq n (hq.bZ hx) (h.trans (hq.inv x).symm)
def select (s : Set (Set V)) : Set V :=
 if h : ∃ c, c ∈ s then Classical.choose h else ∅
def eB (a b : Set V) : Prop := select {a,b} = a
lemma jz {a b : Set V} (h : a ≠ b) : eB b a ↔ ¬eB a b := by
 unfold eB
 have hm : select {a,b} ∈ ({a,b} : Set (Set V)) := by
  have hh : ∃ c : Set V, c ∈ ({a,b} : Set (Set V)) := ⟨a,by simp⟩
  rw [select,dif_pos hh]
  exact Classical.choose_spec hh
 rw [Set.pair_comm b a]
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
 rcases hm with he|he
 ·simp [he,h]
 ·simp [he,h.symm]
lemma pc (hp : bf S p) (hq : bf S q) :
  ∃ c : V → Prop, ∀ x ∈ S, (c (p x) ↔ ¬c x) ∧ (c (q x) ↔ ¬c x) := by
 let f := p ∘ q
 have hi : Function.Injective f := hp.inv.injective.comp hq.inv.injective
 refine ⟨fun x => eB (orbit f x) (orbit f (q x)),?_⟩
 intro x hx
 have hh := jz (sC hp hq hx)
 have he (y : V) : orbit f (p y) = orbit f (q y) := by
  have h := oL hi (q y)
  rwa [show f (q y) = p y by simp only [f,Function.comp_apply,hq.inv y]] at h
 dsimp only
 rw [← he (p x),hp.inv,hq.inv,he x]
 exact ⟨hh,hh⟩
end ab.av
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : dW V} {X : eH V}
def flags (G : SimpleGraph V) : Finset (V × V) := univ.filter fun x => G.Adj x.1 x.2
def reverse (G : SimpleGraph V) (x : V × V) := if G.Adj x.1 x.2 then x.swap else x
def fG (m : dW V) (x : V × V) := (x.1, m x.1 x.2)
def nX (G : SimpleGraph V) (X : eH V) (m : dW V) := ∀ i, du (cS G i) (X i) (m i)
def directed (G : SimpleGraph V) := univ.filter (aY G)
def compatible (G : SimpleGraph V) (m : dW V) := (directed G).filter fun X => nX G X m
@[simp] lemma lS : X ∈ directed G ↔ aY G X := by simp [directed]
@[simp] lemma cd : X ∈ compatible G m ↔ aY G X ∧ nX G X m := by
 simp [compatible]
@[simp] lemma g4 {i j : V} : (i,j) ∈ flags G ↔ G.Adj i j := by simp [flags]
lemma jo (G : SimpleGraph V) : bf (flags G) (reverse G) := by
 constructor
 ·rintro ⟨i,j⟩
  by_cases h : G.Adj i j
  ·simp [reverse,h,h.symm]
  ·simp [reverse,h]
 ·rintro ⟨i,j⟩
  by_cases h : G.Adj i j
  ·simp [reverse,h,h.ne']
  ·simp [reverse,h]
lemma n3 (hm : m ∈ ax G) : bf (flags G) (fG m) := by
 have h := dg.mp hm
 constructor
 ·rintro ⟨i,j⟩
  exact Prod.ext rfl ((h i).inv j)
 ·rintro ⟨i,j⟩
  simp [fG,(h i).move]
lemma g7 (hm : m ∈ ax G) : (compatible G m).Nonempty := by
 obtain ⟨c,hc⟩ := pc (n3 hm) (jo G)
 let X := fun i => (cS G i).filter (fun j => c (i,j))
 have hx (i j : V) : j ∈ X i ↔ G.Adj i j ∧ c (i,j) := by simp [X]
 have hr (i j : V) (e : G.Adj i j) : c (j,i) ↔ ¬c (i,j) := by
  simpa only [reverse,if_pos e,Prod.swap_prod_mk] using (hc _ (g4.mpr e)).2
 refine ⟨X,cd.mpr ⟨⟨?_,?_⟩,?_⟩⟩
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
  have h := dg.mp hm i
  refine ⟨h,fun j hj => ?_⟩
  have h1 := (hc (i,j) (g4.mpr (aV.mp hj))).1
  rw [hx,hx,and_iff_right (aV.mp (h.bZ hj)),and_iff_right (aV.mp hj)]
  exact h1
lemma nX.balanced (h : nX G X m) (hp : aY G X) : Balanced G X :=
 fun i => (h i).balance (hp.sub i)
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : dW V} {X Y : eH V}
def aT (X Y : eH V) := fun i => symmDiff (Y i) (X i)
omit [Fintype V] in
lemma dC (X Y : eH V) : aT X (aT X Y) = Y := by
 funext i
 exact symmDiff_symmDiff_cancel_right _ _
lemma ji (hx : ∀ i, X i ⊆ cS G i) (hy : ∀ i, Y i ⊆ cS G i) (i : V) :
  aT X Y i ⊆ cS G i := by
 intro j h
 rw [aT,mem_symmDiff] at h
 exact h.elim (fun h => hy i h.1) (fun h => hx i h.1)
lemma sI (hx : X ∈ compatible G m) (hy : Y ∈ compatible G m) :
  aT X Y ∈ fl G univ m := by
 obtain ⟨hx,hp⟩ := cd.mp hx
 obtain ⟨hy,hq⟩ := cd.mp hy
 have hs := ji hx.sub hy.sub
 refine bG.mpr ⟨⟨?_,?_⟩,?_⟩
 ·simpa only [k6] using hs
 ·intro i j
  by_cases h : G.Adj i j
  ·rw [aT,aT,mem_symmDiff,mem_symmDiff,hy.reverse h,hx.reverse h]
   tauto
  ·have h1 : j ∉ aT X Y i := fun h' => h (aV.mp (hs i h'))
   have h2 : i ∉ aT X Y j := fun h' => h (aV.mp (hs j h')).symm
   exact iff_of_false h1 h2
 ·intro i j
  by_cases hj : j ∈ cS G i
  ·rw [aT,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,(hq i).flip j hj]
   tauto
  ·rw [(hp i).ip hj]
lemma ke (hx : X ∈ compatible G m) (hy : Y ∈ fl G univ m) :
  aT X Y ∈ compatible G m := by
 obtain ⟨hx,hp⟩ := cd.mp hx
 obtain ⟨hy,hq⟩ := bG.mp hy
 have hs := ji hx.sub hy.gw
 have h (i j : V) (he : G.Adj i j) :
   j ∈ aT X Y i ↔ i ∉ aT X Y j := by
  rw [aT,aT,mem_symmDiff,mem_symmDiff,hx.reverse he,hy.sym i j]
  tauto
 refine cd.mpr ⟨⟨?_,?_⟩,?_⟩
 ·intro i j
  refine ⟨fun he => ?_,fun h' => h'.elim (fun a => aV.mp (hs i a))
   (fun a => (aV.mp (hs j a)).symm)⟩
  exact or_iff_not_imp_left.mpr (fun hn => (h j i he.symm).mpr hn)
 ·intro i j hj
  exact (h i j (aV.mp (hs i hj))).mp hj
 ·intro i
  refine ⟨(hp i).tobf,fun j hj => ?_⟩
  rw [aT,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,hq i j]
  tauto
lemma kB (hm : m ∈ ax G) :
  (fl G univ m).card = (compatible G m).card := by
 obtain ⟨X,hx⟩ := g7 hm
 exact card_bij' (fun Y _ => aT X Y) (fun Y _ => aT X Y)
  (fun _ hy => ke hx hy) (fun _ hy => sI hx hy)
  (fun _ _ => dC _ _) (fun _ _ => dC _ _)
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {X Y : eH V} {m : dW V} {T U : Finset (V × V)} {i j : V}
def bits (X : eH V) := univ.filter (fun x : V × V => x.2 ∈ X x.1)
def aX (T : Finset (V × V)) := fun i => univ.filter (fun j => (i,j) ∈ T)
@[simp] lemma cb : (i,j) ∈ bits X ↔ j ∈ X i := by simp [bits]
@[simp] lemma bo : j ∈ aX T i ↔ (i,j) ∈ T := by simp [aX]
@[simp] lemma qZ (T : Finset (V × V)) : bits (aX T) = T := by
 ext ⟨i,j⟩; simp
@[simp] lemma kF (X : eH V) : aX (bits X) = X := by
 ext i j; simp
lemma qN (T : Finset (V × V)) (i : V) :
  (T.filter (fun x => x.1 = i)).card = (aX T i).card := by
 refine card_bij' (fun x _ => x.2) (fun j _ => (i,j)) ?_ ?_ ?_ ?_
 ·rintro ⟨a,b⟩ h
  obtain ⟨h,e⟩ := mem_filter.mp h
  change a = i at e
  subst a
  exact bo.mpr h
 ·intro j h
  exact mem_filter.mpr ⟨bo.mp h,rfl⟩
 ·rintro ⟨a,b⟩ h
  exact Prod.ext (mem_filter.mp h).2.symm rfl
 ·intro _ _; rfl
lemma cL {T : Finset (V × V)} (hi : Set.InjOn Prod.fst (↑T : Set (V × V))) (i : V) :
  (aX T i).card ≤ 1 := by
 apply card_le_one.mpr
 intro a ha b hb
 exact congrArg Prod.snd (hi (bo.mp ha) (bo.mp hb) rfl)
lemma gO (h : ∀ i, X i ⊆ cS G i) : bits X ⊆ flags G := by
 rintro ⟨i,j⟩ h1
 exact g4.mpr (aV.mp (h _ (cb.mp h1)))
lemma dR : accepts X m ↔ cj (fG m) (bits X) := by
 constructor
 ·rintro h ⟨i,j⟩
  exact cb.trans ((h i j).trans cb.symm)
 ·intro h i j
  exact cb.symm.trans ((h (i,j)).trans cb)
lemma aB.even (h : aB G S X) : Even (bits X).card := by
 apply fv (jo G) (gO h.gw)
 rintro ⟨i,j⟩
 by_cases he : G.Adj i j
 ·simpa only [reverse,if_pos he,Prod.swap_prod_mk,cb] using (h.sym j i)
 ·simp [reverse,he]
lemma aB.diff (hx : aB G S X) (hy : aB G S Y) :
  aB G S (fun i => X i \ Y i) := by
 refine ⟨fun i => sdiff_subset.trans (hx.sub i),?_⟩
 intro i j
 simp only [mem_sdiff,hx.sym i j,hy.sym i j]
lemma aB.aT (hx : aB G S X) (hy : aB G S Y) :
  aB G S (aj.aT X Y) := by
 constructor
 ·intro i j hj
  rw [aj.aT,mem_symmDiff] at hj
  exact hj.elim (fun h => hy.sub i h.1) (fun h => hx.sub i h.1)
 ·intro i j
  simp only [aj.aT,mem_symmDiff,hx.sym i j,hy.sym i j]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {X : eH V}
def weight (G : SimpleGraph V) (X : eH V) := ∏ i, mu (deg G i) (X i).card
lemma kL (he : af G) (h : ∀ i, X i ⊆ cS G i) :
  ((used G X).card:ℝ) = (ax G).card * weight G X := by
 rw [used,ax,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,
  weight,← prod_mul_distrib]
 exact prod_congr rfl fun i _ => tC (he i) (h i)
lemma ig (G : SimpleGraph V) (X : eH V) :
  (ax G).filter (accepts X) = used G X := by
 ext; simp only [e4,mem_filter]
lemma d3 (G : SimpleGraph V) (S : Finset V) (f : dW V → ℝ) :
  ∑ m ∈ ax G, b6 G S m*f m =
   ∑ X ∈ dk G S, ∑ m ∈ used G X, f m := by
 have hh (m : dW V) : b6 G S m*f m =
   ∑ X ∈ dk G S, if accepts X m then f m else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
 simp_rw [hh]
 rw [sum_comm]
 exact sum_congr rfl fun X _ => by rw [← sum_filter,ig]
lemma weights (he : af G) (S : Finset V) :
  total G S = (ax G).card * ∑ X ∈ dk G S, weight G X := by
 have hh := d3 G S (fun _ => 1)
 simp only [mul_one,sum_const,nsmul_eq_mul] at hh
 rw [total,hh,mul_sum]
 exact sum_congr rfl fun X h => kL he (bh.mp h).gw
lemma expansion (he : af G) (S : Finset V) :
  F G S = ∑ X ∈ dk G S, weight G X := by
 have hp : 0 < ((ax G).card : ℝ) := by exact_mod_cast e5 he
 rw [F,weights he S,mul_div_cancel_left₀ _ hp.ne']
lemma tE (he : af G) : F G ∅ = 1 := by
 let X := fun _ : V => (∅ : Finset V)
 have hx : dk G ∅ = {X} := by
  ext Y
  rw [bh,mem_singleton]
  constructor
  ·intro h
   funext i
   exact subset_empty.mp (by simpa [ak] using h.sub i)
  ·rintro rfl
   exact ⟨fun _ => empty_subset _,fun _ _ => by simp [X]⟩
 rw [expansion he,hx,sum_singleton,weight]
 exact prod_eq_one fun i _ => lf (he i)
end ab.aj
namespace ab.Binomial
open Real Finset
def w (n : ℕ) : ℕ → ℝ
 | 0 => 1
 | j+1 => w n j * ((n:ℝ)-2*j)/(2*((j:ℝ)+1))
def T (n m : ℕ) (x : ℝ) := ∑ j ∈ range (m+1), w n j*x^j
lemma uc (n j : ℕ) :
  2*((j:ℝ)+1)*w n (j+1) = ((n:ℝ)-2*j)*w n j := by
 rw [w]
 field_simp
lemma uV {n m : ℕ} (hm : 2*m ≤ n+1) : 0 ≤ w n m := by
 induction m with
 | zero => simp [w]
 | succ j ih =>
  have ht := ih (by omega)
  have hz : 0 ≤ (n:ℝ)-2*j := sub_nonneg.mpr (by exact_mod_cast (by omega : 2*j ≤ n))
  rw [w]
  positivity
lemma vi {n m : ℕ} (hm : 2*m ≤ n+1) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T n m x := by
 apply sum_nonneg
 intro i hi
 have h := mem_range.mp hi
 exact mul_nonneg (uV (by omega)) (by positivity)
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
  linear_combination he + x^j * uc n j
lemma T_zero (n m : ℕ) : T n m 0 = 1 := by
 unfold T
 rw [sum_eq_single_of_mem 0 (by simp)]
 ·simp [w]
 ·intro b _ hb
  rw [zero_pow hb,mul_zero]
lemma rK {n m : ℕ} (hn : 1 ≤ n) (ha : n ≤ 2*m) (hb : 2*m ≤ n+1)
  {z : ℝ} (hz : 0 ≤ z) :
  (√(1+z))^n ≤ T n m z := by
 let f (x : ℝ) := (T n m x)^2/(1+x)^n
 have hf : f 0 ≤ f z := by
  apply aJ.aD hz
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
  have hw := uV hb
  have ht := vi hb hp
  rw [show (1+x)^n = (1+x)^(n-1)*(1+x) by rw [← pow_succ,Nat.sub_add_cancel hn]]
  have hpos : 0 ≤ T n m x * ((2*(m:ℝ)-n)*w n m*x^m) * (1+x)^(n-1) := by positivity
  linarith only [hpos,congrArg (fun t => T n m x * t * (1+x)^(n-1)) he]
 simp only [f,T_zero,one_pow,add_zero,div_one] at hf
 rw [le_div_iff₀ (by positivity),one_mul] at hf
 apply (pow_le_pow_iff_left₀ (by positivity) (vi hb hz) (by decide : 2 ≠ 0)).mp
 rw [← pow_mul,mul_comm,pow_mul,sq_sqrt (by positivity)]
 exact hf
end ab.Binomial
namespace ab.Angle
open Binomial Real Finset
lemma my {d j : ℕ} (hd : 2*(j+1) ≤ d) :
  cT (d-2*(j+1)) (j+1) =
   ((2*(j:ℝ)+1)/((d:ℝ)-1-2*j))*cT (d-2*j) j := by
 have hs := f7 (d-2*(j+1)) j
 rw [show d-2*(j+1)+2 = d-2*j by omega, Nat.cast_sub hd] at hs
 push_cast at hs
 have hd' : 2*((j:ℝ)+1) ≤ d := by exact_mod_cast hd
 rw [div_mul_eq_mul_div,eq_div_iff (by linarith : (d:ℝ)-1-2*j ≠ 0)]
 linarith only [hs]
lemma oi {n d j : ℕ} (hn : 1 ≤ n) (hd : n < d) (hj : 2*j ≤ n+1) :
  w n j * cT (d-2*j) j ≤ H d * c j * ((n:ℝ)/(d-1:ℝ))^j := by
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
   linarith only [dP j]
  rw [my hb, w, hc, pow_succ]
  calc
   _ = (w n j * cT (d-2*j) j) * b * (((n:ℝ)-2*j)/((d:ℝ)-1-2*j)) := by
    unfold b; ring
   _ ≤ (H d * c j * ((n:ℝ)/(d-1:ℝ))^j)*b*((n:ℝ)/(d-1:ℝ)) := by
    have hh := cA d
    have hhp := cU j
    exact mul_le_mul (mul_le_mul_of_nonneg_right (ih ha) hb0.le) hv
     (by positivity) (by positivity)
   _ = _ := by ring
end ab.Angle
namespace ab.Open
open Real
def G (x : ℝ) : ℝ := - log (1-x) / 2
@[simp] lemma lL : G 0 = 0 := by simp [G]
lemma i5 {x : ℝ} (hx : x < 1) :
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
 lL ▸ inc hx hu
lemma positive {x : ℝ} (hx : 0 < x) (hu : x < 1) : 0 < G x := by
 have := support hu zero_lt_one
 rw [lL,sub_zero,sub_zero,div_one] at this
 linarith
lemma lower {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) : x/(2-x) ≤ G x := by
 have hp : 0 < 1-x := by linarith
 have h := aJ.lower (show 1 ≤ (1-x)⁻¹ by rw [one_le_inv₀ hp]; linarith)
 have eq : 2*((1-x)⁻¹-1)/((1-x)⁻¹+1) = 2*(x/(2-x)) := by
  have hu' : 0 < 2-x := by linarith
  field_simp
  ring
 rw [eq,log_inv] at h
 unfold G
 linarith
lemma tP {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) :
  y*G x ≤ x*G y := by
 have h1 := tangent (h.trans_lt hy) zero_lt_one
 rw [lL,sub_zero,sub_zero] at h1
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
lemma pS {r x u : ℝ} (hx : x < 1) (hu : u < 1) (hrx : r*x < 1)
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
lemma pN {r x u : ℝ} (hx : x < 1) (hu : u < 1) (hrx : r*x < 1)
  (hru : r*u < 1) :
  (1-r)*(x-u)/((1-u)*(1-r*x)) ≤ 2*(F r x-F r u) := by
 have h := pS hu hx hru hrx
 rw [show u-x = -(x-u) by ring,mul_neg,neg_div] at h
 linarith only [h]
lemma cm {r x : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (hx : x < 1) : r*x < 1 := by
 rcases hr.eq_or_lt with e|h
 ·rw [← e,zero_mul]; norm_num
 exact (mul_lt_of_lt_one_right h hx).trans_le hs
lemma tR {x u r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (h : u ≤ x) (hx : x < 1) :
  F r u ≤ F r x := by
 have hu := h.trans_lt hx
 have ha := cm hr hs hx
 have h0 : 0 ≤ (1-r)*(x-u)/((1-u)*(1-r*x)) :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h))
   (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr ha.le))
 linarith only [h0,pN hx hu ha (cm hr hs hu)]
end ab.Open
namespace ab.Wallis
open Real Angle
def C := log (π/2) / 2
def mP (n : ℕ) : ℝ := log (H n) + C + log n/2
def err (n : ℕ) := mP n + 1/(4*(n:ℝ))
lemma j3 : Antitone H := by
 intro a b h
 exact div_le_div_of_nonneg_right (integral_sin_pow_antitone h) pi_pos.le
lemma product (n : ℕ) :
  H n * H (n+1) = 2/(π*((n:ℝ)+1)) := by
 induction n with
 | zero => simp [tQ]
 | succ n ih =>
  rw [fj n,mul_left_comm (H (n+1)),mul_comm (H (n+1)),ih]
  push_cast
  have := pi_pos
  field_simp
  ring
lemma iE (n : ℕ) :
  log (H n) + log (H (n+1)) = -2*C-log ((n:ℝ)+1) := by
 rw [← log_mul (cA _).ne' (cA _).ne',product,C,log_div (by norm_num) (by positivity),
  log_mul pi_pos.ne' (by positivity),log_div pi_pos.ne' (by norm_num)]
 ring
lemma uW {n : ℕ} (hn : 1 ≤ n) : -(1/(2*(n:ℝ))) ≤ mP n ∧ mP n ≤ 0 := by
 have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
 have hl := iE n
 have hm := log_le_log (cA _) (j3 (Nat.le_succ n))
 have hh := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
 rw [log_div (by positivity) hn0.ne',div_sub_one hn0.ne',
  show (n:ℝ)+1-n = 1 by ring] at hh
 constructor
 ·rw [mP,show (1:ℝ)/(2*n) = (1/n)/2 by ring]
  linarith
 ·have hu := iE (n-1)
  rw [Nat.sub_add_cancel hn,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel] at hu
  have h := log_le_log (cA _) (j3 (Nat.sub_le n 1))
  unfold mP
  linarith
lemma increment {n : ℕ} (hn : 1 ≤ n) :
  mP (n+2)-mP n = log (1+1/((n:ℝ)*(n+2)))/2 := by
 have hp : 0 < (n:ℝ) := by exact_mod_cast hn
 have he : 1+1/((n:ℝ)*(n+2)) = ((n:ℝ)+1)^2/(n*((n:ℝ)+2)) := by
  field_simp
  ring
 rw [mP,mP,fj,log_mul (by positivity) (cA _).ne',
  log_div (by positivity) (by positivity),he,log_div (by positivity) (by positivity),
  log_pow,log_mul (by positivity) (by positivity)]
 push_cast
 ring
lemma gE {n : ℕ} (hn : 1 ≤ n) :
  -(1/(2*(n:ℝ))) ≤ err n ∧ err n ≤ 1/(2*(n:ℝ)) := by
 have h := uW hn
 have hp : 0 < (n:ℝ) := by exact_mod_cast hn
 have hc : 0 < 1/(4*(n:ℝ)) := by positivity
 rw [err, show (1:ℝ)/(2*n)=2*(1/(4*n)) by ring]
 rw [show (1:ℝ)/(2*n)=2*(1/(4*n)) by ring] at h
 constructor <;> linarith
lemma ox {n : ℕ} (hn : 1 ≤ n) :
  err (n+2) ≤ err n ∧
  err n - err (n+2) ≤ 1/(24*(n:ℝ)^3) - 1/(24*((n:ℝ)+2)^3) := by
 have hp : 0 < (n:ℝ) := by exact_mod_cast hn
 let y := 1/((n:ℝ)*(n+2))
 have hy : 0 < y := by unfold y; positivity
 have h1 : err n-err (n+2) = (y-log (1+y))/2 := by
  have hh : mP (n+2)-mP n = log (1+y)/2 := increment hn
  rw [err,err,show mP (n+2) = mP n+log (1+y)/2 by linarith only [hh]]
  push_cast
  unfold y
  field_simp
  ring
 have h2 := log_le_sub_one_of_pos (by positivity : 0 < 1+y)
 have h3 := aJ.lower (by linarith : 1 ≤ 1+y)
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
  have hs := ox (show 1 ≤ n+2*k by omega)
  rw [Nat.mul_succ,← Nat.add_assoc]
  refine ⟨hs.1.trans ih.1,ih.2.trans ?_⟩
  rw [R,R,Nat.cast_add (n+2*k),Nat.cast_ofNat]
  linarith only [hs.2]
lemma u1 (n : ℕ) {a : ℝ} (h : 0 < a) :
  ∃ k : ℕ, 1/(2*(((n+2*k:ℕ):ℝ))) < a := by
 obtain ⟨k,hk⟩ := exists_nat_gt (1/a)
 have hk' : 0 < (k:ℝ) := (by positivity : 0 < 1/a).trans hk
 refine ⟨k,?_⟩
 push_cast
 rw [div_lt_iff₀ (by positivity)]
 rw [div_lt_iff₀ h] at hk
 nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h.le]
lemma mw {n : ℕ} (hn : 1 ≤ n) :
  0 ≤ err n ∧ err n ≤ 1/(24*(n:ℝ)^3) := by
 constructor
 ·by_contra! h
  obtain ⟨k,hk⟩ := u1 n (neg_pos.mpr h)
  have hp := (gE (show 1 ≤ n+2*k by omega)).1
  linarith only [hp,hk,(compare hn k).1]
 ·change err n ≤ R n
  by_contra! h
  obtain ⟨k,hk⟩ := u1 n (sub_pos.mpr h)
  have hp := (gE (show 1 ≤ n+2*k by omega)).2
  have hr : 0 ≤ R (n+2*k) := by unfold R; positivity
  linarith only [hp,hk,hr,(compare hn k).2]
end ab.Wallis
namespace ab.cR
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
lemma qj {x : ℝ} (hx : 0 ≤ x) : x-x^2/2 ≤ log (1+x) := by
 refine le_trans ?_ (aJ.lower (by linarith : 1 ≤ 1+x))
 field_simp
 nlinarith [pow_nonneg hx 3]
lemma tX {x : ℝ} (hx : 0 ≤ x) :
  log (1+x) ≤ x-x^2/2+x^3/3 := by
 have hh := aJ.aD (f := fun u => u-u^2/2+u^3/3-log (1+u)) hx (by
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
lemma pQ {x : ℝ} (hx : 0 ≤ x) :
  x-x^2/2+x^3/3-x^4/4 ≤ log (1+x) := by
 have hh := aJ.aD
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
lemma b0 : 225/1000 < C ∧ C < 226/1000 := by
 have hh := Box.jf
 simp only [Box.Has,Box.jT] at hh
 push_cast at hh
 unfold C
 constructor <;> linarith
lemma jJ : (289:ℝ)/100 < log 18 ∧ log 18 < 3 := by
 have hl := _root_.ab.Bound.oT
  (by decide +kernel : (289:ℚ)/100 < (Box.automatic 18).lo)
 have hu := _root_.ab.Bound.jv
  (by decide +kernel : (Box.automatic 18).hi < 3)
 push_cast at hl hu
 exact ⟨hl,hu⟩
lemma jh : (299:ℝ)/100 < log 20 ∧ log 20 < 3 := by
 have hl := _root_.ab.Bound.oT
  (by decide +kernel : (299:ℚ)/100 < (Box.automatic 20).lo)
 have hu := _root_.ab.Bound.jv
  (by decide +kernel : (Box.automatic 20).hi < 3)
 push_cast at hl hu
 exact ⟨hl,hu⟩
lemma c9 {d : ℝ} (hd : 18 ≤ d) :
  289/100 < log d ∧ log d ≤ 3+(d-18)/18 := by
 have hp : 0 < d := by linarith
 exact ⟨jJ.1.trans_le (log_le_log (by norm_num) hd),
  by linarith [tangent hp (by norm_num : (0:ℝ) < 18),jJ.2]⟩
lemma eR {d : ℝ} (hd : 20 ≤ d) :
  299/100+(d-20)/d < log d ∧ log d ≤ 3+(d-20)/20 := by
 have hp : 0 < d := by linarith
 have hh : (0:ℝ) < 20 := by norm_num
 exact ⟨by linarith [support hp hh,jh.1],by linarith [tangent hp hh,jh.2]⟩
end ab.cR
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {X Y : eH V} {B : Finset V} {v i j : V}
def drop (v : V) (X : eH V) := fun i => if i = v then ∅ else (X i).erase v
def extend (v : V) (B : Finset V) (Y : eH V) :=
 fun i => if i = v then B else if i ∈ B then insert v (Y i) else Y i
omit [Fintype V] in
lemma fm : j ∈ drop v X i ↔ i ≠ v ∧ j ≠ v ∧ j ∈ X i := by
 by_cases h : i = v <;> simp [drop,h]
lemma aB.delete (h : aB G S X) (v : V) : aB G (S.erase v) (drop v X) := by
 constructor
 ·intro i j hj
  obtain ⟨hi,hj,he⟩ := fm.mp hj
  obtain ⟨a,b,c⟩ := au.mp (h.sub _ he)
  exact au.mpr ⟨mem_erase.mpr ⟨hi,a⟩,mem_erase.mpr ⟨hj,b⟩,c⟩
 ·intro i j
  rw [fm,fm,h.sym i j]
  tauto
lemma aB.od (h : aB G (S.erase v) X) (i : V) : v ∉ X i :=
 fun hx => (mem_erase.mp (au.mp (h.sub i hx)).2.1).1 rfl
lemma aB.oC (h : aB G (S.erase v) X) : X v = ∅ :=
 eq_empty_of_forall_notMem fun i hx => h.od i ((h.sym _ _).mp hx)
lemma ca (hb : B ⊆ ak G S v) (hy : aB G (S.erase v) Y) :
  j ∈ extend v B Y i ↔ (i=v ∧ j∈B) ∨ (j=v ∧ i∈B) ∨ j∈Y i := by
 have hv : v ∉ B := fun h => cy G S v (hb h)
 by_cases hi : i = v
 ·simp [hi,extend,hv,hy.oC]
 ·by_cases hx : i ∈ B <;> simp [extend,hi,hx]
lemma aB.lift (h : aB G (S.erase v) Y) (hb : B ⊆ ak G S v) :
  aB G S (extend v B Y) := by
 constructor
 ·intro i j hj
  rcases (ca hb h).mp hj with ⟨rfl,hb1⟩|⟨rfl,hi⟩|hy1
  ·exact hb hb1
  ·exact bx.mpr (hb hi)
  ·obtain ⟨hi,hj,e⟩ := au.mp (h.sub _ hy1)
   exact au.mpr ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,e⟩
 ·intro i j
  rw [ca hb h,ca hb h,h.sym i j]
  tauto
lemma mI (h : aB G S X) (v : V) :
  extend v (X v) (drop v X) = X := by
 ext i j
 rw [ca (h.sub _) (h.delete v),fm]
 by_cases hi : i = v
 ·subst i
  have hx : v ∉ X v := fun hv => cy G S v (h.sub v hv)
  tauto
 by_cases hj : j = v
 ·simp [hi,hj,h.sym i v]
 ·simp [hi,hj]
lemma ni (h : aB G (S.erase v) Y) (hb : B ⊆ ak G S v) :
  drop v (extend v B Y) = Y := by
 ext i j
 rw [fm,ca hb h]
 by_cases hi : i = v
 ·simp [hi,h.oC]
 by_cases hj : j = v
 ·simp [hj,h.od]
 ·simp [hi,hj]
lemma nF (G : SimpleGraph V) (S : Finset V) (v : V) (f : eH V → ℝ) :
  ∑ X ∈ dk G S, f X =
  ∑ Y ∈ dk G (S.erase v), ∑ B ∈ (ak G S v).powerset, f (extend v B Y) := by
 rw [← sum_product (f:=fun z : eH V × Finset V => f (extend v z.2 z.1))]
 symm
 refine sum_bij' (fun z _ => extend v z.2 z.1) (fun X _ => (drop v X,X v)) ?_ ?_ ?_ ?_ ?_
 ·intro z hz
  obtain ⟨hy,hb⟩ := mem_product.mp hz
  exact bh.mpr ((bh.mp hy).lift (mem_powerset.mp hb))
 ·intro X hx
  exact mem_product.mpr ⟨bh.mpr ((bh.mp hx).delete v),
   mem_powerset.mpr ((bh.mp hx).sub _)⟩
 ·rintro ⟨Y,B⟩ h
  obtain ⟨hy,hb⟩ := mem_product.mp h
  exact Prod.ext (ni (bh.mp hy) (mem_powerset.mp hb)) (by simp [extend])
 ·intro X hx
  exact mI (bh.mp hx) v
 ·intro _ _; rfl
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v i j : V}
 {X Y : eH V} {T U : Finset (V × V)} {m : dW V}
def free (G : SimpleGraph V) (S : Finset V) (v i : V) := cS G i \ ak G (S.erase v) i
def q (G : SimpleGraph V) (S : Finset V) (v i : V) := (free G S v i).card
def slots (G : SimpleGraph V) (S : Finset V) (v : V) :=
 univ.filter fun x : V × V => x.1 ∈ ak G S v ∧ x.2 ∈ free G S v x.1
def gb (T : Finset (V × V)) := Set.InjOn Prod.fst (↑T : Set (V × V))
def bq (Y : eH V) (T : Finset (V × V)) : eH V := fun i => Y i ∪ aX T i
def a7 (T : Finset (V × V)) := T.image Prod.fst
def cv (G : SimpleGraph V) (S : Finset V) (v : V) :=
 (slots G S v).powerset.filter gb
@[simp] lemma bJ : (i,j) ∈ slots G S v ↔ i ∈ ak G S v ∧ j ∈ free G S v i := by
 simp [slots]
@[simp] lemma aH : T ∈ cv G S v ↔ T ⊆ slots G S v ∧ gb T := by
 simp [cv]
lemma gl (G : SimpleGraph V) (S : Finset V) (v i : V) :
  free G S v i ⊆ cS G i := sdiff_subset
lemma oI (h : i ∈ ak G S v) : v ∈ free G S v i := by
 have he := (au.mp h).2.2.symm
 exact mem_sdiff.mpr ⟨aV.mpr he,fun h' => (mem_erase.mp (au.mp h').2.1).1 rfl⟩
lemma q_pos (h : i ∈ ak G S v) : 0 < q G S v i :=
 card_pos.mpr ⟨v,oI h⟩
lemma uT (G : SimpleGraph V) (S : Finset V) (v i : V) : q G S v i ≤ deg G i :=
 card_le_card (gl G S v i)
lemma bn (h : i ∈ ak G S v) : ak G (S.erase v) i = (ak G S i).erase v := by
 have hi : i ≠ v := fun e => cy G S v (e ▸ h)
 ext j
 simp only [au,mem_erase]
 tauto
lemma gf (h : i ∈ ak G S v) : q G S v i + size G S i = deg G i+1 := by
 have he : 0 < (ak G S i).card := card_pos.mpr ⟨v,bx.mp h⟩
 rw [q,free,card_sdiff_of_subset (en G _ i),bn h,
  card_erase_of_mem (bx.mp h)]
 have hh := size_le G S i
 unfold deg size at *
 omega
lemma j9 (h : T ⊆ slots G S v) (i : V) : aX T i ⊆ free G S v i :=
 fun _ hj => (bJ.mp (h (bo.mp hj))).2
lemma ew (h : T ⊆ slots G S v) : a7 T ⊆ ak G S v := by
 intro a ha
 obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ha
 exact (bJ.mp (h hij)).1
omit [Fintype V] in
lemma gb.card_eq (h : gb T) : (a7 T).card = T.card := card_image_of_injOn h
lemma c1 : i ∈ a7 T ↔ (aX T i).Nonempty := by
 constructor
 ·intro h
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
  exact ⟨_,bo.mpr hab⟩
 ·rintro ⟨j,hj⟩
  exact mem_image.mpr ⟨(i,j),bo.mp hj,rfl⟩
lemma gb.nd (h : gb T) (i : V) :
  (aX T i).card = if i ∈ a7 T then 1 else 0 := by
 by_cases hi : i ∈ a7 T
 ·rw [if_pos hi]
  exact le_antisymm (cL h i) (card_pos.mpr (c1.mp hi))
 ·rw [if_neg hi,not_nonempty_iff_eq_empty.mp (mt c1.mpr hi),card_empty]
lemma j4 (hy : aB G (S.erase v) Y) (ht : T ⊆ slots G S v) :
  Disjoint (bits Y) T := by
 apply disjoint_left.mpr
 rintro ⟨i,j⟩ hj ht'
 exact (mem_sdiff.mp (bJ.mp (ht ht')).2).2 (hy.sub i (cb.mp hj))
lemma ia (Y : eH V) (T : Finset (V × V)) :
  bits (bq Y T) = bits Y ∪ T := by
 ext ⟨i,j⟩; simp [bq]
lemma j7 (hy : aB G (S.erase v) Y) (ht : T ⊆ slots G S v) (i : V) :
  bq Y T i ⊆ cS G i :=
 union_subset (hy.gw i) ((j9 ht i).trans (gl _ _ _ _))
end ab.aj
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
@[simp] lemma ct (s : Finset V) (w : W) : w ∈ e.pre s ↔ e.f w ∈ s := by
 simp [pre]
lemma fM (i : W) (s : Finset V) (hs : s ⊆ cS G (e.f i)) :
  (e.pre s).image e.f = s := by
 ext j
 simp only [mem_image, ct]
 constructor
 ·rintro ⟨w,h,rfl⟩
  exact h
 ·intro h
  obtain ⟨w,rfl⟩ := e.closed _ _ (aV.mp (hs h))
  exact ⟨w,h,rfl⟩
lemma jP (i : W) (s : Finset V) (hs : s ⊆ cS G (e.f i)) :
  (e.pre s).card = s.card := by
 rw [← card_image_of_injective _ e.inj,e.fM i s hs]
lemma bk (i : W) : deg H i = deg G (e.f i) := by
 have he : cS H i = e.pre (cS G (e.f i)) := by
  ext j; simp only [ct,aV,e.adj]
 rw [deg, deg, he]
 exact e.jP i _ (Subset.refl _)
def restrict (u : EO G) : EO H := by
 refine ⟨fun w => e.pre (u.val (e.f w)), ⟨?_,?_⟩,?_⟩
 ·intro i j; rw [e.adj, ct, ct, u.property.1.cover]
 ·intro i j; rw [ct, ct]; exact u.property.1.disjoint _ _
 ·intro i
  rw [e.jP i _ (u.property.1.sub _),u.property.2,e.bk]
@[simp] lemma mem_restrict (u : EO G) (i j : W) :
  j ∈ (e.restrict u).val i ↔ e.f j ∈ u.val (e.f i) := e.ct _ _
lemma ur {u v : EO G} (hu : e.restrict u = e.restrict v) (i : W) :
  u.val (e.f i) = v.val (e.f i) := by
 have he (p : EO G) : ((e.restrict p).val i).image e.f = p.val (e.f i) :=
  e.fM i _ (p.property.1.sub _)
 rw [← he u,← he v, hu]
lemma injective (h : Function.Surjective e.f) : Function.Injective e.restrict := by
 intro u v he
 apply Subtype.ext
 funext i
 obtain ⟨j,rfl⟩ := h i
 exact e.ur he j
end Inclusion
def ofEquiv (f : W ≃ V) (h : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) :
  Inclusion H G :=
 ⟨f, f.injective, h, fun _ j _ => f.surjective j⟩
lemma kg (f : W ≃ V)
  (h : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) : epsilon H = epsilon G := by
 have h' : ∀ i j, G.Adj i j ↔ H.Adj (f.symm i) (f.symm j) := by
  intro i j; rw [h]; simp
 rw [cq,cq]
 exact le_antisymm
  (Fintype.card_le_of_injective _ ((ofEquiv f.symm h').injective f.symm.surjective))
  (Fintype.card_le_of_injective _ ((ofEquiv f h).injective f.surjective))
lemma ix (V : Type) [Fintype V] :
  epsilon (⊤ : SimpleGraph V) = ai (Fintype.card V) := by
 exact kg (Fintype.equivFin V) (G := K _) (by
  intro i j; simp [K, SimpleGraph.top_adj])
lemma kC (V : Type) [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
  epsilon G = 1 := by
 let u : EO G := ⟨fun _ => ∅, ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩,
  fun i => isEmptyElim i⟩
 rw [cq, Fintype.card_eq_one_iff]
 exact ⟨u, fun x => Subtype.ext (funext fun i => isEmptyElim i)⟩
lemma jG (V : Type) [Fintype V] : gB (⊤ : SimpleGraph V) := by
 have ht : (epsilon (⊤ : SimpleGraph V) : ℝ) = target (⊤ : SimpleGraph V) := by
  cases isEmpty_or_nonempty V with
  | inl h => simp [kC, target]
  | inr h =>
   have hn : 0 < Fintype.card V := Fintype.card_pos
   have hp := oN (Fintype.card V - 1)
   rw [Nat.sub_add_cancel hn] at hp
   rw [ix]
   simpa only [target, eD, prod_const, card_univ] using hp.symm
 exact ⟨ht.le, iff_of_true ht (fun i j _ => (SimpleGraph.top_adj i j).2)⟩
end ab
end
namespace ab.Score
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
abbrev a3 (t : V → ℕ) :=
 {p : V → Finset V // aY ⊤ p ∧ ∀ i, (p i).card = t i}
def count (t : V → ℕ) : ℕ := Nat.card (a3 t)
omit [Fintype V] in
lemma eO (t : V → ℕ) [Fintype (a3 t)] :
  count t = Fintype.card (a3 t) := Nat.card_eq_fintype_card
lemma regular (k : ℕ) (h : Fintype.card V = k+k+1) :
  count (fun _ : V => k) = ai (k+k+1) := by
 rw [← h, ← ix V]
 have hp : (fun p : V → Finset V => aY ⊤ p ∧ ∀ i, (p i).card = k) =
   (fun p => aY ⊤ p ∧ Balanced ⊤ p) := by
  funext p
  apply propext
  simp only [Balanced,eD,h,Nat.add_sub_cancel,← two_mul]
  simp
 unfold count a3 epsilon EO
 rw [hp]
def pull (e : W ≃ V) (t : W → ℕ) (s : V → ℕ) (hs : ∀ i, t i = s (e i))
  (u : a3 s) : a3 t := by
 let f : Inclusion (⊤ : SimpleGraph W) (⊤ : SimpleGraph V) := ofEquiv e (by simp [SimpleGraph.top_adj])
 refine ⟨fun i => f.pre (u.val (f.f i)),⟨?_,?_⟩,?_⟩
 ·intro i j
  rw [f.adj, Inclusion.ct, Inclusion.ct, u.property.1.cover]
 ·intro i j
  rw [Inclusion.ct, Inclusion.ct]
  exact u.property.1.disjoint _ _
 ·intro i
  rw [f.jP i _ (u.property.1.sub _),u.property.2,hs]
  rfl
lemma count_le (e : W ≃ V) (t : W → ℕ) (s : V → ℕ) (hs : ∀ i, t i = s (e i)) :
  count s ≤ count t := by
 rw [eO,eO]
 apply Fintype.card_le_of_injective (pull e t s hs)
 intro u v huv
 apply Subtype.ext
 funext i
 ext j
 obtain ⟨a,rfl⟩ := e.surjective i
 obtain ⟨b,rfl⟩ := e.surjective j
 let f : Inclusion (⊤ : SimpleGraph W) (⊤ : SimpleGraph V) := ofEquiv e (by simp [SimpleGraph.top_adj])
 change f.f b ∈ u.val (f.f a) ↔ f.f b ∈ v.val (f.f a)
 rw [← f.ct,← f.ct]
 change b ∈ (pull e t s hs u).val a ↔ b ∈ (pull e t s hs v).val a
 rw [huv]
lemma fq (e : W ≃ V) {t : W → ℕ} {s : V → ℕ} (hs : ∀ i, t i = s (e i)) :
  count t = count s := by
 exact le_antisymm (count_le e.symm s t (fun i => by rw [hs, Equiv.apply_symm_apply]))
  (count_le e t s hs)
def qc (b : V → Bool) := univ.filter fun i => b i = true
def f9 (b : V → Bool) := (qc b).card
def front (k : ℕ) (s : V → ℕ) : Option V → ℕ
 | none => k
 | some i => s i
def eE (a : Finset V) (b : Bool) : Finset (Option V) :=
 if b then a.image some else insert none (a.image some)
@[simp] lemma u5 {b : V → Bool} {i : V} : i ∈ qc b ↔ b i = true := by
 simp [qc]
omit [Fintype V] in
@[simp] lemma uO (a : Finset V) (b : Bool) (i : V) :
  some i ∈ eE a b ↔ i ∈ a := by
 cases b <;> simp [eE]
omit [Fintype V] in
@[simp] lemma uM (a : Finset V) (b : Bool) :
  none ∈ eE a b ↔ b = false := by
 cases b <;> simp [eE]
omit [Fintype V] in
lemma kI (a : Finset V) (b : Bool) :
  (eE a b).card = a.card + (if b then 0 else 1) := by
 cases b <;> simp [eE,card_image_of_injective _ (Option.some_injective V)]
def extend (b : V → Bool) (p : V → Finset V) : Option V → Finset (Option V)
 | none => (qc b).image some
 | some i => eE (p i) (b i)
@[simp] lemma uN (b : V → Bool) (p : V → Finset V) (i : V) :
  some i ∈ extend b p none ↔ b i = true := by simp [extend]
lemma jt (b : V → Bool) {p : V → Finset V} (hp : aY ⊤ p) :
  aY ⊤ (extend b p) := by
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
@[simp] lemma uZ (p : Option V → Finset (Option V)) (i j : V) :
  j ∈ tail p i ↔ some j ∈ p (some i) := by simp [tail]
lemma md {p : Option V → Finset (Option V)} (hp : aY ⊤ p) :
  aY ⊤ (tail p) := by
 constructor
 ·intro i j
  simpa [SimpleGraph.top_adj] using hp.cover (some i) (some j)
 ·intro i j
  simpa using hp.disjoint (some i) (some j)
@[simp] lemma ij (b : V → Bool) (p : V → Finset V) :
  bits (extend b p) = b := by ext; simp [bits]
@[simp] lemma n1 (b : V → Bool) (p : V → Finset V) :
  tail (extend b p) = p := by ext; simp [extend]
lemma hZ {p : Option V → Finset (Option V)} (hp : aY ⊤ p) :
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
def cO (b : Bool) : ℕ := if b then 0 else 1
def allowed (s : V → ℕ) (b : V → Bool) := ∀ i, cO (b i) ≤ s i
def lower (s : V → ℕ) (b : V → Bool) (i : V) := s i - cO (b i)
abbrev Slice (k : ℕ) (s : V → ℕ) (b : V → Bool) :=
 {p : V → Finset V // aY ⊤ p ∧ f9 b = k ∧
  ∀ i, (p i).card + cO (b i) = s i}
lemma ca (k : ℕ) (s : V → ℕ) (b : V → Bool) (p : V → Finset V) :
  (∀ i, (extend b p i).card = front k s i) ↔
  f9 b = k ∧ ∀ i, (p i).card + cO (b i) = s i := by
 have hc : (extend b p none).card = f9 b :=
  card_image_of_injective _ (Option.some_injective V)
 constructor
 ·intro h
  refine ⟨hc ▸ h none, fun i => ?_⟩
  simpa only [extend,kI,front,cO] using h (some i)
 ·rintro ⟨h,g⟩ (_|i)
  ·exact hc.trans h
  ·exact (kI _ _).trans (g i)
def oA (k : ℕ) (s : V → ℕ) (u : a3 (front k s)) :
  Σ b : V → Bool, Slice k s b :=
 ⟨bits u.val, tail u.val, md u.property.1, (ca _ _ _ _).mp (by
   rw [hZ u.property.1]
   exact u.property.2)⟩
def put (k : ℕ) (s : V → ℕ) (u : Σ b : V → Bool, Slice k s b) :
  a3 (front k s) :=
 ⟨extend u.1 u.2.val, jt _ u.2.property.1,
   (ca _ _ _ _).mpr u.2.property.2⟩
lemma qi {k : ℕ} {s : V → ℕ} {a b : V → Bool} {u : Slice k s a} {v : Slice k s b}
  (h : a = b) (he : u.val = v.val) : HEq u v := by
 subst b
 exact heq_of_eq (Subtype.ext he)
def rE (k : ℕ) (s : V → ℕ) :
  a3 (front k s) ≃ Σ b : V → Bool, Slice k s b where
 toFun := oA k s
 invFun := put k s
 left_inv u := Subtype.ext (hZ u.property.1)
 right_inv u := by
  rcases u with ⟨b,p,h⟩
  exact Sigma.ext (ij b p) (qi (ij b p) (n1 b p))
lemma os (k : ℕ) (s : V → ℕ) (b : V → Bool) :
  Nat.card (Slice k s b) =
   if f9 b = k ∧ allowed s b then count (lower s b) else 0 := by
 split
 next h =>
  have hp : (fun p : V → Finset V => aY ⊤ p ∧ f9 b = k ∧
                   ∀ i, (p i).card + cO (b i) = s i) =
           (fun p => aY ⊤ p ∧ ∀ i, (p i).card = lower s b i) := by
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
  unfold Slice count a3
  rw [hp]
 next h =>
  have _: IsEmpty (Slice k s b) := ⟨fun p => h ⟨p.property.2.1, fun i => by
   have := p.property.2.2 i
   omega⟩⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]
lemma oy (k : ℕ) (s : V → ℕ) :
  count (front k s) = ∑ b : V → Bool,
   if f9 b = k ∧ allowed s b then count (lower s b) else 0 := by
 rw [count, Nat.card_congr (rE k s),Nat.card_eq_fintype_card,Fintype.card_sigma]
 apply sum_congr rfl
 intro b _
 rw [← Nat.card_eq_fintype_card]
 apply os
end ab.Score
namespace ab.Score
open Finset
open scoped Classical
def b6 (l : List ℕ) := count l.get
lemma jj {n : ℕ} (s : Fin n → ℕ) :
  b6 (List.ofFn s) = count s := by
 apply fq (finCongr (List.length_ofFn (f := s)))
 intro i
 simp [finCongr]
 rfl
lemma oV {l r : List ℕ} (h : List.Perm l r) :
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
lemma hH {l r : List ℕ} (h : List.Perm l r) : b6 l = b6 r := by
 obtain ⟨e,he⟩ := oV h
 exact fq e he
lemma lC (k : ℕ) : b6 (List.replicate (k+k+1) k) = ai (k+k+1) := by
 have h : List.replicate (k+k+1) k = List.ofFn (fun _ : Fin (k+k+1) => k) := by
  simp [List.replicate_succ]
 rw [h,jj,regular k (Fintype.card_fin _)]
lemma n8 : b6 [] = 1 := by
 let u : a3 ([] : List ℕ).get := ⟨fun _ => ∅,
  ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
 rw [b6,eO,Fintype.card_eq_one_iff]
 exact ⟨u, fun x => Subtype.ext (funext fun i => Fin.elim0 i)⟩
lemma r8 {l : List ℕ} {a : ℕ} (ha : a ∈ l) (hl : l.length ≤ a) : b6 l = 0 := by
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
 have _ : IsEmpty (a3 l.get) := ⟨fun u => by
  have h := card_le_univ (u.val i)
  have hs := card_le_card (u.property.1.sub i)
  rw [u.property.2,hi] at hs
  have ht := rP (⊤ : SimpleGraph (Fin l.length)) i
  rw [deg,Fintype.card_fin] at ht
  omega⟩
 rw [b6,eO,Fintype.card_eq_zero]
def a5 {α : Type} {n : ℕ} (a : α) (s : Fin n → α) : Fin (n+1) → α :=
 Fin.cons a s
@[simp] lemma tF {α : Type} {n : ℕ} (a : α) (s : Fin n → α) :
  a5 a s 0 = a := rfl
@[simp] lemma sW {α : Type} {n : ℕ} (a : α) (s : Fin n → α) (i : Fin n) :
  a5 a s i.succ = s i := by simp [a5]
@[simp] lemma tk {α : Type} {n : ℕ} (a : α) (s : Fin n → α) :
  List.ofFn (a5 a s) = a :: List.ofFn s := by simp [List.ofFn_succ]
lemma es {n : ℕ} (x : Bool) (b : Fin n → Bool) :
  f9 (a5 x b) = (if x then 1 else 0) + f9 b := by
 have hw {m : ℕ} (c : Fin m → Bool) : f9 c = ∑ i, if c i then (1:ℕ) else 0 := by
  simp [f9,qc]
 rw [hw,hw,Fin.sum_univ_succ]
 cases x <;> simp
lemma dt {n : ℕ} (a : ℕ) (s : Fin n → ℕ) (x : Bool) (b : Fin n → Bool) :
  allowed (a5 a s) (a5 x b) ↔ cO x ≤ a ∧ allowed s b := by
 simp [allowed,Fin.forall_fin_succ]
lemma fZ {n : ℕ} (a : ℕ) (s : Fin n → ℕ) (x : Bool) (b : Fin n → Bool) :
  lower (a5 a s) (a5 x b) = a5 (a-cO x) (lower s b) := by
 funext i
 cases i using Fin.cases <;> simp [lower]
end ab.Score
namespace ab.Score
def aX : List ℕ → ℕ → List (List ℕ)
 | [], k => if k = 0 then [[]] else []
 | a :: l, k =>
  (if k = 0 then [] else (aX l (k - 1)).map (a :: ·)) ++
  (if a = 0 then [] else (aX l k).map ((a - 1) :: ·))
noncomputable section
open Finset
open scoped Classical
def dQ (F : List ℕ → ℕ) {n : ℕ} (s : Fin n → ℕ) (k : ℕ) :=
 ∑ b : Fin n → Bool, if f9 b = k ∧ allowed s b then F (List.ofFn (lower s b)) else 0
lemma lu (F : List ℕ → ℕ) {n : ℕ} (s : Fin n → ℕ) (a k : ℕ) :
  dQ F (a5 a s) k =
  (if k = 0 then 0 else dQ (fun t => F (a::t)) s (k-1)) +
  (if a = 0 then 0 else dQ (fun t => F ((a-1)::t)) s k) := by
 unfold dQ
 rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
 change (∑ b : Fin n → Bool, if f9 (a5 true b) = k ∧ allowed (a5 a s) (a5 true b)
           then F (List.ofFn (lower (a5 a s) (a5 true b))) else 0) +
     (∑ b : Fin n → Bool, if f9 (a5 false b) = k ∧ allowed (a5 a s) (a5 false b)
           then F (List.ofFn (lower (a5 a s) (a5 false b))) else 0) = _
 congr 1
 ·cases k with
  | zero => simp [es]
  | succ t => simp [es,dt,fZ,cO,Nat.add_comm 1]
 ·cases a with
  | zero => simp [dt,cO]
  | succ a => simp [es,dt,fZ,cO]
lemma ly (l : List ℕ) (k : ℕ) (F : List ℕ → ℕ) :
  dQ F l.get k = ((aX l k).map F).sum := by
 induction l generalizing k F with
 | nil =>
  have hw (b : Fin 0 → Bool) : f9 b = 0 := by simp [f9,qc]
  have ha (b : Fin 0 → Bool) : allowed ([] : List ℕ).get b := fun i => Fin.elim0 i
  cases k <;> simp [dQ, hw, ha, aX]
 | cons a l ih =>
  have he : (a :: l).get = a5 a l.get := by
   funext i
   cases i using Fin.cases <;> simp
  rw [he,lu,ih,ih,aX,List.map_append,List.sum_append]
  simp only [apply_ite (List.map F),apply_ite List.sum,List.map_nil,List.sum_nil,
   List.map_map,Function.comp_def]
lemma kU (k : ℕ) (l : List ℕ) :
  b6 (k::l) = ((aX l k).map b6).sum := by
 rw [← ly,b6]
 have ht : count (k :: l).get = count (front k l.get) := by
  apply fq (finSuccEquiv l.length)
  intro i
  cases i using Fin.cases <;> simp [front]
 rw [ht, oy, dQ]
 simp only [jj]
 congr 1
 ext b
 simp
end
end ab.Score
namespace ab.Score
open Finset
open scoped Classical
def pending (t q : List ℕ) (k : ℕ) : ℕ :=
 ((aX t k).map fun r => b6 (r ++ q)).sum
lemma l6 (t : List ℕ) {q q' : List ℕ} (hp : q.Perm q') (k : ℕ) :
  pending t q k = pending t q' k := by
 apply congrArg List.sum
 apply List.map_congr_left
 exact fun r _ => hH (hp.append_left r)
lemma kA (t q : List ℕ) (a k : ℕ) :
  (((aX t k).map (a :: ·)).map fun r => b6 (r ++ q)).sum =
    pending t (a::q) k := by
 rw [List.map_map]
 apply congrArg List.sum
 apply List.map_congr_left
 intro r _
 exact hH List.perm_middle.symm
lemma et (t q : List ℕ) (a k : ℕ) :
  pending (a::t) q k =
   (if k = 0 then 0 else pending t (a::q) (k-1)) +
   (if a = 0 then 0 else pending t ((a-1)::q) k) := by
 rw [pending,aX,List.map_append,List.sum_append]
 by_cases hk : k = 0 <;> by_cases ha : a = 0 <;>
  simp only [hk,ha,if_false,if_true,List.map_nil,List.sum_nil,kA]
lemma oa (n : ℕ) (f : ℕ → ℕ) :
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
def cw (a c : ℕ) (t q : List ℕ) (k i : ℕ) : ℕ :=
 if i ≤ k ∧ (a ≠ 0 ∨ i = c) then pending t (assign a c i q) (k-i) else 0
lemma qr (a c : ℕ) (t q : List ℕ) (k i : ℕ) :
  cw a (c+1) t q k (i+1) =
   if k = 0 then 0 else cw a c t (a::q) (k-1) i := by
 cases k with
 | zero => simp [cw]
 | succ k =>
  simp only [cw,Nat.succ_le_succ_iff,Nat.succ.injEq,Nat.succ_ne_zero,if_false,
   Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  split
  ·apply l6
   unfold assign
   rw [Nat.succ_sub_succ_eq_sub,List.replicate_succ,List.cons_append,
    ← List.append_assoc,← List.append_assoc]
   exact List.perm_middle.symm
  ·rfl
lemma oM (a c : ℕ) (t q : List ℕ) (k i : ℕ) (hi : i ≤ c) :
  cw a (c+1) t q k i =
   if a = 0 then 0 else cw a c t ((a-1)::q) k i := by
 by_cases ha : a = 0
 ·simp [cw,ha,show i ≠ c+1 by omega]
 ·simp [cw,ha,assign,show c+1-i = c-i+1 by omega,
   List.replicate_succ' (n:=c-i) (a:=a-1)]
lemma lZ (a c : ℕ) (t q : List ℕ) (k : ℕ) :
  pending (List.replicate c a ++ t) q k =
   ∑ i ∈ range (c+1), c.choose i * cw a c t q k i := by
 induction c generalizing q k with
 | zero => simp [cw,assign]
 | succ c ih =>
  rw [List.replicate_succ,List.cons_append,et,ih,ih,oa]
  congr 1
  ·by_cases hk : k = 0 <;> simp [qr,hk]
  ·rw [sum_congr rfl (show ∀ i ∈ range (c+1), c.choose i * cw a (c+1) t q k i =
          c.choose i * (if a = 0 then 0 else cw a c t ((a-1)::q) k i) from
           fun i hi => by rw [oM _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))])]
   by_cases ha : a = 0 <;> simp [ha]
end ab.Score
namespace ab.Cnt
open ab.Score
open Finset
open scoped Classical
def bs : List ℕ → ℕ
 | [] => 0
 | a::t => 32^a + bs t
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
lemma nw {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl
lemma vg (g : ℕ → ℕ) (n : ℕ) : lp g n = ∑ t ∈ range n, g t := by
 induction n with
 | zero => rfl
 | succ n ih => rw [sum_range_succ, ← ih]; exact Nat.add_comm (g n) _
lemma u0 : ∀ c < 32, ∀ i < 32, ch c i = c.choose i := by decide +kernel
def ex (b : ℕ) : List ℕ → List ℕ
 | [] => []
 | c::t => List.replicate c b ++ ex (b+1) t
def ky : List ℕ → ℕ
 | [] => 0
 | c::t => c + 32 * ky t
lemma gm (l r : List ℕ) : bs (l ++ r) = bs l + bs r := by
 induction l with
 | nil => simp [bs]
 | cons a l ih => simp [bs, ih, add_assoc]
lemma iX (c a : ℕ) : bs (List.replicate c a) = c * 32^a := by
 induction c with
 | zero => simp [bs]
 | succ c ih => simp [List.replicate_succ, bs, ih]; ring
lemma pa (b : ℕ) (l : List ℕ) : bs (ex b l) = 32^b * ky l := by
 induction l generalizing b with
 | nil => simp [ex, ky, bs]
 | cons c l ih => rw [ex, gm, iX, ih, ky, pow_succ]; ring
lemma rZ {b x : ℕ} {l : List ℕ} (h : x ∈ ex b l) : b ≤ x := by
 induction l generalizing b with
 | nil => simp [ex] at h
 | cons c l ih =>
  rw [ex, List.mem_append] at h
  rcases h with h | h
  ·exact (List.eq_of_mem_replicate h).ge
  ·exact (Nat.le_succ b).trans (ih h)
lemma iY (b : ℕ) (l : List ℕ) : (ex (b+1) l).map (· - 1) = ex b l := by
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
  cs.length = n ∧ ky cs = bs l ∧ (ex 0 cs).Perm l := by
 induction l with
 | nil =>
  refine ⟨List.replicate n 0, by simp, ?_, ?_⟩
  ·induction n with
   | zero => rfl
   | succ n ih => simp [List.replicate_succ, ky, bs, ih (by simp)]
  ·have : ∀ n b, ex b (List.replicate n 0) = [] := by
    intro n
    induction n with
    | zero => intro b; rfl
    | succ n ih => intro b; simp [List.replicate_succ, ex, ih]
   rw [this]
 | cons a l ih =>
  obtain ⟨cs, h1, h2, h3⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  obtain ⟨ds, h4, h5, h6⟩ := bump a 0 cs (h1 ▸ h a List.mem_cons_self)
  refine ⟨ds, h4.trans h1, by rw [h5, h2, bs, add_comm], h6.trans ?_⟩
  rw [zero_add]
  exact h3.cons a
lemma qS (t q : List ℕ) (k : ℕ) (hk : t.length < k) : pending t q k = 0 := by
 induction t generalizing q k with
 | nil => simp [pending,aX,show k ≠ 0 by simpa using (Nat.ne_of_gt hk)]
 | cons a t ih =>
  rw [List.length_cons] at hk
  rw [et,ih _ _ (by omega),ih _ _ (by omega)]
  simp
lemma kZ (t q : List ℕ) (h : ∀ x ∈ t, 1 ≤ x) :
  pending t q 0 = b6 (t.map (· - 1) ++ q) := by
 have : aX t 0 = [t.map (· - 1)] := by
  induction t with
  | nil => simp [aX]
  | cons a t ih =>
   have := h a List.mem_cons_self
   rw [aX, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
   simp [show a ≠ 0 by omega]
 simp [pending, this]
lemma sw (t q : List ℕ) : pending t q t.length = b6 (t ++ q) := by
 have h1 : ∀ (t : List ℕ) k, t.length < k → aX t k = [] := by
  intro t
  induction t with
  | nil => intro k h; simp [aX, show k ≠ 0 by simpa using (Nat.ne_of_gt h)]
  | cons a t ih =>
   intro k h
   rw [List.length_cons] at h
   rw [aX, ih _ (by omega), ih _ (by omega)]
   simp
 have : aX t t.length = [t] := by
  induction t with
  | nil => simp [aX]
  | cons a t ih => simp [aX, ih, h1 t (t.length+1) (by omega)]
 simp [pending, this]
lemma go_s (T : ℕ → ℕ) (f Q P s k acc : ℕ) : go T (f+1) Q P s k acc =
  Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ)
   (force (Q%32) fun c => force (k-(s-c)) fun lo => lp (fun t => force (lo+t) fun i =>
     ch c i * go T f (Q/32) (P*32) (s-c) (k-i) (acc+P*(c-i+32*i))) (min c k+1-lo))
   (T (acc+Q*(P*32))) (Nat.beq k s)) (T (acc+Q*P)) (Nat.beq k 0) := rfl
lemma rv {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
 Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)
lemma uX {T : ℕ → ℕ} {M : ℕ} (hT : ∀ l : List ℕ, l.length = M → T (bs l) = b6 l)
  (f : ℕ) : ∀ (cs q : List ℕ) (b k s : ℕ), cs.length < f → k ≤ s → s = (ex (b+1) cs).length →
  s ≤ 31 → s + q.length = M →
  go T f (ky cs) (32^b) s k (bs q) = pending (ex (b+1) cs) q k := by
 induction f with
 | zero => intro cs q b k s h; omega
 | succ f ih =>
  intro cs q b k s hf hk hs h31 hM
  rw [go_s]
  by_cases h0 : k = 0
  ·subst h0
   change T _ = _
   rw [kZ _ _ fun x hx => (Nat.le_add_left 1 b).trans (rZ hx), iY,
    ← hT _ (by have := congrArg List.length (iY b cs)
               rw [List.length_map] at this
               rw [List.length_append, ← this, ← hs, hM]), gm, pa]
   congr 1
   exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))
  rw [rv h0]
  by_cases h1 : k = s
  ·rw [show Nat.beq k s = true by simpa using h1]
   change T _ = _
   rw [h1, hs, sw, ← hT _ (by rw [List.length_append, ← hs, hM]), gm, pa]
   congr 1
   refine (add_comm _ _).trans (congrArg (· + _) ?_)
   ring
  rw [rv h1]
  cases cs with
  | nil => simp [ex] at hs; omega
  | cons c cs =>
   rw [ex, List.length_append, List.length_replicate] at hs
   have hc : c < 32 := by omega
   have hm : ky (c::cs) % 32 = c := by rw [ky]; omega
   have hd : ky (c::cs) / 32 = ky cs := by rw [ky]; omega
   simp only [nw, vg, hm, hd]
   rw [ex, lZ]
   change ∑ t ∈ range (min c k + 1 - (k-(s-c))), ch c (k-(s-c)+t) *
    go T f (ky cs) (32^b*32) (s-c) (k-(k-(s-c)+t))
     (bs q + 32^b*(c-(k-(s-c)+t)+32*(k-(s-c)+t))) = _
   have hz : ∀ i ∈ range (c+1), i ∉ Ico (k-(s-c)) (min c k+1) →
     c.choose i * cw (b+1) c (ex (b+1+1) cs) q k i = 0 := by
    intro i hi hn
    rw [mem_range] at hi
    rw [mem_Ico, not_and_or] at hn
    rw [cw]
    split
    ·rw [qS _ _ _ (by omega), mul_zero]
    ·rw [mul_zero]
   rw [← sum_subset (fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega) hz,
    sum_Ico_eq_sum_range]
   refine sum_congr rfl fun t ht => ?_
   rw [mem_range] at ht
   set i := k-(s-c)+t
   have hi : i ≤ c ∧ i ≤ k ∧ k - i ≤ s - c := by omega
   rw [u0 c hc i (by omega), cw, if_pos ⟨hi.2.1, Or.inl (Nat.succ_ne_zero b)⟩, ← pow_succ]
   congr 1
   rw [← ih cs _ (b+1) (k-i) (s-c) (by simpa using hf) hi.2.2 (by omega) (by omega)
    (by simp [assign]; omega)]
   congr 1
   rw [assign, gm, gm, iX, iX, Nat.add_sub_cancel, pow_succ]
   ring
lemma t8 {h : ℕ → ℕ → ℕ} (f : ℕ) : ∀ (cs : List ℕ) (a : ℕ), cs.length < f → ex a cs ≠ [] →
  (ex a cs).length ≤ 31 → (∀ x ∈ ex a cs, x ≤ 31) →
  (∀ b c ds, ds.length < cs.length → ex b ((c+1)::ds) = ex a cs → h b (ky ((c+1)::ds)) = b6 (ex a cs)) →
  low h f a (ky cs) = b6 (ex a cs) := by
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
  V m (bs l) = b6 l := by
 induction m generalizing l with
 | zero => rw [List.length_eq_zero_iff.mp hl]; exact n8.symm
 | succ m ih =>
  obtain ⟨cs, h1, h2, h3⟩ := digits (m+1) l hx
  rw [← h2, ← hH h3]
  have hle := h3.length_eq.trans hl
  let T := fun K => Bool.rec (motive := fun _ => ℕ) 0 (force K (V m)) (Nat.blt K (Nat.pow 32 m))
  have hT : ∀ l : List ℕ, l.length = m → T (bs l) = b6 l := by
   intro l hl
   change Bool.rec (motive := fun _ => ℕ) 0 (force (bs l) (V m)) (Nat.blt (bs l) (32^m)) = _
   rw [nw]
   by_cases hb : ∀ x ∈ l, x < m
   ·have : bs l < 32^m := by
     cases m with
     | zero => rw [List.length_eq_zero_iff.mp hl]; decide
     | succ m =>
            have : bs l ≤ l.length * 32^m := by
             clear hl
             induction l with
             | nil => simp [bs]
             | cons a l ih' =>
              have h1 := ih' fun x hx => hb x (List.mem_cons_of_mem _ hx)
              have h2 : 32^a ≤ 32^m := Nat.pow_le_pow_right (by decide)
               (Nat.le_of_lt_succ (hb a List.mem_cons_self))
              rw [bs, List.length_cons, add_mul, one_mul]
              omega
            refine this.trans_lt ?_
            rw [hl, pow_succ, mul_comm]
            exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    rw [show Nat.blt (bs l) (32^m) = true by simpa [Nat.blt_eq] using this]
    exact ih (by omega) l hl hb
   ·push Not at hb
    obtain ⟨x, hx, hb⟩ := hb
    rw [r8 hx (hl.trans_le hb)]
    have : 32^m ≤ bs l := by
     clear hl
     induction l with
     | nil => simp at hx
     | cons a l ih' =>
            rw [bs]
            rcases List.mem_cons.mp hx with rfl | hx
            ·exact (Nat.pow_le_pow_right (by decide) hb).trans (Nat.le_add_right _ _)
            ·exact (ih' hx).trans (Nat.le_add_left _ _)
    rw [show Nat.blt (bs l) (32^m) = false by
     rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; omega]
  rw [V_s]
  refine t8 32 cs 0 (by omega) (fun h => by simp [h] at hle) (by omega) (fun x hx' => ?_) ?_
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
   have hw : b6 (ex 0 ((c+1)::ds)) = pending (List.replicate c 0 ++ ex 1 ds) [] 0 := by
    rw [ex, List.replicate_succ, List.cons_append, kU]
    simp [pending]
   rw [hw]
   cases c with
   | zero =>
    change T (ky ds) = _
    rw [List.replicate_zero, List.nil_append, kZ _ _ fun x hx => rZ hx, iY,
     List.append_nil, ← hT, pa, pow_zero, one_mul]
    have := congrArg List.length (iY 0 ds)
    rw [List.length_map] at this
    rw [zero_add] at this hle
    omega
   | succ c =>
    change 0 = _
    rw [List.replicate_succ, List.cons_append, et]
    simp
  | succ b =>
   have h1' : Nat.sub (ky ((c+1)::ds)) 1 = ky (c::ds) := by
    change c+1 + 32 * ky ds - 1 = c + 32 * ky ds
    omega
   change go T 32 (Nat.sub (ky ((c+1)::ds)) 1) (32^b) m (b+1) 0 = _
   have hlen : m = (ex (b+1) (c::ds)).length := by
    rw [ex, List.length_append, List.length_replicate]; omega
   have hds : (c::ds).length < 32 := by rw [List.length_cons]; omega
   rw [h1', ← show bs [] = 0 from rfl, uX hT 32 (c::ds) [] b (b+1) m hds hb hlen
    (by omega) (by simp), ex, ex, List.replicate_succ, List.cons_append, kU]
   simp [pending]
lemma l4 (k : ℕ) (hk : k ≤ 15) : R k = ai (k+k+1) := by
 rw [← lC, ← V_ok (k+k+1) (by omega) _ (by simp)
  fun x hx => by rw [List.eq_of_mem_replicate hx]; omega, iX]
 rfl
end ab.Cnt
namespace ab.d1
open ab.Score ab.Cnt
lemma cG : ai 3 = 2 :=
 (l4 1 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma db : ai 5 = 24 :=
 (l4 2 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma df : ai 7 = 2640 :=
 (l4 3 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma dn : ai 9 = 3230080 :=
 (l4 4 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma cQ : ai 11 = 48251508480 :=
 (l4 5 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma cH : ai 13 = 9307700611292160 :=
 (l4 6 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma eo : ai 15 = 24061983498249428379648 :=
 (l4 7 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma lX : ai 17 = 855847205541481495117975879680 :=
 (l4 8 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma lD : ai 19 = 427102683126284520201657800159366676480 :=
 (l4 9 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
end ab.d1
namespace ab.fy
lemma cG : ai 3 = 2 := d1.cG
lemma db : ai 5 = 24 := d1.db
lemma df : ai 7 = 2640 := d1.df
lemma dn : ai 9 = 3230080 := d1.dn
lemma cQ : ai 11 = 48251508480 := d1.cQ
lemma cH : ai 13 = 9307700611292160 := d1.cH
lemma eo : ai 15 = 24061983498249428379648 := d1.eo
end ab.fy
namespace ab.Score
lemma cG : ai 3 = 2 := fy.cG
lemma db : ai 5 = 24 := fy.db
lemma df : ai 7 = 2640 := fy.df
lemma dn : ai 9 = 3230080 := fy.dn
lemma cQ : ai 11 = 48251508480 := fy.cQ
lemma cH : ai 13 = 9307700611292160 := fy.cH
end ab.Score
namespace ab.ag
noncomputable section
open _root_.ab.Bound
def a4 : ℕ → ℕ
 | 2 => 2
 | 4 => 24
 | 6 => 2640
 | 8 => 3230080
 | 10 => 48251508480
 | 12 => 9307700611292160
 | _ => 0
def pI : ℕ → ℕ
 | 4 => 285
 | 6 => 481
 | 8 => 623
 | 10 => 735
 | 12 => 827
 | 14 => 1038
 | 16 => 1105
 | 18 => 1165
 | _ => 0
def uk (d : ℕ) : Box :=
 ⟨(2*(pI d:ℚ)-1)/2000,(2*(pI d:ℚ)+1)/2000⟩
abbrev gA (d : ℕ) : Prop :=
 (A d (a4 d)).box.narrow (uk d).lo (uk d).hi
lemma row4 : gA 4 := by decide +kernel
lemma row6 : gA 6 := by decide +kernel
lemma row8 : gA 8 := by decide +kernel
lemma uS : gA 10 := by decide +kernel
lemma vj : gA 12 := by decide +kernel
lemma u9 : gA 14 := by decide +kernel
lemma u4 : gA 16 := by decide +kernel
lemma vd : gA 18 := by decide +kernel
lemma uv {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : gA d := by
 obtain ⟨_,_,k,hk⟩ := h
 have : d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
 rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact row4
 ·exact row6
 ·exact row8
 ·exact uS
 ·exact vj
 ·exact u9
 ·exact u4
 ·exact vd
def k8 (d : ℕ) : Bound :=
 ⟨(A d (a4 d)).val,
   if 4 ≤ d ∧ d ≤ 18 ∧ Even d then uk d else (A d (a4 d)).box,
   by
    split
    next h => exact (A d (a4 d)).sound.uQ (uv h)
    next => exact (A d (a4 d)).sound⟩
def aa (d : ℕ) := Bound.times (1/(d:ℚ)) (k8 d)
def BB (d : ℕ) := Bound.minus (Bound.times (-1) (L d (a4 d))) (aa d)
def bb (d : ℕ) := Bound.times (1/(d:ℚ)) (BB d)
def PP (d : ℕ) := P d (a4 d)
def rr (d : ℕ) := Bound.times (1/((d:ℚ)-1)) (Bound.plus (Bound.minus (G d) (PP d)) (bb d))
lemma tS {d : ℕ} (hd : 0 < d) : (aa d).val = (a d (a4 d)).val := by
 change (↑((1:ℚ)/d):ℝ) * ((↑(d:ℚ):ℝ) * (a d (a4 d)).val) = _
 push_cast
 field_simp
lemma tJ {d : ℕ} (hd : 0 < d) : (BB d).val = (B d (a4 d)).val := by
 change (↑(-1:ℚ):ℝ) * (L d (a4 d)).val - (aa d).val = _
 rw [tS hd]
 change _ - ((↑(-1:ℚ):ℝ) * (L d (a4 d)).val -
  (↑(d:ℚ):ℝ) * (b d (a4 d)).val) = (↑(d:ℚ):ℝ) * (b d (a4 d)).val
 ring
lemma tK {d : ℕ} (hd : 0 < d) : (bb d).val = (b d (a4 d)).val := by
 change (↑((1:ℚ)/d):ℝ)*(BB d).val = _
 rw [tJ hd]
 change _ * ((↑(d:ℚ):ℝ) * (b d (a4 d)).val) = _
 push_cast
 field_simp
lemma u6 {d : ℕ} (hd : 0 < d) : (rr d).val = (r d).val := by
 change (↑((1:ℚ)/((d:ℚ)-1)):ℝ) * ((G d).val - (PP d).val + (bb d).val) = _
 rw [tK hd]
 simp only [r, b, PP, Bound.times, Bound.minus]
 ring
end
end ab.ag
noncomputable section
open Real
namespace ab
namespace aM
def dy (s : ℝ) :=
 s^2/2 + 3*(1-s)^2/4 + √2*(1/π+1/2)*s*(1-s)
lemma i7 : (23:ℝ)/80 < log (4/3) := by
 rw [log_div (by norm_num) (by norm_num), log_four_eq]
 linarith [log_two_gt_d9, log_three_lt_d9]
lemma jH : √2*(1/π+1/2) ≤ 139/120 := by
 have h : √(2:ℝ) ≤ 99/70 := by
  rw [sqrt_le_left (by norm_num)]; norm_num
 have hp : 1/π ≤ (50:ℝ)/157 := by
  rw [div_le_iff₀ pi_pos]
  linarith [pi_gt_d2]
 calc
  _ ≤ (99:ℝ)/70*(50/157+1/2) := by gcongr
  _ ≤ _ := by norm_num
lemma mF {s : ℝ} (h : 0 ≤ s) (hu : s ≤ 1/3) : 0 < dy s := by
 have hs : 0 < 1-s := by linarith
 unfold dy
 positivity
lemma kk {s : ℝ} (h : 0 ≤ s) (hu : s ≤ 1/3) :
  dy s ≤ (3/4) * ((1-2*s/9)/(1+2*s/9)) := by
 have hv : 0 ≤ 1-s := by linarith
 have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right jH h) hv
 calc
  _ ≤ s^2/2 + 3*(1-s)^2/4 + (139:ℝ)/120*s*(1-s) := add_le_add le_rfl hh
  _ ≤ _ := by
   rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 1+2*s/9)]
   have hp : 0 ≤ 9-17*s-22*s^2 := by nlinarith
   linarith only [mul_nonneg h hp]
lemma kp {s : ℝ} (h : 0 ≤ s) (hu : s ≤ 1/3) :
  log (4/3) + 4*s/9 ≤ -log (dy s) := by
 have ha : 0 < 1-2*s/9 := by linarith
 have hb : 0 < 1+2*s/9 := by linarith
 have hm := log_le_log (mF h hu) (kk h hu)
 rw [log_mul (by norm_num) (div_pos ha hb).ne', log_div ha.ne' hb.ne',
   log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0)] at hm
 have ho := aJ.pT (t:=2*s/9) (by positivity) (by linarith)
 rw [aJ.odds] at ho
 rw [log_div (by norm_num) (by norm_num)]
 linarith
lemma nP {s : ℝ} (_h : 0 ≤ s) (hu : s ≤ 1/3) :
  log (4/3) + s/3 ≤ log (2 / (1 + (1-s)/2)) := by
 have he : 0 < 1-s/3 := by linarith
 have hw := log_le_sub_one_of_pos he
 have hm : (2:ℝ) / (1+(1-s)/2) = (4/3)/(1-s/3) := by
  have hb : 0 < 1+(1-s)/2 := by linarith
  field_simp
  ring
 rw [hm,log_div (by norm_num) he.ne']
 linarith
lemma qm {a b r s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/3)
  (ha : r ≤ a) (hb : s/9 ≤ a)
  (hx : 2*a+b-r ≤ 23/80) (hy : 2*(a+b-r) ≤ 23/80+4*s/9) :
  max (a+b) (2*a+b-r) < log (4/3) ∧
  a+2*(b-r) < log (2/(1+(1-s)/2)) ∧
  2*(a+b-r) < -log (dy s) := by
 refine ⟨max_lt ?_ ?_, ?_, ?_⟩
 ·linarith [i7]
 ·exact lt_of_le_of_lt hx i7
 ·linarith [nP hs hu,i7]
 ·linarith [kp hs hu,i7]
end aM
end ab
end
namespace ab.ag
noncomputable section
open _root_.ab.Bound
def delta (d : ℕ) : Bound := Bound.minus (bb (d-2)) (bb d)
abbrev separated (x y : Bound) := x.box.hi < y.box.lo
def k1 (x y : Bound) := x.val < y.val
abbrev pe (R : Bound → Bound → Prop) (d : ℕ) :=
 R (aQ 0) (bb d) ∧
 R (Bound.plus (bb d) (rr d)) (Bound.plus (bb (d-2)) (rr (d-2))) ∧
 R (Bound.minus (Bound.times (-2) C) (dv (h d))) (Bound.times ((d:ℚ)-1) (bb (d-2))) ∧
 R (Bound.times (3/2) (k8 d)) (Bound.times ((d:ℚ)^2) (delta d)) ∧
 R (aQ (7/12)) (Bound.times (d:ℚ) (Bound.minus (Bound.minus (Bound.plus (bb (d-2)) (Bound.times (1/2) (delta d))) (rr d)) (Bound.times (1/2) (aa d)))) ∧
 R (aQ (4/9)) (Bound.times (d:ℚ) (Bound.minus (Bound.plus (bb (d-2)) (delta d)) (aa d))) ∧
 R (Bound.minus (X d) (aQ (153/100))) (Bound.times ((d:ℚ)^2 / 2) (Bound.minus (PP (d-2)) (PP d))) ∧
 R (rr d) (aa d) ∧
 R (aQ (1/(9*((d:ℚ)-1)))) (aa d) ∧
 R (Bound.minus (Bound.plus (Bound.times (2:ℚ) (aa d)) (bb d)) (rr d)) (aQ (23/80)) ∧
 R (Bound.times (2:ℚ) (Bound.minus (Bound.plus (aa d) (bb d)) (rr d))) (aQ (23/80 + 4/(9*((d:ℚ)-1)))) ∧
 R (aQ (7/12)) (Bound.plus (Bound.minus (BB d) (k8 d)) (Bound.times (d:ℚ) (rr d))) ∧
 R (Bound.times (2:ℚ) (PP d)) (BB d)
abbrev cross (d : ℕ) : Prop :=
 let t : ℚ := 7/(12*(d:ℚ))
 0 < I d ∧ ((1-z d)*(I d)^2 < (1+t+t^2/2)^2)
abbrev eN (d : ℕ) := pe separated d ∧ cross d
lemma vf : eN 4 := by decide +kernel
lemma u8 : eN 6 := by decide +kernel
lemma vc : eN 8 := by decide +kernel
lemma t5 : eN 10 := by decide +kernel
lemma t6 : eN 12 := by decide +kernel
lemma uL : eN 14 := by decide +kernel
lemma ud : eN 16 := by decide +kernel
lemma uF : eN 18 := by decide +kernel
lemma nQ {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : eN d := by
 obtain ⟨_,_,k,hk⟩ := h
 have : d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
 rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact vf
 ·exact u8
 ·exact vc
 ·exact t5
 ·exact t6
 ·exact uL
 ·exact ud
 ·exact uF
lemma checked {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : pe k1 d := by
 obtain ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩ := (nQ h).1
 exact ⟨lt a,lt b,lt c,lt e,lt f,lt g,lt i,lt j,lt k,lt l,lt m,lt n,lt p⟩
end
end ab.ag
namespace ab
open Real
namespace aM
lemma rg {d z I : ℝ} (hd : 0 < d) (hz : z < 1) (hI : 0 < I)
  (h : (1-z) * I^2 < (1+7/(12*d)+(7/(12*d))^2/2)^2) :
  d * log (√(1-z)*I) < 7/12 := by
 have hp : 0 < 1-z := by linarith
 have ht : 0 ≤ 7/(12*d) := by positivity
 have hc : (√(1-z)*I)^2 < (1+7/(12*d)+(7/(12*d))^2/2)^2 := by
  rwa [mul_pow,sq_sqrt hp.le]
 have hl : √(1-z)*I < 1+7/(12*d)+(7/(12*d))^2/2 := by
  by_contra! hn
  exact hc.not_ge (by gcongr)
 rw [mul_comm,← lt_div_iff₀ hd,show (7:ℝ)/12/d = 7/(12*d) by ring]
 exact (Real.log_lt_iff_lt_exp (by positivity)).mpr
  (hl.trans_le (quadratic_le_exp_of_nonneg ht))
lemma jk {d A B r L h M a b : ℝ}
  (hd : 0 < d) (hA : A = d*a) (hB : B = d*b)
  (ha : a = -L-d*b) (hs : 7/12 < B-A+d*r)
  (hm : d*M < 7/12) :
  -h - M + d*r > 2*a + d*b + (L-h-b+r*(d-1)) := by
 have hg : M < b-a+r := by
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith
 linarith
end aM
namespace ag
def M (d : ℕ) : ℝ := √(1 - (z d : ℝ)) * (I d : ℝ)
lemma jn {d : ℕ} (hd : 4 ≤ d) (hp : cross d) :
  (d:ℝ)*log (M d) < 7/12 := by
 have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
 have hz : (z d:ℝ) < 1 := by
  unfold z
  push_cast
  rw [div_lt_iff₀ (by linarith : (0:ℝ) < 2*(d-1:ℝ))]
  linarith
 change 0 < I d ∧ (1-z d)*(I d)^2 < (1+7/(12*d:ℚ)+(7/(12*d:ℚ))^2/2)^2 at hp
 apply aM.rg (by linarith) hz
 ·exact_mod_cast hp.1
 ·have hx := (Rat.cast_lt (K:=ℝ)).mpr hp.2
  push_cast at hx
  exact hx
lemma ln {d : ℕ} (hd : 4 ≤ d ∧ d ≤ 18 ∧ Even d) :
  (d:ℝ)*log (M d) < 7/12 := jn hd.1 (nQ hd).2
end ag
end ab
namespace ab.ag
open Score Real _root_.ab.Bound
noncomputable section
lemma hN {d : ℕ} (h : 2 ≤ d ∧ d ≤ 12 ∧ Even d) :
  a4 d = ai (d+1) := by
 obtain ⟨_,_,k,hk⟩ := h
 have : d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 := by omega
 rcases this with rfl|rfl|rfl|rfl|rfl|rfl
 ·exact cG.symm
 ·exact db.symm
 ·exact df.symm
 ·exact dn.symm
 ·exact cQ.symm
 ·exact cH.symm
def cI (d : ℕ) : ℝ :=
 log ((ai (d+1) : ℝ)/2^(d/2*(d+1))) / (d+1:ℝ)
def kt (d : ℕ) : ℝ :=
 let m := (d:ℝ)+1
 if d ≤ 12 then cI d else
  (log m + log (π/2)/2 - 1/2)/m + 1/(8*m^2) - log (π/2)/2 - log m/2
def ah (d : ℕ) : ℝ := kt d - log (h d : ℝ)
def aS (d : ℕ) : ℝ := - log (prod d : ℝ) / 2
def beta (d : ℕ) : ℝ := ah d - aS d / d
def alpha (d : ℕ) : ℝ := - kt d - d * beta d
def ao (d : ℕ) : ℝ := (log (2*((d:ℝ)-1)/d)/2 - aS d / d) / ((d:ℝ)-1)
def f2 (d : ℕ) : ℝ := beta (d-2) - beta d
lemma oS {d : ℕ} (h : 2 ≤ d ∧ Even d) : (L d (a4 d)).val = kt d := by
 unfold L kt
 dsimp only
 split
 next hd =>
  rw [hN ⟨h.1,hd,h.2⟩]
  simp only [times,dv,cI,sT]
  push_cast
  ring
 next =>
  simp only [times,plus,minus,aQ,dv,C]
  push_cast
  ring
lemma T_eq (d : ℕ) : (T d).val = aS d := by
 simp only [T,times,dv,aS]
 push_cast
 ring
lemma ts {d : ℕ} (h : 2 ≤ d ∧ Even d) : (PP d).val = ah d := by
 simp only [PP,P,minus,dv,ah,oS h]
lemma l0 {d : ℕ} (h : 2 ≤ d ∧ Even d) : (b d (a4 d)).val = beta d := by
 change (PP d).val - (↑((1:ℚ)/d) : ℝ)*(T d).val = _
 rw [ts h,T_eq,beta]
 push_cast
 ring
lemma c4 {d : ℕ} (h : 2 ≤ d ∧ Even d) : (bb d).val = beta d :=
 (tK (by omega)).trans (l0 h)
lemma jC {d : ℕ} (h : 2 ≤ d ∧ Even d) : (a d (a4 d)).val = alpha d := by
 simp only [a,minus,times,oS h,l0 h,alpha]
 push_cast
 ring
lemma cX {d : ℕ} (h : 2 ≤ d ∧ Even d) : (aa d).val = alpha d :=
 (tS (by omega)).trans (jC h)
lemma rz {d : ℕ} (h : 2 ≤ d ∧ Even d) : (k8 d).val = d*alpha d := by
 change (↑(d:ℚ):ℝ) * (a d (a4 d)).val = _
 rw [jC h]
 push_cast
 rfl
lemma se {d : ℕ} (h : 2 ≤ d ∧ Even d) : (BB d).val = d*beta d := by
 rw [tJ (by omega : 0 < d)]
 change (↑(d:ℚ):ℝ) * (b d (a4 d)).val = _
 rw [l0 h]
 push_cast
 rfl
lemma n5 {d : ℕ} (h : 2 ≤ d) : (rr d).val = ao d := by
 rw [u6 (by omega : 0 < d)]
 simp only [r,times,minus,G,dv,ao,T_eq]
 push_cast
 ring
end
end ab.ag
namespace ab.Binomial
open Finset Real ag
def E (m j : ℕ) : ℝ :=
 (2*m:ℝ) * ((2*m:ℝ) * (c (m-j)/c m-1) - j)
@[simp] lemma E_zero (m : ℕ) : E m 0 = 0 := by
 simp [E, div_self (cU m).ne']
lemma den_pos {m j : ℕ} (h : j < m) :
  0 < 2*(m:ℝ)-2*j-1 := by
 have hp : (j:ℝ)+1 ≤ m := by exact_mod_cast h
 linarith
lemma pC {m j : ℕ} (h : j < m) :
  E m (j+1) = E m j + ((2*m:ℝ)*(3*j+1)+E m j)/(2*m-2*j-1:ℝ) := by
 have he := dP (m-(j+1))
 rw [show m-(j+1)+1 = m-j by omega, Nat.cast_sub h,Nat.cast_succ] at he
 have hp := den_pos h
 have hc := cU m
 rw [add_comm (E m j), ← sub_eq_iff_eq_add,eq_div_iff hp.ne']
 unfold E
 push_cast
 field_simp
 linear_combination -2*(m:ℝ)^2 * he
lemma np {m j : ℕ} (h : j ≤ m) : 0 ≤ E m j := by
 induction j with
 | zero => simp
 | succ j ih =>
  have h1 := ih (by omega)
  have h2 := den_pos h
  rw [pC h]
  positivity
lemma tY {m n j : ℕ} (hm : j ≤ m) (hn : m ≤ n) : E n j ≤ E m j := by
 induction j with
 | zero => simp
 | succ j ih =>
  have h1 := ih (by omega)
  have h2 := np (show j ≤ m by omega)
  have h3 : (m:ℝ) ≤ n := by exact_mod_cast hn
  rw [pC (hm.trans hn),pC hm]
  refine add_le_add h1 ((div_le_div_iff₀ (den_pos (hm.trans hn)) (den_pos hm)).mpr ?_)
  have h4 : 0 ≤ (2*(j:ℝ)+1)*(3*j+1)+E m j := by positivity
  linarith only [mul_nonneg (sub_nonneg.mpr h3) h4,
   mul_nonneg (sub_nonneg.mpr h1) (den_pos hm).le]
lemma diagonal (j : ℕ) : c j * E j j ≤ 4*(j:ℝ)^2 := by
 have hp := cU j
 unfold E
 rw [Nat.sub_self,sJ]
 field_simp
 nlinarith [mul_nonneg (sq_nonneg (j:ℝ)) hp.le]
def tail (n : ℕ) : ℝ := 8*((n:ℝ)^2+2*n+3)/2^n
lemma qu (n : ℕ) :
  tail n = 4*(n:ℝ)^2/2^n + tail (n+1) := by
 unfold tail
 rw [pow_succ]
 push_cast
 ring
lemma r0 (n : ℕ) : 0 < tail n := by
 unfold tail
 positivity
def mass (m j : ℕ) : ℝ := c j * E m j / 2^j
lemma kX {m n j : ℕ} (hm : j ≤ m) (hn : m ≤ n) : mass n j ≤ mass m j :=
 div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left (tY hm hn) (cU j).le) (by positivity)
lemma qR {m j : ℕ} (h : j ≤ m) :
  mass m j ≤ tail j - tail (j+1) := by
 rw [qu j,add_sub_cancel_right]
 exact (kX le_rfl h).trans (div_le_div_of_nonneg_right (diagonal _) (by positivity))
lemma iT (m : ℕ) :
  (∑ j ∈ range (m+1+1), mass (m+1) j) + tail (m+1+1) ≤
  (∑ j ∈ range (m+1), mass m j) + tail (m+1) := by
 rw [sum_range_succ,add_assoc]
 apply add_le_add
 ·exact sum_le_sum fun j hj => kX (Nat.le_of_lt_succ (mem_range.mp hj)) (by omega)
 ·exact le_sub_iff_add_le.mp (qR le_rfl)
end ab.Binomial
namespace ab.Binomial
open Finset Real ag
lemma f8 (n : ℕ) (f : ℕ → ℚ) :
  (((List.range n).map f).sum : ℚ) = ∑ j ∈ range n, f j := by
 induction n with
 | zero => simp
 | succ n ih => simp [List.range_succ,sum_range_succ,ih]
def rX (m j : ℕ) : ℚ :=
 h (2*j) * ((2*m:ℚ) * ((2*m:ℚ) * (h (2*(m-j))/h (2*m)-1) - j)) / 2^j
lemma p9 (m j : ℕ) : (rX m j : ℝ) = mass m j := by
 simp only [rX, mass, c, E]
 push_cast
 rfl
lemma pA :
  ((((List.range 12).map (rX 11)).sum : ℚ) + 171/512) < 4 := by decide +kernel
lemma nv : (∑ j ∈ range (11+1), mass 11 j) + tail (11+1) < 4 := by
 have h := (Rat.cast_lt (K:=ℝ)).mpr pA
 rw [f8] at h
 push_cast at h
 simp only [p9] at h
 rw [show tail (11+1) = 171/512 by norm_num [tail]]
 exact h
lemma four {m : ℕ} (hm : 11 ≤ m) :
  (∑ j ∈ range (m+1), mass m j) < 4 := by
 have h : (∑ j ∈ range (m+1), mass m j) + tail (m+1) < 4 := by
  induction m,hm using Nat.le_induction with
  | base => exact nv
  | succ m _ ih => exact (iT m).trans_lt ih
 exact lt_trans (lt_add_of_pos_right _ (r0 _)) h
lemma polynomial (m : ℕ) (x : ℝ) (hx : x = z (2*m)) :
  (I (2*m) : ℝ) = ∑ j ∈ range (m+1), c j * (c (m-j)/c m) * x^j := by
 rw [I,Nat.mul_div_cancel_left m (by decide : 0 < 2),f8,hx]
 push_cast
 rw [div_eq_mul_inv,sum_mul]
 apply sum_congr rfl
 intro j _
 rw [← Nat.mul_sub_left_distrib]
 unfold c
 ring
end ab.Binomial
namespace ab.Binomial
open Finset Real ag
lemma n2 {m j : ℕ} (hj : j ≤ m) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
  c j * E m j * x^j ≤ 2*x*mass m j := by
 have hm : 0 ≤ c j * E m j := mul_nonneg (cU _).le (np hj)
 cases j with
 | zero => simp [mass]
 | succ j =>
  have he : (2*x)^(j+1) ≤ 2*x := by
   rw [pow_succ']
   exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  rw [mul_pow] at he
  unfold mass
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hm]
lemma uD (m : ℕ) (x : ℝ) (hx : x = z (2*m)) :
  (2*m:ℝ)^2 * (I (2*m) : ℝ) =
  (2*m:ℝ)^2 * S m x + (2*m:ℝ) * J m x +
    ∑ j ∈ range (m+1), c j * E m j * x^j := by
 rw [polynomial m x hx, S,J,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
 apply sum_congr rfl
 intro j _
 unfold E
 ring
lemma q1 {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
  √(1-x)*(2*x*4) < 17/6 := by
 have hh : (√(1-x)*(2*x*4))^2 ≤ 8 := by
  rw [mul_pow,sq_sqrt (by linarith)]
  linarith only [mul_nonneg hx (sq_nonneg (1-2*x)), hu]
 nlinarith
lemma uniform (m : ℕ) (hm : 11 ≤ m) :
  ((2*m:ℕ):ℝ) * log (M (2*m)) < 7/12 := by
 let d : ℝ := 2*m
 let x : ℝ := z (2*m)
 have hd : 22 ≤ d := by unfold d; exact_mod_cast (by omega : 22 ≤ 2*m)
 have hd0 : 0 < d := by linarith
 have hx : x = (d-2)/(2*(d-1)) := by
  unfold x z d
  push_cast
  rfl
 have hk : 0 < 2*(d-1) := by linarith
 have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (by linarith) hk.le
 have hx' : x ≤ 1/2 := by rw [hx,div_le_iff₀ hk]; linarith
 have hx1 : x < 1 := by linarith
 have hx2 : 0 < 1-x := by linarith
 have hratio : d*(x/(2*(1-x))) = d/2-1 := by
  have hh : x * (2*(d-1)) = d-2 := (div_eq_iff hk.ne').mp hx.symm |>.symm
  rw [← mul_div_assoc,div_eq_iff (by positivity)]
  linarith
 have he : (∑ j ∈ range (m+1), c j * E m j * x^j) ≤ 2*x*4 := by
  calc
   _ ≤ ∑ j ∈ range (m+1), 2*x*mass m j :=
    sum_le_sum fun j hj => n2 (Nat.le_of_lt_succ (mem_range.mp hj)) hx0 hx'
   _ ≤ _ := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (four hm).le (by positivity)
 have hi : 0 < (I (2*m) : ℝ) := by
  rw [polynomial m x rfl]
  apply sum_pos'
  ·intro j _
   exact mul_nonneg (mul_nonneg (cU _).le (div_nonneg (cU _).le (cU _).le))
    (pow_nonneg hx0 _)
  ·refine ⟨0,by simp,?_⟩
   simp [div_self (cU m).ne']
 have hv : M (2*m) = √(1-x)*(I (2*m) : ℝ) := rfl
 have hp : 0 < M (2*m) := by rw [hv]; positivity
 have hj : d^2 * M (2*m) < d^2 + (d/2 - 1) + 17/6 := by
  rw [hv, ← hratio]
  change (2*m:ℝ)^2 * (√(1-x)*(I (2*m) : ℝ)) < _
  rw [mul_left_comm,uD m x rfl]
  have hS := mul_le_mul_of_nonneg_left (normalized m hx0 hx1) (sq_nonneg d)
  have hJ := mul_le_mul_of_nonneg_left (moment m hx0 hx1) hd0.le
  have hE := (mul_le_mul_of_nonneg_left he (sqrt_nonneg (1-x))).trans_lt (q1 hx0 hx')
  unfold d at *
  linarith only [hS,hJ,hE]
 rw [show ((2*m:ℕ):ℝ) = d by unfold d; push_cast; rfl]
 apply lt_of_mul_lt_mul_left _ hd0.le
 linarith only [hj,hd,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (sq_nonneg d)]
end ab.Binomial
namespace ab.ag
lemma jh : cross 20 := by decide +kernel
lemma nJ {d : ℕ} (hd : 4 ≤ d) (he : Even d) :
  (d:ℝ) * Real.log (M d) < 7/12 := by
 by_cases h1 : d ≤ 18
 ·exact ln ⟨hd,h1,he⟩
 by_cases h2 : d = 20
 ·subst d
  exact jn (by decide) jh
 obtain ⟨m,h⟩ := he
 rw [show d = 2*m by omega]
 exact Binomial.uniform m (by omega)
end ab.ag
namespace ab.ag
open Real
open _root_.ab.Bound
structure dw (d : ℕ) : Prop where
 pos : 0 < beta d
 fall : beta d + ao d < beta (d-2) + ao (d-2)
 gQ : -2 * (log (π/2)/2) - log (ag.h d:ℝ) < ((d:ℝ)-1)*beta (d-2)
 diff : 3/2 * (d*alpha d) < (d:ℝ)^2 * f2 d
 second : 7/12 < (d:ℝ)*(beta (d-2) + 1/2*f2 d - ao d - 1/2*alpha d)
 rO : 4/9 < (d:ℝ)*(beta (d-2) + f2 d - alpha d)
 fU : log (d:ℝ) - 153/100 < (d:ℝ)^2/2 * (ah (d-2) - ah d)
 order : ao d < alpha d
 scale : 1/(9*((d:ℝ)-1)) < alpha d
 pair : 2*alpha d + beta d - ao d < 23/80
 mix : 2*(alpha d + beta d - ao d) < 23/80 + 4/(9*((d:ℝ)-1))
 vk : 7/12 < (d:ℝ)*beta d - d*alpha d + d*ao d
 tM : 2*ah d < d*beta d
lemma bj {d : ℕ} (hd : 4 ≤ d) (he : Even d) : 2 ≤ d-2 ∧ Even (d-2) := by
 obtain ⟨k,hk⟩ := he
 exact ⟨by omega, k-1,by omega⟩
lemma l2 {d : ℕ} (hd : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : dw d := by
 have ha : 2 ≤ d ∧ Even d := ⟨by omega,hd.2.2⟩
 have hp := bj hd.1 hd.2.2
 have hh := checked hd
 simp only [pe,k1,delta,minus,plus,times,aQ,dv,C,X,
  cX ha,c4 ha,c4 hp,n5 ha.1,n5 hp.1,
  rz ha,se ha,ts ha,ts hp] at hh
 push_cast at hh
 obtain ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩ := hh
 exact ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩
lemma dw.pairs {d : ℕ} (h : dw d) (hd : 4 ≤ d) :
  max (alpha d + beta d) (2*alpha d + beta d - ao d) < log (4/3) ∧
  alpha d + 2*(beta d - ao d) < log (2/(1+(z d:ℝ))) ∧
  2*(alpha d + beta d - ao d) < -log (aM.dy (1/((d:ℝ)-1))) := by
 have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
 have hu : 0 < (d:ℝ) - 1 := by linarith
 have hz : (z d:ℝ) = (1-1/((d:ℝ)-1))/2 := by
  unfold z
  push_cast
  field_simp
  ring
 rw [hz]
 refine aM.qm (by positivity) ?_ h.order.le ?_ h.pair.le ?_
 ·rw [div_le_iff₀ hu]; linarith
 ·rw [show (1:ℝ)/((d:ℝ)-1)/9 = 1/(9*((d:ℝ)-1)) by field_simp]
  exact h.scale.le
 ·rw [show 4*(1/((d:ℝ)-1))/9 = 4/(9*((d:ℝ)-1)) by field_simp]
  exact h.mix.le
lemma dw.jk {d : ℕ} (h : dw d) (hd : 4 ≤ d) (he : Even d) :
  -log (ag.h d:ℝ) - log (M d) - log (2*((d:ℝ)-1)/d)/2 + d*ao d >
   2*alpha d + d*beta d := by
 have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
 have hu : 0 < (d:ℝ) - 1 := by linarith
 have hv := aM.jk (d:=(d:ℝ)) (L:=kt d) (h:=log (ag.h d:ℝ))
  (a:=alpha d) (b:=beta d) (by linarith) rfl rfl rfl h.vk (nJ hd he)
 have hi : kt d - log (ag.h d:ℝ) - beta d + ao d*((d:ℝ)-1) =
   log (2*((d:ℝ)-1)/d)/2 := by
  rw [ao,div_mul_cancel₀ _ hu.ne',beta,ah]
  ring
 rw [hi] at hv
 linarith only [hv]
lemma at_two :
  alpha 2 = 0 ∧ ao 2 = 0 ∧ beta 2 = log 2/3 ∧ ah 2 = log 2/3 := by
 have hg : prod 2 = 1 := by decide +kernel
 have hh : h 2 = 1/2 := by decide +kernel
 have hl : kt 2 = -(2*log 2)/3 := by
  change log ((ai 3:ℝ)/2^3)/((2:ℕ)+1:ℝ) = _
  rw [Score.cG]
  push_cast
  rw [log_div (by norm_num) (by norm_num), log_pow]
  push_cast
  ring
 have hp : ah 2 = log 2/3 := by
  rw [ah,hh,hl]
  push_cast
  rw [one_div,log_inv]
  ring
 have ht : aS 2 = 0 := by simp [aS,hg]
 simp only [alpha,beta,ao,hp,ht,hl]
 norm_num
 ring
lemma dw.nonneg {d : ℕ} (h : dw d) (hd : 4 ≤ d) :
  0 < alpha d ∧ 0 < f2 d := by
 have hl : (4:ℝ) ≤ d := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have h1 := lt_trans (by positivity) h.scale
 exact ⟨h1,pos_of_mul_pos_right (lt_trans (by positivity) h.diff) (sq_nonneg _)⟩
end ab.ag
namespace ab.ag
noncomputable section
open Real
open _root_.ab.Bound
def q8 (n : ℕ) : ℚ :=
 ((List.range n).map fun i : ℕ => 1/((i:ℚ)+1)).sum
abbrev gV (d : ℕ) : Prop :=
 separated (aQ (1/4)) (Bound.minus (mE d) (k8 d)) ∧
 separated (Bound.minus (mE d) (k8 d)) (aQ (1/3)) ∧
 separated (rI d) (BB d) ∧ separated (BB d) (rH d) ∧
 separated (aa d) (aQ (7/100)) ∧ separated (Bound.times (6:ℚ) (bb d)) (aQ (57/100))
lemma uI : gV 16 := by decide +kernel
lemma t9 : gV 18 := by decide +kernel
structure aq (d : ℕ) : Prop where
 AV : 1/4 < log d/2 - d*alpha d
 VA : log d/2 - d*alpha d < 1/3
 lower : log d/2+log (π/2)/2-(3*log d-2)/(2*d) < d*beta d
 upper : d*beta d < log d/2 + log (π/2)/2
lemma boundary {d : ℕ} (hd : d = 16 ∨ d = 18) :
  aq d ∧ alpha d < 7/100 ∧ 6*beta d < 57/100 := by
 have ha : 2 ≤ d ∧ Even d := by rcases hd with rfl|rfl <;> decide
 have h : gV d := by rcases hd with rfl|rfl; exact uI; exact t9
 obtain ⟨a,b,c,e,f,g⟩ := h
 have ru := And.intro (Bound.lt a) (And.intro (Bound.lt b) (And.intro (Bound.lt c)
  (And.intro (Bound.lt e) (And.intro (Bound.lt f) (Bound.lt g)))))
 simp only [rI,rH,mE,X,dv,C,times,minus,plus,aQ,cX ha,c4 ha,
  rz ha,se ha] at ru
 push_cast at ru
 obtain ⟨a1,a2,b1,b2,f1,g1⟩ := ru
 refine ⟨⟨by linarith only [a1],by linarith only [a2],?_,by linarith only [b2]⟩,f1,g1⟩
 rw [div_eq_mul_one_div (3*log (d:ℝ)-2)]
 linarith only [b1]
end
end ab.ag
namespace ab.aM
open Real ag
lemma dH {x : ℝ} (h : 1 ≤ x) : log x ≤ (x-1/x)/2 := by
 have h0 := aJ.aD (f:=fun y => (y-y⁻¹)/2-log y) h (by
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
lemma qg {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) :
  log (1+y) ≤ y/(1+y/3) := by
 refine (dH (by linarith : 1 ≤ 1+y)).trans ?_
 field_simp
 nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hu)]
lemma om {d : ℝ} (hd : 4 ≤ d) : d/2 * log (d/(d-1)) ≤ 7/12 := by
 have h0 : 0 < d-1 := by linarith
 have h1 : 1 ≤ d/(d-1) := by rw [le_div_iff₀ h0]; linarith
 have hp : 0 < d := by linarith
 refine (mul_le_mul_of_nonneg_left (dH h1) (by positivity : 0 ≤ d/2)).trans ?_
 calc
  _ = 1/2 + 1/(4*(d-1)) := by field_simp; ring
  _ ≤ 7/12 := by field_simp; linarith
lemma rb {D : ℝ} (hd : 3 ≤ D) :
  (D+1)/2*log (1+5*D/(6*D^2+7*D-12)) < 4/9 := by
 have hp : 0 < D := by linarith
 have hq : 0 < 6*D^2+7*D-12 := by nlinarith
 have h1 : 5*D/(6*D^2+7*D-12) ≤ 1 := by rw [div_le_iff₀ hq]; nlinarith
 have hr := qg (by positivity) h1
 refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (D+1)/2)) ?_
 rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
 field_simp
 have hh : 0 < D*(D*6+7)-12 := by nlinarith
 field_simp
 nlinarith
lemma ie {d : ℕ} (hd : 4 ≤ d) (h : dw d) :
  (alpha d - f2 d)/2 < beta (d-2)-ao d-log ((d:ℝ)/(d-1:ℝ))/2 := by
 have h1 : 4 ≤ (d:ℝ) := by exact_mod_cast hd
 apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (d:ℝ))
 linarith only [om h1,h.second]
lemma tV {d : ℕ} (hd : 4 ≤ d) (h : dw d) :
  alpha d < ((d:ℝ)-1)*f2 d := by
 have h1 : 4 ≤ (d:ℝ) := by exact_mod_cast hd
 obtain ⟨ha,hg⟩ := h.nonneg hd
 apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (d:ℝ))
 linarith only [h.diff, mul_nonneg hg.le
  (show 0 ≤ (d:ℝ)^2 - 3*d by nlinarith)]
lemma m7 {d : ℕ} (hd : 4 ≤ d) (h : dw d) :
  0 < -alpha d + f2 d + beta (d-2) - 4/(9*(d:ℝ)) := by
 have h1 : 4 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 rw [sub_pos,div_lt_iff₀ (by positivity)]
 linarith only [h.rO]
end ab.aM
namespace ab.Harmonic
open Real Finset ag
def H (D : ℕ) : ℝ := ∑ i ∈ range D, 1/((i:ℝ)+1)
def Q (D : ℕ) : ℝ := ∑ i ∈ range D, 1/((i:ℝ)+1)^2
def bw (D : ℕ) : ℝ := H D - log ((D:ℝ)+1) + 1/(2*(D+1:ℝ))
def jl (D : ℕ) : ℝ := bw D + 1/(8*((D:ℝ)+1)^2)
lemma uP (D : ℕ) : H D = (q8 D:ℝ) := by
 rw [q8,Binomial.f8,H]
 push_cast
 rfl
lemma rm (D : ℕ) : H (D+1) = H D + 1/((D:ℝ)+1) := by
 rw [H,H,sum_range_succ]
lemma ve (D : ℕ) : Q (D+1) = Q D + 1/((D:ℝ)+1)^2 := by
 rw [Q,Q,sum_range_succ]
lemma fS {u : ℝ} (hu : 0 < u) :
  0 ≤ 1/u - log ((u+1)/u) + 1/(2*(u+1)) - 1/(2*u) ∧
  1/u - log ((u+1)/u) + 1/(2*(u+1)) - 1/(2*u) ≤ 1/(8*u^2) - 1/(8*(u+1)^2) := by
 have hr : 1 ≤ (u+1)/u := by rw [le_div_iff₀ hu]; linarith
 have ha := aM.dH hr
 have hb := aJ.lower hr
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
lemma sL : Monotone bw := by
 apply monotone_nat_of_le_succ
 intro D
 have h := (fS (by positivity : 0 < (D:ℝ)+1)).1
 rw [log_div (by positivity) (by positivity)] at h
 rw [bw,bw,rm,Nat.cast_add,Nat.cast_one]
 linarith only [h]
lemma s7 : Antitone jl := by
 apply antitone_nat_of_succ_le
 intro D
 have h := (fS (by positivity : 0 < (D:ℝ)+1)).2
 rw [log_div (by positivity) (by positivity)] at h
 rw [jl,jl,bw,bw,rm,Nat.cast_add,Nat.cast_one]
 linarith only [h]
lemma pH : 576/1000 < bw 17 ∧ jl 17 < 578/1000 := by
 have hu : (q8 17:ℝ) = 42142223/12252240 := by
  rw [show q8 17 = 42142223/12252240 by decide +kernel]
  push_cast
  rfl
 have h1 : (289037:ℝ)/100000 < log 18 := by
  have h : (↑((289037:ℚ)/100000):ℝ) < log (↑(18:ℚ):ℝ) :=
   Bound.oT (by decide +kernel)
  push_cast at h
  exact h
 have h2 : log 18 < (289038:ℝ)/100000 := by
  have h : log (↑(18:ℚ):ℝ) < (↑((289038:ℚ)/100000):ℝ) :=
   Bound.jv (by decide +kernel)
  push_cast at h
  exact h
 unfold jl bw
 rw [uP,hu]
 norm_num
 constructor <;> linarith
lemma bW {D : ℕ} (hD : 17 ≤ D) :
  576/1000 < bw D ∧ bw D < 578/1000 ∧ 34/10 < H D := by
 have hup : bw D ≤ jl D := le_add_of_nonneg_right (by positivity)
 have hh : Monotone H := monotone_nat_of_le_succ (fun i => by
  rw [rm]; exact le_add_of_nonneg_right (by positivity))
 refine ⟨pH.1.trans_le (sL hD),
  (hup.trans (s7 hD)).trans_lt pH.2,lt_of_lt_of_le ?_ (hh hD)⟩
 rw [uP]
 have hs := (Rat.cast_lt (K:=ℝ)).mpr (by decide +kernel : (34:ℚ)/10 < q8 17)
 push_cast at hs
 exact hs
lemma sg {D : ℕ} (hd : 7 ≤ D) : 3/2 < Q D ∧ Q D < 17/10 := by
 have hh : 3/2 < Q D ∧ Q D + 1/(D:ℝ) < 17/10 := by
  induction D,hd using Nat.le_induction with
  | base => norm_num [Q,sum_range_succ]
  | succ m hm ih =>
   have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
   have he : 1/((m:ℝ)+1)^2 + 1/((m:ℝ)+1) ≤ 1/(m:ℝ) := by
    field_simp
    nlinarith
   rw [ve,Nat.cast_succ]
   exact ⟨ih.1.trans_le (le_add_of_nonneg_right (by positivity)),by linarith only [he,ih.2]⟩
 exact ⟨hh.1,lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hh.2⟩
end ab.Harmonic
namespace ab.aq
open Harmonic Finset
def X (y i : ℝ) := (2-1/i)*y - (i-1)*y^2
def Xs (D j : ℕ) := X (1/(D:ℝ)) ((j:ℝ)+1)
def SX (D : ℕ) := ∑ j ∈ range D, Xs D j
def SQ (D : ℕ) := ∑ j ∈ range D, Xs D j ^ 2
lemma gd (D : ℕ) :
  (∑ j ∈ range D, (j:ℝ)) = D*((D:ℝ)-1)/2 := by
 induction D with
 | zero => simp
 | succ d ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
lemma tv (D : ℕ) :
  (∑ j ∈ range D, (j:ℝ)^2) = D*((D:ℝ)-1)*(2*D-1)/6 := by
 induction D with
 | zero => simp
 | succ d ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
lemma tN {D : ℕ} (hd : 0 < (D:ℝ)) :
  SX D = 3/2+(1/2-H D)*(1/(D:ℝ)) := by
 let y := 1/(D:ℝ)
 have he (j : ℕ) : Xs D j = 2*y-y*(1/((j:ℝ)+1))-y^2*j := by
  unfold Xs X
  rw [add_sub_cancel_right]
  unfold y
  ring
 unfold SX
 simp only [he,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,gd]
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
lemma u3 {D : ℕ} (hd : 0 < (D:ℝ)) :
  SQ D = 7/3*(1/(D:ℝ))+(7/2-4*H D+Q D)*(1/(D:ℝ))^2+
   (1/6-2*H D)*(1/(D:ℝ))^3 := by
 unfold SQ Xs
 simp only [square _ _ (Nat.cast_nonneg _),sum_add_distrib,sum_sub_distrib,← mul_sum,
  sum_const,card_range,nsmul_eq_mul,gd,tv]
 rw [← H,← Q]
 field_simp
 ring
lemma ot {D i : ℝ} (hi : 1 ≤ i) (hd : i ≤ D) :
  0 ≤ X (1/D) i ∧ X (1/D) i ≤ (1/D)*(2-i*(1/D)) := by
 have hi0 : 0 < i := by linarith
 have hd0 : 0 < D := by linarith
 unfold X
 constructor
 ·field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0 ≤ 2*i-1)]
 ·field_simp
  linarith
lemma e7 {D j : ℕ} (hj : j ∈ range D) :
  0 ≤ Xs D j ∧ Xs D j ≤ (1/(D:ℝ))*(2-((j:ℝ)+1)*(1/D)) :=
 ot (by simp) (by exact_mod_cast mem_range.mp hj)
end ab.aq
namespace ab.Open
open Finset Real
def Z (D j : ℝ) := (j-1)/(D*(D+2-j))
def arg (D j : ℝ) := j*Z D j/D
def row (D j : ℝ) := G (arg D j)
def bd (D n z : ℝ) := G (n*z/D) / n
def tot (D : ℝ) (n : ℕ) := ∑ i ∈ range n, row D (i+1)
def fR (D : ℝ) (n : ℕ) := tot D n / (n+1:ℝ)
def step (D : ℝ) (n : ℕ) := fR D n - fR D (n-1)
def avg (D : ℝ) (n : ℕ) := tot D n / ((n:ℝ)*(n+1))
def bm (D : ℝ) (n : ℕ) (z : ℝ) := bd D n z - avg D n
@[simp] lemma tT (D : ℝ) : Z D 1 = 0 := by simp [Z]
@[simp] lemma arg_one (D : ℝ) : arg D 1 = 0 := by simp [arg]
@[simp] lemma pX (D : ℝ) : row D 1 = 0 := by simp [row]
@[simp] lemma vl (D : ℝ) : tot D 0 = 0 := by simp [tot]
@[simp] lemma tot_one (D : ℝ) : tot D 1 = 0 := by simp [tot]
lemma i0 (D : ℝ) (n : ℕ) : tot D (n+1) = tot D n + row D (n+1) := by
 rw [tot,tot,sum_range_succ]
lemma i4 (D : ℝ) (n : ℕ) : avg D n = fR D n / n := by
 unfold avg fR
 simp only [div_eq_mul_inv, mul_inv_rev]
 ring
lemma diag (D : ℝ) {n : ℕ} (hn : 1 ≤ n) :
  bm D n (Z D n) = step D n := by
 obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
 unfold bm step bd avg fR
 rw [i0,Nat.succ_sub_one,row,arg]
 push_cast
 field_simp
 ring
lemma jq {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ Z D j := by
 have hd0 : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 exact div_nonneg (sub_nonneg.mpr hj) (by positivity)
lemma lQ {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
  Z D j ≤ 1/(D+2-j) := by
 have hd0 : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 unfold Z
 field_simp
 linarith
lemma c3 {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
  Z D j ≤ 1/2 := by
 refine (lQ hj hd).trans ?_
 exact one_div_le_one_div_of_le (by norm_num) (by linarith)
lemma lz {D B j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) (hb : D ≤ B) :
  Z B j ≤ Z D j := by
 have hd0 : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 unfold Z
 apply div_le_div_of_nonneg_left (sub_nonneg.mpr hj) (by positivity)
 exact mul_le_mul hb (by linarith) hq.le (by linarith)
lemma bR (D j : ℝ) : arg D j = j*(j-1)/(D^2*(D+2-j)) := by
 unfold arg Z
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
lemma g8 {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ arg D j := by
 exact div_nonneg (mul_nonneg (by linarith) (jq hj hd)) (by linarith)
lemma dV {D j z : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) (hz : 0 ≤ z) :
  j*z/D ≤ z := by
 rw [div_le_iff₀ (by linarith : 0 < D),mul_comm]
 exact mul_le_mul_of_nonneg_left hd hz
lemma c6 {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : arg D j < 1 :=
 ((dV hj hd (jq hj hd)).trans (c3 hj hd)).trans_lt (by norm_num)
lemma i2 {D i j : ℝ} (hi : 1 ≤ i) (h : i ≤ j) (hd : j ≤ D) :
  arg D i ≤ arg D j := by
 have hh : 0 < D := by linarith
 have h0 : 0 ≤ i-1 := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [bR,bR]
 have hj0 : 0 ≤ j-1 := by linarith
 have hj1 : 0 ≤ j := by linarith
 gcongr
lemma tu {D i j : ℝ} (hi : 1 ≤ i) (h : i ≤ j) (hd : j ≤ D) :
  row D i ≤ row D j := inc (i2 hi h hd) (c6 (hi.trans h) hd)
lemma lV {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ row D j :=
 nn (g8 hj hd) (c6 hj hd)
lemma j1 {D : ℝ} {n : ℕ} (hd : (n:ℝ) ≤ D) : 0 ≤ tot D n := by
 apply sum_nonneg
 intro i hi
 have h : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
 exact lV (by simp) (h.trans hd)
lemma f4 {D : ℝ} {n : ℕ} (hd : (n:ℝ) ≤ D) : 0 ≤ fR D n :=
 div_nonneg (j1 hd) (by positivity)
end ab.Open
namespace ab.Open
lemma mN (a b c : ℝ) : a/(b*c) = a/b/c := by
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
lemma tA {j x u r b : ℝ} (hj : 0 ≤ j) (h0 : 0 ≤ u) (hx : x < 1)
  (hu : u ≤ x) (hb : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
  (h : r*x-r*b ≤ j*((1-r)*(x-u))) :
  G x - G (r*b) ≤ (j+1)*F r x - j*F r u := by
 have h1 := cm hr hr' hx
 have h2 := cm hr hr' hb
 have h3 := cm hr hr' (hu.trans_lt hx)
 have hu' : 0 < 1-u := by linarith
 have h4 := pN hx (hu.trans_lt hx) h1 h3
 have h5 := tangent h1 h2
 have h6 : (r*x-r*b)/(1-r*x) ≤ j * (2*(F r x-F r u)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hj)
  rw [← mul_div_assoc, mN]
  exact div_le_div_of_nonneg_right (h.trans (le_div_iff₀ hu' |>.mpr
   (mul_le_of_le_one_right (mul_nonneg hj (mul_nonneg (sub_nonneg.mpr hr')
     (sub_nonneg.mpr hu))) (by linarith)))) (by linarith)
 unfold F at *
 linarith only [h5,h6]
lemma s4 {j x v r b : ℝ} (hj : 0 ≤ j) (hx : x < 1)
  (hv : v < 1) (hb : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
  (h : j*((1-r)*(b-v)) ≤ (x-b)*(1-r*v)) :
  (j+1)*F r b - j*F r v ≤ G x - G (r*b) := by
 have h1 := cm hr hr' hv
 have h2 := cm hr hr' hb
 have h3 := pS hb hv h2 h1
 have h4 := support hx hb
 have h5 : j * (2*(F r b-F r v)) ≤ (x-b)/(1-b) := by
  refine (mul_le_mul_of_nonneg_left h3 hj).trans ?_
  rw [← mul_div_assoc,mul_comm (1-b),mN]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < 1-r*v)).mpr h)
   (by linarith)
 unfold F at *
 linarith only [h4,h5]
def ratio (D : ℝ) := D/(D+1)
def bV (D j : ℝ) := j * Z (D+1) j / D
lemma j0 {D : ℝ} (hd : 0 < D) : 0 ≤ ratio D := by
 unfold ratio
 positivity
lemma jF {D : ℝ} (hd : 0 < D) : ratio D ≤ 1 := by
 rw [ratio,div_le_iff₀ (by positivity)]
 linarith
lemma ratio_mul {D : ℝ} (hd : 0 < D) (j z : ℝ) :
  ratio D * (j*z/D) = j*z/(D+1) := by
 unfold ratio
 field_simp
lemma jX {D : ℝ} (hd : 0 < D) (j : ℝ) :
  ratio D * bV D j = arg (D+1) j := ratio_mul hd j _
lemma i1 {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
  bV D j ≤ arg D j := by
 exact div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left (lz hj hd (by linarith : D ≤ D+1)) (by linarith))
  (by linarith)
end ab.Open
namespace ab.Open
lemma qW {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
  ratio D * arg D j - ratio D * bV D j ≤
   j*((1-ratio D)*(arg D j-arg D (j-1))) := by
 have hD : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [jX hD, bR, bR, bR,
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
lemma qz {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
  j*((1-ratio D)*(bV D j-bV D (j-1))) ≤
   (arg D j-bV D j)*(1-ratio D * bV D (j-1)) := by
 have hD : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 have hl := (i1 (by linarith : 1 ≤ j) hd)
 have hu : ratio D * bV D (j-1) ≤ 1/(D+2-j+2) := by
  rw [jX hD]
  have hp : j-1 ≤ D+1 := by linarith
  have h2 : 1 ≤ j-1 := by linarith
  apply (dV h2 hp (jq h2 hp)).trans
  simpa only [show D+1+2-(j-1) = D+2-j+2 by ring] using lQ h2 hp
 refine le_trans (b:=(arg D j-bV D j)*((D+2-j+1)/(D+2-j+2))) ?_ ?_
 ·rw [bR]
  unfold bV Z ratio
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
lemma lM {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
  (j+1)*F (ratio D) (bV D j) - j*F (ratio D) (bV D (j-1)) ≤
    row D j - row (D+1) j ∧
  row D j - row (D+1) j ≤
   (j+1)*F (ratio D) (arg D j) - j*F (ratio D) (arg D (j-1)) := by
 have h0 : 0 < D := by linarith
 have h1 : 1 ≤ j := by linarith
 have h2 : 1 ≤ j-1 := by linarith
 have h3 : j-1 ≤ j := by linarith
 have h4 : j-1 ≤ D := by linarith
 have hx := c6 h1 hd
 have hu := c6 h2 h4
 have hb := (i1 h1 hd).trans_lt hx
 have hv := (i1 h2 h4).trans_lt hu
 have hr := j0 h0
 have hs := jF h0
 rw [row,row,← jX h0]
 exact ⟨s4 (by linarith) hx hv hb hr hs (qz hj hd),
  tA (by linarith) (g8 h2 h4) hx (i2 h2 h3 hd) hb hr hs (qW hj hd)⟩
lemma sf {D : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D) :
  ((n:ℝ)+1)*F (ratio D) (bV D n) ≤ tot D n - tot (D+1) n ∧
  tot D n - tot (D+1) n ≤ ((n:ℝ)+1)*F (ratio D) (arg D n) := by
 induction n,hn using Nat.le_induction with
 | base => simp [bV,F]
 | succ n h ih =>
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast h
  push_cast at hd ⊢
  obtain ⟨hl,hu⟩ := ih (by linarith)
  obtain ⟨h2,h3⟩ := lM (by linarith : 2 ≤ (n:ℝ)+1) hd
  rw [add_sub_cancel_right] at h2 h3
  rw [i0,i0]
  constructor <;> linarith only [hl,hu,h2,h3]
lemma k3 {D n z : ℝ} (hd : 0 < D) :
  bd D n z - bd (D+1) n z = F (ratio D) (n*z/D)/n := by
 rw [bd,bd,F,ratio_mul hd,sub_div]
lemma qo {D z : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D)
  (hz : z ≤ Z (D+1) n) :
  bm D n z ≤ bm (D+1) n z := by
 have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hn0 : 0 < (n:ℝ) := by linarith
 have hp : 0 < D := by linarith
 have ht := (sf hn hd).1
 have hf : F (ratio D) ((n:ℝ)*z/D) ≤ F (ratio D) (bV D n) :=
  tR (j0 hp) (jF hp)
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hn0.le) hp.le)
   ((i1 hn' hd).trans_lt (c6 hn' hd))
 unfold bm avg
 suffices hh : bd D n z - bd (D+1) n z ≤
   (tot D n - tot (D+1) n)/((n:ℝ)*(n+1)) by
  rw [sub_div] at hh
  linarith only [hh]
 rw [k3 hp]
 field_simp
 linarith only [ht,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)+1)]
lemma pn {D z : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D)
  (hz : Z D n ≤ z) (hu : z < 1) :
  bm (D+1) n z ≤ bm D n z := by
 have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hn0 : 0 < (n:ℝ) := by linarith
 have hp : 0 < D := by linarith
 have ht := (sf hn hd).2
 have hf : F (ratio D) (arg D n) ≤ F (ratio D) ((n:ℝ)*z/D) :=
  tR (j0 hp) (jF hp)
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hn0.le) hp.le)
   ((dV hn' hd ((jq hn' hd).trans hz)).trans_lt hu)
 unfold bm avg
 suffices hh : (tot D n - tot (D+1) n)/((n:ℝ)*(n+1)) ≤
   bd D n z - bd (D+1) n z by
  rw [sub_div] at hh
  linarith only [hh]
 rw [k3 hp]
 field_simp
 linarith only [ht,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)+1)]
end ab.Open
namespace ab.Open
lemma kj {n D B : ℕ} (hn : 1 ≤ n) (hd : n ≤ D) (hb : n ≤ B) :
  bm D n (Z B n) ≤ step B n := by
 rw [← diag B hn]
 have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hb' : (n:ℝ) ≤ B := by exact_mod_cast hb
 rcases le_total D B with le|le
 ·suffices h : ∀ j : ℕ, D ≤ j → j ≤ B → bm D n (Z B n) ≤ bm j n (Z B n) from
   h B le le_rfl
  intro j h hj
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
   refine (ih (by omega)).trans ?_
   rw [Nat.cast_succ]
   apply qo hn (by exact_mod_cast hd.trans h)
   apply lz hn' _ (by exact_mod_cast hj)
   exact_mod_cast (by omega : n ≤ j+1)
 ·have hu : Z B n < 1 := (c3 hn' hb').trans_lt (by norm_num)
  induction D,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
   rw [Nat.cast_succ]
   refine le_trans ?_ (ih (by omega))
   apply pn hn (by exact_mod_cast hb.trans h) _ hu
   exact lz hn' hb' (by exact_mod_cast h)
end ab.Open
namespace ab.Open
open Finset Real
lemma rl (n : ℕ) :
  (∑ i ∈ range n, ((i:ℝ)+1)*i) = (n:ℝ)*(n+1)*(n-1)/3 := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
lemma pE {D q x : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ) ≤ D)
  (hq : 0 < q) (hq' : q ≤ D+2-m) (hx : 0 < x) (hu : x < 1)
  (ha : arg D m ≤ x) :
  tot D m ≤ (m:ℝ)*(m+1)*(m-1)/3 * (G x/(D^2*q*x)) := by
 have h0 : 0 < D := by linarith
 rw [← rl,sum_mul]
 apply sum_le_sum
 intro i hi
 have h1 : (i:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hi
 have h2 : (i:ℝ)+1 ≤ D := h1.trans hd
 have h3 : 1 ≤ (i:ℝ)+1 := by simp
 have hs := tP (g8 h3 h2) ((i2 h3 h1 hd).trans ha) hu
 have hb : arg D (i+1) ≤ ((i:ℝ)+1)*i/(D^2*q) := by
  rw [bR,add_sub_cancel_right]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
   (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
 apply le_of_mul_le_mul_left _ hx
 refine hs.trans ((mul_le_mul_of_nonneg_right hb (nn hx.le hu)).trans (le_of_eq ?_))
 field_simp
lemma p5 {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  tot D m ≤ ((m:ℝ)-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1)) * row D (m+1) := by
 let q := D+2-((m:ℝ)+1)
 have h0 : 0 < D := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hq : 0 < q := by unfold q; linarith
 have h1 : 1 ≤ (m:ℝ)+1 := by simp
 have he : arg D (m+1) = ((m:ℝ)+1)*m/(D^2*q) := by rw [bR,add_sub_cancel_right]
 have hx : 0 < arg D (m+1) := by rw [he]; positivity
 have hh := pE hm (by linarith : (m:ℝ) ≤ D) (by positivity : 0 < q+1)
  (by unfold q; linarith) hx (c6 h1 hd) (i2 hm (by linarith) hd)
 refine hh.trans_eq ?_
 change _ = ((m:ℝ)-1)*q/(3*(q+1)) * G (arg D (m+1))
 rw [he]
 field_simp
lemma rh {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  avg (D-1) m ≤ G (1/(D+2-(m+1)))*((m:ℝ)-1)/(3*(D-1)^2) := by
 let q := D+2-((m:ℝ)+1)
 have hq : 2 ≤ q := by unfold q; linarith
 have hq0 : 0 < q := by linarith
 have h0 : 0 < D-1 := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hm1 : (m:ℝ) ≤ D-1 := by linarith
 have hx : 1/q < 1 := (div_lt_one hq0).mpr (by linarith)
 have he : arg (D-1) m ≤ 1/q := by
  refine (dV hm hm1 (jq hm hm1)).trans ?_
  rw [show q = (D-1)+2-m by unfold q; ring]
  exact lQ hm hm1
 have hh := pE hm hm1 hq0 (by unfold q; linarith)
  (by positivity : 0 < 1/q) hx he
 rw [avg]
 refine (div_le_div_of_nonneg_right hh (by positivity)).trans_eq ?_
 change _ = G (1/q)*((m:ℝ)-1)/(3*(D-1)^2)
 field_simp
end ab.Open
namespace ab.Open
lemma oW {D z m : ℝ} (hm : 1 ≤ m) (hd : m+1 ≤ D) (hz : 0 ≤ z)
  (hu : z ≤ Z D (m+1)) :
  (m+1)*m*(bd D (m+1) z-bd D m z) ≤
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
 have hx : x < 1 := c6 h1 hd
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
 have he : (m+1)*m*(bd D (m+1) z-bd D m z) = m*G t-(m+1)*G v := by
  change (m+1)*m*(G t/(m+1)-G v/m) = _
  field_simp
 rw [he,row]
 change _ ≤ x/(2*(1-x))*G x
 rw [show x/(2*(1-x)) = x/(1-x)/2 by field_simp]
 linarith only [h2,h4,h5]
lemma jg {m q : ℝ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
  (m+2)*m/(2*((m+1)*q-m)) ≤ m - 2*(m-1)*q/(3*(q+1)) := by
 have hp : 0 < q := by linarith
 have hv : 0 < (m+1)*q-m := by nlinarith
 field_simp
 rw [← sub_nonneg]
 obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hm
 obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hq
 ring_nf
 positivity
lemma mq {D m : ℝ} (hm : 1 ≤ m) (hd : m+1 ≤ D) :
  (m+2)*(arg D (m+1)/(2*(1-arg D (m+1)))) ≤
    m-2*(m-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1)) := by
 let q := D+2-(m+1)
 let x := arg D (m+1)
 have hp : 0 < m := by linarith
 have hv : 0 < D := by linarith
 have hq : 2 ≤ q := by unfold q; linarith
 have hq' : 0 < q := by linarith
 have hx : x < 1 := c6 (by linarith) hd
 have h0 : 0 < (m+1)*q-m := by nlinarith
 have hr : x*((m+1)*q) ≤ m := by
  unfold x
  rw [bR,add_sub_cancel_right]
  change ((m+1)*m/(D^2*q))*((m+1)*q) ≤ m
  field_simp
  nlinarith
 refine le_trans ?_ (jg hm hq)
 rw [← mul_div_assoc,div_le_div_iff₀ (by linarith : 0 < 2*(1-x)) (by positivity)]
 change (m+2)*x*(2*((m+1)*q-m)) ≤ (m+2)*m*(2*(1-x))
 linarith only [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ m+2)]
lemma down {D z : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D)
  (hz : 0 ≤ z) (hu : z ≤ Z D (m+1)) :
  bm D (m+1) z ≤ bm D m z := by
 have hp : 0 < (m:ℝ) := by linarith
 have h1 := mul_le_mul_of_nonneg_left (oW hm hd hz hu) (by positivity : 0 ≤ (m:ℝ)+2)
 have h2 := mul_le_mul_of_nonneg_right (mq hm hd) (lV (by simp) hd)
 have h3 := p5 hm hd
 rw [bm,bm,avg,avg,i0]
 push_cast
 have h4 : ((m:ℝ)+1)*m*((m:ℝ)+2)*(bd D (m+1) z-bd D m z) ≤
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
lemma gs {D j m : ℝ} (hj : 1 ≤ j) (h : j ≤ m) (hd : m+1 ≤ D) :
  arg (D-1) j ≤ arg D (j+1) ∧
  (D-2)*(m+2)*arg (D-1) j ≤ D*m*arg D (j+1) := by
 have h0 : 0 < D := by linarith
 have hm : 0 < m := by linarith
 have hj0 : 0 < j := by linarith
 have hp : 0 < D-1 := by linarith
 have hq : 0 < D-1+2-j := by linarith
 rw [bR,bR,show D+2-(j+1) = D-1+2-j by ring,add_sub_cancel_right]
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
lemma lP {D j m : ℝ} (hj : 1 ≤ j) (h : j ≤ m) (hd : m+1 ≤ D) :
  (D-2)*(m+2)*row (D-1) j ≤ D*m*row D (j+1) := by
 have h0 : 0 < D := by linarith
 have hm : 0 < m := by linarith
 have hj0 : 0 < j := by linarith
 have hq : 0 < D+2-(j+1) := by linarith
 have hx : 0 < arg D (j+1) := by rw [bR,add_sub_cancel_right]; positivity
 have hu := c6 (by linarith : 1 ≤ j+1) (by linarith : j+1 ≤ D)
 have hy := g8 hj (by linarith : j ≤ D-1)
 obtain ⟨ha,hb⟩ := gs hj h hd
 have hc := mul_le_mul_of_nonneg_left (tP hy ha hu)
  (show 0 ≤ (D-2)*(m+2) from mul_nonneg (by linarith) (by linarith))
 have he := mul_le_mul_of_nonneg_right hb (nn hx.le hu)
 rw [row,row]
 apply le_of_mul_le_mul_left _ hx
 linarith only [hc,he]
lemma q2 {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  avg (D-1) m - avg D (m+1) ≤ 2/D * avg (D-1) m := by
 have hp : 0 < D := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hs : (D-2)*((m:ℝ)+2)*tot (D-1) m ≤ D*m*tot D (m+1) := by
  rw [tot,tot,sum_range_succ',Nat.cast_zero,zero_add,pX,add_zero,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  push_cast
  exact lP (by simp) (by exact_mod_cast mem_range.mp hi) hd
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
lemma sh {q : ℝ} (hq : 2 ≤ q) : 4*q*G (1/q)/3 ≤ weight q := by
 have hp : 0 < q := by linarith
 have h1 : 0 < q-1 := by linarith
 have hx : 1 ≤ q/(q-1) := by rw [le_div_iff₀ h1]; linarith
 have ht := aM.dH hx
 have he : 1-1/q = (q/(q-1))⁻¹ := by field_simp
 rw [G,he,log_inv,neg_neg]
 refine le_trans (b:=4*q*((q/(q-1)-1/(q/(q-1)))/2/2)/3) ?_ ?_
 ·gcongr
 ·rw [weight]
  field_simp
  linarith
lemma ja {D n : ℝ} (h : 2 ≤ n) (hd : n ≤ D) :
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
lemma nj {D n t : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
  (ht : t ≤ Z D n) : weight (D+2-n)*(D-n*t) ≤ D*(1-t) := by
 let q := D+2-n
 have hq : 2 ≤ q := by unfold q; linarith
 have hh : (D+2*q-1)*t ≤ D :=
  (mul_le_mul_of_nonneg_left ht (by linarith)).trans (ja hn hd)
 have hq0 : 0 < q-1 := by linarith
 change ((2*q-1)/(3*(q-1)))*(D-n*t) ≤ D*(1-t)
 rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 have he : D*(1-t)*(3*(q-1)) - (2*q-1)*(D-n*t) = (q-2)*(D-(D+2*q-1)*t) := by
  unfold q
  ring
 exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hh))
lemma j6 {D n t : ℝ} (hn : 1 ≤ n) (hd : n ≤ D)
  (ht : 0 ≤ t) (hu : t < 1) :
  HasDerivAt (bd D n) (1/(2*(D-n*t))) t := by
 have h0 : 0 < D := by linarith
 have hn0 : 0 < n := by linarith
 have hx := (dV hn hd ht).trans_lt hu
 have hp : 0 < 1-n*t/D := by linarith
 have hq : 0 < D-n*t := by nlinarith
 have hf := (((i5 hx).comp t (((hasDerivAt_id' t).const_mul n).div_const D)).div_const n)
 unfold bd
 convert! hf using 1
 rw [show 1-n*t/D = (D-n*t)/D by field_simp]
 field_simp
lemma slope {D n t : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
  (ht : 0 ≤ t) (hu : t < 1) :
  HasDerivAt (fun x => bd (D-1) (n-1) x - bd D n x)
   ((1-t)/(2*(D-n*t)*(D-1-(n-1)*t))) t := by
 have h0 : 0 < D-n*t := by nlinarith
 have h1 : 0 < D-1-(n-1)*t := by nlinarith
 have hf := (j6 (by linarith : 1 ≤ n-1) (by linarith : n-1 ≤ D-1) ht hu).sub
  (j6 (by linarith : 1 ≤ n) hd ht hu)
 convert! hf using 1
 have hfr (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
   (a-b)/(2*a*b) = 1/(2*b)-1/(2*a) := by field_simp
 rw [show 1-t = (D-n*t)-(D-1-(n-1)*t) by ring]
 exact hfr _ _ h0 h1
end ab.Open
namespace ab.Open
lemma p8 {D n z : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
  (hu : z < 1) (hz : Z D n ≤ z) :
  weight (D+2-n) * Z D n / (2*D*(D-1)) ≤ bd (D-1) (n-1) z - bd D n z := by
 let c := Z D n
 let w := weight (D+2-n)
 have hp : 0 < D := by linarith
 have hp' : 0 < D-1 := by linarith
 have hc : 0 ≤ c := jq (by linarith) hd
 have hw : 0 < w := weight_pos (by linarith)
 let f := fun t => bd (D-1) (n-1) t - bd D n t
 have inc : f c ≤ f z := by
  apply aJ.aD hz
  intro t ht
  have ht0 : 0 ≤ t := hc.trans ht.1
  have ht1 := ht.2.trans_lt hu
  have h1 : 0 < D-n*t := by nlinarith
  have h2 : 0 < D-1-(n-1)*t := by nlinarith
  exact ⟨_,slope hn hd ht0 ht1,
   div_nonneg (by linarith) (by positivity)⟩
 have lin : f 0 - w/(2*D*(D-1))*0 ≤ f c - w/(2*D*(D-1))*c := by
  apply aJ.aD (f := fun t => f t - w/(2*D*(D-1))*t) hc
  intro t ht
  have ht0 := ht.1
  have ht1 := (ht.2.trans hz).trans_lt hu
  have h1 : 0 < D-n*t := by nlinarith
  have h2 : 0 < D-1-(n-1)*t := by nlinarith
  refine ⟨_, (slope hn hd ht0 ht1).sub ((hasDerivAt_id' t).const_mul
   (w/(2*D*(D-1)))),?_⟩
  rw [mul_one,sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : w*(D-n*t) ≤ D*(1-t) := nj hn hd ht.2
  have hv : D-1-(n-1)*t ≤ D-1 := by nlinarith
  have hs := mul_le_mul he hv h2.le (mul_nonneg hp.le (by linarith))
  linarith only [hs]
 have h0 : f 0 = 0 := by simp [f,bd]
 change w*c/(2*D*(D-1)) ≤ f z
 rw [← div_mul_eq_mul_div]
 linarith only [h0,lin,inc]
lemma qy {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  avg (D-1) m - avg D (m+1) ≤
   weight (D+2-(m+1)) * Z D (m+1) / (2*D*(D-1)) := by
 let q := D+2-((m:ℝ)+1)
 have hq : 2 ≤ q := by unfold q; linarith
 have hq0 : 0 < q := by linarith
 have hp : 0 < D := by linarith
 have hp' : 0 < D-1 := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hg := nn (by positivity : 0 ≤ 1/q) ((div_lt_one hq0).mpr (by linarith))
 refine (q2 hm hd).trans ((mul_le_mul_of_nonneg_left
  (rh hm hd) (by positivity : 0 ≤ 2/D)).trans ?_)
 rw [Z, add_sub_cancel_right]
 change 2/D*(G (1/q)*((m:ℝ)-1)/(3*(D-1)^2)) ≤ weight q*(m/(D*q))/(2*D*(D-1))
 have hs : D*((m:ℝ)-1) ≤ m*(D-1) := by linarith
 have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*q*G (1/q) by positivity)
 have h2 := mul_le_mul_of_nonneg_right (sh hq)
  (show 0 ≤ (m:ℝ)*(D-1) by positivity)
 field_simp
 linarith only [h1,h2]
lemma shift {D z : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D)
  (hu : z < 1) (hz : Z D (m+1) ≤ z) :
  bm D (m+1) z ≤ bm (D-1) m z := by
 have ha := (qy hm hd).trans (p8 (by linarith) hd hu hz)
 rw [add_sub_cancel_right] at ha
 rw [bm,bm,Nat.cast_succ]
 linarith only [ha]
end ab.Open
namespace ab.Open
lemma rY {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
  bm D n (Z B s) ≤ step B s := by
 have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
 have hb' : (s:ℝ) ≤ B := by exact_mod_cast hb
 have hz := jq hs' hb'
 have hu := (c3 hs' hb').trans_lt (by norm_num : (1:ℝ)/2 < 1)
 induction n, hn using Nat.le_induction generalizing D with
 | base => exact kj hs hd hb
 | succ n h ih =>
  have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast hs.trans h
  have hd' : (n:ℝ)+1 ≤ D := by exact_mod_cast hd
  rcases le_total (Z B s) (Z D (n+1)) with he|he
  ·exact (down hn0 hd' hz he).trans (ih (by omega))
  ·have hh := shift hn0 hd' hu he
   rw [show (D:ℝ)-1 = ((D-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one]] at hh
   exact hh.trans (ih (by omega))
lemma vertex {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
  G (n*Z B s/D)/n ≤ fR D n/n + step B s := by
 have h := rY hs hn hd hb
 rw [bm,i4,bd] at h
 linarith only [h]
lemma dD {n D : ℕ} (hn : 1 ≤ n) :
  G (n*Z D n/D)/n = fR D n/n + step D n := by
 have h := diag D hn
 rw [bm,i4,bd] at h
 linarith only [h]
end ab.Open
namespace ab.ag
open Real Finset
lemma nT (d j : ℕ) : (g d j:ℝ) = Open.arg ((d:ℝ)-1) j := by
 rw [g,Open.bR]
 push_cast
 rw [show (d:ℝ)-1+2-j = d+1-j by ring]
lemma qT (d : ℕ) :
  (prod d:ℝ) = ∏ j ∈ range d, (1 - Open.arg ((d:ℝ)-1) j) := by
 have aux (n : ℕ) :
   ((((List.range n).map fun j => 1-g d j).prod:ℚ):ℝ) =
     ∏ j ∈ range n, (1 - Open.arg ((d:ℝ)-1) j) := by
  induction n with
  | zero => simp
  | succ n ih =>
   rw [List.range_succ,List.map_append,List.prod_append,Finset.prod_range_succ]
   simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Rat.cast_mul,Rat.cast_sub,Rat.cast_one,ih,nT]
 exact aux d
lemma kS {D j : ℕ} (hj : j ≤ D) : Open.arg D j < 1 := by
 rcases j with _|j
 ·simp [Open.arg]
 ·apply Open.c6 _ (by exact_mod_cast hj)
  exact_mod_cast (by omega : 1 ≤ j+1)
lemma dT (D : ℕ) : aS (D+1) = Open.tot D D := by
 rw [aS,qT,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
  Real.log_prod (by
   intro j hj
   exact (sub_pos.mpr (kS (Nat.le_of_lt_succ (mem_range.mp hj)))).ne'),
  sum_range_succ',Open.tot]
 simp only [Nat.cast_zero,Open.arg,Nat.cast_add,Nat.cast_one,zero_mul,zero_div,sub_zero,
  log_one,add_zero,Open.row,Open.G]
 rw [← Finset.sum_neg_distrib]
 simp_rw [div_eq_mul_inv]
 rw [sum_mul]
lemma nG {D : ℕ} : Open.fR D D = aS (D+1)/(D+1:ℝ) := by
 rw [Open.fR,dT]
lemma gF {D : ℕ} (h : 1 ≤ D) : Open.arg D D = z (D+1) := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast h
 rw [Open.bR,z]
 push_cast
 rw [show (D:ℝ)+2-D = 2 by ring,add_sub_cancel_right]
 field_simp
 ring
lemma nW {D : ℕ} (h : 1 ≤ D) :
  Open.G (Open.arg D D) = log (2*(D:ℝ)/(D+1))/2 := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast h
 rw [gF h,Open.G,z]
 push_cast
 rw [add_sub_cancel_right]
 have he : 1-((D:ℝ)+1-2)/(2*D) = (2*D/(D+1:ℝ))⁻¹ := by field_simp; ring
 rw [he,log_inv,neg_neg]
lemma n7 {D : ℕ} (h : 1 ≤ D) : Open.step D D = ao (D+1) := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast h
 rw [← Open.diag D h,Open.bm,Open.i4,Open.bd,← Open.arg,nW h,
  nG,ao]
 push_cast
 rw [add_sub_cancel_right]
 ring
lemma nM (D : ℕ) :
  ah (D+1) - Open.fR D D = beta (D+1) := by
 rw [nG,beta,Nat.cast_add,Nat.cast_one]
end ab.ag
namespace ab.aq
open Real Finset Harmonic
def residual (u : ℝ) := log (1+u)-u+u^2/2
def eZ (D : ℕ) := ∑ j ∈ range D, residual (Xs D j)
def eV (D : ℕ) := eZ D / (2*(1/(D:ℝ))^2)
def J (D : ℕ) := (7/2 + Q D) / 4
lemma qb {D j : ℕ} (hj : j ∈ range D) :
  Open.row D ((↑(D-1-j:ℕ):ℝ)+1) =
   (log ((j:ℝ)+1+1)-log ((j:ℝ)+1)- log (1+Xs D j))/2 := by
 have hv := mem_range.mp hj
 have h0 : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hn := (e7 hj).1
 have hp : 0 < (j:ℝ)+1 := by positivity
 have he : 1-Open.arg D ((↑(D-1-j:ℕ):ℝ)+1) =
   (((j:ℝ)+1)/(j+1+1:ℝ))*(1+Xs D j) := by
  rw [Open.bR, Nat.cast_sub (by omega : j ≤ D-1),
   Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one,
   show (D:ℝ)+2-(D-1-j+1) = (j:ℝ)+1+1 by ring]
  unfold Xs X
  field_simp
  ring
 rw [Open.row,Open.G,he,log_mul (by positivity) (by positivity),log_div hp.ne' (by positivity)]
 ring
lemma mQ (D : ℕ) :
  (∑ j ∈ range D, (log ((j:ℝ)+1+1)-log ((j:ℝ)+1))) = log ((D:ℝ)+1) := by
 induction D with
 | zero => simp
 | succ D ih =>
  rw [sum_range_succ,ih,Nat.cast_succ]
  ring
lemma factorization (D : ℕ) :
  ag.aS (D+1) =
   (log ((D:ℝ)+1) - SX D + SQ D/2 - eZ D) / 2 := by
 rw [ag.dT,Open.tot,
  ← sum_range_reflect (fun j : ℕ => Open.row D (j+1)) D]
 have he : (∑ j ∈ range D, Open.row D ((↑(D-1-j:ℕ):ℝ)+1)) =
   ∑ j ∈ range D, (log ((j:ℝ)+1+1)-log ((j:ℝ)+1)-Xs D j+Xs D j^2*(1/2)
    -residual (Xs D j))*(1/2) := by
  apply sum_congr rfl
  intro j hj
  rw [qb hj,residual]
  ring
 rw [he,← sum_mul,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,mQ,← sum_mul]
 unfold SX SQ eZ
 ring
lemma kR {D : ℕ} (hp : 0 < (D:ℝ)) :
  let y : ℝ := 1/(D:ℝ)
  ag.aS (D+1) = log ((D:ℝ)+1)/2-3/4+(H D/2+1/3)*y+
   (J D-H D-eV D)*y^2+(1/24-H D/2)*y^3 := by
 dsimp only
 have h : eZ D = eV D*(2*(1/(D:ℝ))^2) := by
  rw [eV,div_mul_cancel₀ _ (by positivity)]
 rw [factorization,tN hp,u3 hp,h,J]
 ring
end ab.aq
namespace ab.aq
open Real Finset Harmonic
lemma lI {x a : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2/15) (ha : 0 ≤ a) :
  (3/10)*(3*a^2*x-2*a^3) ≤ residual x := by
 have hc : 0 ≤ (x-a)^2*(x+2*a) := by positivity
 have hv := mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr hu)
 rw [residual]
 linarith only [hc,hv,cR.pQ hx]
lemma ko {x y t : ℝ} (hx : 0 ≤ x) (hu : x ≤ y*(2-t))
  (hy : 0 ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
  residual x ≤ y^3/3*(8-7*t) := by
 have hc : (2-t)^3 ≤ 8-7*t := by
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
   (by linarith : 0 ≤ 5-t)]
 have ht3 := pow_le_pow_left₀ hx hu 3
 rw [mul_pow] at ht3
 rw [residual]
 linarith only [cR.tX hx,ht3,mul_le_mul_of_nonneg_left hc (pow_nonneg hy 3)]
lemma uy {D : ℕ} (h : 17 ≤ D) : 5/4 ≤ SX D := by
 have hd : 17 ≤ (D:ℝ) := by exact_mod_cast h
 have hp : 0 < (D:ℝ) := by linarith
 have ht := (bW h).2.1
 rw [bw] at ht
 have hx := (cR.c9 (by linarith : 18 ≤ (D:ℝ)+1)).2
 have hf : 0 < 1/(2*((D:ℝ)+1)) := by positivity
 rw [tN hp]
 field_simp
 linarith
lemma iB {D : ℕ} (h : 17 ≤ D) : 7/24 < eV D := by
 let y := 1/(D:ℝ)
 let a := 5/4*y
 have hd : 17 ≤ (D:ℝ) := by exact_mod_cast h
 have hp : 0 < (D:ℝ) := by linarith
 have hy : 0 < y := by unfold y; positivity
 have ha : 0 < a := by unfold a; positivity
 have hv : y ≤ 1/15 := one_div_le_one_div_of_le (by norm_num) (by linarith)
 have hh : (3/10)*(3*a^2*SX D-2*a^3*D) ≤ eZ D := by
  calc
   _ = ∑ j ∈ range D, (3/10)*(3*a^2*Xs D j-2*a^3) := by
    rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,SX]
    ring
   _ ≤ _ := by
    apply sum_le_sum
    intro j hj
    have hu := e7 hj
    apply lI hu.1 _ ha.le
    have hl : 0 ≤ ((j:ℝ)+1)*y := by positivity
    apply hu.2.trans
    change y*(2-((j:ℝ)+1)*y) ≤ _
    linarith only [hv,mul_nonneg hy.le hl]
 have hm := mul_le_mul_of_nonneg_left (uy h) (show 0 ≤ 3*a^2 by positivity)
 have he : a^3*(D:ℝ) = (5/4)^3*y^2 := by
  unfold a y
  field_simp
 rw [mul_assoc 2 (a^3),he] at hh
 change 7/24 < eZ D/(2*y^2)
 rw [lt_div_iff₀ (by positivity)]
 unfold a at hh hm
 linarith only [hh,hm,pow_pos hy 2]
lemma mM {D : ℕ} (h : 17 ≤ D) : eV D ≤ 3/4 := by
 let y := 1/(D:ℝ)
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hy : 0 < y := by unfold y; positivity
 have hh : eZ D ≤ ∑ j ∈ range D, y^3/3*(8-7*((j:ℝ)+1)*y) := by
  apply sum_le_sum
  intro j hj
  rw [mul_assoc 7]
  obtain ⟨hl,hu⟩ := e7 hj
  refine ko hl hu hy.le (by positivity) ?_
  rw [← div_eq_mul_one_div]
  exact (div_le_one hp).mpr (by exact_mod_cast mem_range.mp hj)
 rw [← mul_sum, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_add_distrib,gd,
   sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hh
 change eZ D/(2*y^2) ≤ 3/4
 rw [div_le_iff₀ (by positivity)]
 apply hh.trans
 unfold y
 field_simp
 nlinarith
end ab.aq
namespace ab.aq
open Real ag
def base (d : ℕ) : ℝ :=
 d*(-(d:ℝ)*log (h d:ℝ)+(d+1:ℝ)*kt d - log d/2+3/4)
def dq (x : ℝ) :=
 (log x + Wallis.C - 1/2)/x + 1/(8*x^2) - Wallis.C - log x/2
lemma cY {d : ℕ} (h : 12 < d) : kt d = dq ((d:ℝ)+1) := by
 simp only [kt,if_neg (not_le.mpr h),dq,Wallis.C]
lemma nU {d : ℕ} (he : Even d) :
  Wallis.err d = log (h d:ℝ) + Wallis.C + log d/2 + 1/(4*(d:ℝ)) := by
 obtain ⟨m,hm⟩ := he
 rw [Wallis.err,Wallis.mP,show d=2*m by omega,Angle.jK]
 rfl
lemma ld {d : ℕ} (hd : 12 < d) (he : Even d) :
  base d =
  d*(1/2-((d:ℝ)-1)*log (1+1/(d:ℝ))/2 + 1/(8*(d+1:ℝ))) - (d:ℝ)^2*Wallis.err d := by
 have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
 have hl : log (1+1/(d:ℝ)) = log ((d:ℝ)+1)-log d := by
  rw [show 1+1/(d:ℝ) = (d+1:ℝ)/d by field_simp,log_div (by positivity) hp.ne']
 rw [base,cY hd,dq,nU he,hl]
 field_simp
 ring
lemma rt {d : ℝ} (h : 18 ≤ d) :
  7/8 - 7/(12*d) <
  d*(1/2-(d-1)*(1/d-(1/d)^2/2+(1/d)^3/3)/2+1/(8*(d+1))) -
   d^2*(1/(24*d^3)) := by
 have hp : 0 < d := by linarith
 field_simp
 rw [← sub_pos]
 ring_nf
 positivity
lemma q4 {d : ℝ} (h : 18 ≤ d) :
  d*(1/2-(d-1)*(1/d-(1/d)^2/2+(1/d)^3/3-(1/d)^4/4)/2+1/(8*(d+1))) <
   7/8-1/(2*d) := by
 have hp : 0 < d := by linarith
 field_simp
 rw [← sub_pos]
 obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp h
 ring_nf
 positivity
lemma nB {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  7/8-7/(12*(d:ℝ)) < base d ∧ base d < 7/8-1/(2*(d:ℝ)) := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have hq : 0 < (d:ℝ)-1 := by linarith
 obtain ⟨hl,hu⟩ := Wallis.mw (by omega : 1 ≤ d)
 have hv := mul_nonneg hp.le hq.le
 have hx := mul_le_mul_of_nonneg_left (cR.tX (by positivity : 0 ≤ 1/(d:ℝ))) hv
 have hy := mul_le_mul_of_nonneg_left (cR.pQ (by positivity : 0 ≤ 1/(d:ℝ))) hv
 rw [ld (by omega : 12 < d) he]
 constructor
 ·linarith only [rt h,hx,mul_le_mul_of_nonneg_left hu (sq_nonneg (d:ℝ))]
 ·linarith only [q4 h,hy,mul_nonneg (sq_nonneg (d:ℝ)) hl]
end ab.aq
namespace ab.aq
open Real Harmonic ag
def V (d : ℕ) : ℝ := log d/2 - d*alpha d
lemma pr {d : ℕ} (hp : 0 < (d:ℝ)) :
  d*alpha d = d*(aS d + d*log (h d:ℝ) - (d+1:ℝ)*kt d) := by
 rw [alpha, beta, ah]
 field_simp
 ring
lemma eM (d : ℕ) : (d:ℝ)*beta d = -kt d-alpha d := by
 unfold alpha
 ring
lemma th {d : ℕ} (hp : 0 < (d:ℝ)) :
  V d = base d + log d/2 - d*(aS d-log d/2+3/4) := by
 rw [V,pr hp,base]
 ring
lemma kH {D : ℕ} (hp : 0 < (D:ℝ)) :
  let y := 1/(D:ℝ)
  V (D+1) = (base (D+1)+1/(4*((D:ℝ)+1))) - bw D/2 - 1/3 +
   y*(H D/2+eV D-J D-1/3) +
   y^2*(3*H D/2+eV D-J D-1/24)+y^3*(H D/2-1/24) := by
 dsimp only
 rw [th (by positivity),kR hp,bw,Nat.cast_add,Nat.cast_one]
 field_simp
 ring
lemma rL {D : ℕ} (hd : 17 ≤ D) :
  5/4 < J D ∧ J D < 13/10 := by
 have hh := sg (by omega : 7 ≤ D)
 unfold J
 constructor <;> linarith
lemma fX {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
  7/8-(1/(D:ℝ))/3 < base (D+1)+1/(4*((D:ℝ)+1)) ∧
  base (D+1)+1/(4*((D:ℝ)+1)) < 7/8-23/100*(1/(D:ℝ)) := by
 obtain ⟨hl,hu⟩ := nB (by omega : 18 ≤ D+1) he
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
lemma pF {D : ℕ} (hd : 17 ≤ D) : H D < log ((D:ℝ)+1)+578/1000 := by
 have h := (bW hd).2.1
 have hp : 0 < 1/(2*((D:ℝ)+1)) := by positivity
 rw [bw] at h
 linarith
lemma tn {D : ℕ} (hd : 17 ≤ D) :
  ag.aS (D+1) ≤ log ((D:ℝ)+1)/2-3/4+
   (log ((D:ℝ)+1)/2+623/1000)/(D:ℝ) := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hh := (bW hd).2.2
 have hj := (rL hd).2
 have hk := iB hd
 rw [kR hp]
 have h1 : J D-H D-eV D ≤ 0 := by linarith
 have h2 : 1/24-H D/2 ≤ 0 := by linarith
 have h3 : H D/2+1/3 ≤ log ((D:ℝ)+1)/2+623/1000 := by linarith [pF hd]
 rw [div_eq_mul_one_div (log ((D:ℝ)+1)/2+623/1000)]
 linarith only [mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg (1/(D:ℝ))),
  mul_nonpos_of_nonpos_of_nonneg h2 (by positivity : 0 ≤ (1/(D:ℝ))^3),
  mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1/(D:ℝ))]
end ab.aq
namespace ab.aq
open Real Harmonic
lemma va {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
  1/4 < V (D+1) := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 obtain ⟨_,ht,hh⟩ := bW hd
 have hj := (rL hd).2
 have hk := iB hd
 let y := 1/(D:ℝ)
 have hy : 0 < y := by unfold y; positivity
 have h1 : y*(1/3) ≤ y*(H D/2+eV D-J D-1/3) :=
  mul_le_mul_of_nonneg_left (by linarith) hy.le
 have h2 : 0 ≤ y^2*(3*H D/2+eV D-J D-1/24) :=
  mul_nonneg (sq_nonneg _) (by linarith)
 have h3 : 0 ≤ y^3*(H D/2-1/24) := mul_nonneg (by positivity) (by linarith)
 unfold y at h1 h2 h3
 rw [kH hp]
 linarith only [h1,h2,h3,ht,(fX hd he).1]
lemma uK {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
  let x := log ((D:ℝ)+1)
  let y := 1/(D:ℝ)
  V (D+1) < 26/100+(x/2-3/4)*y+2*(x+6/10)*y^2 := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hd' : 17 ≤ (D:ℝ) := by exact_mod_cast hd
 obtain ⟨ht,_,hh⟩ := bW hd
 have hj := (rL hd).1
 have hk := mM hd
 have hx := pF hd
 let x := log ((D:ℝ)+1)
 let y := 1/(D:ℝ)
 have hy : 0 < y := by unfold y; positivity
 have hy1 : y ≤ 1 := (div_le_one hp).mpr (by linarith)
 have h1 : y*(H D/2+eV D-J D-1/3) ≤ y*(x/2-3/4+23/100) := by
  apply mul_le_mul_of_nonneg_left _ hy.le
  unfold x
  linarith
 have h2 : y^2*(3*H D/2+eV D-J D-1/24) ≤ y^2*(3*H D/2) :=
  mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
 have h3 : y^3*(H D/2-1/24) ≤ y^2*(H D/2) := by
  rw [pow_succ y 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_of_le_one_left (by linarith) hy1).trans (by linarith)
 have h4 := mul_le_mul_of_nonneg_left hx.le (sq_nonneg y)
 unfold x at h1
 unfold y at h1 h2 h3 h4
 dsimp only
 rw [kH hp]
 linarith only [h1,h2,h3,h4,ht,(fX hd he).2,sq_nonneg (1/(D:ℝ))]
lemma r2 {D : ℝ} (hd : 17 ≤ D) :
  let x := log (D+1)
  let y := 1/D
  26/100+(x/2-3/4)*y+2*(x+6/10)*y^2 < 1/3 := by
 have hp : 0 < D := by linarith
 have hx := (cR.c9 (by linarith : 18 ≤ D+1)).2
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
lemma gp {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  1/4 < V d ∧ V d < 1/3 := by
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 have h : 17 ≤ D := by omega
 exact ⟨va h he,(uK h he).trans (r2 (by exact_mod_cast h : 17 ≤ (D:ℝ)))⟩
end ab.aq
namespace ab.aq
open Real ag Wallis
lemma jS {d : ℝ} (hp : 0 < d) :
  1/d-1/(2*d^2) ≤ log (d+1) - log d ∧ log (d+1)-log d ≤ 1/d := by
 have h := cR.qj (by positivity : 0 ≤ 1/d)
 rw [show 1+1/d = (d+1)/d by field_simp,log_div (by positivity) hp.ne'] at h
 have hh := cR.tangent (by positivity : 0 < d+1) hp
 rw [show d+1-d = 1 by ring] at hh
 refine ⟨?_,hh⟩
 refine le_trans (le_of_eq ?_) h
 ring
lemma correction {d : ℝ} (hd : 18 ≤ d) :
  (log (d+1)+C-1/2)/(d+1) ≤ (log d+C-1/2)/d := by
 have hp : 0 < d := by linarith
 have ht := (le_div_iff₀ hp).mp (jS hp).2
 rw [div_le_div_iff₀ (by positivity) hp]
 linarith only [ht,cR.b0.1,(cR.c9 hd).1]
lemma iZ {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  log d/2+C-(3*log d-2)/(2*d) < (d:ℝ)*beta d := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have ha := (gp hd he).1
 rw [V] at ha
 have hu : alpha d < (log d/2-1/4)/d := by rw [lt_div_iff₀ hp]; linarith
 have hf : 1/(8*((d:ℝ)+1)^2) ≤ 1/(8*(d:ℝ)^2) := by gcongr; linarith
 have hv : 0 < (1/4-C)-3/(8*(d:ℝ)) := by
  have hx : 3/(8*(d:ℝ)) ≤ 3/(8*18) := by gcongr
  linarith [cR.b0.2]
 have hr : log d/2+C-(3*log d-2)/(2*d) <
   log d/2+C+(1/d-1/(2*(d:ℝ)^2))/2 -
   (log d+C-1/2)/d-1/(8*(d:ℝ)^2) - (log d/2-1/4)/d := by
  have hh := div_pos hv hp
  field_simp at hh ⊢
  linarith only [hh]
 rw [eM,cY (by omega : 12 < d),dq]
 linarith only [hr,hu,hf,correction h,(jS hp).1]
lemma lq {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  (d:ℝ)*beta d < log d/2+C := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have ha := (gp hd he).2
 rw [V] at ha
 have hu : (1/(d:ℝ))/2 < alpha d := by
  rw [div_right_comm,div_lt_iff₀ hp]
  linarith [(cR.c9 h).1]
 have ht : 0 ≤ log ((d:ℝ)+1)+C-1/2 := by
  linarith [cR.b0.1,(cR.c9 (by linarith : 18 ≤ (d:ℝ)+1)).1]
 have hf : 0 ≤ (log ((d:ℝ)+1)+C-1/2)/(d+1) := div_nonneg ht (by positivity)
 rw [eM,cY (by omega : 12 < d),dq]
 linarith only [hu,hf,(jS hp).2,(by positivity : 0 ≤ 1/(8*((d:ℝ)+1)^2))]
lemma eJ {d : ℕ} (hd : 16 ≤ d) (he : Even d) : ag.aq d := by
 by_cases h : 18 ≤ d
 ·exact ⟨(gp h he).1,(gp h he).2,iZ h he,lq h he⟩
 ·obtain ⟨m,hm⟩ := he
  exact (boundary (by omega : d = 16 ∨ d = 18)).1
end ab.aq
namespace ab.aq
open Real ag Wallis
lemma m8 {d : ℝ} (hp : 1 < d) :
  log (d+1) - log (d-1) ≤ 2*d/((d-1)*(d+1)) := by
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 have ht := aM.dH (show 1 ≤ (d+1)/(d-1) by
  rw [le_div_iff₀ hn]; linarith)
 rw [log_div hm.ne' hn.ne'] at ht
 refine ht.trans_eq ?_
 field_simp
 ring
lemma iw {d : ℝ} (hp : 1 < d) :
  dq (d-1)-dq (d+1) =
   (d-1)/(2*(d+1))*(log (d+1)-log (d-1)) +
   2*(log (d-1)+C-1/2)/((d-1)*(d+1)) + d/(2*((d-1)*(d+1))^2) := by
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 unfold dq
 field_simp
 ring
lemma mA {d : ℝ} (hd : 20 ≤ d) :
  d*(dq (d-1)-dq (d+1)) < 6/5 := by
 have hp : 0 < d := by linarith
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 have hu : log (d-1) ≤ log d-1/d := by
  have hh := cR.tangent hn hp
  rw [show d-1-d = -1 by ring, neg_div] at hh
  linarith
 rw [iw (by linarith : 1 < d)]
 calc
  _ ≤ d*((d-1)/(2*(d+1)) * (2*d/((d-1)*(d+1))) +
    2*(log d-1/d+C-1/2)/((d-1)*(d+1)) + d/(2*((d-1)*(d+1))^2)) := by
   gcongr
   exact m8 (by linarith)
  _ = 1+2*d*(log d+C-3/2)/((d-1)*(d+1)) + 1/(d+1)^2 +
    d^2/(2*((d-1)*(d+1))^2) := by field_simp; ring
  _ ≤ 1+2*d*((3+(d-20)/20)+226/1000-3/2)/((d-1)*(d+1)) + 1/(d+1)^2 +
    d^2/(2*((d-1)*(d+1))^2) := by
   gcongr
   ·exact (cR.eR hd).2
   ·exact cR.b0.2.le
  _ < 6/5 := by
   field_simp
   rw [← sub_pos]
   obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
   ring_nf
   positivity
lemma o8 {d : ℝ} (hd : 1 < d) :
  -(1/((d-1)*(d+1))) ≤ log (d-1)+log (d+1)-2*log d := by
 have hp : 0 < d := by linarith
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 have h := cR.support (mul_pos hn hm) (pow_pos hp 2)
 rw [log_mul hn.ne' hm.ne',log_pow,Nat.cast_ofNat] at h
 rwa [show (d-1)*(d+1)-d^2 = -1 by ring, neg_div] at h
end ab.aq
namespace ab.aq
open Real ag Wallis
lemma m5 {d : ℝ} (hd : 20 ≤ d) :
  log d-153/100 < d^2/2*(dq (d-1)-dq (d+1)+log (d-1)-log d) := by
 have h1 : 1 < d := by linarith
 have hp : 0 < d := by linarith
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 let R := (d-1)*(d+1)
 have hR : 0 < R := mul_pos hn hm
 have hl : log d-1/(d-1) ≤ log (d-1) := by
  have h := cR.tangent hp hn
  rw [show d-(d-1)=1 by ring] at h
  linarith
 have hlt : 0 < log d-153/100 := by linarith [(cR.c9 (by linarith : 18 ≤ d)).1]
 have hdiff : 0 ≤ (d/4-2)/R := div_nonneg (by linarith) hR.le
 calc
  _ ≤ d^2/R*(log d-153/100) := le_mul_of_one_le_left hlt.le (by
   rw [le_div_iff₀ hR]; dsimp [R]; nlinarith)
  _ < d^2/R*(log d+C-7/4+(d/4-2)/R) := by
   apply mul_lt_mul_of_pos_left _ (by positivity)
   linarith [cR.b0.1]
  _ = d^2/2*(-(1/R)/2-(2*d/R)/(d+1) +
    2*(log d-1/(d-1)+C-1/2)/R+d/(2*R^2)) := by
   unfold R
   field_simp
   ring
  _ ≤ d^2/2*((log (d-1)+log (d+1)-2*log d)/2-(log (d+1)-log (d-1))/(d+1) +
    2*(log (d-1)+C-1/2)/R+d/(2*R^2)) := by
   have hu : log (d+1) - log (d-1) ≤ 2*d/R := m8 h1
   have hh : -(1/R) ≤ log (d-1)+log (d+1)-2*log d := o8 h1
   gcongr
  _ = _ := by
   rw [iw h1]
   unfold R
   field_simp
   ring
lemma eU {d : ℕ} (he : Even d) : (h d:ℝ) = Angle.H d := by
 obtain ⟨k,hk⟩ := he
 rw [show d=2*k by omega,Angle.jK]
 rfl
lemma fe {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  log d-153/100 < (d:ℝ)^2/2*(ah (d-2)-ah d) := by
 obtain ⟨a,rfl⟩ : ∃ a : ℕ, d = a+2 := ⟨d-2,by omega⟩
 have ha := (bj (by omega : 4 ≤ a+2) he).2
 rw [ah,ah,cY (by omega : 12 < a+2-2),cY (by omega : 12 < a+2),
  eU ha,eU he,Nat.add_sub_cancel,Angle.fj,
  log_mul (by positivity) (Angle.cA _).ne',log_div (by positivity) (by positivity)]
 have hh := m5 (show (20:ℝ) ≤ (↑(a+2:ℕ) : ℝ) by exact_mod_cast hd)
 push_cast at hh ⊢
 rw [show (a:ℝ)+2-1=a+1 by ring] at hh
 linarith only [hh]
end ab.aq
namespace ab.aq
open Real ag Finset
lemma T_nonneg {d : ℕ} (hp : 1 ≤ d) : 0 ≤ aS d := by
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 rw [dT]
 exact Open.j1 le_rfl
lemma iK (D : ℕ) : Open.tot D D ≤ Open.tot (D+1:ℝ) (D+1) := by
 rw [Open.tot,Open.tot,sum_range_succ',Nat.cast_zero,zero_add,Open.pX,add_zero]
 apply sum_le_sum
 intro j hj
 have hl : (j:ℝ)+1 ≤ D := by exact_mod_cast mem_range.mp hj
 have hd : (j:ℝ)+1+1 ≤ D+1 := by linarith
 have h := (Open.gs (by simp : 1 ≤ (j:ℝ)+1) hl (le_refl ((D:ℝ)+1))).1
 rw [add_sub_cancel_right] at h
 push_cast
 exact Open.inc h (Open.c6 (by linarith) hd)
lemma uB {d a : ℕ} (ha : 1 ≤ a) (h : a ≤ d) : aS a ≤ aS d := by
 induction d,h using Nat.le_induction with
 | base => exact le_rfl
 | succ d hd ih =>
  refine ih.trans ?_
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [dT,dT,Nat.cast_succ]
  exact iK D
lemma sO {d : ℕ} (hd : 18 ≤ d) :
  aS d ≤ log d/2-3/4 + (log d/2+623/1000)/((d:ℝ)-1) := by
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 rw [Nat.cast_succ,add_sub_cancel_right]
 exact tn (by omega)
lemma lh {d : ℕ} (hd : 18 ≤ d) :
  aS d / ((d:ℝ)-1) < 1/20 ∧ aS d < log d/2 := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have hh : log (18:ℝ) < 29/10 := by
  have ht := _root_.ab.Bound.jv
   (by decide +kernel : (Box.automatic 18).hi < 29/10)
  push_cast at ht
  exact ht
 have hx := cR.tangent (by linarith : 0 < (d:ℝ)) (by norm_num : (0:ℝ) < 18)
 have hu : (log d/2+623/1000)/((d:ℝ)-1) ≤ 1/8 := by
  rw [div_le_iff₀ hp]
  linarith
 rw [div_lt_iff₀ hp]
 constructor <;> linarith only [h,hx,hh,hu,sO hd]
lemma qv {d : ℕ} (hd : 2 ≤ d) :
  let u := 2*((d:ℝ)-1)/d
  d*ao d = log u/u - aS d/((d:ℝ)-1) := by
 have h : 2 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have hp' : 0 < (d:ℝ) := by linarith
 dsimp only [ao]
 field_simp
lemma rF {u : ℝ} (hl : 17/9 ≤ u) (hu : u ≤ 2) :
  1/3 < log u/u ∧ log u/u < 35/100 := by
 have hp : 0 < u := by linarith
 have hlo := cR.support hp (by norm_num : (0:ℝ) < 2)
 have hhi := cR.tangent hp (by norm_num : (0:ℝ) < 2)
 rw [div_le_iff₀ hp] at hlo
 rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
 constructor
 ·have hs : (69:ℝ)/100 < log 2 := by linarith [log_two_gt_d9]
  nlinarith only [hlo,mul_lt_mul_of_pos_right hs hp,hl,
   mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
 ·linarith only [hhi,hu,log_two_lt_d9]
lemma d8 {d : ℕ} (hd : 18 ≤ d) :
  17/60 < d*ao d ∧ d*ao d < 35/100 := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 let u := 2*((d:ℝ)-1)/d
 have hl : 17/9 ≤ u := (le_div_iff₀ hp).mpr (by linarith)
 have hu : u ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
 have ht : 0 ≤ aS d / ((d:ℝ)-1) :=
  div_nonneg (T_nonneg (by omega)) (by linarith)
 rw [qv (by omega : 2 ≤ d)]
 change 17/60 < log u/u - _ ∧ log u/u - _ < 35/100
 constructor <;> linarith only [ht,(lh hd).1,(rF hl hu).1,(rF hl hu).2]
end ab.aq
namespace ab.aq
open Real ag
def er (x : ℝ) := log (2*(x-1)/x)/2
lemma tD {a : ℝ} (ha : 18 ≤ a) :
  (a-1)*(er (a+2)-er a) ≤ 1/(a+2) := by
 have h0 : 0 < a := by linarith
 have h1 : 0 < a-1 := by linarith
 have h2 : 0 < a+2-1 := by linarith
 have ht := cR.tangent (by positivity : 0 < 2*(a+2-1)/(a+2))
  (by positivity : 0 < 2*(a-1)/a)
 unfold er
 rw [← sub_div]
 refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht
  (by norm_num : (0:ℝ) ≤ 2)) h1.le).trans_eq ?_
 field_simp
 ring
lemma tb {a b v : ℝ} (ha : 18 ≤ a) (hb : b ≤ v)
  (hp : 0 ≤ b) (hu : b < log a/2) :
  (a-1)*(b/a - v/(a+2)) ≤ log a/(a+2) := by
 have h0 : 0 < a := by linarith
 have h1 : 0 < a-1 := by linarith
 refine le_trans (b:=(a-1)*(b/a-b/(a+2))) ?_ ?_
 ·gcongr
 ·field_simp
  linarith only [hp,mul_lt_mul_of_pos_right hu h0]
lemma r_pos {a : ℕ} (ha : 18 ≤ a) : 0 < ao a := by
 have hp := (d8 ha).1
 exact pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 17/60) hp) (by positivity)
lemma uE {a : ℕ} (ha : 18 ≤ a) : ao (a+2) < ao a := by
 have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hp : 0 < (a:ℝ)-1 := by linarith
 have ht := tb h (uB (by omega : 1 ≤ a) (by omega : a ≤ a+2))
  (T_nonneg (by omega)) (lh ha).2
 have h1 : (1+log a)/((a:ℝ)+2) < 1/4 := by
  rw [div_lt_iff₀ (by linarith : 0 < (a:ℝ)+2)]
  linarith [(cR.c9 h).2]
 rw [add_div] at h1
 have hr : 1/4 < ((a:ℝ)-1)*ao a := by
  have hl := (d8 ha).1
  have hx := mul_nonneg (sub_nonneg.mpr h) (r_pos ha).le
  linarith
 have h2 : ((a:ℝ)-1)*ao a = er a-aS a/a := by
  rw [ao,er,mul_div_cancel₀ _ hp.ne']
 have h3 : ((a:ℝ)+1)*ao (a+2) = er (a+2)-aS (a+2)/(a+2) := by
  rw [ao,Nat.cast_add,Nat.cast_ofNat,er,
   show (a:ℝ)+2-1 = a+1 by ring,mul_div_cancel₀ _ (by linarith : (a:ℝ)+1 ≠ 0)]
 have h4 : ((a:ℝ)-1)*(((a:ℝ)+1)*ao (a+2)-((a:ℝ)-1)*ao a) < 1/4 := by
  rw [h2,h3]
  linarith only [tD h,ht,h1]
 apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((a:ℝ)-1)*((a:ℝ)+1))
 linarith only [h4,hr]
end ab.aq
namespace ab.aq
open Real ag Wallis
lemma m6 {x : ℝ} (hx : 18 ≤ x) : log x < 29/10+(x-18)/18 := by
 have ht := _root_.ab.Bound.jv
  (by decide +kernel : (Box.automatic 18).hi < 29/10)
 push_cast at ht
 linarith [cR.tangent (by linarith : 0 < x) (by norm_num : (0:ℝ) < 18)]
lemma oe {a : ℕ} (ha : 18 ≤ a) (he : Even a) :
  log a/2+38/1000 < (a:ℝ)*beta a := by
 have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hp : 0 < (a:ℝ) := by linarith
 have hl : (3*log a-2)/(2*(a:ℝ)) < 187/1000 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith [m6 h]
 linarith only [hl,iZ ha he,cR.b0.1]
lemma rM {a : ℕ} (ha : 18 ≤ a) (he : Even a) : 0 < beta a := by
 have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hh : 0 < (a:ℝ)*beta a := by linarith [oe ha he,(cR.c9 h).1]
 exact pos_of_mul_pos_right hh (by positivity)
lemma pJ {d a : ℝ} (ha : 18 ≤ a) (hd : d = a+2) :
  2/d ≤ log d-log a ∧ log d-log a ≤ 2/a := by
 have hp : 0 < d := by linarith
 have hq : 0 < a := by linarith
 simpa only [show d-a=2 by linarith] using And.intro (cR.support hp hq) (cR.tangent hp hq)
lemma gQ {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  -2*C-log (h d:ℝ) < ((d:ℝ)-1)*beta (d-2) := by
 have hx : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have ha : 18 ≤ d-2 := by omega
 have ha' : 18 ≤ (↑(d-2:ℕ):ℝ) := by exact_mod_cast ha
 have hh : (d:ℝ) = ↑(d-2:ℕ)+2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
 have he' := (bj (by omega) he).2
 have hb : (d:ℝ)-1 = ↑(d-2:ℕ)+1 := by linarith
 have hw := (mw (by omega : 1 ≤ d)).1
 rw [nU he] at hw
 have hu : 1/(4*(d:ℝ)) ≤ 1/(4*20) := by gcongr
 have hv : 2/(↑(d-2:ℕ):ℝ) ≤ 2/18 := by gcongr
 rw [hb]
 linarith only [hw,hu,hv,cR.b0.1,oe ha he',rM ha he',(pJ ha' hh).2]
end ab.aq
namespace ab.aq
open Real ag
lemma t4 {d a : ℝ} (hp : 0 < a) (hd : d = a+2)
  {v w b c L M : ℝ} (h : d*b = -L-v) (g : a*c = -M-w) :
  d^2*(c-b) = 2*(a*c)-d*(M-L) + (d*v-a*w) + 2*(2*(a*c)-a*w)/a := by
 subst d
 field_simp
 linear_combination -(a+2)*h+(a+2)*g
lemma s5 {a d x y A V B L : ℝ} (ha : 18 ≤ a) (hd : d = a+2)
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
lemma mg {d A : ℝ} (hd : 20 ≤ d) (hA : 1/4 < log d/2-A) :
  3/2*A < log d-121/100+5/(2*d) := by
 have hp : 0 < d := by linarith
 have h : 121/100 < (299/100+(d-20)/d)/4+3/8+5/(2*d) := by
  field_simp
  linarith
 linarith only [h,hA,(cR.eR hd).1]
lemma kJ {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  3/2*(d*alpha d) < (d:ℝ)^2*f2 d := by
 let a := d-2
 have ha : 18 ≤ a := by dsimp [a]; omega
 have he' : Even a := (bj (by omega) he).2
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have h' : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hh : (d:ℝ) = (a:ℝ)+2 := by exact_mod_cast (by dsimp [a]; omega : d=a+2)
 have hL : d*(kt a-kt d) < 6/5 := by
  rw [cY (by omega : 12 < a),cY (by omega : 12 < d),
   show (a:ℝ)+1 = (d:ℝ)-1 by linarith]
  exact mA h
 have h1 := eJ (by omega : 16 ≤ d) he
 have h2 := eJ (by omega : 16 ≤ a) he'
 rw [f2,t4 (by linarith : 0 < (a:ℝ)) hh (eM d) (eM a)]
 exact (mg h h1.AV).trans
  (s5 h' hh (cR.c9 h').1 (oe ha he') hL h2.AV h1.VA (pJ h' hh))
end ab.aq
namespace ab.aq
open Real ag Wallis
lemma i3 {d : ℝ} (hd : 20 ≤ d) : (299:ℝ)/100 < log d := by
 exact cR.jh.1.trans_le (log_le_log (by norm_num) hd)
lemma e8 {d A B : ℝ} (hd : 20 ≤ d)
  (ha : 1/4 < log d/2-A) (hb : log d/2+C-(3*log d-2)/(2*d) < B) :
  log d/2+1/20 < B ∧ 3/10 < B-A := by
 have hp : 0 < d := by linarith
 have ht : (3*log d-2)/(2*d) ≤ 7/40 := by
  rw [div_le_iff₀ (by positivity)]
  linarith [(cR.eR hd).2]
 constructor <;> linarith only [ht,ha,hb,cR.b0.1]
lemma ey {d A B r : ℝ} (hd : 20 ≤ d)
  (ha : 1/4 < log d/2-A) (ha' : log d/2-A < 1/3)
  (hb : log d/2+C-(3*log d-2)/(2*d) < B) (hr : r < 35/100) :
  7/12 < B-A/2-r+9*A/(4*d) := by
 have hp : 0 < d := by linarith
 have ht : (3*log d-2)/(2*d)-9*A/(4*d) < 1/20 := by
  field_simp
  linarith only [ha',(cR.eR hd).2,hd]
 linarith only [ht,hr,ha,hb,cR.b0.1,i3 hd]
lemma nH {d A B : ℝ} (hd : 20 ≤ d)
  (ha : 1/4 < log d/2-A) (ha' : log d/2-A < 1/3)
  (hb : log d/2+C-(3*log d-2)/(2*d) < B) :
  4/9 < B-A+3*A/d := by
 have hp : 0 < d := by linarith
 have ht : (3*log d-2)/(2*d) < 3*A/d := by
  field_simp
  linarith only [ha']
 linarith only [ht,hb,ha,cR.b0.1]
lemma extra {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  7/12 < (d:ℝ)*(beta (d-2)+1/2*f2 d-ao d-1/2*alpha d) ∧
  4/9 < (d:ℝ)*(beta (d-2)+f2 d-alpha d) := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have hh := eJ (by omega : 16 ≤ d) he
 have h0 := kJ hd he
 have h1 := ey h hh.AV hh.VA hh.lower (d8 (by omega : 18 ≤ d)).2
 have h2 := nH h hh.AV hh.VA hh.lower
 have h3 : 3/2*alpha d < (d:ℝ)*f2 d := by
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h0]
 rw [show 9*((d:ℝ)*alpha d)/(4*d) = 9*alpha d/4 by field_simp] at h1
 rw [show 3*((d:ℝ)*alpha d)/d = 3*alpha d by field_simp] at h2
 unfold f2 at h3 ⊢
 constructor <;> linarith only [h1,h2,h3]
end ab.aq
namespace ab.Angle
open Real MeasureTheory
def rad (x t : ℝ) := √(sin t^2+x*cos t^2)
def dh (s t : ℝ) := s*sin t+(1-s)*rad (1/2) t
def tU (x : ℝ) := x*√(1-x^2)+arcsin x
lemma bl (x : ℝ) : Continuous (rad x) := by unfold rad; fun_prop
lemma eF (s : ℝ) : Continuous (dh s) := by
 unfold dh
 have := bl (1/2)
 fun_prop
lemma qx {x : ℝ} (hx : x^2 < 1) : HasDerivAt tU (2*√(1-x^2)) x := by
 have hp : 0 < 1-x^2 := by linarith
 have hs : 0 < √(1-x^2) := by positivity
 have h1 : x ≠ -1 := by intro h; rw [h] at hx; norm_num at hx
 have h2 : x ≠ 1 := by intro h; rw [h] at hx; norm_num at hx
 have hd := hasDerivAt_id' x
 have hf := (hd.mul ((((hd.pow 2).const_sub 1).sqrt hp.ne'))).add
  (hasDerivAt_arcsin h1 h2)
 unfold tU
 convert! hf using 1
 simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,mul_one]
 field_simp
 nlinarith [sq_sqrt hp.le]
lemma uq : tU (1/√2) = 1/2+π/4 := by
 have he : 1/√2 = sin (π/4) := by
  rw [sin_pi_div_four]
  have h2 : 0 < √(2:ℝ) := by positivity
  field_simp
  norm_num
 have hf : 1/√2*√(1-(1/√2)^2) = (1:ℝ)/2 := by
  rw [div_pow,sq_sqrt (by norm_num)]
  norm_num
  rw [← pow_two,inv_pow,sq_sqrt (by norm_num),one_div]
 rw [tU,hf,he,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
lemma nZ (t : ℝ) :
  HasDerivAt (fun x => -√2*tU (cos x/√2)) (2*sin t*rad (1/2) t) t := by
 have hs : 0 < √(2:ℝ) := by positivity
 have hb : (cos t/√2)^2 < 1 := by
  rw [div_pow,sq_sqrt (by norm_num)]
  nlinarith [sin_sq_add_cos_sq t, sq_nonneg (sin t)]
 have hf := ((qx hb).comp t ((hasDerivAt_cos t).div_const (√2))).const_mul (-√2)
 have he : 1-(cos t/√2)^2 = sin t^2+1/2*cos t^2 := by
  rw [div_pow,sq_sqrt (by norm_num)]
  linarith only [sin_sq_add_cos_sq t]
 convert! hf using 1
 rw [he,rad]
 field_simp
lemma lr : mean (fun t => 2*sin t*rad (1/2) t) =
  √2*(1/π+1/2) := by
 have hc : Continuous (fun t => 2*sin t*rad (1/2) t) := by
  have := bl (1/2)
  fun_prop
 have he : tU (-(1/√2)) = -tU (1/√2) := by
  simp only [tU,neg_sq,arcsin_neg]
  ring
 rw [mean,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => nZ t)
  (hc.intervalIntegrable _ _),cos_pi,cos_zero,neg_div,he,uq]
 have := pi_pos
 field_simp
 ring
lemma oz : mean (fun t => rad (1/2) t^2) = 3/4 := by
 have he : (fun t => rad (1/2) t ^ 2) =
   fun t => (1:ℝ)/2+(1/2)*sin t^2 := by
  funext t
  rw [rad,sq_sqrt (by positivity)]
  linarith only [sin_sq_add_cos_sq t]
 rw [he,ea continuous_const (by fun_prop),c0,ba]
 change 1/2+(1/2)*H 2 = (3:ℝ)/4
 rw [rQ]
 norm_num
lemma gy (s : ℝ) :
  mean (fun t => dh s t ^ 2) = aM.dy s := by
 have he : (fun t => dh s t ^ 2) = fun t =>
   s^2*sin t^2+(1-s)^2*rad (1/2) t^2+(s*(1-s))*(2*sin t*rad (1/2) t) := by
  funext t
  unfold dh
  ring
 have := bl (1/2)
 rw [he,ea (by fun_prop) (by fun_prop),ea (by fun_prop) (by fun_prop),
  ba,ba,ba,lr,oz]
 rw [show mean (fun t => sin t^2) = 1/2 from rQ,aM.dy]
 ring
end ab.Angle
namespace ab.Angle
open Binomial Real Finset
def kernel (d n : ℕ) (z t : ℝ) :=
 (sin t)^(d-n)*(√((sin t)^2+z*(cos t)^2))^n
def ay (d n : ℕ) (z : ℝ) := mean (kernel d n z)
def cw (d n j : ℕ) (z t : ℝ) :=
 (w n j*z^j)*(sin t^(d-2*j)*cos t^(2*j))
lemma dd (d n : ℕ) (z : ℝ) : Continuous (kernel d n z) := by
 unfold kernel
 fun_prop
lemma pq (d n j : ℕ) (z : ℝ) : Continuous (cw d n j z) := by
 unfold cw
 fun_prop
lemma d4 {d n : ℕ} {z t : ℝ} (hd : n ≤ d) (ht : t ∈ Set.Ioo 0 π) :
  kernel d n z t = sin t^d * (√(1+z*(cos t)^2/(sin t)^2))^n := by
 have hs := sin_pos_of_mem_Ioo ht
 have he : sin t^2+z*cos t^2 = sin t^2*(1+z*cos t^2/sin t^2) := by field_simp
 unfold kernel
 rw [he,sqrt_mul (sq_nonneg _),sqrt_sq hs.le,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]
lemma sb {d n j : ℕ} {z t : ℝ} (hd : 2*j ≤ d) (ht : t ∈ Set.Ioo 0 π) :
  sin t^d*(w n j*(z*(cos t)^2/(sin t)^2)^j) = cw d n j z t := by
 have hs := sin_pos_of_mem_Ioo ht
 unfold cw
 rw [div_pow,mul_pow,← pow_mul,← pow_mul,
  show sin t^d = sin t^(d-2*j)*sin t^(2*j) by rw [← pow_add,Nat.sub_add_cancel hd]]
 field_simp
lemma lK {d n m : ℕ} (hn : 1 ≤ n) (hd : n < d) (ha : n ≤ 2*m)
  (hb : 2*m ≤ n+1) {z t : ℝ} (hz : 0 ≤ z) (ht : t ∈ Set.Ioo 0 π) :
  kernel d n z t ≤ ∑ j ∈ range (m+1), cw d n j z t := by
 have hs := sin_pos_of_mem_Ioo ht
 rw [d4 hd.le ht]
 refine (mul_le_mul_of_nonneg_left
  (rK hn ha hb (by positivity : 0 ≤ z*cos t^2/sin t^2)) (by positivity :
    0 ≤ sin t^d)).trans_eq ?_
 rw [T,mul_sum]
 apply sum_congr rfl
 intro j hj
 have := mem_range.mp hj
 exact sb (by omega) ht
lemma oH {d n m : ℕ} (hn : 1 ≤ n) (hd : n < d) (ha : n ≤ 2*m)
  (hb : 2*m ≤ n+1) {z : ℝ} (hz : 0 ≤ z) :
  ay d n z ≤ H d * S m (n*z/((d:ℝ)-1)) := by
 let s := range (m+1)
 let f := fun j : ℕ => cw d n j z
 have hc : ∀ j, Continuous (f j) := fun j => pq _ _ _ _
 have hf : Continuous (fun t => ∑ j ∈ s, f j t) := continuous_finsetSum _ (fun j _ => hc j)
 refine (bu (dd _ _ _) hf (fun _ ht => lK hn hd ha hb hz ht)).trans ?_
 rw [fi s f hc,S,mul_sum]
 apply sum_le_sum
 intro j hj
 have hj' : j < m+1 := mem_range.mp hj
 have hm : 2*j ≤ n+1 := by omega
 change mean (fun t => (w n j*z^j)*(sin t^(d-2*j)*cos t^(2*j))) ≤ _
 rw [ba]
 change w n j*z^j*cT (d-2*j) j ≤ _
 rw [show (n:ℝ)*z/((d:ℝ)-1) = ((n:ℝ)/(d-1:ℝ))*z by ring,mul_pow]
 linarith only [mul_le_mul_of_nonneg_right (oi hn hd hm) (pow_nonneg hz j)]
lemma bc {d n : ℕ} (hd : n ≤ d) {z : ℝ} (hz : 0 ≤ z) :
  0 < ay d n z := by
 refine (cA d).trans_le (bu (by fun_prop) (dd _ _ _) ?_)
 intro t ht
 have hs := sin_pos_of_mem_Ioo ht
 rw [d4 hd ht]
 apply le_mul_of_one_le_right (by positivity)
 apply one_le_pow₀
 rw [← Real.sqrt_one]
 exact Real.sqrt_le_sqrt (by simp; positivity)
end ab.Angle
namespace ab.Angle
open Binomial Real Finset
lemma kh (m : ℕ) {x : ℝ} (hx : 0 < x) (hu : x < 1) :
  √(1-x) * S m x < 1 := by
 have h : S m x < S (m+1) x := by
  conv_rhs => rw [S,sum_range_succ]
  rw [S]
  exact lt_add_of_pos_right _ (mul_pos (cU _) (by positivity))
 exact (mul_lt_mul_of_pos_left h (sqrt_pos_of_pos (by linarith : 0 < 1-x))).trans_le
  (normalized _ hx.le hu)
lemma eg {d n : ℕ} (hn : 1 ≤ n) (hd : n < d) {z : ℝ} (hz : 0 ≤ z)
  (hu : z < 1) :
  log (ay d n z/H d) ≤ Open.G (n*z/((d:ℝ)-1)) ∧
  (0 < z → log (ay d n z/H d) < Open.G (n*z/((d:ℝ)-1))) := by
 let m := (n+1)/2
 let x := (n:ℝ)*z/((d:ℝ)-1)
 have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hd1 : (n:ℝ) ≤ (d:ℝ)-1 := by
  have h : (n:ℝ)+1 ≤ d := by exact_mod_cast hd
  linarith
 have hdp : 0 < (d:ℝ)-1 := by linarith
 have hx : 0 ≤ x := by unfold x; positivity
 have hx' : x < 1 := (Open.dV hn1 hd1 hz).trans_lt hu
 have hs : 0 < 1-x := by linarith
 have hS : 0 < √(1-x) := by positivity
 have hp := cA d
 have hat := bc hd.le hz
 have hb : ay d n z/H d ≤ S m x := by
  rw [div_le_iff₀ hp,mul_comm]
  exact oH hn hd (by unfold m; omega) (by unfold m; omega) hz
 have hm := mul_le_mul_of_nonneg_left hb hS.le
 let a := √(1-x)*(ay d n z/H d)
 have ha : 0 < a := by unfold a; positivity
 have he : log a = -Open.G x + log (ay d n z/H d) := by
  unfold a Open.G
  rw [log_mul hS.ne' (div_pos hat hp).ne',log_sqrt hs.le]
  ring
 change log _ ≤ Open.G x ∧ (0 < z → log _ < Open.G x)
 constructor
 ·have hh : a ≤ 1 := hm.trans (normalized m hx hx')
  linarith only [he, log_nonpos ha.le hh]
 ·intro hz'
  have hh : a < 1 := hm.trans_lt (kh m
   (by unfold x; exact div_pos (mul_pos (by linarith) hz') hdp) hx')
  linarith only [he, log_neg ha hh]
lemma comparison {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
  log (ay (D+1) n (Open.Z B s)/H (D+1))/n ≤
   Open.fR D n / n + Open.step B s ∧
  (1 < s → log (ay (D+1) n (Open.Z B s)/H (D+1))/n <
    Open.fR D n / n + Open.step B s) := by
 have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
 have hn0 : 0 < (n:ℝ) := by exact_mod_cast hs.trans hn
 have hb1 : (s:ℝ) ≤ B := by exact_mod_cast hb
 have hv := Open.vertex hs hn hd hb
 have hm := eg (hs.trans hn) (Nat.lt_succ_of_le hd)
  (Open.jq hs1 hb1) ((Open.c3 hs1 hb1).trans_lt (by norm_num))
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
lemma tg {D : ℝ} {n : ℕ} (hn : 2 ≤ n) (hd : (n:ℝ) ≤ D) :
  0 < fR D n := by
 apply div_pos _ (by positivity)
 apply sum_pos'
 ·intro j hj
  have hj1 : (j:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hj
  exact lV (by simp) (hj1.trans hd)
 ·have ht : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < D := by linarith
  refine ⟨1,mem_range.mpr hn,?_⟩
  push_cast
  rw [row]
  apply positive _ (c6 (by norm_num) (by linarith))
  rw [bR]
  norm_num
  positivity
@[simp] lemma step_one (B : ℝ) : step B 1 = 0 := by
 simp [step,fR]
lemma tp {B : ℝ} {s : ℕ} (hs : 1 ≤ s) (hb : (s:ℝ) ≤ B) :
  0 ≤ step B s := by
 have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
 have hi : tot B s ≤ s * row B s := by
  unfold tot
  calc
   _ ≤ ∑ _i ∈ range s, row B s :=
    sum_le_sum fun i hi => tu (by simp) (by exact_mod_cast mem_range.mp hi) hb
   _ = _ := by simp
 have hh := lV hs' hb
 have ht : fR B s ≤ row B s := by
  rw [fR,div_le_iff₀ (by positivity)]
  linarith
 rw [← diag B hs, bm, i4, bd, ← arg]
 exact sub_nonneg.mpr (div_le_div_of_nonneg_right ht (by positivity))
end ab.Open
namespace ab.Angle
open Real
lemma lx {n d : ℕ} (hd : n ≤ d) : ay d n 0 = H d := by
 have eq : ∀ x ∈ Set.Ioo 0 π, kernel d n 0 x = sin x^d := by
  intro x hx
  rw [d4 hd hx]
  simp
 exact le_antisymm
  (bu (dd _ _ _) (by fun_prop) (fun x hx => (eq x hx).le))
  (bu (by fun_prop) (dd _ _ _) (fun x hx => (eq x hx).ge))
lemma gL {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D)
  (hb : s ≤ B) (hn' : 2 ≤ n) :
  log (ay (D+1) n (Open.Z B s)/H (D+1))/n <
   Open.fR D n / n + Open.step B s := by
 rcases hs.eq_or_lt with e|h
 ·subst s
  have hh := Open.tg hn' (by exact_mod_cast hd : (n:ℝ) ≤ D)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Nat.cast_one,Open.tT,lx (by omega),Open.step_one,
   div_self (cA _).ne',log_one,zero_div,add_zero]
  exact div_pos hh hn0
 ·exact (comparison hs hn hd hb).2 h
end ab.Angle
namespace ab.Angle
open Real Binomial Finset
def coeff (m j : ℕ) := c j*c (m-j)
def bS (m : ℕ) (x : ℝ) := ∑ j ∈ range (m+1), coeff m j*x^j
lemma kV (m j : ℕ) : 0 < coeff m j := mul_pos (cU _) (cU _)
lemma lA {m j : ℕ} (hj : j ≤ m) :
  (m.choose j : ℝ)*cT (2*(m-j)) j = coeff m j := by
 induction j with
 | zero => simp [coeff,jK]
 | succ j ih =>
  have hj' : j ≤ m := by omega
  let a := m-(j+1)
  have ha : m-j = a+1 := by unfold a; omega
  have hb : ((m.choose (j+1)):ℝ) = (m.choose j:ℝ)*((a:ℝ)+1)/(j+1:ℝ) := by
   rw [eq_div_iff (by positivity)]
   exact_mod_cast (show m.choose (j+1)*(j+1) = m.choose j*(a+1) by
    rw [Nat.choose_succ_right_eq,ha])
  have hm : cT (2*a) (j+1) =
    (2*(j:ℝ)+1)*cT (2*(m-j)) j/(2*(a:ℝ)+1) := by
   rw [eq_div_iff (by positivity),mul_comm,ha,Nat.mul_succ]
   simpa only [Nat.cast_mul,Nat.cast_ofNat] using f7 (2*a) j
  change _ * cT (2*a) (j+1) = c (j+1)*c a
  rw [hb,hm]
  calc
   _ = ((m.choose j:ℝ)*cT (2*(m-j)) j) *
     (((a:ℝ)+1)*(2*j+1)/(((j:ℝ)+1)*(2*a+1))) := by field_simp
   _ = _ := by
    rw [ih hj',coeff,ha]
    field_simp
    linear_combination (c j*(2*(j:ℝ)+1)/2) * dP a -
     (c a*(2*(a:ℝ)+1)/2)*dP j
lemma m4 (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
  kernel (2*m) (2*m) x t =
   ∑ j ∈ range (m+1), ((m.choose j:ℝ)*x^j) * (sin t^(2*(m-j))*cos t^(2*j)) := by
 rw [kernel,Nat.sub_self,pow_zero,one_mul,pow_mul,sq_sqrt (by positivity)]
 rw [add_comm, add_pow]
 apply sum_congr rfl
 intro j _
 rw [mul_pow,← pow_mul,← pow_mul]
 ring
lemma bX (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
  ay (2*m) (2*m) x = bS m x := by
 let f := fun (j : ℕ) (t : ℝ) => ((m.choose j:ℝ)*x^j) * (sin t^(2*(m-j))*cos t^(2*j))
 have hf : ∀ j, Continuous (f j) := by intro j; unfold f; fun_prop
 have he : kernel (2*m) (2*m) x = fun t => ∑ j ∈ range (m+1), f j t :=
  funext (m4 m hx)
 rw [ay,he,fi _ f hf,bS]
 apply sum_congr rfl
 intro j hj
 unfold f
 rw [ba,← lA (Nat.le_of_lt_succ (mem_range.mp hj)),cT]
 ring
lemma mc (m : ℕ) (hz : 0 ≤ (ag.z (2*m):ℝ)) :
  ay (2*m) (2*m) (ag.z (2*m)) = H (2*m) * ag.I (2*m) := by
 rw [bX m hz,jK,polynomial m _ rfl,bS,mul_sum]
 apply sum_congr rfl
 intro j _
 have hp := cU m
 unfold coeff
 field_simp
end ab.Angle
namespace ab.Angle
open Real Binomial Finset
def D (m : ℕ) : ℝ := 2*(m:ℝ)-1
def b5 (m j : ℕ) : ℝ := 2*D m*j+2*m
def part (m k : ℕ) (x : ℝ) := ∑ j ∈ range (k+1), coeff m j*x^j
lemma balance {m j : ℕ} (hj : j < m) :
  (2*((m:ℝ)-j)-1)*
    (2*D m*((j:ℝ)+1)*coeff m (j+1) - b5 m j*coeff m j) =
    4*j*m*coeff m j := by
 let a := m-(j+1)
 have ha : m-j = a+1 := by unfold a; omega
 have he : (m:ℝ)-j = a+1 := by
  rw [← Nat.cast_sub hj.le,ha,Nat.cast_add,Nat.cast_one]
 have h1 : 2*((j:ℝ)+1)*(2*(a:ℝ)+1)*coeff m (j+1) =
   (2*(j:ℝ)+1)*2*((a:ℝ)+1)*coeff m j := by
  rw [coeff, coeff,ha]
  change 2*((j:ℝ)+1)*(2*(a:ℝ)+1)*(c (j+1)*c a) = _
  linear_combination ((2*(a:ℝ)+1)*c a)*dP j - ((2*(j:ℝ)+1)*c j)*dP a
 rw [show (a:ℝ) = m-j-1 by linarith] at h1
 unfold b5 D
 linear_combination (2*(m:ℝ)-1)*h1
lemma tc {m j : ℕ} (hj : j < m) :
  b5 m j*coeff m j ≤ 2*D m*((j:ℝ)+1)*coeff m (j+1) := by
 have h : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
 have hp : 0 < 2*((m:ℝ)-j)-1 := by linarith
 apply le_of_mul_le_mul_left _ hp
 have hb := balance hj
 rw [mul_sub] at hb
 exact sub_nonneg.mp (hb.symm ▸ mul_nonneg
  (show 0 ≤ 4*(j:ℝ)*m by positivity) (kV _ _).le)
lemma kM (m k : ℕ) : part m (k+1) = fun x => part m k x + coeff m (k+1)*x^(k+1) := by
 funext t; rw [part,part,sum_range_succ]
lemma oP {m k : ℕ} (hk : k ≤ m) {x : ℝ} (hx : 0 ≤ x) :
  ∃ u, HasDerivAt (part m k) u x ∧
  2*m*part m k x ≤ 2*D m*(1-x)*u + b5 m k*coeff m k*x^k := by
 induction k with
 | zero =>
  refine ⟨0,?_,?_⟩
  ·rw [show part m 0 = fun _ => coeff m 0 by funext t; simp [part]]
   exact hasDerivAt_const _ _
  ·simp [part,b5]
 | succ k ih =>
  obtain ⟨u,hu,he⟩ := ih (by omega)
  rw [kM]
  refine ⟨_,hu.add (((hasDerivAt_id' x).pow (k+1)).const_mul (coeff m (k+1))),?_⟩
  have hh := mul_le_mul_of_nonneg_right (tc hk) (pow_nonneg hx k)
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,b5] at he hh ⊢
  linarith only [he,hh]
lemma oB (k : ℕ) :
  D (k+1)*coeff (k+1) k = ((k:ℝ)+1)*coeff (k+1) (k+1) := by
 rw [coeff,coeff,Nat.sub_self,sJ,show k+1-k = 1 by omega]
 have hc : c 1 = 1/2 := by
  have := dP 0
  norm_num at this
  linarith
 rw [hc,D,Nat.cast_add,Nat.cast_one]
 linarith only [dP k]
lemma gW {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x)
  (hu : x ≤ ((m:ℝ)-1)/D m) :
  ∃ u, HasDerivAt (bS m) u x ∧
  2*m*bS m x ≤ 2*D m*(1-x)*u := by
 obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
 have hd : 0 < D (k+1) := by unfold D; push_cast; linarith
 have ht : D (k+1)*x ≤ (k:ℝ) := by
  rw [Nat.cast_succ,add_sub_cancel_right,le_div_iff₀ hd,mul_comm] at hu
  exact hu
 have h1 := balance (show k < k+1 by omega)
 rw [Nat.cast_add,Nat.cast_one,show 2*((k:ℝ)+1-k)-1 = 1 by ring,one_mul] at h1
 have h2 : b5 (k+1) (k+1) = 4*((k:ℝ)+1)^2 := by unfold b5 D; push_cast; ring
 have hl : b5 (k+1) (k+1)*coeff (k+1) (k+1)*x ≤
   2*D (k+1)*((k:ℝ)+1)*coeff (k+1) (k+1) - b5 (k+1) k*coeff (k+1) k := by
  rw [h1,h2]
  apply le_of_mul_le_mul_left _ hd
  have hp := kV (k+1) (k+1)
  linarith only [mul_le_mul_of_nonneg_right ht
   (show 0 ≤ 4*((k:ℝ)+1)^2*coeff (k+1) (k+1) by positivity),
   congrArg (fun t => 4*(k:ℝ)*(k+1)*t) (oB k)]
 obtain ⟨u,hu',he⟩ := oP (Nat.le_succ k) hx
 change ∃ u, HasDerivAt (part (k+1) (k+1)) u x ∧
  2*(↑(k+1:ℕ):ℝ)*part (k+1) (k+1) x ≤ _
 rw [kM]
 refine ⟨_,hu'.add (((hasDerivAt_id' x).pow (k+1)).const_mul (coeff (k+1) (k+1))),?_⟩
 have hh := mul_le_mul_of_nonneg_right hl (pow_nonneg hx k)
 simp only [b5,Nat.cast_succ,Nat.add_sub_cancel,pow_succ,D] at he hh ⊢
 linarith only [he,hh]
end ab.Angle
namespace ab.Angle
open Real Binomial Finset
def W (t : ℕ) (x : ℝ) : ℝ := -log (ay t t x)
lemma rS {x : ℝ} (hx : 0 ≤ x) :
  W 2 x = log (2/(1+x)) := by
 have hc : c 1 = 1/2 := by
  have h := dP 0
  norm_num at h
  linarith
 have hi : ay 2 2 x = (2/(1+x))⁻¹ := by
  rw [show 2 = 2*1 by rfl,bX 1 hx,bS]
  norm_num [sum_range_succ,coeff,hc]
  ring
 rw [W,hi,log_inv,neg_neg]
lemma gU (d : ℕ) : (ag.z d:ℝ) = ((d:ℝ)-2)/(2*((d:ℝ)-1)) := by
 unfold ag.z
 push_cast
 rfl
lemma ee {d : ℕ} (hd : 2 ≤ d) :
  0 ≤ (ag.z d:ℝ) ∧ (ag.z d:ℝ) ≤ 1/2 := by
 have h : 2 ≤ (d:ℝ) := by exact_mod_cast hd
 have h1 : 0 < (d:ℝ)-1 := by linarith
 rw [gU]
 exact ⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
lemma lB {d : ℕ} (hd : 4 ≤ d) {x : ℝ} (hx : 0 ≤ x)
  (hu : x ≤ ag.z d) :
  W 2 (ag.z d) + 2/((d:ℝ)-1)*Open.G (ag.z d) ≤
  W 2 x + 2/((d:ℝ)-1)*Open.G x := by
 have hb := ee (by omega : 2 ≤ d)
 have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have h := aJ.aD
  (f := fun z => log (1+z) - 2/((d:ℝ)-1)*Open.G z) hu (by
    intro z hz
    have ha : 0 ≤ z := hx.trans hz.1
    have hi : z ≤ 1/2 := hz.2.trans hb.2
    have hr : 0 < 1+z := by linarith
    have hv : 0 < 1-z := by linarith
    have hf := (((hasDerivAt_id' z).const_add 1).log hr.ne').sub
     ((Open.i5 (by linarith : z < 1)).const_mul (2/((d:ℝ)-1)))
    refine ⟨_,hf,?_⟩
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd') (by linarith : 0 ≤ 1-z),hi])
 have hbn := hb.1
 rw [rS hb.1,rS hx,log_div (by norm_num) (by positivity),
  log_div (by norm_num) (by positivity)]
 linarith only [h]
lemma rx (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < bS m x := by
 rw [← bX m hx]
 exact bc le_rfl hx
lemma kv {d : ℕ} (hd : 2 ≤ d) (he : Even d) {x : ℝ} (hx : 0 ≤ x)
  (hu : x ≤ ag.z d) :
  W d (ag.z d) + (d:ℝ)/((d:ℝ)-1)*Open.G (ag.z d) ≤
  W d x + (d:ℝ)/((d:ℝ)-1)*Open.G x := by
 obtain ⟨m,hm⟩ := he
 have me : d = 2*m := by omega
 have hz := ee hd
 have hm' : 1 ≤ m := by omega
 have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
 have hdm : (d:ℝ) = 2*m := by exact_mod_cast me
 have hD : D m = (d:ℝ)-1 := by rw [D,hdm]
 have hp : 0 < (d:ℝ)-1 := by linarith
 have hv : (ag.z d:ℝ) = ((m:ℝ)-1)/D m := by
  rw [gU,hdm,D]
  have hl : 0 < 2*(m:ℝ)-1 := by linarith
  field_simp
 have hf := aJ.aD
  (f := fun z => log (bS m z) - (d:ℝ)/((d:ℝ)-1)*Open.G z) hu (by
    intro z hz'
    have ha := hx.trans hz'.1
    have hb := hz'.2.trans hz.2
    have hq : 0 < 1-z := by linarith
    have hs := rx m ha
    obtain ⟨u,hh,hl⟩ := gW hm' ha (hz'.2.trans_eq hv)
    have hder := (hh.log hs.ne').sub
     ((Open.i5 (by linarith : z < 1)).const_mul ((d:ℝ)/((d:ℝ)-1)))
    refine ⟨_,hder,?_⟩
    rw [hD,← hdm] at hl
    field_simp
    linarith only [hl])
 rw [W,W,me,bX _ (by rw [← me]; exact hz.1),bX _ hx]
 rw [← me]
 linarith only [hf]
end ab.Angle
namespace ab.Angle
open Real
def eW (w f : ℝ → ℝ) (n : ℕ) := mean fun t => w t * f t ^ n
structure ed (w f : ℝ → ℝ) : Prop where
 wc : Continuous w
 fc : Continuous f
 wn : ∀ t ∈ Set.Ioo 0 π, 0 ≤ w t
 fn : ∀ t ∈ Set.Ioo 0 π, 0 ≤ f t
 pos : ∀ n, 0 < eW w f n
lemma square {w f : ℝ → ℝ} (h : ed w f) (k : ℕ) :
  (eW w f (k+1))^2 ≤ eW w f k * eW w f (k+2) := by
 let X := eW w f k
 let Y := eW w f (k+1)
 have hw := h.wc
 have hf := h.fc
 have ha : mean (fun t => (2*X*Y)*(w t*f t^(k+1))) ≤
   mean (fun t => X^2*(w t*f t^(k+2)) + Y^2*(w t*f t^k)) := by
  apply bu (by fun_prop) (by fun_prop)
  intro t ht
  have h0 := mul_nonneg (h.wn _ ht) (pow_nonneg (h.fn _ ht) k)
  simp only [pow_add,pow_one]
  linarith only [mul_nonneg h0 (sq_nonneg (X*f t - Y))]
 rw [ba,ea (by fun_prop) (by fun_prop),ba,ba] at ha
 change 2*X*Y*Y ≤ X^2*eW w f (k+2) + Y^2*X at ha
 change Y^2 ≤ X*eW w f (k+2)
 apply le_of_mul_le_mul_left _ (h.pos k : 0 < X)
 linarith only [ha]
lemma hF {w f : ℝ → ℝ} (h : ed w f) (k : ℕ) :
  2*log (eW w f (k+1)) ≤ log (eW w f k)+log (eW w f (k+2)) := by
 have hv := log_le_log (pow_pos (h.pos _) _) (square h k)
 rw [log_pow,log_mul (h.pos k).ne' (h.pos _).ne'] at hv
 norm_num at hv
 exact hv
lemma between {u : ℕ → ℝ} (hc : ∀ j, 2*u (j+1) ≤ u j + u (j+2))
  {a b i : ℕ} (ha : u a < 0) (hb : u b < 0) (hl : a ≤ i) (hr : i ≤ b) : u i < 0 := by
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
 have h : ∀ j, i ≤ j → 0 ≤ u j := by
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact hp
  | succ j h ih => exact ih.trans (up j (hl.trans h) ih).le
 exact hb.not_ge (h b hr)
lemma interpolate {w f : ℝ → ℝ} (h : ed w f)
  {p q : ℝ} {a b i : ℕ}
  (ha : p+a*q < -log (eW w f a)) (hb : p+b*q < -log (eW w f b))
  (hl : a ≤ i) (hr : i ≤ b) :
  p+i*q < -log (eW w f i) := by
 let u (j : ℕ) := p+j*q+log (eW w f j)
 have hc : ∀ j, 2*u (j+1) ≤ u j + u (j+2) := by
  intro j
  unfold u
  push_cast
  linarith only [hF h j]
 have h1 : u a < 0 := by unfold u; linarith
 have h2 : u b < 0 := by unfold u; linarith
 have he := between hc h1 h2 hl hr
 unfold u at he
 linarith
end ab.Angle
namespace ab.Angle
open Real
lemma bQ {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : sin t ≤ rad x t := by
 unfold rad
 apply le_sqrt_of_sq_le
 exact le_add_of_nonneg_right (by positivity)
lemma eL {s : ℝ} (hu : s ≤ 1) (t : ℝ) : sin t ≤ dh s t := by
 unfold dh
 linarith only [mul_le_mul_of_nonneg_left (bQ (by norm_num : (0:ℝ) ≤ 1/2) t)
  (sub_nonneg.mpr hu)]
lemma ma {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (t : ℝ) :
  dh s t ≤ rad ((1-s)/2) t := by
 let a := rad (1/2) t
 have hy : a^2 = sin t^2+1/2*cos t^2 := sq_sqrt (by positivity)
 have hv : 0 ≤ s*(1-s)*(sin t-a)^2 :=
  mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hu)) (sq_nonneg _)
 apply le_sqrt_of_sq_le
 change (s*sin t + (1-s)*a)^2 ≤ _
 linarith only [hv,congrArg (fun r => (1-s)*r) hy]
def one (_ : ℝ) := (1:ℝ)
lemma fF {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, sin t ≤ f t) :
  ed one f := by
 refine ⟨continuous_const,hf,fun _ _ => zero_le_one,
  fun t ht => (sin_pos_of_mem_Ioo ht).le.trans (h t),?_⟩
 intro n
 refine (cA n).trans_le (bu (by fun_prop) (by unfold one; fun_prop) ?_)
 intro t ht
 rw [one,one_mul]
 exact pow_le_pow_left₀ (sin_pos_of_mem_Ioo ht).le (h t) _
lemma fN (t : ℕ) (x : ℝ) : eW one (rad x) t = ay t t x := by
 unfold ay kernel
 simp [eW,one,rad]
lemma qh {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (n : ℕ) :
  W n ((1-s)/2) ≤ -log (eW one (dh s) n) := by
 have hp := (fF (eF _) (eL hu)).pos n
 rw [W,← fN]
 apply neg_le_neg
 apply log_le_log hp
 have hf := eF s
 have hg := bl ((1-s)/2)
 apply bu (by unfold one; fun_prop) (by unfold one; fun_prop)
 intro t ht
 exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
  ((sin_pos_of_mem_Ioo ht).le.trans (eL hu t)) (ma hs hu t) _) zero_le_one
lemma f3 {x p q : ℝ} (hx : 0 ≤ x) {a b i : ℕ}
  (ha : p+a*q < W a x) (hb : p+b*q < W b x)
  (hl : a ≤ i) (hr : i ≤ b) : p+i*q < W i x := by
 have hv := fF (bl x) (bQ hx)
 simp only [W, ← fN] at ha hb ⊢
 exact interpolate hv ha hb hl hr
lemma gG {s p q : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) {b i : ℕ}
  (ha : p+2*q < -log (aM.dy s)) (hb : p+b*q < W b ((1-s)/2))
  (hl : 2 ≤ i) (hr : i ≤ b) : p+i*q < -log (eW one (dh s) i) := by
 have hv := fF (eF _) (eL hu)
 apply interpolate hv _ (hb.trans_le (qh hs hu b)) hl hr
 simpa only [eW,one,one_mul,gy,Nat.cast_ofNat] using ha
end ab.Angle
namespace ab.Angle
open Real ag
lemma ue {d : ℕ} (hd : 2 ≤ d) :
  Open.G (z d) = log (2*((d:ℝ)-1)/d)/2 := by
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 rw [← gF (by omega : 1 ≤ D),nW (by omega : 1 ≤ D),Nat.cast_succ,add_sub_cancel_right]
lemma uo {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
  W d (z d) = -log (h d:ℝ) - log (M d) - log (2*((d:ℝ)-1)/d)/2 := by
 have hz := ee hd
 have hx : 0 < 1-(z d:ℝ) := by linarith [hz.2]
 have hi : ay d d (z d) = (h d:ℝ) * (I d:ℝ) ∧ 0 < (h d:ℝ) := by
  obtain ⟨m,hm⟩ := he
  have hm' : d = 2*m := by omega
  rw [hm'] at hz ⊢
  rw [mc m hz.1,jK]
  exact ⟨rfl,Binomial.cU m⟩
 have hp : 0 < (I d:ℝ) :=
  pos_of_mul_pos_right (hi.1 ▸ bc le_rfl hz.1) hi.2.le
 rw [W,hi.1,log_mul hi.2.ne' hp.ne',M,log_mul (by positivity) hp.ne',
  log_sqrt hx.le,← ue hd,Open.G]
 ring
lemma gD {d : ℕ} (hd : 4 ≤ d) (he : Even d) (h : dw d) :
  2*alpha d + d*(beta d - ao d) < W d (z d) := by
 rw [uo (by omega) he]
 linarith only [h.jk hd he]
lemma double {d t : ℕ} (hd : 4 ≤ d) (he : Even d) (h : dw d)
  (ht : 2 ≤ t) (hu : t ≤ d) :
  2*alpha d + t*(beta d - ao d) <
   -log (eW one (dh (1/((d:ℝ)-1))) t) := by
 have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have hs : 1/((d:ℝ)-1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
 have hz : (1-1/((d:ℝ)-1))/2 = (z d:ℝ) := by
  rw [gU]
  field_simp
  ring
 apply gG (by positivity) hs _ _ ht hu
 ·linarith only [(h.pairs hd).2.2]
 ·rw [hz]
  exact gD hd he h
lemma single {d t : ℕ} (hd : 4 ≤ d) (he : Even d) (h : dw d)
  (ht : 2 ≤ t) (hu : t ≤ d) {x δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ z d)
  (hs : Open.G x + ((d:ℝ)-1)*ao d ≤ Open.G (z d) + ((d:ℝ)-1)*δ) :
  alpha d + t*(beta d - δ) < W t x := by
 have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have hm : ∀ y : ℝ, 0 ≤ y →
   (y/((d:ℝ)-1))*Open.G x + y*ao d ≤
     (y/((d:ℝ)-1))*Open.G (z d) + y*δ := by
  intro y hy
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs hy]
 apply f3 hx (a:=2) (b:=d) _ _ ht hu
 ·have ht2 := (h.pairs hd).2.1
  rw [← rS (ee (by omega : 2 ≤ d)).1] at ht2
  push_cast
  linarith only [hm 2 (by norm_num),lB hd hx hx',ht2]
 ·linarith only [hm d (by positivity), kv (by omega : 2 ≤ d) he hx hx',
   gD hd he h,(h.nonneg hd).1]
end ab.Angle
namespace ab.Angle
open Real ag
lemma kQ {D s B : ℕ} (hs : 1 ≤ s) (hd : s ≤ D) (hb : s ≤ B) :
  (0 ≤ Open.Z B s ∧ Open.Z B s ≤ z (D+1)) ∧
  Open.G (Open.Z B s) + (D:ℝ)*ao (D+1) ≤
   Open.G (z (D+1)) + (D:ℝ)*Open.step B s := by
 have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
 have hd1 : (s:ℝ) ≤ D := by exact_mod_cast hd
 have hb1 : (s:ℝ) ≤ B := by exact_mod_cast hb
 have hp : 0 < (D:ℝ) := by linarith
 have hq : 0 < (s:ℝ) := by linarith
 have hh : 1 ≤ D := hs.trans hd
 have he : (z (D+1):ℝ) = Open.Z D D := by
  rw [← gF hh,Open.arg]
  field_simp
 rw [he,← n7 hh]
 refine ⟨⟨Open.jq hs1 hb1,(Open.lz hs1 le_rfl hb1).trans ?_⟩,?_⟩
 ·unfold Open.Z
  rw [show (s:ℝ)+2-s = 2 by ring,show (D:ℝ)+2-D = 2 by ring]
  field_simp
  linarith
 ·have hu := Open.vertex hs hd le_rfl hb
  have hv := Open.dD (D:=D) hh
  rw [mul_div_cancel_left₀ _ hp.ne'] at hu hv
  field_simp at hu hv
  linarith only [hu,hv]
lemma qE {D s B t : ℕ} (hD : 4 ≤ D+1) (he : Even (D+1))
  (h : dw (D+1)) (hs : 1 ≤ s) (hd : s ≤ D) (hb : s ≤ B)
  (ht : 2 ≤ t) (hu : t ≤ D+1) :
  alpha (D+1) + t*beta (D+1) <
   W t (Open.Z B s) + t*Open.step B s := by
 obtain ⟨⟨hl,hr⟩,hf⟩ := kQ hs hd hb
 have hg : Open.G (Open.Z B s) + ((↑(D+1:ℕ):ℝ)-1)*ao (D+1) ≤
  Open.G (z (D+1)) + ((↑(D+1:ℕ):ℝ)-1)*Open.step B s := by
  push_cast
  simpa only [add_sub_cancel_right] using hf
 linarith only [single hD he h ht hu hl hr hg]
end ab.Angle
namespace ab.aq
open Real ag
lemma oo {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  ao d < alpha d ∧ 1/(9*((d:ℝ)-1)) < alpha d ∧
  2*alpha d+beta d-ao d < 23/80 ∧
  2*(alpha d+beta d-ao d) < 23/80+4/(9*((d:ℝ)-1)) := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have hn : 0 < (d:ℝ)-1 := by linarith
 have ha := eJ (by omega : 16 ≤ d) he
 have hb := lq (by omega : 18 ≤ d) he
 have hr := d8 (by omega : 18 ≤ d)
 have h1 : 1 < d*alpha d := by linarith [ha.VA,i3 h]
 have h2 : (d:ℝ)*(1/(9*((d:ℝ)-1))) < 1 := by field_simp; linarith
 have h3 : (d:ℝ)*(2*alpha d+beta d-ao d) < d*(23/80:ℝ) := by
  linarith only [ha.AV,hb,hr.1,cR.b0.2,(cR.eR h).2,h]
 have h4 : (d:ℝ)*(2*(alpha d+beta d-ao d)) < d*(23/80:ℝ) := by
  linarith only [ha.AV,hb,hr.1,cR.b0.2,(cR.eR h).2,h]
 exact ⟨lt_of_mul_lt_mul_left (by linarith [hr.2] : d*ao d < (d:ℝ)*alpha d) hp.le,
  lt_of_mul_lt_mul_left (h2.trans h1) hp.le,lt_of_mul_lt_mul_left h3 hp.le,
  (lt_of_mul_lt_mul_left h4 hp.le).trans (lt_add_of_pos_right _ (by positivity))⟩
lemma q6 {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  2*ah d < d*beta d := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have h1 := (e8 h (eJ (by omega) he).AV (iZ (by omega) he)).1
 have ht := (lh (by omega : 18 ≤ d)).2
 have hb := rM (by omega) he
 have hu : 4*beta d ≤ d*beta d := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ (d:ℝ)) hb.le
 have hx : ah d = beta d+aS d/d := by unfold beta; ring
 have hv : aS d/d < beta d := (div_lt_iff₀ hp).mpr (by linarith)
 linarith only [hu,hx,hv]
lemma high {d : ℕ} (hd : 20 ≤ d) (he : Even d) : dw d := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have h0 : 18 ≤ d := by omega
 have hp : 0 < (d:ℝ) := by linarith
 have ha := eJ (by omega : 16 ≤ d) he
 have hV := (e8 h ha.AV (iZ h0 he)).2
 have hr := d8 h0
 have hg := kJ hd he
 have hl := extra hd he
 have hu := oo hd he
 refine ⟨rM h0 he,?_,gQ hd he,hg,hl.1,hl.2,fe hd he,
  hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,?_,q6 hd he⟩
 ·have h1 : 0 < (d:ℝ)*alpha d := by linarith only [i3 h,ha.VA]
  have h2 := pos_of_mul_pos_right (lt_trans (mul_pos (by norm_num) h1) hg) (sq_nonneg _)
  have h3 := uE (by omega : 18 ≤ d-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ d)] at h3
  rw [f2] at h2
  linarith only [h2,h3]
 ·linarith only [hV,hr.1]
end ab.aq
namespace ab.ag
lemma cu {d : ℕ} (hd : 4 ≤ d) (he : Even d) : dw d := by
 by_cases hh : d ≤ 18
 ·exact l2 ⟨hd,hh,he⟩
 ·refine _root_.ab.aq.high ?_ he
  obtain ⟨k,hk⟩ := he
  omega
end ab.ag
namespace ab.ag
open Real
lemma jU {f : ℕ → ℝ} (step : ∀ k : ℕ, 4 ≤ k → Even k → f k < f (k-2))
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
lemma dI {d a : ℕ} (ha : 2 ≤ a) (had : a ≤ d) (he : Even a) (hd : Even d) :
  beta d ≤ beta a :=
 jU (fun _ hk he' => sub_pos.mp ((cu hk he').nonneg hk).2) ha had he hd
lemma sum_mono {d a : ℕ} (ha : 2 ≤ a) (had : a ≤ d) (he : Even a) (hd : Even d) :
  beta d+ao d ≤ beta a+ao a :=
 jU (f:=fun k => beta k+ao k) (fun _ hk he' => (cu hk he').fall)
  ha had he hd
lemma pairs {d : ℕ} (hd : 4 ≤ d) (he : Even d) :
  max (alpha d + beta d) (2*alpha d + beta d - ao d) < log (4/3) ∧
  alpha d + 2*(beta d - ao d) < Angle.W 2 (z d) ∧
  2*(alpha d + beta d - ao d) <
   -log (Angle.eW Angle.one (Angle.dh (1/((d:ℝ)-1))) 2) := by
 rw [Angle.rS (Angle.ee (by omega : 2 ≤ d)).1]
 simpa only [Angle.eW,Angle.one,one_mul,Angle.gy] using (cu hd he).pairs hd
end ab.ag
namespace ab.Angle
open Real ag
lemma ki {D s B t : ℕ} (hd : 4 ≤ D+1) (he : Even (D+1))
  (hs : 1 ≤ s) (hb : s ≤ B) (hd' : s ≤ D) (ht : 2 ≤ t) (hu : t ≤ D+1) :
  alpha (D+1) + t*beta (D+1) <
   W t (Open.Z B s) + t*Open.step B s :=
 qE hd he (cu hd he) hs hd' hb ht hu
lemma oF {d t : ℕ} (hd : 4 ≤ d) (he : Even d) (ht : 2 ≤ t) (hu : t ≤ d) :
  2*alpha d + t*(beta d - ao d) <
   -log (eW one (dh (1/((d:ℝ)-1))) t) :=
 double hd he (cu hd he) ht hu
end ab.Angle
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : dW V} {X : eH V}
lemma rp (G : SimpleGraph V) (X : eH V) :
  (ax G).filter (nX G X) = Fintype.piFinset (fun i => cross (cS G i) (X i)) := by
 ext m
 rw [mem_filter,dg,Fintype.mem_piFinset]
 simp only [fD]
 exact ⟨And.right,fun h => ⟨fun i => (h i).tobf,h⟩⟩
def multiplicity (G : SimpleGraph V) := ∏ i, ((deg G i/2).factorial : ℝ)
lemma multiplicity_pos (G : SimpleGraph V) : 0 < multiplicity G :=
 prod_pos (fun _ _ => by exact_mod_cast Nat.factorial_pos _)
lemma rf (hx : aY G X) :
  ∑ m ∈ ax G, (if nX G X m then (1:ℝ) else 0) =
   if Balanced G X then multiplicity G else 0 := by
 rw [← sum_filter]
 by_cases hb : Balanced G X
 ·rw [if_pos hb,rp,sum_const,nsmul_eq_mul,mul_one,Fintype.card_piFinset,Nat.cast_prod]
  exact prod_congr rfl fun i _ => by rw [pg (hx.sub i) (hb i)]; rfl
 ·have h : (ax G).filter (nX G X) = ∅ := by
   apply eq_empty_of_forall_notMem
   exact fun _ hm => hb ((mem_filter.mp hm).2.balanced hx)
  rw [if_neg hb,h,sum_empty]
lemma s0 (G : SimpleGraph V) :
  ((directed G).filter (Balanced G)).card = epsilon G := by
 rw [cq]
 have he : (directed G).filter (Balanced G) =
   univ.filter (fun X : eH V => aY G X ∧ Balanced G X) := by
  ext; simp
 rw [he,Fintype.card_subtype]
lemma mo (G : SimpleGraph V) :
  total G univ = (epsilon G:ℝ)*multiplicity G := by
 have h (m : dW V) (hm : m ∈ ax G) :
   b6 G univ m = ∑ X ∈ directed G, if nX G X m then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,b6,kB hm]; rfl
 rw [total,sum_congr rfl h,sum_comm]
 have h1 (X : eH V) (hx : X ∈ directed G) := rf (lS.mp hx)
 rw [sum_congr rfl h1,← sum_filter,sum_const,nsmul_eq_mul,s0]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
lemma nc (a : ℕ) :
  (count (2*a) : ℝ) = a.factorial * (2:ℝ)^a * Angle.H (2*a) := by
 induction a with
 | zero => simp
 | succ a ih =>
  rw [Nat.mul_succ,c5,Angle.fj,Nat.factorial_succ,pow_succ]
  push_cast
  rw [ih]
  field_simp
def scale (d : ℕ) := (2:ℝ)^(d/2)*Angle.H d
lemma gZ (d : ℕ) : 0 < scale d := mul_pos (by positivity) (Angle.cA d)
lemma count_eq {d : ℕ} (he : Even d) :
  (count d:ℝ) = (d/2).factorial*scale d := by
 obtain ⟨k,hk⟩ := he
 rw [scale,show d=2*k by omega,nc,Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
  mul_assoc]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {X : eH V}
lemma lj (he : af G) :
  ((ax G).card:ℝ) = multiplicity G * ∏ i, scale (deg G i) := by
 rw [ax,Fintype.card_piFinset,Nat.cast_prod,multiplicity,← prod_mul_distrib]
 refine prod_congr rfl fun i _ => ?_
 rw [dj]
 exact count_eq (he i)
lemma formula (he : af G) :
  (epsilon G:ℝ) = F G univ * ∏ i, scale (deg G i) := by
 have hp := multiplicity_pos G
 have hq : 0 < ∏ i, scale (deg G i) := prod_pos fun _ _ => gZ _
 rw [F,mo,lj he]
 field_simp
lemma mZ (he : af G) :
  log (epsilon G) = log (F G univ) + ∑ i, log (scale (deg G i)) := by
 have hq : 0 < ∏ i, scale (deg G i) := prod_pos fun _ _ => gZ _
 rw [formula he,log_mul (nb he _).ne' hq.ne',log_prod (fun _ _ => (gZ _).ne')]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag
def term (p : ℕ → ℝ) (d n : ℕ) : ℝ :=
 if n = d then p d else Open.fR (↑(d-1:ℕ)) n
def ju (d s : ℕ) :=
 if s = d then beta d else Open.step (↑(d-1:ℕ)) s
lemma qH {p : ℕ → ℝ} {s d : ℕ} (hp : ah d ≤ p d) (hs : 1 ≤ s) (hd : s ≤ d) :
  ju d s ≤ term p d s-term p d (s-1) := by
 rw [term,term,ju,if_neg (by omega : s-1 ≠ d)]
 by_cases hh : s = d
 ·subst s
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [if_true,Nat.succ_eq_add_one,Nat.add_sub_cancel]
  linarith only [nM D,hp]
 ·simp [hh,Open.step]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i : V}
def aI (G : SimpleGraph V) (p : ℕ → ℝ) := ∀ i, ah (deg G i) ≤ p (deg G i)
def Full (G : SimpleGraph V) (S : Finset V) (i : V) := size G S i = deg G i
def coeff (G : SimpleGraph V) (S : Finset V) (i : V) := ju (deg G i) (size G S i)
def dK (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :=
 ∑ i ∈ S, term p (deg G i) (size G S i)
def aP (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :=
 dK G p S - log (F G S)
def bD (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) (v : V) :=
 aP G p S - aP G p (S.erase v)
def bd (G : SimpleGraph V) (S : Finset V) (v : V) :=
 log (F G S) - log (F G (S.erase v))
lemma dY (G : SimpleGraph V) : aI G ah := fun _ => le_rfl
lemma size_pos (h : i ∈ ak G S v) : 0 < size G S i :=
 card_pos.mpr ⟨v,bx.mp h⟩
lemma size_drop (h : i ∈ ak G S v) : size G (S.erase v) i = size G S i-1 := by
 rw [size,size,bn h,card_erase_of_mem (bx.mp h)]
lemma cr (hi : i ≠ v) (h : i ∉ ak G S v) :
  size G (S.erase v) i = size G S i := by
 have hh : ak G (S.erase v) i = ak G S i := by
  ext j
  by_cases hj : j = v
  ·subst j
   exact iff_of_false (fun x => (mem_erase.mp (au.mp x).2.1).1 rfl) (mt bx.mp h)
  ·simp [hi,hj]
 rw [size,hh]; rfl
lemma sS (hp : aI G p) (S : Finset V) (v : V) :
  term ah (deg G v) (size G S v) ≤ term p (deg G v) (size G S v) := by
 unfold term
 split
 ·exact hp v
 ·exact le_rfl
lemma erase_sub (G : SimpleGraph V) (S : Finset V) (v : V) :
  ak G S v ⊆ S.erase v := by
 intro i hi
 obtain ⟨_,h,e⟩ := au.mp hi
 exact mem_erase.mpr ⟨e.ne',h⟩
lemma reduction (hp : aI G p) (hv : v ∈ S) :
  term ah (deg G v) (size G S v) + ∑ i ∈ ak G S v, coeff G S i ≤
   dK G p S - dK G p (S.erase v) := by
 let f := fun i => term p (deg G i) (size G S i)-term p (deg G i) (size G (S.erase v) i)
 have hs : (∑ i ∈ ak G S v, coeff G S i) ≤ ∑ i ∈ S.erase v, f i := by
  rw [← sum_subset (erase_sub G S v) (f:=f) (by
   intro i hi hn
   simp only [f,cr (mem_erase.mp hi).1 hn,sub_self])]
  apply sum_le_sum
  intro i hi
  rw [coeff]
  dsimp only [f]
  rw [size_drop hi]
  exact qH (hp _) (size_pos hi) (size_le _ _ _)
 dsimp only [f] at hs
 rw [sum_sub_distrib] at hs
 rw [dK,dK,← add_sum_erase _ _ hv]
 linarith only [hs,sS hp S v]
lemma fC (hp : aI G p) (hv : v ∈ S) :
  term ah (deg G v) (size G S v) + (∑ i ∈ ak G S v, coeff G S i) - bd G S v ≤
   bD G p S v := by
 rw [bD,aP,aP,bd]
 linarith only [reduction hp hv]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {d a j : ℕ}
def bH (d j : ℕ) := term ah d (d-j)
def change (d j : ℕ) := bH d j - bH d (j+1)
def bw (d a : ℕ) : ℝ := ((d:ℝ)-a)/(2*((d:ℝ)-1)^2*((a:ℝ)-1))
def b4 (t : ℕ) : ℝ := ∑ j ∈ range t, (j:ℝ)/(j+1)
def bg (d t : ℕ) := ah d - bH d t
def Q (d t a : ℕ) := bg a t - bg d t + bw d a*b4 t
lemma k2 (d : ℕ) : bH d 0 = ah d := by simp [bH,term]
lemma cp (d : ℕ) (hd : 1 ≤ d) (hj : 1 ≤ j) :
  bH d j = Open.fR (↑(d-1:ℕ)) (d-j) := by
 rw [bH,term,if_neg (by omega : d-j ≠ d)]
lemma ic (hd : 1 ≤ d) : change d 0 = beta d := by
 rw [change,k2,cp d hd (by omega)]
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 simp only [zero_add]
 exact nM D
lemma d0 (hd : 1 ≤ d) (hj : 1 ≤ j) :
  change d j = Open.step (↑(d-1:ℕ)) (d-j) := by
 rw [change,cp d hd hj,cp d hd (by omega),Open.step,Nat.sub_sub]
lemma ua (d a : ℕ) : Q d 0 a = 0 := by
 simp [Q,b4,bg,k2]
lemma pk (d a j : ℕ) :
  Q d (j+1) a = Q d j a + (change a j-change d j+bw d a*(j:ℝ)/(j+1)) := by
 unfold Q bg change b4
 rw [sum_range_succ]
 ring
lemma tO (hd : 1 ≤ d) (ha : 1 ≤ a) : Q d 1 a = beta a - beta d := by
 rw [pk d a 0,ua,ic hd,ic ha]
 simp
lemma all_eq (d j : ℕ) : change d j - change d j + bw d d*(j:ℝ)/(j+1) = 0 := by
 simp [bw]
lemma cW (t : ℕ) : b4 t = (t:ℝ) - ag.q8 t := by
 induction t with
 | zero => simp [b4,ag.q8]
 | succ t ih =>
  have hh : ag.q8 (t+1) = ag.q8 t + 1/((t:ℚ)+1) := by
   simp only [ag.q8,List.range_succ,List.map_append,List.sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [b4,sum_range_succ,← b4,ih,hh]
  push_cast
  field_simp
  ring
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {a d t : ℕ}
lemma uh {x : ℝ} (hx : 8 ≤ x) : 1/2 < log x - 153/100 := by
 have h := Real.log_le_log (by norm_num : (0:ℝ) < 8) hx
 rw [show (8:ℝ) = 2^3 by norm_num, log_pow] at h
 push_cast at h
 linarith only [h,log_two_gt_d9]
lemma iU {x y : ℝ} (hx : 8 ≤ x) (hy : x ≤ y) :
  x^2*(log y-153/100) ≤ y^2*(log x-153/100) := by
 have hp : 0 < x := by linarith
 have hl := (le_div_iff₀ hp).mp (cR.tangent (hp.trans_le hy) hp)
 have hu := mul_le_mul_of_nonneg_left (uh hx).le
  (sub_nonneg.mpr (show x^2 ≤ y^2 by gcongr))
 linarith only [hu,mul_le_mul_of_nonneg_left hl hp.le,sq_nonneg (y-x)]
lemma o6 (ha : 8 ≤ a) (he : Even a) (hd : a ≤ d) :
  2*(log d-153/100) ≤ (d:ℝ)^2*(ah (a-2)-ah a) := by
 have hp : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
 have hl := iU (by exact_mod_cast ha : 8 ≤ (a:ℝ))
  (by exact_mod_cast hd : (a:ℝ) ≤ d)
 have hu := (cu (by omega : 4 ≤ a) he).fU
 apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
 linarith only [hl,mul_le_mul_of_nonneg_left hu.le (sq_nonneg (d:ℝ))]
lemma iD (ha : 6 ≤ a) (he : Even a) (hd : a ≤ d) (he' : Even d) :
  ((d:ℝ)-a)*(log d-153/100) ≤ (d:ℝ)^2*(ah a-ah d) := by
 suffices ht : ∀ b, a ≤ b → b ≤ d → Even b →
   ((b:ℝ)-a)*(log d-153/100) ≤ (d:ℝ)^2*(ah a-ah b) from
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
  have ht := ih (b-2) (by omega) hs.1 (by omega) (bj (by omega : 4 ≤ b) he'').2
  rw [Nat.cast_sub (by omega : 2 ≤ b),Nat.cast_ofNat] at ht
  linarith only [ht,o6 hs.2 he'' hu]
end ab.aj
namespace ab.Open
open Real Finset
open scoped Classical
def gj (x : ℝ) := G x - x/2
@[simp] lemma q3 : gj 0 = 0 := by simp [gj]
lemma ga {x : ℝ} (hx : x < 1) :
  HasDerivAt gj (x/(2*(1-x))) x := by
 unfold gj
 convert! (i5 hx).sub ((hasDerivAt_id' x).div_const 2) using 1
 have hp := sub_pos.mpr hx
 field_simp
 ring
lemma mB {x y : ℝ} (hx : 0 ≤ x) (hh : x ≤ y) (hy : y < 1) :
  gj x ≤ gj y := by
 refine aJ.aD hh ?_
 intro z hz
 exact ⟨_,ga (hz.2.trans_lt hy),div_nonneg (hx.trans hz.1)
  (mul_nonneg (by norm_num) (sub_nonneg.mpr (hz.2.trans hy.le)))⟩
lemma sX {x : ℝ} (hx : 0 ≤ x) (hy : x < 1) : 0 ≤ gj x :=
 q3 ▸ mB le_rfl hx hy
lemma oO {r x : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (hx : 0 ≤ x) (hu : x < 1) :
  gj (r*x) ≤ r^2*gj x := by
 let f := fun t => r^2*gj t - gj (r*t)
 have hh : f 0 ≤ f x := by
  apply aJ.aD hx
  intro t ht
  have hm := ht.2.trans_lt hu
  have hn := cm hr hs hm
  have hp := (ga hn).comp t ((hasDerivAt_id' t).const_mul r)
  refine ⟨_,((ga hm).const_mul (r^2)).sub hp,sub_nonneg.mpr ?_⟩
  change (r*t / (2*(1-r*t)))*(r*1) ≤ r^2*(t/(2*(1-t)))
  rw [show (r*t / (2*(1-r*t)))*(r*1) = r^2*t/(2*(1-r*t)) by ring,
   ← mul_div_assoc]
  have h0 := ht.1
  have h1 := sub_pos.mpr hm
  gcongr
  exact mul_le_of_le_one_left h0 hs
 simpa [f] using hh
lemma ov {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x < 1)
  (hr : 0 ≤ r) (hs : r ≤ 1) (hh : y ≤ r*x) : gj y ≤ r^2*gj x :=
 (mB hy hh (cm hr hs hu)).trans (oO hr hs hx hu)
end ab.Open
namespace ab.Open
open Real Finset
open scoped Classical
variable {D n j : ℝ}
lemma iA (_hd : 1 ≤ D) (hn : 1 ≤ n) (hh : 3*n ≤ 2*D) :
  1-2/n ≤ (1-1/D)^3 := by
 have hp : 0 < D := by linarith
 have ha : 0 < n := by linarith
 have hz : 1/D ≤ 1 := by rw [div_le_iff₀ hp]; linarith
 have hl : 3/D ≤ 2/n := (div_le_div_iff₀ hp ha).mpr hh
 have hx : 0 ≤ (1/D)^2*(3-1/D) :=
  mul_nonneg (sq_nonneg _) (by linarith)
 linear_combination hl + hx
lemma iF (hd : 1 ≤ D) (hn : 1 ≤ n) (hh : 3*n ≤ 2*D)
  (hj : 1 ≤ j) (hs : j ≤ n) :
  1-3/j ≤ (1-1/n)*(1-1/D)^3 := by
 have hv : 1/n ≤ 1 := (div_le_iff₀ (by linarith : 0 < n)).mpr (by linarith)
 have ht : 3/n ≤ 3/j := by gcongr
 have hm := mul_le_mul_of_nonneg_left (iA hd hn hh) (sub_nonneg.mpr hv)
 linear_combination ht + hm + 2 * sq_nonneg (1/n)
lemma g5 (hd : 1 ≤ D) (hn : 1 ≤ n) (hh : 3*n ≤ 2*D)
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
lemma fB (hn : 1 ≤ n) :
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
def d2 (D j : ℝ) := row D j - small D j
lemma kY (hj : 1 ≤ j) (hd : j ≤ D) :
  d2 D j = middle D j + gj (arg D j) := by
 have hp : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [d2,middle,gj,small,row,bR]
 field_simp
 ring
lemma qG (hj : 2 ≤ j) (hd : j ≤ D) :
  arg (D-1) (j-1)*(1-1/D)^2 = (1-2/j)*arg D j := by
 have hp : 0 < D := by linarith
 have hp' : 0 < D-1 := by linarith
 have hj' : 0 < j := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [bR,bR,show D-1+2-(j-1) = D+2-j by ring,one_sub_div hp.ne']
 field_simp
 ring
lemma mi (hj : 2 ≤ j) (hd : j ≤ D) :
  middle (D-1) (j-1)*(1-1/D)^3 = (1-3/j)*middle D j := by
 have hp : 0 < D := by linarith
 have hp' : 0 < D-1 := by linarith
 have hj' : 0 < j := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [middle,middle,show D-1+2-(j-1) = D+2-j by ring,one_sub_div hp.ne']
 field_simp
 ring
lemma mn (hj : 2 ≤ j) (hs : j ≤ n) (hh : 3*n ≤ 2*D) :
  (n+1)*d2 (D-1) (j-1) ≤ n*d2 D j := by
 have ht : j ≤ D := by linarith
 have ht' : j-1 ≤ D-1 := by linarith
 have h1 : 1 ≤ j := by linarith
 have h2 : 1 ≤ j-1 := by linarith
 have hd : 1 ≤ D := by linarith
 have hn : 1 ≤ n := by linarith
 have hn' : 0 < n := by linarith
 have hp : 0 < 1-1/D := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < D)).mpr (by linarith))
 have hx := g8 h1 ht
 have hx' := g8 h2 ht'
 have hu := c6 h1 ht
 have hi : 0 ≤ middle D j := by
  have : 0 ≤ j-2 := by linarith
  have : 0 < j-1 := by linarith
  have : 0 < D+2-j := by linarith
  unfold middle
  positivity
 have hb : middle (D-1) (j-1) ≤ (1-1/n)*middle D j := by
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  rw [mi hj ht,mul_right_comm _ (middle D j)]
  exact mul_le_mul_of_nonneg_right (iF hd hn hh h1 hs) hi
 have ha : arg (D-1) (j-1) ≤ (1-1/(2*n))*arg D j := by
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [qG hj ht,mul_right_comm _ (arg D j)]
  exact mul_le_mul_of_nonneg_right (g5 hd hn hh h1 hs) hx
 have hr : 0 ≤ 1-1/(2*n) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
 have hv := ov hx hx' hu hr (sub_le_self _ (by positivity)) ha
 rw [kY h1 ht,kY h2 ht',mul_add,mul_add]
 refine add_le_add ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ n+1)).trans ?_)
  ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ n+1)).trans ?_)
 ·rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (fB hn).1 hi
 ·rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (fB hn).2 (sX hx hu)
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
   ∑ j ∈ range n, d2 D (j+1) := by
 rw [← small_sum,← sum_add_distrib]
 simp [d2,tot]
lemma oJ (hh : 3*((n:ℝ)+1) ≤ 2*D) :
  ((n:ℝ)+2)*(∑ j ∈ range n, d2 (D-1) (j+1)) ≤
    ((n:ℝ)+1)*(∑ j ∈ range (n+1), d2 D (j+1)) := by
 rw [sum_range_succ',show d2 D ((0:ℕ)+1) = 0 by simp [d2,small],add_zero,
  mul_sum,mul_sum]
 refine sum_le_sum fun j hj => ?_
 have he : (j:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hj
 have ht := mn (by simp : (2:ℝ) ≤ j+2)
  (by linarith : (j:ℝ)+2 ≤ (n:ℝ)+1) hh
 rw [Nat.cast_succ,show (j:ℝ)+1+1 = j+2 by ring]
 rwa [show (n:ℝ)+1+1=n+2 by ring,show (j:ℝ)+2-1=j+1 by ring] at ht
lemma m9 {n : ℝ} (hn : 1 ≤ n) (hd : 1 < D) (hh : 3*n ≤ 2*D) :
  (n-1)*(n-2)/(6*(D-1)^3) ≤ n*(n-1)/(6*D^3) := by
 have hp : 0 < D := by linarith
 have hp' := sub_pos.mpr hd
 have h0 := iA hd.le hn hh
 have hm : 0 < n := by linarith
 rw [one_sub_div hm.ne',one_sub_div hp.ne',div_pow,div_le_div_iff₀ hm (by positivity)] at h0
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 have hn1 := sub_nonneg.mpr hn
 linear_combination 6*(n-1) * h0
lemma p7 (hd : 1 < D) (hh : 3*((n:ℝ)+1) ≤ 2*D) :
  fR (D-1) n ≤ fR D (n+1) := by
 have h1 := oJ hh
 have h2 := m9 (by simp : 1 ≤ (n:ℝ)+1) hd hh
 simp only [fR,partition,Nat.cast_succ,add_div]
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
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {a d t : ℕ}
lemma o1 (ht2 : 2 ≤ t) (ha : t ≤ a) (hd : a ≤ d)
  (hh : 3*(d-t) ≤ 2*(d-1)) : bH a t ≤ bH d t := by
 have ht : 1 ≤ t := by omega
 induction d,hd using Nat.le_induction with
 | base => exact le_rfl
 | succ d hd ih =>
  have hh' : 3*(d-t) ≤ 2*(d-1) := by omega
  refine (ih hh').trans ?_
  rw [cp _ (by omega : 1 ≤ d) ht,cp _ (by omega : 1 ≤ d+1) ht,
   Nat.add_sub_cancel,show d+1-t = d-t+1 by omega,Nat.cast_sub (by omega : 1 ≤ d),
   Nat.cast_one]
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (by omega : 1 < d)
  apply Open.p7 hd'
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add]
  exact_mod_cast (by omega : 3*(d-t+1) ≤ 2*d)
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag
variable {a d t : ℕ}
lemma lF (ht : 7 ≤ t) : 7*t/8-7/4 ≤ b4 t := by
 induction t,ht using Nat.le_induction with
 | base =>
  rw [cW]
  have h := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : (7:ℚ)*7/8-7/4 ≤ 7-q8 7)
  push_cast at h ⊢
  exact h
 | succ t ht ih =>
  have hv : 7/8 ≤ (t:ℝ)/(t+1) := by
   rw [le_div_iff₀ (by positivity)]
   linarith only [show (7:ℝ) ≤ t by exact_mod_cast ht]
  rw [b4,sum_range_succ,← b4,Nat.cast_succ]
  linarith only [ih,hv]
def cc (d : ℝ) := d^2/(2*(d-1)^2*(d-3))
def b3 (d y : ℝ) := log d-153/100 + cc d*(7*(d+1-y)/8-7/4)
lemma mH (ht : 7 ≤ t) (ha : t ≤ a) (hu : a ≤ d-2) :
  ((d:ℝ)-a)*cc d*(7*t/8-7/4) ≤ (d:ℝ)^2*(bw d a*b4 t) := by
 have hd : (9:ℝ) ≤ d := by exact_mod_cast (by omega : 9 ≤ d)
 have hh : (7:ℝ) ≤ t := by exact_mod_cast ht
 have hl : (t:ℝ) ≤ a := by exact_mod_cast ha
 have hb : (a:ℝ)+2 ≤ d := by exact_mod_cast (by omega : a+2 ≤ d)
 have he := lF ht
 have hv : 0 ≤ 7*(t:ℝ)/8-7/4 := by linarith
 have hp : 0 < (a:ℝ)-1 := by linarith
 have hw : 0 < (d:ℝ)-1 := by linarith
 have hx : 0 ≤ (d:ℝ)-a := by linarith
 rw [cc,show ((d:ℝ)-a) * (d^2/(2*(d-1)^2*(d-3))) =
  d^2 * (((d:ℝ)-a)/(2*(d-1)^2*(d-3))) by ring,mul_assoc,bw]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 apply mul_le_mul _ he hv (by positivity)
 apply div_le_div_of_nonneg_left hx (by positivity)
 exact mul_le_mul_of_nonneg_left (by linarith : (a:ℝ)-1 ≤ d-3) (by positivity)
lemma rJ (ht : 7 ≤ t) (ha : t ≤ a) (hu : a ≤ d-2) (he : Even a)
  (he' : Even d) (hh : 3*(d-t) ≤ 2*(d-1)) :
  ((d:ℝ)-a)*b3 d ((d:ℝ)+1-t) ≤ (d:ℝ)^2*Q d t a := by
 have h1 := iD (by omega : 6 ≤ a) he (by omega : a ≤ d) he'
 have h2 := mul_le_mul_of_nonneg_left (o1 (d:=d) (by omega) ha (by omega) hh)
  (sq_nonneg (d:ℝ))
 rw [b3,show (d:ℝ)+1-(d+1-t)=t by ring,Q,bg,bg]
 linarith only [h1,h2,mH ht ha hu]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag
variable {d x k v R : ℝ}
lemma c2 (hd : 20 ≤ d) :
  299/100 < log d ∧ 399/100-20/d < log d := by
 have h := (cR.eR hd).1
 have hp : 0 < d := by linarith
 rw [sub_div,div_self hp.ne'] at h
 exact ⟨aq.i3 hd,by linarith only [h]⟩
lemma fI (hd : 20 ≤ d) :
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
lemma sx (hd : 20 ≤ d) :
  log d-5/4+7/(8*d) < b3 d ((d+1)/3) := by
 rw [b3, show 7*(d+1-(d+1)/3)/8-7/4 = 7*(d-2)/12 by ring]
 have h := (fI hd).2.2
 rw [show 7/24*(1+3/d) = 7/24+7/(8*d) by ring] at h
 linarith only [h]
lemma iL (hd : 20 ≤ d) :
  d*(log d/2-1/4) < 2*((d+1)/3)*b3 d ((d+1)/3) := by
 have hp : 0 < d := by linarith
 apply lt_trans _ (mul_lt_mul_of_pos_left (sx hd) (by positivity : 0 < 2*((d+1)/3)))
 have hl := (c2 hd).2
 have hu := (div_lt_iff₀ hp).mp (show (399/100*d-20)/d < log d by
  rw [sub_div,mul_div_cancel_right₀ _ hp.ne']; exact hl)
 field_simp
 linarith only [mul_lt_mul_of_pos_left hu (by positivity : 0 < d+4),sq_nonneg (d-20),hd]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag
variable {d v k R : ℝ}
lemma nE (hd : 20 ≤ d) (hk : 3*k ≤ 2*d) : 0 < b3 d k := by
 have hx := (c2 hd).1
 have hp := (fI hd).1
 rw [b3]
 exact add_pos (by linarith) (mul_pos hp (by linarith))
lemma rB (hd : 20 ≤ d) (hk : 3*k ≤ 2*d)
  (hv : v = (d+1)/3) (hr : 2*v ≤ R) (hk' : 2*k ≤ R) :
  2*v*b3 d v ≤ R*b3 d k := by
 have hp := (fI hd).1
 have hn : 0 < v := by linarith
 rcases le_total k v with hl|hl
 ·refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (nE hd hk).le)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold b3
  gcongr
 ·refine le_trans ?_ (mul_le_mul_of_nonneg_right hk' (nE hd hk).le)
  have ha : 0 < log d-153/100+cc d*(7*(d+1-k-v)/8-7/4) := by
   have hh : -d ≤ 7*(d+1-k-v)/8-7/4 := by linarith
   linarith only [(c2 hd).1,(fI hd).2.1,mul_le_mul_of_nonneg_left hh hp.le]
  rw [b3,b3]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) ha.le]
lemma tw (hd : 20 ≤ d) (hk : 3*k ≤ 2*d)
  (hr : 2*(d+1) ≤ 3*R) (hk' : 2*k ≤ R) :
  d*(log d/2-1/4) < R*b3 d k :=
 (iL hd).trans_le (rB hd hk rfl (by linarith) hk')
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v i : V}
 {T : Finset (V × V)}
def eA (F : Finset V) (useIt : Prop) [Decidable useIt] :=
 if useIt then F.image (fun j => ({j} : Finset V)) else {∅}
omit [Fintype V] in
lemma lO (F : Finset V) (b : Prop) [Decidable b] :
  (eA F b).card = if b then F.card else 1 := by
 by_cases h : b
 ·rw [eA,if_pos h,if_pos h]
  exact card_image_of_injOn (fun i _ j _ he => by simpa using he)
 ·rw [eA,if_neg h,if_neg h,card_singleton]
omit [Fintype V] in
lemma l3 {F R : Finset V} {b : Prop} [Decidable b] :
  R ∈ eA F b ↔ R ⊆ F ∧ R.card = if b then 1 else 0 := by
 by_cases h : b
 ·rw [eA,if_pos h,if_pos h,mem_image,card_eq_one]
  constructor
  ·rintro ⟨x,hx,rfl⟩
   exact ⟨singleton_subset_iff.mpr hx,x,rfl⟩
  ·rintro ⟨ha,x,rfl⟩
   exact ⟨x,singleton_subset_iff.mp ha,rfl⟩
 ·rw [eA,if_neg h,if_neg h,mem_singleton,card_eq_zero]
  exact ⟨fun he => ⟨by rw [he]; exact empty_subset _,he⟩,And.right⟩
def pW (G : SimpleGraph V) (S : Finset V) (v : V) (B : Finset V) :=
 Fintype.piFinset fun i => eA (free G S v i) (i ∈ B)
lemma nC (hb : B ⊆ ak G S v) :
  aX T ∈ pW G S v B ↔ T ∈ cv G S v ∧ a7 T = B := by
 simp only [pW,Fintype.mem_piFinset,l3,aH]
 constructor
 ·intro h
  have he : a7 T = B := by
   ext i
   rw [c1,← card_pos,(h i).2]
   by_cases hi : i ∈ B <;> simp [hi]
  refine ⟨⟨?_,?_⟩,he⟩
  ·rintro ⟨i,j⟩ hij
   have hi : i ∈ a7 T := c1.mpr ⟨j,bo.mpr hij⟩
   exact bJ.mpr ⟨hb (he ▸ hi),(h i).1 (bo.mpr hij)⟩
  ·rintro ⟨i,j⟩ hij ⟨a,b⟩ hab ha
   change i = a at ha
   subst a
   have hc : (aX T i).card ≤ 1 := by rw [(h i).2]; split <;> omega
   exact Prod.ext rfl (card_le_one.mp hc j (bo.mpr hij) b (bo.mpr hab))
 ·rintro ⟨⟨hu,hi⟩,rfl⟩ i
  exact ⟨j9 hu i,hi.nd i⟩
lemma kD (hb : B ⊆ ak G S v) :
  ((cv G S v).filter (fun T => a7 T = B)).card = ∏ i ∈ B, q G S v i := by
 have he : ((cv G S v).filter (fun T => a7 T = B)).card = (pW G S v B).card := by
  refine card_bij' (fun T _ => aX T) (fun X _ => bits X) ?_ ?_ ?_ ?_
  ·exact fun _ ht => (nC hb).mpr (mem_filter.mp ht)
  ·intro X hx
   exact mem_filter.mpr ((nC hb).mp (by rw [kF]; exact hx))
  ·exact fun _ _ => qZ _
  ·exact fun _ _ => kF _
 rw [he,pW,Fintype.card_piFinset]
 simp_rw [lO]
 rw [← prod_filter (fun i => i ∈ B) (fun i => (free G S v i).card)]
 have h : univ.filter (fun i => i ∈ B) = B := by ext; simp
 rw [h]; rfl
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v : V}
 {T : Finset (V × V)} {Y : eH V}
lemma hX (hy : aB G (S.erase v) Y) (ht : T ∈ cv G S v) (i : V) :
  (bq Y T i).card = (Y i).card + if i ∈ a7 T then 1 else 0 := by
 have hd : Disjoint (Y i) (aX T i) := by
  apply disjoint_left.mpr
  intro j hj ht'
  exact disjoint_left.mp (j4 hy (aH.mp ht).1) (cb.mpr hj) (bo.mp ht')
 rw [bq,card_union_of_disjoint hd,(aH.mp ht).2.nd]
lemma jO (he : af G) (hy : aB G (S.erase v) Y)
  (ht : T ∈ cv G S v) :
  weight G (extend v (a7 T) Y) = mu (deg G v) T.card * weight G (bq Y T) := by
 have hg := ew (aH.mp ht).1
 have hv : v ∉ a7 T := fun h => cy G S v (hg h)
 have hz : (bq Y T v).card = 0 := by
  rw [hX hy ht,hy.oC,card_empty,if_neg hv]
 unfold weight
 rw [← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _ (fun i =>
  mu (deg G i) (bq Y T i).card) (mem_univ v),hz,lf (he v),one_mul]
 have hx : (extend v (a7 T) Y v).card = T.card := by
  simp [extend,(aH.mp ht).2.card_eq]
 rw [hx]
 congr 1
 refine prod_congr rfl (fun i hi => ?_)
 rw [hX hy ht,extend,if_neg (mem_erase.mp hi).1]
 split
 ·rw [card_insert_of_notMem (hy.od i)]
 ·rw [Nat.add_zero]
def dA (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) :=
 mu (deg G v) T.card * ∏ i ∈ a7 T, 1/(q G S v i : ℝ)
lemma lN (he : af G) (hy : aB G (S.erase v) Y) :
  ∑ B ∈ (ak G S v).powerset, weight G (extend v B Y) =
  ∑ T ∈ cv G S v, dA G S v T * weight G (bq Y T) := by
 have hm (T : Finset (V × V)) (ht : T ∈ cv G S v) :
   a7 T ∈ (ak G S v).powerset := mem_powerset.mpr (ew (aH.mp ht).1)
 rw [← sum_fiberwise_of_maps_to hm]
 apply sum_congr rfl
 intro B hb
 have hB := mem_powerset.mp hb
 have hw (T : Finset (V × V)) (ht : T ∈ (cv G S v).filter (fun T => a7 T = B)) :
   dA G S v T * weight G (bq Y T) =
    weight G (extend v B Y) * ∏ i ∈ B, 1/(q G S v i:ℝ) := by
  obtain ⟨ht1,rfl⟩ := mem_filter.mp ht
  rw [dA,jO he hy ht1]
  ring
 have hp : 0 < ∏ i ∈ B, (q G S v i:ℝ) :=
  prod_pos fun _ hi => by exact_mod_cast q_pos (hB hi)
 rw [sum_congr rfl hw,sum_const,kD hB,nsmul_eq_mul,Nat.cast_prod,
  prod_div_distrib,prod_const_one]
 field_simp
end ab.aj
namespace ab.aF
open Real Finset
open scoped Classical
lemma oQ {a b c A B C : ℝ}
  (hc : 0 ≤ c) (hC : 0 ≤ C) (h : c^2 = a^2+b^2) (h' : C^2 = A^2+B^2) :
  a*A+b*B ≤ c*C := by
 have hs : (a*A+b*B)^2 ≤ (c*C)^2 := by
  rw [mul_pow,h,h']
  linarith only [sq_nonneg (a*B-b*A)]
 nlinarith only [hs,mul_nonneg hc hC]
lemma m3 {α : Type} {s : Finset α} {a b c : α → ℝ}
  (hs : 1 < s.card) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
  (hc : ∀ i ∈ s, 0 ≤ c i) (he : ∀ i ∈ s, (c i)^2 = (a i)^2+(b i)^2) :
  (∏ i ∈ s, a i)+(∏ i ∈ s, b i) ≤ ∏ i ∈ s, c i := by
 obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
 have hsub : ({x,y} : Finset α) ⊆ s := by
  intro i hi
  rcases mem_insert.mp hi with rfl|h
  ·exact hx
  ·rwa [mem_singleton.mp h]
 have hh := oQ (hc x hx) (hc y hy) (he x hx) (he y hy)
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
end ab.aF
namespace ab.aF
open Real Finset
open scoped Classical
variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α} {g : α → ι}
def Valid (P : Finset (Finset α)) (g : α → ι) : Prop :=
 (∀ D ∈ P, Even D.card ∧ Set.InjOn g (↑D : Set α)) ∧
 ∀ D ∈ P, ∀ B ∈ P, D \ B ∈ P
def rC (P : Finset (Finset α)) (U : Finset α) : Finset (Finset α) :=
 P.filter (fun D => D ⊆ U)
@[simp] lemma c8 : A ∈ rC P U ↔ A ∈ P ∧ A ⊆ U := by simp [rC]
lemma Valid.shrink (h : Valid P g) (U : Finset α) : Valid (rC P U) g := by
 constructor
 ·intro D hd
  exact h.1 D (c8.mp hd).1
 ·intro D hd B hb
  have hd' := c8.mp hd
  exact c8.mpr ⟨h.2 D hd'.1 B (c8.mp hb).1,sdiff_subset.trans hd'.2⟩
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
lemma g9 (g : α → ι) (U : Finset α) (w : α → ℝ) (i : ι) :
  loc g U w i ^ 2 = 1+∑ x ∈ U with g x = i, w x^2 := sq_sqrt (by positivity)
lemma su (g : α → ι) (U : Finset α) (w : α → ℝ) (i : ι) : 1 ≤ loc g U w i := by
 have hh := g9 g U w i
 have hl : 0 ≤ ∑ x ∈ U with g x = i, w x^2 := by positivity
 have hi : 0 ≤ loc g U w i := sqrt_nonneg _
 nlinarith
def avoid (g : α → ι) (U A : Finset α) := U.filter fun x => g x ∉ A.image g
lemma A_lt {A U : Finset α} (ha : A ⊆ U) (hn : A.Nonempty) : U \ A ⊂ U := by
 refine ⟨sdiff_subset,?_⟩
 obtain ⟨x,hx⟩ := hn
 exact fun h => (mem_sdiff.mp (h (ha hx))).2 hx
lemma k0 (g : α → ι) (U A : Finset α) : avoid g U A ⊆ U \ A := by
 intro x hx
 obtain ⟨h1,h2⟩ := mem_filter.mp hx
 exact mem_sdiff.mpr ⟨h1,fun h => h2 (mem_image_of_mem g h)⟩
end ab.aF
namespace ab.aF
open Real Finset
open scoped Classical
variable {α ι : Type} {U A : Finset α} {g : α → ι} {w : α → ℝ}
lemma mr {U V : Finset α} {i : ι} (h : ∀ x, g x = i → (x ∈ U ↔ x ∈ V)) :
  loc g U w i = loc g V w i := by
 have hh : (U.filter (fun x => g x = i)) = V.filter (fun x => g x = i) := by
  ext x
  by_cases hx : g x = i
  ·simp only [mem_filter,h x hx,hx]
  ·simp [hx]
 rw [loc,loc,hh]
lemma rU (hs : A ⊆ U) (hi : Set.InjOn g (↑A : Set α)) (w : α → ℝ)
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
 rw [g9,g9,h,sum_insert (by simp [hx])]
 ring
variable [Fintype ι]
def bound (g : α → ι) (U : Finset α) (w : α → ℝ) := ∏ i, loc g U w i
lemma rW (g : α → ι) (U : Finset α) (w : α → ℝ) : 1 ≤ bound g U w := by
 simpa only [bound,prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : ι => (1:ℝ)) (g:=loc g U w)
  (fun _ _ => zero_le_one) (fun i _ => su g U w i)
lemma o0 (hs : A ⊆ U) (hi : Set.InjOn g (↑A : Set α)) (hn : 1 < A.card)
  (hw : ∀ x ∈ U, 0 ≤ w x) :
  bound g (U \ A) w + (∏ x ∈ A, w x)*bound g (avoid g U A) w ≤ bound g U w := by
 let I := A.image g
 have he (i : ι) (h : i ∈ Iᶜ) : loc g (U \ A) w i = loc g U w i := by
  apply mr
  intro x hx
  have hn : x ∉ A := fun h' => mem_compl.mp h (mem_image.mpr ⟨x,h',hx⟩)
  simp [hn]
 have hf (i : ι) (h : i ∈ Iᶜ) : loc g (avoid g U A) w i = loc g U w i := by
  apply mr
  intro x hx
  have hn : i ∉ A.image g := mem_compl.mp h
  simp only [avoid,mem_filter,hx,hn,not_false_eq_true,and_true]
 have h1 : (∏ i ∈ I, loc g (avoid g U A) w i) = 1 := by
  apply prod_eq_one
  intro i h
  have hh : loc g (avoid g U A) w i = loc g ∅ w i := by
   apply mr
   intro x hx
   simp only [avoid,mem_filter,hx,show i ∈ A.image g from h,not_true_eq_false,and_false,notMem_empty]
  rw [hh]; simp [loc]
 have hd := m3 (a:=fun x => loc g (U \ A) w (g x)) (b:=w)
  (c:=fun x => loc g U w (g x)) hn (fun _ _ => sqrt_nonneg _) (fun i h => hw i (hs h))
  (fun _ _ => sqrt_nonneg _) (fun _ h => rU hs hi w h)
 unfold bound
 rw [← prod_mul_prod_compl I (loc g (U \ A) w),← prod_mul_prod_compl I (loc g (avoid g U A) w),
  ← prod_mul_prod_compl I (loc g U w),h1,one_mul,prod_congr rfl he,prod_congr rfl hf]
 rw [show I = A.image g from rfl,prod_image hi,prod_image hi,← add_mul]
 exact mul_le_mul_of_nonneg_right hd (prod_nonneg fun _ _ => sqrt_nonneg _)
end ab.aF
namespace ab.aF
open Real Finset
open scoped Classical
variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α}
 {g : α → ι} {w : α → ℝ}
lemma support (P : Finset (Finset α)) (U : Finset α) : ∀ D ∈ rC P U, D ⊆ U :=
 fun _ hd => (c8.mp hd).2
lemma ri (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
  (ha : Atom P A) (hw : ∀ x ∈ U, 0 ≤ w x) :
  mass P w ≤ mass (rC P (U \ A)) w + (∏ x ∈ A, w x)*mass (rC P (avoid g U A)) w := by
 let T := P.filter fun D => A ⊆ D
 have hb : P \ T = rC P (U \ A) := by
  ext D
  rw [mem_sdiff,c8]
  constructor
  ·rintro ⟨hd,ht⟩
   have hi := (ha.2.2 D hd).resolve_right fun h => ht (mem_filter.mpr ⟨hd,h⟩)
   exact ⟨hd,fun x hx => mem_sdiff.mpr ⟨hs D hd hx,disjoint_left.mp hi hx⟩⟩
  ·rintro ⟨hd,hu⟩
   refine ⟨hd,fun ht => ?_⟩
   obtain ⟨x,hx⟩ := ha.2.1
   exact (mem_sdiff.mp (hu ((mem_filter.mp ht).2 hx))).2 hx
 have hsub : T.image (fun D => D \ A) ⊆ rC P (avoid g U A) := by
  intro B hB
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hB
  obtain ⟨hd,had⟩ := mem_filter.mp hd
  refine c8.mpr ⟨hp.2 D hd A ha.1,?_⟩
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
    prod_nonneg (fun x hx => hw x (hs _ (c8.mp hd).1 hx)))
lemma eT [Fintype ι] (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
  (hw : ∀ x ∈ U, 0 ≤ w x) : mass P w ≤ bound g U w := by
 induction U using Finset.strongInductionOn generalizing P with
 | _ U ih =>
  by_cases h : ∃ A ∈ P, A.Nonempty
  ·obtain ⟨A,ha⟩ := hp.atom h
   have hA := hs _ ha.1
   have h1 := A_lt hA ha.2.1
   have h2 : avoid g U A ⊂ U := ⟨(k0 _ _ _).trans h1.1,fun h => h1.2 (h.trans (k0 _ _ _))⟩
   refine (ri hp hs ha hw).trans (le_trans ?_
    (o0 hA (hp.1 _ ha.1).2 (hp.size ha.1 ha.2.1) hw))
   apply add_le_add
   ·exact ih _ h1 (hp.shrink _) (support _ _) (fun x hx => hw x (h1.1 hx))
   ·exact mul_le_mul_of_nonneg_left
     (ih _ h2 (hp.shrink _) (support _ _) (fun x hx => hw x (h2.1 hx)))
     (prod_nonneg fun x hx => hw x (hA hx))
  ·refine le_trans ?_ (rW _ _ _)
   have h0 : P ⊆ {∅} := by
    intro A ha
    exact mem_singleton.mpr (not_nonempty_iff_eq_empty.mp fun hn => h ⟨A,ha,hn⟩)
   have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun D => ∏ x ∈ D, w x) h0
    (by intro D hd _; rw [mem_singleton.mp hd,prod_empty]; norm_num)
   simpa [mass] using h1
end ab.aF
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {X Y : eH V} {T U : Finset (V × V)} {m : dW V}
def aR (G : SimpleGraph V) (S : Finset V) (v : V) (m : dW V) (T : Finset (V × V)) :=
 (dk G (S.erase v)).filter fun Y => accepts (bq Y T) m
def a6 (G : SimpleGraph V) (S : Finset V) (v : V) (m : dW V) :=
 (cv G S v).filter fun T => (aR G S v m T).Nonempty
@[simp] lemma aW : Y ∈ aR G S v m T ↔
  aB G (S.erase v) Y ∧ cj (fG m) (bits Y ∪ T) := by
 simp only [aR,mem_filter,bh,dR,ia]
@[simp] lemma a0 : T ∈ a6 G S v m ↔
  T ∈ cv G S v ∧ (aR G S v m T).Nonempty := by
 simp only [a6,mem_filter]
lemma kW (hm : m ∈ ax G) (ht : T ∈ a6 G S v m) : Even T.card := by
 obtain ⟨ht,⟨Y,hy⟩⟩ := a0.mp ht
 have hs := (aH.mp ht).1
 obtain ⟨hy,h⟩ := aW.mp hy
 have hb := gO (j7 hy hs)
 rw [ia] at hb
 have he := fv (n3 hm) hb h
 rw [card_union_of_disjoint (j4 hy hs)] at he
 obtain ⟨a,ha⟩ := hy.even
 obtain ⟨b,hb'⟩ := he
 exact ⟨b-a,by omega⟩
lemma qX (ht : T ∈ a6 G S v m) (hu : U ∈ a6 G S v m) :
  T \ U ∈ a6 G S v m := by
 obtain ⟨ht,⟨X,hx⟩⟩ := a0.mp ht
 obtain ⟨hu,⟨Y,hy⟩⟩ := a0.mp hu
 obtain ⟨ht,hi⟩ := aH.mp ht
 obtain ⟨hu,_⟩ := aH.mp hu
 obtain ⟨hx,hp⟩ := aW.mp hx
 obtain ⟨hy,hq⟩ := aW.mp hy
 refine a0.mpr ⟨aH.mpr ⟨sdiff_subset.trans ht,
  fun _ ha _ hb => hi (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1⟩,?_⟩
 refine ⟨fun i => X i \ Y i,aW.mpr ⟨hx.diff hy,?_⟩⟩
 have he : bits (fun i => X i \ Y i) ∪ (T \ U) = (bits X ∪ T) \ (bits Y ∪ U) := by
  ext ⟨i,j⟩
  have h1 : (i,j) ∈ bits X → (i,j) ∉ U := fun h => disjoint_left.mp (j4 hx hu) h
  have h2 : (i,j) ∈ bits Y → (i,j) ∉ T := fun h => disjoint_left.mp (j4 hy ht) h
  simp only [cb,mem_sdiff,mem_union] at h1 h2 ⊢
  tauto
 rw [he]
 convert! hp.diff hq using 1
 ext x; simp only [mem_sdiff]
lemma valid (hm : m ∈ ax G) (S : Finset V) (v : V) :
  aF.Valid (a6 G S v m) Prod.fst :=
 ⟨fun _ ht => ⟨kW hm ht,(aH.mp (a0.mp ht).1).2⟩,
   fun _ ht _ hu => by
    convert! qX ht hu using 1
    ext x; simp only [mem_sdiff]⟩
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {X Y : eH V} {T U : Finset (V × V)} {m : dW V}
lemma ir (X Y : eH V) :
  bits (aT X Y) = symmDiff (bits Y) (bits X) := by
 ext ⟨i,j⟩
 simp only [cb,aT,mem_symmDiff]
lemma ib {L : Type} [DecidableEq L] {A B : Finset L} {p : L → L}
  (ha : cj p A) (hb : cj p B) : cj p (symmDiff A B) := by
 intro x
 simp only [mem_symmDiff,ha x,hb x]
lemma lR (ht : T ∈ cv G S v)
  (hx : X ∈ aR G S v m T) (hy : Y ∈ aR G S v m T) :
  aT X Y ∈ fl G (S.erase v) m := by
 obtain ⟨hx,hp⟩ := aW.mp hx
 obtain ⟨hy,hq⟩ := aW.mp hy
 refine bG.mpr ⟨hx.aT hy,dR.mpr ?_⟩
 have ha : bits (aT X Y) = symmDiff (bits Y ∪ T) (bits X ∪ T) := by
  rw [ir]
  ext i
  have h1 : i ∈ bits X → i ∉ T := fun h => disjoint_left.mp (j4 hx (aH.mp ht).1) h
  have h2 : i ∈ bits Y → i ∉ T := fun h => disjoint_left.mp (j4 hy (aH.mp ht).1) h
  simp only [mem_symmDiff,mem_union]
  tauto
 rw [ha]
 exact ib hq hp
lemma mC (ht : T ∈ cv G S v)
  (hx : X ∈ aR G S v m T) (hy : Y ∈ fl G (S.erase v) m) :
  aT X Y ∈ aR G S v m T := by
 obtain ⟨hx,hp⟩ := aW.mp hx
 obtain ⟨hy,hq⟩ := bG.mp hy
 refine aW.mpr ⟨hx.aT hy,?_⟩
 have ha : bits (aT X Y) ∪ T = symmDiff (bits Y) (bits X ∪ T) := by
  rw [ir]
  ext i
  have h2 : i ∈ bits Y → i ∉ T := fun h => disjoint_left.mp (j4 hy (aH.mp ht).1) h
  simp only [mem_symmDiff,mem_union]
  tauto
 rw [ha]
 exact ib (dR.mp hq) hp
lemma lG (ht : T ∈ a6 G S v m) :
  ((aR G S v m T).card:ℝ) = b6 G (S.erase v) m := by
 obtain ⟨ht,⟨X,hx⟩⟩ := a0.mp ht
 have he : (aR G S v m T).card = (fl G (S.erase v) m).card :=
  card_bij' (fun Y _ => aT X Y) (fun Y _ => aT X Y)
   (fun _ hy => lR ht hx hy) (fun _ hy => mC ht hx hy)
   (fun _ _ => dC _ _) (fun _ _ => dC _ _)
 rw [he,b6]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {T : Finset (V × V)} {m : dW V}
def bz (G : SimpleGraph V) (S : Finset V) (v : V) (m : dW V) :=
 ∑ T ∈ a6 G S v m, dA G S v T
lemma lH (he : af G) (ht : T ∈ cv G S v) :
  (ax G).card * ∑ Y ∈ dk G (S.erase v), weight G (bq Y T) =
  ∑ m ∈ ax G, ((aR G S v m T).card:ℝ) := by
 have h (Y : eH V) (hy : Y ∈ dk G (S.erase v)) :
   (ax G).card*weight G (bq Y T) =
     ∑ m ∈ ax G, if accepts (bq Y T) m then (1:ℝ) else 0 := by
  rw [← sum_filter,ig,sum_const,nsmul_eq_mul,mul_one,
   kL he (j7 (bh.mp hy) (aH.mp ht).1)]
 rw [mul_sum,sum_congr rfl h,sum_comm]
 refine sum_congr rfl fun m _ => ?_
 rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
lemma r4 (G : SimpleGraph V) (S : Finset V) (v : V) (m : dW V) :
  ∑ T ∈ cv G S v, dA G S v T * ((aR G S v m T).card:ℝ) =
  b6 G (S.erase v) m * bz G S v m := by
 rw [bz,mul_sum]
 calc
  _ = ∑ T ∈ a6 G S v m, dA G S v T * ((aR G S v m T).card:ℝ) := by
   symm
   apply sum_subset (filter_subset _ _)
   intro T ht hn
   have h0 : ¬(aR G S v m T).Nonempty :=
    fun h => hn (a0.mpr ⟨ht,h⟩)
   simp [not_nonempty_iff_eq_empty.mp h0]
  _ = _ := sum_congr rfl fun T ht => by rw [lG ht,mul_comm]
lemma sD (he : af G) (S : Finset V) (v : V) :
  total G S = ∑ m ∈ ax G, b6 G (S.erase v) m * bz G S v m := by
 have h (Y : eH V) (hy : Y ∈ dk G (S.erase v)) := lN he (bh.mp hy)
 rw [weights he,nF G S v,sum_congr rfl h,sum_comm,mul_sum]
 have hw (T : Finset (V × V)) (ht : T ∈ cv G S v) :
   (ax G).card * (∑ Y ∈ dk G (S.erase v), dA G S v T*weight G (bq Y T)) =
   ∑ m ∈ ax G, dA G S v T*((aR G S v m T).card:ℝ) := by
  rw [← mul_sum,mul_left_comm,lH he ht,← mul_sum]
 rw [sum_congr rfl hw,sum_comm]
 exact sum_congr rfl fun m _ => r4 G S v m
lemma kG (ht : T ∈ cv G S v) : T.card ≤ deg G v := by
 obtain ⟨hu,hi⟩ := aH.mp ht
 rw [← hi.card_eq]
 exact (card_le_card (ew hu)).trans (size_le G S v)
end ab.aj
namespace ab.av
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S F A : Finset V} {x y : V}
def fK (F : Finset V) (p : V → V) := F.filter fun x => p x ∉ F
def br (F : Finset V) (p : V → V) := ((fK F p).card:ℝ)
omit [Fintype V] in
lemma pB (F : Finset V) (p : V → V) : 0 ≤ br F p := by
 unfold br; positivity
lemma mx (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
  ((S.card:ℝ)-1) * ∑ p ∈ all S, (if p x = y then (1:ℝ) else 0) = (all S).card := by
 have hs : ({x,y} : Finset V) ⊆ S := by
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl <;> assumption
 have h0 := card_le_card hs
 rw [card_pair hne] at h0
 rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,la hx hy hne,dj,dj,
  card_sdiff_of_subset hs,card_pair hne]
 generalize S.card = n at h0 ⊢
 obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
 rw [c5,Nat.add_sub_cancel]
 push_cast
 ring
lemma iI (hf : F ⊆ S) :
  ((S.card:ℝ)-1) * ∑ p ∈ all S, br F p =
    F.card*((S.card:ℝ)-F.card)*(all S).card := by
 have he (p : V → V) (hp : p ∈ all S) :
   br F p = ∑ x ∈ F, ∑ y ∈ S \ F, if p x = y then (1:ℝ) else 0 := by
  calc
   _ = ∑ x ∈ F, if p x ∉ F then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
   _ = _ := by
    apply sum_congr rfl
    intro x hx
    rw [sum_ite_eq]
    simp [(cB.mp hp).bZ (hf hx)]
 rw [sum_congr rfl he,sum_comm,mul_sum]
 have hz (x : V) (hx : x ∈ F) :
   ((S.card:ℝ)-1) * (∑ p ∈ all S, ∑ y ∈ S \ F, if p x = y then (1:ℝ) else 0) =
     ((S.card:ℝ)-F.card)*(all S).card := by
  rw [sum_comm,mul_sum]
  have hi (y : V) (hy : y ∈ S \ F) :=
   mx (hf hx) (mem_sdiff.mp hy).1 (fun h => (mem_sdiff.mp hy).2 (h ▸ hx))
  rw [sum_congr rfl hi,sum_const,nsmul_eq_mul,card_sdiff_of_subset hf,Nat.cast_sub (card_le_card hf)]
 rw [sum_congr rfl hz,sum_const,nsmul_eq_mul,mul_assoc]
lemma lJ (ha : A ⊆ S) (hf : F ⊆ S \ A) :
  (((S \ A).card:ℝ)-1) * ∑ p ∈ keep S A, br F p =
    F.card*(((S \ A).card:ℝ)-F.card)*(keep S A).card := by
 have h (p q : V → V) : br F (join A p q) = br F q := by
  unfold br fK
  congr 2
  refine filter_congr fun x hx => ?_
  rw [join,if_neg (mem_sdiff.mp (hf hx)).2]
 rw [na ha,sum_product,g6 ha]
 simp only [h,sum_const,nsmul_eq_mul,Nat.cast_mul]
 linear_combination (↑(all A).card : ℝ)*iI hf
end ab.av
namespace ab.av
open Real Finset
open scoped Classical
def z (d q : ℕ) : ℝ := ((d:ℝ)-q)/(q*(d-1:ℝ))
lemma z_nn {d q : ℕ} (h : q ≤ d) (hq : 1 ≤ q) : 0 ≤ z d q := by
 have h1 : (q:ℝ) ≤ d := by exact_mod_cast h
 have h2 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
 exact div_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))
lemma jx {d a q : ℝ} (hq : 1 ≤ q) (ha : 1 < a) (hd : a ≤ d) :
  (a-q)/(a-1) ≤ (d-q)/(d-1) := by
 rw [div_le_div_iff₀ (by linarith) (by linarith)]
 linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hd)]
variable {V : Type} [Fintype V] {S F A : Finset V}
lemma conditional (ha : A ⊆ S) (hf : F ⊆ S \ A) (hq : F.Nonempty) :
  ∑ p ∈ keep S A, br F p ≤ (keep S A).card * (F.card:ℝ)^2*z S.card F.card := by
 rcases (keep S A).eq_empty_or_nonempty with h|⟨p,hp⟩
 ·simp [h]
 obtain ⟨hp,hs⟩ := d9.mp hp
 have h1 := fv hp sdiff_subset (hp.lk.diff hs)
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
   linarith only [lJ ha hf]
  _ ≤ ((keep S A).card:ℝ)*F.card*(((S.card:ℝ)-F.card)/((S.card:ℝ)-1)) :=
   mul_le_mul_of_nonneg_left (jx h5 h6 h7) (by positivity)
  _ = _ := by unfold z; field_simp
end ab.av
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
 {T : Finset (V × V)} {m : dW V}
def gK (G : SimpleGraph V) (S : Finset V) (v : V) (m : dW V) :=
 (slots G S v).filter (fun x => m x.1 x.2 ∉ free G S v x.1)
lemma qa (h : i ∈ ak G S v) (m : dW V) :
  aX (gK G S v m) i = fK (free G S v i) (m i) := by
 ext j
 simp only [bo,gK,mem_filter,bJ,h,true_and,fK]
lemma gq (G : SimpleGraph V) (S : Finset V) (v : V) (m : dW V) :
  gK G S v m ⊆ slots G S v := filter_subset _ _
lemma fY (hm : m ∈ ax G) (ht : T ∈ a6 G S v m) :
  T ⊆ gK G S v m := by
 obtain ⟨ht,⟨X,hx⟩⟩ := a0.mp ht
 obtain ⟨hu,hi⟩ := aH.mp ht
 obtain ⟨hx,hp⟩ := aW.mp hx
 rintro ⟨i,j⟩ hij
 have he := hu hij
 have h1 := (bJ.mp he).2
 have hn : m i j ≠ j := ((dg.mp hm i).move _).mpr (gl _ _ _ _ h1)
 refine mem_filter.mpr ⟨he,fun h => ?_⟩
 have hh : (i,m i j) ∈ bits X ∪ T := (hp (i,j)).mpr (mem_union_right _ hij)
 rcases mem_union.mp hh with h2|h2
 ·exact (mem_sdiff.mp h).2 (hx.sub i (cb.mp h2))
 ·exact hn (congrArg Prod.snd (hi h2 hij rfl))
def values (G : SimpleGraph V) (S : Finset V) (v : V) (t : ℝ) (x : V × V) :=
 t / (q G S v x.1:ℝ)
def jl (G : SimpleGraph V) (S : Finset V) (v i : V) (p : V → V) (t : ℝ) :=
 √(1+br (free G S v i) p*(t/q G S v i)^2)
lemma ng (h : i ∈ ak G S v) (m : dW V) (t : ℝ) :
  aF.loc Prod.fst (gK G S v m) (values G S v t) i = jl G S v i (m i) t := by
 have h1 (x : V × V) (hx : x ∈ (gK G S v m).filter (fun x => x.1=i)) :
   values G S v t x ^ 2 = (t/q G S v i)^2 := by
  rw [values,(mem_filter.mp hx).2]
 rw [aF.loc,sum_congr rfl h1,sum_const,nsmul_eq_mul,qN,qa h,jl,br]
lemma r5 (h : i ∉ ak G S v) (m : dW V) (w : V × V → ℝ) :
  aF.loc Prod.fst (gK G S v m) w i = 1 := by
 have hx : (gK G S v m).filter (fun x => x.1 = i) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ hu
  obtain ⟨hu,ha⟩ := mem_filter.mp hu
  change a = i at ha
  subst a
  exact h (bJ.mp (gq _ _ _ _ hu)).1
 rw [aF.loc,hx,sum_empty,add_zero,sqrt_one]
lemma jN (hm : m ∈ ax G) (S : Finset V) (v : V) {t : ℝ} (ht : 0 ≤ t) :
  aF.mass (a6 G S v m) (values G S v t) ≤
  ∏ i ∈ ak G S v, jl G S v i (m i) t := by
 refine (aF.eT (valid hm S v) (fun _ h => fY hm h)
  (show ∀ x ∈ gK G S v m, 0 ≤ values G S v t x from fun _ _ => by unfold values; positivity)).trans_eq ?_
 rw [aF.bound,← prod_subset (subset_univ (ak G S v)) (fun i _ hi => r5 hi m (values G S v t))]
 exact prod_congr rfl fun _ hi => ng hi _ _
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {m : dW V}
def jY (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) (x : ℝ) :=
 (∏ i ∈ a7 T, 1/(q G S v i:ℝ)) * (sin x^(deg G v-T.card)*|cos x|^T.card)
def bB (G : SimpleGraph V) (S : Finset V) (v : V) (m : dW V) (x : ℝ) :=
 ∑ T ∈ a6 G S v m, jY G S v T x
lemma k9 (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) :
  Continuous (jY G S v T) := by unfold jY; fun_prop
lemma fT (G : SimpleGraph V) (S : Finset V) (v : V) (m : dW V) :
  Continuous (bB G S v m) :=
 continuous_finsetSum _ fun _ _ => k9 _ _ _ _
lemma jV (he : af G) (hm : m ∈ ax G) (S : Finset V) (v : V) :
  Angle.mean (bB G S v m) = Angle.H (deg G v)*bz G S v m := by
 unfold bB
 rw [Angle.fi _ _ (fun _ => k9 _ _ _ _),bz,mul_sum]
 refine sum_congr rfl fun T ht => ?_
 have h := mS (he v) (kW hm ht) (kG (a0.mp ht).1)
 unfold jY dA
 rw [Angle.ba,← h]
 ring
def slope (x : ℝ) := |cos x|/sin x
lemma j5 {x : ℝ} (hx : x ∈ Set.Ioo 0 π) : 0 ≤ slope x :=
 div_nonneg (abs_nonneg _) (sin_pos_of_mem_Ioo hx).le
lemma j2 (G : SimpleGraph V) (S : Finset V) (v : V) (m : dW V) {x : ℝ}
  (hx : x ∈ Set.Ioo 0 π) :
  bB G S v m x = sin x ^ deg G v *
   aF.mass (a6 G S v m) (values G S v (slope x)) := by
 have hp := sin_pos_of_mem_Ioo hx
 rw [bB,aF.mass,mul_sum]
 refine sum_congr rfl fun T ht => ?_
 have hu := (a0.mp ht).1
 have hi := (aH.mp hu).2
 have hw : (∏ p ∈ T, values G S v (slope x) p) =
   (slope x)^T.card * ∏ i ∈ a7 T, 1/(q G S v i:ℝ) := by
  rw [a7,prod_image (show Set.InjOn Prod.fst (↑T : Set (V × V)) from hi),
   ← prod_const,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by rw [values,mul_one_div]
 rw [hw,jY,slope,div_pow,show sin x^(deg G v-T.card)=sin x^deg G v/sin x^T.card by
  rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (kG hu)]]
 ring
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
lemma iv {V W : Type} [Fintype V] (N : Finset V) (P : V → Finset W)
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
lemma integrate (he : af G) {K : ℝ → ℝ} (hk : Continuous K)
  (hb : ∀ Y ∈ dk G (S.erase v), ∀ x ∈ Set.Ioo 0 π,
    ∑ m ∈ used G Y, bB G S v m x ≤ (used G Y).card*K x) :
  Angle.H (deg G v)*F G S ≤ F G (S.erase v)*Angle.mean K := by
 have h (Y : eH V) (hy : Y ∈ dk G (S.erase v)) :
   ∑ m ∈ used G Y, Angle.H (deg G v)*bz G S v m ≤
    ∑ _m ∈ used G Y, Angle.mean K := by
  have hc : Continuous (fun x => ∑ m ∈ used G Y, bB G S v m x) :=
   continuous_finsetSum _ fun _ _ => fT _ _ _ _
  have hi := Angle.bu hc (by fun_prop) (hb Y hy)
  rw [Angle.fi _ _ (fun _ => fT _ _ _ _),Angle.ba] at hi
  have hf (m : dW V) (hm : m ∈ used G Y) := jV he (e4.mp hm).1 S v
  rw [sum_congr rfl hf] at hi
  rw [sum_const,nsmul_eq_mul]
  exact hi
 have hl := sum_le_sum h
 rw [← d3 G (S.erase v) (fun m => Angle.H (deg G v)*bz G S v m),
  ← d3 G (S.erase v) (fun _ => Angle.mean K)] at hl
 have h1 (m : dW V) : b6 G (S.erase v) m * (Angle.H (deg G v) * bz G S v m) =
   Angle.H (deg G v)*(b6 G (S.erase v) m*bz G S v m) := by ring
 simp_rw [h1] at hl
 rw [← mul_sum,← sD he,← sum_mul] at hl
 rw [F,F,← mul_div_assoc,div_mul_eq_mul_div]
 exact div_le_div_of_nonneg_right hl (by positivity)
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
lemma ow {A : Type} {P : Finset A} {f : A → ℝ} {b : ℝ} (hb : 0 < b)
  (hh : ∑ x ∈ P, (f x)^2 ≤ P.card*b^2) : ∑ x ∈ P, f x ≤ P.card*b := by
 have hl : ∑ x ∈ P, 2*b*f x ≤ ∑ x ∈ P, ((f x)^2+b^2) :=
  sum_le_sum (fun x _ => by linarith only [sq_nonneg (f x-b)])
 rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hl
 apply le_of_mul_le_mul_left _ hb
 linarith only [hh,hl]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
 {Y : eH V} {x : ℝ}
def aw (G : SimpleGraph V) (S : Finset V) (v i : V) :=
 av.z (deg G i) (q G S v i)
def nt (G : SimpleGraph V) (S : Finset V) (v i : V) (x : ℝ) (p : V → V) :=
 sin x * jl G S v i p (slope x)
lemma pl (G : SimpleGraph V) (S : Finset V) (v i : V) (hx : x ∈ Set.Ioo 0 π)
  (p : V → V) : 0 ≤ nt G S v i x p :=
 mul_nonneg (sin_pos_of_mem_Ioo hx).le (sqrt_nonneg _)
lemma cn (h : i ∈ ak G S v) : 0 ≤ aw G S v i :=
 av.z_nn (uT _ _ _ _) (q_pos h)
lemma sH (G : SimpleGraph V) (S : Finset V) (v i : V) (hx : x ∈ Set.Ioo 0 π)
  (p : V → V) :
  nt G S v i x p ^ 2 =
   sin x^2 + br (free G S v i) p * (cos x/q G S v i)^2 := by
 have hp := sin_pos_of_mem_Ioo hx
 have hh := pB (free G S v i) p
 rw [nt,mul_pow,jl,sq_sqrt (by positivity),slope,div_pow,div_pow,sq_abs,div_pow]
 field_simp
lemma kc (hy : aB G (S.erase v) Y) (i : V) :
  free G S v i ⊆ cS G i \ Y i := by
 intro j hj
 obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
 exact mem_sdiff.mpr ⟨h1,fun h => h2 (hy.sub i h)⟩
lemma gH (hy : aB G (S.erase v) Y) (h : i ∈ ak G S v) :
  ∑ p ∈ keep (cS G i) (Y i), br (free G S v i) p ≤
   (keep (cS G i) (Y i)).card * (q G S v i:ℝ)^2*aw G S v i :=
 conditional (hy.gw i) (kc hy i) ⟨v,oI h⟩
lemma fp (hy : aB G (S.erase v) Y) (h : i ∈ ak G S v)
  (hx : x ∈ Set.Ioo 0 π) :
  ∑ p ∈ keep (cS G i) (Y i), nt G S v i x p ≤
   (keep (cS G i) (Y i)).card * Angle.rad (aw G S v i) x := by
 have hz := cn h
 have hp := sin_pos_of_mem_Ioo hx
 have hq : 0 < (q G S v i : ℝ) := by exact_mod_cast q_pos h
 apply ow (by unfold Angle.rad; positivity)
 simp_rw [sH _ _ _ _ hx]
 rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,Angle.rad,sq_sqrt (by positivity)]
 have hm := mul_le_mul_of_nonneg_right (gH hy h) (sq_nonneg (cos x/q G S v i))
 field_simp at hm ⊢
 linarith only [hm]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {v : V} {m : dW V} {x : ℝ}
def dF (G : SimpleGraph V) (S : Finset V) (v : V) (g : V → ℝ → ℝ) (x : ℝ) :=
 sin x^(deg G v-size G S v) * ∏ i ∈ ak G S v, g i x
lemma m0 (hm : m ∈ ax G) (S : Finset V) (v : V) (hx : x ∈ Set.Ioo 0 π) :
  bB G S v m x ≤ sin x^(deg G v-size G S v) *
   ∏ i ∈ ak G S v, nt G S v i x (m i) := by
 have hp := sin_pos_of_mem_Ioo hx
 rw [j2 _ _ _ _ hx]
 refine (mul_le_mul_of_nonneg_left (jN hm S v (j5 hx))
  (pow_nonneg hp.le _)).trans_eq ?_
 simp only [nt]
 rw [prod_mul_distrib,prod_const,← mul_assoc,← pow_add,show (ak G S v).card=size G S v from rfl,
  Nat.sub_add_cancel (size_le G S v)]
lemma gr (he : af G) {g : V → ℝ → ℝ}
  (hc : ∀ i ∈ ak G S v, Continuous (g i))
  (hb : ∀ Y, aB G (S.erase v) Y → ∀ i ∈ ak G S v, ∀ x ∈ Set.Ioo 0 π,
    ∑ p ∈ keep (cS G i) (Y i), nt G S v i x p ≤
     (keep (cS G i) (Y i)).card * g i x) :
  Angle.H (deg G v)*F G S ≤ F G (S.erase v)*Angle.mean (dF G S v g) := by
 refine integrate he (Continuous.mul (by fun_prop) (continuous_finsetProd _ hc)) ?_
 intro Y hy x hx
 have hv := bh.mp hy
 have hp := sin_pos_of_mem_Ioo hx
 let c := sin x^(deg G v-size G S v)
 calc
  _ ≤ ∑ m ∈ used G Y, c*∏ i ∈ ak G S v, nt G S v i x (m i) :=
   sum_le_sum (fun m hm => m0 (e4.mp hm).1 S v hx)
  _ = c*∑ m ∈ used G Y, ∏ i ∈ ak G S v, nt G S v i x (m i) := by rw [mul_sum]
  _ ≤ c*((used G Y).card*∏ i ∈ ak G S v, g i x) := by
   apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le _)
   exact iv _ (fun i => keep (cS G i) (Y i)) (fun i => nt G S v i x)
    (fun i => g i x) (fun i _ p _ => pl _ _ _ _ hx p) (fun i hi => hb Y hv i hi x hx)
  _ = _ := by rw [dF]; exact mul_left_comm _ _ _
lemma basic (he : af G) (S : Finset V) (v : V) :
  Angle.H (deg G v)*F G S ≤ F G (S.erase v)*
   Angle.mean (dF G S v (fun i => Angle.rad (aw G S v i))) :=
 gr he (fun _ _ => Angle.bl _) (fun _ hy _ hi _ hx => fp hy hi hx)
end ab.aj
namespace ab.Angle
open Real Finset
open scoped Classical
variable {ι : Type} {N : Finset ι} {z : ι → ℝ} {p : ℝ}
lemma sK (hp : 0 < p) (hz : ∀ i ∈ N, 0 < z i)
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
lemma ps {w : ℝ} {a M : ι → ℝ} (hn : N.Nonempty)
  (hw : 0 < w) (ha : ∀ i ∈ N, 0 < a i) (hm : ∀ i ∈ N, 0 < M i) :
  (N.card:ℝ)*((w*∏ i ∈ N, a i)/exp ((∑ i ∈ N, log (M i))/N.card)) ≤
  ∑ i ∈ N, (w*a i^N.card)/(M i) := by
 have ht : 0 < (N.card:ℝ) := by exact_mod_cast card_pos.mpr hn
 have hp := prod_pos ha
 refine sK (by positivity) (fun i hi => div_pos (mul_pos hw (pow_pos (ha i hi) _)) (hm _ hi)) ?_
 have h (i : ι) (hi : i ∈ N) :
   log (w*a i^N.card/M i) = log w+(N.card:ℝ)*log (a i)-log (M i) := by
  rw [log_div (mul_pos hw (pow_pos (ha i hi) _)).ne' (hm i hi).ne',
   log_mul hw.ne' (pow_pos (ha i hi) _).ne',log_pow]
 rw [log_div (by positivity) (by positivity),log_exp,log_mul hw.ne' hp.ne',
  log_prod (fun i hi => (ha i hi).ne'),sum_congr rfl h,sum_sub_distrib,
  sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
 field_simp
lemma mL {f : ℝ → ℝ} (c : ℝ) :
  mean (fun x => f x / c) = mean f / c := by
 simp only [div_eq_inv_mul,ba]
lemma holder {w : ℝ → ℝ} {f : ι → ℝ → ℝ} (hn : N.Nonempty)
  (hc : Continuous w) (hw : ∀ x ∈ Set.Ioo 0 π, 0 < w x)
  (hf : ∀ i, Continuous (f i))
  (hp : ∀ i ∈ N, ∀ x ∈ Set.Ioo 0 π, 0 < f i x)
  (hm : ∀ i ∈ N, 0 < eW w (f i) N.card) :
  mean (fun x => w x * ∏ i ∈ N, f i x) ≤
   exp ((∑ i ∈ N, log (eW w (f i) N.card))/N.card) := by
 let M (i : ι) := eW w (f i) N.card
 let b := exp ((∑ i ∈ N, log (M i))/N.card)
 have hb : 0 < b := exp_pos _
 have ht : 0 < (N.card:ℝ) := by exact_mod_cast card_pos.mpr hn
 have hh (i : ι) :
   Continuous (fun x => w x*(f i x)^N.card / M i) :=
  (hc.mul ((hf i).pow _)).div_const _
 have hu : Continuous (fun x => (N.card:ℝ)*((w x*∏ i ∈ N, f i x)/b)) :=
  continuous_const.mul ((hc.mul (continuous_finsetProd _ (fun i _ => hf i))).div_const _)
 have h := bu hu (continuous_finsetSum _ (fun i _ => hh i))
  (fun x hx => ps hn (hw x hx) (fun i hi => hp i hi x hx) hm)
 rw [ba,mL,fi _ _ hh] at h
 have h1 (i : ι) (hi : i ∈ N) : mean (fun x => w x*(f i x)^N.card/M i) = 1 := by
  rw [mL]
  exact div_self (hm i hi).ne'
 rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one] at h
 exact (div_le_one hb).mp (le_of_mul_le_mul_left (by simpa only [mul_one] using h) ht)
end ab.Angle
namespace ab.aj
open Real Finset av
open scoped Classical
open ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S N : Finset V} {v i : V}
lemma eI (he : af G) {L : ℝ}
  (h : H (deg G v)*F G S ≤ F G (S.erase v)*L) :
  bd G S v + log (H (deg G v)) ≤ log L := by
 have h1 := cA (deg G v)
 have h2 := nb he S
 have h3 := nb he (S.erase v)
 have h4 := pos_of_mul_pos_right ((mul_pos h1 h2).trans_le h) h3.le
 have hh := log_le_log (mul_pos h1 h2) h
 rw [log_mul h1.ne' h2.ne',log_mul h3.ne' h4.ne'] at hh
 rw [bd]
 linarith only [hh]
lemma dU (he : af G) (hi : i ∈ ak G S v)
  (hf : Full G S i) : aw G S v i = 1 := by
 have h1 := gf hi
 have h2 := size_pos hi
 unfold Full at hf
 obtain ⟨k,hk⟩ := he i
 have h3 : q G S v i = 1 := by omega
 have hp : 1 < (deg G i:ℝ) := by exact_mod_cast (by omega : 1 < deg G i)
 rw [aw,h3,av.z,Nat.cast_one,one_mul,div_self (by linarith)]
lemma aO {a : ℕ} (hi : i ∈ ak G S v) (hd : deg G i = a+1) :
  aw G S v i = Open.Z (a:ℝ) (size G S i) := by
 have h : (q G S v i:ℝ)+size G S i = (a:ℝ)+1+1 := by
  exact_mod_cast (gf hi).trans (congrArg Nat.succ hd)
 rw [aw,hd,av.z,Open.Z,Nat.cast_succ,
  show (q G S v i:ℝ) = a+2-size G S i by linarith,
  show (a:ℝ)+1-(a+2-size G S i) = size G S i-1 by ring,add_sub_cancel_right,mul_comm]
lemma dB (he : af G) (hs : N ⊆ ak G S v)
  (hf : ∀ i ∈ ak G S v, i ∉ N → Full G S i) :
  H (deg G v)*F G S ≤ F G (S.erase v)*
   mean (fun x => sin x^(deg G v-size G S v)*∏ i ∈ N, rad (aw G S v i) x) := by
 refine (basic he S v).trans_eq ?_
 congr 2
 funext x
 rw [dF]
 congr 1
 symm
 refine prod_subset hs (fun i hi hn => ?_)
 rw [dU he hi (hf i hi hn),rad,one_mul,sin_sq_add_cos_sq,sqrt_one]
lemma de (he : af G) (hs : N ⊆ ak G S v)
  (hf : ∀ i ∈ ak G S v, i ∉ N → Full G S i) (hn : N.Nonempty) :
  bd G S v + log (H (deg G v)) ≤
   (∑ i ∈ N, log (ay (deg G v-size G S v+N.card) N.card (aw G S v i))) / N.card := by
 let w := fun x : ℝ => sin x^(deg G v-size G S v)
 let f := fun i => rad (aw G S v i)
 have hid (i : V) : eW w (f i) N.card =
   ay (deg G v-size G S v+N.card) N.card (aw G S v i) := by
  unfold eW ay kernel
  rw [Nat.add_sub_cancel]
  rfl
 have hh := holder (w:=w) (f:=f) hn (by unfold w; fun_prop)
  (fun _ hx => pow_pos (sin_pos_of_mem_Ioo hx) _) (fun _ => bl _)
  (fun _ hi x hx => (sin_pos_of_mem_Ioo hx).trans_le (bQ (cn (hs hi)) x))
  (fun i hi => by rw [hid]; exact bc (by omega) (cn (hs hi)))
 simp_rw [hid] at hh
 have hu := eI he ((dB he hs hf).trans
  (mul_le_mul_of_nonneg_left hh (nb he _).le))
 rwa [log_exp] at hu
lemma bY (he : af G) (h : Full G S v)
  (hf : ∀ i ∈ ak G S v, Full G S i) : bd G S v + log (H (deg G v)) ≤ 0 := by
 have h1 := eI he (dB (N:=∅) he (empty_subset _) (fun i hi _ => hf i hi))
 simpa only [show size G S v = deg G v from h,Nat.sub_self,pow_zero,prod_empty,one_mul,
  c0,log_one] using h1
end ab.aj
namespace ab.Angle
open Real Finset
open scoped Classical
open ag
lemma mY (k : ℕ) :
  2*log (H (k+1)) ≤ log (H k)+log (H (k+2)) := by
 have h := hF (fF continuous_sin (fun _ => le_rfl)) k
 simpa only [eW,one,one_mul,H] using h
lemma q7 {u : ℕ → ℝ} (hc : ∀ j, 2*u (j+1) ≤ u j+u (j+2))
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
lemma nY {d n : ℕ} (hd : 4 ≤ d) (he : Even d) (hn : 1 ≤ n) (hu : n < d) :
  log (H (d-n)) - log (H d) < n*beta (d-2) := by
 let u := fun j : ℕ => log (H j)-log (H d)-((d:ℝ)-j)*beta (d-2)
 have hc (j : ℕ) : 2*u (j+1) ≤ u j+u (j+2) := by
  unfold u
  push_cast
  linarith only [mY j]
 have h1 : log (H 1) = -2 * (log (π/2)/2) := by
  rw [tQ,log_div (by norm_num) pi_pos.ne',log_div pi_pos.ne' (by norm_num)]
  ring
 have ha : u 1 < 0 := by
  dsimp only [u]
  rw [h1,Nat.cast_one,← _root_.ab.aq.eU he]
  exact sub_neg.mpr (cu hd he).gQ
 have hh := q7 hc ha (show u d ≤ 0 by simp [u])
  (by omega : 1 ≤ d-n) (by omega)
 unfold u at hh
 rw [Nat.cast_sub hu.le,sub_sub_cancel] at hh
 exact sub_neg.mp hh
end ab.Angle
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
lemma cK (h : ¬Full G S v) : size G S v < deg G v :=
 lt_of_le_of_ne (size_le _ _ _) h
lemma aA (he : af G) (hi : i ∈ ak G S v) : 2 ≤ deg G i := by
 have h := size_pos hi
 have h1 := size_le G S i
 obtain ⟨k,hk⟩ := he i
 omega
lemma b7 (h : Full G S i) : coeff G S i = beta (deg G i) := by
 unfold Full at h
 rw [coeff,ju,if_pos h]
lemma b8 (h : ¬Full G S i) :
  coeff G S i = Open.step (↑(deg G i-1:ℕ)) (size G S i) := by
 unfold Full at h
 rw [coeff,ju,if_neg h]
lemma d5 (hi : i ∈ ak G S v) (h : ¬Full G S i) : 0 ≤ coeff G S i := by
 rw [b8 h]
 exact Open.tp (size_pos hi)
  (by exact_mod_cast (by have := cK h; omega : size G S i ≤ deg G i - 1))
lemma mX {d n : ℕ} : ay d n 1 = H (d-n) := by
 unfold ay H
 congr 1
 funext x
 simp only [ab.Angle.kernel,one_mul,sin_sq_add_cos_sq,sqrt_one,one_pow,mul_one]
def aK (G : SimpleGraph V) (S : Finset V) (v i : V) :=
 log (ay (deg G v) (size G S v) (aw G S v i)/H (deg G v))/size G S v
lemma iM (he : af G) (hv : ¬Full G S v) (hi : i ∈ ak G S v)
  (hf : Full G S i) (hd : size G S i ≤ size G S v) :
  aK G S v i < coeff G S i := by
 have h1 := aA he hi
 have h2 := cK hv
 have h3 := he v
 have h4 := he i
 have hl : deg G i ≤ deg G v-2 ∧ 4 ≤ deg G v := by
  obtain ⟨a,ha⟩ := h3
  obtain ⟨b,hb⟩ := h4
  unfold Full at hf
  omega
 have hn : 1 ≤ size G S v := by unfold Full at hf; omega
 have hp : 0 < (size G S v:ℝ) := by exact_mod_cast hn
 have hh := dI h1 hl.1 h4 (bj hl.2 h3).2
 rw [aK,dU he hi hf,mX,
  log_div (cA _).ne' (cA _).ne',b7 hf,div_lt_iff₀ hp]
 linarith only [nY hl.2 h3 hn h2,mul_le_mul_of_nonneg_left hh hp.le]
lemma dX (he : af G) (hv : ¬Full G S v) (hi : i ∈ ak G S v)
  (hd : size G S i ≤ size G S v) :
  let b := term ah (deg G v) (size G S v)/size G S v + coeff G S i
  aK G S v i ≤ b ∧ (2 ≤ size G S v → aK G S v i < b) := by
 have h1 := aA he hi
 have h2 := cK hv
 have h3 := size_pos hi
 have h4 : size G S v ≤ deg G v-1 := by omega
 dsimp only
 have hv' : size G S v ≠ deg G v := hv
 rw [term,if_neg hv']
 by_cases hf : Full G S i
 ·have hn : 0 ≤ Open.fR (↑(deg G v-1:ℕ)) (size G S v)/size G S v :=
   div_nonneg (Open.f4 (by exact_mod_cast h4)) (by positivity)
  have hu := iM he hv hi hf hd
  exact ⟨by linarith,fun _ => by linarith⟩
 ·have hi' : size G S i ≤ deg G i - 1 := by have := cK hf; omega
  have hd' : deg G v - 1+1 = deg G v := by omega
  have hq := aO hi (show deg G i = deg G i-1+1 by omega)
  have h := (comparison h3 hd h4 hi').1
  rw [hd'] at h
  rw [aK,hq,b8 hf]
  refine ⟨h,fun hn => ?_⟩
  have h' := gL h3 hd h4 hi' hn
  rwa [hd'] at h'
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma k4 (he : af G) (S : Finset V) (v : V) :
  bd G S v ≤ ∑ i ∈ ak G S v, aK G S v i := by
 by_cases hn : (ak G S v).Nonempty
 ·have h1 := de he (Subset.refl (ak G S v)) (fun _ hi hn' => (hn' hi).elim) hn
  have h2 : (0:ℝ) < size G S v := by exact_mod_cast card_pos.mpr hn
  have h3 : deg G v - size G S v + (ak G S v).card = deg G v :=
   Nat.sub_add_cancel (size_le _ _ _)
  rw [h3] at h1
  have hh (i) (hi : i ∈ ak G S v) : aK G S v i =
    (log (ay (deg G v) (size G S v) (aw G S v i))-log (H (deg G v))) /
          size G S v := by
   rw [aK,log_div (bc (size_le _ _ _) (cn hi)).ne' (cA _).ne']
  rw [sum_congr rfl hh, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul,sub_div]
  rw [show (ak G S v).card = size G S v from rfl] at *
  rw [mul_div_cancel_left₀ _ h2.ne']
  linarith only [h1]
 ·have h1 := not_nonempty_iff_eq_empty.mp hn
  have ht := eI he (dB (G:=G) (S:=S) (v:=v) (N:=∅) he
   (empty_subset _) (fun i hi => by simp [h1] at hi))
  simp only [size,h1,card_empty,Nat.sub_zero,prod_empty,mul_one] at ht
  rw [h1,sum_empty]
  change bd G S v + log (H (deg G v)) ≤ log (H (deg G v)) at ht
  linarith only [ht]
lemma kK (he : af G) (hp : aI G p) (hv : v ∈ S)
  (ho : ¬Full G S v) (hd : ∀ i ∈ ak G S v, size G S i ≤ size G S v) :
  0 ≤ bD G p S v ∧ (2 ≤ size G S v → 0 < bD G p S v) := by
 let t := term ah (deg G v) (size G S v)
 let f := fun i => t/size G S v + coeff G S i
 have hs : (∑ i ∈ ak G S v, f i) = t + ∑ i ∈ ak G S v, coeff G S i := by
  by_cases hn : size G S v = 0
  ·have hz : t = 0 := by
    have hm : size G S v ≠ deg G v := ho
    unfold t
    rw [term,if_neg hm,hn]
    simp only [Open.fR,Open.tot,range_zero,sum_empty,zero_div]
   simp [f,hz]
  ·have hp' : (size G S v:ℝ) ≠ 0 := by exact_mod_cast hn
   simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,
    show (ak G S v).card = size G S v from rfl, mul_div_cancel₀ _ hp']
 have h1 : (∑ i ∈ ak G S v, f i) - bd G S v ≤ bD G p S v := by
  rw [hs]
  exact fC hp hv
 have h2 := k4 he S v
 constructor
 ·have h3 := sum_le_sum (s:=ak G S v) (f:=aK G S v) (g:=f)
   (fun i hi => (dX he ho hi (hd i hi)).1)
  linarith only [h1,h2,h3]
 ·intro hn
  have h3 := sum_lt_sum_of_nonempty (f:=aK G S v) (g:=f)
   (show (ak G S v).Nonempty from card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hn))
   (fun i hi => (dX he ho hi (hd i hi)).2 hn)
  linarith only [h1,h2,h3]
end ab.aj
namespace ab.aF
open Real Finset
open scoped Classical
variable {α ι : Type} {P Q R : Finset (Finset α)} {g : α → ι}
 {A : Finset α}
def cover (Q : Finset (Finset α)) := Q.biUnion id
@[simp] lemma ef {x : α} : x ∈ cover Q ↔ ∃ D ∈ Q, x ∈ D := by simp [cover]
lemma sv (ha : A ∈ Q) : A ⊆ cover Q := fun _ h => ef.mpr ⟨_,ha,h⟩
lemma Valid.jd (hp : Valid P g) (ha : A ∈ P) (hq : Q ⊆ P) :
  A \ cover Q ∈ P := by
 induction Q using Finset.induction_on with
 | empty => simpa [cover] using ha
 | @insert B Q hb ih =>
  have hh : A \ cover (insert B Q) = (A \ cover Q) \ B := by
   ext x
   simp only [mem_sdiff,cover,biUnion_insert,id_eq,mem_union]
   tauto
  rw [hh]
  exact hp.2 _ (ih ((subset_insert _ _).trans hq)) _ (hq (mem_insert_self _ _))
lemma Valid.jQ (hp : Valid P g) (hq : Q ⊆ P) : Even (cover Q).card := by
 induction Q using Finset.induction_on with
 | empty => simp [cover]
 | @insert B Q hb ih =>
  have hs : Q ⊆ P := (subset_insert _ _).trans hq
  have hh : cover (insert B Q) = (B \ cover Q) ∪ cover Q := by
   ext x
   simp only [mem_sdiff,cover,biUnion_insert,id_eq,mem_union]
   tauto
  rw [hh,card_union_of_disjoint sdiff_disjoint]
  exact (hp.1 _ (hp.jd (hq (mem_insert_self _ _)) hs)).1.add (ih hs)
lemma Valid.iO (hp : Valid P g) (hq : Q ⊆ P) (hr : R ⊆ P) :
  Even (cover Q \ cover R).card := by
 have h : cover Q \ cover R = cover (Q.image (fun A => A \ cover R)) := by
  ext x
  simp only [mem_sdiff,ef,mem_image]
  constructor
  ·rintro ⟨⟨A,ha,hx⟩,hn⟩
   exact ⟨A \ cover R,⟨A,ha,rfl⟩,mem_sdiff.mpr ⟨hx,mt ef.mp hn⟩⟩
  ·rintro ⟨_,⟨A,ha,rfl⟩,hx⟩
   exact ⟨⟨A,ha,(mem_sdiff.mp hx).1⟩,mt ef.mpr (mem_sdiff.mp hx).2⟩
 rw [h]
 apply hp.jQ
 intro D hD
 obtain ⟨A,ha,rfl⟩ := mem_image.mp hD
 exact hp.jd (hq ha) hr
lemma rj (P : Finset (Finset α)) (A : Finset α) : cover (rC P A) ⊆ A := by
 intro x hx
 obtain ⟨_,h,hx⟩ := ef.mp hx
 exact (c8.mp h).2 hx
lemma iS [Fintype ι] {t : ℝ} (hp : Valid P g) (ht : 0 ≤ t)
  (hi : Set.InjOn g (↑(cover P) : Set α)) :
  mass P (fun _ => t) ≤ √(1+t^2)^(cover P).card := by
 refine (eT hp (fun _ => sv) (fun _ _ => ht)).trans_eq ?_
 let U := cover P
 have h1 (i : ι) (_ : i ∈ (univ : Finset ι)) (hn : i ∉ U.image g) :
   loc g U (fun _ => t) i = 1 := by
  have h : U.filter (fun x => g x=i) = ∅ := by
   exact eq_empty_of_forall_notMem fun x hx =>
    hn (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  rw [loc,h,sum_empty,add_zero,sqrt_one]
 unfold bound
 rw [← prod_subset (subset_univ (U.image g)) h1,prod_image hi,← prod_const]
 refine prod_congr rfl fun x hx => ?_
 have hh : U.filter (fun y => g y = g x) = {x} := by
  ext y
  rw [mem_filter,mem_singleton]
  exact ⟨fun ⟨h1,h2⟩ => hi h1 hx h2,fun he => by subst y; exact ⟨hx,rfl⟩⟩
 rw [loc,hh,sum_singleton]
end ab.aF
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v j : V}
 {T : Finset (V × V)}
def a8 (G : SimpleGraph V) (S : Finset V) (v j a : V) :=
 (ak G S v).image fun i => (i,if i=j then a else v)
lemma cV {a b i : V} :
  (i,b) ∈ a8 G S v j a ↔ i ∈ ak G S v ∧ b = (if i=j then a else v) := by
 simp [a8,eq_comm]
lemma nL (G : SimpleGraph V) (S : Finset V) (v j a : V) :
  (a8 G S v j a).card = size G S v :=
 card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.fst h)
lemma oZ (G : SimpleGraph V) (S : Finset V) (v j a : V) :
  gb (a8 G S v j a) := by
 rintro ⟨i,b⟩ hi ⟨l,c⟩ hl h
 change i = l at h
 subst l
 exact Prod.ext rfl ((cV.mp hi).2.trans (cV.mp hl).2.symm)
lemma mW (hj : j ∈ ak G S v) {a b : V} (hne : a ≠ b) :
  a8 G S v j a \ a8 G S v j b = {(j,a)} := by
 ext ⟨i,c⟩
 rw [mem_sdiff,cV,cV,mem_singleton]
 by_cases hi : i = j
 ·subst i
  by_cases h : c = a
  ·simp [hj,h,hne]
  ·simp [h]
 ·simp [hi]; tauto
structure Single (G : SimpleGraph V) (S : Finset V) (v j : V) : Prop where
 at_v : size G S v = deg G v
 uU : j ∈ ak G S v
 many : 2 ≤ q G S v j
 others : ∀ i ∈ ak G S v, i ≠ j → q G S v i = 1
lemma Single.cP (h : Single G S v j) (ht : T ∈ cv G S v) (a : V) :
  T ⊆ a8 G S v j a ↔ ∀ b ∈ aX T j, b = a := by
 obtain ⟨hu,_⟩ := aH.mp ht
 constructor
 ·intro hs b hb
  simpa using (cV.mp (hs (bo.mp hb))).2
 ·rintro hs ⟨i,b⟩ hb
  obtain ⟨hi,hb'⟩ := bJ.mp (hu hb)
  refine cV.mpr ⟨hi,?_⟩
  split
  ·next he =>
   subst i
   exact hs b (bo.mpr hb)
  ·next he =>
   have h1 : (free G S v i).card = 1 := h.others i hi he
   exact card_le_one.mp h1.le _ hb' _ (oI hi)
lemma Single.weight (h : Single G S v j) (ht : T ∈ cv G S v) (t : ℝ) :
  ∏ x ∈ T, values G S v t x =
   t^T.card * (if j ∈ a7 T then 1/(q G S v j:ℝ) else 1) := by
 have hs := ew (aH.mp ht).1
 have hi := (aH.mp ht).2
 have he : (∏ i ∈ a7 T, 1/(q G S v i:ℝ)) =
   if j ∈ a7 T then 1/(q G S v j:ℝ) else 1 := by
  by_cases hj : j ∈ a7 T
  ·rw [if_pos hj]
   refine prod_eq_single_of_mem j hj (fun i hii hn => ?_)
   simp [h.others i (hs hii) hn]
  ·rw [if_neg hj]
   refine prod_eq_one fun i hii => ?_
   have hn : i ≠ j := fun he => hj (he ▸ hii)
   simp [h.others i (hs hii) hn]
 rw [← he,a7,prod_image (show Set.InjOn Prod.fst (↑T : Set (V × V)) from hi),
  ← prod_const,← prod_mul_distrib]
 exact prod_congr rfl fun _ _ => by rw [values,mul_one_div]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v j : V}
 {T : Finset (V × V)} {m : dW V}
open aF
lemma kb (h : Single G S v j) (ht : T ∈ cv G S v) :
  ((free G S v j).filter fun a => T ⊆ a8 G S v j a).card =
  if j ∈ a7 T then 1 else q G S v j := by
 by_cases hj : j ∈ a7 T
 ·obtain ⟨b,hb⟩ := c1.mp hj
  rw [if_pos hj,card_eq_one]
  refine ⟨b,?_⟩
  ext a
  rw [mem_filter,h.cP ht a,mem_singleton]
  constructor
  ·rintro ⟨_,he⟩
   exact (he _ hb).symm
  ·rintro rfl
   have hi := cL (aH.mp ht).2 j
   exact ⟨j9 (aH.mp ht).1 j hb,fun i hi' => card_le_one.mp hi _ hi' _ hb⟩
 ·rw [if_neg hj]
  have he : aX T j = ∅ := not_nonempty_iff_eq_empty.mp (mt c1.mpr hj)
  have hs (a : V) (_ : a ∈ free G S v j) : T ⊆ a8 G S v j a :=
   (h.cP ht a).mpr (by simp [he])
  rw [filter_true_of_mem hs]; rfl
lemma jr (h : Single G S v j) (ht : T ∈ cv G S v) (t : ℝ) :
  ∑ a ∈ free G S v j, (if T ⊆ a8 G S v j a then t^T.card else 0) =
   (q G S v j:ℝ)*∏ x ∈ T, values G S v t x := by
 have hp : 0 < (q G S v j:ℝ) := by exact_mod_cast q_pos h.uU
 rw [← sum_filter,sum_const,nsmul_eq_mul,kb h ht,h.weight ht t]
 split <;> push_cast <;> field_simp
def cP (G : SimpleGraph V) (S : Finset V) (v j : V) (m : dW V) (a : V) :=
 rC (a6 G S v m) (a8 G S v j a)
lemma jb (h : Single G S v j) (m : dW V) (t : ℝ) :
  ∑ a ∈ free G S v j, mass (cP G S v j m a) (fun _ => t) =
   (q G S v j:ℝ)*mass (a6 G S v m) (values G S v t) := by
 unfold cP rC mass
 simp_rw [sum_filter,prod_const]
 rw [sum_comm,mul_sum]
 exact sum_congr rfl fun _ ht => jr h (a0.mp ht).1 t
def g0 (G : SimpleGraph V) (S : Finset V) (v j : V) (m : dW V) (a : V) :=
 cover (cP G S v j m a) = a8 G S v j a
lemma nq (hm : m ∈ ax G) (h : Single G S v j) {a b : V}
  (ha : g0 G S v j m a) (hb : g0 G S v j m b) : a = b := by
 by_contra hn
 have sub (c : V) : cP G S v j m c ⊆ a6 G S v m := fun _ h => (c8.mp h).1
 have he := (valid hm S v).iO (sub a) (sub b)
 unfold g0 at ha hb
 rw [ha,hb] at he
 have hh : Even (a8 G S v j a \ a8 G S v j b).card := by
  convert! he using 2
  ext p; simp only [mem_sdiff]
 rw [mW h.uU hn,card_singleton] at hh
 exact (by decide : ¬Even 1) hh
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v j : V}
 {m : dW V} {x : ℝ}
open aF
lemma iW (hx : x ∈ Set.Ioo 0 π) :
  sin x*√(1+slope x^2) = 1 := by
 have hp := sin_pos_of_mem_Ioo hx
 have h : (sin x*√(1+slope x^2))^2 = 1 := by
  rw [mul_pow,sq_sqrt (by positivity),slope,div_pow,sq_abs]
  field_simp
  linarith only [sin_sq_add_cos_sq x]
 have hl : 0 ≤ sin x*√(1+slope x^2) := by positivity
 nlinarith
lemma lW (he : af G) (hm : m ∈ ax G) (h : Single G S v j)
  (hx : x ∈ Set.Ioo 0 π) (a : V) :
  sin x^deg G v*mass (cP G S v j m a) (fun _ => slope x) ≤
   sin x^2 + if g0 G S v j m a then 1-sin x^2 else 0 := by
 have hp := sin_pos_of_mem_Ioo hx
 let A := a8 G S v j a
 let P := cP G S v j m a
 let k := (cover P).card
 have hs : cover P ⊆ A := rj _ _
 have hi : Set.InjOn Prod.fst (↑(cover P) : Set (V × V)) :=
  fun _ hb _ hc => oZ G S v j a (hs hb) (hs hc)
 have hh : A.card = deg G v := (nL G S v j a).trans h.at_v
 have hk : k ≤ deg G v := (card_le_card hs).trans_eq hh
 have hv : Valid P Prod.fst := (valid hm S v).shrink A
 calc
  _ ≤ sin x^deg G v*√(1+slope x^2)^k :=
    mul_le_mul_of_nonneg_left (iS hv (j5 hx) hi) (by positivity)
  _ = sin x^(deg G v-k) := by
   calc
    _ = sin x^(deg G v-k)*(sin x*√(1+slope x^2))^k := by
          rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hk]
    _ = _ := by rw [iW hx,one_pow,mul_one]
  _ ≤ _ := by
   split
   ·rw [add_sub_cancel]
    exact pow_le_one₀ hp.le (sin_le_one _)
   ·next hn =>
    have hne : k ≠ deg G v := fun heq => hn (eq_of_subset_of_card_le hs (hh.trans heq.symm).le)
    obtain ⟨m1,h1⟩ := he v
    obtain ⟨m2,h2⟩ := hv.jQ (Subset.rfl : P ⊆ P)
    have h2' : k = m2+m2 := h2
    rw [add_zero]
    exact pow_le_pow_of_le_one hp.le (sin_le_one _) (by omega)
lemma iN (he : af G) (hm : m ∈ ax G) (h : Single G S v j)
  (hx : x ∈ Set.Ioo 0 π) : bB G S v m x ≤ (1+sin x^2)/2 := by
 have hh : ((free G S v j).filter (g0 G S v j m)).card ≤ 1 := by
  exact card_le_one.mpr fun a ha b hb => nq hm h (mem_filter.mp ha).2 (mem_filter.mp hb).2
 have h0 : 0 ≤ 1-sin x^2 := by linarith [sin_sq_add_cos_sq x,sq_nonneg (cos x)]
 have h1 := sum_le_sum (s:=free G S v j) (fun a _ => lW he hm h hx a)
 rw [← mul_sum,jb h,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,
  sum_const,nsmul_eq_mul] at h1
 have h2 : (2:ℝ) ≤ q G S v j := by exact_mod_cast h.many
 have h3 : (((free G S v j).filter (g0 G S v j m)).card:ℝ) ≤ 1 := by exact_mod_cast hh
 rw [j2 _ _ _ _ hx]
 apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < q G S v j)
 unfold q at *
 linarith only [h1,mul_le_mul_of_nonneg_right h3 h0,mul_le_mul_of_nonneg_right h2 h0]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v j : V}
lemma sN : Angle.mean (fun x => (1+sin x^2)/2) = 3/4 := by
 have h : (fun x : ℝ => (1+sin x^2)/2) = (fun x : ℝ => 1/2*(1+sin x^2)) := by
  ext x; ring
 rw [h,Angle.ba,Angle.ea continuous_const (by fun_prop),Angle.c0]
 change 1/2*(1+Angle.H 2) = (3:ℝ)/4
 rw [Angle.rQ]
 norm_num
lemma single (he : af G) (h : Single G S v j) :
  Angle.H (deg G v)*F G S ≤ F G (S.erase v)*(3/4) := by
 rw [← sN]
 apply integrate he (by fun_prop)
 intro Y _ x hx
 have hh := sum_le_sum (s:=used G Y) (fun m hm => iN he (e4.mp hm).1 h hx)
 rwa [sum_const,nsmul_eq_mul] at hh
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def an (G : SimpleGraph V) (S : Finset V) (v : V) :=
 (ak G S v).filter (fun i => ¬Full G S i)
@[simp] lemma aG : i ∈ an G S v ↔ i ∈ ak G S v ∧ ¬Full G S i := mem_filter
lemma a9 (G : SimpleGraph V) (S : Finset V) (v : V) :
  an G S v ⊆ ak G S v := filter_subset _ _
lemma aZ (hi : i ∈ ak G S v) (hn : i ∉ an G S v) : Full G S i :=
 Classical.byContradiction (fun h => hn (aG.mpr ⟨hi,h⟩))
lemma e6 (he : af G) (hf : Full G S v)
  (hn : (an G S v).card = 1) : bd G S v + log (H (deg G v)) ≤ -log (4/3) := by
 obtain ⟨j,hj⟩ := card_eq_one.mp hn
 have h := aG.mp (show j ∈ an G S v from hj.symm ▸ mem_singleton_self j)
 have hs : Single G S v j := by
  refine ⟨hf,h.1,?_,?_⟩
  ·have h1 := gf h.1
   have h2 := cK h.2
   omega
  ·intro i hi hne
   have h1 := gf hi
   have h2 := aZ hi (by rw [hj]; exact mt mem_singleton.mp hne)
   unfold Full at h2
   omega
 rw [← log_inv,show ((4:ℝ)/3)⁻¹ = 3/4 by norm_num]
 exact eI he (single he hs)
lemma sY (he : af G) (hp : aI G p) (hv : v ∈ S) (hf : Full G S v) :
  -alpha (deg G v) - (bd G S v + log (H (deg G v))) +
   ∑ i ∈ ak G S v, (coeff G S i - beta (deg G v)) ≤ bD G p S v := by
 have h := fC hp hv
 have hn : (ak G S v).card = deg G v := hf
 unfold Full at hf
 rw [term, if_pos hf, ah, aq.eU (he v)] at h
 rw [alpha,sum_sub_distrib,sum_const,nsmul_eq_mul,hn]
 linarith only [h]
lemma ny (he : af G) (hi : i ∈ ak G S v)
  (hf : Full G S i) (hd : deg G i ≤ deg G v) :
  0 ≤ coeff G S i - beta (deg G v) := by
 rw [b7 hf]
 exact sub_nonneg.mpr (dI (aA he hi) hd (he i) (he v))
lemma bP (he : af G) (hp : aI G p) (hv : v ∈ S)
  (hf : Full G S v) {N : Finset V} (hs : N ⊆ ak G S v)
  (hm : ∀ i ∈ ak G S v, i ∉ N → Full G S i ∧ deg G i ≤ deg G v) :
  -alpha (deg G v) - (bd G S v + log (H (deg G v))) +
   ∑ i ∈ N, (coeff G S i - beta (deg G v)) ≤ bD G p S v := by
 refine le_trans (add_le_add le_rfl ?_) (sY he hp hv hf)
 exact sum_le_sum_of_subset_of_nonneg hs
  (fun i hi hn => ny he hi (hm i hi hn).1 (hm i hi hn).2)
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma iH {d t : ℕ} (hd : 4 ≤ d) (he : Even d)
  (ht : 2 ≤ t) (hu : t ≤ d) (hi : i ∈ an G S v) (hs : size G S i < d) :
  alpha d + log (ay t t (aw G S v i)) < t*(coeff G S i - beta d) := by
 obtain ⟨h1,h2⟩ := aG.mp hi
 have h3 := size_pos h1
 have h4 := cK h2
 have h5 : d-1+1 = d := by omega
 have h := ki (D:=d-1) (B:=deg G i-1) (t:=t) (by omega)
  (by rwa [h5]) h3 (by omega) (by omega) ht (by omega)
 rw [h5,W] at h
 rw [aO (a:=deg G i-1) h1 (by omega),b8 h2]
 linarith only [h]
lemma js (he : af G) (hp : aI G p) (hv : v ∈ S)
  (hf : Full G S v) (hd : 4 ≤ deg G v) (hn : (an G S v).Nonempty)
  (hm : ∀ i ∈ ak G S v, Full G S i → deg G i ≤ deg G v)
  (hl : ∀ i ∈ an G S v, size G S i < deg G v) : 0 < bD G p S v := by
 have h := bP he hp hv hf (a9 G S v)
  (fun i hi h' => ⟨aZ hi h', hm i hi (aZ hi h')⟩)
 have ht := card_pos.mpr hn
 by_cases hc : (an G S v).card = 1
 ·have hc' := e6 he hf hc
  have hx := (max_lt_iff.mp (pairs hd (he v)).1).1
  have hn' := sum_nonneg (s:=an G S v) (f:=coeff G S)
   (fun _ hi => d5 (aG.mp hi).1 (aG.mp hi).2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc,Nat.cast_one] at h
  linarith only [h,hc',hx,hn']
 ·have hu : (an G S v).card ≤ deg G v :=
   (card_le_card (a9 G S v)).trans_eq hf
  have hc' := de he (a9 G S v) (fun _ hi hm' => aZ hi hm') hn
  rw [show size G S v = deg G v from hf,Nat.sub_self,zero_add] at hc'
  have ht' : (0:ℝ) < (an G S v).card := by exact_mod_cast ht
  replace hc' := (le_div_iff₀ ht').mp hc'
  have hh := sum_lt_sum_of_nonempty hn
   (fun i hi => iH hd (he v) (by omega : 2 ≤ (an G S v).card) hu hi (hl i hi))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum] at hh
  apply lt_of_lt_of_le _ h
  apply pos_of_mul_pos_left _ ht'.le
  linarith only [hh,hc']
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
 {Y : eH V} {x : ℝ} {p : V → V}
omit [Fintype V] in
lemma oR {F U : Finset V} (h : bf U p) (hf : F ⊆ U) (hc : F.card = 2) :
  br F p = 0 ∨ br F p = 2 := by
 by_cases he : ∀ a ∈ F, p a ∉ F
 ·right
  have hh : fK F p = F := filter_true_of_mem he
  simp [br,hh,hc]
 ·push Not at he
  obtain ⟨a,ha,hpa⟩ := he
  have hi := (h.move a).mpr (hf ha)
  have hh : F = {p a,a} := by
   symm
   apply eq_of_subset_of_card_le
   ·intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> assumption
   rw [hc,card_pair hi]
  have h0 : fK F p = ∅ := by
   apply eq_empty_of_forall_notMem
   intro j hj
   obtain ⟨hj,hn⟩ := mem_filter.mp hj
   rw [hh,mem_insert,mem_singleton] at hj
   rcases hj with rfl|rfl
   ·rw [h.inv] at hn
    exact hn ha
   ·exact hn hpa
  left; simp [br,h0]
lemma tf (h : q G S v i = 2)
  (hp : bf (cS G i) p) (hx : x ∈ Set.Ioo 0 π) :
  nt G S v i x p = sin x + br (free G S v i) p *
   ((Angle.rad (1/2) x-sin x)/2) := by
 have hh := sH G S v i hx p
 have hv := pl G S v i hx p
 have hs := sin_pos_of_mem_Ioo hx
 rw [h,Nat.cast_ofNat] at hh
 rcases oR hp (gl G S v i) h with h1|h1
 ·rw [h1] at hh ⊢
  nlinarith only [hv,hh,hs]
 ·rw [h1] at hh ⊢
  have h2 : 0 ≤ Angle.rad (1/2) x := sqrt_nonneg _
  have h3 : Angle.rad (1/2) x^2 = sin x^2+1/2*cos x^2 := sq_sqrt (by positivity)
  nlinarith only [hv,hh,h2,h3]
lemma qB {d a : ℕ} (ha : 2 ≤ a) (hd : a ≤ d) :
  (2:ℝ)^2*av.z a 2 ≤ 2*(1-1/((d:ℝ)-1)) := by
 have h : 2 ≤ (a:ℝ) := by exact_mod_cast ha
 have h1 : (a:ℝ) ≤ d := by exact_mod_cast hd
 have hp : 0 < (a:ℝ)-1 := by linarith
 have hq : 0 < (d:ℝ)-1 := by linarith
 rw [av.z,Nat.cast_ofNat]
 field_simp
 linarith
lemma mz {d : ℕ} (hy : aB G (S.erase v) Y) (hi : i ∈ ak G S v)
  (hq : q G S v i = 2) (hd : deg G i ≤ d) (hx : x ∈ Set.Ioo 0 π) :
  ∑ p ∈ keep (cS G i) (Y i), nt G S v i x p ≤
   (keep (cS G i) (Y i)).card * Angle.dh (1/((d:ℝ)-1)) x := by
 have ha : 2 ≤ deg G i := hq ▸ uT G S v i
 have ht := gH hy hi
 rw [aw,hq,Nat.cast_ofNat,mul_assoc] at ht
 have hb := ht.trans (mul_le_mul_of_nonneg_left (qB ha hd) (by positivity))
 have he (p : V → V) (hp : p ∈ keep (cS G i) (Y i)) := tf hq (d9.mp hp).1 hx
 have h0 : 0 ≤ (Angle.rad (1/2) x - sin x)/2 := by
  linarith only [Angle.bQ (by norm_num : (0:ℝ) ≤ 1/2) x]
 rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,Angle.dh]
 linarith only [mul_le_mul_of_nonneg_right hb h0]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma px (he : af G) (hf : Full G S v)
  (ho : ∀ i ∈ an G S v, q G S v i = 2 ∧ deg G i ≤ deg G v) :
  bd G S v + log (H (deg G v)) ≤
   log (eW one (dh (1/((deg G v:ℝ)-1))) (an G S v).card) := by
 let b := dh (1/((deg G v:ℝ)-1))
 let g := fun i => if i ∈ an G S v then b else rad (aw G S v i)
 have h : H (deg G v)*F G S ≤ F G (S.erase v)*mean (dF G S v g) := by
  apply gr he
  ·intro i _
   unfold g
   split
   ·exact eF _
   ·exact bl _
  ·intro Y hy i hi x hx
   unfold g
   split
   next hn => exact mz hy hi (ho i hn).1 (ho i hn).2 hx
   next => exact fp hy hi hx
 apply (eI he h).trans_eq
 unfold eW
 congr 2
 funext x
 rw [dF,show size G S v = deg G v from hf,Nat.sub_self,pow_zero,one]
 have hh (i : V) (hi : i ∈ ak G S v) (hn : i ∉ an G S v) : g i x = 1 := by
  simp only [g,if_neg hn,dU he hi (aZ hi hn),rad,one_mul,
   sin_sq_add_cos_sq,sqrt_one]
 rw [← prod_subset (a9 G S v) hh]
 rw [prod_congr (s₂:=an G S v) (g:=fun _ => b x) rfl
  (fun i hi => by simp only [g,if_pos hi]),prod_const]
lemma sa (he : af G) (hf : Full G S v) (hd : 4 ≤ deg G v)
  (hn : (an G S v).Nonempty)
  (ho : ∀ i ∈ an G S v, q G S v i = 2 ∧ deg G i ≤ deg G v) :
  2*alpha (deg G v) + (an G S v).card*(beta (deg G v) - ao (deg G v)) <
   -(bd G S v + log (H (deg G v))) := by
 by_cases hc : (an G S v).card = 1
 ·rw [hc,Nat.cast_one]
  linarith only [(max_lt_iff.mp (pairs hd (he v)).1).2,e6 he hf hc]
 ·have hh := card_pos.mpr hn
  have hu : (an G S v).card ≤ deg G v :=
   (card_le_card (a9 G S v)).trans_eq hf
  exact (oF hd (he v) (by omega) hu).trans_le (neg_le_neg (px he hf ho))
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def Clean (G : SimpleGraph V) (S : Finset V) (u : V) :=
 ∀ i ∈ ak G S u, Full G S i ∧ deg G i ≤ deg G u
lemma dG (hv : v ≠ u) (h : v ∉ ak G S u) :
  ak G (S.erase u) v = ak G S v := by
 ext i
 by_cases hi : i = u
 ·subst i
  exact iff_of_false (fun x => (mem_erase.mp (au.mp x).2.1).1 rfl) (mt bx.mp h)
 ·simp [hv,hi]
lemma dE (hf : Full G S i) (hi : i ∈ ak G S u) :
  ¬Full G (S.erase u) i ∧ size G (S.erase u) i = deg G i - 1 := by
 have h := size_pos hi
 unfold Full at *
 rw [size_drop hi]
 omega
lemma dz (hv : v ≠ u) (h : v ∉ ak G S u) (hc : Clean G S v) :
  an G (S.erase u) v = ak G S u ∩ ak G S v := by
 ext i
 rw [aG,dG hv h,mem_inter]
 constructor
 ·rintro ⟨hi,ho⟩
  refine ⟨?_,hi⟩
  by_contra hn
  have hi' : i ≠ u := by rintro rfl; exact h (bx.mp hi)
  exact ho ((cr hi' hn).trans (hc i hi).1)
 ·rintro ⟨hu',hi⟩
  exact ⟨hi,(dE (hc i hi).1 hu').1⟩
lemma nN (he : af G) (hf : Full G S i) (hi : i ∈ ak G S u) :
  coeff G (S.erase u) i = ao (deg G i) := by
 have h := aA he hi
 rw [b8 (dE hf hi).1,(dE hf hi).2,n7 (by omega),
  Nat.sub_add_cancel (by omega)]
lemma oq (he : af G) (hv : v ≠ u) (h : v ∉ ak G S u)
  (hf : Full G S v) (hd : 4 ≤ deg G v) (hc : Clean G S v)
  (hn : (ak G S u ∩ ak G S v).Nonempty) :
  2*alpha (deg G v) + (ak G S u ∩ ak G S v).card*(beta (deg G v) - ao (deg G v)) <
   -(bd G (S.erase u) v + log (H (deg G v))) := by
 rw [← dz hv h hc] at hn ⊢
 apply sa he ((cr hv h).trans hf) hd hn
 intro i hi
 rw [dz hv h hc,mem_inter] at hi
 refine ⟨?_,(hc i hi.2).2⟩
 have hh := gf (show i ∈ ak G (S.erase u) v from (dG hv h).symm ▸ hi.2)
 have hh' := (dE (hc i hi.2).1 hi.1).2
 have h1 := aA he hi.1
 omega
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma qF (he : af G) (hp : aI G p) (hu : u ∈ S) (hv : v ∈ S)
  (hne : v ≠ u) (hn : v ∉ ak G S u) (hfu : Full G S u) (hfv : Full G S v)
  (hd : 4 ≤ deg G v) (heq : deg G u = deg G v) (hcu : Clean G S u) (hcv : Clean G S v)
  (hi : (ak G S u ∩ ak G S v).Nonempty) :
  0 < bD G p S u + bD G p (S.erase u) v := by
 let N := ak G S u ∩ ak G S v
 have h1 := bP he hp hu hfu (N:=N) inter_subset_left
  (fun i hi _ => hcu i hi)
 rw [heq] at h1
 have h2 := bP he hp (mem_erase.mpr ⟨hne,hv⟩) ((cr hne hn).trans hfv)
  (N:=N) (by rw [dG hne hn]; exact inter_subset_right)
  (by
    intro i hi ho
    have h3 : i ∉ an G (S.erase u) v := by rwa [dz hne hn hcv]
    have fo := aZ hi h3
    rw [dG hne hn] at hi
    exact ⟨fo,(hcv i hi).2⟩)
 have h3 := bY he hfu (fun i hi => (hcu i hi).1)
 rw [heq] at h3
 have h4 := oq he hne hn hfv hd hcv hi
 have h5 : (N.card:ℝ) * (ao (deg G v)-beta (deg G v)) ≤
   (∑ i ∈ N, (coeff G S i-beta (deg G v))) +
     ∑ i ∈ N, (coeff G (S.erase u) i-beta (deg G v)) := by
  rw [← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum ?_
  intro i hi
  obtain ⟨hiu,hiv⟩ := mem_inter.mp hi
  obtain ⟨hf,hb⟩ := hcv i hiv
  rw [b7 hf, nN he hf hiu]
  linarith only [sum_mono (aA he hiu) hb (he i) (he v)]
 unfold N at *
 linarith only [h1,h2,h3,h4,h5]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma qA (he : af G) (hf : Full G S v) (hd : deg G v = 2)
  (hn : (an G S v).Nonempty) (hl : ∀ i ∈ an G S v, size G S i < deg G v) :
  bd G S v + log (H (deg G v)) < -((an G S v).card * beta (deg G v)) := by
 have hm : (an G S v).card ≤ 2 := (card_le_card (a9 G S v)).trans_eq
  ((show size G S v = deg G v from hf).trans hd)
 have ht := card_pos.mpr hn
 by_cases hc : (an G S v).card = 1
 ·refine (e6 he hf hc).trans_lt ?_
  rw [hc,Nat.cast_one,hd,at_two.2.2.1]
  have h : 2 < (4/3:ℝ)^3 := by norm_num
  have h1 := Real.log_lt_log (by norm_num) h
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith only [h1]
 ·have h2 : (an G S v).card = 2 := by omega
  have hh := de he (a9 G S v) (fun _ hi hn' => aZ hi hn') hn
  rw [show size G S v = deg G v from hf,Nat.sub_self,zero_add,h2] at hh
  have hz (i : V) (hi : i ∈ an G S v) :
    log (ay 2 2 (aw G S v i)) = -log 2 := by
   have hu := (aG.mp hi).1
   have h3 := hl i hi
   have h4 := size_pos hu
   have h5 := aA he hu
   rw [aO (a:=deg G i-1) hu (by omega),
    show size G S i = 1 by omega,Nat.cast_one,Open.tT]
   have h6 := rS (show (0:ℝ) ≤ 0 from le_rfl)
   simp only [W,add_zero,div_one] at h6
   linarith only [h6]
  rw [sum_congr rfl hz,sum_const,nsmul_eq_mul,h2] at hh
  refine hh.trans_lt ?_
  rw [hd,h2,at_two.2.2.1]
  push_cast
  linarith only [log_two_gt_d9]
lemma fP (he : af G) (hp : aI G p) (hv : v ∈ S)
  (hf : Full G S v) (hd : deg G v = 2) (hn : (an G S v).Nonempty)
  (hm : ∀ i ∈ ak G S v, Full G S i → deg G i ≤ deg G v)
  (hl : ∀ i ∈ an G S v, size G S i < deg G v) : 0 < bD G p S v := by
 have h1 := bP he hp hv hf (a9 G S v)
  (fun i hi ho => ⟨aZ hi ho,hm i hi (aZ hi ho)⟩)
 have h2 := qA he hf hd hn hl
 have h3 := sum_nonneg (s:=an G S v) (f:=coeff G S)
  (fun _ hi => d5 (aG.mp hi).1 (aG.mp hi).2)
 rw [show alpha (deg G v) = 0 by rw [hd,at_two.1],sum_sub_distrib,sum_const,nsmul_eq_mul] at h1
 linarith only [h1,h2,h3]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma ry (he : af G) (hp : aI G p) (hv : v ∈ S)
  (hf : Full G S v) (hc : Clean G S v) : -alpha (deg G v) ≤ bD G p S v := by
 have h1 := bP he hp hv hf (N:=∅) (empty_subset _) (fun i hi _ => hc i hi)
 have h2 := bY he hf (fun i hi => (hc i hi).1)
 rw [sum_empty] at h1
 linarith only [h1,h2]
lemma km (he : af G) (hp : aI G p) (hv : v ∈ S)
  (hf : Full G S v) (hn : (an G S v).Nonempty)
  (hm : ∀ i ∈ ak G S v, Full G S i → deg G i ≤ deg G v)
  (hl : ∀ i ∈ an G S v, size G S i < deg G v) : 0 < bD G p S v := by
 by_cases hd : 4 ≤ deg G v
 ·exact js he hp hv hf hd hn hm hl
 obtain ⟨i,hi⟩ := hn
 have h1 := aA he (bx.mp (aG.mp hi).1)
 obtain ⟨m,h⟩ := he v
 exact fP he hp hv hf (by omega) ⟨i,hi⟩ hm hl
lemma kx (he : af G) (hp : aI G p) (hu : u ∈ S) (hv : v ∈ S)
  (hne : v ≠ u) (hn : v ∉ ak G S u) (hfu : Full G S u) (hfv : Full G S v)
  (heq : deg G u = deg G v) (hcu : Clean G S u) (hcv : Clean G S v)
  (hi : (ak G S u ∩ ak G S v).Nonempty) :
  0 < bD G p S u + bD G p (S.erase u) v := by
 by_cases hd : 4 ≤ deg G v
 ·exact qF he hp hu hv hne hn hfu hfv hd heq hcu hcv hi
 have h0 : deg G v = 2 := by
  obtain ⟨i,h⟩ := hi
  have hh := aA he (bx.mp (mem_inter.mp h).2)
  obtain ⟨m,h'⟩ := he v
  omega
 have h1 := ry he hp hu hfu hcu
 rw [heq,h0,at_two.1,neg_zero] at h1
 refine add_pos_of_nonneg_of_pos h1 (fP he hp (mem_erase.mpr ⟨hne,hv⟩)
  ((cr hne hn).trans hfv) h0 (by rwa [dz hne hn hcv]) ?_ ?_)
 ·intro i h _
  rw [dG hne hn] at h
  exact (hcv i h).2
 ·intro i h
  have h2 := cK (aG.mp h).2
  have h3 := (aG.mp h).1
  rw [dG hne hn] at h3
  exact h2.trans_le (hcv i h3).2
end ab.aj
noncomputable section
open Finset
open scoped Classical
namespace ab
section
variable (m : ℕ)
abbrev il (m : ℕ) := Fin (m+m+1)
def hK : Finset (il m) := Ioc 0 ⟨m, by omega⟩
@[simp] lemma qI : (hK m).card = m := by simp [hK, Fin.card_Ioc]
lemma gv (x : il m) : x ∈ hK m ↔ 0 < x.val ∧ x.val ≤ m := by
 rw [hK, mem_Ioc]
 rfl
lemma ks (x : il m) (h : x ∈ hK m) : -x ∉ hK m := by
 have hx : x ≠ 0 := (mem_Ioc.mp h).1.ne'
 rw [gv] at h
 rw [gv, Fin.val_neg, if_neg hx]
 omega
lemma oU (x : il m) (hx : x ≠ 0) : x ∈ hK m ∨ -x ∈ hK m := by
 have ht : x.val ≠ 0 := fun h => hx (Fin.ext h)
 rw [gv, gv, Fin.val_neg, if_neg hx]
 omega
def ek (i : il m) : Finset (il m) := (hK m).image (fun x => x+i)
@[simp] lemma da (i j : il m) : j ∈ ek m i ↔ j-i ∈ hK m := by
 simp only [ek,mem_image]
 constructor
 ·rintro ⟨x,hx,rfl⟩
  simpa
 ·intro h
  exact ⟨_,h,sub_add_cancel _ _⟩
lemma i9 : aY (K (m+m+1)) (ek m) := by
 refine ⟨?_,?_⟩
 ·intro i j
  rw [K, SimpleGraph.top_adj, da, da, ← neg_sub j i]
  constructor
  ·exact fun h => oU m _ (sub_ne_zero.mpr h.symm)
  ·rintro h rfl
   simp [hK] at h
 ·intro i j
  rw [da,da,← neg_sub j i]
  exact ks m _
lemma nR (i : il m) : (ek m i).card = m := by
 exact (card_image_of_injective _ (add_left_injective i)).trans (qI m)
def rN : EO (K (m+m+1)) :=
 ⟨ek m, i9 m, fun i => by rw [nR, mJ]; omega⟩
lemma gN : 1 ≤ ai (m+m+1) := by
 rw [ai, cq]
 exact Fintype.card_pos_iff.mpr ⟨rN m⟩
end
lemma jc {d : ℕ} (h : Even d) : 0 < factor d := by
 obtain ⟨m,rfl⟩ := h
 apply Real.rpow_pos_of_pos
 exact_mod_cast (show 0 < ai (m+m+1) from gN m)
lemma jD {V : Type} [Fintype V] {G : SimpleGraph V} (h : af G) :
  0 < target G :=
 prod_pos fun i _ => jc (h i)
end ab
end
noncomputable section
open Finset
open scoped Classical
namespace ab
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s : V → Prop}
abbrev part (G : SimpleGraph V) (s : V → Prop) : SimpleGraph {x // s x} :=
 G.induce {x | s x}
def aE (G : SimpleGraph V) (s : V → Prop) : Prop :=
 ∀ ⦃i j⦄, G.Adj i j → s i → s j
namespace aE
variable (h : aE G s)
omit [Fintype V] in
lemma comp (h : aE G s) : aE G (fun i => ¬s i) :=
 fun _ _ he hn ht => hn (h he.symm ht)
variable [DecidablePred s]
def inc (h : aE G s) : Inclusion (part G s) G :=
 ⟨Subtype.val, Subtype.val_injective, fun _ _ => Iff.rfl, fun i j e => ⟨⟨j,h e i.property⟩,rfl⟩⟩
lemma e3 (h : aE G s) (i : {i // s i}) :
  deg (part G s) i = deg G i :=
 h.inc.bk i
lemma even (h : aE G s) (hg : af G) : af (part G s) := by
 intro i; rw [h.e3]; exact hg _
lemma mb (h : aE G s) :
  target G = target (part G s) * target (part G fun i => ¬s i) := by
 unfold target
 rw [← Fintype.prod_subtype_mul_prod_subtype s (fun v => factor (deg G v))]
 congr 1
 ·apply prod_congr rfl; intro v _; rw [h.e3]
 ·apply prod_congr rfl; intro v _
  exact congrArg factor (h.comp.e3 v).symm
variable (a : EO (part G s)) (b : EO (part G fun i => ¬s i))
def aX (a : EO (part G s)) (b : EO (part G fun i => ¬s i)) (i : V) : Finset V :=
 if hi : s i then (a.val ⟨i,hi⟩).image Subtype.val
 else (b.val ⟨i,hi⟩).image Subtype.val
lemma fh {i j : V} (hi : s i) (hj : s j) :
  j ∈ aX a b i ↔ (⟨j,hj⟩ : Subtype s) ∈ a.val ⟨i,hi⟩ := by
 rw [aX, dif_pos hi]
 rw [mem_image]
 constructor
 ·rintro ⟨x,hx,rfl⟩
  exact hx
 ·intro z; exact ⟨⟨j,hj⟩,z,rfl⟩
lemma eb {i j : V} (hi : ¬s i) (hj : ¬s j) :
  j ∈ aX a b i ↔ (⟨j,hj⟩ : {x // ¬ s x}) ∈ b.val ⟨i,hi⟩ := by
 rw [aX, dif_neg hi]
 rw [mem_image]
 constructor
 ·rintro ⟨x,hx,rfl⟩
  exact hx
 ·intro z; exact ⟨⟨j,hj⟩,z,rfl⟩
lemma gu {i j : V} (hi : s i) (hj : ¬ s j) :
  j ∉ aX a b i ∧ i ∉ aX a b j := by
 rw [aX,aX,dif_pos hi,dif_neg hj]
 constructor
 ·intro z; obtain ⟨w,_,rfl⟩ := mem_image.mp z; exact hj w.property
 ·intro z; obtain ⟨w,_,rfl⟩ := mem_image.mp z; exact w.property hi
def join (h : aE G s) (a : EO (part G s)) (b : EO (part G fun i => ¬s i)) :
  EO G := by
 refine ⟨aX a b,⟨?_,?_⟩,?_⟩
 ·intro i j
  by_cases hi : s i <;> by_cases hj : s j
  ·rw [fh a b hi hj, fh a b hj hi]
   exact a.property.1.cover ⟨i,hi⟩ ⟨j,hj⟩
  ·have hz := gu a b hi hj
   exact iff_of_false (fun e => hj (h e hi)) (fun e => e.elim hz.1 hz.2)
  ·have hz := gu a b hj hi
   exact iff_of_false (fun e => hi (h e.symm hj)) (fun e => e.elim hz.2 hz.1)
  ·rw [eb a b hi hj, eb a b hj hi]
   exact b.property.1.cover ⟨i,hi⟩ ⟨j,hj⟩
 ·intro i j
  by_cases hi : s i <;> by_cases hj : s j
  ·rw [fh a b hi hj, fh a b hj hi]
   exact a.property.1.disjoint _ _
  ·exact fun z => ((gu a b hi hj).1 z).elim
  ·exact fun z => ((gu a b hj hi).2 z).elim
  ·rw [eb a b hi hj, eb a b hj hi]
   exact b.property.1.disjoint _ _
 ·intro i
  by_cases hi : s i
  ·rw [aX, dif_pos hi, card_image_of_injective _ Subtype.val_injective, a.property.2,
    h.e3]
  ·rw [aX, dif_neg hi, card_image_of_injective _ Subtype.val_injective, b.property.2]
   exact h.comp.e3 ⟨i,hi⟩
def split (h : aE G s) :
  EO G ≃ EO (part G s) × EO (part G fun i => ¬s i) where
 toFun p := (h.inc.restrict p, h.comp.inc.restrict p)
 invFun x := h.join x.1 x.2
 left_inv p := by
  apply Subtype.ext
  funext i
  change aX _ _ i = p.val i
  by_cases hi : s i
  ·rw [aX,dif_pos hi]
   exact h.inc.fM ⟨i,hi⟩ _ (p.property.1.sub _)
  ·rw [aX,dif_neg hi]
   exact h.comp.inc.fM ⟨i,hi⟩ _ (p.property.1.sub _)
 right_inv x := by
  apply Prod.ext
  ·apply Subtype.ext
   funext i
   ext j
   exact (h.inc.mem_restrict _ i j).trans (fh _ _ i.property j.property)
  ·apply Subtype.ext
   funext i
   ext j
   exact (h.comp.inc.mem_restrict _ i j).trans (eb _ _ i.property j.property)
lemma kz (h : aE G s) :
  epsilon G = epsilon (part G s) * epsilon (part G fun i => ¬s i) := by
 simp only [cq, ← Fintype.card_prod]
 exact Fintype.card_congr h.split
end aE
end ab
end
noncomputable section
open Finset
open scoped Classical
namespace ab
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s : V → Prop}
omit [Fintype V] in
lemma dx : ar G ↔
  ∀ i j k, G.Adj i j → G.Adj j k → i ≠ k → G.Adj i k := by
 constructor
 ·exact fun h i j k e f => h _ _ (e.reachable.trans f.reachable)
 ·intro h i k path
  rw [SimpleGraph.reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact fun n => (n rfl).elim
  | @tail j k _ a ih =>
   intro hik
   by_cases he : i = j
   ·exact he.symm ▸ a
   ·exact h _ _ _ (ih he) a hik
omit [Fintype V] in
lemma jL (hc : G.Preconnected) : ar G ↔ G = ⊤ := by
 constructor
 ·intro h
  ext i j
  rw [SimpleGraph.top_adj]
  exact ⟨fun e => e.ne, h _ _ (hc i j)⟩
 ·rintro rfl i j _; exact (SimpleGraph.top_adj i j).mpr
namespace aE
omit [Fintype V] in
lemma mv (_h : aE G s) (cg : ar G) :
  ar (part G s) := by
 rw [dx] at cg ⊢
 intro i j k e f nk
 exact cg i.val j.val k.val e f (fun z => nk (Subtype.ext z))
omit [Fintype V] in
lemma kq (h : aE G s) :
  ar G ↔ ar (part G s) ∧ ar (part G fun i => ¬s i) := by
 refine ⟨fun c => ⟨h.mv c,h.comp.mv c⟩,?_⟩
 rintro ⟨a,b⟩
 rw [dx] at a b ⊢
 intro i j k e f ne
 by_cases hj : s j
 ·exact a ⟨i,h e.symm hj⟩ ⟨j,hj⟩ ⟨k,h f hj⟩ e f (fun z => ne (congrArg Subtype.val z))
 ·exact b ⟨i,h.comp e.symm hj⟩ ⟨j,hj⟩ ⟨k,h.comp f hj⟩ e f (fun z => ne (congrArg Subtype.val z))
lemma vm [DecidablePred s] (h : aE G s) (ev : af G)
  (x : gB (part G s)) (y : gB (part G fun i => ¬ s i)) : gB G := by
 have tx := jD (h.even ev)
 have ty := jD (h.comp.even ev)
 rw [gB, h.kz, Nat.cast_mul, h.mb, h.kq, ← x.2, ← y.2]
 refine ⟨mul_le_mul x.1 y.1 (by positivity) tx.le, ?_⟩
 constructor
 ·intro he
  constructor
  ·exact x.1.eq_or_lt.resolve_right (fun lt => (ne_of_lt
    ((mul_le_mul_of_nonneg_left y.1 (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right lt ty))) he)
  ·exact y.1.eq_or_lt.resolve_right (fun lt => (ne_of_lt
    ((mul_le_mul_of_nonneg_right x.1 (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left lt tx))) he)
 ·exact fun e => congrArg₂ (· * ·) e.1 e.2
end aE
lemma kr (P : ∀ (W : Type) [Fintype W], SimpleGraph W → Prop)
  (hered : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (p : W → Prop)
    [DecidablePred p], aE H p → P W H → P _ (part H p))
  (main : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    H.Preconnected → af H → P W H → gB H)
  (ev : af G) (hp : P V G) : gB G := by
 suffices hx : ∀ n : ℕ, ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
   Fintype.card W = n → af H → P W H → gB H from hx _ _ G rfl ev hp
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro W inst H he heven hin
  by_cases hc : H.Preconnected
  ·exact main W H hc heven hin
  unfold SimpleGraph.Preconnected at hc
  push Not at hc
  obtain ⟨i,j,hij⟩ := hc
  let p := H.Reachable i
  have hpart : aE H p := fun _ _ e hx => SimpleGraph.Reachable.trans hx e.reachable
  have hi : p i := .rfl
  have h₁ : Fintype.card {x // p x} < n := he ▸ Fintype.card_subtype_lt (p:=p) (x:=j) hij
  have h₂ : Fintype.card {x // ¬p x} < n := he ▸
   Fintype.card_subtype_lt (p:=fun x => ¬p x) (x:=i) (not_not.mpr hi)
  exact hpart.vm heven
   (ih _ h₁ _ _ rfl (hpart.even heven) (hered W H p hpart hin))
   (ih _ h₂ _ _ rfl (hpart.comp.even heven) (hered W H _ hpart.comp hin))
lemma gR (ev : af G) (c : ar G) : gB G := by
 refine kr (fun _ _ H => ar H)
  (fun _ _ _ _ _ h hx => h.mv hx) ?_ ev c
 intro W inst H hc _ hh
 rw [(jL hc).mp hh]
 exact jG W
lemma fO (ev : af G) (c : ar G) :
  (epsilon G : ℝ) = target G :=
 (gR ev c).2.mpr c
end ab
end
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma full_univ (G : SimpleGraph V) (v : V) : Full G univ v := by
 rw [Full,size,k6]; rfl
lemma pL (hf : Full G S v) : ak G S v = cS G v :=
 eq_of_subset_of_card_le (en G S v) (le_of_eq hf.symm)
lemma dJ (hf : Full G S v) (h : G.Adj v i) : i ∈ ak G S v := by
 rw [pL hf]
 exact aV.mpr h
def aU (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) : Prop :=
 ∃ T : Finset V, T.card < S.card ∧ aP G p T ≤ aP G p S ∧
  (S = univ → aP G p T < aP G p S)
lemma iz (hv : v ∈ S) (h : 0 < bD G p S v) : aU G p S :=
 ⟨S.erase v, card_erase_lt_of_mem hv, (sub_pos.mp h).le, fun _ => sub_pos.mp h⟩
lemma dc (hu : u ∈ S) (h : 0 < bD G p S u + bD G p (S.erase u) v) :
  aU G p S := by
 have hh : aP G p ((S.erase u).erase v) < aP G p S := by
  unfold bD at h
  linarith
 exact ⟨_,lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_erase_lt_of_mem hu),
  hh.le, fun _ => hh⟩
lemma l8 (he : af G) (hp : aI G p) (hv : v ∈ S)
  (ho : ¬Full G S v) (hd : ∀ i ∈ S, size G S i ≤ size G S v) : aU G p S := by
 have h := (kK he hp hv ho (fun i hi => hd i (au.mp hi).2.1)).1
 refine ⟨S.erase v,card_erase_lt_of_mem hv,sub_nonneg.mp h,?_⟩
 exact fun heq => (ho (heq.symm ▸ full_univ G v)).elim
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
omit [Fintype V] in
lemma propagate {s : V → Prop} (hc : G.Preconnected) (h : aE G s)
  (hv : s v) (i : V) : s i := by
 have hr := hc v i
 rw [SimpleGraph.reachable_iff_reflTransGen] at hr
 induction hr with
 | refl => exact hv
 | tail _ a ih => exact h a ih
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def cZ (G : SimpleGraph V) (S : Finset V) (d : ℕ) (i : V) :=
 i ∈ S ∧ size G S i = d
structure lg (G : SimpleGraph V) (S : Finset V) (d : ℕ) : Prop where
 nf : ∃ i, cZ G S d i
 bound : ∀ i ∈ S, size G S i ≤ d
 full : ∀ i, cZ G S d i → Full G S i
 clean : ∀ i, cZ G S d i → Clean G S i
 close : ∀ i j, cZ G S d i → cZ G S d j → i ≠ j →
  (ak G S i ∩ ak G S j).Nonempty → G.Adj i j
variable {d : ℕ}
lemma eh (hf : Full G S v) (hv : cZ G S d v) : deg G v = d :=
 Eq.trans (Eq.symm hf) hv.2
lemma sU (he : af G) (hp : aI G p) (hs : S.Nonempty)
  (hn : ¬aU G p S) : ∃ d, lg G S d := by
 obtain ⟨w,hw,hm⟩ := exists_max_image S (size G S) hs
 let d := size G S w
 have hf (i : V) (hi : cZ G S d i) : Full G S i := by
  by_contra ho
  exact hn (l8 he hp hi.1 ho (fun j hj => (hm j hj).trans_eq hi.2.symm))
 have hb (i : V) (hi : cZ G S d i) (j : V) (hj : j ∈ ak G S i) :
   size G S j ≤ deg G i :=
  (hm j (au.mp hj).2.1).trans_eq (eh (hf i hi) hi).symm
 have hc (i : V) (hi : cZ G S d i) : Clean G S i := by
  have h1 (j) (hj : j ∈ ak G S i) (h : Full G S j) : deg G j ≤ deg G i :=
   le_trans (le_of_eq (Eq.symm h)) (hb i hi j hj)
  intro j hj
  suffices h : Full G S j from ⟨h,h1 j hj h⟩
  by_contra ho
  apply hn
  refine iz hi.1 (km he hp hi.1 (hf _ hi)
   ⟨j,aG.mpr ⟨hj,ho⟩⟩ h1 ?_)
  intro k hk
  obtain ⟨hk',hn'⟩ := aG.mp hk
  exact lt_of_le_of_ne (hb i hi k hk') (fun eq => hn' (hf k
   ⟨(au.mp hk').2.1,eq.trans (eh (hf i hi) hi)⟩))
 refine ⟨d,⟨w,hw,rfl⟩,hm,hf,hc,?_⟩
 intro i j hi hj e h
 by_contra ha
 exact hn (dc hi.1 (kx he hp hi.1 hj.1 e.symm
  (fun x => ha (au.mp x).2.2) (hf _ hi) (hf _ hj)
  ((eh (hf _ hi) hi).trans (eh (hf _ hj) hj).symm) (hc _ hi) (hc _ hj) h))
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def row (G : SimpleGraph V) (S B : Finset V) (i : V) := ak G S i \ B
@[simp] lemma bE {B : Finset V} :
  i ∈ row G S B v ↔ i ∈ ak G S v ∧ i ∉ B := mem_sdiff
structure Block (G : SimpleGraph V) (S B : Finset V) (d : ℕ) : Prop where
 members : B.Nonempty
 kj : ∀ i ∈ B, cZ G S d i
 full : ∀ i ∈ B, Full G S i
 lU : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → G.Adj i j
 fJ : ∀ i ∈ B, ∀ j ∈ row G S B i, Full G S j ∧ deg G j < d
variable {B : Finset V} {d : ℕ}
lemma lg.block (h : lg G S d) : ∃ B, Block G S B d := by
 obtain ⟨a,ha⟩ := h.nf
 let B := S.filter (fun i => size G S i = d ∧ (i = a ∨ G.Adj a i))
 have hb (i) : i ∈ B ↔ cZ G S d i ∧ (i = a ∨ G.Adj a i) := by
  simp only [B,mem_filter,cZ,and_assoc]
 have hs (i) (hi : i ∈ B) := ((hb i).mp hi).1
 have hf (i) (hi : i ∈ B) := h.full _ (hs i hi)
 refine ⟨B,⟨a,(hb a).mpr ⟨ha,Or.inl rfl⟩⟩,hs,hf,?_,?_⟩
 ·intro i hi j hj ne
  rcases ((hb i).mp hi).2 with rfl|ei
  ·exact ((hb j).mp hj).2.resolve_left ne.symm
  rcases ((hb j).mp hj).2 with rfl|ej
  ·exact ei.symm
  exact h.close i j (hs _ hi) (hs _ hj) ne
   ⟨a,mem_inter.mpr ⟨dJ (hf _ hi) ei.symm,dJ (hf _ hj) ej.symm⟩⟩
 ·intro i hi j hj
  obtain ⟨hn,ho⟩ := bE.mp hj
  obtain ⟨ff,ll⟩ := h.clean _ (hs _ hi) j hn
  refine ⟨ff,lt_of_le_of_ne (ll.trans_eq (eh (hf _ hi) (hs _ hi))) ?_⟩
  intro heq
  have hp : cZ G S d j := ⟨(au.mp hn).2.1,Eq.trans ff heq⟩
  apply ho
  rw [hb]
  refine ⟨hp,or_iff_not_imp_left.mpr ?_⟩
  intro hja
  rcases ((hb i).mp hi).2 with rfl|ei
  ·exact (au.mp hn).2.2
  exact h.close a j ha hp (Ne.symm hja)
   ⟨i,mem_inter.mpr ⟨dJ (h.full a ha) ei,bx.mp hn⟩⟩
namespace Block
lemma bk (h : Block G S B d) (hv : v ∈ B) : deg G v = d :=
 eh (h.full _ hv) (h.kj _ hv)
lemma sub (h : Block G S B d) : B ⊆ S := fun _ hi => (h.kj _ hi).1
lemma inside (h : Block G S B d) (hv : v ∈ B) :
  ak G S v ∩ B = B.erase v := by
 ext i
 rw [mem_inter,mem_erase]
 exact ⟨fun ⟨hi,hb⟩ => ⟨(au.mp hi).2.2.ne',hb⟩,
  fun ⟨hn,hb⟩ => ⟨dJ (h.full _ hv) (h.lU _ hv _ hb hn.symm),hb⟩⟩
lemma cL (h : Block G S B d) (hv : v ∈ B) :
  (row G S B v).card + B.card = d+1 := by
 have h1 := card_sdiff_add_card_inter (ak G S v) B
 rw [h.inside hv,card_erase_of_mem hv,show (ak G S v).card = d from (h.kj _ hv).2] at h1
 have h2 := card_pos.mpr h.members
 rw [row]
 omega
lemma d6 (h : Block G S B d) (hu : u ∈ B) (hv : v ∈ B) :
  (row G S B u).card = (row G S B v).card := by
 have h1 := h.cL hu
 have h2 := h.cL hv
 omega
end Block
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ}
namespace Block
lemma clean (h : Block G S B d) (hv : v ∈ B) : Clean G S v := by
 intro i hi
 rw [h.bk hv]
 by_cases hb : i ∈ B
 ·exact ⟨h.full _ hb,(h.bk hb).le⟩
 have hm := h.fJ _ hv i (bE.mpr ⟨hi,hb⟩)
 exact ⟨hm.1,hm.2.le⟩
lemma oE (h : Block G S B d) (hc : G.Preconnected) (hn : ¬ar G)
  (hv : v ∈ B) : (row G S B v).Nonempty := by
 by_contra h0
 have h1 : aE G (fun i => i ∈ B) := by
  intro i j e hi
  by_contra hj
  exact h0 (card_pos.mp ((card_pos.mpr (show (row G S B i).Nonempty from
   ⟨j,bE.mpr ⟨dJ (h.full _ hi) e,hj⟩⟩)).trans_eq (h.d6 hi hv)))
 have ha (i : V) := propagate (v:=v) hc h1 hv i
 exact hn (fun i j _ => h.lU i (ha i) j (ha j))
lemma even (h : Block G S B d) (he : af G) : Even d := by
 obtain ⟨v,hv⟩ := h.members
 rw [← h.bk hv]
 exact he v
lemma dZ (h : Block G S B d) (he : af G) (hv : v ∈ B)
  (hi : i ∈ row G S B v) :
  2 ≤ deg G i ∧ deg G i ≤ d-2 ∧ 4 ≤ d := by
 have h1 := aA he (bE.mp hi).1
 have h2 := (h.fJ _ hv i hi).2
 obtain ⟨m,hm⟩ := h.even he
 obtain ⟨n,hn⟩ := he i
 omega
lemma eX (h : Block G S B d) (he : af G) (hp : aI G p)
  (hv : v ∈ B) :
  -alpha d + (row G S B v).card * f2 d ≤ bD G p S v := by
 have h1 := bP he hp (h.sub hv) (h.full _ hv) (N:=row G S B v)
  sdiff_subset (fun i hi _ => h.clean hv i hi)
 have h2 := bY he (h.full _ hv) (fun i hi => (h.clean hv i hi).1)
 rw [h.bk hv] at h1 h2
 have h3 : (row G S B v).card * f2 d ≤ ∑ i ∈ row G S B v, (coeff G S i - beta d) := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hb,hd⟩ := h.dZ he hv hi
  rw [b7 (h.fJ _ hv i hi).1,f2]
  exact sub_le_sub (dI ha hb (he _) (bj hd (h.even he)).2) le_rfl
 linarith only [h1,h2,h3]
end Block
end ab.aj
namespace ab.Angle
open Real Finset
open scoped Classical
open ag
def ck (d : ℕ) := Open.fR (↑(d-1:ℕ)) (d-1)
def bC (x : ℝ) (j : ℕ) := log (ay (j+1) j x)
lemma l1 (x : ℝ) (j : ℕ) : ay (j+1) j x = eW sin (rad x) j := by
 unfold ay kernel eW rad
 simp only [Nat.add_sub_cancel_left,pow_one]
lemma mG {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
  2*bC x (j+1) ≤ bC x j + bC x (j+2) := by
 have hh : ed sin (rad x) :=
  ⟨continuous_sin,bl _,fun _ ht => (sin_pos_of_mem_Ioo ht).le,
   fun _ _ => sqrt_nonneg _,fun k => by rw [← l1]; exact bc (by omega) hx⟩
 simp only [bC,l1]
 exact hF hh j
lemma hO (x : ℝ) : bC x 0 = log (H 1) := by
 simp [bC,l1,eW,H]
lemma pj {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (j : ℕ) :
  bC x j ≤ log (H (j+1)) + Open.G x := by
 by_cases hj : j = 0
 ·rw [hj,hO]
  exact le_add_of_nonneg_right (Open.nn hx hu)
 have hp : (j:ℝ) ≠ 0 := by exact_mod_cast hj
 have h := (eg (by omega : 1 ≤ j) (by omega : j < j+1) hx hu).1
 rw [Nat.cast_succ,add_sub_cancel_right,mul_div_cancel_left₀ _ hp,
  log_div (bc (by omega) hx).ne' (cA _).ne'] at h
 rw [bC]
 linarith only [h]
structure ez (d : ℕ) (x b : ℝ) : Prop where
 lower : 0 ≤ x
 upper : x < 1
 first : Open.G x ≤ ck d + ((d:ℝ)-1)*b
 second : Open.G x ≤ ck d + ((d:ℝ)-1)*ao d
lemma mT {D s B : ℕ} (hD : 1 ≤ D) (hs : 1 ≤ s) (hd : s ≤ D) (hb : s ≤ B) :
  ez (D+1) (Open.Z B s) (Open.step B s) := by
 obtain ⟨⟨hx,hu⟩,_⟩ := kQ hs hd hb
 have hp : 0 < (D:ℝ) := by exact_mod_cast hD
 have hz := (ee (by omega : 2 ≤ D+1)).2.trans_lt (by norm_num : (1:ℝ)/2 < 1)
 have hh := Open.vertex hs hd le_rfl hb
 rw [mul_div_cancel_left₀ _ hp.ne'] at hh
 have h1 := Open.dD (D:=D) hD
 rw [mul_div_cancel_left₀ _ hp.ne', n7 hD] at h1
 have he : Open.Z D D = z (D+1) := by
  rw [← gF hD,Open.arg,mul_div_cancel_left₀ _ hp.ne']
 rw [he] at h1
 have h2 := Open.inc hu hz
 field_simp at hh h1
 refine ⟨hx,hu.trans_lt hz,?_,?_⟩ <;>
  simp only [ck,Nat.add_sub_cancel,Nat.cast_succ,add_sub_cancel_right]
 ·linarith only [hh]
 ·linarith only [h1,h2]
end ab.Angle
namespace ab.Angle
open Real Finset
open scoped Classical
open ag
def entry (d j : ℕ) (x b : ℝ) :=
 ck d + j*b + ((d:ℝ)-1-j)*beta (d-2) + log (H d) - bC x j
lemma fb {d j t : ℕ} {x b : ℝ}
  (h : ez d x b) (hd : 2 ≤ d) (he : j+t+1 = d) :
  t*(beta (d-2) - ao d) - (log (H (d-t))-log (H d)) ≤ entry d j x b := by
 have hi : (j:ℝ)+t+1 = d := by exact_mod_cast he
 have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
 have hm : Open.G x ≤ ck d + j*b + t*ao d := by
  have h1 := mul_le_mul_of_nonneg_left h.first (Nat.cast_nonneg (α:=ℝ) j)
  have h2 := mul_le_mul_of_nonneg_left h.second (Nat.cast_nonneg (α:=ℝ) t)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d-1 by linarith)
  linear_combination h1 + h2 + (ck d - Open.G x)*hi
 rw [show d-t = j+1 by omega,entry,show (d:ℝ)-1-j = t by linarith]
 linarith only [pj h.lower h.upper j,hm]
lemma nI {d : ℕ} (hd : 4 ≤ d) :
  log (H (d-2)) - log (H d) = log ((d:ℝ)/(d-1:ℝ)) := by
 have hp : 4 ≤ (d:ℝ) := by exact_mod_cast hd
 have h1 := fj (d-2)
 rw [Nat.sub_add_cancel (by omega : 2 ≤ d), Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat,
  show (d:ℝ)-2+1 = d-1 by ring,sub_add_cancel] at h1
 rw [h1,log_mul (by exact (div_pos (by linarith) (by linarith)).ne') (cA _).ne',
  log_div (by linarith : (d:ℝ)-1 ≠ 0) (by linarith),log_div (by linarith) (by linarith)]
 ring
lemma nh {d : ℕ} (hd : 4 ≤ d) :
  log (H (d-1)) - log (H d) ≤ log ((d:ℝ)/(d-1:ℝ))/2 := by
 have hc := mY (d-2)
 rw [show d-2+1=d-1 by omega,Nat.sub_add_cancel (by omega : 2 ≤ d)] at hc
 linarith only [hc,nI hd]
lemma r6 {d j : ℕ} {x b : ℝ}
  (h : ez d x b) (hd : 4 ≤ d) (he : Even d) (hj : j+1+1 = d) :
  (alpha d - f2 d)/2 < entry d j x b := by
 have hb := fb h (by omega) hj
 rw [Nat.cast_one] at hb
 linarith only [hb,nh hd,aM.ie hd (cu hd he)]
lemma r9 {d j : ℕ} {x b : ℝ}
  (h : ez d x b) (hd : 4 ≤ d) (he : Even d) (hj : j+2+1 = d) :
  alpha d - f2 d < entry d j x b := by
 have hb := fb h (by omega) hj
 rw [Nat.cast_ofNat] at hb
 linarith only [hb,nI hd,aM.ie hd (cu hd he)]
end ab.Angle
namespace ab.Angle
open Real Finset
open scoped Classical
open ag
lemma pb {d : ℕ} (hd : 4 ≤ d) (he : Even d) (x b : ℝ) :
  0 < entry d 0 x b := by
 have h := nY hd he (by omega : 1 ≤ d-1) (by omega)
 rw [show d-(d-1)=1 by omega,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at h
 have hn : 0 ≤ ck d := Open.f4 le_rfl
 rw [entry,hO,Nat.cast_zero]
 linarith only [h,hn]
lemma qe {d j t : ℕ} {x b : ℝ}
  (h : ez d x b) (hd : 4 ≤ d) (he : Even d) (hj : j+t+1 = d) (ht : 2 ≤ t) :
  alpha d - t*f2 d < entry d j x b := by
 let u := fun k : ℕ => alpha d - ((d:ℝ)-1-k)*f2 d - entry d k x b
 have hc (k : ℕ) : 2*u (k+1) ≤ u k + u (k+2) := by
  unfold u entry
  push_cast
  linarith only [mG h.lower k]
 have h0 : u 0 < 0 := by
  dsimp only [u]
  rw [Nat.cast_zero]
  linarith only [aM.tV hd (cu hd he),pb hd he x b]
 have h1 : u (d-3) < 0 := by
  dsimp only [u]
  rw [Nat.cast_sub (by omega : 3 ≤ d),Nat.cast_ofNat]
  linarith only [r9 h hd he (show d-3+2+1=d by omega),((cu hd he).nonneg hd).2]
 have h2 := between hc h0 h1 (Nat.zero_le j) (by omega)
 have h3 : (j:ℝ)+t+1 = d := by exact_mod_cast hj
 unfold u at h2
 rw [show (d:ℝ)-1-j=t by linarith only [h3]] at h2
 exact sub_neg.mp h2
end ab.Angle
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def cE (G : SimpleGraph V) (S : Finset V) (v : V) := ak G S v \ an G S v
@[simp] lemma eK : i ∈ cE G S v ↔ i ∈ ak G S v ∧ Full G S i := by
 by_cases h : i ∈ ak G S v <;> simp [cE,h]
lemma jm (G : SimpleGraph V) (S : Finset V) (v : V) :
  (an G S v).card + (cE G S v).card = size G S v := by
 rw [cE,add_comm]
 exact card_sdiff_add_card_eq_card (a9 _ _ _)
lemma ik (G : SimpleGraph V) (S : Finset V) (v : V) :
  ∑ i ∈ ak G S v, coeff G S i =
   (∑ i ∈ cE G S v, coeff G S i) + ∑ i ∈ an G S v, coeff G S i :=
 (sum_sdiff (a9 G S v)).symm
structure fW (G : SimpleGraph V) (S : Finset V) (v : V) (d t : ℕ) : Prop where
 mem : v ∈ S
 jl : deg G v = d
 mR : size G S v + 1 = d
 count : (cE G S v).card = t
 high : ∀ i ∈ cE G S v, deg G i ≤ d-2
 low : ∀ i ∈ an G S v, size G S i < d
variable {d t : ℕ}
lemma ou (he : af G) (hd : 4 ≤ d) (he' : Even d)
  (hh : ∀ i ∈ cE G S v, deg G i ≤ d-2) :
  (cE G S v).card * beta (d-2) ≤ ∑ i ∈ cE G S v, coeff G S i := by
 rw [← nsmul_eq_mul,← sum_const]
 apply sum_le_sum
 intro i hi
 obtain ⟨hm,hf⟩ := eK.mp hi
 rw [b7 hf]
 exact dI (aA he hm) (hh i hi) (he _) (bj hd he').2
namespace fW
variable (h : fW G S v d t)
include h
lemma eqn : (an G S v).card + t + 1 = d := by
 rw [← h.count,jm,h.mR]
lemma even (he : af G) : Even d := by rw [← h.jl]; exact he v
lemma uf (hd : 4 ≤ d) (hi : i ∈ an G S v) :
  ez d (aw G S v i) (coeff G S i) := by
 obtain ⟨hh,hf⟩ := aG.mp hi
 have h1 := cK hf
 have h2 := size_pos hh
 have h3 := h.low i hi
 rw [aO (a:=deg G i-1) hh (by omega),b8 hf]
 have h4 := mT (D:=d-1) (B:=deg G i-1) (by omega) h2 (by omega) (by omega)
 rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h4
lemma bound (he : af G) (hp : aI G p) (hd : 4 ≤ d) :
  ck d + t*beta (d-2) + (∑ i ∈ an G S v, coeff G S i) - bd G S v ≤
   bD G p S v := by
 have h0 := fC hp h.mem
 have hl := h.mR
 rw [h.jl,term,if_neg (by omega : size G S v ≠ d), ik] at h0
 have h1 := ou he hd (h.even he) h.high
 rw [h.count] at h1
 rw [ck,show d-1 = size G S v by omega]
 rw [show d-1 = size G S v by omega] at h0
 linarith only [h0,h1]
end fW
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
namespace fW
variable {d t : ℕ} (h : fW G S v d t)
include h
lemma q5 (he : af G) (hn : (an G S v).Nonempty) :
  bd G S v + log (H d) ≤
   (∑ i ∈ an G S v, bC (aw G S v i) (an G S v).card) /
     (an G S v).card := by
 have hh := de he (a9 G S v) (fun _ hi ho => aZ hi ho) hn
 have h1 := h.mR
 rwa [h.jl,show d-size G S v = 1 by omega,Nat.add_comm] at hh
lemma nV (he : af G) (hn : an G S v = ∅) :
  bd G S v + log (H d) ≤ log (H 1) := by
 have hh := eI he (dB he (a9 G S v) (fun _ hi ho => aZ hi ho))
 have h1 := h.mR
 rw [h.jl,show d-size G S v = 1 by omega,hn] at hh
 simpa only [prod_empty,mul_one,H] using hh
lemma g2 (he : af G) (hp : aI G p) (hd : 4 ≤ d) :
  ∃ x b, ez d x b ∧ entry d (an G S v).card x b ≤ bD G p S v := by
 have h1 := h.bound he hp hd
 have h2 : ((an G S v).card:ℝ)+t+1 = d := by exact_mod_cast h.eqn
 have h3 : (d:ℝ)-1-(an G S v).card = t := by linarith only [h2]
 by_cases hn : (an G S v).Nonempty
 ·by_contra! hm
  have h4 := (le_div_iff₀ (show (0:ℝ)<(an G S v).card by
   exact_mod_cast card_pos.mpr hn)).mp (h.q5 he hn)
  have hh := sum_lt_sum_of_nonempty hn (fun i hi =>
   hm (aw G S v i) (coeff G S i) (h.uf hd hi))
  simp only [entry,h3,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
   ← Finset.mul_sum] at hh
  have hh' := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) (an G S v).card)
  linarith only [hh,h4,hh']
 ·have hz := not_nonempty_iff_eq_empty.mp hn
  have hh := h.nV he hz
  have h4 := mT (D:=d-1) (B:=1) (by omega) (le_refl 1) (by omega) le_rfl
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h4
  refine ⟨_,_,h4,?_⟩
  rw [entry,h3,hz,card_empty,Nat.cast_zero,hO]
  rw [hz,sum_empty] at h1
  linarith only [hh,h1]
lemma raw (he : af G) (hp : aI G p) (hd : 4 ≤ d) :
  t*(beta (d-2)-ao d)-(log (H (d-t))-log (H d)) ≤ bD G p S v := by
 obtain ⟨_,_,h1,h2⟩ := h.g2 he hp hd
 exact (fb h1 (by omega) h.eqn).trans h2
lemma one (he : af G) (hp : aI G p) (hd : 4 ≤ d) (ht : t = 1) :
  (alpha d-f2 d)/2 < bD G p S v := by
 obtain ⟨_,_,h1,h2⟩ := h.g2 he hp hd
 exact (r6 h1 hd (h.even he) (by have := h.eqn; omega)).trans_le h2
lemma many (he : af G) (hp : aI G p) (hd : 4 ≤ d) (ht : 2 ≤ t) :
  alpha d - t*f2 d < bD G p S v := by
 obtain ⟨_,_,h1,h2⟩ := h.g2 he hp hd
 exact (qe h1 hd (h.even he) h.eqn ht).trans_le h2
end fW
end ab.aj
namespace ab.ag
open Real Finset
open scoped Classical
open _root_.ab.Bound
lemma ro : alpha 4 < 2*f2 4 := by
 have ha : separated (aa 4) (Bound.times (2:ℚ) (delta 4)) := by decide +kernel
 have h1 : 2 ≤ 4 ∧ Even 4 := by decide
 have h2 : 2 ≤ 4-2 ∧ Even (4-2) := by decide
 have hh := Bound.lt ha
 simp only [times,delta,minus,cX h1,c4 h1,c4 h2] at hh
 push_cast at hh
 exact hh
lemma sM : alpha 4-f2 4 < beta (4-2) - ao 4 - log ((4:ℝ)/(4-1))/2 := by
 have ha : separated (Bound.minus (aa 4) (delta 4))
   (Bound.minus (Bound.minus (bb (4-2)) (rr 4)) (Bound.times (1/2:ℚ) (dv (4/(4-1))))) := by decide +kernel
 have h1 : 2 ≤ 4 ∧ Even 4 := by decide
 have h2 : 2 ≤ 4-2 ∧ Even (4-2) := by decide
 have hh := Bound.lt ha
 simp only [times,delta,minus,dv,cX h1,c4 h1,c4 h2,n5 h1.1] at hh
 push_cast at hh
 rw [f2]
 linarith only [hh]
end ab.ag
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ} {w : V}
namespace Block
variable (h : Block G S B d)
include h
lemma bO (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
  v ∈ ak G S u := dJ (h.full _ hu) (h.lU _ hu _ hv hne)
lemma gz (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
  cE G (S.erase u) v = row G S B v \ row G S B u := by
 have hh := h.bO hu hv hne
 ext i
 rw [eK,bn hh,mem_erase,mem_sdiff,bE,bE]
 constructor
 ·rintro ⟨⟨hne',hi⟩,hf⟩
  have hu' : i ∉ ak G S u := fun hi' => (dE (h.clean hv i hi).1 hi').1 hf
  exact ⟨⟨hi,fun hb => hu' (h.bO hu hb hne'.symm)⟩,fun hi' => hu' hi'.1⟩
 ·rintro ⟨⟨hi,hb⟩,h'⟩
  have hu' : i ∉ ak G S u := fun hi' => h' ⟨hi',hb⟩
  have hne' : i ≠ u := by rintro rfl; exact hb hu
  exact ⟨⟨hne',hi⟩,Eq.trans (cr hne' hu') (h.clean hv i hi).1⟩
lemma second (he : af G) (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
  fW G (S.erase u) v d (row G S B v \ row G S B u).card := by
 have hh := h.bO hu hv hne
 have h1 := size_pos hh
 have h2 := (h.kj _ hv).2
 refine ⟨mem_erase.mpr ⟨hne.symm,h.sub hv⟩,h.bk hv,?_,?_,?_,?_⟩
 ·rw [size_drop hh]
  omega
 ·rw [h.gz hu hv hne]
 ·intro i hi
  rw [h.gz hu hv hne] at hi
  exact (h.dZ he hv (mem_sdiff.mp hi).1).2.1
 ·intro i hi
  obtain ⟨hm,hf⟩ := aG.mp hi
  rw [bn hh] at hm
  exact (cK hf).trans_le ((h.clean hv i (mem_erase.mp hm).2).2.trans_eq (h.bk hv))
lemma qL (he : af G) (hp : aI G p) (hu : u ∈ B) (hv : v ∈ B)
  (hd : 4 ≤ d) (ht : 2 ≤ (row G S B v \ row G S B u).card) : aU G p S := by
 have hne : u ≠ v := by rintro rfl; simp at ht
 have h1 := h.eX he hp hu
 rw [h.d6 hu hv] at h1
 have h2 := (h.second he hu hv hne).many he hp hd ht
 have hm := mul_le_mul_of_nonneg_right (show ((row G S B v \ row G S B u).card:ℝ)
   ≤ (row G S B v).card by exact_mod_cast card_le_card sdiff_subset)
  ((cu hd (h.even he)).nonneg hd).2.le
 apply dc (v:=v) (h.sub hu)
 linarith only [h1,h2,hm]
end Block
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ} {w : V}
namespace Block
variable (h : Block G S B d)
include h
lemma ms (he : af G) (hp : aI G p) (hn : ¬aU G p S)
  (hv : v ∈ B) : (row G S B v).card * f2 d ≤ alpha d := by
 by_contra! hh
 have hg := h.eX he hp hv
 exact hn (iz (h.sub hv) (by linarith only [hh,hg] : 0 < bD G p S v))
lemma homogeneous (he : af G) (hv : v ∈ B)
  (hne : (row G S B v).Nonempty)
  (ha : ∀ u ∈ B, row G S B u = row G S B v) :
  B.card ≤ d-2 ∧ 3 ≤ (row G S B v).card := by
 obtain ⟨i,hi⟩ := hne
 have hh : B ⊆ cS G i := by
  intro j hj
  have hj' : i ∈ row G S B j := by rwa [ha _ hj]
  exact aV.mpr (au.mp (bE.mp hj').1).2.2.symm
 have h1 : B.card ≤ d-2 := (card_le_card hh).trans (h.dZ he hv hi).2.1
 have h2 := h.cL hv
 have h3 := (h.dZ he hv hi).2.2
 exact ⟨h1,by omega⟩
lemma f0 (he : af G) (hp : aI G p) (hd : 4 ≤ d)
  (hn : ¬aU G p S) (hu : u ∈ B) (hv : v ∈ B)
  (hne : row G S B u ≠ row G S B v) :
  (row G S B v \ row G S B u).card = 1 := by
 have h1 : ¬2 ≤ (row G S B v \ row G S B u).card :=
  fun ht => hn (h.qL he hp hu hv hd ht)
 have h2 : (row G S B v \ row G S B u).card ≠ 0 := by
  intro hh
  exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hh))
   (h.d6 hu hv).le).symm
 omega
lemma oc (he : af G) (hp : aI G p) (hc : G.Preconnected)
  (hnc : ¬ar G) (hd : d = 4) : aU G p S := by
 subst d
 by_contra hn
 obtain ⟨v,hv⟩ := h.members
 have hg := h.ms he hp hn hv
 have h4 := (cu (le_refl 4) (h.even he)).nonneg (le_refl 4)
 have hl : ((row G S B v).card:ℝ) < 2 :=
  lt_of_mul_lt_mul_right (hg.trans_lt ro) h4.2.le
 have hm := h.oE hc hnc hv
 have hr : (row G S B v).card = 1 := by
  have hp' := card_pos.mpr hm
  have : (row G S B v).card < 2 := by exact_mod_cast hl
  omega
 have ha : ¬∀ u ∈ B, row G S B u = row G S B v := by
  intro heq
  have := (h.homogeneous he hv hm heq).2
  omega
 push Not at ha
 obtain ⟨u,hu,hne⟩ := ha
 have hne' : u ≠ v := fun eq => hne (by rw [eq])
 have h1 := h.eX he hp hu
 rw [h.d6 hu hv,hr,Nat.cast_one] at h1
 have h2 := (h.second he hu hv hne').raw he hp le_rfl
 rw [h.f0 he hp le_rfl hn hu hv hne,Nat.cast_one] at h2
 apply hn
 apply dc (v:=v) (h.sub hu)
 have hw := sM
 have hc' := nh (le_refl 4)
 norm_num only [Nat.cast_ofNat] at hc'
 linarith only [hw,hc',h1,h2]
end Block
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def aL (d : ℕ) := cI d - log (H d)
def dS (d : ℕ) := kt d ≤ cI d
lemma oK {d : ℕ} (hd : d ≤ 12) : dS d := by
 simp [dS,kt,hd]
lemma mU {d : ℕ} (he : Even d) (h : dS d) : ah d ≤ aL d := by
 rw [ah,aq.eU he,aL]
 exact sub_le_sub h le_rfl
lemma ra (d : ℕ) :
  log (scale d) = (↑(d/2:ℕ):ℝ)*log 2 + log (H d) := by
 rw [scale,log_mul (by positivity) (cA d).ne',Real.log_pow]
lemma o3 {d : ℕ} (he : Even d) : log (factor d) = aL d + log (scale d) := by
 have ht : 0 < (ai (d+1):ℝ) := by
  obtain ⟨m,rfl⟩ := he
  exact_mod_cast (show 0 < ai (m+m+1) from gN m)
 rw [factor,log_rpow ht,aL,cI,ra,log_div ht.ne' (by positivity),log_pow,
  Nat.cast_mul,Nat.cast_succ]
 field_simp
 ring
lemma e9 (G : SimpleGraph V) (p : ℕ → ℝ) :
  dK G p univ = ∑ i, p (deg G i) := by
 apply sum_congr rfl
 intro i _
 rw [term,if_pos (show size G univ i = deg G i from full_univ _ _)]
lemma kl (he : af G) :
  aP G aL univ = log (target G) - log (epsilon G) := by
 rw [aP,e9,mZ he,target,log_prod (fun i _ => (jc (he i)).ne')]
 rw [sum_congr rfl (fun i _ => o3 (he i)),sum_add_distrib]
 ring
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ}
structure Residual (G : SimpleGraph V) (p : ℕ → ℝ) (S B : Finset V) (d : ℕ) : Prop
  extends Block G S B d where
 pos : 6 ≤ d
 irreducible : ¬aU G p S
 dense : d+3 < 3*B.card
 aX : ∀ i ∈ B, (row G S B i).Nonempty
end ab.aj
namespace ab.aj
open Real Finset
open scoped Classical
variable {V : Type} {B : Finset V} {R : V → Finset V}
def di (B : Finset V) (R : V → Finset V) := ∀ u ∈ B, ∀ v ∈ B, R u = R v
structure Triple (B : Finset V) (R : V → Finset V) (u w v j : V) : Prop where
 left : u ∈ B
 middle : w ∈ B
 last : v ∈ B
 qO : u ≠ w
 ug : u ≠ v
 vh : w ≠ v
 tj : R v \ R u = {j}
 rT : R v \ R w = {j}
lemma triple (hne : ¬di B R)
  (hc : ∀ v ∈ B, (R v).card+1 < B.card)
  (hd : ∀ u ∈ B, ∀ v ∈ B, R u ≠ R v → (R v \ R u).card = 1) :
  ∃ u w v j, Triple B R u w v j := by
 unfold di at hne
 push Not at hne
 obtain ⟨a,ha,b,hb,hab⟩ := hne
 by_cases hr : ∃ u ∈ B, ∃ w ∈ B, u ≠ w ∧ R u = R w
 ·obtain ⟨u,hu,w,hw,huw,he⟩ := hr
  have h : ∃ v ∈ B, R u ≠ R v := by
   by_cases hx : R u = R a
   ·exact ⟨b,hb,fun h => hab (hx.symm.trans h)⟩
   ·exact ⟨a,ha,hx⟩
  obtain ⟨v,hv,hne⟩ := h
  obtain ⟨j,hj⟩ := card_eq_one.mp (hd u hu v hv hne)
  exact ⟨u,w,v,j,hu,hw,hv,huw,fun h => hne (congrArg R h),
   fun h => hne (he.trans (congrArg R h)),hj,by rwa [← he]⟩
 ·have hs (u) : ∃ j, u ∈ B.erase a → R a \ R u = {j} := by
   by_cases hu : u ∈ B.erase a
   ·have hn : R u ≠ R a := fun h => hr
     ⟨u,(mem_erase.mp hu).2,a,ha,(mem_erase.mp hu).1,h⟩
    obtain ⟨j,hj⟩ := card_eq_one.mp (hd u (mem_erase.mp hu).2 a ha hn)
    exact ⟨j,fun _ => hj⟩
   ·exact ⟨a,fun h => (hu h).elim⟩
  let f := fun u => (hs u).choose
  have hf : Set.MapsTo f (↑(B.erase a) : Set V) (↑(R a) : Set V) := by
   intro u hu
   exact (mem_sdiff.mp (show f u ∈ R a \ R u from
    (hs u).choose_spec hu ▸ mem_singleton_self (f u))).1
  have ht : (R a).card < (B.erase a).card := by
   rw [card_erase_of_mem ha]
   have := hc _ ha
   omega
  obtain ⟨u,hu,w,hw,huw,hf'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to ht hf
  exact ⟨u,w,a,f u,(mem_erase.mp hu).2,(mem_erase.mp hw).2,ha,huw,(mem_erase.mp hu).1,
   (mem_erase.mp hw).1,(hs u).choose_spec hu, by rw [hf']; exact (hs w).choose_spec hw⟩
end ab.aj
namespace ab.aF
open Real Finset
open scoped Classical
variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α} {g : α → ι}
 {w : α → ℝ} {e f : α} {a b : ℝ}
lemma Valid.sZ (h : Valid P g) (he : ∃ A ∈ P, e ∈ A) :
  ∃ f, g e ≠ g f ∧ (∀ D ∈ P, e ∈ D ↔ f ∈ D) := by
 obtain ⟨A,ha,he⟩ := he
 have hx : (P.filter (fun D => e ∈ D)).Nonempty := ⟨A,mem_filter.mpr ⟨ha,he⟩⟩
 obtain ⟨B,hb,hm⟩ := exists_min_image _ Finset.card hx
 obtain ⟨hb,he'⟩ := mem_filter.mp hb
 have hr : (B.erase e).Nonempty := by
  rw [← card_pos,card_erase_of_mem he']
  have := h.size hb ⟨e,he'⟩
  omega
 obtain ⟨f,hf⟩ := hr
 obtain ⟨hne,hf⟩ := mem_erase.mp hf
 refine ⟨f,fun eq => hne ((h.1 B hb).2 he' hf eq).symm,?_⟩
 intro D hd
 have hh (C) (hc : C ∈ P) (hx : e ∈ C) (hs : C ⊆ B) : f ∈ C :=
  (eq_of_subset_of_card_le hs (hm _ (mem_filter.mpr ⟨hc,hx⟩))).symm ▸ hf
 constructor
 ·intro h1
  have h2 := hh _ (h.2 _ hb _ (h.2 _ hb _ hd))
   (mem_sdiff.mpr ⟨he',fun z => (mem_sdiff.mp z).2 h1⟩) sdiff_subset
  exact Classical.byContradiction (fun h3 => (mem_sdiff.mp h2).2 (mem_sdiff.mpr ⟨hf,h3⟩))
 ·intro h1
  by_contra h2
  exact (mem_sdiff.mp (hh _ (h.2 _ hb _ hd) (mem_sdiff.mpr ⟨he',h2⟩) sdiff_subset)).2 h1
def aN (w : α → ℝ) (e f : α) (x : α) :=
 if x = e ∨ x = f then √(w e * w f) else w x
lemma sm (hne : e ≠ f) (hh : ∀ D ∈ P, e ∈ D ↔ f ∈ D)
  (he : 0 ≤ w e) (hf : 0 ≤ w f) : mass P w = mass P (aN w e f) := by
 apply sum_congr rfl
 intro D hd
 by_cases hu : e ∈ D
 ·have hv := (hh D hd).mp hu
  have hs : ({e,f} : Finset α) ⊆ D := insert_subset hu (singleton_subset_iff.mpr hv)
  have h1 : (∏ x ∈ D \ {e,f}, w x) = ∏ x ∈ D \ {e,f}, aN w e f x := by
   refine prod_congr rfl fun x hx => ?_
   have h := (mem_sdiff.mp hx).2
   rw [mem_insert,mem_singleton] at h
   rw [aN,if_neg h]
  rw [← prod_sdiff hs,← prod_sdiff (f:=aN w e f) hs,h1]
  simp [hne,aN,← sq,sq_sqrt (mul_nonneg he hf)]
 ·refine prod_congr rfl fun x hx => ?_
  have h : ¬(x = e ∨ x = f) := by
   rintro (rfl|rfl)
   ·exact hu hx
   ·exact hu ((hh D hd).mpr hx)
  rw [aN,if_neg h]
end ab.aF
namespace ab.aF
open Real Finset
open scoped Classical
variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α} {g : α → ι}
 {w : α → ℝ} {e f : α} {a b : ℝ}
lemma qQ {x y c : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
  (hc : 1 ≤ c) (hx : x^2 = 1+a*b) (hy : y^2 = c^2+a*b-b^2) :
  x*y ≤ (1+a*b-b^2/2)*c := by
 have h := mul_nonneg (show 0 ≤ c^2-1 by nlinarith) (mul_nonneg (sub_nonneg.mpr ha) hb)
 apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hc)
 linarith only [sq_nonneg (c*x-y),congrArg (fun z => c^2*z) hx,hy,h]
lemma sG (he : e ∈ U) (hs : ∀ x ∈ U, g x = g e → x = e)
  (h1 : 0 ≤ w e) (h2 : 0 ≤ w f) :
  loc g U (aN w e f) (g e)^2 = 1+w e*w f := by
 have hu : (U.filter (fun x => g x = g e)) = {e} := by
  ext x
  rw [mem_filter,mem_singleton]
  exact ⟨fun h => hs _ h.1 h.2,by rintro rfl; exact ⟨he,rfl⟩⟩
 rw [g9,hu,sum_singleton,aN,if_pos (Or.inl rfl),sq_sqrt (mul_nonneg h1 h2)]
lemma q0 (hf : f ∈ U) (hne : g e ≠ g f)
  (h1 : 0 ≤ w e) (h2 : 0 ≤ w f) :
  loc g U (aN w e f) (g f)^2 = loc g U w (g f)^2+w e*w f-w f^2 := by
 have ht : f ∈ U.filter (fun x => g x = g f) := mem_filter.mpr ⟨hf,rfl⟩
 have hh : (∑ x ∈ (U.filter (fun x => g x = g f)).erase f, aN w e f x^2) =
   ∑ x ∈ (U.filter (fun x => g x = g f)).erase f, w x^2 := by
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h,hu⟩ := mem_erase.mp hx
  have hn : x ≠ e := by rintro rfl; exact hne (mem_filter.mp hu).2
  rw [aN,if_neg (not_or.mpr ⟨hn,h⟩)]
 rw [g9,g9,← add_sum_erase _ _ ht,← add_sum_erase _ (fun x => w x^2) ht,hh]
 rw [aN,if_pos (Or.inr rfl),sq_sqrt (mul_nonneg h1 h2)]
 ring
lemma rk {i : ι} (he : i ≠ g e) (hf : i ≠ g f) :
  loc g U (aN w e f) i = loc g U w i := by
 rw [loc,loc]
 congr 2
 apply sum_congr rfl
 intro x hx
 have hi := (mem_filter.mp hx).2
 have hn : ¬(x=e ∨ x=f) := by
  rintro (rfl|rfl)
  ·exact he hi.symm
  ·exact hf hi.symm
 rw [aN,if_neg hn]
end ab.aF
namespace ab.aF
open Real Finset
open scoped Classical
variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α} {g : α → ι}
 {w : α → ℝ} {e f : α} {a b : ℝ}
variable [Fintype ι]
lemma jR (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
  (hw : ∀ x ∈ U, 0 ≤ w x) (he : e ∈ U)
  (hu : ∀ x ∈ U, g x = g e → x = e) (hf : f ∈ U) (hne : g e ≠ g f)
  (hh : ∀ D ∈ P, e ∈ D ↔ f ∈ D) (ha : w f ≤ w e) :
  mass P w ≤ (1+w e*w f-w f^2/2)*∏ i ∈ univ.erase (g e), loc g U w i := by
 have hl := hw _ he
 have hr := hw _ hf
 let w' := aN w e f
 have hn : ∀ x ∈ U, 0 ≤ w' x := by
  intro x hx
  unfold w' aN
  split
  ·exact sqrt_nonneg _
  ·exact hw x hx
 rw [sm (fun heq => hne (congrArg g heq)) hh hl hr]
 refine (eT hp hs hn).trans ?_
 have h1 := qQ hr ha (su g U w (g f)) (sG he hu hl hr)
  (q0 hf hne hl hr)
 have h2 : g f ∈ univ.erase (g e) := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
 have hh' : ∏ i ∈ (univ.erase (g e)).erase (g f), loc g U w' i =
   ∏ i ∈ (univ.erase (g e)).erase (g f), loc g U w i := by
  exact prod_congr rfl fun i hi => rk (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
 rw [bound,← mul_prod_erase _ _ (mem_univ (g e)),← mul_prod_erase _ _ h2,
  ← mul_prod_erase _ (loc g U w) h2,hh',← mul_assoc,← mul_assoc]
 exact mul_le_mul_of_nonneg_right h1 (prod_nonneg fun _ _ => sqrt_nonneg _)
lemma iQ (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
  (hw : ∀ x ∈ U, 0 ≤ w x) {i : ι}
  (hu : ∀ x ∈ U, g x = i → ∀ y ∈ U, g y = i → x = y)
  (ha : ∀ x ∈ U, g x = i → w x = a)
  (hb : ∀ x ∈ U, g x ≠ i → w x = b) (hb' : 0 ≤ b) (ha' : b ≤ a) :
  mass P w ≤ (1+a*b-b^2/2)*∏ j ∈ univ.erase i, loc g U w j := by
 by_cases hei : ∃ e, g e = i ∧ ∃ A ∈ P, e ∈ A
 ·obtain ⟨e,rfl,he⟩ := hei
  obtain ⟨f,hne,hh⟩ := hp.sZ he
  obtain ⟨A,hA,he⟩ := he
  have h1 := hs A hA he
  have h2 := hs A hA ((hh A hA).mp he)
  rw [← ha e h1 rfl,← hb f h2 hne.symm]
  exact jR hp hs hw h1 (fun x hx hg => hu x hx hg e h1 rfl)
   h2 hne hh (by rwa [ha _ h1 rfl,hb _ h2 hne.symm])
 ·let T := U.filter fun x => g x ≠ i
  have ht : ∀ D ∈ P, D ⊆ T := by
   intro D hd x hx
   exact mem_filter.mpr ⟨hs _ hd hx,fun eq => hei ⟨x,eq,D,hd,hx⟩⟩
  refine (eT hp ht (w:=w) (fun x hx => hw x (mem_filter.mp hx).1)).trans ?_
  have hi : loc g T w i = 1 := by
   have h : T.filter (fun x => g x = i) = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
   rw [loc,h,sum_empty,add_zero,sqrt_one]
  rw [bound,← mul_prod_erase _ _ (mem_univ i),hi]
  apply mul_le_mul (by nlinarith)
  ·exact le_of_eq (prod_congr rfl fun j hj => mr (fun x he => by
    rw [show T = U.filter (fun y => g y ≠ i) from rfl,mem_filter,he]
    exact ⟨And.left,fun h => ⟨h,(mem_erase.mp hj).1⟩⟩))
  ·exact prod_nonneg fun _ _ => sqrt_nonneg _
  ·nlinarith
end ab.aF
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {j : V} {m : dW V} {r : ℕ} {x : ℝ}
structure cM (G : SimpleGraph V) (S : Finset V) (v j : V) (r : ℕ) : Prop where
 bZ : j ∈ ak G S v
 val : q G S v j = 1
 positive : 1 ≤ r
 others : ∀ i ∈ (ak G S v).erase j, q G S v i = r
def eQ (r : ℕ) : ℝ := 1/(r:ℝ) - (1/(r:ℝ))^2/2
lemma sE (hr : 1 ≤ r) : 0 ≤ eQ r := by
 have h : (1:ℝ) ≤ r := by exact_mod_cast hr
 have hp : (0:ℝ) < r := by linarith
 unfold eQ
 field_simp
 linarith
namespace cM
variable (h : cM G S v j r)
include h
lemma ob (hm : m ∈ ax G) {t : ℝ} (ht : 0 ≤ t) :
  aF.mass (a6 G S v m) (values G S v t) ≤
   (1+eQ r*t^2)*∏ i ∈ (ak G S v).erase j, jl G S v i (m i) t := by
 have hh : t/r ≤ t := div_le_self ht (by exact_mod_cast h.positive)
 have hu : ∀ a ∈ gK G S v m, a.1 = j → ∀ b ∈ gK G S v m, b.1 = j → a = b := by
  rintro ⟨i,a⟩ ha hi ⟨k,b⟩ hb hk
  change i = j at hi
  change k = j at hk
  subst i k
  have hh : (free G S v j).card = 1 := h.val
  exact Prod.ext rfl (card_le_one.mp hh.le _
   (bJ.mp (gq _ _ _ _ ha)).2 _ (bJ.mp (gq _ _ _ _ hb)).2)
 have ha (a) (_ : a ∈ gK G S v m) (hi : a.1 = j) : values G S v t a = t := by
  rw [values,hi,h.val,Nat.cast_one,div_one]
 have hb (a) (ha : a ∈ gK G S v m) (hi : a.1 ≠ j) : values G S v t a = t/r := by
  have h1 : a.1 ∈ ak G S v := (bJ.mp (gq _ _ _ _ ha)).1
  rw [values,h.others _ (mem_erase.mpr ⟨hi,h1⟩)]
 have hw : ∀ a ∈ gK G S v m, 0 ≤ values G S v t a := by
  intro a _
  unfold values
  positivity
 refine (aF.iQ (valid hm S v) (fun _ hx => fY hm hx)
  hw hu ha hb (by positivity) hh).trans_eq ?_
 rw [show 1+t*(t/(r:ℝ))-(t/r)^2/2 = 1+eQ r*t^2 by rw [eQ]; ring]
 congr 1
 have hs : (ak G S v).erase j ⊆ univ.erase j :=
  erase_subset_erase j (subset_univ _)
 rw [← prod_subset hs (fun i hi hn => r5
  (fun hh => hn (mem_erase.mpr ⟨(mem_erase.mp hi).1,hh⟩)) m (values G S v t))]
 exact prod_congr rfl fun i hi => ng (mem_erase.mp hi).2 m t
end cM
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {j : V} {m : dW V} {r : ℕ} {x : ℝ}
namespace cM
variable (h : cM G S v j r)
include h
lemma angle (hm : m ∈ ax G) (ho : size G S v < deg G v) (hx : x ∈ Set.Ioo 0 π) :
  bB G S v m x ≤ sin x^(deg G v - size G S v - 1) * rad (eQ r) x ^ 2 *
   ∏ i ∈ (ak G S v).erase j, nt G S v i x (m i) := by
 have hp := sin_pos_of_mem_Ioo hx
 have hz := sE h.positive
 have hh : rad (eQ r) x ^ 2 = sin x^2*(1+eQ r*slope x^2) := by
  rw [rad,sq_sqrt (by positivity),slope,div_pow,sq_abs]
  field_simp
 have hn : 0 < size G S v := card_pos.mpr ⟨j,h.bZ⟩
 have hc : ((ak G S v).erase j).card = size G S v-1 := card_erase_of_mem h.bZ
 rw [j2 _ _ _ _ hx]
 refine (mul_le_mul_of_nonneg_left (h.ob hm (j5 hx)) (pow_nonneg hp.le _)).trans_eq ?_
 simp only [nt,prod_mul_distrib,prod_const,hc,hh]
 rw [show sin x^(deg G v) =
   sin x^(deg G v-size G S v-1)*sin x^2*sin x^(size G S v-1) by
  rw [← pow_add,← pow_add,show deg G v-size G S v-1+2+(size G S v-1) = deg G v by omega]]
 ring
lemma integral (he : af G) (ho : size G S v < deg G v) :
  H (deg G v)*F G S ≤ F G (S.erase v)*
   mean (fun x => sin x^(deg G v - size G S v - 1) * rad (eQ r) x ^ 2 *
      ∏ i ∈ (ak G S v).erase j, rad (aw G S v i) x) := by
 refine integrate he (Continuous.mul
  ((by fun_prop : Continuous (fun x => sin x^(deg G v-size G S v-1))).mul
    ((bl _).pow 2)) (continuous_finsetProd _ (fun _ _ => bl _))) ?_
 intro Y hy x hx
 have hh := bh.mp hy
 have hp := sin_pos_of_mem_Ioo hx
 let c := sin x^(deg G v - size G S v - 1) * rad (eQ r) x ^ 2
 calc
  _ ≤ ∑ m ∈ used G Y, c*∏ i ∈ (ak G S v).erase j, nt G S v i x (m i) :=
   sum_le_sum (fun m hm => h.angle (e4.mp hm).1 ho hx)
  _ = c*∑ m ∈ used G Y, ∏ i ∈ (ak G S v).erase j, nt G S v i x (m i) := by rw [mul_sum]
  _ ≤ c*((used G Y).card*∏ i ∈ (ak G S v).erase j, rad (aw G S v i) x) := by
   apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
   exact iv _ (fun i => keep (cS G i) (Y i)) (fun i => nt G S v i x)
    (fun i => rad (aw G S v i) x) (fun i _ p _ => pl _ _ _ _ hx p)
    (fun i hi => fp hh (mem_erase.mp hi).2 hx)
  _ = _ := mul_left_comm _ _ _
end cM
end ab.aj
namespace ab.Angle
open Real Finset
open scoped Classical
open ag
variable {ι : Type} {N : Finset ι} {z : ι → ℝ} {t x y : ℝ}
lemma fk (ht : t ∈ Set.Ioo 0 π) (hx : 0 ≤ x) (hy : 0 ≤ y) :
  (2*rad x t^2)*(log (rad y t)-log (rad x t)) ≤ (y-x)*cos t^2 := by
 have hs := sin_pos_of_mem_Ioo ht
 have h1 := hs.trans_le (bQ hx t)
 have h2 := hs.trans_le (bQ hy t)
 have hh := cR.tangent (pow_pos h2 2) (pow_pos h1 2)
 rw [le_div_iff₀ (by positivity),log_pow,log_pow,Nat.cast_ofNat] at hh
 have h3 : rad x t ^2 = sin t^2 + x*cos t^2 := sq_sqrt (by positivity)
 have h4 : rad y t ^2 = sin t^2 + y*cos t^2 := sq_sqrt (by positivity)
 linarith only [hh,h3,h4]
lemma mK (ht : t ∈ Set.Ioo 0 π) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (hz : ∀ i ∈ N, 0 ≤ z i) (hm : 2*y + ∑ i ∈ N, z i = ((N.card:ℝ)+2)*x) :
  rad y t^2 * (∏ i ∈ N, rad (z i) t) ≤ rad x t^(N.card+2) := by
 have hs := sin_pos_of_mem_Ioo ht
 have hp := hs.trans_le (bQ hx t)
 have hq := hs.trans_le (bQ hy t)
 have hr (i : ι) (hi : i ∈ N) := hs.trans_le (bQ (hz i hi) t)
 rw [← Real.log_le_log_iff (mul_pos (pow_pos hq 2) (prod_pos hr)) (pow_pos hp _),
  log_mul (pow_pos hq 2).ne' (prod_pos hr).ne',log_pow,log_pow,log_prod (fun i hi => (hr i hi).ne')]
 push_cast
 apply le_of_mul_le_mul_left _ (show 0 < 2*rad x t^2 by positivity)
 have hh := sum_le_sum (fun i hi => fk ht hx (hz i hi))
 rw [← mul_sum,← sum_mul,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,
  nsmul_eq_mul,nsmul_eq_mul] at hh
 linarith only [hh,fk ht hx hy,congrArg (fun a => a*cos t^2) hm]
lemma iJ {d : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
  (hz : ∀ i ∈ N, 0 ≤ z i) (hm : 2*y + ∑ i ∈ N, z i = ((N.card:ℝ)+2)*x) :
  mean (fun t => sin t^(d-(N.card+2))*rad y t^2*(∏ i ∈ N, rad (z i) t)) ≤
   ay d (N.card+2) x := by
 apply bu (Continuous.mul ((by fun_prop : Continuous
  (fun t => sin t^(d-(N.card+2)))).mul ((bl _).pow 2))
  (continuous_finsetProd _ (fun _ _ => bl _))) (dd _ _ _)
 intro t ht
 rw [mul_assoc]
 exact mul_le_mul_of_nonneg_left (mK ht hx hy hz hm)
  (pow_nonneg (sin_pos_of_mem_Ioo ht).le _)
end ab.Angle
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {j : V} {m : dW V} {r : ℕ} {x : ℝ}
lemma cM.comparison (h : cM G S v j r) (he : af G)
  (ho : size G S v < deg G v) (hx : 0 ≤ x)
  (hx' : 2*eQ r + ∑ i ∈ (ak G S v).erase j, aw G S v i =
    ((size G S v:ℝ)+1)*x) :
  bd G S v + log (H (deg G v)) ≤ log (ay (deg G v) (size G S v+1) x) := by
 let N := (ak G S v).erase j
 have hh : N.card+2 = size G S v+1 := by
  have hc : N.card = size G S v-1 := card_erase_of_mem h.bZ
  have hn : 0 < size G S v := card_pos.mpr ⟨j,h.bZ⟩
  omega
 have hs := h.integral he ho
 have hl := iJ (N:=N) (d:=deg G v) hx (sE h.positive)
  (z:=aw G S v) (fun i hi => cn (mem_erase.mp hi).2)
  (by rw [show (N.card:ℝ)+2 = size G S v+1 by exact_mod_cast hh]; exact hx')
 rw [hh,← Nat.sub_sub] at hl
 exact eI he (hs.trans (mul_le_mul_of_nonneg_left hl (nb he _).le))
lemma cM.ss (h : cM G S v j 3) (he : af G)
  (ho : size G S v + 2 = deg G v) (hx : 0 ≤ x) (hu : x < 1)
  (hx' : 5/9 + ∑ i ∈ (ak G S v).erase j, aw G S v i =
    ((size G S v:ℝ)+1)*x) : bd G S v ≤ Open.G x := by
 have h1 := h.comparison he (by omega) hx (by rw [show 2*eQ 3 = 5/9 by norm_num [eQ]]; exact hx')
 have h2 : 0 < (size G S v:ℝ)+1 := by positivity
 have h3 := (eg (by omega : 1 ≤ size G S v+1) (by omega : size G S v+1 < deg G v)
  hx hu).1
 rw [log_div (bc (by omega) hx).ne' (cA _).ne',Nat.cast_succ,
  show (deg G v:ℝ)-1 = size G S v + 1 by rw [← ho]; push_cast; ring,
  mul_div_cancel_left₀ _ h2.ne'] at h3
 linarith only [h1,h3]
end ab.aj
namespace ab.aM
open Real Finset
open scoped Classical
lemma l7 {D L : ℝ} (hd : 3 ≤ D) (hs : 0 ≤ L)
  (hu : L ≤ (D-2)^2/(3*D)) :
  0 ≤ (5/9+L)/D ∧ (5/9+L)/D < 1 ∧ L/D < 1 ∧
  Open.G ((5/9+L)/D) - Open.G (L/D) < 4/(9*(D+1)) := by
 have hp : 0 < D := by linarith
 have hb : 0 < 6*D^2+7*D-12 := by nlinarith
 rw [le_div_iff₀ (by positivity)] at hu
 have h1 : 0 < D-5/9-L := by
  apply pos_of_mul_pos_right _ hp.le
  nlinarith only [hu,hb]
 have hx : (5/9+L)/D < 1 := by rw [div_lt_iff₀ hp]; linarith
 have hy : L/D < 1 := by rw [div_lt_iff₀ hp]; linarith
 refine ⟨by positivity,hx,hy,?_⟩
 have h2 : (1-L/D)/(1-(5/9+L)/D) = 1+5/9/(D-5/9-L) := by
  have hv := sub_pos.mpr hx
  rw [div_eq_iff hv.ne']
  rw [show 1-(5/9+L)/D = (D-5/9-L)/D by field_simp; ring]
  rw [← mul_div_assoc,add_mul,div_mul_cancel₀ _ h1.ne']
  field_simp
  ring
 have h3 : 1+5/9/(D-5/9-L) ≤ 1+5*D/(6*D^2+7*D-12) := by
  have hp' : (5:ℝ)/9/(D-5/9-L) ≤ 5*D/(6*D^2+7*D-12) := by
   rw [div_le_div_iff₀ h1 hb]
   linarith only [hu]
  exact add_le_add le_rfl hp'
 have h4 := log_le_log (div_pos (sub_pos.mpr hy) (sub_pos.mpr hx)) (h2.le.trans h3)
 rw [log_div (sub_pos.mpr hy).ne' (sub_pos.mpr hx).ne'] at h4
 rw [Open.G,Open.G,lt_div_iff₀ (by positivity)]
 linarith only [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ D+1),rb hd]
lemma qV {D a s : ℕ} (_hd : 3 ≤ D) (ha : a ≤ D+1)
  (hs : s+2 = a) (_hp : 1 ≤ s) :
  Open.Z (↑(a-1:ℕ)) s ≤ ((D:ℝ)-2)/(3*D) := by
 have h1 : a-1 = s+1 := by omega
 have h2 : (s:ℝ)+1 ≤ D := by exact_mod_cast (by omega : s+1 ≤ D)
 rw [Open.Z,h1,Nat.cast_succ,show (s:ℝ)+1+2-s = 3 by ring]
 have h3 : (0:ℝ) < D := by linarith [Nat.cast_nonneg (α:=ℝ) s]
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 linarith only [h2]
end ab.aM
namespace ab.Open
open Real Finset
open scoped Classical
variable {ι : Type} {N : Finset ι} {z c : ι → ℝ} {n D y P : ℝ}
lemma pz (hn : (N.card:ℝ)+1=n) (hy : y<1) (hp : 0 ≤ P)
  (he : ∑ i ∈ N, z i = n*y)
  (hz : ∀ i ∈ N, z i < 1) (hc : ∀ i ∈ N, G (z i) ≤ P+n*c i) :
  G y ≤ P + ∑ i ∈ N, c i := by
 have h0 := support zero_lt_one hy
 rw [lL,zero_sub] at h0
 have h1 (i) (hi : i ∈ N) :
   (z i-y)/(1-y) ≤ 2*(P+n*c i-G y) :=
  (support (hz i hi) hy).trans (by linarith only [hc i hi])
 have h2 := sum_le_sum h1
 rw [← sum_div,sum_sub_distrib,he,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
  sum_add_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,← mul_sum,
  show (N.card:ℝ) = n-1 by linarith only [hn],show n*y-(n-1)*y = y by ring] at h2
 have h3 : 0 < n := by rw [← hn]; positivity
 rw [neg_div] at h0
 apply le_of_mul_le_mul_left _ h3
 linarith only [h2,h0,hp]
lemma uj {k L : ℕ} (hn : N.card+1 = k) (hd : k ≤ L)
  (hy : (∑ i ∈ N, z i)/L < 1)
  (hc : ∀ i ∈ N, k * z i / (L:ℝ) < 1 ∧
    G (k*z i/(L:ℝ))/k ≤ fR L k/k + c i) :
  G ((∑ i ∈ N, z i)/L) ≤ fR L k + ∑ i ∈ N, c i := by
 have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
 refine pz (N:=N) (n:=k) (z:=fun i => k*z i/L) (by exact_mod_cast hn) hy
  (f4 (by exact_mod_cast hd)) ?_ (fun i hi => (hc i hi).1) ?_
 ·rw [← sum_div,← mul_sum,mul_div_assoc]
 ·intro i hi
  have hh := (div_le_iff₀ hp).mp (hc i hi).2
  rwa [add_mul,div_mul_cancel₀ _ hp.ne',mul_comm (c i)] at hh
end ab.Open
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {j : V} {m : dW V} {r : ℕ} {x : ℝ}
structure iy (G : SimpleGraph V) (S : Finset V) (v j : V) (d : ℕ) : Prop where
 bZ : v ∈ S
 jl : deg G v = d
 mR : size G S v + 2 = d
 main : j ∈ ak G S v
 full : Full G S j
 upper : deg G j ≤ d-2
 others : ∀ i ∈ (ak G S v).erase j, deg G i ≤ d ∧ size G S i+2 = deg G i
variable {d : ℕ}
namespace iy
variable (h : iy G S v j d)
include h
lemma tB : cM G S v j 3 := by
 refine ⟨h.main,?_,by decide,?_⟩
 ·have h1 := gf h.main
  have h2 : size G S j = deg G j := h.full
  omega
 ·intro i hi
  have h1 := gf (mem_erase.mp hi).2
  have h2 := (h.others _ hi).2
  omega
lemma least (he : af G) : 4 ≤ d := by
 have h1 := aA he h.main
 have h2 := h.upper
 omega
lemma pK : ((ak G S v).erase j).card + 1 = size G S v := by
 have h0 : 0 < size G S v := card_pos.mpr ⟨j,h.main⟩
 rw [card_erase_of_mem h.main,← size]
 omega
lemma point (hi : i ∈ (ak G S v).erase j) :
  (size G S v:ℝ)*aw G S v i/(↑(d-1:ℕ):ℝ) < 1 ∧
  Open.G ((size G S v:ℝ)*aw G S v i/(↑(d-1:ℕ):ℝ))/size G S v ≤
   Open.fR (↑(d-1:ℕ)) (size G S v)/size G S v + coeff G S i := by
 obtain ⟨h1,h2⟩ := h.others i hi
 have hm := (mem_erase.mp hi).2
 have hs := size_pos hm
 have hl := h.mR
 have ho : ¬Full G S i := by unfold Full; omega
 have hg : size G S i ≤ deg G i - 1 := by omega
 have hz := Open.c3 (show (1:ℝ) ≤ size G S i by exact_mod_cast hs)
  (show (size G S i:ℝ) ≤ (↑(deg G i-1:ℕ):ℝ) by exact_mod_cast hg)
 rw [aO (a:=deg G i-1) hm (by omega),b8 ho]
 refine ⟨?_,Open.vertex hs (by omega) (by omega) hg⟩
 have h3 : (size G S v:ℝ)+1 = (↑(d-1:ℕ):ℝ) := by
  exact_mod_cast (by omega : size G S v+1 = d-1)
 rw [← h3,div_lt_iff₀ (by positivity)]
 linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) (size G S v)),
  Nat.cast_nonneg (α:=ℝ) (size G S v)]
lemma total (he : af G) :
  (∑ i ∈ (ak G S v).erase j, aw G S v i) ≤
    ((↑(d-1:ℕ):ℝ)-2)^2/(3*↑(d-1:ℕ)) := by
 have hd := h.least he
 have hh (i) (hi : i ∈ (ak G S v).erase j) :
   aw G S v i ≤ ((↑(d-1:ℕ):ℝ)-2)/(3*↑(d-1:ℕ)) := by
  obtain ⟨ha,hb⟩ := h.others i hi
  have hm := (mem_erase.mp hi).2
  have hs := size_pos hm
  rw [aO (a:=deg G i-1) hm (by omega)]
  exact aM.qV (by omega) (by omega) hb hs
 have ht := sum_le_sum hh
 rw [sum_const,nsmul_eq_mul] at ht
 have h1 : (((ak G S v).erase j).card:ℝ)+2=↑(d-1:ℕ) := by
  have := h.pK
  have := h.mR
  exact_mod_cast (by omega : ((ak G S v).erase j).card+2=d-1)
 rw [show (((ak G S v).erase j).card:ℝ) = (↑(d-1:ℕ):ℝ)-2 by linarith only [h1],
  ← mul_div_assoc,← pow_two] at ht
 exact ht
end iy
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {j : V} {m : dW V} {r : ℕ} {x : ℝ}
variable {d : ℕ}
lemma iy.positive (h : iy G S v j d) (he : af G) (hp : aI G p) :
  beta (d-2) - 4/(9*(d:ℝ)) < bD G p S v := by
 let D := (↑(d-1:ℕ):ℝ)
 let N := (ak G S v).erase j
 let T := ∑ i ∈ N, aw G S v i
 have ht : 0 ≤ T := sum_nonneg (fun _ hi => cn (mem_erase.mp hi).2)
 have hd := h.least he
 have hd' : 3 ≤ D := by unfold D; exact_mod_cast (by omega : 3 ≤ d-1)
 obtain ⟨h0,h1,h2,h3⟩ := aM.l7 hd' ht (h.total he)
 have hl := h.mR
 have hq : D+1 = d := by unfold D; exact_mod_cast (by omega : d-1+1=d)
 have hq' : (size G S v:ℝ)+1=D := by unfold D; exact_mod_cast (by omega : size G S v+1=d-1)
 rw [hq] at h3
 have h4 := Open.uj (c:=coeff G S) h.pK (by omega : size G S v ≤ d-1) h2
  (fun _ hi => h.point hi)
 have h5 := h.tB.ss he (hl.trans h.jl.symm) h0 h1
  (by rw [hq',mul_div_cancel₀ _ (by linarith : D ≠ 0)])
 have h6 := fC hp h.bZ
 rw [h.jl,term,if_neg (by omega : size G S v ≠ d),← add_sum_erase _ _ h.main,
  b7 h.full] at h6
 have he' : Even d := by rw [← h.jl]; exact he v
 have h7 := dI (aA he h.main) h.upper (he j) (bj hd he').2
 unfold T N D at *
 linarith only [h3,h4,h5,h6,h7]
lemma iy.rD (h : iy G S v j d) (he : af G) (hp : aI G p) :
  alpha d-f2 d < bD G p S v := by
 have hd := h.least he
 have he' : Even d := by rw [← h.jl]; exact he v
 linarith only [h.positive he hp,aM.m7 hd (cu hd he')]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ} {w : V}
namespace Block
variable (h : Block G S B d)
include h
lemma leave (hu : u ∈ B) (_hv : v ∈ B) (_hne : u ≠ v) {j : V}
  (hj : row G S B v \ row G S B u = {j}) :
  j ∈ row G S B v ∧ j ∉ ak G S u ∧
   ∀ i ∈ ak G S v, i ≠ u → i ≠ j → i ∈ ak G S u := by
 have h1 : j ∈ row G S B v \ row G S B u := by rw [hj]; simp
 obtain ⟨h2,h3⟩ := mem_sdiff.mp h1
 refine ⟨h2,fun hu' => h3 (bE.mpr ⟨hu',(bE.mp h2).2⟩),?_⟩
 intro i hi hne' hn
 by_cases hb : i ∈ B
 ·exact h.bO hu hb hne'.symm
 by_contra h0
 have h1 : i ∈ row G S B v \ row G S B u :=
  mem_sdiff.mpr ⟨bE.mpr ⟨hi,hb⟩,fun h => h0 (bE.mp h).1⟩
 rw [hj,mem_singleton] at h1
 exact hn h1
lemma rO {j : V} (he : af G) (ht : Triple B (row G S B) u w v j) :
  iy G ((S.erase u).erase w) v j d := by
 obtain ⟨hu,hw,hv,huw,huv,hwv,ha,hb⟩ := ht
 obtain ⟨hj,ha',ha''⟩ := h.leave hu hv huv ha
 obtain ⟨_,hb',hb''⟩ := h.leave hw hv hwv hb
 obtain ⟨hjm,hjn⟩ := bE.mp hj
 have hju : j ≠ u := by rintro rfl; exact hjn hu
 have hjw : j ≠ w := by rintro rfl; exact hjn hw
 have hvu := h.bO hu hv huv
 have hwu := h.bO hu hw huw
 have hvw : v ∈ ak G (S.erase u) w := by
  rw [bn hwu]
  exact mem_erase.mpr ⟨huv.symm,h.bO hw hv hwv⟩
 have hs : ak G ((S.erase u).erase w) v = ((ak G S v).erase u).erase w := by
  rw [bn hvw,bn hvu]
 refine ⟨mem_erase.mpr ⟨hwv.symm,mem_erase.mpr ⟨huv.symm,h.sub hv⟩⟩,
  h.bk hv,?_,?_,?_,(h.dZ he hv hj).2.1,?_⟩
 ·have hl := (h.dZ he hv hj).2.2
  rw [size_drop hvw,size_drop hvu,(h.kj _ hv).2]
  omega
 ·rw [hs]
  exact mem_erase.mpr ⟨hjw,mem_erase.mpr ⟨hju,hjm⟩⟩
 ·have h0 : j ∉ ak G (S.erase u) w := by rw [bn hwu]; simp [hb']
  exact (cr hjw h0).trans ((cr hju ha').trans (h.fJ _ hv _ hj).1)
 ·intro i hi
  rw [hs] at hi
  obtain ⟨hij,hi'⟩ := mem_erase.mp hi
  obtain ⟨hiw,hi'⟩ := mem_erase.mp hi'
  obtain ⟨hiu,hi'⟩ := mem_erase.mp hi'
  have h1 := ha'' i hi' hiu hij
  have h2 : i ∈ ak G (S.erase u) w := by
   rw [bn hwu]
   exact mem_erase.mpr ⟨hiu,hb'' i hi' hiw hij⟩
  obtain ⟨hf,hc⟩ := h.clean hv _ hi'
  have hl := aA he h1
  refine ⟨hc.trans_eq (h.bk hv),?_⟩
  unfold Full at hf
  rw [size_drop h2,size_drop h1,hf]
  omega
end Block
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ} {w j : V}
namespace Residual
variable (h : Residual G p S B d)
include h
lemma gg (he : af G) (hp : aI G p) (hu : u ∈ B) (hv : v ∈ B)
  (hne : row G S B u ≠ row G S B v) :
  (row G S B v \ row G S B u).card = 1 :=
 h.toBlock.f0 he hp (by have := h.pos; omega) h.irreducible hu hv hne
lemma uw (he : af G) (hp : aI G p) (hv : v ∈ B) : f2 d ≤ alpha d := by
 have hh := h.toBlock.ms he hp h.irreducible hv
 have hd : 4 ≤ d := by have := h.pos; omega
 have hg := ((cu hd (h.toBlock.even he)).nonneg hd).2
 have hq : (1:ℝ) ≤ (row G S B v).card := by exact_mod_cast card_pos.mpr (h.aX _ hv)
 exact (le_mul_of_one_le_left hg.le hq).trans hh
lemma p4 (he : af G) (hp : aI G p)
  (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
  0 ≤ bD G p (S.erase u) v := by
 have hd : 4 ≤ d := by have := h.pos; omega
 have hs := h.toBlock.second he hu hv hne
 by_cases hh : row G S B u = row G S B v
 ·simpa [hh] using
   hs.raw he hp hd
 ·have hb := h.uw he hp hu
  linarith only [hb,hs.one he hp hd (h.gg he hp hu hv hh)]
lemma oG (he : af G) (hp : aI G p)
  (hne : ¬di B (row G S B)) (hv : v ∈ B) :
  (row G S B v).card+1 < B.card := by
 unfold di at hne
 push Not at hne
 obtain ⟨a,ha,b,hb,hab⟩ := hne
 have hd : 4 ≤ d := by have := h.pos; omega
 have h1 := h.toBlock.eX he hp ha
 rw [h.toBlock.d6 ha hv] at h1
 have h2 := (h.toBlock.second he ha hb (fun e => hab (by rw [e]))).one he hp hd
  (h.gg he hp ha hb hab)
 have ht := cu hd (h.toBlock.even he)
 by_contra! hn
 have hr := h.toBlock.cL hv
 have hc : (d:ℝ) ≤ 2*(row G S B v).card :=
  by exact_mod_cast (by omega : d ≤ 2*(row G S B v).card)
 have hh := mul_le_mul_of_nonneg_right hc (ht.nonneg hd).2.le
 apply h.irreducible
 apply dc (v:=b) (h.toBlock.sub ha)
 linarith only [h1,h2,hh,aM.tV hd ht]
lemma same (he : af G) (hp : aI G p) : di B (row G S B) := by
 by_contra hn
 obtain ⟨a,b,c,j,ht⟩ := triple hn (fun _ hv => h.oG he hp hn hv)
  (fun _ hu _ hv => h.gg he hp hu hv)
 have hh := h.toBlock.rO he ht
 have h1 := h.toBlock.eX he hp ht.left
 have h2 := h.p4 he hp ht.left ht.middle ht.qO
 have h3 := hh.rD he hp
 have hd : 4 ≤ d := by have := h.pos; omega
 have h4 := ((cu hd (h.toBlock.even he)).nonneg hd).2
 have hc : (1:ℝ) ≤ (row G S B a).card := by exact_mod_cast card_pos.mpr (h.aX _ ht.left)
 have h5 := le_mul_of_one_le_left h4.le hc
 have h6 : aP G p (((S.erase a).erase b).erase c) < aP G p S := by
  unfold bD at h1 h2 h3
  linarith only [h1,h2,h3,h5]
 apply h.irreducible
 exact ⟨_,lt_of_le_of_lt (card_le_card
  ((erase_subset _ _).trans (erase_subset _ _))) (card_erase_lt_of_mem (h.toBlock.sub ht.left)),
    h6.le,fun _ => h6⟩
end Residual
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
structure al (G : SimpleGraph V) (S B W : Finset V) (d : ℕ) : Prop
  extends Block G S B d where
 aX : ∀ i ∈ B, row G S B i = W
 bA : 3 ≤ W.card
lemma Residual.tI (h : Residual G p S B d) (he : af G) (hp : aI G p) :
  ∃ W, al G S B W d := by
 obtain ⟨v,hv⟩ := h.members
 have hh := fun i hi => h.same he hp i hi v hv
 exact ⟨_,h.toBlock,hh,(h.toBlock.homogeneous he hv (h.aX v hv) hh).2⟩
namespace al
variable (h : al G S B W d)
include h
lemma total : W.card + B.card = d+1 := by
 obtain ⟨v,hv⟩ := h.members
 rw [← h.aX _ hv]
 exact h.toBlock.cL hv
lemma dO (hv : v ∈ B) (hi : i ∈ W) : i ∈ ak G S v :=
 (bE.mp (show i ∈ row G S B v by rwa [h.aX _ hv])).1
lemma gC : W ⊆ S := by
 obtain ⟨v,hv⟩ := h.members
 exact fun i hi => (au.mp (h.dO hv hi)).2.1
lemma pY (hi : i ∈ W) : i ∉ B := by
 obtain ⟨v,hv⟩ := h.members
 rw [← h.aX _ hv] at hi
 exact (bE.mp hi).2
lemma sep : Disjoint B W := disjoint_left.mpr fun _ hb hw => h.pY hw hb
lemma sub (hi : i ∈ W) : B ⊆ cS G i :=
 fun _ hv => aV.mpr (au.mp (h.dO hv hi)).2.2.symm
lemma aC (he : af G) (hi : i ∈ W) :
  Full G S i ∧ B.card ≤ deg G i ∧ deg G i ≤ d-2 := by
 obtain ⟨v,hv⟩ := h.members
 have hm : i ∈ row G S B v := by rwa [h.aX _ hv]
 exact ⟨(h.fJ _ hv _ hm).1,card_le_card (h.sub hi),(h.toBlock.dZ he hv hm).2.1⟩
lemma f6 (hv : v ∈ B) :
  ak G S v = B.erase v ∪ W := by
 rw [← h.aX _ hv,← h.toBlock.inside hv,row]
 ext x
 simp only [mem_inter,mem_union,mem_sdiff]
 tauto
lemma dm (hv : v ∈ B) :
  insert v (cS G v) = B ∪ W := by
 rw [← pL (h.full _ hv),h.f6 hv,← insert_union,insert_erase hv]
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
lemma gX (h : i ∉ U) : ak G (S \ U) i = ak G S i \ U := by
 ext j
 simp [h]
 tauto
lemma kO (hf : Full G S i) (hs : U ⊆ ak G S i) :
  size G (S \ U) i = deg G i - U.card := by
 rw [size,gX (fun hi => cy _ _ _ (hs hi)),card_sdiff_of_subset hs]
 exact congrArg (fun k => k-U.card) hf
namespace al
variable (h : al G S B W d)
include h
lemma after (hu : U ⊆ B) (hv : v ∈ B \ U) :
  ak G (S \ U) v = (B \ U).erase v ∪ W := by
 obtain ⟨hb,hn⟩ := mem_sdiff.mp hv
 rw [gX hn,h.f6 hb]
 ext i
 simp only [mem_sdiff,mem_union,mem_erase]
 have hx : i ∈ W → i ∉ U := fun hi hj => h.pY hi (hu hj)
 tauto
lemma changes (hu : U ⊆ B) (hv : v ∈ B \ U) :
  size G (S \ U) v = d - U.card := by
 obtain ⟨hb,hn⟩ := mem_sdiff.mp hv
 rw [← h.toBlock.bk hb]
 apply kO (h.full _ hb)
 intro i hi
 exact h.toBlock.bO hb (hu hi) (fun e => hn (e.symm ▸ hi))
lemma fA (he : af G) (hu : U ⊆ B) (hi : i ∈ W) :
  size G (S \ U) i = deg G i - U.card := by
 apply kO (h.aC he hi).1
 exact fun j hj => bx.mp (h.dO (hu hj) hi)
lemma iu (he : af G) (hp : aI G p) (hv : v ∈ B) :
  -alpha d + (∑ i ∈ W, (beta (deg G i) - beta d)) ≤ bD G p S v := by
 have hl := bP he hp (h.toBlock.sub hv) (h.full _ hv) (N:=W)
  (fun _ hi => h.dO hv hi) (fun i hi _ => h.toBlock.clean hv i hi)
 have hs := bY he (h.full _ hv) (fun i hi => (h.toBlock.clean hv i hi).1)
 rw [h.toBlock.bk hv] at hl hs
 have eq (i) (hi : i ∈ W) : coeff G S i - beta d = beta (deg G i) - beta d := by
  rw [b7 (h.aC he hi).1]
 rw [sum_congr rfl eq] at hl
 linarith only [hl,hs]
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {d a j : ℕ}
def bt (a j : ℕ) := Open.Z (↑(a-1:ℕ)) (↑(a-j:ℕ))
lemma gS (hj : 1 ≤ j) (ha : j < a) :
  bt a j = ((a:ℝ)-j-1)/(((a:ℝ)-1)*(j+1)) := by
 rw [bt,Open.Z,Nat.cast_sub ha.le,Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one,
  show (a:ℝ)-1+2-(a-j)=j+1 by ring]
lemma cN (hj : 1 ≤ j) (ha : j < a) :
  0 ≤ bt a j ∧ bt a j < 1 := by
 have h1 : (1:ℝ) ≤ (↑(a-j:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ a-j)
 have h2 : (↑(a-j:ℕ):ℝ) ≤ (↑(a-1:ℕ):ℝ) := by exact_mod_cast (by omega : a-j ≤ a-1)
 exact ⟨Open.jq h1 h2,(Open.c3 h1 h2).trans_lt (by norm_num)⟩
lemma pV (ha : 2 ≤ a) (hd : a ≤ d) : 0 ≤ bw d a := by
 have h1 : (2:ℝ) ≤ a := by exact_mod_cast ha
 exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hd))
  (mul_nonneg (by positivity) (by linarith))
lemma gk (hj : 1 ≤ j) (ha : j < a) (hd : a ≤ d) :
  (bt d j - bt a j)/(2*((d:ℝ)-1)) = bw d a*(j:ℝ)/(j+1) := by
 have hp : (1:ℝ) < a := by exact_mod_cast (by omega : 1 < a)
 have hq : (1:ℝ) < d := by exact_mod_cast (by omega : 1 < d)
 have h1 := sub_pos.mpr hp
 have h2 := sub_pos.mpr hq
 rw [gS hj (by omega : j < d),gS hj ha,bw]
 field_simp
 ring
lemma um {x y : ℝ} (hx : 0 ≤ x) (hy : y < 1) (hh : x ≤ y) :
  (y-x)/2 ≤ Open.G y - Open.G x := by
 have hp := sub_pos.mpr (hh.trans_lt hy)
 have hm := (le_div_iff₀ hp).mpr (show (y-x)*(1-x) ≤ y-x by
  linarith only [mul_nonneg (sub_nonneg.mpr hh) hx])
 linarith only [hm.trans (Open.support hy (hh.trans_lt hy))]
lemma oX (hj : 1 ≤ j) (ha : j < a) (hd : a ≤ d) :
  bw d a*(j:ℝ)/(j+1) ≤
   (Open.G (↑(d-j:ℕ)*bt d j/((d:ℝ)-1)) -
    Open.G (↑(d-j:ℕ)*bt a j/((d:ℝ)-1)))/(↑(d-j:ℕ):ℝ) := by
 obtain ⟨ha0,ha1⟩ := cN hj ha
 obtain ⟨hd0,hd1⟩ := cN hj (by omega : j < d)
 have hn : (1:ℝ) ≤ (↑(d-j:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ d-j)
 have hn0 : (0:ℝ) < (↑(d-j:ℕ):ℝ) := by linarith
 have hn1 : (↑(d-j:ℕ):ℝ) ≤ (d:ℝ)-1 := by
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ d)]
  exact_mod_cast (by omega : d-j ≤ d-1)
 have hp : 0 < (d:ℝ)-1 := hn0.trans_le hn1
 have hdiff : bt a j ≤ bt d j := by
  have hx := pV (by omega : 2 ≤ a) hd
  have hz : 0 ≤ (bt d j - bt a j)/(2*((d:ℝ)-1)) := by
   rw [gk hj ha hd]
   positivity
  rw [le_div_iff₀ (by positivity),zero_mul] at hz
  exact sub_nonneg.mp hz
 have hu := (Open.dV hn hn1 hd0).trans_lt hd1
 have h := um (show 0 ≤ (↑(d-j:ℕ):ℝ)*bt a j/((d:ℝ)-1) by positivity) hu
  (by gcongr)
 rw [← gk hj ha hd,le_div_iff₀ hn0]
 refine le_trans (le_of_eq ?_) h
 field_simp
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {d a j : ℕ}
lemma mf (hj : 1 ≤ j) (ha : j < a) (hd : a ≤ d) :
  change a j - change d j + bw d a*(j:ℝ)/(j+1) ≤
   bH d j / (↑(d-j:ℕ):ℝ) + change a j -
   log (ay d (d-j) (bt a j)/H d)/(↑(d-j:ℕ):ℝ) := by
 obtain ⟨h1,h2⟩ := cN hj ha
 have hn : 1 ≤ d-j := by omega
 have h0 : (0:ℝ) < (↑(d-j:ℕ):ℝ) := by exact_mod_cast hn
 have hl := (eg hn (by omega : d-j < d) h1 h2).1
 have hh := Open.dD (D:=d-1) hn
 rw [show Open.Z (↑(d-1:ℕ)) (↑(d-j:ℕ)) = bt d j from rfl,
  ← cp d (by omega) hj,← d0 (by omega : 1 ≤ d) hj,
  Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at hh
 have hc := oX hj ha hd
 rw [sub_div] at hc
 linarith only [hc,hh,div_le_div_of_nonneg_right hl h0.le]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
lemma eY (hj : 1 ≤ j) (hv : deg G v = d)
  (hn : size G S v = d-j) (hi : i ∈ ak G S v)
  (hs : size G S i = deg G i-j) (hd : deg G i ≤ d) :
  change (deg G i) j - change d j + bw d (deg G i)*(j:ℝ)/(j+1) ≤
   term ah (deg G v) (size G S v)/size G S v + coeff G S i - aK G S v i := by
 have hp := size_pos hi
 have ha : j < deg G i := by omega
 have ho : ¬Full G S i := by unfold Full; omega
 rw [aK,hv,hn,b8 ho,aO (a:=deg G i-1) hi (by omega),hs,
  ← d0 (by omega : 1 ≤ deg G i) hj]
 exact mf hj ha hd
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
def share (G : SimpleGraph V) (S : Finset V) (v i : V) :=
 term ah (deg G v) (size G S v)/size G S v + coeff G S i - aK G S v i
lemma kP (he : af G) (hp : aI G p) (hv : v ∈ S)
  (hn : 0 < size G S v) :
  (∑ i ∈ ak G S v, share G S v i) ≤ bD G p S v := by
 have h0 : (size G S v:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
 simp only [share,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
  show (ak G S v).card = size G S v from rfl,mul_div_cancel₀ _ h0]
 linarith only [fC hp hv,k4 he S v]
namespace al
variable (h : al G S B W d)
include h
lemma hY (he : af G) (hp : aI G p) (hu : U ⊆ B) (hj : U.Nonempty)
  (hv : v ∈ B \ U) :
  (∑ i ∈ W, (Q d (U.card+1) (deg G i)-Q d U.card (deg G i))) ≤
    bD G p (S \ U) v := by
 have h1 := (mem_sdiff.mp hv).1
 have h2 := h.toBlock.bk h1
 have h3 := h.changes hu hv
 have h4 : v ∈ S \ U := mem_sdiff.mpr ⟨h.toBlock.sub h1,(mem_sdiff.mp hv).2⟩
 have hs : W ⊆ ak G (S \ U) v := by rw [h.after hu hv]; exact subset_union_right
 have hn : 0 < size G (S \ U) v :=
  lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 3) h.bA) (card_le_card hs)
 have hh := kP he hp h4 hn
 refine le_trans ?_ hh
 refine le_trans (b:=(∑ i ∈ W, share G (S \ U) v i)) (sum_le_sum ?_) ?_
 ·intro i hi
  obtain ⟨_,_,hl⟩ := h.aC he hi
  rw [pk,add_sub_cancel_left]
  exact eY (card_pos.mpr hj) h2 h3 (hs hi) (h.fA he hu hi)
   (hl.trans (Nat.sub_le _ _))
 ·apply sum_le_sum_of_subset_of_nonneg hs
  intro i hi ho
  have hi' := hi
  rw [h.after hu hv] at hi'
  have hm := (mem_erase.mp ((mem_union.mp hi').resolve_right ho)).2
  have hh' := h.toBlock.bk (mem_sdiff.mp hm).1
  have hb := eY (card_pos.mpr hj) h2 h3 hi
   ((h.changes hu hm).trans (by rw [hh'])) hh'.le
  rw [hh',all_eq] at hb
  exact hb
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
namespace al
variable (h : al G S B W d)
include h
lemma gJ (he : af G) (hp : aI G p) (hu : U ⊆ B) (hn : U.Nonempty) :
  -alpha d + (∑ i ∈ W, Q d U.card (deg G i)) ≤ aP G p S - aP G p (S \ U) := by
 induction U using Finset.induction_on with
 | empty => exact (not_nonempty_empty hn).elim
 | @insert v U hv ih =>
  obtain ⟨hv',hu'⟩ := insert_subset_iff.mp hu
  have hd : 1 ≤ d := by have := h.total; have := h.bA; omega
  have hs : S \ insert v U = (S \ U).erase v := by
   ext i
   simp only [mem_sdiff,mem_insert,mem_erase]
   tauto
  rw [hs,card_insert_of_notMem hv]
  by_cases h0 : U.Nonempty
  ·have h1 := ih hu' h0
   have h2 := h.hY he hp hu' h0 (mem_sdiff.mpr ⟨hv',hv⟩)
   rw [sum_sub_distrib,bD] at h2
   linarith only [h1,h2]
  ·rw [not_nonempty_iff_eq_empty.mp h0,card_empty,sdiff_empty]
   have h1 (i) (hi : i ∈ W) : Q d 1 (deg G i) = beta (deg G i)-beta d :=
    tO hd (by have := (h.aC he hi).2.1; have := card_pos.mpr h.members; omega)
   rw [Nat.zero_add,sum_congr rfl h1]
   exact h.iu he hp hv'
lemma remove (he : af G) (hp : aI G p) {t : ℕ}
  (ht : 1 ≤ t) (hu : t ≤ B.card)
  (hq : alpha d < ∑ i ∈ W, Q d t (deg G i)) : aU G p S := by
 obtain ⟨U,hU,hc⟩ := exists_subset_card_eq hu
 have hn : U.Nonempty := card_pos.mp (ht.trans_eq hc.symm)
 have hh := h.gJ he hp hU hn
 rw [hc] at hh
 have h1 : aP G p (S \ U) < aP G p S := by linarith only [hh,hq]
 have h2 : (S \ U).card < S.card := by
  rw [card_sdiff_of_subset (hU.trans h.toBlock.sub),hc]
  have := hu.trans (card_le_card h.toBlock.sub)
  omega
 exact ⟨_,h2,h1.le,fun _ => h1⟩
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
def bT (G : SimpleGraph V) (W : Finset V) (d : ℕ) :=
 ∑ i ∈ W, (d - deg G i)
namespace al
variable (h : al G S B W d)
include h
lemma fH (he : af G) : 2 * W.card ≤ bT G W d := by
 have hs := card_pos.mpr h.members
 have hn := h.bA
 have ht := h.total
 rw [bT,mul_comm,← smul_eq_mul,← sum_const]
 exact sum_le_sum fun i hi => by have := (h.aC he hi).2.2; omega
lemma mh (he : af G) : Even (bT G W d) := by
 apply Finset.even_sum
 intro i hi
 obtain ⟨m,hm⟩ := h.toBlock.even he
 obtain ⟨k,hk⟩ := he i
 exact ⟨m-k,by omega⟩
lemma l5 (he : af G) :
  (bT G W d:ℝ) = ∑ i ∈ W, ((d:ℝ)-deg G i) := by
 rw [bT,Nat.cast_sum]
 exact sum_congr rfl fun i hi => Nat.cast_sub ((h.aC he hi).2.2.trans (Nat.sub_le _ _))
lemma ku (he : af G) (hd : 20 ≤ d) (hh : d+3 < 3*B.card) :
  (bT G W d:ℝ) * b3 d W.card ≤
    (d:ℝ)^2 * ∑ i ∈ W, Q d B.card (deg G i) := by
 have hv := h.total
 have heq : (W.card:ℝ) + B.card = d+1 := by exact_mod_cast hv
 rw [h.l5 he,sum_mul,mul_sum]
 refine sum_le_sum fun i hi => ?_
 obtain ⟨_,ha,hu⟩ := h.aC he hi
 have ht := rJ (by omega : 7 ≤ B.card) ha hu (he i) (h.toBlock.even he) (by omega)
 rwa [show (d:ℝ)+1-B.card=W.card by linarith only [heq]] at ht
lemma mj (he : af G) (hp : aI G p)
  (hd : 20 ≤ d) (hh : d+3 < 3*B.card) (hr : 2*d < 3*bT G W d) :
  aU G p S := by
 have ht := h.total
 have hr' : 2*(d+1) ≤ 3*bT G W d := by
  obtain ⟨m,hm⟩ := h.mh he
  omega
 have hu := tw (show (20:ℝ) ≤ d by exact_mod_cast hd)
  (show 3*(W.card:ℝ) ≤ 2*d by exact_mod_cast (by omega : 3*W.card ≤ 2*d))
  (show 2*((d:ℝ)+1) ≤ 3*bT G W d by exact_mod_cast hr')
  (by exact_mod_cast h.fH he)
 have ha := (aq.eJ (by omega : 16 ≤ d) (h.toBlock.even he)).AV
 have hx : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
 apply h.remove he hp (by omega : 1 ≤ B.card) le_rfl
 apply lt_of_mul_lt_mul_left _ (sq_nonneg (d:ℝ))
 linarith only [hu,h.ku he hd hh,mul_lt_mul_of_pos_left ha hx]
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag
variable {d A B u e t : ℝ}
lemma qD (hd : 20 ≤ d) (ha : 1/4 < log d/2-A)
  (hb : log d/2+1/20 < B) (hu : 3/2*A < d*u) :
  0 < 3*B-A-4+5*u+2*((log d-153/100)/d) := by
 have hp : 0 < d := by linarith
 have h1 := (c2 hd).1
 have h2 := (c2 hd).2
 have hh : 399/100*d-20 < log d*d := by
  have ht := mul_lt_mul_of_pos_right h2 hp
  rwa [sub_mul,div_mul_cancel₀ _ hp.ne'] at ht
 have hx := mul_lt_mul_of_pos_right hb hp
 have hy := mul_lt_mul_of_pos_right ha (show 0 < d-15/2 by linarith)
 field_simp
 linarith only [hh,hx,hy,hu,hd,h1]
lemma n9 (hd : 20 ≤ d) (ha : 1/4 < log d/2-A)
  (hb : log d/2+1/20 < B) (hu : 3/2*A < d*u) (h0 : 0 ≤ u)
  (he : 2 ≤ e) (ht : 2*e+1 ≤ t) :
  0 < -A+e*(1/2+(log d-153/100)/d-B)+t*(B+u-1) := by
 have hp : 0 < d := by linarith
 have h1 := (c2 hd).1
 have hh : 0 < B+u-1 := by linarith
 have hx : 0 < B-3/2+2*u+(log d-153/100)/d := by
  have : 0 < (log d-153/100)/d := div_pos (by linarith) hp
  linarith
 linarith only [qD hd ha hb hu,mul_le_mul_of_nonneg_right he hx.le,
  mul_le_mul_of_nonneg_right ht hh.le]
lemma lv {d : ℕ} (hd : 20 ≤ d) (he : Even d)
  (he' : 2 ≤ e) (ht : 2*e+1 ≤ t) :
  0 < -(d:ℝ)*alpha d + e*(1/2+(log d-153/100)/d-d*beta d)
   + t*(d*beta d+d*f2 d-1) := by
 have hh := aq.eJ (by omega : 16 ≤ d) he
 have hd' : (20:ℝ) ≤ d := by exact_mod_cast hd
 have hb := (aq.e8 hd' hh.AV hh.lower).1
 rw [neg_mul]
 exact n9 hd' hh.AV hb (by
  rw [← mul_assoc (d:ℝ) (d:ℝ),← pow_two]
  exact (cu (by omega : 4 ≤ d) he).diff)
  (mul_nonneg (by positivity) ((cu (by omega : 4 ≤ d) he).nonneg (by omega)).2.le)
  he' ht
end ab.aj
namespace ab.Angle
open Real
def eQ (x : ℝ) := rad (1/2) x
lemma n6 (x : ℝ) : eQ x ^ 2 = sin x ^ 2 + 1/2*cos x ^ 2 := sq_sqrt (by positivity)
lemma i6 (x : ℝ) : 0 < eQ x := by
 apply sqrt_pos.mpr
 nlinarith [sin_sq_add_cos_sq x,sq_nonneg (sin x)]
lemma nA : Continuous eQ := bl _
lemma qk (x : ℝ) : HasDerivAt eQ (sin x*cos x/(2*eQ x)) x := by
 have h : 0 < sin x^2+1/2*cos x^2 := by rw [← n6]; exact pow_pos (i6 _) _
 have hv := (((hasDerivAt_sin x).pow 2).add
  (((hasDerivAt_cos x).pow 2).const_mul (1/2))).sqrt h.ne'
 convert! hv using 1
 unfold eQ rad
 simp only [Pi.add_apply,Pi.pow_apply]
 ring
def oY (t : ℕ) (x : ℝ) :=
 (cos x ^ 2 - sin x ^ 2)*eQ x ^ t +
   (t:ℝ)*(sin x*cos x)^2*eQ x ^ t/(2*eQ x^2)
lemma k5 (t : ℕ) : Continuous (oY t) := by
 have h := nA
 unfold oY
 fun_prop (disch:= intro x; have := i6 x; positivity)
lemma kn (t : ℕ) : mean (oY t) = 0 := by
 let f := fun x => sin x*cos x*eQ x^t
 have hh := k5 t
 have hv : ∀ x ∈ Set.uIcc 0 π, HasDerivAt f (oY t x) x := by
  intro x _
  have h := ((hasDerivAt_sin x).mul (hasDerivAt_cos x)).mul ((qk x).pow t)
  unfold f oY
  convert! h using 1
  simp only [Pi.pow_apply,Pi.mul_apply]
  have hr := i6 x
  cases t with
  | zero => simp; ring
  | succ n =>
   rw [Nat.add_sub_cancel,pow_succ]
   field_simp
   ring
 rw [mean,intervalIntegral.integral_eq_sub_of_hasDerivAt hv (hh.intervalIntegrable _ _)]
 simp [f]
lemma ph (t : ℕ) (x : ℝ) :
  oY t x ≤ (2*((t:ℝ)+4))*(eQ x ^ t - eQ x ^ (t+1))-eQ x^t := by
 have hp := i6 x
 have hr : (sin x*cos x)^2 ≤ eQ x^2*cos x^2 := by
  rw [mul_pow,n6]
  nlinarith [sq_nonneg (cos x^2)]
 have h1 : cos x^2 ≤ 4*(1-eQ x) := by
  nlinarith [n6 x,sin_sq_add_cos_sq x,sq_nonneg (1-eQ x)]
 have h2 : (t:ℝ)*(sin x*cos x)^2*eQ x ^ t/(2*eQ x^2) ≤
   (t:ℝ)/2*cos x^2*eQ x^t := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (t:ℝ)*eQ x^t)]
 rw [oY,pow_succ (eQ x) t]
 linarith only [h2,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2+(t:ℝ)/2)*eQ x^t),
  congrArg (fun a => a*eQ x^t) (sin_sq_add_cos_sq x)]
end ab.Angle
namespace ab.Angle
open Real Binomial Finset
lemma pP (t : ℕ) : ay t t (1/2) = mean (fun x => eQ x^t) := by
 simp [← fN,eW,eQ,one]
lemma qs (t : ℕ) :
  ay t t (1/2) ≤
  2*((t:ℝ)+4)*(ay t t (1/2) - ay (t+1) (t+1) (1/2)) := by
 have hc := nA
 have hl := bu (k5 t) (by fun_prop) (fun x _ => ph t x)
 rw [kn,jM (by fun_prop) (by fun_prop), ba,
  jM (by fun_prop) (by fun_prop)] at hl
 rw [pP,pP]
 exact sub_nonneg.mp hl
lemma qP {t : ℕ} (ht : 2 ≤ t) :
  (log (3*((t:ℝ)+1))-log (3*(t:ℝ)))/6 ≤ W (t+1) (1/2)-W t (1/2) := by
 have h : 2 ≤ (t:ℝ) := by exact_mod_cast ht
 have hp : 0 < (t:ℝ) := by linarith
 have ht' := cR.tangent (by positivity : 0 < 3*((t:ℝ)+1)) (by positivity : 0 < 3*(t:ℝ))
 have hn := bc (le_refl t) (by norm_num : (0:ℝ) ≤ 1/2)
 have hm := bc (le_refl (t+1)) (by norm_num : (0:ℝ) ≤ 1/2)
 rw [W,W,neg_sub_neg]
 calc
  _ ≤ (3*((t:ℝ)+1)-3*t)/(3*t)/6 := by gcongr
  _ ≤ 1/(2*((t:ℝ)+4)) := by field_simp; linarith
  _ ≤ _ := by
   refine le_trans ?_ (cR.support hn hm)
   rw [div_le_div_iff₀ (by positivity) hn]
   linarith only [qs t]
lemma qC : W 6 (1/2) = log (128/63) := by
 have he : ay 6 6 (1/2) = ((128:ℝ)/63)⁻¹ := by
  rw [bX 3 (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num [bS,sum_range_succ,coeff,sn,Nat.centralBinom,Nat.choose]
 rw [W,he,log_inv,neg_neg]
lemma pv {t : ℕ} (ht : 6 ≤ t) :
  log (3*(t:ℝ))/6 + Wallis.C/3 < W t (1/2) := by
 induction t,ht using Nat.le_induction with
 | base =>
  rw [qC,Nat.cast_ofNat,show (3:ℝ)*6=18 by norm_num]
  have hl := log_le_log (by norm_num : (0:ℝ) < 2)
   (by norm_num : (2:ℝ) ≤ 128/63)
  linarith [cR.jJ.2,cR.b0.2,log_two_gt_d9]
 | succ t ht ih =>
  rw [Nat.cast_succ]
  linarith only [ih,qP (by omega : 2 ≤ t)]
end ab.Angle
namespace ab.Angle
open Real ag Wallis
lemma ub (x : ℝ) : W 0 x = 0 := by
 rw [W,← fN,eW]
 simp only [one,pow_zero,mul_one,c0,log_one,neg_zero]
lemma sy {a b i : ℕ} {x p q : ℝ} (hx : 0 ≤ x)
  (ha : p+a*q ≤ W a x) (hb : p+b*q ≤ W b x)
  (hl : a ≤ i) (hr : i ≤ b) : p+i*q ≤ W i x := by
 by_contra! h
 let k := (p+i*q-W i x)/2
 have h1 : 0 < k := by unfold k; linarith
 have h2 := f3 (p:=p-k) (q:=q) hx
  (by linarith : p-k+a*q < W a x) (by linarith : p-k+b*q < W b x) hl hr
 unfold k at h2
 linarith
lemma f5 {v u : ℝ} (hu : 18 ≤ u) (hv : u ≤ v) :
  (log v/2+C)/v ≤ (log u/2+C)/u := by
 have hp : 0 < u := by linarith
 have hq : 0 < v := by linarith
 have h0 : 1/2 ≤ log u/2+C := by linarith [(cR.c9 hu).1,cR.b0.1]
 have hh := (le_div_iff₀ hp).mp (cR.tangent hq hp)
 rw [div_le_div_iff₀ hq hp]
 linarith only [hh,mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hv)]
lemma nS {t d : ℕ} (hd : 18 ≤ d) (he : Even d)
  (ht : 6 ≤ t) (hb : 3*t ≤ d) : t*beta d < W t (1/2) := by
 have h : 18 ≤ 3*(t:ℝ) := by exact_mod_cast (by omega : 18 ≤ 3*t)
 have hp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
 have hq : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
 have hb' : 3*(t:ℝ) ≤ d := by exact_mod_cast hb
 have hu : beta d < (log d/2+C)/d :=
  (lt_div_iff₀ hq).mpr (by linarith [aq.lq hd he])
 calc
  _ < (t:ℝ)*((log (3*t)/2+C)/(3*t)) :=
   mul_lt_mul_of_pos_left (hu.trans_le (f5 h hb')) hp
  _ = log (3*(t:ℝ))/6 + C/3 := by field_simp; ring
  _ < _ := pv ht
lemma hK {t d : ℕ} (hd : 18 ≤ d) (he : Even d) (hb : 3*t ≤ d) :
  t*beta d ≤ W t (1/2) := by
 rcases le_total 6 t with h|h
 ·exact (nS hd he h hb).le
 ·have hh := nS hd he (le_refl 6) (by omega)
  have h0 := sy (a:=0) (b:=6) (p:=0) (q:=beta d)
   (by norm_num : (0:ℝ) ≤ 1/2) (by simp [ub]) (by simpa using hh.le) (Nat.zero_le t) h
  simpa only [zero_add] using h0
lemma ux {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (t : ℕ) : W t y ≤ W t x := by
 rw [W,W]
 apply neg_le_neg
 apply log_le_log (bc le_rfl hx)
 rw [← fN,← fN]
 have hx1 := bl x
 have hy1 := bl y
 apply bu (by unfold one; fun_prop) (by unfold one; fun_prop)
 intro s _
 unfold rad one
 gcongr
lemma je {d t B s : ℕ} (hd : 18 ≤ d) (he : Even d) (ht : 3*t ≤ d)
  (hs : 1 ≤ s) (hb : s ≤ B) : t*beta d ≤ W t (Open.Z B s) := by
 have h0 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
 have h1 : (s:ℝ) ≤ B := by exact_mod_cast hb
 exact (hK hd he ht).trans (ux (Open.jq h0 h1) (Open.c3 h0 h1) _)
end ab.Angle
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
lemma gI (he : af G) (hf : Full G S v)
  (hd : 18 ≤ d) (he' : Even d) (ht : 3*(an G S v).card ≤ d) :
  bd G S v + log (H (deg G v)) ≤ -((an G S v).card*beta d) := by
 rcases (an G S v).eq_empty_or_nonempty with hh|hh
 ·have hc := bY he hf
   (fun _ hi => aZ hi (by simp [hh]))
  simpa only [hh,card_empty,Nat.cast_zero,zero_mul,neg_zero] using hc
 have hc := de he (a9 G S v) (fun _ hi hm => aZ hi hm) hh
 rw [show size G S v = deg G v from hf,Nat.sub_self,zero_add] at hc
 have ht' : (0:ℝ) < (an G S v).card := by exact_mod_cast card_pos.mpr hh
 refine hc.trans ((div_le_iff₀ ht').mpr ?_)
 rw [mul_comm,← nsmul_eq_mul,← sum_const]
 apply sum_le_sum
 intro i hi
 obtain ⟨h1,h2⟩ := aG.mp hi
 have h3 := cK h2
 have h4 := size_pos h1
 rw [aO (a:=deg G i-1) h1 (by omega)]
 have hh' := je hd he' ht h4 (by omega : size G S i ≤ deg G i-1)
 rw [W] at hh'
 linarith only [hh']
lemma q9 (he : af G) (hp : aI G p)
  (hv : v ∈ S) (hf : Full G S v) (hd : 18 ≤ d) (he' : Even d)
  (ht : 3*(an G S v).card ≤ d) (hb : ∀ i ∈ S, size G S i ≤ d) :
  kt (deg G v) + deg G v * beta d ≤ bD G p S v := by
 have hh := fC hp hv
 rw [term,if_pos (show size G S v = deg G v from hf),ah,aq.eU (he v),
  ik] at hh
 have hc := gI he hf hd he' ht
 have hu : (cE G S v).card * beta d ≤ ∑ i ∈ cE G S v, coeff G S i := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨h1,h2⟩ := eK.mp hi
  rw [b7 h2]
  exact dI (aA he h1)
   (le_trans (le_of_eq (Eq.symm h2)) (hb _ (au.mp h1).2.1)) (he i) he'
 have hn := sum_nonneg (s:=an G S v) (f:=coeff G S)
  (fun _ hi => d5 (aG.mp hi).1 (aG.mp hi).2)
 have hx : ((an G S v).card:ℝ) + (cE G S v).card = deg G v := by
  exact_mod_cast (jm G S v).trans hf
 linarith only [hh,hc,hu,hn,congrArg (fun x : ℝ => x * beta d) hx]
end ab.aj
namespace ab.Angle
open Real Finset
open scoped Classical
open Wallis ag
variable {d a t : ℕ}
lemma sP (ha : 1 ≤ a) (hd : a ≤ d) : mP a ≤ mP d := by
 rcases hd.eq_or_lt with rfl | hx
 ·exact le_rfl
 have hp : (1:ℝ) ≤ a := by exact_mod_cast ha
 have hp' : 0 < (a:ℝ) := by linarith
 have hu : (a:ℝ)+1 ≤ d := by exact_mod_cast hx
 have hh := (mw ha).2
 have hv := (mw (by omega : 1 ≤ d)).1
 rw [err] at hh hv
 have he : 1/(24*(a:ℝ)^3)+1/(4*((a:ℝ)+1)) ≤ 1/(4*(a:ℝ)) := by
  field_simp
  linarith only [sq_nonneg ((a:ℝ)-1),hp]
 have hq : 1/(4*(d:ℝ)) ≤ 1/(4*((a:ℝ)+1)) := by gcongr
 linarith only [he,hq,hh,hv]
lemma o9 (ha : 1 ≤ a) (hd : a ≤ d) (ht : 2*d ≤ 3*a) :
  (d:ℝ)*(log (H a)-log (H d)) ≤ 5*((d:ℝ)-a)/8 := by
 have hp : 0 < (a:ℝ) := by exact_mod_cast ha
 have hu : (a:ℝ) ≤ d := by exact_mod_cast hd
 have hv : 0 < (d:ℝ) := hp.trans_le hu
 have hx : 2*(d:ℝ) ≤ 3*a := by exact_mod_cast ht
 have hh := sP ha hd
 simp only [mP] at hh
 have hm := aM.dH ((one_le_div hp).mpr hu)
 rw [log_div hv.ne' hp.ne'] at hm
 calc
  _ ≤ (d:ℝ) * ((d/a-1/(d/a))/4) := by
   apply mul_le_mul_of_nonneg_left _ hv.le
   linarith only [hh,hm]
  _ ≤ _ := by
   field_simp
   linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)]
lemma pd (hd : 20 ≤ d) (ht : 3*t ≤ d) :
  (d:ℝ)*(log (H (d-t))-log (H d)) ≤ 5*(t:ℝ)/8 := by
 have hh := o9 (by omega : 1 ≤ d-t) (Nat.sub_le d t) (by omega)
 rwa [Nat.cast_sub (by omega : t ≤ d),sub_sub_cancel] at hh
lemma n4 (ha : 1 ≤ a) (hd : a ≤ d) (he : Even a) (he' : Even d) :
  ((d:ℝ)-a)/2 ≤ (d:ℝ)*(log (H a)-log (H d)) := by
 suffices hs : ∀ b, a ≤ b → b ≤ d → Even b →
   ((b:ℝ)-a)/2 ≤ (d:ℝ)*(log (H a)-log (H b)) from hs d hd le_rfl he'
 intro b
 induction b using Nat.strong_induction_on with
 | h b ih =>
  intro hb hu he''
  by_cases hl : a = b
  ·simp [hl]
  have hs : a ≤ b-2 ∧ 4 ≤ b := by
   obtain ⟨m,hm⟩ := he
   obtain ⟨j,hj⟩ := he''
   omega
  have ht := ih (b-2) (by omega) hs.1 (by omega) (bj (by omega : 4 ≤ b) he'').2
  obtain ⟨u,rfl⟩ : ∃ u, b = u+2 := ⟨b-2,by omega⟩
  rw [Nat.add_sub_cancel] at ht
  rw [fj,log_mul (by positivity) (cA _).ne',log_div (by positivity) (by positivity)]
  push_cast
  have hg := (div_le_iff₀ (by positivity : 0 < (u:ℝ)+2)).mp
   (cR.support (by positivity : 0 < (u:ℝ)+2) (by positivity : 0 < (u:ℝ)+1))
  have hz : (u:ℝ)+2 ≤ d := by exact_mod_cast hu
  have h0 : log ((u:ℝ)+1) ≤ log (u+2:ℝ) := log_le_log (by positivity) (by linarith)
  linarith only [ht,hg,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h0)]
end ab.Angle
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {a t : ℕ}
lemma jW (ha : 6 ≤ a) (hd : a ≤ d) (he : Even a) (he' : Even d) :
  ((d:ℝ)-a)*(1/2+(log d-153/100)/d) ≤ (d:ℝ)*(kt a-kt d) := by
 have hh := iD ha he hd he'
 rw [ah,ah,aq.eU he,aq.eU he'] at hh
 have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
 have h1 := n4 (by omega : 1 ≤ a) hd he he'
 apply le_of_mul_le_mul_left _ hp
 rw [mul_add ((d:ℝ)-a),← mul_div_assoc _ _ (d:ℝ),mul_add,mul_div_cancel₀ _ hp.ne']
 linarith only [hh,mul_le_mul_of_nonneg_left h1 hp.le]
lemma kw (he : af G) (hp : aI G p)
  (hv : v ∈ S) (hf : Full G S v) (hd : 20 ≤ d) (he' : Even d)
  (ha : 6 ≤ deg G v) (ht : 3*(an G S v).card ≤ d)
  (hb : ∀ i ∈ S, size G S i ≤ d) :
  -(d:ℝ)*alpha d + ((d:ℝ)-deg G v)*(1/2+(log d-153/100)/d-d*beta d) ≤
    d*bD G p S v := by
 have h0 := q9 he hp hv hf (by omega : 18 ≤ d) he' ht hb
 have h1 := jW ha (le_trans (le_of_eq (Eq.symm hf)) (hb _ hv)) (he v) he'
 rw [alpha]
 linarith only [h1,mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α:=ℝ) d)]
lemma fW.outer (h : fW G S v d t) (he : af G)
  (hp : aI G p) (hd : 20 ≤ d) (ht : 3*t ≤ d) :
  t*(d*beta d+d*f2 d-1) ≤ d*bD G p S v := by
 have hh := h.raw he hp (by omega)
 have h1 := pd hd ht
 have h2 : (d:ℝ)*ao d ≤ 3/8 := by
  linarith only [(aq.d8 (by omega : 18 ≤ d)).2]
 rw [f2]
 linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d),
  h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) t)]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
 {i j u v : V} {X Y Z D : eH V} {d m c : ℕ}
namespace al
variable (h : al G S B W d)
include h
lemma ui : B ∪ W ⊆ S := union_subset h.toBlock.sub h.gC
lemma order : (B ∪ W).card = d+1 := by
 rw [card_union_of_disjoint h.sep,add_comm,h.total]
lemma rn (he : af G) (hi : i ∈ B ∪ W) : Full G S i :=
 (mem_union.mp hi).elim (h.full i) (fun hi => (h.aC he hi).1)
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
def fu (G : SimpleGraph V) (B W : Finset V) (i : V) := cS G i \ (B ∪ W)
def dr (G : SimpleGraph V) (W : Finset V) (i : V) := W.erase i \ cS G i
namespace al
variable (h : al G S B W d)
include h
lemma te (hi : i ∈ W) :
  (B ∪ W) \ cS G i = insert i (dr G W i) := by
 ext j
 by_cases he : j = i
 ·subst j
  simp [hi]
 have hb : j ∈ B → j ∈ cS G i := fun hj => h.sub hi hj
 simp only [mem_sdiff,mem_union,mem_insert,he,dr,mem_erase]
 tauto
lemma jy (hi : i ∈ W) :
  (dr G W i).card + deg G i = d + (fu G B W i).card := by
 have h1 := card_sdiff_add_card_inter (B ∪ W) (cS G i)
 have h2 := card_sdiff_add_card_inter (cS G i) (B ∪ W)
 rw [h.te hi,card_insert_of_notMem (by simp [dr]),h.order] at h1
 rw [inter_comm (cS G i),← deg,← fu] at h2
 omega
lemma open_subset (he : af G) :
  an G S i ⊆ fu G B W i := by
 intro j hj
 obtain ⟨h1,h2⟩ := aG.mp hj
 exact mem_sdiff.mpr ⟨en G S i h1,fun ht => h2 (h.rn he ht)⟩
lemma jI (hv : v ∈ B) (hi : i ∈ W) :
  cE G (S.erase i) v = dr G W i := by
 have hv' := h.dO hv hi
 ext j
 rw [eK,bn (bx.mp hv'),mem_erase,dr,mem_sdiff,mem_erase]
 constructor
 ·rintro ⟨⟨hne,hj⟩,hf⟩
  have hu : j ∉ cS G i := by
   intro hj'
   have h0 := au.mpr
    ⟨h.gC hi,(au.mp hj).2.1,aV.mp hj'⟩
   exact (dE (h.toBlock.clean hv j hj).1 h0).1 hf
  rw [h.f6 hv] at hj
  exact ⟨⟨hne,(mem_union.mp hj).resolve_left (fun hb => hu (h.sub hi (mem_erase.mp hb).2))⟩,
   hu⟩
 ·rintro ⟨⟨hne,hj⟩,hout⟩
  have hn : j ∉ ak G S i := fun hh => hout (en _ _ _ hh)
  have hh := h.dO hv hj
  exact ⟨⟨hne,hh⟩,Eq.trans (cr hne hn) (h.toBlock.clean hv _ hh).1⟩
lemma og (he : af G) (hv : v ∈ B) (hi : i ∈ W) :
  fW G (S.erase i) v d (dr G W i).card := by
 have hh := bx.mp (h.dO hv hi)
 refine ⟨mem_erase.mpr ⟨(au.mp hh).2.2.ne',h.toBlock.sub hv⟩,h.toBlock.bk hv,
  ?_,?_,?_,?_⟩
 ·rw [size_drop hh,(h.kj _ hv).2]
  have := h.total
  have := h.bA
  omega
 ·rw [h.jI hv hi]
 ·intro j hj
  rw [h.jI hv hi] at hj
  exact (h.aC he (mem_erase.mp (mem_sdiff.mp hj).1).2).2.2
 ·intro j hj
  obtain ⟨hm,hf⟩ := aG.mp hj
  rw [bn hh] at hm
  exact (cK hf).trans_le ((h.toBlock.clean hv _ (mem_erase.mp hm).2).2.trans_eq (h.toBlock.bk hv))
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
namespace al
variable (h : al G S B W d)
include h
lemma qn (he : af G) (hi : i ∈ W) (hk : 3*W.card ≤ d) :
  3*(dr G W i).card ≤ d ∧ 3*(an G S i).card ≤ d := by
 have hh := h.jy hi
 have hm : dr G W i ⊆ W := sdiff_subset.trans (erase_subset _ _)
 have h1 := card_le_card hm
 have h2 := (h.aC he hi).2.2
 have h3 := card_le_card (h.open_subset (i:=i) he)
 omega
lemma o4 (he : af G) (hp : aI G p)
  (hd : 20 ≤ d) (hb : ∀ i ∈ S, size G S i ≤ d) (hk : 3*W.card ≤ d)
  (hi : i ∈ W) (ho : d-deg G i < (fu G B W i).card) : aU G p S := by
 obtain ⟨v,hv⟩ := h.members
 have he' := h.toBlock.even he
 have hh := h.jy hi
 have hn := h.total
 obtain ⟨h1,h2⟩ := h.qn he hi hk
 obtain ⟨hf,ha,hu⟩ := h.aC he hi
 have h3 := kw he hp (h.gC hi) hf hd he' (by omega) h2 hb
 have h4 := (h.og he hv hi).outer he hp hd h1
 have ht : (2:ℝ)*((d:ℝ)-deg G i)+1 ≤ (dr G W i).card := by
  have h0 : 2*d+1 ≤ (dr G W i).card + 2*deg G i := by omega
  have hc : 2*(d:ℝ)+1 ≤ (dr G W i).card + 2*deg G i := by exact_mod_cast h0
  linarith only [hc]
 have hl : (2:ℝ) ≤ (d:ℝ)-deg G i := by
  rw [le_sub_iff_add_le]
  exact_mod_cast (by omega : 2+deg G i ≤ d)
 have h5 := lv hd he' hl ht
 apply dc (v:=v) (h.gC hi)
 apply pos_of_mul_pos_right _ (Nat.cast_nonneg (α:=ℝ) d)
 rw [mul_add]
 exact h5.trans_le (add_le_add h3 h4)
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {d a j : ℕ}
lemma tl {x y : ℝ} (hx : 1/3 ≤ x) (hy : y < 1) (hh : x ≤ y) :
  3*(y-x)/4 ≤ Open.G y - Open.G x := by
 have hp := sub_pos.mpr (hh.trans_lt hy)
 have hm := (le_div_iff₀ hp).mpr (show 3*(y-x)/2*(1-x) ≤ y-x by
  linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hx)])
 linarith only [hm.trans (Open.support hy (hh.trans_lt hy))]
lemma rA (ha : 4 ≤ a) (hd : a ≤ d) :
  bw d a/2+bw d a/4 ≤
   (Open.G (↑(d-1:ℕ)*bt d 1/((d:ℝ)-1)) -
    Open.G (↑(d-1:ℕ)*bt a 1/((d:ℝ)-1)))/(↑(d-1:ℕ):ℝ) := by
 have h1 : (4:ℝ) ≤ a := by exact_mod_cast ha
 have h2 : (a:ℝ) ≤ d := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) - 1 := by linarith
 have hf : 1/3 ≤ bt a 1 := by
  rw [gS le_rfl (by omega),Nat.cast_one,le_div_iff₀ (by
   have : 0 < (a:ℝ)-1 := by linarith
   positivity)]
  linarith
 have hx := gk (by decide : 1 ≤ 1) (by omega : 1 < a) hd
 rw [Nat.cast_one,mul_one,show (1:ℝ)+1=2 by norm_num,div_eq_div_iff
  (by positivity) (by norm_num)] at hx
 have hb : bt d 1-bt a 1 = bw d a * ((d:ℝ)-1) := by linarith only [hx]
 have hh := tl hf (cN le_rfl (by omega : 1 < d)).2
  (sub_nonneg.mp (hb.symm ▸ mul_nonneg (pV (by omega : 2 ≤ a) hd) hp.le))
 rw [hb] at hh
 rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,mul_div_cancel_left₀ _ hp.ne',
  mul_div_cancel_left₀ _ hp.ne',le_div_iff₀ hp]
 linarith only [hh]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {d a j : ℕ}
lemma gT (hj : 1 ≤ j) (hj1 : j = 1) (ha : j < a) (hm : 4 ≤ a) (hd : a ≤ d) :
  change a j - change d j + bw d a*(j:ℝ)/(j+1) + bw d a/4 ≤
   bH d j / (↑(d-j:ℕ):ℝ) + change a j -
   log (ay d (d-j) (bt a j)/H d)/(↑(d-j:ℕ):ℝ) := by
 obtain ⟨h1,h2⟩ := cN hj ha
 have hn : 1 ≤ d-j := by omega
 have h0 : (0:ℝ) < (↑(d-j:ℕ):ℝ) := by exact_mod_cast hn
 have hl := (eg hn (by omega : d-j < d) h1 h2).1
 have hh := Open.dD (D:=d-1) hn
 rw [show Open.Z (↑(d-1:ℕ)) (↑(d-j:ℕ)) = bt d j from rfl,
  ← cp d (by omega) hj,← d0 (by omega : 1 ≤ d) hj,
  Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at hh
 have hc := rA hm hd
 subst j
 simp only [Nat.cast_one,mul_one,show (1:ℝ)+1=2 by norm_num]
 rw [sub_div] at hc
 linarith only [hc,hh,div_le_div_of_nonneg_right hl h0.le]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
lemma iP (hj : 1 ≤ j) (hj1 : j = 1) (hm : 4 ≤ deg G i) (hv : deg G v = d)
  (hn : size G S v = d-j) (hi : i ∈ ak G S v)
  (hs : size G S i = deg G i-j) (hd : deg G i ≤ d) :
  change (deg G i) j - change d j + bw d (deg G i)*(j:ℝ)/(j+1) + bw d (deg G i)/4 ≤
   term ah (deg G v) (size G S v)/size G S v + coeff G S i - aK G S v i := by
 have hp := size_pos hi
 have ha : j < deg G i := by omega
 have ho : ¬Full G S i := by unfold Full; omega
 rw [aK,hv,hn,b8 ho,aO (a:=deg G i-1) hi (by omega),hs,
  ← d0 (by omega : 1 ≤ deg G i) hj]
 exact gT hj hj1 ha hm hd
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
def fa (d t a : ℕ) := Q d t a + if 2 ≤ t then bw d a/4 else 0
namespace al
variable (h : al G S B W d)
include h
lemma ey (he : af G) (hp : aI G p) (hu : U ⊆ B) (hj : U.Nonempty)
  (hv : v ∈ B \ U) (hc : U.card = 1) (hl : 4 ≤ B.card) :
  (∑ i ∈ W, (fa d (U.card+1) (deg G i)-fa d U.card (deg G i))) ≤
    bD G p (S \ U) v := by
 have h1 := (mem_sdiff.mp hv).1
 have h2 := h.toBlock.bk h1
 have h3 := h.changes hu hv
 have h4 : v ∈ S \ U := mem_sdiff.mpr ⟨h.toBlock.sub h1,(mem_sdiff.mp hv).2⟩
 have hs : W ⊆ ak G (S \ U) v := by rw [h.after hu hv]; exact subset_union_right
 have hn : 0 < size G (S \ U) v :=
  lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 3) h.bA) (card_le_card hs)
 have hh := kP he hp h4 hn
 refine le_trans ?_ hh
 refine le_trans (b:=(∑ i ∈ W, share G (S \ U) v i)) (sum_le_sum ?_) ?_
 ·intro i hi
  obtain ⟨_,ha,hb⟩ := h.aC he hi
  rw [fa,fa,if_pos (by omega : 2 ≤ U.card+1),if_neg (by omega : ¬ 2 ≤ U.card),
   add_zero,pk,add_assoc,add_sub_cancel_left]
  exact iP (card_pos.mpr hj) hc (hl.trans ha) h2 h3 (hs hi) (h.fA he hu hi)
   (hb.trans (Nat.sub_le _ _))
 ·apply sum_le_sum_of_subset_of_nonneg hs
  intro i hi ho
  have hi' := hi
  rw [h.after hu hv] at hi'
  have hm := (mem_erase.mp ((mem_union.mp hi').resolve_right ho)).2
  have hh' := h.toBlock.bk (mem_sdiff.mp hm).1
  have hb := eY (card_pos.mpr hj) h2 h3 hi
   ((h.changes hu hm).trans (by rw [hh'])) hh'.le
  rw [hh',all_eq] at hb
  exact hb
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
namespace al
variable (h : al G S B W d)
include h
lemma jZ (he : af G) (hp : aI G p) (hu : U ⊆ B) (hj : U.Nonempty)
  (hv : v ∈ B \ U) (hl : 4 ≤ B.card) :
  (∑ i ∈ W, (fa d (U.card+1) (deg G i)-fa d U.card (deg G i))) ≤
    bD G p (S \ U) v := by
 by_cases hc : U.card = 1
 ·exact h.ey he hp hu hj hv hc hl
 have hc' : 2 ≤ U.card := by have := card_pos.mpr hj; omega
 simp only [fa,if_pos hc',if_pos (by omega : 2 ≤ U.card+1),add_sub_add_right_eq_sub]
 exact h.hY he hp hu hj hv
lemma g3 (he : af G) (hp : aI G p) (hl : 4 ≤ B.card)
   (hu : U ⊆ B) (hn : U.Nonempty) :
  -alpha d + (∑ i ∈ W, fa d U.card (deg G i)) ≤ aP G p S - aP G p (S \ U) := by
 induction U using Finset.induction_on with
 | empty => exact (not_nonempty_empty hn).elim
 | @insert v U hv ih =>
  obtain ⟨hv',hu'⟩ := insert_subset_iff.mp hu
  have hd : 1 ≤ d := by have := h.total; have := h.bA; omega
  have hs : S \ insert v U = (S \ U).erase v := by
   ext i
   simp only [mem_sdiff,mem_insert,mem_erase]
   tauto
  rw [hs,card_insert_of_notMem hv]
  by_cases h0 : U.Nonempty
  ·have h1 := ih hu' h0
   have h2 := h.jZ he hp hu' h0 (mem_sdiff.mpr ⟨hv',hv⟩) hl
   rw [sum_sub_distrib,bD] at h2
   linarith only [h1,h2]
  ·rw [not_nonempty_iff_eq_empty.mp h0,card_empty,sdiff_empty]
   have h1 (i) (hi : i ∈ W) : fa d 1 (deg G i) = beta (deg G i)-beta d :=
    by simpa [fa] using tO (a:=deg G i) hd
           (by have := (h.aC he hi).2.1; have := card_pos.mpr h.members; omega)
   rw [Nat.zero_add,sum_congr rfl h1]
   exact h.iu he hp hv'
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
def bU (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) (i : V) :=
 if i ∈ S ∧ Full G S i then p (deg G i) - ah (deg G i) else 0
lemma kN (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :
  aP G p S - aP G ah S = ∑ i, bU G p S i := by
 rw [aP,aP,sub_sub_sub_cancel_right,dK,dK,← sum_sub_distrib]
 rw [← sum_subset (subset_univ S) (f:=bU G p S)
  (fun i _ hi => by simp [bU,hi])]
 refine sum_congr rfl fun i hi => ?_
 by_cases h : size G S i = deg G i <;> simp [term,bU,Full,h,hi]
namespace al
variable (h : al G S B W d)
include h
lemma eP (he : af G) (hu : U ⊆ B) (hn : U.Nonempty)
  (p : ℕ → ℝ) :
  aP G p S - aP G p (S \ U) =
   aP G ah S - aP G ah (S \ U) +
    B.card * (p d - ah d) +
    ∑ i ∈ W, (p (deg G i) - ah (deg G i)) := by
 have hx : 0 < U.card := card_pos.mpr hn
 have hl := card_le_card hu
 have hd : 0 < d := by have := h.total; have := h.bA; omega
 have h1 (i) (hi : i ∈ B) :
   bU G p S i - bU G p (S \ U) i = p d - ah d := by
  rw [bU,if_pos ⟨h.toBlock.sub hi,h.full _ hi⟩,bU,if_neg,h.toBlock.bk hi,sub_zero]
  rintro ⟨hs,hf⟩
  rw [Full,h.changes hu (mem_sdiff.mpr ⟨hi,(mem_sdiff.mp hs).2⟩),
   h.toBlock.bk hi] at hf
  omega
 have h2 (i) (hi : i ∈ W) :
   bU G p S i - bU G p (S \ U) i = p (deg G i) - ah (deg G i) := by
  obtain ⟨hf,ha,_⟩ := h.aC he hi
  rw [bU,if_pos ⟨h.gC hi,hf⟩,bU,if_neg,sub_zero]
  rintro ⟨_,hh⟩
  rw [Full,h.fA he hu hi] at hh
  omega
 have h3 (i) (_ : i ∈ (univ : Finset V)) (hi : i ∉ B ∪ W) :
   bU G p S i - bU G p (S \ U) i = 0 := by
  have hv : i ∉ U := fun hj => hi (mem_union_left _ (hu hj))
  have hn' : Disjoint (ak G S i) U := by
   apply disjoint_left.mpr
   intro v hn' hv'
   apply hi
   rw [← h.dm (hu hv')]
   exact mem_insert_of_mem (aV.mpr (au.mp hn').2.2.symm)
  have heq : Full G (S \ U) i ↔ Full G S i := by
   rw [Full,Full,size,size,gX hv,sdiff_eq_self_of_disjoint hn']
  by_cases hf : Full G S i <;> simp [bU,hv,heq,hf]
 have hb := congrArg₂ (· - ·) (kN G p S) (kN G p (S \ U))
 rw [← sum_sub_distrib,← sum_subset (subset_univ (B ∪ W)) h3,sum_union h.sep,
   sum_congr rfl h1,sum_congr rfl h2,sum_const,nsmul_eq_mul] at hb
 linarith only [hb]
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
def bF (d : ℕ) := aL d - ah d
def b5 (d : ℕ) := alpha d - ((d:ℝ)+1)*bF d
def bI (d t a : ℕ) := Q d t a + bF a - bF d
namespace al
variable (h : al G S B W d)
include h
lemma precise (he : af G) (hu : U ⊆ B) (hn : U.Nonempty) :
  -b5 d + (∑ i ∈ W, bI d U.card (deg G i)) ≤
   aP G aL S - aP G aL (S \ U) := by
 have hh := h.gJ he (dY G) hu hn
 have h1 : (W.card:ℝ) + B.card = d+1 := by exact_mod_cast h.total
 rw [h.eP he hu hn]
 simp only [b5,bI,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,bF]
 rw [← h1]
 linarith only [hh]
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
def cz (d t a : ℕ) := bI d t a + bw d a/4
namespace al
variable (h : al G S B W d)
include h
lemma gY (he : af G) (hl : 4 ≤ B.card) (hu : U ⊆ B) (hn : 2 ≤ U.card) :
  -b5 d + (∑ i ∈ W, cz d U.card (deg G i)) ≤
   aP G aL S - aP G aL (S \ U) := by
 have hh := h.g3 he (dY G) hl hu (card_pos.mp (by omega))
 have h1 : (W.card:ℝ) + B.card = d+1 := by exact_mod_cast h.total
 rw [h.eP he hu (card_pos.mp (by omega))]
 simp only [fa,if_pos hn,sum_add_distrib] at hh
 simp only [cz,b5,bI,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,bF]
 rw [← h1]
 linarith only [hh]
end al
end ab.aj
namespace ab.ag
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
def ft (d n : ℕ) := ((List.range n).map fun j => 1 - g d j).prod
lemma qU (d n : ℕ) :
   (ft d n:ℝ) =
     ∏ j ∈ range n, (1 - Open.arg ((d:ℝ)-1) j) := by
  unfold ft
  induction n with
  | zero => simp
  | succ n ih =>
   rw [List.range_succ,List.map_append,List.prod_append,Finset.prod_range_succ]
   simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Rat.cast_mul,Rat.cast_sub,Rat.cast_one,ih,nT]
lemma mD {D j : ℕ} (hj : j ≤ D) :
  -log (ft (D+1) (j+1):ℝ)/2 = Open.tot D j := by
 rw [qU,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
  Real.log_prod (by
   intro k hk
   exact (sub_pos.mpr (kS ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hj))).ne'),
  sum_range_succ',Open.tot]
 simp only [Nat.cast_zero,Open.arg,Nat.cast_add,Nat.cast_one,zero_mul,zero_div,sub_zero,
  log_one,add_zero,Open.row,Open.G]
 rw [← Finset.sum_neg_distrib]
 simp_rw [div_eq_mul_inv]
 rw [sum_mul]
def d7 (d : ℕ) : Bound :=
 Bound.minus (PP d) (Bound.times ((-1/2:ℚ)/((↑(d-4:ℕ):ℚ)+1)) (dv (ft d (d-4+1))))
lemma nr {d : ℕ} (hd : 4 ≤ d) (he : Even d) :
  (d7 d).val = bg d 4 := by
 have hh : 2 ≤ d ∧ Even d := ⟨by omega,he⟩
 simp only [d7,minus,ts hh,times,dv,bg,cp d (by omega) (by decide : 1 ≤ 4),
  Open.fR]
 push_cast
 have hu := mD (D:=d-1) (j:=d-4) (by omega)
 rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hu
 rw [← hu]
 ring
end ab.ag
namespace ab.ag
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
def rG (d a : ℕ) : ℚ :=
 ((d:ℚ)-a)/(2*((d:ℚ)-1)^2*((a:ℚ)-1))*(23/12)
lemma oh (d a : ℕ) : (rG d a:ℝ) = bw d a * b4 4 := by
 rw [cW,rG,bw]
 norm_num [q8,List.range_succ]
abbrev dN (d : ℕ) : Prop :=
 separated (d7 d) (d7 (d-2)) ∧
 separated (Bound.plus (aa d) (aQ (1/500))) (Bound.times (4:ℚ) (Bound.plus (Bound.minus (d7 (d-2)) (d7 d)) (aQ (rG d (d-2)))))
lemma uH : dN 6 := by decide +kernel
lemma t7 : dN 8 := by decide +kernel
lemma s8 : dN 10 := by decide +kernel
lemma td : dN 12 := by decide +kernel
lemma gM {d : ℕ} (hd : 6 ≤ d) (hu : d ≤ 12) (he : Even d) :
  bg d 4 < bg (d-2) 4 ∧ alpha d + 1/500 < 4*Q d 4 (d-2) := by
 have h : dN d := by
  obtain ⟨k,hk⟩ := he
  have : d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 := by omega
  rcases this with rfl|rfl|rfl|rfl
  ·exact uH
  ·exact t7
  ·exact s8
  ·exact td
 have h1 := And.intro (Bound.lt h.1) (Bound.lt h.2)
 have ha : 2 ≤ d ∧ Even d := ⟨by omega,he⟩
 have hb := bj (by omega : 4 ≤ d) he
 simp only [times,plus,minus,aQ,nr (by omega : 4 ≤ d) he,
  nr (by omega : 4 ≤ d-2) hb.2,cX ha,oh] at h1
 push_cast at h1
 exact h1
end ab.ag
namespace ab.ag
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
variable {d a N M t : ℕ}
def gP (d N : ℕ) : Bound :=
 Bound.times (1/((d:ℚ)+1)) (dv (sT d N))
def cF (d N : ℕ) := Bound.minus (gP d N) (L d (a4 d))
def dM (d N : ℕ) := Bound.minus (gP d N) (dv (h d))
lemma nm (hc : N = ai (d+1)) :
  (gP d N).val = cI d := by
 simp only [gP,times,dv,sT,cI,hc]
 push_cast
 ring
lemma fx (he : Even d) (hc : N = ai (d+1)) :
  (dM d N).val = aL d := by
 simp only [dM,minus,dv,nm hc,aL,aq.eU he]
lemma ep (hd : 2 ≤ d) (he : Even d) (hc : N = ai (d+1)) :
  (cF d N).val = bF d := by
 simp only [cF,minus,nm hc,oS ⟨hd,he⟩,bF,aL,ah,aq.eU he]
 ring
lemma hQ (he : Even d) (h : 0 ≤ bF d) : dS d := by
 rw [bF,aL,ah,aq.eU he] at h
 unfold dS
 linarith only [h]
def el (d N : ℕ) :=
 Bound.minus (aa d) (Bound.times ((d:ℚ)+1) (cF d N))
lemma nK (hd : 2 ≤ d) (he : Even d) (hc : N = ai (d+1)) :
  (el d N).val = b5 d := by
 simp only [el,minus,times,b5,cX ⟨hd,he⟩,ep hd he hc]
 push_cast
 rfl
def fL (d t N : ℕ) : Bound :=
 Bound.minus (dM d N) (Bound.times ((-1/2:ℚ)/((↑(d-t:ℕ):ℚ)+1)) (dv (ft d (d-t+1))))
lemma k7 (hd : 1 ≤ d) (he : Even d) (ht : 1 ≤ t) (hc : N = ai (d+1)) :
  (fL d t N).val = bg d t + bF d := by
 simp only [fL,minus,times,dv,fx he hc,bg,bF,
  cp d hd ht,Open.fR]
 push_cast
 have hu := mD (D:=d-1) (j:=d-t) (by omega)
 rw [Nat.sub_add_cancel hd] at hu
 rw [← hu]
 ring
def tH (d t a : ℕ) : ℚ :=
 ((d:ℚ)-a)/(2*((d:ℚ)-1)^2*((a:ℚ)-1)) * (t-q8 t)
def cJ (d t a N M : ℕ) : Bound :=
 Bound.plus (Bound.minus (fL a t M) (fL d t N)) (aQ (tH d t a))
lemma eC (hd : 1 ≤ d) (he : Even d) (ht : 1 ≤ t) (hc : N = ai (d+1))
  (ha : 1 ≤ a) (he' : Even a) (hc' : M = ai (a+1)) :
  (cJ d t a N M).val = bI d t a := by
 simp only [cJ,plus,minus,aQ,k7 hd he ht hc,k7 ha he' ht hc',
  tH,bI,Q,bw,cW]
 push_cast
 ring
end ab.ag
namespace ab.ag
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
variable {d a k t N M : ℕ}
def sA (d a : ℕ) : ℚ := ((d:ℚ)-a)/(8*((d:ℚ)-1)^2*((a:ℚ)-1))
def eu (d t a N M : ℕ) :=
 Bound.plus (cJ d t a N M) (aQ (sA d a))
lemma lT (hd : 1 ≤ d) (he : Even d) (ht : 1 ≤ t) (hc : N = ai (d+1))
  (ha : 1 ≤ a) (he' : Even a) (hc' : M = ai (a+1)) :
  (eu d t a N M).val = cz d t a := by
 rw [eu,cz]
 simp only [plus,aQ,sA,eC hd he ht hc ha he' hc',bw]
 push_cast
 rw [div_div,show (8:ℝ)*((d:ℝ)-1)^2*((a:ℝ)-1)=2*((d:ℝ)-1)^2*((a:ℝ)-1)*4 by ring]
abbrev b9 (d N : ℕ) := 2 ≤ d ∧ Even d ∧ N = ai (d+1)
def fw (d N : ℕ) :=
 Bound.minus (ag.a d (a4 d)) (Bound.times ((d:ℚ)+1) (cF d N))
lemma iR (hd : b9 d N) : (fw d N).val = b5 d := by
 simp only [fw,minus,times,b5,jC ⟨hd.1,hd.2.1⟩,ep hd.1 hd.2.1 hd.2.2]
 push_cast
 rfl
abbrev s3 (d k t a N M : ℕ) (r : ℚ) :=
 separated (Bound.plus (fw d N) (aQ r)) (Bound.times (k:ℚ) (eu d t a N M))
lemma c7 (hd : 2 ≤ d ∧ d ≤ 12 ∧ Even d) : b9 d (a4 d) :=
 ⟨hd.1,hd.2.2,hN hd⟩
lemma bK {r : ℚ} (hd : b9 d N) (ha : b9 a M) (ht : 1 ≤ t)
  (hm : s3 d k t a N M r) :
  b5 d + r < k * cz d t a := by
 have hh := Bound.lt hm
 simp only [plus,times,aQ,iR hd,
  lT (le_trans (by decide : 1 ≤ 2) hd.1) hd.2.1 ht hd.2.2
   (le_trans (by decide : 1 ≤ 2) ha.1) ha.2.1 ha.2.2] at hh
 push_cast at hh
 exact hh
abbrev f5 (d a N M : ℕ) :=
 separated (aQ 0) (cF d N) ∧
 separated (aQ 0) (el d N) ∧
 separated (dM d N) (dM a M)
lemma pO (hd : b9 d N) (ha : b9 a M) (hm : f5 d a N M) :
  dS d ∧ 0 < b5 d ∧ aL d < aL a := by
 have hh := And.intro (Bound.lt hm.1) (And.intro (Bound.lt hm.2.1) (Bound.lt hm.2.2))
 simp only [aQ,Rat.cast_zero,ep hd.1 hd.2.1 hd.2.2,
  nK hd.1 hd.2.1 hd.2.2,fx hd.2.1 hd.2.2,fx ha.2.1 ha.2.2] at hh
 exact ⟨hQ hd.2.1 hh.1.le,hh.2⟩
end ab.ag
namespace ab.ag
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
open ab.fy
def sQ : ℕ := 24061983498249428379648
lemma fE : sQ = ai (14+1) := eo.symm
def rR : Prop :=
 separated (aQ (63/100000)) (cF 14 sQ) ∧
 separated (cF 14 sQ) (aQ (64/100000)) ∧
 separated (aQ 0) (el 14 sQ) ∧
 separated (dM 14 sQ) (dM 12 (a4 12)) ∧
 separated (Bound.plus (el 14 sQ) (aQ (1/1000)))
  (Bound.times (4:ℚ) (cJ 14 11 12 sQ (a4 12))) ∧
 separated (Bound.plus (el 14 sQ) (aQ (1/200)))
  (Bound.times (5:ℚ) (cJ 14 4 12 sQ (a4 12)))
lemma qM : rR := by
 unfold rR
 decide +kernel
lemma nx :
  63/100000 < bF 14 ∧ bF 14 < 64/100000 ∧
  0 < b5 14 ∧ aL 14 < aL 12 ∧
  b5 14 + 1/1000 < 4*bI 14 11 12 ∧
  b5 14 + 1/200 < 5*bI 14 4 12 := by
 obtain ⟨f,g,j,b,c,e⟩ := qM
 have h := And.intro (Bound.lt f) (And.intro (Bound.lt g) (And.intro (Bound.lt j)
  (And.intro (Bound.lt b) (And.intro (Bound.lt c) (Bound.lt e)))))
 have hc := hN (d:=12) (by decide)
 have ha : Even 12 := by decide
 have he : Even 14 := by decide
 simp only [plus,times,aQ,fx ha hc,fx he fE,
  ep (by decide : 2 ≤ 14) he fE,nK (by decide : 2 ≤ 14) he fE,
  eC (by decide : 1 ≤ 14) he (by decide : 1 ≤ 4) fE
   (by decide : 1 ≤ 12) ha hc,
  eC (by decide : 1 ≤ 14) he (by decide : 1 ≤ 11) fE
   (by decide : 1 ≤ 12) ha hc] at h
 push_cast at h
 exact h
end ab.ag
namespace ab.ag
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
def uG : ℕ := 855847205541481495117975879680
def u2 : ℕ := 427102683126284520201657800159366676480
lemma pM : b9 14 sQ := ⟨by decide,by decide,fE⟩
variable {x : ℕ}
lemma pG (hx : b9 16 uG) :
  dS 16 ∧ 0 < b5 16 ∧ aL 16 < aL 14 :=
 pO hx pM (by decide +kernel)
lemma pD (hx : b9 18 u2) (hy : b9 16 uG) :
  dS 18 ∧ 0 < b5 18 ∧ aL 18 < aL 16 :=
 pO hx hy (by decide +kernel)
lemma uR (hx : b9 16 uG)
  (lo : 7 ≤ x) (hi : x ≤ 14) (he : Even x) :
  b5 16 + 1/500 < 5*cz 16 7 x := by
 obtain ⟨j,hj⟩ := he
 have hh : x = 8 ∨ x = 10 ∨ x = 12 ∨ x = 14 := by omega
 rcases hh with rfl|rfl|rfl|rfl
 ·have h := bK (r:=1/500) (k:=5) hx (c7 (d:=8) (by decide)) (by decide : 1 ≤ 7)
   (by decide +kernel)
  push_cast at h
  exact h
 ·have h := bK (r:=1/500) (k:=5) hx (c7 (d:=10) (by decide)) (by decide : 1 ≤ 7)
   (by decide +kernel)
  push_cast at h
  exact h
 ·have h := bK (r:=1/500) (k:=5) hx (c7 (d:=12) (by decide)) (by decide : 1 ≤ 7)
   (by decide +kernel)
  push_cast at h
  exact h
 ·have h := bK (r:=1/500) (k:=5) hx pM (by decide : 1 ≤ 7)
   (by decide +kernel)
  push_cast at h
  exact h
lemma vb (hx : b9 18 u2) (hy : b9 16 uG)
  (lo : 7 ≤ x) (hi : x ≤ 16) (he : Even x) :
  b5 18 + 1/200 < 6*cz 18 7 x := by
 obtain ⟨j,hj⟩ := he
 have hh : x = 8 ∨ x = 10 ∨ x = 12 ∨ x = 14 ∨ x = 16 := by omega
 rcases hh with rfl|rfl|rfl|rfl|rfl
 ·have h := bK (r:=1/200) (k:=6) hx (c7 (d:=8) (by decide)) (by decide : 1 ≤ 7)
   (by decide +kernel)
  push_cast at h
  exact h
 ·have h := bK (r:=1/200) (k:=6) hx (c7 (d:=10) (by decide)) (by decide : 1 ≤ 7)
   (by decide +kernel)
  push_cast at h
  exact h
 ·have h := bK (r:=1/200) (k:=6) hx (c7 (d:=12) (by decide)) (by decide : 1 ≤ 7)
   (by decide +kernel)
  push_cast at h
  exact h
 ·have h := bK (r:=1/200) (k:=6) hx pM (by decide : 1 ≤ 7)
   (by decide +kernel)
  push_cast at h
  exact h
 ·have h := bK (r:=1/200) (k:=6) hx hy (by decide : 1 ≤ 7)
   (by decide +kernel)
  push_cast at h
  exact h
lemma uY (hx : b9 18 u2) (hy : b9 16 uG)
  (lo : 13 ≤ x) (hi : x ≤ 16) (he : Even x) :
  b5 18 + 1/5000 < 5*cz 18 14 x := by
 obtain ⟨j,hj⟩ := he
 have hh : x = 14 ∨ x = 16 := by omega
 rcases hh with rfl|rfl
 ·have h := bK (r:=1/5000) (k:=5) hx pM (by decide : 1 ≤ 14)
   (by decide +kernel)
  push_cast at h
  exact h
 ·have h := bK (r:=1/5000) (k:=5) hx hy (by decide : 1 ≤ 14)
   (by decide +kernel)
  push_cast at h
  exact h
end ab.ag
namespace ab.ag
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
lemma ka {a d : ℕ} (ha : 4 ≤ a) (hd : a ≤ d) (hu : d ≤ 12)
  (he : Even a) (he' : Even d) : bg d 4 ≤ bg a 4 := by
 induction d using Nat.strong_induction_on with
 | h d ih =>
  by_cases h : a = d
  ·rw [h]
  have h1 : 6 ≤ d ∧ a ≤ d-2 := by
   obtain ⟨l,hl⟩ := he
   obtain ⟨m,hm⟩ := he'
   omega
  exact (gM h1.1 hu he').1.le.trans
   (ih (d-2) (by omega) h1.2 (by omega) (bj (by omega : 4 ≤ d) he').2)
lemma j8 {a b d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hd : b ≤ d) :
  bw d b ≤ bw d a := by
 have h1 : (2:ℝ) ≤ a := by exact_mod_cast ha
 have h2 : (a:ℝ) ≤ b := by exact_mod_cast hab
 have h3 : (b:ℝ) ≤ d := by exact_mod_cast hd
 have hp : (0:ℝ)<a-1 := by linarith
 have hq : (0:ℝ)<b-1 := by linarith
 have hr : (0:ℝ)<d-1 := by linarith
 unfold bw
 gcongr
 linarith
lemma qf {a d : ℕ} (hd : 6 ≤ d) (hu : d ≤ 12) (he : Even d)
  (ha : 4 ≤ a) (hl : a ≤ d-2) (ha' : Even a) :
  (alpha d + 1/500)/4 < Q d 4 a := by
 have h1 := ka ha hl (by omega) ha' (bj (by omega : 4 ≤ d) he).2
 have h2 := mul_le_mul_of_nonneg_right (j8 (by omega : 2 ≤ a) hl (Nat.sub_le d 2))
  (show 0 ≤ b4 4 from sum_nonneg (fun _ _ => by positivity))
 have h3 := (gM hd hu he).2
 rw [Q] at h3 ⊢
 linarith only [h1,h2,h3]
end ab.ag
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
lemma cC {a : ℕ} (he : Even a) (ha : a ≤ 12) : ah a = aL a := by
 simp [ah,aL,kt,ha,aq.eU he]
lemma iV (hd : 6 ≤ d) (he : Even d) :
  ah d < ah (d-2) := by
 have h0 : (6:ℝ) ≤ d := by exact_mod_cast hd
 have h1 := log_le_log (by norm_num : (0:ℝ)<6) h0
 rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)] at h1
 have h2 := aJ.lower (by norm_num : (1:ℝ) ≤ 3)
 have h3 : 0 < log d - 153/100 := by linarith only [h1,h2,log_two_gt_d9]
 exact sub_pos.mp (pos_of_mul_pos_right
  (h3.trans (cu (by omega) he).fU) (by positivity))
lemma al.short (h : al G S B W d) (he : af G) (hp : aI G p)
  (hd : 6 ≤ d) (hu : d ≤ 12) (hl : 4 ≤ B.card) (hk : 4 ≤ W.card) :
  aU G p S := by
 have hd' := h.toBlock.even he
 have h0 := ((cu (by omega : 4 ≤ d) hd').nonneg (by omega)).1
 have h1 (i) (hi : i ∈ W) : (alpha d + 1/500)/4 < Q d 4 (deg G i) := by
  obtain ⟨_,ha,hb⟩ := h.aC he hi
  exact qf hd hu hd' (hl.trans ha) hb (he i)
 have hh := sum_lt_sum_of_nonempty (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hk)) h1
 rw [sum_const,nsmul_eq_mul] at hh
 have hx := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ W.card by exact_mod_cast hk)
  (show 0 ≤ (alpha d+1/500)/4 by positivity)
 exact h.remove he hp (by decide : 1 ≤ 4) hl (by linarith only [hx,hh])
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
lemma uJ {a : ℕ} (ha : 4 ≤ a) (hu : a ≤ 12) (ha' : Even a) :
  bI 14 4 12 ≤ bI 14 4 a := by
 have hh := ka ha hu le_rfl ha' (by decide)
 have h1 := mul_le_mul_of_nonneg_right (j8 (by omega : 2 ≤ a) hu
  (by decide : 12 ≤ 14)) (show 0 ≤ b4 4 from sum_nonneg (fun _ _ => by positivity))
 rw [bI,bI,Q,Q,bF,bF,bF,
  cC (by decide : Even 12) le_rfl,cC ha' hu]
 linarith only [hh,h1]
end ab.aj
namespace ab
open Real Finset
open scoped Classical
open aj ag
variable {V : Type} [Fintype V] {G : SimpleGraph V}
namespace ag
lemma tz : uG = ai (16+1) := d1.lX.symm
lemma tq : u2 = ai (18+1) := d1.lD.symm
lemma pU : b9 16 uG := ⟨by decide,by decide,tz⟩
lemma tL : b9 18 u2 := ⟨by decide,by decide,tq⟩
end ag
end ab
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
lemma l9 (he : af G) (hp : aI G p) (hc : G.Preconnected)
  (hnc : ¬ar G) (hs : S.Nonempty) (hn : ¬aU G p S) :
  ∃ B d, (∀ i ∈ S, size G S i ≤ d) ∧ Residual G p S B d := by
 obtain ⟨d,hh⟩ := sU he hp hs hn
 obtain ⟨B,hb⟩ := hh.block
 obtain ⟨v,hv⟩ := hb.members
 obtain ⟨i,hi⟩ := hb.oE hc hnc hv
 have hd := (hb.dZ he hv hi).2.2
 have h4 : d ≠ 4 := fun h => hn (hb.oc he hp hc hnc h)
 have he' := hb.even he
 have h6 : 6 ≤ d := by obtain ⟨k,hk⟩ := he'; omega
 refine ⟨B,d,hh.bound,hb,h6,hn,?_,fun _ hx => hb.oE hc hnc hx⟩
 have hl := hb.ms he hp hn hv
 have h1 := cu hd he'
 have h2 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
 have h3 : 3*((row G S B v).card:ℝ) < 2*d := by
  apply lt_of_mul_lt_mul_right _ (mul_pos h2 (h1.nonneg hd).2).le
  linarith only [mul_le_mul_of_nonneg_left hl h2.le,h1.diff]
 have h4' : 3*(row G S B v).card < 2*d := by exact_mod_cast h3
 have h5 := hb.cL hv
 omega
structure cf (G : SimpleGraph V) (S B W : Finset V) (d : ℕ) : Prop
  extends al G S B W d where
 jw : 20 ≤ d
 top : ∀ i ∈ S, size G S i ≤ d
 narrow : 3*W.card ≤ d
 few : 3*bT G W d ≤ 2*d
 outer : ∀ i ∈ W, (fu G B W i).card ≤ d - deg G i
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
def gn (G : SimpleGraph V) (B W : Finset V) :=
 ∑ i ∈ W, (fu G B W i).card
namespace al
variable (h : al G S B W d)
include h
lemma iq (hc : G.Preconnected) (hz : gn G B W = 0) :
  B ∪ W = univ ∧ S = univ ∧ Fintype.card V = d+1 := by
 have hh : aE G (fun i => i ∈ B ∪ W) := by
  intro i j e hi
  rcases mem_union.mp hi with hB | hW
  ·rw [← h.dm hB]
   exact mem_insert_of_mem (aV.mpr e)
  ·by_contra hj
   have hn : (fu G B W i).Nonempty := ⟨j,mem_sdiff.mpr ⟨aV.mpr e,hj⟩⟩
   have hf : (fu G B W i).card ≤ gn G B W :=
    single_le_sum (f:=fun i => (fu G B W i).card) (fun _ _ => Nat.zero_le _) hW
   exact (card_pos.mpr hn).not_ge (hf.trans_eq hz)
 obtain ⟨v,hv⟩ := h.members
 have hu : B ∪ W = univ := eq_univ_iff_forall.mpr fun j =>
  propagate (v:=v) hc hh (mem_union_left _ hv) j
 exact ⟨hu,eq_univ_of_forall (fun j => h.ui (hu ▸ mem_univ j)),
  by rw [← card_univ,← hu,h.order]⟩
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
namespace cf
variable (h : cf G S B W d)
include h
lemma p3 (he : af G) (hi : i ∈ W) :
  2*(W.card-1)+(d-deg G i) ≤ bT G W d := by
 have hz := h.jw
 have hb : 2*(W.card-1) ≤ ∑ j ∈ W.erase i, (d - deg G j) := by
  rw [← card_erase_of_mem hi,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hj => by
   have := (h.aC he (mem_erase.mp hj).2).2.2
   omega
 exact (Nat.add_le_add_right hb _).trans_eq (sum_erase_add W _ hi)
lemma aK (he : af G) (hi : i ∈ W) :
  9*(d-deg G i) ≤ 2*d := by
 have := h.total
 have := h.few
 have := (h.aC he hi).2.1
 have := h.p3 he hi
 omega
end cf
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
lemma qt (he : af G) (hp : aI G p)
  (ho : ∀ i ∈ S, size G S i < deg G i) : log (F G S) ≤ dK G p S := by
 induction S using Finset.strongInductionOn with
 | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|hs
  ·simp [tE he,dK]
  obtain ⟨i,hi,hm⟩ := exists_max_image S (size G S) hs
  have hx := (kK he hp hi (ho i hi).ne (fun j hj => hm j (au.mp hj).2.1)).1
  have ht : ∀ j ∈ S.erase i, size G (S.erase i) j < deg G j := by
   intro j hj
   refine lt_of_le_of_lt (card_le_card ?_) (ho j (mem_erase.mp hj).2)
   intro a ha
   obtain ⟨h1,h2,e⟩ := au.mp ha
   exact au.mpr ⟨(mem_erase.mp h1).2,(mem_erase.mp h2).2,e⟩
  have hy := ih _ (erase_ssubset hi) ht
  rw [bD,aP,aP] at hx
  linarith only [hy,hx]
end ab.aj
namespace ab.nO
open Real Finset ag aj
open scoped Classical
variable {d a b l E z x : ℝ}
lemma ta (hd : 16 ≤ d) :
  277/100 < log d ∧ 377/100-16/d < log d ∧ log d < 278/100+(d-16)/16 := by
 have hp : 0 < d := by linarith
 have he : log (16:ℝ) = 4*log 2 := by
  rw [show (16:ℝ)=2^4 by norm_num,log_pow]
  norm_num
 have h1 := cR.support hp (by norm_num : (0:ℝ) < 16)
 rw [sub_div,div_self hp.ne'] at h1
 exact ⟨by linarith only [log_le_log (by norm_num) hd,he,log_two_gt_d9],
  by linarith only [h1,he,log_two_gt_d9],
  by linarith only [cR.tangent hp (by norm_num : (0:ℝ) < 16),he,log_two_lt_d9]⟩
end ab.nO
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
def cD (p : ℕ → ℝ) : Prop := ∀ d, d ≤ 18 → p d = aL d
namespace al
variable (h : al G S B W d)
include h
lemma o7 (he : af G) (hx : cD p) (hd : d ≤ 18)
  {U : Finset V} (hu : U ⊆ B) (hn : U.Nonempty) :
  aP G p S - aP G p (S \ U) = aP G aL S - aP G aL (S \ U) := by
 rw [h.eP he hu hn p,h.eP he hu hn aL,hx _ hd]
 congr 1
 refine sum_congr rfl fun i hi => ?_
 rw [hx _ (((h.aC he hi).2.2.trans (Nat.sub_le d 2)).trans hd)]
lemma fQ (he : af G) (hx : cD p) (hd : d ≤ 18)
  {t k : ℕ} {Q₀ : ℕ → ℕ → ℕ → ℝ} (ht : 1 ≤ t) (hu : t ≤ B.card)
  (hk : k ≤ W.card) (hv : 0 < k) (hloss : 0 ≤ b5 d)
  (hq : ∀ i ∈ W, b5 d < k * Q₀ d t (deg G i))
  (hg : ∀ U ⊆ B, U.card = t → -b5 d + (∑ i ∈ W, Q₀ d t (deg G i)) ≤
    aP G aL S - aP G aL (S \ U)) : aU G p S := by
 have hh := sum_lt_sum_of_nonempty (card_pos.mp (hv.trans_le hk)) hq
 rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
 have hz : b5 d < ∑ i ∈ W, Q₀ d t (deg G i) := by
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt
   (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ W.card by exact_mod_cast hk) hloss) hh)
   (by positivity)
 obtain ⟨U,hU,hc⟩ := exists_subset_card_eq hu
 have hn : U.Nonempty := card_pos.mp (ht.trans_eq hc.symm)
 have h1 : aP G p (S \ U) < aP G p S := by
  rw [← sub_pos, h.o7 he hx hd hU hn]
  exact lt_of_lt_of_le (by linarith only [hz]) (hg U hU hc)
 have h2 : (S \ U).card < S.card := by
  rw [card_sdiff_of_subset (hU.trans h.toBlock.sub),hc]
  have := hu.trans (card_le_card h.toBlock.sub)
  omega
 exact ⟨_,h2,h1.le,fun _ => h1⟩
lemma dL (he : af G) (hx : cD p) (hd : d ≤ 18)
  {t k : ℕ} (hl : 4 ≤ B.card) (ht : 2 ≤ t) (hu : t ≤ B.card)
  (hk : k ≤ W.card) (hv : 0 < k) (hloss : 0 ≤ b5 d)
  (hq : ∀ i ∈ W, b5 d < k * cz d t (deg G i)) : aU G p S := by
 apply h.fQ he hx hd (Q₀:=cz) (by omega) hu hk hv hloss hq
 intro U hU hc
 rw [← hc]
 exact h.gY he hl hU (ht.trans_eq hc.symm)
end al
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
lemma mO (hm : 6 ≤ d) (he : Even d) (hd : d ≤ 18) :
  aL d < aL (d-2) := by
 by_cases hu : d ≤ 12
 ·rw [← cC he hu,← cC (bj (by omega) he).2 (by omega)]
  exact iV hm he
 obtain ⟨m,hm⟩ := he
 have hl : d = 14 ∨ d = 16 ∨ d = 18 := by omega
 rcases hl with rfl | rfl | rfl
 ·exact nx.2.2.2.1
 ·exact (pG pU).2.2
 ·exact (pD tL pU).2.2
lemma al.jE (h : al G S B W 14) (he : af G)
  (hx : cD p) (hl : 4 ≤ B.card) (hk : 5 ≤ W.card) : aU G p S := by
 obtain ⟨_,_,h0,_,_,h3⟩ := nx
 refine h.fQ he hx (by decide) (Q₀:=bI)
  (by decide : 1 ≤ 4) hl hk (by decide) h0.le ?_ ?_
 ·intro i hi
  obtain ⟨_,ha,hb⟩ := h.aC he hi
  have hh := uJ (hl.trans ha) hb (he i)
  push_cast
  linarith only [hh,h3]
 intro U hU hc
 rw [← hc]
 exact h.precise he hU (card_pos.mp (by omega))
lemma al.sV (h : al G S B W 16) (he : af G) (ho : cD p)
  (hl : 7 ≤ B.card) (hk : 5 ≤ W.card) : aU G p S := by
 have hx := pU
 have h0 := (pG hx).2.1
 refine h.dL he ho (by decide) (by omega) (by decide : 2 ≤ 7) hl hk
  (by decide) h0.le ?_
 intro i hi
 obtain ⟨_,ha,hb⟩ := h.aC he hi
 have hh := uR hx (hl.trans ha) hb (he i)
 push_cast
 linarith only [hh]
lemma al.ti (h : al G S B W 18) (he : af G) (ho : cD p)
  (hl : 7 ≤ B.card) (hk : 5 ≤ W.card) : aU G p S := by
 have hx := tL
 have hy := pU
 have h0 := (pD hx hy).2.1
 by_cases hk' : 6 ≤ W.card
 ·refine h.dL he ho (by decide) (by omega) (by decide : 2 ≤ 7) hl hk'
   (by decide) h0.le ?_
  intro i hi
  obtain ⟨_,ha,hb⟩ := h.aC he hi
  have hh := vb hx hy (hl.trans ha) hb (he i)
  push_cast
  linarith only [hh]
 have ht := h.total
 refine h.dL he ho (by decide) (by omega) (by decide : 2 ≤ 14) (by omega)
  hk (by decide) h0.le ?_
 intro i hi
 obtain ⟨_,ha,hb⟩ := h.aC he hi
 have hh := uY hx hy (by omega : 13 ≤ deg G i) hb (he i)
 push_cast
 linarith only [hh]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
structure eG (G : SimpleGraph V) (d : ℕ) : Prop where
 jw : 20 ≤ d
 even : Even d
 order : Fintype.card V = d+1
 missing : 6 ≤ ∑ i, (d-deg G i)
 total : 3*(∑ i, (d-deg G i)) ≤ 2*d
 aK : ∀ i, 9*(d-deg G i) ≤ 2*d
 qw : ∃ i, deg G i = d
lemma cf.close (h : cf G S B W d) (he : af G)
  (hc : G.Preconnected) (hz : gn G B W = 0) : eG G d := by
 obtain ⟨hu,_,hn⟩ := h.iq hc hz
 have ht : ∑ i, (d-deg G i) = bT G W d := by
  rw [← hu,sum_union h.sep,sum_eq_zero (s:=B) (fun i hi => by rw [h.toBlock.bk hi,Nat.sub_self]),
   zero_add]
  rfl
 obtain ⟨v,hv⟩ := h.members
 refine ⟨h.jw,h.toBlock.even he,hn,?_,by rw [ht]; exact h.few,?_,v,h.toBlock.bk hv⟩
 ·rw [ht]
  have := h.fH he
  have := h.bA
  omega
 ·intro i
  rcases mem_union.mp (show i ∈ B ∪ W from hu.symm ▸ mem_univ i) with hi|hi
  ·rw [h.toBlock.bk hi,Nat.sub_self]; omega
  ·exact h.aK he hi
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
lemma iG (he : af G) (hv : deg G v + 1 = Fintype.card V) :
  -alpha (deg G v) ≤ aP G ah univ := by
 have h1 := bY he (full_univ G v) (fun i _ => full_univ _ _)
 have h2 := bP (N:=∅) he (dY G) (mem_univ v) (full_univ _ _)
  (empty_subset _) (fun i _ _ => ⟨full_univ _ _,by have := rP G i; omega⟩)
 rw [sum_empty,bD] at h2
 have h3 : ∀ i ∈ univ.erase v, size G (univ.erase v) i < deg G i := by
  intro i hi
  have ha := dJ (full_univ G v) (jA v hv i (mem_erase.mp hi).1.symm)
  have hb := aA he ha
  rw [size_drop ha,show size G univ i = deg G i from full_univ _ _]
  omega
 have h4 := qt he (dY G) h3
 have h5 : 0 ≤ aP G ah (univ.erase v) := sub_nonneg.mpr h4
 linarith only [h1,h2,h5]
lemma ml (he : Even d) :
  log (F (K (d+1)) univ) = ((d:ℝ)+1)*aL d := by
 have h : af (K (d+1)) := fun i => by rw [mJ,Nat.add_sub_cancel]; exact he
 have hc : ar (K (d+1)) := fun _ _ _ hn => by simpa [K,SimpleGraph.top_adj] using hn
 have hh := kl h
 rw [fO h hc,sub_self,aP,e9] at hh
 simp only [mJ,Nat.add_sub_cancel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
  Nat.cast_add,Nat.cast_one] at hh
 exact (sub_eq_zero.mp hh).symm
lemma lY (he : Even d) :
  ((d:ℝ)+1)*(aL d - ah d) ≤ alpha d := by
 have h : af (K (d+1)) := fun i => by rw [mJ,Nat.add_sub_cancel]; exact he
 have hh := iG (v:=(0 : Fin (d+1))) h (by simp)
 rw [aP,e9,ml he] at hh
 simp only [mJ,Nat.add_sub_cancel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
  Nat.cast_add,Nat.cast_one] at hh
 linarith only [hh]
lemma py (he : Even d) (hd : 20 ≤ d) : aL d < ah (d-2) := by
 have hd' : (20:ℝ) ≤ d := by exact_mod_cast hd
 have hp : (0:ℝ) < d := by positivity
 have h1 := aq.fe hd he
 have h2 := (aq.eJ (by omega : 16 ≤ d) he).AV
 have h3 := mul_le_mul_of_nonneg_left (lY he) hp.le
 have h4 : 277/100 < log d := (nO.ta (by linarith : (16:ℝ) ≤ d)).1
 by_contra! ht
 have h5 : 0 ≤ aL d - ah d := by
  apply sub_nonneg.mpr
  apply le_trans _ ht
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^2 / 2 by positivity)
  linarith only [h1,h4]
 linarith only [h1,h2,h3,h4,mul_nonneg hp.le h5,
  mul_le_mul_of_nonneg_left ht (sq_nonneg (d:ℝ))]
end ab.aj
namespace ab.aj
open Real Finset av
open scoped Classical
open ag ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
structure i8 (G : SimpleGraph V) (d : ℕ) : Prop extends eG G d where
 five : 5 ≤ (univ.filter (fun i => deg G i < d)).card
 ten : 10 ≤ ∑ i, (d-deg G i)
lemma cf.mV (h : cf G univ B W d) (he : af G)
  (_hu : B ∪ W = univ) (hn : eG G d) (hw : 5 ≤ W.card) : i8 G d := by
 have ht := hn.jw
 have hh : W ⊆ univ.filter (fun i => deg G i < d) := by
  intro i hi
  have := (h.aC he hi).2.2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩
 refine ⟨hn,hw.trans (card_le_card hh),?_⟩
 have hl : 10 ≤ bT G W d := by have := h.fH he; omega
 exact hl.trans (sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun _ _ _ => Nat.zero_le _))
end ab.aj
namespace Br
open ab ab.aj ab.Angle ab.ag
open OMA.S_arxiv_2611_29726 OMA.R_arxiv_2611_29726_R3
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}
lemma gh (G : SimpleGraph V) (v : V) : degree G v = deg G v := by
 rw [degree, deg, cS, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
 rfl
lemma sR (h : ∀ v, Even (degree G v)) : af G := fun v => gh G v ▸ h v
lemma si (G : SimpleGraph V) : orientationCount G = epsilon G := by
 have hc (F : V → Bool) : Nat.card {w // F w = true} = #{w | F w = true} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
 have key (D : V → V → Bool) (h1 : ∀ v w, D v w = true ↔ G.Adj v w ∧ D w v = false) (v : V) :
   deg G v = #{w | D v w = true} + #{w | D w v = true} := by
  rw [deg, cS, ← card_union_of_disjoint]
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
lemma uC (n : ℕ) : orientationCount (⊤ : SimpleGraph (Fin n)) = ai n := si _
lemma tW (d : ℕ) :
  log (orientationCount (⊤ : SimpleGraph (Fin (d+1)))/2^(d/2*(d+1)))/(d+1) = cI d := by
 rw [uC, cI]
lemma gx {S : Finset V} {i : V} (hi : i ∈ S) : #{j ∈ S | G.Adj i j} = size G S i := by
 rw [size, ak, if_pos hi]
 congr 1
 ext j
 simp [and_comm]
lemma p6 {d : ℕ} (hd : 12 < d) :
  (let m : ℝ := d+1
  (log m+log (π/2)/2-1/2)/m+1/(8*m^2)-log (π/2)/2-log m/2 ≤ cI d) ↔ dS d := by
 rw [dS, kt, if_neg (not_le.mpr hd)]
lemma F_br (G : SimpleGraph V) (S : Finset V) :
  F G S = Nat.card {q : {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x} ×
   SimpleGraph V // q.2 ≤ G ∧ ∀ i x, (q.2.Adj i (q.1.1 i x) ↔ q.2.Adj i x) ∧
   (q.2.Adj i x → i ∈ S)} /
   Nat.card {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x} := by
 have hm (m : V → V → V) : m ∈ ax G ↔ ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x := by
  rw [dg]
  exact forall_congr' fun i => ⟨fun h => ⟨h.inv, fun x => (h.move x).trans aV⟩,
   fun h => ⟨h.1, fun x => (h.2 x).trans aV.symm⟩⟩
 rw [F]
 congr 1
 ·rw [total]
  simp only [b6]
  rw [← Nat.cast_sum, ← card_sigma]
  norm_cast
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨fun q => ⟨⟨⟨q.1.1, (hm _).mp (mem_sigma.mp q.2).1⟩,
    ⟨fun i j => j ∈ q.1.2 i, ?_, ?_⟩⟩, ?_, ?_⟩,
   fun q => ⟨⟨q.1.1.1, fun i => {j | q.1.2.Adj i j}⟩, ?_⟩, ?_, ?_⟩
  ·constructor
   intro i j h
   exact ((bG.mp (mem_sigma.mp q.2).2).1.sym i j).mp h
  ·constructor
   intro i h
   have := au.mp ((bG.mp (mem_sigma.mp q.2).2).1.sub i h)
   exact this.2.2.ne rfl
  ·intro i j h
   exact (au.mp ((bG.mp (mem_sigma.mp q.2).2).1.sub i h)).2.2
  ·intro i x
   exact ⟨(bG.mp (mem_sigma.mp q.2).2).2 i x, fun h =>
    (au.mp ((bG.mp (mem_sigma.mp q.2).2).1.sub i h)).1⟩
  ·rw [mem_sigma, bG]
   refine ⟨(hm _).mpr q.1.1.2, ⟨fun i j h => ?_, fun i j => ?_⟩, fun i x => ?_⟩
   ·have h : q.1.2.Adj i j := by simpa using h
    exact au.mpr ⟨(q.2.2 i j).2 h, (q.2.2 j i).2 h.symm, q.2.1 h⟩
   ·simpa using ⟨fun h => h.symm, fun h => h.symm⟩
   ·simpa using (q.2.2 i x).1
  ·intro q; ext <;> simp
  ·intro q; ext <;> simp
 ·norm_cast
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight hm)
lemma sj (G : SimpleGraph V) (T : Finset V) :
  ∑ i ∈ T, (if #{j ∈ T | G.Adj i j} = degree G i then
   log (orientationCount (⊤ : SimpleGraph (Fin (degree G i+1)))/2^(degree G i/2*(degree G i+1)))/
    (degree G i+1) - log ((∫ t in (0:ℝ)..π, sin t^degree G i)/π) else
   (∑ j ∈ range #{j ∈ T | G.Adj i j}, -log (1-(j+1)*j/((degree G i-1)^2*(degree G i-j))))/
     (2*(#{j ∈ T | G.Adj i j}+1))) -
  log (Nat.card {q : {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x} ×
   SimpleGraph V // q.2 ≤ G ∧ ∀ i x, (q.2.Adj i (q.1.1 i x) ↔ q.2.Adj i x) ∧
   (q.2.Adj i x → i ∈ T)} /
   Nat.card {m : V → V → V // ∀ i, (m i).Involutive ∧ ∀ x, m i x ≠ x ↔ G.Adj i x}) =
  aP G aL T := by
 rw [aP, dK, F_br]
 congr 1
 refine sum_congr rfl fun i hi => ?_
 rw [gx hi, gh, term]
 split_ifs with h
 ·rw [aL, tW]; rfl
 ·have h0 : 1 ≤ deg G i := by
   by_contra h0
   have : size G T i ≤ deg G i := by
    rw [← gx hi]; exact card_le_card fun j => by simp
   omega
  rw [Open.fR, Open.tot, mul_comm (2:ℝ), ← div_div, div_right_comm, sum_div]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Open.row, Open.G, Open.arg, Open.Z]
  push_cast [Nat.cast_sub h0]
  congr 3
  rw [mul_div_assoc', div_div]
  congr 1 <;> ring
lemma r3 (he : af G) (h : ∀ d : ℕ, Even d → 12 < d → dS d) :
  aI G aL := fun i => mU (he i) (by
 by_cases h1 : 12 < deg G i
 ·exact h _ (he i) h1
 ·exact oK (not_lt.mp h1))
lemma qY {d : ℕ} (h : i8 G d) : 20 ≤ d ∧ Fintype.card V = d+1 ∧
  10 ≤ ∑ i, (d-degree G i) ∧ 3*∑ i, (d-degree G i) ≤ 2*d ∧ (∀ i, 9*(d-degree G i) ≤ 2*d) ∧
  (∃ i, degree G i = d) ∧ 5 ≤ #{i | degree G i < d} := by
 simp only [gh]
 exact ⟨h.jw, h.order, h.ten, h.total, h.aK, h.qw, h.five⟩
def tZ (G : SimpleGraph V) (S : Finset V) : Prop := ∀ B W d, al G S B W d → 4 ≤ d →
 #W ≤ 4 → aL d < aL (d-2) → aU G aL S
lemma lb {S B : Finset V} {d : ℕ} (ht0 : tZ G S) (h : Residual G aL S B d)
  (he : af G) (hp : aI G aL) : 20 ≤ d := by
 have hm := h.pos
 have hb := h.dense
 have hd := h.toBlock.even he
 obtain ⟨a,ha⟩ := hd
 by_contra! ht
 have hu : d ≤ 18 := by omega
 obtain ⟨W,hw⟩ := h.tI he hp
 have hx : cD aL := fun _ _ => rfl
 apply h.irreducible
 by_cases hk : #W ≤ 4
 ·exact ht0 _ _ _ hw (by omega) hk (mO hm ⟨a,ha⟩ hu)
 have hh : 5 ≤ #W := by omega
 by_cases h12 : d ≤ 12
 ·exact hw.short he hp hm h12 (by omega) (by omega)
 have hl : d = 14 ∨ d = 16 ∨ d = 18 := by omega
 rcases hl with rfl | rfl | rfl
 ·exact hw.jE he hx (by omega) hh
 ·exact hw.sV he hx (by omega) hh
 ·exact hw.ti he hx (by omega) hh
lemma dense {S : Finset V} (ht0 : tZ G S) (he : af G) (hp : aI G aL)
  (hc : G.Preconnected) (hnc : ¬ar G) (hs : S.Nonempty)
  (hn : ¬aU G aL S) : ∃ B W d, cf G S B W d := by
 obtain ⟨B,d,hb,h⟩ := l9 he hp hc hnc hs hn
 obtain ⟨W,hw⟩ := h.tI he hp
 have hd := lb ht0 h he hp
 have hf : 3*bT G W d ≤ 2*d :=
  le_of_not_gt (fun hx => hn (hw.mj he hp hd h.dense hx))
 have hk : 3*#W ≤ d := by have := hw.fH he; omega
 exact ⟨B,W,d,hw,hd,hb,hk,hf,fun _ hi =>
  le_of_not_gt fun hx => hn (hw.o4 he hp hd hb hk hi hx)⟩
lemma pR {S B W : Finset V} {d : ℕ} (h : al G S B W d) : B.Nonempty ∧ 3 ≤ #W ∧
  (∀ i ∈ B, i ∈ S ∧ #{j ∈ S | G.Adj i j} = d ∧ degree G i = d ∧
    (∀ j ∈ B, i ≠ j → G.Adj i j) ∧ ∀ j, j ∈ W ↔ j ∈ S ∧ G.Adj i j ∧ j ∉ B) ∧
  ∀ j ∈ W, #{k ∈ S | G.Adj j k} = degree G j ∧ degree G j < d := by
 refine ⟨h.members, h.bA, fun i hi => ?_, fun j hj => ?_⟩
 ·have h1 := (h.kj i hi).1
  refine ⟨h1, gx h1 ▸ (h.kj i hi).2, gh G i ▸ h.toBlock.bk hi, h.lU i hi,
   fun j => ?_⟩
  rw [← h.aX i hi, bE, au]
  tauto
 ·obtain ⟨i, hi⟩ := h.members
  have hj' := hj
  rw [← h.aX i hi] at hj
  have h1 : j ∈ S := (au.mp (bE.mp hj).1).2.1
  have h2 := h.fJ i hi j hj
  rw [gx h1, gh]
  exact h2
lemma t3 : H3 := by
 intro V _ G S D s L P M l hc he h0 ⟨i, j, hij, hn⟩ hh hS
 have hL : ∀ d, L d = cI d := tW
 have hP : ∀ d, P d = aL d := fun d => by rw [aL, ← hL]; rfl
 have hl : ∀ T, l T = aP G aL T := sj G
 have he' := sR he
 have ha : aI G aL := r3 he' fun d he hd =>
  (p6 hd).mp (hL d ▸ h0 d he hd)
 simp only [hl, hP]
 by_contra hu
 obtain ⟨hu, hf⟩ := not_or.mp hu
 have hk : ¬ar G := fun h => hn (h i j (hc i j) hij)
 have ht0 : tZ G S := fun B W d h h4 hk hp => by
  obtain ⟨h1, h2, h3, h5⟩ := pR h
  exact (hf ⟨B, W, d, h1, h2, h3, h5, .inl ⟨hk, h4, hp⟩⟩).elim
 obtain ⟨B, W, d, h⟩ := dense ht0 he' ha hc hk hS hu
 have hz : gn G B W = 0 := by
  by_contra h0
  obtain ⟨h1, h2, h3, h5⟩ := pR h.toal
  have hx (i : V) : fu G B W i = ({j | G.Adj i j ∧ j ∉ B ∪ W} : Finset V) := by
   ext; simp [fu]
  refine hf ⟨B, W, d, h1, h2, h3, h5, .inr ⟨h.jw, fun i hi => (gx hi).trans_le (h.top i hi), h.narrow,
   by simpa only [bT, ← gh] using h.few,
   fun i hi => by have := h.outer i hi; rwa [hx, ← gh] at this, ?_⟩⟩
  rw [gn] at h0
  obtain ⟨i, hi, hx'⟩ := exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hx')
  rw [hx] at hj
  have hj := (mem_filter.mp hj).2
  exact ⟨i, hi, j, hj.2, hj.1⟩
 obtain ⟨hall, rfl, _⟩ := h.iq hc hz
 have hd := h.close he' hc hz
 by_cases hk : #W ≤ 4
 ·have ht := h.bA
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < #W)
  obtain ⟨_, ha', hb'⟩ := h.aC he' hi
  have := h.total
  obtain ⟨k, hk'⟩ := he' i
  obtain ⟨m, hm'⟩ := hd.even
  have hh' := hd.jw
  have heq : d-2 = deg G i := by omega
  exact hu (ht0 _ _ _ h.toal (by omega) hk
   ((py hd.even hh').trans_le (by rw [heq]; exact ha i)))
 ·exact hh d (qY (h.mV he' hall hd (by omega)))
end Br
end
theorem OMA.solution : OMA.R_arxiv_2611_29726_R3.H3 := Br.t3
