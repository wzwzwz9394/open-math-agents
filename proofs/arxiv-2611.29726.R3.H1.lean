import OMAReductions.R_arxiv_2611_29726_R3
import Mathlib

/-
Step H1 of 4 of the reduction arxiv-2611.29726.R3. About the reduction and its four steps together:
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
def dE (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)
def deg (G : SimpleGraph V) (v : V) : ℕ := (dE G v).card
@[simp] lemma bh {G : SimpleGraph V} {v w : V} : w ∈ dE G v ↔ G.Adj v w := by
 simp [dE]
lemma l7 (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
  deg G v = G.degree v := by
 have h : dE G v = G.neighborFinset v := by ext; simp
 rw [deg, h, G.card_neighborFinset_eq_degree]
structure aO (G : SimpleGraph V) (p : V → Finset V) : Prop where
 cover : ∀ v w, G.Adj v w ↔ w ∈ p v ∨ v ∈ p w
 disjoint : ∀ v w, w ∈ p v → v ∉ p w
def Balanced (G : SimpleGraph V) (p : V → Finset V) : Prop :=
 ∀ v, 2 * (p v).card = deg G v
abbrev EO (G : SimpleGraph V) := {p : V → Finset V // aO G p ∧ Balanced G p}
def epsilon (G : SimpleGraph V) : ℕ := Nat.card (EO G)
lemma cx (G : SimpleGraph V) [Fintype (EO G)] : epsilon G = Fintype.card (EO G) :=
 Nat.card_eq_fintype_card
def K (n : ℕ) : SimpleGraph (Fin n) := ⊤
def ai (n : ℕ) : ℕ := epsilon (K n)
def factor (d : ℕ) : ℝ := (ai (d+1) : ℝ) ^ (((d:ℝ) + 1)⁻¹)
def target (G : SimpleGraph V) : ℝ := ∏ v, factor (deg G v)
def ag (G : SimpleGraph V) : Prop := ∀ v, Even (deg G v)
def aw (G : SimpleGraph V) : Prop :=
 ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j
def ib (G : SimpleGraph V) : Prop :=
 (epsilon G : ℝ) ≤ target G ∧ ((epsilon G : ℝ) = target G ↔ aw G)
lemma rk (d : ℕ) : factor d ^ (d+1) = (ai (d+1) : ℝ) := by
 unfold factor
 rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
 push_cast
 rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]
variable {G : SimpleGraph V} {p : V → Finset V} {i j : V}
omit [Fintype V] in
lemma aO.adj (h : aO G p) (hx : j ∈ p i) : G.Adj i j :=
 (h.cover i j).2 (Or.inl hx)
omit [Fintype V] in
lemma aO.reverse (h : aO G p) (e : G.Adj i j) :
  j ∈ p i ↔ i ∉ p j :=
 ⟨h.disjoint i j, fun h0 => ((h.cover i j).1 e).resolve_right h0⟩
lemma aO.sub (h : aO G p) (i : V) : p i ⊆ dE G i :=
 fun _ hj => bh.mpr (h.adj hj)
lemma b7 (v : V) : deg (⊤ : SimpleGraph V) v = Fintype.card V - 1 := by
 have h : dE (⊤ : SimpleGraph V) v = univ.erase v := by
  ext w
  simp [SimpleGraph.top_adj, ne_comm]
 simp [deg, h]
@[simp] lemma jB {n : ℕ} (v : Fin n) : deg (K n) v = n-1 := by
 simp [K, b7]
lemma sj (G : SimpleGraph V) (v : V) : deg G v < Fintype.card V := by
 rw [l7]
 exact G.degree_lt_card_verts v
lemma lU (i : V) (hd : deg G i + 1 = Fintype.card V) (j : V) (h : i ≠ j) :
  G.Adj i j := by
 have he : dE G i = univ.erase i := by
  apply eq_of_subset_of_card_le
  ·intro x hx
   exact mem_erase.mpr ⟨(bh.mp hx).ne',mem_univ _⟩
  ·rw [card_erase_of_mem (mem_univ i),card_univ, ← hd]
   exact le_rfl
 exact bh.mp (he.symm ▸ mem_erase.mpr ⟨h.symm,mem_univ _⟩)
end ab
end
namespace ab.an
open Real Finset
open scoped Classical
variable {V : Type} {S T : Finset V} {p : V → V} {i j : V}
structure bt (S : Finset V) (p : V → V) : Prop where
 inv : Function.Involutive p
 move : ∀ x, p x ≠ x ↔ x ∈ S
def bc (p : V → V) (T : Finset V) : Prop := ∀ x, p x ∈ T ↔ x ∈ T
lemma bt.iP (h : bt S p) (hi : i ∉ S) : p i = i := by
 by_contra e
 exact hi ((h.move i).mp e)
lemma bt.k8 (h : bt S p) : bc p S := by
 intro i
 rw [← h.move,← h.move,h.inv,ne_comm]
lemma bt.dY (h : bt S p) (hi : i ∈ S) : p i ∈ S := (h.k8 _).2 hi
lemma bt.other (h : bt S p) (hi : i ∈ S) : p i ∈ S.erase i :=
 mem_erase.mpr ⟨(h.move _).mpr hi,h.dY hi⟩
lemma bc.diff {A B : Finset V} (ha : bc p A) (hb : bc p B) :
  bc p (A \ B) := by
 intro i
 simp only [mem_sdiff,ha i,hb i]
lemma bc.union {A B : Finset V} (ha : bc p A) (hb : bc p B) :
  bc p (A ∪ B) := by
 intro i
 simp only [mem_union,ha i,hb i]
def qD (A : Finset V) (p : V → V) (i : V) := if i ∈ A then p i else i
def join (A : Finset V) (p q : V → V) (i : V) := if i ∈ A then p i else q i
lemma bt.restrict (h : bt S p) (ht : T ⊆ S) (hs : bc p T) :
  bt T (qD T p) := by
 constructor
 ·intro i
  by_cases hi : i ∈ T
  ·simp only [qD,if_pos hi,if_pos ((hs _).mpr hi),h.inv i]
  ·simp [qD,hi]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [qD,hi,(h.move i).mpr (ht hi)]
  ·simp [qD,hi]
lemma t8 {q : V → V} (ht : T ⊆ S) (hp : bt T p) (hq : bt (S \ T) q) :
  bt S (join T p q) ∧ bc (join T p q) T := by
 have hn {i : V} (hi : i ∉ T) : q i ∉ T := by
  by_cases hs : i ∈ S
  ·exact (mem_sdiff.mp (hq.dY (mem_sdiff.mpr ⟨hs,hi⟩))).2
  ·rwa [hq.iP (fun h => hs (mem_sdiff.mp h).1)]
 refine ⟨⟨?_,?_⟩,?_⟩
 ·intro i
  by_cases hi : i ∈ T
  ·simp only [join,if_pos hi,if_pos (hp.dY hi),hp.inv i]
  ·simp only [join,if_neg hi,if_neg (hn hi),hq.inv i]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [join,hi,ht hi,(hp.move i).mpr hi]
  ·simp [join,hi,hq.move]
 ·intro i
  by_cases hi : i ∈ T
  ·simp [join,hi,hp.dY hi]
  ·simp [join,hi,hn hi]
variable [Fintype V]
def all (S : Finset V) := univ.filter (bt S)
def keep (S A : Finset V) := (all S).filter fun p => bc p A
@[simp] lemma cH : p ∈ all S ↔ bt S p := by simp [all]
@[simp] lemma gf : p ∈ keep S T ↔ bt S p ∧ bc p T := by simp [keep]
lemma p6 (ht : T ⊆ S) (f : (V → V) → ℝ) :
  ∑ p ∈ keep S T, f p =
   ∑ x ∈ all T ×ˢ all (S \ T), f (join T x.1 x.2) := by
 symm
 apply sum_bij' (fun x _ => join T x.1 x.2) (fun p _ => (qD T p,qD (S \ T) p))
 ·intro x h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  exact gf.mpr (t8 ht (cH.mp hp) (cH.mp hq))
 ·intro p h
  obtain ⟨hp,hk⟩ := gf.mp h
  exact mem_product.mpr ⟨cH.mpr (hp.restrict ht hk),
   cH.mpr (hp.restrict sdiff_subset (hp.k8.diff hk))⟩
 ·rintro ⟨p,q⟩ h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  have h1 : bt T p := cH.mp hp
  have h2 : bt (S \ T) q := cH.mp hq
  apply Prod.ext
  ·ext i
   by_cases hi : i ∈ T
   ·simp [qD,join,hi]
   ·simp [qD,hi,h1.iP hi]
  ·ext i
   by_cases hi : i ∈ S \ T
   ·simp only [qD,join,if_pos hi,if_neg (mem_sdiff.mp hi).2]
   ·simp [qD,hi,h2.iP hi]
 ·intro p h
  have hp := (gf.mp h).1
  ext i
  by_cases hi : i ∈ S
  ·by_cases hk : i ∈ T <;> simp [qD,join,hi,hk]
  ·simp [qD,join,hi,hp.iP hi]
 ·intro _ _; rfl
lemma jv (ht : T ⊆ S) :
  (keep S T).card = (all T).card * (all (S \ T)).card := by
 have h := p6 ht (fun _ => 1)
 simp only [sum_const,nsmul_eq_mul,mul_one,card_product] at h
 exact_mod_cast h
end ab.an
namespace ab.an
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S A : Finset V} {i j : V} {p : V → V}
omit [Fintype V] in
lemma bt.pair (h : bt S p) (hi : i ∈ S) (_hij : i ≠ j) :
  bc p {i,j} ↔ p i = j := by
 constructor
 ·intro hs
  have hh : p i ∈ ({i,j} : Finset V) := (hs i).mpr (by simp)
  exact mem_singleton.mp ((mem_insert.mp hh).resolve_left ((h.move i).mpr hi))
 ·intro he x
  have hj : p j = i := by rw [← he,h.inv]
  have h1 : p x = i ↔ x = j := by rw [← hj,h.inv.injective.eq_iff]
  have h2 : p x = j ↔ x = i := by rw [← he,h.inv.injective.eq_iff]
  simp only [mem_insert,mem_singleton,h1,h2,or_comm]
lemma uU (hi : i ≠ j) : (all ({i,j} : Finset V)).card = 1 := by
 rw [card_eq_one]
 refine ⟨Equiv.swap i j,?_⟩
 ext p
 rw [cH,mem_singleton]
 constructor
 ·intro h
  have he := (h.pair (by simp) hi).mp h.k8
  have he' : p j = i := by rw [← he,h.inv]
  ext x
  by_cases h1 : x = i
  ·subst x; simp [he]
  by_cases h2 : x = j
  ·subst x; simp [he']
  rw [h.iP (by simp [h1,h2]),Equiv.swap_apply_of_ne_of_ne h1 h2]
 ·rintro rfl
  refine ⟨fun x => Equiv.swap_apply_self i j x,fun x => ?_⟩
  by_cases h1 : x = i
  ·subst x; simp [hi.symm]
  by_cases h2 : x = j
  ·subst x; simp [hi]
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2,h1,h2]
lemma m7 (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
  ((all S).filter fun p => p i = j).card = (all (S \ {i,j})).card := by
 have he : (all S).filter (fun p => p i = j) = keep S {i,j} := by
  ext p
  rw [mem_filter,cH,gf]
  exact and_congr_right fun h => (h.pair hi hne).symm
 have hs : ({i,j} : Finset V) ⊆ S := by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl <;> assumption
 rw [he,jv hs,uU hne,one_mul]
end ab.an
namespace ab.an
open Real Finset
open scoped Classical
def count : ℕ → ℕ
 | 0 => 1
 | 1 => 0
 | n+2 => (n+1)*count n
@[simp] lemma count_zero : count 0 = 1 := rfl
@[simp] lemma count_one : count 1 = 0 := rfl
lemma c6 (n : ℕ) : count (n+2) = (n+1)*count n := rfl
lemma rd (n : ℕ) : 0 < count (n+n) := by
 induction n with
 | zero => decide
 | succ n ih =>
  rw [show n+1+(n+1)=n+n+2 by omega,c6]
  exact Nat.mul_pos (by omega) ih
lemma tP (n : ℕ) : count (n+n+1) = 0 := by
 induction n with
 | zero => decide
 | succ n ih =>
  rw [show n+1+(n+1)+1=n+n+1+2 by omega,c6,ih,mul_zero]
lemma count_pos {d : ℕ} : 0 < count d ↔ Even d := by
 constructor
 ·intro h
  by_cases he : d = d/2+d/2
  ·exact ⟨d/2,he⟩
  rw [show d=d/2+d/2+1 by omega,tP] at h
  omega
 ·rintro ⟨k,rfl⟩
  exact rd k
variable {V : Type} [Fintype V] {S T : Finset V}
lemma card_zero : (all (∅ : Finset V)).card = 1 := by
 rw [card_eq_one]
 refine ⟨id,?_⟩
 ext p
 rw [cH,mem_singleton]
 constructor
 ·intro h
  funext i
  exact h.iP (by simp)
 ·rintro rfl
  exact ⟨fun _ => rfl,fun _ => by simp⟩
lemma dm (S : Finset V) : (all S).card = count S.card := by
 induction S using Finset.strongInductionOn with
 | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  ·rw [card_zero,card_empty,count_zero]
  have hi' : 0 < S.card := card_pos.mpr ⟨i,hi⟩
  have hh := sum_fiberwise_of_maps_to (s:=all S) (t:=S.erase i) (g:=fun p => p i)
   (fun p hp => (cH.mp hp).other hi) (fun _ => (1:ℕ))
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
    rw [m7 hi hj hne.symm,ih _ hlt,card_sdiff_of_subset hs,card_pair hne.symm]
   _ = count S.card := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hi]
    generalize S.card = n at hi' ⊢
    rcases n with _|(_|m)
    ·omega
    ·simp
    ·rfl
lemma rI (hs : T ⊆ S) :
  (keep S T).card = count T.card*count (S.card-T.card) := by
 rw [jv hs,dm,dm,card_sdiff_of_subset hs]
lemma fU {p : V → V} (hp : bt S p) (hs : T ⊆ S) (he : bc p T) :
  Even T.card := by
 have hh : 0 < (all T).card := card_pos.mpr ⟨_,cH.mpr (hp.restrict hs he)⟩
 rwa [dm,count_pos] at hh
end ab.an
namespace ab.an
open Real Finset
open scoped Classical
variable {V : Type} {S T A B Y : Finset V} {p q : V → V}
def classes (S : Finset V) (p : V → V) :=
 S.powerset.filter (bc p)
@[simp] lemma aZ : T ∈ classes S p ↔ T ⊆ S ∧ bc p T := by
 simp [classes]
end ab.an
noncomputable section
open Real Set
namespace ab
namespace aB
lemma ao {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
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
lemma ln {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
  HasDerivAt odds (2 / (1-x^2)) x := by
 have ha : 0 < 1+x := by linarith
 have hb : 0 < 1-x := by linarith
 have hp : 1-x^2 = (1+x)*(1-x) := by ring
 have id := hasDerivAt_id' x
 have hd := ((id.const_add 1).log ha.ne').sub ((id.const_sub 1).log hb.ne')
 unfold odds
 convert! hd using 1
 rw [hp]; field_simp; ring
lemma wK {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : 2*t ≤ odds t := by
 have h := ao (f:=fun u => odds u - 2*u) ht (by
  intro x hx
  have h1 := hx.2.trans_lt hu
  have hz : 0 < 1-x^2 := by nlinarith [hx.1]
  refine ⟨_,(ln hx.1 h1).sub ((hasDerivAt_id' x).const_mul 2),?_⟩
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
 exact wK hy lt
def pW (x : ℝ) := 2*x*(15-4*x^2)/(3*(5-3*x^2))
lemma jS {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
  HasDerivAt (fun t => odds t - pW t)
   (8*x^6/((1-x^2)*(5-3*x^2)^2)) x := by
 have hq : 0 < 1-x^2 := by nlinarith
 have hd : 0 < 5-3*x^2 := by linarith
 have z := hasDerivAt_id' x
 have zz := z.pow 2
 have num := (z.const_mul 2).mul ((zz.const_mul 4).const_sub 15)
 have den := ((zz.const_mul 3).const_sub 5).const_mul 3
 have h := (ln hx hu).sub (num.div den (by dsimp; positivity))
 unfold pW
 convert! h using 1
 norm_num [Pi.pow_apply, Pi.mul_apply]
 rw [div_eq_iff (mul_pos hq (pow_pos hd 2)).ne']
 rw [sub_mul]
 field_simp [hd.ne',hq.ne']
 rw [eq_div_iff (by linarith : 5-x^2*3 ≠ 0)]
 ring
lemma bracket {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/10) :
  pW t ≤ odds t ∧ odds t ≤ pW t + t^7/20 := by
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
 have hl := ao (f:=fun u => odds u-pW u) ht (by
  intro x hx
  exact ⟨_,jS hx.1 (by linarith [hx.2]),(h x hx).1⟩)
 have hr := ao (f:=fun u => u^7/20-(odds u-pW u)) ht (by
  intro x hx
  refine ⟨_,(((hasDerivAt_id' x).pow 7).div_const 20).sub
   (jS hx.1 (by linarith [hx.2])),?_⟩
  norm_num
  linarith [(h x hx).2])
 have h0 : odds 0 = 0 := by simp [odds]
 have p0 : pW 0 = 0 := by simp [pW]
 rw [h0,p0] at hl hr
 constructor <;> linarith
end aB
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
lemma tc (a : ℚ) : (point a).Has a := ⟨le_rfl,le_rfl⟩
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
lemma Has.ya (hr : r.Has x) (h : s.lo ≤ r.lo ∧ r.hi ≤ s.hi) :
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
lemma nb {u : ℚ} (hu : 1 ≤ u ∧ u ≤ 11/9) : (short u).Has (log (u:ℝ)) := by
 have ha : 1 ≤ (u:ℝ) := by exact_mod_cast hu.1
 have hb : (u:ℝ) ≤ 11/9 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hu.2
 let t := ((u:ℝ)-1)/(u+1)
 have hd : (0:ℝ) < u+1 := by linarith
 have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
 have he : t ≤ 1/10 := (div_le_iff₀ hd).mpr (by linarith)
 have eq : aB.odds t = log (u : ℝ) := by
  rw [aB.odds,← log_div (by linarith) (by linarith)]
  congr 1
  rw [div_eq_iff (by linarith)]
  dsimp [t]
  field_simp
  ring
 rw [← eq]
 simp only [Has,short]
 push_cast
 exact aB.bracket ht he
def alpha : Box := ⟨6931471803/10000000000,6931471808/10000000000⟩
def beta : Box := short (9/8)
lemma tJ : alpha.Has (log 2) := by
 norm_num [alpha,Has]
 constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
lemma uP : beta.Has (log ((9:ℝ)/8)) := by
 simpa [beta] using nb (u:=9/8) (by norm_num)
def tX (x : ℚ) (b : ℤ) (k : ℕ) := x / (2^b*(9/8)^k)
def vI (x : ℚ) (b : ℤ) (k : ℕ) : Box :=
 ((alpha.scale b).add (beta.scale k)).add (short (tX x b k))
def oh (x : ℚ) (b : ℤ) (k : ℕ) : Prop :=
 1 ≤ tX x b k ∧ tX x b k ≤ 11/9
instance (x : ℚ) (b : ℤ) (k : ℕ) : Decidable (oh x b k) :=
 inferInstanceAs (Decidable (_ ∧ _))
lemma rl (x : ℚ) (b : ℤ) (k : ℕ) (h : oh x b k) :
  (vI x b k).Has (log (x:ℝ)) := by
 have ht := ((tJ.times b).plus (uP.times k)).plus (nb h)
 have hm : (1:ℝ) ≤ (tX x b k:ℝ) := by exact_mod_cast h.1
 have h2 : (0:ℝ) < 2^b := by positivity
 have h9 : (0:ℝ) < (9/8)^k := by positivity
 have hw : (x:ℝ) = 2^b*(9/8)^k*(tX x b k:ℝ) := by
  simp only [tX, Rat.cast_div, Rat.cast_mul, Rat.cast_zpow, Rat.cast_pow, Rat.cast_ofNat]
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
def n7 (x : ℚ) : Box := ⟨-(|x|⁻¹),|x|⟩
lemma rT (x : ℚ) : (n7 x).Has (log (x:ℝ)) := by
 by_cases hz : x = 0
 ·subst x; simp [Has,n7]
 have hp : 0 < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
 have a := log_le_sub_one_of_pos hp
 have b := log_le_sub_one_of_pos (inv_pos.mpr hp)
 rw [Real.log_inv, Real.log_abs] at b
 rw [Real.log_abs] at a
 simp only [Has,n7,Rat.cast_neg, Rat.cast_inv, Rat.cast_abs]
 constructor <;> linarith
def automatic (x : ℚ) : Box :=
 let b := binary x
 let k := steps (x/2^b)
 if oh x b k then vI x b k else n7 x
lemma cE (x : ℚ) : (automatic x).Has (log (x:ℝ)) := by
 unfold automatic
 dsimp only
 split
 ·exact rl _ _ _ (by assumption)
 ·exact rT x
def lX : Box := ⟨22579135/100000000,22579136/100000000⟩
lemma lA : lX.Has (log (π/2)/2) := by
 let l : ℚ := 314159265/200000000
 let u : ℚ := 314159266/200000000
 have a := (cE l).times (1/2)
 have b := (cE u).times (1/2)
 have ha : 0 < (l:ℝ) := by norm_num [l]
 have hl : (l:ℝ) ≤ π/2 := by norm_num [l]; linarith [pi_gt_d20]
 have hu : π/2 ≤ (u:ℝ) := by norm_num [u]; linarith [pi_lt_d20]
 have ll : lX.lo ≤ (scale (1/2) (automatic l)).lo := by decide +kernel
 have uu : (scale (1/2) (automatic u)).hi ≤ lX.hi := by decide +kernel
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
def aY (x : ℚ) : Bound := ⟨x, Box.point x, Box.tc x⟩
def ek (x : ℚ) : Bound := ⟨log (x:ℝ), Box.automatic x, Box.cE x⟩
def C : Bound := ⟨log (π/2)/2, Box.lX, Box.lA⟩
def plus (x y : Bound) : Bound := ⟨x.val+y.val, x.box.add y.box, x.sound.plus y.sound⟩
def minus (x y : Bound) : Bound := ⟨x.val-y.val, x.box.sub y.box, x.sound.minus y.sound⟩
def times (a : ℚ) (x : Bound) : Bound := ⟨(a:ℝ)*x.val, x.box.scale a, x.sound.times a⟩
lemma lt {x y : Bound} (h : x.box.hi < y.box.lo) : x.val < y.val := x.sound.lt y.sound h
lemma hZ {x y : ℚ} (h : (Box.automatic x).hi < y) : log (x:ℝ) < (y:ℝ) :=
 (Box.cE x).upper h
lemma fA {x y : ℚ} (h : y < (Box.automatic x).lo) : (y:ℝ) < log (x:ℝ) :=
 (Box.cE x).lower h
end Bound
end
end ab
namespace ab.al
def h (d : ℕ) : ℚ := (Nat.choose d (d/2) : ℚ) / (2^d)
def z (d : ℕ) : ℚ := ((d:ℚ)-2)/(2*(d-1:ℚ))
def g (d j : ℕ) : ℚ := (j:ℚ)*(j-1)/(((d:ℚ)-1)^2*(d+1-j:ℚ))
def prod (d : ℕ) : ℚ := ((List.range d).map fun j => 1 - g d j).prod
def I (d : ℕ) : ℚ :=
 ((List.range (d/2+1)).map fun j => h (2*j) * h (d-2*j) * z d ^ j).sum / h d
def wV (d N : ℕ) : ℚ := (N:ℚ) / (2^(d/2*(d+1)))
noncomputable section
open _root_.ab.Bound
def L (d N : ℕ) : Bound :=
 let m := (d:ℚ)+1
 if d ≤ 12 then Bound.times (1/m) (ek (wV d N)) else
  Bound.minus (Bound.minus (Bound.plus (Bound.times (1/m) (Bound.minus (Bound.plus (ek m) C) (aY (1/2)))) (aY (1/(8*m^2)))) C) (Bound.times (1/2) (ek m))
def P (d N : ℕ) := Bound.minus (L d N) (ek (h d))
def T (d : ℕ) := Bound.times (-1/2) (ek (prod d))
def b (d N : ℕ) := Bound.minus (P d N) (Bound.times (1/(d:ℚ)) (T d))
def a (d N : ℕ) := Bound.minus (Bound.times (-1) (L d N)) (Bound.times (d:ℚ) (b d N))
def A (d N : ℕ) := Bound.times (d:ℚ) (a d N)
def B (d N : ℕ) := Bound.times (d:ℚ) (b d N)
def G (d : ℕ) := Bound.times (1/2) (ek (2*((d:ℚ)-1)/d))
def r (d : ℕ) := Bound.times (1/((d:ℚ)-1)) (Bound.minus (G d) (Bound.times (1/(d:ℚ)) (T d)))
def X (d : ℕ) := ek d
def qg (d : ℕ) := Bound.times (1/2) (X d)
def vG (d : ℕ) := Bound.minus (Bound.plus (qg d) C) (Bound.times (1/(2*(d:ℚ))) (Bound.minus (Bound.times (3:ℚ) (X d)) (aY 2)))
def vV (d : ℕ) := Bound.plus (qg d) C
end
end ab.al
namespace ab.Binomial
open Finset Real al
def c (j : ℕ) : ℝ := (h (2*j) : ℝ)
lemma wx (j : ℕ) : c j = (j.centralBinom : ℝ) / 4^j := by
 simp only [c,h,Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
  ← Nat.centralBinom_eq_two_mul_choose, pow_mul, Rat.cast_div,Rat.cast_natCast,
  Rat.cast_pow,Rat.cast_ofNat]
 norm_num
@[simp] lemma c_zero : c 0 = 1 := by norm_num [wx,Nat.centralBinom]
lemma sJ (j : ℕ) : 0 < c j := by
 rw [wx]
 exact div_pos (by exact_mod_cast Nat.centralBinom_pos j) (by positivity)
lemma rG (j : ℕ) :
  2 * (j+1 : ℝ) * c (j+1) = (2*(j:ℝ)+1)*c j := by
 have h : ((j:ℝ)+1) * ((j+1).centralBinom : ℝ) = 2*(2*(j:ℝ)+1)*j.centralBinom :=
  by exact_mod_cast Nat.succ_mul_centralBinom_succ j
 rw [wx,wx,pow_succ]
 field_simp
 linarith
def S (m : ℕ) (z : ℝ) := ∑ j ∈ range (m+1), c j * z^j
def J (m : ℕ) (z : ℝ) := ∑ j ∈ range (m+1), (j:ℝ) * c j * z^j
lemma yl (m : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < S m z := by
 apply sum_pos'
 ·intro i _
  exact mul_nonneg (sJ _).le (pow_nonneg hz _)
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
   linear_combination he + z^m * rG m
lemma normalized (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
  √(1-z) * S m z ≤ 1 := by
 let f (x : ℝ) := (x-1) * (S m x)^2
 have hf : f 0 ≤ f z := by
  apply aB.ao hz
  intro x hx
  obtain ⟨u,hd,_,he⟩ := poly m x
  have hh := ((hasDerivAt_id' x).sub_const 1).mul (hd.pow 2)
  refine ⟨_,hh,?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one,Pi.pow_apply]
  have hs := yl m hx.1
  have hh0 := sJ m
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
def cr (p j : ℕ) : ℝ := mean fun t => sin t ^ p * cos t ^ (2*j)
lemma g4 (a : ℝ) : mean (fun _ => a) = a := by
 simp [mean,intervalIntegral.integral_const,smul_eq_mul,pi_ne_zero]
lemma cD (a : ℝ) (f : ℝ → ℝ) :
  mean (fun t => a*f t) = a*mean f := by
 rw [mean,mean,intervalIntegral.integral_const_mul,mul_div_assoc]
lemma u5 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
  mean (fun t => f t - g t) = mean f - mean g := by
 rw [mean,mean,mean,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
  (hg.intervalIntegrable _ _),sub_div]
lemma iu {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
  mean (fun t => f t + g t) = mean f + mean g := by
 rw [mean,mean,mean,intervalIntegral.integral_add (hf.intervalIntegrable _ _)
  (hg.intervalIntegrable _ _),add_div]
lemma iO {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
  (hf : ∀ i, Continuous (f i)) :
  mean (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, mean (f i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [g4]
 | @insert i s hi ih =>
  simp only [sum_insert hi]
  rw [iu (hf i) (continuous_finsetSum _ (fun j _ => hf j)),ih]
lemma cL {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
  (h : ∀ x ∈ Set.Ioo 0 π, f x ≤ g x) : mean f ≤ mean g :=
 div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le
  (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h) pi_pos.le
@[simp] lemma xF : H 0 = 1 := by simp [H,g4]
lemma b9 (d : ℕ) : 0 < H d :=
 div_pos (integral_sin_pow_pos _) pi_pos
lemma lQ (d : ℕ) : H (d+2) = ((d:ℝ)+1)/(d+2:ℝ)*H d := by
 rw [H,mean,H,mean,integral_sin_pow]
 simp only [sin_zero,sin_pi,zero_pow (Nat.succ_ne_zero d),zero_mul,sub_zero,
  zero_div,zero_add,mul_div_assoc]
lemma vd (m : ℕ) : H (2*m) = c m := by
 induction m with
 | zero => simp
 | succ m ih =>
  rw [Nat.mul_succ,lQ,ih]
  push_cast
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  linarith only [rG m]
lemma w2 : H 1 = 2/π := by
 norm_num [H,mean,integral_sin]
@[simp] lemma rb (p : ℕ) : cr p 0 = H p := by simp [cr,H]
lemma eY (p j : ℕ) :
  ((p:ℝ)+1)*cr p (j+1) = (2*(j:ℝ)+1)*cr (p+2) j := by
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
 rw [u5 h1 h2] at he
 unfold a b at he
 rw [cD,cD] at he
 exact sub_eq_zero.mp he
end ab.Angle
namespace ab.an
open Real Finset
open scoped Classical
def mu (d k : ℕ) : ℝ := count k * (count (d-k):ℝ) / count d
lemma oE {d : ℕ} (he : Even d) : mu d 0 = 1 := by
 have hp : 0 < (count d:ℝ) := by exact_mod_cast count_pos.mpr he
 simp [mu,hp.ne']
lemma v3 (p j : ℕ) :
  ((p:ℝ)+1)*mu (p+2*(j+1)) (2*(j+1)) =
    (2*(j:ℝ)+1)*mu (p+2+2*j) (2*j) := by
 unfold mu
 rw [Nat.add_sub_cancel,Nat.add_sub_cancel,c6 p,Nat.mul_succ,c6 (2*j),
  show p+(2*j+2) = p+2+2*j by omega]
 push_cast
 ring
lemma lO {d j : ℕ} (he : Even d) (hj : 2*j ≤ d) :
  Angle.H d * mu d (2*j) = Angle.cr (d-2*j) j := by
 induction j generalizing d with
 | zero => simp [oE he]
 | succ j ih =>
  let a := d-2*(j+1)
  have ha : d = a+2*(j+1) := by dsimp [a]; omega
  have hb : d = a+2+2*j := by omega
  have h := ih he (by omega)
  rw [show d-2*j = a+2 by omega] at h
  have hh := v3 a j
  rw [← ha,← hb] at hh
  apply mul_left_cancel₀ (by positivity : (a:ℝ)+1 ≠ 0)
  change _ = ((a:ℝ)+1)*Angle.cr a (j+1)
  rw [Angle.eY]
  linear_combination Angle.H d * hh + (2*(j:ℝ)+1)*h
lemma ph {d k : ℕ} (he : Even d) (hk : Even k) (h : k ≤ d) :
  Angle.H d * mu d k = Angle.mean (fun x => sin x^(d-k)*|cos x|^k) := by
 obtain ⟨j,hj⟩ := hk
 have heq : k = 2*j := by omega
 rw [heq] at h ⊢
 rw [lO he h]
 unfold Angle.cr
 congr 1
 ext x
 rw [pow_mul (cos x),pow_mul |cos x|,sq_abs]
variable {V : Type} [Fintype V] {A S : Finset V}
lemma v8 (he : Even S.card) (ha : A ⊆ S) :
  ((keep S A).card:ℝ) = (all S).card * mu S.card A.card := by
 have hp : 0 < (count S.card:ℝ) := by exact_mod_cast count_pos.mpr he
 rw [rI ha,dm,mu,mul_div_cancel₀ _ hp.ne',Nat.cast_mul]
end ab.an
namespace ab.ah
open Real Finset an
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
def gL (g : A → V) (T : Finset A) (i : V) := T.filter fun a => g a = i
def kV (g : A → V) (T : Finset A) (i : V) := (gL g T i).card
structure dx (p : A → A) (E : Finset A) : Prop where
 inv : Function.Involutive p
 closed : bc p E
 ne : ∀ b ∈ E, p b ≠ b
omit [Fintype V] in
@[simp] lemma mem_row : b ∈ gL g T i ↔ b ∈ T ∧ g b = i := by simp [gL]
omit [Fintype V] in
lemma vM (g : A → V) (h : T ⊆ E) (i : V) : kV g T i ≤ kV g E i :=
 card_le_card (filter_subset_filter _ h)
def pair (p : A → A) (b : A) := ({b,p b} : Finset A)
def nX (p : A → A) (E : Finset A) (b : A) := E \ pair p b
namespace dx
variable (h : dx p E)
include h
lemma part (hb : b ∈ E) : pair p b ⊆ E :=
 insert_subset hb (singleton_subset_iff.mpr ((h.closed _).mpr hb))
lemma fR (b : A) : bc p (pair p b) := by
 intro a
 have hh : p a = b ↔ a = p b :=
  ⟨fun he => (h.inv a).symm.trans (congrArg p he),fun he => he ▸ h.inv b⟩
 simp only [pair,mem_insert,mem_singleton,hh,h.inv.injective.eq_iff,or_comm]
lemma smaller (b : A) : dx p (nX p E b) :=
 ⟨h.inv,h.closed.diff (h.fR b),fun _ ha => h.ne _ (mem_sdiff.mp ha).1⟩
end dx
def wt (c r : V → ℕ) := ∏ i, mu (c i) (r i)
def mass (g : A → V) (c : V → ℕ) (p : A → A) (E : Finset A) :=
 ∑ T ∈ classes E p, wt c (kV g T)
end ab.ah
namespace ab.ah
open Real Finset an
open scoped Classical
variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
 {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}
namespace dx
variable (h : dx p E)
include h
lemma mE (hb : b ∈ E) {T : Finset A} (ht : T ∈ classes E p) :
  b ∈ T ↔ pair p b ⊆ T := by
 have := h.ne _ hb
 exact ⟨fun h1 => insert_subset h1 (singleton_subset_iff.mpr (((aZ.mp ht).2 b).mpr h1)),
  fun h1 => h1 (by simp [pair])⟩
lemma r4 (hb : b ∈ E) :
  (classes E p).filter (fun T => b ∉ T) = classes (nX p E b) p := by
 have := h.ne _ hb
 ext T
 rw [mem_filter,aZ,aZ]
 refine ⟨fun ⟨⟨hs,ht⟩,hn⟩ => ⟨fun a ha => mem_sdiff.mpr ⟨hs ha,?_⟩,ht⟩,
  fun ⟨hs,ht⟩ => ⟨⟨hs.trans sdiff_subset,ht⟩,fun h' => (mem_sdiff.mp (hs h')).2 (by simp [pair])⟩⟩
 simp only [pair,mem_insert,mem_singleton]
 rintro (rfl|rfl)
 ·exact hn ha
 ·exact hn ((ht _).mp ha)
lemma ss (hb : b ∈ E) (f : Finset A → ℝ) :
  (∑ T ∈ (classes E p).filter (fun T => b ∈ T), f T) =
    ∑ T ∈ classes (nX p E b) p, f (T ∪ pair p b) := by
 symm
 apply sum_bij' (fun T _ => T ∪ pair p b) (fun T _ => T \ pair p b)
 ·intro T ht
  obtain ⟨hs,ht⟩ := aZ.mp ht
  exact mem_filter.mpr ⟨aZ.mpr ⟨union_subset (hs.trans sdiff_subset) (h.part hb),
   ht.union (h.fR b)⟩,by simp [pair]⟩
 ·intro T ht
  obtain ⟨hs,_⟩ := mem_filter.mp ht
  obtain ⟨hs,ht⟩ := aZ.mp hs
  exact aZ.mpr ⟨sdiff_subset_sdiff hs le_rfl,ht.diff (h.fR b)⟩
 ·intro T ht
  have hd : Disjoint T (pair p b) := sdiff_disjoint.mono_left (aZ.mp ht).1
  ext x
  simp only [mem_sdiff,mem_union]
  exact ⟨fun hh => hh.1.resolve_right hh.2, fun hx => ⟨.inl hx,disjoint_left.mp hd hx⟩⟩
 ·intro T ht
  obtain ⟨hu,hb'⟩ := mem_filter.mp ht
  exact sdiff_union_of_subset ((h.mE hb hu).mp hb')
 ·intro T _
  rfl
end dx
end ab.ah
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
abbrev eI (V : Type) := V → Finset V
abbrev fJ (V : Type) := V → V → V
def ay (G : SimpleGraph V) (S : Finset V) (i : V) :=
 if i ∈ S then dE G i ∩ S else ∅
def size (G : SimpleGraph V) (S : Finset V) (i : V) := (ay G S i).card
def aA (G : SimpleGraph V) := Fintype.piFinset fun i => an.all (dE G i)
def accepts (X : eI V) (m : fJ V) := ∀ i, an.bc (m i) (X i)
structure av (G : SimpleGraph V) (S : Finset V) (X : eI V) : Prop where
 sub : ∀ i, X i ⊆ ay G S i
 sym : ∀ i j, j ∈ X i ↔ i ∈ X j
def du (G : SimpleGraph V) (S : Finset V) := univ.filter (av G S)
def f5 (G : SimpleGraph V) (S : Finset V) (m : fJ V) :=
 (du G S).filter fun X => accepts X m
def cm (G : SimpleGraph V) (S : Finset V) (m : fJ V) := ((f5 G S m).card:ℝ)
def total (G : SimpleGraph V) (S : Finset V) := ∑ m ∈ aA G, cm G S m
def F (G : SimpleGraph V) (S : Finset V) := total G S / (aA G).card
def used (G : SimpleGraph V) (X : eI V) := Fintype.piFinset fun i => an.keep (dE G i) (X i)
variable {m : fJ V} {X : eI V} {i j : V}
@[simp] lemma aR : j ∈ ay G S i ↔ i ∈ S ∧ j ∈ S ∧ G.Adj i j := by
 by_cases hi : i ∈ S <;> simp [ay,hi,and_comm]
@[simp] lemma js (G : SimpleGraph V) (i : V) : ay G univ i = dE G i := by
 ext; simp
lemma f3 (G : SimpleGraph V) (S : Finset V) (i : V) : ay G S i ⊆ dE G i :=
 fun _ h => bh.mpr (aR.mp h).2.2
lemma dr : j ∈ ay G S i ↔ i ∈ ay G S j := by
 rw [aR,aR]
 exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩,fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩⟩
lemma dj (G : SimpleGraph V) (S : Finset V) (i : V) : i ∉ ay G S i :=
 fun h => (aR.mp h).2.2.ne rfl
lemma size_le (G : SimpleGraph V) (S : Finset V) (i : V) : size G S i ≤ deg G i :=
 card_le_card (f3 G S i)
@[simp] lemma ee : m ∈ aA G ↔ ∀ i, bt (dE G i) (m i) := by
 simp [aA,Fintype.mem_piFinset]
@[simp] lemma a7 : X ∈ du G S ↔ av G S X := by simp [du]
@[simp] lemma eM : X ∈ f5 G S m ↔ av G S X ∧ accepts X m := by
 simp [f5]
@[simp] lemma lx : m ∈ used G X ↔ m ∈ aA G ∧ accepts X m := by
 simp [used,Fintype.mem_piFinset,accepts,forall_and]
lemma av.il (h : av G S X) (i : V) : X i ⊆ dE G i :=
 (h.sub i).trans (f3 G S i)
lemma wg (G : SimpleGraph V) (S : Finset V) (m : fJ V) : 1 ≤ cm G S m := by
 have h : (fun _ : V => (∅ : Finset V)) ∈ f5 G S m := by
  rw [eM]
  exact ⟨⟨fun _ => empty_subset _,fun _ _ => by simp⟩,fun _ _ => by simp⟩
 unfold cm
 exact_mod_cast (show 1 ≤ (f5 G S m).card from card_pos.mpr ⟨_,h⟩)
lemma fX (h : ag G) : 0 < (aA G).card := by
 rw [aA,Fintype.card_piFinset]
 exact prod_pos (fun i _ => by rw [dm]; exact count_pos.mpr (h i))
lemma tk (h : ag G) (S : Finset V) : 0 < total G S :=
 sum_pos (fun _ _ => zero_lt_one.trans_le (wg _ _ _)) (card_pos.mp (fX h))
lemma kN (h : ag G) (S : Finset V) : 0 < F G S :=
 div_pos (tk h _) (by exact_mod_cast fX h)
end ab.aj
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {A V : Type} {E D : Finset A} {p : A → A} {a : A}
def entry (f g : A → ℝ) (D : Finset A) (a : A) := if a ∈ D then f a else g a
lemma prod_pair (h : dx p E) (ha : a ∈ E) (u : A → ℝ) :
  ∏ b ∈ E, u b = u a * u (p a) * ∏ b ∈ nX p E a, u b := by
 have hm := prod_sdiff (f:=u) (h.part ha)
 rw [pair,prod_insert (by simp [(h.ne a ha).symm]),prod_singleton,mul_comm] at hm
 exact hm.symm
lemma n8 (h : dx p E) (ha : a ∈ E) (f g : A → ℝ)
  (_hd : D ∈ classes (nX p E a) p) :
  ∏ b ∈ E, entry f g (D ∪ pair p a) b =
   f a * f (p a) * ∏ b ∈ nX p E a, entry f g D b := by
 rw [prod_pair h ha,show entry f g (D ∪ pair p a) a = f a from if_pos (by simp [pair]),
  show entry f g (D ∪ pair p a) (p a) = f (p a) from if_pos (by simp [pair])]
 refine congrArg _ (prod_congr rfl fun b hb => ?_)
 simp only [entry,mem_union,(mem_sdiff.mp hb).2,or_false]
lemma lJ (h : dx p E) (ha : a ∈ E) (f g : A → ℝ)
  (hd : D ∈ classes (nX p E a) p) :
  ∏ b ∈ E, entry f g D b =
   g a * g (p a) * ∏ b ∈ nX p E a, entry f g D b := by
 have hs : ∀ x ∈ pair p a, x ∉ D :=
  fun _ hx hh => (mem_sdiff.mp ((aZ.mp hd).1 hh)).2 hx
 rw [prod_pair h ha,show entry f g D a = g a from if_neg (hs _ (by simp [pair])),
  show entry f g D (p a) = g (p a) from if_neg (hs _ (by simp [pair]))]
lemma kn (h : dx p E) (u f g : A → ℝ)
  (he : ∀ a ∈ E, u a * u (p a) = f a * f (p a) + g a * g (p a)) :
  ∏ a ∈ E, u a = ∑ D ∈ classes E p, ∏ b ∈ E, entry f g D b := by
 induction E using Finset.strongInductionOn with
 | _ E ih =>
  rcases E.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  ·have hh : bc p ∅ := fun _ => by simp
   have hz : classes (∅ : Finset A) p = {∅} := by simp [classes,hh]
   simp [hz]
  have hs : nX p E a ⊂ E :=
   ⟨sdiff_subset,fun ht => (mem_sdiff.mp (ht ha)).2 (by simp [pair])⟩
  have ht := ih _ hs (h.smaller a) (fun b hb => he b (hs.1 hb))
  rw [prod_pair h ha,he a ha,ht,add_mul,mul_sum,mul_sum,
   ← sum_filter_add_sum_filter_not (classes E p) (fun D => a ∈ D),
   h.r4 ha,h.ss ha]
  exact congrArg₂ (·+·) (sum_congr rfl fun D hd => (n8 h ha f g hd).symm)
   (sum_congr rfl fun D hd => (lJ h ha f g hd).symm)
end ab.af
namespace ab.an
open Real Finset
open scoped Classical
variable {V : Type} {S A : Finset V} {p : V → V} {x : V}
structure dA (S A : Finset V) (p : V → V) : Prop extends bt S p where
 flip : ∀ x ∈ S, (p x ∈ A ↔ x ∉ A)
lemma dA.wm (h : dA S A p) (ha : A ⊆ S) (hx : x ∈ A) : p x ∈ S \ A :=
 mem_sdiff.mpr ⟨h.dY (ha hx),fun he => (h.flip x (ha hx)).mp he hx⟩
lemma dA.uS (h : dA S A p) (hx : x ∈ S \ A) : p x ∈ A :=
 (h.flip x (mem_sdiff.mp hx).1).mpr (mem_sdiff.mp hx).2
def dA.toEquiv (h : dA S A p) (ha : A ⊆ S) : (↥A ≃ ↥(S \ A)) where
 toFun x := ⟨p x,h.wm ha x.property⟩
 invFun y := ⟨p y,h.uS y.property⟩
 left_inv _ := Subtype.ext (h.inv _)
 right_inv _ := Subtype.ext (h.inv _)
lemma dA.balance (h : dA S A p) (ha : A ⊆ S) : 2*A.card = S.card := by
 have he := Fintype.card_congr (h.toEquiv ha)
 rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset ha] at he
 have := card_le_card ha
 omega
def bY (e : ↥A ≃ ↥(S \ A)) (x : V) : V :=
 if h : x ∈ A then e ⟨x,h⟩ else if h : x ∈ S \ A then e.symm ⟨x,h⟩ else x
lemma eS (e : ↥A ≃ ↥(S \ A)) (hx : x ∈ A) :
  bY (S:=S) (A:=A) e x = (e ⟨x,hx⟩).val := by
 rw [bY,dif_pos hx]
lemma e8 (e : ↥A ≃ ↥(S \ A)) (hx : x ∈ S \ A) :
  bY (S:=S) (A:=A) e x = (e.symm ⟨x,hx⟩).val := by
 rw [bY,dif_neg (mem_sdiff.mp hx).2,dif_pos hx]
lemma oW (ha : A ⊆ S) (e : ↥A ≃ ↥(S \ A)) :
  dA S A (bY e) := by
 have ho (x : V) (hx : x ∉ S) : bY e x = x := by
  rw [bY,dif_neg (fun h => hx (ha h)),dif_neg (fun h => hx (mem_sdiff.mp h).1)]
 have hf (x : V) (hx : x ∈ S) : bY e x ∈ A ↔ x ∉ A := by
  by_cases h : x ∈ A
  ·rw [eS e h]
   exact iff_of_false (mem_sdiff.mp (e ⟨x,h⟩).property).2 (not_not.mpr h)
  ·have hh := mem_sdiff.mpr ⟨hx,h⟩
   rw [e8 e hh]
   exact iff_of_true (e.symm ⟨x,hh⟩).property h
 refine ⟨⟨?_,?_⟩,hf⟩
 ·intro x
  by_cases hx : x ∈ S
  ·by_cases h : x ∈ A
   ·rw [eS e h,e8 e (e ⟨x,h⟩).property]
    simp
   ·have hh := mem_sdiff.mpr ⟨hx,h⟩
    rw [e8 e hh,eS e (e.symm ⟨x,hh⟩).property]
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
end ab.an
namespace ab.an
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S A : Finset V} {p : V → V}
def cross (S A : Finset V) := univ.filter (dA S A)
@[simp] lemma gv : p ∈ cross S A ↔ dA S A p := by simp [cross]
def rM (ha : A ⊆ S) : ↥(cross S A) ≃ (↥A ≃ ↥(S \ A)) where
 toFun p := (gv.mp p.property).toEquiv ha
 invFun e := ⟨bY e,gv.mpr (oW ha e)⟩
 left_inv p := by
  have h := gv.mp p.property
  apply Subtype.ext
  funext i
  change bY (h.toEquiv ha) i = p.val i
  by_cases hi : i ∈ A
  ·rw [eS _ hi]; rfl
  by_cases hs : i ∈ S
  ·rw [e8 _ (mem_sdiff.mpr ⟨hs,hi⟩)]; rfl
  rw [bY,dif_neg hi,dif_neg (fun h => hs (mem_sdiff.mp h).1),h.iP hs]
 right_inv e := by
  ext x
  exact eS e x.property
lemma r9 (ha : A ⊆ S) (hb : 2*A.card = S.card) :
  (cross S A).card = (S.card/2).factorial := by
 have h : Fintype.card ↥A = Fintype.card ↥(S \ A) := by
  rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset ha]
  omega
 obtain ⟨e⟩ := Fintype.card_eq.mp h
 have hh := Fintype.card_congr (rM ha)
 rw [Fintype.card_equiv e,Fintype.card_coe,Fintype.card_coe,show A.card=S.card/2 by omega] at hh
 exact hh
end ab.an
namespace ab.an
open Real Finset
open scoped Classical
variable {V : Type} {p q : V → V} {S : Finset V}
def orbit (f : V → V) (x : V) : Set V :=
 {y | ∃ i : ℕ, (f^[i]) x = y ∨ (f^[i]) y = x}
lemma rh (f : V → V) (x : V) : x ∈ orbit f x := ⟨0,Or.inl rfl⟩
lemma rA {f : V → V} (hf : Function.Injective f) (x : V) :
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
lemma mW (hp : bt S p) (hq : bt S q) (n : ℕ) {x : V} (hx : x ∈ S) :
  ((p ∘ q)^[n]) x ≠ q x := by
 induction n using Nat.strong_induction_on generalizing x with
 | h n ih =>
  rcases n with _|(_|m)
  ·exact ((hq.move x).mpr hx).symm
  ·exact (hp.move _).mpr (hq.dY hx)
  ·intro h
   rw [Function.iterate_succ_apply',Function.comp_apply,
    Function.iterate_succ_apply] at h
   have h1 := congrArg p h
   rw [hp.inv] at h1
   have h2 := congrArg q h1
   rw [hq.inv] at h2
   exact ih m (by omega) (hp.dY (hq.dY hx)) h2
lemma vm (hp : bt S p) (hq : bt S q) {x : V} (hx : x ∈ S) :
  orbit (p ∘ q) x ≠ orbit (p ∘ q) (q x) := by
 intro he
 have hu := rh (p ∘ q) (q x)
 rw [← he] at hu
 obtain ⟨n,h|h⟩ := hu
 ·exact mW hp hq n hx h
 ·exact mW hp hq n (hq.dY hx) (h.trans (hq.inv x).symm)
def select (s : Set (Set V)) : Set V :=
 if h : ∃ c, c ∈ s then Classical.choose h else ∅
def fh (a b : Set V) : Prop := select {a,b} = a
lemma kS {a b : Set V} (h : a ≠ b) : fh b a ↔ ¬fh a b := by
 unfold fh
 have hm : select {a,b} ∈ ({a,b} : Set (Set V)) := by
  have hh : ∃ c : Set V, c ∈ ({a,b} : Set (Set V)) := ⟨a,by simp⟩
  rw [select,dif_pos hh]
  exact Classical.choose_spec hh
 rw [Set.pair_comm b a]
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
 rcases hm with he|he
 ·simp [he,h]
 ·simp [he,h.symm]
lemma rW (hp : bt S p) (hq : bt S q) :
  ∃ c : V → Prop, ∀ x ∈ S, (c (p x) ↔ ¬c x) ∧ (c (q x) ↔ ¬c x) := by
 let f := p ∘ q
 have hi : Function.Injective f := hp.inv.injective.comp hq.inv.injective
 refine ⟨fun x => fh (orbit f x) (orbit f (q x)),?_⟩
 intro x hx
 have hh := kS (vm hp hq hx)
 have he (y : V) : orbit f (p y) = orbit f (q y) := by
  have h := rA hi (q y)
  rwa [show f (q y) = p y by simp only [f,Function.comp_apply,hq.inv y]] at h
 dsimp only
 rw [← he (p x),hp.inv,hq.inv,he x]
 exact ⟨hh,hh⟩
end ab.an
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : fJ V} {X : eI V}
def flags (G : SimpleGraph V) : Finset (V × V) := univ.filter fun x => G.Adj x.1 x.2
def reverse (G : SimpleGraph V) (x : V × V) := if G.Adj x.1 x.2 then x.swap else x
def gy (m : fJ V) (x : V × V) := (x.1, m x.1 x.2)
def pS (G : SimpleGraph V) (X : eI V) (m : fJ V) := ∀ i, dA (dE G i) (X i) (m i)
def directed (G : SimpleGraph V) := univ.filter (aO G)
def compatible (G : SimpleGraph V) (m : fJ V) := (directed G).filter fun X => pS G X m
@[simp] lemma nF : X ∈ directed G ↔ aO G X := by simp [directed]
@[simp] lemma cv : X ∈ compatible G m ↔ aO G X ∧ pS G X m := by
 simp [compatible]
@[simp] lemma jc {i j : V} : (i,j) ∈ flags G ↔ G.Adj i j := by simp [flags]
lemma hE (G : SimpleGraph V) : bt (flags G) (reverse G) := by
 constructor
 ·rintro ⟨i,j⟩
  by_cases h : G.Adj i j
  ·simp [reverse,h,h.symm]
  ·simp [reverse,h]
 ·rintro ⟨i,j⟩
  by_cases h : G.Adj i j
  ·simp [reverse,h,h.ne']
  ·simp [reverse,h]
lemma o3 (hm : m ∈ aA G) : bt (flags G) (gy m) := by
 have h := ee.mp hm
 constructor
 ·rintro ⟨i,j⟩
  exact Prod.ext rfl ((h i).inv j)
 ·rintro ⟨i,j⟩
  simp [gy,(h i).move]
lemma i9 (hm : m ∈ aA G) : (compatible G m).Nonempty := by
 obtain ⟨c,hc⟩ := rW (o3 hm) (hE G)
 let X := fun i => (dE G i).filter (fun j => c (i,j))
 have hx (i j : V) : j ∈ X i ↔ G.Adj i j ∧ c (i,j) := by simp [X]
 have hr (i j : V) (e : G.Adj i j) : c (j,i) ↔ ¬c (i,j) := by
  simpa only [reverse,if_pos e,Prod.swap_prod_mk] using (hc _ (jc.mpr e)).2
 refine ⟨X,cv.mpr ⟨⟨?_,?_⟩,?_⟩⟩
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
  have h := ee.mp hm i
  refine ⟨h,fun j hj => ?_⟩
  have h1 := (hc (i,j) (jc.mpr (bh.mp hj))).1
  rw [hx,hx,and_iff_right (bh.mp (h.dY hj)),and_iff_right (bh.mp hj)]
  exact h1
lemma pS.balanced (h : pS G X m) (hp : aO G X) : Balanced G X :=
 fun i => (h i).balance (hp.sub i)
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : fJ V} {X Y : eI V}
def aL (X Y : eI V) := fun i => symmDiff (Y i) (X i)
omit [Fintype V] in
lemma dM (X Y : eI V) : aL X (aL X Y) = Y := by
 funext i
 exact symmDiff_symmDiff_cancel_right _ _
lemma lb (hx : ∀ i, X i ⊆ dE G i) (hy : ∀ i, Y i ⊆ dE G i) (i : V) :
  aL X Y i ⊆ dE G i := by
 intro j h
 rw [aL,mem_symmDiff] at h
 exact h.elim (fun h => hy i h.1) (fun h => hx i h.1)
lemma uO (hx : X ∈ compatible G m) (hy : Y ∈ compatible G m) :
  aL X Y ∈ f5 G univ m := by
 obtain ⟨hx,hp⟩ := cv.mp hx
 obtain ⟨hy,hq⟩ := cv.mp hy
 have hs := lb hx.sub hy.sub
 refine eM.mpr ⟨⟨?_,?_⟩,?_⟩
 ·simpa only [js] using hs
 ·intro i j
  by_cases h : G.Adj i j
  ·rw [aL,aL,mem_symmDiff,mem_symmDiff,hy.reverse h,hx.reverse h]
   tauto
  ·have h1 : j ∉ aL X Y i := fun h' => h (bh.mp (hs i h'))
   have h2 : i ∉ aL X Y j := fun h' => h (bh.mp (hs j h')).symm
   exact iff_of_false h1 h2
 ·intro i j
  by_cases hj : j ∈ dE G i
  ·rw [aL,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,(hq i).flip j hj]
   tauto
  ·rw [(hp i).iP hj]
lemma mj (hx : X ∈ compatible G m) (hy : Y ∈ f5 G univ m) :
  aL X Y ∈ compatible G m := by
 obtain ⟨hx,hp⟩ := cv.mp hx
 obtain ⟨hy,hq⟩ := eM.mp hy
 have hs := lb hx.sub hy.il
 have h (i j : V) (he : G.Adj i j) :
   j ∈ aL X Y i ↔ i ∉ aL X Y j := by
  rw [aL,aL,mem_symmDiff,mem_symmDiff,hx.reverse he,hy.sym i j]
  tauto
 refine cv.mpr ⟨⟨?_,?_⟩,?_⟩
 ·intro i j
  refine ⟨fun he => ?_,fun h' => h'.elim (fun a => bh.mp (hs i a))
   (fun a => (bh.mp (hs j a)).symm)⟩
  exact or_iff_not_imp_left.mpr (fun hn => (h j i he.symm).mpr hn)
 ·intro i j hj
  exact (h i j (bh.mp (hs i hj))).mp hj
 ·intro i
  refine ⟨(hp i).tobt,fun j hj => ?_⟩
  rw [aL,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,hq i j]
  tauto
lemma mx (hm : m ∈ aA G) :
  (f5 G univ m).card = (compatible G m).card := by
 obtain ⟨X,hx⟩ := i9 hm
 exact card_bij' (fun Y _ => aL X Y) (fun Y _ => aL X Y)
  (fun _ hy => mj hx hy) (fun _ hy => uO hx hy)
  (fun _ _ => dM _ _) (fun _ _ => dM _ _)
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {X Y : eI V} {m : fJ V} {T U : Finset (V × V)} {i j : V}
def bits (X : eI V) := univ.filter (fun x : V × V => x.2 ∈ X x.1)
def bs (T : Finset (V × V)) := fun i => univ.filter (fun j => (i,j) ∈ T)
@[simp] lemma aQ : (i,j) ∈ bits X ↔ j ∈ X i := by simp [bits]
@[simp] lemma bV : j ∈ bs T i ↔ (i,j) ∈ T := by simp [bs]
@[simp] lemma jw (T : Finset (V × V)) : bits (bs T) = T := by
 ext ⟨i,j⟩; simp
@[simp] lemma gs (X : eI V) : bs (bits X) = X := by
 ext i j; simp
lemma mN (T : Finset (V × V)) (i : V) :
  (T.filter (fun x => x.1 = i)).card = (bs T i).card := by
 refine card_bij' (fun x _ => x.2) (fun j _ => (i,j)) ?_ ?_ ?_ ?_
 ·rintro ⟨a,b⟩ h
  obtain ⟨h,e⟩ := mem_filter.mp h
  change a = i at e
  subst a
  exact bV.mpr h
 ·intro j h
  exact mem_filter.mpr ⟨bV.mp h,rfl⟩
 ·rintro ⟨a,b⟩ h
  exact Prod.ext (mem_filter.mp h).2.symm rfl
 ·intro _ _; rfl
lemma uT {T : Finset (V × V)} (hi : Set.InjOn Prod.fst (↑T : Set (V × V))) (i : V) :
  (bs T i).card ≤ 1 := by
 apply card_le_one.mpr
 intro a ha b hb
 exact congrArg Prod.snd (hi (bV.mp ha) (bV.mp hb) rfl)
lemma vy : bits X ⊆ bits Y ↔ ∀ i, X i ⊆ Y i := by
 constructor
 ·intro h i j hj
  exact aQ.mp (h (aQ.mpr hj))
 ·rintro h ⟨i,j⟩ hj
  exact aQ.mpr (h _ (aQ.mp hj))
lemma fy (h : ∀ i, X i ⊆ dE G i) : bits X ⊆ flags G := by
 rintro ⟨i,j⟩ h1
 exact jc.mpr (bh.mp (h _ (aQ.mp h1)))
lemma d1 : accepts X m ↔ bc (gy m) (bits X) := by
 constructor
 ·rintro h ⟨i,j⟩
  exact aQ.trans ((h i j).trans aQ.symm)
 ·intro h i j
  exact aQ.symm.trans ((h (i,j)).trans aQ)
lemma av.even (h : av G S X) : Even (bits X).card := by
 apply fU (hE G) (fy h.il)
 rintro ⟨i,j⟩
 by_cases he : G.Adj i j
 ·simpa only [reverse,if_pos he,Prod.swap_prod_mk,aQ] using (h.sym j i)
 ·simp [reverse,he]
lemma av.diff (hx : av G S X) (hy : av G S Y) :
  av G S (fun i => X i \ Y i) := by
 refine ⟨fun i => sdiff_subset.trans (hx.sub i),?_⟩
 intro i j
 simp only [mem_sdiff,hx.sym i j,hy.sym i j]
lemma av.aL (hx : av G S X) (hy : av G S Y) :
  av G S (aj.aL X Y) := by
 constructor
 ·intro i j hj
  rw [aj.aL,mem_symmDiff] at hj
  exact hj.elim (fun h => hy.sub i h.1) (fun h => hx.sub i h.1)
 ·intro i j
  simp only [aj.aL,mem_symmDiff,hx.sym i j,hy.sym i j]
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : eI V} {m : fJ V} {i j : V} {d : ℕ}
def inside (G : SimpleGraph V) (S : Finset V) : Finset (V × V) := bits (ay G S)
def bB (G : SimpleGraph V) (S : Finset V) :=
 an.qD (inside G S) (reverse G)
@[simp] lemma e9 : (i,j) ∈ inside G S ↔ j ∈ ay G S i := aQ
lemma rL (G : SimpleGraph V) (S : Finset V) :
  inside G S ⊆ flags G := fy (f3 G S)
lemma fS (h : j ∈ ay G S i) :
  bB G S (i,j) = (j,i) := by
 simp [bB,an.qD,h,reverse,(aR.mp h).2.2]
lemma s4 (G : SimpleGraph V) (S : Finset V) :
  bt (inside G S) (bB G S) := by
 apply (hE G).restrict (rL G S)
 rintro ⟨i,j⟩
 by_cases h : G.Adj i j
 ·simp only [reverse,if_pos h,Prod.swap_prod_mk,e9]
  exact dr
 ·simp [reverse,h]
lemma mh : bc (bB G S) (bits X) ↔
  ∀ i j, j ∈ ay G S i → (j ∈ X i ↔ i ∈ X j) := by
 constructor
 ·intro h i j e
  have hh := h (i,j)
  rw [fS e,aQ,aQ] at hh
  exact hh.symm
 ·rintro h ⟨i,j⟩
  by_cases e : j ∈ ay G S i
  ·rw [fS e,aQ,aQ]
   exact (h i j e).symm
  ·rw [(s4 G S).iP (mt e9.mp e)]
lemma nr : bits X ∈ classes (inside G S) (bB G S) ↔ av G S X := by
 rw [aZ,mh,inside,vy]
 constructor
 ·rintro ⟨h,k⟩
  refine ⟨h,fun i j => ?_⟩
  by_cases e : j ∈ ay G S i
  ·exact k _ _ e
  exact iff_of_false (fun hv => e (h i hv)) (fun hb => e (dr.mp (h j hb)))
 ·exact fun h => ⟨h.sub,fun i j _ => h.sym i j⟩
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {X : eI V}
def weight (G : SimpleGraph V) (X : eI V) := ∏ i, mu (deg G i) (X i).card
lemma nm (he : ag G) (h : ∀ i, X i ⊆ dE G i) :
  ((used G X).card:ℝ) = (aA G).card * weight G X := by
 rw [used,aA,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,
  weight,← prod_mul_distrib]
 exact prod_congr rfl fun i _ => v8 (he i) (h i)
lemma jR (G : SimpleGraph V) (X : eI V) :
  (aA G).filter (accepts X) = used G X := by
 ext; simp only [lx,mem_filter]
lemma eh (G : SimpleGraph V) (S : Finset V) (f : fJ V → ℝ) :
  ∑ m ∈ aA G, cm G S m*f m =
   ∑ X ∈ du G S, ∑ m ∈ used G X, f m := by
 have hh (m : fJ V) : cm G S m*f m =
   ∑ X ∈ du G S, if accepts X m then f m else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
 simp_rw [hh]
 rw [sum_comm]
 exact sum_congr rfl fun X _ => by rw [← sum_filter,jR]
lemma weights (he : ag G) (S : Finset V) :
  total G S = (aA G).card * ∑ X ∈ du G S, weight G X := by
 have hh := eh G S (fun _ => 1)
 simp only [mul_one,sum_const,nsmul_eq_mul] at hh
 rw [total,hh,mul_sum]
 exact sum_congr rfl fun X h => nm he (a7.mp h).il
lemma expansion (he : ag G) (S : Finset V) :
  F G S = ∑ X ∈ du G S, weight G X := by
 have hp : 0 < ((aA G).card : ℝ) := by exact_mod_cast fX he
 rw [F,weights he S,mul_div_cancel_left₀ _ hp.ne']
lemma wF (he : ag G) : F G ∅ = 1 := by
 let X := fun _ : V => (∅ : Finset V)
 have hx : du G ∅ = {X} := by
  ext Y
  rw [a7,mem_singleton]
  constructor
  ·intro h
   funext i
   exact subset_empty.mp (by simpa [ay] using h.sub i)
  ·rintro rfl
   exact ⟨fun _ => empty_subset _,fun _ _ => by simp [X]⟩
 rw [expansion he,hx,sum_singleton,weight]
 exact prod_eq_one fun i _ => oE (he i)
end ab.aj
namespace ab.ah
open Real Finset an
open scoped Classical
open aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
 {X Y : eI V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
 {p : V × V → V × V}
@[simp] lemma vA (X : eI V) (i : V) :
  kV Prod.fst (bits X) i = (X i).card := by
 rw [kV,gL,mN,gs]
lemma nU (G : SimpleGraph V) (X : eI V) :
  wt (deg G) (kV Prod.fst (bits X)) = weight G X := by
 simp [wt,weight]
lemma ry (he : ag G) (S : Finset V) :
  mass Prod.fst (deg G) (bB G S) (inside G S) = F G S := by
 rw [expansion he]
 symm
 refine sum_bij' (fun X _ => bits X) (fun T _ => bs T) ?_ ?_
  (fun X _ => gs _) (fun T _ => jw _)
  (fun X _ => (nU G X).symm)
 ·intro X hx
  rwa [nr,← a7]
 ·intro T ht
  rwa [a7,← nr,jw]
local instance : DecidableEq (V × V) := Classical.typeDecidableEq _
end ab.ah
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {A V : Type} {E D : Finset A} {p : A → A} {a : A}
variable [Fintype V]
lemma lT (r : A → V) (E : Finset A) (f : V → ℝ) :
  ∏ a ∈ E, f (r a) = ∏ i, f i ^ kV r E i := by
 rw [← prod_fiberwise_of_maps_to (s:=E) (t:=univ) (g:=r) (fun _ _ => mem_univ _)]
 refine prod_congr rfl fun i _ => ?_
 rw [kV,gL,← prod_const]
 exact prod_congr rfl fun a ha => congrArg f (mem_filter.mp ha).2
omit [Fintype V] in
lemma r0 (r : A → V) (hd : D ⊆ E) (i : V) :
  kV r (E \ D) i = kV r E i - kV r D i := by
 have hh : gL r (E \ D) i = gL r E i \ gL r D i := by
  ext a; simp; tauto
 rw [kV,hh,card_sdiff_of_subset (show gL r D i ⊆ gL r E i from filter_subset_filter _ hd)]
 rfl
lemma rJ (r : A → V) (hd : D ⊆ E) (f g : V → ℝ) :
  ∏ b ∈ E, entry (f ∘ r) (g ∘ r) D b =
   ∏ i, g i ^ (kV r E i-kV r D i) * f i ^ kV r D i := by
 rw [← prod_sdiff (f:=entry (f ∘ r) (g ∘ r) D) hd]
 have h1 : ∏ b ∈ E \ D, entry (f ∘ r) (g ∘ r) D b = ∏ b ∈ E \ D, g (r b) :=
  prod_congr rfl fun b hb => if_neg (mem_sdiff.mp hb).2
 have h2 : ∏ b ∈ D, entry (f ∘ r) (g ∘ r) D b = ∏ b ∈ D, f (r b) :=
  prod_congr rfl fun b hb => if_pos hb
 rw [h1,h2,lT,lT,← prod_mul_distrib]
 exact prod_congr rfl fun i _ => by rw [r0 r hd]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
def interval := Set.Ioo (-(π/2)) (π/2)
def uniform : Measure ℝ := (ENNReal.ofReal π)⁻¹ • volume.restrict interval
instance : IsProbabilityMeasure uniform := by
 refine ⟨?_⟩
 rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
  interval,Real.volume_Ioo,show π/2 - -(π/2) = π by ring]
 exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr pi_pos) ENNReal.ofReal_ne_top
lemma aF (f : ℝ → ℝ) :
  ∫ x, f x ∂uniform = (∫ x in (-(π/2))..(π/2), f x) / π := by
 rw [uniform,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal pi_pos.le,
  smul_eq_mul,interval,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
  intervalIntegral.integral_of_le (by linarith [pi_pos] : -(π/2) ≤ π/2),div_eq_inv_mul _ π]
lemma gK (f : ℝ → ℝ) :
  ∫ x, f x ∂uniform = Angle.mean (fun x => f (x-π/2)) := by
 rw [aF,Angle.mean,intervalIntegral.integral_comp_sub_right,
  zero_sub,show π-π/2 = π/2 by ring]
lemma p8 (f : ℝ → ℝ) :
  ∫ x, f (-x) ∂uniform = ∫ x, f x ∂uniform := by
 rw [aF,aF,intervalIntegral.integral_comp_neg,neg_neg]
lemma nA (d : ℕ) : ∫ x, cos x ^ d ∂uniform = Angle.H d := by
 rw [gK,Angle.H]
 simp only [Real.cos_sub_pi_div_two]
lemma sQ (a j : ℕ) :
  ∫ x, cos x ^ a * sin x ^ (2*j) ∂uniform = Angle.cr a j := by
 rw [gK,Angle.cr]
 simp only [Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two,Even.neg_pow (even_two_mul j)]
lemma mq {d k : ℕ} (he : Even d) (hk : k ≤ d) :
  (∫ x, cos x ^ (d-k) * sin x ^ k ∂uniform) = Angle.H d * mu d k := by
 by_cases h : Even k
 ·obtain ⟨j,rfl⟩ := h
  rw [← two_mul,sQ]
  exact (lO he (by omega)).symm
 ·have hz : count k = 0 := Nat.eq_zero_of_not_pos (mt count_pos.mp h)
  have ho : Odd k := Nat.not_even_iff_odd.mp h
  have hv := p8 (fun x => cos x ^ (d-k) * sin x ^ k)
  simp only [cos_neg,sin_neg,ho.neg_pow,mul_neg,integral_neg] at hv
  rw [mu,hz,Nat.cast_zero,zero_mul,zero_div,mul_zero]
  linarith only [hv]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
def high (a : V × V) : Prop := Fintype.equivFin V a.1 < Fintype.equivFin V a.2
def branch (x : V → ℝ) (a : V × V) := if high a then cos (x a.1 - x a.2) else 1
def kernel (G : SimpleGraph V) (x : V → ℝ) :=
 ∏ a ∈ inside G univ, branch x a
def monomial (G : SimpleGraph V) (D : Finset (V × V)) (x : V → ℝ) :=
 ∏ i, cos (x i) ^ (deg G i - kV Prod.fst D i) * sin (x i) ^ kV Prod.fst D i
lemma qA (h : i ≠ j) (x : V → ℝ) :
  branch x (i,j) * branch x (j,i) = cos (x i-x j) := by
 rcases lt_or_gt_of_ne (fun hh => h ((Fintype.equivFin V).injective hh)) with hl|hl
 ·simp [branch,high,hl,hl.not_gt]
 ·simp [branch,high,hl,hl.not_gt]
  rw [← neg_sub,cos_neg]
lemma sP (G : SimpleGraph V) (i : V) :
  kV Prod.fst (inside G univ) i = deg G i := by
 rw [inside,vA,js]
 rfl
lemma ql (G : SimpleGraph V) (x : V → ℝ) :
  kernel G x = ∑ D ∈ classes (inside G univ) (bB G univ), monomial G D x := by
 have hh := s4 G univ
 have hp : dx (bB G univ) (inside G univ) :=
  ⟨hh.inv,hh.k8,fun a => (hh.move a).mpr⟩
 have ht (a) (ha : a ∈ inside G univ) :
   branch x a * branch x (bB G univ a) =
    ((sin ∘ x) ∘ Prod.fst) a * ((sin ∘ x) ∘ Prod.fst) (bB G univ a) +
    ((cos ∘ x) ∘ Prod.fst) a * ((cos ∘ x) ∘ Prod.fst) (bB G univ a) := by
  obtain ⟨i,j⟩ := a
  have hj := e9.mp ha
  rw [fS hj,qA (aR.mp hj).2.2.ne,cos_sub,add_comm]
  rfl
 rw [kernel,kn hp _ _ _ ht]
 apply sum_congr rfl
 intro D hd
 rw [rJ _ (aZ.mp hd).1]
 simp only [sP,Function.comp_apply,monomial]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
def box (V : Type) [Fintype V] : Measure (V → ℝ) := Measure.pi fun _ => uniform
instance (V : Type) [Fintype V] : IsProbabilityMeasure (box V) := by unfold box; infer_instance
lemma c9 : ∀ᵐ x ∂uniform, x ∈ interval := by
 unfold uniform
 apply Measure.ae_smul_measure
 exact ae_restrict_mem measurableSet_Ioo
lemma eW (V : Type) [Fintype V] :
  ∀ᵐ x ∂box V, ∀ i, x i ∈ interval := by
 rw [ae_all_iff]
 intro i
 exact (measurePreserving_eval (fun _ : V => uniform) i).quasiMeasurePreserving.ae c9
lemma tensor (f : V → ℝ → ℝ) :
  (∫ x, ∏ i, f i (x i) ∂box V) = ∏ i, ∫ x, f i x ∂uniform :=
 integral_fintype_prod_eq_prod (E:=fun _ : V => ℝ) (μ:=fun _ => uniform) f
lemma bg {f : (V → ℝ) → ℝ} (hf : Measurable f) {c : ℝ}
  (h : ∀ x, (∀ i, x i ∈ interval) → |f x| ≤ c) : Integrable f (box V) := by
 apply Integrable.of_bound hf.aestronglyMeasurable c
 filter_upwards [eW V] with x hx
 rw [Real.norm_eq_abs]
 exact h x hx
lemma g5 (s t : V → ℕ) :
  Integrable (fun x => ∏ i, cos (x i) ^ s i * sin (x i) ^ t i) (box V) := by
 apply bg (c:=1) (by fun_prop)
 intro x _
 rw [Finset.abs_prod]
 apply prod_le_one (fun _ _ => abs_nonneg _)
 intro i _
 rw [abs_mul,abs_pow,abs_pow]
 exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)) (by positivity)
  (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))
lemma iq (he : ag G) {D : Finset (V × V)}
  (hd : D ⊆ inside G univ) :
  (∫ x, monomial G D x ∂box V) =
    (∏ i, Angle.H (deg G i))* wt (deg G) (kV Prod.fst D) := by
 let f := fun i t => cos t ^ (deg G i-kV Prod.fst D i)*sin t ^ kV Prod.fst D i
 rw [show monomial G D = fun x => ∏ i, f i (x i) from rfl,tensor,wt,← prod_mul_distrib]
 refine prod_congr rfl fun i _ => mq (he i) ?_
 exact (vM Prod.fst hd i).trans_eq (sP G i)
lemma fourier (he : ag G) : (∫ x, kernel G x ∂box V) =
  (∏ i, Angle.H (deg G i)) * F G univ := by
 simp_rw [ql]
 have hm (D : Finset (V × V)) : Integrable (monomial G D) (box V) :=
  g5 (fun i => deg G i - kV Prod.fst D i) (kV Prod.fst D)
 rw [integral_finsetSum _ (fun D _ => hm D),← ry he,mass,mul_sum]
 exact sum_congr rfl fun _ hd => iq he (aZ.mp hd).1
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
def cM (S : Finset V) := (S ×ˢ S).filter high
lemma aD {a : V × V} (ha : a ∈ cM S) :
  a.1 ∈ S ∧ a.2 ∈ S ∧ a.1 ≠ a.2 := by
 obtain ⟨hh,ht⟩ := mem_filter.mp ha
 exact ⟨(mem_product.mp hh).1,(mem_product.mp hh).2,
  fun h => (show Fintype.equivFin V a.1 ≠ Fintype.equivFin V a.2 from ne_of_lt ht)
   (congrArg _ h)⟩
lemma ke {M : Type} [CommMonoid M] (hi : i ∉ S) (f : V → V → M)
  (hs : ∀ a b, f a b = f b a) :
  (∏ a ∈ cM (insert i S), f a.1 a.2) = (∏ j ∈ S, f i j) * ∏ a ∈ cM S, f a.1 a.2 := by
 simp only [cM,prod_filter,prod_product,prod_insert hi,high,lt_self_iff_false,if_false,
  one_mul,prod_mul_distrib,← mul_assoc]
 congr 1
 rw [← prod_mul_distrib]
 refine prod_congr rfl fun j hj => ?_
 have he : Fintype.equivFin V i ≠ Fintype.equivFin V j :=
  fun h => hi (((Fintype.equivFin V).injective h).symm ▸ hj)
 rcases lt_or_gt_of_ne he with h|h
 ·simp [h,h.not_gt]
 ·simp [h,h.not_gt,hs j i]
lemma bW {M : Type} [AddCommMonoid M] (hi : i ∉ S) (f : V → V → M)
  (hs : ∀ a b, f a b = f b a) :
  (∑ a ∈ cM (insert i S), f a.1 a.2) = (∑ j ∈ S, f i j) + ∑ a ∈ cM S, f a.1 a.2 := by
 simp only [cM,sum_filter,sum_product,sum_insert hi,high,lt_self_iff_false,if_false,
  zero_add,sum_add_distrib,← add_assoc]
 congr 1
 rw [← sum_add_distrib]
 refine sum_congr rfl fun j hj => ?_
 have he : Fintype.equivFin V i ≠ Fintype.equivFin V j :=
  fun h => hi (((Fintype.equivFin V).injective h).symm ▸ hj)
 rcases lt_or_gt_of_ne he with h|h
 ·simp [h,h.not_gt]
 ·simp [h,h.not_gt,hs j i]
lemma gA (S : Finset V) :
  ((cM S).card:ℝ) = S.card * ((S.card:ℝ)-1)/2 := by
 induction S using Finset.induction_on with
 | empty => simp [cM]
 | @insert i S hi ih =>
  have hh := bW hi (fun _ _ => (1:ℝ)) (fun _ _ => rfl)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [hh,ih,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  ring
lemma pj (f : V → ℝ) (S : Finset V) :
  (∑ a ∈ cM S, (f a.1 + f a.2)) = ((S.card:ℝ)-1) * ∑ i ∈ S, f i := by
 induction S using Finset.induction_on with
 | empty => simp [cM]
 | @insert i S hi ih =>
  rw [bW hi (fun i j => f i + f j) (fun i j => add_comm _ _),ih,
   card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_add_distrib,sum_const,
   nsmul_eq_mul,sum_insert hi]
  ring
lemma vP (x : V → ℝ) (S : Finset V) :
  (∑ i ∈ S, x i)^2 = (∑ i ∈ S, (x i)^2) + ∑ a ∈ cM S, 2*x a.1*x a.2 := by
 induction S using Finset.induction_on with
 | empty => simp [cM]
 | @insert i S hi ih =>
  rw [sum_insert hi,sum_insert hi,add_sq,ih,
   bW hi (fun i j => 2*x i*x j) (fun i j => by ring),← mul_sum]
  ring
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
def pm (σ : V → Bool) (x : V → ℝ) (i : V) := if σ i then x i else -x i
def cp (i : V) (σ : V → Bool) := Function.update σ i (!σ i)
omit [Fintype V] in
lemma rm (i : V) : Function.Involutive (cp i) := by
 intro σ
 simp [cp]
omit [Fintype V] in
lemma sZ (i : V) (x : V → ℝ) (σ : V → Bool) :
  pm (cp i σ) x i = -pm σ x i := by
 cases h : σ i <;> simp [pm,cp,h]
omit [Fintype V] in
lemma pQ (hne : i ≠ j) (x : V → ℝ) (σ : V → Bool) :
  pm (cp i σ) x j = pm σ x j := by
 simp [pm,cp,hne.symm]
omit [Fintype V] in
lemma xB (hx : x i ∈ interval) (σ : V → Bool) : pm σ x i ∈ interval := by
 unfold pm
 split
 ·exact hx
 exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
omit [Fintype V] in
lemma xQ (σ : V → Bool) (x : V → ℝ) (i : V) :
  pm σ x i ^ 2 = x i ^ 2 := by unfold pm; split <;> simp
omit [Fintype V] in
lemma vo (σ : V → Bool) (x : V → ℝ) (i : V) :
  cos (pm σ x i) = cos (x i) := by unfold pm; split <;> simp
omit [Fintype V] in
lemma xg (σ : V → Bool) (x : V → ℝ) (i : V) :
  tan (pm σ x i) ^ 2 = tan (x i) ^ 2 := by unfold pm; split <;> simp
def bl (V : Type) [Fintype V] : ℝ := Fintype.card (V → Bool)
lemma ef (V : Type) [Fintype V] : 0 < bl V := by
 unfold bl
 exact_mod_cast Fintype.card_pos
lemma lr (i : V) (f : (V → Bool) → ℝ) {C : ℝ}
  (h : ∀ σ, f σ + f (cp i σ) = C) :
  (∑ σ, f σ) = bl V * C / 2 := by
 have hs : ∑ σ, f (cp i σ) = ∑ σ, f σ := Equiv.sum_comp (rm i).toPerm f
 have ht := sum_congr (s₁:=univ) rfl (fun σ _ => h σ)
 rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hs] at ht
 unfold bl
 linarith only [ht]
lemma rC (hne : i ≠ j) (x : V → ℝ) :
  (∑ σ : V → Bool, 2 * pm σ x i * pm σ x j) = 0 := by
 have hs := lr i (fun σ => 2 * pm σ x i * pm σ x j) (C:=0) (by
  intro σ
  rw [sZ,pQ hne]; ring)
 simpa using hs
lemma po (S : Finset V) (x : V → ℝ) :
  (∑ σ : V → Bool, (∑ i ∈ S, pm σ x i)^2) = bl V * ∑ i ∈ S, (x i)^2 := by
 simp_rw [vP,xQ]
 rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm (s:=univ) (t:=cM S),
  sum_eq_zero (fun a ha => rC (aD ha).2.2 x),add_zero]
 rfl
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {x y u v c w : ℝ}
def node (c u : ℝ) :=
 (1-c)*u + (1/2-c/3)*u^2 + (1/3-8*c/45)*u^3
def penalty (w : ℝ) := w/2 + w^2/4 + w^3/6 + 5*w^4
lemma er (hw : 0 ≤ w) : w/2 ≤ penalty w := by
 unfold penalty
 linarith [sq_nonneg w, pow_nonneg hw 3, pow_nonneg hw 4]
lemma pG (hw : 9/10 ≤ w) : 39/10 ≤ penalty w := by
 have hz : 0 ≤ w := by linarith
 calc
  _ ≤ penalty (9/10) := by norm_num [penalty]
  _ ≤ penalty w := by unfold penalty; gcongr
lemma qK (hw : 0 ≤ w) (hs : w ≤ 9/10) :
  -penalty w ≤ log (1-w) / 2 := by
 have h := aB.ao (f:=fun x => penalty x + log (1-x)/2) hw (by
  intro x hx
  have hp : 0 < 1 - x := by linarith [hx.2]
  have z := hasDerivAt_id' x
  refine ⟨_,((((z.div_const 2).add ((z.pow 2).div_const 4)).add
   ((z.pow 3).div_const 6)).add ((z.pow 4).const_mul 5)).add
   (((z.const_sub 1).log hp.ne').div_const 2),?_⟩
  norm_num
  have ha := mul_nonneg (pow_nonneg hx.1 3) (show 0 ≤ 39 - 40*x by linarith [hx.2])
  field_simp
  linarith only [ha])
 norm_num [penalty] at h ⊢
 linarith
lemma kQ (hc : 1/2 ≤ c) (hu : 0 ≤ u) :
  node c u ≤ u/2 + u^2/3 + 11*u^3/45 := by
 unfold node
 linarith only [mul_le_mul_of_nonneg_right hc hu,
  mul_le_mul_of_nonneg_right hc (sq_nonneg u),
  mul_le_mul_of_nonneg_right hc (pow_nonneg hu 3)]
lemma l0 (hc : 1/2 ≤ c) (x : ℝ) : node c (sin x ^ 2) ≤ 11/10 := by
 have hh : sin x ^ 2 ≤ 1 := by linarith [sin_sq_add_cos_sq x,sq_nonneg (cos x)]
 refine (kQ hc (sq_nonneg _)).trans ?_
 linarith only [hh,pow_le_one₀ (sq_nonneg _) hh (n:=2),
  pow_le_one₀ (sq_nonneg _) hh (n:=3)]
lemma u1 (hc : 1/2 ≤ c) (hx : x ∈ interval) :
  node c (sin x ^ 2) ≤ tan x ^ 2 / 2 := by
 refine (kQ hc (sq_nonneg _)).trans ?_
 have hh := cos_pos_of_mem_Ioo hx
 rw [tan_eq_sin_div_cos,div_pow]
 field_simp
 rw [cos_sq']
 linarith only [sq_nonneg (sin x ^ 2), sq_nonneg (sin x ^ 3), sq_nonneg (sin x ^ 4)]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {x y u v c w : ℝ}
def cN (x : ℝ) := sin x * cos x *
  (1 + 2/3 * sin x ^ 2 + 8/15 * sin x ^ 4)
lemma j4 (x : ℝ) :
  HasDerivAt cN (1 - 16/5 * sin x ^ 6) x := by
 have s := hasDerivAt_sin x
 have h := (s.mul (hasDerivAt_cos x)).mul
  ((((s.pow 2).const_mul (2/3)).const_add 1).add ((s.pow 4).const_mul (8/15)))
 unfold cN
 convert! h using 1
 norm_num
 linear_combination -(1+2*(sin x)^2+8/3*(sin x)^4) * sin_sq_add_cos_sq x
lemma oJ (hx : 0 ≤ x) (hu : x < π/2) :
  x ≤ cN x + tan x * sin x ^ 6 := by
 have h := aB.ao (f:=fun t => cN t + tan t * sin t ^ 6 - t) hx (by
  intro t ht
  have hp := cos_pos_of_mem_Ioo (x:=t) ⟨by linarith [ht.1,pi_pos],ht.2.trans_lt hu⟩
  refine ⟨_,((j4 t).add ((hasDerivAt_tan hp.ne').mul
   ((hasDerivAt_sin t).pow 6))).sub (hasDerivAt_id' t),?_⟩
  norm_num
  rw [tan_eq_sin_div_cos]
  field_simp
  linarith only [sq_nonneg (sin t ^ 3), sq_nonneg (sin t ^ 3 * cos t)])
 have hz : cN 0 = 0 := by simp [cN]
 simp only [hz,tan_zero,zero_mul,zero_add,sub_zero] at h
 linarith
lemma mR (hl : 0 ≤ c) (hc : c ≤ 1) (hx : 0 ≤ x) (hu : x < π/2) :
  node c (sin x ^ 2) ≤ -2 * log (cos x) - c*x^2 := by
 have h := aB.ao
  (f:=fun t => -2*log (cos t) - c*t^2 - node c (sin t ^ 2)) hx (by
  intro t ht
  have hp := cos_pos_of_mem_Ioo (x:=t) ⟨by linarith [ht.1,pi_pos],ht.2.trans_lt hu⟩
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have s := (hasDerivAt_sin t).pow 2
  refine ⟨_,((((hasDerivAt_cos t).log hp.ne').const_mul (-2)).sub
   (((hasDerivAt_id' t).pow 2).const_mul c)).sub
   (((s.const_mul (1-c)).add ((s.pow 2).const_mul (1/2-c/3))).add
   ((s.pow 3).const_mul (1/3-8*c/45))),?_⟩
  norm_num
  have h1 := mul_le_mul_of_nonneg_left (oJ ht.1 (ht.2.trans_lt hu)) hl
  have h2 := mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg
   (show 0 ≤ tan t by rw [tan_eq_sin_div_cos]; positivity) (pow_nonneg hs 6))
  have h3 : 0 ≤ 2*(c*(cN t + tan t * sin t ^ 6 - t) +
    (1-c)*(tan t * sin t ^ 6)) := by linarith only [h1,h2]
  rw [← sub_nonneg]
  refine h3.trans_eq ?_
  unfold cN
  rw [tan_eq_sin_div_cos]
  field_simp
  ring_nf
  simp only [show cos t ^ 2 = 1 - sin t ^ 2 from cos_sq' t]
  ring)
 simp only [sin_zero,cos_zero,log_one,mul_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
  not_false_eq_true,zero_pow,node,add_zero] at h
 unfold node
 linarith
lemma qv (hl : 0 ≤ c) (hc : c ≤ 1) (hx : x ∈ interval) :
  node c (sin x ^ 2) ≤ -2 * log (cos x) - c*x^2 := by
 rcases le_total 0 x with h|h
 ·exact mR hl hc h hx.2
 ·simpa only [sin_neg,neg_sq,cos_neg] using
   mR hl hc (neg_nonneg.mpr h) (show -x < π/2 by linarith [hx.1])
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {c : ℝ}
def a4 (x : V → ℝ) (i j : V) := tan (x i) ^ 2 * tan (x j) ^ 2
def total (c : ℝ) (S : Finset V) (x : V → ℝ) :=
 (∑ i ∈ S, node c (sin (x i)^2)) - ∑ a ∈ cM S, penalty (a4 x a.1 a.2)
omit [Fintype V] in
lemma eJ (x : V → ℝ) (i j : V) : 0 ≤ a4 x i j :=
 mul_nonneg (sq_nonneg _) (sq_nonneg _)
omit [Fintype V] in
lemma p9 (x : V → ℝ) (i j : V) : a4 x i j = a4 x j i := mul_comm _ _
omit [Fintype V] in
lemma s8 (hc : 1/2 ≤ c) (hb : 9/10 ≤ a4 x i j) {k : V}
  (hx : x k ∈ interval) :
  node c (sin (x k)^2) ≤ penalty (a4 x i k) + penalty (a4 x j k) := by
 have ht : 1 ≤ tan (x i)^2 + tan (x j)^2 := by
  unfold a4 at hb
  nlinarith [sq_nonneg (tan (x i)^2 - tan (x j)^2),
   sq_nonneg (tan (x i)),sq_nonneg (tan (x j))]
 refine (u1 hc hx).trans (le_trans ?_ (add_le_add
  (er (eJ _ _ _)) (er (eJ _ _ _))))
 unfold a4
 linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (tan (x k)))]
lemma rj (hc : 1/2 ≤ c) (hb : 9/10 ≤ a4 x i j)
  (hx : ∀ k ∈ S, x k ∈ interval) (hi : i ∉ insert j S) (hj : j ∉ S) :
  total c (insert i (insert j S)) x ≤ -1 := by
 have hh := sum_le_sum (s:=S) fun k hk => s8 hc hb (hx k hk)
 rw [sum_add_distrib] at hh
 have hp (a : V × V) : 0 ≤ penalty (a4 x a.1 a.2) :=
  (div_nonneg (eJ _ _ _) zero_le_two).trans (er (eJ _ _ _))
 have he := sum_nonneg (s:=cM S) (fun a _ => hp a)
 have hs := fun a b => congrArg penalty (p9 x a b)
 rw [total,sum_insert hi,sum_insert hj,
  bW hi (fun i j => penalty (a4 x i j)) hs,
  bW hj (fun i j => penalty (a4 x i j)) hs,sum_insert hj]
 linarith only [hh,he,pG hb,l0 hc (x i),l0 hc (x j)]
lemma t4 (hc : 1/2 ≤ c) (hb : 9/10 ≤ a4 x i j)
  (hx : ∀ k ∈ S, x k ∈ interval) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
  total c S x ≤ -1 := by
 have ha : j ∈ S.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
 have h := rj hc hb (S:=(S.erase i).erase j)
  (fun k hk => hx k (mem_of_mem_erase (mem_of_mem_erase hk)))
  (by rw [insert_erase ha]; exact notMem_erase _ _) (notMem_erase _ _)
 rwa [insert_erase ha,insert_erase hi] at h
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
omit [Fintype V] in
lemma small_pair (hh : a4 x i j ≤ 9/10) :
  0 < 1 + tan (x i)*tan (x j) ∧ 0 < 1 - tan (x i)*tan (x j) := by
 unfold a4 at hh
 rw [← mul_pow] at hh
 constructor <;> nlinarith
omit [Fintype V] in
lemma o8 (hx : x i ∈ interval) (hy : x j ∈ interval) :
  cos (x i - x j) = cos (x i) * cos (x j) * (1 + tan (x i)*tan (x j)) := by
 have h := cos_pos_of_mem_Ioo hx
 have g := cos_pos_of_mem_Ioo hy
 rw [cos_sub,tan_eq_sin_div_cos,tan_eq_sin_div_cos]
 field_simp
omit [Fintype V] in
lemma je (σ : V → Bool) (x : V → ℝ) (i j : V) :
  a4 (pm σ x) i j = a4 x i j := by simp only [a4,xg]
lemma oK (hne : i ≠ j) (hh : a4 x i j ≤ 9/10) :
  (∑ σ : V → Bool, log (1 + tan (pm σ x i)*tan (pm σ x j))) =
    bl V * log (1-a4 x i j) / 2 := by
 apply lr i
 intro σ
 rw [sZ,pQ hne,tan_neg,neg_mul,← sub_eq_add_neg]
 have hs := small_pair ((je σ x i j).trans_le hh)
 rw [← log_mul hs.1.ne' hs.2.ne',← je σ x i j]
 congr 1
 unfold a4
 ring
omit [Fintype V] in
lemma jD {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval)
  (h : 0 < cos (x - y)) : |x - y| < π/2 := by
 have ht : |x - y| < π := abs_lt.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
 by_contra! ha
 have hb := cos_nonneg_of_mem_Icc (x:=π - |x - y|)
  ⟨by linarith [pi_pos],by linarith⟩
 rw [cos_pi_sub,cos_abs] at hb
 linarith
def short (S : Finset V) (x : V → ℝ) :=
 ∀ i ∈ S, ∀ j ∈ S, |x i - x j| < π/2
def bj (S : Finset V) (x : V → ℝ) :=
 ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a4 x i j ≤ 9/10
omit [Fintype V] in
lemma gu (h : short S x) (hi : i ∈ S) (hj : j ∈ S) : 0 < cos (x i - x j) :=
 cos_pos_of_mem_Ioo (abs_lt.mp (h i hi j hj))
omit [Fintype V] in
lemma q0 (h : bj S x) (σ : V → Bool) : bj S (pm σ x) := by
 intro i hi j hj hn
 exact (je σ x i j).trans_le (h _ hi _ hj hn)
omit [Fintype V] in
lemma gI (hx : ∀ i ∈ S, x i ∈ interval) (h : bj S x) :
  short S x := by
 intro i hi j hj
 by_cases he : i = j
 ·rw [he,sub_self,abs_zero]; linarith [pi_pos]
 apply jD (hx i hi) (hx j hj)
 rw [o8 (hx i hi) (hx j hj)]
 exact mul_pos (mul_pos (cos_pos_of_mem_Ioo (hx i hi)) (cos_pos_of_mem_Ioo (hx j hj)))
  (small_pair (h i hi j hj he)).1
lemma l6 (h : bj S x) :
  -(bl V) * (∑ a ∈ cM S, penalty (a4 x a.1 a.2)) ≤
   ∑ σ : V → Bool, ∑ a ∈ cM S, log (1+tan (pm σ x a.1)*tan (pm σ x a.2)) := by
 rw [sum_comm (s:=univ) (t:=cM S),mul_sum]
 refine sum_le_sum fun a ha => ?_
 obtain ⟨hi,hj,hne⟩ := aD ha
 have ht := h _ hi _ hj hne
 rw [oK hne ht,neg_mul,← mul_neg, mul_div_assoc]
 exact mul_le_mul_of_nonneg_left (qK (eJ _ _ _) ht) (ef V).le
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
def fp (G : SimpleGraph V) (x : V → ℝ) (i j : V) :=
 if G.Adj i j then cos (x i - x j) else 1
def form (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :=
 ∏ a ∈ cM S, fp G x a.1 a.2
def au (G : SimpleGraph V) (c : ℝ) (S : Finset V) (x : V → ℝ) :=
 if short S x then exp (-c * (∑ i ∈ S, x i)^2) * form G S x else 0
omit [Fintype V] in
lemma lI (G : SimpleGraph V) (x : V → ℝ) (i j : V) : fp G x i j = fp G x j i := by
 unfold fp
 rw [G.adj_comm,← neg_sub,cos_neg]
lemma cP (G : SimpleGraph V) (x : V → ℝ) (hi : i ∉ S) :
  form G (insert i S) x = (∏ j ∈ S, fp G x i j) * form G S x :=
 ke hi _ (lI G x)
lemma dh (S : Finset V) (x : V → ℝ) :
  form ⊤ S x = ∏ a ∈ cM S, cos (x a.1 - x a.2) :=
 prod_congr rfl (fun _ ha => if_pos (show _ from (aD ha).2.2))
lemma qE (G : SimpleGraph V) (x : V → ℝ) : form G univ x = kernel G x := by
 unfold form fp kernel branch
 rw [← prod_filter,← prod_filter]
 refine prod_congr ?_ fun _ _ => rfl
 ext ⟨i,j⟩
 simp only [cM,mem_filter,e9,aR,mem_product,mem_univ,true_and,and_comm]
lemma cb (G : SimpleGraph V) (hs : short S x) : 0 < form G S x := by
 apply prod_pos
 intro a ha
 unfold fp
 split
 ·exact gu hs (aD ha).1 (aD ha).2.1
 ·exact one_pos
lemma ck (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) : |form G S x| ≤ 1 := by
 rw [form,abs_prod]
 refine prod_le_one (fun _ _ => abs_nonneg _) ?_
 intro a _
 unfold fp
 split
 ·exact abs_cos_le_one _
 ·simp
lemma ea (G : SimpleGraph V) (c : ℝ) (S : Finset V) (x : V → ℝ) :
  0 ≤ au G c S x := by
 unfold au
 split
 ·exact (mul_pos (exp_pos _) (cb G ‹_›)).le
 ·exact le_rfl
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {c : ℝ}
def dQ (S : Finset V) (x : V → ℝ) := ∏ i ∈ S, cos (x i) ^ (S.card+1)
def a9 (c : ℝ) (S : Finset V) (x : V → ℝ) :=
 -2 * (∑ i ∈ S, log (cos (x i))) - c * (∑ i ∈ S, x i)^2 +
  ∑ a ∈ cM S, log (1+tan (x a.1)*tan (x a.2))
omit [Fintype V] in
lemma ez (hx : ∀ i ∈ S, x i ∈ interval) : 0 < dQ S x :=
 prod_pos fun i hi => pow_pos (cos_pos_of_mem_Ioo (hx i hi)) _
omit [Fintype V] in
lemma uK (σ : V → Bool) (S : Finset V) (x : V → ℝ) : dQ S (pm σ x) = dQ S x := by
 simp only [dQ,vo]
omit [Fintype V] in
lemma ui (hx : ∀ i ∈ S, x i ∈ interval) :
  log (dQ S x) = ((S.card:ℝ)+1) * (∑ i ∈ S, log (cos (x i))) := by
 rw [dQ,Real.log_prod (fun i hi => (pow_pos (cos_pos_of_mem_Ioo (hx i hi)) _).ne'),mul_sum]
 exact sum_congr rfl (fun _ _ => by rw [Real.log_pow,Nat.cast_add,Nat.cast_one])
lemma vz (hx : ∀ i ∈ S, x i ∈ interval) (hs : bj S x) :
  log (form ⊤ S x) = ((S.card:ℝ)-1) * (∑ i ∈ S, log (cos (x i))) +
   ∑ a ∈ cM S, log (1+tan (x a.1)*tan (x a.2)) := by
 have h := gI hx hs
 rw [dh,Real.log_prod (fun _ ha =>
  (gu h (aD ha).1 (aD ha).2.1).ne'),← pj,← sum_add_distrib]
 apply sum_congr rfl
 intro a ha
 obtain ⟨hi,hj,hn⟩ := aD ha
 have h1 := cos_pos_of_mem_Ioo (hx _ hi)
 have h2 := cos_pos_of_mem_Ioo (hx _ hj)
 rw [o8 (hx _ hi) (hx _ hj),
  Real.log_mul (mul_pos h1 h2).ne' (small_pair (hs _ hi _ hj hn)).1.ne',
  Real.log_mul h1.ne' h2.ne']
lemma sf (c : ℝ) (hx : ∀ i ∈ S, x i ∈ interval) (hs : bj S x) :
  au ⊤ c S x = dQ S x * exp (a9 c S x) := by
 have h := gI hx hs
 rw [au,if_pos h]
 apply Real.log_injOn_pos (mul_pos (exp_pos _) (cb _ h))
  (mul_pos (ez hx) (exp_pos _))
 rw [Real.log_mul (exp_pos _).ne' (cb _ h).ne',
  Real.log_mul (ez hx).ne' (exp_pos _).ne',log_exp,log_exp,
  vz hx hs,ui hx,a9]
 ring
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {c t : ℝ}
lemma qY (hl : 0 ≤ c) (hc : c ≤ 1) (hx : ∀ i ∈ S, x i ∈ interval)
  (h : bj S x) :
  bl V * total c S x ≤ ∑ σ : V → Bool, a9 c S (pm σ x) := by
 have hn := sum_le_sum (s:=S) fun i hi => qv hl hc (hx i hi)
 rw [sum_sub_distrib,← mul_sum,← mul_sum] at hn
 simp only [a9,vo,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
  ← mul_sum,po,total]
 change bl V * _ ≤ bl V * _ - _ + _
 linarith only [mul_le_mul_of_nonneg_left hn (ef V).le,l6 h]
lemma tangent (t s : ℝ) : exp t * (1+s-t) ≤ exp s := by
 rw [show 1+s-t = (s-t)+1 by ring]
 exact (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos t).le).trans_eq
  (by rw [← exp_add]; ring_nf)
lemma og (hl : 1/2 ≤ c) (hc : c ≤ 1) (ht : 0 ≤ t)
  (hx : ∀ i ∈ S, x i ∈ interval) :
  bl V * (dQ S x * exp t * (1 + total c S x - t)) ≤
   ∑ σ : V → Bool, au ⊤ c S (pm σ x) := by
 by_cases h : bj S x
 ·have hd := qY (by linarith : 0 ≤ c) hc hx h
  have hp := (mul_pos (ez hx) (exp_pos t)).le
  calc
   _ ≤ ∑ σ : V → Bool, dQ S x * exp t * (1 + a9 c S (pm σ x) - t) := by
    rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
          nsmul_eq_mul,nsmul_eq_mul]
    unfold bl at *
    linarith only [mul_le_mul_of_nonneg_left hd hp]
   _ ≤ _ := by
    refine sum_le_sum fun σ _ => ?_
    rw [sf _ (fun i hi => xB (hx i hi) σ) (q0 h σ),uK,mul_assoc]
    exact mul_le_mul_of_nonneg_left (tangent _ _) (ez hx).le
 ·unfold bj at h
  push Not at h
  obtain ⟨i,hi,j,hj,hn,hb⟩ := h
  have ht' : 1 + total c S x - t ≤ 0 := by linarith only [ht,t4 hl hb.le hx hi hj hn]
  exact (mul_nonpos_of_nonneg_of_nonpos (ef V).le
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos (ez hx) (exp_pos t)).le ht')).trans
   (sum_nonneg (fun _ _ => ea _ _ _ _))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ab.Angle (H)
variable {a b c : ℝ} {f g : (V → ℝ) → ℝ}
def normalizer (S : Finset V) := H (S.card+1)^S.card
structure kt (S : Finset V) (f : (V → ℝ) → ℝ) (a : ℝ) : Prop where
 int : Integrable (fun x => dQ S x * f x) (box V)
 value : (∫ x, dQ S x * f x ∂box V) = normalizer S * a
lemma kt.congr (hf : kt S f a) (h : ∀ x, f x = g x) (hh : a = b := by rfl) :
  kt S g b := (funext h : f = g) ▸ hh ▸ hf
lemma kt.add (hf : kt S f a) (hg : kt S g b) :
  kt S (fun x => f x + g x) (a+b) := by
 constructor
 ·simp_rw [mul_add]
  exact hf.int.add hg.int
 ·simp_rw [mul_add]
  rw [integral_add hf.int hg.int,hf.value,hg.value]
lemma kt.sub (hf : kt S f a) (hg : kt S g b) :
  kt S (fun x => f x - g x) (a-b) := by
 constructor
 ·simp_rw [mul_sub]
  exact hf.int.sub hg.int
 ·simp_rw [mul_sub]
  rw [integral_sub hf.int hg.int,hf.value,hg.value]
lemma kt.scale (c : ℝ) (hf : kt S f a) :
  kt S (fun x => c * f x) (c*a) := by
 constructor
 ·simp_rw [mul_left_comm _ c]
  exact hf.int.const_mul c
 ·simp_rw [mul_left_comm _ c]
  rw [integral_const_mul,hf.value]
lemma sH {ι : Type} {D : Finset ι} {U : ι → (V → ℝ) → ℝ}
  {A : ι → ℝ} (h : ∀ i ∈ D, kt S (U i) (A i)) :
  kt S (fun x => ∑ i ∈ D, U i x) (∑ i ∈ D, A i) := by
 constructor
 ·simp_rw [mul_sum]
  exact integrable_finsetSum _ (fun i hi => (h i hi).int)
 ·simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun i hi => (h i hi).int)]
  exact sum_congr rfl fun i hi => (h i hi).value
lemma mP (S : Finset V) (c : ℝ) : kt S (fun _ => c) c := by
 let d := fun i => if i ∈ S then S.card + 1 else 0
 have he (x : V → ℝ) : dQ S x = ∏ i, cos (x i) ^ d i := by
  have hh : dQ S x = ∏ i, if i ∈ S then cos (x i) ^ (S.card+1) else 1 := by
   rw [← prod_filter,filter_mem_eq_inter,univ_inter]; rfl
  rw [hh]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [d,hi]
 constructor
 ·have ht := g5 (V:=V) d (fun _ => 0)
  simp only [pow_zero,mul_one] at ht
  simp_rw [he]
  exact ht.mul_const c
 ·simp_rw [he]
  rw [integral_mul_const,tensor (fun i t => cos t ^ d i)]
  simp_rw [nA]
  simp only [d,apply_ite H,Angle.xF,← prod_filter,filter_mem_eq_inter,univ_inter,
   prod_const,normalizer]
end ab.af
namespace ab.Binomial
open Real Finset
def w (n : ℕ) : ℕ → ℝ
 | 0 => 1
 | j+1 => w n j * ((n:ℝ)-2*j)/(2*((j:ℝ)+1))
def T (n m : ℕ) (x : ℝ) := ∑ j ∈ range (m+1), w n j*x^j
lemma xu (n j : ℕ) :
  2*((j:ℝ)+1)*w n (j+1) = ((n:ℝ)-2*j)*w n j := by
 rw [w]
 field_simp
lemma xU {n m : ℕ} (hm : 2*m ≤ n+1) : 0 ≤ w n m := by
 induction m with
 | zero => simp [w]
 | succ j ih =>
  have ht := ih (by omega)
  have hz : 0 ≤ (n:ℝ)-2*j := sub_nonneg.mpr (by exact_mod_cast (by omega : 2*j ≤ n))
  rw [w]
  positivity
lemma x7 {n m : ℕ} (hm : 2*m ≤ n+1) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T n m x := by
 apply sum_nonneg
 intro i hi
 have h := mem_range.mp hi
 exact mul_nonneg (xU (by omega)) (by positivity)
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
  linear_combination he + x^j * xu n j
lemma T_zero (n m : ℕ) : T n m 0 = 1 := by
 unfold T
 rw [sum_eq_single_of_mem 0 (by simp)]
 ·simp [w]
 ·intro b _ hb
  rw [zero_pow hb,mul_zero]
lemma ux {n m : ℕ} (hn : 1 ≤ n) (ha : n ≤ 2*m) (hb : 2*m ≤ n+1)
  {z : ℝ} (hz : 0 ≤ z) :
  (√(1+z))^n ≤ T n m z := by
 let f (x : ℝ) := (T n m x)^2/(1+x)^n
 have hf : f 0 ≤ f z := by
  apply aB.ao hz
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
  have hw := xU hb
  have ht := x7 hb hp
  rw [show (1+x)^n = (1+x)^(n-1)*(1+x) by rw [← pow_succ,Nat.sub_add_cancel hn]]
  have hpos : 0 ≤ T n m x * ((2*(m:ℝ)-n)*w n m*x^m) * (1+x)^(n-1) := by positivity
  linarith only [hpos,congrArg (fun t => T n m x * t * (1+x)^(n-1)) he]
 simp only [f,T_zero,one_pow,add_zero,div_one] at hf
 rw [le_div_iff₀ (by positivity),one_mul] at hf
 apply (pow_le_pow_iff_left₀ (by positivity) (x7 hb hz) (by decide : 2 ≠ 0)).mp
 rw [← pow_mul,mul_comm,pow_mul,sq_sqrt (by positivity)]
 exact hf
end ab.Binomial
namespace ab.Angle
open Binomial Real Finset
lemma fo {d j : ℕ} (hd : 2*(j+1) ≤ d) :
  cr (d-2*(j+1)) (j+1) =
   ((2*(j:ℝ)+1)/((d:ℝ)-1-2*j))*cr (d-2*j) j := by
 have hs := eY (d-2*(j+1)) j
 rw [show d-2*(j+1)+2 = d-2*j by omega, Nat.cast_sub hd] at hs
 push_cast at hs
 have hd' : 2*((j:ℝ)+1) ≤ d := by exact_mod_cast hd
 rw [div_mul_eq_mul_div,eq_div_iff (by linarith : (d:ℝ)-1-2*j ≠ 0)]
 linarith only [hs]
lemma qM {n d j : ℕ} (hn : 1 ≤ n) (hd : n < d) (hj : 2*j ≤ n+1) :
  w n j * cr (d-2*j) j ≤ H d * c j * ((n:ℝ)/(d-1:ℝ))^j := by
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
   linarith only [rG j]
  rw [fo hb, w, hc, pow_succ]
  calc
   _ = (w n j * cr (d-2*j) j) * b * (((n:ℝ)-2*j)/((d:ℝ)-1-2*j)) := by
    unfold b; ring
   _ ≤ (H d * c j * ((n:ℝ)/(d-1:ℝ))^j)*b*((n:ℝ)/(d-1:ℝ)) := by
    have hh := b9 d
    have hhp := sJ j
    exact mul_le_mul (mul_le_mul_of_nonneg_right (ih ha) hb0.le) hv
     (by positivity) (by positivity)
   _ = _ := by ring
end ab.Angle
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ab.Angle (H cr)
lemma gT {p j : ℕ} {a : ℝ} {f : ℝ → ℝ}
  (hT : T ⊆ S)
  (he : ∀ t ∈ interval, cos t ^ (S.card+1) * f t = cos t ^ p * sin t ^ (2*j))
  (hm : cr p j = H (S.card+1)*a) :
  kt S (fun x => ∏ i ∈ T, f (x i)) (a^T.card) := by
 let d := fun i => if i ∈ S then S.card+1 else 0
 let r := fun i => if i ∈ T then p else d i
 let s := fun i => if i ∈ T then 2*j else 0
 let w := fun i t => cos t ^ r i * sin t ^ s i
 have hc : ∀ᵐ x ∂box V, dQ S x * (∏ i ∈ T, f (x i)) = ∏ i, w i (x i) := by
  filter_upwards [eW V] with x hx
  have hp : dQ S x = ∏ i, if i ∈ S then cos (x i) ^ (S.card+1) else 1 := by
   rw [← prod_filter,filter_mem_eq_inter,univ_inter]; rfl
  have hq : (∏ i ∈ T, f (x i)) = ∏ i, if i ∈ T then f (x i) else 1 := by
   rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  rw [hp,hq,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T
  ·simpa only [w,r,s,if_pos hi,if_pos (hT hi)] using he (x i) (hx i)
  ·by_cases h : i ∈ S <;> simp [w,r,s,d,hi,h]
 constructor
 ·exact (g5 r s).congr (Filter.EventuallyEq.symm hc)
 ·rw [integral_congr_ae hc,tensor w]
  have h (i : V) : (∫ t, w i t ∂uniform) =
    (if i ∈ S then H (S.card+1) else 1)*(if i ∈ T then a else 1) := by
   by_cases hi : i ∈ T
   ·simp only [w,r,s,if_pos hi,if_pos (hT hi),sQ,hm]
   ·by_cases hs : i ∈ S <;> simp [w,r,s,d,hi,hs,nA]
  simp_rw [h]
  rw [prod_mul_distrib,← prod_filter,← prod_filter,filter_mem_eq_inter,univ_inter,
   filter_mem_eq_inter,univ_inter,prod_const,prod_const]
  rfl
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ab.Angle (H cr eY fo rb iu)
def iz (m : ℝ) : ℕ → ℝ
 | 0 => 1
 | j+1 => ((2*(j:ℝ)+1)/(m+3+2*j))*iz m j
def mJ (m : ℝ) : ℕ → ℝ
 | 0 => 1
 | j+1 => ((2*(j:ℝ)+1)/(m-2*j))*mJ m j
lemma pE (p j : ℕ) :
  cr (p+2) j + cr p (j+1) = cr p j := by
 unfold cr
 rw [← iu (by fun_prop) (by fun_prop)]
 congr 1
 ext t
 rw [pow_add,Nat.mul_succ,pow_add]
 linear_combination (sin t^p * cos t^(2*j)) * sin_sq_add_cos_sq t
lemma qO (m j : ℕ) : cr (m+1) j = H (m+1)*iz m j := by
 induction j with
 | zero => simp [iz]
 | succ j ih =>
  have h1 := eY (m+1) j
  have h2 := pE (m+1) j
  push_cast at h1
  rw [iz,mul_comm (H _),mul_assoc,mul_comm _ (H _),← ih,
   div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linear_combination h1 + (2*(j:ℝ)+1)*h2
lemma tH {m j : ℕ} (hh : 2*j ≤ m+1) :
  cr (m+1-2*j) j = H (m+1)*mJ m j := by
 induction j with
 | zero => simp [mJ]
 | succ j ih =>
  rw [fo hh,ih (by omega),mJ,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  ring
lemma kA (hi : i ∈ S) (j : ℕ) :
  kt S (fun x => (sin (x i)^2)^j) (iz S.card j) := by
 have h := gT (S:=S) (T:={i}) (f:=fun t => (sin t^2)^j)
  (singleton_subset_iff.mpr hi) (fun t _ => by rw [pow_mul]) (qO S.card j)
 simpa only [prod_singleton,card_singleton,pow_one] using h
lemma wW (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j) {k : ℕ} (hk : 2*k ≤ S.card+1) :
  kt S (fun x => a4 x i j ^ k) (mJ S.card k ^ 2) := by
 have h := gT (S:=S) (T:={i,j}) (f:=fun t => (tan t^2)^k)
  (insert_subset hi (singleton_subset_iff.mpr hj)) (fun t ht => by
    have hp := cos_pos_of_mem_Ioo ht
    rw [← pow_mul,tan_eq_sin_div_cos,div_pow,
     show cos t ^ (S.card+1) = cos t ^ (S.card+1-2*k) * cos t ^ (2*k) by
          rw [← pow_add,Nat.sub_add_cancel hk]]
    field_simp) (tH hk)
 simpa only [prod_insert (show i ∉ ({j}: Finset V) by simpa using hn),prod_singleton,
  card_pair hn,a4,mul_pow] using h
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
def eF (m c : ℝ) :=
 (1-c)*iz m 1 + (1/2-c/3)*iz m 2 + (1/3-8*c/45)*iz m 3
def eE (m : ℝ) :=
 mJ m 1 ^ 2/2 + mJ m 2 ^ 2/4 + mJ m 3 ^ 2/6 + 5*mJ m 4 ^ 2
def cV (m c : ℝ) := m * eF m c - m*(m-1)/2 * eE m
lemma uF (c : ℝ) (hi : i ∈ S) :
  kt S (fun x => node c (sin (x i)^2)) (eF S.card c) := by
 have h := (((kA hi 1).scale (1-c)).add
  ((kA hi 2).scale (1/2-c/3))).add ((kA hi 3).scale (1/3-8*c/45))
 simpa only [pow_one,node,eF] using h
lemma vc {a : V × V} (ha : a ∈ cM S) (hm : 7 ≤ S.card) :
  kt S (fun x => penalty (a4 x a.1 a.2)) (eE S.card) := by
 obtain ⟨hi,hj,hn⟩ := aD ha
 have step (k : ℕ) (hk : k ≤ 4) := wW hi hj hn (k:=k) (by omega)
 have h := ((((step 1 (by decide)).scale (1/2)).add
  ((step 2 (by decide)).scale (1/4))).add
  ((step 3 (by decide)).scale (1/6))).add ((step 4 (by decide)).scale 5)
 exact h.congr (fun _ => by simp only [pow_one,penalty]; ring) (by unfold eE; ring)
lemma tK (c : ℝ) (hm : 7 ≤ S.card) :
  kt S (total c S) (cV S.card c) := by
 have hn := sH (S:=S) (D:=S) (U:=fun i x => node c (sin (x i)^2))
  (A:=fun _ => eF S.card c) (fun i hi => uF c hi)
 have he := sH (S:=S) (D:=cM S) (U:=fun a x => penalty (a4 x a.1 a.2))
  (A:=fun _ => eE S.card) (fun a ha => vc ha hm)
 unfold total
 simpa only [sum_const,nsmul_eq_mul,gA,cV] using hn.sub he
lemma pN (c t : ℝ) (hm : 7 ≤ S.card) :
  kt S (fun x => exp t * (1 + total c S x - t))
   (exp t * (1 + cV S.card c - t)) :=
 (((mP S 1).add (tK c hm)).sub (mP S t)).scale (exp t)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {c : ℝ}
omit [Fintype V] in
lemma su (S : Finset V) : IsOpen {x : V → ℝ | short S x} := by
 simp only [short,Set.ofPred_forall]
 exact isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ =>
  isOpen_lt (by fun_prop) continuous_const
omit [Fintype V] in
lemma lz (G : SimpleGraph V) (i j : V) :
  Continuous (fun x => fp G x i j) := by
 unfold fp
 split <;> fun_prop
lemma bK (G : SimpleGraph V) (S : Finset V) : Continuous (form G S) :=
 continuous_finsetProd _ fun _ _ => lz _ _ _
lemma a0 (G : SimpleGraph V) (c : ℝ) (S : Finset V) :
  Measurable (au G c S) := by
 unfold au
 refine Measurable.ite (su S).measurableSet ?_ measurable_const
 exact Measurable.mul (by fun_prop) (bK G S).measurable
lemma dc (G : SimpleGraph V) (hc : 0 ≤ c) (S : Finset V) (x : V → ℝ) :
  |au G c S x| ≤ 1 := by
 unfold au
 split
 ·rw [abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_one₀ (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
   (neg_nonpos.mpr hc) (sq_nonneg _))) (abs_nonneg _) (ck _ _ _)
 ·simp
lemma vb (G : SimpleGraph V) (hc : 0 ≤ c) (S : Finset V) :
  Integrable (au G c S) (box V) :=
 bg (a0 _ _ _) (fun x _ => dc G hc S x)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
lemma bC {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
  (hf : MeasurePreserving f μ ν) (hg : Measurable g) :
  (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
 rw [← hf.map_eq,integral_map hf.aemeasurable hg.aestronglyMeasurable]
lemma qy : MeasurePreserving (fun x : ℝ => -x) uniform uniform := by
 suffices h : MeasurePreserving Neg.neg (volume.restrict interval) (volume.restrict interval) from
  h.smul_measure _
 have hr : (Neg.neg : ℝ → ℝ) ⁻¹' interval = interval := by
  ext t
  change -t ∈ interval ↔ t ∈ interval
  simp only [interval,Set.mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
 refine ⟨measurable_neg,?_⟩
 have h := Measure.restrict_map (μ:=volume) measurable_neg
  (show MeasurableSet interval from measurableSet_Ioo)
 rw [hr,(Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq] at h
 exact h.symm
lemma eo (σ : V → Bool) : MeasurePreserving (pm σ) (box V) (box V) := by
 refine measurePreserving_pi (fun _ : V => uniform) (fun _ => uniform)
  (f:=fun i x => if σ i then x else -x) ?_
 intro i
 cases σ i
 ·exact qy
 ·exact MeasurePreserving.id _
lemma lH {t c : ℝ} (hl : 1/2 ≤ c) (hc : c ≤ 1) (ht : 0 ≤ t)
  (hm : 7 ≤ S.card) :
  normalizer S * (exp t * (1 + cV S.card c - t)) ≤
   ∫ x, au ⊤ c S x ∂box V := by
 have hi (σ : V → Bool) : Integrable (fun x => au ⊤ c S (pm σ x)) (box V) :=
  (eo σ).integrable_comp_of_integrable (vb ⊤ (by linarith) S)
 have ha := pN c t hm
 have hh := integral_mono_ae (ha.int.const_mul (bl V))
  (integrable_finsetSum univ (fun σ _ => hi σ)) (by
    filter_upwards [eW V] with x hx
    simpa only [mul_assoc] using
     og (S:=S) hl hc ht (fun i _ => hx i))
 rw [integral_const_mul,ha.value,integral_finsetSum _ (fun σ _ => hi σ)] at hh
 have hv (σ : V → Bool) :
   (∫ x, au ⊤ c S (pm σ x) ∂box V) = ∫ x, au ⊤ c S x ∂box V :=
  bC (eo σ) (a0 _ _ _)
 simp_rw [hv] at hh
 rw [sum_const,card_univ,nsmul_eq_mul] at hh
 exact le_of_mul_le_mul_left hh (ef V)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {μ ν : V → Measure ℝ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
lemma replacement (i : V) (ρ : Measure ℝ) [SigmaFinite ρ]
  (hi : μ i Set.univ = 1) (ht : ν i = ρ) (he : ∀ j, j ≠ i → ν j = μ j) :
  MeasurePreserving (fun p : ℝ × (V → ℝ) => Function.update p.2 i p.1)
   (ρ.prod (Measure.pi μ)) (Measure.pi ν) := by
 let f := fun p : ℝ × (V → ℝ) => Function.update p.2 i p.1
 have hf : Measurable f := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hh : j = i
  ·subst j
   simpa only [f,Function.update_self] using
    (measurable_fst : Measurable (fun p : ℝ × (V → ℝ) => p.1))
  ·simp only [f,Function.update_of_ne hh]
   fun_prop
 refine ⟨hf,?_⟩
 symm
 apply Measure.pi_eq
 intro s hs
 let u := fun j => if j = i then (Set.univ : Set ℝ) else s j
 have eq : f ⁻¹' Set.univ.pi s = s i ×ˢ (Set.univ.pi u) := by
  ext ⟨t,x⟩
  simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ_pi,f,u]
  constructor
  ·intro h
   refine ⟨by simpa using h i,fun j => ?_⟩
   by_cases hj : j = i
   ·simp [hj]
   simpa only [if_neg hj,Function.update_of_ne hj] using h j
  ·rintro ⟨h,k⟩ j
   by_cases hj : j = i
   ·subst j; simpa using h
   simpa only [if_neg hj,Function.update_of_ne hj] using k j
 change (Measure.map f _ : Measure (V → ℝ)) _ = _
 rw [Measure.map_apply hf (MeasurableSet.univ_pi hs),eq,Measure.prod_prod,Measure.pi_pi,
  ← prod_erase_mul _ (fun j => μ j (u j)) (mem_univ i),
  ← prod_erase_mul _ (fun j => ν j (s j)) (mem_univ i),show u i = Set.univ by simp [u],
  hi,mul_one,ht,mul_comm]
 congr 1
 refine prod_congr rfl fun j hj => ?_
 simp only [u,if_neg (mem_erase.mp hj).1,he _ (mem_erase.mp hj).1]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
def line : Measure ℝ := (ENNReal.ofReal π)⁻¹ • (volume : Measure ℝ)
instance : SigmaFinite line := by
 have hh := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr pi_pos)
 unfold line
 rw [← ENNReal.coe_toNNReal hh]
 exact MeasureTheory.SMul.sigmaFinite _
lemma gX : line.restrict interval = uniform := by
 rw [line,Measure.restrict_smul,uniform]
def side (S : Finset V) (i : V) : Measure ℝ := if i ∈ S then line else uniform
instance (S : Finset V) (i : V) : SigmaFinite (side S i) := by
 unfold side
 split <;> infer_instance
def region (S : Finset V) : Measure (V → ℝ) := Measure.pi (side S)
instance (S : Finset V) : SigmaFinite (region S) := by unfold region; infer_instance
def vJ (S : Finset V) := Set.univ.pi (fun i => if i ∈ S then interval else Set.univ)
omit [Fintype V] in
lemma pu : x ∈ vJ S ↔ ∀ i ∈ S, x i ∈ interval := by
 rw [vJ,Set.mem_univ_pi]
 constructor
 ·intro h i hi
  simpa only [if_pos hi] using h i
 ·intro h i
  split
  ·exact h _ ‹_›
  ·exact Set.mem_univ _
lemma fD (S : Finset V) : (region S).restrict (vJ S) = box V := by
 rw [region,vJ,Measure.restrict_pi_pi,box]
 congr 1
 funext i
 by_cases hi : i ∈ S <;> simp [side,hi,gX]
lemma gS (f : ℝ → ℝ) : (∫ x, f x ∂line) = (∫ x, f x)/π := by
 rw [line,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal pi_pos.le,
  smul_eq_mul,div_eq_inv_mul]
lemma l8 (S : Finset V) (f : V → ℝ → ℝ) :
  (∫ x, ∏ i ∈ S, f i (x i) ∂region S) = ∏ i ∈ S, ∫ x, f i x ∂line := by
 let g := fun i t => if i ∈ S then f i t else 1
 have he (x : V → ℝ) : ∏ i ∈ S, f i (x i) = ∏ i, g i (x i) := by
  simp only [g,← prod_filter,filter_mem_eq_inter,univ_inter]
 simp_rw [he]
 rw [region,integral_fintype_prod_eq_prod (E:=fun _ : V => ℝ) (μ:=side S) g]
 conv_rhs => rw [show S = univ.filter (fun i => i ∈ S) by simp,prod_filter]
 refine prod_congr rfl fun i _ => ?_
 by_cases hi : i ∈ S <;> simp [side,g,hi]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
def translate (S : Finset V) (t : ℝ) (x : V → ℝ) (i : V) :=
 if i ∈ S then x i + t else x i
lemma c0 (S : Finset V) (t : ℝ) :
  MeasurePreserving (translate S t) (region S) (region S) := by
 refine measurePreserving_pi (side S) (side S)
  (f:=fun i y => if i ∈ S then y+t else y) ?_
 intro i
 by_cases hi : i ∈ S
 ·simp only [side,if_pos hi]
  exact (measurePreserving_add_right (volume : Measure ℝ) t).smul_measure _
 ·simp only [if_neg hi]
  exact MeasurePreserving.id _
lemma mr (hi : i ∈ S) :
  MeasurePreserving (fun p : ℝ × (V → ℝ) => Function.update p.2 i p.1)
   (line.prod (region (S.erase i))) (region S) := by
 refine replacement i line (μ:=side (S.erase i)) (ν:=side S) ?_ ?_ ?_
 ·simp [side]
 ·simp [side,hi]
 ·intro j hj; simp [side,hj]
lemma c7 (i : V) :
  MeasurePreserving (fun p : ℝ × (V → ℝ) => Function.update p.2 i p.1)
   (uniform.prod (box V)) (box V) :=
 replacement i uniform (μ:=fun _ => uniform) (ν:=fun _ => uniform)
  (by simp) rfl (fun _ _ => rfl)
lemma ug {f : (V → ℝ) → ℝ} (i : V) (hf : Measurable f)
  (hi : Integrable f (box V)) :
  (∫ x, f x ∂box V) = ∫ t, ∫ x, f (Function.update x i t) ∂box V ∂uniform := by
 rw [← bC (c7 i) hf]
 exact integral_prod _ ((c7 i).integrable_comp_of_integrable hi)
lemma b0 {f : (V → ℝ) → ℝ} (i : V) (hf : Measurable f)
  (hi : Integrable f (box V)) :
  (∫ x, f x ∂box V) = ∫ x, ∫ t, f (Function.update x i t) ∂uniform ∂box V := by
 rw [← bC (c7 i) hf]
 exact integral_prod_symm _ ((c7 i).integrable_comp_of_integrable hi)
lemma iE (S : Finset V) :
  MeasurePreserving (fun p : ℝ × (V → ℝ) => (p.1,translate S p.1 p.2))
   (line.prod (region S)) (line.prod (region S)) := by
 refine (MeasurePreserving.id line).skew_product (g:=translate S) ?_
  (Filter.Eventually.of_forall fun t => (c0 S t).map_eq)
 apply measurable_pi_iff.mpr
 intro j
 simp only [Function.uncurry,translate]
 split <;> fun_prop
lemma i1 {f : (V → ℝ) → ℝ}
  (hi : i ∈ S) (hf : Measurable f) (hg : Integrable f (region S)) :
  (∫ x, f x ∂region S) =
  ∫ x, ∫ t, f (Function.update (translate (S.erase i) t x) i t)
   ∂line ∂region (S.erase i) := by
 have h := (mr hi).comp (iE (S.erase i))
 rw [← bC h hf]
 exact integral_prod_symm _ (h.integrable_comp_of_integrable hg)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
lemma rotate {f : ℝ → ℝ} (hf : Function.Periodic f π) (t : ℝ) :
  (∫ x, f (x + t) ∂uniform) = ∫ x, f x ∂uniform := by
 have h := hf.intervalIntegral_add_eq (-(π/2)+t) (-(π/2))
 rw [show (-(π/2)+t)+π = π/2+t by ring,show -(π/2)+π = π/2 by ring] at h
 rw [aF,aF,intervalIntegral.integral_comp_add_right,h]
lemma mn {f : ℝ → ℝ} (hf : Function.Periodic f π) (hc : Continuous f)
  (t : ℝ) : (∫ x, f (2*x+t) ∂uniform) = ∫ x, f x ∂uniform := by
 have h1 := hf.intervalIntegral_add_eq (-π) (-(π/2))
 rw [neg_add_cancel,show -(π/2)+π = π/2 by ring] at h1
 have ht := hf.intervalIntegral_add_eq (-π+t) (-π)
 rw [neg_add_cancel,show -π+t+π = t by ring] at ht
 have h2 := hf.intervalIntegral_add_eq t (-π)
 rw [neg_add_cancel,add_comm t π] at h2
 have hs := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
  (hc.intervalIntegrable (-π+t) t) (hc.intervalIntegrable t (π+t))
 rw [aF,aF,intervalIntegral.integral_comp_mul_left
  (fun y => f (y+t)) (by norm_num : (2:ℝ) ≠ 0),intervalIntegral.integral_comp_add_right,
  show 2 * -(π/2) = -π by ring,show 2 * (π/2) = π by ring,← hs,ht,h2,h1,smul_eq_mul]
 ring
def fQ (n : ℕ) (x : ℝ) := |cos x| ^ n
lemma en (n : ℕ) : Function.Periodic (fQ n) π := by
 intro x
 simp [fQ,cos_add_pi]
lemma gH (n : ℕ) : (∫ t, fQ n t ∂uniform) = Angle.H n := by
 rw [← nA n]
 apply integral_congr_ae
 filter_upwards [c9] with t ht
 exact congrArg (· ^ n) (abs_of_pos (cos_pos_of_mem_Ioo ht))
lemma k1 (n : ℕ) (y : ℝ) :
  (∫ x, |cos (x-y)| ^ n ∂uniform) = Angle.H n :=
 (rotate (en n) (-y)).trans (gH n)
lemma pg (n : ℕ) (y : ℝ) :
  (∫ x, |cos (2*x+y)| ^ n ∂uniform) = Angle.H n :=
 (mn (en n) (by unfold fQ; fun_prop) y).trans (gH n)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {f : (V → ℝ) → ℝ}
def wq (f : (V → ℝ) → ℝ) : Prop :=
 ∀ i x t, f (Function.update x i (t+π)) = f (Function.update x i t)
structure br (f : (V → ℝ) → ℝ) : Prop where
 e6 : Measurable f
 bound : ∀ x, |f x| ≤ 1
 periods : wq f
lemma br.int (h : br f) : Integrable f (box V) :=
 bg h.e6 (fun x _ => h.bound x)
omit [Fintype V] in
lemma br.pin (h : br f) (i : V) (t : ℝ) :
  br (fun x => f (Function.update x i t)) := by
 refine ⟨h.e6.comp (by fun_prop),fun _ => h.bound _,?_⟩
 intro j x u
 by_cases he : j = i
 ·subst j
  simp
 dsimp only
 rw [Function.update_comm he,Function.update_comm he]
 exact h.periods _ _ _
lemma br.xT (h : br f) (S : Finset V) (t : ℝ) :
  br (fun x => f (translate S t x)) := by
 refine ⟨h.e6.comp (c0 S t).measurable,fun _ => h.bound _,?_⟩
 intro i x u
 have hb (w : ℝ) : translate S t (Function.update x i w) =
   Function.update (translate S t x) i (w + if i ∈ S then t else 0) := by
  ext j
  by_cases he : j = i
  ·subst j
   by_cases hx : i ∈ S <;> simp [translate,hx]
  ·simp [translate,he]
 dsimp only
 rw [hb,hb,add_right_comm u π]
 exact h.periods _ _ _
lemma vN (h : br f) (i : V) (t : ℝ) :
  (∫ x, f (translate {i} t x) ∂box V) = ∫ x, f x ∂box V := by
 have ht := h.xT {i} t
 rw [b0 i ht.e6 ht.int,b0 i h.e6 h.int]
 refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
 have hb (w : ℝ) :
   translate {i} t (Function.update x i w) = Function.update x i (w+t) := by
  ext j
  by_cases he : j = i
  ·subst j; simp [translate]
  simp [translate,he]
 simp_rw [hb]
 exact rotate (f:=fun y => f (Function.update x i y)) (h.periods i x) t
lemma uN (h : br f) (S : Finset V) (t : ℝ) :
  (∫ x, f (translate S t x) ∂box V) = ∫ x, f x ∂box V := by
 induction S using Finset.induction_on with
 | empty => simp only [show translate (∅ : Finset V) t = id by ext; simp [translate],id_eq]
 | @insert i S hi ih =>
  have he (x : V → ℝ) : translate (insert i S) t x = translate S t (translate {i} t x) := by
   ext j
   by_cases hj : j = i
   ·subst j; simp [translate,hi]
   simp [translate,hj]
  simp_rw [he]
  exact (vN (h.xT S t) i t).trans ih
lemma e3 (h : br f) (i : V)
  (ht : ∀ x t, f (fun j => x j+t) = f x) :
  (∫ x, f x ∂box V) = ∫ x, f (Function.update x i 0) ∂box V := by
 rw [ug i h.e6 h.int]
 have he (x : V → ℝ) (t : ℝ) :
   f (Function.update (translate univ t x) i t) = f (Function.update x i 0) := by
  rw [← ht (Function.update x i 0) t]
  congr 1
  ext j
  by_cases hj : j = i
  ·subst j; simp
  simp [translate,hj]
 have he' (t : ℝ) :
   (∫ x, f (Function.update x i t) ∂box V) = ∫ x, f (Function.update x i 0) ∂box V := by
  rw [← uN (h.pin i t) univ t]
  simp_rw [he]
 simp_rw [he']
 simp
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a c : ℝ}
def bell (a x : ℝ) := exp (-a*x^2)
def width (a : ℝ) := √(π/a)/π
lemma eO (ha : 0 < a) : 0 < width a := by unfold width; positivity
lemma jA (ha : 0 < a) : log (width a) = -(log π + log a)/2 := by
 rw [width,log_div (by positivity) pi_pos.ne',log_sqrt (by positivity),
  log_div pi_pos.ne' ha.ne']
 ring
lemma ms (a : ℝ) : (∫ x, bell a x ∂line) = width a := by
 unfold bell width
 rw [gS,integral_gaussian]
lemma pd (S : Finset V) (a : ℝ) :
  (∫ x, exp (-a * (∑ i ∈ S, x i^2)) ∂region S) = width a ^ S.card := by
 have h (x : V → ℝ) : exp (-a * (∑ i ∈ S, x i^2)) = ∏ i ∈ S, bell a (x i) := by
  rw [mul_sum,Real.exp_sum]
  rfl
 simp_rw [h]
 rw [l8 S (fun _ => bell a)]
 simp only [ms,prod_const]
lemma ed (S : Finset V) (ha : 0 < a) :
  Integrable (fun x => exp (-a * (∑ i ∈ S, x i^2))) (region S) := by
 let f := fun i (t : ℝ) => if i ∈ S then bell a t else 1
 have hi (i : V) : Integrable (f i) (side S i) := by
  by_cases h : i ∈ S
  ·simp only [f,side,if_pos h]
   exact (integrable_exp_neg_mul_sq ha).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr pi_pos))
  ·simp only [f,side,if_neg h]
   exact integrable_const _
 have h (x : V → ℝ) : exp (-a * (∑ i ∈ S, x i^2)) = ∏ i, f i (x i) := by
  simp only [f,← prod_filter,filter_mem_eq_inter,univ_inter,mul_sum,exp_sum,bell]
 simp_rw [h]
 exact Integrable.fintype_prod hi
lemma ro (a y : ℝ) {n : ℝ} (hn : 0 < n) :
  (∫ t, exp (-a*(y+n*t)^2) ∂line) = width a / n := by
 rw [gS,Measure.integral_comp_mul_left (fun t => exp (-a*(y+t)^2)) n,
  abs_of_pos (inv_pos.mpr hn),smul_eq_mul,
  bC (measurePreserving_add_left (volume : Measure ℝ) y)
   (g:=fun t => exp (-a*t^2)) (by fun_prop),integral_gaussian,width]
 ring
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
lemma cf (S : Finset V) (x : V → ℝ) :
  (∑ i ∈ S, x i)^2 + (∑ a ∈ cM S, (x a.1-x a.2)^2) =
    S.card * (∑ i ∈ S, x i ^ 2) := by
 have h : (∑ a ∈ cM S, 2*x a.1*x a.2) + (∑ a ∈ cM S, (x a.1-x a.2)^2) =
   ∑ a ∈ cM S, (x a.1 ^ 2 + x a.2 ^ 2) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
 rw [pj (fun i => x i^2)] at h
 rw [vP]
 linarith only [h]
lemma oo (h : short S x) :
  S.card * (∑ i ∈ S, x i ^ 2) ≤ (∑ i ∈ S, x i)^2 + (cM S).card * (π/2)^2 := by
 rw [← cf,← nsmul_eq_mul,← sum_const]
 apply add_le_add le_rfl
 refine sum_le_sum fun a ha => ?_
 rw [← sq_abs]
 exact pow_le_pow_left₀ (abs_nonneg _) (h _ (aD ha).1 _ (aD ha).2.1).le _
lemma dB (G : SimpleGraph V) {c : ℝ} (hc : 0 < c) (hs : 0 < S.card) :
  Integrable (au G c S) (region S) := by
 have hm := ed S (mul_pos hc (Nat.cast_pos.mpr hs))
 apply (hm.const_mul (exp (c*((cM S).card*(π/2)^2)))).mono'
  (a0 _ _ _).aestronglyMeasurable
 filter_upwards with x
 rw [Real.norm_eq_abs,← exp_add]
 unfold au
 split
 ·rename_i hh
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_right (exp_pos _).le
   (ck _ _ _)).trans (exp_le_exp.mpr
   (by linarith only [mul_le_mul_of_nonneg_left (oo hh) hc.le]))
 ·rw [abs_zero]; exact (exp_pos _).le
lemma uv (G : SimpleGraph V) {c : ℝ} (hc : 0 < c) (hs : 0 < S.card) :
  (∫ x, au G c S x ∂box V) ≤ ∫ x, au G c S x ∂region S := by
 rw [← fD S]
 exact setIntegral_le_integral (dB G hc hs)
  (Filter.Eventually.of_forall (fun _ => ea _ _ _ _))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {c t : ℝ}
def bO (G : SimpleGraph V) (S : Finset V) (i : V) (x : V → ℝ) :=
 au G 0 S (Function.update x i 0)
def J (G : SimpleGraph V) (S : Finset V) (i : V) := ∫ x, bO G S i x ∂box V
lemma iC (G : SimpleGraph V) (S : Finset V) (i : V) (x : V → ℝ) :
  bO G S i x = if short S (Function.update x i 0)
   then form G S (Function.update x i 0) else 0 := by
 simp [bO,au]
omit [Fintype V] in
lemma j8 (h : ∀ i ∈ S, y i = x i + t) :
  short S y ↔ short S x := by
 have he (i) (hi : i ∈ S) (j) (hj : j ∈ S) : y i-y j = x i-x j := by
  rw [h _ hi,h _ hj]; ring
 exact ⟨fun hs i hi j hj => (he i hi j hj) ▸ hs _ hi _ hj,
  fun hs i hi j hj => (he i hi j hj).symm ▸ hs _ hi _ hj⟩
lemma cw (G : SimpleGraph V) (h : ∀ i ∈ S, y i = x i + t) :
  form G S y = form G S x := by
 refine prod_congr rfl fun a ha => ?_
 rw [fp,fp,h _ (aD ha).1,h _ (aD ha).2.1,add_sub_add_right_eq_sub]
lemma iA (G : SimpleGraph V) (hi : i ∈ S) (c : ℝ) (x : V → ℝ) :
  (∫ t, au G c S (Function.update (translate (S.erase i) t x) i t) ∂line) =
    width c / S.card * bO G S i x := by
 let y := Function.update x i 0
 let z := fun t => Function.update (translate (S.erase i) t x) i t
 have hh (t : ℝ) (j) (hj : j ∈ S) : z t j = y j + t := by
  by_cases he : j = i
  ·subst j; simp [y,z]
  simp [z,y,translate,he,hj]
 have he (t : ℝ) :
   au G c S (z t) = exp (-c*((∑ j ∈ S, y j) + S.card*t)^2)*bO G S i x := by
  have ha : ∑ j ∈ S, z t j = (∑ j ∈ S, y j) + S.card*t := by
   rw [sum_congr rfl (hh t),sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [au,j8 (hh t),cw G (hh t),ha,iC]
  by_cases hs : short S y
  ·rw [if_pos hs,if_pos hs]
  ·rw [if_neg hs,if_neg hs,mul_zero]
 change (∫ t, au G c S (z t) ∂line) = _
 simp_rw [he]
 rw [integral_mul_const,ro _ _ (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))]
lemma head_zero (G : SimpleGraph V) (hi : i ∈ S) (hx : x ∉ vJ (S.erase i)) :
  bO G S i x = 0 := by
 rw [iC,if_neg]
 intro h
 apply hx
 rw [pu]
 intro j hj
 obtain ⟨hn,hj⟩ := mem_erase.mp hj
 have hs := h _ hj _ hi
 rw [Function.update_self,Function.update_of_ne hn,sub_zero] at hs
 exact abs_lt.mp hs
lemma gd (G : SimpleGraph V) (hi : i ∈ S) (hc : 0 < c) :
  (∫ x, au G c S x ∂region S) = width c / S.card * J G S i := by
 rw [i1 hi (a0 G c S)
  (dB _ hc (card_pos.mpr ⟨i,hi⟩))]
 simp_rw [iA G hi]
 rw [integral_const_mul,J,← fD (S.erase i),
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => head_zero G hi)]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
lemma rU (G : SimpleGraph V) (hh : ∀ i ∈ S, x i = y i) :
  form G S x = form G S y :=
 cw (t:=0) G (fun i hi => by rw [hh i hi,add_zero])
lemma cO (G : SimpleGraph V) (hi : i ∉ S) (x : V → ℝ) (t : ℝ) :
  form G S (Function.update x i t) = form G S x :=
 rU _ fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
lemma l3 (G : SimpleGraph V) (hi : i ∈ S) (x : V → ℝ) (t : ℝ) :
  form G S (Function.update x i t) =
  (∏ j ∈ (S.erase i).filter (G.Adj i), cos (t-x j)) * form G (S.erase i) x := by
 have he := cP G (Function.update x i t) (notMem_erase i S)
 rw [insert_erase hi,cO G (notMem_erase _ _)] at he
 rw [he,prod_filter]
 congr 1
 exact prod_congr rfl fun j hj => by
  rw [fp,Function.update_self,Function.update_of_ne (mem_erase.mp hj).1]
lemma jT (G : SimpleGraph V) (hi : i ∈ S) (x : V → ℝ) (t : ℝ) :
  form G S (Function.update x i (t+π)) =
   (-1:ℝ)^((S.erase i).filter (G.Adj i)).card * form G S (Function.update x i t) := by
 have h (j : V) : cos (t+π-x j) = -1*cos (t-x j) := by
  rw [add_sub_right_comm,cos_add_pi,neg_one_mul]
 rw [l3 G hi,l3 G hi]
 simp_rw [h]
 rw [prod_mul_distrib,prod_const,mul_assoc]
lemma aN (G : SimpleGraph V) (S : Finset V) :
  br (fun x => |form G S x|) := by
 refine ⟨(bK G S).abs.measurable,fun x => ?_,?_⟩
 ·rw [abs_abs]; exact ck G S x
 intro i x t
 dsimp only
 by_cases hi : i ∈ S
 ·rw [jT G hi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
 rw [cO G hi,cO G hi]
lemma gV (he : ag G) : br (form G univ) := by
 refine ⟨(bK G univ).measurable,ck G univ,?_⟩
 intro i x t
 have hh : (univ.erase i).filter (G.Adj i) = dE G i := by
  ext j
  simp only [mem_filter,mem_erase,mem_univ,and_true,bh]
  exact and_iff_right_of_imp (fun h => h.ne.symm)
 rw [jT G (mem_univ i),hh,show (dE G i).card = deg G i from rfl,
  (he i).neg_one_pow,one_mul]
def I (G : SimpleGraph V) (S : Finset V) := ∫ x, |form G S x| ∂box V
def cT (G : SimpleGraph V) := ∫ x, form G univ x ∂box V
lemma x5 (G : SimpleGraph V) (S : Finset V) (i : V) :
  I G S = ∫ x, |form G S (Function.update x i 0)| ∂box V :=
 e3 (aN G S) i (fun _ _ => congrArg abs (cw G (fun _ _ => rfl)))
lemma rP (he : ag G) (i : V) :
  cT G = ∫ x, form G univ (Function.update x i 0) ∂box V :=
 e3 (gV he) i (fun _ _ => cw G (fun _ _ => rfl))
lemma f2 (he : ag G) :
  cT G = (∏ i, Angle.H (deg G i)) * F G univ := by
 unfold cT
 simp_rw [qE]
 exact fourier he
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
def eX (x : V → ℝ) (i j k : V) :=
 cos (x i-x j) * cos (x i-x k) * cos (x j-x k)
omit [Fintype V] in
lemma fY (x : V → ℝ) (i j k : V) : eX x i j k = eX x j i k := by
 rw [eX,eX,← neg_sub (x j) (x i),cos_neg]
 ring
omit [Fintype V] in
lemma iJ (x : V → ℝ) (i j k : V) : eX x i j k = eX x i k j := by
 rw [eX,eX,← neg_sub (x j) (x k),cos_neg]
 ring
omit [Fintype V] in
lemma i7 (hi : i ≠ j) (hj : i ≠ k) (x : V → ℝ) (t : ℝ) :
  eX (Function.update x i (t+π)) i j k = eX (Function.update x i t) i j k := by
 simp only [eX,Function.update_self,Function.update_of_ne hi.symm,Function.update_of_ne hj.symm,
  add_sub_right_comm t π,cos_add_pi,neg_mul_neg]
omit [Fintype V] in
lemma q2 (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) (a : V)
  (x : V → ℝ) (t : ℝ) :
  eX (Function.update x a (t+π)) i j k = eX (Function.update x a t) i j k := by
 by_cases ha : i = a
 ·subst a; exact i7 hi hj x t
 by_cases hb : j = a
 ·subst a
  rw [fY _ i,fY (Function.update x j t) i,i7 hi.symm hk]
 by_cases hc : k = a
 ·subst a
  rw [iJ _ i,iJ (Function.update x k t) i,fY _ i,
   fY (Function.update x k t) i,i7 hj.symm hk.symm]
 simp [eX,ha,hb,hc]
def fI (G : SimpleGraph V) (S : Finset V) (i j k : V) (x : V → ℝ) :=
 if eX x i j k ≤ 0 then |form G S x| else 0
def part (G : SimpleGraph V) (S : Finset V) (i j k : V) := ∫ x, fI G S i j k x ∂box V
lemma jL (G : SimpleGraph V) (S : Finset V) (i j k : V) (x : V → ℝ) :
  0 ≤ fI G S i j k x := by unfold fI; split <;> positivity
lemma fZ (G : SimpleGraph V) (S : Finset V)
  (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) :
  br (fI G S i j k) := by
 constructor
 ·unfold fI
  exact Measurable.ite (measurableSet_le (by unfold eX; fun_prop) measurable_const)
   (bK _ _).abs.measurable measurable_const
 ·intro x
  unfold fI
  split
  ·rw [abs_abs]; exact ck _ _ _
  ·simp
 intro a x t
 have hh : |form G S (Function.update x a (t+π))| =
  |form G S (Function.update x a t)| := (aN G S).periods a x t
 rw [fI,fI,q2 hi hj hk,hh]
lemma vx (G : SimpleGraph V) (S : Finset V)
  (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) :
  part G S i j k = ∫ x, fI G S i j k (Function.update x i 0) ∂box V := by
 refine e3 (fZ G S hi hj hk) i ?_
 intro x t
 simp only [fI,eX,add_sub_add_right_eq_sub,
  cw (x:=x) (y:=fun j => x j+t) G (t:=t) (fun _ _ => rfl)]
 exact if_congr Iff.rfl rfl rfl
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
lemma ud (hj : j ∈ S) (hk : k ∈ S) (hne : j ≠ k) :
  (j,k) ∈ cM S ∨ (k,j) ∈ cM S := by
 have hh : Fintype.equivFin V j ≠ Fintype.equivFin V k :=
  fun h => hne ((Fintype.equivFin V).injective h)
 rcases lt_or_gt_of_ne hh with h|h
 ·exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hj,hk⟩,h⟩)
 ·exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hk,hj⟩,h⟩)
lemma nw (i : V) (hx : ∀ j ∈ S, x j ∈ interval) (hi : x i = 0)
  (hs : ¬short S x) :
  ∃ a ∈ cM (S.erase i), eX x i a.1 a.2 ≤ 0 := by
 unfold short at hs
 push Not at hs
 obtain ⟨j,hj,k,hk,h⟩ := hs
 have hn : j ≠ k := by
  rintro rfl
  rw [sub_self,abs_zero] at h
  linarith [pi_pos]
 have hc : cos (x j-x k) ≤ 0 :=
  le_of_not_gt fun hh => h.not_gt (jD (hx j hj) (hx k hk) hh)
 have hp (a : V) (ha : a ∈ S) : 0 < cos (x i-x a) := by
  rw [hi,zero_sub,cos_neg]; exact cos_pos_of_mem_Ioo (hx a ha)
 have hji : j ≠ i := fun he => hc.not_gt (he.symm ▸ hp k hk)
 have hki : k ≠ i := by
  rintro rfl
  rw [← neg_sub,cos_neg] at hc
  exact hc.not_gt (hp j hj)
 have ht : eX x i j k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
  (mul_pos (hp _ hj) (hp _ hk)).le hc
 rcases ud (mem_erase.mpr ⟨hji,hj⟩) (mem_erase.mpr ⟨hki,hk⟩) hn with hw|hw
 ·exact ⟨_,hw,ht⟩
 exact ⟨_,hw,(iJ x i k j).trans_le ht⟩
def bu (G : SimpleGraph V) (S : Finset V) (i : V) :=
 ∑ a ∈ cM (S.erase i), part G S i a.1 a.2
def fa (G : SimpleGraph V) (S : Finset V) (i : V) (x : V → ℝ) :=
 ∑ a ∈ cM (S.erase i), fI G S i a.1 a.2 (Function.update x i 0)
lemma mQ (G : SimpleGraph V) (S : Finset V) (i : V)
  (hx : ∀ j, x j ∈ interval) :
  |form G S (Function.update x i 0)| ≤ bO G S i x + fa G S i x ∧
  bO G S i x ≤ form G S (Function.update x i 0) + fa G S i x := by
 let y := Function.update x i 0
 have hn : 0 ≤ fa G S i x := sum_nonneg fun _ _ => jL _ _ _ _ _ _
 rw [iC]
 by_cases hs : short S y
 ·rw [if_pos hs,abs_of_pos (cb G hs)]
  exact ⟨le_add_of_nonneg_right hn,le_add_of_nonneg_right hn⟩
 have hy (j) (_ : j ∈ S) : y j ∈ interval := by
  by_cases hj : j = i
  ·subst j; rw [show y i = 0 from Function.update_self _ _ _]
   exact ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  simpa only [y,Function.update_of_ne hj] using hx j
 obtain ⟨a,ha,hh⟩ := nw i hy (Function.update_self _ _ _) hs
 have hu : |form G S y| ≤ fa G S i x := by
  have hh' : fI G S i a.1 a.2 y = |form G S y| := if_pos hh
  rw [← hh']
  change fI G S i a.1 a.2 y ≤ (∑ p ∈ cM (S.erase i), fI G S i p.1 p.2 y)
  exact Finset.single_le_sum (f:=fun p : V × V => fI G S i p.1 p.2 y)
   (fun p _ => jL G S i p.1 p.2 y) ha
 rw [if_neg hs,zero_add]
 exact ⟨hu,neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans hu)⟩
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
lemma fB {p : V × V} (ha : p ∈ cM (S.erase i)) :
  i ≠ p.1 ∧ i ≠ p.2 ∧ p.1 ≠ p.2 := by
 obtain ⟨ha,hb,hc⟩ := aD ha
 exact ⟨(mem_erase.mp ha).1.symm,(mem_erase.mp hb).1.symm,hc⟩
lemma dw (G : SimpleGraph V) (S : Finset V) (i : V) :
  Integrable (bO G S i) (box V) :=
 bg (f:=bO G S i)
  ((a0 G 0 S).comp (by fun_prop)) (fun _ _ => dc G le_rfl S _)
lemma lv (G : SimpleGraph V) (S : Finset V) (i : V) :
  Integrable (fa G S i) (box V) ∧
  (∫ x, fa G S i x ∂box V) = bu G S i := by
 have he (p : V × V) (hp : p ∈ cM (S.erase i)) :
   Integrable (fun x => fI G S i p.1 p.2 (Function.update x i 0)) (box V) := by
  obtain ⟨ha,hb,hc⟩ := fB hp
  exact ((fZ G S ha hb hc).pin i 0).int
 constructor
 ·exact integrable_finsetSum _ he
 unfold fa bu
 rw [integral_finsetSum _ he]
 apply sum_congr rfl
 intro p hp
 obtain ⟨ha,hb,hc⟩ := fB hp
 exact (vx G S ha hb hc).symm
lemma g8 (G : SimpleGraph V) (S : Finset V) (i : V) :
  I G S ≤ J G S i + bu G S i := by
 obtain ⟨he,hh⟩ := lv G S i
 have hn := dw G S i
 rw [x5 G S i,J,← hh,← integral_add hn he]
 apply integral_mono_ae (((aN G S).pin i 0).int) (hn.add he)
 filter_upwards [eW V] with x hx
 exact (mQ G S i hx).1
lemma fE (he : ag G) (i : V) :
  J G univ i ≤ cT G + bu G univ i := by
 obtain ⟨ht,hh⟩ := lv G univ i
 have hn := ((gV he).pin i 0).int
 rw [rP he i,J,← hh,← integral_add hn ht]
 apply integral_mono_ae (dw G univ i) (hn.add ht)
 filter_upwards [eW V] with x hx
 exact (mQ G univ i hx).2
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
def cI (i : V) (f : (V → ℝ) → ℝ) (x : V → ℝ) :=
 ∫ t, f (Function.update x i t) ∂uniform
lemma d4 {f : (V → ℝ) → ℝ} (i : V)
  (h : Integrable f (box V)) : Integrable (cI i f) (box V) :=
 ((c7 i).integrable_comp_of_integrable h).integral_prod_right
lemma dL {f : (V → ℝ) → ℝ} (i : V)
  (h : Measurable f) : Measurable (cI i f) :=
 (h.comp (c7 i).measurable).stronglyMeasurable.integral_prod_left'.measurable
def e7 (i j k : V) (x : V → ℝ) (u v z : ℝ) :=
 Function.update (Function.update (Function.update x k z) j v) i u
lemma lV {f : (V → ℝ) → ℝ} (i j k : V)
  (hf : Measurable f) (hi : Integrable f (box V)) :
  (∫ x, f x ∂box V) = ∫ x, ∫ z, ∫ v, ∫ u, f (e7 i j k x u v z)
    ∂uniform ∂uniform ∂uniform ∂box V := by
 calc
  _ = ∫ x, cI i f x ∂box V := b0 i hf hi
  _ = ∫ x, cI j (cI i f) x ∂box V :=
   b0 j (dL i hf) (d4 i hi)
  _ = _ := b0 k (dL j (dL i hf)) (d4 j (d4 i hi))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
def aJ (b : ℕ) (linked : Prop) (t : ℝ) :=
 (if linked then |cos t| else 1) * (1 - |cos t|)^b
lemma dO (b : ℕ) (p : Prop) (t : ℝ) : 0 ≤ aJ b p t :=
 mul_nonneg (by split <;> positivity) (pow_nonneg (sub_nonneg.mpr (abs_cos_le_one _)) _)
lemma i3 (b : ℕ) (p : Prop) (t : ℝ) : aJ b p t ≤ 1 := by
 have hh : 0 ≤ 1 - |cos t| := sub_nonneg.mpr (abs_cos_le_one _)
 unfold aJ
 exact mul_le_one₀ (by split; exact abs_cos_le_one _; exact le_rfl) (pow_nonneg hh _)
  (pow_le_one₀ hh (sub_le_self _ (abs_nonneg _)))
lemma dZ (b : ℕ) (p : Prop) : Continuous (aJ b p) := by
 unfold aJ
 split <;> fun_prop
lemma jf (b : ℕ) (p : Prop) : Function.Periodic (aJ b p) π := by
 intro x
 simp [aJ,cos_add_pi]
lemma oL {g : ℝ → ℝ} (hg : Continuous g) (he : ∀ x, g (-x) = g x) :
  (∫ t, g t ∂uniform) = 2/π * (∫ t in (0:ℝ)..π/2, g t) := by
 have hh := intervalIntegral.integral_comp_neg (a:=0) (b:=π/2) g
 simp_rw [he,neg_zero] at hh
 rw [aF,← intervalIntegral.integral_add_adjacent_intervals
  (hg.intervalIntegrable _ 0) (hg.intervalIntegrable 0 _),← hh]
 ring
def gF (b : ℕ) (t : ℝ) := sin t * (1 - cos t)^b
lemma es (b : ℕ) : (∫ t in (0:ℝ)..π/2, gF b t) = 1/((b:ℝ)+1) := by
 let p := fun t => (1-cos t)^(b+1) / ((b:ℝ)+1)
 have h (t : ℝ) : HasDerivAt p (gF b t) t := by
  have hd := ((((hasDerivAt_cos t).const_sub 1).pow (b+1)).div_const ((b:ℝ)+1))
  unfold p gF
  convert! hd using 1
  rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  field_simp
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
  ((show Continuous (gF b) by unfold gF; fun_prop).intervalIntegrable _ _)]
 simp [p]
lemma tf (b : ℕ) :
  (∫ t in (0:ℝ)..π/2, cos t * gF b t) =
  1 / (((b:ℝ)+1) * (b+2)) := by
 have he (t : ℝ) : cos t*gF b t = gF b t-gF (b+1) t := by
  unfold gF
  rw [pow_succ]
  ring
 have h (k : ℕ) : Continuous (gF k) := by unfold gF; fun_prop
 simp_rw [he]
 rw [intervalIntegral.integral_sub ((h _).intervalIntegrable _ _) ((h _).intervalIntegrable _ _),
  es,es,Nat.cast_succ]
 field_simp
 ring
def gw (b : ℕ) (p : Prop) :=
 2/π * (if p then 1 / ((b:ℝ)*(b+1)) else 1/b)
lemma kj (b : ℕ) (p : Prop) {t : ℝ} (ht : t ∈ Set.Icc 0 (π/2)) :
  aJ (b+1) p t ≤ (if p then cos t else 1) * gF b t := by
 have hc := cos_nonneg_of_mem_Icc (x:=t) ⟨by linarith [ht.1,pi_pos],ht.2⟩
 have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
 have h : 1 - cos t ≤ sin t := by nlinarith [sin_sq_add_cos_sq t,mul_nonneg hs hc]
 rw [aJ,abs_of_nonneg hc,pow_succ',gF]
 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
  (pow_nonneg (sub_nonneg.mpr (cos_le_one _)) _)) (by split <;> positivity)
lemma kG {b : ℕ} (hb : 0 < b) (p : Prop) :
  (∫ t, aJ b p t ∂uniform) ≤ gw b p := by
 obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
 have hg := dZ (k+1) p
 have hh : Continuous (fun t => (if p then cos t else 1)*gF k t) := by
  unfold gF
  split <;> fun_prop
 rw [oL hg (fun x => by simp [aJ]),gw]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 refine le_trans (intervalIntegral.integral_mono_on (by linarith [pi_pos] : (0:ℝ) ≤ π/2)
  (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _) (fun _ => kj k p)) ?_
 by_cases hp : p
 ·simp only [if_pos hp,tf,Nat.cast_succ]
  rw [show (k:ℝ)+1+1 = k+2 by ring]
 ·simp only [if_neg hp,one_mul,es,Nat.cast_succ,le_refl]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
def cj (b : ℕ) (p : Prop) (r u v : ℝ) :=
 fQ b (u+v-2*r) * aJ b p (u-v)
lemma kw (b : ℕ) (x : ℝ) : 0 ≤ fQ b x := pow_nonneg (abs_nonneg _) _
lemma kq (b : ℕ) (x : ℝ) : fQ b x ≤ 1 :=
 pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
lemma wS (b : ℕ) (p : Prop) (r u v : ℝ) : 0 ≤ cj b p r u v :=
 mul_nonneg (kw _ _) (dO _ _ _)
lemma wa (b : ℕ) (p : Prop) (r u v : ℝ) : cj b p r u v ≤ 1 :=
 mul_le_one₀ (kq _ _) (dO _ _ _) (i3 _ _ _)
lemma r2 (b : ℕ) (p : Prop) (r v : ℝ) :
  (∫ u, cj b p r u v ∂uniform) =
  ∫ t, fQ b (2*v+(t-2*r)) * aJ b p t ∂uniform := by
 have hh : Function.Periodic (fun u => cj b p r u v) π := by
  intro u
  simp only [cj,show u+π+v-2*r = (u+v-2*r)+π by ring,
   show u+π-v = (u-v)+π by ring,en b _,jf b p _]
 rw [← rotate hh v]
 refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
 dsimp only
 rw [cj,add_sub_cancel_right,show t+v+v-2*r = 2*v+(t-2*r) by ring]
lemma mv (b : ℕ) (p : Prop) (r : ℝ) :
  (∫ v, ∫ u, cj b p r u v ∂uniform ∂uniform) =
  Angle.H b * ∫ t, aJ b p t ∂uniform := by
 let f := fun z : ℝ × ℝ => fQ b (2*z.1+(z.2-2*r)) * aJ b p z.2
 have hc : Continuous f := by
  unfold f
  exact Continuous.mul (by unfold fQ; fun_prop) ((dZ b p).comp continuous_snd)
 have hh : Integrable f (uniform.prod uniform) := by
  apply Integrable.of_bound hc.aestronglyMeasurable 1
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg
   (show 0 ≤ f z from mul_nonneg (kw _ _) (dO _ _ _))]
  exact mul_le_one₀ (kq _ _) (dO _ _ _) (i3 _ _ _)
 have h (t : ℝ) :
   (∫ v, f (v,t) ∂uniform) = Angle.H b * aJ b p t := by
  simp only [f,fQ,integral_mul_const,pg]
 simp_rw [r2]
 rw [← integral_prod f hh,integral_prod_symm f hh]
 simp_rw [h,integral_const_mul]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
def wZ (m : ℕ) (p : Prop) (i j k l : V) (x : V → ℝ) :=
 cj m p (x l) (x i) (x j) * fQ m (x k - x l)
def dN (G : SimpleGraph V) (S : Finset V) (m : ℕ) (p : Prop)
  (i j k l : V) (x : V → ℝ) := |form G S x| * wZ m p i j k l x
omit [Fintype V] in
lemma rK (m : ℕ) (p : Prop) (i j k l : V) (x : V → ℝ) :
  0 ≤ wZ m p i j k l x := mul_nonneg (wS _ _ _ _ _) (kw _ _)
omit [Fintype V] in
lemma xD (m : ℕ) (p : Prop) (i j k l : V) (x : V → ℝ) :
  wZ m p i j k l x ≤ 1 :=
 mul_le_one₀ (wa _ _ _ _ _) (kw _ _) (kq _ _)
lemma iM (G : SimpleGraph V) (S : Finset V) (m : ℕ) (p : Prop)
  (i j k l : V) : Continuous (dN G S m p i j k l) := by
 unfold dN wZ cj
 refine (bK _ _).abs.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_)
 ·unfold fQ; fun_prop
 ·exact (dZ m p).comp (by fun_prop)
 ·unfold fQ; fun_prop
lemma jK (G : SimpleGraph V) (S : Finset V) (m : ℕ) (p : Prop)
  (i j k l : V) : Integrable (dN G S m p i j k l) (box V) := by
 apply bg (c:=1) (iM _ _ _ _ _ _ _ _).measurable
 intro x _
 rw [dN,abs_mul,abs_abs,abs_of_nonneg (rK _ _ _ _ _ _ _)]
 exact mul_le_one₀ (ck _ _ _) (rK _ _ _ _ _ _ _) (xD _ _ _ _ _ _ _)
structure ba (S : Finset V) (i j k : V) : Prop where
 fi : i ∉ S
 fj : j ∉ S
 fk : k ∉ S
 ij : i ≠ j
 ik : i ≠ k
 jk : j ≠ k
omit [Fintype V] in
lemma ba.last (h : ba S i j k) : ba S j k i :=
 ⟨h.fj,h.fk,h.fi,h.jk,h.ij.symm,h.ik.symm⟩
lemma kh (G : SimpleGraph V) (m : ℕ) (p : Prop)
  (h : ba S i j k) (hl : l ∈ S) (x : V → ℝ) (u v z : ℝ) :
  dN G S m p i j k l (e7 i j k x u v z) =
   |form G S x| * (cj m p (x l) u v * fQ m (z-x l)) := by
 have hi := ne_of_mem_of_not_mem hl h.fi
 have hj := ne_of_mem_of_not_mem hl h.fj
 have hk := ne_of_mem_of_not_mem hl h.fk
 rw [dN,wZ,e7,cO G h.fi,cO G h.fj,cO G h.fk]
 simp [hi,hj,hk,h.ij.symm,h.ik.symm,h.jk.symm]
lemma j7 (G : SimpleGraph V) (m : ℕ) (p : Prop)
  (h : ba S i j k) (hl : l ∈ S) :
  (∫ x, dN G S m p i j k l x ∂box V) =
    I G S * (Angle.H m ^ 2 * ∫ t, aJ m p t ∂uniform) := by
 rw [lV i j k (iM _ _ _ _ _ _ _ _).measurable
  (jK G S m p i j k l),I,← integral_mul_const]
 refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
 simp_rw [kh G m p h hl,integral_const_mul,integral_mul_const,
  mv]
 unfold fQ
 rw [integral_const_mul,k1]
 ring
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
lemma vs {y w t : ℝ} (h : y*w ≤ 0) (ht : |t| ≤ 1) (he : 2*y = t+w) :
  |y| ≤ 1/2 * (|t| * (1 - |w|)) := by
 have hh : |t| = 2*|y| + |w| := by
  apply (sq_eq_sq₀ (abs_nonneg t) (by positivity)).mp
  have ha : |y| * |w| = -(y*w) := by rw [← abs_mul,abs_of_nonpos h]
  rw [add_sq,mul_pow,sq_abs,sq_abs,sq_abs,
   show 2*(2*|y|)*|w| = 4*(|y| * |w|) by ring,ha]
  rw [show t = 2*y-w by linarith only [he]]
  ring
 linarith only [hh,mul_le_mul_of_nonneg_right ht (abs_nonneg w)]
omit [Fintype V] in
lemma i2 (h : eX x i j k ≤ 0) :
  |cos (x i-x k) * cos (x j-x k)| ≤
   1/2*(|cos (x i+x j-2*x k)| * (1-|cos (x i-x j)|)) := by
 refine vs ?_ (abs_cos_le_one _) ?_
 ·unfold eX at h
  linarith only [h]
 rw [show x i+x j-2*x k = (x i-x k)+(x j-x k) by ring,
  show x i-x j = (x i-x k)-(x j-x k) by ring,cos_add,cos_sub (x i-x k) (x j-x k)]
 ring
omit [Fintype V] in
lemma oI (h : eX x i j k ≤ 0) :
  |cos (x i-x k) * cos (x j-x k)| ≤ 1/2 := by
 refine (i2 h).trans ?_
 exact mul_le_of_le_one_right (by norm_num) (mul_le_one₀ (abs_cos_le_one _)
  (sub_nonneg.mpr (abs_cos_le_one _)) (sub_le_self _ (abs_nonneg _)))
omit [Fintype V] in
lemma pP (x : V → ℝ) (i j k : V) : eX x i j k = eX x j k i := by
 rw [fY _ i j,iJ _ j i]
omit [Fintype V] in
lemma lG (l : V) (h : eX x i j k ≤ 0) :
  eX x i j l ≤ 0 ∨ eX x j k l ≤ 0 ∨ eX x k i l ≤ 0 := by
 by_contra! hh
 have ht := mul_pos (mul_pos hh.1 hh.2.1) hh.2.2
 have he : eX x i j l * eX x j k l * eX x k i l =
   eX x i j k * (cos (x i-x l)*cos (x j-x l)*cos (x k-x l))^2 := by
  unfold eX
  rw [← neg_sub (x i) (x k),cos_neg]
  ring
 rw [he] at ht
 exact ht.not_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
def dW (G : SimpleGraph V) (x : V → ℝ) (i j k : V) :=
 |fp G x i j * fp G x j k * fp G x k i|
def c5 (G : SimpleGraph V) (x : V → ℝ) (i j k l : V) :=
 |fp G x i l * fp G x j l * fp G x k l|
def corner (G : SimpleGraph V) (i j k : V) : ℝ :=
 if G.Adj i k ∧ G.Adj j k then 1/2 else 1
omit [Fintype V] in
lemma eA (G : SimpleGraph V) (x : V → ℝ) (i j : V) : |fp G x i j| ≤ 1 := by
 unfold fp
 split
 ·exact abs_cos_le_one _
 ·simp
omit [Fintype V] in
lemma uy (G : SimpleGraph V) (x : V → ℝ) (i j k l : V) :
  c5 G x i j k l ≤ 1 := by
 rw [c5,abs_mul,abs_mul]
 exact mul_le_one₀ (mul_le_one₀ (eA _ _ _ _) (abs_nonneg _) (eA _ _ _ _))
  (abs_nonneg _) (eA _ _ _ _)
omit [Fintype V] in
lemma kC (G : SimpleGraph V) (i j k : V) : 0 < corner G i j k := by
 unfold corner
 split <;> norm_num
omit [Fintype V] in
lemma jF (G : SimpleGraph V) (h : eX x i j k ≤ 0) :
  dW G x i j k ≤ (if G.Adj i j then |cos (x i-x j)| else 1) * corner G i j k := by
 have hp : |fp G x i k * fp G x j k| ≤ corner G i j k := by
  rw [corner]
  split
  ·rename_i he
   rw [fp,if_pos he.1,fp,if_pos he.2]
   exact oI h
  ·rw [abs_mul]
   exact mul_le_one₀ (eA _ _ _ _) (abs_nonneg _) (eA _ _ _ _)
 rw [dW,lI G x k,mul_assoc,mul_comm (fp G x j k),abs_mul]
 have ht : |fp G x i j| = if G.Adj i j then |cos (x i - x j)| else 1 := by
  unfold fp; split <;> simp
 exact mul_le_mul ht.le hp (abs_nonneg _) ((abs_nonneg _).trans_eq ht)
lemma sC (G : SimpleGraph V) (h : ba S i j k) (x : V → ℝ) :
  |form G (insert i (insert j (insert k S))) x| =
   |form G S x| * dW G x i j k * ∏ l ∈ S, c5 G x i j k l := by
 have hj : j ∉ insert k S := by simp [h.jk,h.fj]
 have hi : i ∉ insert j (insert k S) := by simp [h.ij,h.ik,h.fi]
 rw [cP G _ hi,cP G _ hj,cP G _ h.fk,
  prod_insert hj,prod_insert h.fk,prod_insert h.fk,dW,lI G x k i]
 unfold c5
 simp only [← abs_prod,prod_mul_distrib,abs_mul]
 ring
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
def Common (G : SimpleGraph V) (i j k l : V) :=
 G.Adj i l ∧ G.Adj j l ∧ G.Adj k l
omit [Fintype V] in
lemma Common.last (h : Common G i j k l) : Common G j k i l :=
 ⟨h.2.1,h.2.2,h.1⟩
omit [Fintype V] in
lemma py (h : Common G i j k l) (hh : eX x i j l ≤ 0) :
  c5 G x i j k l ≤
   (1/2 * (|cos (x i+x j-2*x l)| * (1 - |cos (x i-x j)|))) * |cos (x k-x l)| := by
 rw [c5,fp,if_pos h.1,fp,if_pos h.2.1,fp,if_pos h.2.2,abs_mul]
 exact mul_le_mul_of_nonneg_right (i2 hh) (abs_nonneg _)
omit [Fintype V] in
lemma i8 (m : ℕ) (h : Common G i j k l) (ht : eX x i j k ≤ 0)
  (hh : eX x i j l ≤ 0) :
  dW G x i j k * c5 G x i j k l ^ m ≤
   (1/2:ℝ)^m * corner G i j k * wZ m (G.Adj i j) i j k l x := by
 have hn : 0 ≤ c5 G x i j k l := abs_nonneg _
 have hp : 0 ≤ dW G x i j k := abs_nonneg _
 refine (mul_le_mul (jF G ht) (pow_le_pow_left₀ hn (py h hh) m)
  (pow_nonneg hn _) (hp.trans (jF G ht))).trans_eq ?_
 simp only [wZ,cj,fQ,aJ,mul_pow]
 ring
omit [Fintype V] in
lemma gh (G : SimpleGraph V) (x : V → ℝ) (i j k : V) :
  dW G x i j k = dW G x j k i := by
 unfold dW
 congr 1
 ring
omit [Fintype V] in
lemma fP (G : SimpleGraph V) (x : V → ℝ) (i j k l : V) :
  c5 G x i j k l = c5 G x j k i l := by
 unfold c5
 congr 1
 ring
def jn (G : SimpleGraph V) (m : ℕ) (i j k l : V) (x : V → ℝ) :=
 (1/2:ℝ)^m * corner G i j k * wZ m (G.Adj i j) i j k l x
omit [Fintype V] in
lemma gm (G : SimpleGraph V) (m : ℕ) (i j k l : V) (x : V → ℝ) :
  0 ≤ jn G m i j k l x :=
 mul_nonneg (mul_nonneg (by positivity) (kC _ _ _ _).le) (rK _ _ _ _ _ _ _)
omit [Fintype V] in
lemma nD (m : ℕ) (h : Common G i j k l) (ht : eX x i j k ≤ 0) :
  dW G x i j k * c5 G x i j k l ^ m ≤
   jn G m i j k l x + jn G m j k i l x + jn G m k i j l x := by
 have hn := gm G m i j k l x
 have hn' := gm G m j k i l x
 have hn'' := gm G m k i j l x
 have h2 : eX x j k i ≤ 0 := (pP _ _ _ _).symm.trans_le ht
 have h3 : eX x k i j ≤ 0 := (pP _ _ _ _).symm.trans_le h2
 rcases lG l ht with ha | hb | hc
 ·exact (i8 m h ht ha).trans
   (le_add_of_le_of_nonneg (le_add_of_nonneg_right hn') hn'')
 ·rw [gh,fP]
  exact (i8 m h.last h2 hb).trans
   (le_add_of_le_of_nonneg (le_add_of_nonneg_left hn) hn'')
 ·rw [gh,fP,gh G x j,fP G x j]
  exact (i8 m h.last.last h3 hc).trans (le_add_of_nonneg_left (add_nonneg hn hn'))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
omit [Fintype V] in
lemma fG (S : Finset V) {f : V → ℝ} (h : ∀ i ∈ S, 0 ≤ f i) :
  (S.card:ℝ) * (∏ i ∈ S, f i) ≤ ∑ i ∈ S, (f i)^S.card := by
 by_cases hh : ∃ i ∈ S, f i = 0
 ·obtain ⟨i,hi,he⟩ := hh
  rw [prod_eq_zero hi he,mul_zero]
  exact sum_nonneg fun j hj => pow_nonneg (h j hj) _
 push Not at hh
 have hp (i) (hi : i ∈ S) : 0 < f i := lt_of_le_of_ne (h i hi) (hh i hi).symm
 let P := ∏ i ∈ S, f i
 have hP : 0 < P := prod_pos hp
 have h1 (i) (hi : i ∈ S) :
   ((S.card:ℝ) * log (f i) - log P + 1)*P ≤ f i ^ S.card := by
  have ht := pow_pos (hp i hi) S.card
  have he := log_le_sub_one_of_pos (div_pos ht hP)
  rw [log_div ht.ne' hP.ne',log_pow] at he
  exact (le_div_iff₀ hP).mp (by linarith only [he])
 have hh' := sum_le_sum h1
 rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,sum_const,
  nsmul_eq_mul,nsmul_eq_mul] at hh'
 have he : log P = ∑ i ∈ S, log (f i) := Real.log_prod hh
 rw [he,sub_self,zero_add,mul_one] at hh'
 exact hh'
omit [Fintype V] in
lemma eG (hT : T ⊆ S) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i)
  (h : ∀ i ∈ S, i ∉ T → f i ≤ 1) :
  (∏ i ∈ S, f i) ≤ ∏ i ∈ T, f i := by
 rw [← prod_sdiff hT]
 exact mul_le_of_le_one_left (prod_nonneg (fun _ _ => hf _)) (prod_le_one
  (fun _ _ => hf _) (fun i hi => h _ (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
def bD (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) (x : V → ℝ) :=
 |form G S x| * jn G m i j k l x
def eU (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) (x : V → ℝ) :=
 bD G S m i j k l x + bD G S m j k i l x + bD G S m k i j l x
lemma jt (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) (x : V → ℝ) :
  0 ≤ bD G S m i j k l x := mul_nonneg (abs_nonneg _) (gm _ _ _ _ _ _ _)
lemma fF (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) (x : V → ℝ) :
  bD G S m i j k l x =
   ((1/2:ℝ)^m * corner G i j k) * dN G S m (G.Adj i j) i j k l x := by
 unfold bD jn dN
 ring
lemma rY (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) (x : V → ℝ) :
  0 ≤ eU G S m i j k l x := add_nonneg
   (add_nonneg (jt _ _ _ _ _ _ _ _) (jt _ _ _ _ _ _ _ _))
   (jt _ _ _ _ _ _ _ _)
lemma kY (h : ba S i j k) (ht : T ⊆ S)
  (hc : ∀ l ∈ T, Common G i j k l) (x : V → ℝ) :
  T.card * fI G (insert i (insert j (insert k S))) i j k x ≤
   ∑ l ∈ T, eU G S T.card i j k l x := by
 rw [fI]
 split
 ·rename_i hh
  rw [sC G h]
  have h1 := eG ht (f:=c5 G x i j k)
   (fun _ => abs_nonneg _) (fun _ _ _ => uy _ _ _ _ _ _)
  have h2 := (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) T.card)).trans
   (fG T (fun _ _ => abs_nonneg _))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _)
   (show 0 ≤ dW G x i j k from abs_nonneg _))).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [mul_assoc,eU,bD,bD,bD,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (nD _ (hc l hl) hh) (abs_nonneg _)
 ·rw [mul_zero]
  exact sum_nonneg fun _ _ => rY _ _ _ _ _ _ _ _
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
def pw (G : SimpleGraph V) (m : ℕ) (i j k : V) :=
 corner G i j k * gw m (G.Adj i j)
def b3 (G : SimpleGraph V) (m : ℕ) (i j k : V) :=
 (1/2:ℝ)^m * Angle.H m ^ 2 * (pw G m i j k + pw G m j k i + pw G m k i j)
lemma Inn (G : SimpleGraph V) (S : Finset V) : 0 ≤ I G S :=
 integral_nonneg fun _ => abs_nonneg _
lemma xe (G : SimpleGraph V) (S : Finset V) : I G S ≤ 1 := by
 have hh := integral_mono (aN G S).int
  (integrable_const (1:ℝ)) (ck G S)
 unfold I
 simpa only [integral_const,probReal_univ,one_smul] using hh
lemma dg (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) :
  Integrable (bD G S m i j k l) (box V) := by
 have ht := (jK G S m (G.Adj i j) i j k l).const_mul
  ((1/2:ℝ)^m * corner G i j k)
 exact ht.congr (Filter.Eventually.of_forall fun x => (fF _ _ _ _ _ _ _ x).symm)
lemma n6 (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) :
  Integrable (eU G S m i j k l) (box V) :=
 ((dg G S m i j k l).add (dg G S m j k i l)).add (dg G S m k i j l)
lemma fm (G : SimpleGraph V) (h : ba S i j k) (hl : l ∈ S)
  (hm : 0 < m) :
  (∫ x, bD G S m i j k l x ∂box V) ≤
    I G S * ((1/2:ℝ)^m * Angle.H m ^ 2 * pw G m i j k) := by
 simp_rw [fF]
 rw [integral_const_mul,j7 _ _ _ h hl]
 have hh := kC G i j k
 have hp := Inn G S
 refine le_trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (kG hm (G.Adj i j)) (sq_nonneg _)) hp) (by positivity)) ?_
 unfold pw
 exact le_of_eq (by ring)
lemma lB (G : SimpleGraph V) (h : ba S i j k) (hl : l ∈ S)
  (hm : 0 < m) :
  (∫ x, eU G S m i j k l x ∂box V) ≤ I G S * b3 G m i j k := by
 have hi := dg G S m i j k l
 have hj := dg G S m j k i l
 have hk := dg G S m k i j l
 unfold eU
 erw [integral_add (hi.add hj) hk]
 simp only [Pi.add_apply]
 rw [integral_add hi hj,b3]
 refine (add_le_add (add_le_add (fm G h hl hm)
  (fm G h.last hl hm)) (fm G h.last.last hl hm)).trans_eq ?_
 ring
lemma lu (h : ba S i j k) (ht : T ⊆ S) (hp : 0 < T.card)
  (hc : ∀ l ∈ T, Common G i j k l) :
  part G (insert i (insert j (insert k S))) i j k ≤ I G S * b3 G T.card i j k := by
 have ha := fZ G (insert i (insert j (insert k S))) h.ij h.ik h.jk
 have hb (l : V) (_ : l ∈ T) := n6 G S T.card i j k l
 have hh := integral_mono (ha.int.const_mul (T.card:ℝ))
  (integrable_finsetSum T hb) (kY h ht hc)
 rw [integral_const_mul,integral_finsetSum _ hb] at hh
 have hu := sum_le_sum (s:=T) (fun l hl => lB G h (ht hl) hp)
 rw [sum_const,nsmul_eq_mul] at hu
 exact le_of_mul_le_mul_left (hh.trans hu) (Nat.cast_pos.mpr hp)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
def cu (S : Finset V) (i j k : V) := ((S.erase i).erase j).erase k
omit [Fintype V] in
lemma bT : l ∈ cu S i j k ↔ l ∈ S ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
 simp only [cu,mem_erase]
 tauto
lemma hQ {p : V × V} (hw : p ∈ cM (S.erase i)) :
  ba (cu S i p.1 p.2) i p.1 p.2 := by
 obtain ⟨a,b,c⟩ := fB hw
 exact ⟨by simp [bT],by simp [bT],by simp [bT],a,b,c⟩
lemma jV {p : V × V} (hi : i ∈ S) (hw : p ∈ cM (S.erase i)) :
  insert i (insert p.1 (insert p.2 (cu S i p.1 p.2))) = S := by
 obtain ⟨ha,hb,hc⟩ := aD hw
 rw [cu,insert_erase (mem_erase.mpr ⟨hc.symm,hb⟩),insert_erase ha,insert_erase hi]
lemma d9 {p : V × V} (hi : i ∈ S) (hw : p ∈ cM (S.erase i)) :
  (cu S i p.1 p.2).card + 3 = S.card := by
 have h := hQ hw
 have h1 : p.1 ∉ insert p.2 (cu S i p.1 p.2) := by simp [h.jk,h.fj]
 have h2 : i ∉ insert p.1 (insert p.2 (cu S i p.1 p.2)) := by simp [h.ij,h.ik,h.fi]
 have hh := congrArg Finset.card (jV hi hw)
 rwa [card_insert_of_notMem h2,card_insert_of_notMem h1,card_insert_of_notMem h.fk] at hh
lemma dz {p : V × V} (hi : i ∈ S) (hw : p ∈ cM (S.erase i))
  (ht : T ⊆ cu S i p.1 p.2) (hp : 0 < T.card) (hc : ∀ l ∈ T, Common G i p.1 p.2 l) :
  part G S i p.1 p.2 ≤ I G (cu S i p.1 p.2) * b3 G T.card i p.1 p.2 := by
 have hh := lu (hQ hw) ht hp hc
 rwa [jV hi hw] at hh
omit [Fintype V] in
lemma rp (h : ba S i j k) (hl : l ∈ S) :
  Common ⊤ i j k l :=
 ⟨(ne_of_mem_of_not_mem hl h.fi).symm,(ne_of_mem_of_not_mem hl h.fj).symm,
   (ne_of_mem_of_not_mem hl h.fk).symm⟩
def dd (m : ℕ) :=
 (1/2:ℝ)^m * Angle.H m ^ 2 * ((3/2) * (2/π) * (1/((m:ℝ)*(m+1))))
omit [Fintype V] in
lemma vL (m : ℕ) (h : ba S i j k) :
  b3 ⊤ m i j k = dd m := by
 simp only [b3,pw,corner,SimpleGraph.top_adj,ne_eq,h.ij,h.jk,h.ik,h.ij.symm,
  h.jk.symm,h.ik.symm,not_false_eq_true,true_and,if_true,gw,dd]
 ring
lemma uZ (m : ℕ) : 0 ≤ dd m := by unfold dd; positivity
end ab.af
namespace ab.Open
open Real
def G (x : ℝ) : ℝ := - log (1-x) / 2
@[simp] lemma qX : G 0 = 0 := by simp [G]
lemma wM {x : ℝ} (hx : x < 1) :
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
 qX ▸ inc hx hu
lemma positive {x : ℝ} (hx : 0 < x) (hu : x < 1) : 0 < G x := by
 have := support hu zero_lt_one
 rw [qX,sub_zero,sub_zero,div_one] at this
 linarith
lemma lower {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) : x/(2-x) ≤ G x := by
 have hp : 0 < 1-x := by linarith
 have h := aB.lower (show 1 ≤ (1-x)⁻¹ by rw [one_le_inv₀ hp]; linarith)
 have eq : 2*((1-x)⁻¹-1)/((1-x)⁻¹+1) = 2*(x/(2-x)) := by
  have hu' : 0 < 2-x := by linarith
  field_simp
  ring
 rw [eq,log_inv] at h
 unfold G
 linarith
lemma w7 {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) :
  y*G x ≤ x*G y := by
 have h1 := tangent (h.trans_lt hy) zero_lt_one
 rw [qX,sub_zero,sub_zero] at h1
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
lemma sW {r x u : ℝ} (hx : x < 1) (hu : u < 1) (hrx : r*x < 1)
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
lemma sT {r x u : ℝ} (hx : x < 1) (hu : u < 1) (hrx : r*x < 1)
  (hru : r*u < 1) :
  (1-r)*(x-u)/((1-u)*(1-r*x)) ≤ 2*(F r x-F r u) := by
 have h := sW hu hx hru hrx
 rw [show u-x = -(x-u) by ring,mul_neg,neg_div] at h
 linarith only [h]
lemma c8 {r x : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (hx : x < 1) : r*x < 1 := by
 rcases hr.eq_or_lt with e|h
 ·rw [← e,zero_mul]; norm_num
 exact (mul_lt_of_lt_one_right h hx).trans_le hs
lemma w0 {x u r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (h : u ≤ x) (hx : x < 1) :
  F r u ≤ F r x := by
 have hu := h.trans_lt hx
 have ha := c8 hr hs hx
 have h0 : 0 ≤ (1-r)*(x-u)/((1-u)*(1-r*x)) :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h))
   (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr ha.le))
 linarith only [h0,sT hx hu ha (c8 hr hs hu)]
end ab.Open
namespace ab.Wallis
open Real Angle
def C := log (π/2) / 2
def qJ (n : ℕ) : ℝ := log (H n) + C + log n/2
def err (n : ℕ) := qJ n + 1/(4*(n:ℝ))
lemma kz : Antitone H := by
 intro a b h
 exact div_le_div_of_nonneg_right (integral_sin_pow_antitone h) pi_pos.le
lemma product (n : ℕ) :
  H n * H (n+1) = 2/(π*((n:ℝ)+1)) := by
 induction n with
 | zero => simp [w2]
 | succ n ih =>
  rw [lQ n,mul_left_comm (H (n+1)),mul_comm (H (n+1)),ih]
  push_cast
  have := pi_pos
  field_simp
  ring
lemma j3 (n : ℕ) :
  log (H n) + log (H (n+1)) = -2*C-log ((n:ℝ)+1) := by
 rw [← log_mul (b9 _).ne' (b9 _).ne',product,C,log_div (by norm_num) (by positivity),
  log_mul pi_pos.ne' (by positivity),log_div pi_pos.ne' (by norm_num)]
 ring
lemma vj {n : ℕ} (hn : 1 ≤ n) : -(1/(2*(n:ℝ))) ≤ qJ n ∧ qJ n ≤ 0 := by
 have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
 have hl := j3 n
 have hm := log_le_log (b9 _) (kz (Nat.le_succ n))
 have hh := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
 rw [log_div (by positivity) hn0.ne',div_sub_one hn0.ne',
  show (n:ℝ)+1-n = 1 by ring] at hh
 constructor
 ·rw [qJ,show (1:ℝ)/(2*n) = (1/n)/2 by ring]
  linarith
 ·have hu := j3 (n-1)
  rw [Nat.sub_add_cancel hn,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel] at hu
  have h := log_le_log (b9 _) (kz (Nat.sub_le n 1))
  unfold qJ
  linarith
lemma increment {n : ℕ} (hn : 1 ≤ n) :
  qJ (n+2)-qJ n = log (1+1/((n:ℝ)*(n+2)))/2 := by
 have hp : 0 < (n:ℝ) := by exact_mod_cast hn
 have he : 1+1/((n:ℝ)*(n+2)) = ((n:ℝ)+1)^2/(n*((n:ℝ)+2)) := by
  field_simp
  ring
 rw [qJ,qJ,lQ,log_mul (by positivity) (b9 _).ne',
  log_div (by positivity) (by positivity),he,log_div (by positivity) (by positivity),
  log_pow,log_mul (by positivity) (by positivity)]
 push_cast
 ring
lemma iQ {n : ℕ} (hn : 1 ≤ n) :
  -(1/(2*(n:ℝ))) ≤ err n ∧ err n ≤ 1/(2*(n:ℝ)) := by
 have h := vj hn
 have hp : 0 < (n:ℝ) := by exact_mod_cast hn
 have hc : 0 < 1/(4*(n:ℝ)) := by positivity
 rw [err, show (1:ℝ)/(2*n)=2*(1/(4*n)) by ring]
 rw [show (1:ℝ)/(2*n)=2*(1/(4*n)) by ring] at h
 constructor <;> linarith
lemma qN {n : ℕ} (hn : 1 ≤ n) :
  err (n+2) ≤ err n ∧
  err n - err (n+2) ≤ 1/(24*(n:ℝ)^3) - 1/(24*((n:ℝ)+2)^3) := by
 have hp : 0 < (n:ℝ) := by exact_mod_cast hn
 let y := 1/((n:ℝ)*(n+2))
 have hy : 0 < y := by unfold y; positivity
 have h1 : err n-err (n+2) = (y-log (1+y))/2 := by
  have hh : qJ (n+2)-qJ n = log (1+y)/2 := increment hn
  rw [err,err,show qJ (n+2) = qJ n+log (1+y)/2 by linarith only [hh]]
  push_cast
  unfold y
  field_simp
  ring
 have h2 := log_le_sub_one_of_pos (by positivity : 0 < 1+y)
 have h3 := aB.lower (by linarith : 1 ≤ 1+y)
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
  have hs := qN (show 1 ≤ n+2*k by omega)
  rw [Nat.mul_succ,← Nat.add_assoc]
  refine ⟨hs.1.trans ih.1,ih.2.trans ?_⟩
  rw [R,R,Nat.cast_add (n+2*k),Nat.cast_ofNat]
  linarith only [hs.2]
lemma yb (n : ℕ) {a : ℝ} (h : 0 < a) :
  ∃ k : ℕ, 1/(2*(((n+2*k:ℕ):ℝ))) < a := by
 obtain ⟨k,hk⟩ := exists_nat_gt (1/a)
 have hk' : 0 < (k:ℝ) := (by positivity : 0 < 1/a).trans hk
 refine ⟨k,?_⟩
 push_cast
 rw [div_lt_iff₀ (by positivity)]
 rw [div_lt_iff₀ h] at hk
 nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h.le]
lemma rx {n : ℕ} (hn : 1 ≤ n) :
  0 ≤ err n ∧ err n ≤ 1/(24*(n:ℝ)^3) := by
 constructor
 ·by_contra! h
  obtain ⟨k,hk⟩ := yb n (neg_pos.mpr h)
  have hp := (iQ (show 1 ≤ n+2*k by omega)).1
  linarith only [hp,hk,(compare hn k).1]
 ·change err n ≤ R n
  by_contra! h
  obtain ⟨k,hk⟩ := yb n (sub_pos.mpr h)
  have hp := (iQ (show 1 ≤ n+2*k by omega)).2
  have hr : 0 ≤ R (n+2*k) := by unfold R; positivity
  linarith only [hp,hk,hr,(compare hn k).2]
end ab.Wallis
namespace ab.da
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
lemma jl {x : ℝ} (hx : 0 ≤ x) : x-x^2/2 ≤ log (1+x) := by
 refine le_trans ?_ (aB.lower (by linarith : 1 ≤ 1+x))
 field_simp
 nlinarith [pow_nonneg hx 3]
lemma uG {x : ℝ} (hx : 0 ≤ x) :
  log (1+x) ≤ x-x^2/2+x^3/3 := by
 have hh := aB.ao (f := fun u => u-u^2/2+u^3/3-log (1+u)) hx (by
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
lemma sX {x : ℝ} (hx : 0 ≤ x) :
  x-x^2/2+x^3/3-x^4/4 ≤ log (1+x) := by
 have hh := aB.ao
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
lemma bP : 225/1000 < C ∧ C < 226/1000 := by
 have hh := Box.lA
 simp only [Box.Has,Box.lX] at hh
 push_cast at hh
 unfold C
 constructor <;> linarith
lemma pz : (289:ℝ)/100 < log 18 ∧ log 18 < 3 := by
 have hl := _root_.ab.Bound.fA
  (by decide +kernel : (289:ℚ)/100 < (Box.automatic 18).lo)
 have hu := _root_.ab.Bound.hZ
  (by decide +kernel : (Box.automatic 18).hi < 3)
 push_cast at hl hu
 exact ⟨hl,hu⟩
lemma q9 : (299:ℝ)/100 < log 20 ∧ log 20 < 3 := by
 have hl := _root_.ab.Bound.fA
  (by decide +kernel : (299:ℚ)/100 < (Box.automatic 20).lo)
 have hu := _root_.ab.Bound.hZ
  (by decide +kernel : (Box.automatic 20).hi < 3)
 push_cast at hl hu
 exact ⟨hl,hu⟩
lemma dJ {d : ℝ} (hd : 18 ≤ d) :
  289/100 < log d ∧ log d ≤ 3+(d-18)/18 := by
 have hp : 0 < d := by linarith
 exact ⟨pz.1.trans_le (log_le_log (by norm_num) hd),
  by linarith [tangent hp (by norm_num : (0:ℝ) < 18),pz.2]⟩
lemma gC {d : ℝ} (hd : 20 ≤ d) :
  299/100+(d-20)/d < log d ∧ log d ≤ 3+(d-20)/20 := by
 have hp : 0 < d := by linarith
 have hh : (0:ℝ) < 20 := by norm_num
 exact ⟨by linarith [support hp hh,q9.1],by linarith [tangent hp hh,q9.2]⟩
end ab.da
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {r : ℝ}
def fx (r : ℝ) := 1/2 + 1/r
lemma qh (hr : 21 ≤ r) : 1/2 ≤ fx r ∧ fx r ≤ 1 := by
 have hp : 0 < r := by linarith
 unfold fx
 constructor
 ·linarith [one_div_pos.mpr hp]
 ·field_simp; linarith
lemma qG (hr : 21 ≤ r) :
  1/2-3/(2*r)+3/(2*r^2) ≤ r * eF r (fx r) := by
 have hp : 0 < r := by linarith
 norm_num [eF,fx,iz]
 field_simp
 rw [← sub_nonneg]
 obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hr
 ring_nf
 positivity
lemma pa (hr : 21 ≤ r) :
  r*(r-1)/2 * eE r ≤ 1/4-1/(4*r)+19/(10*r^2) := by
 have hp : 0 < r := by linarith
 have h2 : 0 < r-2 := by linarith
 have h4 : 0 < r-4 := by linarith
 have h6 : 0 < r-6 := by linarith
 norm_num [eE,mJ]
 field_simp
 rw [← sub_nonneg]
 obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hr
 ring_nf
 positivity
lemma gR (hr : 21 ≤ r) :
  1/4 - 5/(4*r) - 2/(5*r^2) ≤ cV r (fx r) := by
 unfold cV
 exact le_trans (le_of_eq (by ring)) (sub_le_sub (qG hr) (pa hr))
lemma uL (hr : 21 ≤ r) : 0 < cV r (fx r) := by
 refine lt_of_lt_of_le ?_ (gR hr)
 have hp : 0 < r := by linarith
 field_simp
 nlinarith
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {c t : ℝ}
lemma vB {t : ℝ} (h : |t| < π/2) : cos t ≤ exp (-(1/2:ℝ) * t^2) := by
 have hl := qv (c:=1) (x:=t) zero_le_one le_rfl (abs_lt.mp h)
 have hp : 0 ≤ node 1 (sin t ^ 2) := by
  norm_num [node]
  positivity
 rw [← Real.log_le_log_iff (cos_pos_of_mem_Ioo (abs_lt.mp h)) (exp_pos _),log_exp]
 linarith only [hl,hp]
lemma pl (S : Finset V) (x : V → ℝ) :
  au ⊤ (1/2) S x ≤ exp (-((S.card:ℝ)/2) * (∑ i ∈ S, x i ^ 2)) := by
 rw [au]
 split
 ·rename_i h
  have hh : form ⊤ S x ≤ exp (-(1/2:ℝ) * (∑ a ∈ cM S, (x a.1-x a.2)^2)) := by
   rw [dh,mul_sum,exp_sum]
   exact prod_le_prod (fun _ ha => (gu h (aD ha).1 (aD ha).2.1).le)
    (fun _ ha => vB (h _ (aD ha).1 _ (aD ha).2.1))
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  linarith only [cf S x]
 ·exact (exp_pos _).le
def cG (m : ℝ) := (1-m/2)*log m - (m-1)*Wallis.C
def scale (m : ℝ) := exp (cG m)
lemma ax (m : ℝ) : 0 < scale m := exp_pos _
lemma lR (hm : 0 < m) : width ((m:ℝ)/2) ^ m =
  width (1/2) / m * scale m := by
 have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
 have h : 0 < (m:ℝ)/2 := by positivity
 have h2 : (0:ℝ) < 1/2 := by norm_num
 have hn := eO h
 have ht := eO h2
 apply Real.log_injOn_pos (pow_pos hn _) (mul_pos (div_pos ht hp) (ax _))
 rw [log_pow,jA h,log_mul (by positivity) (ax _).ne',
  log_div ht.ne' hp.ne',jA h2,scale,log_exp,cG,Wallis.C,
  log_div hp.ne' two_ne_zero,log_div one_ne_zero two_ne_zero,log_one,
  log_div pi_pos.ne' two_ne_zero]
 ring
lemma sI (hi : i ∈ S) : J ⊤ S i ≤ scale S.card := by
 have hs := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
 have hn : 0 < (S.card:ℝ)/2 := by positivity
 have hh := integral_mono (dB ⊤ (by norm_num : (0:ℝ) < 1/2) hs)
  (ed S hn) (pl S)
 rw [gd ⊤ hi (by norm_num),pd,lR hs] at hh
 exact le_of_mul_le_mul_left hh
  (div_pos (eO (by norm_num)) (Nat.cast_pos.mpr hs))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
variable {r : ℝ}
def d7 (r : ℝ) := -1/2 + 1/(8*r) + 4/(5*r^2)
lemma pO (hr : 21 ≤ r) :
  d7 r ≤ r*(-log (1+1/r)/2-1/(4*(r+1))) + log (1+2/r)/2 +
   cV r (fx r) := by
 have hp : 0 < r := by linarith
 have h1 := mul_le_mul_of_nonneg_left (da.uG (show 0 ≤ 1/r by positivity)) hp.le
 have h2 := da.jl (show 0 ≤ 2/r by positivity)
 have h3 : d7 r ≤ r*(-(1/r-(1/r)^2/2+(1/r)^3/3)/2-1/(4*(r+1))) +
   (2/r-(2/r)^2/2)/2 + (1/4 - 5/(4*r) - 2/(5*r^2)) := by
  unfold d7
  field_simp
  rw [← sub_nonneg]
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hr
  ring_nf
  positivity
 linarith only [h1,h2,h3,gR hr]
lemma rX {r : ℝ} (hr : 0 < r) :
  log (width (fx r)) = -Wallis.C - log (1+2/r)/2 := by
 have hu : 0 < 1+2/r := by positivity
 rw [jA (show 0 < fx r by unfold fx; positivity),
  show fx r = (1+2/r)/2 by unfold fx; ring,log_div hu.ne' two_ne_zero,
  Wallis.C,log_div pi_pos.ne' two_ne_zero]
 ring
lemma rf (n : ℕ) (hn : 0 < n) :
  -log (1+1/(n:ℝ))/2-1/(4*((n:ℝ)+1)) ≤
   log (Angle.H (n+1)) + Wallis.C + log n/2 := by
 have h := (Wallis.rx (n:=n+1) (by omega)).1
 have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
 rw [Wallis.err,Wallis.qJ,Nat.cast_add,Nat.cast_one,
  show (n:ℝ)+1 = n*(1+1/(n:ℝ)) by field_simp,
  log_mul hp.ne' (by positivity)] at h
 rw [show (n:ℝ)*(1+1/(n:ℝ)) = n + 1 by field_simp] at h
 linarith only [h]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
omit [Fintype V] in
lemma lS (S : Finset V) (hs : 21 ≤ S.card) :
  width (fx S.card) / S.card * (scale S.card * exp (d7 S.card)) ≤
   normalizer S * exp (cV S.card (fx S.card)) := by
 have h : 21 ≤ (S.card:ℝ) := by exact_mod_cast hs
 have hp : 0 < (S.card:ℝ) := by linarith
 have hm : 0 < fx S.card := by unfold fx; positivity
 have ht := eO hm
 have hn := Angle.b9 (S.card+1)
 unfold normalizer scale
 rw [← log_le_log_iff (by positivity) (by positivity),
  log_mul (by positivity) (by positivity),log_mul (exp_pos _).ne' (exp_pos _).ne',
  log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp,log_exp,log_pow,
  log_div ht.ne' hp.ne',rX hp,cG]
 linarith only [pO h,
  mul_le_mul_of_nonneg_left (rf S.card (by omega)) hp.le]
lemma wB (hi : i ∈ S) (hs : 21 ≤ S.card) :
  scale S.card * exp (d7 S.card) ≤ J ⊤ S i := by
 have h : 21 ≤ (S.card:ℝ) := by exact_mod_cast hs
 have hp : 0 < (S.card:ℝ) := by linarith
 have hm : 0 < fx S.card := by unfold fx; positivity
 obtain ⟨ha,hb⟩ := qh h
 have hd := lH (S:=S) ha hb (uL h).le (by omega)
 rw [add_sub_cancel_right,mul_one] at hd
 have hu := uv (S:=S) ⊤ hm (by omega)
 rw [gd ⊤ hi hm] at hu
 exact le_of_mul_le_mul_left ((lS S hs).trans (hd.trans hu))
  (div_pos (eO hm) hp)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {r q : ℝ}
lemma tB (hr : 3 ≤ r) :
  ((r+1)/2) * (log (r+3)-log r) ≤ 3/2 := by
 have hp : 0 < r := by linarith
 let f := fun y : ℝ => (y-1/y)/2 - log y
 have hy : 1 ≤ (r+3)/r := (one_le_div hp).mpr (by linarith)
 have h := aB.ao (f:=f) hy (by
  intro y h
  have hu : 0 < y := by linarith [h.1]
  have hi := hasDerivAt_id' y
  refine ⟨_,((hi.sub ((hasDerivAt_const y (1:ℝ)).div hi hu.ne')).div_const 2).sub
   (hi.log hu.ne'),?_⟩
  norm_num
  field_simp
  nlinarith [sq_nonneg (y-1)])
 simp only [f,div_one,sub_self,zero_div,log_one,
  log_div (by positivity : r+3 ≠ 0) hp.ne'] at h
 have ha : 0 ≤ (r+1)/2 := by positivity
 refine (mul_le_mul_of_nonneg_left (sub_nonneg.mp h) ha).trans ?_
 field_simp
 nlinarith
lemma kH (hr : 3 ≤ r) (hq : 0 < q) (hs : q^2 ≤ r) :
  scale r ≤ (9*r^2/q) * scale (r+3) := by
 have hp : 0 < r := by linarith
 have ht : 3*Wallis.C + 3/2 < log 9 := by
  have hl := _root_.ab.Bound.fA
   (by decide +kernel : (219:ℚ)/100 < (Box.automatic 9).lo)
  push_cast at hl
  linarith [da.bP.2]
 have hh := log_le_log (pow_pos hq 2) hs
 rw [log_pow,Nat.cast_ofNat] at hh
 rw [← log_le_log_iff (ax _) (mul_pos (by positivity) (ax _)),
  log_mul (by positivity) (ax _).ne',log_div (by positivity) hq.ne',
  log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat,scale,scale,log_exp,log_exp,
  cG,cG]
 linarith only [ht,hh,tB hr]
lemma p3 (hm : 1 ≤ m) : Angle.H m ^ 2 ≤ (2/π)/(m:ℝ) := by
 have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.lt_of_succ_le hm
 have hh := (Wallis.vj hm).2
 have ht := Angle.b9 m
 rw [← log_le_log_iff (by positivity) (by positivity),log_pow,Nat.cast_ofNat,
  log_div (by positivity) hp.ne',log_div two_ne_zero pi_pos.ne']
 rw [Wallis.qJ,Wallis.C,log_div pi_pos.ne' two_ne_zero] at hh
 linarith only [hh]
lemma density : 2/π ≤ 16/25 := by
 rw [div_le_iff₀ pi_pos]
 linarith [pi_gt_d2]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
def eg (b : ℕ) := (((b:ℝ)+2)*(b+1)/2) * dd b
lemma pV {A : ℝ} (hi : i ∈ S) (hm : S.card = m+3)
  (hp : 0 < m) (h : ∀ U : Finset V, U.card = m → I ⊤ U ≤ A) :
  bu ⊤ S i ≤ A * eg m := by
 have hh (p : V × V) (hw : p ∈ cM (S.erase i)) :
   part ⊤ S i p.1 p.2 ≤ A * dd m := by
  let U := cu S i p.1 p.2
  have hn : U.card = m := Nat.add_right_cancel ((d9 hi hw).trans hm)
  have hu := hQ hw
  have ht := dz (G:=⊤) hi hw (Subset.refl U) (hn.symm ▸ hp)
   (fun l hl => rp hu hl)
  rw [vL _ hu,show (cu S i p.1 p.2).card = m from hn] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (h _ hn) (uZ m))
 refine (sum_le_sum hh).trans_eq ?_
 have he : (S.erase i).card = m+2 := by rw [card_erase_of_mem hi,hm]; omega
 rw [sum_const,nsmul_eq_mul,gA,he,Nat.cast_add,Nat.cast_ofNat,eg]
 ring
def aG (b : ℕ) (q : ℝ) := (1/2:ℝ)^b * (3*((b:ℝ)+2)/q)
lemma se {q : ℝ} (hm : 3 ≤ m) (hp : 0 < q) (hq : q^2 ≤ (m:ℝ)) :
  scale m * eg m ≤ scale (m+3) * aG m q := by
 have h : 3 ≤ (m:ℝ) := by exact_mod_cast hm
 have hh : 0 < (m:ℝ) := by linarith
 have hn := p3 (by omega : 1 ≤ m)
 have ht := hn.trans (div_le_div_of_nonneg_right density hh.le)
 have hb := kH h hp hq
 have hs := ax ((m:ℝ)+3)
 unfold eg dd aG
 calc
  _ ≤ (9*(m:ℝ)^2/q * scale (m+3)) * (((m+2)*(m+1)/2) *
    ((1/2:ℝ)^m * ((16/25)/(m:ℝ)) * ((3/2)*(16/25)*(1/((m:ℝ)*(m+1)))))) := by
   gcongr ?_ * (_ * (_ * ?_ * (_ * ?_ * _)))
   exact density
  _ ≤ _ := by
   field_simp
   linarith
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
lemma eD {q : ℝ} (hq : 0 < q) : Antitone (fun b => aG b q) := by
 apply antitone_nat_of_succ_le
 intro b
 rw [aG,aG,Nat.cast_succ,pow_succ,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 field_simp
 linarith only [Nat.cast_nonneg (α:=ℝ) b]
lemma d5 {q A : ℝ} (hi : i ∈ S) (hs : S.card = m+3)
  (hm : 3 ≤ m) (hp : 0 < q) (hq : q^2 ≤ (m:ℝ)) (ha : 0 ≤ A)
  (h : ∀ U : Finset V, U.card = m → I ⊤ U ≤ scale m * A) :
  bu ⊤ S i ≤ scale S.card * (A * aG m q) := by
 have hh := pV hi hs (by omega) h
 rw [hs,Nat.cast_add,Nat.cast_ofNat]
 exact hh.trans (by
  rw [mul_right_comm (scale m),mul_comm A,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (se hm hp hq) ha)
lemma aX {q A B : ℝ} (hs : S.card = m+3)
  (hm : 3 ≤ m) (hp : 0 < q) (hq : q^2 ≤ (m:ℝ)) (ha : 0 ≤ A)
  (h : ∀ U : Finset V, U.card = m → I ⊤ U ≤ scale m * A)
  (hb : 1 + A * aG m q ≤ B) :
  I ⊤ S ≤ scale S.card * B := by
 obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
 refine (g8 ⊤ S i).trans ((add_le_add (sI hi)
  (d5 hi hs hm hp hq ha h)).trans ?_)
 exact by linarith only [mul_le_mul_of_nonneg_left hb (ax (S.card:ℝ)).le]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
lemma qC {r : ℝ} (h : 3 ≤ r) (hu : r ≤ 5) : 1 ≤ scale r * 30 := by
 have hp : 0 < r := by linarith
 have hb : log r ≤ 161/100 := by
  have ht := _root_.ab.Bound.hZ (by decide +kernel : (Box.automatic 5).hi < 161/100)
  push_cast at ht
  exact (log_le_log hp hu).trans ht.le
 have hl : (34:ℝ)/10 < log 30 := by
  have ht := _root_.ab.Bound.fA (by decide +kernel : (34:ℚ)/10 < (Box.automatic 30).lo)
  push_cast at ht
  exact ht
 rw [← log_le_log_iff one_pos (mul_pos (ax _) (by norm_num)),log_one,
  log_mul (ax _).ne' (by norm_num),scale,log_exp,cG]
 linarith only [hl,mul_le_mul_of_nonneg_left hb (show 0 ≤ r/2-1 by linarith),
  mul_le_mul_of_nonneg_left da.bP.2.le (show 0 ≤ r-1 by linarith),hu]
lemma nN (h : 3 ≤ S.card) (hu : S.card ≤ 5) : I ⊤ S ≤ scale S.card * 30 :=
 (xe _ _).trans (qC (by exact_mod_cast h) (by exact_mod_cast hu))
lemma tq (h : 3 ≤ S.card) : I ⊤ S ≤ scale S.card * 40 := by
 generalize hx : S.card = n at *
 induction n using Nat.strong_induction_on generalizing S with
 | h n ih =>
  subst n
  by_cases h5 : S.card ≤ 5
  ·exact (nN h h5).trans (mul_le_mul_of_nonneg_left (by norm_num) (ax _).le)
  let b := S.card-3
  have he : S.card = b+3 := by unfold b; omega
  have hb : 3 ≤ b := by omega
  have hb' : 3 ≤ (b:ℝ) := by exact_mod_cast hb
  have hq : (3/2:ℝ)^2 ≤ b := by linarith
  by_cases hh : b ≤ 5
  ·refine aX (A:=30) he hb (by norm_num) hq (by norm_num) ?_ ?_
   ·intro U hu
    rw [← hu]; exact nN (by omega) (by omega)
   ·have ht := eD (show (0:ℝ) < 3/2 from by norm_num) hb
    norm_num [aG] at ht ⊢
    linarith only [ht]
  ·refine aX (A:=40) he hb (by norm_num) hq (by norm_num) ?_ ?_
   ·intro U hu
    rw [← hu]
    apply ih U.card (by omega) <;> first | rfl | omega
   ·have ht := eD (show (0:ℝ) < 3/2 from by norm_num) (by omega : 6 ≤ b)
    norm_num [aG] at ht ⊢
    linarith only [ht]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
lemma xJ (h : 9 ≤ S.card) : I ⊤ S ≤ scale S.card * (11) := by
 let b := S.card-3
 have he : S.card = b+3 := by unfold b; omega
 have hb : 6 ≤ b := by omega
 have hb' : 6 ≤ (b:ℝ) := by exact_mod_cast hb
 have hq : (3/2:ℝ)^2 ≤ b := by linarith
 refine aX (A:=40) he (by omega) (by norm_num) hq (by norm_num) ?_ ?_
 ·intro U hu
  rw [← hu]; exact tq (by omega)
 ·have ht := eD (show (0:ℝ) < 3/2 from by norm_num) hb
  norm_num [aG] at ht ⊢
  linarith only [ht]
lemma o7 (h : 12 ≤ S.card) : I ⊤ S ≤ scale S.card * (5/4) := by
 let b := S.card-3
 have he : S.card = b+3 := by unfold b; omega
 have hb : 9 ≤ b := by omega
 have hb' : 9 ≤ (b:ℝ) := by exact_mod_cast hb
 have hq : (3:ℝ)^2 ≤ b := by linarith
 refine aX (A:=11) he (by omega) (by norm_num) hq (by norm_num) ?_ ?_
 ·intro U hu
  rw [← hu]; exact xJ (by omega)
 ·have ht := eD (show (0:ℝ) < 3 from by norm_num) hb
  norm_num [aG] at ht ⊢
  linarith only [ht]
lemma tV (h : 15 ≤ S.card) : I ⊤ S ≤ scale S.card * (101/100) := by
 let b := S.card-3
 have he : S.card = b+3 := by unfold b; omega
 have hb : 12 ≤ b := by omega
 have hb' : 12 ≤ (b:ℝ) := by exact_mod_cast hb
 have hq : (3:ℝ)^2 ≤ b := by linarith
 refine aX (A:=5/4) he (by omega) (by norm_num) hq (by norm_num) ?_ ?_
 ·intro U hu
  rw [← hu]; exact o7 (by omega)
 ·have ht := eD (show (0:ℝ) < 3 from by norm_num) hb
  norm_num [aG] at ht ⊢
  linarith only [ht]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
lemma qT (hm : 18 ≤ m) :
  (((m:ℝ)+3)^2) * (101/100 * aG m 4) ≤ 3/100 := by
 induction m, hm using Nat.le_induction with
 | base => norm_num [aG]
 | succ n hn ih =>
  apply le_trans _ ih
  rw [aG,aG,Nat.cast_succ,pow_succ (1/2:ℝ) n]
  have hh : 18 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : ((n:ℝ)+1+3)^2 * (n+1+2) ≤ 2 * (n+3)^2 * (n+2) := by
   rw [← sub_nonneg]
   generalize (n:ℝ) = r at *
   obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hh
   ring_nf
   positivity
  linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (1/2:ℝ)^n)]
lemma fO (hi : i ∈ S) (hs : 21 ≤ S.card) :
  bu ⊤ S i ≤ scale S.card * (3/(100*(S.card:ℝ)^2)) := by
 let b := S.card-3
 have he : S.card = b+3 := by unfold b; omega
 have hb : 18 ≤ b := by omega
 have hb' : 18 ≤ (b:ℝ) := by exact_mod_cast hb
 have hq : (4:ℝ)^2 ≤ b := by linarith
 refine (d5 (A:=101/100) hi he (by omega) (by norm_num) hq
  (by norm_num) ?_).trans (mul_le_mul_of_nonneg_left ?_ (ax _).le)
 ·intro U hu
  rw [← hu]; exact tV (by omega)
 rw [he,Nat.cast_add,Nat.cast_ofNat,le_div_iff₀ (by positivity)]
 linarith only [qT hb]
end ab.af
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {X Y : eI V} {B : Finset V} {v i j : V}
def drop (v : V) (X : eI V) := fun i => if i = v then ∅ else (X i).erase v
def extend (v : V) (B : Finset V) (Y : eI V) :=
 fun i => if i = v then B else if i ∈ B then insert v (Y i) else Y i
omit [Fintype V] in
lemma f0 : j ∈ drop v X i ↔ i ≠ v ∧ j ≠ v ∧ j ∈ X i := by
 by_cases h : i = v <;> simp [drop,h]
lemma av.delete (h : av G S X) (v : V) : av G (S.erase v) (drop v X) := by
 constructor
 ·intro i j hj
  obtain ⟨hi,hj,he⟩ := f0.mp hj
  obtain ⟨a,b,c⟩ := aR.mp (h.sub _ he)
  exact aR.mpr ⟨mem_erase.mpr ⟨hi,a⟩,mem_erase.mpr ⟨hj,b⟩,c⟩
 ·intro i j
  rw [f0,f0,h.sym i j]
  tauto
lemma av.qQ (h : av G (S.erase v) X) (i : V) : v ∉ X i :=
 fun hx => (mem_erase.mp (aR.mp (h.sub i hx)).2.1).1 rfl
lemma av.rQ (h : av G (S.erase v) X) : X v = ∅ :=
 eq_empty_of_forall_notMem fun i hx => h.qQ i ((h.sym _ _).mp hx)
lemma cq (hb : B ⊆ ay G S v) (hy : av G (S.erase v) Y) :
  j ∈ extend v B Y i ↔ (i=v ∧ j∈B) ∨ (j=v ∧ i∈B) ∨ j∈Y i := by
 have hv : v ∉ B := fun h => dj G S v (hb h)
 by_cases hi : i = v
 ·simp [hi,extend,hv,hy.rQ]
 ·by_cases hx : i ∈ B <;> simp [extend,hi,hx]
lemma av.lift (h : av G (S.erase v) Y) (hb : B ⊆ ay G S v) :
  av G S (extend v B Y) := by
 constructor
 ·intro i j hj
  rcases (cq hb h).mp hj with ⟨rfl,hb1⟩|⟨rfl,hi⟩|hy1
  ·exact hb hb1
  ·exact dr.mpr (hb hi)
  ·obtain ⟨hi,hj,e⟩ := aR.mp (h.sub _ hy1)
   exact aR.mpr ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,e⟩
 ·intro i j
  rw [cq hb h,cq hb h,h.sym i j]
  tauto
lemma pK (h : av G S X) (v : V) :
  extend v (X v) (drop v X) = X := by
 ext i j
 rw [cq (h.sub _) (h.delete v),f0]
 by_cases hi : i = v
 ·subst i
  have hx : v ∉ X v := fun hv => dj G S v (h.sub v hv)
  tauto
 by_cases hj : j = v
 ·simp [hi,hj,h.sym i v]
 ·simp [hi,hj]
lemma o6 (h : av G (S.erase v) Y) (hb : B ⊆ ay G S v) :
  drop v (extend v B Y) = Y := by
 ext i j
 rw [f0,cq hb h]
 by_cases hi : i = v
 ·simp [hi,h.rQ]
 by_cases hj : j = v
 ·simp [hj,h.qQ]
 ·simp [hi,hj]
lemma qr (G : SimpleGraph V) (S : Finset V) (v : V) (f : eI V → ℝ) :
  ∑ X ∈ du G S, f X =
  ∑ Y ∈ du G (S.erase v), ∑ B ∈ (ay G S v).powerset, f (extend v B Y) := by
 rw [← sum_product (f:=fun z : eI V × Finset V => f (extend v z.2 z.1))]
 symm
 refine sum_bij' (fun z _ => extend v z.2 z.1) (fun X _ => (drop v X,X v)) ?_ ?_ ?_ ?_ ?_
 ·intro z hz
  obtain ⟨hy,hb⟩ := mem_product.mp hz
  exact a7.mpr ((a7.mp hy).lift (mem_powerset.mp hb))
 ·intro X hx
  exact mem_product.mpr ⟨a7.mpr ((a7.mp hx).delete v),
   mem_powerset.mpr ((a7.mp hx).sub _)⟩
 ·rintro ⟨Y,B⟩ h
  obtain ⟨hy,hb⟩ := mem_product.mp h
  exact Prod.ext (o6 (a7.mp hy) (mem_powerset.mp hb)) (by simp [extend])
 ·intro X hx
  exact pK (a7.mp hx) v
 ·intro _ _; rfl
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v i j : V}
 {X Y : eI V} {T U : Finset (V × V)} {m : fJ V}
def free (G : SimpleGraph V) (S : Finset V) (v i : V) := dE G i \ ay G (S.erase v) i
def q (G : SimpleGraph V) (S : Finset V) (v i : V) := (free G S v i).card
def slots (G : SimpleGraph V) (S : Finset V) (v : V) :=
 univ.filter fun x : V × V => x.1 ∈ ay G S v ∧ x.2 ∈ free G S v x.1
def jy (T : Finset (V × V)) := Set.InjOn Prod.fst (↑T : Set (V × V))
def bz (Y : eI V) (T : Finset (V × V)) : eI V := fun i => Y i ∪ bs T i
def bZ (T : Finset (V × V)) := T.image Prod.fst
def c2 (G : SimpleGraph V) (S : Finset V) (v : V) :=
 (slots G S v).powerset.filter jy
@[simp] lemma de : (i,j) ∈ slots G S v ↔ i ∈ ay G S v ∧ j ∈ free G S v i := by
 simp [slots]
@[simp] lemma aI : T ∈ c2 G S v ↔ T ⊆ slots G S v ∧ jy T := by
 simp [c2]
lemma kL (G : SimpleGraph V) (S : Finset V) (v i : V) :
  free G S v i ⊆ dE G i := sdiff_subset
lemma uq (h : i ∈ ay G S v) : v ∈ free G S v i := by
 have he := (aR.mp h).2.2.symm
 exact mem_sdiff.mpr ⟨bh.mpr he,fun h' => (mem_erase.mp (aR.mp h').2.1).1 rfl⟩
lemma q_pos (h : i ∈ ay G S v) : 0 < q G S v i :=
 card_pos.mpr ⟨v,uq h⟩
lemma q_le (G : SimpleGraph V) (S : Finset V) (v i : V) : q G S v i ≤ deg G i :=
 card_le_card (kL G S v i)
lemma l4 (h : i ∈ ay G S v) : ay G (S.erase v) i = (ay G S i).erase v := by
 have hi : i ≠ v := fun e => dj G S v (e ▸ h)
 ext j
 simp only [aR,mem_erase]
 tauto
lemma ve (h : i ∈ ay G S v) : q G S v i + size G S i = deg G i+1 := by
 have he : 0 < (ay G S i).card := card_pos.mpr ⟨v,dr.mp h⟩
 rw [q,free,card_sdiff_of_subset (f3 G _ i),l4 h,
  card_erase_of_mem (dr.mp h)]
 have hh := size_le G S i
 unfold deg size at *
 omega
lemma pM (h : T ⊆ slots G S v) (i : V) : bs T i ⊆ free G S v i :=
 fun _ hj => (de.mp (h (bV.mp hj))).2
lemma g7 (h : T ⊆ slots G S v) : bZ T ⊆ ay G S v := by
 intro a ha
 obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ha
 exact (de.mp (h hij)).1
omit [Fintype V] in
lemma jy.card_eq (h : jy T) : (bZ T).card = T.card := card_image_of_injOn h
lemma fl : i ∈ bZ T ↔ (bs T i).Nonempty := by
 constructor
 ·intro h
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
  exact ⟨_,bV.mpr hab⟩
 ·rintro ⟨j,hj⟩
  exact mem_image.mpr ⟨(i,j),bV.mp hj,rfl⟩
lemma jy.pn (h : jy T) (i : V) :
  (bs T i).card = if i ∈ bZ T then 1 else 0 := by
 by_cases hi : i ∈ bZ T
 ·rw [if_pos hi]
  exact le_antisymm (uT h i) (card_pos.mpr (fl.mp hi))
 ·rw [if_neg hi,not_nonempty_iff_eq_empty.mp (mt fl.mpr hi),card_empty]
lemma kZ (hy : av G (S.erase v) Y) (ht : T ⊆ slots G S v) :
  Disjoint (bits Y) T := by
 apply disjoint_left.mpr
 rintro ⟨i,j⟩ hj ht'
 exact (mem_sdiff.mp (de.mp (ht ht')).2).2 (hy.sub i (aQ.mp hj))
lemma j2 (Y : eI V) (T : Finset (V × V)) :
  bits (bz Y T) = bits Y ∪ T := by
 ext ⟨i,j⟩; simp [bz]
lemma lK (hy : av G (S.erase v) Y) (ht : T ⊆ slots G S v) (i : V) :
  bz Y T i ⊆ dE G i :=
 union_subset (hy.il i) ((pM ht i).trans (kL _ _ _ _))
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
@[simp] lemma cA (s : Finset V) (w : W) : w ∈ e.pre s ↔ e.f w ∈ s := by
 simp [pre]
lemma gx (i : W) (s : Finset V) (hs : s ⊆ dE G (e.f i)) :
  (e.pre s).image e.f = s := by
 ext j
 simp only [mem_image, cA]
 constructor
 ·rintro ⟨w,h,rfl⟩
  exact h
 ·intro h
  obtain ⟨w,rfl⟩ := e.closed _ _ (bh.mp (hs h))
  exact ⟨w,h,rfl⟩
lemma lW (i : W) (s : Finset V) (hs : s ⊆ dE G (e.f i)) :
  (e.pre s).card = s.card := by
 rw [← card_image_of_injective _ e.inj,e.gx i s hs]
lemma vf (i : W) : deg H i = deg G (e.f i) := by
 have he : dE H i = e.pre (dE G (e.f i)) := by
  ext j; simp only [cA,bh,e.adj]
 rw [deg, deg, he]
 exact e.lW i _ (Subset.refl _)
def restrict (u : EO G) : EO H := by
 refine ⟨fun w => e.pre (u.val (e.f w)), ⟨?_,?_⟩,?_⟩
 ·intro i j; rw [e.adj, cA, cA, u.property.1.cover]
 ·intro i j; rw [cA, cA]; exact u.property.1.disjoint _ _
 ·intro i
  rw [e.lW i _ (u.property.1.sub _),u.property.2,e.vf]
@[simp] lemma mem_restrict (u : EO G) (i j : W) :
  j ∈ (e.restrict u).val i ↔ e.f j ∈ u.val (e.f i) := e.cA _ _
lemma xy {u v : EO G} (hu : e.restrict u = e.restrict v) (i : W) :
  u.val (e.f i) = v.val (e.f i) := by
 have he (p : EO G) : ((e.restrict p).val i).image e.f = p.val (e.f i) :=
  e.gx i _ (p.property.1.sub _)
 rw [← he u,← he v, hu]
lemma injective (h : Function.Surjective e.f) : Function.Injective e.restrict := by
 intro u v he
 apply Subtype.ext
 funext i
 obtain ⟨j,rfl⟩ := h i
 exact e.xy he j
end Inclusion
def ofEquiv (f : W ≃ V) (h : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) :
  Inclusion H G :=
 ⟨f, f.injective, h, fun _ j _ => f.surjective j⟩
lemma mI (f : W ≃ V)
  (h : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) : epsilon H = epsilon G := by
 have h' : ∀ i j, G.Adj i j ↔ H.Adj (f.symm i) (f.symm j) := by
  intro i j; rw [h]; simp
 rw [cx,cx]
 exact le_antisymm
  (Fintype.card_le_of_injective _ ((ofEquiv f.symm h').injective f.symm.surjective))
  (Fintype.card_le_of_injective _ ((ofEquiv f h).injective f.surjective))
lemma jX (V : Type) [Fintype V] :
  epsilon (⊤ : SimpleGraph V) = ai (Fintype.card V) := by
 exact mI (Fintype.equivFin V) (G := K _) (by
  intro i j; simp [K, SimpleGraph.top_adj])
lemma mH (V : Type) [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
  epsilon G = 1 := by
 let u : EO G := ⟨fun _ => ∅, ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩,
  fun i => isEmptyElim i⟩
 rw [cx, Fintype.card_eq_one_iff]
 exact ⟨u, fun x => Subtype.ext (funext fun i => isEmptyElim i)⟩
lemma kO (V : Type) [Fintype V] : ib (⊤ : SimpleGraph V) := by
 have ht : (epsilon (⊤ : SimpleGraph V) : ℝ) = target (⊤ : SimpleGraph V) := by
  cases isEmpty_or_nonempty V with
  | inl h => simp [mH, target]
  | inr h =>
   have hn : 0 < Fintype.card V := Fintype.card_pos
   have hp := rk (Fintype.card V - 1)
   rw [Nat.sub_add_cancel hn] at hp
   rw [jX]
   simpa only [target, b7, prod_const, card_univ] using hp.symm
 exact ⟨ht.le, iff_of_true ht (fun i j _ => (SimpleGraph.top_adj i j).2)⟩
end ab
end
namespace ab.Score
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
abbrev a3 (t : V → ℕ) :=
 {p : V → Finset V // aO ⊤ p ∧ ∀ i, (p i).card = t i}
def count (t : V → ℕ) : ℕ := Nat.card (a3 t)
omit [Fintype V] in
lemma fw (t : V → ℕ) [Fintype (a3 t)] :
  count t = Fintype.card (a3 t) := Nat.card_eq_fintype_card
lemma regular (k : ℕ) (h : Fintype.card V = k+k+1) :
  count (fun _ : V => k) = ai (k+k+1) := by
 rw [← h, ← jX V]
 have hp : (fun p : V → Finset V => aO ⊤ p ∧ ∀ i, (p i).card = k) =
   (fun p => aO ⊤ p ∧ Balanced ⊤ p) := by
  funext p
  apply propext
  simp only [Balanced,b7,h,Nat.add_sub_cancel,← two_mul]
  simp
 unfold count a3 epsilon EO
 rw [hp]
def pull (e : W ≃ V) (t : W → ℕ) (s : V → ℕ) (hs : ∀ i, t i = s (e i))
  (u : a3 s) : a3 t := by
 let f : Inclusion (⊤ : SimpleGraph W) (⊤ : SimpleGraph V) := ofEquiv e (by simp [SimpleGraph.top_adj])
 refine ⟨fun i => f.pre (u.val (f.f i)),⟨?_,?_⟩,?_⟩
 ·intro i j
  rw [f.adj, Inclusion.cA, Inclusion.cA, u.property.1.cover]
 ·intro i j
  rw [Inclusion.cA, Inclusion.cA]
  exact u.property.1.disjoint _ _
 ·intro i
  rw [f.lW i _ (u.property.1.sub _),u.property.2,hs]
  rfl
lemma count_le (e : W ≃ V) (t : W → ℕ) (s : V → ℕ) (hs : ∀ i, t i = s (e i)) :
  count s ≤ count t := by
 rw [fw,fw]
 apply Fintype.card_le_of_injective (pull e t s hs)
 intro u v huv
 apply Subtype.ext
 funext i
 ext j
 obtain ⟨a,rfl⟩ := e.surjective i
 obtain ⟨b,rfl⟩ := e.surjective j
 let f : Inclusion (⊤ : SimpleGraph W) (⊤ : SimpleGraph V) := ofEquiv e (by simp [SimpleGraph.top_adj])
 change f.f b ∈ u.val (f.f a) ↔ f.f b ∈ v.val (f.f a)
 rw [← f.cA,← f.cA]
 change b ∈ (pull e t s hs u).val a ↔ b ∈ (pull e t s hs v).val a
 rw [huv]
lemma gb (e : W ≃ V) {t : W → ℕ} {s : V → ℕ} (hs : ∀ i, t i = s (e i)) :
  count t = count s := by
 exact le_antisymm (count_le e.symm s t (fun i => by rw [hs, Equiv.apply_symm_apply]))
  (count_le e t s hs)
def t9 (b : V → Bool) := univ.filter fun i => b i = true
def hF (b : V → Bool) := (t9 b).card
def front (k : ℕ) (s : V → ℕ) : Option V → ℕ
 | none => k
 | some i => s i
def fb (a : Finset V) (b : Bool) : Finset (Option V) :=
 if b then a.image some else insert none (a.image some)
@[simp] lemma yi {b : V → Bool} {i : V} : i ∈ t9 b ↔ b i = true := by
 simp [t9]
omit [Fintype V] in
@[simp] lemma xM (a : Finset V) (b : Bool) (i : V) :
  some i ∈ fb a b ↔ i ∈ a := by
 cases b <;> simp [fb]
omit [Fintype V] in
@[simp] lemma xL (a : Finset V) (b : Bool) :
  none ∈ fb a b ↔ b = false := by
 cases b <;> simp [fb]
omit [Fintype V] in
lemma nc (a : Finset V) (b : Bool) :
  (fb a b).card = a.card + (if b then 0 else 1) := by
 cases b <;> simp [fb,card_image_of_injective _ (Option.some_injective V)]
def extend (b : V → Bool) (p : V → Finset V) : Option V → Finset (Option V)
 | none => (t9 b).image some
 | some i => fb (p i) (b i)
@[simp] lemma xN (b : V → Bool) (p : V → Finset V) (i : V) :
  some i ∈ extend b p none ↔ b i = true := by simp [extend]
lemma lN (b : V → Bool) {p : V → Finset V} (hp : aO ⊤ p) :
  aO ⊤ (extend b p) := by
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
@[simp] lemma xX (p : Option V → Finset (Option V)) (i j : V) :
  j ∈ tail p i ↔ some j ∈ p (some i) := by simp [tail]
lemma oQ {p : Option V → Finset (Option V)} (hp : aO ⊤ p) :
  aO ⊤ (tail p) := by
 constructor
 ·intro i j
  simpa [SimpleGraph.top_adj] using hp.cover (some i) (some j)
 ·intro i j
  simpa using hp.disjoint (some i) (some j)
@[simp] lemma jC (b : V → Bool) (p : V → Finset V) :
  bits (extend b p) = b := by ext; simp [bits]
@[simp] lemma pv (b : V → Bool) (p : V → Finset V) :
  tail (extend b p) = p := by ext; simp [extend]
lemma jQ {p : Option V → Finset (Option V)} (hp : aO ⊤ p) :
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
def cU (b : Bool) : ℕ := if b then 0 else 1
def allowed (s : V → ℕ) (b : V → Bool) := ∀ i, cU (b i) ≤ s i
def lower (s : V → ℕ) (b : V → Bool) (i : V) := s i - cU (b i)
abbrev Slice (k : ℕ) (s : V → ℕ) (b : V → Bool) :=
 {p : V → Finset V // aO ⊤ p ∧ hF b = k ∧
  ∀ i, (p i).card + cU (b i) = s i}
lemma cq (k : ℕ) (s : V → ℕ) (b : V → Bool) (p : V → Finset V) :
  (∀ i, (extend b p i).card = front k s i) ↔
  hF b = k ∧ ∀ i, (p i).card + cU (b i) = s i := by
 have hc : (extend b p none).card = hF b :=
  card_image_of_injective _ (Option.some_injective V)
 constructor
 ·intro h
  refine ⟨hc ▸ h none, fun i => ?_⟩
  simpa only [extend,nc,front,cU] using h (some i)
 ·rintro ⟨h,g⟩ (_|i)
  ·exact hc.trans h
  ·exact (nc _ _).trans (g i)
def qD (k : ℕ) (s : V → ℕ) (u : a3 (front k s)) :
  Σ b : V → Bool, Slice k s b :=
 ⟨bits u.val, tail u.val, oQ u.property.1, (cq _ _ _ _).mp (by
   rw [jQ u.property.1]
   exact u.property.2)⟩
def put (k : ℕ) (s : V → ℕ) (u : Σ b : V → Bool, Slice k s b) :
  a3 (front k s) :=
 ⟨extend u.1 u.2.val, lN _ u.2.property.1,
   (cq _ _ _ _).mpr u.2.property.2⟩
lemma tS {k : ℕ} {s : V → ℕ} {a b : V → Bool} {u : Slice k s a} {v : Slice k s b}
  (h : a = b) (he : u.val = v.val) : HEq u v := by
 subst b
 exact heq_of_eq (Subtype.ext he)
def vl (k : ℕ) (s : V → ℕ) :
  a3 (front k s) ≃ Σ b : V → Bool, Slice k s b where
 toFun := qD k s
 invFun := put k s
 left_inv u := Subtype.ext (jQ u.property.1)
 right_inv u := by
  rcases u with ⟨b,p,h⟩
  exact Sigma.ext (jC b p) (tS (jC b p) (pv b p))
lemma q7 (k : ℕ) (s : V → ℕ) (b : V → Bool) :
  Nat.card (Slice k s b) =
   if hF b = k ∧ allowed s b then count (lower s b) else 0 := by
 split
 next h =>
  have hp : (fun p : V → Finset V => aO ⊤ p ∧ hF b = k ∧
                   ∀ i, (p i).card + cU (b i) = s i) =
           (fun p => aO ⊤ p ∧ ∀ i, (p i).card = lower s b i) := by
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
lemma sB (k : ℕ) (s : V → ℕ) :
  count (front k s) = ∑ b : V → Bool,
   if hF b = k ∧ allowed s b then count (lower s b) else 0 := by
 rw [count, Nat.card_congr (vl k s),Nat.card_eq_fintype_card,Fintype.card_sigma]
 apply sum_congr rfl
 intro b _
 rw [← Nat.card_eq_fintype_card]
 apply q7
end ab.Score
namespace ab.Score
open Finset
open scoped Classical
def cm (l : List ℕ) := count l.get
lemma kE {n : ℕ} (s : Fin n → ℕ) :
  cm (List.ofFn s) = count s := by
 apply gb (finCongr (List.length_ofFn (f := s)))
 intro i
 simp [finCongr]
 rfl
lemma sD {l r : List ℕ} (h : List.Perm l r) :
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
lemma ja {l r : List ℕ} (h : List.Perm l r) : cm l = cm r := by
 obtain ⟨e,he⟩ := sD h
 exact gb e he
lemma oG (k : ℕ) : cm (List.replicate (k+k+1) k) = ai (k+k+1) := by
 have h : List.replicate (k+k+1) k = List.ofFn (fun _ : Fin (k+k+1) => k) := by
  simp [List.replicate_succ]
 rw [h,kE,regular k (Fintype.card_fin _)]
lemma sa : cm [] = 1 := by
 let u : a3 ([] : List ℕ).get := ⟨fun _ => ∅,
  ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
 rw [cm,fw,Fintype.card_eq_one_iff]
 exact ⟨u, fun x => Subtype.ext (funext fun i => Fin.elim0 i)⟩
lemma vi {l : List ℕ} {a : ℕ} (ha : a ∈ l) (hl : l.length ≤ a) : cm l = 0 := by
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
 have _ : IsEmpty (a3 l.get) := ⟨fun u => by
  have h := card_le_univ (u.val i)
  have hs := card_le_card (u.property.1.sub i)
  rw [u.property.2,hi] at hs
  have ht := sj (⊤ : SimpleGraph (Fin l.length)) i
  rw [deg,Fintype.card_fin] at ht
  omega⟩
 rw [cm,fw,Fintype.card_eq_zero]
def a5 {α : Type} {n : ℕ} (a : α) (s : Fin n → α) : Fin (n+1) → α :=
 Fin.cons a s
@[simp] lemma wR {α : Type} {n : ℕ} (a : α) (s : Fin n → α) :
  a5 a s 0 = a := rfl
@[simp] lemma wE {α : Type} {n : ℕ} (a : α) (s : Fin n → α) (i : Fin n) :
  a5 a s i.succ = s i := by simp [a5]
@[simp] lemma wQ {α : Type} {n : ℕ} (a : α) (s : Fin n → α) :
  List.ofFn (a5 a s) = a :: List.ofFn s := by simp [List.ofFn_succ]
lemma ft {n : ℕ} (x : Bool) (b : Fin n → Bool) :
  hF (a5 x b) = (if x then 1 else 0) + hF b := by
 have hw {m : ℕ} (c : Fin m → Bool) : hF c = ∑ i, if c i then (1:ℕ) else 0 := by
  simp [hF,t9]
 rw [hw,hw,Fin.sum_univ_succ]
 cases x <;> simp
lemma dy {n : ℕ} (a : ℕ) (s : Fin n → ℕ) (x : Bool) (b : Fin n → Bool) :
  allowed (a5 a s) (a5 x b) ↔ cU x ≤ a ∧ allowed s b := by
 simp [allowed,Fin.forall_fin_succ]
lemma gU {n : ℕ} (a : ℕ) (s : Fin n → ℕ) (x : Bool) (b : Fin n → Bool) :
  lower (a5 a s) (a5 x b) = a5 (a-cU x) (lower s b) := by
 funext i
 cases i using Fin.cases <;> simp [lower]
end ab.Score
namespace ab.Score
def bs : List ℕ → ℕ → List (List ℕ)
 | [], k => if k = 0 then [[]] else []
 | a :: l, k =>
  (if k = 0 then [] else (bs l (k - 1)).map (a :: ·)) ++
  (if a = 0 then [] else (bs l k).map ((a - 1) :: ·))
noncomputable section
open Finset
open scoped Classical
def d0 (F : List ℕ → ℕ) {n : ℕ} (s : Fin n → ℕ) (k : ℕ) :=
 ∑ b : Fin n → Bool, if hF b = k ∧ allowed s b then F (List.ofFn (lower s b)) else 0
lemma oA (F : List ℕ → ℕ) {n : ℕ} (s : Fin n → ℕ) (a k : ℕ) :
  d0 F (a5 a s) k =
  (if k = 0 then 0 else d0 (fun t => F (a::t)) s (k-1)) +
  (if a = 0 then 0 else d0 (fun t => F ((a-1)::t)) s k) := by
 unfold d0
 rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
 change (∑ b : Fin n → Bool, if hF (a5 true b) = k ∧ allowed (a5 a s) (a5 true b)
           then F (List.ofFn (lower (a5 a s) (a5 true b))) else 0) +
     (∑ b : Fin n → Bool, if hF (a5 false b) = k ∧ allowed (a5 a s) (a5 false b)
           then F (List.ofFn (lower (a5 a s) (a5 false b))) else 0) = _
 congr 1
 ·cases k with
  | zero => simp [ft]
  | succ t => simp [ft,dy,gU,cU,Nat.add_comm 1]
 ·cases a with
  | zero => simp [dy,cU]
  | succ a => simp [ft,dy,gU,cU]
lemma oR (l : List ℕ) (k : ℕ) (F : List ℕ → ℕ) :
  d0 F l.get k = ((bs l k).map F).sum := by
 induction l generalizing k F with
 | nil =>
  have hw (b : Fin 0 → Bool) : hF b = 0 := by simp [hF,t9]
  have ha (b : Fin 0 → Bool) : allowed ([] : List ℕ).get b := fun i => Fin.elim0 i
  cases k <;> simp [d0, hw, ha, bs]
 | cons a l ih =>
  have he : (a :: l).get = a5 a l.get := by
   funext i
   cases i using Fin.cases <;> simp
  rw [he,oA,ih,ih,bs,List.map_append,List.sum_append]
  simp only [apply_ite (List.map F),apply_ite List.sum,List.map_nil,List.sum_nil,
   List.map_map,Function.comp_def]
lemma mL (k : ℕ) (l : List ℕ) :
  cm (k::l) = ((bs l k).map cm).sum := by
 rw [← oR,cm]
 have ht : count (k :: l).get = count (front k l.get) := by
  apply gb (finSuccEquiv l.length)
  intro i
  cases i using Fin.cases <;> simp [front]
 rw [ht, sB, d0]
 simp only [kE]
 congr 1
 ext b
 simp
end
end ab.Score
namespace ab.Score
open Finset
open scoped Classical
def pending (t q : List ℕ) (k : ℕ) : ℕ :=
 ((bs t k).map fun r => cm (r ++ q)).sum
lemma n5 (t : List ℕ) {q q' : List ℕ} (hp : q.Perm q') (k : ℕ) :
  pending t q k = pending t q' k := by
 apply congrArg List.sum
 apply List.map_congr_left
 exact fun r _ => ja (hp.append_left r)
lemma mz (t q : List ℕ) (a k : ℕ) :
  (((bs t k).map (a :: ·)).map fun r => cm (r ++ q)).sum =
    pending t (a::q) k := by
 rw [List.map_map]
 apply congrArg List.sum
 apply List.map_congr_left
 intro r _
 exact ja List.perm_middle.symm
lemma fv (t q : List ℕ) (a k : ℕ) :
  pending (a::t) q k =
   (if k = 0 then 0 else pending t (a::q) (k-1)) +
   (if a = 0 then 0 else pending t ((a-1)::q) k) := by
 rw [pending,bs,List.map_append,List.sum_append]
 by_cases hk : k = 0 <;> by_cases ha : a = 0 <;>
  simp only [hk,ha,if_false,if_true,List.map_nil,List.sum_nil,mz]
lemma sb (n : ℕ) (f : ℕ → ℕ) :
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
def cB (a c : ℕ) (t q : List ℕ) (k i : ℕ) : ℕ :=
 if i ≤ k ∧ (a ≠ 0 ∨ i = c) then pending t (assign a c i q) (k-i) else 0
lemma tg (a c : ℕ) (t q : List ℕ) (k i : ℕ) :
  cB a (c+1) t q k (i+1) =
   if k = 0 then 0 else cB a c t (a::q) (k-1) i := by
 cases k with
 | zero => simp [cB]
 | succ k =>
  simp only [cB,Nat.succ_le_succ_iff,Nat.succ.injEq,Nat.succ_ne_zero,if_false,
   Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  split
  ·apply n5
   unfold assign
   rw [Nat.succ_sub_succ_eq_sub,List.replicate_succ,List.cons_append,
    ← List.append_assoc,← List.append_assoc]
   exact List.perm_middle.symm
  ·rfl
lemma qW (a c : ℕ) (t q : List ℕ) (k i : ℕ) (hi : i ≤ c) :
  cB a (c+1) t q k i =
   if a = 0 then 0 else cB a c t ((a-1)::q) k i := by
 by_cases ha : a = 0
 ·simp [cB,ha,show i ≠ c+1 by omega]
 ·simp [cB,ha,assign,show c+1-i = c-i+1 by omega,
   List.replicate_succ' (n:=c-i) (a:=a-1)]
lemma nY (a c : ℕ) (t q : List ℕ) (k : ℕ) :
  pending (List.replicate c a ++ t) q k =
   ∑ i ∈ range (c+1), c.choose i * cB a c t q k i := by
 induction c generalizing q k with
 | zero => simp [cB,assign]
 | succ c ih =>
  rw [List.replicate_succ,List.cons_append,fv,ih,ih,sb]
  congr 1
  ·by_cases hk : k = 0 <;> simp [tg,hk]
  ·rw [sum_congr rfl (show ∀ i ∈ range (c+1), c.choose i * cB a (c+1) t q k i =
          c.choose i * (if a = 0 then 0 else cB a c t ((a-1)::q) k i) from
           fun i hi => by rw [qW _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))])]
   by_cases ha : a = 0 <;> simp [ha]
end ab.Score
namespace ab.Cnt
open ab.Score
open Finset
open scoped Classical
def bJ : List ℕ → ℕ
 | [] => 0
 | a::t => 32^a + bJ t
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
lemma qk {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl
lemma x6 (g : ℕ → ℕ) (n : ℕ) : lp g n = ∑ t ∈ range n, g t := by
 induction n with
 | zero => rfl
 | succ n ih => rw [sum_range_succ, ← ih]; exact Nat.add_comm (g n) _
lemma yj : ∀ c < 32, ∀ i < 32, ch c i = c.choose i := by decide +kernel
def ex (b : ℕ) : List ℕ → List ℕ
 | [] => []
 | c::t => List.replicate c b ++ ex (b+1) t
def ky : List ℕ → ℕ
 | [] => 0
 | c::t => c + 32 * ky t
lemma iB (l r : List ℕ) : bJ (l ++ r) = bJ l + bJ r := by
 induction l with
 | nil => simp [bJ]
 | cons a l ih => simp [bJ, ih, add_assoc]
lemma kx (c a : ℕ) : bJ (List.replicate c a) = c * 32^a := by
 induction c with
 | zero => simp [bJ]
 | succ c ih => simp [List.replicate_succ, bJ, ih]; ring
lemma q6 (b : ℕ) (l : List ℕ) : bJ (ex b l) = 32^b * ky l := by
 induction l generalizing b with
 | nil => simp [ex, ky, bJ]
 | cons c l ih => rw [ex, iB, kx, ih, ky, pow_succ]; ring
lemma vS {b x : ℕ} {l : List ℕ} (h : x ∈ ex b l) : b ≤ x := by
 induction l generalizing b with
 | nil => simp [ex] at h
 | cons c l ih =>
  rw [ex, List.mem_append] at h
  rcases h with h | h
  ·exact (List.eq_of_mem_replicate h).ge
  ·exact (Nat.le_succ b).trans (ih h)
lemma kr (b : ℕ) (l : List ℕ) : (ex (b+1) l).map (· - 1) = ex b l := by
 induction l generalizing b with
 | nil => rfl
 | cons c l ih => simp [ex, ih]
lemma nZ (x b : ℕ) (cs : List ℕ) (h : x < cs.length) : ∃ ds : List ℕ,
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
  cs.length = n ∧ ky cs = bJ l ∧ (ex 0 cs).Perm l := by
 induction l with
 | nil =>
  refine ⟨List.replicate n 0, by simp, ?_, ?_⟩
  ·induction n with
   | zero => rfl
   | succ n ih => simp [List.replicate_succ, ky, bJ, ih (by simp)]
  ·have : ∀ n b, ex b (List.replicate n 0) = [] := by
    intro n
    induction n with
    | zero => intro b; rfl
    | succ n ih => intro b; simp [List.replicate_succ, ex, ih]
   rw [this]
 | cons a l ih =>
  obtain ⟨cs, h1, h2, h3⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  obtain ⟨ds, h4, h5, h6⟩ := nZ a 0 cs (h1 ▸ h a List.mem_cons_self)
  refine ⟨ds, h4.trans h1, by rw [h5, h2, bJ, add_comm], h6.trans ?_⟩
  rw [zero_add]
  exact h3.cons a
lemma uc (t q : List ℕ) (k : ℕ) (hk : t.length < k) : pending t q k = 0 := by
 induction t generalizing q k with
 | nil => simp [pending,bs,show k ≠ 0 by simpa using (Nat.ne_of_gt hk)]
 | cons a t ih =>
  rw [List.length_cons] at hk
  rw [fv,ih _ _ (by omega),ih _ _ (by omega)]
  simp
lemma mT (t q : List ℕ) (h : ∀ x ∈ t, 1 ≤ x) :
  pending t q 0 = cm (t.map (· - 1) ++ q) := by
 have : bs t 0 = [t.map (· - 1)] := by
  induction t with
  | nil => simp [bs]
  | cons a t ih =>
   have := h a List.mem_cons_self
   rw [bs, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
   simp [show a ≠ 0 by omega]
 simp [pending, this]
lemma vt (t q : List ℕ) : pending t q t.length = cm (t ++ q) := by
 have h1 : ∀ (t : List ℕ) k, t.length < k → bs t k = [] := by
  intro t
  induction t with
  | nil => intro k h; simp [bs, show k ≠ 0 by simpa using (Nat.ne_of_gt h)]
  | cons a t ih =>
   intro k h
   rw [List.length_cons] at h
   rw [bs, ih _ (by omega), ih _ (by omega)]
   simp
 have : bs t t.length = [t] := by
  induction t with
  | nil => simp [bs]
  | cons a t ih => simp [bs, ih, h1 t (t.length+1) (by omega)]
 simp [pending, this]
lemma go_s (T : ℕ → ℕ) (f Q P s k acc : ℕ) : go T (f+1) Q P s k acc =
  Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ)
   (force (Q%32) fun c => force (k-(s-c)) fun lo => lp (fun t => force (lo+t) fun i =>
     ch c i * go T f (Q/32) (P*32) (s-c) (k-i) (acc+P*(c-i+32*i))) (min c k+1-lo))
   (T (acc+Q*(P*32))) (Nat.beq k s)) (T (acc+Q*P)) (Nat.beq k 0) := rfl
lemma vC {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
 Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)
lemma x3 {T : ℕ → ℕ} {M : ℕ} (hT : ∀ l : List ℕ, l.length = M → T (bJ l) = cm l)
  (f : ℕ) : ∀ (cs q : List ℕ) (b k s : ℕ), cs.length < f → k ≤ s → s = (ex (b+1) cs).length →
  s ≤ 31 → s + q.length = M →
  go T f (ky cs) (32^b) s k (bJ q) = pending (ex (b+1) cs) q k := by
 induction f with
 | zero => intro cs q b k s h; omega
 | succ f ih =>
  intro cs q b k s hf hk hs h31 hM
  rw [go_s]
  by_cases h0 : k = 0
  ·subst h0
   change T _ = _
   rw [mT _ _ fun x hx => (Nat.le_add_left 1 b).trans (vS hx), kr,
    ← hT _ (by have := congrArg List.length (kr b cs)
               rw [List.length_map] at this
               rw [List.length_append, ← this, ← hs, hM]), iB, q6]
   congr 1
   exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))
  rw [vC h0]
  by_cases h1 : k = s
  ·rw [show Nat.beq k s = true by simpa using h1]
   change T _ = _
   rw [h1, hs, vt, ← hT _ (by rw [List.length_append, ← hs, hM]), iB, q6]
   congr 1
   refine (add_comm _ _).trans (congrArg (· + _) ?_)
   ring
  rw [vC h1]
  cases cs with
  | nil => simp [ex] at hs; omega
  | cons c cs =>
   rw [ex, List.length_append, List.length_replicate] at hs
   have hc : c < 32 := by omega
   have hm : ky (c::cs) % 32 = c := by rw [ky]; omega
   have hd : ky (c::cs) / 32 = ky cs := by rw [ky]; omega
   simp only [qk, x6, hm, hd]
   rw [ex, nY]
   change ∑ t ∈ range (min c k + 1 - (k-(s-c))), ch c (k-(s-c)+t) *
    go T f (ky cs) (32^b*32) (s-c) (k-(k-(s-c)+t))
     (bJ q + 32^b*(c-(k-(s-c)+t)+32*(k-(s-c)+t))) = _
   have hz : ∀ i ∈ range (c+1), i ∉ Ico (k-(s-c)) (min c k+1) →
     c.choose i * cB (b+1) c (ex (b+1+1) cs) q k i = 0 := by
    intro i hi hn
    rw [mem_range] at hi
    rw [mem_Ico, not_and_or] at hn
    rw [cB]
    split
    ·rw [uc _ _ _ (by omega), mul_zero]
    ·rw [mul_zero]
   rw [← sum_subset (fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega) hz,
    sum_Ico_eq_sum_range]
   refine sum_congr rfl fun t ht => ?_
   rw [mem_range] at ht
   set i := k-(s-c)+t
   have hi : i ≤ c ∧ i ≤ k ∧ k - i ≤ s - c := by omega
   rw [yj c hc i (by omega), cB, if_pos ⟨hi.2.1, Or.inl (Nat.succ_ne_zero b)⟩, ← pow_succ]
   congr 1
   rw [← ih cs _ (b+1) (k-i) (s-c) (by simpa using hf) hi.2.2 (by omega) (by omega)
    (by simp [assign]; omega)]
   congr 1
   rw [assign, iB, iB, kx, kx, Nat.add_sub_cancel, pow_succ]
   ring
lemma xl {h : ℕ → ℕ → ℕ} (f : ℕ) : ∀ (cs : List ℕ) (a : ℕ), cs.length < f → ex a cs ≠ [] →
  (ex a cs).length ≤ 31 → (∀ x ∈ ex a cs, x ≤ 31) →
  (∀ b c ds, ds.length < cs.length → ex b ((c+1)::ds) = ex a cs → h b (ky ((c+1)::ds)) = cm (ex a cs)) →
  low h f a (ky cs) = cm (ex a cs) := by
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
  V m (bJ l) = cm l := by
 induction m generalizing l with
 | zero => rw [List.length_eq_zero_iff.mp hl]; exact sa.symm
 | succ m ih =>
  obtain ⟨cs, h1, h2, h3⟩ := digits (m+1) l hx
  rw [← h2, ← ja h3]
  have hle := h3.length_eq.trans hl
  let T := fun K => Bool.rec (motive := fun _ => ℕ) 0 (force K (V m)) (Nat.blt K (Nat.pow 32 m))
  have hT : ∀ l : List ℕ, l.length = m → T (bJ l) = cm l := by
   intro l hl
   change Bool.rec (motive := fun _ => ℕ) 0 (force (bJ l) (V m)) (Nat.blt (bJ l) (32^m)) = _
   rw [qk]
   by_cases hb : ∀ x ∈ l, x < m
   ·have : bJ l < 32^m := by
     cases m with
     | zero => rw [List.length_eq_zero_iff.mp hl]; decide
     | succ m =>
            have : bJ l ≤ l.length * 32^m := by
             clear hl
             induction l with
             | nil => simp [bJ]
             | cons a l ih' =>
              have h1 := ih' fun x hx => hb x (List.mem_cons_of_mem _ hx)
              have h2 : 32^a ≤ 32^m := Nat.pow_le_pow_right (by decide)
               (Nat.le_of_lt_succ (hb a List.mem_cons_self))
              rw [bJ, List.length_cons, add_mul, one_mul]
              omega
            refine this.trans_lt ?_
            rw [hl, pow_succ, mul_comm]
            exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    rw [show Nat.blt (bJ l) (32^m) = true by simpa [Nat.blt_eq] using this]
    exact ih (by omega) l hl hb
   ·push Not at hb
    obtain ⟨x, hx, hb⟩ := hb
    rw [vi hx (hl.trans_le hb)]
    have : 32^m ≤ bJ l := by
     clear hl
     induction l with
     | nil => simp at hx
     | cons a l ih' =>
            rw [bJ]
            rcases List.mem_cons.mp hx with rfl | hx
            ·exact (Nat.pow_le_pow_right (by decide) hb).trans (Nat.le_add_right _ _)
            ·exact (ih' hx).trans (Nat.le_add_left _ _)
    rw [show Nat.blt (bJ l) (32^m) = false by
     rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; omega]
  rw [V_s]
  refine xl 32 cs 0 (by omega) (fun h => by simp [h] at hle) (by omega) (fun x hx' => ?_) ?_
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
   have hw : cm (ex 0 ((c+1)::ds)) = pending (List.replicate c 0 ++ ex 1 ds) [] 0 := by
    rw [ex, List.replicate_succ, List.cons_append, mL]
    simp [pending]
   rw [hw]
   cases c with
   | zero =>
    change T (ky ds) = _
    rw [List.replicate_zero, List.nil_append, mT _ _ fun x hx => vS hx, kr,
     List.append_nil, ← hT, q6, pow_zero, one_mul]
    have := congrArg List.length (kr 0 ds)
    rw [List.length_map] at this
    rw [zero_add] at this hle
    omega
   | succ c =>
    change 0 = _
    rw [List.replicate_succ, List.cons_append, fv]
    simp
  | succ b =>
   have h1' : Nat.sub (ky ((c+1)::ds)) 1 = ky (c::ds) := by
    change c+1 + 32 * ky ds - 1 = c + 32 * ky ds
    omega
   change go T 32 (Nat.sub (ky ((c+1)::ds)) 1) (32^b) m (b+1) 0 = _
   have hlen : m = (ex (b+1) (c::ds)).length := by
    rw [ex, List.length_append, List.length_replicate]; omega
   have hds : (c::ds).length < 32 := by rw [List.length_cons]; omega
   rw [h1', ← show bJ [] = 0 from rfl, x3 hT 32 (c::ds) [] b (b+1) m hds hb hlen
    (by omega) (by simp), ex, ex, List.replicate_succ, List.cons_append, mL]
   simp [pending]
lemma oz (k : ℕ) (hk : k ≤ 15) : R k = ai (k+k+1) := by
 rw [← oG, ← V_ok (k+k+1) (by omega) _ (by simp)
  fun x hx => by rw [List.eq_of_mem_replicate hx]; omega, kx]
 rfl
end ab.Cnt
namespace ab.ep
open ab.Score ab.Cnt
lemma dn : ai 3 = 2 :=
 (oz 1 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma dt : ai 5 = 24 :=
 (oz 2 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma dq : ai 7 = 2640 :=
 (oz 3 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma dv : ai 9 = 3230080 :=
 (oz 4 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma cX : ai 11 = 48251508480 :=
 (oz 5 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma cZ : ai 13 = 9307700611292160 :=
 (oz 6 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma e4 : ai 15 = 24061983498249428379648 :=
 (oz 7 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma oq : ai 17 = 855847205541481495117975879680 :=
 (oz 8 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
lemma n9 : ai 19 = 427102683126284520201657800159366676480 :=
 (oz 9 (by decide)).symm.trans (Nat.eq_of_beq_eq_true (by decide +kernel))
end ab.ep
namespace ab.f7
lemma dn : ai 3 = 2 := ep.dn
lemma dt : ai 5 = 24 := ep.dt
lemma dq : ai 7 = 2640 := ep.dq
lemma dv : ai 9 = 3230080 := ep.dv
lemma cX : ai 11 = 48251508480 := ep.cX
lemma cZ : ai 13 = 9307700611292160 := ep.cZ
lemma e4 : ai 15 = 24061983498249428379648 := ep.e4
end ab.f7
namespace ab.Score
lemma dn : ai 3 = 2 := f7.dn
lemma dt : ai 5 = 24 := f7.dt
lemma dq : ai 7 = 2640 := f7.dq
lemma dv : ai 9 = 3230080 := f7.dv
lemma cX : ai 11 = 48251508480 := f7.cX
lemma cZ : ai 13 = 9307700611292160 := f7.cZ
end ab.Score
namespace ab.al
noncomputable section
open _root_.ab.Bound
def bn : ℕ → ℕ
 | 2 => 2
 | 4 => 24
 | 6 => 2640
 | 8 => 3230080
 | 10 => 48251508480
 | 12 => 9307700611292160
 | _ => 0
def sN : ℕ → ℕ
 | 4 => 285
 | 6 => 481
 | 8 => 623
 | 10 => 735
 | 12 => 827
 | 14 => 1038
 | 16 => 1105
 | 18 => 1165
 | _ => 0
def xI (d : ℕ) : Box :=
 ⟨(2*(sN d:ℚ)-1)/2000,(2*(sN d:ℚ)+1)/2000⟩
abbrev iT (d : ℕ) : Prop :=
 (A d (bn d)).box.narrow (xI d).lo (xI d).hi
lemma row4 : iT 4 := by decide +kernel
lemma row6 : iT 6 := by decide +kernel
lemma row8 : iT 8 := by decide +kernel
lemma xZ : iT 10 := by decide +kernel
lemma xY : iT 12 := by decide +kernel
lemma x1 : iT 14 := by decide +kernel
lemma x0 : iT 16 := by decide +kernel
lemma yc : iT 18 := by decide +kernel
lemma xE {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : iT d := by
 obtain ⟨_,_,k,hk⟩ := h
 have : d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
 rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact row4
 ·exact row6
 ·exact row8
 ·exact xZ
 ·exact xY
 ·exact x1
 ·exact x0
 ·exact yc
def mV (d : ℕ) : Bound :=
 ⟨(A d (bn d)).val,
   if 4 ≤ d ∧ d ≤ 18 ∧ Even d then xI d else (A d (bn d)).box,
   by
    split
    next h => exact (A d (bn d)).sound.ya (xE h)
    next => exact (A d (bn d)).sound⟩
def aa (d : ℕ) := Bound.times (1/(d:ℚ)) (mV d)
def BB (d : ℕ) := Bound.minus (Bound.times (-1) (L d (bn d))) (aa d)
def bb (d : ℕ) := Bound.times (1/(d:ℚ)) (BB d)
def PP (d : ℕ) := P d (bn d)
def rr (d : ℕ) := Bound.times (1/((d:ℚ)-1)) (Bound.plus (Bound.minus (G d) (PP d)) (bb d))
lemma w1 {d : ℕ} (hd : 0 < d) : (aa d).val = (a d (bn d)).val := by
 change (↑((1:ℚ)/d):ℝ) * ((↑(d:ℚ):ℝ) * (a d (bn d)).val) = _
 push_cast
 field_simp
lemma wX {d : ℕ} (hd : 0 < d) : (BB d).val = (B d (bn d)).val := by
 change (↑(-1:ℚ):ℝ) * (L d (bn d)).val - (aa d).val = _
 rw [w1 hd]
 change _ - ((↑(-1:ℚ):ℝ) * (L d (bn d)).val -
  (↑(d:ℚ):ℝ) * (b d (bn d)).val) = (↑(d:ℚ):ℝ) * (b d (bn d)).val
 ring
lemma w5 {d : ℕ} (hd : 0 < d) : (bb d).val = (b d (bn d)).val := by
 change (↑((1:ℚ)/d):ℝ)*(BB d).val = _
 rw [wX hd]
 change _ * ((↑(d:ℚ):ℝ) * (b d (bn d)).val) = _
 push_cast
 field_simp
lemma xS {d : ℕ} (hd : 0 < d) : (rr d).val = (r d).val := by
 change (↑((1:ℚ)/((d:ℚ)-1)):ℝ) * ((G d).val - (PP d).val + (bb d).val) = _
 rw [w5 hd]
 simp only [r, b, PP, Bound.times, Bound.minus]
 ring
end
end ab.al
namespace ab.al
noncomputable section
open _root_.ab.Bound
def delta (d : ℕ) : Bound := Bound.minus (bb (d-2)) (bb d)
abbrev separated (x y : Bound) := x.box.hi < y.box.lo
def mS (x y : Bound) := x.val < y.val
abbrev q8 (R : Bound → Bound → Prop) (d : ℕ) :=
 R (aY 0) (bb d) ∧
 R (Bound.plus (bb d) (rr d)) (Bound.plus (bb (d-2)) (rr (d-2))) ∧
 R (Bound.minus (Bound.times (-2) C) (ek (h d))) (Bound.times ((d:ℚ)-1) (bb (d-2))) ∧
 R (Bound.times (3/2) (mV d)) (Bound.times ((d:ℚ)^2) (delta d)) ∧
 R (aY (7/12)) (Bound.times (d:ℚ) (Bound.minus (Bound.minus (Bound.plus (bb (d-2)) (Bound.times (1/2) (delta d))) (rr d)) (Bound.times (1/2) (aa d)))) ∧
 R (aY (4/9)) (Bound.times (d:ℚ) (Bound.minus (Bound.plus (bb (d-2)) (delta d)) (aa d))) ∧
 R (Bound.minus (X d) (aY (153/100))) (Bound.times ((d:ℚ)^2 / 2) (Bound.minus (PP (d-2)) (PP d))) ∧
 R (rr d) (aa d) ∧
 R (aY (1/(9*((d:ℚ)-1)))) (aa d) ∧
 R (Bound.minus (Bound.plus (Bound.times (2:ℚ) (aa d)) (bb d)) (rr d)) (aY (23/80)) ∧
 R (Bound.times (2:ℚ) (Bound.minus (Bound.plus (aa d) (bb d)) (rr d))) (aY (23/80 + 4/(9*((d:ℚ)-1)))) ∧
 R (aY (7/12)) (Bound.plus (Bound.minus (BB d) (mV d)) (Bound.times (d:ℚ) (rr d))) ∧
 R (Bound.times (2:ℚ) (PP d)) (BB d)
abbrev cross (d : ℕ) : Prop :=
 let t : ℚ := 7/(12*(d:ℚ))
 0 < I d ∧ ((1-z d)*(I d)^2 < (1+t+t^2/2)^2)
abbrev fq (d : ℕ) := q8 separated d ∧ cross d
lemma yg : fq 4 := by decide +kernel
lemma xR : fq 6 := by decide +kernel
lemma x2 : fq 8 := by decide +kernel
lemma xw : fq 10 := by decide +kernel
lemma xj : fq 12 := by decide +kernel
lemma xd : fq 14 := by decide +kernel
lemma xG : fq 16 := by decide +kernel
lemma xK : fq 18 := by decide +kernel
lemma u8 {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : fq d := by
 obtain ⟨_,_,k,hk⟩ := h
 have : d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
 rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact yg
 ·exact xR
 ·exact x2
 ·exact xw
 ·exact xj
 ·exact xd
 ·exact xG
 ·exact xK
lemma checked {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : q8 mS d := by
 obtain ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩ := (u8 h).1
 exact ⟨lt a,lt b,lt c,lt e,lt f,lt g,lt i,lt j,lt k,lt l,lt m,lt n,lt p⟩
end
end ab.al
namespace ab.al
open Score Real _root_.ab.Bound
noncomputable section
lemma mZ {d : ℕ} (h : 2 ≤ d ∧ d ≤ 12 ∧ Even d) :
  bn d = ai (d+1) := by
 obtain ⟨_,_,k,hk⟩ := h
 have : d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 := by omega
 rcases this with rfl|rfl|rfl|rfl|rfl|rfl
 ·exact dn.symm
 ·exact dt.symm
 ·exact dq.symm
 ·exact dv.symm
 ·exact cX.symm
 ·exact cZ.symm
def bI (d : ℕ) : ℝ :=
 log ((ai (d+1) : ℝ)/2^(d/2*(d+1))) / (d+1:ℝ)
def n3 (d : ℕ) : ℝ :=
 let m := (d:ℝ)+1
 if d ≤ 12 then bI d else
  (log m + log (π/2)/2 - 1/2)/m + 1/(8*m^2) - log (π/2)/2 - log m/2
def ar (d : ℕ) : ℝ := n3 d - log (h d : ℝ)
def aT (d : ℕ) : ℝ := - log (prod d : ℝ) / 2
def beta (d : ℕ) : ℝ := ar d - aT d / d
def alpha (d : ℕ) : ℝ := - n3 d - d * beta d
def aU (d : ℕ) : ℝ := (log (2*((d:ℝ)-1)/d)/2 - aT d / d) / ((d:ℝ)-1)
def va (d : ℕ) : ℝ := beta (d-2) - beta d
lemma qL {d : ℕ} (h : 2 ≤ d ∧ Even d) : (L d (bn d)).val = n3 d := by
 unfold L n3
 dsimp only
 split
 next hd =>
  rw [mZ ⟨h.1,hd,h.2⟩]
  simp only [times,ek,bI,wV]
  push_cast
  ring
 next =>
  simp only [times,plus,minus,aY,ek,C]
  push_cast
  ring
lemma T_eq (d : ℕ) : (T d).val = aT d := by
 simp only [T,times,ek,aT]
 push_cast
 ring
lemma xC {d : ℕ} (h : 2 ≤ d ∧ Even d) : (PP d).val = ar d := by
 simp only [PP,P,minus,ek,ar,qL h]
lemma nK {d : ℕ} (h : 2 ≤ d ∧ Even d) : (b d (bn d)).val = beta d := by
 change (PP d).val - (↑((1:ℚ)/d) : ℝ)*(T d).val = _
 rw [xC h,T_eq,beta]
 push_cast
 ring
lemma jo {d : ℕ} (h : 2 ≤ d ∧ Even d) : (bb d).val = beta d :=
 (w5 (by omega)).trans (nK h)
lemma o5 {d : ℕ} (h : 2 ≤ d ∧ Even d) : (a d (bn d)).val = alpha d := by
 simp only [a,minus,times,qL h,nK h,alpha]
 push_cast
 ring
lemma hK {d : ℕ} (h : 2 ≤ d ∧ Even d) : (aa d).val = alpha d :=
 (w1 (by omega)).trans (o5 h)
lemma vO {d : ℕ} (h : 2 ≤ d ∧ Even d) : (mV d).val = d*alpha d := by
 change (↑(d:ℚ):ℝ) * (a d (bn d)).val = _
 rw [o5 h]
 push_cast
 rfl
lemma ur {d : ℕ} (h : 2 ≤ d ∧ Even d) : (BB d).val = d*beta d := by
 rw [wX (by omega : 0 < d)]
 change (↑(d:ℚ):ℝ) * (b d (bn d)).val = _
 rw [nK h]
 push_cast
 rfl
lemma uH {d : ℕ} (h : 2 ≤ d) : (rr d).val = aU d := by
 rw [xS (by omega : 0 < d)]
 simp only [r,times,minus,G,ek,aU,T_eq]
 push_cast
 ring
end
end ab.al
namespace ab.Binomial
open Finset Real al
lemma sn (n : ℕ) (f : ℕ → ℚ) :
  (((List.range n).map f).sum : ℚ) = ∑ j ∈ range n, f j := by
 induction n with
 | zero => simp
 | succ n ih => simp [List.range_succ,sum_range_succ,ih]
end ab.Binomial
namespace ab.al
open Real
open _root_.ab.Bound
structure qF (d : ℕ) : Prop where
 pos : 0 < beta d
 fall : beta d + aU d < beta (d-2) + aU (d-2)
 jx : -2 * (log (π/2)/2) - log (al.h d:ℝ) < ((d:ℝ)-1)*beta (d-2)
 diff : 3/2 * (d*alpha d) < (d:ℝ)^2 * va d
 second : 7/12 < (d:ℝ)*(beta (d-2) + 1/2*va d - aU d - 1/2*alpha d)
 third : 4/9 < (d:ℝ)*(beta (d-2) + va d - alpha d)
 vY : log (d:ℝ) - 153/100 < (d:ℝ)^2/2 * (ar (d-2) - ar d)
 order : aU d < alpha d
 scale : 1/(9*((d:ℝ)-1)) < alpha d
 pair : 2*alpha d + beta d - aU d < 23/80
 mix : 2*(alpha d + beta d - aU d) < 23/80 + 4/(9*((d:ℝ)-1))
 endpt : 7/12 < (d:ℝ)*beta d - d*alpha d + d*aU d
 w3 : 2*ar d < d*beta d
lemma eH {d : ℕ} (hd : 4 ≤ d) (he : Even d) : 2 ≤ d-2 ∧ Even (d-2) := by
 obtain ⟨k,hk⟩ := he
 exact ⟨by omega, k-1,by omega⟩
lemma nM {d : ℕ} (hd : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : qF d := by
 have ha : 2 ≤ d ∧ Even d := ⟨by omega,hd.2.2⟩
 have hp := eH hd.1 hd.2.2
 have hh := checked hd
 simp only [q8,mS,delta,minus,plus,times,aY,ek,C,X,
  hK ha,jo ha,jo hp,uH ha.1,uH hp.1,
  vO ha,ur ha,xC ha,xC hp] at hh
 push_cast at hh
 obtain ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩ := hh
 exact ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩
lemma qF.nonneg {d : ℕ} (h : qF d) (hd : 4 ≤ d) :
  0 < alpha d ∧ 0 < va d := by
 have hl : (4:ℝ) ≤ d := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have h1 := lt_trans (by positivity) h.scale
 exact ⟨h1,pos_of_mul_pos_right (lt_trans (by positivity) h.diff) (sq_nonneg _)⟩
end ab.al
namespace ab.al
noncomputable section
open Real
open _root_.ab.Bound
def vq (n : ℕ) : ℚ :=
 ((List.range n).map fun i : ℕ => 1/((i:ℚ)+1)).sum
abbrev i6 (d : ℕ) : Prop :=
 separated (aY (1/4)) (Bound.minus (qg d) (mV d)) ∧
 separated (Bound.minus (qg d) (mV d)) (aY (1/3)) ∧
 separated (vG d) (BB d) ∧ separated (BB d) (vV d) ∧
 separated (aa d) (aY (7/100)) ∧ separated (Bound.times (6:ℚ) (bb d)) (aY (57/100))
lemma xp : i6 16 := by decide +kernel
lemma xo : i6 18 := by decide +kernel
structure aq (d : ℕ) : Prop where
 AV : 1/4 < log d/2 - d*alpha d
 VA : log d/2 - d*alpha d < 1/3
 lower : log d/2+log (π/2)/2-(3*log d-2)/(2*d) < d*beta d
 upper : d*beta d < log d/2 + log (π/2)/2
lemma boundary {d : ℕ} (hd : d = 16 ∨ d = 18) :
  aq d ∧ alpha d < 7/100 ∧ 6*beta d < 57/100 := by
 have ha : 2 ≤ d ∧ Even d := by rcases hd with rfl|rfl <;> decide
 have h : i6 d := by rcases hd with rfl|rfl; exact xp; exact xo
 obtain ⟨a,b,c,e,f,g⟩ := h
 have ru := And.intro (Bound.lt a) (And.intro (Bound.lt b) (And.intro (Bound.lt c)
  (And.intro (Bound.lt e) (And.intro (Bound.lt f) (Bound.lt g)))))
 simp only [vG,vV,qg,X,ek,C,times,minus,plus,aY,hK ha,jo ha,
  vO ha,ur ha] at ru
 push_cast at ru
 obtain ⟨a1,a2,b1,b2,f1,g1⟩ := ru
 refine ⟨⟨by linarith only [a1],by linarith only [a2],?_,by linarith only [b2]⟩,f1,g1⟩
 rw [div_eq_mul_one_div (3*log (d:ℝ)-2)]
 linarith only [b1]
end
end ab.al
namespace ab.iX
open Real al
lemma jd {x : ℝ} (h : 1 ≤ x) : log x ≤ (x-1/x)/2 := by
 have h0 := aB.ao (f:=fun y => (y-y⁻¹)/2-log y) h (by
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
end ab.iX
namespace ab.Harmonic
open Real Finset al
def H (D : ℕ) : ℝ := ∑ i ∈ range D, 1/((i:ℝ)+1)
def Q (D : ℕ) : ℝ := ∑ i ∈ range D, 1/((i:ℝ)+1)^2
def fK (D : ℕ) : ℝ := H D - log ((D:ℝ)+1) + 1/(2*(D+1:ℝ))
def m6 (D : ℕ) : ℝ := fK D + 1/(8*((D:ℝ)+1)^2)
lemma x4 (D : ℕ) : H D = (vq D:ℝ) := by
 rw [vq,Binomial.sn,H]
 push_cast
 rfl
lemma uY (D : ℕ) : H (D+1) = H D + 1/((D:ℝ)+1) := by
 rw [H,H,sum_range_succ]
lemma xW (D : ℕ) : Q (D+1) = Q D + 1/((D:ℝ)+1)^2 := by
 rw [Q,Q,sum_range_succ]
lemma gJ {u : ℝ} (hu : 0 < u) :
  0 ≤ 1/u - log ((u+1)/u) + 1/(2*(u+1)) - 1/(2*u) ∧
  1/u - log ((u+1)/u) + 1/(2*(u+1)) - 1/(2*u) ≤ 1/(8*u^2) - 1/(8*(u+1)^2) := by
 have hr : 1 ≤ (u+1)/u := by rw [le_div_iff₀ hu]; linarith
 have ha := iX.jd hr
 have hb := aB.lower hr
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
lemma vD : Monotone fK := by
 apply monotone_nat_of_le_succ
 intro D
 have h := (gJ (by positivity : 0 < (D:ℝ)+1)).1
 rw [log_div (by positivity) (by positivity)] at h
 rw [fK,fK,uY,Nat.cast_add,Nat.cast_one]
 linarith only [h]
lemma wy : Antitone m6 := by
 apply antitone_nat_of_succ_le
 intro D
 have h := (gJ (by positivity : 0 < (D:ℝ)+1)).2
 rw [log_div (by positivity) (by positivity)] at h
 rw [m6,m6,fK,fK,uY,Nat.cast_add,Nat.cast_one]
 linarith only [h]
lemma sS : 576/1000 < fK 17 ∧ m6 17 < 578/1000 := by
 have hu : (vq 17:ℝ) = 42142223/12252240 := by
  rw [show vq 17 = 42142223/12252240 by decide +kernel]
  push_cast
  rfl
 have h1 : (289037:ℝ)/100000 < log 18 := by
  have h : (↑((289037:ℚ)/100000):ℝ) < log (↑(18:ℚ):ℝ) :=
   Bound.fA (by decide +kernel)
  push_cast at h
  exact h
 have h2 : log 18 < (289038:ℝ)/100000 := by
  have h : log (↑(18:ℚ):ℝ) < (↑((289038:ℚ)/100000):ℝ) :=
   Bound.hZ (by decide +kernel)
  push_cast at h
  exact h
 unfold m6 fK
 rw [x4,hu]
 norm_num
 constructor <;> linarith
lemma ca {D : ℕ} (hD : 17 ≤ D) :
  576/1000 < fK D ∧ fK D < 578/1000 ∧ 34/10 < H D := by
 have hup : fK D ≤ m6 D := le_add_of_nonneg_right (by positivity)
 have hh : Monotone H := monotone_nat_of_le_succ (fun i => by
  rw [uY]; exact le_add_of_nonneg_right (by positivity))
 refine ⟨sS.1.trans_le (vD hD),
  (hup.trans (wy hD)).trans_lt sS.2,lt_of_lt_of_le ?_ (hh hD)⟩
 rw [x4]
 have hs := (Rat.cast_lt (K:=ℝ)).mpr (by decide +kernel : (34:ℚ)/10 < vq 17)
 push_cast at hs
 exact hs
lemma u0 {D : ℕ} (hd : 7 ≤ D) : 3/2 < Q D ∧ Q D < 17/10 := by
 have hh : 3/2 < Q D ∧ Q D + 1/(D:ℝ) < 17/10 := by
  induction D,hd using Nat.le_induction with
  | base => norm_num [Q,sum_range_succ]
  | succ m hm ih =>
   have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
   have he : 1/((m:ℝ)+1)^2 + 1/((m:ℝ)+1) ≤ 1/(m:ℝ) := by
    field_simp
    nlinarith
   rw [xW,Nat.cast_succ]
   exact ⟨ih.1.trans_le (le_add_of_nonneg_right (by positivity)),by linarith only [he,ih.2]⟩
 exact ⟨hh.1,lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hh.2⟩
end ab.Harmonic
namespace ab.aq
open Harmonic Finset
def X (y i : ℝ) := (2-1/i)*y - (i-1)*y^2
def Xs (D j : ℕ) := X (1/(D:ℝ)) ((j:ℝ)+1)
def SX (D : ℕ) := ∑ j ∈ range D, Xs D j
def SQ (D : ℕ) := ∑ j ∈ range D, Xs D j ^ 2
lemma ia (D : ℕ) :
  (∑ j ∈ range D, (j:ℝ)) = D*((D:ℝ)-1)/2 := by
 induction D with
 | zero => simp
 | succ d ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
lemma wk (D : ℕ) :
  (∑ j ∈ range D, (j:ℝ)^2) = D*((D:ℝ)-1)*(2*D-1)/6 := by
 induction D with
 | zero => simp
 | succ d ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
lemma w4 {D : ℕ} (hd : 0 < (D:ℝ)) :
  SX D = 3/2+(1/2-H D)*(1/(D:ℝ)) := by
 let y := 1/(D:ℝ)
 have he (j : ℕ) : Xs D j = 2*y-y*(1/((j:ℝ)+1))-y^2*j := by
  unfold Xs X
  rw [add_sub_cancel_right]
  unfold y
  ring
 unfold SX
 simp only [he,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,ia]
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
lemma yf {D : ℕ} (hd : 0 < (D:ℝ)) :
  SQ D = 7/3*(1/(D:ℝ))+(7/2-4*H D+Q D)*(1/(D:ℝ))^2+
   (1/6-2*H D)*(1/(D:ℝ))^3 := by
 unfold SQ Xs
 simp only [square _ _ (Nat.cast_nonneg _),sum_add_distrib,sum_sub_distrib,← mul_sum,
  sum_const,card_range,nsmul_eq_mul,ia,wk]
 rw [← H,← Q]
 field_simp
 ring
lemma rz {D i : ℝ} (hi : 1 ≤ i) (hd : i ≤ D) :
  0 ≤ X (1/D) i ∧ X (1/D) i ≤ (1/D)*(2-i*(1/D)) := by
 have hi0 : 0 < i := by linarith
 have hd0 : 0 < D := by linarith
 unfold X
 constructor
 ·field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0 ≤ 2*i-1)]
 ·field_simp
  linarith
lemma f6 {D j : ℕ} (hj : j ∈ range D) :
  0 ≤ Xs D j ∧ Xs D j ≤ (1/(D:ℝ))*(2-((j:ℝ)+1)*(1/D)) :=
 rz (by simp) (by exact_mod_cast mem_range.mp hj)
end ab.aq
namespace ab.Open
open Finset Real
def Z (D j : ℝ) := (j-1)/(D*(D+2-j))
def arg (D j : ℝ) := j*Z D j/D
def row (D j : ℝ) := G (arg D j)
def b8 (D n z : ℝ) := G (n*z/D) / n
def tot (D : ℝ) (n : ℕ) := ∑ i ∈ range n, row D (i+1)
def ng (D : ℝ) (n : ℕ) := tot D n / (n+1:ℝ)
def step (D : ℝ) (n : ℕ) := ng D n - ng D (n-1)
def avg (D : ℝ) (n : ℕ) := tot D n / ((n:ℝ)*(n+1))
def a9 (D : ℝ) (n : ℕ) (z : ℝ) := b8 D n z - avg D n
@[simp] lemma yh (D : ℝ) : Z D 1 = 0 := by simp [Z]
@[simp] lemma arg_one (D : ℝ) : arg D 1 = 0 := by simp [arg]
@[simp] lemma sL (D : ℝ) : row D 1 = 0 := by simp [row]
@[simp] lemma yk (D : ℝ) : tot D 0 = 0 := by simp [tot]
@[simp] lemma tot_one (D : ℝ) : tot D 1 = 0 := by simp [tot]
lemma ku (D : ℝ) (n : ℕ) : tot D (n+1) = tot D n + row D (n+1) := by
 rw [tot,tot,sum_range_succ]
lemma we (D : ℝ) (n : ℕ) : avg D n = ng D n / n := by
 unfold avg ng
 simp only [div_eq_mul_inv, mul_inv_rev]
 ring
lemma diag (D : ℝ) {n : ℕ} (hn : 1 ≤ n) :
  a9 D n (Z D n) = step D n := by
 obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
 unfold a9 step b8 avg ng
 rw [ku,Nat.succ_sub_one,row,arg]
 push_cast
 field_simp
 ring
lemma qa {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ Z D j := by
 have hd0 : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 exact div_nonneg (sub_nonneg.mpr hj) (by positivity)
lemma ny {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
  Z D j ≤ 1/(D+2-j) := by
 have hd0 : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 unfold Z
 field_simp
 linarith
lemma gz {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
  Z D j ≤ 1/2 := by
 refine (ny hj hd).trans ?_
 exact one_div_le_one_div_of_le (by norm_num) (by linarith)
lemma q4 {D B j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) (hb : D ≤ B) :
  Z B j ≤ Z D j := by
 have hd0 : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 unfold Z
 apply div_le_div_of_nonneg_left (sub_nonneg.mpr hj) (by positivity)
 exact mul_le_mul hb (by linarith) hq.le (by linarith)
lemma cJ (D j : ℝ) : arg D j = j*(j-1)/(D^2*(D+2-j)) := by
 unfold arg Z
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
lemma oa {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ arg D j := by
 exact div_nonneg (mul_nonneg (by linarith) (qa hj hd)) (by linarith)
lemma eN {D j z : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) (hz : 0 ≤ z) :
  j*z/D ≤ z := by
 rw [div_le_iff₀ (by linarith : 0 < D),mul_comm]
 exact mul_le_mul_of_nonneg_left hd hz
lemma dU {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : arg D j < 1 :=
 ((eN hj hd (qa hj hd)).trans (gz hj hd)).trans_lt (by norm_num)
lemma oM {D i j : ℝ} (hi : 1 ≤ i) (h : i ≤ j) (hd : j ≤ D) :
  arg D i ≤ arg D j := by
 have hh : 0 < D := by linarith
 have h0 : 0 ≤ i-1 := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [cJ,cJ]
 have hj0 : 0 ≤ j-1 := by linarith
 have hj1 : 0 ≤ j := by linarith
 gcongr
lemma sA {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) : 0 ≤ row D j :=
 nn (oa hj hd) (dU hj hd)
lemma lg {D : ℝ} {n : ℕ} (hd : (n:ℝ) ≤ D) : 0 ≤ tot D n := by
 apply sum_nonneg
 intro i hi
 have h : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
 exact sA (by simp) (h.trans hd)
lemma sv {D : ℝ} {n : ℕ} (hd : (n:ℝ) ≤ D) : 0 ≤ ng D n :=
 div_nonneg (lg hd) (by positivity)
end ab.Open
namespace ab.Open
lemma pB (a b c : ℝ) : a/(b*c) = a/b/c := by
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
lemma wP {j x u r b : ℝ} (hj : 0 ≤ j) (h0 : 0 ≤ u) (hx : x < 1)
  (hu : u ≤ x) (hb : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
  (h : r*x-r*b ≤ j*((1-r)*(x-u))) :
  G x - G (r*b) ≤ (j+1)*F r x - j*F r u := by
 have h1 := c8 hr hr' hx
 have h2 := c8 hr hr' hb
 have h3 := c8 hr hr' (hu.trans_lt hx)
 have hu' : 0 < 1-u := by linarith
 have h4 := sT hx (hu.trans_lt hx) h1 h3
 have h5 := tangent h1 h2
 have h6 : (r*x-r*b)/(1-r*x) ≤ j * (2*(F r x-F r u)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hj)
  rw [← mul_div_assoc, pB]
  exact div_le_div_of_nonneg_right (h.trans (le_div_iff₀ hu' |>.mpr
   (mul_le_of_le_one_right (mul_nonneg hj (mul_nonneg (sub_nonneg.mpr hr')
     (sub_nonneg.mpr hu))) (by linarith)))) (by linarith)
 unfold F at *
 linarith only [h5,h6]
lemma wA {j x v r b : ℝ} (hj : 0 ≤ j) (hx : x < 1)
  (hv : v < 1) (hb : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
  (h : j*((1-r)*(b-v)) ≤ (x-b)*(1-r*v)) :
  (j+1)*F r b - j*F r v ≤ G x - G (r*b) := by
 have h1 := c8 hr hr' hv
 have h2 := c8 hr hr' hb
 have h3 := sW hb hv h2 h1
 have h4 := support hx hb
 have h5 : j * (2*(F r b-F r v)) ≤ (x-b)/(1-b) := by
  refine (mul_le_mul_of_nonneg_left h3 hj).trans ?_
  rw [← mul_div_assoc,mul_comm (1-b),pB]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < 1-r*v)).mpr h)
   (by linarith)
 unfold F at *
 linarith only [h4,h5]
def ratio (D : ℝ) := D/(D+1)
def b5 (D j : ℝ) := j * Z (D+1) j / D
lemma ly {D : ℝ} (hd : 0 < D) : 0 ≤ ratio D := by
 unfold ratio
 positivity
lemma lF {D : ℝ} (hd : 0 < D) : ratio D ≤ 1 := by
 rw [ratio,div_le_iff₀ (by positivity)]
 linarith
lemma ratio_mul {D : ℝ} (hd : 0 < D) (j z : ℝ) :
  ratio D * (j*z/D) = j*z/(D+1) := by
 unfold ratio
 field_simp
lemma lM {D : ℝ} (hd : 0 < D) (j : ℝ) :
  ratio D * b5 D j = arg (D+1) j := ratio_mul hd j _
lemma kv {D j : ℝ} (hj : 1 ≤ j) (hd : j ≤ D) :
  b5 D j ≤ arg D j := by
 exact div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left (q4 hj hd (by linarith : D ≤ D+1)) (by linarith))
  (by linarith)
end ab.Open
namespace ab.Open
lemma tn {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
  ratio D * arg D j - ratio D * b5 D j ≤
   j*((1-ratio D)*(arg D j-arg D (j-1))) := by
 have hD : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 rw [lM hD, cJ, cJ, cJ,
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
lemma s9 {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
  j*((1-ratio D)*(b5 D j-b5 D (j-1))) ≤
   (arg D j-b5 D j)*(1-ratio D * b5 D (j-1)) := by
 have hD : 0 < D := by linarith
 have hq : 0 < D+2-j := by linarith
 have hl := (kv (by linarith : 1 ≤ j) hd)
 have hu : ratio D * b5 D (j-1) ≤ 1/(D+2-j+2) := by
  rw [lM hD]
  have hp : j-1 ≤ D+1 := by linarith
  have h2 : 1 ≤ j-1 := by linarith
  apply (eN h2 hp (qa h2 hp)).trans
  simpa only [show D+1+2-(j-1) = D+2-j+2 by ring] using ny h2 hp
 refine le_trans (b:=(arg D j-b5 D j)*((D+2-j+1)/(D+2-j+2))) ?_ ?_
 ·rw [cJ]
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
lemma nV {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
  (j+1)*F (ratio D) (b5 D j) - j*F (ratio D) (b5 D (j-1)) ≤
    row D j - row (D+1) j ∧
  row D j - row (D+1) j ≤
   (j+1)*F (ratio D) (arg D j) - j*F (ratio D) (arg D (j-1)) := by
 have h0 : 0 < D := by linarith
 have h1 : 1 ≤ j := by linarith
 have h2 : 1 ≤ j-1 := by linarith
 have h3 : j-1 ≤ j := by linarith
 have h4 : j-1 ≤ D := by linarith
 have hx := dU h1 hd
 have hu := dU h2 h4
 have hb := (kv h1 hd).trans_lt hx
 have hv := (kv h2 h4).trans_lt hu
 have hr := ly h0
 have hs := lF h0
 rw [row,row,← lM h0]
 exact ⟨wA (by linarith) hx hv hb hr hs (s9 hj hd),
  wP (by linarith) (oa h2 h4) hx (oM h2 h3 hd) hb hr hs (tn hj hd)⟩
lemma u2 {D : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D) :
  ((n:ℝ)+1)*F (ratio D) (b5 D n) ≤ tot D n - tot (D+1) n ∧
  tot D n - tot (D+1) n ≤ ((n:ℝ)+1)*F (ratio D) (arg D n) := by
 induction n,hn using Nat.le_induction with
 | base => simp [b5,F]
 | succ n h ih =>
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast h
  push_cast at hd ⊢
  obtain ⟨hl,hu⟩ := ih (by linarith)
  obtain ⟨h2,h3⟩ := nV (by linarith : 2 ≤ (n:ℝ)+1) hd
  rw [add_sub_cancel_right] at h2 h3
  rw [ku,ku]
  constructor <;> linarith only [hl,hu,h2,h3]
lemma mM {D n z : ℝ} (hd : 0 < D) :
  b8 D n z - b8 (D+1) n z = F (ratio D) (n*z/D)/n := by
 rw [b8,b8,F,ratio_mul hd,sub_div]
lemma tN {D z : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D)
  (hz : z ≤ Z (D+1) n) :
  a9 D n z ≤ a9 (D+1) n z := by
 have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hn0 : 0 < (n:ℝ) := by linarith
 have hp : 0 < D := by linarith
 have ht := (u2 hn hd).1
 have hf : F (ratio D) ((n:ℝ)*z/D) ≤ F (ratio D) (b5 D n) :=
  w0 (ly hp) (lF hp)
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hn0.le) hp.le)
   ((kv hn' hd).trans_lt (dU hn' hd))
 unfold a9 avg
 suffices hh : b8 D n z - b8 (D+1) n z ≤
   (tot D n - tot (D+1) n)/((n:ℝ)*(n+1)) by
  rw [sub_div] at hh
  linarith only [hh]
 rw [mM hp]
 field_simp
 linarith only [ht,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)+1)]
lemma sx {D z : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D)
  (hz : Z D n ≤ z) (hu : z < 1) :
  a9 (D+1) n z ≤ a9 D n z := by
 have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hn0 : 0 < (n:ℝ) := by linarith
 have hp : 0 < D := by linarith
 have ht := (u2 hn hd).2
 have hf : F (ratio D) (arg D n) ≤ F (ratio D) ((n:ℝ)*z/D) :=
  w0 (ly hp) (lF hp)
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hn0.le) hp.le)
   ((eN hn' hd ((qa hn' hd).trans hz)).trans_lt hu)
 unfold a9 avg
 suffices hh : (tot D n - tot (D+1) n)/((n:ℝ)*(n+1)) ≤
   b8 D n z - b8 (D+1) n z by
  rw [sub_div] at hh
  linarith only [hh]
 rw [mM hp]
 field_simp
 linarith only [ht,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)+1)]
end ab.Open
namespace ab.Open
lemma cQ {n D B : ℕ} (hn : 1 ≤ n) (hd : n ≤ D) (hb : n ≤ B) :
  a9 D n (Z B n) ≤ step B n := by
 rw [← diag B hn]
 have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hb' : (n:ℝ) ≤ B := by exact_mod_cast hb
 rcases le_total D B with le|le
 ·suffices h : ∀ j : ℕ, D ≤ j → j ≤ B → a9 D n (Z B n) ≤ a9 j n (Z B n) from
   h B le le_rfl
  intro j h hj
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
   refine (ih (by omega)).trans ?_
   rw [Nat.cast_succ]
   apply tN hn (by exact_mod_cast hd.trans h)
   apply q4 hn' _ (by exact_mod_cast hj)
   exact_mod_cast (by omega : n ≤ j+1)
 ·have hu : Z B n < 1 := (gz hn' hb').trans_lt (by norm_num)
  induction D,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
   rw [Nat.cast_succ]
   refine le_trans ?_ (ih (by omega))
   apply sx hn (by exact_mod_cast hb.trans h) _ hu
   exact q4 hn' hb' (by exact_mod_cast h)
end ab.Open
namespace ab.Open
open Finset Real
lemma vw (n : ℕ) :
  (∑ i ∈ range n, ((i:ℝ)+1)*i) = (n:ℝ)*(n+1)*(n-1)/3 := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
lemma sV {D q x : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ) ≤ D)
  (hq : 0 < q) (hq' : q ≤ D+2-m) (hx : 0 < x) (hu : x < 1)
  (ha : arg D m ≤ x) :
  tot D m ≤ (m:ℝ)*(m+1)*(m-1)/3 * (G x/(D^2*q*x)) := by
 have h0 : 0 < D := by linarith
 rw [← vw,sum_mul]
 apply sum_le_sum
 intro i hi
 have h1 : (i:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hi
 have h2 : (i:ℝ)+1 ≤ D := h1.trans hd
 have h3 : 1 ≤ (i:ℝ)+1 := by simp
 have hs := w7 (oa h3 h2) ((oM h3 h1 hd).trans ha) hu
 have hb : arg D (i+1) ≤ ((i:ℝ)+1)*i/(D^2*q) := by
  rw [cJ,add_sub_cancel_right]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
   (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
 apply le_of_mul_le_mul_left _ hx
 refine hs.trans ((mul_le_mul_of_nonneg_right hb (nn hx.le hu)).trans (le_of_eq ?_))
 field_simp
lemma uj {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  tot D m ≤ ((m:ℝ)-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1)) * row D (m+1) := by
 let q := D+2-((m:ℝ)+1)
 have h0 : 0 < D := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hq : 0 < q := by unfold q; linarith
 have h1 : 1 ≤ (m:ℝ)+1 := by simp
 have he : arg D (m+1) = ((m:ℝ)+1)*m/(D^2*q) := by rw [cJ,add_sub_cancel_right]
 have hx : 0 < arg D (m+1) := by rw [he]; positivity
 have hh := sV hm (by linarith : (m:ℝ) ≤ D) (by positivity : 0 < q+1)
  (by unfold q; linarith) hx (dU h1 hd) (oM hm (by linarith) hd)
 refine hh.trans_eq ?_
 change _ = ((m:ℝ)-1)*q/(3*(q+1)) * G (arg D (m+1))
 rw [he]
 field_simp
lemma tT {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  avg (D-1) m ≤ G (1/(D+2-(m+1)))*((m:ℝ)-1)/(3*(D-1)^2) := by
 let q := D+2-((m:ℝ)+1)
 have hq : 2 ≤ q := by unfold q; linarith
 have hq0 : 0 < q := by linarith
 have h0 : 0 < D-1 := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hm1 : (m:ℝ) ≤ D-1 := by linarith
 have hx : 1/q < 1 := (div_lt_one hq0).mpr (by linarith)
 have he : arg (D-1) m ≤ 1/q := by
  refine (eN hm hm1 (qa hm hm1)).trans ?_
  rw [show q = (D-1)+2-m by unfold q; ring]
  exact ny hm hm1
 have hh := sV hm hm1 hq0 (by unfold q; linarith)
  (by positivity : 0 < 1/q) hx he
 rw [avg]
 refine (div_le_div_of_nonneg_right hh (by positivity)).trans_eq ?_
 change _ = G (1/q)*((m:ℝ)-1)/(3*(D-1)^2)
 field_simp
end ab.Open
namespace ab.Open
lemma qS {D z m : ℝ} (hm : 1 ≤ m) (hd : m+1 ≤ D) (hz : 0 ≤ z)
  (hu : z ≤ Z D (m+1)) :
  (m+1)*m*(b8 D (m+1) z-b8 D m z) ≤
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
 have hx : x < 1 := dU h1 hd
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
 have he : (m+1)*m*(b8 D (m+1) z-b8 D m z) = m*G t-(m+1)*G v := by
  change (m+1)*m*(G t/(m+1)-G v/m) = _
  field_simp
 rw [he,row]
 change _ ≤ x/(2*(1-x))*G x
 rw [show x/(2*(1-x)) = x/(1-x)/2 by field_simp]
 linarith only [h2,h4,h5]
lemma kP {m q : ℝ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
  (m+2)*m/(2*((m+1)*q-m)) ≤ m - 2*(m-1)*q/(3*(q+1)) := by
 have hp : 0 < q := by linarith
 have hv : 0 < (m+1)*q-m := by nlinarith
 field_simp
 rw [← sub_nonneg]
 obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hm
 obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hq
 ring_nf
 positivity
lemma ot {D m : ℝ} (hm : 1 ≤ m) (hd : m+1 ≤ D) :
  (m+2)*(arg D (m+1)/(2*(1-arg D (m+1)))) ≤
    m-2*(m-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1)) := by
 let q := D+2-(m+1)
 let x := arg D (m+1)
 have hp : 0 < m := by linarith
 have hv : 0 < D := by linarith
 have hq : 2 ≤ q := by unfold q; linarith
 have hq' : 0 < q := by linarith
 have hx : x < 1 := dU (by linarith) hd
 have h0 : 0 < (m+1)*q-m := by nlinarith
 have hr : x*((m+1)*q) ≤ m := by
  unfold x
  rw [cJ,add_sub_cancel_right]
  change ((m+1)*m/(D^2*q))*((m+1)*q) ≤ m
  field_simp
  nlinarith
 refine le_trans ?_ (kP hm hq)
 rw [← mul_div_assoc,div_le_div_iff₀ (by linarith : 0 < 2*(1-x)) (by positivity)]
 change (m+2)*x*(2*((m+1)*q-m)) ≤ (m+2)*m*(2*(1-x))
 linarith only [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ m+2)]
lemma down {D z : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D)
  (hz : 0 ≤ z) (hu : z ≤ Z D (m+1)) :
  a9 D (m+1) z ≤ a9 D m z := by
 have hp : 0 < (m:ℝ) := by linarith
 have h1 := mul_le_mul_of_nonneg_left (qS hm hd hz hu) (by positivity : 0 ≤ (m:ℝ)+2)
 have h2 := mul_le_mul_of_nonneg_right (ot hm hd) (sA (by simp) hd)
 have h3 := uj hm hd
 rw [a9,a9,avg,avg,ku]
 push_cast
 have h4 : ((m:ℝ)+1)*m*((m:ℝ)+2)*(b8 D (m+1) z-b8 D m z) ≤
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
lemma iN {D j m : ℝ} (hj : 1 ≤ j) (h : j ≤ m) (hd : m+1 ≤ D) :
  arg (D-1) j ≤ arg D (j+1) ∧
  (D-2)*(m+2)*arg (D-1) j ≤ D*m*arg D (j+1) := by
 have h0 : 0 < D := by linarith
 have hm : 0 < m := by linarith
 have hj0 : 0 < j := by linarith
 have hp : 0 < D-1 := by linarith
 have hq : 0 < D-1+2-j := by linarith
 rw [cJ,cJ,show D+2-(j+1) = D-1+2-j by ring,add_sub_cancel_right]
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
lemma oT {D j m : ℝ} (hj : 1 ≤ j) (h : j ≤ m) (hd : m+1 ≤ D) :
  (D-2)*(m+2)*row (D-1) j ≤ D*m*row D (j+1) := by
 have h0 : 0 < D := by linarith
 have hm : 0 < m := by linarith
 have hj0 : 0 < j := by linarith
 have hq : 0 < D+2-(j+1) := by linarith
 have hx : 0 < arg D (j+1) := by rw [cJ,add_sub_cancel_right]; positivity
 have hu := dU (by linarith : 1 ≤ j+1) (by linarith : j+1 ≤ D)
 have hy := oa hj (by linarith : j ≤ D-1)
 obtain ⟨ha,hb⟩ := iN hj h hd
 have hc := mul_le_mul_of_nonneg_left (w7 hy ha hu)
  (show 0 ≤ (D-2)*(m+2) from mul_nonneg (by linarith) (by linarith))
 have he := mul_le_mul_of_nonneg_right hb (nn hx.le hu)
 rw [row,row]
 apply le_of_mul_le_mul_left _ hx
 linarith only [hc,he]
lemma tE {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  avg (D-1) m - avg D (m+1) ≤ 2/D * avg (D-1) m := by
 have hp : 0 < D := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hs : (D-2)*((m:ℝ)+2)*tot (D-1) m ≤ D*m*tot D (m+1) := by
  rw [tot,tot,sum_range_succ',Nat.cast_zero,zero_add,sL,add_zero,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  push_cast
  exact oT (by simp) (by exact_mod_cast mem_range.mp hi) hd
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
lemma vE {q : ℝ} (hq : 2 ≤ q) : 4*q*G (1/q)/3 ≤ weight q := by
 have hp : 0 < q := by linarith
 have h1 : 0 < q-1 := by linarith
 have hx : 1 ≤ q/(q-1) := by rw [le_div_iff₀ h1]; linarith
 have ht := iX.jd hx
 have he : 1-1/q = (q/(q-1))⁻¹ := by field_simp
 rw [G,he,log_inv,neg_neg]
 refine le_trans (b:=4*q*((q/(q-1)-1/(q/(q-1)))/2/2)/3) ?_ ?_
 ·gcongr
 ·rw [weight]
  field_simp
  linarith
lemma k0 {D n : ℝ} (h : 2 ≤ n) (hd : n ≤ D) :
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
lemma qi {D n t : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
  (ht : t ≤ Z D n) : weight (D+2-n)*(D-n*t) ≤ D*(1-t) := by
 let q := D+2-n
 have hq : 2 ≤ q := by unfold q; linarith
 have hh : (D+2*q-1)*t ≤ D :=
  (mul_le_mul_of_nonneg_left ht (by linarith)).trans (k0 hn hd)
 have hq0 : 0 < q-1 := by linarith
 change ((2*q-1)/(3*(q-1)))*(D-n*t) ≤ D*(1-t)
 rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 have he : D*(1-t)*(3*(q-1)) - (2*q-1)*(D-n*t) = (q-2)*(D-(D+2*q-1)*t) := by
  unfold q
  ring
 exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hh))
lemma lZ {D n t : ℝ} (hn : 1 ≤ n) (hd : n ≤ D)
  (ht : 0 ≤ t) (hu : t < 1) :
  HasDerivAt (b8 D n) (1/(2*(D-n*t))) t := by
 have h0 : 0 < D := by linarith
 have hn0 : 0 < n := by linarith
 have hx := (eN hn hd ht).trans_lt hu
 have hp : 0 < 1-n*t/D := by linarith
 have hq : 0 < D-n*t := by nlinarith
 have hf := (((wM hx).comp t (((hasDerivAt_id' t).const_mul n).div_const D)).div_const n)
 unfold b8
 convert! hf using 1
 rw [show 1-n*t/D = (D-n*t)/D by field_simp]
 field_simp
lemma slope {D n t : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
  (ht : 0 ≤ t) (hu : t < 1) :
  HasDerivAt (fun x => b8 (D-1) (n-1) x - b8 D n x)
   ((1-t)/(2*(D-n*t)*(D-1-(n-1)*t))) t := by
 have h0 : 0 < D-n*t := by nlinarith
 have h1 : 0 < D-1-(n-1)*t := by nlinarith
 have hf := (lZ (by linarith : 1 ≤ n-1) (by linarith : n-1 ≤ D-1) ht hu).sub
  (lZ (by linarith : 1 ≤ n) hd ht hu)
 convert! hf using 1
 have hfr (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
   (a-b)/(2*a*b) = 1/(2*b)-1/(2*a) := by field_simp
 rw [show 1-t = (D-n*t)-(D-1-(n-1)*t) by ring]
 exact hfr _ _ h0 h1
end ab.Open
namespace ab.Open
lemma tI {D n z : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
  (hu : z < 1) (hz : Z D n ≤ z) :
  weight (D+2-n) * Z D n / (2*D*(D-1)) ≤ b8 (D-1) (n-1) z - b8 D n z := by
 let c := Z D n
 let w := weight (D+2-n)
 have hp : 0 < D := by linarith
 have hp' : 0 < D-1 := by linarith
 have hc : 0 ≤ c := qa (by linarith) hd
 have hw : 0 < w := weight_pos (by linarith)
 let f := fun t => b8 (D-1) (n-1) t - b8 D n t
 have inc : f c ≤ f z := by
  apply aB.ao hz
  intro t ht
  have ht0 : 0 ≤ t := hc.trans ht.1
  have ht1 := ht.2.trans_lt hu
  have h1 : 0 < D-n*t := by nlinarith
  have h2 : 0 < D-1-(n-1)*t := by nlinarith
  exact ⟨_,slope hn hd ht0 ht1,
   div_nonneg (by linarith) (by positivity)⟩
 have lin : f 0 - w/(2*D*(D-1))*0 ≤ f c - w/(2*D*(D-1))*c := by
  apply aB.ao (f := fun t => f t - w/(2*D*(D-1))*t) hc
  intro t ht
  have ht0 := ht.1
  have ht1 := (ht.2.trans hz).trans_lt hu
  have h1 : 0 < D-n*t := by nlinarith
  have h2 : 0 < D-1-(n-1)*t := by nlinarith
  refine ⟨_, (slope hn hd ht0 ht1).sub ((hasDerivAt_id' t).const_mul
   (w/(2*D*(D-1)))),?_⟩
  rw [mul_one,sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : w*(D-n*t) ≤ D*(1-t) := qi hn hd ht.2
  have hv : D-1-(n-1)*t ≤ D-1 := by nlinarith
  have hs := mul_le_mul he hv h2.le (mul_nonneg hp.le (by linarith))
  linarith only [hs]
 have h0 : f 0 = 0 := by simp [f,b8]
 change w*c/(2*D*(D-1)) ≤ f z
 rw [← div_mul_eq_mul_div]
 linarith only [h0,lin,inc]
lemma tz {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
  avg (D-1) m - avg D (m+1) ≤
   weight (D+2-(m+1)) * Z D (m+1) / (2*D*(D-1)) := by
 let q := D+2-((m:ℝ)+1)
 have hq : 2 ≤ q := by unfold q; linarith
 have hq0 : 0 < q := by linarith
 have hp : 0 < D := by linarith
 have hp' : 0 < D-1 := by linarith
 have hm0 : 0 < (m:ℝ) := by linarith
 have hg := nn (by positivity : 0 ≤ 1/q) ((div_lt_one hq0).mpr (by linarith))
 refine (tE hm hd).trans ((mul_le_mul_of_nonneg_left
  (tT hm hd) (by positivity : 0 ≤ 2/D)).trans ?_)
 rw [Z, add_sub_cancel_right]
 change 2/D*(G (1/q)*((m:ℝ)-1)/(3*(D-1)^2)) ≤ weight q*(m/(D*q))/(2*D*(D-1))
 have hs : D*((m:ℝ)-1) ≤ m*(D-1) := by linarith
 have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*q*G (1/q) by positivity)
 have h2 := mul_le_mul_of_nonneg_right (vE hq)
  (show 0 ≤ (m:ℝ)*(D-1) by positivity)
 field_simp
 linarith only [h1,h2]
lemma shift {D z : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D)
  (hu : z < 1) (hz : Z D (m+1) ≤ z) :
  a9 D (m+1) z ≤ a9 (D-1) m z := by
 have ha := (tz hm hd).trans (tI (by linarith) hd hu hz)
 rw [add_sub_cancel_right] at ha
 rw [a9,a9,Nat.cast_succ]
 linarith only [ha]
end ab.Open
namespace ab.Open
lemma uQ {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
  a9 D n (Z B s) ≤ step B s := by
 have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
 have hb' : (s:ℝ) ≤ B := by exact_mod_cast hb
 have hz := qa hs' hb'
 have hu := (gz hs' hb').trans_lt (by norm_num : (1:ℝ)/2 < 1)
 induction n, hn using Nat.le_induction generalizing D with
 | base => exact cQ hs hd hb
 | succ n h ih =>
  have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast hs.trans h
  have hd' : (n:ℝ)+1 ≤ D := by exact_mod_cast hd
  rcases le_total (Z B s) (Z D (n+1)) with he|he
  ·exact (down hn0 hd' hz he).trans (ih (by omega))
  ·have hh := shift hn0 hd' hu he
   rw [show (D:ℝ)-1 = ((D-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one]] at hh
   exact hh.trans (ih (by omega))
lemma vertex {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
  G (n*Z B s/D)/n ≤ ng D n/n + step B s := by
 have h := uQ hs hn hd hb
 rw [a9,we,b8] at h
 linarith only [h]
end ab.Open
namespace ab.al
open Real Finset
lemma pR (d j : ℕ) : (g d j:ℝ) = Open.arg ((d:ℝ)-1) j := by
 rw [g,Open.cJ]
 push_cast
 rw [show (d:ℝ)-1+2-j = d+1-j by ring]
lemma tW (d : ℕ) :
  (prod d:ℝ) = ∏ j ∈ range d, (1 - Open.arg ((d:ℝ)-1) j) := by
 have aux (n : ℕ) :
   ((((List.range n).map fun j => 1-g d j).prod:ℚ):ℝ) =
     ∏ j ∈ range n, (1 - Open.arg ((d:ℝ)-1) j) := by
  induction n with
  | zero => simp
  | succ n ih =>
   rw [List.range_succ,List.map_append,List.prod_append,Finset.prod_range_succ]
   simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Rat.cast_mul,Rat.cast_sub,Rat.cast_one,ih,pR]
 exact aux d
lemma nh {D j : ℕ} (hj : j ≤ D) : Open.arg D j < 1 := by
 rcases j with _|j
 ·simp [Open.arg]
 ·apply Open.dU _ (by exact_mod_cast hj)
  exact_mod_cast (by omega : 1 ≤ j+1)
lemma dX (D : ℕ) : aT (D+1) = Open.tot D D := by
 rw [aT,tW,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
  Real.log_prod (by
   intro j hj
   exact (sub_pos.mpr (nh (Nat.le_of_lt_succ (mem_range.mp hj)))).ne'),
  sum_range_succ',Open.tot]
 simp only [Nat.cast_zero,Open.arg,Nat.cast_add,Nat.cast_one,zero_mul,zero_div,sub_zero,
  log_one,add_zero,Open.row,Open.G]
 rw [← Finset.sum_neg_distrib]
 simp_rw [div_eq_mul_inv]
 rw [sum_mul]
lemma uD {D : ℕ} : Open.ng D D = aT (D+1)/(D+1:ℝ) := by
 rw [Open.ng,dX]
lemma uE (D : ℕ) :
  ar (D+1) - Open.ng D D = beta (D+1) := by
 rw [uD,beta,Nat.cast_add,Nat.cast_one]
end ab.al
namespace ab.aq
open Real Finset Harmonic
def residual (u : ℝ) := log (1+u)-u+u^2/2
def gl (D : ℕ) := ∑ j ∈ range D, residual (Xs D j)
def fH (D : ℕ) := gl D / (2*(1/(D:ℝ))^2)
def J (D : ℕ) := (7/2 + Q D) / 4
lemma ub {D j : ℕ} (hj : j ∈ range D) :
  Open.row D ((↑(D-1-j:ℕ):ℝ)+1) =
   (log ((j:ℝ)+1+1)-log ((j:ℝ)+1)- log (1+Xs D j))/2 := by
 have hv := mem_range.mp hj
 have h0 : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hn := (f6 hj).1
 have hp : 0 < (j:ℝ)+1 := by positivity
 have he : 1-Open.arg D ((↑(D-1-j:ℕ):ℝ)+1) =
   (((j:ℝ)+1)/(j+1+1:ℝ))*(1+Xs D j) := by
  rw [Open.cJ, Nat.cast_sub (by omega : j ≤ D-1),
   Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one,
   show (D:ℝ)+2-(D-1-j+1) = (j:ℝ)+1+1 by ring]
  unfold Xs X
  field_simp
  ring
 rw [Open.row,Open.G,he,log_mul (by positivity) (by positivity),log_div hp.ne' (by positivity)]
 ring
lemma qu (D : ℕ) :
  (∑ j ∈ range D, (log ((j:ℝ)+1+1)-log ((j:ℝ)+1))) = log ((D:ℝ)+1) := by
 induction D with
 | zero => simp
 | succ D ih =>
  rw [sum_range_succ,ih,Nat.cast_succ]
  ring
lemma factorization (D : ℕ) :
  al.aT (D+1) =
   (log ((D:ℝ)+1) - SX D + SQ D/2 - gl D) / 2 := by
 rw [al.dX,Open.tot,
  ← sum_range_reflect (fun j : ℕ => Open.row D (j+1)) D]
 have he : (∑ j ∈ range D, Open.row D ((↑(D-1-j:ℕ):ℝ)+1)) =
   ∑ j ∈ range D, (log ((j:ℝ)+1+1)-log ((j:ℝ)+1)-Xs D j+Xs D j^2*(1/2)
    -residual (Xs D j))*(1/2) := by
  apply sum_congr rfl
  intro j hj
  rw [ub hj,residual]
  ring
 rw [he,← sum_mul,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,qu,← sum_mul]
 unfold SX SQ gl
 ring
lemma ni {D : ℕ} (hp : 0 < (D:ℝ)) :
  let y : ℝ := 1/(D:ℝ)
  al.aT (D+1) = log ((D:ℝ)+1)/2-3/4+(H D/2+1/3)*y+
   (J D-H D-fH D)*y^2+(1/24-H D/2)*y^3 := by
 dsimp only
 have h : gl D = fH D*(2*(1/(D:ℝ))^2) := by
  rw [fH,div_mul_cancel₀ _ (by positivity)]
 rw [factorization,w4 hp,yf hp,h,J]
 ring
end ab.aq
namespace ab.aq
open Real Finset Harmonic
lemma nP {x a : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2/15) (ha : 0 ≤ a) :
  (3/10)*(3*a^2*x-2*a^3) ≤ residual x := by
 have hc : 0 ≤ (x-a)^2*(x+2*a) := by positivity
 have hv := mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr hu)
 rw [residual]
 linarith only [hc,hv,da.sX hx]
lemma mb {x y t : ℝ} (hx : 0 ≤ x) (hu : x ≤ y*(2-t))
  (hy : 0 ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
  residual x ≤ y^3/3*(8-7*t) := by
 have hc : (2-t)^3 ≤ 8-7*t := by
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
   (by linarith : 0 ≤ 5-t)]
 have ht3 := pow_le_pow_left₀ hx hu 3
 rw [mul_pow] at ht3
 rw [residual]
 linarith only [da.uG hx,ht3,mul_le_mul_of_nonneg_left hc (pow_nonneg hy 3)]
lemma xf {D : ℕ} (h : 17 ≤ D) : 5/4 ≤ SX D := by
 have hd : 17 ≤ (D:ℝ) := by exact_mod_cast h
 have hp : 0 < (D:ℝ) := by linarith
 have ht := (ca h).2.1
 rw [fK] at ht
 have hx := (da.dJ (by linarith : 18 ≤ (D:ℝ)+1)).2
 have hf : 0 < 1/(2*((D:ℝ)+1)) := by positivity
 rw [w4 hp]
 field_simp
 linarith
lemma jN {D : ℕ} (h : 17 ≤ D) : 7/24 < fH D := by
 let y := 1/(D:ℝ)
 let a := 5/4*y
 have hd : 17 ≤ (D:ℝ) := by exact_mod_cast h
 have hp : 0 < (D:ℝ) := by linarith
 have hy : 0 < y := by unfold y; positivity
 have ha : 0 < a := by unfold a; positivity
 have hv : y ≤ 1/15 := one_div_le_one_div_of_le (by norm_num) (by linarith)
 have hh : (3/10)*(3*a^2*SX D-2*a^3*D) ≤ gl D := by
  calc
   _ = ∑ j ∈ range D, (3/10)*(3*a^2*Xs D j-2*a^3) := by
    rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,SX]
    ring
   _ ≤ _ := by
    apply sum_le_sum
    intro j hj
    have hu := f6 hj
    apply nP hu.1 _ ha.le
    have hl : 0 ≤ ((j:ℝ)+1)*y := by positivity
    apply hu.2.trans
    change y*(2-((j:ℝ)+1)*y) ≤ _
    linarith only [hv,mul_nonneg hy.le hl]
 have hm := mul_le_mul_of_nonneg_left (xf h) (show 0 ≤ 3*a^2 by positivity)
 have he : a^3*(D:ℝ) = (5/4)^3*y^2 := by
  unfold a y
  field_simp
 rw [mul_assoc 2 (a^3),he] at hh
 change 7/24 < gl D/(2*y^2)
 rw [lt_div_iff₀ (by positivity)]
 unfold a at hh hm
 linarith only [hh,hm,pow_pos hy 2]
lemma qj {D : ℕ} (h : 17 ≤ D) : fH D ≤ 3/4 := by
 let y := 1/(D:ℝ)
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hy : 0 < y := by unfold y; positivity
 have hh : gl D ≤ ∑ j ∈ range D, y^3/3*(8-7*((j:ℝ)+1)*y) := by
  apply sum_le_sum
  intro j hj
  rw [mul_assoc 7]
  obtain ⟨hl,hu⟩ := f6 hj
  refine mb hl hu hy.le (by positivity) ?_
  rw [← div_eq_mul_one_div]
  exact (div_le_one hp).mpr (by exact_mod_cast mem_range.mp hj)
 rw [← mul_sum, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_add_distrib,ia,
   sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hh
 change gl D/(2*y^2) ≤ 3/4
 rw [div_le_iff₀ (by positivity)]
 apply hh.trans
 unfold y
 field_simp
 nlinarith
end ab.aq
namespace ab.aq
open Real al
def base (d : ℕ) : ℝ :=
 d*(-(d:ℝ)*log (h d:ℝ)+(d+1:ℝ)*n3 d - log d/2+3/4)
def cd (x : ℝ) :=
 (log x + Wallis.C - 1/2)/x + 1/(8*x^2) - Wallis.C - log x/2
lemma cy {d : ℕ} (h : 12 < d) : n3 d = cd ((d:ℝ)+1) := by
 simp only [n3,if_neg (not_le.mpr h),cd,Wallis.C]
lemma qd {d : ℕ} (he : Even d) :
  Wallis.err d = log (h d:ℝ) + Wallis.C + log d/2 + 1/(4*(d:ℝ)) := by
 obtain ⟨m,hm⟩ := he
 rw [Wallis.err,Wallis.qJ,show d=2*m by omega,Angle.vd]
 rfl
lemma n0 {d : ℕ} (hd : 12 < d) (he : Even d) :
  base d =
  d*(1/2-((d:ℝ)-1)*log (1+1/(d:ℝ))/2 + 1/(8*(d+1:ℝ))) - (d:ℝ)^2*Wallis.err d := by
 have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
 have hl : log (1+1/(d:ℝ)) = log ((d:ℝ)+1)-log d := by
  rw [show 1+1/(d:ℝ) = (d+1:ℝ)/d by field_simp,log_div (by positivity) hp.ne']
 rw [base,cy hd,cd,qd he,hl]
 field_simp
 ring
lemma vg {d : ℝ} (h : 18 ≤ d) :
  7/8 - 7/(12*d) <
  d*(1/2-(d-1)*(1/d-(1/d)^2/2+(1/d)^3/3)/2+1/(8*(d+1))) -
   d^2*(1/(24*d^3)) := by
 have hp : 0 < d := by linarith
 field_simp
 rw [← sub_pos]
 ring_nf
 positivity
lemma tF {d : ℝ} (h : 18 ≤ d) :
  d*(1/2-(d-1)*(1/d-(1/d)^2/2+(1/d)^3/3-(1/d)^4/4)/2+1/(8*(d+1))) <
   7/8-1/(2*d) := by
 have hp : 0 < d := by linarith
 field_simp
 rw [← sub_pos]
 obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp h
 ring_nf
 positivity
lemma pA {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  7/8-7/(12*(d:ℝ)) < base d ∧ base d < 7/8-1/(2*(d:ℝ)) := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have hq : 0 < (d:ℝ)-1 := by linarith
 obtain ⟨hl,hu⟩ := Wallis.rx (by omega : 1 ≤ d)
 have hv := mul_nonneg hp.le hq.le
 have hx := mul_le_mul_of_nonneg_left (da.uG (by positivity : 0 ≤ 1/(d:ℝ))) hv
 have hy := mul_le_mul_of_nonneg_left (da.sX (by positivity : 0 ≤ 1/(d:ℝ))) hv
 rw [n0 (by omega : 12 < d) he]
 constructor
 ·linarith only [vg h,hx,mul_le_mul_of_nonneg_left hu (sq_nonneg (d:ℝ))]
 ·linarith only [tF h,hy,mul_nonneg (sq_nonneg (d:ℝ)) hl]
end ab.aq
namespace ab.aq
open Real Harmonic al
def V (d : ℕ) : ℝ := log d/2 - d*alpha d
lemma rg {d : ℕ} (hp : 0 < (d:ℝ)) :
  d*alpha d = d*(aT d + d*log (h d:ℝ) - (d+1:ℝ)*n3 d) := by
 rw [alpha, beta, ar]
 field_simp
 ring
lemma e5 (d : ℕ) : (d:ℝ)*beta d = -n3 d-alpha d := by
 unfold alpha
 ring
lemma wj {d : ℕ} (hp : 0 < (d:ℝ)) :
  V d = base d + log d/2 - d*(aT d-log d/2+3/4) := by
 rw [V,rg hp,base]
 ring
lemma m0 {D : ℕ} (hp : 0 < (D:ℝ)) :
  let y := 1/(D:ℝ)
  V (D+1) = (base (D+1)+1/(4*((D:ℝ)+1))) - fK D/2 - 1/3 +
   y*(H D/2+fH D-J D-1/3) +
   y^2*(3*H D/2+fH D-J D-1/24)+y^3*(H D/2-1/24) := by
 dsimp only
 rw [wj (by positivity),ni hp,fK,Nat.cast_add,Nat.cast_one]
 field_simp
 ring
lemma vK {D : ℕ} (hd : 17 ≤ D) :
  5/4 < J D ∧ J D < 13/10 := by
 have hh := u0 (by omega : 7 ≤ D)
 unfold J
 constructor <;> linarith
lemma gY {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
  7/8-(1/(D:ℝ))/3 < base (D+1)+1/(4*((D:ℝ)+1)) ∧
  base (D+1)+1/(4*((D:ℝ)+1)) < 7/8-23/100*(1/(D:ℝ)) := by
 obtain ⟨hl,hu⟩ := pA (by omega : 18 ≤ D+1) he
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
lemma sK {D : ℕ} (hd : 17 ≤ D) : H D < log ((D:ℝ)+1)+578/1000 := by
 have h := (ca hd).2.1
 have hp : 0 < 1/(2*((D:ℝ)+1)) := by positivity
 rw [fK] at h
 linarith
lemma wz {D : ℕ} (hd : 17 ≤ D) :
  al.aT (D+1) ≤ log ((D:ℝ)+1)/2-3/4+
   (log ((D:ℝ)+1)/2+623/1000)/(D:ℝ) := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hh := (ca hd).2.2
 have hj := (vK hd).2
 have hk := jN hd
 rw [ni hp]
 have h1 : J D-H D-fH D ≤ 0 := by linarith
 have h2 : 1/24-H D/2 ≤ 0 := by linarith
 have h3 : H D/2+1/3 ≤ log ((D:ℝ)+1)/2+623/1000 := by linarith [sK hd]
 rw [div_eq_mul_one_div (log ((D:ℝ)+1)/2+623/1000)]
 linarith only [mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg (1/(D:ℝ))),
  mul_nonpos_of_nonpos_of_nonneg h2 (by positivity : 0 ≤ (1/(D:ℝ))^3),
  mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1/(D:ℝ))]
end ab.aq
namespace ab.aq
open Real Harmonic
lemma ye {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
  1/4 < V (D+1) := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 obtain ⟨_,ht,hh⟩ := ca hd
 have hj := (vK hd).2
 have hk := jN hd
 let y := 1/(D:ℝ)
 have hy : 0 < y := by unfold y; positivity
 have h1 : y*(1/3) ≤ y*(H D/2+fH D-J D-1/3) :=
  mul_le_mul_of_nonneg_left (by linarith) hy.le
 have h2 : 0 ≤ y^2*(3*H D/2+fH D-J D-1/24) :=
  mul_nonneg (sq_nonneg _) (by linarith)
 have h3 : 0 ≤ y^3*(H D/2-1/24) := mul_nonneg (by positivity) (by linarith)
 unfold y at h1 h2 h3
 rw [m0 hp]
 linarith only [h1,h2,h3,ht,(gY hd he).1]
lemma xk {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
  let x := log ((D:ℝ)+1)
  let y := 1/(D:ℝ)
  V (D+1) < 26/100+(x/2-3/4)*y+2*(x+6/10)*y^2 := by
 have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
 have hd' : 17 ≤ (D:ℝ) := by exact_mod_cast hd
 obtain ⟨ht,_,hh⟩ := ca hd
 have hj := (vK hd).1
 have hk := qj hd
 have hx := sK hd
 let x := log ((D:ℝ)+1)
 let y := 1/(D:ℝ)
 have hy : 0 < y := by unfold y; positivity
 have hy1 : y ≤ 1 := (div_le_one hp).mpr (by linarith)
 have h1 : y*(H D/2+fH D-J D-1/3) ≤ y*(x/2-3/4+23/100) := by
  apply mul_le_mul_of_nonneg_left _ hy.le
  unfold x
  linarith
 have h2 : y^2*(3*H D/2+fH D-J D-1/24) ≤ y^2*(3*H D/2) :=
  mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
 have h3 : y^3*(H D/2-1/24) ≤ y^2*(H D/2) := by
  rw [pow_succ y 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_of_le_one_left (by linarith) hy1).trans (by linarith)
 have h4 := mul_le_mul_of_nonneg_left hx.le (sq_nonneg y)
 unfold x at h1
 unfold y at h1 h2 h3 h4
 dsimp only
 rw [m0 hp]
 linarith only [h1,h2,h3,h4,ht,(gY hd he).2,sq_nonneg (1/(D:ℝ))]
lemma uI {D : ℝ} (hd : 17 ≤ D) :
  let x := log (D+1)
  let y := 1/D
  26/100+(x/2-3/4)*y+2*(x+6/10)*y^2 < 1/3 := by
 have hp : 0 < D := by linarith
 have hx := (da.dJ (by linarith : 18 ≤ D+1)).2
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
lemma iy {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  1/4 < V d ∧ V d < 1/3 := by
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 have h : 17 ≤ D := by omega
 exact ⟨ye h he,(xk h he).trans (uI (by exact_mod_cast h : 17 ≤ (D:ℝ)))⟩
end ab.aq
namespace ab.aq
open Real al Wallis
lemma kB {d : ℝ} (hp : 0 < d) :
  1/d-1/(2*d^2) ≤ log (d+1) - log d ∧ log (d+1)-log d ≤ 1/d := by
 have h := da.jl (by positivity : 0 ≤ 1/d)
 rw [show 1+1/d = (d+1)/d by field_simp,log_div (by positivity) hp.ne'] at h
 have hh := da.tangent (by positivity : 0 < d+1) hp
 rw [show d+1-d = 1 by ring] at hh
 refine ⟨?_,hh⟩
 refine le_trans (le_of_eq ?_) h
 ring
lemma correction {d : ℝ} (hd : 18 ≤ d) :
  (log (d+1)+C-1/2)/(d+1) ≤ (log d+C-1/2)/d := by
 have hp : 0 < d := by linarith
 have ht := (le_div_iff₀ hp).mp (kB hp).2
 rw [div_le_div_iff₀ (by positivity) hp]
 linarith only [ht,da.bP.1,(da.dJ hd).1]
lemma kp {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  log d/2+C-(3*log d-2)/(2*d) < (d:ℝ)*beta d := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have ha := (iy hd he).1
 rw [V] at ha
 have hu : alpha d < (log d/2-1/4)/d := by rw [lt_div_iff₀ hp]; linarith
 have hf : 1/(8*((d:ℝ)+1)^2) ≤ 1/(8*(d:ℝ)^2) := by gcongr; linarith
 have hv : 0 < (1/4-C)-3/(8*(d:ℝ)) := by
  have hx : 3/(8*(d:ℝ)) ≤ 3/(8*18) := by gcongr
  linarith [da.bP.2]
 have hr : log d/2+C-(3*log d-2)/(2*d) <
   log d/2+C+(1/d-1/(2*(d:ℝ)^2))/2 -
   (log d+C-1/2)/d-1/(8*(d:ℝ)^2) - (log d/2-1/4)/d := by
  have hh := div_pos hv hp
  field_simp at hh ⊢
  linarith only [hh]
 rw [e5,cy (by omega : 12 < d),cd]
 linarith only [hr,hu,hf,correction h,(kB hp).1]
lemma sO {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
  (d:ℝ)*beta d < log d/2+C := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have ha := (iy hd he).2
 rw [V] at ha
 have hu : (1/(d:ℝ))/2 < alpha d := by
  rw [div_right_comm,div_lt_iff₀ hp]
  linarith [(da.dJ h).1]
 have ht : 0 ≤ log ((d:ℝ)+1)+C-1/2 := by
  linarith [da.bP.1,(da.dJ (by linarith : 18 ≤ (d:ℝ)+1)).1]
 have hf : 0 ≤ (log ((d:ℝ)+1)+C-1/2)/(d+1) := div_nonneg ht (by positivity)
 rw [e5,cy (by omega : 12 < d),cd]
 linarith only [hu,hf,(kB hp).2,(by positivity : 0 ≤ 1/(8*((d:ℝ)+1)^2))]
lemma g3 {d : ℕ} (hd : 16 ≤ d) (he : Even d) : al.aq d := by
 by_cases h : 18 ≤ d
 ·exact ⟨(iy h he).1,(iy h he).2,kp h he,sO h he⟩
 ·obtain ⟨m,hm⟩ := he
  exact (boundary (by omega : d = 16 ∨ d = 18)).1
end ab.aq
namespace ab.aq
open Real al Wallis
lemma qm {d : ℝ} (hp : 1 < d) :
  log (d+1) - log (d-1) ≤ 2*d/((d-1)*(d+1)) := by
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 have ht := iX.jd (show 1 ≤ (d+1)/(d-1) by
  rw [le_div_iff₀ hn]; linarith)
 rw [log_div hm.ne' hn.ne'] at ht
 refine ht.trans_eq ?_
 field_simp
 ring
lemma jZ {d : ℝ} (hp : 1 < d) :
  cd (d-1)-cd (d+1) =
   (d-1)/(2*(d+1))*(log (d+1)-log (d-1)) +
   2*(log (d-1)+C-1/2)/((d-1)*(d+1)) + d/(2*((d-1)*(d+1))^2) := by
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 unfold cd
 field_simp
 ring
lemma pD {d : ℝ} (hd : 20 ≤ d) :
  d*(cd (d-1)-cd (d+1)) < 6/5 := by
 have hp : 0 < d := by linarith
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 have hu : log (d-1) ≤ log d-1/d := by
  have hh := da.tangent hn hp
  rw [show d-1-d = -1 by ring, neg_div] at hh
  linarith
 rw [jZ (by linarith : 1 < d)]
 calc
  _ ≤ d*((d-1)/(2*(d+1)) * (2*d/((d-1)*(d+1))) +
    2*(log d-1/d+C-1/2)/((d-1)*(d+1)) + d/(2*((d-1)*(d+1))^2)) := by
   gcongr
   exact qm (by linarith)
  _ = 1+2*d*(log d+C-3/2)/((d-1)*(d+1)) + 1/(d+1)^2 +
    d^2/(2*((d-1)*(d+1))^2) := by field_simp; ring
  _ ≤ 1+2*d*((3+(d-20)/20)+226/1000-3/2)/((d-1)*(d+1)) + 1/(d+1)^2 +
    d^2/(2*((d-1)*(d+1))^2) := by
   gcongr
   ·exact (da.gC hd).2
   ·exact da.bP.2.le
  _ < 6/5 := by
   field_simp
   rw [← sub_pos]
   obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
   ring_nf
   positivity
lemma rS {d : ℝ} (hd : 1 < d) :
  -(1/((d-1)*(d+1))) ≤ log (d-1)+log (d+1)-2*log d := by
 have hp : 0 < d := by linarith
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 have h := da.support (mul_pos hn hm) (pow_pos hp 2)
 rw [log_mul hn.ne' hm.ne',log_pow,Nat.cast_ofNat] at h
 rwa [show (d-1)*(d+1)-d^2 = -1 by ring, neg_div] at h
end ab.aq
namespace ab.aq
open Real al Wallis
lemma pr {d : ℝ} (hd : 20 ≤ d) :
  log d-153/100 < d^2/2*(cd (d-1)-cd (d+1)+log (d-1)-log d) := by
 have h1 : 1 < d := by linarith
 have hp : 0 < d := by linarith
 have hn : 0 < d-1 := by linarith
 have hm : 0 < d+1 := by linarith
 let R := (d-1)*(d+1)
 have hR : 0 < R := mul_pos hn hm
 have hl : log d-1/(d-1) ≤ log (d-1) := by
  have h := da.tangent hp hn
  rw [show d-(d-1)=1 by ring] at h
  linarith
 have hlt : 0 < log d-153/100 := by linarith [(da.dJ (by linarith : 18 ≤ d)).1]
 have hdiff : 0 ≤ (d/4-2)/R := div_nonneg (by linarith) hR.le
 calc
  _ ≤ d^2/R*(log d-153/100) := le_mul_of_one_le_left hlt.le (by
   rw [le_div_iff₀ hR]; dsimp [R]; nlinarith)
  _ < d^2/R*(log d+C-7/4+(d/4-2)/R) := by
   apply mul_lt_mul_of_pos_left _ (by positivity)
   linarith [da.bP.1]
  _ = d^2/2*(-(1/R)/2-(2*d/R)/(d+1) +
    2*(log d-1/(d-1)+C-1/2)/R+d/(2*R^2)) := by
   unfold R
   field_simp
   ring
  _ ≤ d^2/2*((log (d-1)+log (d+1)-2*log d)/2-(log (d+1)-log (d-1))/(d+1) +
    2*(log (d-1)+C-1/2)/R+d/(2*R^2)) := by
   have hu : log (d+1) - log (d-1) ≤ 2*d/R := qm h1
   have hh : -(1/R) ≤ log (d-1)+log (d+1)-2*log d := rS h1
   gcongr
  _ = _ := by
   rw [jZ h1]
   unfold R
   field_simp
   ring
lemma jJ {d : ℕ} (he : Even d) : (h d:ℝ) = Angle.H d := by
 obtain ⟨k,hk⟩ := he
 rw [show d=2*k by omega,Angle.vd]
 rfl
lemma kI {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  log d-153/100 < (d:ℝ)^2/2*(ar (d-2)-ar d) := by
 obtain ⟨a,rfl⟩ : ∃ a : ℕ, d = a+2 := ⟨d-2,by omega⟩
 have ha := (eH (by omega : 4 ≤ a+2) he).2
 rw [ar,ar,cy (by omega : 12 < a+2-2),cy (by omega : 12 < a+2),
  jJ ha,jJ he,Nat.add_sub_cancel,Angle.lQ,
  log_mul (by positivity) (Angle.b9 _).ne',log_div (by positivity) (by positivity)]
 have hh := pr (show (20:ℝ) ≤ (↑(a+2:ℕ) : ℝ) by exact_mod_cast hd)
 push_cast at hh ⊢
 rw [show (a:ℝ)+2-1=a+1 by ring] at hh
 linarith only [hh]
end ab.aq
namespace ab.aq
open Real al Finset
lemma T_nonneg {d : ℕ} (hp : 1 ≤ d) : 0 ≤ aT d := by
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 rw [dX]
 exact Open.lg le_rfl
lemma kk (D : ℕ) : Open.tot D D ≤ Open.tot (D+1:ℝ) (D+1) := by
 rw [Open.tot,Open.tot,sum_range_succ',Nat.cast_zero,zero_add,Open.sL,add_zero]
 apply sum_le_sum
 intro j hj
 have hl : (j:ℝ)+1 ≤ D := by exact_mod_cast mem_range.mp hj
 have hd : (j:ℝ)+1+1 ≤ D+1 := by linarith
 have h := (Open.iN (by simp : 1 ≤ (j:ℝ)+1) hl (le_refl ((D:ℝ)+1))).1
 rw [add_sub_cancel_right] at h
 push_cast
 exact Open.inc h (Open.dU (by linarith) hd)
lemma xt {d a : ℕ} (ha : 1 ≤ a) (h : a ≤ d) : aT a ≤ aT d := by
 induction d,h using Nat.le_induction with
 | base => exact le_rfl
 | succ d hd ih =>
  refine ih.trans ?_
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [dX,dX,Nat.cast_succ]
  exact kk D
lemma u7 {d : ℕ} (hd : 18 ≤ d) :
  aT d ≤ log d/2-3/4 + (log d/2+623/1000)/((d:ℝ)-1) := by
 obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
 rw [Nat.cast_succ,add_sub_cancel_right]
 exact wz (by omega)
lemma oO {d : ℕ} (hd : 18 ≤ d) :
  aT d / ((d:ℝ)-1) < 1/20 ∧ aT d < log d/2 := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have hh : log (18:ℝ) < 29/10 := by
  have ht := _root_.ab.Bound.hZ
   (by decide +kernel : (Box.automatic 18).hi < 29/10)
  push_cast at ht
  exact ht
 have hx := da.tangent (by linarith : 0 < (d:ℝ)) (by norm_num : (0:ℝ) < 18)
 have hu : (log d/2+623/1000)/((d:ℝ)-1) ≤ 1/8 := by
  rw [div_le_iff₀ hp]
  linarith
 rw [div_lt_iff₀ hp]
 constructor <;> linarith only [h,hx,hh,hu,u7 hd]
lemma s6 {d : ℕ} (hd : 2 ≤ d) :
  let u := 2*((d:ℝ)-1)/d
  d*aU d = log u/u - aT d/((d:ℝ)-1) := by
 have h : 2 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ)-1 := by linarith
 have hp' : 0 < (d:ℝ) := by linarith
 dsimp only [aU]
 field_simp
lemma uR {u : ℝ} (hl : 17/9 ≤ u) (hu : u ≤ 2) :
  1/3 < log u/u ∧ log u/u < 35/100 := by
 have hp : 0 < u := by linarith
 have hlo := da.support hp (by norm_num : (0:ℝ) < 2)
 have hhi := da.tangent hp (by norm_num : (0:ℝ) < 2)
 rw [div_le_iff₀ hp] at hlo
 rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
 constructor
 ·have hs : (69:ℝ)/100 < log 2 := by linarith [log_two_gt_d9]
  nlinarith only [hlo,mul_lt_mul_of_pos_right hs hp,hl,
   mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
 ·linarith only [hhi,hu,log_two_lt_d9]
lemma fM {d : ℕ} (hd : 18 ≤ d) :
  17/60 < d*aU d ∧ d*aU d < 35/100 := by
 have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 let u := 2*((d:ℝ)-1)/d
 have hl : 17/9 ≤ u := (le_div_iff₀ hp).mpr (by linarith)
 have hu : u ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
 have ht : 0 ≤ aT d / ((d:ℝ)-1) :=
  div_nonneg (T_nonneg (by omega)) (by linarith)
 rw [s6 (by omega : 2 ≤ d)]
 change 17/60 < log u/u - _ ∧ log u/u - _ < 35/100
 constructor <;> linarith only [ht,(oO hd).1,(uR hl hu).1,(uR hl hu).2]
end ab.aq
namespace ab.aq
open Real al
def ff (x : ℝ) := log (2*(x-1)/x)/2
lemma wb {a : ℝ} (ha : 18 ≤ a) :
  (a-1)*(ff (a+2)-ff a) ≤ 1/(a+2) := by
 have h0 : 0 < a := by linarith
 have h1 : 0 < a-1 := by linarith
 have h2 : 0 < a+2-1 := by linarith
 have ht := da.tangent (by positivity : 0 < 2*(a+2-1)/(a+2))
  (by positivity : 0 < 2*(a-1)/a)
 unfold ff
 rw [← sub_div]
 refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht
  (by norm_num : (0:ℝ) ≤ 2)) h1.le).trans_eq ?_
 field_simp
 ring
lemma wI {a b v : ℝ} (ha : 18 ≤ a) (hb : b ≤ v)
  (hp : 0 ≤ b) (hu : b < log a/2) :
  (a-1)*(b/a - v/(a+2)) ≤ log a/(a+2) := by
 have h0 : 0 < a := by linarith
 have h1 : 0 < a-1 := by linarith
 refine le_trans (b:=(a-1)*(b/a-b/(a+2))) ?_ ?_
 ·gcongr
 ·field_simp
  linarith only [hp,mul_lt_mul_of_pos_right hu h0]
lemma r_pos {a : ℕ} (ha : 18 ≤ a) : 0 < aU a := by
 have hp := (fM ha).1
 exact pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 17/60) hp) (by positivity)
lemma xr {a : ℕ} (ha : 18 ≤ a) : aU (a+2) < aU a := by
 have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hp : 0 < (a:ℝ)-1 := by linarith
 have ht := wI h (xt (by omega : 1 ≤ a) (by omega : a ≤ a+2))
  (T_nonneg (by omega)) (oO ha).2
 have h1 : (1+log a)/((a:ℝ)+2) < 1/4 := by
  rw [div_lt_iff₀ (by linarith : 0 < (a:ℝ)+2)]
  linarith [(da.dJ h).2]
 rw [add_div] at h1
 have hr : 1/4 < ((a:ℝ)-1)*aU a := by
  have hl := (fM ha).1
  have hx := mul_nonneg (sub_nonneg.mpr h) (r_pos ha).le
  linarith
 have h2 : ((a:ℝ)-1)*aU a = ff a-aT a/a := by
  rw [aU,ff,mul_div_cancel₀ _ hp.ne']
 have h3 : ((a:ℝ)+1)*aU (a+2) = ff (a+2)-aT (a+2)/(a+2) := by
  rw [aU,Nat.cast_add,Nat.cast_ofNat,ff,
   show (a:ℝ)+2-1 = a+1 by ring,mul_div_cancel₀ _ (by linarith : (a:ℝ)+1 ≠ 0)]
 have h4 : ((a:ℝ)-1)*(((a:ℝ)+1)*aU (a+2)-((a:ℝ)-1)*aU a) < 1/4 := by
  rw [h2,h3]
  linarith only [wb h,ht,h1]
 apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((a:ℝ)-1)*((a:ℝ)+1))
 linarith only [h4,hr]
end ab.aq
namespace ab.aq
open Real al Wallis
lemma pL {x : ℝ} (hx : 18 ≤ x) : log x < 29/10+(x-18)/18 := by
 have ht := _root_.ab.Bound.hZ
  (by decide +kernel : (Box.automatic 18).hi < 29/10)
 push_cast at ht
 linarith [da.tangent (by linarith : 0 < x) (by norm_num : (0:ℝ) < 18)]
lemma rF {a : ℕ} (ha : 18 ≤ a) (he : Even a) :
  log a/2+38/1000 < (a:ℝ)*beta a := by
 have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hp : 0 < (a:ℝ) := by linarith
 have hl : (3*log a-2)/(2*(a:ℝ)) < 187/1000 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith [pL h]
 linarith only [hl,kp ha he,da.bP.1]
lemma vU {a : ℕ} (ha : 18 ≤ a) (he : Even a) : 0 < beta a := by
 have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hh : 0 < (a:ℝ)*beta a := by linarith [rF ha he,(da.dJ h).1]
 exact pos_of_mul_pos_right hh (by positivity)
lemma s3 {d a : ℝ} (ha : 18 ≤ a) (hd : d = a+2) :
  2/d ≤ log d-log a ∧ log d-log a ≤ 2/a := by
 have hp : 0 < d := by linarith
 have hq : 0 < a := by linarith
 simpa only [show d-a=2 by linarith] using And.intro (da.support hp hq) (da.tangent hp hq)
lemma jx {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  -2*C-log (h d:ℝ) < ((d:ℝ)-1)*beta (d-2) := by
 have hx : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have ha : 18 ≤ d-2 := by omega
 have ha' : 18 ≤ (↑(d-2:ℕ):ℝ) := by exact_mod_cast ha
 have hh : (d:ℝ) = ↑(d-2:ℕ)+2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
 have he' := (eH (by omega) he).2
 have hb : (d:ℝ)-1 = ↑(d-2:ℕ)+1 := by linarith
 have hw := (rx (by omega : 1 ≤ d)).1
 rw [qd he] at hw
 have hu : 1/(4*(d:ℝ)) ≤ 1/(4*20) := by gcongr
 have hv : 2/(↑(d-2:ℕ):ℝ) ≤ 2/18 := by gcongr
 rw [hb]
 linarith only [hw,hu,hv,da.bP.1,rF ha he',vU ha he',(s3 ha' hh).2]
end ab.aq
namespace ab.aq
open Real al
lemma xc {d a : ℝ} (hp : 0 < a) (hd : d = a+2)
  {v w b c L M : ℝ} (h : d*b = -L-v) (g : a*c = -M-w) :
  d^2*(c-b) = 2*(a*c)-d*(M-L) + (d*v-a*w) + 2*(2*(a*c)-a*w)/a := by
 subst d
 field_simp
 linear_combination -(a+2)*h+(a+2)*g
lemma wO {a d x y A V B L : ℝ} (ha : 18 ≤ a) (hd : d = a+2)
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
lemma oi {d A : ℝ} (hd : 20 ≤ d) (hA : 1/4 < log d/2-A) :
  3/2*A < log d-121/100+5/(2*d) := by
 have hp : 0 < d := by linarith
 have h : 121/100 < (299/100+(d-20)/d)/4+3/8+5/(2*d) := by
  field_simp
  linarith
 linarith only [h,hA,(da.gC hd).1]
lemma nt {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  3/2*(d*alpha d) < (d:ℝ)^2*va d := by
 let a := d-2
 have ha : 18 ≤ a := by dsimp [a]; omega
 have he' : Even a := (eH (by omega) he).2
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have h' : 18 ≤ (a:ℝ) := by exact_mod_cast ha
 have hh : (d:ℝ) = (a:ℝ)+2 := by exact_mod_cast (by dsimp [a]; omega : d=a+2)
 have hL : d*(n3 a-n3 d) < 6/5 := by
  rw [cy (by omega : 12 < a),cy (by omega : 12 < d),
   show (a:ℝ)+1 = (d:ℝ)-1 by linarith]
  exact pD h
 have h1 := g3 (by omega : 16 ≤ d) he
 have h2 := g3 (by omega : 16 ≤ a) he'
 rw [va,xc (by linarith : 0 < (a:ℝ)) hh (e5 d) (e5 a)]
 exact (oi h h1.AV).trans
  (wO h' hh (da.dJ h').1 (rF ha he') hL h2.AV h1.VA (s3 h' hh))
end ab.aq
namespace ab.aq
open Real al Wallis
lemma oS {d : ℝ} (hd : 20 ≤ d) : (299:ℝ)/100 < log d := by
 exact da.q9.1.trans_le (log_le_log (by norm_num) hd)
lemma jI {d A B : ℝ} (hd : 20 ≤ d)
  (ha : 1/4 < log d/2-A) (hb : log d/2+C-(3*log d-2)/(2*d) < B) :
  log d/2+1/20 < B ∧ 3/10 < B-A := by
 have hp : 0 < d := by linarith
 have ht : (3*log d-2)/(2*d) ≤ 7/40 := by
  rw [div_le_iff₀ (by positivity)]
  linarith [(da.gC hd).2]
 constructor <;> linarith only [ht,ha,hb,da.bP.1]
lemma oC {d A B r : ℝ} (hd : 20 ≤ d)
  (ha : 1/4 < log d/2-A) (ha' : log d/2-A < 1/3)
  (hb : log d/2+C-(3*log d-2)/(2*d) < B) (hr : r < 35/100) :
  7/12 < B-A/2-r+9*A/(4*d) := by
 have hp : 0 < d := by linarith
 have ht : (3*log d-2)/(2*d)-9*A/(4*d) < 1/20 := by
  field_simp
  linarith only [ha',(da.gC hd).2,hd]
 linarith only [ht,hr,ha,hb,da.bP.1,oS hd]
lemma qc {d A B : ℝ} (hd : 20 ≤ d)
  (ha : 1/4 < log d/2-A) (ha' : log d/2-A < 1/3)
  (hb : log d/2+C-(3*log d-2)/(2*d) < B) :
  4/9 < B-A+3*A/d := by
 have hp : 0 < d := by linarith
 have ht : (3*log d-2)/(2*d) < 3*A/d := by
  field_simp
  linarith only [ha']
 linarith only [ht,hb,ha,da.bP.1]
lemma extra {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  7/12 < (d:ℝ)*(beta (d-2)+1/2*va d-aU d-1/2*alpha d) ∧
  4/9 < (d:ℝ)*(beta (d-2)+va d-alpha d) := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have hh := g3 (by omega : 16 ≤ d) he
 have h0 := nt hd he
 have h1 := oC h hh.AV hh.VA hh.lower (fM (by omega : 18 ≤ d)).2
 have h2 := qc h hh.AV hh.VA hh.lower
 have h3 : 3/2*alpha d < (d:ℝ)*va d := by
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h0]
 rw [show 9*((d:ℝ)*alpha d)/(4*d) = 9*alpha d/4 by field_simp] at h1
 rw [show 3*((d:ℝ)*alpha d)/d = 3*alpha d by field_simp] at h2
 unfold va at h3 ⊢
 constructor <;> linarith only [h1,h2,h3]
end ab.aq
namespace ab.Angle
open Real MeasureTheory
def rad (x t : ℝ) := √(sin t^2+x*cos t^2)
lemma qB (x : ℝ) : Continuous (rad x) := by unfold rad; fun_prop
end ab.Angle
namespace ab.Angle
open Binomial Real Finset
def kernel (d n : ℕ) (z t : ℝ) :=
 (sin t)^(d-n)*(√((sin t)^2+z*(cos t)^2))^n
def bH (d n : ℕ) (z : ℝ) := mean (kernel d n z)
def cB (d n j : ℕ) (z t : ℝ) :=
 (w n j*z^j)*(sin t^(d-2*j)*cos t^(2*j))
lemma ec (d n : ℕ) (z : ℝ) : Continuous (kernel d n z) := by
 unfold kernel
 fun_prop
lemma sm (d n j : ℕ) (z : ℝ) : Continuous (cB d n j z) := by
 unfold cB
 fun_prop
lemma ey {d n : ℕ} {z t : ℝ} (hd : n ≤ d) (ht : t ∈ Set.Ioo 0 π) :
  kernel d n z t = sin t^d * (√(1+z*(cos t)^2/(sin t)^2))^n := by
 have hs := sin_pos_of_mem_Ioo ht
 have he : sin t^2+z*cos t^2 = sin t^2*(1+z*cos t^2/sin t^2) := by field_simp
 unfold kernel
 rw [he,sqrt_mul (sq_nonneg _),sqrt_sq hs.le,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]
lemma vT {d n j : ℕ} {z t : ℝ} (hd : 2*j ≤ d) (ht : t ∈ Set.Ioo 0 π) :
  sin t^d*(w n j*(z*(cos t)^2/(sin t)^2)^j) = cB d n j z t := by
 have hs := sin_pos_of_mem_Ioo ht
 unfold cB
 rw [div_pow,mul_pow,← pow_mul,← pow_mul,
  show sin t^d = sin t^(d-2*j)*sin t^(2*j) by rw [← pow_add,Nat.sub_add_cancel hd]]
 field_simp
lemma nH {d n m : ℕ} (hn : 1 ≤ n) (hd : n < d) (ha : n ≤ 2*m)
  (hb : 2*m ≤ n+1) {z t : ℝ} (hz : 0 ≤ z) (ht : t ∈ Set.Ioo 0 π) :
  kernel d n z t ≤ ∑ j ∈ range (m+1), cB d n j z t := by
 have hs := sin_pos_of_mem_Ioo ht
 rw [ey hd.le ht]
 refine (mul_le_mul_of_nonneg_left
  (ux hn ha hb (by positivity : 0 ≤ z*cos t^2/sin t^2)) (by positivity :
    0 ≤ sin t^d)).trans_eq ?_
 rw [T,mul_sum]
 apply sum_congr rfl
 intro j hj
 have := mem_range.mp hj
 exact vT (by omega) ht
lemma rO {d n m : ℕ} (hn : 1 ≤ n) (hd : n < d) (ha : n ≤ 2*m)
  (hb : 2*m ≤ n+1) {z : ℝ} (hz : 0 ≤ z) :
  bH d n z ≤ H d * S m (n*z/((d:ℝ)-1)) := by
 let s := range (m+1)
 let f := fun j : ℕ => cB d n j z
 have hc : ∀ j, Continuous (f j) := fun j => sm _ _ _ _
 have hf : Continuous (fun t => ∑ j ∈ s, f j t) := continuous_finsetSum _ (fun j _ => hc j)
 refine (cL (ec _ _ _) hf (fun _ ht => nH hn hd ha hb hz ht)).trans ?_
 rw [iO s f hc,S,mul_sum]
 apply sum_le_sum
 intro j hj
 have hj' : j < m+1 := mem_range.mp hj
 have hm : 2*j ≤ n+1 := by omega
 change mean (fun t => (w n j*z^j)*(sin t^(d-2*j)*cos t^(2*j))) ≤ _
 rw [cD]
 change w n j*z^j*cr (d-2*j) j ≤ _
 rw [show (n:ℝ)*z/((d:ℝ)-1) = ((n:ℝ)/(d-1:ℝ))*z by ring,mul_pow]
 linarith only [mul_le_mul_of_nonneg_right (qM hn hd hm) (pow_nonneg hz j)]
lemma fN {d n : ℕ} (hd : n ≤ d) {z : ℝ} (hz : 0 ≤ z) :
  0 < bH d n z := by
 refine (b9 d).trans_le (cL (by fun_prop) (ec _ _ _) ?_)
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
lemma mF (m : ℕ) {x : ℝ} (hx : 0 < x) (hu : x < 1) :
  √(1-x) * S m x < 1 := by
 have h : S m x < S (m+1) x := by
  conv_rhs => rw [S,sum_range_succ]
  rw [S]
  exact lt_add_of_pos_right _ (mul_pos (sJ _) (by positivity))
 exact (mul_lt_mul_of_pos_left h (sqrt_pos_of_pos (by linarith : 0 < 1-x))).trans_le
  (normalized _ hx.le hu)
lemma tb {d n : ℕ} (hn : 1 ≤ n) (hd : n < d) {z : ℝ} (hz : 0 ≤ z)
  (hu : z < 1) :
  log (bH d n z/H d) ≤ Open.G (n*z/((d:ℝ)-1)) ∧
  (0 < z → log (bH d n z/H d) < Open.G (n*z/((d:ℝ)-1))) := by
 let m := (n+1)/2
 let x := (n:ℝ)*z/((d:ℝ)-1)
 have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
 have hd1 : (n:ℝ) ≤ (d:ℝ)-1 := by
  have h : (n:ℝ)+1 ≤ d := by exact_mod_cast hd
  linarith
 have hdp : 0 < (d:ℝ)-1 := by linarith
 have hx : 0 ≤ x := by unfold x; positivity
 have hx' : x < 1 := (Open.eN hn1 hd1 hz).trans_lt hu
 have hs : 0 < 1-x := by linarith
 have hS : 0 < √(1-x) := by positivity
 have hp := b9 d
 have hat := fN hd.le hz
 have hb : bH d n z/H d ≤ S m x := by
  rw [div_le_iff₀ hp,mul_comm]
  exact rO hn hd (by unfold m; omega) (by unfold m; omega) hz
 have hm := mul_le_mul_of_nonneg_left hb hS.le
 let a := √(1-x)*(bH d n z/H d)
 have ha : 0 < a := by unfold a; positivity
 have he : log a = -Open.G x + log (bH d n z/H d) := by
  unfold a Open.G
  rw [log_mul hS.ne' (div_pos hat hp).ne',log_sqrt hs.le]
  ring
 change log _ ≤ Open.G x ∧ (0 < z → log _ < Open.G x)
 constructor
 ·have hh : a ≤ 1 := hm.trans (normalized m hx hx')
  linarith only [he, log_nonpos ha.le hh]
 ·intro hz'
  have hh : a < 1 := hm.trans_lt (mF m
   (by unfold x; exact div_pos (mul_pos (by linarith) hz') hdp) hx')
  linarith only [he, log_neg ha hh]
lemma comparison {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
  log (bH (D+1) n (Open.Z B s)/H (D+1))/n ≤
   Open.ng D n / n + Open.step B s ∧
  (1 < s → log (bH (D+1) n (Open.Z B s)/H (D+1))/n <
    Open.ng D n / n + Open.step B s) := by
 have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
 have hn0 : 0 < (n:ℝ) := by exact_mod_cast hs.trans hn
 have hb1 : (s:ℝ) ≤ B := by exact_mod_cast hb
 have hv := Open.vertex hs hn hd hb
 have hm := tb (hs.trans hn) (Nat.lt_succ_of_le hd)
  (Open.qa hs1 hb1) ((Open.gz hs1 hb1).trans_lt (by norm_num))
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
lemma wu {D : ℝ} {n : ℕ} (hn : 2 ≤ n) (hd : (n:ℝ) ≤ D) :
  0 < ng D n := by
 apply div_pos _ (by positivity)
 apply sum_pos'
 ·intro j hj
  have hj1 : (j:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hj
  exact sA (by simp) (hj1.trans hd)
 ·have ht : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < D := by linarith
  refine ⟨1,mem_range.mpr hn,?_⟩
  push_cast
  rw [row]
  apply positive _ (dU (by norm_num) (by linarith))
  rw [cJ]
  norm_num
  positivity
@[simp] lemma step_one (B : ℝ) : step B 1 = 0 := by
 simp [step,ng]
end ab.Open
namespace ab.Angle
open Real
lemma oH {n d : ℕ} (hd : n ≤ d) : bH d n 0 = H d := by
 have eq : ∀ x ∈ Set.Ioo 0 π, kernel d n 0 x = sin x^d := by
  intro x hx
  rw [ey hd hx]
  simp
 exact le_antisymm
  (cL (ec _ _ _) (by fun_prop) (fun x hx => (eq x hx).le))
  (cL (by fun_prop) (ec _ _ _) (fun x hx => (eq x hx).ge))
lemma iV {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D)
  (hb : s ≤ B) (hn' : 2 ≤ n) :
  log (bH (D+1) n (Open.Z B s)/H (D+1))/n <
   Open.ng D n / n + Open.step B s := by
 rcases hs.eq_or_lt with e|h
 ·subst s
  have hh := Open.wu hn' (by exact_mod_cast hd : (n:ℝ) ≤ D)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Nat.cast_one,Open.yh,oH (by omega),Open.step_one,
   div_self (b9 _).ne',log_one,zero_div,add_zero]
  exact div_pos hh hn0
 ·exact (comparison hs hn hd hb).2 h
end ab.Angle
namespace ab.Angle
open Real
def pX (w f : ℝ → ℝ) (n : ℕ) := mean fun t => w t * f t ^ n
structure jb (w f : ℝ → ℝ) : Prop where
 wc : Continuous w
 fc : Continuous f
 wn : ∀ t ∈ Set.Ioo 0 π, 0 ≤ w t
 fn : ∀ t ∈ Set.Ioo 0 π, 0 ≤ f t
 pos : ∀ n, 0 < pX w f n
lemma square {w f : ℝ → ℝ} (h : jb w f) (k : ℕ) :
  (pX w f (k+1))^2 ≤ pX w f k * pX w f (k+2) := by
 let X := pX w f k
 let Y := pX w f (k+1)
 have hw := h.wc
 have hf := h.fc
 have ha : mean (fun t => (2*X*Y)*(w t*f t^(k+1))) ≤
   mean (fun t => X^2*(w t*f t^(k+2)) + Y^2*(w t*f t^k)) := by
  apply cL (by fun_prop) (by fun_prop)
  intro t ht
  have h0 := mul_nonneg (h.wn _ ht) (pow_nonneg (h.fn _ ht) k)
  simp only [pow_add,pow_one]
  linarith only [mul_nonneg h0 (sq_nonneg (X*f t - Y))]
 rw [cD,iu (by fun_prop) (by fun_prop),cD,cD] at ha
 change 2*X*Y*Y ≤ X^2*pX w f (k+2) + Y^2*X at ha
 change Y^2 ≤ X*pX w f (k+2)
 apply le_of_mul_le_mul_left _ (h.pos k : 0 < X)
 linarith only [ha]
lemma tZ {w f : ℝ → ℝ} (h : jb w f) (k : ℕ) :
  2*log (pX w f (k+1)) ≤ log (pX w f k)+log (pX w f (k+2)) := by
 have hv := log_le_log (pow_pos (h.pos _) _) (square h k)
 rw [log_pow,log_mul (h.pos k).ne' (h.pos _).ne'] at hv
 norm_num at hv
 exact hv
end ab.Angle
namespace ab.Angle
open Real
lemma q5 {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : sin t ≤ rad x t := by
 unfold rad
 apply le_sqrt_of_sq_le
 exact le_add_of_nonneg_right (by positivity)
def one (_ : ℝ) := (1:ℝ)
lemma tu {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, sin t ≤ f t) :
  jb one f := by
 refine ⟨continuous_const,hf,fun _ _ => zero_le_one,
  fun t ht => (sin_pos_of_mem_Ioo ht).le.trans (h t),?_⟩
 intro n
 refine (b9 n).trans_le (cL (by fun_prop) (by unfold one; fun_prop) ?_)
 intro t ht
 rw [one,one_mul]
 exact pow_le_pow_left₀ (sin_pos_of_mem_Ioo ht).le (h t) _
end ab.Angle
namespace ab.aq
open Real al
lemma sG {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  aU d < alpha d ∧ 1/(9*((d:ℝ)-1)) < alpha d ∧
  2*alpha d+beta d-aU d < 23/80 ∧
  2*(alpha d+beta d-aU d) < 23/80+4/(9*((d:ℝ)-1)) := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have hn : 0 < (d:ℝ)-1 := by linarith
 have ha := g3 (by omega : 16 ≤ d) he
 have hb := sO (by omega : 18 ≤ d) he
 have hr := fM (by omega : 18 ≤ d)
 have h1 : 1 < d*alpha d := by linarith [ha.VA,oS h]
 have h2 : (d:ℝ)*(1/(9*((d:ℝ)-1))) < 1 := by field_simp; linarith
 have h3 : (d:ℝ)*(2*alpha d+beta d-aU d) < d*(23/80:ℝ) := by
  linarith only [ha.AV,hb,hr.1,da.bP.2,(da.gC h).2,h]
 have h4 : (d:ℝ)*(2*(alpha d+beta d-aU d)) < d*(23/80:ℝ) := by
  linarith only [ha.AV,hb,hr.1,da.bP.2,(da.gC h).2,h]
 exact ⟨lt_of_mul_lt_mul_left (by linarith [hr.2] : d*aU d < (d:ℝ)*alpha d) hp.le,
  lt_of_mul_lt_mul_left (h2.trans h1) hp.le,lt_of_mul_lt_mul_left h3 hp.le,
  (lt_of_mul_lt_mul_left h4 hp.le).trans (lt_add_of_pos_right _ (by positivity))⟩
lemma te {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
  2*ar d < d*beta d := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have hp : 0 < (d:ℝ) := by linarith
 have h1 := (jI h (g3 (by omega) he).AV (kp (by omega) he)).1
 have ht := (oO (by omega : 18 ≤ d)).2
 have hb := vU (by omega) he
 have hu : 4*beta d ≤ d*beta d := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ (d:ℝ)) hb.le
 have hx : ar d = beta d+aT d/d := by unfold beta; ring
 have hv : aT d/d < beta d := (div_lt_iff₀ hp).mpr (by linarith)
 linarith only [hu,hx,hv]
lemma high {d : ℕ} (hd : 20 ≤ d) (he : Even d) : qF d := by
 have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have h0 : 18 ≤ d := by omega
 have hp : 0 < (d:ℝ) := by linarith
 have ha := g3 (by omega : 16 ≤ d) he
 have hV := (jI h ha.AV (kp h0 he)).2
 have hr := fM h0
 have hg := nt hd he
 have hl := extra hd he
 have hu := sG hd he
 refine ⟨vU h0 he,?_,jx hd he,hg,hl.1,hl.2,kI hd he,
  hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,?_,te hd he⟩
 ·have h1 : 0 < (d:ℝ)*alpha d := by linarith only [oS h,ha.VA]
  have h2 := pos_of_mul_pos_right (lt_trans (mul_pos (by norm_num) h1) hg) (sq_nonneg _)
  have h3 := xr (by omega : 18 ≤ d-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ d)] at h3
  rw [va] at h2
  linarith only [h2,h3]
 ·linarith only [hV,hr.1]
end ab.aq
namespace ab.al
lemma w8 {d : ℕ} (hd : 4 ≤ d) (he : Even d) : qF d := by
 by_cases hh : d ≤ 18
 ·exact nM ⟨hd,hh,he⟩
 ·refine _root_.ab.aq.high ?_ he
  obtain ⟨k,hk⟩ := he
  omega
end ab.al
namespace ab.al
open Real
lemma sg {f : ℕ → ℝ} (step : ∀ k : ℕ, 4 ≤ k → Even k → f k < f (k-2))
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
lemma np {d a : ℕ} (ha : 2 ≤ a) (had : a ≤ d) (he : Even a) (hd : Even d) :
  beta d ≤ beta a :=
 sg (fun _ hk he' => sub_pos.mp ((w8 hk he').nonneg hk).2) ha had he hd
end ab.al
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : fJ V} {X : eI V}
lemma u9 (G : SimpleGraph V) (X : eI V) :
  (aA G).filter (pS G X) = Fintype.piFinset (fun i => cross (dE G i) (X i)) := by
 ext m
 rw [mem_filter,ee,Fintype.mem_piFinset]
 simp only [gv]
 exact ⟨And.right,fun h => ⟨fun i => (h i).tobt,h⟩⟩
def multiplicity (G : SimpleGraph V) := ∏ i, ((deg G i/2).factorial : ℝ)
lemma multiplicity_pos (G : SimpleGraph V) : 0 < multiplicity G :=
 prod_pos (fun _ _ => by exact_mod_cast Nat.factorial_pos _)
lemma ts (hx : aO G X) :
  ∑ m ∈ aA G, (if pS G X m then (1:ℝ) else 0) =
   if Balanced G X then multiplicity G else 0 := by
 rw [← sum_filter]
 by_cases hb : Balanced G X
 ·rw [if_pos hb,u9,sum_const,nsmul_eq_mul,mul_one,Fintype.card_piFinset,Nat.cast_prod]
  exact prod_congr rfl fun i _ => by rw [r9 (hx.sub i) (hb i)]; rfl
 ·have h : (aA G).filter (pS G X) = ∅ := by
   apply eq_empty_of_forall_notMem
   exact fun _ hm => hb ((mem_filter.mp hm).2.balanced hx)
  rw [if_neg hb,h,sum_empty]
lemma v7 (G : SimpleGraph V) :
  ((directed G).filter (Balanced G)).card = epsilon G := by
 rw [cx]
 have he : (directed G).filter (Balanced G) =
   univ.filter (fun X : eI V => aO G X ∧ Balanced G X) := by
  ext; simp
 rw [he,Fintype.card_subtype]
lemma nC (G : SimpleGraph V) :
  total G univ = (epsilon G:ℝ)*multiplicity G := by
 have h (m : fJ V) (hm : m ∈ aA G) :
   cm G univ m = ∑ X ∈ directed G, if pS G X m then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,cm,mx hm]; rfl
 rw [total,sum_congr rfl h,sum_comm]
 have h1 (X : eI V) (hx : X ∈ directed G) := ts (nF.mp hx)
 rw [sum_congr rfl h1,← sum_filter,sum_const,nsmul_eq_mul,v7]
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
lemma qb (a : ℕ) :
  (count (2*a) : ℝ) = a.factorial * (2:ℝ)^a * Angle.H (2*a) := by
 induction a with
 | zero => simp
 | succ a ih =>
  rw [Nat.mul_succ,c6,Angle.lQ,Nat.factorial_succ,pow_succ]
  push_cast
  rw [ih]
  field_simp
def scale (d : ℕ) := (2:ℝ)^(d/2)*Angle.H d
lemma ax (d : ℕ) : 0 < scale d := mul_pos (by positivity) (Angle.b9 d)
lemma count_eq {d : ℕ} (he : Even d) :
  (count d:ℝ) = (d/2).factorial*scale d := by
 obtain ⟨k,hk⟩ := he
 rw [scale,show d=2*k by omega,qb,Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
  mul_assoc]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {X : eI V}
lemma n2 (he : ag G) :
  ((aA G).card:ℝ) = multiplicity G * ∏ i, scale (deg G i) := by
 rw [aA,Fintype.card_piFinset,Nat.cast_prod,multiplicity,← prod_mul_distrib]
 refine prod_congr rfl fun i _ => ?_
 rw [dm]
 exact count_eq (he i)
lemma formula (he : ag G) :
  (epsilon G:ℝ) = F G univ * ∏ i, scale (deg G i) := by
 have hp := multiplicity_pos G
 have hq : 0 < ∏ i, scale (deg G i) := prod_pos fun _ _ => ax _
 rw [F,nC,n2 he]
 field_simp
lemma oZ (he : ag G) :
  log (epsilon G) = log (F G univ) + ∑ i, log (scale (deg G i)) := by
 have hq : 0 < ∏ i, scale (deg G i) := prod_pos fun _ _ => ax _
 rw [formula he,log_mul (kN he _).ne' hq.ne',log_prod (fun _ _ => (ax _).ne')]
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
open al
def term (p : ℕ → ℝ) (d n : ℕ) : ℝ :=
 if n = d then p d else Open.ng (↑(d-1:ℕ)) n
def kK (d s : ℕ) :=
 if s = d then beta d else Open.step (↑(d-1:ℕ)) s
lemma tM {p : ℕ → ℝ} {s d : ℕ} (hp : ar d ≤ p d) (hs : 1 ≤ s) (hd : s ≤ d) :
  kK d s ≤ term p d s-term p d (s-1) := by
 rw [term,term,kK,if_neg (by omega : s-1 ≠ d)]
 by_cases hh : s = d
 ·subst s
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [if_true,Nat.succ_eq_add_one,Nat.add_sub_cancel]
  linarith only [uE D,hp]
 ·simp [hh,Open.step]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i : V}
def jH (G : SimpleGraph V) (p : ℕ → ℝ) := ∀ i, ar (deg G i) ≤ p (deg G i)
def Full (G : SimpleGraph V) (S : Finset V) (i : V) := size G S i = deg G i
def coeff (G : SimpleGraph V) (S : Finset V) (i : V) := kK (deg G i) (size G S i)
def fL (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :=
 ∑ i ∈ S, term p (deg G i) (size G S i)
def eQ (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) :=
 fL G p S - log (F G S)
def nO (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) (v : V) :=
 eQ G p S - eQ G p (S.erase v)
def b8 (G : SimpleGraph V) (S : Finset V) (v : V) :=
 log (F G S) - log (F G (S.erase v))
lemma j1 (G : SimpleGraph V) : jH G ar := fun _ => le_rfl
lemma size_pos (h : i ∈ ay G S v) : 0 < size G S i :=
 card_pos.mpr ⟨v,dr.mp h⟩
lemma size_drop (h : i ∈ ay G S v) : size G (S.erase v) i = size G S i-1 := by
 rw [size,size,l4 h,card_erase_of_mem (dr.mp h)]
lemma tG (hi : i ≠ v) (h : i ∉ ay G S v) :
  size G (S.erase v) i = size G S i := by
 have hh : ay G (S.erase v) i = ay G S i := by
  ext j
  by_cases hj : j = v
  ·subst j
   exact iff_of_false (fun x => (mem_erase.mp (aR.mp x).2.1).1 rfl) (mt dr.mp h)
  ·simp [hi,hj]
 rw [size,hh]; rfl
lemma wv (hp : jH G p) (S : Finset V) (v : V) :
  term ar (deg G v) (size G S v) ≤ term p (deg G v) (size G S v) := by
 unfold term
 split
 ·exact hp v
 ·exact le_rfl
lemma erase_sub (G : SimpleGraph V) (S : Finset V) (v : V) :
  ay G S v ⊆ S.erase v := by
 intro i hi
 obtain ⟨_,h,e⟩ := aR.mp hi
 exact mem_erase.mpr ⟨e.ne',h⟩
lemma reduction (hp : jH G p) (hv : v ∈ S) :
  term ar (deg G v) (size G S v) + ∑ i ∈ ay G S v, coeff G S i ≤
   fL G p S - fL G p (S.erase v) := by
 let f := fun i => term p (deg G i) (size G S i)-term p (deg G i) (size G (S.erase v) i)
 have hs : (∑ i ∈ ay G S v, coeff G S i) ≤ ∑ i ∈ S.erase v, f i := by
  rw [← sum_subset (erase_sub G S v) (f:=f) (by
   intro i hi hn
   simp only [f,tG (mem_erase.mp hi).1 hn,sub_self])]
  apply sum_le_sum
  intro i hi
  rw [coeff]
  dsimp only [f]
  rw [size_drop hi]
  exact tM (hp _) (size_pos hi) (size_le _ _ _)
 dsimp only [f] at hs
 rw [sum_sub_distrib] at hs
 rw [fL,fL,← add_sum_erase _ _ hv]
 linarith only [hs,wv hp S v]
lemma sU (hp : jH G p) (hv : v ∈ S) :
  term ar (deg G v) (size G S v) + (∑ i ∈ ay G S v, coeff G S i) - b8 G S v ≤
   nO G p S v := by
 rw [nO,eQ,eQ,b8]
 linarith only [reduction hp hv]
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {d a j : ℕ}
def jz (d j : ℕ) := term ar d (d-j)
def fK (d a : ℕ) : ℝ := ((d:ℝ)-a)/(2*((d:ℝ)-1)^2*((a:ℝ)-1))
def iF (t : ℕ) : ℝ := ∑ j ∈ range t, (j:ℝ)/(j+1)
def gq (d t : ℕ) := ar d - jz d t
def Q (d t a : ℕ) := gq a t - gq d t + fK d a*iF t
lemma ue (d : ℕ) (hd : 1 ≤ d) (hj : 1 ≤ j) :
  jz d j = Open.ng (↑(d-1:ℕ)) (d-j) := by
 rw [jz,term,if_neg (by omega : d-j ≠ d)]
lemma ji (t : ℕ) : iF t = (t:ℝ) - al.vq t := by
 induction t with
 | zero => simp [iF,al.vq]
 | succ t ih =>
  have hh : al.vq (t+1) = al.vq t + 1/((t:ℚ)+1) := by
   simp only [al.vq,List.range_succ,List.map_append,List.sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [iF,sum_range_succ,← iF,ih,hh]
  push_cast
  field_simp
  ring
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v i : V}
 {T : Finset (V × V)}
def bl (F : Finset V) (useIt : Prop) [Decidable useIt] :=
 if useIt then F.image (fun j => ({j} : Finset V)) else {∅}
omit [Fintype V] in
lemma nI (F : Finset V) (b : Prop) [Decidable b] :
  (bl F b).card = if b then F.card else 1 := by
 by_cases h : b
 ·rw [bl,if_pos h,if_pos h]
  exact card_image_of_injOn (fun i _ j _ he => by simpa using he)
 ·rw [bl,if_neg h,if_neg h,card_singleton]
omit [Fintype V] in
lemma ob {F R : Finset V} {b : Prop} [Decidable b] :
  R ∈ bl F b ↔ R ⊆ F ∧ R.card = if b then 1 else 0 := by
 by_cases h : b
 ·rw [bl,if_pos h,if_pos h,mem_image,card_eq_one]
  constructor
  ·rintro ⟨x,hx,rfl⟩
   exact ⟨singleton_subset_iff.mpr hx,x,rfl⟩
  ·rintro ⟨ha,x,rfl⟩
   exact ⟨x,singleton_subset_iff.mp ha,rfl⟩
 ·rw [bl,if_neg h,if_neg h,mem_singleton,card_eq_zero]
  exact ⟨fun he => ⟨by rw [he]; exact empty_subset _,he⟩,And.right⟩
def sM (G : SimpleGraph V) (S : Finset V) (v : V) (B : Finset V) :=
 Fintype.piFinset fun i => bl (free G S v i) (i ∈ B)
lemma pF (hb : B ⊆ ay G S v) :
  bs T ∈ sM G S v B ↔ T ∈ c2 G S v ∧ bZ T = B := by
 simp only [sM,Fintype.mem_piFinset,ob,aI]
 constructor
 ·intro h
  have he : bZ T = B := by
   ext i
   rw [fl,← card_pos,(h i).2]
   by_cases hi : i ∈ B <;> simp [hi]
  refine ⟨⟨?_,?_⟩,he⟩
  ·rintro ⟨i,j⟩ hij
   have hi : i ∈ bZ T := fl.mpr ⟨j,bV.mpr hij⟩
   exact de.mpr ⟨hb (he ▸ hi),(h i).1 (bV.mpr hij)⟩
  ·rintro ⟨i,j⟩ hij ⟨a,b⟩ hab ha
   change i = a at ha
   subst a
   have hc : (bs T i).card ≤ 1 := by rw [(h i).2]; split <;> omega
   exact Prod.ext rfl (card_le_one.mp hc j (bV.mpr hij) b (bV.mpr hab))
 ·rintro ⟨⟨hu,hi⟩,rfl⟩ i
  exact ⟨pM hu i,hi.pn i⟩
lemma ma (hb : B ⊆ ay G S v) :
  ((c2 G S v).filter (fun T => bZ T = B)).card = ∏ i ∈ B, q G S v i := by
 have he : ((c2 G S v).filter (fun T => bZ T = B)).card = (sM G S v B).card := by
  refine card_bij' (fun T _ => bs T) (fun X _ => bits X) ?_ ?_ ?_ ?_
  ·exact fun _ ht => (pF hb).mpr (mem_filter.mp ht)
  ·intro X hx
   exact mem_filter.mpr ((pF hb).mp (by rw [gs]; exact hx))
  ·exact fun _ _ => jw _
  ·exact fun _ _ => gs _
 rw [he,sM,Fintype.card_piFinset]
 simp_rw [nI]
 rw [← prod_filter (fun i => i ∈ B) (fun i => (free G S v i).card)]
 have h : univ.filter (fun i => i ∈ B) = B := by ext; simp
 rw [h]; rfl
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v : V}
 {T : Finset (V × V)} {Y : eI V}
lemma jO (hy : av G (S.erase v) Y) (ht : T ∈ c2 G S v) (i : V) :
  (bz Y T i).card = (Y i).card + if i ∈ bZ T then 1 else 0 := by
 have hd : Disjoint (Y i) (bs T i) := by
  apply disjoint_left.mpr
  intro j hj ht'
  exact disjoint_left.mp (kZ hy (aI.mp ht).1) (aQ.mpr hj) (bV.mp ht')
 rw [bz,card_union_of_disjoint hd,(aI.mp ht).2.pn]
lemma k7 (he : ag G) (hy : av G (S.erase v) Y)
  (ht : T ∈ c2 G S v) :
  weight G (extend v (bZ T) Y) = mu (deg G v) T.card * weight G (bz Y T) := by
 have hg := g7 (aI.mp ht).1
 have hv : v ∉ bZ T := fun h => dj G S v (hg h)
 have hz : (bz Y T v).card = 0 := by
  rw [jO hy ht,hy.rQ,card_empty,if_neg hv]
 unfold weight
 rw [← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _ (fun i =>
  mu (deg G i) (bz Y T i).card) (mem_univ v),hz,oE (he v),one_mul]
 have hx : (extend v (bZ T) Y v).card = T.card := by
  simp [extend,(aI.mp ht).2.card_eq]
 rw [hx]
 congr 1
 refine prod_congr rfl (fun i hi => ?_)
 rw [jO hy ht,extend,if_neg (mem_erase.mp hi).1]
 split
 ·rw [card_insert_of_notMem (hy.qQ i)]
 ·rw [Nat.add_zero]
def dH (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) :=
 mu (deg G v) T.card * ∏ i ∈ bZ T, 1/(q G S v i : ℝ)
lemma nQ (he : ag G) (hy : av G (S.erase v) Y) :
  ∑ B ∈ (ay G S v).powerset, weight G (extend v B Y) =
  ∑ T ∈ c2 G S v, dH G S v T * weight G (bz Y T) := by
 have hm (T : Finset (V × V)) (ht : T ∈ c2 G S v) :
   bZ T ∈ (ay G S v).powerset := mem_powerset.mpr (g7 (aI.mp ht).1)
 rw [← sum_fiberwise_of_maps_to hm]
 apply sum_congr rfl
 intro B hb
 have hB := mem_powerset.mp hb
 have hw (T : Finset (V × V)) (ht : T ∈ (c2 G S v).filter (fun T => bZ T = B)) :
   dH G S v T * weight G (bz Y T) =
    weight G (extend v B Y) * ∏ i ∈ B, 1/(q G S v i:ℝ) := by
  obtain ⟨ht1,rfl⟩ := mem_filter.mp ht
  rw [dH,k7 he hy ht1]
  ring
 have hp : 0 < ∏ i ∈ B, (q G S v i:ℝ) :=
  prod_pos fun _ hi => by exact_mod_cast q_pos (hB hi)
 rw [sum_congr rfl hw,sum_const,ma hB,nsmul_eq_mul,Nat.cast_prod,
  prod_div_distrib,prod_const_one]
 field_simp
end ab.aj
namespace ab.bm
open Real Finset
open scoped Classical
lemma rv {a b c A B C : ℝ}
  (hc : 0 ≤ c) (hC : 0 ≤ C) (h : c^2 = a^2+b^2) (h' : C^2 = A^2+B^2) :
  a*A+b*B ≤ c*C := by
 have hs : (a*A+b*B)^2 ≤ (c*C)^2 := by
  rw [mul_pow,h,h']
  linarith only [sq_nonneg (a*B-b*A)]
 nlinarith only [hs,mul_nonneg hc hC]
lemma qn {α : Type} {s : Finset α} {a b c : α → ℝ}
  (hs : 1 < s.card) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
  (hc : ∀ i ∈ s, 0 ≤ c i) (he : ∀ i ∈ s, (c i)^2 = (a i)^2+(b i)^2) :
  (∏ i ∈ s, a i)+(∏ i ∈ s, b i) ≤ ∏ i ∈ s, c i := by
 obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
 have hsub : ({x,y} : Finset α) ⊆ s := by
  intro i hi
  rcases mem_insert.mp hi with rfl|h
  ·exact hx
  ·rwa [mem_singleton.mp h]
 have hh := rv (hc x hx) (hc y hy) (he x hx) (he y hy)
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
end ab.bm
namespace ab.bm
open Real Finset
open scoped Classical
variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α} {g : α → ι}
def Valid (P : Finset (Finset α)) (g : α → ι) : Prop :=
 (∀ D ∈ P, Even D.card ∧ Set.InjOn g (↑D : Set α)) ∧
 ∀ D ∈ P, ∀ B ∈ P, D \ B ∈ P
def w6 (P : Finset (Finset α)) (U : Finset α) : Finset (Finset α) :=
 P.filter (fun D => D ⊆ U)
@[simp] lemma d8 : A ∈ w6 P U ↔ A ∈ P ∧ A ⊆ U := by simp [w6]
lemma Valid.shrink (h : Valid P g) (U : Finset α) : Valid (w6 P U) g := by
 constructor
 ·intro D hd
  exact h.1 D (d8.mp hd).1
 ·intro D hd B hb
  have hd' := d8.mp hd
  exact d8.mpr ⟨h.2 D hd'.1 B (d8.mp hb).1,sdiff_subset.trans hd'.2⟩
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
lemma si (g : α → ι) (U : Finset α) (w : α → ℝ) (i : ι) :
  loc g U w i ^ 2 = 1+∑ x ∈ U with g x = i, w x^2 := sq_sqrt (by positivity)
lemma xH (g : α → ι) (U : Finset α) (w : α → ℝ) (i : ι) : 1 ≤ loc g U w i := by
 have hh := si g U w i
 have hl : 0 ≤ ∑ x ∈ U with g x = i, w x^2 := by positivity
 have hi : 0 ≤ loc g U w i := sqrt_nonneg _
 nlinarith
def avoid (g : α → ι) (U A : Finset α) := U.filter fun x => g x ∉ A.image g
lemma A_lt {A U : Finset α} (ha : A ⊆ U) (hn : A.Nonempty) : U \ A ⊂ U := by
 refine ⟨sdiff_subset,?_⟩
 obtain ⟨x,hx⟩ := hn
 exact fun h => (mem_sdiff.mp (h (ha hx))).2 hx
lemma nd (g : α → ι) (U A : Finset α) : avoid g U A ⊆ U \ A := by
 intro x hx
 obtain ⟨h1,h2⟩ := mem_filter.mp hx
 exact mem_sdiff.mpr ⟨h1,fun h => h2 (mem_image_of_mem g h)⟩
end ab.bm
namespace ab.bm
open Real Finset
open scoped Classical
variable {α ι : Type} {U A : Finset α} {g : α → ι} {w : α → ℝ}
lemma ri {U V : Finset α} {i : ι} (h : ∀ x, g x = i → (x ∈ U ↔ x ∈ V)) :
  loc g U w i = loc g V w i := by
 have hh : (U.filter (fun x => g x = i)) = V.filter (fun x => g x = i) := by
  ext x
  by_cases hx : g x = i
  ·simp only [mem_filter,h x hx,hx]
  ·simp [hx]
 rw [loc,loc,hh]
lemma uw (hs : A ⊆ U) (hi : Set.InjOn g (↑A : Set α)) (w : α → ℝ)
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
 rw [si,si,h,sum_insert (by simp [hx])]
 ring
variable [Fintype ι]
def bound (g : α → ι) (U : Finset α) (w : α → ℝ) := ∏ i, loc g U w i
lemma u6 (g : α → ι) (U : Finset α) (w : α → ℝ) : 1 ≤ bound g U w := by
 simpa only [bound,prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : ι => (1:ℝ)) (g:=loc g U w)
  (fun _ _ => zero_le_one) (fun i _ => xH g U w i)
lemma rR (hs : A ⊆ U) (hi : Set.InjOn g (↑A : Set α)) (hn : 1 < A.card)
  (hw : ∀ x ∈ U, 0 ≤ w x) :
  bound g (U \ A) w + (∏ x ∈ A, w x)*bound g (avoid g U A) w ≤ bound g U w := by
 let I := A.image g
 have he (i : ι) (h : i ∈ Iᶜ) : loc g (U \ A) w i = loc g U w i := by
  apply ri
  intro x hx
  have hn : x ∉ A := fun h' => mem_compl.mp h (mem_image.mpr ⟨x,h',hx⟩)
  simp [hn]
 have hf (i : ι) (h : i ∈ Iᶜ) : loc g (avoid g U A) w i = loc g U w i := by
  apply ri
  intro x hx
  have hn : i ∉ A.image g := mem_compl.mp h
  simp only [avoid,mem_filter,hx,hn,not_false_eq_true,and_true]
 have h1 : (∏ i ∈ I, loc g (avoid g U A) w i) = 1 := by
  apply prod_eq_one
  intro i h
  have hh : loc g (avoid g U A) w i = loc g ∅ w i := by
   apply ri
   intro x hx
   simp only [avoid,mem_filter,hx,show i ∈ A.image g from h,not_true_eq_false,and_false,notMem_empty]
  rw [hh]; simp [loc]
 have hd := qn (a:=fun x => loc g (U \ A) w (g x)) (b:=w)
  (c:=fun x => loc g U w (g x)) hn (fun _ _ => sqrt_nonneg _) (fun i h => hw i (hs h))
  (fun _ _ => sqrt_nonneg _) (fun _ h => uw hs hi w h)
 unfold bound
 rw [← prod_mul_prod_compl I (loc g (U \ A) w),← prod_mul_prod_compl I (loc g (avoid g U A) w),
  ← prod_mul_prod_compl I (loc g U w),h1,one_mul,prod_congr rfl he,prod_congr rfl hf]
 rw [show I = A.image g from rfl,prod_image hi,prod_image hi,← add_mul]
 exact mul_le_mul_of_nonneg_right hd (prod_nonneg fun _ _ => sqrt_nonneg _)
end ab.bm
namespace ab.bm
open Real Finset
open scoped Classical
variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α}
 {g : α → ι} {w : α → ℝ}
lemma support (P : Finset (Finset α)) (U : Finset α) : ∀ D ∈ w6 P U, D ⊆ U :=
 fun _ hd => (d8.mp hd).2
lemma tD (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
  (ha : Atom P A) (hw : ∀ x ∈ U, 0 ≤ w x) :
  mass P w ≤ mass (w6 P (U \ A)) w + (∏ x ∈ A, w x)*mass (w6 P (avoid g U A)) w := by
 let T := P.filter fun D => A ⊆ D
 have hb : P \ T = w6 P (U \ A) := by
  ext D
  rw [mem_sdiff,d8]
  constructor
  ·rintro ⟨hd,ht⟩
   have hi := (ha.2.2 D hd).resolve_right fun h => ht (mem_filter.mpr ⟨hd,h⟩)
   exact ⟨hd,fun x hx => mem_sdiff.mpr ⟨hs D hd hx,disjoint_left.mp hi hx⟩⟩
  ·rintro ⟨hd,hu⟩
   refine ⟨hd,fun ht => ?_⟩
   obtain ⟨x,hx⟩ := ha.2.1
   exact (mem_sdiff.mp (hu ((mem_filter.mp ht).2 hx))).2 hx
 have hsub : T.image (fun D => D \ A) ⊆ w6 P (avoid g U A) := by
  intro B hB
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hB
  obtain ⟨hd,had⟩ := mem_filter.mp hd
  refine d8.mpr ⟨hp.2 D hd A ha.1,?_⟩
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
    prod_nonneg (fun x hx => hw x (hs _ (d8.mp hd).1 hx)))
lemma dc [Fintype ι] (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
  (hw : ∀ x ∈ U, 0 ≤ w x) : mass P w ≤ bound g U w := by
 induction U using Finset.strongInductionOn generalizing P with
 | _ U ih =>
  by_cases h : ∃ A ∈ P, A.Nonempty
  ·obtain ⟨A,ha⟩ := hp.atom h
   have hA := hs _ ha.1
   have h1 := A_lt hA ha.2.1
   have h2 : avoid g U A ⊂ U := ⟨(nd _ _ _).trans h1.1,fun h => h1.2 (h.trans (nd _ _ _))⟩
   refine (tD hp hs ha hw).trans (le_trans ?_
    (rR hA (hp.1 _ ha.1).2 (hp.size ha.1 ha.2.1) hw))
   apply add_le_add
   ·exact ih _ h1 (hp.shrink _) (support _ _) (fun x hx => hw x (h1.1 hx))
   ·exact mul_le_mul_of_nonneg_left
     (ih _ h2 (hp.shrink _) (support _ _) (fun x hx => hw x (h2.1 hx)))
     (prod_nonneg fun x hx => hw x (hA hx))
  ·refine le_trans ?_ (u6 _ _ _)
   have h0 : P ⊆ {∅} := by
    intro A ha
    exact mem_singleton.mpr (not_nonempty_iff_eq_empty.mp fun hn => h ⟨A,ha,hn⟩)
   have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun D => ∏ x ∈ D, w x) h0
    (by intro D hd _; rw [mem_singleton.mp hd,prod_empty]; norm_num)
   simpa [mass] using h1
end ab.bm
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {X Y : eI V} {T U : Finset (V × V)} {m : fJ V}
def aE (G : SimpleGraph V) (S : Finset V) (v : V) (m : fJ V) (T : Finset (V × V)) :=
 (du G (S.erase v)).filter fun Y => accepts (bz Y T) m
def bL (G : SimpleGraph V) (S : Finset V) (v : V) (m : fJ V) :=
 (c2 G S v).filter fun T => (aE G S v m T).Nonempty
@[simp] lemma aM : Y ∈ aE G S v m T ↔
  av G (S.erase v) Y ∧ bc (gy m) (bits Y ∪ T) := by
 simp only [aE,mem_filter,a7,d1,j2]
@[simp] lemma bk : T ∈ bL G S v m ↔
  T ∈ c2 G S v ∧ (aE G S v m T).Nonempty := by
 simp only [bL,mem_filter]
lemma m9 (hm : m ∈ aA G) (ht : T ∈ bL G S v m) : Even T.card := by
 obtain ⟨ht,⟨Y,hy⟩⟩ := bk.mp ht
 have hs := (aI.mp ht).1
 obtain ⟨hy,h⟩ := aM.mp hy
 have hb := fy (lK hy hs)
 rw [j2] at hb
 have he := fU (o3 hm) hb h
 rw [card_union_of_disjoint (kZ hy hs)] at he
 obtain ⟨a,ha⟩ := hy.even
 obtain ⟨b,hb'⟩ := he
 exact ⟨b-a,by omega⟩
lemma tL (ht : T ∈ bL G S v m) (hu : U ∈ bL G S v m) :
  T \ U ∈ bL G S v m := by
 obtain ⟨ht,⟨X,hx⟩⟩ := bk.mp ht
 obtain ⟨hu,⟨Y,hy⟩⟩ := bk.mp hu
 obtain ⟨ht,hi⟩ := aI.mp ht
 obtain ⟨hu,_⟩ := aI.mp hu
 obtain ⟨hx,hp⟩ := aM.mp hx
 obtain ⟨hy,hq⟩ := aM.mp hy
 refine bk.mpr ⟨aI.mpr ⟨sdiff_subset.trans ht,
  fun _ ha _ hb => hi (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1⟩,?_⟩
 refine ⟨fun i => X i \ Y i,aM.mpr ⟨hx.diff hy,?_⟩⟩
 have he : bits (fun i => X i \ Y i) ∪ (T \ U) = (bits X ∪ T) \ (bits Y ∪ U) := by
  ext ⟨i,j⟩
  have h1 : (i,j) ∈ bits X → (i,j) ∉ U := fun h => disjoint_left.mp (kZ hx hu) h
  have h2 : (i,j) ∈ bits Y → (i,j) ∉ T := fun h => disjoint_left.mp (kZ hy ht) h
  simp only [aQ,mem_sdiff,mem_union] at h1 h2 ⊢
  tauto
 rw [he]
 convert! hp.diff hq using 1
 ext x; simp only [mem_sdiff]
lemma valid (hm : m ∈ aA G) (S : Finset V) (v : V) :
  bm.Valid (bL G S v m) Prod.fst :=
 ⟨fun _ ht => ⟨m9 hm ht,(aI.mp (bk.mp ht).1).2⟩,
   fun _ ht _ hu => by
    convert! tL ht hu using 1
    ext x; simp only [mem_sdiff]⟩
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {X Y : eI V} {T U : Finset (V × V)} {m : fJ V}
lemma jG (X Y : eI V) :
  bits (aL X Y) = symmDiff (bits Y) (bits X) := by
 ext ⟨i,j⟩
 simp only [aQ,aL,mem_symmDiff]
lemma j0 {L : Type} [DecidableEq L] {A B : Finset L} {p : L → L}
  (ha : bc p A) (hb : bc p B) : bc p (symmDiff A B) := by
 intro x
 simp only [mem_symmDiff,ha x,hb x]
lemma oj (ht : T ∈ c2 G S v)
  (hx : X ∈ aE G S v m T) (hy : Y ∈ aE G S v m T) :
  aL X Y ∈ f5 G (S.erase v) m := by
 obtain ⟨hx,hp⟩ := aM.mp hx
 obtain ⟨hy,hq⟩ := aM.mp hy
 refine eM.mpr ⟨hx.aL hy,d1.mpr ?_⟩
 have ha : bits (aL X Y) = symmDiff (bits Y ∪ T) (bits X ∪ T) := by
  rw [jG]
  ext i
  have h1 : i ∈ bits X → i ∉ T := fun h => disjoint_left.mp (kZ hx (aI.mp ht).1) h
  have h2 : i ∈ bits Y → i ∉ T := fun h => disjoint_left.mp (kZ hy (aI.mp ht).1) h
  simp only [mem_symmDiff,mem_union]
  tauto
 rw [ha]
 exact j0 hq hp
lemma oY (ht : T ∈ c2 G S v)
  (hx : X ∈ aE G S v m T) (hy : Y ∈ f5 G (S.erase v) m) :
  aL X Y ∈ aE G S v m T := by
 obtain ⟨hx,hp⟩ := aM.mp hx
 obtain ⟨hy,hq⟩ := eM.mp hy
 refine aM.mpr ⟨hx.aL hy,?_⟩
 have ha : bits (aL X Y) ∪ T = symmDiff (bits Y) (bits X ∪ T) := by
  rw [jG]
  ext i
  have h2 : i ∈ bits Y → i ∉ T := fun h => disjoint_left.mp (kZ hy (aI.mp ht).1) h
  simp only [mem_symmDiff,mem_union]
  tauto
 rw [ha]
 exact j0 (d1.mp hq) hp
lemma oV (ht : T ∈ bL G S v m) :
  ((aE G S v m T).card:ℝ) = cm G (S.erase v) m := by
 obtain ⟨ht,⟨X,hx⟩⟩ := bk.mp ht
 have he : (aE G S v m T).card = (f5 G (S.erase v) m).card :=
  card_bij' (fun Y _ => aL X Y) (fun Y _ => aL X Y)
   (fun _ hy => oj ht hx hy) (fun _ hy => oY ht hx hy)
   (fun _ _ => dM _ _) (fun _ _ => dM _ _)
 rw [he,cm]
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {T : Finset (V × V)} {m : fJ V}
def bR (G : SimpleGraph V) (S : Finset V) (v : V) (m : fJ V) :=
 ∑ T ∈ bL G S v m, dH G S v T
lemma oU (he : ag G) (ht : T ∈ c2 G S v) :
  (aA G).card * ∑ Y ∈ du G (S.erase v), weight G (bz Y T) =
  ∑ m ∈ aA G, ((aE G S v m T).card:ℝ) := by
 have h (Y : eI V) (hy : Y ∈ du G (S.erase v)) :
   (aA G).card*weight G (bz Y T) =
     ∑ m ∈ aA G, if accepts (bz Y T) m then (1:ℝ) else 0 := by
  rw [← sum_filter,jR,sum_const,nsmul_eq_mul,mul_one,
   nm he (lK (a7.mp hy) (aI.mp ht).1)]
 rw [mul_sum,sum_congr rfl h,sum_comm]
 refine sum_congr rfl fun m _ => ?_
 rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
lemma uV (G : SimpleGraph V) (S : Finset V) (v : V) (m : fJ V) :
  ∑ T ∈ c2 G S v, dH G S v T * ((aE G S v m T).card:ℝ) =
  cm G (S.erase v) m * bR G S v m := by
 rw [bR,mul_sum]
 calc
  _ = ∑ T ∈ bL G S v m, dH G S v T * ((aE G S v m T).card:ℝ) := by
   symm
   apply sum_subset (filter_subset _ _)
   intro T ht hn
   have h0 : ¬(aE G S v m T).Nonempty :=
    fun h => hn (bk.mpr ⟨ht,h⟩)
   simp [not_nonempty_iff_eq_empty.mp h0]
  _ = _ := sum_congr rfl fun T ht => by rw [oV ht,mul_comm]
lemma uo (he : ag G) (S : Finset V) (v : V) :
  total G S = ∑ m ∈ aA G, cm G (S.erase v) m * bR G S v m := by
 have h (Y : eI V) (hy : Y ∈ du G (S.erase v)) := nQ he (a7.mp hy)
 rw [weights he,qr G S v,sum_congr rfl h,sum_comm,mul_sum]
 have hw (T : Finset (V × V)) (ht : T ∈ c2 G S v) :
   (aA G).card * (∑ Y ∈ du G (S.erase v), dH G S v T*weight G (bz Y T)) =
   ∑ m ∈ aA G, dH G S v T*((aE G S v m T).card:ℝ) := by
  rw [← mul_sum,mul_left_comm,oU he ht,← mul_sum]
 rw [sum_congr rfl hw,sum_comm]
 exact sum_congr rfl fun m _ => uV G S v m
lemma nv (ht : T ∈ c2 G S v) : T.card ≤ deg G v := by
 obtain ⟨hu,hi⟩ := aI.mp ht
 rw [← hi.card_eq]
 exact (card_le_card (g7 hu)).trans (size_le G S v)
end ab.aj
namespace ab.an
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {S F A : Finset V} {x y : V}
def ks (F : Finset V) (p : V → V) := F.filter fun x => p x ∉ F
def cz (F : Finset V) (p : V → V) := ((ks F p).card:ℝ)
omit [Fintype V] in
lemma rE (F : Finset V) (p : V → V) : 0 ≤ cz F p := by
 unfold cz; positivity
lemma om (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
  ((S.card:ℝ)-1) * ∑ p ∈ all S, (if p x = y then (1:ℝ) else 0) = (all S).card := by
 have hs : ({x,y} : Finset V) ⊆ S := by
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl <;> assumption
 have h0 := card_le_card hs
 rw [card_pair hne] at h0
 rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,m7 hx hy hne,dm,dm,
  card_sdiff_of_subset hs,card_pair hne]
 generalize S.card = n at h0 ⊢
 obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
 rw [c6,Nat.add_sub_cancel]
 push_cast
 ring
lemma kl (hf : F ⊆ S) :
  ((S.card:ℝ)-1) * ∑ p ∈ all S, cz F p =
    F.card*((S.card:ℝ)-F.card)*(all S).card := by
 have he (p : V → V) (hp : p ∈ all S) :
   cz F p = ∑ x ∈ F, ∑ y ∈ S \ F, if p x = y then (1:ℝ) else 0 := by
  calc
   _ = ∑ x ∈ F, if p x ∉ F then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
   _ = _ := by
    apply sum_congr rfl
    intro x hx
    rw [sum_ite_eq]
    simp [(cH.mp hp).dY (hf hx)]
 rw [sum_congr rfl he,sum_comm,mul_sum]
 have hz (x : V) (hx : x ∈ F) :
   ((S.card:ℝ)-1) * (∑ p ∈ all S, ∑ y ∈ S \ F, if p x = y then (1:ℝ) else 0) =
     ((S.card:ℝ)-F.card)*(all S).card := by
  rw [sum_comm,mul_sum]
  have hi (y : V) (hy : y ∈ S \ F) :=
   om (hf hx) (mem_sdiff.mp hy).1 (fun h => (mem_sdiff.mp hy).2 (h ▸ hx))
  rw [sum_congr rfl hi,sum_const,nsmul_eq_mul,card_sdiff_of_subset hf,Nat.cast_sub (card_le_card hf)]
 rw [sum_congr rfl hz,sum_const,nsmul_eq_mul,mul_assoc]
lemma oD (ha : A ⊆ S) (hf : F ⊆ S \ A) :
  (((S \ A).card:ℝ)-1) * ∑ p ∈ keep S A, cz F p =
    F.card*(((S \ A).card:ℝ)-F.card)*(keep S A).card := by
 have h (p q : V → V) : cz F (join A p q) = cz F q := by
  unfold cz ks
  congr 2
  refine filter_congr fun x hx => ?_
  rw [join,if_neg (mem_sdiff.mp (hf hx)).2]
 rw [p6 ha,sum_product,jv ha]
 simp only [h,sum_const,nsmul_eq_mul,Nat.cast_mul]
 linear_combination (↑(all A).card : ℝ)*kl hf
end ab.an
namespace ab.an
open Real Finset
open scoped Classical
def z (d q : ℕ) : ℝ := ((d:ℝ)-q)/(q*(d-1:ℝ))
lemma z_nn {d q : ℕ} (h : q ≤ d) (hq : 1 ≤ q) : 0 ≤ z d q := by
 have h1 : (q:ℝ) ≤ d := by exact_mod_cast h
 have h2 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
 exact div_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))
lemma lk {d a q : ℝ} (hq : 1 ≤ q) (ha : 1 < a) (hd : a ≤ d) :
  (a-q)/(a-1) ≤ (d-q)/(d-1) := by
 rw [div_le_div_iff₀ (by linarith) (by linarith)]
 linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hd)]
variable {V : Type} [Fintype V] {S F A : Finset V}
lemma conditional (ha : A ⊆ S) (hf : F ⊆ S \ A) (hq : F.Nonempty) :
  ∑ p ∈ keep S A, cz F p ≤ (keep S A).card * (F.card:ℝ)^2*z S.card F.card := by
 rcases (keep S A).eq_empty_or_nonempty with h|⟨p,hp⟩
 ·simp [h]
 obtain ⟨hp,hs⟩ := gf.mp hp
 have h1 := fU hp sdiff_subset (hp.k8.diff hs)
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
   linarith only [oD ha hf]
  _ ≤ ((keep S A).card:ℝ)*F.card*(((S.card:ℝ)-F.card)/((S.card:ℝ)-1)) :=
   mul_le_mul_of_nonneg_left (lk h5 h6 h7) (by positivity)
  _ = _ := by unfold z; field_simp
end ab.an
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
 {T : Finset (V × V)} {m : fJ V}
def nB (G : SimpleGraph V) (S : Finset V) (v : V) (m : fJ V) :=
 (slots G S v).filter (fun x => m x.1 x.2 ∉ free G S v x.1)
lemma tR (h : i ∈ ay G S v) (m : fJ V) :
  bs (nB G S v m) i = ks (free G S v i) (m i) := by
 ext j
 simp only [bV,nB,mem_filter,de,h,true_and,ks]
lemma vF (G : SimpleGraph V) (S : Finset V) (v : V) (m : fJ V) :
  nB G S v m ⊆ slots G S v := filter_subset _ _
lemma ml (hm : m ∈ aA G) (ht : T ∈ bL G S v m) :
  T ⊆ nB G S v m := by
 obtain ⟨ht,⟨X,hx⟩⟩ := bk.mp ht
 obtain ⟨hu,hi⟩ := aI.mp ht
 obtain ⟨hx,hp⟩ := aM.mp hx
 rintro ⟨i,j⟩ hij
 have he := hu hij
 have h1 := (de.mp he).2
 have hn : m i j ≠ j := ((ee.mp hm i).move _).mpr (kL _ _ _ _ h1)
 refine mem_filter.mpr ⟨he,fun h => ?_⟩
 have hh : (i,m i j) ∈ bits X ∪ T := (hp (i,j)).mpr (mem_union_right _ hij)
 rcases mem_union.mp hh with h2|h2
 ·exact (mem_sdiff.mp h).2 (hx.sub i (aQ.mp h2))
 ·exact hn (congrArg Prod.snd (hi h2 hij rfl))
def values (G : SimpleGraph V) (S : Finset V) (v : V) (t : ℝ) (x : V × V) :=
 t / (q G S v x.1:ℝ)
def m6 (G : SimpleGraph V) (S : Finset V) (v i : V) (p : V → V) (t : ℝ) :=
 √(1+cz (free G S v i) p*(t/q G S v i)^2)
lemma vQ (h : i ∈ ay G S v) (m : fJ V) (t : ℝ) :
  bm.loc Prod.fst (nB G S v m) (values G S v t) i = m6 G S v i (m i) t := by
 have h1 (x : V × V) (hx : x ∈ (nB G S v m).filter (fun x => x.1=i)) :
   values G S v t x ^ 2 = (t/q G S v i)^2 := by
  rw [values,(mem_filter.mp hx).2]
 rw [bm.loc,sum_congr rfl h1,sum_const,nsmul_eq_mul,mN,tR h,m6,cz]
lemma xi (h : i ∉ ay G S v) (m : fJ V) (w : V × V → ℝ) :
  bm.loc Prod.fst (nB G S v m) w i = 1 := by
 have hx : (nB G S v m).filter (fun x => x.1 = i) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ hu
  obtain ⟨hu,ha⟩ := mem_filter.mp hu
  change a = i at ha
  subst a
  exact h (de.mp (vF _ _ _ _ hu)).1
 rw [bm.loc,hx,sum_empty,add_zero,sqrt_one]
lemma ld (hm : m ∈ aA G) (S : Finset V) (v : V) {t : ℝ} (ht : 0 ≤ t) :
  bm.mass (bL G S v m) (values G S v t) ≤
  ∏ i ∈ ay G S v, m6 G S v i (m i) t := by
 refine (bm.dc (valid hm S v) (fun _ h => ml hm h)
  (show ∀ x ∈ nB G S v m, 0 ≤ values G S v t x from fun _ _ => by unfold values; positivity)).trans_eq ?_
 rw [bm.bound,← prod_subset (subset_univ (ay G S v)) (fun i _ hi => xi hi m (values G S v t))]
 exact prod_congr rfl fun _ hi => vQ hi _ _
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
 {m : fJ V}
def lf (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) (x : ℝ) :=
 (∏ i ∈ bZ T, 1/(q G S v i:ℝ)) * (sin x^(deg G v-T.card)*|cos x|^T.card)
def ct (G : SimpleGraph V) (S : Finset V) (v : V) (m : fJ V) (x : ℝ) :=
 ∑ T ∈ bL G S v m, lf G S v T x
lemma m5 (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) :
  Continuous (lf G S v T) := by unfold lf; fun_prop
lemma g0 (G : SimpleGraph V) (S : Finset V) (v : V) (m : fJ V) :
  Continuous (ct G S v m) :=
 continuous_finsetSum _ fun _ _ => m5 _ _ _ _
lemma kF (he : ag G) (hm : m ∈ aA G) (S : Finset V) (v : V) :
  Angle.mean (ct G S v m) = Angle.H (deg G v)*bR G S v m := by
 unfold ct
 rw [Angle.iO _ _ (fun _ => m5 _ _ _ _),bR,mul_sum]
 refine sum_congr rfl fun T ht => ?_
 have h := ph (he v) (m9 hm ht) (nv (bk.mp ht).1)
 unfold lf dH
 rw [Angle.cD,← h]
 ring
def slope (x : ℝ) := |cos x|/sin x
lemma um {x : ℝ} (hx : x ∈ Set.Ioo 0 π) : 0 ≤ slope x :=
 div_nonneg (abs_nonneg _) (sin_pos_of_mem_Ioo hx).le
lemma uz (G : SimpleGraph V) (S : Finset V) (v : V) (m : fJ V) {x : ℝ}
  (hx : x ∈ Set.Ioo 0 π) :
  ct G S v m x = sin x ^ deg G v *
   bm.mass (bL G S v m) (values G S v (slope x)) := by
 have hp := sin_pos_of_mem_Ioo hx
 rw [ct,bm.mass,mul_sum]
 refine sum_congr rfl fun T ht => ?_
 have hu := (bk.mp ht).1
 have hi := (aI.mp hu).2
 have hw : (∏ p ∈ T, values G S v (slope x) p) =
   (slope x)^T.card * ∏ i ∈ bZ T, 1/(q G S v i:ℝ) := by
  rw [bZ,prod_image (show Set.InjOn Prod.fst (↑T : Set (V × V)) from hi),
   ← prod_const,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by rw [values,mul_one_div]
 rw [hw,lf,slope,div_pow,show sin x^(deg G v-T.card)=sin x^deg G v/sin x^T.card by
  rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (nv hu)]]
 ring
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
lemma pI {V W : Type} [Fintype V] (N : Finset V) (P : V → Finset W)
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
  (hb : ∀ Y ∈ du G (S.erase v), ∀ x ∈ Set.Ioo 0 π,
    ∑ m ∈ used G Y, ct G S v m x ≤ (used G Y).card*K x) :
  Angle.H (deg G v)*F G S ≤ F G (S.erase v)*Angle.mean K := by
 have h (Y : eI V) (hy : Y ∈ du G (S.erase v)) :
   ∑ m ∈ used G Y, Angle.H (deg G v)*bR G S v m ≤
    ∑ _m ∈ used G Y, Angle.mean K := by
  have hc : Continuous (fun x => ∑ m ∈ used G Y, ct G S v m x) :=
   continuous_finsetSum _ fun _ _ => g0 _ _ _ _
  have hi := Angle.cL hc (by fun_prop) (hb Y hy)
  rw [Angle.iO _ _ (fun _ => g0 _ _ _ _),Angle.cD] at hi
  have hf (m : fJ V) (hm : m ∈ used G Y) := kF he (lx.mp hm).1 S v
  rw [sum_congr rfl hf] at hi
  rw [sum_const,nsmul_eq_mul]
  exact hi
 have hl := sum_le_sum h
 rw [← eh G (S.erase v) (fun m => Angle.H (deg G v)*bR G S v m),
  ← eh G (S.erase v) (fun _ => Angle.mean K)] at hl
 have h1 (m : fJ V) : cm G (S.erase v) m * (Angle.H (deg G v) * bR G S v m) =
   Angle.H (deg G v)*(cm G (S.erase v) m*bR G S v m) := by ring
 simp_rw [h1] at hl
 rw [← mul_sum,← uo he,← sum_mul] at hl
 rw [F,F,← mul_div_assoc,div_mul_eq_mul_div]
 exact div_le_div_of_nonneg_right hl (by positivity)
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
lemma rt {A : Type} {P : Finset A} {f : A → ℝ} {b : ℝ} (hb : 0 < b)
  (hh : ∑ x ∈ P, (f x)^2 ≤ P.card*b^2) : ∑ x ∈ P, f x ≤ P.card*b := by
 have hl : ∑ x ∈ P, 2*b*f x ≤ ∑ x ∈ P, ((f x)^2+b^2) :=
  sum_le_sum (fun x _ => by linarith only [sq_nonneg (f x-b)])
 rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hl
 apply le_of_mul_le_mul_left _ hb
 linarith only [hh,hl]
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
 {Y : eI V} {x : ℝ}
def bq (G : SimpleGraph V) (S : Finset V) (v i : V) :=
 an.z (deg G i) (q G S v i)
def vW (G : SimpleGraph V) (S : Finset V) (v i : V) (x : ℝ) (p : V → V) :=
 sin x * m6 G S v i p (slope x)
lemma xm (G : SimpleGraph V) (S : Finset V) (v i : V) (hx : x ∈ Set.Ioo 0 π)
  (p : V → V) : 0 ≤ vW G S v i x p :=
 mul_nonneg (sin_pos_of_mem_Ioo hx).le (sqrt_nonneg _)
lemma dI (h : i ∈ ay G S v) : 0 ≤ bq G S v i :=
 an.z_nn (q_le _ _ _ _) (q_pos h)
lemma xq (G : SimpleGraph V) (S : Finset V) (v i : V) (hx : x ∈ Set.Ioo 0 π)
  (p : V → V) :
  vW G S v i x p ^ 2 =
   sin x^2 + cz (free G S v i) p * (cos x/q G S v i)^2 := by
 have hp := sin_pos_of_mem_Ioo hx
 have hh := rE (free G S v i) p
 rw [vW,mul_pow,m6,sq_sqrt (by positivity),slope,div_pow,div_pow,sq_abs,div_pow]
 field_simp
lemma lj (hy : av G (S.erase v) Y) (i : V) :
  free G S v i ⊆ dE G i \ Y i := by
 intro j hj
 obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
 exact mem_sdiff.mpr ⟨h1,fun h => h2 (hy.sub i h)⟩
lemma n1 (hy : av G (S.erase v) Y) (h : i ∈ ay G S v) :
  ∑ p ∈ keep (dE G i) (Y i), cz (free G S v i) p ≤
   (keep (dE G i) (Y i)).card * (q G S v i:ℝ)^2*bq G S v i :=
 conditional (hy.il i) (lj hy i) ⟨v,uq h⟩
lemma pZ (hy : av G (S.erase v) Y) (h : i ∈ ay G S v)
  (hx : x ∈ Set.Ioo 0 π) :
  ∑ p ∈ keep (dE G i) (Y i), vW G S v i x p ≤
   (keep (dE G i) (Y i)).card * Angle.rad (bq G S v i) x := by
 have hz := dI h
 have hp := sin_pos_of_mem_Ioo hx
 have hq : 0 < (q G S v i : ℝ) := by exact_mod_cast q_pos h
 apply rt (by unfold Angle.rad; positivity)
 simp_rw [xq _ _ _ _ hx]
 rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,Angle.rad,sq_sqrt (by positivity)]
 have hm := mul_le_mul_of_nonneg_right (n1 hy h) (sq_nonneg (cos x/q G S v i))
 field_simp at hm ⊢
 linarith only [hm]
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {v : V} {m : fJ V} {x : ℝ}
def gE (G : SimpleGraph V) (S : Finset V) (v : V) (g : V → ℝ → ℝ) (x : ℝ) :=
 sin x^(deg G v-size G S v) * ∏ i ∈ ay G S v, g i x
lemma qe (hm : m ∈ aA G) (S : Finset V) (v : V) (hx : x ∈ Set.Ioo 0 π) :
  ct G S v m x ≤ sin x^(deg G v-size G S v) *
   ∏ i ∈ ay G S v, vW G S v i x (m i) := by
 have hp := sin_pos_of_mem_Ioo hx
 rw [uz _ _ _ _ hx]
 refine (mul_le_mul_of_nonneg_left (ld hm S v (um hx))
  (pow_nonneg hp.le _)).trans_eq ?_
 simp only [vW]
 rw [prod_mul_distrib,prod_const,← mul_assoc,← pow_add,show (ay G S v).card=size G S v from rfl,
  Nat.sub_add_cancel (size_le G S v)]
lemma n4 (he : ag G) {g : V → ℝ → ℝ}
  (hc : ∀ i ∈ ay G S v, Continuous (g i))
  (hb : ∀ Y, av G (S.erase v) Y → ∀ i ∈ ay G S v, ∀ x ∈ Set.Ioo 0 π,
    ∑ p ∈ keep (dE G i) (Y i), vW G S v i x p ≤
     (keep (dE G i) (Y i)).card * g i x) :
  Angle.H (deg G v)*F G S ≤ F G (S.erase v)*Angle.mean (gE G S v g) := by
 refine integrate he (Continuous.mul (by fun_prop) (continuous_finsetProd _ hc)) ?_
 intro Y hy x hx
 have hv := a7.mp hy
 have hp := sin_pos_of_mem_Ioo hx
 let c := sin x^(deg G v-size G S v)
 calc
  _ ≤ ∑ m ∈ used G Y, c*∏ i ∈ ay G S v, vW G S v i x (m i) :=
   sum_le_sum (fun m hm => qe (lx.mp hm).1 S v hx)
  _ = c*∑ m ∈ used G Y, ∏ i ∈ ay G S v, vW G S v i x (m i) := by rw [mul_sum]
  _ ≤ c*((used G Y).card*∏ i ∈ ay G S v, g i x) := by
   apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le _)
   exact pI _ (fun i => keep (dE G i) (Y i)) (fun i => vW G S v i x)
    (fun i => g i x) (fun i _ p _ => xm _ _ _ _ hx p) (fun i hi => hb Y hv i hi x hx)
  _ = _ := by rw [gE]; exact mul_left_comm _ _ _
lemma basic (he : ag G) (S : Finset V) (v : V) :
  Angle.H (deg G v)*F G S ≤ F G (S.erase v)*
   Angle.mean (gE G S v (fun i => Angle.rad (bq G S v i))) :=
 n4 he (fun _ _ => Angle.qB _) (fun _ hy _ hi _ hx => pZ hy hi hx)
end ab.aj
namespace ab.Angle
open Real Finset
open scoped Classical
variable {ι : Type} {N : Finset ι} {z : ι → ℝ} {p : ℝ}
lemma uX (hp : 0 < p) (hz : ∀ i ∈ N, 0 < z i)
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
lemma rD {w : ℝ} {a M : ι → ℝ} (hn : N.Nonempty)
  (hw : 0 < w) (ha : ∀ i ∈ N, 0 < a i) (hm : ∀ i ∈ N, 0 < M i) :
  (N.card:ℝ)*((w*∏ i ∈ N, a i)/exp ((∑ i ∈ N, log (M i))/N.card)) ≤
  ∑ i ∈ N, (w*a i^N.card)/(M i) := by
 have ht : 0 < (N.card:ℝ) := by exact_mod_cast card_pos.mpr hn
 have hp := prod_pos ha
 refine uX (by positivity) (fun i hi => div_pos (mul_pos hw (pow_pos (ha i hi) _)) (hm _ hi)) ?_
 have h (i : ι) (hi : i ∈ N) :
   log (w*a i^N.card/M i) = log w+(N.card:ℝ)*log (a i)-log (M i) := by
  rw [log_div (mul_pos hw (pow_pos (ha i hi) _)).ne' (hm i hi).ne',
   log_mul hw.ne' (pow_pos (ha i hi) _).ne',log_pow]
 rw [log_div (by positivity) (by positivity),log_exp,log_mul hw.ne' hp.ne',
  log_prod (fun i hi => (ha i hi).ne'),sum_congr rfl h,sum_sub_distrib,
  sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
 field_simp
lemma qx {f : ℝ → ℝ} (c : ℝ) :
  mean (fun x => f x / c) = mean f / c := by
 simp only [div_eq_inv_mul,cD]
lemma holder {w : ℝ → ℝ} {f : ι → ℝ → ℝ} (hn : N.Nonempty)
  (hc : Continuous w) (hw : ∀ x ∈ Set.Ioo 0 π, 0 < w x)
  (hf : ∀ i, Continuous (f i))
  (hp : ∀ i ∈ N, ∀ x ∈ Set.Ioo 0 π, 0 < f i x)
  (hm : ∀ i ∈ N, 0 < pX w (f i) N.card) :
  mean (fun x => w x * ∏ i ∈ N, f i x) ≤
   exp ((∑ i ∈ N, log (pX w (f i) N.card))/N.card) := by
 let M (i : ι) := pX w (f i) N.card
 let b := exp ((∑ i ∈ N, log (M i))/N.card)
 have hb : 0 < b := exp_pos _
 have ht : 0 < (N.card:ℝ) := by exact_mod_cast card_pos.mpr hn
 have hh (i : ι) :
   Continuous (fun x => w x*(f i x)^N.card / M i) :=
  (hc.mul ((hf i).pow _)).div_const _
 have hu : Continuous (fun x => (N.card:ℝ)*((w x*∏ i ∈ N, f i x)/b)) :=
  continuous_const.mul ((hc.mul (continuous_finsetProd _ (fun i _ => hf i))).div_const _)
 have h := cL hu (continuous_finsetSum _ (fun i _ => hh i))
  (fun x hx => rD hn (hw x hx) (fun i hi => hp i hi x hx) hm)
 rw [cD,qx,iO _ _ hh] at h
 have h1 (i : ι) (hi : i ∈ N) : mean (fun x => w x*(f i x)^N.card/M i) = 1 := by
  rw [qx]
  exact div_self (hm i hi).ne'
 rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one] at h
 exact (div_le_one hb).mp (le_of_mul_le_mul_left (by simpa only [mul_one] using h) ht)
end ab.Angle
namespace ab.aj
open Real Finset an
open scoped Classical
open ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S N : Finset V} {v i : V}
lemma oy (he : ag G) {L : ℝ}
  (h : H (deg G v)*F G S ≤ F G (S.erase v)*L) :
  b8 G S v + log (H (deg G v)) ≤ log L := by
 have h1 := b9 (deg G v)
 have h2 := kN he S
 have h3 := kN he (S.erase v)
 have h4 := pos_of_mul_pos_right ((mul_pos h1 h2).trans_le h) h3.le
 have hh := log_le_log (mul_pos h1 h2) h
 rw [log_mul h1.ne' h2.ne',log_mul h3.ne' h4.ne'] at hh
 rw [b8]
 linarith only [hh]
lemma f4 (he : ag G) (hi : i ∈ ay G S v)
  (hf : Full G S i) : bq G S v i = 1 := by
 have h1 := ve hi
 have h2 := size_pos hi
 unfold Full at hf
 obtain ⟨k,hk⟩ := he i
 have h3 : q G S v i = 1 := by omega
 have hp : 1 < (deg G i:ℝ) := by exact_mod_cast (by omega : 1 < deg G i)
 rw [bq,h3,an.z,Nat.cast_one,one_mul,div_self (by linarith)]
lemma iv {a : ℕ} (hi : i ∈ ay G S v) (hd : deg G i = a+1) :
  bq G S v i = Open.Z (a:ℝ) (size G S i) := by
 have h : (q G S v i:ℝ)+size G S i = (a:ℝ)+1+1 := by
  exact_mod_cast (ve hi).trans (congrArg Nat.succ hd)
 rw [bq,hd,an.z,Open.Z,Nat.cast_succ,
  show (q G S v i:ℝ) = a+2-size G S i by linarith,
  show (a:ℝ)+1-(a+2-size G S i) = size G S i-1 by ring,add_sub_cancel_right,mul_comm]
lemma fC (he : ag G) (hs : N ⊆ ay G S v)
  (hf : ∀ i ∈ ay G S v, i ∉ N → Full G S i) :
  H (deg G v)*F G S ≤ F G (S.erase v)*
   mean (fun x => sin x^(deg G v-size G S v)*∏ i ∈ N, rad (bq G S v i) x) := by
 refine (basic he S v).trans_eq ?_
 congr 2
 funext x
 rw [gE]
 congr 1
 symm
 refine prod_subset hs (fun i hi hn => ?_)
 rw [f4 he hi (hf i hi hn),rad,one_mul,sin_sq_add_cos_sq,sqrt_one]
lemma qf (he : ag G) (hs : N ⊆ ay G S v)
  (hf : ∀ i ∈ ay G S v, i ∉ N → Full G S i) (hn : N.Nonempty) :
  b8 G S v + log (H (deg G v)) ≤
   (∑ i ∈ N, log (bH (deg G v-size G S v+N.card) N.card (bq G S v i))) / N.card := by
 let w := fun x : ℝ => sin x^(deg G v-size G S v)
 let f := fun i => rad (bq G S v i)
 have hid (i : V) : pX w (f i) N.card =
   bH (deg G v-size G S v+N.card) N.card (bq G S v i) := by
  unfold pX bH kernel
  rw [Nat.add_sub_cancel]
  rfl
 have hh := holder (w:=w) (f:=f) hn (by unfold w; fun_prop)
  (fun _ hx => pow_pos (sin_pos_of_mem_Ioo hx) _) (fun _ => qB _)
  (fun _ hi x hx => (sin_pos_of_mem_Ioo hx).trans_le (q5 (dI (hs hi)) x))
  (fun i hi => by rw [hid]; exact fN (by omega) (dI (hs hi)))
 simp_rw [hid] at hh
 have hu := oy he ((fC he hs hf).trans
  (mul_le_mul_of_nonneg_left hh (kN he _).le))
 rwa [log_exp] at hu
lemma mm (he : ag G) (h : Full G S v)
  (hf : ∀ i ∈ ay G S v, Full G S i) : b8 G S v + log (H (deg G v)) ≤ 0 := by
 have h1 := oy he (fC (N:=∅) he (empty_subset _) (fun i hi _ => hf i hi))
 simpa only [show size G S v = deg G v from h,Nat.sub_self,pow_zero,prod_empty,one_mul,
  g4,log_one] using h1
end ab.aj
namespace ab.Angle
open Real Finset
open scoped Classical
open al
lemma vv (k : ℕ) :
  2*log (H (k+1)) ≤ log (H k)+log (H (k+2)) := by
 have h := tZ (tu continuous_sin (fun _ => le_rfl)) k
 simpa only [pX,one,one_mul,H] using h
lemma tO {u : ℕ → ℝ} (hc : ∀ j, 2*u (j+1) ≤ u j+u (j+2))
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
lemma uM {d n : ℕ} (hd : 4 ≤ d) (he : Even d) (hn : 1 ≤ n) (hu : n < d) :
  log (H (d-n)) - log (H d) < n*beta (d-2) := by
 let u := fun j : ℕ => log (H j)-log (H d)-((d:ℝ)-j)*beta (d-2)
 have hc (j : ℕ) : 2*u (j+1) ≤ u j+u (j+2) := by
  unfold u
  push_cast
  linarith only [vv j]
 have h1 : log (H 1) = -2 * (log (π/2)/2) := by
  rw [w2,log_div (by norm_num) pi_pos.ne',log_div pi_pos.ne' (by norm_num)]
  ring
 have ha : u 1 < 0 := by
  dsimp only [u]
  rw [h1,Nat.cast_one,← _root_.ab.aq.jJ he]
  exact sub_neg.mpr (w8 hd he).jx
 have hh := tO hc ha (show u d ≤ 0 by simp [u])
  (by omega : 1 ≤ d-n) (by omega)
 unfold u at hh
 rw [Nat.cast_sub hu.le,sub_sub_cancel] at hh
 exact sub_neg.mp hh
end ab.Angle
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
lemma nL (h : ¬Full G S v) : size G S v < deg G v :=
 lt_of_le_of_ne (size_le _ _ _) h
lemma cR (he : ag G) (hi : i ∈ ay G S v) : 2 ≤ deg G i := by
 have h := size_pos hi
 have h1 := size_le G S i
 obtain ⟨k,hk⟩ := he i
 omega
lemma k5 (h : Full G S i) : coeff G S i = beta (deg G i) := by
 unfold Full at h
 rw [coeff,kK,if_pos h]
lemma rn (h : ¬Full G S i) :
  coeff G S i = Open.step (↑(deg G i-1:ℕ)) (size G S i) := by
 unfold Full at h
 rw [coeff,kK,if_neg h]
lemma pY {d n : ℕ} : bH d n 1 = H (d-n) := by
 unfold bH H
 congr 1
 funext x
 simp only [ab.Angle.kernel,one_mul,sin_sq_add_cos_sq,sqrt_one,one_pow,mul_one]
def aW (G : SimpleGraph V) (S : Finset V) (v i : V) :=
 log (bH (deg G v) (size G S v) (bq G S v i)/H (deg G v))/size G S v
lemma j5 (he : ag G) (hv : ¬Full G S v) (hi : i ∈ ay G S v)
  (hf : Full G S i) (hd : size G S i ≤ size G S v) :
  aW G S v i < coeff G S i := by
 have h1 := cR he hi
 have h2 := nL hv
 have h3 := he v
 have h4 := he i
 have hl : deg G i ≤ deg G v-2 ∧ 4 ≤ deg G v := by
  obtain ⟨a,ha⟩ := h3
  obtain ⟨b,hb⟩ := h4
  unfold Full at hf
  omega
 have hn : 1 ≤ size G S v := by unfold Full at hf; omega
 have hp : 0 < (size G S v:ℝ) := by exact_mod_cast hn
 have hh := np h1 hl.1 h4 (eH hl.2 h3).2
 rw [aW,f4 he hi hf,pY,
  log_div (b9 _).ne' (b9 _).ne',k5 hf,div_lt_iff₀ hp]
 linarith only [uM hl.2 h3 hn h2,mul_le_mul_of_nonneg_left hh hp.le]
lemma d6 (he : ag G) (hv : ¬Full G S v) (hi : i ∈ ay G S v)
  (hd : size G S i ≤ size G S v) :
  let b := term ar (deg G v) (size G S v)/size G S v + coeff G S i
  aW G S v i ≤ b ∧ (2 ≤ size G S v → aW G S v i < b) := by
 have h1 := cR he hi
 have h2 := nL hv
 have h3 := size_pos hi
 have h4 : size G S v ≤ deg G v-1 := by omega
 dsimp only
 have hv' : size G S v ≠ deg G v := hv
 rw [term,if_neg hv']
 by_cases hf : Full G S i
 ·have hn : 0 ≤ Open.ng (↑(deg G v-1:ℕ)) (size G S v)/size G S v :=
   div_nonneg (Open.sv (by exact_mod_cast h4)) (by positivity)
  have hu := j5 he hv hi hf hd
  exact ⟨by linarith,fun _ => by linarith⟩
 ·have hi' : size G S i ≤ deg G i - 1 := by have := nL hf; omega
  have hd' : deg G v - 1+1 = deg G v := by omega
  have hq := iv hi (show deg G i = deg G i-1+1 by omega)
  have h := (comparison h3 hd h4 hi').1
  rw [hd'] at h
  rw [aW,hq,rn hf]
  refine ⟨h,fun hn => ?_⟩
  have h' := iV h3 hd h4 hi' hn
  rwa [hd'] at h'
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma t3 (he : ag G) (S : Finset V) (v : V) :
  b8 G S v ≤ ∑ i ∈ ay G S v, aW G S v i := by
 by_cases hn : (ay G S v).Nonempty
 ·have h1 := qf he (Subset.refl (ay G S v)) (fun _ hi hn' => (hn' hi).elim) hn
  have h2 : (0:ℝ) < size G S v := by exact_mod_cast card_pos.mpr hn
  have h3 : deg G v - size G S v + (ay G S v).card = deg G v :=
   Nat.sub_add_cancel (size_le _ _ _)
  rw [h3] at h1
  have hh (i) (hi : i ∈ ay G S v) : aW G S v i =
    (log (bH (deg G v) (size G S v) (bq G S v i))-log (H (deg G v))) /
          size G S v := by
   rw [aW,log_div (fN (size_le _ _ _) (dI hi)).ne' (b9 _).ne']
  rw [sum_congr rfl hh, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul,sub_div]
  rw [show (ay G S v).card = size G S v from rfl] at *
  rw [mul_div_cancel_left₀ _ h2.ne']
  linarith only [h1]
 ·have h1 := not_nonempty_iff_eq_empty.mp hn
  have ht := oy he (fC (G:=G) (S:=S) (v:=v) (N:=∅) he
   (empty_subset _) (fun i hi => by simp [h1] at hi))
  simp only [size,h1,card_empty,Nat.sub_zero,prod_empty,mul_one] at ht
  rw [h1,sum_empty]
  change b8 G S v + log (H (deg G v)) ≤ log (H (deg G v)) at ht
  linarith only [ht]
lemma tU (he : ag G) (hp : jH G p) (hv : v ∈ S)
  (ho : ¬Full G S v) (hd : ∀ i ∈ ay G S v, size G S i ≤ size G S v) :
  0 ≤ nO G p S v ∧ (2 ≤ size G S v → 0 < nO G p S v) := by
 let t := term ar (deg G v) (size G S v)
 let f := fun i => t/size G S v + coeff G S i
 have hs : (∑ i ∈ ay G S v, f i) = t + ∑ i ∈ ay G S v, coeff G S i := by
  by_cases hn : size G S v = 0
  ·have hz : t = 0 := by
    have hm : size G S v ≠ deg G v := ho
    unfold t
    rw [term,if_neg hm,hn]
    simp only [Open.ng,Open.tot,range_zero,sum_empty,zero_div]
   simp [f,hz]
  ·have hp' : (size G S v:ℝ) ≠ 0 := by exact_mod_cast hn
   simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,
    show (ay G S v).card = size G S v from rfl, mul_div_cancel₀ _ hp']
 have h1 : (∑ i ∈ ay G S v, f i) - b8 G S v ≤ nO G p S v := by
  rw [hs]
  exact sU hp hv
 have h2 := t3 he S v
 constructor
 ·have h3 := sum_le_sum (s:=ay G S v) (f:=aW G S v) (g:=f)
   (fun i hi => (d6 he ho hi (hd i hi)).1)
  linarith only [h1,h2,h3]
 ·intro hn
  have h3 := sum_lt_sum_of_nonempty (f:=aW G S v) (g:=f)
   (show (ay G S v).Nonempty from card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hn))
   (fun i hi => (d6 he ho hi (hd i hi)).2 hn)
  linarith only [h1,h2,h3]
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma vZ (he : ag G) (hp : jH G p) (hv : v ∈ S) (hf : Full G S v) :
  -alpha (deg G v) - (b8 G S v + log (H (deg G v))) +
   ∑ i ∈ ay G S v, (coeff G S i - beta (deg G v)) ≤ nO G p S v := by
 have h := sU hp hv
 have hn : (ay G S v).card = deg G v := hf
 unfold Full at hf
 rw [term, if_pos hf, ar, aq.jJ (he v)] at h
 rw [alpha,sum_sub_distrib,sum_const,nsmul_eq_mul,hn]
 linarith only [h]
lemma pJ (he : ag G) (hi : i ∈ ay G S v)
  (hf : Full G S i) (hd : deg G i ≤ deg G v) :
  0 ≤ coeff G S i - beta (deg G v) := by
 rw [k5 hf]
 exact sub_nonneg.mpr (np (cR he hi) hd (he i) (he v))
lemma o0 (he : ag G) (hp : jH G p) (hv : v ∈ S)
  (hf : Full G S v) {N : Finset V} (hs : N ⊆ ay G S v)
  (hm : ∀ i ∈ ay G S v, i ∉ N → Full G S i ∧ deg G i ≤ deg G v) :
  -alpha (deg G v) - (b8 G S v + log (H (deg G v))) +
   ∑ i ∈ N, (coeff G S i - beta (deg G v)) ≤ nO G p S v := by
 refine le_trans (add_le_add le_rfl ?_) (vZ he hp hv hf)
 exact sum_le_sum_of_subset_of_nonneg hs
  (fun i hi hn => pJ he hi (hm i hi hn).1 (hm i hi hn).2)
end ab.aj
noncomputable section
open Finset
open scoped Classical
namespace ab
section
variable (m : ℕ)
abbrev jY (m : ℕ) := Fin (m+m+1)
def kR : Finset (jY m) := Ioc 0 ⟨m, by omega⟩
@[simp] lemma td : (kR m).card = m := by simp [kR, Fin.card_Ioc]
lemma iL (x : jY m) : x ∈ kR m ↔ 0 < x.val ∧ x.val ≤ m := by
 rw [kR, mem_Ioc]
 rfl
lemma mK (x : jY m) (h : x ∈ kR m) : -x ∉ kR m := by
 have hx : x ≠ 0 := (mem_Ioc.mp h).1.ne'
 rw [iL] at h
 rw [iL, Fin.val_neg, if_neg hx]
 omega
lemma r7 (x : jY m) (hx : x ≠ 0) : x ∈ kR m ∨ -x ∈ kR m := by
 have ht : x.val ≠ 0 := fun h => hx (Fin.ext h)
 rw [iL, iL, Fin.val_neg, if_neg hx]
 omega
def eL (i : jY m) : Finset (jY m) := (kR m).image (fun x => x+i)
@[simp] lemma di (i j : jY m) : j ∈ eL m i ↔ j-i ∈ kR m := by
 simp only [eL,mem_image]
 constructor
 ·rintro ⟨x,hx,rfl⟩
  simpa
 ·intro h
  exact ⟨_,h,sub_add_cancel _ _⟩
lemma lL : aO (K (m+m+1)) (eL m) := by
 refine ⟨?_,?_⟩
 ·intro i j
  rw [K, SimpleGraph.top_adj, di, di, ← neg_sub j i]
  constructor
  ·exact fun h => r7 m _ (sub_ne_zero.mpr h.symm)
  ·rintro h rfl
   simp [kR] at h
 ·intro i j
  rw [di,di,← neg_sub j i]
  exact mK m _
lemma o4 (i : jY m) : (eL m i).card = m := by
 exact (card_image_of_injective _ (add_left_injective i)).trans (td m)
def vk : EO (K (m+m+1)) :=
 ⟨eL m, lL m, fun i => by rw [o4, jB]; omega⟩
lemma ig : 1 ≤ ai (m+m+1) := by
 rw [ai, cx]
 exact Fintype.card_pos_iff.mpr ⟨vk m⟩
end
lemma l1 {d : ℕ} (h : Even d) : 0 < factor d := by
 obtain ⟨m,rfl⟩ := h
 apply Real.rpow_pos_of_pos
 exact_mod_cast (show 0 < ai (m+m+1) from ig m)
lemma g2 {V : Type} [Fintype V] {G : SimpleGraph V} (h : ag G) :
  0 < target G :=
 prod_pos fun i _ => l1 (h i)
end ab
end
noncomputable section
open Finset
open scoped Classical
namespace ab
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s : V → Prop}
abbrev part (G : SimpleGraph V) (s : V → Prop) : SimpleGraph {x // s x} :=
 G.induce {x | s x}
def aC (G : SimpleGraph V) (s : V → Prop) : Prop :=
 ∀ ⦃i j⦄, G.Adj i j → s i → s j
namespace aC
variable (h : aC G s)
omit [Fintype V] in
lemma comp (h : aC G s) : aC G (fun i => ¬s i) :=
 fun _ _ he hn ht => hn (h he.symm ht)
variable [DecidablePred s]
def inc (h : aC G s) : Inclusion (part G s) G :=
 ⟨Subtype.val, Subtype.val_injective, fun _ _ => Iff.rfl, fun i j e => ⟨⟨j,h e i.property⟩,rfl⟩⟩
lemma f8 (h : aC G s) (i : {i // s i}) :
  deg (part G s) i = deg G i :=
 h.inc.vf i
lemma even (h : aC G s) (hg : ag G) : ag (part G s) := by
 intro i; rw [h.f8]; exact hg _
lemma nJ (h : aC G s) :
  target G = target (part G s) * target (part G fun i => ¬s i) := by
 unfold target
 rw [← Fintype.prod_subtype_mul_prod_subtype s (fun v => factor (deg G v))]
 congr 1
 ·apply prod_congr rfl; intro v _; rw [h.f8]
 ·apply prod_congr rfl; intro v _
  exact congrArg factor (h.comp.f8 v).symm
variable (a : EO (part G s)) (b : EO (part G fun i => ¬s i))
def bs (a : EO (part G s)) (b : EO (part G fun i => ¬s i)) (i : V) : Finset V :=
 if hi : s i then (a.val ⟨i,hi⟩).image Subtype.val
 else (b.val ⟨i,hi⟩).image Subtype.val
lemma ga {i j : V} (hi : s i) (hj : s j) :
  j ∈ bs a b i ↔ (⟨j,hj⟩ : Subtype s) ∈ a.val ⟨i,hi⟩ := by
 rw [bs, dif_pos hi]
 rw [mem_image]
 constructor
 ·rintro ⟨x,hx,rfl⟩
  exact hx
 ·intro z; exact ⟨⟨j,hj⟩,z,rfl⟩
lemma eC {i j : V} (hi : ¬s i) (hj : ¬s j) :
  j ∈ bs a b i ↔ (⟨j,hj⟩ : {x // ¬ s x}) ∈ b.val ⟨i,hi⟩ := by
 rw [bs, dif_neg hi]
 rw [mem_image]
 constructor
 ·rintro ⟨x,hx,rfl⟩
  exact hx
 ·intro z; exact ⟨⟨j,hj⟩,z,rfl⟩
lemma ip {i j : V} (hi : s i) (hj : ¬ s j) :
  j ∉ bs a b i ∧ i ∉ bs a b j := by
 rw [bs,bs,dif_pos hi,dif_neg hj]
 constructor
 ·intro z; obtain ⟨w,_,rfl⟩ := mem_image.mp z; exact hj w.property
 ·intro z; obtain ⟨w,_,rfl⟩ := mem_image.mp z; exact w.property hi
def join (h : aC G s) (a : EO (part G s)) (b : EO (part G fun i => ¬s i)) :
  EO G := by
 refine ⟨bs a b,⟨?_,?_⟩,?_⟩
 ·intro i j
  by_cases hi : s i <;> by_cases hj : s j
  ·rw [ga a b hi hj, ga a b hj hi]
   exact a.property.1.cover ⟨i,hi⟩ ⟨j,hj⟩
  ·have hz := ip a b hi hj
   exact iff_of_false (fun e => hj (h e hi)) (fun e => e.elim hz.1 hz.2)
  ·have hz := ip a b hj hi
   exact iff_of_false (fun e => hi (h e.symm hj)) (fun e => e.elim hz.2 hz.1)
  ·rw [eC a b hi hj, eC a b hj hi]
   exact b.property.1.cover ⟨i,hi⟩ ⟨j,hj⟩
 ·intro i j
  by_cases hi : s i <;> by_cases hj : s j
  ·rw [ga a b hi hj, ga a b hj hi]
   exact a.property.1.disjoint _ _
  ·exact fun z => ((ip a b hi hj).1 z).elim
  ·exact fun z => ((ip a b hj hi).2 z).elim
  ·rw [eC a b hi hj, eC a b hj hi]
   exact b.property.1.disjoint _ _
 ·intro i
  by_cases hi : s i
  ·rw [bs, dif_pos hi, card_image_of_injective _ Subtype.val_injective, a.property.2,
    h.f8]
  ·rw [bs, dif_neg hi, card_image_of_injective _ Subtype.val_injective, b.property.2]
   exact h.comp.f8 ⟨i,hi⟩
def split (h : aC G s) :
  EO G ≃ EO (part G s) × EO (part G fun i => ¬s i) where
 toFun p := (h.inc.restrict p, h.comp.inc.restrict p)
 invFun x := h.join x.1 x.2
 left_inv p := by
  apply Subtype.ext
  funext i
  change bs _ _ i = p.val i
  by_cases hi : s i
  ·rw [bs,dif_pos hi]
   exact h.inc.gx ⟨i,hi⟩ _ (p.property.1.sub _)
  ·rw [bs,dif_neg hi]
   exact h.comp.inc.gx ⟨i,hi⟩ _ (p.property.1.sub _)
 right_inv x := by
  apply Prod.ext
  ·apply Subtype.ext
   funext i
   ext j
   exact (h.inc.mem_restrict _ i j).trans (ga _ _ i.property j.property)
  ·apply Subtype.ext
   funext i
   ext j
   exact (h.comp.inc.mem_restrict _ i j).trans (eC _ _ i.property j.property)
lemma mC (h : aC G s) :
  epsilon G = epsilon (part G s) * epsilon (part G fun i => ¬s i) := by
 simp only [cx, ← Fintype.card_prod]
 exact Fintype.card_congr h.split
end aC
end ab
end
noncomputable section
open Finset
open scoped Classical
namespace ab
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s : V → Prop}
omit [Fintype V] in
lemma dC : aw G ↔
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
lemma lq (hc : G.Preconnected) : aw G ↔ G = ⊤ := by
 constructor
 ·intro h
  ext i j
  rw [SimpleGraph.top_adj]
  exact ⟨fun e => e.ne, h _ _ (hc i j)⟩
 ·rintro rfl i j _; exact (SimpleGraph.top_adj i j).mpr
namespace aC
omit [Fintype V] in
lemma ow (_h : aC G s) (cg : aw G) :
  aw (part G s) := by
 rw [dC] at cg ⊢
 intro i j k e f nk
 exact cg i.val j.val k.val e f (fun z => nk (Subtype.ext z))
omit [Fintype V] in
lemma mB (h : aC G s) :
  aw G ↔ aw (part G s) ∧ aw (part G fun i => ¬s i) := by
 refine ⟨fun c => ⟨h.ow c,h.comp.ow c⟩,?_⟩
 rintro ⟨a,b⟩
 rw [dC] at a b ⊢
 intro i j k e f ne
 by_cases hj : s j
 ·exact a ⟨i,h e.symm hj⟩ ⟨j,hj⟩ ⟨k,h f hj⟩ e f (fun z => ne (congrArg Subtype.val z))
 ·exact b ⟨i,h.comp e.symm hj⟩ ⟨j,hj⟩ ⟨k,h.comp f hj⟩ e f (fun z => ne (congrArg Subtype.val z))
lemma xV [DecidablePred s] (h : aC G s) (ev : ag G)
  (x : ib (part G s)) (y : ib (part G fun i => ¬ s i)) : ib G := by
 have tx := g2 (h.even ev)
 have ty := g2 (h.comp.even ev)
 rw [ib, h.mC, Nat.cast_mul, h.nJ, h.mB, ← x.2, ← y.2]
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
end aC
lemma mf (P : ∀ (W : Type) [Fintype W], SimpleGraph W → Prop)
  (hered : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (p : W → Prop)
    [DecidablePred p], aC H p → P W H → P _ (part H p))
  (main : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    H.Preconnected → ag H → P W H → ib H)
  (ev : ag G) (hp : P V G) : ib G := by
 suffices hx : ∀ n : ℕ, ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
   Fintype.card W = n → ag H → P W H → ib H from hx _ _ G rfl ev hp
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
  have hpart : aC H p := fun _ _ e hx => SimpleGraph.Reachable.trans hx e.reachable
  have hi : p i := .rfl
  have h₁ : Fintype.card {x // p x} < n := he ▸ Fintype.card_subtype_lt (p:=p) (x:=j) hij
  have h₂ : Fintype.card {x // ¬p x} < n := he ▸
   Fintype.card_subtype_lt (p:=fun x => ¬p x) (x:=i) (not_not.mpr hi)
  exact hpart.xV heven
   (ih _ h₁ _ _ rfl (hpart.even heven) (hered W H p hpart hin))
   (ih _ h₂ _ _ rfl (hpart.comp.even heven) (hered W H _ hpart.comp hin))
lemma jj (ev : ag G) (c : aw G) : ib G := by
 refine mf (fun _ _ H => aw H)
  (fun _ _ _ _ _ h hx => h.ow hx) ?_ ev c
 intro W inst H hc _ hh
 rw [(lq hc).mp hh]
 exact kO W
lemma dF (ev : ag G) (c : aw G) :
  (epsilon G : ℝ) = target G :=
 (jj ev c).2.mpr c
end ab
end
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
lemma full_univ (G : SimpleGraph V) (v : V) : Full G univ v := by
 rw [Full,size,js]; rfl
lemma wG (hf : Full G S v) : ay G S v = dE G v :=
 eq_of_subset_of_card_le (f3 G S v) (le_of_eq hf.symm)
lemma vh (hf : Full G S v) (h : G.Adj v i) : i ∈ ay G S v := by
 rw [wG hf]
 exact bh.mpr h
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
def cF (d : ℕ) := bI d - log (H d)
def cC (d : ℕ) := n3 d ≤ bI d
lemma qZ {d : ℕ} (hd : d ≤ 12) : cC d := by
 simp [cC,n3,hd]
lemma t7 (d : ℕ) :
  log (scale d) = (↑(d/2:ℕ):ℝ)*log 2 + log (H d) := by
 rw [scale,log_mul (by positivity) (b9 d).ne',Real.log_pow]
lemma qR {d : ℕ} (he : Even d) : log (factor d) = cF d + log (scale d) := by
 have ht : 0 < (ai (d+1):ℝ) := by
  obtain ⟨m,rfl⟩ := he
  exact_mod_cast (show 0 < ai (m+m+1) from ig m)
 rw [factor,log_rpow ht,cF,bI,t7,log_div ht.ne' (by positivity),log_pow,
  Nat.cast_mul,Nat.cast_succ]
 field_simp
 ring
lemma eps_pos (he : ag G) : 0 < (epsilon G:ℝ) := by
 rw [formula he]
 exact mul_pos (kN he _) (prod_pos fun _ _ => ax _)
lemma eb (G : SimpleGraph V) (p : ℕ → ℝ) :
  fL G p univ = ∑ i, p (deg G i) := by
 apply sum_congr rfl
 intro i _
 rw [term,if_pos (show size G univ i = deg G i from full_univ _ _)]
lemma gW (he : ag G) :
  eQ G cF univ = log (target G) - log (epsilon G) := by
 rw [eQ,eb,oZ he,target,log_prod (fun i _ => (l1 (he i)).ne')]
 rw [sum_congr rfl (fun i _ => qR (he i)),sum_add_distrib]
 ring
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}
def c1 (d : ℕ) := cF d - ar d
def p5 (d : ℕ) := alpha d - ((d:ℝ)+1)*c1 d
def aV (d t a : ℕ) := Q d t a + c1 a - c1 d
end ab.aj
namespace ab.al
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
def ix (d n : ℕ) := ((List.range n).map fun j => 1 - g d j).prod
lemma uh (d n : ℕ) :
   (ix d n:ℝ) =
     ∏ j ∈ range n, (1 - Open.arg ((d:ℝ)-1) j) := by
  unfold ix
  induction n with
  | zero => simp
  | succ n ih =>
   rw [List.range_succ,List.map_append,List.prod_append,Finset.prod_range_succ]
   simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Rat.cast_mul,Rat.cast_sub,Rat.cast_one,ih,pR]
lemma uA {D j : ℕ} (hj : j ≤ D) :
  -log (ix (D+1) (j+1):ℝ)/2 = Open.tot D j := by
 rw [uh,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
  Real.log_prod (by
   intro k hk
   exact (sub_pos.mpr (nh ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hj))).ne'),
  sum_range_succ',Open.tot]
 simp only [Nat.cast_zero,Open.arg,Nat.cast_add,Nat.cast_one,zero_mul,zero_div,sub_zero,
  log_one,add_zero,Open.row,Open.G]
 rw [← Finset.sum_neg_distrib]
 simp_rw [div_eq_mul_inv]
 rw [sum_mul]
end ab.al
namespace ab.al
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
variable {d a N M t : ℕ}
def iH (d N : ℕ) : Bound :=
 Bound.times (1/((d:ℚ)+1)) (ek (wV d N))
def df (d N : ℕ) := Bound.minus (iH d N) (L d (bn d))
def d2 (d N : ℕ) := Bound.minus (iH d N) (ek (h d))
lemma qw (hc : N = ai (d+1)) :
  (iH d N).val = bI d := by
 simp only [iH,times,ek,wV,bI,hc]
 push_cast
 ring
lemma gj (he : Even d) (hc : N = ai (d+1)) :
  (d2 d N).val = cF d := by
 simp only [d2,minus,ek,qw hc,cF,aq.jJ he]
lemma hY (hd : 2 ≤ d) (he : Even d) (hc : N = ai (d+1)) :
  (df d N).val = c1 d := by
 simp only [df,minus,qw hc,qL ⟨hd,he⟩,c1,cF,ar,aq.jJ he]
 ring
lemma eK (he : Even d) (h : 0 ≤ c1 d) : cC d := by
 rw [c1,cF,ar,aq.jJ he] at h
 unfold cC
 linarith only [h]
def eV (d N : ℕ) :=
 Bound.minus (aa d) (Bound.times ((d:ℚ)+1) (df d N))
lemma pe (hd : 2 ≤ d) (he : Even d) (hc : N = ai (d+1)) :
  (eV d N).val = p5 d := by
 simp only [eV,minus,times,p5,hK ⟨hd,he⟩,hY hd he hc]
 push_cast
 rfl
def gD (d t N : ℕ) : Bound :=
 Bound.minus (d2 d N) (Bound.times ((-1/2:ℚ)/((↑(d-t:ℕ):ℚ)+1)) (ek (ix d (d-t+1))))
lemma nq (hd : 1 ≤ d) (he : Even d) (ht : 1 ≤ t) (hc : N = ai (d+1)) :
  (gD d t N).val = gq d t + c1 d := by
 simp only [gD,minus,times,ek,gj he hc,gq,c1,
  ue d hd ht,Open.ng]
 push_cast
 have hu := uA (D:=d-1) (j:=d-t) (by omega)
 rw [Nat.sub_add_cancel hd] at hu
 rw [← hu]
 ring
def wY (d t a : ℕ) : ℚ :=
 ((d:ℚ)-a)/(2*((d:ℚ)-1)^2*((a:ℚ)-1)) * (t-vq t)
def dG (d t a N M : ℕ) : Bound :=
 Bound.plus (Bound.minus (gD a t M) (gD d t N)) (aY (wY d t a))
lemma ie (hd : 1 ≤ d) (he : Even d) (ht : 1 ≤ t) (hc : N = ai (d+1))
  (ha : 1 ≤ a) (he' : Even a) (hc' : M = ai (a+1)) :
  (dG d t a N M).val = aV d t a := by
 simp only [dG,plus,minus,aY,nq hd he ht hc,nq ha he' ht hc',
  wY,aV,Q,fK,ji]
 push_cast
 ring
end ab.al
namespace ab.al
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
variable {d a k t N M : ℕ}
abbrev dV (d N : ℕ) := 2 ≤ d ∧ Even d ∧ N = ai (d+1)
abbrev r8 (d a N M : ℕ) :=
 separated (aY 0) (df d N) ∧
 separated (aY 0) (eV d N) ∧
 separated (d2 d N) (d2 a M)
lemma sR (hd : dV d N) (ha : dV a M) (hm : r8 d a N M) :
  cC d ∧ 0 < p5 d ∧ cF d < cF a := by
 have hh := And.intro (Bound.lt hm.1) (And.intro (Bound.lt hm.2.1) (Bound.lt hm.2.2))
 simp only [aY,Rat.cast_zero,hY hd.1 hd.2.1 hd.2.2,
  pe hd.1 hd.2.1 hd.2.2,gj hd.2.1 hd.2.2,gj ha.2.1 ha.2.2] at hh
 exact ⟨eK hd.2.1 hh.1.le,hh.2⟩
end ab.al
namespace ab.al
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
open ab.f7
def vX : ℕ := 24061983498249428379648
lemma gr : vX = ai (14+1) := e4.symm
def u4 : Prop :=
 separated (aY (63/100000)) (df 14 vX) ∧
 separated (df 14 vX) (aY (64/100000)) ∧
 separated (aY 0) (eV 14 vX) ∧
 separated (d2 14 vX) (d2 12 (bn 12)) ∧
 separated (Bound.plus (eV 14 vX) (aY (1/1000)))
  (Bound.times (4:ℚ) (dG 14 11 12 vX (bn 12))) ∧
 separated (Bound.plus (eV 14 vX) (aY (1/200)))
  (Bound.times (5:ℚ) (dG 14 4 12 vX (bn 12)))
lemma s5 : u4 := by
 unfold u4
 decide +kernel
lemma vH :
  63/100000 < c1 14 ∧ c1 14 < 64/100000 ∧
  0 < p5 14 ∧ cF 14 < cF 12 ∧
  p5 14 + 1/1000 < 4*aV 14 11 12 ∧
  p5 14 + 1/200 < 5*aV 14 4 12 := by
 obtain ⟨f,g,j,b,c,e⟩ := s5
 have h := And.intro (Bound.lt f) (And.intro (Bound.lt g) (And.intro (Bound.lt j)
  (And.intro (Bound.lt b) (And.intro (Bound.lt c) (Bound.lt e)))))
 have hc := mZ (d:=12) (by decide)
 have ha : Even 12 := by decide
 have he : Even 14 := by decide
 simp only [plus,times,aY,gj ha hc,gj he gr,
  hY (by decide : 2 ≤ 14) he gr,pe (by decide : 2 ≤ 14) he gr,
  ie (by decide : 1 ≤ 14) he (by decide : 1 ≤ 4) gr
   (by decide : 1 ≤ 12) ha hc,
  ie (by decide : 1 ≤ 14) he (by decide : 1 ≤ 11) gr
   (by decide : 1 ≤ 12) ha hc] at h
 push_cast at h
 exact h
lemma uC : cC 14 :=
 eK (by decide) (by linarith only [vH.1])
end ab.al
namespace ab.al
open Real Finset
open scoped Classical
open _root_.ab.Bound aj
def xO : ℕ := 855847205541481495117975879680
def N19 : ℕ := 427102683126284520201657800159366676480
lemma x8 : dV 14 vX := ⟨by decide,by decide,gr⟩
variable {x : ℕ}
lemma wJ (hx : dV 16 xO) :
  cC 16 ∧ 0 < p5 16 ∧ cF 16 < cF 14 :=
 sR hx x8 (by decide +kernel)
lemma wN (hx : dV 18 N19) (hy : dV 16 xO) :
  cC 18 ∧ 0 < p5 18 ∧ cF 18 < cF 16 :=
 sR hx hy (by decide +kernel)
end ab.al
namespace ab.Triangle
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {a b c i j : V} {d : ℕ}
variable {H : SimpleGraph V}
lemma v9 (H : SimpleGraph V) (i : V) :
  deg H i + deg Hᶜ i = deg (⊤ : SimpleGraph V) i := by
 have hn : dE H i ∪ dE Hᶜ i = dE (⊤ : SimpleGraph V) i := by
  ext j
  simp only [mem_union,bh,SimpleGraph.compl_adj,SimpleGraph.top_adj]
  exact ⟨fun h => h.elim (fun e => e.ne) And.left,fun h => (em (H.Adj i j)).imp_right (And.intro h)⟩
 have hd : Disjoint (dE H i) (dE Hᶜ i) := disjoint_left.mpr
  (fun _ hi hj => (bh.mp hj).2 (bh.mp hi))
 unfold deg
 rw [← hn,card_union_of_disjoint hd]
end ab.Triangle
namespace ab
open Real Finset
open scoped Classical
open aj al
variable {V : Type} [Fintype V] {G : SimpleGraph V}
lemma mA {d : ℕ} (he : Even d) (hd : d ≤ 14) : cC d := by
 by_cases hl : d ≤ 12
 ·exact qZ hl
 have h : d = 14 := by obtain ⟨k,hk⟩ := he; omega
 rw [h]
 exact uC
end ab
namespace ab
open Real Finset
open scoped Classical
open aj al
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
lemma iW (hx : dV 16 xO) (d : ℕ) (he : Even d) (hd : d ≤ 16) :
  cC d := by
 by_cases hl : d ≤ 14
 ·exact mA he hl
 have h : d = 16 := by obtain ⟨k,hk⟩ := he; omega
 rw [h]
 exact (wJ hx).1
lemma iw (hx : dV 18 N19) (hy : dV 16 xO)
  (d : ℕ) (he : Even d) (hd : d ≤ 18) : cC d := by
 by_cases hl : d ≤ 16
 ·exact iW hy d he hl
 have h : d = 18 := by obtain ⟨k,hk⟩ := he; omega
 rw [h]
 exact (wN hx hy).1
end ab
namespace ab
open Real Finset
open scoped Classical
open aj al
variable {V : Type} [Fintype V] {G : SimpleGraph V}
namespace al
lemma wH : xO = ai (16+1) := ep.oq.symm
lemma wd : N19 = ai (18+1) := ep.n9.symm
lemma yd : dV 16 xO := ⟨by decide,by decide,wH⟩
lemma x9 : dV 18 N19 := ⟨by decide,by decide,wd⟩
end al
lemma mg {d : ℕ} (he : Even d) (hd : d ≤ 18) : cC d :=
 iw x9 yd d he hd
end ab
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
lemma tj (he : ag G) (hp : jH G p)
  (ho : ∀ i ∈ S, size G S i < deg G i) : log (F G S) ≤ fL G p S := by
 induction S using Finset.strongInductionOn with
 | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|hs
  ·simp [wF he,fL]
  obtain ⟨i,hi,hm⟩ := exists_max_image S (size G S) hs
  have hx := (tU he hp hi (ho i hi).ne (fun j hj => hm j (aR.mp hj).2.1)).1
  have ht : ∀ j ∈ S.erase i, size G (S.erase i) j < deg G j := by
   intro j hj
   refine lt_of_le_of_lt (card_le_card ?_) (ho j (mem_erase.mp hj).2)
   intro a ha
   obtain ⟨h1,h2,e⟩ := aR.mp ha
   exact aR.mpr ⟨(mem_erase.mp h1).2,(mem_erase.mp h2).2,e⟩
  have hy := ih _ (erase_ssubset hi) ht
  rw [nO,eQ,eQ] at hx
  linarith only [hy,hx]
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
structure oN (G : SimpleGraph V) (d : ℕ) : Prop where
 s0 : 20 ≤ d
 even : Even d
 order : Fintype.card V = d+1
 missing : 6 ≤ ∑ i, (d-deg G i)
 total : 3*(∑ i, (d-deg G i)) ≤ 2*d
 aW : ∀ i, 9*(d-deg G i) ≤ 2*d
 mX : ∃ i, deg G i = d
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
lemma j6 (he : ag G) (hv : deg G v + 1 = Fintype.card V) :
  -alpha (deg G v) ≤ eQ G ar univ := by
 have h1 := mm he (full_univ G v) (fun i _ => full_univ _ _)
 have h2 := o0 (N:=∅) he (j1 G) (mem_univ v) (full_univ _ _)
  (empty_subset _) (fun i _ _ => ⟨full_univ _ _,by have := sj G i; omega⟩)
 rw [sum_empty,nO] at h2
 have h3 : ∀ i ∈ univ.erase v, size G (univ.erase v) i < deg G i := by
  intro i hi
  have ha := vh (full_univ G v) (lU v hv i (mem_erase.mp hi).1.symm)
  have hb := cR he ha
  rw [size_drop ha,show size G univ i = deg G i from full_univ _ _]
  omega
 have h4 := tj he (j1 G) h3
 have h5 : 0 ≤ eQ G ar (univ.erase v) := sub_nonneg.mpr h4
 linarith only [h1,h2,h5]
lemma ir (he : Even d) :
  log (F (K (d+1)) univ) = ((d:ℝ)+1)*cF d := by
 have h : ag (K (d+1)) := fun i => by rw [jB,Nat.add_sub_cancel]; exact he
 have hc : aw (K (d+1)) := fun _ _ _ hn => by simpa [K,SimpleGraph.top_adj] using hn
 have hh := gW h
 rw [dF h hc,sub_self,eQ,eb] at hh
 simp only [jB,Nat.add_sub_cancel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
  Nat.cast_add,Nat.cast_one] at hh
 exact (sub_eq_zero.mp hh).symm
lemma ox (he : Even d) :
  ((d:ℝ)+1)*(cF d - ar d) ≤ alpha d := by
 have h : ag (K (d+1)) := fun i => by rw [jB,Nat.add_sub_cancel]; exact he
 have hh := j6 (v:=(0 : Fin (d+1))) h (by simp)
 rw [eQ,eb,ir he] at hh
 simp only [jB,Nat.add_sub_cancel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
  Nat.cast_add,Nat.cast_one] at hh
 linarith only [hh]
end ab.aj
namespace ab.aj
open Real Finset an
open scoped Classical
open al ab.Angle
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
 {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
structure d3 (G : SimpleGraph V) (d : ℕ) : Prop extends oN G d where
 five : 5 ≤ (univ.filter (fun i => deg G i < d)).card
 ten : 10 ≤ ∑ i, (d-deg G i)
end ab.aj
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {a b k l u z : V}
open ab.al (bI n3)
lemma l5 (he : ag G) : 0 < cT G := by
 rw [f2 he]
 exact mul_pos (prod_pos (fun _ _ => Angle.b9 _)) (kN he _)
lemma lE (he : ag G) :
  log (cT G) = (∑ i, log (Angle.H (deg G i))) + log (F G univ) := by
 rw [f2 he,log_mul (prod_pos (fun _ _ => Angle.b9 _)).ne'
  (kN he _).ne',Real.log_prod (fun _ _ => (Angle.b9 _).ne')]
lemma ra (hd : Even d) :
  log (cT (K (d+1))) = ((d:ℝ)+1)*bI d := by
 have he : ag (K (d+1)) := fun i => by rw [jB,Nat.add_sub_cancel]; exact hd
 rw [lE he,ir hd,cF]
 simp only [jB,Nat.add_sub_cancel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
  Nat.cast_add,Nat.cast_one]
 ring
def bx (r : ℝ) := -1/2+1/(8*r)
lemma k4 {r : ℝ} (hp : 0 < r) : 1/2 ≤ exp (bx r) := by
 refine le_trans ?_ (add_one_le_exp _)
 unfold bx
 linarith only [show 0 < 1/(8*r) by positivity]
lemma kT {r : ℝ} (hp : 0 < r) :
  exp (bx r) + 3/(100*r^2) ≤ exp (d7 r) := by
 rw [show d7 r = bx r + 4/(5*r^2) by unfold d7 bx; ring,exp_add]
 have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (4/(5*r^2))) (exp_pos (bx r)).le
 refine le_trans ?_ hh
 have h := k4 hp
 field_simp
 linarith only [h]
lemma dD (he : ag (⊤ : SimpleGraph V)) (hs : 21 ≤ Fintype.card V) :
  scale (Fintype.card V) * exp (bx (Fintype.card V)) ≤ cT (⊤ : SimpleGraph V) := by
 have hm : 21 ≤ (univ:Finset V).card := by rwa [card_univ]
 obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (univ:Finset V).card)
 have hh := (wB hi hm).trans (fE he i)
 have hu := fO hi hm
 rw [card_univ] at hh hu
 have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
 linarith only [hh,hu,mul_le_mul_of_nonneg_left (kT hp) (ax (Fintype.card V)).le]
lemma ta (hd : 20 ≤ d) :
  ((d:ℝ)+1)*n3 d = cG (d+1) + bx (d+1) := by
 simp only [n3,if_neg (by omega : ¬d ≤ 12),cG,bx,Wallis.C]
 field_simp
 ring
lemma nE (d : ℕ) (hd : 20 ≤ d) (he : Even d) : cC d := by
 have hh : ag (K (d+1)) := fun i => by rw [jB,Nat.add_sub_cancel]; exact he
 have hu : scale (Fintype.card (Fin (d+1))) * exp (bx (Fintype.card (Fin (d+1)))) ≤
   cT (K (d+1)) := dD hh (by rw [Fintype.card_fin]; omega)
 rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,scale,← exp_add,← ta hd] at hu
 have hp := log_le_log (exp_pos _) hu
 rw [log_exp,ra he] at hp
 exact le_of_mul_le_mul_left hp (by positivity)
lemma jP (he : Even d) : cC d := by
 by_cases hd : 20 ≤ d
 ·exact nE _ hd he
 obtain ⟨m,hm⟩ := he
 exact mg ⟨m,hm⟩ (by omega)
end ab.af
namespace ab
open Real Finset
open scoped Classical
open al aj
variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
lemma el (he : Even d) : n3 d ≤ bI d :=
 af.jP he
end ab
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}
variable {U W Z : Set ℝ}
lemma gO (hu : U ⊆ interval) (hne : U.Nonempty) (ha : 0 < a)
  (hh : ∀ x ∈ U, ∀ y ∈ U, a*(x-y) + b ≤ C) : a * volume.real U + b ≤ C := by
 have hsup : BddAbove U := ⟨π/2,fun x hx => (hu hx).2.le⟩
 have hinf : BddBelow U := ⟨-(π/2),fun x hx => (hu hx).1.le⟩
 have hs : U ⊆ Set.Icc (sInf U) (sSup U) :=
  fun _ hx => ⟨csInf_le hinf hx,le_csSup hsup hx⟩
 have he := measureReal_mono (μ:=volume) hs (by rw [Real.volume_Icc]; finiteness)
 have hl : sInf U ≤ sSup U := by obtain ⟨x,hx⟩ := hne; exact (hs hx).1.trans (hs hx).2
 rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hl)] at he
 have hu' : sSup U ≤ (C-b)/a + sInf U := by
  refine csSup_le hne fun x hx => ?_
  rw [← sub_le_iff_le_add']
  apply le_csInf hne
  intro y hy
  have hh' : x-y ≤ (C-b)/a :=
   (le_div_iff₀ ha).mpr (by linarith only [hh x hx y hy])
  linarith only [hh']
 have ht : volume.real U ≤ (C-b)/a := by linarith only [he,hu']
 linarith only [(le_div_iff₀ ha).mp ht]
lemma os (hu : U ⊆ interval) (hw : W ⊆ interval) (hz : Z ⊆ interval)
  (hn : U.Nonempty) (hm : W.Nonempty) (ha : 0 < a) (hb : 0 < b)
  (hc : Convex ℝ Z) (hi : ∀ x ∈ U, ∀ y ∈ W, a*x+b*y ∈ Z) :
  a * volume.real U + b * volume.real W ≤ volume.real Z := by
 refine gO hu hn ha fun x hx u hu' => ?_
 rw [add_comm]
 refine gO hw hm hb fun y hy v hv => ?_
 have ht : Set.Icc (a*u+b*v) (a*x+b*y) ⊆ Z :=
  hc.ordConnected.out (hi u hu' v hv) (hi x hx y hy)
 have he := measureReal_mono (μ:=volume) ht
  ((measure_mono hz).trans_lt (by rw [interval,Real.volume_Ioo]; finiteness)).ne
 rw [Real.volume_real_Icc] at he
 linarith only [(le_max_left _ _).trans he]
lemma gB (hx : x ∈ interval) (hy : y ∈ interval) (ha : 0 ≤ a) (hb : 0 ≤ b)
  (he : a+b = 1) : a*x+b*y ∈ interval :=
 convex_Ioo _ _ hx hy ha hb he
end ab.ak
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}
def eB (a b x y t : ℝ) :=
 0 < x → 0 < y → 0 < t ∧ a * log x + b * log y ≤ log t
def Slice (f : ℝ → ℝ) := ∀ (x y a b : ℝ), 0 < a → 0 < b → a+b = 1 →
 eB a b (f x) (f y) (f (a*x+b*y))
structure Test (f : ℝ → ℝ) : Prop where
 e6 : Measurable f
 nn : ∀ x, 0 ≤ f x
 bd : ∃ M, ∀ x, f x ≤ M
def gp (f : ℝ → ℝ) (t : ℝ) := {x | t ≤ f x} ∩ interval
def eZ (f : ℝ → ℝ) (t : ℝ) := uniform.real {x | t ≤ f x}
lemma Test.int (hf : Test f) : Integrable f uniform := by
 obtain ⟨M,hM⟩ := hf.bd
 refine Integrable.of_bound hf.e6.aestronglyMeasurable M (Filter.Eventually.of_forall ?_)
 intro x
 rw [Real.norm_eq_abs,abs_of_nonneg (hf.nn x)]
 exact hM x
lemma et (hf : Measurable f) (t : ℝ) :
  eZ f t = volume.real (gp f t) / π := by
 rw [eZ,Measure.real_def,uniform,Measure.smul_apply,smul_eq_mul,
  Measure.restrict_apply (measurableSet_le measurable_const hf),ENNReal.toReal_mul,
  ENNReal.toReal_inv,ENNReal.toReal_ofReal pi_pos.le,div_eq_inv_mul]
 rfl
lemma dR (f : ℝ → ℝ) :
  Integrable (eZ f) (volume.restrict (Set.Ioo 0 1)) := by
 have hm : Antitone (eZ f) :=
  fun _ _ h => measureReal_mono (fun _ hu => h.trans hu)
 apply Integrable.of_bound hm.measurable.aestronglyMeasurable 1
 filter_upwards with t
 rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ eZ f t from measureReal_nonneg)]
 exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
lemma Test.rV (hf : Test f) (hh : ∀ x ∈ interval, f x ≤ 1) :
  (∫ x, f x ∂uniform) = ∫ t in Set.Ioo (0:ℝ) 1, eZ f t := by
 rw [hf.int.integral_eq_integral_Ioc_meas_le (M:=1)
  (Filter.Eventually.of_forall hf.nn) (by
    filter_upwards [c9] with x hx
    exact hh x hx),Measure.restrict_congr_set Ioo_ae_eq_Ioc]
 rfl
lemma jW (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
  (ht : 0 < t) (hx : t ≤ x) (hy : t ≤ y) (hh : eB a b x y C) :
  t ≤ C := by
 obtain ⟨hp,hq⟩ := hh (ht.trans_le hx) (ht.trans_le hy)
 apply (log_le_log_iff ht hp).mp
 exact le_trans (by rw [← add_mul,he,one_mul]) ((add_le_add
  (mul_le_mul_of_nonneg_left (log_le_log ht hx) ha.le)
  (mul_le_mul_of_nonneg_left (log_le_log ht hy) hb.le)).trans hq)
lemma nx (hf : Slice f) (ht : 0 < t) : Convex ℝ (gp f t) := by
 intro x hx y hy a b ha hb he
 rcases ha.eq_or_lt with ha|ha
 ·subst a
  rw [zero_add] at he
  simpa [he] using hy
 rcases hb.eq_or_lt with hb|hb
 ·subst b
  rw [add_zero] at he
  simpa [he] using hx
 exact ⟨jW ha hb he ht hx.1 hy.1 (hf _ _ _ _ ha hb he),
  gB hx.2 hy.2 ha.le hb.le he⟩
end ab.ak
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}
def nZ (x : ℝ) := log (cos x) + x^2/2
def slope (x : ℝ) := x - tan x
lemma dS {u : ℝ} (hx : x ∈ interval) (hy : y ∈ interval)
  (hu : u ∈ Set.Icc x y) : u ∈ interval :=
 ⟨hx.1.trans_le hu.1,hu.2.trans_lt hy.2⟩
lemma slope_anti (hx : x ∈ interval) (hy : y ∈ interval) (h : x ≤ y) :
  slope y ≤ slope x := by
 have hh := aB.ao (f:=fun z => tan z - z) h (by
  intro z hz
  have hc := cos_pos_of_mem_Ioo (dS hx hy hz)
  refine ⟨_,(hasDerivAt_tan hc.ne').sub (hasDerivAt_id' z),?_⟩
  rw [sub_nonneg,le_div_iff₀ (by positivity)]
  linarith only [sin_sq_add_cos_sq z,sq_nonneg (sin z)])
 unfold slope
 linarith only [hh]
lemma kU (hx : x ∈ interval) : HasDerivAt nZ (slope x) x := by
 have hc := cos_pos_of_mem_Ioo hx
 have hd := ((hasDerivAt_cos x).log hc.ne').add (((hasDerivAt_id' x).pow 2).div_const 2)
 unfold nZ slope
 convert! hd using 1
 rw [tan_eq_sin_div_cos]
 norm_num
 ring
lemma iZ (hx : x ∈ interval) (hy : y ∈ interval) :
  nZ y ≤ nZ x + slope x*(y-x) := by
 rcases le_total x y with h|h
 ·have hh := aB.ao (f:=fun z => slope x*z-nZ z) h (by
   intro z hz
   have ht := dS hx hy hz
   refine ⟨_,((hasDerivAt_id' z).const_mul _).sub (kU ht),?_⟩
   rw [mul_one,sub_nonneg]; exact slope_anti hx ht hz.1)
  linarith only [hh]
 ·have hh := aB.ao (f:=fun z => nZ z-slope x*z) h (by
   intro z hz
   have ht := dS hy hx hz
   refine ⟨_,(kU ht).sub ((hasDerivAt_id' z).const_mul _),?_⟩
   rw [mul_one,sub_nonneg]; exact slope_anti ht hx hz.2)
  linarith only [hh]
lemma kM (hx : x ∈ interval) (hy : y ∈ interval)
  (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
  a*log (cos x)+b*log (cos y)+a*b/2*(x-y)^2 ≤ log (cos (a*x+b*y)) := by
 have hm := gB hx hy ha hb he
 have hh := add_le_add (mul_le_mul_of_nonneg_left (iZ hm hx) ha)
  (mul_le_mul_of_nonneg_left (iZ hm hy) hb)
 unfold nZ at hh
 rw [show b = 1-a by linarith] at hh ⊢
 linarith only [hh]
end ab.ak
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}
def cQ (f : ℝ → ℝ) := sSup (f '' interval)
def cS (f : ℝ → ℝ) (M : ℝ) (x : ℝ) := min (f x / M) 1
lemma Test.k3 (hf : Test f) (hx : x ∈ interval) : f x ≤ cQ f := by
 obtain ⟨M,hM⟩ := hf.bd
 have hh : BddAbove (f '' interval) := by
  refine ⟨M,?_⟩
  rintro _ ⟨y,_,rfl⟩; exact hM _
 exact le_csSup hh (Set.mem_image_of_mem _ hx)
lemma Test.pH (hf : Test f) (hp : 0 < ∫ x, f x ∂uniform) : 0 < cQ f := by
 have hh : (∫ x, f x ∂uniform) ≤ ∫ _ : ℝ, cQ f ∂uniform := by
  apply integral_mono_ae hf.int (integrable_const _)
  filter_upwards [c9] with x hx
  exact hf.k3 hx
 simpa using hp.trans_le hh
lemma Test.m6 (hf : Test f) (ha : 0 < A) : Test (cS f A) :=
 ⟨(hf.e6.div_const _).min measurable_const,
   fun x => le_min (div_nonneg (hf.nn x) ha.le) zero_le_one,
   1,fun _ => min_le_right _ _⟩
lemma Test.vR (hf : Test f) (ha : 0 < A) :
  (∫ x, cS f A x ∂uniform) ≤ (∫ x, f x ∂uniform)/A := by
 rw [← integral_div]
 exact integral_mono (hf.m6 ha).int (hf.int.div_const A) (fun _ => min_le_left _ _)
lemma Test.nf (hf : Test f) (ha : 0 < cQ f) :
  (∫ x, cS f (cQ f) x ∂uniform) = (∫ x, f x ∂uniform)/cQ f := by
 rw [← integral_div]
 apply integral_congr_ae
 filter_upwards [c9] with x hx
 exact min_eq_left ((div_le_one ha).mpr (hf.k3 hx))
lemma iY (ha : 0 < A) (ht : t ≤ 1) : gp (cS f A) t = gp f (t*A) := by
 ext x
 simp only [gp,cS,Set.mem_inter_iff,Set.mem_ofPred_eq,le_min_iff,ht,and_true,
  le_div_iff₀ ha]
lemma iS (ha : 0 < cQ f) (ht : t < 1) :
  (gp (cS f (cQ f)) t).Nonempty := by
 rw [iY ha ht.le]
 have hx : (f '' interval).Nonempty := Set.Nonempty.image f
  (Set.nonempty_Ioo.mpr (by linarith [pi_pos]))
 by_contra hh
 have hp : cQ f ≤ t * cQ f := by
  apply csSup_le hx
  rintro _ ⟨x,hx,rfl⟩
  exact le_of_not_ge fun he => hh ⟨x,he,hx⟩
 exact hp.not_gt (mul_lt_of_lt_one_left ha ht)
end ab.ak
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}
def Between (a b : ℝ) (f g h : ℝ → ℝ) :=
 ∀ x y, eB a b (f x) (g y) (h (a*x+b*y))
lemma nG (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
  (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hz : log C = a*log A + b*log B)
  (ht : 0 < t) (hx : t*A ≤ x) (hy : t*B ≤ y)
  {z : ℝ} (h : eB a b x y z) : t*C ≤ z := by
 have hl := mul_pos ht hA
 have hr := mul_pos ht hB
 obtain ⟨hp,hq⟩ := h (hl.trans_le hx) (hr.trans_le hy)
 rw [← log_le_log_iff (mul_pos ht hC) hp,log_mul ht.ne' hC.ne',hz]
 have hh := add_le_add (mul_le_mul_of_nonneg_left (log_le_log hl hx) ha.le)
  (mul_le_mul_of_nonneg_left (log_le_log hr hy) hb.le)
 rw [log_mul ht.ne' hA.ne',log_mul ht.ne' hB.ne'] at hh
 linarith only [hh,hq,congrArg (fun u : ℝ => u*log t) he]
lemma sF (hf : Test f) (hg : Test g) (hh : Test h) (hs : Slice h)
  (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
  (hA : 0 < cQ f) (hB : 0 < cQ g) (hC : 0 < C)
  (hz : log C = a*log (cQ f) + b*log (cQ g))
  (hi : Between a b f g h) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
  a*eZ (cS f (cQ f)) t + b*eZ (cS g (cQ g)) t ≤
   eZ (cS h C) t := by
 rw [et (hf.m6 hA).e6,et (hg.m6 hB).e6,
  et (hh.m6 hC).e6,← mul_div_assoc,← mul_div_assoc,← add_div]
 apply div_le_div_of_nonneg_right _ pi_pos.le
 refine os Set.inter_subset_right Set.inter_subset_right Set.inter_subset_right
  (iS hA ht.2) (iS hB ht.2) ha hb ?_ ?_
 ·rw [iY hC ht.2.le]
  exact nx hs (mul_pos ht.1 hC)
 rw [iY hA ht.2.le,iY hB ht.2.le,iY hC ht.2.le]
 intro x hx y hy
 exact ⟨nG ha hb he hA hB hC hz ht.1 hx.1 hy.1 (hi _ _),
  gB hx.2 hy.2 ha.le hb.le he⟩
lemma kg (hf : Test f) (hg : Test g) (hh : Test h) (hs : Slice h)
  (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
  (hA : 0 < cQ f) (hB : 0 < cQ g) (hC : 0 < C)
  (hz : log C = a*log (cQ f) + b*log (cQ g))
  (hi : Between a b f g h) :
  a*((∫ x, f x ∂uniform)/cQ f) + b*((∫ x, g x ∂uniform)/cQ g) ≤
   (∫ x, h x ∂uniform)/C := by
 refine le_trans ?_ (hh.vR hC)
 rw [← hf.nf hA,← hg.nf hB,
  (hf.m6 hA).rV (fun _ _ => min_le_right _ _),
  (hg.m6 hB).rV (fun _ _ => min_le_right _ _),
  (hh.m6 hC).rV (fun _ _ => min_le_right _ _),
  ← integral_const_mul,← integral_const_mul,
  ← integral_add ((dR _).const_mul _) ((dR _).const_mul _)]
 apply integral_mono_ae (((dR _).const_mul _).add ((dR _).const_mul _))
  (dR _)
 filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
 exact sF hf hg hh hs ha hb he hA hB hC hz hi ht
end ab.ak
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}
lemma qt (ha : 0 < a) (hb : 0 < b) (he : a+b = 1) (hx : 0 < x)
  (hy : 0 < y) (hs : a*x+b*y ≤ t) : a * log x + b * log y ≤ log t := by
 have ht : 0 < t := lt_of_lt_of_le (by positivity) hs
 have hu (z : ℝ) (hz : 0 < z) : (log z-log t)*t ≤ z-t := by
  have hr := log_le_sub_one_of_pos (div_pos hz ht)
  rw [log_div hz.ne' ht.ne',div_sub_one ht.ne'] at hr
  exact (le_div_iff₀ ht).mp hr
 apply le_of_mul_le_mul_right _ ht
 linarith only [mul_le_mul_of_nonneg_left (hu x hx) ha.le,
  mul_le_mul_of_nonneg_left (hu y hy) hb.le,hs,congrArg (· * t) he,
  congrArg (· * (log t*t)) he]
lemma lD (hf : Test f) (hg : Test g) (hh : Test h) (hs : Slice h)
  (ha : 0 < a) (hb : 0 < b) (he : a+b = 1) (hi : Between a b f g h) :
  eB a b (∫ x, f x ∂uniform) (∫ x, g x ∂uniform) (∫ x, h x ∂uniform) := by
 intro hx hy
 have hA := hf.pH hx
 have hB := hg.pH hy
 let C := exp (a*log (cQ f)+b*log (cQ g))
 have hC : 0 < C := exp_pos _
 have hz : log C = a*log (cQ f)+b*log (cQ g) := log_exp _
 have hw := kg hf hg hh hs ha hb he hA hB hC hz hi
 have h1 := div_pos hx hA
 have h2 := div_pos hy hB
 have hp : 0 < ∫ x, h x ∂uniform :=
  by simpa only [zero_mul] using (lt_div_iff₀ hC).mp ((show 0 < a*((∫ x, f x ∂uniform)/cQ f) + b*((∫ x, g x ∂uniform)/cQ g) by positivity).trans_le hw)
 have hl := qt ha hb he h1 h2 hw
 rw [log_div hx.ne' hA.ne',log_div hy.ne' hB.ne',log_div hp.ne' hC.ne',hz] at hl
 exact ⟨hp,by linarith only [hl]⟩
end ab.ak
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {V : Type} {S : Finset V} {i : V}
 {U : ℝ → (V → ℝ) → ℝ} {a b t u v : ℝ} {x y : V → ℝ}
def c3 (a b : ℝ) (x y : V → ℝ) := fun i => a*x i+b*y i
def i0 (U : ℝ → (V → ℝ) → ℝ) :=
 ∀ (s t a b : ℝ) (x y : V → ℝ), 0 < a → 0 < b → a+b = 1 →
  eB a b (U s x) (U t y) (U (a*s+b*t) (c3 a b x y))
structure Family (U : ℝ → (V → ℝ) → ℝ) : Prop where
 e6 : ∀ t, Measurable (U t)
 nn : ∀ t x, 0 ≤ U t x
 bd : ∃ M, ∀ t x, U t x ≤ M
 shape : i0 U
def dP (U : ℝ → (V → ℝ) → ℝ) (i : V) (t : ℝ) (x : V → ℝ) (u : ℝ) :=
 U t (Function.update x i u)
lemma Family.test (h : Family U) (i : V) (t : ℝ) (x : V → ℝ) :
  Test (dP U i t x) := by
 obtain ⟨M,hM⟩ := h.bd
 exact ⟨(h.e6 _).comp (by fun_prop),fun _ => h.nn _ _,M,fun _ => hM _ _⟩
lemma fe (i : V) (x y : V → ℝ) (a b u v : ℝ) :
  c3 a b (Function.update x i u) (Function.update y i v) =
  Function.update (c3 a b x y) i (a*u+b*v) := by
 funext j
 by_cases hj : j = i
 ·subst j; simp [c3]
 simp [c3,hj]
lemma Family.between (h : Family U) (i : V) (s t : ℝ) (x y : V → ℝ)
  (ha : 0 < a) (hb : 0 < b) (he : a+b = 1) :
  Between a b (dP U i s x) (dP U i t y)
   (dP U i (a*s+b*t) (c3 a b x y)) := by
 intro u v
 have hh := h.shape s t a b (Function.update x i u) (Function.update y i v) ha hb he
 rwa [fe] at hh
lemma Family.slice (h : Family U) (i : V) (t : ℝ) (x : V → ℝ) :
  Slice (dP U i t x) := by
 intro u v a b ha hb he
 have hh := h.between i t t x x ha hb he u v
 have hs : c3 a b x x = x := by
  funext j
  rw [c3,← add_mul,he,one_mul]
 rwa [hs,← add_mul,he,one_mul] at hh
lemma Family.cI [Fintype V] (h : Family U) (i : V) :
  Family (fun t => af.cI i (U t)) := by
 constructor
 ·intro t; exact dL i (h.e6 t)
 ·intro t x; exact integral_nonneg fun _ => h.nn t _
 ·obtain ⟨M,hM⟩ := h.bd
  refine ⟨M,fun t x => ?_⟩
  have hh := integral_mono (h.test i t x).int (integrable_const M) (fun _ => hM t _)
  simpa only [integral_const,probReal_univ,one_smul,af.cI,dP] using hh
 intro s t a b x y ha hb he
 exact lD (h.test i s x) (h.test i t y)
  (h.test i _ _) (h.slice i _ _) ha hb he (h.between i s t x y ha hb he)
end ab.ak
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {V : Type} {S : Finset V} {i : V}
 {U : ℝ → (V → ℝ) → ℝ} {a b t u v : ℝ} {x y : V → ℝ}
def wU (U : ℝ → (V → ℝ) → ℝ) (S : Finset V) :=
 ∀ t x y, (∀ i ∈ S, x i = y i) → U t x = U t y
lemma wU.erase (h : wU U S) (i : V) :
  wU (fun t => af.cI i (U t)) (S.erase i) := by
 intro t x y he
 apply integral_congr_ae
 filter_upwards with w
 apply h
 intro j hj
 by_cases hn : j = i
 ·subst j; simp
 rw [Function.update_of_ne hn,Function.update_of_ne hn]
 exact he _ (mem_erase.mpr ⟨hn,hj⟩)
variable [Fintype V]
def a6 (U : ℝ → (V → ℝ) → ℝ) (t : ℝ) := ∫ x, U t x ∂box V
lemma Family.int (h : Family U) (t : ℝ) : Integrable (U t) (box V) := by
 obtain ⟨M,hM⟩ := h.bd
 refine bg (h.e6 t) (c:=M) ?_
 intro x _
 rw [abs_of_nonneg (h.nn _ _)]
 exact hM _ _
lemma Family.integrate (h : Family U) (hi : wU U S) : Slice (a6 U) := by
 induction S using Finset.induction_on generalizing U with
 | empty =>
  have he : a6 U = fun t => U t 0 := by
   ext t
   have hh : U t = fun _ => U t 0 := funext fun x => hi t x _ (by simp)
   rw [a6,hh,integral_const,probReal_univ,one_smul]
  rw [he]
  intro u v a b ha hb he
  have hh := h.shape u v a b 0 0 ha hb he
  have hz : c3 a b (0 : V → ℝ) 0 = 0 := by ext; simp [c3]
  rwa [hz] at hh
 | @insert i S hn ih =>
  have hh := hi.erase i
  rw [erase_insert hn] at hh
  have he : a6 U = a6 (fun t => af.cI i (U t)) :=
   funext fun t => b0 i (h.e6 t) (h.int t)
  rw [he]
  exact ih (h.cI i) hh
lemma Family.jm (h : Family U) : Slice (ab.ak.a6 U) :=
 h.integrate (S:=univ) (fun _ _ _ he => congrArg _ (funext fun i => he i (mem_univ _)))
lemma my (h : Family U) (hs : ∀ t x, U (-t) (-x) = U t x) (t : ℝ) :
  a6 U (-t) = a6 U t := by
 have he : pm (fun _ : V => false) = fun x => -x := by ext; simp [pm]
 have hp := eo (fun _ : V => false)
 rw [he] at hp
 rw [a6,← bC hp (h.e6 (-t)),a6]
 simp_rw [hs]
lemma rH (hh : Slice f) (he : ∀ t, f (-t) = f t) (hn : ∀ t, 0 ≤ f t) :
  AntitoneOn f (Set.Ici 0) := by
 intro s hs t ht hst
 rcases hst.eq_or_lt with h|h
 ·rw [h]
 by_cases hf : 0 < f t
 ·have ht' : 0 < t := lt_of_le_of_lt hs h
  let a := (t-s)/(2*t)
  let b := (t+s)/(2*t)
  have ha : 0 < a := div_pos (sub_pos.mpr h) (by positivity)
  have hb : 0 < b := div_pos (add_pos_of_pos_of_nonneg ht' hs) (by positivity)
  have hab : a+b = 1 := by unfold a b; field_simp; ring
  have heq : a*(-t)+b*t = s := by unfold a b; field_simp; ring
  have h1 := hh (-t) t a b ha hb hab
  rw [he t,heq] at h1
  exact jW ha hb hab hf le_rfl le_rfl h1
 ·exact (le_of_not_gt hf).trans (hn s)
end ab.ak
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
def dk (G : SimpleGraph V) (S : Finset V) :=
 (cM S).filter (fun e => G.Adj e.1 e.2)
def energy (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :=
 ∑ e ∈ dk G S, (x e.1 - x e.2)^2
def iK (G : SimpleGraph V) (S : Finset V) (i j : V) (r : ℝ) :=
 ∀ x, (x i-x j)^2 ≤ r * energy G S x
lemma eT {e : V × V} (h : e ∈ dk G S) :
  e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧ G.Adj e.1 e.2 := by
 obtain ⟨he,hh⟩ := mem_filter.mp h
 obtain ⟨h1,h2,h3⟩ := aD he
 exact ⟨h1,h2,h3,hh⟩
lemma g9 (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :
  form G S x = ∏ e ∈ dk G S, cos (x e.1-x e.2) := by
 rw [dk,prod_filter]; rfl
lemma i5 (G : SimpleGraph V) (h : short S x) :
  log (form G S x) = ∑ e ∈ dk G S, log (cos (x e.1 - x e.2)) := by
 rw [g9,Real.log_prod]
 exact fun e he => (gu h (eT he).1 (eT he).2.1).ne'
omit [Fintype V] in
lemma m8 (a b : ℝ) (x y : V → ℝ) (i j : V) :
  c3 a b x y i - c3 a b x y j = a*(x i-x j) + b*(y i-y j) := by
 unfold c3; ring
omit [Fintype V] in
lemma jU (hx : short S x) (hy : short S y) (ha : 0 ≤ a) (hb : 0 ≤ b)
  (he : a+b = 1) : short S (c3 a b x y) := by
 intro i hi j hj
 rw [m8]
 exact abs_lt.mpr (gB (abs_lt.mp (hx _ hi _ hj)) (abs_lt.mp (hy _ hi _ hj)) ha hb he)
lemma oc (G : SimpleGraph V) (hx : short S x) (hy : short S y)
  (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
  a*log (form G S x) + b*log (form G S y) + a*b/2 * energy G S (x-y) ≤
  log (form G S (c3 a b x y)) := by
 rw [i5 G hx,i5 G hy,i5 G (jU hx hy ha hb he),energy,
  mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
 refine sum_le_sum fun e hu => ?_
 obtain ⟨hi,hj,_⟩ := eT hu
 rw [m8,Pi.sub_apply,Pi.sub_apply,show x e.1-y e.1-(x e.2-y e.2) =
   (x e.1-x e.2)-(y e.1-y e.2) by ring]
 exact kM (abs_lt.mp (hx _ hi _ hj)) (abs_lt.mp (hy _ hi _ hj)) ha hb he
end ab.af
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}
variable {r : ℝ}
def normal (r x : ℝ) := exp (-(1/(2*r))*x^2)
def ew (r t x : ℝ) := exp (r/2*(t^2-1) - (1/(2*r))*x^2)
def aS (r t x : ℝ) := ew r t x * (r*t*cos (t*x) - x*sin (t*x))
lemma r3 (r t x : ℝ) :
  HasDerivAt (fun u => ew r u x * cos (u*x)) (aS r t x) t := by
 have z := hasDerivAt_id' t
 have he := (((((z.pow 2).sub_const 1).const_mul (r/2)).sub_const
  (1/(2*r)*x^2)).exp).mul (z.mul_const x).cos
 unfold aS ew
 convert! he using 1
 norm_num
 ring
lemma qH (hr : 0 < r) (t x : ℝ) :
  HasDerivAt (fun y => r * ew r t y * sin (t*y)) (aS r t x) x := by
 have z := hasDerivAt_id' x
 have he := (((((z.pow 2).const_mul (1/(2*r))).const_sub
  (r/2*(t^2-1))).exp).const_mul r).mul (z.const_mul t).sin
 unfold aS ew
 convert! he using 1
 norm_num
 field_simp
 ring
lemma jg (r x : ℝ) :
  (∫ t in (0:ℝ)..1, aS r t x) = normal r x * (cos x - exp (-r/2)) := by
 have hc : Continuous (fun t => aS r t x) := by unfold aS ew; fun_prop
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => r3 r t x)
  (hc.intervalIntegrable _ _)]
 simp only [ew,normal,one_mul,zero_mul,cos_zero,mul_one,one_pow,sub_self,mul_zero,
  zero_sub,zero_pow (by decide : (2:ℕ) ≠ 0),← neg_mul]
 rw [show r/2 * -1 - 1/(2*r)*x^2 = -(1/(2*r))*x^2 + -r/2 by ring,exp_add]
 ring
end ab.ak
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}
variable {r : ℝ}
lemma iR (hr : 0 < r) (ht : t ∈ Set.Icc (0:ℝ) 1) :
  0 ≤ ∫ x in (-(π/2))..(π/2), aS r t x := by
 have hc : Continuous (aS r t) := by unfold aS ew; fun_prop
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => qH hr t x)
  (hc.intervalIntegrable _ _),mul_neg,sin_neg]
 have h := sin_nonneg_of_nonneg_of_le_pi (x:=t*(π/2))
  (mul_nonneg ht.1 (by positivity)) (by nlinarith [ht.2,pi_pos])
 unfold ew
 apply sub_nonneg.mpr
 exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr h))
  (by positivity)
lemma km (hr : 0 < r) :
  0 ≤ ∫ x, normal r x * (cos x - exp (-r/2)) ∂uniform := by
 have hc : Continuous (Function.uncurry (aS r)) := by
  unfold Function.uncurry aS ew
  fun_prop
 have hf : IntegrableOn (Function.uncurry (aS r))
   (Set.uIoc 0 1 ×ˢ Set.uIoc (-(π/2)) (π/2)) :=
  (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
 have he := intervalIntegral_intervalIntegral_swap hf
 simp_rw [jg] at he
 rw [aF,← he]
 exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one
  (fun _ ht => iR hr ht)) pi_pos.le
lemma iI (hr : 0 < r) :
  Integrable (fun x => normal r x * (cos x - exp (-r/2))) uniform := by
 apply Integrable.of_bound (by unfold normal; fun_prop) 2
 filter_upwards with x
 have hn : normal r x ≤ 1 := exp_le_one_iff.mpr
  (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (sq_nonneg _))
 have ha : |cos x-exp (-r/2)| ≤ 2 := (abs_sub _ _).trans
  (by rw [abs_of_pos (exp_pos _)]; linarith [abs_cos_le_one x,
    exp_le_one_iff.mpr (by linarith : -r/2 ≤ 0)])
 rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < normal r x from exp_pos _)]
 exact (mul_le_of_le_one_left (abs_nonneg _) hn).trans ha
end ab.ak
namespace ab.ak
open Real Finset
open scoped Classical
open MeasureTheory
open scoped ENNReal
open ab.af
variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}
variable {r : ℝ}
lemma nW (hr : 0 < r) (hs : Slice f) (he : ∀ t, f (-t) = f t)
  (hn : ∀ t, 0 ≤ f t) (hx : x ∈ interval) :
  f (arccos (exp (-r/2))) * (normal r x * (cos x - exp (-r/2))) ≤
   (normal r x * f x) * (cos x - exp (-r/2)) := by
 let y := arccos (exp (-r/2))
 have hp : 0 < exp (-r/2) := exp_pos _
 have hu : exp (-r/2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
 have hc : cos y = exp (-r/2) := cos_arccos (by linarith) hu
 have hy : 0 ≤ y := arccos_nonneg _
 have hf : f |x| = f x := by
  rcases le_total 0 x with h|h
  ·rw [abs_of_nonneg h]
  ·rw [abs_of_nonpos h,he]
 have hl := rH hs he hn
 have ht : 0 < normal r x := exp_pos _
 have hq : |x| ≤ π := by linarith [(abs_lt.mpr hx : |x| < π/2),pi_pos]
 have hm : 0 ≤ (f x - f y)*(cos x - exp (-r/2)) := by
  rcases le_total |x| y with h|h
  ·have ha := hl (abs_nonneg x) hy h
   rw [hf] at ha
   have hb := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (arccos_le_pi _) h
   rw [hc,cos_abs] at hb
   exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  ·have ha := hl hy (abs_nonneg x) h
   rw [hf] at ha
   have hb := cos_le_cos_of_nonneg_of_le_pi hy hq h
   rw [hc,cos_abs] at hb
   exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)
 change f y * _ ≤ _
 linarith only [mul_nonneg ht.le hm]
lemma kW (hr : 0 < r) (hs : Slice f) (he : ∀ t, f (-t) = f t)
  (hn : ∀ t, 0 ≤ f t) (hg : Integrable g uniform)
  (hgf : ∀ x, g x = normal r x * f x)
  (hk : Integrable (fun x => g x * cos x) uniform) :
  exp (-r/2) * (∫ t, g t ∂uniform) ≤ ∫ t, g t * cos t ∂uniform := by
 apply sub_nonneg.mp
 rw [mul_comm,← integral_mul_const,← integral_sub hk (hg.mul_const _)]
 have hh := integral_mono_ae ((iI hr).const_mul (f (arccos (exp (-r/2)))))
  (hk.sub (hg.mul_const (exp (-r/2)))) (by
    filter_upwards [c9] with x hx
    simp only [Pi.sub_apply,← mul_sub,hgf x]
    exact nW hr hs he hn hx)
 rw [integral_const_mul] at hh
 exact (mul_nonneg (hn _) (km hr)).trans hh
end ab.ak
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
def place (o i j : V) (t : ℝ) (x : V → ℝ) :=
 Function.update (Function.update x o 0) i (x j+t)
def bf (G : SimpleGraph V) (S : Finset V) (o i j : V) (t : ℝ) (x : V → ℝ) :=
 au G 0 S (place o i j t x)
def aV (G : SimpleGraph V) (S : Finset V) (o i j : V) (r t : ℝ) (x : V → ℝ) :=
 exp (1/(2*r)*t^2) * bf G S o i j t x
omit [Fintype V] in
lemma gn (hji : j ≠ i) (hjo : j ≠ o) (t : ℝ) (x : V → ℝ) :
  place o i j t x i - place o i j t x j = t := by
 simp [place,hji,hjo]
omit [Fintype V] in
lemma jM (o i j : V) (s t a b : ℝ) (x y : V → ℝ) :
  place o i j (a*s+b*t) (c3 a b x y) =
   c3 a b (place o i j s x) (place o i j t y) := by
 rw [place,place,place,fe,fe]
 simp only [mul_zero,add_zero]
 congr 1
 unfold c3; ring
omit [Fintype V] in
lemma tw (o i j : V) (t : ℝ) (x : V → ℝ) : place o i j (-t) (-x) = -place o i j t x := by
 funext k
 by_cases h : k = i
 ·subst k; simp [place,add_comm]
 by_cases h' : k = o
 ·subst k; simp [place,h]
 simp [place,h,h']
lemma dT (G : SimpleGraph V) (S : Finset V) (o i j : V) (t : ℝ) (x : V → ℝ) :
  bf G S o i j t x = if short S (place o i j t x) then
   form G S (place o i j t x) else 0 := by simp [bf,au]
lemma m1 (G : SimpleGraph V) (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i)
  (hjo : j ≠ o) (ht : t ∉ interval) (x : V → ℝ) : bf G S o i j t x = 0 := by
 rw [dT,if_neg]
 intro h
 apply ht
 have hh := h _ hi _ hj
 rw [gn hji hjo] at hh
 exact abs_lt.mp hh
lemma mc (G : SimpleGraph V) (S : Finset V) (o i j : V) (r t : ℝ) (x : V → ℝ) :
  aV G S o i j r (-t) (-x) = aV G S o i j r t x := by
 have hf (x : V → ℝ) : form G S (-x) = form G S x := by
  rw [g9,g9]
  exact prod_congr rfl fun e _ => by rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,← neg_sub,cos_neg]
 have hs (x : V → ℝ) : short S (-x) ↔ short S x := by
  simp only [short,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
 rw [aV,aV,dT,dT,neg_sq,tw,hf,hs]
lemma lC (G : SimpleGraph V) (S : Finset V) (o i j : V) :
  Measurable (fun p : ℝ × (V → ℝ) => bf G S o i j p.1 p.2) :=
 (a0 G 0 S).comp (g:=au G 0 S)
   (f:=fun p : ℝ × (V → ℝ) => place o i j p.1 p.2) (by unfold place; fun_prop)
lemma jq (G : SimpleGraph V) (S : Finset V) (o i j : V) :
  Integrable (fun p : ℝ × (V → ℝ) => bf G S o i j p.1 p.2) (uniform.prod (box V)) :=
 Integrable.of_bound (lC G S o i j).aestronglyMeasurable 1
  (Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]; exact dc G le_rfl S _)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
lemma dK (G : SimpleGraph V) (r : ℝ) (h : short S (place o i j t x)) :
  0 < aV G S o i j r t x ∧
  log (aV G S o i j r t x) = 1/(2*r)*t^2 + log (form G S (place o i j t x)) := by
 rw [aV,dT,if_pos h,log_mul (exp_pos _).ne' (cb G h).ne',log_exp]
 exact ⟨mul_pos (exp_pos _) (cb _ h),rfl⟩
lemma gk (h : 0 < aV G S o i j r t x) : short S (place o i j t x) := by
 by_contra hh
 rw [aV,dT,if_neg hh,mul_zero] at h
 exact lt_irrefl _ h
omit [Fintype V] in
lemma r5 {s E : ℝ} (hr : 0 < r) (h : (s-t)^2 ≤ r*E)
  (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
  a*(1/(2*r)*s^2) + b*(1/(2*r)*t^2) ≤ 1/(2*r)*(a*s+b*t)^2 + a*b/2*E := by
 have h' := mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)
 field_simp
 rw [show b = 1-a by linarith] at h' ⊢
 linarith only [h']
lemma oB (hr : 0 < r) (hji : j ≠ i) (hjo : j ≠ o) (h : iK G S i j r) :
  i0 (aV G S o i j r) := by
 intro s t a b x y ha hb he hx hy
 have hs := gk hx
 have ht := gk hy
 have hm := jU hs ht ha.le hb.le he
 rw [← jM] at hm
 refine ⟨(dK G r hm).1,?_⟩
 rw [(dK G r hs).2,(dK G r ht).2,(dK G r hm).2,jM]
 have hc := h (place o i j s x - place o i j t y)
 rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,gn hji hjo,gn hji hjo] at hc
 linarith only [r5 hr hc ha.le hb.le he,oc G hs ht ha.le hb.le he]
lemma kc (hr : 0 < r) (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (hjo : j ≠ o)
  (h : iK G S i j r) : Family (aV G S o i j r) := by
 constructor
 ·intro t
  exact measurable_const.mul ((lC G S o i j).comp (measurable_const.prodMk measurable_id))
 ·exact fun _ _ => mul_nonneg (exp_pos _).le (ea G 0 S _)
 ·refine ⟨exp (1/(2*r)*(π/2)^2),fun t x => ?_⟩
  rw [aV]
  by_cases ht : t ∈ interval
  ·have h1 : bf G S o i j t x ≤ 1 :=
    (le_abs_self _).trans (dc G le_rfl S _)
   apply le_trans (mul_le_of_le_one_right (exp_pos _).le h1)
   exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((abs_lt.mpr ht).le.trans (le_abs_self _))) (by positivity))
  ·rw [m1 G hi hj hji hjo ht,mul_zero]
   exact (exp_pos _).le
 ·exact oB hr hji hjo h
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
lemma pk (G : SimpleGraph V) (ho : o ∈ S) (hi : i ∈ S) (hj : j ∈ S)
  (hio : i ≠ o) (hji : j ≠ i) (hjo : j ≠ o) (x : V → ℝ) :
  (∫ t, bO G S o (Function.update x i t) ∂uniform) =
  ∫ t, bf G S o i j t x ∂uniform := by
 let f := fun t => bO G S o (Function.update x i t)
 have hf : Measurable f := (a0 G 0 S).comp
  (f:=fun t => Function.update (Function.update x i t) o 0) (by fun_prop)
 have hn (t : ℝ) (ht : t ∉ interval) : f t = 0 := by
  apply head_zero G ho
  intro h
  exact ht (by simpa only [Function.update_self] using pu.mp h i (mem_erase.mpr ⟨hio,hi⟩))
 have he (t : ℝ) : bf G S o i j t x = f (x j+t) := by
  unfold bf place f bO
  rw [Function.update_comm hio]
 have hs : MeasurePreserving (fun t => x j+t) line line :=
  (measurePreserving_add_left (volume : Measure ℝ) (x j)).smul_measure _
 rw [← gX,setIntegral_eq_integral_of_forall_compl_eq_zero hn,
  setIntegral_eq_integral_of_forall_compl_eq_zero
   (fun t ht => m1 G hi hj hji hjo ht x)]
 simp_rw [he]
 exact (bC hs hf).symm
lemma gN (G : SimpleGraph V) (ho : o ∈ S) (hi : i ∈ S) (hj : j ∈ S)
  (hio : i ≠ o) (hji : j ≠ i) (hjo : j ≠ o) :
  J G S o = ∫ t, a6 (bf G S o i j) t ∂uniform := by
 have hm : Measurable (bO G S o) :=
  (a0 G 0 S).comp (f:=fun x => Function.update x o 0) (by fun_prop)
 rw [J,b0 i hm (dw G S o)]
 simp_rw [pk G ho hi hj hio hji hjo]
 exact (integral_integral_swap (f:=bf G S o i j) (jq G S o i j)).symm
lemma nR (G : SimpleGraph V) (S : Finset V) (o i j : V) (r t : ℝ) :
  a6 (bf G S o i j) t = normal r t * a6 (aV G S o i j r) t := by
 unfold a6 aV normal
 rw [integral_const_mul,← mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
def fill (G : SimpleGraph V) (i j : V) := G ⊔ SimpleGraph.edge i j
omit [Fintype V] in
lemma fW {u w : V} (hji : j ≠ i) : (fill G i j).Adj u w ↔
  G.Adj u w ∨ u = i ∧ w = j ∨ u = j ∧ w = i := by
 rw [fill,SimpleGraph.sup_adj,SimpleGraph.edge_adj]
 grind
omit [Fintype V] in
lemma tY (G : SimpleGraph V) (i j : V) : fill G i j = fill G j i := by
 ext u w; simp only [fill,SimpleGraph.sup_adj,SimpleGraph.edge_adj]
 tauto
lemma th (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (h : ¬G.Adj i j) (x : V → ℝ) :
  form (fill G i j) S x = form G S x * cos (x i-x j) := by
 let A := S.erase i
 have hn : i ∉ A := notMem_erase _ _
 have hm : j ∈ A := mem_erase.mpr ⟨hji,hj⟩
 have h1 : form (fill G i j) A x = form G A x := by
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨ha,hb,_⟩ := aD hp
  simp [fp,fW hji,(mem_erase.mp ha).1,(mem_erase.mp hb).1]
 have h2 : (∏ k ∈ A, fp (fill G i j) x i k) =
   (∏ k ∈ A, fp G x i k) * cos (x i-x j) := by
  have he : ∏ k ∈ A.erase j, fp (fill G i j) x i k = ∏ k ∈ A.erase j, fp G x i k := by
   refine prod_congr rfl fun k hk => ?_
   simp [fp,fW hji,hji.symm,(mem_erase.mp hk).1]
  rw [← prod_erase_mul _ _ hm,← prod_erase_mul A (fun k => fp G x i k) hm,he]
  simp [fp,fW hji,h]
 have he : insert i A = S := insert_erase hi
 rw [← he,cP _ _ hn,cP _ _ hn,h1,h2,mul_right_comm]
lemma lY (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (hjo : j ≠ o)
  (h : ¬G.Adj i j) (t : ℝ) :
  a6 (bf (fill G i j) S o i j) t = a6 (bf G S o i j) t * cos t := by
 rw [a6,a6,← integral_mul_const]
 apply integral_congr_ae
 filter_upwards with x
 rw [dT,dT,th hi hj hji h,gn hji hjo]
 split <;> simp
lemma mw (hr : 0 < r) (ho : o ∈ S) (hi : i ∈ S) (hj : j ∈ S)
  (hio : i ≠ o) (hji : j ≠ i) (hjo : j ≠ o) (h : ¬G.Adj i j) (hc : iK G S i j r) :
  exp (-r/2) * J G S o ≤ J (fill G i j) S o := by
 have hf := kc hr hi hj hji hjo hc
 rw [gN G ho hi hj hio hji hjo,gN _ ho hi hj hio hji hjo]
 simp_rw [lY hi hj hji hjo h]
 refine kW hr hf.jm (my hf (mc _ _ _ _ _ _))
  (fun _ => integral_nonneg (hf.nn _)) (jq G S o i j).integral_prod_left
  (nR G S o i j r) ?_
 simp_rw [← lY hi hj hji hjo h]
 exact (jq _ _ _ _ _).integral_prod_left
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
def b4 (G : SimpleGraph V) (S : Finset V) (i : V) := S.filter (Gᶜ.Adj i)
def aP (G : SimpleGraph V) (S : Finset V) (i : V) := (b4 G S i).card
def eu (G : SimpleGraph V) (S : Finset V) (i : V) := (S.card:ℝ) - aP G S i
def bo (G : SimpleGraph V) (S W : Finset V) :=
 ∀ ⦃i j⦄, i ∈ S → j ∈ S → i ≠ j → ¬ G.Adj i j → i ∈ W
omit [Fintype V] in
lemma bF : j ∈ b4 G S i ↔ j ∈ S ∧ i ≠ j ∧ ¬ G.Adj i j := by
 simp [b4,SimpleGraph.compl_adj]
omit [Fintype V] in
lemma jh (G : SimpleGraph V) (S : Finset V) (i : V) : i ∉ b4 G S i :=
 fun hi => (bF.mp hi).2.1 rfl
omit [Fintype V] in
lemma f9 (G : SimpleGraph V) (S : Finset V) (i : V) : b4 G S i ⊆ S :=
 filter_subset _ _
omit [Fintype V] in
lemma bo.restrict (h : bo G S W) (hs : T ⊆ S) : bo G T W :=
 fun _ _ hi hj => h (hs hi) (hs hj)
omit [Fintype V] in
lemma bo.uJ (h : bo G S W) (hle : G ≤ H) : bo H S W :=
 fun _ _ hi hj hn ha => h hi hj hn (fun hx => ha (hle hx))
omit [Fintype V] in
lemma cK (G : SimpleGraph V) (hi : i ∈ S) : 0 < eu G S i := by
 rw [eu,sub_pos,Nat.cast_lt]
 exact card_lt_card ⟨f9 G S i,fun h => jh G S i (h hi)⟩
def bQ (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :=
 energy G S x + (∑ i ∈ S, x i)^2
lemma cW (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :
  bQ G S x = S.card * (∑ i ∈ S, x i^2) - energy Gᶜ S x := by
 have he : energy G S x + energy Gᶜ S x = ∑ e ∈ cM S, (x e.1 - x e.2)^2 := by
  rw [energy,energy,dk,dk,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  by_cases h : G.Adj e.1 e.2 <;> simp [h,SimpleGraph.compl_adj,(aD he).2.2]
 rw [bQ,← cf,← he]; ring
lemma tp {e : V × V} (he : e ∈ dk G S) : e ∈ cM S :=
 (mem_filter.mp he).1
lemma kD (h : bo G S W) (hl : l ≤ S.card - (W.card:ℝ)) (x : V → ℝ) :
  l * (∑ i ∈ S, x i^2) ≤ bQ G S x := by
 have hs : dk Gᶜ S ⊆ cM (S ∩ W) := by
  intro e he
  obtain ⟨hi,hj,hn,ha⟩ := eT he
  have hp := (SimpleGraph.compl_adj G _ _).mp ha
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨hi,h hi hj hn hp.2⟩,
   mem_inter.mpr ⟨hj,h hj hi hn.symm (fun h => hp.2 h.symm)⟩⟩,
   (mem_filter.mp (tp he)).2⟩
 have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun e : V × V => (x e.1-x e.2)^2)
  hs (fun _ _ _ => sq_nonneg _)
 have h2 : (S ∩ W).card * (∑ i ∈ S ∩ W, x i^2) ≤
   (W.card:ℝ) * (∑ i ∈ S, x i^2) :=
  mul_le_mul (Nat.cast_le.mpr (card_le_card inter_subset_right))
   (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => sq_nonneg _))
   (by positivity) (by positivity)
 rw [cW,le_sub_iff_add_le]
 unfold energy
 linarith only [h1,h2,cf (S ∩ W) x,sq_nonneg (∑ i ∈ S ∩ W, x i),
  mul_le_mul_of_nonneg_right hl (show 0 ≤ ∑ i ∈ S, x i^2 by positivity)]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
omit [Fintype V] in
lemma nj (f : ℝ → ℝ) (x : V → ℝ) (i : V) (w : ℝ) (S : Finset V) :
  (∑ k ∈ S, f (Function.update x i w k)) =
    (∑ k ∈ S, f (x k)) + if i ∈ S then f w - f (x i) else 0 := by
 by_cases hi : i ∈ S
 ·have he : (∑ k ∈ S.erase i, f (Function.update x i w k)) =
    ∑ k ∈ S.erase i, f (x k) :=
   sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [← sum_erase_add _ _ hi,← sum_erase_add S (fun k => f (x k)) hi,he,
   Function.update_self,if_pos hi]
  ring
 rw [if_neg hi,add_zero]
 exact sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
def bA (G : SimpleGraph V) (x : V → ℝ) (i j : V) :=
 if G.Adj i j then (x i-x j)^2 else 0
lemma lh (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :
  energy G S x = ∑ e ∈ cM S, bA G x e.1 e.2 := by
 rw [energy,dk,sum_filter]; rfl
lemma ou (G : SimpleGraph V) (hi : i ∈ S) (x : V → ℝ) :
  energy G S x = (∑ k ∈ S, bA G x i k) + energy G (S.erase i) x := by
 have hs (u v : V) : bA G x u v = bA G x v u := by
  rw [bA,bA,G.adj_comm,← neg_sub,neg_sq]
 have he := bW (notMem_erase i S) (bA G x) hs
 rw [insert_erase hi] at he
 rw [lh,he,← sum_erase_add S (fun k => bA G x i k) hi,
  show bA G x i i = 0 by simp [bA],add_zero,lh]
lemma gP (G : SimpleGraph V) (hi : i ∈ S) (x : V → ℝ) :
  energy Gᶜ S x = (∑ k ∈ b4 G S i, (x i-x k)^2) + energy Gᶜ (S.erase i) x := by
 rw [ou Gᶜ hi,b4,sum_filter]
 congr 1
 refine sum_congr rfl fun k _ => ?_
 unfold bA
 split <;> rfl
lemma fT (G : SimpleGraph V) (hi : i ∈ S) (x : V → ℝ) (u : ℝ) :
  bQ G S (Function.update x i (x i+u)) =
   bQ G S x + eu G S i * (2*u*x i + u^2) + 2*u*(∑ k ∈ b4 G S i, x k) := by
 let y := Function.update x i (x i+u)
 have h1 : energy Gᶜ (S.erase i) y = energy Gᶜ (S.erase i) x := by
  exact sum_congr rfl fun e he => by
   obtain ⟨ha,hb,_⟩ := eT he
   unfold y
   rw [Function.update_of_ne (mem_erase.mp ha).1,Function.update_of_ne (mem_erase.mp hb).1]
 have h2 : (∑ k ∈ b4 G S i, (y i-y k)^2) =
   (∑ k ∈ b4 G S i, (x i-x k)^2) + (aP G S i:ℝ)*(2*u*x i+u^2) -
     2*u*(∑ k ∈ b4 G S i, x k) := by
  rw [aP,← nsmul_eq_mul,← sum_const,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  unfold y
  rw [Function.update_self,Function.update_of_ne (bF.mp hk).2.1.symm]
  ring
 rw [cW,cW,gP G hi,gP G hi x,h1,h2,
  nj (fun t => t^2) x i _ S,if_pos hi,eu]
 ring
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
omit [Fintype V] in
lemma lP (hl : 0 < l) (hu : 0 ≤ u) (hw : 0 ≤ w) (t : ℝ) :
  0 ≤ l*t^2 + 2*u*t - 2*w*t + (u^2+w^2)/l := by
 field_simp
 linarith only [sq_nonneg (l*t+u-w),mul_nonneg hu hw]
omit [Fintype V] in
lemma jE (hs : T ⊆ S) (u : ℝ) :
  (∑ k ∈ S, (if k ∈ T then u else 0)^2) = (T.card:ℝ)*u^2 := by
 simp only [ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,← sum_filter,
  filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]
omit [Fintype V] in
lemma iG (hs : T ⊆ S) (u : ℝ) (x : V → ℝ) :
  (∑ k ∈ S, 2*(if k ∈ T then u else 0)*x k) = 2*u*(∑ k ∈ T, x k) := by
 simp only [mul_ite,mul_zero,ite_mul,zero_mul,← sum_filter,
  filter_mem_eq_inter,inter_eq_right.mpr hs,mul_sum]
lemma kd (h : bo G S W) (hl : 0 < l) (hs : l ≤ S.card - (W.card:ℝ))
  (i j : V) (hu : 0 ≤ u) (hw : 0 ≤ w) (x : V → ℝ) :
  0 ≤ bQ G S x + 2*u*(∑ k ∈ b4 G S i, x k) - 2*w*(∑ k ∈ b4 G S j, x k) +
   (aP G S i * u^2 + aP G S j * w^2)/l := by
 have hp (k : V) := lP hl
  (show 0 ≤ if k ∈ b4 G S i then u else 0 by split <;> first | assumption | exact le_rfl)
  (show 0 ≤ if k ∈ b4 G S j then w else 0 by split <;> first | assumption | exact le_rfl) (x k)
 have hh := sum_nonneg (s:=S) (fun k _ => hp k)
 rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,
  iG (f9 _ _ _),iG (f9 _ _ _),
  ← sum_div,sum_add_distrib,jE (f9 _ _ _),jE (f9 _ _ _)] at hh
 unfold aP
 linarith only [hh,kD h hs x]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
omit [Fintype V] in
lemma hO (G : SimpleGraph V) (S : Finset V) (i j : V) (x : V → ℝ) (u : ℝ) :
  (∑ k ∈ b4 G S i, Function.update x j (x j+u) k) =
    (∑ k ∈ b4 G S i, x k) + if j ∈ b4 G S i then u else 0 := by
 simpa only [add_sub_cancel_left] using
  nj (fun t => t) x j (x j+u) (b4 G S i)
def eP (n e : ℕ) (l : ℝ) :=
 1/((n:ℝ)-e) + (1 + e/l) / ((n:ℝ)-e)^2
def cn (G : SimpleGraph V) (S : Finset V) (i j : V) (l : ℝ) :=
 eP S.card (aP G S i) l + eP S.card (aP G S j) l
omit [Fintype V] in
lemma i4 (hl : 0 < l) (G : SimpleGraph V) (hi : i ∈ S) :
  0 < eP S.card (aP G S i) l := by
 have hh := cK G hi
 unfold eu at hh
 unfold eP
 positivity
lemma md (h : bo G S W) (hl : 0 < l) (hs : l ≤ S.card - (W.card:ℝ))
  (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (ha : ¬G.Adj i j) (x : V → ℝ) :
  2*(x i-x j) ≤ bQ G S x + cn G S i j l := by
 let u := 1 / eu G S i
 let w := 1 / eu G S j
 let z := Function.update x i (x i + -u)
 let y := Function.update z j (z j + w)
 have hu : 0 < u := one_div_pos.mpr (cK G hi)
 have hw : 0 < w := one_div_pos.mpr (cK G hj)
 have hu' : eu G S i * u = 1 := mul_one_div_cancel (cK G hi).ne'
 have hw' : eu G S j * w = 1 := mul_one_div_cancel (cK G hj).ne'
 have hz : bQ G S z = bQ G S x - 2*x i + u - 2*u*(∑ k ∈ b4 G S i, x k) := by
  unfold z
  rw [fT G hi]
  linarith only [congrArg (fun t => t*x i) hu',congrArg (fun t => t*u) hu']
 have hy : bQ G S y = bQ G S z + 2*x j + w + 2*w*(∑ k ∈ b4 G S j, z k) := by
  unfold y
  rw [fT G hj,show z j = x j from Function.update_of_ne hji _ _]
  linarith only [congrArg (fun t => t*x j) hw',congrArg (fun t => t*w) hw']
 have hb : u+w+2*u*w + (aP G S i * u^2 + aP G S j * w^2)/l ≤ cn G S i j l := by
  have he : cn G S i j l =
    u+w+u^2+w^2+(aP G S i * u^2 + aP G S j * w^2)/l := by
   unfold cn eP u w eu
   simp only [div_pow]
   ring
  rw [he]; linarith only [sq_nonneg (u-w)]
 have he := kd h hl hs i j hu.le hw.le y
 have ei : (∑ k ∈ b4 G S i, y k) = (∑ k ∈ b4 G S i, x k) + w := by
  unfold y z
  rw [hO,if_pos (bF.mpr ⟨hj,hji.symm,ha⟩),
   hO,if_neg (jh _ _ _),add_zero]
 have ej : (∑ k ∈ b4 G S j, y k) = (∑ k ∈ b4 G S j, z k) := by
  unfold y
  rw [hO,if_neg (jh _ _ _),add_zero]
 rw [ei,ej,hy,hz] at he
 linarith only [hb,he]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
lemma ka (hi : i ∈ S)
  (h : ∀ x : V → ℝ, 2*(x i-x j) ≤ bQ G S x + r) (x : V → ℝ) (u : ℝ) :
  2*(u*(x i-x j)) ≤ u^2 * energy G S x + r := by
 let c := (∑ k ∈ S, x k) / (S.card:ℝ)
 let y := fun k => u*(x k-c)
 have hc : (S.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)).ne'
 have hy : ∑ k ∈ S, y k = 0 := by
  simp only [y,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,c,mul_div_cancel₀ _ hc,
   sub_self,mul_zero]
 have he : energy G S y = u^2 * energy G S x := by
  rw [energy,energy,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold y; ring
 have hh := h y
 rw [bQ,he,hy,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
 simpa only [y,← mul_sub,sub_sub_sub_cancel_right] using hh
lemma ic (hr : 0 < r) (hi : i ∈ S)
  (h : ∀ x : V → ℝ, 2*(x i-x j) ≤ bQ G S x + r) : iK G S i j r := by
 intro x
 have hn : 0 ≤ energy G S x := sum_nonneg fun _ _ => sq_nonneg _
 by_cases hx : x i-x j = 0
 ·rw [hx,zero_pow (by decide : 2 ≠ 0)]; exact mul_nonneg hr.le hn
 have hh := ka hi h x (r/(x i-x j))
 rw [div_mul_cancel₀ _ hx,div_pow,div_mul_eq_mul_div] at hh
 have ht : r ≤ r^2 * energy G S x / (x i-x j)^2 := by linarith only [hh]
 apply le_of_mul_le_mul_left _ hr
 linarith only [(le_div_iff₀ (sq_pos_of_ne_zero hx)).mp ht]
lemma ov (h : bo G S W) (hl : 0 < l) (hs : l ≤ S.card - (W.card:ℝ))
  (ho : o ∈ S) (hio : i ≠ o) (hjo : j ≠ o)
  (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (ha : ¬G.Adj i j) :
  exp (-(cn G S i j l)/2) * J G S o ≤ J (fill G i j) S o
   := by
 have hp := add_pos (i4 hl G hi) (i4 hl G hj)
 exact mw hp ho hi hj hio hji hjo ha
  (ic hp hi (md h hl hs hi hj hji ha))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
def bw (D E L : ℝ) := (3/4+E/(2*L))*(1+1/D)
def fu (N E L : ℝ) :=
 (log N - log (N-E))/2 + bw (N-E) E L * (1/(N-E)-1/N)
def bX (G : SimpleGraph V) (S : Finset V) (l : ℝ) :=
 ∑ i ∈ S, fu S.card (aP G S i) l
lemma m3 (N L : ℝ) : fu N 0 L = 0 := by simp [fu]
lemma la (hd : 0 < D) (he : 1 ≤ E) (hl : 0 < L) :
  bw (D+1) (E-1) L ≤ bw D E L := by
 unfold bw
 have h0 : 0 ≤ E-1 := sub_nonneg.mpr he
 exact mul_le_mul (by gcongr; linarith) (by gcongr; linarith) (by positivity) (by positivity)
lemma vn (hd : 0 < D) (E : ℝ) (hl : 0 < L) :
  (1/D + (1+E/L)/D^2)/2 ≤
  (log (D+1) - log D)/2 + bw D E L * (1/D-1/(D+1)) := by
 have hh := da.jl (show 0 ≤ 1/D by positivity)
 rw [show 1+1/D = (D+1)/D by field_simp,log_div (by positivity) hd.ne'] at hh
 suffices h : (1/D + (1+E/L)/D^2)/2 =
   (1/D-(1/D)^2/2)/2 + bw D E L * (1/D-1/(D+1)) by
  rw [h]; linarith only [hh]
 unfold bw
 field_simp
 ring
lemma tv (hl : 0 < L) (he : 1 ≤ E) (hd : 0 < N-E) :
  (1/(N-E)+(1+E/L)/(N-E)^2)/2 + fu N (E-1) L ≤ fu N E L := by
 have ht : 0 ≤ 1/(N-E+1)-1/N := by
  apply sub_nonneg.mpr
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
 rw [fu,fu,show N-(E-1) = N-E+1 by ring]
 linarith only [mul_le_mul_of_nonneg_right (la hd he hl) ht,vn hd E hl]
omit [Fintype V] in
lemma o9 (hl : 0 < l) (hi : i ∈ S) (hj : j ∈ b4 G S i) :
  eP S.card (aP G S i) l / 2 + fu S.card ((aP G S i-1:ℕ):ℝ) l ≤
   fu S.card (aP G S i) l := by
 have he : 1 ≤ aP G S i := card_pos.mpr ⟨j,hj⟩
 rw [Nat.cast_sub he,Nat.cast_one]
 exact tv hl (by exact_mod_cast he) (cK G hi)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
omit [Fintype V] in
lemma ua (hji : j ≠ i) :
  b4 (fill G i j) S i = (b4 G S i).erase j := by
 ext k
 rw [bF,mem_erase,bF,fW hji]
 grind
omit [Fintype V] in
lemma mY (hji : j ≠ i) (hj : j ∈ b4 G S i) :
  aP (fill G i j) S i = aP G S i - 1 := by
 rw [aP,ua hji,card_erase_of_mem hj]; rfl
omit [Fintype V] in
lemma kJ (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
  aP (fill G i j) S k = aP G S k := by
 have he : b4 (fill G i j) S k = b4 G S k := by
  ext w; simp only [bF,fW hji,hki,hkj,false_and,or_false]
 rw [aP,aP,he]
omit [Fintype V] in
lemma oF {M : Type} [AddCommMonoid M] (f : V → M)
  (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) :
  ∑ k ∈ S, f k = (∑ k ∈ (S.erase i).erase j, f k) + f j + f i := by
 rw [sum_erase_add _ _ (mem_erase.mpr ⟨hji,hj⟩),sum_erase_add _ _ hi]
omit [Fintype V] in
lemma gg {M : Type} [AddCommMonoid M] (f : ℕ → M)
  (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (ha : ¬ G.Adj i j) :
  (∑ k ∈ S, f (aP (fill G i j) S k)) =
  (∑ k ∈ (S.erase i).erase j, f (aP G S k)) + f (aP G S j - 1) + f (aP G S i - 1) := by
 have he : aP (fill G i j) S j = aP G S j - 1 := by
  rw [tY]
  exact mY hji.symm (bF.mpr ⟨hi,hji,fun h => ha h.symm⟩)
 rw [oF _ hi hj hji,he,mY hji (bF.mpr ⟨hj,hji.symm,ha⟩)]
 congr 2
 refine sum_congr rfl fun k hk => ?_
 rw [kJ hji (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
omit [Fintype V] in
lemma qP (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (ha : ¬G.Adj i j) :
  (∑ k ∈ S, aP (fill G i j) S k) < (∑ k ∈ S, aP G S k) := by
 have hh := gg (fun t => t) hi hj hji ha
 rw [hh,oF (aP G S) hi hj hji]
 have he : 0 < aP G S i := card_pos.mpr ⟨j,bF.mpr ⟨hj,hji.symm,ha⟩⟩
 omega
omit [Fintype V] in
lemma tA (hl : 0 < l) (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (ha : ¬G.Adj i j) :
  cn G S i j l / 2 + bX (fill G i j) S l ≤ bX G S l := by
 rw [bX,bX,gg (fun t => fu S.card t l) hi hj hji ha,
  oF (fun k => fu S.card (aP G S k) l) hi hj hji,cn]
 have h1 : j ∈ b4 G S i := bF.mpr ⟨hj,hji.symm,ha⟩
 have h2 : i ∈ b4 G S j := bF.mpr ⟨hi,hji,fun h => ha h.symm⟩
 linarith only [o9 hl hi h1,o9 hl hj h2]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
lemma pU (G : SimpleGraph V) (S : Finset V) (i : V) : 0 ≤ J G S i :=
 integral_nonneg fun _ => ea G 0 S _
lemma sw (ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) (o : V) :
  J G S o = J ⊤ S o := by
 have hh (x : V → ℝ) : form G S x = form ⊤ S x := by
  rw [dh]
  exact prod_congr rfl fun e he =>
   if_pos (ha _ (aD he).1 _ (aD he).2.1 (aD he).2.2)
 rw [J,J]
 exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by rw [iC,iC,hh])
omit [Fintype V] in
lemma l9 (ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) (l : ℝ) :
  bX G S l = 0 := by
 refine sum_eq_zero fun i hi => ?_
 have he : b4 G S i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hj,hn,h⟩ := bF.mp hj
  exact h (ha _ hi _ hj hn)
 rw [aP,he,card_empty,Nat.cast_zero,m3]
lemma g6 {G : SimpleGraph V} (h : bo G S W) (hl : 0 < l) (hs : l ≤ S.card - (W.card:ℝ))
  (ho : o ∈ S) (hw : o ∉ W) :
  J G S o ≤ exp (bX G S l) * J ⊤ S o := by
 by_cases ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j
 ·rw [sw ha,l9 ha,exp_zero,one_mul]
 push Not at ha
 obtain ⟨i,hi,j,hj,hn,ha⟩ := ha
 have hio : i ≠ o := ne_of_mem_of_not_mem (h hi hj hn ha) hw
 have hjo : j ≠ o := ne_of_mem_of_not_mem (h hj hi hn.symm (fun he => ha he.symm)) hw
 have hh : bo (fill G i j) S W := h.uJ le_sup_left
 have ht := ov h hl hs ho hio hjo hi hj hn.symm ha
 have he := g6 hh hl hs ho hw
 apply le_of_mul_le_mul_left _ (exp_pos (-(cn G S i j l)/2))
 rw [← mul_assoc,← exp_add]
 exact (ht.trans he).trans (mul_le_mul_of_nonneg_right
  (exp_le_exp.mpr (by linarith only [tA hl hi hj hn.symm ha])) (pU _ _ _))
termination_by ∑ k ∈ S, aP G S k
decreasing_by exact qP hi hj hn.symm ha
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
open al
lemma qz (h : 1 ≤ u) : log u ≤ (u-1/u)/2 := by
 let f := fun y : ℝ => (y-1/y)/2 - log y
 have hh := aB.ao (f:=f) h (by
  intro y hy
  have hp : 0 < y := by linarith [hy.1]
  have hi := hasDerivAt_id' y
  refine ⟨_,((hi.sub ((hasDerivAt_const y (1:ℝ)).div hi hp.ne')).div_const 2).sub
   (hi.log hp.ne'),?_⟩
  norm_num
  field_simp
  nlinarith [sq_nonneg (y-1)])
 simp only [f,div_one,sub_self,zero_div,log_one] at hh
 exact sub_nonneg.mp hh
lemma pq (hd : 0 < D) (hn : D ≤ N) :
  (log N - 51/40 - (N/D-1)/2 + 1/(4*N)) * (1/D-1/N) ≤
    aq.cd D - aq.cd N - (log N-log D)/2 := by
 have hp := hd.trans_le hn
 have hh := qz ((one_le_div hd).mpr hn)
 rw [log_div hp.ne' hd.ne'] at hh
 have h1 : (log N - log D)/D ≤ (1+(N/D-1)/2) * (1/D-1/N) := by
  refine (div_le_div_of_nonneg_right hh hd.le).trans_eq ?_
  field_simp
  ring
 have h2 : 1/(4*N)*(1/D-1/N) ≤ 1/(8*D^2)-1/(8*N^2) := by
  field_simp
  nlinarith only [sq_nonneg (N-D)]
 have h3 := mul_le_mul_of_nonneg_right da.bP.1.le (sub_nonneg.mpr (one_div_le_one_div_of_le hd hn))
 rw [aq.cd,aq.cd]
 simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
 linarith only [h1,h2,h3]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
open al
def c4 (N : ℝ) := (21/20)*(log N/2-1/4)
lemma w9 (hn : 21 ≤ N) : 76/25+(N-21)/N ≤ log N := by
 have hp : 0 < N := by linarith
 have hh := _root_.ab.Bound.fA
  (by decide +kernel : (76:ℚ)/25 < (Box.automatic 21).lo)
 push_cast at hh
 linarith only [hh,da.support hp (by norm_num : (0:ℝ) < 21)]
lemma cY (hn : 21 ≤ N) : 76/25 ≤ log N := by
 have hp : 0 < N := by linarith
 exact le_trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hn) hp.le)) (w9 hn)
lemma wL (hn : 21 ≤ N) : 0 < c4 N := by
 unfold c4; linarith only [cY hn]
lemma rN (hn : 21 ≤ N) (hu : 1+2/N ≤ u) (hv : u ≤ 21/19)
  (hc : w ≤ 173/200) :
  27/100 + c4 N/2 ≤ u*(log N-51/40-(u-1)/2 + 1/(4*N)-w) := by
 have hp : 0 < N := by linarith
 have h1 : 1 ≤ u := by linarith [show 0 < 2/N by positivity]
 have h2 : (17/50:ℝ) ≤ log N-51/40-w-u/2 := by linarith only [hv,hc,cY hn]
 have he : 27/100 + c4 N/2 ≤ log N-51/40-173/200+17/50*(2/N)+1/(4*N) := by
  unfold c4
  have hh := w9 hn
  field_simp at hh ⊢
  linarith only [hh,hn]
 linarith only [he,hc,mul_le_mul (show 2/N ≤ u-1 by linarith only [hu]) h2
  (by norm_num) (by linarith),mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1/(4*N) by positivity)]
lemma pT (hn : 21 ≤ N) (hu : 1 ≤ u) (hv : u ≤ 9/7)
  (hc : w ≤ 49/50) :
  27/100 + c4 N/4 ≤ u*(log N-51/40-(u-1)/2 + 1/(4*N)-w) := by
 have hp : 0 < N := by linarith
 have h2 : 0 ≤ log N-51/40-w-u/2 := by linarith only [hv,hc,cY hn]
 unfold c4
 linarith only [cY hn,hc,mul_nonneg (sub_nonneg.mpr hu) h2,
  mul_nonneg (by linarith only [hu] : 0 ≤ u) (show 0 ≤ 1/(4*N) by positivity)]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
open al
lemma kb (hn : 21 ≤ N) (hl : 2*N ≤ 3*L)
  (he : E = 2 ∨ 4 ≤ E) (hc : 9*E ≤ 2*(N-1)) :
  27/100 + c4 N/E ≤
   N/(N-E)*(log N-51/40-(N/(N-E)-1)/2 + 1/(4*N)-bw (N-E) E L) := by
 have hp : 0 < N := by linarith
 have hq : 14 ≤ L := by linarith
 have hr : 0 < L := by linarith
 have hd : 16 ≤ N-E := by linarith
 have hz : 0 < N-E := by linarith
 rcases he with he|he
 ·subst E
  apply rN hn
  ·field_simp; linarith
  ·rw [div_le_div_iff₀ hz (by norm_num)]
   linarith
  ·unfold bw
   apply le_trans (b:=(3/4+(2:ℝ)/(2*14))*(1+1/19)) _ (by norm_num)
   gcongr; linarith
 ·have hd' : E/(2*L) ≤ 1/6 := by
   rw [div_le_div_iff₀ (by positivity) (by norm_num)]
   linarith
  refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left (wL hn).le (by norm_num) he))
   (pT hn ?_ ?_ ?_)
  ·rw [le_div_iff₀ hz]; linarith
  ·rw [div_le_div_iff₀ hz (by norm_num)]; linarith
  ·unfold bw
   apply le_trans (b:=(3/4+(1:ℝ)/6)*(1+1/16)) _ (by norm_num)
   gcongr
lemma pc (hn : 21 ≤ N) (hl : 2*N ≤ 3*L)
  (he : E = 2 ∨ 4 ≤ E) (hc : 9*E ≤ 2*(N-1)) :
  fu N E L + (27/100*E + c4 N)/N^2 ≤
   aq.cd (N-E) - aq.cd N := by
 have hp : 0 < N := by linarith
 have he' : 0 < E := by rcases he with h|h <;> linarith
 have hd : 0 < N-E := by linarith
 have hh := mul_le_mul_of_nonneg_left (kb hn hl he hc)
  (show 0 ≤ E/N^2 by positivity)
 rw [← mul_assoc,show E/N^2*(N/(N-E)) = 1/(N-E)-1/N by field_simp;ring,
  show E/N^2*(27/100+c4 N/E) = (27/100*E+c4 N)/N^2 by field_simp] at hh
 rw [fu]
 linarith only [hh,pq hd (by linarith : N-E ≤ N)]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
open al
lemma sE (hd : 20 ≤ d) (he : Even d) :
  bI d - n3 d ≤ c4 ((d:ℝ)+1)/((d:ℝ)+1)^2 := by
 have hd' : 20 ≤ (d:ℝ) := by exact_mod_cast hd
 have hn : 21 ≤ (d:ℝ)+1 := by linarith
 have hp : 0 < (d:ℝ) := by linarith
 have hh := ox he
 rw [cF,ar,aq.jJ he,sub_sub_sub_cancel_right] at hh
 have ha := (aq.g3 (by omega : 16 ≤ d) he).AV
 have hl := log_le_log hp (le_add_of_nonneg_right (zero_le_one' ℝ))
 have h1 : (d:ℝ)*alpha d ≤ log ((d:ℝ)+1)/2-1/4 := by linarith only [hl,ha]
 have h2 : ((d:ℝ)+1)*alpha d ≤ c4 ((d:ℝ)+1) := by
  have h3 : ((d:ℝ)+1)/(d:ℝ) ≤ 21/20 := by field_simp; linarith
  have h4 : 0 ≤ log ((d:ℝ)+1)/2-1/4 := by linarith only [cY hn]
  refine le_trans (b:=((d:ℝ)+1)/(d:ℝ)*(log ((d:ℝ)+1)/2-1/4)) ?_
   (mul_le_mul_of_nonneg_right h3 h4)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (d:ℝ)+1)]
 rw [le_div_iff₀ (by positivity)]
 linarith only [h2,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (d:ℝ)+1)]
lemma ko {b : ℕ} (hd : 20 ≤ d) (he : Even d) (hb : b ≤ d)
  (hh : Even b) (hc : 9*(d-b) ≤ 2*d) (hl : 2*((d:ℝ)+1) ≤ 3*L) :
  fu ((d:ℝ)+1) (d-b:ℕ) L + 27/100*(d-b:ℕ)/((d:ℝ)+1)^2 ≤ bI b - bI d := by
 by_cases hn : b = d
 ·subst b
  simp [m3]
 have hd' : 21 ≤ (d:ℝ)+1 := by exact_mod_cast (by omega : 21 ≤ d+1)
 have h2 : ((d-b:ℕ):ℝ) = 2 ∨ 4 ≤ ((d-b:ℕ):ℝ) := by
  obtain ⟨r,hr⟩ := he
  obtain ⟨s,hs⟩ := hh
  exact_mod_cast (by omega : d-b = 2 ∨ 4 ≤ d-b)
 have h3 : 9*((d-b:ℕ):ℝ) ≤ 2*(((d:ℝ)+1)-1) := by rw [add_sub_cancel_right]; exact_mod_cast hc
 have h4 := pc hd' hl h2 h3
 rw [show (d:ℝ)+1-(d-b:ℕ) = b+1 by rw [Nat.cast_sub hb]; ring,
  ← aq.cy (by omega : 12 < b),← aq.cy (by omega : 12 < d),
  add_div] at h4
 linarith only [h4,sE hd he,el hh]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
structure aH (G : SimpleGraph V) (S W : Finset V) (g : ℕ) : Prop where
 bE : bo G S W
 small : W.card ≤ g
 total : (∑ i ∈ S, aP G S i) ≤ 2*g
 single : ∀ i ∈ S, aP G S i + 2 ≤ g
omit [Fintype V] in
lemma m4 (hs : T ⊆ S) (G : SimpleGraph V) (i : V) : aP G T i ≤ aP G S i :=
 card_le_card (filter_subset_filter _ hs)
omit [Fintype V] in
lemma aH.smaller (h : aH G S W g) (hs : T ⊆ S) : aH G T W g := by
 refine ⟨h.bE.restrict hs,h.small,?_,fun i hi =>
  (Nat.add_le_add_right (m4 hs G i) 2).trans (h.single i (hs hi))⟩
 exact (sum_le_sum (fun i _ => m4 hs G i)).trans
  ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans h.total)
def k9 (G : SimpleGraph V) (d : ℕ) := univ.filter (fun i => deg G i < d)
lemma kX (ho : Fintype.card V = d+1) (G : SimpleGraph V) (i : V) :
  aP G univ i = d - deg G i := by
 have hh := Triangle.v9 G i
 rw [b7,ho] at hh
 have he : b4 G univ i = dE Gᶜ i := by
  ext j; simp [bF,dE,SimpleGraph.compl_adj]
 rw [aP,he,← deg]
 omega
lemma mi (ho : Fintype.card V = d+1) (G : SimpleGraph V) :
  bo G univ (k9 G d) := by
 intro i j _ hj hn ha
 have hp : 0 < aP G univ i := card_pos.mpr ⟨j,bF.mpr ⟨hj,hn,ha⟩⟩
 rw [kX ho] at hp
 exact mem_filter.mpr ⟨mem_univ _,by omega⟩
lemma me (he : ag G) (hn : d3 G d) :
  aH G univ (k9 G d) (d/3) := by
 have ht : ∀ i, aP G univ i = d-deg G i := kX hn.order G
 have hp := hn.s0
 obtain ⟨r,hr⟩ := hn.even
 have he' (i : V) : aP G univ i = 2*(aP G univ i/2) := by
  obtain ⟨z,hz⟩ := he i
  rw [ht]; omega
 have hh : (∑ i, aP G univ i) = 2*(∑ i, aP G univ i/2) := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => he' _
 have hR : 3*(∑ i, aP G univ i) ≤ 2*d := by simp_rw [ht]; exact hn.total
 have hb : (∑ i, aP G univ i) ≤ 2*(d/3) := by omega
 refine ⟨mi hn.order _,?_,hb,?_⟩
 ·have h1 : 2*(k9 G d).card ≤ ∑ i ∈ k9 G d, aP G univ i := by
   rw [mul_comm,← smul_eq_mul,← sum_const]
   apply sum_le_sum
   intro i hi
   have hl := (mem_filter.mp hi).2
   have := he' i
   rw [ht] at this ⊢
   omega
  have h2 := h1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
   (fun _ _ _ => Nat.zero_le _))
  omega
 ·intro i _
  have h1 := hn.aW i
  have := he' i
  rw [ht] at this ⊢
  omega
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
open al
def eR (G : SimpleGraph V) := ∑ i, bI (deg G i)
lemma mU (he : ag G) :
  eR G - log (cT G) = log (target G) - log (epsilon G) := by
 rw [← gW he,eQ,eb,lE he,eR]
 simp only [cF,sum_sub_distrib]
 ring
lemma jr (he : ag G) (h : cT G < exp (eR G)) :
  (epsilon G:ℝ) < target G := by
 apply (Real.log_lt_log_iff (eps_pos he) (g2 he)).mp
 have hh := log_lt_log (l5 he) h
 rw [log_exp] at hh
 exact sub_pos.mp ((mU he) ▸ sub_pos.mpr hh)
lemma t5 (he : Even d) (ho : Fintype.card V = d+1) :
  log (cT (⊤ : SimpleGraph V)) = (Fintype.card V:ℝ)*bI d := by
 have hh : ag (⊤ : SimpleGraph V) := by
  intro i; rw [b7,ho,Nat.add_sub_cancel]; exact he
 have hc : aw (⊤ : SimpleGraph V) := fun _ _ _ hn => hn
 have hs := mU hh
 rw [dF hh hc,sub_self] at hs
 rw [← sub_eq_zero.mp hs,eR]
 simp only [b7,ho,Nat.add_sub_cancel,sum_const,card_univ,nsmul_eq_mul]
lemma qs (he : ag G) (hn : d3 G d)
  (hl : 2*((d:ℝ)+1) ≤ 3*L) :
  bX G univ L + (27/10)/((Fintype.card V:ℝ)^2) +
   log (cT (⊤ : SimpleGraph V)) ≤ eR G := by
 have ho := hn.order
 have h1 (i : V) : deg G i ≤ d := by have := sj G i; omega
 have h2 := sum_le_sum (s:=univ) (fun i _ =>
  ko hn.s0 hn.even (h1 i) (he i) (hn.aW i) hl)
 rw [sum_add_distrib,← sum_div,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h2
 have h3 : (10:ℝ) ≤ ∑ i, ((d-deg G i:ℕ):ℝ) := by exact_mod_cast hn.ten
 have h4 : (27/10:ℝ)/((d:ℝ)+1)^2 ≤
   27/100*(∑ i, ((d-deg G i:ℕ):ℝ))/((d:ℝ)+1)^2 :=
  div_le_div_of_nonneg_right (by linarith only [h3]) (sq_nonneg _)
 rw [t5 hn.even ho,eR,bX,card_univ]
 simp only [kX ho,ho,Nat.cast_add,Nat.cast_one] at h2 ⊢
 linarith only [h2,h4]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
open al
lemma wT (_hn : 0 < N) (he : 0 ≤ E) (hd : 0 < N-E) (hl : 0 < L) :
  0 ≤ fu N E L := by
 have hh : N-E ≤ N := sub_le_self _ he
 unfold fu bw
 exact add_nonneg (div_nonneg (sub_nonneg.mpr (log_le_log hd hh)) (by norm_num))
  (mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le hd hh)))
omit [Fintype V] in
lemma oP (hs : 0 < S.card) (hl : 0 < L) : 0 ≤ bX G S L :=
 sum_nonneg fun _ hi => wT (Nat.cast_pos.mpr hs) (Nat.cast_nonneg _) (cK G hi) hl
lemma ki (hn : 0 < N) : 3/5 ≤ exp (bx N) := by
 have hh := _root_.ab.Bound.fA
  (by decide +kernel : (1:ℚ)/2 < (Box.automatic (5/3)).lo)
 push_cast at hh
 rw [← Real.log_le_log_iff (by norm_num) (exp_pos _),log_exp,
  show (3:ℝ)/5 = (5/3)⁻¹ by norm_num,log_inv,bx]
 linarith only [hh,show 0 < 1/(8*N) by positivity]
lemma qI {A B P Y Z : ℝ} (hn : 0 < N) (hs : 0 < Z) (hp : 0 < P)
  (ha : 0 ≤ A) (hg : A + (27/10)/N^2 + log P ≤ B)
  (hf : Z * exp (bx N) ≤ P)
  (hy : Y ≤ exp A * (P + Z*(3/(100*N^2))) + Z*((31/20)/N^2)) :
  Y < exp B := by
 have ht := exp_le_exp.mpr hg
 rw [exp_add,exp_add,exp_log hp] at ht
 have hh := mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (add_one_le_exp ((27/10)/N^2)) (exp_pos A).le) hp.le
 refine lt_of_le_of_lt hy (lt_of_lt_of_le ?_ (hh.trans ht))
 have he : 1 ≤ exp A := one_le_exp ha
 have h1 := mul_le_mul_of_nonneg_left
  ((mul_le_mul_of_nonneg_left (ki hn) hs.le).trans hf) (exp_pos A).le
 field_simp
 linarith only [h1,mul_le_mul_of_nonneg_right he hs.le,hs]
lemma p4 (G : SimpleGraph V) : cT G ≤ I G univ :=
 integral_mono (bg (bK G univ).measurable
  (fun x _ => ck G univ x))
  (aN G univ).int fun _ => le_abs_self _
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
def na (G : SimpleGraph V) (S W : Finset V) (o : V) (d : ℕ) :=
 20 ≤ d → Even d → S.card = d+1 → o ∈ S → o ∉ W →
 aH G S W (d/3) →
 bu G S o ≤ scale S.card * ((31/20)/(S.card:ℝ)^2)
lemma j9 (he : ag G) (hn : d3 G d)
  (hout : ∀ o, na G univ (k9 G d) o d) : (epsilon G:ℝ) < target G := by
 obtain ⟨o,ho⟩ := hn.mX
 have hm : o ∉ k9 G d := by simp [k9,ho]
 have hs := me he hn
 have hd := hn.s0
 have hr := hn.order
 have hc : (univ:Finset V).card = d+1 := by rw [card_univ,hr]
 have ht : 21 ≤ Fintype.card V := by omega
 have ht' : 21 ≤ (univ:Finset V).card := by omega
 have hh : ag (⊤ : SimpleGraph V) := by
  intro i; rw [b7,hr,Nat.add_sub_cancel]; exact hn.even
 let L : ℝ := (Fintype.card V:ℝ) - (k9 G d).card
 have hl : 2*((d:ℝ)+1) ≤ 3*L := by
  have hsmall : 3*(k9 G d).card ≤ d := by have := hs.small; omega
  have he' : 3*((k9 G d).card:ℝ) ≤ d := by exact_mod_cast hsmall
  unfold L
  rw [hr,Nat.cast_add,Nat.cast_one]
  linarith
 have hp : 0 < L := by linarith [show (0:ℝ) ≤ d by positivity]
 have hJ := g6 hs.bE hp (by rw [card_univ]) (mem_univ o) hm
 have ha := (fE hh o).trans
  (add_le_add le_rfl (fO (mem_univ o) ht'))
 have hb := (g8 G univ o).trans (add_le_add
  (hJ.trans (mul_le_mul_of_nonneg_left ha (exp_pos _).le))
  (hout o hd hn.even hc (mem_univ o) hm hs))
 rw [card_univ] at hb
 have hn' : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
 exact jr he ((p4 G).trans_lt
  (qI hn' (ax _) (l5 hh) (oP (by omega) hp)
    (qs he hn hl) (dD hh ht) hb))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
lemma qU (hn : 18 ≤ N) (hl : 12 ≤ L) (he : 0 ≤ E)
  (hd : L ≤ N-E) (hm : 7*E ≤ 4*L) :
  fu N E L ≤ (9/16)*E/L := by
 have hp : 0 < L := by linarith
 have hq : 0 < N-E := by linarith
 have hr : 0 < N := by linarith
 have hc : bw (N-E) E L ≤ 9/8 := by
  have hx : E/(2*L) ≤ 2/7 := by field_simp; linarith
  unfold bw
  refine le_trans (b:=((3:ℝ)/4+2/7)*(1+1/12)) ?_ (by norm_num)
  gcongr; linarith
 have h1 : log N - log (N-E) ≤ E/(N-E) := by
  simpa only [sub_sub_cancel] using da.tangent hr hq
 rw [fu,show 1/(N-E)-1/N = E/(N-E)/N by field_simp;ring]
 have h3 : E/(N-E) ≤ E/L := div_le_div_of_nonneg_left he hp hd
 have ht := mul_le_mul hc ((div_le_div_of_nonneg_right h3 hr.le).trans
  (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn))
  (by positivity) (by norm_num)
 rw [mul_div_assoc]
 linarith only [ht,h1,h3]
omit [Fintype V] in
lemma aH.r6 (h : aH G S W g) (hn : 18 ≤ S.card)
  (hl : g+12 ≤ S.card) (hg : 11*g ≤ 4*S.card) :
  bX G S ((S.card:ℝ)-g) ≤ 9/14 := by
 have hN : 18 ≤ (S.card:ℝ) := by exact_mod_cast hn
 have hM : (g:ℝ)+12 ≤ S.card := by exact_mod_cast hl
 have hL : 12 ≤ (S.card:ℝ)-g := by linarith
 have hP : 0 < (S.card:ℝ)-g := by linarith
 have hG : 11*(g:ℝ) ≤ 4*S.card := by exact_mod_cast hg
 have h1 (i) (hi : i ∈ S) : fu S.card (aP G S i) ((S.card:ℝ)-g) ≤
   (9/16:ℝ)*aP G S i/((S.card:ℝ)-g) := by
  have he : (aP G S i:ℝ) ≤ g := by
   exact_mod_cast (by have := h.single i hi; omega : aP G S i ≤ g)
  exact qU hN hL (by positivity) (by linarith) (by linarith)
 have ht : (∑ i ∈ S, (aP G S i:ℝ)) ≤ 2*g := by exact_mod_cast h.total
 refine (sum_le_sum h1).trans ?_
 rw [← sum_div,← mul_sum,div_le_iff₀ hP]
 linarith only [ht,hG]
lemma aH.uk (h : aH G S W g) (hn : 18 ≤ S.card)
  (hl : g+12 ≤ S.card) (hg : 11*g ≤ 4*S.card)
  (ho : o ∈ S) (hw : o ∉ W) :
  J G S o ≤ scale S.card * (39/20) := by
 have hm : (g:ℝ) < S.card := by exact_mod_cast (by omega : g < S.card)
 have he := g6 h.bE (sub_pos.mpr hm)
  (sub_le_sub_left (Nat.cast_le.mpr h.small) _) ho hw
 have ht : exp (bX G S ((S.card:ℝ)-g)) ≤ 39/20 := by
  have hh := _root_.ab.Bound.fA
   (by decide +kernel : (9:ℚ)/14 < (Box.automatic (39/20)).lo)
  push_cast at hh
  exact (le_log_iff_exp_le (by norm_num)).mp ((h.r6 hn hl hg).trans hh.le)
 rw [mul_comm (scale _)]
 exact he.trans (mul_le_mul ht (sI ho) (pU _ _ _) (by norm_num))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
lemma wC (h : S.card = 3) : I ⊤ S ≤ scale S.card * 3 := by
 apply (xe _ _).trans
 rw [h,Nat.cast_ofNat,← log_le_log_iff one_pos (mul_pos (ax _) (by norm_num)),log_one,
  log_mul (ax _).ne' (by norm_num),scale,log_exp,cG]
 have hh := _root_.ab.Bound.fA (by decide +kernel : (1:ℚ) < (Box.automatic 3).lo)
 push_cast at hh
 linarith only [hh,da.bP.2]
lemma xx (h : S.card = 4) : I ⊤ S ≤ scale S.card * 8 := by
 apply (xe _ _).trans
 rw [h,Nat.cast_ofNat,← log_le_log_iff one_pos (mul_pos (ax _) (by norm_num)),log_one,
  log_mul (ax _).ne' (by norm_num),scale,log_exp,cG,
  show (4:ℝ) = 2^2 by norm_num,show (8:ℝ) = 2^3 by norm_num,log_pow,log_pow]
 push_cast
 linarith only [log_two_gt_d9,da.bP.2]
lemma xv (h : S.card = 6) : I ⊤ S ≤ scale S.card * (9/2) := by
 refine aX (m:=3) (q:=17/10) (A:=3) h (by decide) (by norm_num)
  (by norm_num) (by norm_num) ?_ (by norm_num [aG])
 intro U hu
 rw [← hu]
 exact wC hu
lemma xh (h : S.card = 7) : I ⊤ S ≤ scale S.card * (11/2) := by
 refine aX (m:=4) (q:=2) (A:=8) h (by decide) (by norm_num)
  (by norm_num) (by norm_num) ?_ (by norm_num [aG])
 intro U hu
 rw [← hu]
 exact xx hu
lemma xb (h : S.card = 8) : I ⊤ S ≤ scale S.card * (10) := by
 refine aX (m:=5) (q:=11/5) (A:=30) h (by decide) (by norm_num)
  (by norm_num) (by norm_num) ?_ (by norm_num [aG])
 intro U hu
 rw [← hu]
 exact nN (by omega) (by omega)
lemma xA (h : S.card = 9) : I ⊤ S ≤ scale S.card * (9/5) := by
 refine aX (m:=6) (q:=12/5) (A:=9/2) h (by decide) (by norm_num)
  (by norm_num) (by norm_num) ?_ (by norm_num [aG])
 intro U hu
 rw [← hu]
 exact xv hu
lemma v5 (h : S.card = 10) : I ⊤ S ≤ scale S.card * (9/5) := by
 refine aX (m:=7) (q:=5/2) (A:=11/2) h (by decide) (by norm_num)
  (by norm_num) (by norm_num) ?_ (by norm_num [aG])
 intro U hu
 rw [← hu]
 exact xh hu
lemma wh (h : S.card = 11) : I ⊤ S ≤ scale S.card * (9/5) := by
 refine aX (m:=8) (q:=14/5) (A:=10) h (by decide) (by norm_num)
  (by norm_num) (by norm_num) ?_ (by norm_num [aG])
 intro U hu
 simpa only [hu] using xb hu
lemma qo (h : 9 ≤ S.card) : I ⊤ S ≤ scale S.card * (9/5) := by
 by_cases h' : 12 ≤ S.card
 ·exact (o7 h').trans (mul_le_mul_of_nonneg_left (by norm_num) (ax _).le)
 rcases (by omega : S.card = 9 ∨ S.card = 10 ∨ S.card = 11) with hu|hu|hu
 ·exact xA hu
 ·exact v5 hu
 ·exact wh hu
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
omit [Fintype V] in
lemma vr (hs : 0 < T.card) (ht : T ⊆ S) (x : V → ℝ) :
  (∫ t, ∏ j ∈ S, |cos (t-x j)| ∂uniform) ≤ Angle.H T.card := by
 have h1 (t : ℝ) := (mul_le_mul_of_nonneg_left (eG ht
  (f:=fun j => |cos (t-x j)|) (fun _ => abs_nonneg _)
  (fun _ _ _ => abs_cos_le_one _)) (Nat.cast_nonneg (α:=ℝ) T.card)).trans
    (fG T (fun _ _ => abs_nonneg _))
 have hf : Integrable (fun t => ∏ j ∈ S, |cos (t-x j)|) uniform := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (prod_nonneg fun _ _ => abs_nonneg _)]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)
 have hg (j : V) (_ : j ∈ T) : Integrable (fun t => |cos (t-x j)|^T.card) uniform := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact kq T.card (t-x j)
 have he := integral_mono (hf.const_mul (T.card:ℝ)) (integrable_finsetSum T hg) h1
 rw [integral_const_mul,integral_finsetSum T hg] at he
 simp_rw [k1,sum_const,nsmul_eq_mul] at he
 exact le_of_mul_le_mul_left he (Nat.cast_pos.mpr hs)
lemma p7 (hi : i ∈ S) (hs : 0 < T.card) (ht : T ⊆ S) (ha : ∀ j ∈ T, G.Adj i j) :
  I G S ≤ Angle.H T.card * I G (S.erase i) := by
 have ht' : T ⊆ (S.erase i).filter (G.Adj i) := fun j hj => mem_filter.mpr
  ⟨mem_erase.mpr ⟨(ha _ hj).ne.symm,ht hj⟩,ha _ hj⟩
 rw [I,b0 i (aN G S).e6 (aN G S).int,I,← integral_const_mul]
 apply integral_mono (d4 i (aN G S).int)
  ((aN G (S.erase i)).int.const_mul _)
 intro x
 simp_rw [cI,l3 G hi,abs_mul,abs_prod,integral_mul_const]
 exact mul_le_mul_of_nonneg_right (vr hs ht' x) (abs_nonneg _)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
omit [Fintype V] in
lemma bo.bU (h : bo G S W) (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j)
  (hw : i ∉ W) : G.Adj i j := by
 by_contra ha
 exact hw (h hi hj hn ha)
lemma sh (ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) :
  I G S = I ⊤ S := by
 have hh (x : V → ℝ) : form G S x = form ⊤ S x := by
  rw [dh]
  exact prod_congr rfl fun e he =>
   if_pos (ha _ (aD he).1 _ (aD he).2.1 (aD he).2.2)
 simp only [I,hh]
lemma l2 (h : bo G S W) (ht : T ⊆ S \ W) (hp : 0 < T.card)
  (he : T.card + g = S.card) :
  I G S ≤ Angle.H T.card ^ g * I ⊤ T := by
 induction g generalizing S with
 | zero =>
  have hs : T = S := eq_of_subset_of_card_le (ht.trans sdiff_subset)
   (by omega)
  subst S
  rw [pow_zero,one_mul]
  exact le_of_eq (sh fun _ hi _ hj hn =>
   h.bU hi hj hn (mem_sdiff.mp (ht hi)).2)
 | succ g ih =>
  have hn : ¬ S ⊆ T := fun hu => by have := card_le_card hu; omega
  obtain ⟨i,hi,he'⟩ := not_subset.mp hn
  have h1 : T ⊆ S.erase i \ W := by
   intro j hj
   obtain ⟨ha,hb⟩ := mem_sdiff.mp (ht hj)
   exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne_of_mem_of_not_mem hj he',ha⟩,hb⟩
  have ha (j : V) (hj : j ∈ T) : G.Adj i j := by
   obtain ⟨hu,hw⟩ := mem_sdiff.mp (ht hj)
   exact (h.bU hu hi (ne_of_mem_of_not_mem hj he') hw).symm
  have hb := ih (h.restrict (erase_subset i S)) h1 (by rw [card_erase_of_mem hi]; omega)
  rw [pow_succ',mul_assoc]
  exact (p7 hi hp (ht.trans sdiff_subset) ha).trans
   (mul_le_mul_of_nonneg_left hb (Angle.b9 _).le)
omit [Fintype V] in
lemma aH.gZ (h : aH G S W g) (hn : m + g = S.card) :
  ∃ T ⊆ S \ W, T.card = m := by
 have hh : m ≤ (S \ W).card := by
  have := le_card_sdiff W S
  have := h.small
  omega
 exact exists_subset_card_eq hh
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
lemma hX (hg : E = 6 ∨ E = 7 ∨ 8 ≤ E)
  (h1 : 2*E+3 ≤ N) (h2 : 3*E-5 ≤ N) :
  (N-2)*E*(2*N-E) ≤ 4*N*(N-E)*(69/100*E-3/5) := by
 rw [← sub_nonneg]
 rcases hg with rfl|rfl|hg
 ·obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h1
  ring_nf
  positivity
 ·obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h1
  ring_nf
  positivity
 ·obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h2
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hg
  ring_nf
  positivity
lemma px (hg : E = 6 ∨ E = 7 ∨ 8 ≤ E)
  (h1 : 2*E+3 ≤ N) (h2 : 3*E-5 ≤ N) :
  (N/2-1)*(log N-log (N-E)) ≤ 69/100*E-3/5 := by
 have hp : 6 ≤ E := by rcases hg with h|h|h <;> linarith
 have hn : 0 < N := by linarith
 have hd : 0 < N-E := by linarith
 have hh := qz (show 1 ≤ N/(N-E) from (one_le_div hd).mpr (by linarith))
 rw [log_div hn.ne' hd.ne'] at hh
 refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ N/2-1 by linarith)).trans ?_
 field_simp
 linarith only [hX hg h1 h2]
lemma pb (hg : 6 ≤ g) (h1 : 2*g+3 ≤ m+g) (h2 : 3*g ≤ m+g+5) :
  Angle.H m ^ g * (scale m * (9/5)) ≤ scale ((m:ℝ)+g) * 2^g := by
 have hm : 1 ≤ m := by omega
 have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
 have hh := (Wallis.vj hm).2
 unfold Wallis.qJ at hh
 have ht : (g:ℝ) = 6 ∨ (g:ℝ) = 7 ∨ 8 ≤ (g:ℝ) := by
  exact_mod_cast (by omega : g = 6 ∨ g = 7 ∨ 8 ≤ g)
 have hu : 3*(g:ℝ) ≤ m+g+5 := by exact_mod_cast h2
 have he := px ht (by exact_mod_cast h1 : 2*(g:ℝ)+3 ≤ m+g) (by linarith)
 rw [add_sub_cancel_right] at he
 have hl := _root_.ab.Bound.hZ
  (by decide +kernel : (Box.automatic (9/5)).hi < 3/5)
 push_cast at hl
 have hH := Angle.b9 m
 have hs := ax (m:ℝ)
 have hs' := ax ((m:ℝ)+g)
 rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
  log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
  log_pow,log_pow,scale,scale,log_exp,log_exp,cG,cG]
 linarith only [he,hl,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) g),
  mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (69:ℝ)/100 ≤ log 2)
   (Nat.cast_nonneg (α:=ℝ) g)]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
variable {b : ℕ} {p : V × V} {A q : ℝ}
lemma aH.wD (h : aH G S W g) (hg : 6 ≤ g)
  (h1 : 2*g+3 ≤ S.card) (h2 : 3*g ≤ S.card+5) :
  I G S ≤ scale S.card * 2^g := by
 let a := S.card-g
 have he : a+g = S.card := by unfold a; omega
 obtain ⟨T,ht,hh⟩ := h.gZ he
 have hm : 9 ≤ T.card := by omega
 refine (l2 h.bE ht (by omega) (g:=g) (by omega)).trans ?_
 have hs := pb (m:=T.card) hg (by omega) (by omega)
 rw [← Nat.cast_add,show T.card+g = S.card by omega] at hs
 exact (mul_le_mul_of_nonneg_left (qo hm) (pow_nonneg (Angle.b9 _).le _)).trans hs
omit [Fintype V] in
lemma aH.nT (h : aH G S W g) (hs : g < S.card) :
  ∃ o ∈ S, o ∉ W := by
 by_contra! hx
 have ht := (card_le_card (show S ⊆ W from fun _ => hx _)).trans h.small
 omega
def a8 (G : SimpleGraph V) (i j : V) : ℝ := if Gᶜ.Adj i j then 1 else 0
omit [Fintype V] in
lemma iD (hn : i ≠ j) : a8 G i j = if G.Adj i j then 0 else 1 := by
 by_cases h : G.Adj i j <;> simp [a8,SimpleGraph.compl_adj,hn,h]
omit [Fintype V] in
lemma uB (G : SimpleGraph V) (S : Finset V) (i : V) :
  (aP G S i:ℝ) = ∑ j ∈ S, a8 G i j := by
 rw [aP,← mul_one ((b4 G S i).card:ℝ),← nsmul_eq_mul,← sum_const,b4,sum_filter]
 exact sum_congr rfl fun j _ => by unfold a8; split <;> rfl
lemma qV (G : SimpleGraph V) (S : Finset V) :
  2 * (∑ e ∈ cM S, a8 G e.1 e.2) = ∑ i ∈ S, (aP G S i:ℝ) := by
 let F := fun i j => if high (i,j) then a8 G i j else 0
 have hh (i j : V) : F i j + F j i = a8 G i j := by
  by_cases hn : i = j
  ·subst j; simp [F,high,a8]
  have he : Fintype.equivFin V i ≠ Fintype.equivFin V j :=
   fun h => hn ((Fintype.equivFin V).injective h)
  rcases lt_or_gt_of_ne he with h|h
  ·simp [F,high,h,h.not_gt]
  ·have heq : a8 G j i = a8 G i j := by
    rw [iD (Ne.symm hn),iD hn,G.adj_comm]
   simp [F,high,h,h.not_gt,heq]
 rw [two_mul,cM,sum_filter,sum_product]
 change (∑ i ∈ S, ∑ j ∈ S, F i j) + (∑ i ∈ S, ∑ j ∈ S, F i j) = _
 conv_lhs => rhs; rw [sum_comm]
 rw [← sum_add_distrib]
 refine sum_congr rfl fun i _ => ?_
 rw [← sum_add_distrib,uB]
 exact sum_congr rfl fun j _ => hh i j
lemma aH.mG (h : aH G S W g) (o : V) :
  (∑ p ∈ cM (S.erase o), a8 G p.1 p.2) ≤ (g:ℝ) := by
 have hh : (∑ i ∈ S.erase o, (aP G (S.erase o) i:ℝ)) ≤ 2*g := by
  exact_mod_cast (h.smaller (erase_subset o S)).total
 linarith only [hh,qV G (S.erase o)]
lemma u3 (hs : T ⊆ S) : cM T ⊆ cM S :=
 filter_subset_filter _ (product_subset_product hs hs)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
variable {b : ℕ} {p : V × V} {A q : ℝ}
omit [Fintype V] in
lemma aH.m2 (h : aH G S W g) (ho : o ∈ S) (hb : S.card = b+g+1) :
  ∃ T ⊆ S.erase o \ W, T.card = b :=
 (h.smaller (erase_subset o S)).gZ (by rw [card_erase_of_mem ho,hb]; omega)
omit [Fintype V] in
lemma aH.gG (h : aH G S W g) (ho : o ∈ S) (hw : o ∉ W)
  (hj : j ∈ S) (hjb : j ∉ W) (hk : k ∈ S) (hsub : T ⊆ S) (ht : T.card + 3 = b+g+1)
  (hn : ∀ z ∈ T, z ≠ o ∧ z ≠ j ∧ z ≠ k) :
  ∃ U ⊆ T, U.card = b ∧ ∀ z ∈ U, Common G o j k z := by
 have he : b ≤ (T \ b4 G S k).card := by
  have hh := le_card_sdiff (b4 G S k) T
  have hx := h.single k hk
  unfold aP at hx
  omega
 obtain ⟨U,hu,he⟩ := exists_subset_card_eq he
 refine ⟨U,hu.trans sdiff_subset,he,?_⟩
 intro z hz
 obtain ⟨hz,hm⟩ := mem_sdiff.mp (hu hz)
 obtain ⟨hu,hv,hw'⟩ := hn z hz
 refine ⟨h.bE.bU ho (hsub hz) hu.symm hw,
  h.bE.bU hj (hsub hz) hv.symm hjb,?_⟩
 by_contra ha
 exact hm (bF.mpr ⟨hsub hz,hw'.symm,ha⟩)
lemma aH.ps (h : aH G S W g) (ho : o ∈ S) (hw : o ∉ W)
  (hb : S.card = b+g+1) (hp : p ∈ cM (S.erase o)) :
  ∃ U ⊆ cu S o p.1 p.2, U.card = b ∧ ∀ z ∈ U, Common G o p.1 p.2 z := by
 obtain ⟨hj,hk,_⟩ := aD hp
 have hj' := (mem_erase.mp hj).2
 have hk' := (mem_erase.mp hk).2
 have hs : cu S o p.1 p.2 ⊆ S := fun _ hz => (bT.mp hz).1
 have he := (d9 ho hp).trans hb
 by_cases hu : p.1 ∈ W
 ·by_cases hv : p.2 ∈ W
  ·obtain ⟨T,ht,he⟩ := h.m2 ho hb
   have hc (z) (hz : z ∈ T) : z ∈ cu S o p.1 p.2 ∧ z ∉ W := by
    obtain ⟨ha,hz⟩ := mem_sdiff.mp (ht hz)
    obtain ⟨hn,hh⟩ := mem_erase.mp ha
    exact ⟨bT.mpr ⟨hh,hn,(ne_of_mem_of_not_mem hu hz).symm,
     (ne_of_mem_of_not_mem hv hz).symm⟩,hz⟩
   refine ⟨T,fun _ hz => (hc _ hz).1,he,?_⟩
   intro z hz
   obtain ⟨hs,hz⟩ := hc z hz
   obtain ⟨hh,h1,h2,h3⟩ := bT.mp hs
   exact ⟨(h.bE.bU hh ho h1 hz).symm,(h.bE.bU hh hj' h2 hz).symm,
    (h.bE.bU hh hk' h3 hz).symm⟩
  ·obtain ⟨U,hU,he,hh⟩ := h.gG ho hw hk' hv hj' hs he (by
    intro z hz
    obtain ⟨_,h1,h2,h3⟩ := bT.mp hz
    exact ⟨h1,h3,h2⟩)
   refine ⟨U,hU,he,fun z hz => ?_⟩
   obtain ⟨h1,h2,h3⟩ := hh z hz
   exact ⟨h1,h3,h2⟩
 exact h.gG ho hw hj' hu hk' hs he (fun _ hz => (bT.mp hz).2)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
variable {b : ℕ} {p : V × V} {A q : ℝ}
def bG (b : ℕ) := (1/2:ℝ)^b * (16/25)^2 / ((b:ℝ)^2*(b+1))
def db (b : ℕ) := (1/2:ℝ)^b * Angle.H b^2 * (2/π * (1/((b:ℝ)*(b+1))))
def b6 (G : SimpleGraph V) (b : ℕ) (i j : V) :=
 3/2 + ((b:ℝ)/2+1)*a8 G i j
lemma gQ (hb : 0 < b) : db b ≤ bG b := by
 have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
 have hh := (p3 hb).trans (div_le_div_of_nonneg_right density hp.le)
 unfold db bG
 calc
  _ ≤ (1/2:ℝ)^b * (16/25/b) * (16/25 * (1/((b:ℝ)*(b+1)))) := by
   exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity))
    (mul_le_mul_of_nonneg_right density (by positivity)) (by positivity) (by positivity)
  _ = _ := by field_simp
lemma rZ (hb : 0 < b) (hm : b+4 ≤ m) : bG m ≤ bG b / 16 := by
 have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
 have hh : (b:ℝ) ≤ m := by exact_mod_cast (by omega : b ≤ m)
 have h1 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hm
 unfold bG
 calc
  _ ≤ (1/2:ℝ)^(b+4)*(16/25)^2/((b:ℝ)^2*(b+1)) := by gcongr
  _ = _ := by rw [pow_add]; ring
omit [Fintype V] in
lemma iU (ho : G.Adj o i) (hj : G.Adj o j) (hn : i ≠ j) (hb : 0 < b) :
  b3 G b o i j = db b * b6 G b i j := by
 have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
 rw [b6,iD hn]
 by_cases he : G.Adj i j
 ·simp only [b3,pw,corner,ho,hj,ho.symm,hj.symm,he,he.symm,and_self,
   if_true,gw,db]
  ring
 ·have he' : ¬ G.Adj j i := fun h => he h.symm
  simp only [b3,pw,corner,ho,hj,ho.symm,hj.symm,he,he',false_and,and_false,
   and_self,if_true,if_false,gw,db]
  field_simp
  ring
omit [Fintype V] in
lemma gM (G : SimpleGraph V) (b : ℕ) (i j : V) : 0 ≤ b6 G b i j := by
 unfold b6 a8
 split <;> positivity
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
variable {b : ℕ} {p : V × V} {A q : ℝ}
def k2 (T : Finset V) (p : V × V) : ℝ := if p ∈ cM T then 45/32 else 0
lemma aH.nS (h : aH G S W g) (ho : o ∈ S) (hw : o ∉ W)
  (hg : 6 ≤ g) (hb : S.card = b+g+1) (hp : p ∈ cM (S.erase o))
  (ht : T ⊆ S.erase o \ W) (hb' : 0 < b) (ha : 0 ≤ A)
  (hi : I G (cu S o p.1 p.2) ≤ A) :
  part G S o p.1 p.2 ≤ A * bG b * (b6 G b p.1 p.2 - k2 T p) := by
 obtain ⟨hj,hk,hn⟩ := aD hp
 have hj' := (mem_erase.mp hj).2
 have hk' := (mem_erase.mp hk).2
 have h1 := h.bE.bU ho hj' (mem_erase.mp hj).1.symm hw
 have h2 := h.bE.bU ho hk' (mem_erase.mp hk).1.symm hw
 rw [k2]
 split
 ·rename_i hp'
  obtain ⟨h3,h4,_⟩ := aD hp'
  have hu := (mem_sdiff.mp (ht h3)).2
  have hv := (mem_sdiff.mp (ht h4)).2
  let R := cu S o p.1 p.2
  have hs : b+4 ≤ R.card := by
   have he := d9 ho hp
   unfold R; omega
  have hr : 0 < R.card := by omega
  have hf (z) (hz : z ∈ R) : Common G o p.1 p.2 z := by
   obtain ⟨hz,h5,h6,h7⟩ := bT.mp hz
   exact ⟨h.bE.bU ho hz h5.symm hw,h.bE.bU hj' hz h6.symm hu,
    h.bE.bU hk' hz h7.symm hv⟩
  have hh := dz ho hp (Subset.refl R) hr hf
  have hadj := h.bE.bU hj' hk' hn hu
  rw [iU h1 h2 hn hr,b6,iD hn,if_pos hadj,mul_zero,add_zero] at hh
  rw [b6,iD hn,if_pos hadj,mul_zero,add_zero]
  refine hh.trans ((mul_le_mul hi (mul_le_mul_of_nonneg_right
   ((gQ hr).trans (rZ hb' hs)) (by norm_num : (0:ℝ) ≤ 3/2))
   (by unfold db; positivity) ha).trans_eq ?_)
  ring
 ·obtain ⟨U,hu,he,hc⟩ := h.ps ho hw hb hp
  have hh := dz ho hp hu (by omega) hc
  rw [he,iU h1 h2 hn hb'] at hh
  rw [sub_zero,mul_assoc]
  exact hh.trans (mul_le_mul hi (mul_le_mul_of_nonneg_right
   (gQ hb') (gM _ _ _ _))
   (mul_nonneg (by unfold db; positivity) (gM _ _ _ _)) ha)
def aK (b g : ℝ) := 3/64*b*(b-1) + 2*b*g + (3/4*g+1/4)*g
lemma ju (hb : 1 ≤ N) (hg : 0 ≤ E) : 0 ≤ aK N E := by
 have : 0 ≤ N-1 := sub_nonneg.mpr hb
 have : 0 ≤ N := by linarith
 unfold aK; positivity
lemma uW (ht : T ⊆ S) :
  ∑ p ∈ cM S, k2 T p = 45/32*((T.card:ℝ)*(T.card-1)/2) := by
 simp only [k2,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (u3 ht),
  sum_const,nsmul_eq_mul,gA]
 ring
lemma aH.t6 (h : aH G S W g) (ho : o ∈ S)
  (hb : S.card = b+g+1) (ht : T ⊆ S.erase o \ W) (he : T.card = b) :
  (∑ p ∈ cM (S.erase o), (b6 G b p.1 p.2 - k2 T p)) ≤ aK b g := by
 have hs : (S.erase o).card = b+g := by rw [card_erase_of_mem ho,hb]; omega
 simp only [b6,sum_sub_distrib,sum_add_distrib,← mul_sum,
  uW (ht.trans sdiff_subset),he,sum_const,nsmul_eq_mul,gA,hs,Nat.cast_add,
  aK]
 linarith only [mul_le_mul_of_nonneg_left (h.mG o)
  (show 0 ≤ (b:ℝ)/2+1 by positivity)]
lemma aH.uf (h : aH G S W g) (ho : o ∈ S) (hw : o ∉ W)
  (hg : 6 ≤ g) (hb : S.card = b+g+1) (hb' : 0 < b) (ha : 0 ≤ A)
  (hi : ∀ U ⊆ S, U.card+3 = S.card → I G U ≤ A) :
  bu G S o ≤ A * bG b * aK b g := by
 obtain ⟨T,ht,he⟩ := h.m2 ho hb
 have hh (p : V × V) (hp : p ∈ cM (S.erase o)) :=
  h.nS ho hw hg hb hp ht hb' ha
   (hi _ (fun _ hz => (bT.mp hz).1) (d9 ho hp))
 refine (sum_le_sum hh).trans ?_
 rw [← mul_sum]
 exact mul_le_mul_of_nonneg_left (h.t6 ho hb ht he) (by unfold bG; positivity)
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
variable {b : ℕ} {p : V × V} {A q : ℝ}
def bS (b g : ℕ) (q : ℝ) :=
 9*((b:ℝ)+g-2)^2/q * bG b * aK b g
lemma od (hb : 0 < b) (hq : 0 < q) (g : ℕ) : 0 ≤ bS b g q := by
 have hh := ju (show 1 ≤ (b:ℝ) by exact_mod_cast hb) (Nat.cast_nonneg (α:=ℝ) g)
 unfold bS bG; positivity
lemma aH.k6 (h : aH G S W g) (ho : o ∈ S) (hw : o ∉ W)
  (hg : 6 ≤ g) (hb : S.card = b+g+1) (hb' : 0 < b) (ha : 0 ≤ A)
  (hq : 0 < q) (hq' : q^2 ≤ (S.card:ℝ)-3)
  (hi : ∀ U ⊆ S, U.card+3 = S.card → I G U ≤ scale U.card * A) :
  bu G S o ≤ scale S.card * (bS b g q * A) := by
 let N := (S.card:ℝ)-3
 have he (U : Finset V) (hu : U.card + 3 = S.card) : (U.card:ℝ) = N := by
  unfold N; rw [← hu,Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right]
 have hp : 0 ≤ scale N * A := mul_nonneg (ax _).le ha
 have h1 := h.uf ho hw hg hb hb' hp (fun U hu ht => by
  have hh := hi U hu ht; rw [he U ht] at hh; exact hh)
 have h2 : 3 ≤ N := by
  have hh : (6:ℝ) ≤ S.card := by exact_mod_cast (by omega : 6 ≤ S.card)
  unfold N; linarith
 have h3 : N = (b:ℝ)+g-2 := by unfold N; rw [hb]; push_cast; ring
 have hh := kH h2 hq hq'
 rw [show N+3 = S.card by unfold N; ring] at hh
 have hw' := ju (show 1 ≤ (b:ℝ) by exact_mod_cast hb') (Nat.cast_nonneg (α:=ℝ) g)
 refine h1.trans ?_
 rw [bS,← h3]
 refine le_trans (b:=((9*N^2/q*scale S.card)*A*bG b*aK b g)) ?_ (le_of_eq (by ring))
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh ha)
    (by unfold bG; positivity)) hw'
lemma oe (hn : 16 ≤ N) (he : 0 ≤ E) (he' : 2*E ≤ N) :
  aK N E ≤ 5/4*N^2 := by
 have hp : 0 < N := by linarith
 have hx : E ≤ N/2 := by linarith
 refine le_trans (b:=aK N (N/2)) ?_ ?_
 ·unfold aK; gcongr
 ·unfold aK; nlinarith
lemma o2 (hn : 13 ≤ N) (he : 0 ≤ E) (he' : 2*E ≤ N+3) :
  aK N E ≤ 8/5*N^2 := by
 have hp : 0 < N := by linarith
 have hx : E ≤ 8/13*N := by linarith
 refine le_trans (b:=aK N (8/13*N)) ?_ ?_
 ·unfold aK; gcongr
 ·unfold aK; nlinarith
lemma mO (hb : 13 ≤ b) (hg : 2*g ≤ b+3) (hq : 0 < q) (_ha : 0 ≤ A)
  (hw : aK b g ≤ A*(b:ℝ)^2) :
  bS b g q ≤ (9*(3/2)^2/q*(16/25)^2*A) * ((b:ℝ)*(1/2)^b) := by
 have hB : 13 ≤ (b:ℝ) := by exact_mod_cast hb
 have hp : 0 < (b:ℝ) := by linarith
 have hG : 2*(g:ℝ) ≤ b+3 := by exact_mod_cast hg
 have hG' : 0 ≤ (g:ℝ) := Nat.cast_nonneg _
 have hw' := ju (by linarith : 1 ≤ (b:ℝ)) hG'
 have hn : 0 ≤ (b:ℝ)+g-2 := by linarith
 have ht : (b:ℝ)+g-2 ≤ 3/2*b := by linarith
 unfold bS bG
 calc
  _ ≤ 9*(3/2*(b:ℝ))^2/q * ((1/2)^b*(16/25)^2/((b:ℝ)^2*b)) * (A*(b:ℝ)^2) := by
   gcongr; linarith
  _ = _ := by field_simp
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
variable {b : ℕ} {p : V × V} {A q : ℝ}
lemma o1 (hb : 16 ≤ b) : (b:ℝ)^3 * (1/2)^b ≤ 1/16 := by
 induction b, hb using Nat.le_induction with
 | base => norm_num
 | succ b hb ih =>
  refine le_trans ?_ ih
  rw [Nat.cast_succ,pow_succ (1/2:ℝ) b,← mul_assoc,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : (16:ℝ) ≤ b := by exact_mod_cast hb
  rw [← sub_nonneg]
  generalize (b:ℝ) = x at *
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hh
  ring_nf; positivity
lemma q1 (hb : 5 ≤ b) : (2*(b:ℝ)+3) * (1/2)^b ≤ 13/32 := by
 induction b, hb using Nat.le_induction with
 | base => norm_num
 | succ b hb ih =>
  refine le_trans ?_ ih
  rw [Nat.cast_succ,pow_succ (1/2:ℝ) b,← mul_assoc,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [Nat.cast_nonneg (α:=ℝ) b]
lemma rB (hb : 13 ≤ b) (hg : 2*g ≤ b+3) :
  (b:ℝ) * (1/2)^b * 2^g ≤ 13/32 := by
 let w := b-g
 have he : w+g = b := by unfold w; omega
 have hh : b ≤ 2*w+3 := by omega
 have hp : (b:ℝ) ≤ 2*w+3 := by exact_mod_cast hh
 rw [show (1/2:ℝ)^b = (1/2:ℝ)^w*(1/2:ℝ)^g by rw [← pow_add,he],
  ← mul_assoc,mul_assoc _ ((1/2:ℝ)^g),← mul_pow,show (1/2:ℝ)*2 = 1 by norm_num,
  one_pow,mul_one]
 exact (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (1/2:ℝ)^w)).trans
  (q1 (by omega))
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
variable {b : ℕ} {p : V × V} {A q : ℝ}
lemma sy (hb : 16 ≤ b) (hg : 2*g ≤ b) :
  ((b:ℝ)+g+1)^2 * bS b g 4 ≤ 2/5 := by
 have hh : 16 ≤ (b:ℝ) := by exact_mod_cast hb
 have he : 2*(g:ℝ) ≤ b := by exact_mod_cast hg
 have hn : (b:ℝ)+g+1 ≤ 25/16*b := by linarith
 have hw := oe hh (Nat.cast_nonneg (α:=ℝ) g) he
 have hc := mO (by omega : 13 ≤ b) (by omega : 2*g ≤ b+3)
  (by norm_num : (0:ℝ) < 4) (by norm_num) hw
 have ht := mul_le_mul (pow_le_pow_left₀ (by positivity) hn 2) hc
  (od (by omega) (by norm_num) _) (by positivity)
 linarith only [ht,o1 hb]
lemma tl (hb : 13 ≤ b) (hg : 2*g ≤ b+3) :
  bS b g (15/4) * 2^g ≤ 3/2 := by
 have hh : 13 ≤ (b:ℝ) := by exact_mod_cast hb
 have he : 2*(g:ℝ) ≤ b+3 := by exact_mod_cast hg
 have hw := o2 hh (Nat.cast_nonneg (α:=ℝ) g) he
 have hc := mO hb hg (by norm_num : (0:ℝ) < 15/4) (by norm_num) hw
 linarith only [mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 2^g),rB hb hg]
lemma tQ (hd : 20 ≤ d) (he : Even d) (hg : g = d/3) (hb : b+g = d) :
  ((b:ℝ)+g+1)^2 * bS b g 4 * (39/20 + bS (b-3) g (15/4)*2^g) ≤ 31/20 := by
 obtain ⟨r,hr⟩ := he
 by_cases hh : 16 ≤ b
 ·have h1 := sy hh (by omega : 2*g ≤ b)
  have h2 := tl (by omega : 13 ≤ b-3) (by omega : 2*g ≤ b-3+3)
  refine (mul_le_mul h1 (add_le_add (le_refl ((39:ℝ)/20)) h2) ?_ (by norm_num)).trans
   (by norm_num)
  have := od (by omega : 0 < b-3) (by norm_num : (0:ℝ) < 15/4) g
  positivity
 have h0 : d = 20 ∨ d = 22 := by
  have hx : d < 24 := by omega
  omega
 rcases h0 with h0|h0
 ·rw [show b = 14 by omega,show g = 6 by omega]
  norm_num [bS,aK,bG]
 ·rw [show b = 15 by omega,show g = 7 by omega]
  norm_num [bS,aK,bG]
end ab.af
namespace ab.af
open Real Finset an ah aj
open scoped Classical
open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
 {v i j : V} {x y : V → ℝ} {d m n : ℕ}
open ak
variable {k o : V} {a b t r : ℝ}
variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}
variable {N D E L : ℝ} {e : ℕ}
variable {g : ℕ}
variable {b : ℕ} {p : V × V} {A q : ℝ}
lemma aH.oX (h : aH G S W g)
  (hd : 20 ≤ d) (he : Even d) (hg : g = d/3) (hb : b+g = d)
  (hn : S.card + 3 = d+1) :
  I G S ≤ scale S.card * (39/20 + bS (b-3) g (15/4)*2^g) := by
 obtain ⟨u,hu⟩ := he
 obtain ⟨o,ho,hw⟩ := h.nT (by omega)
 have hsize : 11*g ≤ 4*S.card := by
  by_cases h8 : 8 ≤ g
  ·omega
  by_cases h20 : d = 20 <;> omega
 have hh := h.uk (by omega) (by omega) hsize ho hw
 have hl : 18 ≤ (S.card:ℝ) := by exact_mod_cast (by omega : 18 ≤ S.card)
 have ht := h.k6 (b:=b-3) (q:=15/4) (A:=(2:ℝ)^g)
  ho hw (by omega) (by omega) (by omega) (by positivity) (by norm_num) (by linarith)
  (by
    intro U hU hN
    exact (h.smaller hU).wD (by omega) (by omega) (by omega))
 rw [mul_add]
 exact (g8 G S o).trans (add_le_add hh ht)
lemma mD (G : SimpleGraph V) (S W : Finset V) (o : V) (d : ℕ) :
  na G S W o d := by
 intro hd he hn ho hw h
 let g := d/3
 let b := d-g
 have hb : b+g = d := by unfold b g; omega
 have h1 : 0 < b-3 := by unfold b g; omega
 have h2 : 6 ≤ g := by unfold g; omega
 have hp := od h1 (by norm_num : (0:ℝ) < 15/4) g
 have hl : 21 ≤ (S.card:ℝ) := by exact_mod_cast (by omega : 21 ≤ S.card)
 have hh := h.k6 (b:=b) (q:=4) (A:=39/20+bS (b-3) g (15/4)*2^g)
  ho hw h2 (by omega) (by omega) (by positivity) (by norm_num) (by linarith)
  (by
    intro U hU hN
    exact (h.smaller hU).oX hd he rfl hb (by omega))
 refine hh.trans (mul_le_mul_of_nonneg_left ?_ (ax _).le)
 have ht := tQ hd he rfl hb
 have hx : (S.card:ℝ) = (b:ℝ)+g+1 := by rw [hn,← hb]; push_cast; rfl
 have hpos : 0 < (S.card:ℝ) := by linarith
 rw [le_div_iff₀ (pow_pos hpos _),hx,mul_comm,← mul_assoc]
 exact ht
end ab.af
namespace ab
open Real Finset
open scoped Classical
open aj af
variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
lemma mo (he : ag G) (hn : d3 G d) :
  (epsilon G : ℝ) < target G :=
 j9 he hn (fun o => mD G univ (k9 G d) o d)
end ab
namespace Br
open ab ab.aj ab.Angle ab.al
open OMA.S_arxiv_2611_29726 OMA.R_arxiv_2611_29726_R3
open Real Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}
lemma q3 (G : SimpleGraph V) (v : V) : degree G v = deg G v := by
 rw [degree, deg, dE, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
 rfl
lemma sY (h : ∀ v, Even (degree G v)) : ag G := fun v => q3 G v ▸ h v
lemma pC (G : SimpleGraph V) : orientationCount G = epsilon G := by
 have hc (F : V → Bool) : Nat.card {w // F w = true} = #{w | F w = true} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
 have key (D : V → V → Bool) (h1 : ∀ v w, D v w = true ↔ G.Adj v w ∧ D w v = false) (v : V) :
   deg G v = #{w | D v w = true} + #{w | D w v = true} := by
  rw [deg, dE, ← card_union_of_disjoint]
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
lemma vu (n : ℕ) : orientationCount (⊤ : SimpleGraph (Fin n)) = ai n := pC _
lemma s7 (G : SimpleGraph V) :
  ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v+1))) : ℝ)^(1/((degree G v:ℝ)+1)) =
   target G := by
 refine prod_congr rfl fun v _ => ?_
 rw [q3, vu, factor, one_div]
lemma xP (d : ℕ) :
  log (orientationCount (⊤ : SimpleGraph (Fin (d+1)))/2^(d/2*(d+1)))/(d+1) = bI d := by
 rw [vu, bI]
lemma ti {d : ℕ} (hd : 12 < d) :
  (let m : ℝ := d+1
  (log m+log (π/2)/2-1/2)/m+1/(8*m^2)-log (π/2)/2-log m/2 ≤ bI d) ↔ cC d := by
 rw [cC, n3, if_neg (not_le.mpr hd)]
lemma tC {d : ℕ} (he : ag G) (h : 20 ≤ d ∧ Fintype.card V = d+1 ∧
  10 ≤ ∑ i, (d-degree G i) ∧ 3*∑ i, (d-degree G i) ≤ 2*d ∧ (∀ i, 9*(d-degree G i) ≤ 2*d) ∧
  (∃ i, degree G i = d) ∧ 5 ≤ #{i | degree G i < d}) : d3 G d := by
 simp only [q3] at h
 obtain ⟨h1, h2, h3, h4, h5, ⟨i, hi⟩, h7⟩ := h
 exact { s0 := h1, even := hi ▸ he i, order := h2, missing := by omega, total := h4,
         aW := h5, mX := ⟨i, hi⟩, five := h7, ten := h3 }
lemma t1 : H1 := by
 constructor
 ·intro d he hd
  rw [xP]
  exact (ti hd).mpr (af.jP he)
 ·intro V _ G d hc he h
  rw [pC, s7]
  exact (mo (sY he) (tC (sY he) h)).le
end Br
end
theorem OMA.solution : OMA.R_arxiv_2611_29726_R3.H1 := Br.t1
