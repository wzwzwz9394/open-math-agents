import OMAStatements.S_oeis_a288249

/-!
# A288249

The upper bound comes from the merged proof by @longvvy credited below.
For the lower bound we construct polygons with the required signed area.
Work in coordinates (x,h) with h = y - x. Most edges join consecutive
levels. Two such edges in a fixed band are compatible when their ends
are in the same weak order and their horizontal displacements differ
(after orientation from the lower to the upper level).

We give 426 individual examples and 24 families indexed by t ≥ 0, one
for each residue modulo 24. In each family the vertices are organized in
alternating runs. The lengths, initial abscissae and levels vary linearly
with t. We check the entire family by comparing coefficients, including
at the two ends of every progression of edges. The cycle is recovered
from the groups by interleaving two consecutive progressions.

The examples at orders 23 and 24 are based on Tom Sirgedas's data in
@Deldor14's proof of R1.H2.R1. Orders 25 through 32 use coordinates from
@winsid96's R1.H2.R1.H1.R1. The examples at 131 and 149 come from the
2017 dxdy discussion (https://dxdy.ru/topic113868-75.html). All data,
including these reoriented or cyclically shifted examples, are checked
in this file.
-/


namespace LP
open OMA.S_oeis_a288249

/-- Work in coordinates (x,h) with h = y - x. -/
abbrev V := ℤ × ℤ
abbrev Arrow := V × V
def X (a : V) := a.1
def Y (a : V) := a.1 + a.2
def det (a b : V) := a.1*b.2 - b.1*a.2
def orient (e : Arrow) (p : V) := det (e.2-e.1) (p-e.1)
def dir (e f : Arrow) := det (e.2-e.1) (f.2-f.1)
def sep (e f : Arrow) := 0 < orient e f.1 * orient e f.2
def Clear (e f : Arrow) :=
  e.2 = f.1 ∨ f.2 = e.1 ∨ sep e f ∨ sep f e
def Good (e f : Arrow) := dir e f ≠ 0 ∧ Clear e f

lemma dir_swap (e f : Arrow) : dir f e = -dir e f := by
  simp only [dir, det]
  ring

lemma Clear.symm {e f : Arrow} (a : Clear e f) : Clear f e := by
  unfold Clear at *
  tauto

lemma Good.symm {e f : Arrow} (a : Good e f) : Good f e := by
  exact ⟨by rw [dir_swap]; exact neg_ne_zero.mpr a.1, a.2.symm⟩

def goal (n : ℕ) : ℤ := 2*(n:ℤ)^2 - 9*((n:ℤ)-1)
def Win (n : ℕ) := ∃ x y, Valid n x y ∧ (area2 n x y : ℤ) = goal n
def cost (e : Arrow) := det e.1 e.2

def Distinct (n : ℕ) (z : V → ℤ) (w : List Arrow) :=
  (∀ e ∈ w, 1 ≤ z e.1 ∧ z e.1 ≤ n) ∧ (w.map (fun e => z e.1)).Nodup

def link (w : List Arrow) := w.map Prod.snd = (w.map Prod.fst).rotate 1

lemma bij {n : ℕ} {z : V → ℤ} {w : List Arrow} (hw : w.length = n)
    (a : Distinct n z w) {f : ℕ → ℕ}
    (b : ∀ (i : ℕ) (hi : i < w.length), (f i : ℤ) = z w[i].1) :
    Set.BijOn f (Set.Iio n) (Set.Icc 1 n) := by
  have sub : Set.MapsTo f (Set.Iio n) (Set.Icc 1 n) := by
    intro i h
    have hi : i < w.length := hw.symm ▸ (Set.mem_Iio.mp h)
    have r := a.1 w[i] (List.getElem_mem hi)
    rw [← b i hi] at r
    exact Set.mem_Icc.mpr (by omega)
  have inj : Set.InjOn f (Set.Iio n) := by
    intro i hi j hj he
    change i < n at hi
    change j < n at hj
    have hi' : i < w.length := by omega
    have hj' : j < w.length := by omega
    apply (a.2.getElem_inj_iff (hi := by simpa using hi') (hj := by simpa using hj')).mp
    simp only [List.getElem_map]
    rw [← b i hi', ← b j hj', he]
  refine ⟨sub, inj, ?_⟩
  change Set.Icc 1 n ⊆ f '' Set.Iio n
  have eq : f '' Set.Iio n = Set.Icc 1 n := by
    apply Set.eq_of_subset_of_ncard_le sub.image_subset
    · rw [inj.ncard_image, Set.ncard_Iio_nat, Set.ncard_Icc_nat]
      omega
  exact eq.symm.subset

lemma map_sum {α : Type} (w : List α) (f : α → ℤ) (g : ℕ → ℤ)
    (b : ∀ (i : ℕ) (hi : i < w.length), g i = f w[i]) :
    (∑ i ∈ Finset.range w.length, g i) = (w.map f).sum := by
  rw [← Fin.sum_univ_eq_sum_range]
  rw [show w.map f = List.ofFn (fun i : Fin w.length => f w[i.val]) from by
    apply List.ext_getElem <;> simp]
  rw [List.sum_ofFn]
  exact Finset.sum_congr rfl (fun i _ => b i i.isLt)

lemma shear (a b c d : V) :
    cr (X b-X a) (Y b-Y a) (X d-X c) (Y d-Y c) = det (b-a) (d-c) := by
  simp [X,Y,cr,det]
  ring

lemma realize {n : ℕ} (hn : 22 < n) (w : List Arrow)
    (hw : w.length = n) (hl : link w)
    (hx : Distinct n X w) (hy : Distinct n Y w)
    (hp : ∀ e ∈ w, ∀ f ∈ w, e.1 ≠ f.1 → Good e f)
    (hc : (w.map cost).sum = -goal n) : Win n := by
  let x (i : ℕ) := (X (w.getD i 0).1).toNat
  let y (i : ℕ) := (Y (w.getD i 0).1).toNat
  have xx : ∀ i (h : i < w.length), (x i : ℤ) = X w[i].1 := by
    intro i h
    dsimp [x]
    rw [List.getD_eq_getElem w _ h, Int.toNat_of_nonneg]
    exact le_trans (by decide) (hx.1 _ (List.getElem_mem h)).1
  have yy : ∀ i (h : i < w.length), (y i : ℤ) = Y w[i].1 := by
    intro i h
    dsimp [y]
    rw [List.getD_eq_getElem w _ h, Int.toNat_of_nonneg]
    exact le_trans (by decide) (hy.1 _ (List.getElem_mem h)).1
  have next : ∀ i (h : i < w.length), (x ((i+1)%n) : ℤ) = X w[i].2 ∧
       (y ((i+1)%n) : ℤ) = Y w[i].2 := by
    intro i h
    have ht : (i+1)%n < w.length := hw.symm ▸ Nat.mod_lt (i+1) (by omega : n > 0)
    have he := congrArg (fun l => l[i]?) hl
    have h1 : i < (w.map Prod.snd).length := by simpa
    have h2 : i < ((w.map Prod.fst).rotate 1).length := by simpa
    rw [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2, List.getElem_rotate,
      List.getElem_map,List.getElem_map] at he
    simp only [Option.some.injEq, List.length_map] at he
    rw [xx _ ht, yy _ ht, he]
    subst n
    exact ⟨rfl,rfl⟩
  have ok (i j : ℕ) (hi : i < w.length) (hj : j < w.length) (hij : i ≠ j) :
      Good w[i] w[j] := by
    apply hp _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    intro eq
    apply hij
    apply (hx.2.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)).mp
    simp only [List.getElem_map,eq]
  refine ⟨x,y,⟨bij hw hx xx,bij hw hy yy,?_,?_⟩,?_⟩
  · intro i hi j hj hij
    have a : i < w.length := by omega
    have b : j < w.length := by omega
    rw [(next i a).1,(next i a).2, (next j b).1,(next j b).2,
      xx i a,yy i a,xx j b,yy j b,shear]
    exact (ok i j a b hij).1
  · intro i hi j hj hij hi' hj'
    have a : i < w.length := by omega
    have b : j < w.length := by omega
    simp only [(next i a).1,(next i a).2, (next j b).1,(next j b).2,
      xx i a,yy i a,xx j b,yy j b,shear]
    intro bad
    rcases (ok i j a b hij).2 with e|e|e|e
    · apply hi'
      have q := (next i a).1
      rw [e, ← xx j b] at q
      exact (bij hw hx xx).injOn (Set.mem_Iio.mpr (Nat.mod_lt _ (by omega))) hj
        (Int.ofNat_inj.mp q)
    · apply hj'
      have q := (next j b).1
      rw [e, ← xx i a] at q
      exact (bij hw hx xx).injOn (Set.mem_Iio.mpr (Nat.mod_lt _ (by omega))) hi
        (Int.ofNat_inj.mp q)
    · exact (not_lt.mpr bad.1) e
    · exact (not_lt.mpr bad.2) e
  · have ar : (∑ i ∈ Finset.range n, ((x i : ℤ) * y ((i+1)%n) -
          (x ((i+1)%n) : ℤ) * y i)) = -goal n := by
      rw [← hc]
      conv_lhs => arg 1; rw [← hw]
      apply map_sum
      intro i hi
      rw [xx i hi, yy i hi, (next i hi).1, (next i hi).2]
      simp only [X,Y,cost,det]
      ring
    unfold area2
    rw [ar,Int.natCast_natAbs,abs_neg,abs_of_nonneg]
    unfold goal
    nlinarith [(show (22:ℤ)<n by omega)]

end LP

namespace LP

def Share (e f : Arrow) := e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2
def Apart (e f : Arrow) := Share e f ∨ sep e f ∨ sep f e

lemma Share.symm {e f : Arrow} (h : Share e f) : Share f e := by
  unfold Share at *
  grind

lemma Apart.symm {e f : Arrow} (h : Apart e f) : Apart f e := by
  rcases h with u|u|u
  · exact Or.inl u.symm
  · exact Or.inr (Or.inr u)
  · exact Or.inr (Or.inl u)

lemma mapped_inj {α β : Type} {w : List α} {u : α → β} (hn : (w.map u).Nodup)
    {a b : α} (ha : a ∈ w) (hb : b ∈ w) (eq : u a = u b) : a = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
  have ij : i = j := by
    apply (hn.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)).mp
    simpa using eq
  subst j
  rfl

lemma good_of_apart {w : List Arrow} (hl : link w)
    (hx : (w.map (fun e => X e.1)).Nodup)
    {e f : Arrow} (he : e ∈ w) (hf : f ∈ w) (hne : e.1 ≠ f.1)
    (hd : dir e f ≠ 0) (h : Apart e f) : Good e f := by
  have hx' : (w.map Prod.fst).Nodup := by
    apply List.Nodup.of_map X
    simpa [Function.comp_def] using hx
  have hy : (w.map Prod.snd).Nodup := by
    rw [hl]
    exact List.nodup_rotate.mpr hx'
  refine ⟨hd,?_⟩
  rcases h with (a|a|a|a)|a|a
  · exact (hne a).elim
  · exact Or.inr (Or.inl a.symm)
  · exact Or.inl a
  · exact (hne (congrArg Prod.fst (mapped_inj hy he hf a))).elim
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr a))

/-- Barycentric coordinates, without any division. -/
structure Meet (e f : Arrow) (a b c d : ℤ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  sum : a+b = c+d
  pos : 0 < a+b
  xx : a*e.1.1 + b*e.2.1 = c*f.1.1 + d*f.2.1
  hh : a*e.1.2 + b*e.2.2 = c*f.1.2 + d*f.2.2

lemma Meet.swap {e f a b c d} (h : Meet e f a b c d) : Meet f e c d a b :=
  ⟨h.hc,h.hd,h.ha,h.hb,h.sum.symm,h.sum ▸ h.pos,h.xx.symm,h.hh.symm⟩

lemma meeting {e f : Arrow} (hd : dir e f ≠ 0)
    (a : ¬ sep e f) (b : ¬ sep f e) :
    ∃ i j k l : ℤ, Meet e f i j k l := by
  have x : orient e f.2 - orient e f.1 = dir e f := by
    simp [orient,dir,det]
    ring
  have y : orient f e.1 - orient f e.2 = dir e f := by
    simp [orient,dir,det]
    ring
  have signs {u v : ℤ} (p : ¬ 0 < u*v) (q : u < v) : u ≤ 0 ∧ 0 ≤ v := by
    constructor
    · by_contra! h; exact p (mul_pos h (h.trans q))
    · by_contra! h; exact p (mul_pos_of_neg_of_neg (q.trans h) h)
  unfold sep at a b
  rcases lt_or_gt_of_ne hd with h|h
  · have p := signs b (by omega)
    have q := signs (show ¬0 < orient e f.2 * orient e f.1 by rwa [mul_comm]) (by omega)
    refine ⟨orient f e.2,-orient f e.1,-orient e f.2,orient e f.1,
      ⟨p.2,by omega,by omega,q.2,by omega,by omega,?_,?_⟩⟩ <;>
      simp [orient,det] <;> ring
  · have p := signs a (by omega)
    have q := signs (show ¬0 < orient f e.2 * orient f e.1 by rwa [mul_comm]) (by omega)
    refine ⟨-orient f e.2,orient f e.1,orient e f.2,-orient e f.1,
      ⟨by omega,q.2,p.2,by omega,by omega,by omega,?_,?_⟩⟩ <;>
      simp [orient,det] <;> ring

lemma apart_of_meet {e f : Arrow} (hd : dir e f ≠ 0)
    (h : ∀ i j k l : ℤ, Meet e f i j k l → Share e f) : Apart e f := by
  by_cases x : sep e f
  · exact Or.inr (Or.inl x)
  by_cases y : sep f e
  · exact Or.inr (Or.inr y)
  obtain ⟨i,j,k,l,H⟩ := meeting hd x y
  exact Or.inl (h i j k l H)

lemma weight_bound {a b p q r : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : p ≤ r) (hq : q ≤ r) :
    a*p + b*q ≤ (a+b)*r := by
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

lemma weight_min {a b p q r : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : r ≤ p) (hq : r ≤ q) :
    (a+b)*r ≤ a*p + b*q := by
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

lemma no_h_meet {e f : Arrow} {a b c d t u : ℤ} (h : Meet e f a b c d)
    (et : e.1.2 ≤ t) (eu : e.2.2 ≤ t) (ft : u ≤ f.1.2) (fu : u ≤ f.2.2)
    (tu : t < u) : False := by
  have p := weight_bound h.ha h.hb et eu
  have q := weight_min h.hc h.hd ft fu
  rw [← h.sum,← h.hh] at q
  exact (not_lt.mpr (q.trans p)) (mul_lt_mul_of_pos_left tu h.pos)

lemma aligned {h p q r s a b c d : ℤ}
    (t : Meet ((p,h),(q,h+1)) ((r,h),(s,h+1)) a b c d)
    (l : p ≤ r) (u : q ≤ s) : Share ((p,h),(q,h+1)) ((r,h),(s,h+1)) := by
  have e : b = d := by
    have z := t.hh
    dsimp at z
    linear_combination z - h * t.sum
  have e' : a = c := by linarith only [t.sum,e]
  rcases eq_or_lt_of_le l with l|l
  · exact Or.inl (by rw [l])
  rcases eq_or_lt_of_le u with u|u
  · exact Or.inr (Or.inr (Or.inr (by rw [u])))
  have z := t.xx
  dsimp at z
  rw [← e,← e'] at z
  have one := mul_le_mul_of_nonneg_left (show p+1 ≤ r by omega) t.ha
  have two := mul_le_mul_of_nonneg_left (show q+1 ≤ s by omega) t.hb
  exfalso
  linarith only [z,one,two,t.pos]

lemma beside {h p q r s a b c d : ℤ}
    (t : Meet ((p,h),(q,h+1)) ((r,h+1),(s,h+1+1)) a b c d) :
    Share ((p,h),(q,h+1)) ((r,h+1),(s,h+1+1)) := by
  have e : a + d = 0 := by
    have z := t.hh
    dsimp at z
    linear_combination (h+1) * t.sum - z
  have ea : a = 0 := by linarith only [e,t.ha,t.hd]
  have ed : d = 0 := by omega
  have ec : b = c := by linarith only [ea,ed,t.sum]
  have z := t.xx
  dsimp at z
  have eq : q = r := by
    rw [ea,ed,← ec,zero_mul,zero_mul,zero_add,add_zero] at z
    exact mul_left_cancel₀ (by linarith only [ea,t.pos] : b ≠ 0) z
  exact Or.inr (Or.inr (Or.inl (by rw [eq])))


def Nice (e f : Arrow) := dir e f ≠ 0 ∧ Apart e f

lemma Nice.symm {e f} (h : Nice e f) : Nice f e :=
  ⟨by rw [dir_swap]; exact neg_ne_zero.mpr h.1,h.2.symm⟩

lemma Nice.rev {e f} (h : Nice e f) : Nice e.swap f := by
  have hd : dir e.swap f = -dir e f := by simp [dir,det]; ring
  refine ⟨hd.symm ▸ neg_ne_zero.mpr h.1,?_⟩
  rcases h.2 with a|a|a
  · left
    simp only [Share,Prod.fst_swap,Prod.snd_swap] at *
    tauto
  · right; left
    have he (p : V) : orient e.swap p = -orient e p := by simp [orient,det]; ring
    simpa only [sep, he, neg_mul_neg] using a
  · right; right
    simpa only [sep,Prod.fst_swap,Prod.snd_swap,mul_comm] using a

lemma Nice.transfer {e f g h : Arrow} (a : e = g ∨ e = g.swap) (b : f = h ∨ f = h.swap)
    (t : Nice g h) : Nice e f := by
  have v : Nice e h := a.elim (fun j => j.symm ▸ t) (fun j => j.symm ▸ t.rev)
  exact b.elim (fun j => j.symm ▸ v) (fun j => j.symm ▸ v.symm.rev.symm)

lemma unit_nice {h k p q r s : ℤ}
    (l : h < k ∨ (h = k ∧ p ≤ r ∧ q ≤ s))
    (v : q-p ≠ s-r) : Nice ((p,h),(q,h+1)) ((r,k),(s,k+1)) := by
  have hd : dir ((p,h),(q,h+1)) ((r,k),(s,k+1)) ≠ 0 := by
    simpa [dir,det, sub_eq_zero] using v
  refine ⟨hd,apart_of_meet hd ?_⟩
  intro a b c d t
  rcases l with lk|⟨rfl,lq,ls⟩
  · rcases eq_or_lt_of_le (show h+1 ≤ k by omega) with lk|lk
    · subst k
      exact beside t
    · exact (no_h_meet t (show h ≤ h+1 by omega) le_rfl le_rfl (show k ≤ k+1 by omega) lk).elim
  · exact aligned t lq ls
end LP

namespace LP

abbrev Pt := ℕ × ℕ

structure E where
  a : Pt
  b : Pt
  h : ℕ
  k : ℕ
  l : ℕ
  r : ℕ

def edge (n : ℕ) (a b : Pt) : E :=
  let u := n + a.2 - a.1
  let v := n + b.2 - b.1
  if Nat.ble u v then ⟨a,b,u,v,a.1,b.1⟩ else ⟨a,b,v,u,b.1,a.1⟩

def turn (a b c : Pt) : Ordering :=
  compare (a.1 * b.2 + b.1 * c.2 + c.1 * a.2) (b.1 * a.2 + c.1 * b.2 + a.1 * c.2)

def apart (a b c d : Pt) : Bool :=
  let p := turn a b c
  p != .eq && p == turn a b d ||
  (let r := turn c d a
   r != .eq && r == turn c d b)

def parallel (a b c d : Pt) : Bool :=
  (a.1 * c.2 + b.1 * d.2 + a.2 * d.1 + b.2 * c.1 ==
    a.1 * d.2 + b.1 * c.2 + a.2 * c.1 + b.2 * d.1)

def regular (e : E) : Bool := Nat.beq (e.h + 1) e.k

def test (e f : E) : Bool :=
  (!parallel e.a e.b f.a f.b) &&
   (Nat.ble (e.k + 1) f.h || Nat.ble (f.k + 1) e.h ||
    e.b == f.a || f.b == e.a || apart e.a e.b f.a f.b)

def le (e f : E) : Bool := Nat.ble (e.h+1) f.h ||
  (Nat.beq e.h f.h && Nat.ble e.l f.l && Nat.ble e.r f.r)

def ascend : List E → Bool
  | [] => true
  | [_] => true
  | e::f::xs => le e f && ascend (f::xs)

def mark (u p : ℕ) := u ||| (1 <<< p)
def fresh (u p : ℕ) := !(u.testBit p)
def slope (n : ℕ) (e : E) := n + e.r - e.l
def inside (n : ℕ) (a : Pt) :=
  Nat.ble 1 a.1 && Nat.ble a.1 n && Nat.ble 1 a.2 && Nat.ble a.2 n

def check (n : ℕ) (all : List E) : List E → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | (e :: es), x, y, v =>
    fresh x e.a.1 && fresh y e.a.2 &&
    (if regular e then fresh v (slope n e)
     else all.all (fun f => e.a.1 == f.a.1 || test e f)) &&
    check n all es (mark x e.a.1) (mark y e.a.2)
      (if regular e then mark v (slope n e) else v)
def edges (n : ℕ) (a : Pt) : List Pt → List E
 | [] => []
 | b::rest => edge n a b :: edges n b rest

def mg : ℕ → List E → List E → List E
  | 0, x, y => x ++ y
  | _+1, [], y => y
  | _+1, x, [] => x
  | f+1, x::xs, y::ys =>
    if le x y then x :: mg f xs (y::ys) else y :: mg f (x::xs) ys

def sort : ℕ → List E → List E
  | 0, x => x
  | f+1, x =>
    let n := x.length
    if Nat.ble n 1 then x else
      mg n (sort f (x.take (n / 2))) (sort f (x.drop (n / 2)))

def sumOk (n : ℕ) : List E → ℕ → ℕ → Bool
  | [], i, j => Nat.beq (i+2*n*n) (j+9*(n-1))
  | e::es, i, j => inside n e.a && inside n e.b &&
    sumOk n es (i+e.a.1*e.b.2) (j+e.a.2*e.b.1)

def finiteCheck (n : ℕ) (es : List E) :=
  Nat.beq es.length n && sumOk n es 0 0 &&
  check n es es 0 0 0 && ascend (sort 10 (es.filter regular))

/-- Four bits generally give the shift from the point two places earlier.
A zero tag introduces a literal, with ten bits for each coordinate. -/
def readPts : ℕ → ℕ → Pt → Pt → List Pt
  | 0, _, _, _ => []
  | k+1, u, a, b =>
    let z := u % 16
    let p := if Nat.beq z 0 then (u/16%1024,u/16384%1024)
             else if Nat.ble z 7 then (a.1+z,a.2+z)
             else (a.1-(z-7),a.2-(z-7))
    p :: readPts k (if Nat.beq z 0 then u/16777216 else u/16) b p

def small (n u : ℕ) := finiteCheck n (edges n (3,2)
  (readPts (n-1) u (0,0) (0,0) ++ [(3,2)]))
end LP

namespace LP

lemma mg_perm (k : ℕ) (x y : List E) : (mg k x y).Perm (x ++ y) := by
  induction k generalizing x y with
  | zero => simp [mg]
  | succ k ih =>
    cases x with
    | nil => simp [mg]
    | cons a x =>
      cases y with
      | nil => simp [mg]
      | cons b y =>
        rw [mg]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons b).trans List.perm_middle.symm

lemma sort_perm (k : ℕ) (x : List E) : (sort k x).Perm x := by
  induction k generalizing x with
  | zero => simp [sort]
  | succ k ih =>
    rw [sort]
    split
    · rfl
    · apply (mg_perm _ _ _).trans
      apply ((ih (x.take (x.length/2))).append (ih (x.drop (x.length/2)))).trans
      rw [List.take_append_drop]

lemma le_transitive {e f g : E} (a : le e f) (b : le f g) : le e g := by
  simp only [le,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at *
  omega

lemma ordered {es} (h : ascend es) : es.Pairwise (fun a b => le a b = true) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    cases es with
    | nil => simp
    | cons f es =>
      rw [ascend,Bool.and_eq_true] at h
      have p := ih h.2
      refine List.pairwise_cons.mpr ⟨?_,p⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact h.1
      exact le_transitive h.1 ((List.pairwise_cons.mp p).1 _ hg)

lemma comparable {es : List E} (h : ascend (sort 10 (es.filter regular))) :
    es.Pairwise (fun a b => regular a → regular b → le a b ∨ le b a) := by
  apply List.pairwise_filter.mp
  apply ((sort_perm 10 _).pairwise_iff (by intros; tauto)).mp
  exact (ordered h).imp (fun t => Or.inl t)

lemma unmark {p q v} (h : fresh (mark v p) q) : fresh v q ∧ p ≠ q := by
  simpa [fresh,mark,Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow] using h

def Unused (n x y v : ℕ) (e : E) :=
  fresh x e.a.1 ∧ fresh y e.a.2 ∧ (regular e → fresh v (slope n e))

def Different (n : ℕ) (e f : E) :=
  e.a.1 ≠ f.a.1 ∧ e.a.2 ≠ f.a.2 ∧
    (regular e → regular f → slope n e ≠ slope n f)

lemma checked {n all es x y v} (h : check n all es x y v) :
    (∀ e ∈ es, Unused n x y v e) ∧ es.Pairwise (Different n) ∧
    (∀ e ∈ es, regular e ≠ true → ∀ f ∈ all, e.a.1 ≠ f.a.1 → test e f) := by
  induction es generalizing x y v with
  | nil => simp
  | cons e es ih =>
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨p,q,r⟩ := ih h.2
    have a : Unused n x y v e := by
      refine ⟨h.1.1.1,h.1.1.2,?_⟩
      intro t
      simpa only [t,if_true] using h.1.2
    have b : ∀ f ∈ es, Unused n x y v f ∧ Different n e f := by
      intro f hf
      obtain ⟨fx,fy,fv⟩ := p f hf
      obtain ⟨xp,xq⟩ := unmark fx
      obtain ⟨yp,yq⟩ := unmark fy
      refine ⟨⟨xp,yp,?_⟩,xq,yq,?_⟩
      · intro u
        specialize fv u
        split at fv
        · exact (unmark fv).1
        exact fv
      · intro t u
        specialize fv u
        rw [if_pos t] at fv
        exact (unmark fv).2
    refine ⟨List.forall_mem_cons.mpr ⟨a,fun f hf => (b _ hf).1⟩,
      List.pairwise_cons.mpr ⟨fun f hf => (b _ hf).2,q⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨?_,r⟩
    intro h0 f hf hn
    have u := h.1.2
    rw [if_neg h0,List.all_eq_true] at u
    exact (Bool.or_eq_true _ _ ▸ u f hf : (_ == _) = true ∨ _).resolve_left
      (fun y => hn (beq_iff_eq.mp y))
end LP

namespace LP

def liftP (p : Pt) : V := (p.1, (p.2:ℤ) - p.1)
def arrow (e : E) : Arrow := (liftP e.a,liftP e.b)
def flat (n : ℕ) (e : E) : Arrow :=
  ((e.l,(e.h:ℤ)-n),(e.r,(e.k:ℤ)-n))

def Form (n : ℕ) (e : E) :=
  e = edge n e.a e.b ∧ inside n e.a ∧ inside n e.b

lemma Form.data {n e} (h : Form n e) :
    e.h ≤ e.k ∧ e.l ≤ n ∧ e.r ≤ n ∧
    (arrow e = flat n e ∨ arrow e = (flat n e).swap) ∧
    (arrow e).1.2 ≤ (e.k:ℤ)-n ∧ (arrow e).2.2 ≤ (e.k:ℤ)-n ∧
    (e.h:ℤ)-n ≤ (arrow e).1.2 ∧ (e.h:ℤ)-n ≤ (arrow e).2.2 := by
  rcases h with ⟨a,b,c⟩
  simp only [inside,Bool.and_eq_true,Nat.ble_eq] at b c
  have eq₁ : ((n + e.a.2 - e.a.1 : ℕ) : ℤ) - n = (e.a.2 : ℤ) - e.a.1 := by omega
  have eq₂ : ((n + e.b.2 - e.b.1 : ℕ) : ℤ) - n = (e.b.2 : ℤ) - e.b.1 := by omega
  rw [a]
  clear a
  unfold edge
  dsimp only
  split <;> rename_i h <;> simp only [Nat.ble_eq] at h <;>
    simp only [liftP,arrow,flat,Prod.swap_prod_mk,Prod.mk.injEq,eq₁,eq₂,or_true,true_or,true_and] <;> omega

lemma same_strip {n : ℕ} {e f : E} (he : Form n e) (hf : Form n f)
    (re : regular e) (rf : regular f) (sl : slope n e ≠ slope n f)
    (hl : le e f) : Nice (arrow e) (arrow f) := by
  apply Nice.transfer he.data.2.2.2.1 hf.data.2.2.2.1
  simp only [regular,Nat.beq_eq] at re rf
  simp only [le,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hl
  have a : (e.k:ℤ)-n = ((e.h:ℤ)-n)+1 := by omega
  have b : (f.k:ℤ)-n = ((f.h:ℤ)-n)+1 := by omega
  unfold flat
  rw [a,b]
  apply unit_nice
  · omega
  · unfold slope at sl
    omega

lemma para_ok (a b c d : Pt) (h : (!parallel a b c d) = true) :
    dir (liftP a,liftP b) (liftP c,liftP d) ≠ 0 := by
  simp only [parallel,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  intro hz
  apply h
  simp only [dir,det,liftP,Prod.fst_sub,Prod.snd_sub] at hz
  zify
  linear_combination hz

lemma turn_lt (a b c : Pt) (h : turn a b c = .lt) :
    orient (liftP a,liftP b) (liftP c) < 0 := by
  unfold turn at h
  replace h := compare_lt_iff_lt.mp h
  zify at h
  simp only [orient,det,liftP,Prod.fst_sub,Prod.snd_sub]
  linear_combination h

lemma turn_gt (a b c : Pt) (h : turn a b c = .gt) :
    0 < orient (liftP a,liftP b) (liftP c) := by
  unfold turn at h
  replace h := compare_gt_iff_gt.mp h
  zify at h
  simp only [orient,det,liftP,Prod.fst_sub,Prod.snd_sub]
  linear_combination h

lemma sep_of_turn (a b c d : Pt) (h : turn a b c ≠ .eq)
    (t : turn a b c = turn a b d) :
    sep (liftP a,liftP b) (liftP c,liftP d) := by
  cases x : turn a b c with
  | lt => exact mul_pos_of_neg_of_neg (turn_lt _ _ _ x) (turn_lt _ _ _ (t.symm.trans x))
  | gt => exact mul_pos (turn_gt _ _ _ x) (turn_gt _ _ _ (t.symm.trans x))
  | eq => contradiction

lemma test_good {n e f} (he : Form n e) (hf : Form n f) (ht : test e f) :
    Nice (arrow e) (arrow f) := by
  simp only [test,apart,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,
    beq_iff_eq,bne_iff_ne] at ht
  have hd : dir (arrow e) (arrow f) ≠ 0 := para_ok _ _ _ _ ht.1
  refine ⟨hd,?_⟩
  obtain ⟨e1,e2,e3,e4⟩ := he.data.2.2.2.2
  obtain ⟨f1,f2,f3,f4⟩ := hf.data.2.2.2.2
  rcases ht.2 with (((a|a)|a)|a)|⟨a,b⟩|⟨a,b⟩
  · apply apart_of_meet hd
    exact fun _ _ _ _ h => (no_h_meet h e1 e2 f3 f4 (by omega)).elim
  · apply apart_of_meet hd
    exact fun _ _ _ _ h => (no_h_meet h.swap f1 f2 e3 e4 (by omega)).elim
  · exact Or.inl (Or.inr (Or.inr (Or.inl (congrArg liftP a))))
  · exact Or.inl (Or.inr (Or.inl (congrArg liftP a.symm)))
  · exact Or.inr (Or.inl (sep_of_turn _ _ _ _ a b))
  · exact Or.inr (Or.inr (sep_of_turn _ _ _ _ a b))
end LP

namespace LP

lemma good_pairs {n : ℕ} {es : List E} (forms : ∀ e ∈ es, Form n e)
    (qc : check n es es 0 0 0) (ac : ascend (sort 10 (es.filter regular))) :
    es.Pairwise (fun a b => Nice (arrow a) (arrow b)) := by
  obtain ⟨_,diff,exc⟩ := checked qc
  have t := diff.imp₂ (fun _ _ h g => And.intro h g) (comparable ac)
  refine t.imp_of_mem ?_
  intro a b ma mb z
  obtain ⟨⟨ax,_,s⟩,g⟩ := z
  by_cases ra : regular a
  · by_cases rb : regular b
    · rcases g ra rb with ab|ba
      · exact same_strip (forms a ma) (forms b mb) ra rb (s ra rb) ab
      exact (same_strip (forms b mb) (forms a ma) rb ra (s ra rb).symm ba).symm
    exact (test_good (forms b mb) (forms a ma) (exc b mb rb a ma ax.symm)).symm
  exact test_good (forms a ma) (forms b mb) (exc a ma ra b mb ax)

lemma sum_ok {n : ℕ} (hn : 22 < n) {es : List E} {i j}
    (h : sumOk n es i j) :
    (∀ e ∈ es, inside n e.a ∧ inside n e.b) ∧
      ((es.map arrow).map cost).sum + i - j = - goal n := by
  induction es generalizing i j with
  | nil =>
    simpa [sumOk,Nat.beq_eq,goal] using
      (show (([] : List ℤ).sum + (i:ℤ) - j = -goal n) from by
        simp only [sumOk,Nat.beq_eq] at h
        zify [show 1 ≤ n by omega] at h
        simp only [List.sum_nil,goal]
        linear_combination h)
  | cons e es ih =>
    simp only [sumOk,Bool.and_eq_true] at h
    have recu := ih h.2
    refine ⟨List.forall_mem_cons.mpr ⟨h.1,recu.1⟩,?_⟩
    have z := recu.2
    simp only [Nat.cast_add,Nat.cast_mul] at z
    simp only [List.map_cons,List.sum_cons,cost,arrow,liftP,det] at *
    linear_combination z

lemma edge_points (n : ℕ) (p q : Pt) :
    (edge n p q).a = p ∧ (edge n p q).b = q := by
  unfold edge
  dsimp only
  split <;> exact ⟨rfl,rfl⟩

lemma edge_forms {n p l} {e : E} (h : e ∈ edges n p l) :
    e = edge n e.a e.b := by
  induction l generalizing p with
  | nil => simp [edges] at h
  | cons q l ih =>
    rw [edges,List.mem_cons] at h
    rcases h with rfl|h
    · rw [(edge_points n p q).1,(edge_points n p q).2]
    exact ih h

lemma edge_link (n : ℕ) (a b : Pt) (p : List Pt) :
    ((edges n a (p ++ [b])).map arrow).map Prod.fst = liftP a :: p.map liftP ∧
    ((edges n a (p ++ [b])).map arrow).map Prod.snd = (p ++ [b]).map liftP := by
  induction p generalizing a with
  | nil => simp [edges,arrow,(edge_points n a b).1,(edge_points n a b).2]
  | cons c p ih =>
    simp only [List.cons_append,edges,List.map_cons]
    rw [(ih c).1,(ih c).2]
    simp only [arrow,(edge_points n a c).1,(edge_points n a c).2,and_self]

theorem small_win {n : ℕ} (hn : 22 < n) (u : ℕ) (ok : small n u) : Win n := by
  let es := edges n (3,2) (readPts (n-1) u (0,0) (0,0) ++ [(3,2)])
  change finiteCheck n es at ok
  simp only [finiteCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨len,h⟩,qc⟩,ac⟩ := ok
  obtain ⟨r,ar⟩ := sum_ok hn h
  obtain ⟨_,diff,_⟩ := checked qc
  have wk : link (es.map arrow) := by
    have q := edge_link n (3,2) (3,2) (readPts (n-1) u (0,0) (0,0))
    unfold es link
    rw [q.1,q.2,List.rotate_cons_succ]
    simp
  have bx : Distinct n X (es.map arrow) := by
    constructor
    · intro e he
      obtain ⟨f,mf,rfl⟩ := List.mem_map.mp he
      have k := (r f mf).1
      simp only [inside,Bool.and_eq_true,Nat.ble_eq] at k
      simp only [arrow,liftP,X]
      omega
    · rw [List.Nodup,List.pairwise_map,List.pairwise_map]
      exact diff.imp (fun t => fun eq => t.1 (Int.ofNat_inj.mp eq))
  have by' : Distinct n Y (es.map arrow) := by
    constructor
    · intro e he
      obtain ⟨f,mf,rfl⟩ := List.mem_map.mp he
      have k := (r f mf).1
      simp only [inside,Bool.and_eq_true,Nat.ble_eq] at k
      simp only [arrow,liftP,Y]
      omega
    · rw [List.Nodup,List.pairwise_map,List.pairwise_map]
      refine diff.imp ?_
      intro a b h e
      simp only [arrow,liftP,Y] at e
      exact h.2.1 (by omega)
  have forms : ∀ e ∈ es, Form n e := fun e m => ⟨edge_forms m,r e m⟩
  have pa : (es.map arrow).Pairwise Nice := List.pairwise_map.mpr (good_pairs forms qc ac)
  let : Std.Symm Nice := ⟨fun _ _ t => t.symm⟩
  refine realize hn _ (by simpa using len : (es.map arrow).length = n) wk bx by' ?_ (by simpa using ar)
  intro e he f hf hne
  have nice := pa.forall he hf (fun eq => hne (congrArg Prod.fst eq))
  exact good_of_apart wk bx.2 he hf hne nice.1 nice.2

end LP

/- Individual witnesses, ordered by decreasing size. -/
namespace LP
def w621 : PLift (Win 621) := .up (small_win (by decide) 0x66c09ae6d09b66b09b001000c0208a01c07080380c0a0240900581509a5d300681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8d8a8a8a8a8a8290a4082d8b608a83b0ec08b99a6704f13c031413131313131313131313131313131313131313131313131313151313131313131313131313131313131613131313129ca7012489201311b86e01313116c5b05013f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b94ed3901751d40749d104f93e099e6809aa6a04fdd509a269041313131313131313131313131313131313131313131313131513131313131313131313131313131313131313131313131313131313131313131313131313131313151313131515131313131313131313131313131313131313131713141044130755d602102008010340f006c1c010300d04 (by decide +kernel))
def w604 : PLift (Win 604) := .up (small_win (by decide) 0x65b096a5c09725a096c01000c0209c01c070803c0d0a02409005815006c190961c7005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8a8a8a8a8d8a8a8a826c9b082c0b008a8398e608b9565604cd3303141313131313131313131313131313131313131313131313131513131313131313131313131313131316131313131312789e0123c8f01311ac6b01313116c5b04dd360a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b84c930071dc604d535095a5709665904d9c8095e58041313131313131313131313131313131313131313131313151313131313131313131313131313131313131313131313131313131313131313131313131313131513131515131313131313131313131313131313131313131317141510300e0721c902120641a020380f04 (by decide +kernel))
def w597 : PLift (Win 597) := .up (small_win (by decide) 0x654094e55095653095001000c0208a01c07080380c0a024090058150945c100681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8a8a8a8d8a8a8a8a8a82789e082c0b008a838ce308b93a4f04c130031413131313131313131313131313131313131313131313131315131313131313131313131313131316131313131284a1012308c01311ac6b0131311605804d1330a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b94bd2d01709c20701bf04c932093e50094a5204cdc3094251041313131313131313131313131313131313131313131313151313131313131313131313131313131313131313131313131313131313131313131313131313151313131515131313131313131313131313131313131313171314104413070dc402102008010340f006c1c010300d04 (by decide +kernel))
def w580 : PLift (Win 580) := .up (small_win (by decide) 0x643090a44091242090c01000c0209c01c070803c0d0a02409005815006c190901b5005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8a8a8a8d8a8a8a825495082a8aa08a8374dd08b8f63e049d2703141313131313131313131313131313131313131313131313151313131313131313131313131313161313131313126098012248901311a0680131311605804ad2a0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b84992406d5b404a52908fa3f09064104a9b608fe400413131313131313131313131313131313131313131313151313131313131313131313131313131313131313131313131313131313131313131313131315131315151313131313131313131313131313131313131317141510300e06d9b702120641a020380f04 (by decide +kernel))
def w577 : PLift (Win 577) := .up (small_win (by decide) 0x64008fe4109063f090001000c0208a01c07080380c0a0240900581508f5b200681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8a8a8d8a8a8a8a8a8a826c9b082a8aa08370dc08b8ea3b049926031413131313131313131313131313131313131313131313141313131313131313131313131313131613131312789e012188601311a0680131311545504a9290a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b949523016cdb306c5b004a12808ee3c08fa3e04a5b408f23d04131313131313131313131313131313131313131313131413131313131313131313131313131313131313131313131313131313131313131313131313151313131515131313131313131313131313131313131317131410441306d1b502102008010340f006c1c010300d04 (by decide +kernel))
def w573 : PLift (Win 573) := .up (small_win (by decide) 0x63c08ee3d08f63b08f001000c0208a01c07080380c0a0240900581508e5af00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8a8a8d8a8a8a8a8a826098082a8aa08a8368da08b8da370491240314131313131313131313131313131313131313131313131315131313131313131313131313131613131313126c9b012188601311a0680131311545504a1270a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b948d21016c1b006b9ad04992608de3808ea3a049db108e239041313131313131313131313131313131313131313131315131313131313131313131313131313131313131313131313131313131313131313131313151313131515131313131313131313131313131313131317131410441306c5b202102008010340f006c1c010300d04 (by decide +kernel))
def w560 : PLift (Win 560) := .up (small_win (by decide) 0x62f08ba3008c22e08bc01000c0209c01c070803c0d0a02409005815006c1908b1a6005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8a8a8a8d8a8a8a82489208290a408358d608b8a62a04751d03141313131313131313131313131313131313131313131413131313131313131313131313131316131313131254950121886013119465013131154550485200a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b84711a0699a5047d1f08aa2b08b62d0481a708ae2c0413131313131313131313131313131313131313131314131313131313131313131313131313131313131313131313131313131313131313131313151313151513131313131313131313131313131313131317141510300e069da802120641a020380f04 (by decide +kernel))
def w556 : PLift (Win 556) := .up (small_win (by decide) 0x62b08aa2c08b22a08ac01000c0209c01c070803c0d0a02409005815006c1908a1a3005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8a8a8d8a8a8a823c8f08290a408a8350d408b89626046d1b03141313131313131313131313131313131313131313131315131313131313131313131313131613131313131248920120c8301311946501313115455047d1e0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b846918068da204751d089a2708a6290479a4089e2804131313131313131313131313131313131313131313151313131313131313131313131313131313131313131313131313131313131313131313151313151513131313131313131313131313131313131317141510300e0691a502120641a020380f04 (by decide +kernel))
def w553 : PLift (Win 553) := .up (small_win (by decide) 0x628089e2908a62708a001000c0208a01c07080380c0a024090058150895a000681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8a8d8a8a8a8a8a8a82549508290a40834cd308b88a2304691a03141313131313131313131313131313131313131313131413131313131313131313131313131613131312609801200800131194650131311485204791d0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b94651701685a1067d9e04711c088e24089a260475a208922504131313131313131313131313131313131313131313141313131313131313131313131313131313131313131313131313131313131313131313151313131515131313131313131313131313131313131713141044130689a302102008010340f006c1c010300d04 (by decide +kernel))
def w549 : PLift (Win 549) := .up (small_win (by decide) 0x624088e25089623089001000c0208a01c07080380c0a0240900581508859d00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8a8d8a8a8a8a8a82489208290a408a8344d108b87a1f04611803141313131313131313131313131313131313131313131315131313131313131313131313161313131312549501200800131194650131311485204711b0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b945d15016799e06719b04691a087e20088a22046d9f08822104131313131313131313131313131313131313131313151313131313131313131313131313131313131313131313131313131313131313131315131313151513131313131313131313131313131313171314104413067da002102008010340f006c1c010300d04 (by decide +kernel))
def w539 : PLift (Win 539) := .up (small_win (by decide) 0x61a08661b086e19086801000c0208a01c07004410005814085d9500481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8a8a8a8a8a8a8d8a8a8a822c8b0828ca308a8334cd083a4e908b8521504491203141313131313131313131313141313131313131313131513131313131313131313131613131313131312388e011fc7f01194650131314112c4b0459150a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8b94450f0165996065193045114085616086218045597085a170413131313131313131313131413131313131313131513131313131313131313131313131313131313131313131313131313131313131314131313131515141313131313131313131313131313131615104012065d980254710340e04 (by decide +kernel))
def w536 : PLift (Win 536) := .up (small_win (by decide) 0x617085a18086216085c01000c0209c01c070803c0d0a02409005815006c19085194005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8a8a8d8a8a8a82308c082789e08334cd08b84612044511031413131313131313131313131313131313131313131413131313131313131313131313131613131313123c8f0120080013118862013131148520455140a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b84410e065193044d13084a13085615045195084e1404131313131313131313131313131313131313131314131313131313131313131313131313131313131313131313131313131313131313131513131515131313131313131313131313131313131317141510300e06559602120641a020380f04 (by decide +kernel))
def w533 : PLift (Win 533) := .up (small_win (by decide) 0x614084e15085613085001000c0208a01c07080380c0a0240900581508459100681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8c8a8a8a8a8a8d8a8a8a8a8a8a82409008288a208a8330cc08b83a0f04411003141313131313131313131313131313131313131313131513131313131313131313131613131313124c93011ec7b013118c63013131411304c0451130a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b943d0d016499206418f044912083e10084a12044d9308421104131313131313131313131313131313131313131315131313131313131313131313131313131313131313131313131313131313131313151313131515141313131313131313131313131313171314104413064d9402102008010340f006c1c010300d04 (by decide +kernel))
def w532 : PLift (Win 532) := .up (small_win (by decide) 0x613084a14085212084c01000c0209c01c070803c0d0a02409005815006c19084191005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8a8d8a8a8a822489082789e08a832ccb08b8360e043d0f03141313131313131313131313131313131313131313131513131313131313131313131316131313131312308c011f47d01311886201313114852044d120a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b84390c064590044511083a0f084611044992083e10041313131313131313131313131313131313131313151313131313131313131313131313131313131313131313131313131313131313131513131515131313131313131313131313131313131317141510300e06499302120641a020380f04 (by decide +kernel))
def w529 : PLift (Win 529) := .up (small_win (by decide) 0x610083e1108460f084001000c0208a01c07080380c0a0240900581508358e00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8d8a8a8a8a8a8a823c8f082789e08328ca08b82a0b04390e03141313131313131313131313131313131313131313141313131313131313131313131316131313124892011e87a01311886201313113c4f0449110a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b94350b0163d8f06358c044110082e0c083a0e04459008320d0413131313131313131313131313131313131313131413131313131313131313131313131313131313131313131313131313131313131315131313151513131313131313131313131313131317131410441306419102102008010340f006c1c010300d04 (by decide +kernel))
def w525 : PLift (Win 525) := .up (small_win (by decide) 0x60c082e0d08360b083001000c0208a01c07080380c0a0240900581508258b00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8d8a8a8a8a8a82308c082789e08a8320c808b81a0704310c03141313131313131313131313131313131313131313131513131313131313131313131613131313123c8f011e87a01311886201313113c4f04410f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b942d09016318c06298904390e081e08082a0a043d8d08220904131313131313131313131313131313131313131315131313131313131313131313131313131313131313131313131313131313131315131313151513131313131313131313131313131317131410441306358e02102008010340f006c1c010300d04 (by decide +kernel))
def w516 : PLift (Win 516) := .up (small_win (by decide) 0x603080a04081202080c01000c0209c01c070803c0d0a02409005815006c19080185005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8c8a8a8a8a8a8d8a8a8a8a821c87082709c08a8318c608b7f5fe041d070314131313131313131313131313131313131313131315131313131313131313131316131313131312288a011e078013118060013131411304c042d0a0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b84190406158404250907f9ff08060104298607fe00041313131313131313131313131313131313131315131313131313131313131313131313131313131313131313131313131313131315131315151413131313131313131313131313131317141510300e06198702120641a020380f04 (by decide +kernel))
def w515 : PLift (Win 515) := .up (small_win (by decide) 0x602080603080e01080801000c0208a01c0700441000581407fd8300481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a8c8a8a8a8a8a8d8a8a8a8a8224890826c9b08a8308c208b7f1fd04190603141313131313131313131313131313131313131313131513131313131313131313161313131312308c011e87a01311886201313141120480429090a8a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b941503016118406098104210807f5fe08020004258507f9ff041313131313131313131313131313131313131313151313131313131313131313131313131313131313131313131313131313131513131313151514131313131313131313131313131316151040120615860254710340e04 (by decide +kernel))
def w512 : PLift (Win 512) := .up (small_win (by decide) 0x5ff07fa000801fe07fc01000c0209c01c070803c0d0a02409005815006c1907f182005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8a8d8a8a8a821886082609808310c408b7e5fa04150503141313131313131313131313131313131313131314131313131313131313131313131613131313122489011e87a013117c5f01313113c4f0425080a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b841102060981041d0707e9fb07f5fd04218307edfc041313131313131313131313131313131313131314131313131313131313131313131313131313131313131313131313131313131315131315151313131313131313131313131313131317141510300e060d8402120641a020380f04 (by decide +kernel))
def w509 : PLift (Win 509) := .up (small_win (by decide) 0x5fc07edfd07f5fb07f001000c0208a01c07080380c0a0240900581507e57f00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8c8a8a8a8a8d8a8a8a8a8a8a82288a082709c08a830cc308b7d9f7041104031413131313131313131313131313131313131313131513131313131313131313161313131312348d011d47501311806001313141124490421070a8a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b940d01016018005f97d04190607ddf807e9fa041d8107e1f904131313131313131313131313131313131313131513131313131313131313131313131313131313131313131313131313131313151313131515141313131313131313131313131317131410441306058202102008010340f006c1c010300d04 (by decide +kernel))
def w508 : PLift (Win 508) := .up (small_win (by decide) 0x5fb07e9fc07f1fa07ec01000c0209c01c070803c0d0a02409005815006c1907e17f005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8d8a8a8a820c83082609808a8308c208b7d5f6040d0303141313131313131313131313131313131313131313151313131313131313131313161313131313121886011dc77013117c5f01313113c4f041d060a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b84090005fd7e04150507d9f707e5f904198007ddf80413131313131313131313131313131313131313151313131313131313131313131313131313131313131313131313131313131315131315151313131313131313131313131313131317141510300e06018102120641a020380f04 (by decide +kernel))
def w505 : PLift (Win 505) := .up (small_win (by decide) 0x5f807ddf907e5f707e001000c0208a01c07080380c0a0240900581507d57c00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8d8a8a8a8a8a8a822489082609808304c108b7c9f3040902031413131313131313131313131313131313131313141313131313131313131313131613131312308c011d074013117c5f0131311304c0419050a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9404ff015f57d05ed7a04110407cdf407d9f604157e07d1f504131313131313131313131313131313131313131413131313131313131313131313131313131313131313131313131313131313151313131515131313131313131313131313131317131410441305f97f02102008010340f006c1c010300d04 (by decide +kernel))
def w501 : PLift (Win 501) := .up (small_win (by decide) 0x5f407cdf507d5f307d001000c0208a01c07080380c0a0240900581507c57900681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8d8a8a8a8a8a821886082609808a82fcbf08b7b9ef0401000314131313131313131313131313131313131313131315131313131313131313131613131313122489011d074013117c5f0131311304c0411030a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b93fcfd015e97a05e17704090207bdf007c9f2040d7b07c1f1041313131313131313131313131313131313131315131313131313131313131313131313131313131313131313131313131313151313131515131313131313131313131313131317131410441305ed7c02102008010340f006c1c010300d04 (by decide +kernel))
def w495 : PLift (Win 495) := .up (small_win (by decide) 0x5ee07b5ef07bded07b801000c0208a01c0700441000581407ad7400481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a8c8a8a8a8a8d8a8a8a8a8a8218860825495082ecbb08b7a1e903f0fc03141313131313131313131313131313131313131314131313131313131313131316131313122489011d074013117c5f01313141114450400ff0a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b93ecf9015d57505cd7203f8fe07a5ea07b1ec03fd7607a9eb0413131313131313131313131313131313131313141313131313131313131313131313131313131313131313131313131313151313131315151413131313131313131313131313161510401205d9770254710340e04 (by decide +kernel))
def w492 : PLift (Win 492) := .up (small_win (by decide) 0x5eb07a9ec07b1ea07ac01000c0209c01c070803c0d0a02409005815006c1907a173005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8c8a8a8a8a8d8a8a8a8a820481082589608a82f4bd08b795e603ecfb0314131313131313131313131313131313131313131513131313131313131313161313131313121084011c87201311745d013131411244903fcfe0a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b83e8f805cd7203f4fd0799e707a5e903f974079de80413131313131313131313131313131313131315131313131313131313131313131313131313131313131313131313131313151313151514131313131313131313131313131317141510300e05d17502120641a020380f04 (by decide +kernel))
def w491 : PLift (Win 491) := .up (small_win (by decide) 0x5ea07a5eb07ade907a801000c0208a01c07004410005814079d7100481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a8c8a8a8a8a8d8a8a8a8a820c83082549508a82e4b908b791e503e8fa03141313131313131313131313131313131313131313151313131313131313131613131313121886011d074013117c5f013131411144503f8fd0a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b93e4f7015c97205c16f03f0fc0795e607a1e803f5730799e704131313131313131313131313131313131313131513131313131313131313131313131313131313131313131313131313151313131315151413131313131313131313131313161510401205cd740254710340e04 (by decide +kernel))
def w489 : PLift (Win 489) := .up (small_win (by decide) 0x5e8079de907a5e707a001000c0208a01c07080380c0a0240900581507957000681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8d8a8a8a8a8a8200800826098082ecbb08a8a8350d408b789e303e8fa0314131313131313131313131314131313131313141313131313131313131316131313131313120c83011b86e013117c5f0131311304c03f8fd0a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8c8a8a8a8a8a8a8a8a8a8a8b93e4f7015c57105bd6e03f0fc078de40799e603f5720791e5041313131313131313131315151313131313141313131313131313131313131313131313131313131313131313131313151313131515131313131313131313131313131317131410441305c97302102008010340f006c1c010300d04 (by decide +kernel))
def w488 : PLift (Win 488) := .up (small_win (by decide) 0x5e70799e807a1e6079c01000c0209c01c070803c0d0a02409005815006c19079170005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8d8a8a8a8200800824892082ecbb08b785e203e4f90314131313131313131313131313131313131313141313131313131313131313131613131313120c83011d07401311705c0131311304c03f4fc0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b83e0f605c16f03ecfb0789e30795e503f171078de40413131313131313131313131313131313131314131313131313131313131313131313131313131313131313131313131313151313151513131313131313131313131313131317141510300e05c57202120641a020380f04 (by decide +kernel))
def w485 : PLift (Win 485) := .up (small_win (by decide) 0x5e4078de50795e3079001000c0208a01c07080380c0a0240900581507856d00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8c8a8a8a8d8a8a8a8a8a8a821084082589608a82e8ba08b779df03e0f8031413131313131313131313131313131313131313151313131313131313131613131313121c87011bc6f01311745d013131411184603f0fb0a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b93dcf5015b96e05b16b03e8fa077de00789e203ed6f0781e1041313131313131313131313131313131313131513131313131313131313131313131313131313131313131313131313131513131315151413131313131313131313131317131410441305bd7002102008010340f006c1c010300d04 (by decide +kernel))
def w484 : PLift (Win 484) := .up (small_win (by decide) 0x5e30789e40791e2078c01000c0209c01c070803c0d0a02409005815006c1907816d005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8d8a8a8a81f47d082489208a82e4b908b775de03dcf70314131313131313131313131313131313131313131513131313131313131313161313131313120080011c47101311705c0131311304c03ecfa0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b83d8f405b56c03e4f90779df0785e103e96e077de004131313131313131313131313131313131313151313131313131313131313131313131313131313131313131313131313151313151513131313131313131313131313131317141510300e05b96f02120641a020380f04 (by decide +kernel))
def w481 : PLift (Win 481) := .up (small_win (by decide) 0x5e0077de10785df078001000c0208a01c07080380c0a0240900581507756a00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8d8a8a8a8a8a8a820c830824892082e0b808b769db03d8f6031413131313131313131313131313131313131314131313131313131313131316131313121886011b86e01311705c0131311244903e8f90a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b93d4f3015ad6b05a56803e0f8076ddc0779de03e56c0771dd041313131313131313131313131313131313131413131313131313131313131313131313131313131313131313131313131513131315151313131313131313131313131317131410441305b16d02102008010340f006c1c010300d04 (by decide +kernel))
def w477 : PLift (Win 477) := .up (small_win (by decide) 0x5dc076ddd0775db077001000c0208a01c07080380c0a0240900581507656700681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8d8a8a8a8a8a820080082489208a82d8b608b759d703d0f4031413131313131313131313131313131313131313151313131313131313131613131313120c83011b86e01311705c0131311244903e0f70a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b93ccf1015a16805996503d8f6075dd80769da03dd690761d90413131313131313131313131313131313131315131313131313131313131313131313131313131313131313131313131513131315151313131313131313131313131317131410441305a56a02102008010340f006c1c010300d04 (by decide +kernel))
def w472 : PLift (Win 472) := .up (small_win (by decide) 0x5d70759d80761d6075c01000c0209c01c070803c0d0a02409005815006c19075164005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8d8a8a81dc770824892082d4b508a8a8320c808b745d203c4f1031413131313131313131313131314131313131413131313131313131313161313131313131311e87a011b86e01311705c0131311304c03d4f40a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8c8c8a8a8a8a8a8a8a8a8a8a8a8b83c0ee05916303ccf30749d30755d503d165074dd404131313131313131313131315151313131413131313131313131313131313131313131313131313131313131313151313151513131313131313131313131313131317141510300e05956602120641a020380f04 (by decide +kernel))
def w471 : PLift (Win 471) := .up (small_win (by decide) 0x5d60755d7075dd5075801000c0208a01c07004410005814074d6200481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a8c8a8a8a8d8a8a8a8a8a8200800823c8f082c8b208b741d103c0f00314131313131313131313131313131313131313141313131313131313131316131313120c83011b86e01311705c013131411084203d0f30a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b93bced0158d6305856003c8f20745d20751d403cd640749d30413131313131313131313131313131313131314131313131313131313131313131313131313131313131313131313151313131315151413131313131313131313131316151040120591650254710340e04 (by decide +kernel))
def w468 : PLift (Win 468) := .up (small_win (by decide) 0x5d30749d40751d2074c01000c0209c01c070803c0d0a02409005815006c19074161005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8c8a8a8a8d8a8a8a8a81ec7b082409008a82d0b408b735ce03bcef03141313131313131313131313131313131313131513131313131313131316131313131311f87e011b06c01311685a013131411184603ccf20a8a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b83b8ec05856003c4f10739cf0745d103c962073dd004131313131313131313131313131313131315131313131313131313131313131313131313131313131313131313131513131515141313131313131313131313131317141510300e05896302120641a020380f04 (by decide +kernel))
def w467 : PLift (Win 467) := .up (small_win (by decide) 0x5d20745d3074dd1074801000c0208a01c07004410005814073d5f00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8a8a8a8d8a8a8a81e479082449108a82c8b20832ccb08b731cd03b8ee03141313131313131313131413131313131313131513131313131313131613131313131311f07c011b46d011705c013131411084203c8f10a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8b93b4eb015816005795d03c0f00735ce0741d003c5610739cf04131313131313131313141313131313131315131313131313131313131313131313131313131313131313131313141313131315151413131313131313131313131316151040120585620254710340e04 (by decide +kernel))
def w465 : PLift (Win 465) := .up (small_win (by decide) 0x5d0073dd10745cf074001000c0208a01c07080380c0a0240900581507355e00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8d8a8a8a8a8a81e87a0824892082c8b208a8a832ccb08b729cb03b8ee03141313131313131313131314131313131313141313131313131313131613131313131311f47d011a06801311705c0131311244903c8f10a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8c8a8a8a8a8a8a8a8a8a8b93b4eb0157d5f05755c03c0f0072dcc0739ce03c5600731cd0413131313131313131315151313131313141313131313131313131313131313131313131313131313131313131513131315151313131313131313131313131317131410441305816102102008010340f006c1c010300d04 (by decide +kernel))
def w464 : PLift (Win 464) := .up (small_win (by decide) 0x5cf0739d00741ce073c01000c0209c01c070803c0d0a02409005815006c1907315e005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8d8a8a8a81e87a082308c082c8b208b725ca03b4ed03141313131313131313131313131313131313141313131313131313131313161313131311f47d011b86e0131164590131311244903c4f00a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b83b0ea05795d03bcef0729cb0735cd03c15f072dcc04131313131313131313131313131313131314131313131313131313131313131313131313131313131313131313131513131515131313131313131313131313131317141510300e057d6002120641a020380f04 (by decide +kernel))
def w461 : PLift (Win 461) := .up (small_win (by decide) 0x5cc072dcd0735cb073001000c0208a01c07080380c0a0240900581507255b00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8c8a8a8d8a8a8a8a8a8a81f87e082409008a82c4b108b719c703b0ec03141313131313131313131313131313131313131513131313131313131613131313120481011a46901311685a0131314110c4303c0ef0a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b93ace9015715c05695903b8ee071dc80729ca03bd5d0721c90413131313131313131313131313131313131513131313131313131313131313131313131313131313131313131315131313151514131313131313131313131317131410441305755e02102008010340f006c1c010300d04 (by decide +kernel))
def w460 : PLift (Win 460) := .up (small_win (by decide) 0x5cb0729cc0731ca072c01000c0209c01c070803c0d0a02409005815006c1907215b005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8d8a8a8a81dc77082308c08a82c0b008b715c603aceb03141313131313131313131313131313131313131513131313131313131316131313131311e87a011ac6b0131164590131311244903bcee0a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b83a8e8056d5a03b4ed0719c70725c903b95c071dc8041313131313131313131313131313131313151313131313131313131313131313131313131313131313131313131513131515131313131313131313131313131317141510300e05715d02120641a020380f04 (by decide +kernel))
def w457 : PLift (Win 457) := .up (small_win (by decide) 0x5c8071dc90725c7072001000c0208a01c07080380c0a0240900581507155800681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8d8a8a8a8a8a8a81f47d082308c082bcaf08b709c303a8ea03141313131313131313131313131313131313141313131313131313131316131313120080011a0680131164590131311184603b8ed0a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b93a4e70156559055d5603b0ec070dc40719c603b55a0711c50413131313131313131313131313131313131413131313131313131313131313131313131313131313131313131315131313151513131313131313131313131317131410441305695b02102008010340f006c1c010300d04 (by decide +kernel))
def w453 : PLift (Win 453) := .up (small_win (by decide) 0x5c4070dc50715c3071001000c0208a01c07080380c0a0240900581507055500681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8d8a8a8a8a8a81e87a082308c08a82b4ad08b6f9bf03a0e80314131313131313131313131313131313131313151313131313131313161313131311f47d011a0680131164590131311184603b0eb0a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b939ce5015595605515303a8ea06fdc00709c203ad570701c1041313131313131313131313131313131313151313131313131313131313131313131313131313131313131313151313131515131313131313131313131313171314104413055d5802102008010340f006c1c010300d04 (by decide +kernel))
def w451 : PLift (Win 451) := .up (small_win (by decide) 0x5c20705c3070dc1070801000c0208a01c0700441000581406fd5300481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8a8a8a8d8a8a8a8a81e4790822c8b082acab08b6f1bd0398e60314131313131313131313131313131313131314131313131313131313161313131311f07c011a86a0116459013131410fc3f03a8e90a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9394e3015515405495103a0e806f5be0701c003a55506f9bf0413131313131313131313131313131313131413131313131313131313131313131313131313131313131313131413131313151514131313131313131313131316151040120555560254710340e04 (by decide +kernel))
def w448 : PLift (Win 448) := .up (small_win (by decide) 0x5bf06f9c00701be06fc01000c0209c01c070803c0d0a02409005815006c1906f152005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8d8a8a81c471082308c082b0ac08a8a82fcbf08b6e5ba0394e503141313131313131313131313141313131314131313131313131313161313131313131311d074011a0680131164590131311244903a4e80a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8c8c8a8a8a8a8a8a8a8a8a8a8b8390e2054951039ce706e9bb06f5bd03a15306edbc041313131313131313131315151313131413131313131313131313131313131313131313131313131313131513131515131313131313131313131313131317141510300e054d5402120641a020380f04 (by decide +kernel))
def w447 : PLift (Win 447) := .up (small_win (by decide) 0x5be06f5bf06fdbd06f801000c0208a01c0700441000581406ed5000481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8a8a8a8d8a8a8a81d8760822c8b08a82a4a908b6e1b90390e40314131313131313131313131313131313131313151313131313131316131313131311e479011a86a0116459013131410fc3f03a0e70a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b938ce10154551053d4e0398e606e5ba06f1bc039d5206e9bb04131313131313131313131313131313131315131313131313131313131313131313131313131313131313131413131313151514131313131313131313131316151040120549530254710340e04 (by decide +kernel))
def w445 : PLift (Win 445) := .up (small_win (by decide) 0x5bc06edbd06f5bb06f001000c0208a01c07080380c0a0240900581506e54f00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8d8a8a8a8a81d074082308c08a82a8aa08a8304c108b6d9b70390e40314131313131313131313131513131313131315131313131313131613131313131311dc7701194650131164590131311184603a0e70a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b938ce1015415005394d0398e606ddb806e9ba039d5106e1b90413131313131313131315131313131313151313131313131313131313131313131313131313131313131315131313151513131313131313131313131317131410441305455202102008010340f006c1c010300d04 (by decide +kernel))
def w444 : PLift (Win 444) := .up (small_win (by decide) 0x5bb06e9bc06f1ba06ec01000c0209c01c070803c0d0a02409005815006c1906e14f005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8c8a8a8d8a8a8a8a81d475082288a08a82acab08b6d5b6038ce30314131313131313131313131313131313131315131313131313131316131313131311e0780119866013115c570131314110c43039ce60a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8388e0053d4e0394e506d9b706e5b903995006ddb8041313131313131313131313131313131315131313131313131313131313131313131313131313131313131315131315151413131313131313131313131317141510300e05415102120641a020380f04 (by decide +kernel))
def w443 : PLift (Win 443) := .up (small_win (by decide) 0x5ba06e5bb06edb906e801000c0208a01c0700441000581406dd4d00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a8c8a8a8d8a8a8a8a81dc77082248908a829ca708b6d1b50388e203141313131313131313131313131313131313131513131313131313161313131311e87a011a068013116459013131410fc3f0398e50a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9384df015394e05314b0390e406d5b606e1b803954f06d9b704131313131313131313131313131313131315131313131313131313131313131313131313131313131313151313131315151413131313131313131313131615104012053d500254710340e04 (by decide +kernel))
def w441 : PLift (Win 441) := .up (small_win (by decide) 0x5b806ddb906e5b706e001000c0208a01c07080380c0a0240900581506d54c00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8d8a8a8a8a8a81d074082308c082a4a908a8a82fcbf08b6c9b30388e20314131313131313131313131413131313131413131313131313131613131313131311dc7701613116459013131118460398e50a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8c8a8a8a8a8a8a8a8a8a8b9384df015354d052d4a0390e406cdb406d9b603954e06d1b504131313131313131313151513131313141313131313131313131313131313131313131313131313131315131313151513131313131313131313131317131410441305394f02102008010340f006c1c010300d04 (by decide +kernel))
def w440 : PLift (Win 440) := .up (small_win (by decide) 0x5b706d9b806e1b606dc01000c0209c01c070803c0d0a02409005815006c1906d14c005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8d8a8a8a81d0740821886082a4a908b6c5b20384e10314131313131313131313131313131313131413131313131313131313161313131311dc77011a068013115856013131118460394e40a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8380de05314b038ce306c9b306d5b503914d06cdb4041313131313131313131313131313131314131313131313131313131313131313131313131313131313131315131315151313131313131313131313131317141510300e05354e02120641a020380f04 (by decide +kernel))
def w437 : PLift (Win 437) := .up (small_win (by decide) 0x5b406cdb506d5b306d001000c0208a01c07080380c0a0240900581506c54900681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8c8a8d8a8a8a8a8a8a81e078082288a08a82a0a808b6b9af0380e0031413131313131313131313131313131313131513131313131313161313131311ec7b0118c63013115c5701313141100400390e30a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b937cdd015294a0521470388e206bdb006c9b2038d4b06c1b1041313131313131313131313131313131315131313131313131313131313131313131313131313131313131513131315151413131313131313131313171314104413052d4c02102008010340f006c1c010300d04 (by decide +kernel))
def w436 : PLift (Win 436) := .up (small_win (by decide) 0x5b306c9b406d1b206cc01000c0209c01c070803c0d0a02409005815006c1906c149005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8d8a8a8a81c471082188608a829ca708b6b5ae037cdf0314131313131313131313131313131313131315131313131313131316131313131311d074011946501311585601313111846038ce20a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8378dc0525480384e106b9af06c5b103894a06bdb00413131313131313131313131313131313151313131313131313131313131313131313131313131313131315131315151313131313131313131313131317141510300e05294b02120641a020380f04 (by decide +kernel))
def w433 : PLift (Win 433) := .up (small_win (by decide) 0x5b006bdb106c5af06c001000c0208a01c07080380c0a0240900581506b54600681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8d8a8a8a8a8a8a81dc77082188608298a608b6a9ab0378de031413131313131313131313131313131313141313131313131313131613131311e87a011886201311585601313110c430388e10a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9374db0151d470515440380e006adac06b9ae03854806b1ad04131313131313131313131313131313131413131313131313131313131313131313131313131313131313151313131515131313131313131313131317131410441305214902102008010340f006c1c010300d04 (by decide +kernel))
def w429 : PLift (Win 429) := .up (small_win (by decide) 0x5ac06adad06b5ab06b001000c0208a01c07080380c0a0240900581506a54300681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8d8a8a8a8a8a81d074082188608a8290a408b699a70370dc031413131313131313131313131313131313131513131313131313161313131311dc77011886201311585601313110c430380df0a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b936cd901511440509410378de069da806a9aa037d4506a1a9041313131313131313131313131313131315131313131313131313131313131313131313131313131313151313131515131313131313131313131317131410441305154602102008010340f006c1c010300d04 (by decide +kernel))
def w428 : PLift (Win 428) := .up (small_win (by decide) 0x5ab06a9ac06b1aa06ac01000c0209c01c070803c0d0a02409005815006c1906a143005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8d8a8a81ac6b082188608a8290a408a82e0b808b695a6036cdb0314131313131313131313131513131313131513131313131313161313131313131311b86e011886201311585601313111846037cde0a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b8368d8050d420374dd0699a706a5a9037944069da8041313131313131313131513131313131513131313131313131313131313131313131313131313131315131315151313131313131313131313131317141510300e05114502120641a020380f04 (by decide +kernel))
def w427 : PLift (Win 427) := .up (small_win (by decide) 0x5aa06a5ab06ada906a801000c0208a01c07004410005814069d4100481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8a8a8d8a8a8a8a81cc73082148508288a208b691a50368da031413131313131313131313131313131313141313131313131313161313131311d87601190640115856013131410f03c0378dd0a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9364d7015094205013f0370dc0695a606a1a80375430699a70413131313131313131313131313131313141313131313131313131313131313131313131313131313131413131313151514131313131313131313131615104012050d440254710340e04 (by decide +kernel))
def w424 : PLift (Win 424) := .up (small_win (by decide) 0x5a70699a806a1a6069c01000c0209c01c070803c0d0a02409005815006c19069140005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8d8a8a81ac6b08218860828ca308a8a82d8b608b685a20364d90314131313131313131313131413131313141313131313131313161313131313131311b86e0118862013115856013131118460374dc0a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8c8c8a8a8a8a8a8a8a8a8a8b8360d605013f036cdb0689a30695a5037141068da40413131313131313131315151313131413131313131313131313131313131313131313131313131315131315151313131313131313131313131317141510300e05054202120641a020380f04 (by decide +kernel))
def w423 : PLift (Win 423) := .up (small_win (by decide) 0x5a60695a7069da5069801000c0208a01c07004410005814068d3e00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a8c8a8d8a8a8a8a8a81d0740820c8308280a008b681a10360d80314131313131313131313131313131313131413131313131313131613131311dc770118862013115856013131410f03c0370db0a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b935cd5014fd3f04f53c0368da0685a20691a4036d400689a3041313131313131313131313131313131314131313131313131313131313131313131313131313131315131313131515141313131313131313131316151040120501410254710340e04 (by decide +kernel))
def w422 : PLift (Win 422) := .up (small_win (by decide) 0x5a50691a60699a4069401000c02001c0700340c06893c090400f0a8b8d8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8c8a8a8a8a8a8a8d8a8a8a8a8a8a8d81f07c08a82689a08b67da00354d5031413131313131313131313131313131313131315131313131313131611e47901184610131413131410e0380364d80a8a8a8a8a8a8a8a8a8a8a8a8b8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9350d2014f53d04ed3a035cd70681a1068da303613e0685a204131313131313131313131313131313131315131313131313131313131313131313131313131313131313131315151514131313131313131313131610441304f93f021251310300d04 (by decide +kernel))
def w421 : PLift (Win 421) := .up (small_win (by decide) 0x5a4068da50695a3069001000c0208a01c07080380c0a0240900581506853d00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8d8a8a8a8a81b86e082188608a8284a108a82e0b808b6799f0360d8031413131313131313131315131313131313151313131313131613131313131311c4710161311585601313110c430370db0a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8b935cd5014f93e04f13b0368da067da00689a2036d3f0681a104131313131313131315131313131313151313131313131313131313131313131313131313131313151313131515131313131313131313131317131410441304fd4002102008010340f006c1c010300d04 (by decide +kernel))
def w420 : PLift (Win 420) := .up (small_win (by decide) 0x5a30689a40691a2068c01000c0209c01c070803c0d0a02409005815006c1906813d005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8c8a8d8a8a8a8a81bc6f082108408a8288a208b6759e035cd7031413131313131313131313131313131313151313131313131316131313131311c87201180600131150540131314110040036cda0a8a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8358d404f53c0364d906799f0685a103693e067da00413131313131313131313131313131315131313131313131313131313131313131313131313131313151313151514131313131313131313131317141510300e04f93f02120641a020380f04 (by decide +kernel))
def w419 : PLift (Win 419) := .up (small_win (by decide) 0x5a20685a3068da1068801000c0208a01c07004410005814067d3b00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a8c8a8d8a8a8a8a81c4710820c8308a82789e08b6719d0358d60314131313131313131313131313131313131315131313131313161313131311d0740118862013115856013131410f03c0368d90a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9354d3014f13c04e9390360d806759e0681a003653d06799f04131313131313131313131313131313131513131313131313131313131313131313131313131313151313131315151413131313131313131313161510401204f53e0254710340e04 (by decide +kernel))
def w417 : PLift (Win 417) := .up (small_win (by decide) 0x5a0067da106859f068001000c0208a01c07080380c0a0240900581506753a00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a815c5708a8a8a8a8a81b86e082188608280a008a8a82d8b608b6699b0358d6031413131313131313131314131313131314131313131313131613131313131311c4710131311585601313110c430368d90a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8c8a8a8a8a8a8a8a8a8b9354d3014ed3b04e5380360d8066d9c06799e03653c06719d041313131313131313151513131313141313131313131313131313131313131313131313131313151313131515131313131313131313131317131410441304f13d02102008010340f006c1c010300d04 (by decide +kernel))
def w416 : PLift (Win 416) := .up (small_win (by decide) 0x59f0679a006819e067c01000c0209c01c070803c0d0a02409005815006c1906713a005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8d8a8a8a81b86e082008008280a008b6659a0354d5031413131313131313131313131313131314131313131313131313161313131311c4710118862013114c5301313110c430364d80a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8350d204e939035cd706699b06759d03613b066d9c0413131313131313131313131313131314131313131313131313131313131313131313131313131313151313151513131313131313131313131317141510300e04ed3c02120641a020380f04 (by decide +kernel))
def w413 : PLift (Win 413) := .up (small_win (by decide) 0x59c066d9d06759b067001000c0208a01c07080380c0a0240900581506653700681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8c8d8a8a8a8a8a8a81c872082108408a827c9f08b659970350d403141313131313131313131313131313131315131313131313161313131311d47501613115054013131410f43d0360d70a8a8a8a8a8a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b934cd1014e13804d9350358d6065d9806699a035d39066199041313131313131313131313131313131513131313131313131313131313131313131313131313131513131315151413131313131313131317131410441304e53a02102008010340f006c1c010300d04 (by decide +kernel))
def w412 : PLift (Win 412) := .up (small_win (by decide) 0x59b06699c06719a066c01000c0209c01c070803c0d0a02409005815006c19066137005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8d8a8a8a81ac6b082008008a82789e08b65596034cd3031413131313131313131313131313131313151313131313131316131313131311b86e0117c5f013114c5301313110c43035cd60a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8348d004dd360354d5065997066599035938065d9804131313131313131313131313131313151313131313131313131313131313131313131313131313151313151513131313131313131313131317141510300e04e13902120641a020380f04 (by decide +kernel))
def w409 : PLift (Win 409) := .up (small_win (by decide) 0x598065d99066597066001000c0208a01c07080380c0a0240900581506553400681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8d8a8a8a8a8a8a81c4710820080082749d08b649930348d203141313131313131313131313131313131413131313131313131613131311d07401613114c53013131100400358d50a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9344cf014d53504cd320350d4064d94065996035536065195041313131313131313131313131313131413131313131313131313131313131313131313131313131513131315151313131313131313131317131410441304d93702102008010340f006c1c010300d04 (by decide +kernel))
def w407 : PLift (Win 407) := .up (small_win (by decide) 0x596065597065d95065801000c0208a01c07004410005814064d3200481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8b8a8a8d8a81986608204810826c9b08a8b82ccb308b641910340d0031413131313131313141315131313131413131313131313161313131313131311a469011806001154550131310fc3f0350d30a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8b8a8a8a8a8a8a8a8b933ccd014cd3304c5300348d2064592065194034d340649930413131313131313141513131313131413131313131313131313131313131313131313131313141313131315151313131313131313131313161510401204d1350254710340e04 (by decide +kernel))
def w405 : PLift (Win 405) := .up (small_win (by decide) 0x594064d95065593065001000c0208a01c07080380c0a0240900581506453100681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8d8a8a8a8a8a81b86e082008008a826c9b08b6398f0340d003141313131313131313131313131313131315131313131313161313131311c47101613114c53013131100400350d30a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b933ccd014c93204c12f0348d2063d90064992034d330641910413131313131313131313131313131315131313131313131313131313131313131313131313131513131315151313131313131313131317131410441304cd3402102008010340f006c1c010300d04 (by decide +kernel))
def w404 : PLift (Win 404) := .up (small_win (by decide) 0x593064994065192064c01000c0209c01c070803c0d0a02409005815006c19064131005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8d8a8a819465082008008a826c9b08a82b0ac08b6358e033ccf031413131313131313131313151313131315131313131313161313131313131311a06801613114c5301313110c43034cd20a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b8338cc04c5300344d106398f064591034932063d900413131313131313131315131313131513131313131313131313131313131313131313131313151313151513131313131313131313131317141510300e04c93302120641a020380f04 (by decide +kernel))
def w403 : PLift (Win 403) := .up (small_win (by decide) 0x592064593064d91064801000c0208a01c07004410005814063d2f00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8a8d8a8a8a8a81b46d081fc7f082649908b6318d0338ce03141313131313131313131313131313131413131313131313161313131311c070011785e0114c53013131410e4390348d10a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9334cb014c13004b92d0340d006358e06419003453106398f0413131313131313131313131313131314131313131313131313131313131313131313131313131413131313151514131313131313131313161510401204c5320254710340e04 (by decide +kernel))
def w401 : PLift (Win 401) := .up (small_win (by decide) 0x590063d9106458f064001000c0208a01c07080380c0a0240900581506352e00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a81505408a8a8a8a8a81ac6b0820080082689a08a82c4b108b6298b0338ce03141313131313131313151313131313141313131313131316131313131311b86e01313114c53013131100400348d10a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8c8a8a8a8a8a8a8a8b9334cb014bd2f04b52c0340d0062d8c06398e03453006318d04131313131313131513131313131314131313131313131313131313131313131313131313131513131315151313131313131313131317131410441304c13102102008010340f006c1c010300d04 (by decide +kernel))
def w400 : PLift (Win 400) := .up (small_win (by decide) 0x58f06399006418e063c01000c0209c01c070803c0d0a02409005815006c1906312e005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8d8a8a8194650820080082689a08a8a82a8aa08b6258a0334cd031413131313131313131313141313131413131313131313161313131313131311a06801613114c5301313110c430344d00a8a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8c8c8a8a8a8a8a8a8a8a8a8b8330ca04b92d033ccf06298b06358d03412f062d8c04131313131313131313151513131413131313131313131313131313131313131313131313151313151513131313131313131313131317141510300e04bd3002120641a020380f04 (by decide +kernel))
def w399 : PLift (Win 399) := .up (small_win (by decide) 0x58e06358f063d8d063801000c0208a01c07004410005814062d2c00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a8c8d8a8a8a8a8a81b86e081f47d0825c9708b621890330cc031413131313131313131313131313131314131313131313131613131311c47101613114c53013131410e4390340cf0a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b932cc9014b52d04ad2a0338ce06258a06318c033d2e06298b04131313131313131313131313131313141313131313131313131313131313131313131313131513131313151514131313131313131313161510401204b92f0254710340e04 (by decide +kernel))
def w398 : PLift (Win 398) := .up (small_win (by decide) 0x58d06318e06398c063401000c02001c0700340c06292a090400f0a8b8d8a8a8a8a8a8a8a8a8a8b8a8b8a8b8a8a8a8a8a8a8d8a8a8a8a8a81b06c081e078082489208a8298a608b61d880324c90314131313131313131313131513131313141313131313131316131311bc6f011685a01413131410d4350334cc0a8a8a8a8a8a8a8a8a8a8a8b8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b9320c6014ad2b04a528032ccb062189062d8b03312c06258a041313131313131313131513131313131413131313131313131313131313131313131313131313131313141515141313131313131313131610441304b12d021251310300d04 (by decide +kernel))
def w397 : PLift (Win 397) := .up (small_win (by decide) 0x58c062d8d06358b063001000c0208a01c07080380c0a0240900581506252b00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a81505408a8a8a8a81a068082008008a82609808a82bcaf08b619870330cc03141313131313131313151313131313131513131313131613131313131311ac6b01313114c53013131100400340cf0a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8c8a8a8a8a8a8a8a8b932cc9014b12c04a9290338ce061d8806298a033d2d062189041313131313131315131313131313151313131313131313131313131313131313131313131513131315151313131313131313131317131410441304b52e02102008010340f006c1c010300d04 (by decide +kernel))
def w396 : PLift (Win 396) := .up (small_win (by decide) 0x58b06298c06318a062c01000c0209c01c070803c0d0a02409005815006c1906212b005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8c8d8a8a8a8a81a469081f87e08a82649908b61586032ccb03141313131313131313131313131313131513131313131316131313131311b06c01613114451013131410f43d033cce0a8a8a8a8a8a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8328c804ad2a0334cd06198706258903392c061d8804131313131313131313131313131315131313131313131313131313131313131313131313131513131515141313131313131313131317141510300e04b12d02120641a020380f04 (by decide +kernel))
def w395 : PLift (Win 395) := .up (small_win (by decide) 0x58a06258b062d89062801000c0208a01c07004410005814061d2900481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8d8a8a8a819c67081fc7f08a825c97082b4ad08b611850328ca03141313131313131314131313131313131513131313131613131313131311a86a0116c5b0114c53013131410e4390338cd0a8a8a8a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8b8a8a8a8a8a8a8a8b9324c7014a92a04a1270330cc06158606218803352b061987041313131313131314131313131313151313131313131313131313131313131313131313131413131313151514131313131313131313161510401204ad2c0254710340e04 (by decide +kernel))
def w393 : PLift (Win 393) := .up (small_win (by decide) 0x588061d89062587062001000c0208a01c07080380c0a0240900581506152800681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a81946508200800825c9708a8a82b4ad08b609830328ca0314131313131313131314131313131314131313131313161313131313131311a068013114c53013131100400338cd0a8a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8c8a8a8a8a8a8a8a8b9324c7014a529049d260330cc060d8406198603352a0611850413131313131313151513131313141313131313131313131313131313131313131313131513131315151313131313131313131317131410441304a92b02102008010340f006c1c010300d04 (by decide +kernel))
def w392 : PLift (Win 392) := .up (small_win (by decide) 0x587061988062186061c01000c0209c01c070803c0d0a02409005815006c19061128005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8d8a8a8a81a068081e87a0825c9708b605820324c903141313131313131313131313131313141313131313131313161313131311ac6b011705c013114050013131100400334cc0a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8320c604a127032ccb060983061585033129060d8404131313131313131313131313131314131313131313131313131313131313131313131313131513131515131313131313131313131317141510300e04a52a02120641a020380f04 (by decide +kernel))
def w389 : PLift (Win 389) := .up (small_win (by decide) 0x584060d85061583061001000c0208a01c07080380c0a0240900581506052500681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a81485208a8a8a8a8a8a81b06c081f87e08a82589608b5f97f0320c80314131313131313131313131313131313151313131313161313131311bc6f01313114451013131410e83a0330cb0a8a8a8a8a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b931cc501499260491230328ca05fd80060982032d2706018104131313131313131313131313131315131313131313131313131313131313131313131313151313131515141313131313131313171314104413049d2802102008010340f006c1c010300d04 (by decide +kernel))
def w388 : PLift (Win 388) := .up (small_win (by decide) 0x583060984061182060c01000c0209c01c070803c0d0a02409005815006c19060125005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8d8a8a8a819465081e87a08a82549508b5f57e031cc703141313131313131313131313131313131513131313131316131313131311a0680161311405001313110040032cca0a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8318c40495240324c905f97f06058103292605fd80041313131313131313131313131313151313131313131313131313131313131313131313131513131515131313131313131313131317141510300e04992702120641a020380f04 (by decide +kernel))
def w385 : PLift (Win 385) := .up (small_win (by decide) 0x58005fd8106057f060001000c0208a01c07080380c0a0240900581505f52200681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a81445108a8a8a8a8a8a81ac6b081e87a082509408b5e97b0318c60314131313131313131313131313131314131313131313131613131311b86e013131140500131310f43d0328c90a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9314c30148d230485200320c805ed7c05f97e03252405f17d0413131313131313131313131313131413131313131313131313131313131313131313131315131313151513131313131313131317131410441304912502102008010340f006c1c010300d04 (by decide +kernel))
def w384 : PLift (Win 384) := .up (small_win (by decide) 0x57f05f98006017e05fc01000c0209c01c070803c0d0a02409005815006c1905f122005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8d8a8a818862081e87a082509408a8294a508b5e57a0314c503141313131313131313131513131314131313131313131613131313131311946501613114050013131100400324c80a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8a8a8a8b8310c2048921031cc705e97b05f57d03212305ed7c0413131313131313131513131313141313131313131313131313131313131313131313131513131515131313131313131313131317141510300e048d2402120641a020380f04 (by decide +kernel))
def w383 : PLift (Win 383) := .up (small_win (by decide) 0x57e05f57f05fd7d05f801000c0208a01c0700441000581405ed2000481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a814c5308a8a8a819064081f07c08a8244910829ca708b5e1790310c40314131313131313131413131313131313151313131316131313131313119c67013131148520131310f03c0320c70a8a8a8a8a8a8a8a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8b8a8a8a8a8a8a8a8b930cc10148521047d1e0318c605e57a05f17c031d2205e97b0413131313131313141313131313131513131313131313131313131313131313131313151313131315151313131313131313131316151040120489230254710340e04 (by decide +kernel))
def w381 : PLift (Win 381) := .up (small_win (by decide) 0x57c05ed7d05f57b05f001000c0208a01c07080380c0a0240900581505e51f00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a81445108a8a8a8a8a81a068081e87a08a82489208b5d9770310c40314131313131313131313131313131313151313131313161313131311ac6b013131140500131310f43d0320c70a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b930cc1014812004791d0318c605dd7805e97a031d2105e17904131313131313131313131313131315131313131313131313131313131313131313131315131313151513131313131313131317131410441304852202102008010340f006c1c010300d04 (by decide +kernel))
def w380 : PLift (Win 380) := .up (small_win (by decide) 0x57b05e97c05f17a05ec01000c0209c01c070803c0d0a02409005815006c1905e11f005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a81445108a8a817c5f081e87a08a82489208a828ca308b5d576030cc30314131313131313131313151313131315131313131316131313131313131188620131311405001313110040031cc60a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8c8a8a8a8a8a8a8a8a8b8308c0047d1e0314c505d97705e57903192005dd7804131313131313131315131313131513131313131313131313131313131313131313131513131515131313131313131313131317141510300e04812102120641a020380f04 (by decide +kernel))
def w379 : PLift (Win 379) := .up (small_win (by decide) 0x57a05e57b05ed7905e801000c0208a01c0700441000581405dd1d00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8d8a8a8a8a819c67081e479082409008b5d1750308c20314131313131313131313131313131314131313131313161313131311a86a01160580114050013131410d8360318c50a8a8a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b9304bf014791e04711b0310c405d57605e17803151f05d977041313131313131313131313131313141313131313131313131313131313131313131313141313131315151413131313131313131615104012047d200254710340e04 (by decide +kernel))
def w378 : PLift (Win 378) := .up (small_win (by decide) 0x57905e17a05e97805e401000c02001c0700340c05d91b090400f0a8b8d8a8a8a8a8a8a8a8a8b8a8b8a8b8a8a8a8a8a8a8d8a8a8a8a8a81a469081c87208a82288a08b5cd7402fcbf031413131313131313131313131313131313151313131313161311b06c0115c5701413131410c832030cc20a8a8a8a8a8a8a8a8a8a8b8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b92f8bc014711c0469190304c105d17505dd7703091d05d576041313131313131313131313131313131513131313131313131313131313131313131313131313131415151413131313131313131610441304751e021251310300d04 (by decide +kernel))
def w377 : PLift (Win 377) := .up (small_win (by decide) 0x57805dd7905e57705e001000c0208a01c07080380c0a0240900581505d51c00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a818862081e87a082449108a8294a508b5c9730308c203141313131313131313151313131314131313131313161313131313131194650131140500131310f43d0318c50a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8a8a8b9304bf014751d046d1a0310c405cd7405d97603151e05d175041313131313131315131313131314131313131313131313131313131313131313131315131313151513131313131313131317131410441304791f02102008010340f006c1c010300d04 (by decide +kernel))
def w376 : PLift (Win 376) := .up (small_win (by decide) 0x57705d97805e17605dc01000c0209c01c070803c0d0a02409005815006c1905d11c005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a81445108a8a817c5f081e87a082449108a8a8284a108b5c5720304c103141313131313131313131413131314131313131313161313131313131311886201313114050013131100400314c40a8a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8c8c8a8a8a8a8a8a8a8a8b8300be04711b030cc305c97305d57503111d05cd74041313131313131313151513131413131313131313131313131313131313131313131513131515131313131313131313131317141510300e04751e02120641a020380f04 (by decide +kernel))
def w375 : PLift (Win 375) := .up (small_win (by decide) 0x57605d57705dd7505d801000c0208a01c0700441000581405cd1a00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8d8a8a8a819064081e47908a82388e08b5c1710300c003141313131313131313131313131313131513131313161313131313119c6701160580114050013131410d8360310c30a8a8a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b92fcbd0146d1b0465180308c205c57205d174030d1c05c973041313131313131313131313131313151313131313131313131313131313131313131314131313131515141313131313131313161510401204711d0254710340e04 (by decide +kernel))
def w374 : PLift (Win 374) := .up (small_win (by decide) 0x57505d17605d97405d401000c02001c0700340c05c918090400f0a8b8d8a8a8a8a8a8a8a8a8b8a8b8a8a8c8a8a8a8a8d8a8a8a8a8a8a8d81c07008a82208808b5bd7002f4bd0314131313131313131313131313131313131513131313131611b46d01154550131413131410c8320304c00a8a8a8a8a8a8a8a8a8a8b8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b92f0ba0146519045d1602fcbf05c17105cd7303011a05c5720413131313131313131313131313131315131313131313131313131313131313131313131313131515151413131313131313131610441304691b021251310300d04 (by decide +kernel))
def w373 : PLift (Win 373) := .up (small_win (by decide) 0x57405cd7505d57305d001000c0208a01c07080380c0a0240900581505c51900681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a817c5f081e87a08a823c8f08a828ca308b5b96f0300c003141313131313131313151313131313151313131316131313131313131188620131140500131310f43d0310c30a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8c8a8a8a8a8a8a8a8b92fcbd014691a0461170308c205bd7005c972030d1b05c17104131313131313131513131313131513131313131313131313131313131313131313151313131515131313131313131313171314104413046d1c02102008010340f006c1c010300d04 (by decide +kernel))
def w372 : PLift (Win 372) := .up (small_win (by decide) 0x57305c97405d17205cc01000c0209c01c070803c0d0a02409005815006c1905c119005c160c8b8b8c8a8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a813c4f08a8a8a8a818c63081e07808a82409008b5b56e02fcbf031413131313131313131313131313131513131313131613131313131198660131311384e013131410e83a030cc20a8a8a8a8a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b82f8bc0465180304c105b96f05c57103091a05bd70041313131313131313131313131315131313131313131313131313131313131313131315131315151413131313131313131317141510300e04691b02120641a020380f04 (by decide +kernel))
def w371 : PLift (Win 371) := .up (small_win (by decide) 0x57205c57305cd7105c801000c0208a01c0700441000581405bd1700481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a81445108a8a8a8a819465081dc7708a82308c08b5b16d02f8be03141313131313131313131313131313131513131313161313131311a06801313114050013131410d8360308c10a8a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b92f4bb01461180459150300c005b56e05c17003051905b96f0413131313131313131313131313131513131313131313131313131313131313131315131313131515141313131313131313161510401204651a0254710340e04 (by decide +kernel))
def w369 : PLift (Win 369) := .up (small_win (by decide) 0x57005bd7105c56f05c001000c0208a01c07080380c0a0240900581505b51600681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8a8b8a81144508a8a8a8a8a8a8a819465081e87a082388e08a8a8284a108b5a96b02f8be03141313131313131313141313131314131313131316131313131311a068013131315131310f43d0308c10a8a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8c8c8a8a8a8a8a8a8a8b92f4bb0145d170455140300c005ad6c05b96e03051805b16d04131313131313131515131313141313131313131313131313131313131313131315131313151513131313131313131317131410441304611902102008010340f006c1c010300d04 (by decide +kernel))
def w368 : PLift (Win 368) := .up (small_win (by decide) 0x56f05b97005c16e05bc01000c0209c01c070803c0d0a02409005815006c1905b116005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8d8a8a8a818862081d074082388e08b5a56a02f4bd031413131313131313131313131313141313131313131316131313131194650161311344d0131310f43d0304c00a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8b82f0ba04591502fcbf05a96b05b56d03011705ad6c041313131313131313131313131314131313131313131313131313131313131313131315131315151313131313131313131317141510300e045d1802120641a020380f04 (by decide +kernel))
def w365 : PLift (Win 365) := .up (small_win (by decide) 0x56c05ad6d05b56b05b001000c0208a01c07080380c0a0240900581505a51300681800781b005c160c8b8c8e8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8c8a8a8a8a8a818c63081e07808a82348d08b5996702f0bc03141313131313131313131313131313151313131316131313131311986601311384e013131410dc370300bf0a8a8a8a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b92ecb9014511404491102f8be059d6805a96a02fd1505a16904131313131313131313131313131513131313131313131313131313131313131313151313131515141313131313131317131410441304551602102008010340f006c1c010300d04 (by decide +kernel))
def w364 : PLift (Win 364) := .up (small_win (by decide) 0x56b05a96c05b16a05ac01000c0209c01c070803c0d0a02409005815006c1905a113005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a81384e08a8a8a817c5f081d07408a82308c08b5956602ecbb031413131313131313131313131313131513131313131613131313131188620131311344d0131310f43d02fcbe0a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b82e8b8044d1202f4bd05996705a56902f914059d680413131313131313131313131313151313131313131313131313131313131313131315131315151313131313131313131317141510300e04511502120641a020380f04 (by decide +kernel))
def w363 : PLift (Win 363) := .up (small_win (by decide) 0x56a05a56b05ad6905a801000c0208a01c07004410005814059d1100481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a81405008a8a8a818461081d87608a822c8b08b5916502e8ba03141313131313131313131313131313151313131316131313131311906401313113c4f0131310e43902f8bd0a8a8a8a8a8a8a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b92e4b7014491204410f02f0bc05956605a16802f513059967041313131313131313131313131315131313131313131313131313131313131313151313131315151313131313131313131615104012044d140254710340e04 (by decide +kernel))
def w361 : PLift (Win 361) := .up (small_win (by decide) 0x568059d6905a56705a001000c0208a01c07080380c0a0240900581505951000681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a818862081d0740822c8b08b5896302e8ba03141313131313131313131313131314131313131313161313131311946501311344d0131310e83a02f8bd0a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8b92e4b70144511043d0e02f0bc058d6405996602f51205916504131313131313131313131313131413131313131313131313131313131313131313151313131515131313131313131317131410441304491302102008010340f006c1c010300d04 (by decide +kernel))
def w360 : PLift (Win 360) := .up (small_win (by decide) 0x56705996805a166059c01000c0209c01c070803c0d0a02409005815006c19059110005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a81384e08a8a81705c081d0740822c8b08a82709c08b5856202e4b903141313131313131313151313131413131313131316131313131313117c5f0131311344d0131310f43d02f4bc0a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8a8a8b82e0b604410f02ecbb05896305956502f111058d6404131313131313131513131313141313131313131313131313131313131313131315131315151313131313131313131317141510300e04451202120641a020380f04 (by decide +kernel))
def w359 : PLift (Win 359) := .up (small_win (by decide) 0x566059567059d65059801000c0208a01c07004410005814058d0e00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8c8a8a816c5b081d87608a822088082789e08b5816102e0b80314131313131313141313131313131315131313161313131313131311785e013113c4f0131310e43902f0bb0a8a8a8a8a8a8a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8b8a8a8a8a8a8a8b92dcb50143d0f04350c02e8ba05856205916402ed1005896304131313131313141313131313131513131313131313131313131313131313131513131313151513131313131313131316151040120441110254710340e04 (by decide +kernel))
def w357 : PLift (Win 357) := .up (small_win (by decide) 0x564058d65059563059001000c0208a01c07080380c0a0240900581505850d00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a817c5f081d07408a82248908b5795f02e0b803141313131313131313131313131313151313131316131313131311886201311344d0131310e83a02f0bb0a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b92dcb5014390e04310b02e8ba057d6005896202ed0f0581610413131313131313131313131313151313131313131313131313131313131313131513131315151313131313131313171314104413043d1002102008010340f006c1c010300d04 (by decide +kernel))
def w356 : PLift (Win 356) := .up (small_win (by decide) 0x563058964059162058c01000c0209c01c070803c0d0a02409005815006c1905810d005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a815856081d07408a82248908a82689a08b5755e02dcb7031413131313131313131513131313151313131316131313131313131311645901311344d0131310f43d02ecba0a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8c8a8a8a8a8a8a8a8b82d8b404350c02e4b905795f05856102e90e057d60041313131313131315131313131513131313131313131313131313131313131315131315151313131313131313131317141510300e04390f02120641a020380f04 (by decide +kernel))
def w355 : PLift (Win 355) := .up (small_win (by decide) 0x562058563058d61058801000c0208a01c07004410005814057d0b00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8d8a8a8a8a818461081cc730821c8708b5715d02d8b6031413131313131313131313131313141313131313161313131311906401511344d013131410cc3302e8b90a8a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8b92d4b3014310c04290902e0b805755e05816002e50d05795f041313131313131313131313131314131313131313131313131313131313131313141313131315151413131313131313161510401204350e0254710340e04 (by decide +kernel))
def w354 : PLift (Win 354) := .up (small_win (by decide) 0x561058162058960058401000c02001c0700340c057909090400f0a8b8d8a8a8a8a8a8a8a8b8a8b8a8a8c8a8a8a8d8a8a8a8a8a8a8a8a81a86a082048108b56d5c02ccb3031413131313131313131313131313131413131313131311b46d0113c4f0131413131410bc2f02dcb60a8a8a8a8a8a8a8a8a8b8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b92c8b0014290a04210702d4b505715d057d5f02d90b05755e04131313131313131313131313131314131313131313131313131313131313131313131313151515141313131313131316104413042d0c021251310300d04 (by decide +kernel))
def w353 : PLift (Win 353) := .up (small_win (by decide) 0x560057d6105855f058001000c0208a01c07080380c0a0240900581505750a00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8b8a81084208a8a8a8a8a8a8a818862081d074082208808a82709c08b5695b02d8b603141313131313131315131313131413131313131613131313119465013131315131310e83a02e8b90a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8a8b92d4b30142d0b04250802e0b8056d5c05795e02e50c05715d0413131313131315131313131314131313131313131313131313131313131313151313131515131313131313131317131410441304310d02102008010340f006c1c010300d04 (by decide +kernel))
def w352 : PLift (Win 352) := .up (small_win (by decide) 0x55f05796005815e057c01000c0209c01c070803c0d0a02409005815006c1905710a005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a815856081d074082208808a8a82609808b5655a02d4b5031413131313131313131413131314131313131316131313131313131311645901311344d0131310f43d02e4b80a8a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8c8c8a8a8a8a8a8a8a8b82d0b204290902dcb705695b05755d02e10b056d5c0413131313131313151513131413131313131313131313131313131313131315131315151313131313131313131317141510300e042d0c02120641a020380f04 (by decide +kernel))
def w351 : PLift (Win 351) := .up (small_win (by decide) 0x55e05755f057d5d057801000c0208a01c07004410005814056d0800481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a8c8a8a8a8a817c5f081c471082148508b5615902d0b4031413131313131313131313131313141313131313161313131311886201311344d013131410cc3302e0b70a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8b92ccb10142509041d0602d8b605655a05715c02dd0a05695b0413131313131313131313131313141313131313131313131313131313131313151313131315151413131313131313161510401204290b0254710340e04 (by decide +kernel))
def w350 : PLift (Win 350) := .up (small_win (by decide) 0x55d05715e05795c057401000c02001c0700340c056906090400f0a8b8d8a8a8a8a8a8a8a8b8a8b8a8a8c8a8a8a8d8a8a8a8a8a8a8d81a86a08a81fc7f08b55d5802c4b10314131313131313131313131313131313151313131316119c670113c4f0131413131410bc2f02d4b40a8a8a8a8a8a8a8a8a8b8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b92c0ae0141d0704150402ccb3056159056d5b02d10805655a041313131313131313131313131313151313131313131313131313131313131313131313151515141313131313131316104413042109021251310300d04 (by decide +kernel))
def w349 : PLift (Win 349) := .up (small_win (by decide) 0x55c056d5d05755b057001000c0208a01c07080380c0a0240900581505650700681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8b8a8a81144508a8a8a8a8a81705c081d07408a82188608a82689a08b5595702d0b40314131313131313131513131313131513131316131313131313117c5f013131120480131310e83a02e0b70a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8c8a8a8a8a8a8a8b92ccb1014210804190502d8b6055d5805695a02dd0905615904131313131313151313131313151313131313131313131313131313131313151313131515131313131313131317131410441304250a02102008010340f006c1c010300d04 (by decide +kernel))
def w348 : PLift (Win 348) := .up (small_win (by decide) 0x55b05695c05715a056c01000c0209c01c070803c0d0a02409005815006c19056107005c160c8b8b8c8a8a8a8a8a8a8a8a8b8a8b8a8a8a8a8c8a8a8a81685a081c87208a821c8708b5555602ccb303141313131313131313131313131315131313131613131313131311745d013112c4b013131410dc3702dcb60a8a8a8a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8b82c8b0041d0602d4b505595705655902d908055d580413131313131313131313131315131313131313131313131313131313131313151313151514131313131313131317141510300e04210902120641a020380f04 (by decide +kernel))
def w347 : PLift (Win 347) := .up (small_win (by decide) 0x55a05655b056d59056801000c0208a01c07004410005814055d0500481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8b8a8b8a8a8a8a8a8a8c8a8a8a81705c081c47108a820c8308b5515502c8b20314131313131313131313131313131315131313161313131313117c5f01311344d013131410cc3302d8b50a8a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b92c4af014190604110302d0b405555605615802d507055957041313131313131313131313131315131313131313131313131313131313131513131313151514131313131313131615104012041d080254710340e04 (by decide +kernel))
def w345 : PLift (Win 345) := .up (small_win (by decide) 0x558055d59056557056001000c0208a01c07080380c0a0240900581505550400681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8a8b8a8a8a8c8a8a8a8a816459081d074082148508a8a82609808b5495302c8b203141313131313131314131313131413131313161313131313131311705c013112c4b0131310e83a02d8b50a8a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8c8c8a8a8a8a8a8a8b92c4af0141505040d0202d0b4054d5405595602d506055155041313131313131515131313141313131313131313131313131313131313151313131515131313131313131317131410441304190702102008010340f006c1c010300d04 (by decide +kernel))
def w344 : PLift (Win 344) := .up (small_win (by decide) 0x557055958056156055c01000c0209c01c070803c0d0a02409005815006c19055104005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a812c4b08a8a8a81705c081b86e082148508b5455202c4b10314131313131313131313131313141313131313131613131313117c5f0131311284a0131310e83a02d4b40a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8b82c0ae04110302ccb305495305555502d105054d540413131313131313131313131314131313131313131313131313131313131313151313151513131313131313131317141510300e04150602120641a020380f04 (by decide +kernel))
def w341 : PLift (Win 341) := .up (small_win (by decide) 0x554054d55055553055001000c0208a01c07080380c0a0240900581505450100681800781b005c160c8b8c8e8a8a8a8a8a8a8b8a8b8a8a810c4308a8a8a8a8a8a8a818060081c87208a82108408b5394f02c0b0031413131313131313131313131313151313131613131313118c6301313111846013131410d03402d0b30a8a8a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8b92bcad01409020400ff02c8b2053d5005495202cd030541510413131313131313131313131315131313131313131313131313131313131315131313151514131313131313171314104413040d0402102008010340f006c1c010300d04 (by decide +kernel))
def w340 : PLift (Win 340) := .up (small_win (by decide) 0x553054954055152054c01000c0209c01c070803c0d0a02409005815006c19054101005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a815856081b86e08a820c8308b5354e02bcaf03141313131313131313131313131315131313131613131313131311645901311284a0131310e83a02ccb20a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8b82b8ac04050002c4b105394f05455102c902053d5004131313131313131313131313151313131313131313131313131313131313151313151513131313131313131317141510300e04090302120641a020380f04 (by decide +kernel))
def w339 : PLift (Win 339) := .up (small_win (by decide) 0x552054553054d51054801000c0208a01c07004410005814053cff00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8c8a8a816058081c07008a82088208b5314d02b8ae0314131313131313131313131313131513131316131313131313116c5b01311304c0131310d83602c8b10a8a8a8a8a8a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8b92b4ab014010003f8fd02c0b005354e05415002c50105394f04131313131313131313131313151313131313131313131313131313131315131313131515131313131313131316151040120405020254710340e04 (by decide +kernel))
def w337 : PLift (Win 337) := .up (small_win (by decide) 0x550053d5105454f054001000c0208a01c07080380c0a024090058150534fe00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8b8a80fc3f08a8a8a8a8a8a8a8a818862081b86e082088208b5294b02b8ae0314131313131313131313131313141313131313161313119465013131315131310dc3702c8b10a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8b92b4ab013fcff03f4fc02c0b0052d4c05394e02c50005314d041313131313131313131313131413131313131313131313131313131313131513131315151313131313131317131410441304010102102008010340f006c1c010300d04 (by decide +kernel))
def w336 : PLift (Win 336) := .up (small_win (by decide) 0x54f05395005414e053c01000c0209c01c070803c0d0a02409005815006c190530fe005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a814c53081b86e082088208a82409008b5254a02b4ad03141313131313131313151313141313131313161313131313131311585601311284a0131310e83a02c4b00a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8c8a8a8a8a8a8a8a8b82b0aa03f8fd02bcaf05294b05354d02c0ff052d4c041313131313131315131313141313131313131313131313131313131313151313151513131313131313131317141510300e03fd0002120641a020380f04 (by decide +kernel))
def w335 : PLift (Win 335) := .up (small_win (by decide) 0x54e05354f053d4d053801000c0208a01c07004410005814052cfc00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8a8b8a8a8a8d8b8a8a815054081bc6f082008008b8a82549508b5214902b0ac0314131313131313141513131314131313131613131313131313115c57015111c470131310d83602c0af0a8a8a8a8a8a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8b8c8a8a8a8a8a8b92aca9013f4fd03ecfa02b8ae05254a05314c02bcfe05294b0413131313131514131313131413131313131313131313131313131313141313131315151313131313131313161510401203f8ff0254710340e04 (by decide +kernel))
def w334 : PLift (Win 334) := .up (small_win (by decide) 0x54d05314e05394c053401000c02001c0700340c0528fa090400f0a8b8d8a8a8a8a8a8a8b8a8b8a8b8a8a8a8a8d8a8a8a8a8a8a8d819866081e87a08b51d4802a4a903141313131313131313131313131314131313131316118c630112c4b01413131410b02c02b4ac0a8a8a8a8a8a8a8a8b8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8b92a0a6013ecfb03e4f802acab052149052d4b02b0fc05254a0413131313131313131313131313141313131313131313131313131313131313131313141515141313131313131610441303f0fd021251310300d04 (by decide +kernel))
def w333 : PLift (Win 333) := .up (small_win (by decide) 0x54c052d4d05354b053001000c0208a01c07080380c0a024090058150524fb00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8b8a8a81084208a8a8a8a8a8a81705c081b86e08a82008008b5194702b0ac031413131313131313131313131313151313131613131313117c5f013131114450131310dc3702c0af0a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8b92aca9013f0fc03e8f902b8ae051d4805294a02bcfd0521490413131313131313131313131315131313131313131313131313131313131513131315151313131313131317131410441303f4fe02102008010340f006c1c010300d04 (by decide +kernel))
def w332 : PLift (Win 332) := .up (small_win (by decide) 0x54b05294c05314a052c01000c0209c01c070803c0d0a02409005815006c190520fb005c160c8b8b8c8a8a8a8a8a8a8a8a8c8a8a81004008a8a8a8a815856081b86e08a82008008a82388e08b5154602acab03141313131313131313151313131513131316131313131313116459013131313141310e03802bcae0a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8c8a8a8a8a8a8a8a8b82a8a803ecfa02b4ad05194705254902b8fc051d480413131313131313151313131513131313131313131313131313131313151313151513131313131313131317141510300e03f0fd02120641a020380f04 (by decide +kernel))
def w331 : PLift (Win 331) := .up (small_win (by decide) 0x54a05254b052d49052801000c0208a01c07004410005814051cf900481100741b09a9068190a8b8c8b8a8a8a8a8a8a8b8a8b8a8a8a8a8c8c8a8a8a8a816c5b081b46d081f87e08b5114502a8aa03141313131313131313131313131413131313161313131311785e014112048013131410c03002b8ad0a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8b92a4a7013e8fa03e0f702b0ac05154605214802b4fb0519470413131313131313131313131314131313131313131313131313131313131413131313151514131313131313161510401203ecfc0254710340e04 (by decide +kernel))
def w330 : PLift (Win 330) := .up (small_win (by decide) 0x54905214a052948052401000c02001c0700340c0518f7090400f0a8b8d8a8a8a8a8a8a8b8a8b8a8a8c8a8a8d8a8a8a8a8a8a8a8a819064081e07808b50d44029ca7031413131313131313131313131313141313131313119c6701124490131413131410b02c02acaa0a8a8a8a8a8a8a8a8b8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8b9298a4013e0f803d8f502a4a9051145051d4702a8f905154604131313131313131313131313131413131313131313131313131313131313131313151515141313131313131610441303e4fa021251310300d04 (by decide +kernel))
def w329 : PLift (Win 329) := .up (small_win (by decide) 0x548051d49052547052001000c0208a01c07080380c0a024090058150514f800681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8b8a8a8a8c8a8a8a8a815856081b86e081fc7f08a824c9308b5094302a8aa031413131313131315131313131413131313161313131313131164590131120480131310dc3702b8ad0a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8c8a8a8a8a8a8b92a4a7013e4f903dcf602b0ac050d4405194602b4fa05114504131313131315131313131314131313131313131313131313131313131513131315151313131313131317131410441303e8fb02102008010340f006c1c010300d04 (by decide +kernel))
def w328 : PLift (Win 328) := .up (small_win (by decide) 0x547051948052146051c01000c0209c01c070803c0d0a02409005815006c190510f8005c160c8b8b8c8a8a8a8a8a8a8a8a8a8a8b8a81084208a8a8a814c53081b86e08e8a8a82308c08b5054202a4a903141313131313131313141313141313131316131313131313131158560131315131310e83a02b4ac0a8a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8c8c8a8a8a8a8a8a8a8b82a0a603e0f702acab05094305154502b0f9050d4404131313131313131515131413131313131313131313131313131313151313151513131313131313131317141510300e03e4fa02120641a020380f04 (by decide +kernel))
def w327 : PLift (Win 327) := .up (small_win (by decide) 0x546051547051d45051801000c0208a01c07004410005814050cf600481100741b09a9068190a8b8c8b8a8a8a8a8a8a8b8a8b8a8a80fc3f08a8a8a8a8a8a8a817c5f081ac6b081f07c08b5014102a0a8031413131313131313131313131314131313131613131188620131313110842013131410c03002b0ab0a8a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8b929ca5013dcf703d4f402a8aa05054205114402acf805094304131313131313131313131313141313131313131313131313131313131513131313151514131313131313161510401203e0f90254710340e04 (by decide +kernel))
def w326 : PLift (Win 326) := .up (small_win (by decide) 0x545051146051944051401000c02001c0700340c0508f4090400f0a8b8d8a8a8a8a8a8a8b8a8b8a8b8a8a8a8d8a8a8a8a8a81685a0819866081dc7708a82208808b4fd400294a50314131313131313131315131313141313131316131311745d011204801413131410b02c02a4a80a8a8a8a8a8a8a8a8b8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8a8a8b9290a2013d4f503ccf2029ca7050141050d4302a0f6050542041313131313131315131313131413131313131313131313131313131313131313141515141313131313131610441303d8f7021251310300d04 (by decide +kernel))
def w325 : PLift (Win 325) := .up (small_win (by decide) 0x544050d45051543051001000c0208a01c07080380c0a024090058150504f500681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8b8a8a8a8c8a8a8a814c53081b86e08a81f47d08a82449108b4f93f02a0a8031413131313131315131313131315131316131313131313131158560131120480131310dc3702b0ab0a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8c8a8a8a8a8a8b929ca5013d8f603d0f302a8aa04fd4005094202acf7050141041313131313151313131313151313131313131313131313131313131513131315151313131313131317131410441303dcf802102008010340f006c1c010300d04 (by decide +kernel))
def w324 : PLift (Win 324) := .up (small_win (by decide) 0x543050944051142050c01000c0209c01c070803c0d0a02409005815006c190500f5005c160c8b8b8c8a8a8a8a8a8a8c8b8a8a80f83e08a8a8a8a8a8a81685a081b06c08a81f87e08b4f53e029ca7031413131313131313131313131315131313161313131311745d01313131314131410c83202acaa0a8a8a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b8298a403d4f402a4a904f93f05054102a8f604fd4004131313131313131313131315131313131313131313131313131313131513131515141313131313131317141510300e03d8f702120641a020380f04 (by decide +kernel))
def w323 : PLift (Win 323) := .up (small_win (by decide) 0x542050543050d41050801000c0208a01c0700441000581404fcf300481100741b09a9068190a8b8c8b8a8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8a814852081b46d08a81f07c0823c8f08b4f13d0298a603141313131313141313131313131513131613131313131313115455011284a013131410c03002a8a90a8a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8b8a8a8a8a8a8b9294a3013d0f403c8f102a0a804f53e05014002a4f504f93f041313131313141313131313151313131313131313131313131313131413131313151514131313131313161510401203d4f60254710340e04 (by decide +kernel))
def w321 : PLift (Win 321) := .up (small_win (by decide) 0x54004fd4105053f050001000c0208a01c07080380c0a0240900581504f4f200681800781b005c160c8b8c8e8a8a8a8a8a8a8a8a8b8a8a8d8a8c8a8a815856081b86e081f07c08a8a823c8f08b4e93b0298a6031413131313131314131313131413131316131313131313116459013151114450131310dc3702a8a90a8a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8c8c8a8a8a8a8a8b9294a3013ccf303c4f002a0a804ed3c04f93e02a4f404f13d0413131313131515131313141313131313131313131313131313131513131315151313131313131317131410441303d0f502102008010340f006c1c010300d04 (by decide +kernel))
def w320 : PLift (Win 320) := .up (small_win (by decide) 0x53f04f94005013e04fc01000c0209c01c070803c0d0a02409005815006c1904f0f2005c160c8b8b8c8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a814c53081a068081f07c08b4e53a0294a503141313131313131313131313141313131313161313131313115856013111c470131310dc3702a4a80a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8b8290a203c8f1029ca704e93b04f53d02a0f304ed3c04131313131313131313131314131313131313131313131313131313131513131515131313131313131317141510300e03ccf402120641a020380f04 (by decide +kernel))
def w319 : PLift (Win 319) := .up (small_win (by decide) 0x53e04f53f04fd3d04f801000c0208a01c0700441000581404ecf000481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8b8a8a8a8d8b8a8a8a815054081a469081e87a082348d08b4e1390290a4031413131313131413131313131413131313161313131313115c570151110440131310cc3302a0a70a8a8a8a8a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8b8a8a8a8a8a8b928ca1013c4f103bcee0298a604e53a04f13c029cf204e93b041313131313141313131313141313131313131313131313131313131413131313151513131313131313161510401203c8f30254710340e04 (by decide +kernel))
def w317 : PLift (Win 317) := .up (small_win (by decide) 0x53c04ed3d04f53b04f001000c0208a01c07080380c0a0240900581504e4ef00681800781b005c160c8b8c8e8a8a8a8a8a8b8a8b8a8a8a8c8a8a8a8a8a815c57081b06c08a81ec7b08b4d9370290a4031413131313131313131313131315131316131313131311685a013111846013131410c43102a0a70a8a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b928ca1013c0f003b8ed0298a604dd3804e93a029cf104e1390413131313131313131313131513131313131313131313131313131315131313151514131313131317131410441303c4f202102008010340f006c1c010300d04 (by decide +kernel))
def w316 : PLift (Win 316) := .up (small_win (by decide) 0x53b04e93c04f13a04ec01000c0209c01c070803c0d0a02409005815006c1904e0ef005c160c8b8b8c8a8a8a8a8a8a8a8c8a8a80f43d08a8a8a8a8a815856081a06808a81e87a08b4d536028ca30314131313131313131313131313151313131613131313116459013131313141310d435029ca60a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b8288a003bcee0294a504d93704e5390298f004dd38041313131313131313131313151313131313131313131313131313131513131515131313131313131317141510300e03c0f102120641a020380f04 (by decide +kernel))
def w315 : PLift (Win 315) := .up (small_win (by decide) 0x53a04e53b04ed3904e801000c0208a01c0700441000581404dced00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8b8a8a8a8a8a8b8a81384e081a46908a81e0780822c8b08b4d1350288a20314131313131314131313131313151313161313131313131311445101124490131310cc330298a50a8a8a8a8a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8b8a8a8a8a8a8b92849f013b8ee03b0eb0290a404d53604e1380294ef04d9370413131313131413131313131513131313131313131313131313131413131313151513131313131313161510401203bcf00254710340e04 (by decide +kernel))
def w313 : PLift (Win 313) := .up (small_win (by decide) 0x53804dd3904e53704e001000c0208a01c07080380c0a0240900581504d4ec00681800781b005c160c8b8c8e8a8a8a8a8a8a8a8b8a8a8a8c8a8a8a8a8a815856081a068081e47908b4c9330288a203141313131313131313131313141313131316131313131164590131114450131310d0340298a50a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8b92849f013b4ed03acea0290a404cd3404d9360294ee04d1350413131313131313131313131413131313131313131313131313131315131313151513131313131317131410441303b8ef02102008010340f006c1c010300d04 (by decide +kernel))
def w312 : PLift (Win 312) := .up (small_win (by decide) 0x53704d93804e13604dc01000c0209c01c070803c0d0a02409005815006c1904d0ec005c160c8b8b8c8a8a8a8a8a8a8a8a8a8b8a80fc3f08a8a8a814050081a068081e47908a821c8708b4c5320284a1031413131313131313151313141313131316131313131313114c530131315131310dc370294a40a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8c8a8a8a8a8a8a8b82809e03b0eb028ca304c93304d5350290ed04cd340413131313131315131313141313131313131313131313131313131513131515131313131313131317141510300e03b4ee02120641a020380f04 (by decide +kernel))
def w311 : PLift (Win 311) := .up (small_win (by decide) 0x53604d53704dd3504d801000c0208a01c0700441000581404ccea00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a813c4f081a86a08a81d876082248908b4c1310280a0031413131313131413131313131315131613131313131313114852013111c470131310cc330290a30a8a8a8a8a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8b8a8a8a8a8a8b927c9d013aceb03a4e80288a204c53204d134028cec04c93304131313131314131313131315131313131313131313131313131513131313151513131313131313161510401203b0ed0254710340e04 (by decide +kernel))
def w310 : PLift (Win 310) := .up (small_win (by decide) 0x53504d13604d93404d401000c02001c0700340c04c8e8090400f0a8b8d8a8a8a8a8a8b8a8b8a8b8a8a8a8d8a8a8a8a8a8a8d818060081c47108b4bd3002749d031413131313131313131313131314131313131611745d011144501413131410a4290284a00a8a8a8a8a8a8a8b8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8b92709a013a4e9039ce6027c9f04c13104cd330280ea04c53204131313131313131313131313141313131313131313131313131313131313131415151413131313131610441303a8eb021251310300d04 (by decide +kernel))
def w309 : PLift (Win 309) := .up (small_win (by decide) 0x53404cd3504d53304d001000c0208a01c07080380c0a0240900581504c4e900681800781b005c160c8b8c8e8a8a8a8a8a8a8a8b8a8a8a8c8a8a8a8a814c53081a06808a81dc7708b4b92f0280a003141313131313131313131313131513131613131313131158560131114450131310d0340290a30a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b927c9d013a8ea03a0e70288a204bd3004c932028ceb04c13104131313131313131313131315131313131313131313131313131315131313151513131313131317131410441303acec02102008010340f006c1c010300d04 (by decide +kernel))
def w308 : PLift (Win 308) := .up (small_win (by decide) 0x53304c93404d13204cc01000c0209c01c070803c0d0a02409005815006c1904c0e9005c160c8b8b8c8a8a8a8a8a8a8a8a8a8b8a8a8c8a81284a081a06808a81dc7708a82148508b4b52e027c9f0314131313131313131513131315131316131313131313131315131114450131310dc37028ca20a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8c8a8a8a8a8a8a8b82789c03a4e80284a104b92f04c5310288ea04bd3004131313131313151313131513131313131313131313131313131513131515131313131313131317141510300e03a8eb02120641a020380f04 (by decide +kernel))
def w307 : PLift (Win 307) := .up (small_win (by decide) 0x53204c53304cd3104c801000c0208a01c0700441000581404bce700481100741b09a9068190a8b8c8b8a8a8a8a8a8b8a8b8a8a8a8a8a8b8a8a8a8148520819c67081d47508b4b12d02789e03141313131313131313131313141313131613131313131154550111c47013131410b42d0288a10a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8b92749b013a0e80398e50280a004b52e04c1300284e904b92f04131313131313131313131314131313131313131313131313131314131313131515141313131313161510401203a4ea0254710340e04 (by decide +kernel))
def w306 : PLift (Win 306) := .up (small_win (by decide) 0x53104c13204c93004c401000c02001c0700340c04b8e5090400f0a8b8d8a8a8a8a8a8b8a8b8a8b8a8a8a8d8a8a8a8a8a815c57081806008a81bc6f08b4ad2c026c9b031413131313131313131313131313151313161311685a011144501413131410a429027c9e0a8a8a8a8a8a8a8b8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8b92689801398e60390e302749d04b12d04bd2f0278e704b52e0413131313131313131313131315131313131313131313131313131313131314151514131313131316104413039ce8021251310300d04 (by decide +kernel))
def w305 : PLift (Win 305) := .up (small_win (by decide) 0x53004bd3104c52f04c001000c0208a01c07080380c0a0240900581504b4e600681800781b005c160c8b8c8e8a8a8a8a8a8a8a8b8a8a8d8a8c8a8a814c53081a068081d87608a821c8708b4a92b02789e03141313131313131513131314131313161313131313115856013151108420131310d0340288a10a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8a8b92749b0139ce70394e40280a004ad2c04b92e0284e804b12d041313131313151313131314131313131313131313131313131315131313151513131313131317131410441303a0e902102008010340f006c1c010300d04 (by decide +kernel))
def w304 : PLift (Win 304) := .up (small_win (by decide) 0x52f04b93004c12e04bc01000c0209c01c070803c0d0a02409005815006c1904b0e6005c160c8b8b8c8a8a8a8a8a8a8a8a8a8b8a8a8c8a81284a081a06808e8a8a820c8308b4a52a02749d0314131313131313131413131413131316131313131313131315131114450131310dc370284a00a8a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8c8c8a8a8a8a8a8a8b82709a0398e5027c9f04a92b04b52d0280e704ad2c041313131313131515131413131313131313131313131313131513131515131313131313131317141510300e039ce802120641a020380f04 (by decide +kernel))
def w303 : PLift (Win 303) := .up (small_win (by decide) 0x52e04b52f04bd2d04b801000c0208a01c0700441000581404ace400481100741b09a9068190a8b8c8b8a8a8a8a8a8b8a8b8a8a8a8a8c8c8a8a8148520819c6708a81cc7308b4a12902709c03141313131313131313131313131513161313131313115455014111445013131410b42d02809f0a8a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b926c9901394e5038ce202789e04a52a04b12c027ce604a92b04131313131313131313131315131313131313131313131313131413131313151514131313131316151040120398e70254710340e04 (by decide +kernel))
def w302 : PLift (Win 302) := .up (small_win (by decide) 0x52d04b12e04b92c04b401000c02001c0700340c04a8e2090400f0a8b8d8a8a8a8a8a8b8a8b8a8a8c8a8d8a8a8a8a8a8a8d81785e08a81b46d08b49d2802649903141313131313131313131313131315131316116c5b0110c430131413131410a42902749c0a8a8a8a8a8a8a8b8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8b9260960138ce30384e0026c9b04a12904ad2b0270e404a52a041313131313131313131313131513131313131313131313131313131313151515141313131313161044130390e5021251310300d04 (by decide +kernel))
def w301 : PLift (Win 301) := .up (small_win (by decide) 0x52c04ad2d04b52b04b001000c0208a01c07080380c0a0240900581504a4e300681800781b005c160c8b8c8e8a8a8a8a8a8a8a8b8a8a8d8a8c8a814050081a06808a81d07408a82148508b4992702709c03141313131313131513131313151316131313131313114c53013151108420131310d03402809f0a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8c8a8a8a8a8a8b926c9901390e40388e102789e049d2804a92a027ce504a129041313131313151313131315131313131313131313131313131513131315151313131313131713141044130394e602102008010340f006c1c010300d04 (by decide +kernel))
def w300 : PLift (Win 300) := .up (small_win (by decide) 0x52b04a92c04b12a04ac01000c0209c01c070803c0d0a02409005815006c1904a0e3005c160c8b8b8c8a8a8a8a8a8a8b8a8b8a8a8c8a8a8a81384e081986608a81d47508b49526026c9b0314131313131313131313131315131316131313131313114451013110c43013131410c431027c9e0a8a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8b826898038ce202749d04992704a5290278e4049d28041313131313131313131315131313131313131313131313131315131315151413131313131317141510300e0390e502120641a020380f04 (by decide +kernel))
def w299 : PLift (Win 299) := .up (small_win (by decide) 0x52a04a52b04ad2904a801000c0208a01c07004410005814049ce100481100741b09a9068190a8b8c8b8a8a8a8a8a8b8a8b8a8a8a8a8c8a8a8a814050081946508a81c47108b4912502689a03141313131313131313131313131513161313131313114c53013111445013131410b42d02789d0a8a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b92649701388e20380df02709c04952604a1280274e304992704131313131313131313131315131313131313131313131313151313131315151413131313131615104012038ce40254710340e04 (by decide +kernel))
def w297 : PLift (Win 297) := .up (small_win (by decide) 0x528049d2904a52704a001000c0208a01c07080380c0a024090058150494e000681800781b005c160c8b8c8e8a8a8a8a8a8a8a8b8a8d8a8a8c8a814050081a068081cc7308a8a820c8308b4892302689a03141313131313131413131314131316131313131313114c53013111c47015131310d03402789d0a8a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8c8c8a8a8a8a8a8b92649701384e1037cde02709c048d240499260274e20491250413131313131515131314131313131313131313131313131513131315151313131313131713141044130388e302102008010340f006c1c010300d04 (by decide +kernel))
def w296 : PLift (Win 296) := .up (small_win (by decide) 0x52704992804a126049c01000c0209c01c070803c0d0a02409005815006c190490e0005c160c8b8b8c8a8a8a8a8a8a8a8a8b8a80f03c08a8a8a8a8140500818862081cc7308b4852202649903141313131313131313131314131313131613131313114c530131315131310d03402749c0a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8b8260960380df026c9b0489230495250270e1048d24041313131313131313131314131313131313131313131313131315131315151313131313131317141510300e0384e202120641a020380f04 (by decide +kernel))
def w295 : PLift (Win 295) := .up (small_win (by decide) 0x526049527049d25049801000c0208a01c07004410005814048cde00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8b8a8a8a8a8c8c8a81384e0818c63081c471082108408b48121026098031413131313141313131313141313131613131313131144510141110440131310c03002709b0a8a8a8a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8b8a8a8a8a8b925c950137cdf0374dc02689a048522049124026ce0048923041313131314131313131314131313131313131313131313131413131313151513131313131316151040120380e10254710340e04 (by decide +kernel))
def w293 : PLift (Win 293) := .up (small_win (by decide) 0x524048d25049523049001000c0208a01c07080380c0a024090058150484dd00681800781b005c160c8b8c8e8a8a8a8a8b8a8b8a8a8d8a8c8a8a8a815054081986608a81c87208b4791f0260980314131313131313131313131315131613131313115c5701315110040013131410b82e02709b0a8a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8b925c9501378de0370db02689a047d20048922026cdf048121041313131313131313131315131313131313131313131313131513131315151413131313171314104413037ce002102008010340f006c1c010300d04 (by decide +kernel))
def w292 : PLift (Win 292) := .up (small_win (by decide) 0x523048924049122048c01000c0209c01c070803c0d0a02409005815006c190480dd005c160c8b8b8c8a8a8a8a8a8a8a8a8b8a8a8c8a8a81284a081886208a81c47108b4751e025c97031413131313131313131313131513131613131313131311344d0131108420131310d034026c9a0a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8b8258940374dc02649904791f0485210268de047d200413131313131313131313151313131313131313131313131315131315151313131313131317141510300e0378df02120641a020380f04 (by decide +kernel))
def w291 : PLift (Win 291) := .up (small_win (by decide) 0x522048523048d21048801000c0208a01c07004410005814047cdb00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a81304c081906408a81c07008b4711d02589603141313131313131313131313151316131313131313113c4f0131110440131310c0300268990a8a8a8a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8b92549301370dc0368d902609804751e0481200264dd04791f0413131313131313131313151313131313131313131313131513131313151513131313131316151040120374de0254710340e04 (by decide +kernel))
def w290 : PLift (Win 290) := .up (small_win (by decide) 0x521048122048920048401000c02001c0700340c0478d9090400f0a8b8d8a8a8a8a8a8a8a8b8a8a8c8d8a8a8a8a8a814451081745d08a81a469081e47908b46d1c024c93031413131313131314131313131315131613131150540161314131310b02c025c960a8a8a8a8a8a8a8a8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8b8a8a8a8a8a8a8b92489001368da0360d702549504711d047d1f0258db04751e0413131313131314131313131513131313131313131313131313131315151513131313131316104413036cdc021251310300d04 (by decide +kernel))
def w289 : PLift (Win 289) := .up (small_win (by decide) 0x520047d2104851f048001000c0208a01c07080380c0a024090058150474da00681800781b005c160c8b8c8e8a8a8a8a8a8a8b8a8a8d8a8c8a8a8a814c530818862081c07008b4691b02589603141313131313131313131314131313161313131158560131510fc3f0131310c4310268990a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8b9254930136cdb0364d8026098046d1c04791e0264dc04711d0413131313131313131313141313131313131313131313131315131313151513131313131713141044130370dd02102008010340f006c1c010300d04 (by decide +kernel))
def w288 : PLift (Win 288) := .up (small_win (by decide) 0x51f04792004811e047c01000c0209c01c070803c0d0a02409005815006c190470da005c160c8b8b8c8a8a8a8a8a8a8a8a8b8a8a8c8a811c470818862081c07008a81f87e08b4651a025495031413131313131315131314131313161313131313131315131108420131310d0340264980a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8c8a8a8a8a8a8b8250920368d9025c9704691b04751d0260db046d1c04131313131315131313141313131313131313131313131315131315151313131313131317141510300e036cdc02120641a020380f04 (by decide +kernel))
def w287 : PLift (Win 287) := .up (small_win (by decide) 0x51e04751f047d1d047801000c0208a01c07004410005814046cd800481100741b09a9068190a8b8c8b8a8a8a8a8a8a8a8b8a8a8a8d8a8c81304c08d8a81b46d082008008b461190250940314131313131413131313131315161313131313131613151104410131310c0300260970a8a8a8a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8b8a8a8a8a8b924c9101364d9035cd602589604651a04711c025cda04691b04131313131413131313131513131313131313131313131513131313151513131313131316151040120368db0254710340e04 (by decide +kernel))
def w286 : PLift (Win 286) := .up (small_win (by decide) 0x51d04711e04791c047401000c02001c0700340c0468d6090400f0a8b8d8a8a8a8c8b8a8a8b8c8a8d8a8a8a8a8a8a8a8a81685a081a06808b45d18024491031413131313131313131313131413131311745d010fc3f014131413141090240254940a8a8a8a8a8a8b8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8b92408e0135cd70354d4024c93046119046d1b0250d804651a04131313131313131313131314131313131313131313131313131313131415151413131313161044130360d9021251310300d04 (by decide +kernel))
def w285 : PLift (Win 285) := .up (small_win (by decide) 0x51c046d1d04751b047001000c0208a01c07080380c0a024090058150464d700681800781b005c160c8b8c8e8a8a8a8a8a8a8b8a8a8d8a8c8a8a814050081886208a81b86e08b459170250940314131313131313131313131315131613131313114c530131510fc3f0131310c4310260970a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8b924c9101360d80358d5025896045d1804691a025cd904611904131313131313131313131513131313131313131313131315131313151513131313131713141044130364da02102008010340f006c1c010300d04 (by decide +kernel))
def w284 : PLift (Win 284) := .up (small_win (by decide) 0x51b04691c04711a046c01000c0209c01c070803c0d0a02409005815006c190460d7005c160c8b8b8c8a8a8a8a8a8a8a8a8b8a8d8a811445081886208a81b86e08a81f07c08b45516024c930314131313131313151313131513161313131313131313131515131310d034025c960a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8c8a8a8a8a8a8b824890035cd60254950459170465190258d8045d18041313131313151313131513131313131313131313131315131315151313131313131317141510300e0360d902120641a020380f04 (by decide +kernel))
def w283 : PLift (Win 283) := .up (small_win (by decide) 0x51a04651b046d19046801000c0208a01c07004410005814045cd500481100741b09a9068190a8b8c8b8a8a8a8a8b8a8b8a8a8a8a8c8c8a8a813c4f0818461081b06c08b451150248920314131313131313131313131413131613131313114852014110842013131410a82a0258950a8a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8b92448f01358d60350d30250940455160461180254d70459170413131313131313131313141313131313131313131313131413131313151514131313131615104012035cd80254710340e04 (by decide +kernel))
def w282 : PLift (Win 282) := .up (small_win (by decide) 0x51904611a046918046401000c02001c0700340c0458d3090400f0a8b8d8a8a8a8c8b8a8a8b8a8a8d8a8a8a8a8a8a8a8a816058081986608b44d14023c8f0314131313131313131313131314131313116c5b010f43d01313141314109024024c920a8a8a8a8a8a8b8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8b92388c01350d40348d1024491045115045d170248d5045516041313131313131313131313141313131313131313131313131313131515151413131313161044130354d6021251310300d04 (by decide +kernel))
def w281 : PLift (Win 281) := .up (small_win (by decide) 0x518045d19046517046001000c0208a01c07080380c0a024090058150454d400681800781b005c160c8b8c8e8a8a8a8a8a8a8b8a8d8a8a8c8a81344d0818862081b46d08a81f87e08b449130248920314131313131315131313141313161313131313114050013111044015131310c4310258950a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8a8b92448f01354d5034cd2025094044d140459160254d6045115041313131315131313131413131313131313131313131315131313151513131313131713141044130358d702102008010340f006c1c010300d04 (by decide +kernel))
def w280 : PLift (Win 280) := .up (small_win (by decide) 0x517045918046116045c01000c0209c01c070803c0d0a02409005815006c190450d4005c160c8b8b8c8a8a8a8a8a8a8a8a8b8a8d8a811445081886208e8a8a81e87a08b445120244910314131313131313141313141313161313131313131313131515131310d0340254940a8a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8b8a8c8c8a8a8a8a8a8b82408e0350d3024c930449130455150250d5044d140413131313131515131413131313131313131313131315131315151313131313131317141510300e0354d602120641a020380f04 (by decide +kernel))
def w279 : PLift (Win 279) := .up (small_win (by decide) 0x516045517045d15045801000c0208a01c07004410005814044cd200481100741b09a9068190a8b8c8b8a8a8a8a8b8a8b8a8a8a8d8a8c8a8a8140500817c5f081a86a08b4411102409003141313131313131313131314131316131313114c530131510fc3f013131410a82a0250930a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8b923c8d0134cd30344d0024892044512045114024cd4044913041313131313131313131314131313131313131313131315131313131515141313131316151040120350d50254710340e04 (by decide +kernel))
def w278 : PLift (Win 278) := .up (small_win (by decide) 0x515045116045914045401000c02001c0700340c0448d0090400f0a8b8d8a8a8a8c8b8a8a8b8a8a8d8a8a8a8a8a8a8d81605808a81906408b43d1002348d0314131313131313131313131313151316115455010f43d013131413141090240244900a8a8a8a8a8a8b8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b92308a01344d1033cce023c8f044111044d130240d20445120413131313131313131313131513131313131313131313131313131515151413131313161044130348d3021251310300d04 (by decide +kernel))
def w277 : PLift (Win 277) := .up (small_win (by decide) 0x514044d15045513045001000c0208a01c07080380c0a024090058150444d100681800781b005c160c8b8c8e8a8a8a8a8a8a8b8a8d8a8a8c81284a08d8a81ac6b08a81f07c08b4390f02409003141313131313151313131315161313131313131613111044015131310c4310250930a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8c8a8a8a8a8b923c8d01348d20340cf024892043d10044912024cd3044111041313131315131313131513131313131313131313131513131315151313131313171314104413034cd402102008010340f006c1c010300d04 (by decide +kernel))
def w276 : PLift (Win 276) := .up (small_win (by decide) 0x513044914045112044c01000c0209c01c070803c0d0a02409005815006c190440d1005c160c8b8b8c8a8a8a8a8a8b8a8b8a8d8a8c8a812c4b081806008a81b06c08b4350e023c8f031413131313131313131313151316131313131311384e013151513131410b82e024c920a8a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b82388c0344d002449104390f0445110248d2043d100413131313131313131315131313131313131313131313151313151514131313131317141510300e0348d302120641a020380f04 (by decide +kernel))
def w275 : PLift (Win 275) := .up (small_win (by decide) 0x512044513044d11044801000c0208a01c07004410005814043ccf00481100741b09a9068190a8b8c8b8a8a8a8a8b8a8b8a8a8a8d8a8c8a81344d08d8a81a06808b4310d02388e031413131313131313131313131516131313131140500131510fc3f013131410a82a0248910a8a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8b92348b01340d00338cd02409004350e0441100244d104390f0413131313131313131313151313131313131313131315131313131515141313131316151040120344d20254710340e04 (by decide +kernel))
def w273 : PLift (Win 273) := .up (small_win (by decide) 0x510043d1104450f044001000c0208a01c07080380c0a024090058150434ce00681800781b005c160c8b8c8e8a8a8a8a8c8a8a8c8a8a8a8c81284a0818862081a86a08a8a81e87a08b4290b02388e03141313131313141313131413161313131313131613111044013141310bc2f0248910a8a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b8a8a8c8c8a8a8a8a8b92348b0133ccf0334cc024090042d0c04390e0244d004310d04131313131515131314131313131313131313131315131313151513131313131713141044130340d102102008010340f006c1c010300d04 (by decide +kernel))
def w272 : PLift (Win 272) := .up (small_win (by decide) 0x50f04391004410e043c01000c0209c01c070803c0d0a02409005815006c190430ce005c160c8b8b8c8a8a8a8a8a8a8a8b8a8a8c8a8a811c47081705c081a86a08b4250a02348d03141313131313131313131413131316131313131311284a01310fc3f0131310c4310244900a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8b82308a0338cd023c8f04290b04350d0240cf042d0c0413131313131313131314131313131313131313131313151313151513131313131317141510300e033cd002120641a020380f04 (by decide +kernel))
def w271 : PLift (Win 271) := .up (small_win (by decide) 0x50e04350f043d0d043801000c0208a01c07004410005814042ccc00481100741b09a9068190a8b8c8b8a8a8a8a8a8a8b8a8a8a8d8b8a812048081745d081a068081ec7b08b4210902308c0314131313141313131313141313161313131313112c4b01510f83e0131310b42d02408f0a8a8a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8b8a8a8a8b922c8901334cd032cca02388e04250a04310c023cce04290b0413131314131313131314131313131313131313131314131313131515131313131316151040120338cf0254710340e04 (by decide +kernel))
def w269 : PLift (Win 269) := .up (small_win (by decide) 0x50c042d0d04350b043001000c0208a01c07080380c0a024090058150424cb00681800781b005c160c8b8c8e8a8a8a8b8a8b8a8d8a8a8c8a8a81384e08d8a81a46908b4190702308c03141313131313131313131315161313131311445101311084201513131410ac2b02408f0a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b922c8901330cc0328c902388e041d0804290a023ccd04210904131313131313131313151313131313131313131313151313131515141313131713141044130334ce02102008010340f006c1c010300d04 (by decide +kernel))
def w268 : PLift (Win 268) := .up (small_win (by decide) 0x50b04290c04310a042c01000c0209c01c070803c0d0a02409005815006c190420cb005c160c8b8b8c8a8a8a8a8a8a8a8b8a8d8a8c811c47081705c08a81a06808b41506022c8b031413131313131313131313151316131313131316131515131310c431023c8e0a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b822888032cca02348d0419070425090238cc041d0804131313131313131313151313131313131313131313151313151513131313131317141510300e0330cd02120641a020380f04 (by decide +kernel))
def w267 : PLift (Win 267) := .up (small_win (by decide) 0x50a04250b042d09042801000c0208a01c07004410005814041cc900481100741b09a9068190a8b8c8b8a8a8a8a8a8a8b8a8a8a8d8a8c81244908d8a819c6708b4110502288a0314131313131313131313131516131313131316131510f83e0131310b42d02388d0a8a8a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b92248701328ca0320c702308c0415060421080234cb0419070413131313131313131315131313131313131313131513131313151513131313131615104012032ccc0254710340e04 (by decide +kernel))
def w266 : PLift (Win 266) := .up (small_win (by decide) 0x50904210a042908042401000c02001c0700340c0418c7090400f0a8b8d8a8a8a8a8a8a8b8a8b8a8d8a8a8a811c47081585608a81886208a81c07008b40d04021c8703141313131313131513131315131613131311284a010ec3b014131310a429022c8a0a8a8a8a8a8a8a8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8c8a8a8a8a8a8b92188401320c80318c5022489041105041d070228c9041506041313131313151313131513131313131313131313131313131415151313131313161044130324ca021251310300d04 (by decide +kernel))
def w265 : PLift (Win 265) := .up (small_win (by decide) 0x508041d09042507042001000c0208a01c07080380c0a024090058150414c800681800781b005c160c8b8c8e8a8a8a8a8a8b8a8d8a8a8c8a8a81344d081705c0819c6708b4090302288a031413131313131313131314131316131313114050013110441015131310b82e02388d0a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8b92248701324c9031cc602308c040d040419060234ca04110504131313131313131313141313131313131313131313151313131515131313131713141044130328cb02102008010340f006c1c010300d04 (by decide +kernel))
def w264 : PLift (Win 264) := .up (small_win (by decide) 0x507041908042106041c01000c0209c01c070803c0d0a02409005815006c190410c8005c160c8b8b8c8a8a8a8a8a8a8a8b8a8d8a810842081705c0819c6708a81c87208b40502022489031413131313131315131413131613131313131313131515131310c43102348c0a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8a8b8a8a8c8a8a8a8a8a8b8220860320c7022c8b0409030415050230c9040d04041313131313151313141313131313131313131313151313151513131313131317141510300e0324ca02120641a020380f04 (by decide +kernel))
def w263 : PLift (Win 263) := .up (small_win (by decide) 0x506041507041d05041801000c0208a01c07004410005814040cc600481100741b09a9068190a8b8c8b8a8a8a8a8a8a8b8a8a8d8c810c43081745d081946508a8b81dc7708b401010220880314131313141315131314131613131313131313141610ec3b0131310b42d02308b0a8a8a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8b8a8a8a8c8b8a8a8a8b921c850131cc70314c402288a040502041104022cc8040903041313131415131313141313131313131313131314131313131515131313131316151040120320c90254710340e04 (by decide +kernel))
def w262 : PLift (Win 262) := .up (small_win (by decide) 0x505041106041904041401000c02001c0700340c0408c4090400f0a8b8d8a8a8a8a8a8a8b8a8a80d03408a8a8a8a8120480815c570817c5f08a8b81b86e08b3fd000214850314131313131314131513141316131313112c4b0131314131310a4290224880a8a8a8a8a8a8a8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8c8b8a8a8a8a8a8b92108201314c5030cc2021c87040101040d030220c60405020413131313131415131314131313131313131313131313131515151313131313161044130318c7021251310300d04 (by decide +kernel))
def w261 : PLift (Win 261) := .up (small_win (by decide) 0x504040d05041503041001000c0208a01c07080380c0a024090058150404c500681800781b005c160c8b8c8e8a8a8a8a8a8b8a8d8a8a8c8a81284a08d8a81946508b3f8ff02208803141313131313131313131315161313131311344d013110441015131310b82e02308b0a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b921c8501318c60310c302288a03fd00040902022cc704010104131313131313131313151313131313131313131315131313151513131313171314104413031cc802102008010340f006c1c010300d04 (by decide +kernel))
def w260 : PLift (Win 260) := .up (small_win (by decide) 0x503040904041102040c01000c0209c01c070803c0d0a02409005815006c190400c5005c160c8b8b8c8a8a8a8a8a8c8a8a80dc3708a81084208d8a81946508a81c07008b3f4fe021c87031413131313131315131315161313131313131313151313141310bc2f022c8a0a8a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8c8a8a8c8a8a8a8a8a8b8218840314c402248903f8ff0405010228c603fd000413131313131513131513131313131313131313151313151513131313131317141510300e0318c702120641a020380f04 (by decide +kernel))
def w259 : PLift (Win 259) := .up (small_win (by decide) 0x502040503040d01040801000c0208a01c0700441000581403fcc300481100741b09a9068190a8b8c8b8a8a8c8b8a8a8c8d8a8b8a8a8a81304c0816c5b0818c6308b3f0fd0218860314131313131313131313141316131313113c4f0110441016131413141094250228890a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8b92148301310c40308c102208803f4fe0401000224c503f8ff041313131313131313131413131313131313131313141313131315151413131316151040120314c60254710340e04 (by decide +kernel))
def w258 : PLift (Win 258) := .up (small_win (by decide) 0x501040102040900040401000c02001c0700340c03f8c1090400f0a8b8d8a8a8a8a8a8a8b8a8a8c8a8a8a81084208a8a81745d08b8a81b06c08b3ecfc020c8303141313131313131415131311705c0131313131311144501314131310a429021c860a8a8a8a8a8a8a8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8b8c8a8a8a8a8a8b92088001308c20300bf02148503f0fd03fcff0218c303f4fe0413131313131514131315131313131313131313131313151515131313131316104413030cc4021251310300d04 (by decide +kernel))
def w257 : PLift (Win 257) := .up (small_win (by decide) 0x50003fd010404ff040001000c0208a01c07080380c0a0240900581503f4c200681800781b005c160c8b8c8e8a8a8a8c8a8a8c8a8a8a8c811c47081705c081906408a81d47508b3e8fb0218860314131313131513131314131613131313131613110441013141310b02c0228890a8a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8c8a8a8a8b9214830130cc30304c002208803ecfc03f8fe0224c403f0fd0413131315131313131413131313131313131313151313131515131313131713141044130310c502102008010340f006c1c010300d04 (by decide +kernel))
def w256 : PLift (Win 256) := .up (small_win (by decide) 0x4ff03f9000400fe03fc01000c0209c01c070803c0d0a02409005815006c1903f0c2005c160c8b8b8c8a8a8a8a8a8b8a8a8c8a8a81044108d8a819064081b86e08b3e4fa02148503141313131313141313131516131313131313131311004001314131310ac2b0224880a8a8a8a8c8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8c8a8a8b8a8a8a8a8a8b8210820308c1021c8703e8fb03f4fd0220c303ecfc04131313131314131315131313131313131313131513131515151313131317141510300e030cc402120641a020380f04 (by decide +kernel))
def w255 : PLift (Win 255) := .up (small_win (by decide) 0x4fe03f4ff03fcfd03f801000c0208a01c0700441000581403ecc000481100741b09a9068190a8b8c8b8a8a8c8b8a8a8c8d8a8a8c8a8a81344d0816459081846108b3e0f902108403141313131313131313131413161313114050013110441016131413141094250220870a8a8b8c8c8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8b920c8101304c102fcbe02188603e4fa03f0fc021cc203e8fb0413131313131313131314131313131313131313151313131315151413131316151040120308c30254710340e04 (by decide +kernel))
def w254 : PLift (Win 254) := .up (small_win (by decide) 0x4fd03f0fe03f8fc03f401000c02001c0700340c03e8be090400f0a8b8d8a8a8a8a8c8a8a8b8c8a8a8a81044108a8a8b8a8a8b81a86a08b3dcf8020481031413131313131413141313116c5b01313131313111044014131413109c270214840a8a8a8a8a8a8a8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8c8c8c8b8a8a8a8a8a8b92007e012fcbf02f4bc020c8303e0f903ecfb0210c003e4fa041313131313141515151313131313131313131313131415151313131313161044130300c1021251310300d04 (by decide +kernel))
def w253 : PLift (Win 253) := .up (small_win (by decide) 0x4fc03ecfd03f4fb03f001000c0208a01c07080380c0a0240900581503e4bf00681800781b005c160c8b8c8e8a8a8a8d8a80c83208a8a8b8a8a8b81384e08c81846108a81d47503d8f702108403122a4a802131311e0780131313131416131313141314131310fc3f013131510b02c0220870a8a8a8a8a8c8a8a8a8cac8c8b8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8b920c8101300c002f8bd02188603dcf803e8fa021cc103e0f904131313131313131313141313131313141515151313131513131313131713141044130304c202102008010340f006c1c010300d04 (by decide +kernel))
def w252 : PLift (Win 252) := .up (small_win (by decide) 0x4fb03e8fc03f0fa03ec01000c0209c01c070803c0d0a02409005815006c1903e0bf005c160c8b8b8c8a8a8a8c8b8a8a8c8a8a8c81144508d8a818c6308b3d4f6020c83031413131313131313131315161313131313161310fc3f01314131410a429021c860a8a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8b82088002fcbe02148503d8f703e4f90218c003dcf804131313131313131315131313131313131313131513131515141313131317141510300e0300c102120641a020380f04 (by decide +kernel))
def w251 : PLift (Win 251) := .up (small_win (by decide) 0x4fa03e4fb03ecf903e801000c0208a01c0700441000581403dcbd00481100741b09a9068190a8b8c8b8a8a8c8b8a8a80c43108a8a8b8a81184608a8a818461081c47108b3d0f50208820314131313141313131313118060013131313131124490110441013131413141094250218850a8a8b8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8c8a8a8a8a8b8a8a8a8b92047f012f8be02f0bb02108403d4f603e0f80214bf03d8f7041313131413131313151313131313131313131413131313151514131313161510401202fcc00254710340e04 (by decide +kernel))
def w249 : PLift (Win 249) := .up (small_win (by decide) 0x4f803dcf903e4f703e001000c0208a01c07080380c0a0240900581503d4bc00681800781b005c160c8b8c8e8a8a8a8b8a8b8a8a8d8a810c4308a8b8b8a8a81b86e08b3c8f302088203141313131313141314131513131313131313131510f43d013131410ac2b0218850a8a8a8b8c8c8a8a8a8c8a8a8a8a8a8a8a8a8c8b8c8c8a8a8a8a8b92047f012f4bd02ecba02108403ccf403d8f60214be03d0f504131313131515141513131313131313131513131315151413131317131410441302f8bf02102008010340f006c1c010300d04 (by decide +kernel))
def w248 : PLift (Win 248) := .up (small_win (by decide) 0x4f703d8f803e0f603dc01000c0209c01c070803c0d0a02409005815006c1903d0bc005c160c8b8b8c8a8a8a8a8a8a8b8a8d8a8c8110440815856081846108b3c4f202048103141313131313131313141313161313131316131515131310b82e0214840a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8b82007e02f0bb020c8303c8f303d4f50210bd03ccf404131313131313131314131313131313131313131513131515131313131317141510300e02f4be02120641a020380f04 (by decide +kernel))
def w247 : PLift (Win 247) := .up (small_win (by decide) 0x4f603d4f703dcf503d801000c0208a01c0700441000581403ccba00481100741b09a9068190a8b8c8b8a8a8a8a8a8b8a8a8d8a8b8108420815c570817c5f081bc6f08b3c0f102008003141313131413131313141316131313131315110040010e0380131310a82a0210830a8a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8a8b8a8a8a8a8b8a8a8a8b91fc7d012ecbb02e4b802088203c4f203d0f4020cbc03c8f3041313131413131313141313131313131313131413131313151513131313161510401202f0bd0254710340e04 (by decide +kernel))
def w246 : PLift (Win 246) := .up (small_win (by decide) 0x4f503d0f603d8f403d401000c02001c0700340c03c8b8090400f0a8b8d8a8a8a8a8a8b8a8b8d8a8a8a8a81104408d8a816459081986608b3bcf001f47d03141313131313141313131315161313111c470151413131098260204800a8a8a8a8a8a8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8b8a8a8a8a8a8b91f07a012e4b902dcb601fc7f03c0f103ccf30200ba03c4f20413131313131413131315131313131313131313131313141515131313131610441302e8bb021251310300d04 (by decide +kernel))
def w245 : PLift (Win 245) := .up (small_win (by decide) 0x4f403ccf503d4f303d001000c0208a01c07080380c0a0240900581503c4b900681800781b005c160c8b8c8e8a8a8a80a42908a8a80dc3708a8a8e8a8a8b8a81785e08a8a81b06c08b3b8ef020080031413131313131413131513131413131314131313131314131310b02c0210830a8a8a8a8a8c8c8a8a8a8c8c8a8c8c8c8a8a8c8c8a8a8a8a8b91fc7d012e8ba02e0b702088203bcf003c8f2020cbb03c0f10413131313151513131515151315151313131515131313131317131410441302ecbc02102008010340f006c1c010300d04 (by decide +kernel))
def w244 : PLift (Win 244) := .up (small_win (by decide) 0x4f303c8f403d0f203cc01000c0209c01c070803c0d0a02409005815006c1903c0b9005c160c8b8b8c8a8a8a8a8c8a8a8c8a8a80fc3f08d8a817c5f08b3b4ee01fc7f031413131313131313131315161313131313131310f83e013141310b02c020c820a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8b81f87c02e4b802048103b8ef03c4f10208ba03bcf0041313131313131313151313131313131313131513131515131313131317141510300e02e8bb02120641a020380f04 (by decide +kernel))
def w243 : PLift (Win 243) := .up (small_win (by decide) 0x4f203c4f303ccf103c801000c0208a01c0700441000581403bcb700481100741b09a9068190a8b8c8b8a8a8a8a8a8b8a8a8d8c81004008a8a81745d081b46d08b3b0ed01f87e031413131314131313131311705c0131313131313141610e0380131310a82a0208810a8a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8a8c8a8a8a8a8b8a8a8a8b91f47b012e0b802d8b502008003b4ee03c0f00204b903b8ef0413131314131313131513131313131313131413131313151513131313161510401202e4ba0254710340e04 (by decide +kernel))
def w242 : PLift (Win 242) := .up (small_win (by decide) 0x4f103c0f203c8f003c401000c02001c0700340c03b8b5090400f0a8b8d8a8a8a8a8a8b8a8a8c8a8a8a8a81084208a8a815c57081906408b3acec01ec7b031413131313131413131313115856013131311144501314131310982601fc7e0a8a8a8a8a8a8c8c8c8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8b8a8a8a8a8a8b91e878012d8b602d0b301f47d03b0ed03bcef01f8b703b4ee04131313131314131313151313131313131313131313151515131313131610441302dcb8021251310300d04 (by decide +kernel))
def w241 : PLift (Win 241) := .up (small_win (by decide) 0x4f003bcf103c4ef03c001000c0208a01c07080380c0a0240900581503b4b600681800781b005c160c8b8c8e8a8a8c8a8a8c8a8a8a8c8a811c470815856081785e08b3a8eb01f87e0314131313131313131314131613131311284a01310f83e013141310a4290208810a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8b91f47b012dcb702d4b402008003acec03b8ee0204b803b0ed0413131313131313131413131313131313131315131313151513131317131410441302e0b902102008010340f006c1c010300d04 (by decide +kernel))
def w240 : PLift (Win 240) := .up (small_win (by decide) 0x4ef03b8f003c0ee03bc01000c0209c01c070803c0d0a02409005815006c1903b0b6005c160c8b8b8c8a8a8a8a8b8a8a8c8a8a8c810c430815455081745d08b3a4ea01f47d0314131313131313131314131613131313161310f43d01314131310a0280204800a8a8a8c8c8c8a8a8c8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8b81f07a02d8b501fc7f03a8eb03b4ed0200b703acec0413131313131313131413131313131313131315131315151513131317141510300e02dcb802120641a020380f04 (by decide +kernel))
def w239 : PLift (Win 239) := .up (small_win (by decide) 0x4ee03b4ef03bced03b801000c0208a01c0700441000581403acb400481100741b09a9068190a8b8c8b8a8a8a8a8a8b8a8d8a8a8a81044108a816c5b081ac6b08b3a0e901f07c03141313131413131313131513131313131313110040015131310a82a02007f0a8a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8a8c8a8a8a8a8b8a8a8a8b91ec79012d4b502ccb201f87e03a4ea03b0ec01fcb603a8eb04131313141313131315131313131313131513131313151513131313161510401202d8b70254710340e04 (by decide +kernel))
def w238 : PLift (Win 238) := .up (small_win (by decide) 0x4ed03b0ee03b8ec03b401000c02001c0700340c03a8b2090400f0a8b8d8a8a8b8a8b8a8b8d8a8a8a8a8a8a8d81384e081585608b39ce801e4790314131313131313131313141316112c4b0151413131410802001f47c0a8a8a8a8b8c8c8b8a8a8a8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8b91e076012ccb302c4b001ec7b03a0e903aceb01f0b403a4ea04131313131313131313141313131313131313131313131415151413131610441302d0b5021251310300d04 (by decide +kernel))
def w237 : PLift (Win 237) := .up (small_win (by decide) 0x4ec03aced03b4eb03b001000c0208a01c07080380c0a0240900581503a4b300681800781b005c160c8b8c8e8a8a8d8a8b8e8a8a8c8a81204808c81705c08a81c0700398e701f07c03122749c021311cc730131313131416131313112c4b01314131314131510a42902007f0a8a8a8a8c8b8a8cac8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8b91ec79012d0b402c8b101f87e039ce803a8ea01fcb503a0e904131313131313131314131313131313131315151314151313131317131410441302d4b602102008010340f006c1c010300d04 (by decide +kernel))
def w236 : PLift (Win 236) := .up (small_win (by decide) 0x4eb03a8ec03b0ea03ac01000c0209c01c070803c0d0a02409005815006c1903a0b3005c160c8b8b8c8a8a8a8a8b8a8b8a8a8b8a8a81104408a816c5b08b394e601ec7b0314131313131313131313151313131313131413131413131410ac2b01fc7e0a8a8a8a8b8c8c8c8c8c8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8b81e87802ccb201f47d0398e703a4e901f8b4039ce8041313131313131313151313131313131515151515141313131317141510300e02d0b502120641a020380f04 (by decide +kernel))
def w235 : PLift (Win 235) := .up (small_win (by decide) 0x4ea03a4eb03ace903a801000c0208a01c07004410005814039cb100481100741b09a9068190a8b8c8b8a8a8a8a8a8b8a8d8d8a81044108a816c5b08a81a46908b390e501e87a031413131313151313131513131313131313151615131310a82a01f87d0a8a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8a8c8a8a8a8c8a8a8a8b91e477012c8b202c0af01f07c0394e603a0e801f4b30398e7041313131513131315131313131313131513131313151513131313161510401202ccb40254710340e04 (by decide +kernel))
def w234 : PLift (Win 234) := .up (small_win (by decide) 0x4e903a0ea03a8e803a401000c02001c0700340c0398af090400f0a8b8d8a8a8b8a8b8a8b8d8a8a8a8a8a81144508a8a81505408b38ce401dc77031413131313131313131313114c530131120480151413131410802001ec7a0a8a8a8a8b8c8c8b8a8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b91d874012c0b002b8ad01e4790390e5039ce701e8b10394e6041313131313131313131513131313131313131313131415151413131610441302c4b2021251310300d04 (by decide +kernel))
def w233 : PLift (Win 233) := .up (small_win (by decide) 0x4e8039ce903a4e703a001000c0208a01c07080380c0a024090058150394b000681800781b005c160c8b8c8e8a8a8b8c8a8a80d43508b8a8a8b8a8a8b8a8a81745d08b388e301e87a0314131313131313131314131314131314131413131314131510a02801f87d0a8a8b8a8c8c8a8a8b8c8c8c8c8c8c8a8a8a8a8a8a8a8b91e477012c4b102bcae01f07c038ce40398e601f4b20390e5041313131313131315151515151514131315151314131317131410441302c8b302102008010340f006c1c010300d04 (by decide +kernel))
def w232 : PLift (Win 232) := .up (small_win (by decide) 0x4e70398e803a0e6039c01000c0209c01c070803c0d0a02409005815006c190390b0005c160c8b8b8c8a8a8a8d8a8b8a8d8a80fc3f08b8a8a817c5f08b384e201e47903141313131313131314131413131313131313151513131510a42901f47c0a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8b8c8c8a8a8a8a8a8a8b81e07602c0af01ec7b0388e30394e501f0b1038ce4041313131313131515141313131313131513131515131313131317141510300e02c4b202120641a020380f04 (by decide +kernel))
def w231 : PLift (Win 231) := .up (small_win (by decide) 0x4e60394e7039ce5039801000c0208a01c07004410005814038cae00481100741b09a9068190a8b8c8b8a8a8a8c8a8a8c80d435081004008b8a8b8a8b81a46908b380e101e078031413131514131314151313131313131413131613141310a02801f07b0a8a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8b8c8c8b8a8a8a8b91dc75012bcaf02b4ac01e87a0384e20390e401ecb00388e30413131314151514131313131313131413131313151513131313161510401202c0b10254710340e04 (by decide +kernel))
def w230 : PLift (Win 230) := .up (small_win (by decide) 0x4e50390e60398e4039401000c02001c0700340c0388ac090400f0a8b8d8a8a8b8a8b8a8a8c8a8a8a8a8a810c4308a8a81485208b37ce001d4750314131313131313131313131144510131118460131413131410802001e4780a8a8a8a8b8c8c8c8a8a8a8a8a8a8a8a8a8a8c8a8a8a8a8a8a8a8a8a8b91d072012b4ad02acaa01dc770380e1038ce301e0ae0384e20413131313131313131315131313131313131313131515151413131610441302b8af021251310300d04 (by decide +kernel))
def w229 : PLift (Win 229) := .up (small_win (by decide) 0x4e4038ce50394e3039001000c0208a01c07080380c0a024090058150384ad00681800781b005c160c8b8c8e8a8a8a8c8a8a80d03408a8a8b8a8a8b8a8a816c5b08b378df01e07803141313131313131313141313141313141313131313141310b02c01f07b0a8a8a8a8c8c8a8a8a8c8c8c8c8c8c8a8a8a8a8a8a8a8b91dc75012b8ae02b0ab01e87a037ce00388e201ecaf0380e1041313131313131315151515151513131315151313131317131410441302bcb002102008010340f006c1c010300d04 (by decide +kernel))
def w228 : PLift (Win 228) := .up (small_win (by decide) 0x4e30388e40390e2038c01000c0209c01c070803c0d0a02409005815006c190380ad005c160c8b8b8e8a8a8d8a8b8a8d8a80f83e081485208a8a81806008b374de01dc77031413131313131314131316131313131313151513131510a02801ec7a0a8a8a8a8a8c8c8a8a8c8a8a8a8a8a8a8a8a8c8c8a8a8a8a8a8b81d87402b4ac01e4790378df0384e101e8ae037ce0041313131313151513131313131313131513131515131313131415141510300e02b8af02320641a020380f04 (by decide +kernel))
def w227 : PLift (Win 227) := .up (small_win (by decide) 0x4e20384e3038ce1038801000c0208a01c07004410005814037cab00481100741b09a9068190a8b8c8b8a8a8a8b8a8b80c03008a8a8c81144508c816c5b08a81a86a0370dd01d876031225c96021311b46d01313161413131313161314131313141314109c2701e8790a8a8b8c8b8a8a8cac8a8a8a8a8a8a8b8a8a8a8a8a8a8a8a8b91d473012b0ac02a8a901e0780374de0380e001e4ad0378df0413131313131313131413131313131315151313141514131313161510401202b4ae0254710340e04 (by decide +kernel))
def w225 : PLift (Win 225) := .up (small_win (by decide) 0x4e0037ce10384df038001000c0208a01c07080380c0a024090058150374aa00681800781b005c160c8b8c8e8a8a8a8a8b8a80cc3308a80fc3f08b8c8a8a81946508b368db01d8760314131313131413151513131313131313151315131310ac2b01e8790a8a8a8c8c8a8a8a8c8a8a8a8a8a8a8a8b8a8c8c8a8a8a8b91d473012acab02a4a801e078036cdc0378de01e4ac0370dd04131313151513141313131313131315131313151513131317131410441302b0ad02102008010340f006c1c010300d04 (by decide +kernel))
def w224 : PLift (Win 224) := .up (small_win (by decide) 0x4df0378e00380de037c01000c0209c01c070803c0d0a02409005815006c190370aa005c160c8b8b8c8a8d8b8a8b8a8a8a8a80f43d08a815c57081846108b364da01d47503141313131314131313151313131313131310f03c013131415108c2301e4780a8a8a8b8c8c8a8a8c8a8a8a8a8a8a8a8c8a8a8b8a8a8a8a8b81d07202a8a901dc770368db0374dd01e0ab036cdc0413131313141313151313131313131315131315151413131317141510300e02acac02120641a020380f04 (by decide +kernel))
def w223 : PLift (Win 223) := .up (small_win (by decide) 0x4de0374df037cdd037801000c0208a01c07004410005814036ca800481100741b09a9068190a8b8c8b8a8a8a8a8b8a8d8a8c80f43d08c815856081986608b360d901d074031413131413131313141613131313131410ec3b0151313109c2701e0770a8a8c8c8a8a8a8a8b8a8a8a8a8a8a8a8b8a8a8a8a8b8a8a8b91cc71012a4a9029ca601d8760364da0370dc01dcaa0368db0413131413131313141313131313131314131313131515131313161510401202a8ab0254710340e04 (by decide +kernel))
def w222 : PLift (Win 222) := .up (small_win (by decide) 0x4dd0370de0378dc037401000c02001c0700340c0368a6090400f0a8b8d8a8a8a8a8b8a8a8c8a8a8a8a80fc3f08c814050081745d08b35cd801c4710314131313131413131314161313110842013141313108c2301d4740a8a8a8a8a8c8c8c8a8a8a8a8a8a8a8a8a8a8b8a8a8a8b8a8a8a8a8b91c06e0129ca70294a401cc730360d9036cdb01d0a80364da04131313131413131314131313131313131313131515151313131610441302a0a9021251310300d04 (by decide +kernel))
def w221 : PLift (Win 221) := .up (small_win (by decide) 0x4dc036cdd0374db037001000c0208a01c07080380c0a024090058150364a700681800781b005c160c8b8c8e8a8c8b8a8a80c83208a81004008a8a8b8a815c5708a818c6308b358d701d074031413131313151315131314131313131513131314131410982601e0770a8a8b8c8c8a8a8a8c8a8a8c8c8c8a8a8a8c8a8a8a8b91cc71012a0a80298a501d876035cd80368da01dca90360d90413131315131313151515131315131313151514131317131410441302a4aa02102008010340f006c1c010300d04 (by decide +kernel))
def w220 : PLift (Win 220) := .up (small_win (by decide) 0x4db0368dc0370da036c01000c0209c01c070803c0d0a02409005815006c190360a7005c160c8b8b8c8a8a8a8b8a8b8a80d03408a8a81084208a81585608b354d601cc73031413131313131313131513131313131413131513131410a02801dc760a8a8a8b8c8c8a8a8c8c8a8a8a8a8a8c8a8a8a8a8a8a8a8b81c870029ca601d4750358d70364d901d8a8035cd804131313131313131513131313131515131315151413131317141510300e02a0a902120641a020380f04 (by decide +kernel))
def w219 : PLift (Win 219) := .up (small_win (by decide) 0x4da0364db036cd9036801000c0208a01c07004410005814035ca500481100741b09a9068190a8b8c8b8a8a8a8a8b8a8d8a8a8a80f83e08a81545508b350d501c872031413131313131313131513131313131310f43d0151313109c2701d8750a8a8c8c8a8a8a8a8c8a8a8a8a8a8a8c8a8a8a8a8a8a8a8b91c46f01298a60290a301d0740354d60360d801d4a70358d7041313131313131315131313131313151313131315151313131615104012029ca80254710340e04 (by decide +kernel))
def w218 : PLift (Win 218) := .up (small_win (by decide) 0x4d90360da0368d8036401000c0208a01c0700400f0054130358a4004410002409080601600781d0a8b8c8a8d8a8a8b8a8d8b8a8a80f43d08c81505408b34cd401c47103141313131313131314161313131311004001515131310942501d4740d8a8c8c8a8a8b8a8a8a8a8a8a8a8a8a8b8a8a8a8a8a8a8a8b91c06e01294a5028ca201cc730350d5035cd701d0a60354d604131313131313131413131313131313131314131315151313131317103c110298a70213710300d04 (by decide +kernel))
def w217 : PLift (Win 217) := .up (small_win (by decide) 0x4d8035cd90364d7036001000c0208a01c07080380c0a024090058150354a400681800781b005c160c8b80501408a8a8c8a8a8c8d8a80fc3f08a8b8b8a8a81785e08b348d301c87203141313131313141314131513131313151613141310a429010641901d8750a8a8a8c8c8a8a8a8c8a8a8a8a8c8b8c8c8a8a8a8a8b91c46f01294a5028ca201d074034cd40358d601d4a60350d5041313131315151415131313131513131315151313131713141044130298a702102008010340f006c1c010300d04 (by decide +kernel))
def w216 : PLift (Win 216) := .up (small_win (by decide) 0x4d70358d80360d6035c01000c0209c01c070803c0d0a02409005815006c190350a4005c160c8b8b8c8a8a8d8a8b8a8d8a80f03c08c8a81505408b344d201c4710314131313131313131315141313131313151513131510982601d4740a8a8a8a8c8c8a8a8c8a8a8a8a8b8a8c8a8a8a8a8a8a8a8b81c06e0290a301cc730348d30354d501d0a5034cd404131313131313131513141313131315131315151313131317141510300e0294a602120641a020380f04 (by decide +kernel))
def w215 : PLift (Win 215) := .up (small_win (by decide) 0x4d60354d7035cd5035801000c0208a01c07004410005814034ca200481100741b09a9068190a8b8c8b8a8a8c8a8a80b42d08a80f83e08a8a8a81685a081886208b340d101c07003141313141311745d0131313131313131513131313141310942501d0730a8a8c8c8a8a8a8a8c8a8a8a8a8a8c8a8a8a8a8b8a8a8b91bc6d0128ca30284a001c8720344d20350d401cca40348d304131314131313131513131313131513131313151513131316151040120290a50254710340e04 (by decide +kernel))
def w214 : PLift (Win 214) := .up (small_win (by decide) 0x4d50350d60358d4035401000c02001c0700340c0348a0090400f0a8b8d8a8a8a8a8b8a8b8a8a8a80e03808a8c8b8a81645908b33cd001b46d03141313131313141513151313131310ec3b0141313108c2301c4700a8a8a8a8a8c8c8b8a8a8a8a8a8a8a8a8a8c8a8b8c8a8a8a8a8b91b06a01284a1027c9e01bc6f0340d1034cd301c0a20344d2041313131315141315131313131313131313141515131313161044130288a3021251310300d04 (by decide +kernel))
def w213 : PLift (Win 213) := .up (small_win (by decide) 0x4d4034cd50354d3035001000c0208a01c07080380c0a024090058150344a100681800781b005c160c8b8c8e8d8a8b8a8a8a8a8a8c81044108a814c5308b338cf01c0700314131313131313131315131313161310ec3b0131315108c2301d0730a8a8c8c8a8a8a8c8a8a8a8a8a8a8c8a8a8a8a8a8a8a8b91bc6d01288a202809f01c872033cd00348d201cca30340d10413131313131313151313131313131513131315151313171314104413028ca402102008010340f006c1c010300d04 (by decide +kernel))
def w212 : PLift (Win 212) := .up (small_win (by decide) 0x4d30348d40350d2034c01000c0209c01c070803c0d0a02409005815006c190340a1005c160c8b8b8c8a8b8b8a8b8a8a8a8a80ec3b08a81485208b334ce01bc6f031413131313131313131513131313131310e83a01313141410882201cc720a8b8b8c8c8a8a8c8a8a8a8a8a8a8c8a8a8a8a8a8a8a8b81b86c0284a001c4710338cf0344d101c8a2033cd0041313131313131315131313131313151313151514141317141510300e0288a302120641a020380f04 (by decide +kernel))
def w211 : PLift (Win 211) := .up (small_win (by decide) 0x4d20344d3034cd1034801000c0208a01c07004410005814033c9f00481100741b09a9068190a8b8c8b8a8b8a8b8a8d8a8a8b80f43d08b814c5308b330cd01b86e03141313131313131515131313131510ec3b01513131410842101c8710b8c8c8a8a8a8a8b8a8a8a8a8a8a8b8a8a8a8a8a8a8a8b91b46b01280a002789d01c0700334ce0340d001c4a10338cf04131313131313131413131313131314131313131515141316151040120284a20254710340e04 (by decide +kernel))
def w210 : PLift (Win 210) := .up (small_win (by decide) 0x4d10340d20348d0034401000c02001c0700340c03389d090400f0a8b8d8a8a8a8a8a8b8a8b8a80d43508a8a8b8a8a8b8a81585608b32ccc01ac6b03141313131315131314131314131313131414131310982601bc6e0a8a8a8a8a8a8c8c8b8c8a8a8c8c8c8c8c8a8a8a8a8a8b91a868012789e02709b01b46d0330cd033ccf01b89f0334ce04131313131315151515151313151415151313131316104413027ca0021251310300d04 (by decide +kernel))
def w209 : PLift (Win 209) := .up (small_win (by decide) 0x4d0033cd10344cf034001000c0208a01c07080380c0a0240900581503349e00681800781b005c160c8b8c8e8a8a8a8b8a80c03008a80f03c08c8d8a81806008b328cb01b86e031413131315161413131313131313151315131310a02801c8710a8a8c8c8a8a8a8c8a8a8a8a8a8a8b8a8a8a8c8a8a8b91b46b0127c9f02749c01c070032ccc0338ce01c4a00330cd041313151313131413131313131315131313151513131713141044130280a102102008010340f006c1c010300d04 (by decide +kernel))
def w208 : PLift (Win 208) := .up (small_win (by decide) 0x4cf0338d00340ce033c01000c0209c01c070803c0d0a02409005815006c1903309e005c160c8b8b8e8b8b8a8b8a8a8c80e43908c814852081705c08b324ca01b46d0314131313141313141613131313131410dc3701313141410842101c4700a8b8b8c8c8a8a8b8a8a8a8a8a8a8a8b8a8a8b8a8a8a8b81b06a02789d01bc6f0328cb0334cd01c09f032ccc041313131413131413131313131313141313151514141415141510300e027ca002320641a020380f04 (by decide +kernel))
def w207 : PLift (Win 207) := .up (small_win (by decide) 0x4ce0334cf033ccd033801000c0208a01c07004410005814032c9c00481100741b09a9068190a803c0f08a8a8a8a8b8a8a8a80d435080f43d08b8a8a8b81785e08b320c901b06c0314131314131413141313131313141310e03801313109c27015104c1301c06f0a8a8c8c8a8a8a8a8b8a8a8a8a8a8b8c8c8b8a8a8b91ac69012749d026c9a01b86e0324ca0330cc01bc9e0328cb04131314151514131313131314131313131515131313161510401202789f0254710340e04 (by decide +kernel))
def w206 : PLift (Win 206) := .up (small_win (by decide) 0x4cd0330ce0338cc033401000c0208a01c0700400f00541303289b0c9058150a8b8d8a8d8a8a8b8a8a8b80d43508b8b8a8a8a81685a08b31cc801ac6b0314131313131713141413131313131517131310982601bc6e0a8a8a8a8c8c8a8b8a8a8a8a8a8a8b8b8c8a8c8a8a8a8b91a868012709c02689901b46d0320c9032ccb01b89d0324ca041313131513151414131313131313141315151316131310501602749e00280a0103c1100741e03710300d04 (by decide +kernel))
def w205 : PLift (Win 205) := .up (small_win (by decide) 0x4cc032ccd0334cb033001000c0208a01c07080380c0a0240900581503249b00681800781b005c160c8b8c8e8d8c8a80b82e08a8a8e8a8b8b81445108a8180600318c701b06c031222c8a0213118c630131315141413131314131313151316108c2301c06f0a8a8a8c8a8a8a8cac8a8c8b8b8a8a8a8a8a8a8a8b91ac69012709c02689901b86e031cc80328ca01bc9d0320c904131313131313131414151315151313131513131317131410441302749e02102008010340f006c1c010300d04 (by decide +kernel))
def w204 : PLift (Win 204) := .up (small_win (by decide) 0x4cb0328cc0330ca032c01000c0209c01c070803c0d0a02409005815006c1903209b005c160c8b8b8c8a8a8b8a8b8a8d8a80e83a08a81445108b314c601ac6b03141313131313131315131313131313151513131410942501bc6e0a8a8b8c8c8a8a8c8a8a8a8a8a8a8c8a8a8a8a8a8a8b81a868026c9a01b46d0318c70324c901b89c031cc80413131313131315131313131313151313151514131317141510300e02709d02120641a020380f04 (by decide +kernel))
def w203 : PLift (Win 203) := .up (small_win (by decide) 0x4ca0324cb032cc9032801000c0208a01c07004410005814031c9900481100741b09a9068190a8b8c8b8a8d8a8b8a80bc2f08a80f83e08b8a8a814852081705c08b310c501a86a03141313141313131413141313131513131513131510882201b86d0a8a8c8c8a8a8a8a8c8a8a8b8c8c8a8a8b8a8a8b91a467012689a02609701b06c0314c60320c801b49b0318c70413131413131515141313151313131315151313131615104012026c9c0254710340e04 (by decide +kernel))
def w202 : PLift (Win 202) := .up (small_win (by decide) 0x4c90320ca0328c8032401000c02001c0700340c031897090400f0a8b8d8a8a8b8a8b8a8a8c80d03408a8a8b8a8a8a8b814c5308b30cc4019c67031413131313141317131314131316131413131410802001ac6a0a8a8a8a8b8c8c8c8a8a8a8c8c8c8a8c8b8a8a8a8a8b919864012609802589501a4690310c5031cc701a8990314c604131313131415131515151313131515151413131610441302649a021251310300d04 (by decide +kernel))
def w201 : PLift (Win 201) := .up (small_win (by decide) 0x4c8031cc90324c7032001000c0208a01c07080380c0a0240900581503149800681800781b005c160c8b80501408a8b8a8b8a80c43108a80f43d08b8a8b8a8b81705c08b308c301a86a0314131314131414131413131313151315131314109425010641901b86d0a8b8c8c8a8a8a8c8a8a8a8b8c8b8c8b8a8a8b91a4670126499025c9601b06c030cc40318c601b49a0310c50413131415141514131313151313131515141317131410441302689b02102008010340f006c1c010300d04 (by decide +kernel))
def w200 : PLift (Win 200) := .up (small_win (by decide) 0x4c70318c80320c6031c01000c0209c01c070803c0d0a02409005815006c19031098005c160c8b8b8c8a8d8a8b8a8d8a80e43908c813c4f08b304c201a4690314131313131313141613131313131515131315108c2301b46c0a8a8a8c8c8a8a8c8a8a8a8a8a8a8b8a8a8a8a8a8a8b81a06602609701ac6b0308c30314c501b099030cc40413131313131314131313131313151313151513131317141510300e02649a02120641a020380f04 (by decide +kernel))
def w199 : PLift (Win 199) := .up (small_win (by decide) 0x4c60314c7031cc5031801000c0208a01c07004410005814030c9600481100741b09a9068190a8b8c8b8a8a8c8a80a82a080e038081004008a8a813c4f08a8180600300c101a0680312248910213151313131311384e013161314131313151310942501b06b0a8a8c8a8a8a8a8b8a8a8a8a8a8a8c8a8a8a8a8cab919c650125c9702549401a86a0304c20310c401ac980308c30415131313131513131313131314131313131513131316151040120260990254710340e04 (by decide +kernel))
def w198 : PLift (Win 198) := .up (small_win (by decide) 0x4c50310c60318c4031401000c02001c0700340c030894090400f0a8b8d8a8a8a8b8a8b8a8a8a8a80e03808a811c47081505408b2fcc00194650314131313141313131315131310ec3b014131310802001a4680a8a8a8a8c8c8b8a8a8a8a8a8a8a8a8c8a8a8a8b8a8a8a8b9190620125495024c92019c670300c1030cc301a0960304c20413131314131313151313131313131313141515131316104413025897021251310300d04 (by decide +kernel))
def w197 : PLift (Win 197) := .up (small_win (by decide) 0x4c4030cc50314c3031001000c0208a01c07080380c0a0240900581503049500681800781b005c160c8b8c8e8a8c8a8a80b82e08a80f03c08a8c8a8a81685a08b2f8bf01a068031413131314131513131313131315131313141310982601b06b0a8a8c8c8a8a8a8c8a8a8a8a8c8a8c8c8a8a8b919c65012589602509301a86a02fcc00308c201ac970300c104131315151315131313131513131315151313171314104413025c9802102008010340f006c1c010300d04 (by decide +kernel))
def w196 : PLift (Win 196) := .up (small_win (by decide) 0x4c30308c40310c2030c01000c0209c01c070803c0d0a02409005815006c19030095005c160c8b8b8c8a80802008b8a8a8a8a80e03808c81384e02f4be019c6703131313131313131416131313131310dc370131413108c2301ac6a0a8a8a8b8c8a8a8c8a8a8a8a8a8a8b8a8a8a8a8a8a8a81986402549401a46902f8bf0304c101a89602fcc00313131313131314131313131313151313151413131317141510300e02589702120641a020380f04 (by decide +kernel))
def w195 : PLift (Win 195) := .up (small_win (by decide) 0x4c20304c3030cc1030801000c0208a01c0700441000581402fc9300481100741b09a9068190a8b8c8b8a8b8a8a80a42908b8d284a20a8a81284a08e8b2f0bd019866031413141313131311344d01515131313131314131310781e01a8690c8c8a8a8a8a8a8b8a8a8a8a8a8a8a8a8a8b8a8b919463012509402489101a06802f4be0300c001a495074131413131313131313131314131313131315151516288a3051040120254960254710340e04 (by decide +kernel))
def w194 : PLift (Win 194) := .up (small_win (by decide) 0x4c10300c20308c0030401000c02001c0700340c02f891090400f0a8b8d8a8a8a8a8b8a8a80b82e08a8b8a8a8c8a8b813c4f08b2ecbc018c6303141313131314131513141313151313141313108c23019c660a8a8a8a8a8c8c8c8a8a8c8c8c8a8c8b8a8a8a8a8b918860012489202408f01946502f0bd02fcbf01989302f4be0413131313141513151515131315151513131316104413024c94021251310300d04 (by decide +kernel))
def w193 : PLift (Win 193) := .up (small_win (by decide) 0x4c002fcc10304bf030001000c0208a01c07080380c0a0240900581502f49200681800781b005c160c8b8c8e8a8a8b8a8a8d8a80e43908c81445108b2e8bb01986603141313131316141313131313131510cc330131310942501a8690a8c8c8a8a8a8c8a8a8a8a8a8b8a8a8a8a8a8a8b9194630124c9302449001a06802ecbc02f8be01a49402f0bd041313131313131413131313131513131315151317131410441302509502102008010340f006c1c010300d04 (by decide +kernel))
def w192 : PLift (Win 192) := .up (small_win (by decide) 0x4bf02f8c00300be02fc01000c0209c01c070803c0d0a02409005815006c1902f092005c160c8b8b8c8a8a8c8b8a8d8a80e03808a81304c02e4ba0194650313131313131313131513131313131515131410982601a4680a8a8a8b8c8a8a8c8a8a8a8a8a8c8a8a8a8a8a8a8a819062024891019c6702e8bb02f4bd01a09302ecbc03131313131313151313131313151313151413131317141510300e024c9402120641a020380f04 (by decide +kernel))
def w191 : PLift (Win 191) := .up (small_win (by decide) 0x4be02f4bf02fcbd02f801000c0208a01c0700441000581402ec9000481100741b09a9068190a8b8c8b8a8b8a8b8a80b42d08a80f03c08a8a8e81585608b2e0b9019064031413131413131413131313131513131513131410842101a0670b8c8c8a8a8a8a8c8a8a8a8c8c8a8b8a8a8b918c610124491023c8e01986602e4ba02f0bc019c9202e8bb0413131413151513131315131313131515141316151040120248930254710340e04 (by decide +kernel))
def w190 : PLift (Win 190) := .up (small_win (by decide) 0x4bd02f0be02f8bc02f401000c0208a01c0700400f00541302e88f0c9058150a8b8d8a8d8a8b8a8a8a80c43108a8a8a8b81505408b2dcb8018c63031413131511485201313131313131313171313108c23019c660a8a8a8c8c8a8c8a8a8a8a8a8a8c8a8a8b8a8a8a8b918860012409002388d01946502e0b902ecbb01989102e4ba04131313141313151313131313131513151516131310501602449200280a0103c1100741e03710300d04 (by decide +kernel))
def w189 : PLift (Win 189) := .up (small_win (by decide) 0x4bc02ecbd02f4bb02f001000c0208a01c07080380c0a0240900581502e48f00681800781b005c160c8b8c8d8c8b8a8c8b8b8b80f03c08b81304c08b2d8b70190640314131313131315151313151424151314151084210da1b86d0b8c8a8b8b8b8a8a8a8a8b8a8a8a8a8a8a8b918c61012409002388d01986602dcb802e8ba019c9102e0b9041313131313131413131313141414131514131080220131410441302449202102008010340f006c1c010300d04 (by decide +kernel))
def w188 : PLift (Win 188) := .up (small_win (by decide) 0x4bb02e8bc02f0ba02ec01000c0209c01c070803c0d0a02409005815006c1902e08f005c160c8b8b8c8a80802008a8a80b82e08a8b8a8e81244908b2d4b6018c630314131313131313141313141413131313141313108c23019c660a8a8a8c8c8a8a8c8b8c8a8b8a8a8a8a8a8a8b818860023c8e01946502d8b702e4b901989002dcb80413131313131314131514151313151513131317141510300e02409102120641a020380f04 (by decide +kernel))
def w187 : PLift (Win 187) := .up (small_win (by decide) 0x4ba02e4bb02ecb902e801000c0208a01c0700441000581402dc8d00481100741b09a9068190a8b804c1308a8a8a8b8a80b02c08a80ec3b08a8d8a81505408b2d0b501886203141313131515131313131315131315131310902401060180198650a8c8c8a8a8a8a8c8a8a8a8c8a8a8c8a8a8b91845f012388e02308b01906402d4b602e0b801948f02d8b7041313151313151313131513131313151513131615104012023c900254710340e04 (by decide +kernel))
def w186 : PLift (Win 186) := .up (small_win (by decide) 0x4b902e0ba02e8b802e401000c02001c0700340c02d88b090400f0a8b8d8a8a8a8a8b8a8b8c8a8a8e8a81104408a81405002ccb4017c5f03121f47c021313114c5301315131313141315141313108c23018c620a8a8a8a8a8c8c8b8a8cac8a8c8a8a8a8a8a8a8a8b91785c012308c02288901846102d0b502dcb701888d02d4b6041313131313131315131515131415151313131610441302348e021251310300d04 (by decide +kernel))
def w185 : PLift (Win 185) := .up (small_win (by decide) 0x4b802dcb902e4b702e001000c0208a01c07080380c0a0240900581502d48c00681800781b005c160c8b8c8d8b8b8a80a82a08a8a80ec3b08b81284a08a81645902c8b301886203127211705c013131515131313141313131513141084210198650b8c8a8a8a8cac8a8a8a8b8a8a8a8a8a8a8b91845f012348d022c8a01906402ccb402d8b601948e02d0b50413131313131314131313151513131315141080220131410441302388f02102008010340f006c1c010300d04 (by decide +kernel))
def w184 : PLift (Win 184) := .up (small_win (by decide) 0x4b702d8b802e0b602dc01000c0209c01c070803c0d0a02409005815006c1902d08c005c160c8b8b8e807c1f08a8a80b42d08a80e03808b8a81284a08b2c4b2018461031413131313131314151313131513131413131088220194640a8a8a8c8c8a8a8c8a8a8a8b8c8a8a8a8a8a8b81805e02308b018c6302c8b302d4b501908d02ccb40413131313131514131313151313151513131415141510300e02348e02320641a020380f04 (by decide +kernel))
def w183 : PLift (Win 183) := .up (small_win (by decide) 0x4b602d4b702dcb502d801000c0208a01c0700441000581402cc8a00481100741b09a9068190a8b8c8b8a8a8a8b8a8a80bc2f080e43908a8a81304c08b2c0b1018060031413131313131413131313141313131413131090240190630a8c8c8c8a8a8b8a8a8a8c8c8a8a8a8a8b917c5d0122c8b02248801886202c4b202d0b4018c8c02c8b3041313131315151313131413131515151313161510401202308d0254710340e04 (by decide +kernel))
def w182 : PLift (Win 182) := .up (small_win (by decide) 0x4b502d0b602d8b402d401000c0208a01c0700400f00541302c889004410002409080601600781d0a80380e08a8d8a8b8a8a8c80c83208a8a8c81405008b2bcb0017c5f031413131613141313131313131410c030013131088220104812018c620d8c8c8a8a8b8a8a8a8a8a8c8c8a8a8a8a8b91785c012288a02208701846102c0b102ccb301888b02c4b2041313131315151313131313141313151513131317103c11022c8c0213710300d04 (by decide +kernel))
def w181 : PLift (Win 181) := .up (small_win (by decide) 0x4b402ccb502d4b302d001000c0208a01c07080380c0a0240900581502c48900681800781b005c160c8b80501408b8c8a8a8e8b80e83a08b81244908a8d8d2b8af018060037215151313151513131414131314131510882201064190190630b8a8c8c8a8b9b8a8a8a8b8a8a8c8a8a8b917c5d012288a02208701886202bcb002c8b2018c8b02c0b10413131513131413131314141315151314171314104413022c8c02102008010340f006c1c010300d04 (by decide +kernel))
def w180 : PLift (Win 180) := .up (small_win (by decide) 0x4b302c8b402d0b202cc01000c0209c01c070803c0d0a02409005815006c1902c089005c160c8b8b8e807c1f08a8a80b42d08a8a80f43d08e81384e08b2b4ae017c5f03141313131413141313131413131313141313108822018c620a8a8a8c8c8a8a8c8c8a8a8b8a8b8a8a8a8b81785c02248801846102b8af02c4b101888a02bcb004131313141314131315151313151513131415141510300e02288b02320641a020380f04 (by decide +kernel))
def w179 : PLift (Win 179) := .up (small_win (by decide) 0x4b202c4b302ccb102c801000c0208a01c0700441000581402bc8700481100741b09a9068190a8b8c8b8a8b8a809826080d83608b8b8a813c4f08b2b0ad01785e031fc7e04131311485201415131313141313131313141084210188610b8c8a8a8a8a8b8a8a8a8a8b9b8a8a8a8a8b91745b012208802188501806002b4ae02c0b001848902b8af04131313131414131313131413131313151413161510401202248a0254710340e04 (by decide +kernel))
def w178 : PLift (Win 178) := .up (small_win (by decide) 0x4b102c0b202c8b002c401000c02001c0700340c02b885090400f0a8b8d8a8a8a8b8a8a8c80c03008a8a8c8b8a81284a08b2acac016c5b0314131313131415131413131613141313108020017c5e0a8a8a8a8c8c8c8a8a8a8c8c8a8b8c8a8a8a8b916858012188602108301745d02b0ad02bcaf01788702b4ae041313131514131515131313151515131316104413021c88021251310300d04 (by decide +kernel))
def w177 : PLift (Win 177) := .up (small_win (by decide) 0x4b002bcb102c4af02c001000c0208a01c07080380c0a0240900581502b48600681800781b005c160c23c900b8c80641908a8b8a8a8b8b8a80ec3b08a81244908b2a8ab01785e0314131313131513131315131413141313151080200188610a8c8c8c8b8c8a8a8a8c8a8a8a8a8a8b91745b0121c8702148401806002acac02b8ae01848802b0ad0413131313131513131315141525151317131410441302208902102008010340f006c1c010300d04 (by decide +kernel))
def w176 : PLift (Win 176) := .up (small_win (by decide) 0x4af02b8b002c0ae02bc01000c0209c01c070803c0d0a02409005815006c1902b086005c160c8b8b8c8a80802008a80b02c08a80dc3708a8a811c4702a4aa01745d031313131313131314131313131513131513108c230184600a8a8a8a8c8a8a8c8a8a8c8c8a8a8a8a8a8a81705a021885017c5f02a8ab02b4ad01808702acac03131313131315151313151313151313131317141510300e021c8802120641a020380f04 (by decide +kernel))
def w175 : PLift (Win 175) := .up (small_win (by decide) 0x4ae02b4af02bcad02b801000c0208a01c0700441000581402ac8400481100741b09a9068190a8b804c1308a807c1f08a8a80b42d08a80e83a08c8d8a8b81505402a0a901705c022048002131413151614131513131313141313108822010601801805f0a8a8c8c8a8a8c8a8a8b8a8a8a8c8b9a9168580121485020c8201785e02a4aa02b0ac017c8602a8ab031415131313141313151313151513131316151040120218870254710340e04 (by decide +kernel))
def w174 : PLift (Win 174) := .up (small_win (by decide) 0x4ad02b0ae02b8ac02b401000c02001c0700340c02a882090400f0a8b8a8a8c8a8a8b8c8a8a80c83208b80f83e081204808b29ca8016459031413131314131314141310d435014131410781e01745c0a8a8a8c8c8b8a8a8a8a8a8b8b8a8a8b8a8a8a8b9160560120c83020480016c5b02a0a902acab01708402a4aa04131313141313141413131313131415107c210131310441302108502120681b01310300d04 (by decide +kernel))
def w173 : PLift (Win 173) := .up (small_win (by decide) 0x4ac02acad02b4ab02b001000c0208a01c07080380c0a0240900581502a48300681800781b005c160c8b8c80641908b8a8c8a8a8c80e038081144508b298a701705c03141313131313141313131410d8360131414107c1f01805f0b8c8a8a8a8a8b8a8a8a8b8a8a8a8a8a8b916c59012108402088101785e029ca802a8aa017c8502a0a904131313131314131313141313131315141080220131410441302148602102008010340f006c1c010300d04 (by decide +kernel))
def w172 : PLift (Win 172) := .up (small_win (by decide) 0x4ab02a8ac02b0aa02ac01000c0209c01c070803c0d0a02409005815006c1902a083005c160c8b8b8c8d8b8a80a82a08a80d43508b811c470294a6016c5b0313131313131515131313131513131415108020017c5e0a8a8b8c8a8a8c8a8a8a8a8b8a8a8a8a8a8a816858020c8201745d0298a702a4a9017884029ca803131313131314131313131513131514131317141510300e02108502120641a020380f04 (by decide +kernel))
def w171 : PLift (Win 171) := .up (small_win (by decide) 0x4aa02a4ab02aca902a801000c0208a01c07004410005814029c8100481100741b09a9068190a8b804c1308a807c1f08a8a80b42d080dc3708a8a8b8a8b8148520290a501685a021f87d02131413141713131314131313141313108822010601801785d0a8a8c8c8a8a8b8a8a8c8a8b8c8b9a916056012088202007f01705c0294a602a0a80174830298a7031415141315131314131315151313131615104012020c840254710340e04 (by decide +kernel))
def w170 : PLift (Win 170) := .up (small_win (by decide) 0x4a902a0aa02a8a802a401000c02001c0700340c02987f090400f0a8b8d8a8a8a8b8c8a8b8a80d03408a80fc3f08a812c4b028ca4015c5703121c470021311384e013151313151313151413108020016c5a0a8a8a8a8c8b8a8cac8a8a8c8a8a8a8a8a8a8b915854012008001f87d0164590290a5029ca70168810294a6041313131313131513131515131415131316104413020482021251310300d04 (by decide +kernel))
def w169 : PLift (Win 169) := .up (small_win (by decide) 0x4a8029ca902a4a702a001000c0208a01c07080380c0a0240900581502948000681800781b005c160c8b80501408b8b8a8a8e8b80e43908d2388f098b8b288a301685a031417161313131314141313141314131610641901785d0b8c8c8a8b8b8a8a8a8a8a8a8a8b8b916457012048101fc7e01705c028ca40298a6017482054141313131313131314141315151410842301323c900410441302088302102008010340f006c1c010300d04 (by decide +kernel))
def w168 : PLift (Win 168) := .up (small_win (by decide) 0x4a70298a802a0a6029c01000c0209c01c070803c0d0a02409005815006c19029080005c160c8b8b8e807c1f08a80ac2b080d43508a8b8a8124490284a2016459031313131313141413131314131313151310882201745c0a8a8a8a8c8a8a8b8a8a8c8b8c8a8a8a8a81605602007f016c5b0288a30294a5017081028ca4031313131514151313141313151313131415141510300e02048202320641a020380f04 (by decide +kernel))
def w167 : PLift (Win 167) := .up (small_win (by decide) 0x4a60294a7029ca5029801000c0208a01c07004410005814028c7e00481100741b09a9068190a8b8c8b8a8a8b8a80a429080dc3708a8a811c4708b280a1016058031413131313141313131413131315131310842101705b0c8c8a8a8a8a8b8a8a8c8c8a8a8a8b915c55011fc7f01f47c01685a0284a20290a4016c800288a30413131315151313141313131315151316151040120200810254710340e04 (by decide +kernel))
def w166 : PLift (Win 166) := .up (small_win (by decide) 0x4a50290a60298a4029401000c02001c0700340c02887c090400f0a8b8a8c8a8a8b8a809c2708a8a8b8a8d8a811846027ca001545503121c470021313112449015131310d43501315131314106c1b0164580a8a8c8c8c8a8a8a8a8cac8a8a8a8a8a8a8b915052011f47d01ec7a015c570280a1028ca301607e0284a204131313131313151513131313151510701e01310441301f87f021205c1801310300d04 (by decide +kernel))
def w165 : PLift (Win 165) := .up (small_win (by decide) 0x4a4028ca50294a3029001000c0208a01c07080380c0a0240900581502847d00681800781b005c160cdb8c8d8b8b8a80a82a080e03808a8b81244908b2789f0160580314131315141313131413131315131410842101705b0b8c8a8a8a8a8b8a8a8c8b8a8a8a8b915c55011f87e01f07b01685a027ca00288a2016c7f0280a10413131314251313141313131315141080220131410441301fc8002102008010340f006c1c010300d04 (by decide +kernel))
def w164 : PLift (Win 164) := .up (small_win (by decide) 0x4a30288a40290a2028c01000c0209c01c070803c0d0a02409005815006c1902807d005c160c8b8b8c80741d08b8a80b02c08a8a8e81044102749e015c570313131313131314131314131315131413108020016c5a0a8a8b8c8a8a8c8c8a8b8a8a8a8a8a8a81585401f47c01645902789f0284a101687e027ca00313131313131413151513131514131317141510300e01f87f02120641a020380f04 (by decide +kernel))
def w163 : PLift (Win 163) := .up (small_win (by decide) 0x4a20284a3028ca1028801000c0208a01c07004410005814027c7b00481100741b09a9068190a8b8c8b80701c08a8a80a82a080d03408b8a810c43081384e02709d015856021e07702131413131118460151314131313141313107c1f0168590a8c8c8a8a8b8a8a8b8a8a8a8a8b9a915052011f07c01e87901605802749e0280a001647d02789f03141313131314131314131315151313161510401201f47e0254710340e04 (by decide +kernel))
def w162 : PLift (Win 162) := .up (small_win (by decide) 0x4a10280a20288a0028401000c02001c0700340c027879090400f0a8b8d8b8a8b808c2308a8a8a8b8a8d8a811044026c9c014c5303121b86d021313111c47015131310cc3301314131410681a015c560a8a8b8c8b8a8a8a8a8cac8a8a8a8a8a8a8b914850011e87a01e07701545502709d027c9f01587b02749e041313131313131515131313131415141610441301ec7c021251310300d04 (by decide +kernel))
def w161 : PLift (Win 161) := .up (small_win (by decide) 0x4a0027ca102849f028001000c0208a01c07080380c0a0240900581502747a00681800781b005c160c8b8c80641908b8a80a02808a8e8c8a81204808b2689b01585603141313131514131315131313131414107c1f0168590b8c8a8a8a8a8c8a8b8a8c8a8a8b915453011ec7b01e478016058026c9c02789e01647c02709d04131315131413151313131315141080220131410441301f07d02102008010340f006c1c010300d04 (by decide +kernel))
def w160 : PLift (Win 160) := .up (small_win (by decide) 0x49f0278a002809e027c01000c0209c01c070803c0d0a02409005815006c1902707a005c160c8b8b8c80741d08a80a42908a80d03408a81084202649a015455031313131313131513131315131315131080200164580a8a8a8c8a8a8c8a8a8a8c8a8a8a8a8a81505201e879015c5702689b02749d01607b026c9c0313131313151313131513131513131317141510300e01ec7c02120641a020380f04 (by decide +kernel))
def w159 : PLift (Win 159) := .up (small_win (by decide) 0x49e02749f027c9d027801000c0208a01c07004410005814026c7800481100741b09a9068190a8b8c8b80701c08a8a80a82a08a8c8c810441081304c026099015054021d474021314131316141513131313141313107c1f0160570a8c8c8a8a8c8a8b8a8a8a8a8b9a914850011e47901dc7601585602649a02709c015c7a02689b031413131313141315131315151313161510401201e87b0254710340e04 (by decide +kernel))
def w158 : PLift (Win 158) := .up (small_win (by decide) 0x49d02709e02789c027401000c0208a01c0700400f0054130268770c9058150a8b8d8a8c8a8a8c8a8e8a8a8b80fc3f08b25c98014c53031413131313141314131313151314108421015c560a8a8c8c8a8c8a8c8c8b8a8a8a8a8b914850011e07801d875015455026099026c9b01587902649a0413131313141515131513151088240131310501601e47a00280a0103c1100741e03710300d04 (by decide +kernel))
def w157 : PLift (Win 157) := .up (small_win (by decide) 0x49c026c9d02749b027001000c0208a01c07080380c0a0240900581502647700681800781b005c160c8b8c80641908b8a80a02808a8a8c8a81184608b2589701505403141313131513141313131313131414107c1f0160570b8c8a8a8a8a8c8c8a8c8a8a8b914c51011e07801d875015856025c9802689a015c79026099041313151315151313131315141080220131410441301e47a02102008010340f006c1c010300d04 (by decide +kernel))
def w156 : PLift (Win 156) := .up (small_win (by decide) 0x49b02689c02709a026c01000c0209c01c070803c0d0a02409005815006c19026077005c160c8b8b8e8d8a80a028080c83208a810040025496014c53031313131313131513131413131315108822015c560a8a8a8c8a8a8b8a8a8a8c8a8a8a8a8a81485001dc76015455025897026499015878025c980313131313151313131413131513131415141510300e01e07902320641a020380f04 (by decide +kernel))
def w155 : PLift (Win 155) := .up (small_win (by decide) 0x49a02649b026c99026801000c0208a01c07004410005814025c7500481100741b09a9068190a8b8c8d8a8a80902401fc80098d80fc3f08e8b2509501485203141314131617131313131313141310701c0158550c8a8a8a8a8a8b8a8a8a8a8b8a8b91444f011d87601d073015054025496026098015477074131413131313141313131313151516200810510401201dc780254710340e04 (by decide +kernel))
def w154 : PLift (Win 154) := .up (small_win (by decide) 0x49902609a026898026401000c02001c0700340c025873090400f0a8b8d8a8a8b80882208a8a8b8a8a8a810040024c94013c4f03121a468021313110c430131310c83201313141310741d014c520a8a8a8c8b8a8a8a8a8cac8a8a8a8a8a8b91384c011d07401c871014451025095025c970148750254960413131313131515131313131415131610441301d476021251310300d04 (by decide +kernel))
def w153 : PLift (Win 153) := .up (small_win (by decide) 0x498025c99026497026001000c0208a01c07080380c0a0240900581502547400681800781b005c160c8b80501408b8b80a02808a8b1fc80098c8a8e8b248930148520314131315131313151313131414131620641908b15c560b8a8a8a8a8c8d8a8c8a8b91444f011d47501cc72015054024c940258960154760741315131615131313131414108423013200810410441301d87702102008010340f006c1c010300d04 (by decide +kernel))
def w152 : PLift (Win 152) := .up (small_win (by decide) 0x497025898026096025c01000c0209c01c070803c0d0a02409005815006c19025074005c160c8b8b8b80701c08a809c27080d034080f83e081244902449201445103131613131413131413131313151310781e0154540a8a8c8a8a8a8b8a8a8b8a8a8a8a8a81404e01d073014c53024893025495015075024c9403131313131413131413131315131310741f0141510300e01d47602120641a020380f04 (by decide +kernel))
def w151 : PLift (Win 151) := .up (small_win (by decide) 0x496025497025c95025801000c0208a01c07004410005814024c7200481100741b09a9068190a8b8c8b8a8b808c2308b8a8a8100400812048024091014050021bc6e02131413110c43013141313131313141310781e0150530b8a8a8a8a8a8b8c8a8a8a8b9a91384c011cc7301c470014852024492025094014c740248930314131313151413131313131415161510401201d0750254710340e04 (by decide +kernel))
def w150 : PLift (Win 150) := .up (small_win (by decide) 0x495025096025894025401000c0208a01c0700400f0054130248710c9058150a8b8d8a8d8e80a02808a8a8c8a8a810c43023c90013c4f031219c66021311184601314131313141313108020014c520a8a8c8a8b8a8a8cac8a8a8a8a8a8b91384c011c87201c06f014451024091024c930148730244920413131313131515131314131088240131310501601cc7400280a0103c1100741e03710300d04 (by decide +kernel))
def w149 : PLift (Win 149) := .up (small_win (by decide) 0x494024c95025493025001000c02001004005414080902200cc30003007005c11011838007416016047008c1b00601200841a01083701ac5b01c861015c3901c05e01f46f01d86602248201f06e02348801f868023c8c02187902388a022c8501e86c02449002047701e06901cc6201905501a05a01b46001ec71018c5400641301203e081143d00981f00340808180590b81003a00400b00b0280a1945f0821c810220c7f0110c3f013c4a0115853021104100ac2700380900801c01745c00d03100180600c43401705d00702000240e009c2b01d0750104440814c5600a82e080fc43012c5001fc830248920210870200840119c6d0317c6501244e00a02c0140280f011d47c00d43b00200d010f44500782500f848004c1901506301646702409101a87401546401887301a47801b87b01dc8001b07a02148b02308f02288e01e48602208d01c47e02088901987601bc7d01787000e45701847201686a016c6b00dc42006821004818006c23011c5800581d00e046004417001c0c010882400bc3200501505 (by decide +kernel))
def w148 : PLift (Win 148) := .up (small_win (by decide) 0x493024894025092024c01000c0209c01c070803c0d0a02409005815006c19024071005c160c8b8b8b80701c08a809c2708a8e80f03c02348e013c4f03131313131314131315131313151310781e014c520a8a8c8a8a8a8c8a8b8a8a8a8a8a81384c01c47001445102388f024491014872023c90031313131314131513131315131310741f0141510300e01c87302120641a020380f04 (by decide +kernel))
def w147 : PLift (Win 147) := .up (small_win (by decide) 0x492024493024c91024801000c0208a01c07004410005814023c6f00481100741b09a9068190a8b8c8b8a8b808c2308b8b80f03c08b2308d01384e031413131315141513131313141310781e0148510b8a8a8a8a8a8b8b8a8a8a8a8b91344b011c07001b86d01405002348e02409001447102388f0413131313141413131313131415161510401201c4720254710340e04 (by decide +kernel))
def w146 : PLift (Win 146) := .up (small_win (by decide) 0x491024092024890024401000c0208a01c0700400f00541302386e004410002409080601600781d0a8b8c805c170808020080a82a08a8b80f03c08e8922c8c01344d05121a8690213131510e83a01313141313131510681a014450006c1908a8a8b8a8a8a8a8b8a8a8cab91304a011bc6f01b46c013c4f02308d023c8f01407002348e04151313141313131314131315131317103c1101c0710213710300d04 (by decide +kernel))
def w145 : PLift (Win 145) := .up (small_win (by decide) 0x490023c9102448f024001000c0208a01c07080380c0a0240900581502346e00681800781b005c160c8b8c8e8b8a809c2708b8c80f83e081184602288b01384e021ac6a02131413161414131313151313107c1f0148510c8a8a8a8a8b8b8a8a8a8b9a91304a011bc6f01b46c014050022c8c02388e01447002308d0314131313141413131313151084230131410441301c07102102008010340f006c1c010300d04 (by decide +kernel))
def w144 : PLift (Win 144) := .up (small_win (by decide) 0x48f02389002408e023c01000c0209c01c070803c0d0a02409005815006c1902306e005c160c8b8b8060180891d476009826080c030080ec3b0810c4302248a01344d0313131413161313141313131313107c1f0144500a8a8d8a8a8b8a8a8a8a8a8b8a8a81304a01b86d013c4f02288b02348d01406f0631314131313131314131316131415146510300e01bc7002320641a020380f04 (by decide +kernel))
def w143 : PLift (Win 143) := .up (small_win (by decide) 0x48e02348f023c8d023801000c0208a01c07004410005814022c6c00481100741b09a9068190a803c0f08d8b80882208a8a8b8a8a8a8e2208901304c021272111c4701313141313131313141410701c0104c1301404f0b8a8a8a8a8cac8c8a8a8b912848011b46d01ac6a01384e02248a02308c013c6e02288b041313151515131313131414161510401201b86f0254710340e04 (by decide +kernel))
def w142 : PLift (Win 142) := .up (small_win (by decide) 0x48d02308e02388c023401000c02001c0700340c02286a090400f0d8c8c8a8a8b8a8a8a8a8b8a8a80ec3b08b21c88012449031413131314131310c030013131410701c01510380e01344c0a8a8c8c8c8a8a8c8c8c8a8a8b912046011ac6b01a468012c4b022089022c8b01306c02248a0413131515151313151510741f01310481401b06d02120601901310300d04 (by decide +kernel))
def w141 : PLift (Win 141) := .up (small_win (by decide) 0x48c022c8d02348b023001000c0208a01c07080380c0a0240900581502246b00681800781b005c160c8b8c8e8b891d476009826080d83608a8e8b2188701304c0314131315131413131313131313107c1f01404f0d8a8a8a8a8b8a8a8c8a8b912c49011b06c01a86901384e021c8802288a013c6d074131513131413131313161084230731410441301b46e02102008010340f006c1c010300d04 (by decide +kernel))
def w140 : PLift (Win 140) := .up (small_win (by decide) 0x48b02288c02308a022c01000c0209c01c070803c0d0a02409005815006c1902206b005c160c804010080601808a8b8a8e8a8a80f83e021486012c4b0313131313141313131414131313107c1f0105014013c4e0a8a8a8c8b8c8a8c8c8a8a8a81284801ac6a01344d02188702248901386c021c8803131315151315141513131415141510300e01b06d02320641a020380f04 (by decide +kernel))
def w139 : PLift (Win 139) := .up (small_win (by decide) 0x48a02248b022c89022801000c0208a01c07004410005814021c6900481100741b09a9068190a8b804c1308b8a8b1c873009c27080d03408a8e8b2108501284a031413131513141313131413141610601801384d0c8b8a8a8a8b8a8a8c8a8b912447011a86a01a06701304c02148602208801346b0741315131314131313141514167510401201ac6c0254710340e04 (by decide +kernel))
def w138 : PLift (Win 138) := .up (small_win (by decide) 0x48902208a022888022401000c02001c0700340c021867090400f0a8b8a8d8b8a8a8b8c9b8b8a80e43908b20c84011c470314131313141415141314131310681a012c4a0a8a8c8c8c8b8a8b8b8c8a8a8b911844011a068019865012449021085021c870128690741f87f03131514141314151510701e01310441301a46a021205c1801310300d04 (by decide +kernel))
def w137 : PLift (Win 137) := .up (small_win (by decide) 0x488021c89022487022001000c0208a01c07080380c0a0240900581502146800681800781b005c160c8b8c80641908a80902408b8b80f03c08b2088301284a03141313141414131313131314107c1f01384d0c8a8a8a8a8b8b8b8a8a8b912447011a469019c6601304c020c8402188601346a02108504131314141413131313151080220131410441301a86b02102008010340f006c1c010300d04 (by decide +kernel))
def w136 : PLift (Win 136) := .up (small_win (by decide) 0x487021888022086021c01000c0209c01c070803c0d0a02409005815006c19021068005c160c8b80501408a80982601bc700980c83208c80fc3f020482012449031313141613131313131315131510601801344c0a8a8c8a8a8d8a8a8a8b8a8a81204601a067012c4b020883021485013069063131413131316131315131317146510300e01a46a02120641a020380f04 (by decide +kernel))
def w135 : PLift (Win 135) := .up (small_win (by decide) 0x486021487021c85021801000c0208a01c07004410005814020c6600481100741b09a9068190a8b8c806018080842108b8a8a8c8100400200810120480218c6202131410f83e0131413131313141310701c01304b0b8a8a8a8a8b8c8a8a8b9a9118440119c6701946401284a020482021084012c68020883031413131514131313131413161510401201a0690254710340e04 (by decide +kernel))
def w134 : PLift (Win 134) := .up (small_win (by decide) 0x485021086021884021401000c02001c0700340c020864090400f0a80380e08a8a8b1b06d098a80982608d8b80e43908b1fc800114450314131515161310a42901314161048120124480a8c8c8b8a8a8a8a8a8a8b8a8a8b9110420119465018c62011c47020081020c8301206602048204131314131313131313141560641b0104413019867021251310300d04 (by decide +kernel))
def w133 : PLift (Win 133) := .up (small_win (by decide) 0x484020c85021483021001000c0208a01c07080380c0a0240900581502046500681800781b005c160c8b1b06d00501408a80902408a8b8d8a8b1f87f0120480313151514131313131313141610641901304b0c8a8a8a8a8c8b8a8a8c911c45011986601906301284a01fc80020882012c670200810513131415131313131530802201314104413019c6802102008010340f006c1c010300d04 (by decide +kernel))
def w132 : PLift (Win 132) := .up (small_win (by decide) 0x483020884021082020c01000c0208a8a0280a005815006c19020065005c16098a8a8b80601808a809c2708a8b80d83601f47e021313131315141313151313107c1f010340d012c4a0a8a8c8a8a8c8b8a8a8a8a8a81184401946401204801244901f87f02048101286601fc80031313131314151313151314151054170198670431713103c1004 (by decide +kernel))
def w131 : PLift (Win 131) := .up (small_win (by decide) 0x482020483020c81020801000c0209b0180600f03b00f43c08d81304b0311446001c0700c83401685d01dc7b01946801445301fc7e01505000a42701a46401f0760111c43010d030017057010ec3601e874010dc31013c4800901c01f47708134440b81ac6301cc6c01a86100f82c00e829008c1800b01f007c1500601000400b012c2800480c00981900540e00d423006c1200d82600841601082f016c4000fc2d010c3201383f01203801bc67015c4a01d06d01f8780818c6001585201c46f02007f01c070011846201485401e47d01b87301a06e00e44701004d00cc4200b83e01045a00c041005c20009c35004c1a00a03a00441700682500341100ac4c00381301108000300f00bc56002c0d003c1400581e00802b00642200a83900882e00b43d0188690141b071010501b017c6501e07c010782401244e010942a01d479010742101605b00c43300701d05 (by decide +kernel))
def w130 : PLift (Win 130) := .up (small_win (by decide) 0x481020082020880020401000c02001c0700340c01f861090400f0a80380e08a8a891a46a098a80902408a8b80dc3708b1ec7c010c430314131510d4350131315161416104812011c460a8c8c8c8a8a8a8a8a8b8a8a8b910840011886201805f01144501f07d01fc7f01186301f47e041313141313131313151560641b0104413018c64021251310300d04 (by decide +kernel))
def w129 : PLift (Win 129) := .up (small_win (by decide) 0x48001fc8102047f020001000c0208a01c07080380c0a0240900581501f46200681800781b005c160c8b80501401a46a0a80902408a8b8a8b8b1e87b011846031413141413131313131314161064190128490c8a8a8a8a8c8b8c8b9114430118c6301846001204801ec7c01f87e01246401f07d0415141513131313151080220431410441301906502102008010340f006c1c010300d04 (by decide +kernel))
def w128 : PLift (Win 128) := .up (small_win (by decide) 0x47f01f88002007e01fc01000c0209c01c070803c0d0a02409005815006c1901f062005c160c8b80501408e891ac6c00982608c8a80ec3b01e47a01144503131313151413131313131313141060180124480a8d8a8a8a8b8a8c8a8a811042018861011c4701e87b01f47d0120630631315131413131316136078200141510300e018c6402120641a020380f04 (by decide +kernel))
def w127 : PLift (Win 127) := .up (small_win (by decide) 0x47e01f47f01fc7d01f801000c0208a01c0700441000581401ec6000481100741b09a9068190a8b804c1308a807c1f0891a46a0c8a8a80f03c01e07901104403121705b021310ec3b013131313131313161060180120470a8a8a8a8d8a8a8cab910c410118461017c5e01184601e47a01f07c011c6206415131316131313131516751040120188630254710340e04 (by decide +kernel))
def w126 : PLift (Win 126) := .up (small_win (by decide) 0x47d01f07e01f87c01f401000c02001c0700340c01e85e090400f0a8a8c8d8b8a808c2308c8a8a8a80e43901dc780104410216c5a02131310e03801413151313106c1b0104c130114440a8a8c8c8a8a8b8a8a8a8c9a90fc3d0117c5f01745c010c4301e07901ec7b01106001e47a03151313131413131510741f01310481401806102120601901310300d04 (by decide +kernel))
def w125 : PLift (Win 125) := .up (small_win (by decide) 0x47c01ec7d01f47b01f001000c0208a01c07080380c0a0240900581501e45f00681800781b005c160c8b805014080802008a8a1a46a0a8a80f03c01d877011044031312168590210ec3b0131313131313161064190120470a8a8a8a8c8a8a8dba910c41011806001785d01184601dc7801e87a011c6105316131315131313131084230731410441301846202102008010340f006c1c010300d04 (by decide +kernel))
def w124 : PLift (Win 124) := .up (small_win (by decide) 0x47b01e87c01f07a01ec01000c0209c01c070803c0d0a02409005815006c1901e05f005c160c8b80501408e8919c6800982608a8a80e43901d4760213131314131313131313131314106018011c460a8d8a8a8a8c8c8a8a810840017c5e01104401144501d87701e47901186006313151513131316131078200641510300e01806102120641a020380f04 (by decide +kernel))
def w123 : PLift (Win 123) := .up (small_win (by decide) 0x47a01e47b01ec7901e801000c0208a01c0700441000581401dc5d00481100741b09a9068190a8b804c1308a8a809024080c431019c680e891d075010842061685902151314131313131413141060180118450c8a8a8a8b8a8a8b9a91043f011785e01705b01104401d47601e07801145f043141313141313131515161a06905104012017c600254710340e04 (by decide +kernel))
def w122 : PLift (Win 122) := .up (small_win (by decide) 0x47901e07a01e87801e401000c02001c0700340c01d85b090400f0a8b80481208a8b8a8a8a8c80bc2f080dc3701cc7400fc3f021605702131413161310a42901413106018010c420a8a8c8b8a8a8c8a8a8a8b9a90f43b011705c01685901044101d07501dc7701085d01d476031413131315131314151610441301745e021251310300d04 (by decide +kernel))
def w121 : PLift (Win 121) := .up (small_win (by decide) 0x47801dc7901e47701e001000c0208a01c07080380c0a0240900581501d45c00681800781b005c160c8b80501408b809024080c4310198670e891c8730108420616458021513141313131413161064190118450b8a8a8a8b8a8a8b9a91043f011745d016c5a01104401cc7401d87601145e04314131314131313141084230731410441301785f02102008010340f006c1c010300d04 (by decide +kernel))
def w120 : PLift (Win 120) := .up (small_win (by decide) 0x47701d87801e07601dc01000c02089c90300c00ac2a00d43100b82c00fc38080e03400cc3000bc2d00b02b08a89c0f03b09c8c060180150530148500981244501384b011440014c5101404c09815c5608b8b8a8a08421081886001b86d08e81cc6f01745a0194630da1d4740120902401c873011ac7001605c018464081685b01a46b01c47201c071008c2302141231785f0251516150441101044201204f010844012c55010c46011048020340d00f83f00e43c00c03700ec3d00a83300d83a00f43e01314153210982704 (by decide +kernel))
def w119 : PLift (Win 119) := .up (small_win (by decide) 0x47601d47701dc7501d801000c0208a01c0700441000581401cc5a00481100741b09a9068190a8b804c1308b808822080bc2f018c640e891c0710100400615c56021513141313131414141060180110430b8a8a8a8b8a8a8b9a90fc3d0116c5b01645801084201c47201d074010c5c043141313141313131414167510401201705d0254710340e04 (by decide +kernel))
def w118 : PLift (Win 118) := .up (small_win (by decide) 0x47501d07601d87401d401000c02001c0700340c01c858090400f0a8b80481208a8a8b8b8c8a8c80d43501bc7000f43d021545402131410cc33014141314131060180104400a8a8c8c8b8b8a8a8a8b9a90ec390116459015c5600fc3f01c07101cc7301005a01c4720314131313141415151610441301685b021251310300d04 (by decide +kernel))
def w117 : PLift (Win 117) := .up (small_win (by decide) 0x47401cc7501d47301d001000c0208a01c07080380c0a0240900581501c45900681800781b005c160c8040100180610a80902408b8b8a8b8a1b86f0100400214141314241313131416151050140110430cda8a8b8b8c8b90f83c011685a01605701084201bc7001c872010c5b01c0710415141413131530802201314104413016c5c02102008010340f006c1c010300d04 (by decide +kernel))
def w116 : PLift (Win 116) := .up (small_win (by decide) 0x47301c87401d07201cc01000c02098b98d890401000c43001003d00b42700e83601043e00e43700c831098eae05415010c4201204501444a011844015c4e012c4701104308a8b8c9164580abab0882201b46c01ac6901906001a0650a1b86d018c5d01b06a0981c4700361425160741d016c5c01886601745f017861019c6f01705e017c63025205816015857013050014c55010849011244d013851014854015456013621114460142326120180600b02d00fc4100d83900942a010c0330510e03a0210a02904 (by decide +kernel))
def w115 : PLift (Win 115) := .up (small_win (by decide) 0x47201c47301cc7101c801000c0208a01c0700441000581401bc5700481100741b09a9068190a8b804c1308a8a8c8a8d1b06d021250e83a013141313131313141060180108410a8a8a8cac8a8a8b90f43b011605801585500fc3f01004001b46e01c07001045901b86f041313151513131313161510401201645a0254710340e04 (by decide +kernel))
def w114 : PLift (Win 114) := .up (small_win (by decide) 0x47101c07201c87001c401000c02001c0700340c01b855090400f0a8b80481208a8a8c8a8c8a8a80cc3301ac6c00ec3b021485102131310c8320131513141310601800fc3e0a8a8c8c8a8c8a8a8c9a90e437011585601505300f43d01b06d01bc6f00f85701b46e031513131513151516104413015c58021251310300d04 (by decide +kernel))
def w113 : PLift (Win 113) := .up (small_win (by decide) 0x47001bc7101c46f01c001000c0208d02c0b00a4280809c2400b42b090c02d00e8340e9890c8310a980f43c08b9b06018014450013c4d0120440130490a14851011c4101404e098d989c0781e01846001605601b0670e819863016858081ac690b8e81b86d041b46e02606c1b01785f01a86c015c5d019468018064011585901a06a01745e0461425260380e00fc4001184a010443010845012c53010042010c470230f03d0161315018060120942600dc3900a02e00cc3600bc3300d83800d4370210882304 (by decide +kernel))
def w112 : PLift (Win 112) := .up (small_win (by decide) 0x46f01b87001c06e01bc01000c02080942408e8a8c02c0b00f43c00c42b00d83200d02f00ec3900c02900e43600f03a00bc260890fc3e00401002111845013c4d08d8128460160550a8d8148510d80681a016c5a01805d01ac6301785c0194600d8d8c91b46c0120882201a86b017c640118c6601986801645f05131411745e0241313112c4c012054150811c49010843013450011144a014c5706232510c83300300c009c2800b03100a02a00cc3f00ac3000b43500a82e00a42c02109025054 (by decide +kernel))
def w111 : PLift (Win 111) := .up (small_win (by decide) 0x46e01b46f01bc6d01b801000c0208a01c0700441000581401ac5400481100741b09a9068190a803c0f08e8b8a8a80a4290a98b18863021313131313131413131270701c0104c1309c8c8a8a8a8d11c4600ec390115455014c5200f83e00f43d01a46a01b06c00fc560261313131515351617c60051040120158570254710340e04 (by decide +kernel))
def w110 : PLift (Win 110) := .up (small_win (by decide) 0x46d01b06e01b86c01b401000c02001c0700340c01a852090400f0a8b80481208a8a8b8a8b8a8a80c431019c6800e4390213c4e02131317141313141310601800f43c0a8a8c8c8c8b8a8c9a90dc350114c5301445000ec3b01a06901ac6b00f05401a46a0315131415151516104413015055021251310300d04 (by decide +kernel))
def w109 : PLift (Win 109) := .up (small_win (by decide) 0x46c01ac6d01b46b01b001000c0200200800882100b02800942300d82f080bc2b00a827009824008c2208a89c0cc3208e8a8c0501401384d01083c011c4301144001304a01043a01284701344b010037089c8d0681a0814c510b8a0741d018c62018861081a0650c81785c0c91a86901241319867021745e012054150148530817c60015c5901846601685d061315110c4400340d00e03900f44200e43b01105000f04100f84600ec3f00e83d020240900d43600c033009c2e00c83400842a00b43100d0350131410902504 (by decide +kernel))
def w108 : PLift (Win 108) := .up (small_win (by decide) 0x46b01a86c01b06a01ac01000c020a90340d00902300bc2a009c2500ac2800d42f00a0260c8a8b9d8a05014011043f00e43805110c40091003b013c4b00ec3a091144408144500ab9b0781e019464018c6101705801805d0a19865016c550190620981a46803624153605c17014c5401685e015457015859017c67015056015c5b02314051041241502c0b00f43e01620e03c08c1284d01104606120200800d03500cc3400b831008c2b00c03200a42e06161510842204 (by decide +kernel))
def w107 : PLift (Win 107) := .up (small_win (by decide) 0x46a01a46b01ac6901a801000c0208901c0700902300a42700e03200b42a00d831080c02e0d89c0b82d089ac0481201044008d81184201404d0120460108410a1284908c8d8c0681a019464019062017857018c60016c5101885e09b1a0670119c68015150741d0148530150560211746101605b018466014c5501585a01445205213054150110450504c1300f83f011447020fc43080ec3d01304f0412351314130280a00a02900d43700c43400a82f0108c2600cc350610842204 (by decide +kernel))
def w106 : PLift (Win 106) := .up (small_win (by decide) 0x46901a06a01a86801a401000c0200280a00842000942300c02a00a02500d42e080ac290ba98c80b82d09dae8a8a05c1701244801103f012046010037011c440128490064190116457014851017c5c081404b019461015053098b8a8c8b819c660719867042116059021410340d0171304d0d81705e0214455018063012c4c0321402008011044300e03901144a010f84100e83c0108470401c070150c83300bc3100902c010802400b02f071410982704 (by decide +kernel))
def w105 : PLift (Win 105) := .up (small_win (by decide) 0x468019c6901a46701a001000c0209d8b9c8d0401000dc3600c02c00d43300d03100ac2300d83400cc2f090481200e83900f83c01244301043e01384708110420ba98c811c460989c8b890781e01705b08b8198630a8160560a818460008020019466014857016c5e018062017c61013c5401218c64042115c58031310380e012c4c01204a00f445010e43d011448072410fc400141401806009426009c2900b83200a82d030902500bc350098280210842204 (by decide +kernel))
def w104 : PLift (Win 104) := .up (small_win (by decide) 0x46701986801a066019c01000c020a902409008c2200ac27009824009c2500c42c0d8b8c9a03c0f010f43b00d4340510fc3c090f037012c4700dc36091044008c8c9d8c0641901886101845f016c5401805d01604e017c5b09b194640119065015150701c013c500144530211685e015458017863014052014c570231304d04124150401000e43a02610d03809c11c4a01004206420280a00c031008828010a02b00b02e06142510802104 (by decide +kernel))
def w103 : PLift (Win 103) := .up (small_win (by decide) 0x466019467019c65019801000c020890280a008c2200c82d009c2500902300e034080d03100b02a0b9b8b90c4300a804c1308c81304a0d8c0541501204708b811041013c4d01244808b8a8c0681a018460015850081745a01805e016c5609819063025161606c1b014853015c5c014c55016862015057014140510160441100fc40011849010e43e01284e0104430108440703c0f00dc3800cc3500a02e010882600bc32014714141610802104 (by decide +kernel))
def w102 : PLift (Win 102) := .up (small_win (by decide) 0x465019066019864019401000c02001c0700340c01884c090400f0a8b8d8a8b8c8c80a42908b17c6000d435031413161415141510501400e4380b8c8b8a8b8a8a8a8b90d032011344d012c4a00dc37018061018c6300e04e0184620413131314131410681c010441301384f021261310300d04 (by decide +kernel))
def w101 : PLift (Win 101) := .up (small_win (by decide) 0x464018c65019463019001000c0208d8b8c8d0340d00d03300b42900c83000c42e00a02000cc3100c02c0d03c0f00ec3a080e836011c4401043f091284800f83d098b810c420a80541501344c01805b01485001384d017c5c0118861015c550c989c8b91785d0118462031645a0064190144520158580114c570112c4f016c5e0705c1701244a01084500e440080d837011447012049011004105160dc38014140180600882300902600ac2f009c2a030842200b032008c250210781f04 (by decide +kernel))
def w100 : PLift (Win 100) := .up (small_win (by decide) 0x463018864019062018c01000c0200280a007c1e00a82500882000982300c02a008c210c8a8b8d9d8b8c9d05415011c4601003c01144301104100ec33011844010c3f0d05c170815c550b06419014c52016457011444f0913449017c5c015053091846001180610232525210501401284b0b815858021305001685d01244a054240240900d43600dc3900f84200e83d030d03500fc4500d838021201c0700bc3000b82f00a42c00782600ac2d009029061610842204 (by decide +kernel))
def w99 : PLift (Win 99) := .up (small_win (by decide) 0x462018463018c61018801000c0200200800801f00bc2a00902200a42600c82d0d80ac290b89a0a027003c0f00e037080d83301184400fc3a011041011c450a8b8a8c81204709c89060180812c490160570b0641901745c081505101705a014c4c0981805f02511685b0150681a01344e014455013850013c5201585e026121244a012360280a010f84000d03501044600e83d01084800dc39020240900c43200b02f007c2800b830009c2c031317108c2404 (by decide +kernel))
def w98 : PLift (Win 98) := .up (small_win (by decide) 0x461018062018860018401000c0209d8b9c8d0481200d03300b42900c83000c42e00a02000cc3100c02c090501400dc3600e03700f43a01204000ec3901083d0d8d9c890641901304b0815050016857014c51081745b098c8154540817c5e06205c1701705d014455014112c4e015858016c5c03148530320340d011c4800f0410110043010c4500d83c05131410e83b014140180600882300902600ac2f009c2a030842200b032008c250210781f04 (by decide +kernel))
def w97 : PLift (Win 97) := .up (small_win (by decide) 0x460017c6101845f018001000c0208d01806009825080902100d03200b42800c82f00d4330a8b80b82d00280a0ac8903c0f00e037081003c01184300fc3d0812447098ca104400980581601304b01444e017054013c4d0158510d8d8c91785d0120741d016c5c0140550115057015c59012850051314260541501204900f44101410dc3a010844011c48010f83f052160300c010b02e00882300bc3400a02b00c03600942702307c2004 (by decide +kernel))
def w96 : PLift (Win 96) := .up (small_win (by decide) 0x45f01786001805e017c01000c020d90300c00842000982400d42f00a82700cc2e080b42b0d89a0ac2a08c8904c13080e036011c460810c3f00f43a0108400d9b8a8c06018016859013c4901585301605601645701504f09a1745c015162606419012c4c01405501304e014c5b0134500151244a0110041003c0f00dc3801411044400e43b00f842021513141301c0700942600c83400b831009c2c010802300c0320610781f04 (by decide +kernel))
def w95 : PLift (Win 95) := .up (small_win (by decide) 0x45e01745f017c5d017801000c0200200800781d00b428008820009c2400c02b0d80a4270b89a09825003c0f00d835080d03101104200f43801083f0114430a8b8a8c81184509c890601808124470158550b06419016c5a081484f01685801444a01705b01160590150681a012c4c013c5301304e01345001505c0261211c48012360280a010f03e00c83300fc4400e03b01004600d437020240900bc3000a82d00742600b02e00942a03131710842204 (by decide +kernel))
def w94 : PLift (Win 94) := .up (small_win (by decide) 0x45d01705e01785c017401000c02089d0842000300c0a80401000902300a42600d02c009c2500b8290d8d8c0541500d835080f83a01104100f43b0811c45098c80fc3e08e8a8a06c1b016859015450016457014448016055016c5a0120701c04048120161244a01304e01585b013c52012c4d014c58020441101184700ec3f01410d438010042011446010f03d00380e00cc3400a02d010b02f00bc31008828051314161230781f04 (by decide +kernel))
def w93 : PLift (Win 93) := .up (small_win (by decide) 0x45c016c5d01745b017001000c020890180600801f00ac26008c21009022009c2400c42b0c8a8b8d0340d00cc3200f83a08b81104100e43700d033080f43c08d9eda8a0681a01645801504f016056014047015c54016859012340601801612049012c4d01545a01385101284c014857021205816010c4400f03e010ec3f00d438010c834021520e83b0410380e00bc3000a82d007c2700b02e00942a06161530741e04 (by decide +kernel))
def w92 : PLift (Win 92) := .up (small_win (by decide) 0x45b01685c01705a016c01000c0208901c07007c1e00902200cc2d00a02500c42c080ac290d89d0a42808d8d0441101104300fc3a010c4100f03401083f0891184509c890681a0812447016057081505001384b014c51016458031445200601801204901411485501284c013c53062413150481200d43601004600e43c00dc3900d83800ec4002151314130280a008c2400c03200b02f00942a010782100b8300610701d04 (by decide +kernel))
def w91 : PLift (Win 91) := .up (small_win (by decide) 0x45a01645b016c59016801000c020890180600781d080982200b029009423080bc2d098c809c2600240900c43000f03700d03200e03501083c00d4330c9a9b80f83d0040100120470811843015854013c4a015051015c550a8b8a8c9160570125605014011385001104501445601284d014858011c490204c1301044201004100ec3e00c03800f43f00d83b0616350380e00b82f008c2701410742000a02a00b42e02090250606c1c04 (by decide +kernel))
def w90 : PLift (Win 90) := .up (small_win (by decide) 0x45901605a016858016401000c0208901806007c1e0809c2300b42a009824080c02e098c90a0270980300c00cc3200e035010c3b00d83400f4380d9d91003f0be8a8a0641901585501444c015453013444015051015c56006c1b04214054150161144601204a014857012c4e011c49013c54020501401084300dc3c010ec3e00f84000c437052324160340d00bc3000902801410782100a42b00b82f0209426050701d04 (by decide +kernel))
def w89 : PLift (Win 89) := .up (small_win (by decide) 0x458015c59016457016001000c0208d8b8a8c0280a00bc2e00901e00ac2800b42b00b82c00a424090300c00c831080e83601003d00e4370810c41098c80ec3a0c805014011845012c4801584e01244701404b0d8d814c52006c1b01545601284f011385101445301104a051314160541501084300dc3b01410c43400f03e010442010e039016160401000802100942a00842300a030008825016210701d04 (by decide +kernel))
def w88 : PLift (Win 88) := .up (small_win (by decide) 0x457015858016056015c01000c020890180600741c080942100ac28009022080b82c098c80982500240900c02f00ec3600cc3100dc3401043b00d0320c8a8b80f43c09eda8a05c17015053013c4a014c51012c4201484f015454012340541501610c4401184801405501244c011447013452020501401004100fc4000e83d00bc3700f03e00d43a0616150441100b42e00882601410701f009c2900b02d0508c24060681b04 (by decide +kernel))
def w87 : PLift (Win 87) := .up (small_win (by decide) 0x456015457015c55015801000c02001405006819080881e00a02500841f080ac29098c808c2200200800b42c00e03300c02e00d03100f83800c42f0c9a9b80e839003c0f011043081083f014850012c4601404d014c510a8b8a8c8150530521604812011284c010041013452011849013854010c45020441100f43e00f03d00dc3a00b03400e43b00c83706362502c0b00a82b007c2301410641c00902600a42a050802104 (by decide +kernel))
def w86 : PLift (Win 86) := .up (small_win (by decide) 0x455015056015854015401000c02089e90340d008c22090ac2800e0320e80b82c00942408c9d98b0ec3a005c17011043081083f081304900fc3d081444f098a8a8c914c520120701c01405100e43e0110c4601244b00f0400216162121004104714120280a010d43700a42a00b42f00c835020882600c43402161230781f04 (by decide +kernel))
def w85 : PLift (Win 85) := .up (small_win (by decide) 0x454014c55015453015001000c0208a8c8c0280a00ac2a00881900a42600a02300a828090300c00b82d080d83200f03900d433080fc3d098c90dc3609804812010841011c4401484a0114430130470d8d813c4e00601801445201184b011284d01344f010046051314260441100f83f00cc3701410b43000e03a00f43e040d0350531501405010942700681b009c2c00741f00701e007c2200902900641a04 (by decide +kernel))
def w84 : PLift (Win 84) := .up (small_win (by decide) 0x453014854015052014c01000c02001405006418006819007c1c00a82200741b00901f0dad809c260ae8a8a0481200f43c00e03300f03a00d02b00ec38090501401003f081204401384b011c45081444f098c812448005c1701405101144901410fc4201284c013c5004118470123402c0b0160b02d00bc3100e43e00c83500b83000d83b020280a00a42a007823010882500942700601e05131420701d04 (by decide +kernel))
def w83 : PLift (Win 83) := .up (small_win (by decide) 0x452014453014c51014801000c0208d8a01c0700982500c42e00901e00b42900c82f00b02a080dc3500a027098a8a0d43408904c1301084100e83800f83b013846081184300f03a0c8a8c91404f0120681a01344e01144901284c01044400e43d00e03c01244b051315321726152120a82b002409010b830007c2000a42d010942800842300bc360240701d04 (by decide +kernel))
def w82 : PLift (Win 82) := .up (small_win (by decide) 0x451014052014850014401000c0208d8a01c0700942400c02d008c1d00b02800c42e00ac29080d834009c26098d89b0501400e03700f03a011c41081344901003d00e4380e9b8b8d813c4e0420581601304d00f44201204a012c4c00dc3b010ec3e010c4504241410f83f016152120a42a002409010b42f00781f00a02c010902700802200b83502406c1c04 (by decide +kernel))
def w81 : PLift (Win 81) := .up (small_win (by decide) 0x450013c5101444f014001000c0208d89ab0401000a829008c1f00a02600ac2a0a80dc3400c42f098c8a8a890541508a8120460805816081304a00fc3e098b8a8c91384d01206c1b012c4c011047011c4900e84007124104420131610bc300160180600842200c83700942700a42c00802100882400b4330210741e04 (by decide +kernel))
def w80 : PLift (Win 80) := .up (small_win (by decide) 0x44f01385001404e013c01000c0208d8b8c8d0300c00c43000a82600bc2d00b82b00941d00c02e00b42909a0d0330890481200fc3e00dc3500ec38012c430810c4000e4370c8a8c91344c0120641901284b010846011c4900f84100d83a00d439011848051315321720cc340641401806007c2000842300a02c009027030781f00a42f00802202106c1c04 (by decide +kernel))
def w79 : PLift (Win 79) := .up (small_win (by decide) 0x44e01344f013c4d013801000c0208d02409008821080801d00c02e00a42400b82b00c42f0a8b8a8c89ab04812080dc3500e438012843081043e00f43b0b8b8b8db1304b0120641901244a00d83c01144701104600ec3f0110042041460fc4001260cc340321601806010a02a00781f00ac3000902700b03200842302106c1c04 (by decide +kernel))
def w78 : PLift (Win 78) := .up (small_win (by decide) 0x44d01304e01384c013401000c02001c07006c1a007c1d00a824080c02c008c20089e8b8b8d9d9b8b8e05c17011c46011844080dc3301104100fc3901204709812c4a051284b024542402c0b00d436011084500e83c01144900d03500d83800f84302120240900bc3000802500ac2d00b82f00681e010782100982804241410842204 (by decide +kernel))
def w77 : PLift (Win 77) := .up (small_win (by decide) 0x44c012c4d01344b013001000c020890200800741c00a02300801e00902100b82800841f0c8a8b9d989d05014081003e0b0581600f03b010840010e838090d83201204500f43c0812849021244a02325252103c0f00cc340b80fc41020d439010c460502c0b010bc3100b02d009c2a00702400a42b00882700ac2c00280a0361510681b04 (by decide +kernel))
def w76 : PLift (Win 76) := .up (small_win (by decide) 0x44b01284c01304a012c01000c02089b0701b08902c0b00a428080942200c02e008c1d00b42a00c42f00a8290890441100d43400e83801244300f83b011c42081043f0d89c0fc3e0151314130501400e43a01184801084500ec40010d037011046061715123402409010b830007c20010a02b00842300b03100741e031230641a04 (by decide +kernel))
def w75 : PLift (Win 75) := .up (small_win (by decide) 0x44a01244b012c49012801000c02001405006c1a0068190808c200e80c02e098a8a8d89ce03c0f00d033080f03901104200dc3101043e0114430a8d90f83d089a120470111c480140581600ec3c010846070e83b00d838011004400c83500e43a0320401000bc3000802300982800641d0909c290416131370781f04 (by decide +kernel))
def w74 : PLift (Win 74) := .up (small_win (by decide) 0x44901204a012848012401000c020806418001c07008c22080701a0c8a0240900b42c009c25080b02800841e0c9b0340d080ec390b9b0441101003f00d42f081144200fc3d0db11c460120581601410c834051425240401000c03100c43300e841062320982700280a006c1c01310a02b00741f0088260210601904 (by decide +kernel))
def w73 : PLift (Win 73) := .up (small_win (by decide) 0x448011c49012447012001000c0208d8b9c8d0380e00b82d009c2300b02a00ac2800881a00b42b00a826090401000c43000c83100dc3401103b00d43300f0370a8a8b8a8d9118450127103c0f010843040fc4100c036010f84000e83d010442040e039014140180600701d0078200094290084240306c1c00982c00741f0210601904 (by decide +kernel))
def w72 : PLift (Win 72) := .up (small_win (by decide) 0x447011848012046011c01000c0208d8b80882100200800b02b00ac2900a02400841900a827009820098903c0f00c43000d83401143f00e837010c3e080f43b0d89c0ec3a0151314130481200d43601084400f84100dc3c010c03301004206151410942600280a0160681b00741f009028007c2200802300701e009c2d02505c1804 (by decide +kernel))
def w71 : PLift (Win 71) := .up (small_win (by decide) 0x446011447011c45011801000c02001c07080741b0c0280a00a02700801e00841f00681700a428009824006c1609890300c00b82d00cc3101083c00dc3401003b080e8380dc980e0370911043012351314130380e00c83300fc4100ec3e00d039010b43000f43f0616020080094260109c2a005c1900641c007823005818051310701d04 (by decide +kernel))
def w70 : PLift (Win 70) := .up (small_win (by decide) 0x445011046011844011401000c020d90300c006819007c1d00b828008c2000b02708098240d89a0902308c8904c13080c42f01003f080f03800d83300ec3909810c420054150610843010e43a003c0f00c03101410e83d00c83400dc3b021513141301c0700781f00ac2d009c2a008025010641c00a42b06105c1804 (by decide +kernel))
def w69 : PLift (Win 69) := .up (small_win (by decide) 0x444010c45011443011001000c0208d0240900781d080701900b02a00942000a82700b42b0a9b8a8c890441100c02f00fc3a00d03200e43601083d0d80ec390ba980e03700581601044200f03f00bc3800f84000dc3c0100410050140632710cc340321601806010902600681b009c2c00802300a02e00741f02105c1804 (by decide +kernel))
def w68 : PLift (Win 68) := .up (small_win (by decide) 0x443010844011042010c01000c0208902008006017009c2200701a00841e00a8250d808c210ba980801f08d8e03c0f00f83d00d432080f03700c02c00ec3900e838098104400271504411010f43f00cc34010e03b00b02e00b83100d83c00ac2d00c83300401000a42a009027005c20009828007c240313471610541604 (by decide +kernel))
def w67 : PLift (Win 67) := .up (small_win (by decide) 0x442010443010c41010801000c02001c070806c190c0280a00982500781c007c1d006015009c2600902200641409890300c00b02b00c42f01003a00d43200f839080e0360dc980d8350251314130380e00c03100f43f00e43c00c837010ac2e00ec3d061602008008c240109428005417005c1a007021005016051310681b04 (by decide +kernel))
def w66 : PLift (Win 66) := .up (small_win (by decide) 0x441010042010840010401000c02001405005815009420006818007c1c00a0230d80841f0b89b0781d0a9ae80cc3200481208a0f03b080c42e00e83800c82d0980fc3e0461303c0f00d43600bc3100b83000dc3d00c03300a42a00b42f00d0350140300c009c2800882500541e00902600742203131740641a04 (by decide +kernel))
def w65 : PLift (Win 65) := .up (small_win (by decide) 0x44000fc4101043f010001000c02001405005815009420006818007c1c00a0230d80841f0b89b0781d002c0b08a80e4370d80c831003c0f00ec3a00e83800cc2d09a0f83d005014010f43e021350340d010dc3900b82f00e03c010a42c00c032060300c009c2800882500541e00902600742203131740641a04 (by decide +kernel))
def w64 : PLift (Win 64) := .up (small_win (by decide) 0x43f00f84001003e00fc01000c020b80240900601700741a00a020006c1900881d0d9d8094240890401000c02f080b42900f03900d83400c430098b9c80f43c0216420d436002c0b010cc3500a82b00bc3200dc3d00b02e020280a009c280070210108023008c2500581c05131420681b04 (by decide +kernel))
def w63 : PLift (Win 63) := .up (small_win (by decide) 0x43e00f43f00fc3d00f801000c02090681900240900902300801c008c2100881f006c13090380e009c2600e83500b02a00a0270b80dc3400bc2d0e80c02f090f03b0120441100e43a00ac31020982908d0d43707141310a82b021251201405005416025050150107c2200601a008425004c1404 (by decide +kernel))
def w62 : PLift (Win 62) := .up (small_win (by decide) 0x43d00f03e00f83c00f401000c0200140500541400901f00641700781b009c220d80801e0b89b0741c0be8a8a0441100e83900d43000e43700c42800e03500ec3a004c13042140340d0160a42a00b02e00d83b00bc3200ac2d00cc38020300c00982700842400501d008c2500702103131740601904 (by decide +kernel))
def w61 : PLift (Win 61) := .up (small_win (by decide) 0x43c00ec3d00f43b00f001000c02001405005013008c1e00601600741a0098210d807c1d0b89b0701b002c0b08a80dc350d80c02f003c0f00e43800e03600c42b00e839004411021350340d010d43700b02d00d83a0109c2a00b830060300c009426008023004c1c008824006c20031317405c1804 (by decide +kernel))
def w60 : PLift (Win 60) := .up (small_win (by decide) 0x43b00e83c00f03a00ec01000c0208b8d02008009023008c2100801c00881f006c13090280a009c2600c82d080e43600ac290c8b8a0401000d03300d43400481200e03900bc3200cc3500982b010b02e06421510a42a0214101405010701e0050150210742000601a008425004c1404 (by decide +kernel))
def w59 : PLift (Win 59) := .up (small_win (by decide) 0x43a00e43b00ec3900e801000c02090601700240900882100781a00841f00801d006411090380e00942400e03300a8280098250b80d43200b42b0e80b82d00401000dc3800a42f020902708d0cc3507141310a029021251201405004c14025048130107420005818007c2300441204 (by decide +kernel))
def w58 : PLift (Win 58) := .up (small_win (by decide) 0x43900e03a00e83800e401000c0208b8d02008008c22008820007c1b00841e006812090280a00982500d03000ac2900b02a00dc33080bc2d08ce80c02f00441100d83700942c010b83100c83404141310a82b03141014050106c1d004c140210701f005c1900802400481304 (by decide +kernel))
def w57 : PLift (Win 57) := .up (small_win (by decide) 0x43800dc3900e43700e001000c02080541400200800781d090701a006c180058100d808c2108ab0300c009424080b42900cc3000b02a080d834098c80b82d003c0f00d43600a82e01410902700bc3100d035010ac2c040882301601405004813005c1c004c1500682200501700441200401104 (by decide +kernel))
def w56 : PLift (Win 56) := .up (small_win (by decide) 0x43700d83800e03600dc01000c0200140500481100841c005814006c1800901f0d80741b0b89b06819002c0b00c43000b02900c02e00a425020bc2d0a90d43401303c0f010cc35030340d009c2800a02a00b432009827020300c008c2400782100441a00802200641e03131740541604 (by decide +kernel))
def w55 : PLift (Win 55) := .up (small_win (by decide) 0x43600d43700dc3500d801000c0200140500481100741908b808c20006016004c12080701b0a0942408d0380e00cc3200b02500c83000c42e00d033012350300c00a42a00a82b00bc3407109026013402008008823006c1d010681e0050170104413021520641a04 (by decide +kernel))
def w54 : PLift (Win 54) := .up (small_win (by decide) 0x43500d03600d83400d401000c0208b8d0200800882100841f00781a00801d006411090280a00942400b42900a02600a42700cc2e0d8b80c02f00401000c83300902a010a82d00b8300614109c280214101405010681c00481302106c1e005818007c2300441204 (by decide +kernel))
def w53 : PLift (Win 53) := .up (small_win (by decide) 0x43400cc3500d43300d001000c0209b8a0200800701b005810006c190068170c0280a008821080841e009c2500c82d00ac2800c02c0ea0a829010c4320142602c0b007c200141410802300b02e00781f002409004813005c1a005016004c1500601d0120401104 (by decide +kernel))
def w52 : PLift (Win 52) := .up (small_win (by decide) 0x43300c83400d03200cc01000c0208d9bab9e03c0f00a82900a4270806816009c2400881c080bc2d00b02b004010090c4300124120b42e014243401806006019010942800741f00a02c005c1800641b0084260210501504 (by decide +kernel))
def w51 : PLift (Win 51) := .up (small_win (by decide) 0x43200c43300cc3100c801000c0208d89ab0340d008420006816007c1d0088210a80b82b00a026098c8a8a80c02f004812073164098270160180600601900a42e00701e008023005c1800641b00902a0210501504 (by decide +kernel))
def w50 : PLift (Win 50) := .up (small_win (by decide) 0x43100c03200c83000c401000c0208d89ab0340d00801f00641500781c0084200a80b42a009c25098c8a8a80bc2e0631640942601601806005c1800a02d006c1d007c2200581700601a008c2902104c1404 (by decide +kernel))
def w49 : PLift (Win 49) := .up (small_win (by decide) 0x43000bc3100c42f00c001000c020a90240900581500ac2200781a080881f006818005c1609d8ea980b82d02404010010a82c00a02900541b0107420008c250136240280a01084230315204c14054 (by decide +kernel))
def w48 : PLift (Win 48) := .up (small_win (by decide) 0x42f00b83000c02e00bc01000c020a98c9d890300c008821005c1500ac2600781b0060160d807c1d098ea0b42c0120401000a82b00501a008424007020009427010581801509c28032106c1c020481304 (by decide +kernel))
def w47 : PLift (Win 47) := .up (small_win (by decide) 0x42e00b42f00bc2d00b801000c0208901806005414007019009820006417080a4270e98907c1e0c980b02b024120380e010a02a009025010340d0088230050180510601a052120681b040481304 (by decide +kernel))
def w46 : PLift (Win 46) := .up (small_win (by decide) 0x42d00b02e00b82c00b401000c0208b8901c0700601708054130802008006c1a00801e00a42508094230ca8908c22090ac2a01303c0f080902600a029005c1d008424070340d010501600781f01260441204 (by decide +kernel))
def w45 : PLift (Win 45) := .up (small_win (by decide) 0x42c00ac2d00b42b00b001000c02090441000240900681900541208098230064170808820090280a080a8280b9b809c26003c0f00a42a00942700581c008424042430802102301806010741f004c140210401104 (by decide +kernel))
def w44 : PLift (Win 44) := .up (small_win (by decide) 0x42b00a82c00b02a00ac01000c0200200800400f004c1100601400441000280a0107c1d09090210809c250b8a8d80a42805202409009827005c1c0103c120084230094260170180600581701078200210481304 (by decide +kernel))
def w43 : PLift (Win 43) := .up (small_win (by decide) 0x42a00a42b00ac2900a801000c0209a020080106417090741a0d8a8c0340d09088200098250a80a0270260380e0084220108c2600681c004c160216212610441204 (by decide +kernel))
def w42 : PLift (Win 42) := .up (small_win (by decide) 0x42900a02a00a82800a401000c02080400f00240908048100e02c0b008c2200801d00641301088200a809c2602098270213501c070107c21005c1800842500681c01018060103c110050150210441204 (by decide +kernel))
def w41 : PLift (Win 41) := .up (small_win (by decide) 0x428009c2900a42700a001000c0208d8a8a02c0b010641709054120809022098c9098250120380e010601a02108021001806005015005818006c1f004c140210401104 (by decide +kernel))
def w40 : PLift (Win 40) := .up (small_win (by decide) 0x42700982800a026009c01000c020a90280a004811008c1c00541300641600801b005814004c120806c1a080942403202c0b00882300681e007c21007820004417051402008010741f0315103c1004 (by decide +kernel))
def w39 : PLift (Win 39) := .up (small_win (by decide) 0x426009427009c25009801000c0208a018060105c150906c1800501300200800842000801e007419008821002c0b09090230153216024090058170107c22010441400601a06303c1004 (by decide +kernel))
def w38 : PLift (Win 38) := .up (small_win (by decide) 0x425009026009824009401000c020ab0280a004c12080480f00601600841d0806c1900541408d808c2204202409008021007c2000701e00441804020080103810031610401104 (by decide +kernel))
def w37 : PLift (Win 37) := .up (small_win (by decide) 0x424008c25009423009001000c0208b8c02409006c1a00500d0064160d80801e0c90882101202c0b0105c1900781f014014050140380f00441300401200601d00340e04 (by decide +kernel))
def w36 : PLift (Win 36) := .up (small_win (by decide) 0x423008824009022008c01000c0208902008004410005413007c1a0048110e8a0280a08060160a8084200208021002c0b005c1800641b0104014006c1e021610380f04 (by decide +kernel))
def w35 : PLift (Win 35) := .up (small_win (by decide) 0x422008423008c21008801000c02001405004811080400d080781b0060160d89ac80801f0207c2000280a00240900741e00681c00541900701d0018060205017080441300380f04 (by decide +kernel))
def w34 : PLift (Win 34) := .up (small_win (by decide) 0x421008022008820008401000c0208d8901c070058150804c0f00781b006818005c160807c1e00300c010541703170240900441200481400641f0040110240340e04 (by decide +kernel))
def w33 : PLift (Win 33) := .up (small_win (by decide) 0x420007c2100841f008001000c0209c8a020080054140a0280a006418006016004c0e080781c006c1a02130701d001806003c10005017004012005c1b090441300380f04 (by decide +kernel))
def w32 : PLift (Win 32) := .up (small_win (by decide) 0x41f00782000801e007c01000c0200180600240b08e0340e00681a0905c140048090060160064180131206c1b010541700380f020581900200a002c11001c08054 (by decide +kernel))
def w31 : PLift (Win 31) := .up (small_win (by decide) 0x41e00741f007c1d007801000c0200180600200900380e005c1500280b006c1a00581100681800440700641600701b01304c13015230240a00340f00601c001c08004819054 (by decide +kernel))
def w30 : PLift (Win 30) := .up (small_win (by decide) 0x41d00701e00781c007401000c020020080044100803c0c005814006c180d80601702125105015001806005c190204c16080401200340e054 (by decide +kernel))
def w29 : PLift (Win 29) := .up (small_win (by decide) 0x41c006c1d00741b007001000c02080380e00240a010340d005c160803c0c0802c0600581400480f0064180068190044110304c15001c0800301000140500401a00180704 (by decide +kernel))
def w28 : PLift (Win 28) := .up (small_win (by decide) 0x41b00681c00701a006c01000c0200180608e0240a00581600380700501200480d0054140131205c17012304413001c08003010054 (by decide +kernel))
def w27 : PLift (Win 27) := .up (small_win (by decide) 0x41a00641b006c19006801000c02002009004010010180600541400340700480f00440d005012005c1608060180203c1100240a004c1700300e001c08003813054 (by decide +kernel))
def w26 : PLift (Win 26) := .up (small_win (by decide) 0x41900601a006818006401000c02001405080440e0054130a9e905c16002c0b027203c10001806010381100481400300d04 (by decide +kernel))
def w25 : PLift (Win 25) := .up (small_win (by decide) 0x418005c190064170060010d0180600240800480c002c0900580f0a80280a005416004012030200b08d03c110710300d04 (by decide +kernel))
def w24 : PLift (Win 24) := .up (small_win (by decide) 0x417005818006016005c01000c02001806002c0a090380c0054110803c0e0205015001c0700481401034100040120210280b04 (by decide +kernel))
def w23 : PLift (Win 23) := .up (small_win (by decide) 0x416005417005c15005801000c0200180700340c00280a0d01c080803c0e00481200240500400f01404c13030381000140604 (by decide +kernel))
end LP

namespace LP
/-- The value of a linear polynomial is the constant plus the coefficient times t. -/
structure L where
  c : ℤ
  d : ℤ
  deriving DecidableEq

def L.atT (p : L) (t : ℕ) := p.c + p.d*t
def L.add (p q : L) : L := ⟨p.c+q.c,p.d+q.d⟩
def L.sub (p q : L) : L := ⟨p.c-q.c,p.d-q.d⟩
def L.mul (p : L) (k : ℤ) : L := ⟨p.c*k,p.d*k⟩
def L.endI (p : L) : L := ⟨p.c-1,p.d⟩
def L.next (p : L) : L := ⟨p.c+1,p.d⟩
def oneL : L := ⟨1,0⟩
def leL (p q : L) := decide (p.c ≤ q.c ∧ p.d ≤ q.d)
def ltL (p q : L) := decide (p.c < q.c ∧ p.d ≤ q.d)
def nonnegL (p : L) := decide (0 ≤ p.c ∧ 0 ≤ p.d)

@[simp] lemma at_add (p q : L) (t) : (p.add q).atT t = p.atT t + q.atT t := by
  simp [L.add,L.atT]; ring
@[simp] lemma at_sub (p q : L) (t) : (p.sub q).atT t = p.atT t - q.atT t := by
  simp [L.sub,L.atT]; ring
@[simp] lemma at_mul (p : L) (k : ℤ) (t) : (p.mul k).atT t = p.atT t * k := by
  simp [L.mul,L.atT]; ring
@[simp] lemma at_end (p : L) (t) : p.endI.atT t = p.atT t - 1 := by
  simp [L.endI,L.atT]; ring
@[simp] lemma at_next (p : L) (t) : p.next.atT t = p.atT t + 1 := by
  simp [L.next,L.atT]; ring
@[simp] lemma at_one (t) : oneL.atT t = 1 := by simp [oneL,L.atT]

lemma leL.at {p q} (h : leL p q) (t) : p.atT t ≤ q.atT t := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact add_le_add a (mul_le_mul_of_nonneg_right b (Int.natCast_nonneg t))
lemma ltL.at {p q} (h : ltL p q) (t) : p.atT t < q.atT t := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact add_lt_add_of_lt_of_le a (mul_le_mul_of_nonneg_right b (Int.natCast_nonneg t))
lemma nonnegL.at {p} (h : nonnegL p) (t) : 0 ≤ p.atT t := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact add_nonneg a (mul_nonneg b (Int.natCast_nonneg t))

/-- Arithmetic progression with a linear starting value and length. -/
structure Seq where
  p : L
  s : ℤ
  m : L

def Seq.ev (x : Seq) (t i : ℕ) := x.p.atT t + i*x.s
def Seq.last (x : Seq) := x.p.add (x.m.endI.mul x.s)
def Seq.lo (x : Seq) := if x.s < 0 then x.last else x.p
def Seq.hi (x : Seq) := if x.s < 0 then x.p else x.last
def orderedSeq (x y : Seq) := leL x.hi y.lo
def beforeSeq (x y : Seq) := ltL x.hi y.lo
def slots (m : L) (t i : ℕ) := (i:ℤ) < m.atT t

lemma Seq.bounds {t i} (x : Seq) (h : slots x.m t i) :
    x.lo.atT t ≤ x.ev t i ∧ x.ev t i ≤ x.hi.atT t := by
  have a : (i:ℤ) ≤ x.m.atT t - 1 := by unfold slots at h; omega
  unfold Seq.ev Seq.hi Seq.lo
  split
  · rename_i z
    rw [Seq.last,at_add,at_mul,at_end]
    exact ⟨add_le_add_right (mul_le_mul_of_nonpos_right a z.le) _,
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by omega) z.le)⟩
  · rename_i z
    rw [Seq.last,at_add,at_mul,at_end]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by omega) (le_of_not_gt z)),
      add_le_add_right (mul_le_mul_of_nonneg_right a (le_of_not_gt z)) _⟩

lemma orderedSeq.at {t i j} {x y : Seq} (o : orderedSeq x y)
    (hi : slots x.m t i) (hj : slots y.m t j) : x.ev t i ≤ y.ev t j :=
  (x.bounds hi).2.trans ((leL.at o t).trans (y.bounds hj).1)

def byMod (g : ℤ) (x y : Seq) :=
  decide (g ∣ x.s ∧ g ∣ y.s ∧ g ∣ x.p.d - y.p.d ∧ ¬ g ∣ x.p.c - y.p.c)

def disj (x y : Seq) :=
  beforeSeq x y || beforeSeq y x || byMod 2 x y || byMod 3 x y

lemma beforeSeq.at {t i j} {x y : Seq} (o : beforeSeq x y)
    (hi : slots x.m t i) (hj : slots y.m t j) : x.ev t i < y.ev t j :=
  lt_of_le_of_lt (x.bounds hi).2 (lt_of_lt_of_le (ltL.at o t) (y.bounds hj).1)

lemma byMod.ne {g x y} (h : byMod g x y) (t i j : ℕ) : x.ev t i ≠ y.ev t j := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true h
  intro e
  apply d
  have r : x.p.c - y.p.c = (j:ℤ)*y.s - (i:ℤ)*x.s - (x.p.d-y.p.d)*t := by
    unfold Seq.ev L.atT at e
    linear_combination e
  rw [r]
  exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_right a _))
    (dvd_mul_of_dvd_left c _)

lemma disj.at {t i j} {x y} (h : disj x y)
    (hi : slots x.m t i) (hj : slots y.m t j) : x.ev t i ≠ y.ev t j := by
  simp only [disj,Bool.or_eq_true] at h
  rcases h with ((a|a)|a)|a
  · exact (beforeSeq.at a hi hj).ne
  · exact (beforeSeq.at a hj hi).ne'
  · exact byMod.ne a _ _ _
  · exact byMod.ne a _ _ _

def seqIn (n : L) (x : Seq) :=
  leL oneL x.lo && leL x.hi n && decide (x.s ≠ 0 ∨ x.m = oneL)
lemma seqIn.at {n x} (a : seqIn n x) {t i} (h : slots x.m t i) :
    1 ≤ x.ev t i ∧ x.ev t i ≤ n.atT t := by
  simp only [seqIn,Bool.and_eq_true] at a
  have b := x.bounds h
  refine ⟨?_,b.2.trans (leL.at a.1.2 t)⟩
  simpa using (leL.at a.1.1 t).trans b.1
lemma Seq.inj {x : Seq} (a : x.s ≠ 0 ∨ x.m = oneL) {t i j}
    (hi : slots x.m t i) (hj : slots x.m t j) (eq : x.ev t i = x.ev t j) : i = j := by
  unfold Seq.ev at eq
  rcases a with a|a
  · exact Int.ofNat_inj.mp (mul_right_cancel₀ a (add_left_cancel eq))
  · simp only [slots,a,at_one] at hi hj
    omega
end LP

namespace LP

structure Moving where
  x : L
  h : L
  s : ℤ
def Moving.atI (p : Moving) (t i : ℕ) : V := (p.x.atT t + i*p.s,p.h.atT t)
def Moving.step (p : Moving) (v : L) : Moving := ⟨p.x.add (v.mul p.s),p.h,0⟩
def Moving.shift (p : Moving) : Moving := ⟨p.x.add (oneL.mul p.s),p.h,p.s⟩
def Moving.hold (p : Moving) : Moving := ⟨p.x,p.h,0⟩

structure G where
  m : L
  a : Moving
  b : Moving

def G.ev (g : G) (t i : ℕ) : Arrow := (g.a.atI t i,g.b.atI t i)
def G.hi (g : G) := if g.a.h.c < g.b.h.c then g.b else g.a
def G.lo (g : G) := if g.a.h.c < g.b.h.c then g.a else g.b
def G.base (g : G) := g.lo.h.c
def G.xs (g : G) : Seq := ⟨g.a.x,g.a.s,g.m⟩
def G.ys (g : G) : Seq := ⟨g.a.x.add g.a.h,g.a.s,g.m⟩
def G.down (g : G) : Seq := ⟨g.lo.x,g.lo.s,g.m⟩
def G.up (g : G) : Seq := ⟨g.hi.x,g.hi.s,g.m⟩
def G.ang (g : G) : Seq := ⟨g.hi.x.sub g.lo.x,g.hi.s-g.lo.s,g.m⟩

lemma G.xcoord (g : G) (t i : ℕ) : X (g.ev t i).1 = g.xs.ev t i := rfl
lemma G.ycoord (g : G) (t i : ℕ) : Y (g.ev t i).1 = g.ys.ev t i := by
  simp only [G.ev,G.ys,Moving.atI,Y,Seq.ev,at_add]
  ring

def unit (g : G) := decide (g.lo.h.d = 0 ∧ g.hi.h.d = 0 ∧ g.hi.h.c = g.base + 1)
def single (g : G) := decide (g.m = oneL)
def G.norm (g : G) (t i : ℕ) : Arrow :=
  ((g.down.ev t i,g.base),(g.up.ev t i,g.base+1))

lemma G.norm_eq {g} (h : unit g) (t i) :
    g.ev t i = g.norm t i ∨ g.ev t i = (g.norm t i).swap := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  have e : g.norm t i = (g.lo.atI t i,g.hi.atI t i) := by
    simp [G.norm,G.down,G.up,Moving.atI,Seq.ev,L.atT,a,b,c,G.base]
  rw [e]
  unfold G.ev G.lo G.hi
  split <;> simp

lemma G.angle (g : G) (t i) :
    g.up.ev t i - g.down.ev t i = g.ang.ev t i := by
  simp only [G.ang,G.up,G.down,Seq.ev,at_sub]
  ring

def continues (x y : Seq) :=
  decide (x.s = y.s ∧ (y.p = x.p ∨ y.p = x.p.add (oneL.mul x.s)))

lemma continues.diff {x y} (p : continues x y) (t i j : ℕ) :
    ∃ d : ℤ, 0 ≤ d ∧ d ≤ 1 ∧ y.ev t j - x.ev t i = (j + d - i)*x.s := by
  obtain ⟨s,q⟩ := of_decide_eq_true p
  rcases q with q|q
  · refine ⟨0, le_rfl,by decide,?_⟩
    simp only [Seq.ev,q,s]
    ring
  · refine ⟨1,by decide,le_rfl,?_⟩
    simp only [Seq.ev,q,s,at_add,at_mul,at_one]
    ring

def flows (g : G) := decide (0 < g.down.s * g.up.s)
def joinable (g f : G) :=
  flows g && continues g.down f.down && continues g.up f.up

lemma interleave {g f} (a : joinable g f) (t i j) :
    (g.down.ev t i ≤ f.down.ev t j ∧ g.up.ev t i ≤ f.up.ev t j) ∨
    (f.down.ev t j ≤ g.down.ev t i ∧ f.up.ev t j ≤ g.up.ev t i) := by
  simp only [joinable,Bool.and_eq_true] at a
  obtain ⟨x,x₀,x₁,hx⟩ := continues.diff a.1.2 t i j
  obtain ⟨y,y₀,y₁,hy⟩ := continues.diff a.2 t i j
  have p : 0 < g.down.s*g.up.s := of_decide_eq_true a.1.1
  have r : 0 ≤ ((j:ℤ)+x-i)*((j:ℤ)+y-i) := by
    rcases le_or_gt i j with u|u
    · exact mul_nonneg (by omega) (by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have w : 0 ≤ (f.down.ev t j - g.down.ev t i) * (f.up.ev t j - g.up.ev t i) := by
    rw [hx,hy,mul_mul_mul_comm]
    exact mul_nonneg r p.le
  rcases mul_nonneg_iff.mp w with w|w <;> omega

def coherent (g f : G) :=
  decide (g.base ≠ f.base) ||
  (orderedSeq g.down f.down && orderedSeq g.up f.up) ||
  (orderedSeq f.down g.down && orderedSeq f.up g.up) ||
  joinable g f

lemma flow_nice {g f : G} (ug : unit g) (uf : unit f) (co : coherent g f)
    {t i j} (hi : slots g.m t i) (hj : slots f.m t j)
    (ang : g.ang.ev t i ≠ f.ang.ev t j) : Nice (g.ev t i) (f.ev t j) := by
  apply Nice.transfer (G.norm_eq ug t i) (G.norm_eq uf t j)
  rw [← G.angle,← G.angle] at ang
  rcases lt_trichotomy g.base f.base with a|a|a
  · exact unit_nice (Or.inl a) ang
  · have q : (g.down.ev t i ≤ f.down.ev t j ∧ g.up.ev t i ≤ f.up.ev t j) ∨
        (f.down.ev t j ≤ g.down.ev t i ∧ f.up.ev t j ≤ g.up.ev t i) := by
      simp only [coherent,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at co
      rcases co with ((b|⟨b,c⟩)|⟨b,c⟩)|b
      · contradiction
      · exact Or.inl ⟨orderedSeq.at b hi hj,orderedSeq.at c hi hj⟩
      · exact Or.inr ⟨orderedSeq.at b hj hi,orderedSeq.at c hj hi⟩
      exact interleave b t i j
    rcases q with q|q
    · exact unit_nice (Or.inr ⟨a,q⟩) ang
    exact (unit_nice (Or.inr ⟨a.symm,q⟩) ang.symm).symm
  exact (unit_nice (Or.inl a) ang.symm).symm

def safeG (g : G) :=
  single g || (unit g && flows g && decide (g.ang.s ≠ 0))

lemma safeG.at {g} (h : safeG g) {t i j} (hi : slots g.m t i) (hj : slots g.m t j)
    (ne : i ≠ j) : Nice (g.ev t i) (g.ev t j) := by
  simp only [safeG,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,single] at h
  rcases h with a|⟨⟨u,f⟩,s⟩
  · simp only [slots,a,at_one] at hi hj
    omega
  have co : coherent g g := by
    simp [coherent,joinable,f,continues]
  exact flow_nice u u co hi hj (fun eq => ne (Seq.inj (Or.inl s) hi hj eq))
end LP

namespace LP

def Moving.minus (a b : Moving) : Moving := ⟨a.x.sub b.x,a.h.sub b.h,a.s-b.s⟩
lemma eval_minus (a b : Moving) (t i) :
    (a.minus b).atI t i = a.atI t i - b.atI t i := by
  ext <;> simp [Moving.minus,Moving.atI]; ring

/-- Coefficients of the determinant at index zero. -/
structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
def Quad.atT (v : Quad) (t : ℕ) := v.a + v.b*t + v.c*(t:ℤ)^2
def Quad.pos (v : Quad) := decide (0 < v.a ∧ 0 ≤ v.b ∧ 0 ≤ v.c)
def wedge (p q : Moving) : Quad :=
  ⟨p.x.c*q.h.c - q.x.c*p.h.c,
    p.x.d*q.h.c + p.x.c*q.h.d - (q.x.d*p.h.c + q.x.c*p.h.d),
    p.x.d*q.h.d - q.x.d*p.h.d⟩

lemma wedge_at (p q : Moving) (t i) :
    det (p.atI t i) (q.atI t i) =
    (wedge p q).atT t + i*(p.s*q.h.atT t - q.s*p.h.atT t) := by
  simp only [det,Moving.atI,Quad.atT,wedge,L.atT]
  ring

lemma wedge_end (p q : Moving) (m : L) (t) :
    (wedge (p.step m.endI) (q.step m.endI)).atT t =
      (wedge p q).atT t + (m.atT t - 1)*(p.s*q.h.atT t - q.s*p.h.atT t) := by
  simp only [wedge,Quad.atT,Moving.step,L.add,L.mul,L.endI,L.atT]
  ring

lemma Quad.pos_at {p} (h : Quad.pos p) (t) : 0 < p.atT t := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  unfold Quad.atT
  positivity

def positiveD (m : L) (p q : Moving) :=
  (wedge p q).pos && (decide (m = oneL) ||
    (wedge (p.step m.endI) (q.step m.endI)).pos)

lemma positiveD.at {m p q} (h : positiveD m p q) {t i} (hi : slots m t i) :
    0 < det (p.atI t i) (q.atI t i) := by
  simp only [positiveD,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rw [wedge_at]
  have a := Quad.pos_at h.1 t
  rcases h.2 with e|e
  · have ii : i = 0 := by simp only [slots,e,at_one] at hi; omega
    simpa [ii] using a
  have b := Quad.pos_at e t
  rw [wedge_end] at b
  rcases le_total 0 (p.s * q.h.atT t - q.s * p.h.atT t) with u|u
  · exact add_pos_of_pos_of_nonneg a (mul_nonneg (by omega) u)
  apply lt_of_lt_of_le b
  exact add_le_add_right (mul_le_mul_of_nonpos_right (by unfold slots at hi; omega) u) _

lemma negativeD {m p q} (h : positiveD m q p) {t i} (hi : slots m t i) :
    det (p.atI t i) (q.atI t i) < 0 := by
  have z := positiveD.at h hi
  simp only [det] at *
  linarith only [z]

def against (m : L) (p a b : Moving) :=
  (positiveD m p a && positiveD m p b) ||
  (positiveD m a p && positiveD m b p)
lemma against.at {m p a b} (h : against m p a b) {t i} (hi : slots m t i) :
    0 < det (p.atI t i) (a.atI t i) * det (p.atI t i) (b.atI t i) := by
  simp only [against,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · exact mul_pos (positiveD.at x hi) (positiveD.at y hi)
  · exact mul_pos_of_neg_of_neg (negativeD x hi) (negativeD y hi)

def G.vec (g : G) := g.b.minus g.a
def oneSide (m : L) (g f : G) :=
  against m g.vec (f.a.minus g.a) (f.b.minus g.a)

lemma oneSide.at {m g f} (h : oneSide m g f) {t i} (hi : slots m t i) :
    sep (g.ev t i) (f.ev t i) := by
  unfold oneSide G.vec at h
  have t₁ := against.at h hi
  simp only [eval_minus] at t₁
  exact t₁

def sideX (m : L) (p q : Moving) :=
  beforeSeq ⟨p.x,p.s,m⟩ ⟨q.x,q.s,m⟩
def boxX (m : L) (g f : G) := sideX m g.a f.a && sideX m g.a f.b &&
  sideX m g.b f.a && sideX m g.b f.b
def boxH (g f : G) := ltL g.a.h f.a.h && ltL g.a.h f.b.h &&
  ltL g.b.h f.a.h && ltL g.b.h f.b.h

lemma sideX.at {m p q} (h : sideX m p q) {t i} (hi : slots m t i) :
    (p.atI t i).1 < (q.atI t i).1 := beforeSeq.at h hi hi

lemma x_apart {e f : Arrow} (hd : dir e f ≠ 0)
    (a : e.1.1 < f.1.1) (b : e.1.1 < f.2.1)
    (c : e.2.1 < f.1.1) (d : e.2.1 < f.2.1) : Apart e f := by
  apply apart_of_meet hd
  intro i j k l r
  let u := max e.1.1 e.2.1
  let v := min f.1.1 f.2.1
  have uv : u < v := max_lt (lt_min a b) (lt_min c d)
  have lo := weight_bound r.ha r.hb (le_max_left e.1.1 e.2.1) (le_max_right _ _)
  have up := weight_min r.hc r.hd (min_le_left f.1.1 f.2.1) (min_le_right _ _)
  rw [← r.sum,← r.xx] at up
  exact ((not_lt.mpr (up.trans lo)) (mul_lt_mul_of_pos_left uv r.pos)).elim

lemma h_apart {e f : Arrow} (hd : dir e f ≠ 0)
    (a : e.1.2 < f.1.2) (b : e.1.2 < f.2.2)
    (c : e.2.2 < f.1.2) (d : e.2.2 < f.2.2) : Apart e f := by
  apply apart_of_meet hd
  intro i j k l r
  exact (no_h_meet r (le_max_left _ _) (le_max_right _ _)
    (min_le_left _ _) (min_le_right _ _) (max_lt (lt_min a b) (lt_min c d))).elim

lemma boxX.at {m g f} (h : boxX m g f) {t i} (hi : slots m t i)
    (hd : dir (g.ev t i) (f.ev t i) ≠ 0) : Apart (g.ev t i) (f.ev t i) := by
  simp only [boxX,Bool.and_eq_true] at h
  exact x_apart hd (sideX.at h.1.1.1 hi) (sideX.at h.1.1.2 hi)
    (sideX.at h.1.2 hi) (sideX.at h.2 hi)
lemma boxH.at {g f} (h : boxH g f) {t i} (hd : dir (g.ev t i) (f.ev t i) ≠ 0) :
    Apart (g.ev t i) (f.ev t i) := by
  simp only [boxH,Bool.and_eq_true] at h
  exact h_apart hd (ltL.at h.1.1.1 t) (ltL.at h.1.1.2 t)
    (ltL.at h.1.2 t) (ltL.at h.2 t)

def G.fixed (g : G) : G := ⟨oneL,g.a.hold,g.b.hold⟩
def joinsAt (g f : G) := single f &&
  (decide (g.a.x = f.b.x ∧ g.a.h = f.b.h) ||
   decide (g.b.x = f.a.x ∧ g.b.h = f.a.h))

lemma joinsAt.at {g f} (h : joinsAt g f) {t i} (hi : slots f.m t i) :
    Share (g.fixed.ev t i) (f.ev t i) := by
  simp only [joinsAt,single,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have i0 : i = 0 := by simp only [slots,h.1,at_one] at hi; omega
  rcases h.2 with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inr (Or.inl (by simp [G.ev,G.fixed,Moving.atI,Moving.hold,i0,x,y]))
  exact Or.inr (Or.inr (Or.inl (by simp [G.ev,G.fixed,Moving.atI,Moving.hold,i0,x,y])))

def other (g f : G) :=
  single g && (positiveD f.m g.fixed.vec f.vec || positiveD f.m f.vec g.fixed.vec) &&
  (joinsAt g f || boxH g.fixed f || boxH f g.fixed || boxX f.m g.fixed f ||
   boxX f.m f g.fixed || oneSide f.m g.fixed f || oneSide f.m f g.fixed)

lemma other.at {g f} (h : other g f) {t i j} (hi : slots g.m t i) (hj : slots f.m t j) :
    Nice (g.ev t i) (f.ev t j) := by
  simp only [other,single,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have i0 : i = 0 := by simp only [slots,h.1.1,at_one] at hi; omega
  have eq : g.ev t i = g.fixed.ev t j := by simp [i0,G.ev,G.fixed,Moving.atI,Moving.hold]
  rw [eq]
  have hd : dir (g.fixed.ev t j) (f.ev t j) ≠ 0 := by
    rcases h.1.2 with a|a
    · have z := positiveD.at a hj
      simp only [G.vec,eval_minus] at z
      exact z.ne'
    · have z := negativeD a hj
      simp only [G.vec,eval_minus] at z
      exact z.ne
  refine ⟨hd,?_⟩
  have rev : dir (f.ev t j) (g.fixed.ev t j) ≠ 0 := by
    rw [dir_swap]
    exact neg_ne_zero.mpr hd
  rcases h.2 with (((((a|a)|a)|a)|a)|a)|a
  · exact Or.inl (joinsAt.at a hj)
  · exact boxH.at a hd
  · exact (boxH.at a rev).symm
  · exact boxX.at a hj hd
  · exact (boxX.at a hj rev).symm
  · exact Or.inr (Or.inl (oneSide.at a hj))
  exact Or.inr (Or.inr (oneSide.at a hj))

def goodG (g f : G) :=
  if unit g && unit f then coherent g f && disj g.ang f.ang
  else if single g then other g f else other f g
lemma goodG.at {g f} (h : goodG g f) {t i j} (hi : slots g.m t i) (hj : slots f.m t j) :
    Nice (g.ev t i) (f.ev t j) := by
  unfold goodG at h
  split at h
  · rename_i a
    rw [Bool.and_eq_true] at h a
    exact flow_nice a.1 a.2 h.1 hi hj (disj.at h.2 hi hj)
  split at h
  · exact other.at h hi hj
  exact (other.at h hj hi).symm
end LP

namespace LP

def G.list (g : G) (t : ℕ) :=
  (List.range (g.m.atT t).toNat).map (g.ev t)
def unpack (gs : List G) (t : ℕ) := gs.flatMap (fun g => g.list t)

def rowOK (n : L) (g : G) :=
  nonnegL g.m && seqIn n g.xs && seqIn n g.ys && safeG g
def pairOK (g f : G) := disj g.xs f.xs && disj g.ys f.ys && goodG g f
def Both (e f : Arrow) := X e.1 ≠ X f.1 ∧ Y e.1 ≠ Y f.1 ∧ Nice e f

lemma slots_of_mem {t i : ℕ} {m : L} (hi : i ∈ List.range (m.atT t).toNat) : slots m t i := by
  rw [List.mem_range] at hi
  unfold slots
  omega
lemma G.exists_i {g : G} {t e} (he : e ∈ g.list t) :
    ∃ i, slots g.m t i ∧ g.ev t i = e := by
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp he
  exact ⟨i,slots_of_mem h,rfl⟩
lemma boundsG {n : L} {gs : List G} (h : gs.all (rowOK n)) {t e}
    (he : e ∈ unpack gs t) :
    (1 ≤ X e.1 ∧ X e.1 ≤ n.atT t) ∧ (1 ≤ Y e.1 ∧ Y e.1 ≤ n.atT t) := by
  obtain ⟨g,hg,u⟩ := List.mem_flatMap.mp he
  obtain ⟨i,hi,rfl⟩ := G.exists_i u
  have r := List.all_eq_true.mp h g hg
  simp only [rowOK,Bool.and_eq_true] at r
  rw [G.xcoord,G.ycoord]
  exact ⟨seqIn.at r.1.1.2 hi,seqIn.at r.1.2 hi⟩

lemma all_nice {n gs} (h : List.all gs (rowOK n))
    (a : gs.Pairwise (fun g f => pairOK g f)) (t : ℕ) : (unpack gs t).Pairwise Both := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro g hg
    have r := List.all_eq_true.mp h g hg
    simp only [rowOK,seqIn,Bool.and_eq_true,decide_eq_true_eq] at r
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj l
    have si := slots_of_mem hi
    have sj := slots_of_mem hj
    change Both (g.ev t i) (g.ev t j)
    rw [Both,G.xcoord,G.ycoord,G.xcoord,G.ycoord]
    exact ⟨fun e => l.ne (Seq.inj r.1.1.2.2 si sj e),
      fun e => l.ne (Seq.inj r.1.2.2 si sj e),safeG.at r.2 si sj l.ne⟩
  · apply a.imp
    intro g f gf e he d hd
    obtain ⟨i,hi,rfl⟩ := G.exists_i he
    obtain ⟨j,hj,rfl⟩ := G.exists_i hd
    simp only [pairOK,Bool.and_eq_true] at gf
    rw [Both,G.xcoord,G.ycoord,G.xcoord,G.ycoord]
    exact ⟨disj.at gf.1.1 hi hj,disj.at gf.1.2 hi hj,goodG.at gf.2 hi hj⟩

/-- Group pairs may be checked in separate batches of leading rows. -/
def inspect : List G → ℕ → Bool
  | [], _ => true
  | _::_, 0 => true
  | g::gs, k+1 => gs.all (pairOK g) && inspect gs k
def Checked (gs : List G) (i : ℕ) :=
  (gs.drop i).Pairwise (fun g f => pairOK g f)
lemma extend (gs : List G) (i k : ℕ) (h : inspect (gs.drop i) k)
    (a : Checked gs (i+k)) : Checked gs i := by
  unfold Checked at *
  rw [←List.drop_drop] at a
  generalize gs.drop i = l at *
  induction k generalizing l with
  | zero => simpa using a
  | succ k ih =>
    cases l with
    | nil => simp
    | cons g l =>
      simp only [inspect,Bool.and_eq_true] at h
      exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp h.1,ih l h.2 (by simpa using a)⟩
lemma emptyCheck (gs : List G) (i : ℕ) (h : gs.length ≤ i) : Checked gs i := by
  simp [Checked,List.drop_eq_nil_of_le h]
end LP

namespace LP

/-- A single vertex, or an alternating run of two affine progressions of vertices. -/
structure Block where
  m : L
  p : Moving
  q : Option Moving

def bridge (a b : Moving) : G := ⟨oneL,a.hold,b.hold⟩
def returns (m : L) (p q : Moving) : List G :=
  if m = oneL then [] else [⟨m.endI,q,p.shift⟩]
def Block.rows (b : Block) (z : Moving) : List G :=
  match b.q with
  | none => [bridge b.p z]
  | some q => ⟨b.m,b.p,q⟩ :: (returns b.m b.p q ++ [bridge (q.step b.m.endI) z])

def initial (z : Moving) : List Block → Moving
  | [] => z
  | b::_ => b.p
def chain (z : Moving) : List Block → List G
  | [] => []
  | b::bs => b.rows (initial z bs) ++ chain z bs
def rows (bs : List Block) := chain (initial ⟨oneL,oneL,0⟩ bs) bs

/-- Decode a moving point from five signed or unsigned fields of 35 bits in total. -/
def readMoving (x : ℕ) : Moving :=
  ⟨⟨↑(x%1024),↑(x/1024%32)⟩,⟨↑(x/32768%2048)-1024,↑(x/67108864%64)-32⟩,
    ↑(x/4294967296%8)-4⟩
def readBlock (x : ℕ) : Block :=
  ⟨⟨↑(x%64),↑(x/64%4)⟩,readMoving (x/512),
    if x/256%2 = 0 then none else some (readMoving (x/17592186044416))⟩
def readBlocks : ℕ → ℕ → List Block
  | 0,_ => []
  | k+1,x => readBlock (x%1208925819614629174706176) :: readBlocks k (x/1208925819614629174706176)
end LP

namespace LP

/-- Reordering the groups gives a walk going from a to b. -/
def Walk (l : List Arrow) (a b : V) :=
  ∃ w : List Arrow, w.Perm l ∧ w.map Prod.fst ++ [b] = a :: w.map Prod.snd
lemma Walk.join {l r : List Arrow} {a b c : V} (h : Walk l a b) (g : Walk r b c) :
    Walk (l++r) a c := by
  obtain ⟨v,hv,sv⟩ := h
  obtain ⟨w,hw,sw⟩ := g
  refine ⟨v++w,hv.append hw,?_⟩
  rw [List.map_append,List.map_append,List.append_assoc,sw]
  simpa using congrArg (fun u => u ++ w.map Prod.snd) sv
lemma Walk.reorder {l r : List Arrow} {a b : V} (h : Walk l a b) (g : l.Perm r) :
    Walk r a b := by
  obtain ⟨v,hv,sv⟩ := h
  exact ⟨v,hv.trans g,sv⟩
lemma Walk.unit (a b : V) : Walk [(a,b)] a b := ⟨_,List.Perm.refl _,rfl⟩
lemma Walk.cycle {l : List Arrow} {a : V} (h : Walk l a a) :
    ∃ w, List.Perm w l ∧ link w := by
  obtain ⟨v,hv,sv⟩ := h
  refine ⟨v,hv,?_⟩
  cases v with
  | nil => simp [link]
  | cons e v =>
    simp only [List.map_cons,List.cons_append,List.cons.injEq] at sv
    unfold link
    rw [List.map_cons,List.map_cons,List.rotate_cons_succ,sv.1,List.rotate_zero,sv.2]

lemma alternate (A B : ℕ → V) (k : ℕ) :
    Walk (((List.range (k+1)).map (fun i => (A i,B i))) ++
      ((List.range k).map (fun i => (B i,A (i+1))))) (A 0) (B k) := by
  induction k with
  | zero => exact Walk.unit _ _
  | succ k ih =>
    have a := (ih.join (Walk.unit _ (A (k+1)))).join (Walk.unit _ (B (k+1)))
    refine a.reorder ?_
    have rearrange (u v : List Arrow) (p q : Arrow) :
        (((u ++ v) ++ [p]) ++ [q]).Perm ((u ++ [q]) ++ (v ++ [p])) := by
      rw [List.append_assoc u,List.append_assoc u,List.append_assoc u]
      exact List.Perm.append_left u List.perm_append_comm
    have add (f : ℕ → Arrow) (n : ℕ) :
        (List.range (n+1)).map f = (List.range n).map f ++ [f n] := by
      rw [List.range_succ,List.map_append,List.map_singleton]
    rw [add _ (k+1),add (fun i => (B i,A (i+1))) k]
    exact rearrange _ _ _ _

lemma unpack_append (u v : List G) (t : ℕ) : unpack (u++v) t = unpack u t ++ unpack v t := by
  simp [unpack]
lemma bridge_eq (p q : Moving) (t : ℕ) :
    (bridge p q).list t = [(p.atI t 0,q.atI t 0)] := by
  simp [bridge,G.list,G.ev,Moving.hold,Moving.atI,List.range_succ]

lemma ret_eq (m : L) (p q : Moving) (t k) (e : m.atT t = (k:ℕ)+1) :
    unpack (returns m p q) t =
    (List.range k).map (fun i => (q.atI t i,p.atI t (i+1))) := by
  unfold returns
  split
  · rename_i hm
    rw [hm,at_one] at e
    have : k = 0 := by omega
    simp [this,unpack]
  · have h : (m.endI.atT t).toNat = k := by rw [at_end,e]; omega
    have r (i : ℕ) : p.shift.atI t i = p.atI t (i+1) := by
      simp [Moving.shift,Moving.atI]; ring
    simp only [unpack,List.flatMap_cons,List.flatMap_nil,List.append_nil,G.list,h]
    congr 1
    funext i
    simp [G.ev,r]

lemma block_walk {b : Block} (h : leL oneL b.m) (z : Moving) (t : ℕ) :
    Walk (unpack (b.rows z) t) (b.p.atI t 0) (z.atI t 0) := by
  unfold Block.rows
  cases b.q with
  | none =>
    simp only [unpack,List.flatMap_cons,List.flatMap_nil,List.append_nil,bridge_eq]
    exact Walk.unit _ _
  | some q =>
    have m := leL.at h t
    rw [at_one] at m
    obtain ⟨k,e⟩ : ∃ k : ℕ, b.m.atT t = (k:ℤ)+1 := ⟨(b.m.atT t-1).toNat,by omega⟩
    have last : (q.step b.m.endI).atI t 0 = q.atI t k := by
      simp [Moving.step,Moving.atI,e]
    change Walk ((G.mk b.m b.p q).list t ++ unpack (returns b.m b.p q ++ [_]) t) _ _
    rw [unpack_append,ret_eq _ _ _ _ _ e,←List.append_assoc]
    have k' : (b.m.atT t).toNat = k+1 := by omega
    simp only [unpack,List.flatMap_cons,List.flatMap_nil,List.append_nil,bridge_eq,last]
    rw [G.list,k']
    exact (alternate (b.p.atI t) (q.atI t) k).join (Walk.unit _ _)

lemma chain_walk (z : Moving) (bs : List Block) (h : bs.all (fun b => leL oneL b.m)) (t : ℕ) :
    Walk (unpack (chain z bs) t) ((initial z bs).atI t 0) (z.atI t 0) := by
  induction bs with
  | nil => exact ⟨[],List.Perm.refl _,rfl⟩
  | cons b bs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [chain,unpack_append]
    exact (block_walk h.1 _ _).join (ih h.2)
lemma closed_walk {bs : List Block} (h : bs.all (fun b => leL oneL b.m)) (t : ℕ) :
    ∃ w, List.Perm w (unpack (rows bs) t) ∧ link w := by
  let z := initial ⟨oneL,oneL,0⟩ bs
  have e : initial z bs = z := by cases bs <;> rfl
  have w := chain_walk z bs h t
  rw [e] at w
  exact w.cycle
end LP

namespace LP

/-- Twice the signed sum of determinants is a cubic in t. -/
structure C3 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq
def C3.atT (v : C3) (t : ℕ) := v.a + v.b*t + v.c*(t:ℤ)^2 + v.d*(t:ℤ)^3
def C3.add (v w : C3) : C3 := ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d⟩
def Quad.add (v w : Quad) : Quad := ⟨v.a+w.a,v.b+w.b,v.c+w.c⟩
def times3 (x : L) (v : Quad) : C3 :=
  ⟨x.c*v.a,x.c*v.b+x.d*v.a,x.c*v.c+x.d*v.b,x.d*v.c⟩
lemma at_add3 (v w : C3) (t) : (v.add w).atT t = v.atT t + w.atT t := by
  simp only [C3.atT,C3.add]; ring
lemma at_times3 (x : L) (v w : Quad) (t) :
    (times3 x (v.add w)).atT t = x.atT t * (v.atT t + w.atT t) := by
  simp only [C3.atT,times3,L.atT,Quad.atT,Quad.add]; ring

def G.area (g : G) := times3 g.m ((wedge g.a g.b).add
  (wedge (g.a.step g.m.endI) (g.b.step g.m.endI)))
lemma G.series (g : G) (t k : ℕ) :
    2 * (((List.range k).map (g.ev t)).map cost).sum =
      (k:ℤ) * (2*(wedge g.a g.b).atT t +
        (k-1)*(g.a.s*g.b.h.atT t - g.b.s*g.a.h.atT t)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,
      List.map_singleton,List.map_singleton,List.sum_singleton,mul_add,ih]
    simp only [cost,G.ev,wedge_at,Nat.cast_add,Nat.cast_one]
    ring
lemma G.sum_area (g : G) (t) (h : nonnegL g.m) :
    2 * ((g.list t).map cost).sum = g.area.atT t := by
  rw [G.list,G.series,Int.toNat_of_nonneg (nonnegL.at h t),G.area,at_times3,wedge_end]
  ring
def countRows : List G → L
  | [] => ⟨0,0⟩
  | g::gs => g.m.add (countRows gs)
def areaRows : List G → C3
  | [] => ⟨0,0,0,0⟩
  | g::gs => g.area.add (areaRows gs)

lemma total {n gs} (h : List.all gs (rowOK n)) (t) :
    ((unpack gs t).length:ℤ) = (countRows gs).atT t ∧
    2 * ((unpack gs t).map cost).sum = (areaRows gs).atT t := by
  induction gs with
  | nil => simp [unpack,countRows,areaRows,L.atT,C3.atT]
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have r := h.1
    simp only [rowOK,Bool.and_eq_true] at r
    obtain ⟨l,s⟩ := ih h.2
    have w : unpack (g::gs) t = g.list t ++ unpack gs t := rfl
    rw [w,countRows,areaRows,at_add,at_add3,List.length_append,Nat.cast_add,l,
      List.map_append,List.sum_append,mul_add,s,G.sum_area g t r.1.1.1]
    simp [G.list,Int.toNat_of_nonneg (nonnegL.at r.1.1.1 t)]
def targetArea (n : L) : C3 :=
  ⟨-4*n.c*n.c+18*n.c-18,-8*n.c*n.d+18*n.d,-4*n.d*n.d,0⟩
lemma at_target {n : L} {t N : ℕ} (h : n.atT t = N) :
    (targetArea n).atT t = 2 * (-goal N) := by
  unfold goal
  rw [←h]
  simp only [targetArea,C3.atT,L.atT]
  ring

def measure (n : L) (bs : List Block) :=
  let gs := rows bs
  bs.all (fun b => leL oneL b.m) && gs.all (rowOK n) &&
    decide (countRows gs = n) && decide (areaRows gs = targetArea n)
theorem affine_win (K : ℕ) (hk : 22 < K) (bs : List Block) (h : measure ⟨K,24⟩ bs)
    (a : Checked (rows bs) 0) (t : ℕ) : Win (K+24*t) := by
  let N := K+24*t
  let n : L := ⟨K,24⟩
  have eq : n.atT t = N := by simp [n,N,L.atT]
  simp only [measure,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨w,p,wk⟩ := closed_walk h.1.1.1 t
  have pa : w.Pairwise Both := (p.pairwise_iff
    (fun u : Both _ _ => ⟨u.1.symm,u.2.1.symm,u.2.2.symm⟩)).mpr (all_nice h.1.1.2 a t)
  obtain ⟨l,s⟩ := total h.1.1.2 t
  rw [←p.length_eq,h.1.2,eq] at l
  rw [←(p.map cost).sum_eq,h.2,at_target eq] at s
  have bounds (e) (he : e ∈ w) := boundsG h.1.1.2 (p.mem_iff.mp he)
  have bx : Distinct N X w := by
    refine ⟨fun e m => ?_,?_⟩
    · rw [←eq]
      exact (bounds e m).1
    · rw [List.Nodup,List.pairwise_map]
      exact pa.imp (fun h => h.1)
  have by' : Distinct N Y w := by
    refine ⟨fun e m => ?_,?_⟩
    · rw [←eq]
      exact (bounds e m).2
    · rw [List.Nodup,List.pairwise_map]
      exact pa.imp (fun h => h.2.1)
  let : Std.Symm Nice := ⟨fun _ _ u => u.symm⟩
  refine realize (by omega) w (Int.ofNat_inj.mp l) wk bx by' ?_ ((mul_left_cancel₀ two_ne_zero s))
  intro e he f hf hne
  have rel : w.Pairwise Nice := pa.imp (fun u => u.2.2)
  have ni := rel.forall he hf (fun eq => hne (congrArg Prod.fst eq))
  exact good_of_apart wk bx.2 he hf hne ni.1 ni.2
end LP

namespace LP
def b408 := readBlocks 66 0x8426ac32e01000000000903fec3300100000000090402c32c010000000009c5960002010000000009040100040100000000090400000a010000000009040100180100000000090400000e010000000009040100220100000000090402001a01000000000904010024010000000009040000120100000000090401002a01000000000904020032010000000009346092680100000000090401002c0100000000090400001601000000000903ffb2e401482000010903ffb2e701482000014903ffb2e901482000018903ffb2eb01182000c44703ffbb074e182000c54703ffbb110518200185b703ffc3154218200187f703ffc3210648200249c903ffc323014820030cd903ffc325010000000009040061a2010000000009040061a4010000000009040171f4014820030cf9040171f30178200249eb040169d350782001882b040161c14978200185eb040161b506782000c53b040161af03782000c43b040161a903182010c40704017a0f4d482010c45904017a1101182010c50704017a1703482010c55904017a1901182012499704018a45961820130ca704019265504820130ce904019267010000000009040061a601000000000903ffc3260100000000090400c32a010000000008d39f926a01000000000903ffc32801481ff30d0903ffb2e301781ff249fb03ffaac350781ff0c5cb03ff9a9796481ff0c57903ff9a9501781ff0c4cb03ff9a8f03481ff0c47903ff9a8d01781ff001eb03ff92734d481ff0017903ff927101481ff0013903ff926f01481ff000e903ff926d0100000000090400001401000000000903ff00360100000000090400001001000000000903ff00340100000000090400000c01000000000903ff001e0100000000090400000801000000000903ff000601
def g408 := rows b408
def s408a0 : PLift (inspect (g408.drop 0) 8) := .up (by decide +kernel)
def s408a8 : PLift (inspect (g408.drop 8) 8) := .up (by decide +kernel)
def s408a16 : PLift (inspect (g408.drop 16) 8) := .up (by decide +kernel)
def s408a24 : PLift (inspect (g408.drop 24) 8) := .up (by decide +kernel)
def s408a32 : PLift (inspect (g408.drop 32) 8) := .up (by decide +kernel)
def s408a40 : PLift (inspect (g408.drop 40) 8) := .up (by decide +kernel)
def s408a48 : PLift (inspect (g408.drop 48) 8) := .up (by decide +kernel)
def s408a56 : PLift (inspect (g408.drop 56) 8) := .up (by decide +kernel)
def s408a64 : PLift (inspect (g408.drop 64) 8) := .up (by decide +kernel)
def s408a72 : PLift (inspect (g408.drop 72) 8) := .up (by decide +kernel)
def s408a80 : PLift (inspect (g408.drop 80) 8) := .up (by decide +kernel)
def s408a88 : PLift (inspect (g408.drop 88) 8) := .up (by decide +kernel)
def s408a96 : PLift (inspect (g408.drop 96) 8) := .up (by decide +kernel)
def s408a104 : PLift (inspect (g408.drop 104) 8) := .up (by decide +kernel)
def s408a112 : PLift (inspect (g408.drop 112) 8) := .up (by decide +kernel)
theorem tail408 : ∀ t, Win (408+24*t) :=
  affine_win 408 (by decide) b408 (by decide +kernel) (
    extend g408 0 8 s408a0.down (
    extend g408 8 8 s408a8.down (
    extend g408 16 8 s408a16.down (
    extend g408 24 8 s408a24.down (
    extend g408 32 8 s408a32.down (
    extend g408 40 8 s408a40.down (
    extend g408 48 8 s408a48.down (
    extend g408 56 8 s408a56.down (
    extend g408 64 8 s408a64.down (
    extend g408 72 8 s408a72.down (
    extend g408 80 8 s408a80.down (
    extend g408 88 8 s408a88.down (
    extend g408 96 8 s408a96.down (
    extend g408 104 8 s408a104.down (
    extend g408 112 8 s408a112.down (
    emptyCheck g408 120 (by decide +kernel)))))))))))))))))
def b452 := readBlocks 70 0x8423ec38601000000000903fec3880100000000090402c384010000000009c5c20002010000000009040100040100000000090400000a010000000009040100180100000000090400000e010000000009040100220100000000090402001a01000000000904010024010000000009040000120100000000090401002a01000000000904020032010000000009346b92aa0100000000090401002c0100000000090400001601000000000903ffb33401482000010903ffb33701482000014903ffb33901482000018903ffb33b01182000c4a703ffbb5b50182000c5a703ffbb6505182000c61703ffbb6902182001865703ffc36b4118200188c703ffc379074820024ac903ffc37b014820030e3903ffc37d010000000009040061ce010000000009040061d001000000000904017228014820030e5904017227017820024aeb04016a035278200188fb040161ef4a782001868b040161e306482000c639040161e101782000c59b040161db03782000c49b040161d503182010c46704017a474f482010c4b904017a4901182010c56704017a4f03482010c5b904017a5101482010c60904017a53011820124a9704018a83981820130e07040192a7524820130e49040192a9010000000009040061d201000000000903ffc37e0100000000090400c382010000000008d39492ac01000000000903ffc38001481ff30e6903ffb33301781ff24afb03ffab0f52781ff0c66b03ff9adf98481ff0c62903ff9add01481ff0c5d903ff9adb01781ff0c52b03ff9ad503481ff0c4d903ff9ad301781ff001eb03ff92b54f481ff0017903ff92b301481ff0013903ff92b101481ff000e903ff92af0100000000090400001401000000000903ff00360100000000090400001001000000000903ff00340100000000090400000c01000000000903ff001e0100000000090400000801000000000903ff000601
def g452 := rows b452
def s452a0 : PLift (inspect (g452.drop 0) 8) := .up (by decide +kernel)
def s452a8 : PLift (inspect (g452.drop 8) 8) := .up (by decide +kernel)
def s452a16 : PLift (inspect (g452.drop 16) 8) := .up (by decide +kernel)
def s452a24 : PLift (inspect (g452.drop 24) 8) := .up (by decide +kernel)
def s452a32 : PLift (inspect (g452.drop 32) 8) := .up (by decide +kernel)
def s452a40 : PLift (inspect (g452.drop 40) 8) := .up (by decide +kernel)
def s452a48 : PLift (inspect (g452.drop 48) 8) := .up (by decide +kernel)
def s452a56 : PLift (inspect (g452.drop 56) 8) := .up (by decide +kernel)
def s452a64 : PLift (inspect (g452.drop 64) 8) := .up (by decide +kernel)
def s452a72 : PLift (inspect (g452.drop 72) 8) := .up (by decide +kernel)
def s452a80 : PLift (inspect (g452.drop 80) 8) := .up (by decide +kernel)
def s452a88 : PLift (inspect (g452.drop 88) 8) := .up (by decide +kernel)
def s452a96 : PLift (inspect (g452.drop 96) 8) := .up (by decide +kernel)
def s452a104 : PLift (inspect (g452.drop 104) 8) := .up (by decide +kernel)
def s452a112 : PLift (inspect (g452.drop 112) 8) := .up (by decide +kernel)
def s452a120 : PLift (inspect (g452.drop 120) 8) := .up (by decide +kernel)
theorem tail452 : ∀ t, Win (452+24*t) :=
  affine_win 452 (by decide) b452 (by decide +kernel) (
    extend g452 0 8 s452a0.down (
    extend g452 8 8 s452a8.down (
    extend g452 16 8 s452a16.down (
    extend g452 24 8 s452a24.down (
    extend g452 32 8 s452a32.down (
    extend g452 40 8 s452a40.down (
    extend g452 48 8 s452a48.down (
    extend g452 56 8 s452a56.down (
    extend g452 64 8 s452a64.down (
    extend g452 72 8 s452a72.down (
    extend g452 80 8 s452a80.down (
    extend g452 88 8 s452a88.down (
    extend g452 96 8 s452a96.down (
    extend g452 104 8 s452a104.down (
    extend g452 112 8 s452a112.down (
    extend g452 120 8 s452a120.down (
    emptyCheck g452 128 (by decide +kernel))))))))))))))))))
def b496 := readBlocks 74 0x84212c3de01000000000903fec3e00100000000090402c3dc010000000009c5ee0002010000000009040100040100000000090400000a010000000009040100180100000000090400000e010000000009040100220100000000090402001a01000000000904010024010000000009040000120100000000090401002a01000000000904020032010000000009347692ec0100000000090401002c0100000000090400001601000000000903ffb38401482000010903ffb38701482000014903ffb38901482000018903ffb38b01182000c50703ffbbaf52182000c60703ffbbb905182000c67703ffbbbd02482000c6b903ffbbbf0118200186f703ffc3c141182001896703ffc3d1084820024bc903ffc3d3014820030f9903ffc3d5010000000009040061fa010000000009040061fc0100000000090401725c014820030fb90401725b017820024beb04016a3354782001899b0401621b4c782001872b0401621105482000c6d90401620f01482000c6990401620d01782000c5fb0401620703782000c4fb0401620103182010c4c704017a7f51482010c51904017a8101182010c5c704017a8703482010c61904017a8901482010c66904017a8b01482010c6a904017a8d011820124b9704018ac19a1820130f67040192e9544820130fa9040192eb010000000009040061fe01000000000903ffc3d60100000000090400c3da010000000008d38992ee01000000000903ffc3d801481ff30fc903ffb38301781ff24bfb03ffab5b54781ff0c70b03ff9b279a481ff0c6c903ff9b2501481ff0c68903ff9b2301481ff0c63903ff9b2101781ff0c58b03ff9b1b03481ff0c53903ff9b1901781ff001eb03ff92f751481ff0017903ff92f501481ff0013903ff92f301481ff000e903ff92f10100000000090400001401000000000903ff00360100000000090400001001000000000903ff00340100000000090400000c01000000000903ff001e0100000000090400000801000000000903ff000601
def g496 := rows b496
def s496a0 : PLift (inspect (g496.drop 0) 8) := .up (by decide +kernel)
def s496a8 : PLift (inspect (g496.drop 8) 8) := .up (by decide +kernel)
def s496a16 : PLift (inspect (g496.drop 16) 8) := .up (by decide +kernel)
def s496a24 : PLift (inspect (g496.drop 24) 8) := .up (by decide +kernel)
def s496a32 : PLift (inspect (g496.drop 32) 8) := .up (by decide +kernel)
def s496a40 : PLift (inspect (g496.drop 40) 8) := .up (by decide +kernel)
def s496a48 : PLift (inspect (g496.drop 48) 8) := .up (by decide +kernel)
def s496a56 : PLift (inspect (g496.drop 56) 8) := .up (by decide +kernel)
def s496a64 : PLift (inspect (g496.drop 64) 8) := .up (by decide +kernel)
def s496a72 : PLift (inspect (g496.drop 72) 8) := .up (by decide +kernel)
def s496a80 : PLift (inspect (g496.drop 80) 8) := .up (by decide +kernel)
def s496a88 : PLift (inspect (g496.drop 88) 8) := .up (by decide +kernel)
def s496a96 : PLift (inspect (g496.drop 96) 8) := .up (by decide +kernel)
def s496a104 : PLift (inspect (g496.drop 104) 8) := .up (by decide +kernel)
def s496a112 : PLift (inspect (g496.drop 112) 8) := .up (by decide +kernel)
def s496a120 : PLift (inspect (g496.drop 120) 8) := .up (by decide +kernel)
def s496a128 : PLift (inspect (g496.drop 128) 8) := .up (by decide +kernel)
theorem tail496 : ∀ t, Win (496+24*t) :=
  affine_win 496 (by decide) b496 (by decide +kernel) (
    extend g496 0 8 s496a0.down (
    extend g496 8 8 s496a8.down (
    extend g496 16 8 s496a16.down (
    extend g496 24 8 s496a24.down (
    extend g496 32 8 s496a32.down (
    extend g496 40 8 s496a40.down (
    extend g496 48 8 s496a48.down (
    extend g496 56 8 s496a56.down (
    extend g496 64 8 s496a64.down (
    extend g496 72 8 s496a72.down (
    extend g496 80 8 s496a80.down (
    extend g496 88 8 s496a88.down (
    extend g496 96 8 s496a96.down (
    extend g496 104 8 s496a104.down (
    extend g496 112 8 s496a112.down (
    extend g496 120 8 s496a120.down (
    extend g496 128 8 s496a128.down (
    emptyCheck g496 136 (by decide +kernel)))))))))))))))))))
def b540 := readBlocks 78 0x841e6c43601000000000903fec4380100000000090402c434010000000009c61a0002010000000009040100040100000000090400000a010000000009040100180100000000090400000e010000000009040100220100000000090402001a01000000000904010024010000000009040000120100000000090401002a010000000009040200320100000000093481932e0100000000090401002c0100000000090400001601000000000903ffb3d401482000010903ffb3d701482000014903ffb3d901482000018903ffb3db01182000c56703ffbc0354182000c66703ffbc0d05182000c6d703ffbc1102482000c71903ffbc1301482000c75903ffbc1501182001879703ffc417411820018a3703ffc429094820024cc903ffc42b0148200310f903ffc42d0100000000090400622601000000000904006228010000000009040172900148200311190401728f017820024ceb04016a63567820018a6b040162494d78200187cb0401623f05482000c7790401623d01482000c7390401623b01482000c6f90401623901782000c65b0401623303782000c55b0401622d03182010c52704017ab753482010c57904017ab901182010c62704017abf03482010c67904017ac101482010c6c904017ac301482010c70904017ac501482010c74904017ac7011820124c9704018aff9c18201310c70401932b5648201311090401932d0100000000090400622a01000000000903ffc42e0100000000090400c432010000000008d37e933001000000000903ffc43001481ff3112903ffb3d301781ff24cfb03ffaba756781ff0c7ab03ff9b6f9c481ff0c76903ff9b6d01481ff0c72903ff9b6b01481ff0c6e903ff9b6901481ff0c69903ff9b6701781ff0c5eb03ff9b6103481ff0c59903ff9b5f01781ff001eb03ff933953481ff0017903ff933701481ff0013903ff933501481ff000e903ff93330100000000090400001401000000000903ff00360100000000090400001001000000000903ff00340100000000090400000c01000000000903ff001e0100000000090400000801000000000903ff000601
def g540 := rows b540
def s540a0 : PLift (inspect (g540.drop 0) 8) := .up (by decide +kernel)
def s540a8 : PLift (inspect (g540.drop 8) 8) := .up (by decide +kernel)
def s540a16 : PLift (inspect (g540.drop 16) 8) := .up (by decide +kernel)
def s540a24 : PLift (inspect (g540.drop 24) 8) := .up (by decide +kernel)
def s540a32 : PLift (inspect (g540.drop 32) 8) := .up (by decide +kernel)
def s540a40 : PLift (inspect (g540.drop 40) 8) := .up (by decide +kernel)
def s540a48 : PLift (inspect (g540.drop 48) 8) := .up (by decide +kernel)
def s540a56 : PLift (inspect (g540.drop 56) 8) := .up (by decide +kernel)
def s540a64 : PLift (inspect (g540.drop 64) 8) := .up (by decide +kernel)
def s540a72 : PLift (inspect (g540.drop 72) 8) := .up (by decide +kernel)
def s540a80 : PLift (inspect (g540.drop 80) 8) := .up (by decide +kernel)
def s540a88 : PLift (inspect (g540.drop 88) 8) := .up (by decide +kernel)
def s540a96 : PLift (inspect (g540.drop 96) 8) := .up (by decide +kernel)
def s540a104 : PLift (inspect (g540.drop 104) 8) := .up (by decide +kernel)
def s540a112 : PLift (inspect (g540.drop 112) 8) := .up (by decide +kernel)
def s540a120 : PLift (inspect (g540.drop 120) 8) := .up (by decide +kernel)
def s540a128 : PLift (inspect (g540.drop 128) 8) := .up (by decide +kernel)
def s540a136 : PLift (inspect (g540.drop 136) 8) := .up (by decide +kernel)
theorem tail540 : ∀ t, Win (540+24*t) :=
  affine_win 540 (by decide) b540 (by decide +kernel) (
    extend g540 0 8 s540a0.down (
    extend g540 8 8 s540a8.down (
    extend g540 16 8 s540a16.down (
    extend g540 24 8 s540a24.down (
    extend g540 32 8 s540a32.down (
    extend g540 40 8 s540a40.down (
    extend g540 48 8 s540a48.down (
    extend g540 56 8 s540a56.down (
    extend g540 64 8 s540a64.down (
    extend g540 72 8 s540a72.down (
    extend g540 80 8 s540a80.down (
    extend g540 88 8 s540a88.down (
    extend g540 96 8 s540a96.down (
    extend g540 104 8 s540a104.down (
    extend g540 112 8 s540a112.down (
    extend g540 120 8 s540a120.down (
    extend g540 128 8 s540a128.down (
    extend g540 136 8 s540a136.down (
    emptyCheck g540 144 (by decide +kernel))))))))))))))))))))
def b584 := readBlocks 82 0x841bac48e01000000000903fec4900100000000090402c48c010000000009c6460002010000000009040100040100000000090400000a010000000009040100180100000000090400000e010000000009040100220100000000090402001a01000000000904010024010000000009040000120100000000090401002a01000000000904020032010000000009348c93700100000000090401002c0100000000090400001601000000000903ffb42401482000010903ffb42701482000014903ffb42901482000018903ffb42b01182000c5c703ffbc5756182000c6c703ffbc6105182000c73703ffbc6502482000c77903ffbc6701482000c7b903ffbc6901482000c7f903ffbc6b01182001883703ffc46d411820018ad703ffc4810a4820024dc903ffc48301482003125903ffc4850100000000090400625201000000000904006254010000000009040172c4014820031279040172c3017820024deb04016a93587820018b0b040162754f782001886b0401626d04482000c8190401626b01482000c7d90401626901482000c7990401626701482000c7590401626501782000c6bb0401625f03782000c5bb0401625903182010c58704017aef55482010c5d904017af101182010c68704017af703482010c6d904017af901482010c72904017afb01482010c76904017afd01482010c7a904017aff01482010c7e904017b01011820124d9704018b3d9e18201312270401936d5848201312690401936f0100000000090400625601000000000903ffc4860100000000090400c48a010000000008d373937201000000000903ffc48801481ff3128903ffb42301781ff24dfb03ffabf358781ff0c84b03ff9bb79e481ff0c80903ff9bb501481ff0c7c903ff9bb301481ff0c78903ff9bb101481ff0c74903ff9baf01481ff0c6f903ff9bad01781ff0c64b03ff9ba703481ff0c5f903ff9ba501781ff001eb03ff937b55481ff0017903ff937901481ff0013903ff937701481ff000e903ff93750100000000090400001401000000000903ff00360100000000090400001001000000000903ff00340100000000090400000c01000000000903ff001e0100000000090400000801000000000903ff000601
def g584 := rows b584
def s584a0 : PLift (inspect (g584.drop 0) 8) := .up (by decide +kernel)
def s584a8 : PLift (inspect (g584.drop 8) 8) := .up (by decide +kernel)
def s584a16 : PLift (inspect (g584.drop 16) 8) := .up (by decide +kernel)
def s584a24 : PLift (inspect (g584.drop 24) 8) := .up (by decide +kernel)
def s584a32 : PLift (inspect (g584.drop 32) 8) := .up (by decide +kernel)
def s584a40 : PLift (inspect (g584.drop 40) 8) := .up (by decide +kernel)
def s584a48 : PLift (inspect (g584.drop 48) 8) := .up (by decide +kernel)
def s584a56 : PLift (inspect (g584.drop 56) 8) := .up (by decide +kernel)
def s584a64 : PLift (inspect (g584.drop 64) 8) := .up (by decide +kernel)
def s584a72 : PLift (inspect (g584.drop 72) 8) := .up (by decide +kernel)
def s584a80 : PLift (inspect (g584.drop 80) 8) := .up (by decide +kernel)
def s584a88 : PLift (inspect (g584.drop 88) 8) := .up (by decide +kernel)
def s584a96 : PLift (inspect (g584.drop 96) 8) := .up (by decide +kernel)
def s584a104 : PLift (inspect (g584.drop 104) 8) := .up (by decide +kernel)
def s584a112 : PLift (inspect (g584.drop 112) 8) := .up (by decide +kernel)
def s584a120 : PLift (inspect (g584.drop 120) 8) := .up (by decide +kernel)
def s584a128 : PLift (inspect (g584.drop 128) 8) := .up (by decide +kernel)
def s584a136 : PLift (inspect (g584.drop 136) 8) := .up (by decide +kernel)
def s584a144 : PLift (inspect (g584.drop 144) 8) := .up (by decide +kernel)
theorem tail584 : ∀ t, Win (584+24*t) :=
  affine_win 584 (by decide) b584 (by decide +kernel) (
    extend g584 0 8 s584a0.down (
    extend g584 8 8 s584a8.down (
    extend g584 16 8 s584a16.down (
    extend g584 24 8 s584a24.down (
    extend g584 32 8 s584a32.down (
    extend g584 40 8 s584a40.down (
    extend g584 48 8 s584a48.down (
    extend g584 56 8 s584a56.down (
    extend g584 64 8 s584a64.down (
    extend g584 72 8 s584a72.down (
    extend g584 80 8 s584a80.down (
    extend g584 88 8 s584a88.down (
    extend g584 96 8 s584a96.down (
    extend g584 104 8 s584a104.down (
    extend g584 112 8 s584a112.down (
    extend g584 120 8 s584a120.down (
    extend g584 128 8 s584a128.down (
    extend g584 136 8 s584a136.down (
    extend g584 144 8 s584a144.down (
    emptyCheck g584 152 (by decide +kernel)))))))))))))))))))))
def b628 := readBlocks 86 0x8418ec4e601000000000903fec4e80100000000090402c4e4010000000009c6720002010000000009040100040100000000090400000a010000000009040100180100000000090400000e010000000009040100220100000000090402001a01000000000904010024010000000009040000120100000000090401002a01000000000904020032010000000009349793b20100000000090401002c0100000000090400001601000000000903ffb47401482000010903ffb47701482000014903ffb47901482000018903ffb47b01182000c62703ffbcab58182000c72703ffbcb505182000c79703ffbcb902482000c7d903ffbcbb01482000c81903ffbcbd01482000c85903ffbcbf01482000c89903ffbcc10118200188d703ffc4c3411820018ba703ffc4d90b4820024ec903ffc4db0148200313b903ffc4dd0100000000090400627e01000000000904006280010000000009040172f80148200313d9040172f7017820024eeb04016ac35a7820018bdb040162a350782001890b0401629b04482000c8b90401629901482000c8790401629701482000c8390401629501482000c7f90401629301482000c7b90401629101782000c71b0401628b03782000c61b0401628503182010c5e704017b2757482010c63904017b2901182010c6e704017b2f03482010c73904017b3101482010c78904017b3301482010c7c904017b3501482010c80904017b3701482010c84904017b3901482010c88904017b3b011820124e9704018b7ba01820131387040193af5a48201313c9040193b10100000000090400628201000000000903ffc4de0100000000090400c4e2010000000008d36893b401000000000903ffc4e001481ff313e903ffb47301781ff24efb03ffac3f5a781ff0c8eb03ff9bffa0481ff0c8a903ff9bfd01481ff0c86903ff9bfb01481ff0c82903ff9bf901481ff0c7e903ff9bf701481ff0c7a903ff9bf501481ff0c75903ff9bf301781ff0c6ab03ff9bed03481ff0c65903ff9beb01781ff001eb03ff93bd57481ff0017903ff93bb01481ff0013903ff93b901481ff000e903ff93b70100000000090400001401000000000903ff00360100000000090400001001000000000903ff00340100000000090400000c01000000000903ff001e0100000000090400000801000000000903ff000601
def g628 := rows b628
def s628a0 : PLift (inspect (g628.drop 0) 8) := .up (by decide +kernel)
def s628a8 : PLift (inspect (g628.drop 8) 8) := .up (by decide +kernel)
def s628a16 : PLift (inspect (g628.drop 16) 8) := .up (by decide +kernel)
def s628a24 : PLift (inspect (g628.drop 24) 8) := .up (by decide +kernel)
def s628a32 : PLift (inspect (g628.drop 32) 8) := .up (by decide +kernel)
def s628a40 : PLift (inspect (g628.drop 40) 8) := .up (by decide +kernel)
def s628a48 : PLift (inspect (g628.drop 48) 8) := .up (by decide +kernel)
def s628a56 : PLift (inspect (g628.drop 56) 8) := .up (by decide +kernel)
def s628a64 : PLift (inspect (g628.drop 64) 8) := .up (by decide +kernel)
def s628a72 : PLift (inspect (g628.drop 72) 8) := .up (by decide +kernel)
def s628a80 : PLift (inspect (g628.drop 80) 8) := .up (by decide +kernel)
def s628a88 : PLift (inspect (g628.drop 88) 8) := .up (by decide +kernel)
def s628a96 : PLift (inspect (g628.drop 96) 8) := .up (by decide +kernel)
def s628a104 : PLift (inspect (g628.drop 104) 8) := .up (by decide +kernel)
def s628a112 : PLift (inspect (g628.drop 112) 8) := .up (by decide +kernel)
def s628a120 : PLift (inspect (g628.drop 120) 8) := .up (by decide +kernel)
def s628a128 : PLift (inspect (g628.drop 128) 8) := .up (by decide +kernel)
def s628a136 : PLift (inspect (g628.drop 136) 8) := .up (by decide +kernel)
def s628a144 : PLift (inspect (g628.drop 144) 8) := .up (by decide +kernel)
def s628a152 : PLift (inspect (g628.drop 152) 8) := .up (by decide +kernel)
theorem tail628 : ∀ t, Win (628+24*t) :=
  affine_win 628 (by decide) b628 (by decide +kernel) (
    extend g628 0 8 s628a0.down (
    extend g628 8 8 s628a8.down (
    extend g628 16 8 s628a16.down (
    extend g628 24 8 s628a24.down (
    extend g628 32 8 s628a32.down (
    extend g628 40 8 s628a40.down (
    extend g628 48 8 s628a48.down (
    extend g628 56 8 s628a56.down (
    extend g628 64 8 s628a64.down (
    extend g628 72 8 s628a72.down (
    extend g628 80 8 s628a80.down (
    extend g628 88 8 s628a88.down (
    extend g628 96 8 s628a96.down (
    extend g628 104 8 s628a104.down (
    extend g628 112 8 s628a112.down (
    extend g628 120 8 s628a120.down (
    extend g628 128 8 s628a128.down (
    extend g628 136 8 s628a136.down (
    extend g628 144 8 s628a144.down (
    extend g628 152 8 s628a152.down (
    emptyCheck g628 160 (by decide +kernel))))))))))))))))))))))
def b425 := readBlocks 70 0x84259c35001000000000903fec3520100000000090402c34e010000000009c5a70002010000000009040100040100000000090400000c0100000000090401001c0100000000090400000e010000000009040100220100000000090402001801000000000904010024010000000009040000120100000000090401002a0100000000093465928001000000000904020030010000000009040300360100000000090401002c0100000000090400001601000000000903ffb30201482000010903ffb30501482000014903ffb30701482000019903ffb30901182000c44703ffbb234d182000c57703ffbb2f0618200185e703ffc33342182001885703ffc343084820024a2903ffc345014820030d6903ffc347010000000009040061b4010000000009040061b601000000000904017206014820030d8904017205017820024a4b040169e351782001888b040161d149782001861b040161c705782000c56b040161c103782000c43b040161bb03182010c40704017a1f4c482010c45904017a2101182010c53704017a2904482010c58904017a2b0118201249f704018a59971820130d370401927b514820130d790401927f010000000009040092820100000000090401927c010000000009040061b801000000000903ffc3480100000000090400c34c010000000008d39b928401000000000903ffc34a01481ff30d9903ffb30101781ff24a5b03ffaadf51781ff0c5fb03ff9ab197481ff0c5a903ff9aaf01781ff0c4cb03ff9aa704481ff0c47903ff9aa501781ff0021b03ff928d4c781ff0017b03ff928902481ff0013903ff92870100000000090400001401000000000903ff003c0100000000090400001001000000000903ff003a01000000000903fe001e01000000000903ff00380100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g425 := rows b425
def s425a0 : PLift (inspect (g425.drop 0) 8) := .up (by decide +kernel)
def s425a8 : PLift (inspect (g425.drop 8) 8) := .up (by decide +kernel)
def s425a16 : PLift (inspect (g425.drop 16) 8) := .up (by decide +kernel)
def s425a24 : PLift (inspect (g425.drop 24) 8) := .up (by decide +kernel)
def s425a32 : PLift (inspect (g425.drop 32) 8) := .up (by decide +kernel)
def s425a40 : PLift (inspect (g425.drop 40) 8) := .up (by decide +kernel)
def s425a48 : PLift (inspect (g425.drop 48) 8) := .up (by decide +kernel)
def s425a56 : PLift (inspect (g425.drop 56) 8) := .up (by decide +kernel)
def s425a64 : PLift (inspect (g425.drop 64) 8) := .up (by decide +kernel)
def s425a72 : PLift (inspect (g425.drop 72) 8) := .up (by decide +kernel)
def s425a80 : PLift (inspect (g425.drop 80) 8) := .up (by decide +kernel)
def s425a88 : PLift (inspect (g425.drop 88) 8) := .up (by decide +kernel)
def s425a96 : PLift (inspect (g425.drop 96) 8) := .up (by decide +kernel)
def s425a104 : PLift (inspect (g425.drop 104) 8) := .up (by decide +kernel)
def s425a112 : PLift (inspect (g425.drop 112) 8) := .up (by decide +kernel)
theorem tail425 : ∀ t, Win (425+24*t) :=
  affine_win 425 (by decide) b425 (by decide +kernel) (
    extend g425 0 8 s425a0.down (
    extend g425 8 8 s425a8.down (
    extend g425 16 8 s425a16.down (
    extend g425 24 8 s425a24.down (
    extend g425 32 8 s425a32.down (
    extend g425 40 8 s425a40.down (
    extend g425 48 8 s425a48.down (
    extend g425 56 8 s425a56.down (
    extend g425 64 8 s425a64.down (
    extend g425 72 8 s425a72.down (
    extend g425 80 8 s425a80.down (
    extend g425 88 8 s425a88.down (
    extend g425 96 8 s425a96.down (
    extend g425 104 8 s425a104.down (
    extend g425 112 8 s425a112.down (
    emptyCheck g425 120 (by decide +kernel)))))))))))))))))
def b469 := readBlocks 74 0x8422dc3a801000000000903fec3aa0100000000090402c3a6010000000009c5d30002010000000009040100040100000000090400000c0100000000090401001c0100000000090400000e010000000009040100220100000000090402001801000000000904010024010000000009040000120100000000090401002a010000000009347092c201000000000904020030010000000009040300360100000000090401002c0100000000090400001601000000000903ffb35201482000010903ffb35501482000014903ffb35701482000019903ffb35901182000c4a703ffbb774f182000c5d703ffbb8306182000c64703ffbb8702182001868703ffc38941182001892703ffc39b094820024b2903ffc39d014820030ec903ffc39f010000000009040061e0010000000009040061e20100000000090401723a014820030ee904017239017820024b4b04016a1353782001895b040161ff4a78200186bb040161f505482000c669040161f301782000c5cb040161ed03782000c49b040161e703182010c46704017a574e482010c4b904017a5901182010c59704017a6104482010c5e904017a6301482010c63904017a65011820124af704018a97991820130e97040192bd534820130ed9040192c1010000000009040092c4010000000009040192be010000000009040061e401000000000903ffc3a00100000000090400c3a4010000000008d39092c601000000000903ffc3a201481ff30ef903ffb35101781ff24b5b03ffab2b53781ff0c69b03ff9af999481ff0c65903ff9af701481ff0c60903ff9af501781ff0c52b03ff9aed04481ff0c4d903ff9aeb01781ff0021b03ff92cf4e781ff0017b03ff92cb02481ff0013903ff92c90100000000090400001401000000000903ff003c0100000000090400001001000000000903ff003a01000000000903fe001e01000000000903ff00380100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g469 := rows b469
def s469a0 : PLift (inspect (g469.drop 0) 8) := .up (by decide +kernel)
def s469a8 : PLift (inspect (g469.drop 8) 8) := .up (by decide +kernel)
def s469a16 : PLift (inspect (g469.drop 16) 8) := .up (by decide +kernel)
def s469a24 : PLift (inspect (g469.drop 24) 8) := .up (by decide +kernel)
def s469a32 : PLift (inspect (g469.drop 32) 8) := .up (by decide +kernel)
def s469a40 : PLift (inspect (g469.drop 40) 8) := .up (by decide +kernel)
def s469a48 : PLift (inspect (g469.drop 48) 8) := .up (by decide +kernel)
def s469a56 : PLift (inspect (g469.drop 56) 8) := .up (by decide +kernel)
def s469a64 : PLift (inspect (g469.drop 64) 8) := .up (by decide +kernel)
def s469a72 : PLift (inspect (g469.drop 72) 8) := .up (by decide +kernel)
def s469a80 : PLift (inspect (g469.drop 80) 8) := .up (by decide +kernel)
def s469a88 : PLift (inspect (g469.drop 88) 8) := .up (by decide +kernel)
def s469a96 : PLift (inspect (g469.drop 96) 8) := .up (by decide +kernel)
def s469a104 : PLift (inspect (g469.drop 104) 8) := .up (by decide +kernel)
def s469a112 : PLift (inspect (g469.drop 112) 8) := .up (by decide +kernel)
def s469a120 : PLift (inspect (g469.drop 120) 8) := .up (by decide +kernel)
theorem tail469 : ∀ t, Win (469+24*t) :=
  affine_win 469 (by decide) b469 (by decide +kernel) (
    extend g469 0 8 s469a0.down (
    extend g469 8 8 s469a8.down (
    extend g469 16 8 s469a16.down (
    extend g469 24 8 s469a24.down (
    extend g469 32 8 s469a32.down (
    extend g469 40 8 s469a40.down (
    extend g469 48 8 s469a48.down (
    extend g469 56 8 s469a56.down (
    extend g469 64 8 s469a64.down (
    extend g469 72 8 s469a72.down (
    extend g469 80 8 s469a80.down (
    extend g469 88 8 s469a88.down (
    extend g469 96 8 s469a96.down (
    extend g469 104 8 s469a104.down (
    extend g469 112 8 s469a112.down (
    extend g469 120 8 s469a120.down (
    emptyCheck g469 128 (by decide +kernel))))))))))))))))))
def b513 := readBlocks 78 0x84201c40001000000000903fec4020100000000090402c3fe010000000009c5ff0002010000000009040100040100000000090400000c0100000000090401001c0100000000090400000e010000000009040100220100000000090402001801000000000904010024010000000009040000120100000000090401002a010000000009347b930401000000000904020030010000000009040300360100000000090401002c0100000000090400001601000000000903ffb3a201482000010903ffb3a501482000014903ffb3a701482000019903ffb3a901182000c50703ffbbcb51182000c63703ffbbd706182000c6a703ffbbdb02482000c6e903ffbbdd01182001872703ffc3df4118200189c703ffc3f30a4820024c2903ffc3f501482003102903ffc3f70100000000090400620c0100000000090400620e0100000000090401726e0148200310490401726d017820024c4b04016a435578200189fb0401622b4c782001875b0401622304482000c7090401622101482000c6c90401621f01782000c62b0401621903782000c4fb0401621303182010c4c704017a8f50482010c51904017a9101182010c5f704017a9904482010c64904017a9b01482010c69904017a9d01482010c6d904017a9f011820124bf704018ad59b1820130ff7040192ff5548201310390401930301000000000904009306010000000009040193000100000000090400621001000000000903ffc3f80100000000090400c3fc010000000008d385930801000000000903ffc3fa01481ff3105903ffb3a101781ff24c5b03ffab7755781ff0c73b03ff9b419b481ff0c6f903ff9b3f01481ff0c6b903ff9b3d01481ff0c66903ff9b3b01781ff0c58b03ff9b3304481ff0c53903ff9b3101781ff0021b03ff931150781ff0017b03ff930d02481ff0013903ff930b0100000000090400001401000000000903ff003c0100000000090400001001000000000903ff003a01000000000903fe001e01000000000903ff00380100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g513 := rows b513
def s513a0 : PLift (inspect (g513.drop 0) 8) := .up (by decide +kernel)
def s513a8 : PLift (inspect (g513.drop 8) 8) := .up (by decide +kernel)
def s513a16 : PLift (inspect (g513.drop 16) 8) := .up (by decide +kernel)
def s513a24 : PLift (inspect (g513.drop 24) 8) := .up (by decide +kernel)
def s513a32 : PLift (inspect (g513.drop 32) 8) := .up (by decide +kernel)
def s513a40 : PLift (inspect (g513.drop 40) 8) := .up (by decide +kernel)
def s513a48 : PLift (inspect (g513.drop 48) 8) := .up (by decide +kernel)
def s513a56 : PLift (inspect (g513.drop 56) 8) := .up (by decide +kernel)
def s513a64 : PLift (inspect (g513.drop 64) 8) := .up (by decide +kernel)
def s513a72 : PLift (inspect (g513.drop 72) 8) := .up (by decide +kernel)
def s513a80 : PLift (inspect (g513.drop 80) 8) := .up (by decide +kernel)
def s513a88 : PLift (inspect (g513.drop 88) 8) := .up (by decide +kernel)
def s513a96 : PLift (inspect (g513.drop 96) 8) := .up (by decide +kernel)
def s513a104 : PLift (inspect (g513.drop 104) 8) := .up (by decide +kernel)
def s513a112 : PLift (inspect (g513.drop 112) 8) := .up (by decide +kernel)
def s513a120 : PLift (inspect (g513.drop 120) 8) := .up (by decide +kernel)
def s513a128 : PLift (inspect (g513.drop 128) 8) := .up (by decide +kernel)
theorem tail513 : ∀ t, Win (513+24*t) :=
  affine_win 513 (by decide) b513 (by decide +kernel) (
    extend g513 0 8 s513a0.down (
    extend g513 8 8 s513a8.down (
    extend g513 16 8 s513a16.down (
    extend g513 24 8 s513a24.down (
    extend g513 32 8 s513a32.down (
    extend g513 40 8 s513a40.down (
    extend g513 48 8 s513a48.down (
    extend g513 56 8 s513a56.down (
    extend g513 64 8 s513a64.down (
    extend g513 72 8 s513a72.down (
    extend g513 80 8 s513a80.down (
    extend g513 88 8 s513a88.down (
    extend g513 96 8 s513a96.down (
    extend g513 104 8 s513a104.down (
    extend g513 112 8 s513a112.down (
    extend g513 120 8 s513a120.down (
    extend g513 128 8 s513a128.down (
    emptyCheck g513 136 (by decide +kernel)))))))))))))))))))
def b557 := readBlocks 82 0x841d5c45801000000000903fec45a0100000000090402c456010000000009c62b0002010000000009040100040100000000090400000c0100000000090401001c0100000000090400000e010000000009040100220100000000090402001801000000000904010024010000000009040000120100000000090401002a0100000000093486934601000000000904020030010000000009040300360100000000090401002c0100000000090400001601000000000903ffb3f201482000010903ffb3f501482000014903ffb3f701482000019903ffb3f901182000c56703ffbc1f53182000c69703ffbc2b06182000c70703ffbc2f02482000c74903ffbc3101482000c78903ffbc330118200187c703ffc435411820018a9703ffc44b0b4820024d2903ffc44d01482003118903ffc44f010000000009040062380100000000090400623a010000000009040172a20148200311a9040172a1017820024d4b04016a73577820018acb040162594d78200187fb0401625104482000c7a90401624f01482000c7690401624d01482000c7290401624b01782000c68b0401624503782000c55b0401623f03182010c52704017ac752482010c57904017ac901182010c65704017ad104482010c6a904017ad301482010c6f904017ad501482010c73904017ad701482010c77904017ad9011820124cf704018b139d1820131157040193415748201311990401934501000000000904009348010000000009040193420100000000090400623c01000000000903ffc4500100000000090400c454010000000008d37a934a01000000000903ffc45201481ff311b903ffb3f101781ff24d5b03ffabc357781ff0c7db03ff9b899d481ff0c79903ff9b8701481ff0c75903ff9b8501481ff0c71903ff9b8301481ff0c6c903ff9b8101781ff0c5eb03ff9b7904481ff0c59903ff9b7701781ff0021b03ff935352781ff0017b03ff934f02481ff0013903ff934d0100000000090400001401000000000903ff003c0100000000090400001001000000000903ff003a01000000000903fe001e01000000000903ff00380100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g557 := rows b557
def s557a0 : PLift (inspect (g557.drop 0) 8) := .up (by decide +kernel)
def s557a8 : PLift (inspect (g557.drop 8) 8) := .up (by decide +kernel)
def s557a16 : PLift (inspect (g557.drop 16) 8) := .up (by decide +kernel)
def s557a24 : PLift (inspect (g557.drop 24) 8) := .up (by decide +kernel)
def s557a32 : PLift (inspect (g557.drop 32) 8) := .up (by decide +kernel)
def s557a40 : PLift (inspect (g557.drop 40) 8) := .up (by decide +kernel)
def s557a48 : PLift (inspect (g557.drop 48) 8) := .up (by decide +kernel)
def s557a56 : PLift (inspect (g557.drop 56) 8) := .up (by decide +kernel)
def s557a64 : PLift (inspect (g557.drop 64) 8) := .up (by decide +kernel)
def s557a72 : PLift (inspect (g557.drop 72) 8) := .up (by decide +kernel)
def s557a80 : PLift (inspect (g557.drop 80) 8) := .up (by decide +kernel)
def s557a88 : PLift (inspect (g557.drop 88) 8) := .up (by decide +kernel)
def s557a96 : PLift (inspect (g557.drop 96) 8) := .up (by decide +kernel)
def s557a104 : PLift (inspect (g557.drop 104) 8) := .up (by decide +kernel)
def s557a112 : PLift (inspect (g557.drop 112) 8) := .up (by decide +kernel)
def s557a120 : PLift (inspect (g557.drop 120) 8) := .up (by decide +kernel)
def s557a128 : PLift (inspect (g557.drop 128) 8) := .up (by decide +kernel)
def s557a136 : PLift (inspect (g557.drop 136) 8) := .up (by decide +kernel)
theorem tail557 : ∀ t, Win (557+24*t) :=
  affine_win 557 (by decide) b557 (by decide +kernel) (
    extend g557 0 8 s557a0.down (
    extend g557 8 8 s557a8.down (
    extend g557 16 8 s557a16.down (
    extend g557 24 8 s557a24.down (
    extend g557 32 8 s557a32.down (
    extend g557 40 8 s557a40.down (
    extend g557 48 8 s557a48.down (
    extend g557 56 8 s557a56.down (
    extend g557 64 8 s557a64.down (
    extend g557 72 8 s557a72.down (
    extend g557 80 8 s557a80.down (
    extend g557 88 8 s557a88.down (
    extend g557 96 8 s557a96.down (
    extend g557 104 8 s557a104.down (
    extend g557 112 8 s557a112.down (
    extend g557 120 8 s557a120.down (
    extend g557 128 8 s557a128.down (
    extend g557 136 8 s557a136.down (
    emptyCheck g557 144 (by decide +kernel))))))))))))))))))))
def b601 := readBlocks 86 0x841a9c4b001000000000903fec4b20100000000090402c4ae010000000009c6570002010000000009040100040100000000090400000c0100000000090401001c0100000000090400000e010000000009040100220100000000090402001801000000000904010024010000000009040000120100000000090401002a0100000000093491938801000000000904020030010000000009040300360100000000090401002c0100000000090400001601000000000903ffb44201482000010903ffb44501482000014903ffb44701482000019903ffb44901182000c5c703ffbc7355182000c6f703ffbc7f06182000c76703ffbc8302482000c7a903ffbc8501482000c7e903ffbc8701482000c82903ffbc8901182001886703ffc48b411820018b3703ffc4a30c4820024e2903ffc4a50148200312e903ffc4a70100000000090400626401000000000904006266010000000009040172d6014820031309040172d5017820024e4b04016aa3597820018b6b040162854f782001889b0401627f03482000c8490401627d01482000c8090401627b01482000c7c90401627901482000c7890401627701782000c6eb0401627103782000c5bb0401626b03182010c58704017aff54482010c5d904017b0101182010c6b704017b0904482010c70904017b0b01482010c75904017b0d01482010c79904017b0f01482010c7d904017b1101482010c81904017b13011820124df704018b519f18201312b7040193835948201312f9040193870100000000090400938a010000000009040193840100000000090400626801000000000903ffc4a80100000000090400c4ac010000000008d36f938c01000000000903ffc4aa01481ff3131903ffb44101781ff24e5b03ffac0f59781ff0c87b03ff9bd19f481ff0c83903ff9bcf01481ff0c7f903ff9bcd01481ff0c7b903ff9bcb01481ff0c77903ff9bc901481ff0c72903ff9bc701781ff0c64b03ff9bbf04481ff0c5f903ff9bbd01781ff0021b03ff939554781ff0017b03ff939102481ff0013903ff938f0100000000090400001401000000000903ff003c0100000000090400001001000000000903ff003a01000000000903fe001e01000000000903ff00380100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g601 := rows b601
def s601a0 : PLift (inspect (g601.drop 0) 8) := .up (by decide +kernel)
def s601a8 : PLift (inspect (g601.drop 8) 8) := .up (by decide +kernel)
def s601a16 : PLift (inspect (g601.drop 16) 8) := .up (by decide +kernel)
def s601a24 : PLift (inspect (g601.drop 24) 8) := .up (by decide +kernel)
def s601a32 : PLift (inspect (g601.drop 32) 8) := .up (by decide +kernel)
def s601a40 : PLift (inspect (g601.drop 40) 8) := .up (by decide +kernel)
def s601a48 : PLift (inspect (g601.drop 48) 8) := .up (by decide +kernel)
def s601a56 : PLift (inspect (g601.drop 56) 8) := .up (by decide +kernel)
def s601a64 : PLift (inspect (g601.drop 64) 8) := .up (by decide +kernel)
def s601a72 : PLift (inspect (g601.drop 72) 8) := .up (by decide +kernel)
def s601a80 : PLift (inspect (g601.drop 80) 8) := .up (by decide +kernel)
def s601a88 : PLift (inspect (g601.drop 88) 8) := .up (by decide +kernel)
def s601a96 : PLift (inspect (g601.drop 96) 8) := .up (by decide +kernel)
def s601a104 : PLift (inspect (g601.drop 104) 8) := .up (by decide +kernel)
def s601a112 : PLift (inspect (g601.drop 112) 8) := .up (by decide +kernel)
def s601a120 : PLift (inspect (g601.drop 120) 8) := .up (by decide +kernel)
def s601a128 : PLift (inspect (g601.drop 128) 8) := .up (by decide +kernel)
def s601a136 : PLift (inspect (g601.drop 136) 8) := .up (by decide +kernel)
def s601a144 : PLift (inspect (g601.drop 144) 8) := .up (by decide +kernel)
theorem tail601 : ∀ t, Win (601+24*t) :=
  affine_win 601 (by decide) b601 (by decide +kernel) (
    extend g601 0 8 s601a0.down (
    extend g601 8 8 s601a8.down (
    extend g601 16 8 s601a16.down (
    extend g601 24 8 s601a24.down (
    extend g601 32 8 s601a32.down (
    extend g601 40 8 s601a40.down (
    extend g601 48 8 s601a48.down (
    extend g601 56 8 s601a56.down (
    extend g601 64 8 s601a64.down (
    extend g601 72 8 s601a72.down (
    extend g601 80 8 s601a80.down (
    extend g601 88 8 s601a88.down (
    extend g601 96 8 s601a96.down (
    extend g601 104 8 s601a104.down (
    extend g601 112 8 s601a112.down (
    extend g601 120 8 s601a120.down (
    extend g601 128 8 s601a128.down (
    extend g601 136 8 s601a136.down (
    extend g601 144 8 s601a144.down (
    emptyCheck g601 152 (by decide +kernel)))))))))))))))))))))
def b645 := readBlocks 90 0x8417dc50801000000000903fec50a0100000000090402c506010000000009c6830002010000000009040100040100000000090400000c0100000000090401001c0100000000090400000e010000000009040100220100000000090402001801000000000904010024010000000009040000120100000000090401002a010000000009349c93ca01000000000904020030010000000009040300360100000000090401002c0100000000090400001601000000000903ffb49201482000010903ffb49501482000014903ffb49701482000019903ffb49901182000c62703ffbcc757182000c75703ffbcd306182000c7c703ffbcd702482000c80903ffbcd901482000c84903ffbcdb01482000c88903ffbcdd01482000c8c903ffbcdf01182001890703ffc4e1411820018c0703ffc4fb0d4820024f2903ffc4fd01482003144903ffc4ff01000000000904006290010000000009040062920100000000090401730a01482003146904017309017820024f4b04016ad35b7820018c3b040162b350782001893b040162ad03482000c8e9040162ab01482000c8a9040162a901482000c869040162a701482000c829040162a501482000c7e9040162a301782000c74b0401629d03782000c61b0401629703182010c5e704017b3756482010c63904017b3901182010c71704017b4104482010c76904017b4301482010c7b904017b4501482010c7f904017b4701482010c83904017b4901482010c87904017b4b01482010c8b904017b4d011820124ef704018b8fa11820131417040193c55b4820131459040193c9010000000009040093cc010000000009040193c60100000000090400629401000000000903ffc5000100000000090400c504010000000008d36493ce01000000000903ffc50201481ff3147903ffb49101781ff24f5b03ffac5b5b781ff0c91b03ff9c19a1481ff0c8d903ff9c1701481ff0c89903ff9c1501481ff0c85903ff9c1301481ff0c81903ff9c1101481ff0c7d903ff9c0f01481ff0c78903ff9c0d01781ff0c6ab03ff9c0504481ff0c65903ff9c0301781ff0021b03ff93d756781ff0017b03ff93d302481ff0013903ff93d10100000000090400001401000000000903ff003c0100000000090400001001000000000903ff003a01000000000903fe001e01000000000903ff00380100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g645 := rows b645
def s645a0 : PLift (inspect (g645.drop 0) 8) := .up (by decide +kernel)
def s645a8 : PLift (inspect (g645.drop 8) 8) := .up (by decide +kernel)
def s645a16 : PLift (inspect (g645.drop 16) 8) := .up (by decide +kernel)
def s645a24 : PLift (inspect (g645.drop 24) 8) := .up (by decide +kernel)
def s645a32 : PLift (inspect (g645.drop 32) 8) := .up (by decide +kernel)
def s645a40 : PLift (inspect (g645.drop 40) 8) := .up (by decide +kernel)
def s645a48 : PLift (inspect (g645.drop 48) 8) := .up (by decide +kernel)
def s645a56 : PLift (inspect (g645.drop 56) 8) := .up (by decide +kernel)
def s645a64 : PLift (inspect (g645.drop 64) 8) := .up (by decide +kernel)
def s645a72 : PLift (inspect (g645.drop 72) 8) := .up (by decide +kernel)
def s645a80 : PLift (inspect (g645.drop 80) 8) := .up (by decide +kernel)
def s645a88 : PLift (inspect (g645.drop 88) 8) := .up (by decide +kernel)
def s645a96 : PLift (inspect (g645.drop 96) 8) := .up (by decide +kernel)
def s645a104 : PLift (inspect (g645.drop 104) 8) := .up (by decide +kernel)
def s645a112 : PLift (inspect (g645.drop 112) 8) := .up (by decide +kernel)
def s645a120 : PLift (inspect (g645.drop 120) 8) := .up (by decide +kernel)
def s645a128 : PLift (inspect (g645.drop 128) 8) := .up (by decide +kernel)
def s645a136 : PLift (inspect (g645.drop 136) 8) := .up (by decide +kernel)
def s645a144 : PLift (inspect (g645.drop 144) 8) := .up (by decide +kernel)
def s645a152 : PLift (inspect (g645.drop 152) 8) := .up (by decide +kernel)
theorem tail645 : ∀ t, Win (645+24*t) :=
  affine_win 645 (by decide) b645 (by decide +kernel) (
    extend g645 0 8 s645a0.down (
    extend g645 8 8 s645a8.down (
    extend g645 16 8 s645a16.down (
    extend g645 24 8 s645a24.down (
    extend g645 32 8 s645a32.down (
    extend g645 40 8 s645a40.down (
    extend g645 48 8 s645a48.down (
    extend g645 56 8 s645a56.down (
    extend g645 64 8 s645a64.down (
    extend g645 72 8 s645a72.down (
    extend g645 80 8 s645a80.down (
    extend g645 88 8 s645a88.down (
    extend g645 96 8 s645a96.down (
    extend g645 104 8 s645a104.down (
    extend g645 112 8 s645a112.down (
    extend g645 120 8 s645a120.down (
    extend g645 128 8 s645a128.down (
    extend g645 136 8 s645a136.down (
    extend g645 144 8 s645a144.down (
    extend g645 152 8 s645a152.down (
    emptyCheck g645 160 (by decide +kernel))))))))))))))))))))))
def b226 := readBlocks 63 0x84320c1c201000000000903fec1c40100000000090402c1c0010000000009c4e00002010000000009040100040100000000090400000e0100000000090401001801000000000934359152010000000009040000120100000000090401001e0100000000090400001601000000000903ffb1920148200000e903ffb19501482000012903ffb19701182000c24703ffb9a145182000c2b703ffb9a50218200182f703ffc1a74118200184a703ffc1b306482002452903ffc1b501482002456903ffc1b70148200306f903ffc1b9010000000009040060e6010000000009040060e8010000000009040171120148200307190401711101782002458b04016901484820024549040168ff0178200184db040160fb42782001832b040160f503482000c2d9040160f301782000c23b040160ed03182010c2070401791f46482010c2590401792101482010c2a9040179230118201244f70401893b8c48201245390401893d0118201306c70401914d48482013070904019151010000000009040091540100000000090401914e010000000009040060ea01000000000903ffc1ba0100000000090400c1be010000000008d3cb915601000000000903ffc1bc01481ff3072903ffb19101781ff2459b03ffa98148481ff2455903ffa97f01781ff0c30b03ff99678c481ff0c2c903ff996501481ff0c27903ff996301781ff0019b03ff915b44481ff0013903ff91590100000000090400001401000000000903ff002c0100000000090400001001000000000903ff002a0100000000090400000c01000000000903ff00200100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g226 := rows b226
def s226a0 : PLift (inspect (g226.drop 0) 8) := .up (by decide +kernel)
def s226a8 : PLift (inspect (g226.drop 8) 8) := .up (by decide +kernel)
def s226a16 : PLift (inspect (g226.drop 16) 8) := .up (by decide +kernel)
def s226a24 : PLift (inspect (g226.drop 24) 8) := .up (by decide +kernel)
def s226a32 : PLift (inspect (g226.drop 32) 8) := .up (by decide +kernel)
def s226a40 : PLift (inspect (g226.drop 40) 8) := .up (by decide +kernel)
def s226a48 : PLift (inspect (g226.drop 48) 8) := .up (by decide +kernel)
def s226a56 : PLift (inspect (g226.drop 56) 8) := .up (by decide +kernel)
def s226a64 : PLift (inspect (g226.drop 64) 8) := .up (by decide +kernel)
def s226a72 : PLift (inspect (g226.drop 72) 8) := .up (by decide +kernel)
def s226a80 : PLift (inspect (g226.drop 80) 8) := .up (by decide +kernel)
def s226a88 : PLift (inspect (g226.drop 88) 8) := .up (by decide +kernel)
def s226a96 : PLift (inspect (g226.drop 96) 8) := .up (by decide +kernel)
def s226a104 : PLift (inspect (g226.drop 104) 8) := .up (by decide +kernel)
theorem tail226 : ∀ t, Win (226+24*t) :=
  affine_win 226 (by decide) b226 (by decide +kernel) (
    extend g226 0 8 s226a0.down (
    extend g226 8 8 s226a8.down (
    extend g226 16 8 s226a16.down (
    extend g226 24 8 s226a24.down (
    extend g226 32 8 s226a32.down (
    extend g226 40 8 s226a40.down (
    extend g226 48 8 s226a48.down (
    extend g226 56 8 s226a56.down (
    extend g226 64 8 s226a64.down (
    extend g226 72 8 s226a72.down (
    extend g226 80 8 s226a80.down (
    extend g226 88 8 s226a88.down (
    extend g226 96 8 s226a96.down (
    extend g226 104 8 s226a104.down (
    emptyCheck g226 112 (by decide +kernel))))))))))))))))
def b270 := readBlocks 67 0x842f4c21a01000000000903fec21c0100000000090402c218010000000009c50c0002010000000009040100040100000000090400000e0100000000090401001801000000000934409194010000000009040000120100000000090401001e0100000000090400001601000000000903ffb1e20148200000e903ffb1e501482000012903ffb1e701182000c2a703ffb9f547182000c31703ffb9f902482000c35903ffb9fb01182001839703ffc1fd41182001857703ffc20b07482002462903ffc20d01482002466903ffc20f01482003085903ffc2110100000000090400611201000000000904006114010000000009040171460148200308790401714501782002468b040169314a48200246490401692f0178200185ab040161294378200183cb0401612303482000c3790401612101482000c3390401611f01782000c29b0401611903182010c2670401795748482010c2b90401795901482010c3090401795b01482010c3490401795d0118201245f7040189798e48201246390401897b0118201308270401918f4a48201308690401919301000000000904009196010000000009040191900100000000090400611601000000000903ffc2120100000000090400c216010000000008d3c0919801000000000903ffc21401481ff3088903ffb1e101781ff2469b03ffa9cd4a481ff2465903ffa9cb01781ff0c3ab03ff99af8e481ff0c36903ff99ad01481ff0c32903ff99ab01481ff0c2d903ff99a901781ff0019b03ff919d46481ff0013903ff919b0100000000090400001401000000000903ff002c0100000000090400001001000000000903ff002a0100000000090400000c01000000000903ff00200100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g270 := rows b270
def s270a0 : PLift (inspect (g270.drop 0) 8) := .up (by decide +kernel)
def s270a8 : PLift (inspect (g270.drop 8) 8) := .up (by decide +kernel)
def s270a16 : PLift (inspect (g270.drop 16) 8) := .up (by decide +kernel)
def s270a24 : PLift (inspect (g270.drop 24) 8) := .up (by decide +kernel)
def s270a32 : PLift (inspect (g270.drop 32) 8) := .up (by decide +kernel)
def s270a40 : PLift (inspect (g270.drop 40) 8) := .up (by decide +kernel)
def s270a48 : PLift (inspect (g270.drop 48) 8) := .up (by decide +kernel)
def s270a56 : PLift (inspect (g270.drop 56) 8) := .up (by decide +kernel)
def s270a64 : PLift (inspect (g270.drop 64) 8) := .up (by decide +kernel)
def s270a72 : PLift (inspect (g270.drop 72) 8) := .up (by decide +kernel)
def s270a80 : PLift (inspect (g270.drop 80) 8) := .up (by decide +kernel)
def s270a88 : PLift (inspect (g270.drop 88) 8) := .up (by decide +kernel)
def s270a96 : PLift (inspect (g270.drop 96) 8) := .up (by decide +kernel)
def s270a104 : PLift (inspect (g270.drop 104) 8) := .up (by decide +kernel)
def s270a112 : PLift (inspect (g270.drop 112) 8) := .up (by decide +kernel)
theorem tail270 : ∀ t, Win (270+24*t) :=
  affine_win 270 (by decide) b270 (by decide +kernel) (
    extend g270 0 8 s270a0.down (
    extend g270 8 8 s270a8.down (
    extend g270 16 8 s270a16.down (
    extend g270 24 8 s270a24.down (
    extend g270 32 8 s270a32.down (
    extend g270 40 8 s270a40.down (
    extend g270 48 8 s270a48.down (
    extend g270 56 8 s270a56.down (
    extend g270 64 8 s270a64.down (
    extend g270 72 8 s270a72.down (
    extend g270 80 8 s270a80.down (
    extend g270 88 8 s270a88.down (
    extend g270 96 8 s270a96.down (
    extend g270 104 8 s270a104.down (
    extend g270 112 8 s270a112.down (
    emptyCheck g270 120 (by decide +kernel)))))))))))))))))
def b314 := readBlocks 71 0x842c8c27201000000000903fec2740100000000090402c270010000000009c5380002010000000009040100040100000000090400000e01000000000904010018010000000009344b91d6010000000009040000120100000000090401001e0100000000090400001601000000000903ffb2320148200000e903ffb23501482000012903ffb23701182000c30703ffba4949182000c37703ffba4d02482000c3b903ffba4f01482000c3f903ffba5101182001843703ffc25341182001861703ffc26308482002472903ffc26501482002476903ffc2670148200309b903ffc2690100000000090400613e010000000009040061400100000000090401717a0148200309d90401717901782002478b040169614c48200247490401695f01782001864b0401615545782001846b0401615102482000c4190401614f01482000c3d90401614d01482000c3990401614b01782000c2fb0401614503182010c2c70401798f4a482010c3190401799101482010c3690401799301482010c3a90401799501482010c3e9040179970118201246f7040189b7904820124739040189b9011820130987040191d14c48201309c9040191d5010000000009040091d8010000000009040191d20100000000090400614201000000000903ffc26a0100000000090400c26e010000000008d3b591da01000000000903ffc26c01481ff309e903ffb23101781ff2479b03ffaa194c481ff2475903ffaa1701781ff0c44b03ff99f790481ff0c40903ff99f501481ff0c3c903ff99f301481ff0c38903ff99f101481ff0c33903ff99ef01781ff0019b03ff91df48481ff0013903ff91dd0100000000090400001401000000000903ff002c0100000000090400001001000000000903ff002a0100000000090400000c01000000000903ff00200100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g314 := rows b314
def s314a0 : PLift (inspect (g314.drop 0) 8) := .up (by decide +kernel)
def s314a8 : PLift (inspect (g314.drop 8) 8) := .up (by decide +kernel)
def s314a16 : PLift (inspect (g314.drop 16) 8) := .up (by decide +kernel)
def s314a24 : PLift (inspect (g314.drop 24) 8) := .up (by decide +kernel)
def s314a32 : PLift (inspect (g314.drop 32) 8) := .up (by decide +kernel)
def s314a40 : PLift (inspect (g314.drop 40) 8) := .up (by decide +kernel)
def s314a48 : PLift (inspect (g314.drop 48) 8) := .up (by decide +kernel)
def s314a56 : PLift (inspect (g314.drop 56) 8) := .up (by decide +kernel)
def s314a64 : PLift (inspect (g314.drop 64) 8) := .up (by decide +kernel)
def s314a72 : PLift (inspect (g314.drop 72) 8) := .up (by decide +kernel)
def s314a80 : PLift (inspect (g314.drop 80) 8) := .up (by decide +kernel)
def s314a88 : PLift (inspect (g314.drop 88) 8) := .up (by decide +kernel)
def s314a96 : PLift (inspect (g314.drop 96) 8) := .up (by decide +kernel)
def s314a104 : PLift (inspect (g314.drop 104) 8) := .up (by decide +kernel)
def s314a112 : PLift (inspect (g314.drop 112) 8) := .up (by decide +kernel)
def s314a120 : PLift (inspect (g314.drop 120) 8) := .up (by decide +kernel)
theorem tail314 : ∀ t, Win (314+24*t) :=
  affine_win 314 (by decide) b314 (by decide +kernel) (
    extend g314 0 8 s314a0.down (
    extend g314 8 8 s314a8.down (
    extend g314 16 8 s314a16.down (
    extend g314 24 8 s314a24.down (
    extend g314 32 8 s314a32.down (
    extend g314 40 8 s314a40.down (
    extend g314 48 8 s314a48.down (
    extend g314 56 8 s314a56.down (
    extend g314 64 8 s314a64.down (
    extend g314 72 8 s314a72.down (
    extend g314 80 8 s314a80.down (
    extend g314 88 8 s314a88.down (
    extend g314 96 8 s314a96.down (
    extend g314 104 8 s314a104.down (
    extend g314 112 8 s314a112.down (
    extend g314 120 8 s314a120.down (
    emptyCheck g314 128 (by decide +kernel))))))))))))))))))
def b358 := readBlocks 75 0x8429cc2ca01000000000903fec2cc0100000000090402c2c8010000000009c5640002010000000009040100040100000000090400000e0100000000090401001801000000000934569218010000000009040000120100000000090401001e0100000000090400001601000000000903ffb2820148200000e903ffb28501482000012903ffb28701182000c36703ffba9d4b182000c3d703ffbaa102482000c41903ffbaa301482000c45903ffbaa501482000c49903ffbaa70118200184d703ffc2a94118200186e703ffc2bb09482002482903ffc2bd01482002486903ffc2bf014820030b1903ffc2c10100000000090400616a0100000000090400616c010000000009040171ae014820030b39040171ad01782002488b040169914e48200248490401698f01782001871b0401618346782001850b0401617f02482000c4b90401617d01482000c4790401617b01482000c4390401617901482000c3f90401617701782000c35b0401617103182010c327040179c74c482010c379040179c901482010c3c9040179cb01482010c409040179cd01482010c449040179cf01482010c489040179d10118201247f7040189f5924820124839040189f7011820130ae7040192134e4820130b29040192170100000000090400921a010000000009040192140100000000090400616e01000000000903ffc2c20100000000090400c2c6010000000008d3aa921c01000000000903ffc2c401481ff30b4903ffb28101781ff2489b03ffaa654e481ff2485903ffaa6301781ff0c4eb03ff9a3f92481ff0c4a903ff9a3d01481ff0c46903ff9a3b01481ff0c42903ff9a3901481ff0c3e903ff9a3701481ff0c39903ff9a3501781ff0019b03ff92214a481ff0013903ff921f0100000000090400001401000000000903ff002c0100000000090400001001000000000903ff002a0100000000090400000c01000000000903ff00200100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g358 := rows b358
def s358a0 : PLift (inspect (g358.drop 0) 8) := .up (by decide +kernel)
def s358a8 : PLift (inspect (g358.drop 8) 8) := .up (by decide +kernel)
def s358a16 : PLift (inspect (g358.drop 16) 8) := .up (by decide +kernel)
def s358a24 : PLift (inspect (g358.drop 24) 8) := .up (by decide +kernel)
def s358a32 : PLift (inspect (g358.drop 32) 8) := .up (by decide +kernel)
def s358a40 : PLift (inspect (g358.drop 40) 8) := .up (by decide +kernel)
def s358a48 : PLift (inspect (g358.drop 48) 8) := .up (by decide +kernel)
def s358a56 : PLift (inspect (g358.drop 56) 8) := .up (by decide +kernel)
def s358a64 : PLift (inspect (g358.drop 64) 8) := .up (by decide +kernel)
def s358a72 : PLift (inspect (g358.drop 72) 8) := .up (by decide +kernel)
def s358a80 : PLift (inspect (g358.drop 80) 8) := .up (by decide +kernel)
def s358a88 : PLift (inspect (g358.drop 88) 8) := .up (by decide +kernel)
def s358a96 : PLift (inspect (g358.drop 96) 8) := .up (by decide +kernel)
def s358a104 : PLift (inspect (g358.drop 104) 8) := .up (by decide +kernel)
def s358a112 : PLift (inspect (g358.drop 112) 8) := .up (by decide +kernel)
def s358a120 : PLift (inspect (g358.drop 120) 8) := .up (by decide +kernel)
def s358a128 : PLift (inspect (g358.drop 128) 8) := .up (by decide +kernel)
theorem tail358 : ∀ t, Win (358+24*t) :=
  affine_win 358 (by decide) b358 (by decide +kernel) (
    extend g358 0 8 s358a0.down (
    extend g358 8 8 s358a8.down (
    extend g358 16 8 s358a16.down (
    extend g358 24 8 s358a24.down (
    extend g358 32 8 s358a32.down (
    extend g358 40 8 s358a40.down (
    extend g358 48 8 s358a48.down (
    extend g358 56 8 s358a56.down (
    extend g358 64 8 s358a64.down (
    extend g358 72 8 s358a72.down (
    extend g358 80 8 s358a80.down (
    extend g358 88 8 s358a88.down (
    extend g358 96 8 s358a96.down (
    extend g358 104 8 s358a104.down (
    extend g358 112 8 s358a112.down (
    extend g358 120 8 s358a120.down (
    extend g358 128 8 s358a128.down (
    emptyCheck g358 136 (by decide +kernel)))))))))))))))))))
def b402 := readBlocks 79 0x84270c32201000000000903fec3240100000000090402c320010000000009c5900002010000000009040100040100000000090400000e010000000009040100180100000000093461925a010000000009040000120100000000090401001e0100000000090400001601000000000903ffb2d20148200000e903ffb2d501482000012903ffb2d701182000c3c703ffbaf14d182000c43703ffbaf502482000c47903ffbaf701482000c4b903ffbaf901482000c4f903ffbafb01482000c53903ffbafd01182001857703ffc2ff41182001878703ffc3130a482002492903ffc31501482002496903ffc317014820030c7903ffc3190100000000090400619601000000000904006198010000000009040171e2014820030c99040171e101782002498b040169c1504820024949040169bf0178200187bb040161af4848200185a9040161ad01482000c559040161ab01482000c519040161a901482000c4d9040161a701482000c499040161a501482000c459040161a301782000c3bb0401619d03182010c387040179ff4e482010c3d904017a0101482010c42904017a0301482010c46904017a0501482010c4a904017a0701482010c4e904017a0901482010c52904017a0b0118201248f704018a3394482012493904018a35011820130c4704019255504820130c89040192590100000000090400925c010000000009040192560100000000090400619a01000000000903ffc31a0100000000090400c31e010000000008d39f925e01000000000903ffc31c01481ff30ca903ffb2d101781ff2499b03ffaab150481ff2495903ffaaaf01781ff0c58b03ff9a8794481ff0c54903ff9a8501481ff0c50903ff9a8301481ff0c4c903ff9a8101481ff0c48903ff9a7f01481ff0c44903ff9a7d01481ff0c3f903ff9a7b01781ff0019b03ff92634c481ff0013903ff92610100000000090400001401000000000903ff002c0100000000090400001001000000000903ff002a0100000000090400000c01000000000903ff00200100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g402 := rows b402
def s402a0 : PLift (inspect (g402.drop 0) 8) := .up (by decide +kernel)
def s402a8 : PLift (inspect (g402.drop 8) 8) := .up (by decide +kernel)
def s402a16 : PLift (inspect (g402.drop 16) 8) := .up (by decide +kernel)
def s402a24 : PLift (inspect (g402.drop 24) 8) := .up (by decide +kernel)
def s402a32 : PLift (inspect (g402.drop 32) 8) := .up (by decide +kernel)
def s402a40 : PLift (inspect (g402.drop 40) 8) := .up (by decide +kernel)
def s402a48 : PLift (inspect (g402.drop 48) 8) := .up (by decide +kernel)
def s402a56 : PLift (inspect (g402.drop 56) 8) := .up (by decide +kernel)
def s402a64 : PLift (inspect (g402.drop 64) 8) := .up (by decide +kernel)
def s402a72 : PLift (inspect (g402.drop 72) 8) := .up (by decide +kernel)
def s402a80 : PLift (inspect (g402.drop 80) 8) := .up (by decide +kernel)
def s402a88 : PLift (inspect (g402.drop 88) 8) := .up (by decide +kernel)
def s402a96 : PLift (inspect (g402.drop 96) 8) := .up (by decide +kernel)
def s402a104 : PLift (inspect (g402.drop 104) 8) := .up (by decide +kernel)
def s402a112 : PLift (inspect (g402.drop 112) 8) := .up (by decide +kernel)
def s402a120 : PLift (inspect (g402.drop 120) 8) := .up (by decide +kernel)
def s402a128 : PLift (inspect (g402.drop 128) 8) := .up (by decide +kernel)
def s402a136 : PLift (inspect (g402.drop 136) 8) := .up (by decide +kernel)
theorem tail402 : ∀ t, Win (402+24*t) :=
  affine_win 402 (by decide) b402 (by decide +kernel) (
    extend g402 0 8 s402a0.down (
    extend g402 8 8 s402a8.down (
    extend g402 16 8 s402a16.down (
    extend g402 24 8 s402a24.down (
    extend g402 32 8 s402a32.down (
    extend g402 40 8 s402a40.down (
    extend g402 48 8 s402a48.down (
    extend g402 56 8 s402a56.down (
    extend g402 64 8 s402a64.down (
    extend g402 72 8 s402a72.down (
    extend g402 80 8 s402a80.down (
    extend g402 88 8 s402a88.down (
    extend g402 96 8 s402a96.down (
    extend g402 104 8 s402a104.down (
    extend g402 112 8 s402a112.down (
    extend g402 120 8 s402a120.down (
    extend g402 128 8 s402a128.down (
    extend g402 136 8 s402a136.down (
    emptyCheck g402 144 (by decide +kernel))))))))))))))))))))
def b446 := readBlocks 83 0x84244c37a01000000000903fec37c0100000000090402c378010000000009c5bc0002010000000009040100040100000000090400000e01000000000904010018010000000009346c929c010000000009040000120100000000090401001e0100000000090400001601000000000903ffb3220148200000e903ffb32501482000012903ffb32701182000c42703ffbb454f182000c49703ffbb4902482000c4d903ffbb4b01482000c51903ffbb4d01482000c55903ffbb4f01482000c59903ffbb5101482000c5d903ffbb5301182001861703ffc35541182001885703ffc36b0b4820024a2903ffc36d014820024a6903ffc36f014820030dd903ffc371010000000009040061c2010000000009040061c401000000000904017216014820030df904017215017820024a8b040169f1524820024a49040169ef01782001888b040161dd494820018649040161db01482000c5f9040161d901482000c5b9040161d701482000c579040161d501482000c539040161d301482000c4f9040161d101482000c4b9040161cf01782000c41b040161c903182010c3e704017a3750482010c43904017a3901482010c48904017a3b01482010c4c904017a3d01482010c50904017a3f01482010c54904017a4101482010c58904017a4301482010c5c904017a450118201249f704018a71964820124a3904018a73011820130da704019297524820130de90401929b0100000000090400929e01000000000904019298010000000009040061c601000000000903ffc3720100000000090400c376010000000008d39492a001000000000903ffc37401481ff30e0903ffb32101781ff24a9b03ffaafd52481ff24a5903ffaafb01781ff0c62b03ff9acf96481ff0c5e903ff9acd01481ff0c5a903ff9acb01481ff0c56903ff9ac901481ff0c52903ff9ac701481ff0c4e903ff9ac501481ff0c4a903ff9ac301481ff0c45903ff9ac101781ff0019b03ff92a54e481ff0013903ff92a30100000000090400001401000000000903ff002c0100000000090400001001000000000903ff002a0100000000090400000c01000000000903ff00200100000000090400000a01000000000903ff001a0100000000090400000801000000000903ff000601
def g446 := rows b446
def s446a0 : PLift (inspect (g446.drop 0) 8) := .up (by decide +kernel)
def s446a8 : PLift (inspect (g446.drop 8) 8) := .up (by decide +kernel)
def s446a16 : PLift (inspect (g446.drop 16) 8) := .up (by decide +kernel)
def s446a24 : PLift (inspect (g446.drop 24) 8) := .up (by decide +kernel)
def s446a32 : PLift (inspect (g446.drop 32) 8) := .up (by decide +kernel)
def s446a40 : PLift (inspect (g446.drop 40) 8) := .up (by decide +kernel)
def s446a48 : PLift (inspect (g446.drop 48) 8) := .up (by decide +kernel)
def s446a56 : PLift (inspect (g446.drop 56) 8) := .up (by decide +kernel)
def s446a64 : PLift (inspect (g446.drop 64) 8) := .up (by decide +kernel)
def s446a72 : PLift (inspect (g446.drop 72) 8) := .up (by decide +kernel)
def s446a80 : PLift (inspect (g446.drop 80) 8) := .up (by decide +kernel)
def s446a88 : PLift (inspect (g446.drop 88) 8) := .up (by decide +kernel)
def s446a96 : PLift (inspect (g446.drop 96) 8) := .up (by decide +kernel)
def s446a104 : PLift (inspect (g446.drop 104) 8) := .up (by decide +kernel)
def s446a112 : PLift (inspect (g446.drop 112) 8) := .up (by decide +kernel)
def s446a120 : PLift (inspect (g446.drop 120) 8) := .up (by decide +kernel)
def s446a128 : PLift (inspect (g446.drop 128) 8) := .up (by decide +kernel)
def s446a136 : PLift (inspect (g446.drop 136) 8) := .up (by decide +kernel)
def s446a144 : PLift (inspect (g446.drop 144) 8) := .up (by decide +kernel)
theorem tail446 : ∀ t, Win (446+24*t) :=
  affine_win 446 (by decide) b446 (by decide +kernel) (
    extend g446 0 8 s446a0.down (
    extend g446 8 8 s446a8.down (
    extend g446 16 8 s446a16.down (
    extend g446 24 8 s446a24.down (
    extend g446 32 8 s446a32.down (
    extend g446 40 8 s446a40.down (
    extend g446 48 8 s446a48.down (
    extend g446 56 8 s446a56.down (
    extend g446 64 8 s446a64.down (
    extend g446 72 8 s446a72.down (
    extend g446 80 8 s446a80.down (
    extend g446 88 8 s446a88.down (
    extend g446 96 8 s446a96.down (
    extend g446 104 8 s446a104.down (
    extend g446 112 8 s446a112.down (
    extend g446 120 8 s446a120.down (
    extend g446 128 8 s446a128.down (
    extend g446 136 8 s446a136.down (
    extend g446 144 8 s446a144.down (
    emptyCheck g446 152 (by decide +kernel)))))))))))))))))))))
def b343 := readBlocks 70 0x842abc2ac01000000000903fec2ae0100000000090402c2aa010000000009c5550002010000000009040100040100000000090400000c0100000000090401001a0100000000090400000e0100000000090401002001000000000904020028010000000009345192040100000000090401002201000000000904020036010000000009040000100100000000090401002c01000000000904000014010000000009040100320100000000090400001801000000000903ffb26c0148200000f903ffb26f01482000013903ffb27101482000018903ffb27301182000c37703ffba874a182000c4a703ffba930618200184e703ffc2954118200186f703ffc29d04482002483903ffc29f01482002487903ffc2a1014820030ac903ffc2a30100000000090400616001000000000904006162010000000009040171a4014820030ae9040171a301782002489b0401698b4c48200248590401698901782001872b0401617d46782001851b0401616f07482000c4c90401616d01782000c36b0401616703182010c337040179b548482010c389040179b701182010c497040179c1051820124807040189e5924820124849040189e7011820130a97040191ff4c4820130ad90401920301000000000904009206010000000009040192000100000000090400616401000000000903ffc2a40100000000090400c2a8010000000008d3af920801000000000903ffc2a601481ff30af903ffb26b01781ff248ab03ffaa534c481ff2486903ffaa5101781ff0c4fb03ff9a2d92781ff0c3fb03ff9a2305481ff0c3a903ff9a2101781ff001db03ff920f49481ff0017903ff920d01481ff0012903ff920b0100000000090400001601000000000903ff00340100000000090400001201000000000903ff002a0100000000090400000a01000000000903ff001c0100000000090400000801000000000903ff000601
def g343 := rows b343
def s343a0 : PLift (inspect (g343.drop 0) 8) := .up (by decide +kernel)
def s343a8 : PLift (inspect (g343.drop 8) 8) := .up (by decide +kernel)
def s343a16 : PLift (inspect (g343.drop 16) 8) := .up (by decide +kernel)
def s343a24 : PLift (inspect (g343.drop 24) 8) := .up (by decide +kernel)
def s343a32 : PLift (inspect (g343.drop 32) 8) := .up (by decide +kernel)
def s343a40 : PLift (inspect (g343.drop 40) 8) := .up (by decide +kernel)
def s343a48 : PLift (inspect (g343.drop 48) 8) := .up (by decide +kernel)
def s343a56 : PLift (inspect (g343.drop 56) 8) := .up (by decide +kernel)
def s343a64 : PLift (inspect (g343.drop 64) 8) := .up (by decide +kernel)
def s343a72 : PLift (inspect (g343.drop 72) 8) := .up (by decide +kernel)
def s343a80 : PLift (inspect (g343.drop 80) 8) := .up (by decide +kernel)
def s343a88 : PLift (inspect (g343.drop 88) 8) := .up (by decide +kernel)
def s343a96 : PLift (inspect (g343.drop 96) 8) := .up (by decide +kernel)
def s343a104 : PLift (inspect (g343.drop 104) 8) := .up (by decide +kernel)
def s343a112 : PLift (inspect (g343.drop 112) 8) := .up (by decide +kernel)
theorem tail343 : ∀ t, Win (343+24*t) :=
  affine_win 343 (by decide) b343 (by decide +kernel) (
    extend g343 0 8 s343a0.down (
    extend g343 8 8 s343a8.down (
    extend g343 16 8 s343a16.down (
    extend g343 24 8 s343a24.down (
    extend g343 32 8 s343a32.down (
    extend g343 40 8 s343a40.down (
    extend g343 48 8 s343a48.down (
    extend g343 56 8 s343a56.down (
    extend g343 64 8 s343a64.down (
    extend g343 72 8 s343a72.down (
    extend g343 80 8 s343a80.down (
    extend g343 88 8 s343a88.down (
    extend g343 96 8 s343a96.down (
    extend g343 104 8 s343a104.down (
    extend g343 112 8 s343a112.down (
    emptyCheck g343 120 (by decide +kernel)))))))))))))))))
def b387 := readBlocks 74 0x8427fc30401000000000903fec3060100000000090402c302010000000009c5810002010000000009040100040100000000090400000c0100000000090401001a0100000000090400000e0100000000090401002001000000000904020028010000000009345c92460100000000090401002201000000000904020036010000000009040000100100000000090401002c01000000000904000014010000000009040100320100000000090400001801000000000903ffb2bc0148200000f903ffb2bf01482000013903ffb2c101482000018903ffb2c301182000c3d703ffbadb4c182000c50703ffbae706482000c54903ffbae901182001858703ffc2eb4118200187c703ffc2f505482002493903ffc2f701482002497903ffc2f9014820030c2903ffc2fb0100000000090400618c0100000000090400618e010000000009040171d8014820030c49040171d701782002499b040169bb4e4820024959040169b90178200187fb040161ab4778200185bb0401619d07482000c5690401619b01482000c5290401619901782000c3cb0401619303182010c397040179ed4a482010c3e9040179ef01182010c4f7040179f905482010c539040179fb01182012490704018a2394482012494904018a25011820130bf7040192414e4820130c390401924501000000000904009248010000000009040192420100000000090400619001000000000903ffc2fc0100000000090400c300010000000008d3a4924a01000000000903ffc2fe01481ff30c5903ffb2bb01781ff249ab03ffaa9f4e481ff2496903ffaa9d01781ff0c59b03ff9a7594481ff0c55903ff9a7301781ff0c45b03ff9a6905481ff0c40903ff9a6701781ff001db03ff92514b481ff0017903ff924f01481ff0012903ff924d0100000000090400001601000000000903ff00340100000000090400001201000000000903ff002a0100000000090400000a01000000000903ff001c0100000000090400000801000000000903ff000601
def g387 := rows b387
def s387a0 : PLift (inspect (g387.drop 0) 8) := .up (by decide +kernel)
def s387a8 : PLift (inspect (g387.drop 8) 8) := .up (by decide +kernel)
def s387a16 : PLift (inspect (g387.drop 16) 8) := .up (by decide +kernel)
def s387a24 : PLift (inspect (g387.drop 24) 8) := .up (by decide +kernel)
def s387a32 : PLift (inspect (g387.drop 32) 8) := .up (by decide +kernel)
def s387a40 : PLift (inspect (g387.drop 40) 8) := .up (by decide +kernel)
def s387a48 : PLift (inspect (g387.drop 48) 8) := .up (by decide +kernel)
def s387a56 : PLift (inspect (g387.drop 56) 8) := .up (by decide +kernel)
def s387a64 : PLift (inspect (g387.drop 64) 8) := .up (by decide +kernel)
def s387a72 : PLift (inspect (g387.drop 72) 8) := .up (by decide +kernel)
def s387a80 : PLift (inspect (g387.drop 80) 8) := .up (by decide +kernel)
def s387a88 : PLift (inspect (g387.drop 88) 8) := .up (by decide +kernel)
def s387a96 : PLift (inspect (g387.drop 96) 8) := .up (by decide +kernel)
def s387a104 : PLift (inspect (g387.drop 104) 8) := .up (by decide +kernel)
def s387a112 : PLift (inspect (g387.drop 112) 8) := .up (by decide +kernel)
def s387a120 : PLift (inspect (g387.drop 120) 8) := .up (by decide +kernel)
theorem tail387 : ∀ t, Win (387+24*t) :=
  affine_win 387 (by decide) b387 (by decide +kernel) (
    extend g387 0 8 s387a0.down (
    extend g387 8 8 s387a8.down (
    extend g387 16 8 s387a16.down (
    extend g387 24 8 s387a24.down (
    extend g387 32 8 s387a32.down (
    extend g387 40 8 s387a40.down (
    extend g387 48 8 s387a48.down (
    extend g387 56 8 s387a56.down (
    extend g387 64 8 s387a64.down (
    extend g387 72 8 s387a72.down (
    extend g387 80 8 s387a80.down (
    extend g387 88 8 s387a88.down (
    extend g387 96 8 s387a96.down (
    extend g387 104 8 s387a104.down (
    extend g387 112 8 s387a112.down (
    extend g387 120 8 s387a120.down (
    emptyCheck g387 128 (by decide +kernel))))))))))))))))))
def b431 := readBlocks 78 0x84253c35c01000000000903fec35e0100000000090402c35a010000000009c5ad0002010000000009040100040100000000090400000c0100000000090401001a0100000000090400000e0100000000090401002001000000000904020028010000000009346792880100000000090401002201000000000904020036010000000009040000100100000000090401002c01000000000904000014010000000009040100320100000000090400001801000000000903ffb30c0148200000f903ffb30f01482000013903ffb31101482000018903ffb31301182000c43703ffbb2f4e182000c56703ffbb3b06482000c5a903ffbb3d01482000c5e903ffbb3f01182001862703ffc34141182001886703ffc34d064820024a3903ffc34f014820024a7903ffc351014820030d8903ffc353010000000009040061b8010000000009040061ba0100000000090401720c014820030da90401720b017820024a9b040169eb504820024a59040169e901782001889b040161d749782001865b040161cb06482000c609040161c901482000c5c9040161c701482000c589040161c501782000c42b040161bf03182010c3f704017a254c482010c44904017a2701182010c55704017a3105482010c59904017a3301482010c5d904017a35011820124a0704018a61964820124a4904018a63011820130d5704019283504820130d99040192870100000000090400928a01000000000904019284010000000009040061bc01000000000903ffc3540100000000090400c358010000000008d399928c01000000000903ffc35601481ff30db903ffb30b01781ff24aab03ffaaeb50481ff24a6903ffaae901781ff0c63b03ff9abd96481ff0c5f903ff9abb01481ff0c5b903ff9ab901781ff0c4bb03ff9aaf05481ff0c46903ff9aad01781ff001db03ff92934d481ff0017903ff929101481ff0012903ff928f0100000000090400001601000000000903ff00340100000000090400001201000000000903ff002a0100000000090400000a01000000000903ff001c0100000000090400000801000000000903ff000601
def g431 := rows b431
def s431a0 : PLift (inspect (g431.drop 0) 8) := .up (by decide +kernel)
def s431a8 : PLift (inspect (g431.drop 8) 8) := .up (by decide +kernel)
def s431a16 : PLift (inspect (g431.drop 16) 8) := .up (by decide +kernel)
def s431a24 : PLift (inspect (g431.drop 24) 8) := .up (by decide +kernel)
def s431a32 : PLift (inspect (g431.drop 32) 8) := .up (by decide +kernel)
def s431a40 : PLift (inspect (g431.drop 40) 8) := .up (by decide +kernel)
def s431a48 : PLift (inspect (g431.drop 48) 8) := .up (by decide +kernel)
def s431a56 : PLift (inspect (g431.drop 56) 8) := .up (by decide +kernel)
def s431a64 : PLift (inspect (g431.drop 64) 8) := .up (by decide +kernel)
def s431a72 : PLift (inspect (g431.drop 72) 8) := .up (by decide +kernel)
def s431a80 : PLift (inspect (g431.drop 80) 8) := .up (by decide +kernel)
def s431a88 : PLift (inspect (g431.drop 88) 8) := .up (by decide +kernel)
def s431a96 : PLift (inspect (g431.drop 96) 8) := .up (by decide +kernel)
def s431a104 : PLift (inspect (g431.drop 104) 8) := .up (by decide +kernel)
def s431a112 : PLift (inspect (g431.drop 112) 8) := .up (by decide +kernel)
def s431a120 : PLift (inspect (g431.drop 120) 8) := .up (by decide +kernel)
def s431a128 : PLift (inspect (g431.drop 128) 8) := .up (by decide +kernel)
theorem tail431 : ∀ t, Win (431+24*t) :=
  affine_win 431 (by decide) b431 (by decide +kernel) (
    extend g431 0 8 s431a0.down (
    extend g431 8 8 s431a8.down (
    extend g431 16 8 s431a16.down (
    extend g431 24 8 s431a24.down (
    extend g431 32 8 s431a32.down (
    extend g431 40 8 s431a40.down (
    extend g431 48 8 s431a48.down (
    extend g431 56 8 s431a56.down (
    extend g431 64 8 s431a64.down (
    extend g431 72 8 s431a72.down (
    extend g431 80 8 s431a80.down (
    extend g431 88 8 s431a88.down (
    extend g431 96 8 s431a96.down (
    extend g431 104 8 s431a104.down (
    extend g431 112 8 s431a112.down (
    extend g431 120 8 s431a120.down (
    extend g431 128 8 s431a128.down (
    emptyCheck g431 136 (by decide +kernel)))))))))))))))))))
def b475 := readBlocks 82 0x84227c3b401000000000903fec3b60100000000090402c3b2010000000009c5d90002010000000009040100040100000000090400000c0100000000090401001a0100000000090400000e0100000000090401002001000000000904020028010000000009347292ca0100000000090401002201000000000904020036010000000009040000100100000000090401002c01000000000904000014010000000009040100320100000000090400001801000000000903ffb35c0148200000f903ffb35f01482000013903ffb36101482000018903ffb36301182000c49703ffbb8350182000c5c703ffbb8f06482000c60903ffbb9101482000c64903ffbb9301482000c68903ffbb950118200186c703ffc39741182001893703ffc3a5074820024b3903ffc3a7014820024b7903ffc3a9014820030ee903ffc3ab010000000009040061e4010000000009040061e601000000000904017240014820030f090401723f017820024b9b04016a1b524820024b5904016a1901782001896b040162054a78200186fb040161f906482000c6a9040161f701482000c669040161f501482000c629040161f301482000c5e9040161f101782000c48b040161eb03182010c45704017a5d4e482010c4a904017a5f01182010c5b704017a6905482010c5f904017a6b01482010c63904017a6d01482010c67904017a6f011820124b0704018a9f984820124b4904018aa1011820130eb7040192c5524820130ef9040192c9010000000009040092cc010000000009040192c6010000000009040061e801000000000903ffc3ac0100000000090400c3b0010000000008d38e92ce01000000000903ffc3ae01481ff30f1903ffb35b01781ff24bab03ffab3752481ff24b6903ffab3501781ff0c6db03ff9b0598481ff0c69903ff9b0301481ff0c65903ff9b0101481ff0c61903ff9aff01781ff0c51b03ff9af505481ff0c4c903ff9af301781ff001db03ff92d54f481ff0017903ff92d301481ff0012903ff92d10100000000090400001601000000000903ff00340100000000090400001201000000000903ff002a0100000000090400000a01000000000903ff001c0100000000090400000801000000000903ff000601
def g475 := rows b475
def s475a0 : PLift (inspect (g475.drop 0) 8) := .up (by decide +kernel)
def s475a8 : PLift (inspect (g475.drop 8) 8) := .up (by decide +kernel)
def s475a16 : PLift (inspect (g475.drop 16) 8) := .up (by decide +kernel)
def s475a24 : PLift (inspect (g475.drop 24) 8) := .up (by decide +kernel)
def s475a32 : PLift (inspect (g475.drop 32) 8) := .up (by decide +kernel)
def s475a40 : PLift (inspect (g475.drop 40) 8) := .up (by decide +kernel)
def s475a48 : PLift (inspect (g475.drop 48) 8) := .up (by decide +kernel)
def s475a56 : PLift (inspect (g475.drop 56) 8) := .up (by decide +kernel)
def s475a64 : PLift (inspect (g475.drop 64) 8) := .up (by decide +kernel)
def s475a72 : PLift (inspect (g475.drop 72) 8) := .up (by decide +kernel)
def s475a80 : PLift (inspect (g475.drop 80) 8) := .up (by decide +kernel)
def s475a88 : PLift (inspect (g475.drop 88) 8) := .up (by decide +kernel)
def s475a96 : PLift (inspect (g475.drop 96) 8) := .up (by decide +kernel)
def s475a104 : PLift (inspect (g475.drop 104) 8) := .up (by decide +kernel)
def s475a112 : PLift (inspect (g475.drop 112) 8) := .up (by decide +kernel)
def s475a120 : PLift (inspect (g475.drop 120) 8) := .up (by decide +kernel)
def s475a128 : PLift (inspect (g475.drop 128) 8) := .up (by decide +kernel)
def s475a136 : PLift (inspect (g475.drop 136) 8) := .up (by decide +kernel)
theorem tail475 : ∀ t, Win (475+24*t) :=
  affine_win 475 (by decide) b475 (by decide +kernel) (
    extend g475 0 8 s475a0.down (
    extend g475 8 8 s475a8.down (
    extend g475 16 8 s475a16.down (
    extend g475 24 8 s475a24.down (
    extend g475 32 8 s475a32.down (
    extend g475 40 8 s475a40.down (
    extend g475 48 8 s475a48.down (
    extend g475 56 8 s475a56.down (
    extend g475 64 8 s475a64.down (
    extend g475 72 8 s475a72.down (
    extend g475 80 8 s475a80.down (
    extend g475 88 8 s475a88.down (
    extend g475 96 8 s475a96.down (
    extend g475 104 8 s475a104.down (
    extend g475 112 8 s475a112.down (
    extend g475 120 8 s475a120.down (
    extend g475 128 8 s475a128.down (
    extend g475 136 8 s475a136.down (
    emptyCheck g475 144 (by decide +kernel))))))))))))))))))))
def b519 := readBlocks 86 0x841fbc40c01000000000903fec40e0100000000090402c40a010000000009c6050002010000000009040100040100000000090400000c0100000000090401001a0100000000090400000e0100000000090401002001000000000904020028010000000009347d930c0100000000090401002201000000000904020036010000000009040000100100000000090401002c01000000000904000014010000000009040100320100000000090400001801000000000903ffb3ac0148200000f903ffb3af01482000013903ffb3b101482000018903ffb3b301182000c4f703ffbbd752182000c62703ffbbe306482000c66903ffbbe501482000c6a903ffbbe701482000c6e903ffbbe901482000c72903ffbbeb01182001876703ffc3ed4118200189d703ffc3fd084820024c3903ffc3ff014820024c7903ffc40101482003104903ffc40301000000000904006210010000000009040062120100000000090401727401482003106904017273017820024c9b04016a4b544820024c5904016a49017820018a0b040162314c782001879b0401622705482000c7490401622501482000c7090401622301482000c6c90401622101482000c6890401621f01482000c6490401621d01782000c4eb0401621703182010c4b704017a9550482010c50904017a9701182010c61704017aa105482010c65904017aa301482010c69904017aa501482010c6d904017aa701482010c71904017aa9011820124c0704018add9a4820124c4904018adf011820131017040193075448201310590401930b0100000000090400930e010000000009040193080100000000090400621401000000000903ffc4040100000000090400c408010000000008d383931001000000000903ffc40601481ff3107903ffb3ab01781ff24cab03ffab8354481ff24c6903ffab8101781ff0c77b03ff9b4d9a481ff0c73903ff9b4b01481ff0c6f903ff9b4901481ff0c6b903ff9b4701481ff0c67903ff9b4501781ff0c57b03ff9b3b05481ff0c52903ff9b3901781ff001db03ff931751481ff0017903ff931501481ff0012903ff93130100000000090400001601000000000903ff00340100000000090400001201000000000903ff002a0100000000090400000a01000000000903ff001c0100000000090400000801000000000903ff000601
def g519 := rows b519
def s519a0 : PLift (inspect (g519.drop 0) 8) := .up (by decide +kernel)
def s519a8 : PLift (inspect (g519.drop 8) 8) := .up (by decide +kernel)
def s519a16 : PLift (inspect (g519.drop 16) 8) := .up (by decide +kernel)
def s519a24 : PLift (inspect (g519.drop 24) 8) := .up (by decide +kernel)
def s519a32 : PLift (inspect (g519.drop 32) 8) := .up (by decide +kernel)
def s519a40 : PLift (inspect (g519.drop 40) 8) := .up (by decide +kernel)
def s519a48 : PLift (inspect (g519.drop 48) 8) := .up (by decide +kernel)
def s519a56 : PLift (inspect (g519.drop 56) 8) := .up (by decide +kernel)
def s519a64 : PLift (inspect (g519.drop 64) 8) := .up (by decide +kernel)
def s519a72 : PLift (inspect (g519.drop 72) 8) := .up (by decide +kernel)
def s519a80 : PLift (inspect (g519.drop 80) 8) := .up (by decide +kernel)
def s519a88 : PLift (inspect (g519.drop 88) 8) := .up (by decide +kernel)
def s519a96 : PLift (inspect (g519.drop 96) 8) := .up (by decide +kernel)
def s519a104 : PLift (inspect (g519.drop 104) 8) := .up (by decide +kernel)
def s519a112 : PLift (inspect (g519.drop 112) 8) := .up (by decide +kernel)
def s519a120 : PLift (inspect (g519.drop 120) 8) := .up (by decide +kernel)
def s519a128 : PLift (inspect (g519.drop 128) 8) := .up (by decide +kernel)
def s519a136 : PLift (inspect (g519.drop 136) 8) := .up (by decide +kernel)
def s519a144 : PLift (inspect (g519.drop 144) 8) := .up (by decide +kernel)
theorem tail519 : ∀ t, Win (519+24*t) :=
  affine_win 519 (by decide) b519 (by decide +kernel) (
    extend g519 0 8 s519a0.down (
    extend g519 8 8 s519a8.down (
    extend g519 16 8 s519a16.down (
    extend g519 24 8 s519a24.down (
    extend g519 32 8 s519a32.down (
    extend g519 40 8 s519a40.down (
    extend g519 48 8 s519a48.down (
    extend g519 56 8 s519a56.down (
    extend g519 64 8 s519a64.down (
    extend g519 72 8 s519a72.down (
    extend g519 80 8 s519a80.down (
    extend g519 88 8 s519a88.down (
    extend g519 96 8 s519a96.down (
    extend g519 104 8 s519a104.down (
    extend g519 112 8 s519a112.down (
    extend g519 120 8 s519a120.down (
    extend g519 128 8 s519a128.down (
    extend g519 136 8 s519a136.down (
    extend g519 144 8 s519a144.down (
    emptyCheck g519 152 (by decide +kernel)))))))))))))))))))))
def b563 := readBlocks 90 0x841cfc46401000000000903fec4660100000000090402c462010000000009c6310002010000000009040100040100000000090400000c0100000000090401001a0100000000090400000e01000000000904010020010000000009040200280100000000093488934e0100000000090401002201000000000904020036010000000009040000100100000000090401002c01000000000904000014010000000009040100320100000000090400001801000000000903ffb3fc0148200000f903ffb3ff01482000013903ffb40101482000018903ffb40301182000c55703ffbc2b54182000c68703ffbc3706482000c6c903ffbc3901482000c70903ffbc3b01482000c74903ffbc3d01482000c78903ffbc3f01482000c7c903ffbc4101182001880703ffc443411820018aa703ffc455094820024d3903ffc457014820024d7903ffc4590148200311a903ffc45b0100000000090400623c0100000000090400623e010000000009040172a80148200311c9040172a7017820024d9b04016a7b564820024d5904016a79017820018adb0401625f4d782001883b0401625505482000c7e90401625301482000c7a90401625101482000c7690401624f01482000c7290401624d01482000c6e90401624b01482000c6a90401624901782000c54b0401624303182010c51704017acd52482010c56904017acf01182010c67704017ad905482010c6b904017adb01482010c6f904017add01482010c73904017adf01482010c77904017ae101482010c7b904017ae3011820124d0704018b1b9c4820124d4904018b1d011820131177040193495648201311b90401934d010000000009040093500100000000090401934a0100000000090400624001000000000903ffc45c0100000000090400c460010000000008d378935201000000000903ffc45e01481ff311d903ffb3fb01781ff24dab03ffabcf56481ff24d6903ffabcd01781ff0c81b03ff9b959c481ff0c7d903ff9b9301481ff0c79903ff9b9101481ff0c75903ff9b8f01481ff0c71903ff9b8d01481ff0c6d903ff9b8b01781ff0c5db03ff9b8105481ff0c58903ff9b7f01781ff001db03ff935953481ff0017903ff935701481ff0012903ff93550100000000090400001601000000000903ff00340100000000090400001201000000000903ff002a0100000000090400000a01000000000903ff001c0100000000090400000801000000000903ff000601
def g563 := rows b563
def s563a0 : PLift (inspect (g563.drop 0) 8) := .up (by decide +kernel)
def s563a8 : PLift (inspect (g563.drop 8) 8) := .up (by decide +kernel)
def s563a16 : PLift (inspect (g563.drop 16) 8) := .up (by decide +kernel)
def s563a24 : PLift (inspect (g563.drop 24) 8) := .up (by decide +kernel)
def s563a32 : PLift (inspect (g563.drop 32) 8) := .up (by decide +kernel)
def s563a40 : PLift (inspect (g563.drop 40) 8) := .up (by decide +kernel)
def s563a48 : PLift (inspect (g563.drop 48) 8) := .up (by decide +kernel)
def s563a56 : PLift (inspect (g563.drop 56) 8) := .up (by decide +kernel)
def s563a64 : PLift (inspect (g563.drop 64) 8) := .up (by decide +kernel)
def s563a72 : PLift (inspect (g563.drop 72) 8) := .up (by decide +kernel)
def s563a80 : PLift (inspect (g563.drop 80) 8) := .up (by decide +kernel)
def s563a88 : PLift (inspect (g563.drop 88) 8) := .up (by decide +kernel)
def s563a96 : PLift (inspect (g563.drop 96) 8) := .up (by decide +kernel)
def s563a104 : PLift (inspect (g563.drop 104) 8) := .up (by decide +kernel)
def s563a112 : PLift (inspect (g563.drop 112) 8) := .up (by decide +kernel)
def s563a120 : PLift (inspect (g563.drop 120) 8) := .up (by decide +kernel)
def s563a128 : PLift (inspect (g563.drop 128) 8) := .up (by decide +kernel)
def s563a136 : PLift (inspect (g563.drop 136) 8) := .up (by decide +kernel)
def s563a144 : PLift (inspect (g563.drop 144) 8) := .up (by decide +kernel)
def s563a152 : PLift (inspect (g563.drop 152) 8) := .up (by decide +kernel)
theorem tail563 : ∀ t, Win (563+24*t) :=
  affine_win 563 (by decide) b563 (by decide +kernel) (
    extend g563 0 8 s563a0.down (
    extend g563 8 8 s563a8.down (
    extend g563 16 8 s563a16.down (
    extend g563 24 8 s563a24.down (
    extend g563 32 8 s563a32.down (
    extend g563 40 8 s563a40.down (
    extend g563 48 8 s563a48.down (
    extend g563 56 8 s563a56.down (
    extend g563 64 8 s563a64.down (
    extend g563 72 8 s563a72.down (
    extend g563 80 8 s563a80.down (
    extend g563 88 8 s563a88.down (
    extend g563 96 8 s563a96.down (
    extend g563 104 8 s563a104.down (
    extend g563 112 8 s563a112.down (
    extend g563 120 8 s563a120.down (
    extend g563 128 8 s563a128.down (
    extend g563 136 8 s563a136.down (
    extend g563 144 8 s563a144.down (
    extend g563 152 8 s563a152.down (
    emptyCheck g563 160 (by decide +kernel))))))))))))))))))))))
end LP

section
-- Upper bound adapted from proofs/oeis-a288249.R1.H1.lean by @longvvy.
-- https://github.com/lefttosolve2/open-math-agents/tree/82f38815c37a674003173ec42a45d8365bdc8872
-- Left to Solve. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. This adaptation uses the parent statement directly
-- and states the bound as a lemma instead of a standalone solution.

-- Credit: @longvvy

open Finset OMA.S_oeis_a288249

/-!
We use signed vertical crossings on the integer grid. Their sum is the
shoelace sum. The nonintersection condition gives a discrete turning
identity at vertices and bounds the absolute crossing count elsewhere.
After removing the square perimeter, only a constant deficit remains.

If the deficit is too small, the first two rows and columns at each
side force four long edges. A corner incident to a link from this frame
to the interior uses up the entire available deficit. The other three
corners must then be shared, which is incompatible with the two coordinate
permutations.
-/

namespace LatinPolygon

abbrev Pt := ℤ × ℤ

def det (a b c : Pt) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def s (x : ℤ) : ℤ := if x < 0 then -1 else if 0 < x then 1 else 0

-- The half-open convention counts the right endpoint of a projected edge.
def jump (a b p : Pt) : ℤ :=
  (if a.1 < p.1 then 1 else 0) - (if b.1 < p.1 then 1 else 0)

def ray (a b p : Pt) : ℤ := s (det a b p) * |jump a b p|

lemma rot (a b c : Pt) : det a b c = det b c a := by unfold det; ring
lemma flip (a b c : Pt) : det b a c = -det a b c := by unfold det; ring

lemma sneg (x : ℤ) : s (-x) = -s x := by unfold s; split_ifs <;> omega

lemma ray_rev (a b p : Pt) : ray b a p = -ray a b p := by
  simp only [ray, flip a b, sneg, jump, abs_sub_comm (if b.1 < p.1 then (1 : ℤ) else 0)]
  ring

lemma ray_self (a b : Pt) : ray a b a = 0 ∧ ray a b b = 0 := by
  simp [ray, det, s, mul_comm]

lemma inner_sign {a b c d : Pt} {t : ℤ}
    (hc : 0 < t * det a b c) (hd : 0 < t * det a b d)
    (hl : c.1 < a.1) (hr : a.1 < d.1) :
    0 < -(t * (b.1 - a.1)) * det c d a := by
  have e : -(t * (b.1 - a.1)) * det c d a =
      (d.1 - a.1) * (t * det a b c) + (a.1 - c.1) * (t * det a b d) := by
    unfold det
    ring
  rw [e]
  exact add_pos (mul_pos (by omega) hc) (mul_pos (by omega) hd)

lemma pos_s {x : ℤ} (h : 0 < x) : s x = 1 := by unfold s; split_ifs <;> omega
lemma neg_s {x : ℤ} (h : x < 0) : s x = -1 := by simp [s, h]

lemma side_ray {a b c d : Pt} {t : ℤ}
    (hc : 0 < t * det a b c) (hd : 0 < t * det a b d)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) :
    ray c d a = s (-(t * (b.1 - a.1))) * jump c d a := by
  have aux : ∀ u v : Pt, 0 < t * det a b u → 0 < t * det a b v →
      u.1 < a.1 → a.1 < v.1 → ray u v a = s (-(t * (b.1 - a.1))) := by
    intro u v hu hv hlu hrv
    have h := inner_sign hu hv hlu hrv
    simp only [ray, jump, if_pos hlu, if_neg (not_lt.mpr hrv.le), sub_zero, abs_one, mul_one]
    rcases mul_pos_iff.mp h with h | h
    · rw [pos_s h.1, pos_s h.2]
    · rw [neg_s h.1, neg_s h.2]
  rcases lt_or_gt_of_ne hac with h | h <;> rcases lt_or_gt_of_ne had with k | k
  · simp [ray, jump, h.not_gt, k.not_gt]
  · rw [ray_rev, aux d c hd hc k h]
    simp [jump, h.not_gt, k]
  · rw [aux c d hc hd h k]
    simp [jump, h, k.not_gt]
  · simp [ray, jump, h, k]

lemma jump_eq (a b p : Pt) (h : a.1 < b.1) :
    |jump a b p| = jump a b p := by
  apply abs_of_nonneg
  unfold jump
  split_ifs <;> omega

lemma square_pos {a b c d : Pt} (hab : a.1 < b.1)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (h : 0 < det a b c * det a b d) :
    ray c d b - ray c d a = ray a b d - ray a b c := by
  have j : jump c d b - jump c d a = jump a b c - jump a b d := by
    unfold jump
    split_ifs <;> omega
  have aux : ∀ t : ℤ, 0 < t * det a b c → 0 < t * det a b d →
      ray c d b - ray c d a = s (-(t * (b.1 - a.1))) * (jump a b c - jump a b d) := by
    intro t hc hd
    have h₁ : 0 < -t * det b a c := by rw [flip a b, neg_mul_neg]; exact hc
    have h₂ : 0 < -t * det b a d := by rw [flip a b, neg_mul_neg]; exact hd
    rw [side_ray h₁ h₂ hbc hbd, side_ray hc hd hac had,
      show -t * (a.1 - b.1) = t * (b.1 - a.1) by ring, ← mul_sub, j]
  rcases mul_pos_iff.mp h with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · rw [aux 1 (by simpa using hc) (by simpa using hd), neg_s (by omega : -(1 * (b.1 - a.1)) < 0)]
    simp [ray, pos_s hc, pos_s hd, jump_eq a b _ hab]
  · rw [aux (-1) (by simpa using hc) (by simpa using hd), pos_s (by omega : 0 < -(-1 * (b.1 - a.1)))]
    simp [ray, neg_s hc, neg_s hd, jump_eq a b _ hab]
    ring

lemma square_side {a b c d : Pt} (hab : a.1 ≠ b.1)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (h : 0 < det a b c * det a b d) :
    ray c d b - ray c d a = ray a b d - ray a b c := by
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact square_pos h' hac had hbc hbd h
  · have e := square_pos h' hbc hbd hac had (by simpa only [flip a b, neg_mul_neg] using h)
    rw [ray_rev a b, ray_rev a b] at e
    omega

-- Moving one endpoint of the ray across a disjoint segment gives the
-- same signed change when the roles of the two segments are exchanged.
lemma square {a b c d : Pt} (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (h : ¬ (det a b c * det a b d ≤ 0 ∧ det c d a * det c d b ≤ 0)) :
    ray c d b - ray c d a = ray a b d - ray a b c := by
  by_cases hc : 0 < det a b c * det a b d
  · exact square_side hab hac had hbc hbd hc
  · exact (square_side hcd hac.symm hbc.symm had.symm hbd.symm
      (by exact lt_of_not_ge fun e => h ⟨le_of_not_gt hc,e⟩)).symm

variable {n : ℕ} [NeZero n]

/-- Signed vertical crossings. The two incident edges contribute zero. -/
def count (F : ZMod n → ZMod n → ℤ) (j : ZMod n) : ℤ := ∑ i, F i j

def turn (F : ZMod n → ZMod n → ℤ) (i : ZMod n) : ℤ :=
  F (i-1) (i+1) + F i (i-1)

structure Crossings (F : ZMod n → ZMod n → ℤ) : Prop where
  size : 22 < n
  start : ∀ i, F i i = 0
  stop : ∀ i, F i (i + 1) = 0
  disjoint : ∀ i j, i ≠ j → i+1 ≠ j → j+1 ≠ i →
    F j (i+1) - F j i = F i (j+1) - F i j

omit [NeZero n] in
lemma next_ne (hn : 22 < n) (i : ZMod n) : i + 1 ≠ i := by
  have h : (1 : ZMod n) ≠ 0 := by
    intro he
    have e := congrArg ZMod.val he
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n), ZMod.val_zero] at e
    omega
  exact fun he => h (add_left_cancel (he.trans (add_zero i).symm))


omit [NeZero n] in
lemma next_two (hn : 22 < n) (i : ZMod n) : i+1 ≠ i-1 := by
  intro he
  have h : (2 : ZMod n) = 0 := by
    apply add_left_cancel (a := i)
    rw [← one_add_one_eq_two, ← add_assoc, he, sub_add_cancel, add_zero]
  have e := congrArg ZMod.val (show ((2 : ℕ) : ZMod n) = 0 by simpa using h)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < n), ZMod.val_zero] at e
  omega

lemma shift (f : ZMod n → ℤ) (k : ZMod n) : ∑ i, f (i+k) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight k) f

variable {F : ZMod n → ZMod n → ℤ}

lemma constant_step (h : Crossings F) (i : ZMod n) :
    count F (i+1) + turn F (i+1) = count F i + turn F i := by
  have eq : ∀ j : ZMod n, F j (i+1) - F j i - (F i (j+1) - F i j) =
      (if j = i-1 then turn F i else 0) - (if j = i+1 then turn F (i+1) else 0) := by
    intro j
    by_cases hp : j = i-1
    · subst j
      have e := h.stop (i-1)
      rw [sub_add_cancel] at e
      simp [turn, (next_two h.size i).symm, h.start, e]
    by_cases hq : j = i+1
    · subst j
      rw [if_neg hp]
      simp [turn, h.start, h.stop, add_comm]
      ring
    rw [if_neg hp, if_neg hq]
    by_cases hij : i = j
    · subst j; ring
    rw [h.disjoint i j hij (Ne.symm hq) (fun e => hp (eq_sub_iff_add_eq.mpr e))]
    ring
  have z := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  simp only [sum_sub_distrib, shift (F i), sum_ite_eq', mem_univ, if_true] at z
  unfold count
  omega

-- Group ordered edge-vertex pairs by their cyclic distance. The square
-- identity makes the sum independent of distance away from the two ends.
def diagonal (F : ZMod n → ZMod n → ℤ) (k : ZMod n) : ℤ :=
  ∑ i, (F (i+k) i + F i (i+k+1))

lemma diagonal_one (F : ZMod n → ZMod n → ℤ) :
    diagonal F 1 = ∑ i, turn F i := by
  rw [← shift (turn F) 1]
  simp [diagonal, turn, add_comm]

lemma diagonal_step (h : Crossings F) (k : ZMod n)
    (h₀ : k ≠ 0) (h₁ : k ≠ 1) (h₂ : k+1 ≠ 0) :
    diagonal F k = diagonal F (k-1) := by
  unfold diagonal
  rw [← shift (fun i => F (i+(k-1)) i + F i (i+(k-1)+1)) 1]
  simp only [show ∀ i : ZMod n, i+1+(k-1) = i+k by intro i; abel, sum_add_distrib]
  rw [show ∑ i, F (i+1) (i+k+1) = ∑ i, F i (i+k) by
    rw [← shift (fun i => F i (i+k)) 1]
    simp only [add_right_comm _ k (1 : ZMod n)]]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e := h.disjoint i (i+k)
    (fun e => h₀ (add_left_cancel (e.symm.trans (add_zero i).symm)))
    (fun e => h₁ (add_left_cancel e.symm))
    (fun e => h₂ (add_left_cancel ((add_assoc i k 1).symm.trans (e.trans (add_zero i).symm))))
  omega

lemma diagonal_val (h : Crossings F) (k : ZMod n) :
    diagonal F k = diagonal F 1 - (if k = 0 then diagonal F 1 else 0) -
      (if k = -1 then diagonal F 1 else 0) := by
  have hn := h.size
  have h1 := next_ne hn 0
  simp only [zero_add] at h1
  by_cases hz : k = 0
  · subst k
    simp [diagonal, h.start, h.stop, h1]
  by_cases hm : k = -1
  · subst k
    have e : ∀ i : ZMod n, F (i + -1) i = 0 := by
      intro i
      simpa using h.stop (i + -1)
    simp [diagonal, h.start, hz, e]
  rw [if_neg hz, if_neg hm, sub_zero, sub_zero]
  have aux : ∀ m : ℕ, m < n → (m : ZMod n) ≠ 0 → (m : ZMod n) ≠ -1 →
      diagonal F m = diagonal F 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hmn h₀ h₂
      by_cases h₁ : ((m+1 : ℕ) : ZMod n) = 1
      · rw [h₁]
      rw [diagonal_step h _ h₀ h₁ (fun e => h₂ (eq_neg_iff_add_eq_zero.mpr e)),
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      apply ih (by omega)
      · intro e
        simp [e] at h₁
      · intro e
        simp [e] at h₀
  simpa using aux k.val (ZMod.val_lt k) (by simpa using hz) (by simpa using hm)

lemma sum_diagonal (F : ZMod n → ZMod n → ℤ) :
    ∑ k, diagonal F k = 2 * ∑ i, count F i := by
  unfold diagonal
  rw [sum_comm]
  simp only [sum_add_distrib, count]
  have a (i : ZMod n) : ∑ k, F (i+k) i = ∑ k, F k i :=
    Equiv.sum_comp (Equiv.addLeft i) (fun k => F k i)
  have b (i : ZMod n) : ∑ k, F i (i+k+1) = ∑ k, F i k := by
    rw [← shift (F i) 1]
    exact Equiv.sum_comp (Equiv.addLeft i) (fun k => F i (k+1))
  simp_rw [a, b]
  rw [sum_comm (f := fun i k => F i k), two_mul]

lemma total_turn (h : Crossings F) :
    2 * ∑ i, count F i = ((n : ℤ)-2) * ∑ i, turn F i := by
  rw [← sum_diagonal]
  rw [sum_congr rfl (fun k _ => diagonal_val h k)]
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, diagonal_one]
  ring

lemma count_sum (h : Crossings F) (j : ZMod n) :
    ∑ i, count F i = ((n : ℤ)-2) * (count F j + turn F j) := by
  have hconst (k : ℕ) : count F (j+k) + turn F (j+k) = count F j + turn F j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc, constant_step h, ih]
  have eq (i : ZMod n) : count F i + turn F i = count F j + turn F j := by
    simpa only [ZMod.natCast_zmod_val, show j+(i-j) = i by abel] using hconst (i-j).val
  have r := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at r
  have hn := h.size
  apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
  linear_combination total_turn h + ((n : ℤ)-2) * r

def hits (v : ZMod n → Pt) (i j : ZMod n) : ℤ := ray (v i) (v (i+1)) (v j)

structure Simple (v : ZMod n → Pt) : Prop where
  size : 22 < n
  unique : Function.Injective (fun i => (v i).1)
  separated : ∀ i j, i ≠ j → i+1 ≠ j → j+1 ≠ i →
    ¬ (det (v i) (v (i+1)) (v j) * det (v i) (v (i+1)) (v (j+1)) ≤ 0 ∧
       det (v j) (v (j+1)) (v i) * det (v j) (v (j+1)) (v (i+1)) ≤ 0)

variable {v : ZMod n → Pt}

omit [NeZero n] in
lemma Simple.cross (h : Simple v) : Crossings (hits v) where
  size := h.size
  start i := (ray_self _ _).1
  stop i := (ray_self _ _).2
  disjoint i j hij hp hq := by
    have inj : ∀ {i j}, i ≠ j → (v i).1 ≠ (v j).1 := fun e x => e (h.unique x)
    exact square (inj (next_ne h.size i).symm) (inj (next_ne h.size j).symm)
      (inj hij) (inj hq.symm) (inj hp) (inj (fun e => hij (add_right_cancel e)))
      (h.separated i j hij hp hq)

lemma left_turn {a b c : Pt} (ha : b.1 < a.1) (hc : b.1 < c.1) (hn : a.1 ≠ c.1) :
    ray a b c + ray b c a = s (det a b c) := by
  unfold ray jump
  rw [← rot a b c, if_pos ha, if_pos hc]
  rcases lt_or_gt_of_ne hn with e | e <;> simp [e, e.not_gt]

lemma vertex_bound (h : Simple v) : |∑ i, count (hits v) i| ≤ (n : ℤ) - 2 := by
  obtain ⟨j, _, hj⟩ := exists_min_image (univ : Finset (ZMod n)) (fun i => (v i).1)
    univ_nonempty
  have least (i) : (v j).1 ≤ (v i).1 := hj i (mem_univ i)
  have strict (i) (e : i ≠ j) : (v j).1 < (v i).1 :=
    lt_of_le_of_ne (least i) fun f => e (h.unique f.symm)
  have hz : count (hits v) j = 0 := by
    apply sum_eq_zero
    intro i _
    simp [hits, ray, jump, not_lt.mpr (least i), not_lt.mpr (least (i+1))]
  have hprev : j-1 ≠ j := by
    intro e
    exact next_ne h.size j ((congrArg (· + 1) e.symm).trans (sub_add_cancel _ _))
  have ht : turn (hits v) j = s (det (v (j-1)) (v j) (v (j+1))) := by
    unfold turn hits
    rw [sub_add_cancel]
    exact left_turn (strict _ hprev) (strict _ (next_ne h.size j))
      (fun e => next_two h.size j (h.unique e.symm))
  rw [count_sum h.cross j, hz, zero_add, ht, abs_mul]
  have hn := h.size
  have hs (x : ℤ) : |s x| ≤ 1 := by unfold s; split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_left (hs _) (abs_nonneg _)).trans
    (by rw [mul_one, abs_of_nonneg (by omega : (0:ℤ) ≤ n-2)])

noncomputable section

def grid (N : ℤ) := Icc (1 : ℤ) N

def col (N : ℤ) (a b : Pt) (x : ℤ) : ℤ :=
  ∑ y ∈ grid N, s (det a b (x,y))

lemma sum_level {N u : ℤ} (hu : u ∈ grid N) :
    ∑ y ∈ grid N, s (y-u) = N+1-2*u := by
  have hu' := mem_Icc.mp hu
  have f : ∀ y : ℤ, s (y-u) = (if u < y then (1 : ℤ) else 0) -
      (if y < u then 1 else 0) := by
    intro y
    unfold s
    split_ifs <;> omega
  simp_rw [f]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
  have h₁ : {y ∈ grid N | u < y} = Ioc u N := by
    ext; simp [grid]; omega
  have h₂ : {y ∈ grid N | y < u} = Ico 1 u := by
    ext; simp [grid]; omega
  rw [h₁,h₂]
  simp only [sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc, Int.card_Ico]
  omega

lemma s_scale {d : ℤ} (hd : 0 < d) (z : ℤ) : s (d*z) = s z := by
  rcases lt_trichotomy z 0 with h|h|h
  · rw [neg_s h, neg_s (mul_neg_of_pos_of_neg hd h)]
  · simp [h]
  · rw [pos_s h, pos_s (mul_pos hd h)]

lemma col_end {N : ℤ} {a b : Pt} (hab : a.1 < b.1) (hb : b.2 ∈ grid N) :
    col N a b b.1 = N+1-2*b.2 := by
  unfold col
  rw [← sum_level hb]
  refine sum_congr rfl fun y _ => ?_
  rw [show det a b (b.1,y) = (b.1-a.1)*(y-b.2) by unfold det; ring,
    s_scale (by omega)]

-- Reflect the intermediate columns in the midpoint of an edge. The
-- rounding errors in the two integer height sums cancel exactly.
lemma col_pair {N x : ℤ} {a b : Pt} (ha : a.2 ∈ grid N) (hb : b.2 ∈ grid N)
    (hx : x ∈ Ioo a.1 b.1) :
    col N a b x + col N a b (a.1+b.1-x) = 2*(N+1-a.2-b.2) := by
  obtain ⟨hl,hr⟩ := mem_Ioo.mp hx
  let r (u y : ℤ) := s (det a b (u,y)) - s (y-a.2)
  let t (u y : ℤ) := s (det a b (u,y)) - s (y-b.2)
  let I := Icc (min a.2 b.2) (max a.2 b.2)
  have sub : I ⊆ grid N := by
    intro y hy
    have := mem_Icc.mp ha
    have := mem_Icc.mp hb
    rw [mem_Icc] at hy
    apply mem_Icc.mpr
    omega
  have out (u y : ℤ) (h₁ : a.1 < u) (h₂ : u < b.1) (hy : y ∉ I) :
      r u y = 0 ∧ t u y = 0 := by
    have e : det a b (u,y) = (b.1-u)*(y-a.2)+(u-a.1)*(y-b.2) := by unfold det; ring
    rw [mem_Icc] at hy
    unfold r t
    rw [e]
    by_cases h : y < a.2
    · have p : y-a.2 < 0 := by omega
      have q : y-b.2 < 0 := by omega
      rw [neg_s p, neg_s q, neg_s (add_neg (mul_neg_of_pos_of_neg (by omega) p)
        (mul_neg_of_pos_of_neg (by omega) q))]
      simp
    · have p : 0 < y-a.2 := by omega
      have q : 0 < y-b.2 := by omega
      rw [pos_s p, pos_s q, pos_s (add_pos (mul_pos (by omega) p) (mul_pos (by omega) q))]
      simp
  let w := a.1+b.1-x
  have h₁ : ∑ y ∈ I, r x y = ∑ y ∈ grid N, r x y :=
    sum_subset sub fun y _ hy => (out x y hl hr hy).1
  have h₂ : ∑ y ∈ I, t w y = ∑ y ∈ grid N, t w y :=
    sum_subset sub fun y _ hy => (out w y (by unfold w; omega) (by unfold w; omega) hy).2
  have eq : ∑ y ∈ I, r x y = ∑ y ∈ I, -t w y := by
    refine sum_nbij' (fun y => a.2+b.2-y) (fun y => a.2+b.2-y) ?_ ?_ ?_ ?_ ?_
    · intro y hy; simp only [I, mem_Icc] at hy ⊢; omega
    · intro y hy; simp only [I, mem_Icc] at hy ⊢; omega
    · intro y _; omega
    · intro y _; omega
    · intro y _
      unfold r t
      rw [show det a b (w,a.2+b.2-y) = -det a b (x,y) by unfold det w; ring,
        show a.2+b.2-y-b.2 = -(y-a.2) by ring, sneg, sneg]
      ring
  rw [sum_neg_distrib, h₁, h₂] at eq
  unfold r t at eq
  rw [sum_sub_distrib, sum_sub_distrib, sum_level ha, sum_level hb] at eq
  unfold col
  unfold w at eq
  omega

def ink (N : ℤ) (a b : Pt) := ∑ x ∈ grid N, ∑ y ∈ grid N, ray a b (x,y)

-- This endpoint correction telescopes around the polygon.
def potential (N : ℤ) (a : Pt) := (N+1)*a.1 - a.1*a.2 - a.2

def wedge (a b : Pt) := a.1*b.2 - b.1*a.2

lemma ink_pos {N : ℤ} {a b : Pt} (h : a.1 < b.1)
    (ha : a.1 ∈ grid N ∧ a.2 ∈ grid N) (hb : b.1 ∈ grid N ∧ b.2 ∈ grid N) :
    ink N a b = wedge a b + potential N b - potential N a := by
  let I := Ioo a.1 b.1
  have e : ∑ x ∈ I, col N a b x = ∑ x ∈ I, col N a b (a.1+b.1-x) := by
    refine sum_nbij' (fun x => a.1+b.1-x) (fun x => a.1+b.1-x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [I, mem_Ioo] at hx ⊢; omega
    · intro x hx; simp only [I, mem_Ioo] at hx ⊢; omega
    · intro x _; omega
    · intro x _; omega
    · intro x _
      rw [show a.1+b.1-(a.1+b.1-x) = x by ring]
  have v : ∑ x ∈ I, (col N a b x + col N a b (a.1+b.1-x)) =
      ∑ _x ∈ I, 2*(N+1-a.2-b.2) :=
    sum_congr rfl fun _ hx => col_pair ha.2 hb.2 hx
  rw [sum_add_distrib, ← e, sum_const, nsmul_eq_mul] at v
  have cardI : (I.card : ℤ) = b.1-a.1-1 := by
    rw [Int.card_Ioo]
    omega
  rw [cardI] at v
  have t : Ioc a.1 b.1 = insert b.1 I := by
    ext x
    simp only [I, mem_insert, mem_Ioc, mem_Ioo]
    omega
  have sub : Ioc a.1 b.1 ⊆ grid N := by
    have hx := mem_Icc.mp ha.1
    have hy := mem_Icc.mp hb.1
    intro x hx'
    rw [mem_Ioc] at hx'
    apply mem_Icc.mpr
    omega
  have he : ink N a b = ∑ x ∈ Ioc a.1 b.1, col N a b x := by
    unfold ink
    rw [← sum_subset sub (f := fun x => ∑ y ∈ grid N, ray a b (x,y)) (by
      intro x _ hx
      rw [mem_Ioc] at hx
      apply sum_eq_zero
      intro y _
      have z : jump a b (x,y) = 0 := by
        simp only [jump]; split_ifs <;> omega
      simp [ray,z])]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
    obtain ⟨l,r⟩ := mem_Ioc.mp hx
    simp [ray, jump, l, r.not_gt]
  rw [he, t, sum_insert (by simp [I]), col_end h hb.2]
  unfold wedge potential
  linarith only [v]

lemma edge_ink {N : ℤ} {a b : Pt} (h : a.1 ≠ b.1)
    (ha : a.1 ∈ grid N ∧ a.2 ∈ grid N) (hb : b.1 ∈ grid N ∧ b.2 ∈ grid N) :
    ink N a b = wedge a b + potential N b - potential N a := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ink_pos h ha hb
  · have r : ink N a b = -ink N b a := by
      simp only [ink, ray_rev b a, sum_neg_distrib]
    rw [r, ink_pos h hb ha]
    unfold wedge
    ring

def winding (v : ZMod n → Pt) (p : Pt) := ∑ i, ray (v i) (v (i+1)) p

lemma grid_sum {N : ℤ} (h : Simple v)
    (hv : ∀ i, (v i).1 ∈ grid N ∧ (v i).2 ∈ grid N) :
    ∑ p ∈ grid N ×ˢ grid N, winding v p = ∑ i, wedge (v i) (v (i+1)) := by
  unfold winding
  rw [sum_comm]
  have e (i : ZMod n) : ∑ p ∈ grid N ×ˢ grid N, ray (v i) (v (i+1)) p =
      wedge (v i) (v (i+1)) + potential N (v (i+1)) - potential N (v i) := by
    rw [sum_product]
    exact edge_ink (fun he => next_ne h.size i (h.unique he.symm)) (hv i) (hv _)
  simp_rw [e]
  rw [sum_sub_distrib, sum_add_distrib, shift (fun i => potential N (v i)) 1]
  ring

def polygon (n : ℕ) (x y : ℕ → ℕ) (i : ZMod n) : Pt := (x i.val, y i.val)

lemma succ_val (i : ZMod n) : (i+1).val = (i.val+1)%n := by
  conv => lhs; arg 1; lhs; rw [← ZMod.natCast_zmod_val i]
  rw [← Nat.cast_succ, ZMod.val_natCast]

lemma index_ne {i j : ZMod n} (h : i ≠ j) : i.val ≠ j.val := by
  intro e
  apply h
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, e]

variable {x y : ℕ → ℕ}

lemma polygon_simple (hn : 22 < n) (h : Valid n x y) : Simple (polygon n x y) where
  size := hn
  unique := by
    intro i j hij
    have e : x i.val = x j.val := Nat.cast_injective (R := ℤ) hij
    exact of_not_not fun ne => index_ne ne (h.1.injOn (ZMod.val_lt i) (ZMod.val_lt j) e)
  separated i j hij hp hq := by
    have r := h.2.2.2 i.val (ZMod.val_lt i) j.val (ZMod.val_lt j) (index_ne hij)
      (by rw [← succ_val]; exact index_ne hp) (by rw [← succ_val]; exact index_ne hq)
    simpa only [polygon, det, succ_val, cr] using r

lemma polygon_mem (h : Valid n x y) (i : ZMod n) :
    (polygon n x y i).1 ∈ grid n ∧ (polygon n x y i).2 ∈ grid n := by
  have hx : 1 ≤ x i.val ∧ x i.val ≤ n := h.1.mapsTo (ZMod.val_lt i)
  have hy : 1 ≤ y i.val ∧ y i.val ≤ n := h.2.1.mapsTo (ZMod.val_lt i)
  simp only [polygon, grid, mem_Icc]
  omega

lemma polygon_area (hn : 22 < n) (h : Valid n x y) :
    (area2 n x y : ℤ) = |∑ p ∈ grid n ×ˢ grid n, winding (polygon n x y) p| := by
  rw [grid_sum (polygon_simple hn h) (polygon_mem h)]
  unfold area2
  rw [Int.natCast_natAbs]
  congr 1
  refine sum_nbij' (fun i => (i : ZMod n)) ZMod.val ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro i _; exact mem_range.mpr (ZMod.val_lt i)
  · intro i hi; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]
  · intro i _; exact ZMod.natCast_zmod_val i
  · intro i hi
    simp only [wedge, polygon, succ_val, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]

lemma side_sum_zero (v : ZMod n → Pt) (p : Pt) :
    ∑ i, jump (v i) (v (i+1)) p = 0 := by
  unfold jump
  rw [sum_sub_distrib, shift (fun i => if (v i).1 < p.1 then (1 : ℤ) else 0) 1, sub_self]

lemma extreme_y_aux {a b p : Pt} (h : a.1 < p.1) (k : p.1 ≤ b.1)
    (hbp : b ≠ p) {t : ℤ} (ha : 0 ≤ t * (p.2-a.2)) (hb : 0 ≤ t * (p.2-b.2))
    (ht : t ≠ 0) (hne : a.2 ≠ b.2) : s (det a b p) = s t := by
  have r : t * det a b p = (b.1-p.1)*(t*(p.2-a.2)) + (p.1-a.1)*(t*(p.2-b.2)) := by
    unfold det; ring
  have hh : 0 < t * det a b p := by
    rw [r]
    by_cases e : p.2 = b.2
    · have hg : p.1 ≠ b.1 := fun ex => hbp (Prod.ext ex.symm e.symm)
      have hp := mul_ne_zero ht (show p.2-a.2 ≠ 0 by omega)
      exact add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega)) (mul_nonneg (by omega) hb)
    · have hp := mul_ne_zero ht (show p.2-b.2 ≠ 0 by omega)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) ha) (mul_pos (by omega) (by omega))
  rcases mul_pos_iff.mp hh with h'|h'
  · rw [pos_s h'.1, pos_s h'.2]
  · rw [neg_s h'.1, neg_s h'.2]

lemma extreme_y (v : ZMod n → Pt) (p : Pt) (t : ℤ) (ht : t ≠ 0)
    (hp : ∀ i, v i ≠ p) (h : ∀ i, 0 ≤ t * (p.2-(v i).2))
    (hy : ∀ i, (v i).2 ≠ (v (i+1)).2) : winding v p = 0 := by
  rw [← mul_zero (s t), ← side_sum_zero v p, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases l : (v i).1 < p.1 <;> by_cases r : (v (i+1)).1 < p.1
  · simp [ray,jump,l,r]
  · have e := extreme_y_aux l (le_of_not_gt r) (hp _) (h _) (h _) ht (hy i)
    simp [ray,jump,l,r,e]
  · have e := extreme_y_aux r (le_of_not_gt l) (hp _) (h _) (h _) ht (hy i).symm
    rw [ray_rev]
    simp [ray,jump,l,r,e]
  · simp [ray,jump,l,r]

lemma extreme_x (v : ZMod n → Pt) (p : Pt) (j : ZMod n)
    (h : ∀ i, (v i).1 ≤ p.1) (hj : (v j).1 = p.1)
    (hu : Function.Injective (fun i => (v i).1)) : winding v p = 0 := by
  have e (a b : Pt) (ha : a.1 < p.1) (hb : b.1 = p.1) (hy : b.2 = (v j).2) :
      ray a b p = s (p.2 - (v j).2) := by
    have eq : det a b p = (p.1-a.1)*(p.2-(v j).2) := by unfold det; rw [hb,hy]; ring
    simp [ray, eq, s_scale (show 0 < p.1-a.1 by omega), jump, ha, hb]
  rw [← mul_zero (s (p.2-(v j).2)), ← side_sum_zero v p, mul_sum]
  apply sum_congr rfl
  intro i _
  have hi (k : ZMod n) (he : ¬(v k).1 < p.1) : v k = v j :=
    congrArg v (hu ((le_antisymm (h k) (le_of_not_gt he)).trans hj.symm))
  by_cases l : (v i).1 < p.1 <;> by_cases r : (v (i+1)).1 < p.1
  · simp [ray,jump,l,r]
  · rw [hi _ r, e _ _ l hj rfl]
    simp [jump,l,hj]
  · rw [hi _ l, ray_rev, e _ _ r hj rfl]
    simp [jump,r,hj]
  · simp [ray,jump,l,r]

def inside (N : ℤ) := Ioo (1 : ℤ) N ×ˢ Ioo (1 : ℤ) N

def vertices (v : ZMod n → Pt) := univ.image v

lemma perimeter (hn : 22 < n) (h : Valid n x y) {p : Pt}
    (hp : p ∈ grid n ×ˢ grid n) (hi : p ∉ inside n)
    (hv : p ∉ vertices (polygon n x y)) :
    winding (polygon n x y) p = 0 := by
  let v := polygon n x y
  have mem (i) : 1 ≤ (v i).1 ∧ (v i).1 ≤ n ∧ 1 ≤ (v i).2 ∧ (v i).2 ≤ n := by
    simpa only [v, grid, mem_Icc, and_assoc] using polygon_mem h i
  have ne (i) : v i ≠ p := fun e => hv (mem_image.mpr ⟨i,mem_univ _,e⟩)
  have hy (i) : (v i).2 ≠ (v (i+1)).2 := by
    intro he
    have he' : y i.val = y (i+1).val := Nat.cast_injective (R := ℤ) he
    exact index_ne (next_ne hn i).symm
      (h.2.1.injOn (ZMod.val_lt i) (ZMod.val_lt _) he')
  simp only [grid, inside, mem_product, mem_Icc, mem_Ioo] at hp hi
  change winding v p = 0
  by_cases l : p.1 = 1
  · apply sum_eq_zero
    intro i _
    simp [ray,jump,l,not_lt.mpr (mem i).1,not_lt.mpr (mem (i+1)).1]
  by_cases r : p.1 = n
  · obtain ⟨j,hj,he⟩ := h.1.surjOn (show n ∈ Set.Icc 1 n from ⟨by omega,le_rfl⟩)
    apply extreme_x v p (j : ZMod n) (fun i => by have := mem i; omega) _ (polygon_simple hn h).unique
    change j < n at hj
    simp [v,polygon,ZMod.val_natCast,Nat.mod_eq_of_lt hj,he,r]
  by_cases b : p.2 = 1
  · exact extreme_y v p (-1) (by decide) ne (fun i => by have := mem i; omega) hy
  · exact extreme_y v p 1 (by decide) ne (fun i => by have := mem i; omega) hy

def free (v : ZMod n → Pt) := inside n \ vertices v

def loss (v : ZMod n → Pt) := ∑ p ∈ free v, (2 - |winding v p|)

def outer (v : ZMod n → Pt) := vertices v \ inside n

lemma area_le (hn : 22 < n) (h : Valid n x y) :
    (area2 n x y : ℤ) ≤ (n : ℤ)-2 + ∑ p ∈ free (polygon n x y), |winding (polygon n x y) p| := by
  let v := polygon n x y
  have inj : Function.Injective v := fun _ _ e => (polygon_simple hn h).unique (congrArg Prod.fst e)
  have sub : vertices v ⊆ grid n ×ˢ grid n := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (polygon_mem h i)
  have small : free v ⊆ grid n ×ˢ grid n \ vertices v := by
    intro p hp
    simp only [free, inside, grid, mem_sdiff, mem_product, mem_Ioo, mem_Icc] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1.le,hp.1.1.2.le⟩,⟨hp.1.2.1.le,hp.1.2.2.le⟩⟩, hp.2⟩
  have r : ∑ p ∈ free v, winding v p = ∑ p ∈ grid n ×ˢ grid n \ vertices v, winding v p := by
    apply sum_subset small
    intro p hp he
    obtain ⟨hg,hv⟩ := mem_sdiff.mp hp
    exact perimeter hn h hg (fun hi => he (mem_sdiff.mpr ⟨hi,hv⟩)) hv
  have z : |∑ p ∈ vertices v, winding v p| ≤ (n : ℤ)-2 := by
    unfold vertices
    rw [sum_image inj.injOn]
    exact vertex_bound (polygon_simple hn h)
  rw [polygon_area hn h, ← sum_sdiff sub, ← r, add_comm]
  exact (abs_add_le _ _).trans (add_le_add z (abs_sum_le_sum_abs _ _))

lemma area_loss (hn : 22 < n) (h : Valid n x y) :
    (area2 n x y : ℤ) + loss (polygon n x y) ≤
      2*(n:ℤ)^2 - 9*((n:ℤ)-1) + 2*((outer (polygon n x y)).card:ℤ) - 3 := by
  let v := polygon n x y
  have inj : Function.Injective v := fun _ _ e => (polygon_simple hn h).unique (congrArg Prod.fst e)
  have sz : (vertices v).card = n := by
    rw [vertices, card_image_of_injective _ inj, card_univ, ZMod.card]
  have si : ((inside n).card : ℤ) = ((n : ℤ)-2)^2 := by
    unfold inside
    rw [card_product, Int.card_Ioo, Nat.cast_mul, pow_two]
    congr 1 <;> omega
  have sf : ((free v).card : ℤ) + n = ((outer v).card : ℤ) + (inside n).card := by
    have a := card_sdiff_add_card_inter (inside n) (vertices v)
    have b := card_sdiff_add_card_inter (vertices v) (inside n)
    rw [inter_comm] at b
    unfold free outer
    omega
  have e := area_le hn h
  unfold loss
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  change ((free v).card : ℤ) + n = _ at sf
  dsimp [v] at sf
  linarith only [e,si,sf]

/-- A point strictly between the endpoints, with integer homogeneous weights. -/
structure Cut (a b q : Pt) : Prop where
  weights : ∃ u w : ℤ, 0 < u ∧ 0 < w ∧
    (u+w)*q.1 = u*a.1 + w*b.1 ∧ (u+w)*q.2 = u*a.2 + w*b.2

lemma Cut.sign {a b q : Pt} (e : Cut a b q) (c : Pt) :
    s (det a q c) = s (det a b c) := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  have z : (u+w) * det a q c = w * det a b c := by
    unfold det
    linear_combination (c.2-a.2) * hx - (c.1-a.1) * hy
  rw [← s_scale (add_pos hu hw), z, s_scale hw]

lemma Cut.between {a b q : Pt} (e : Cut a b q) (hab : a.1 ≠ b.1) :
    (a.1 < q.1 ∧ q.1 < b.1) ∨ (b.1 < q.1 ∧ q.1 < a.1) := by
  obtain ⟨u,w,hu,hw,hx,_⟩ := e.weights
  rcases lt_or_gt_of_ne hab with h|h
  · left
    constructor <;> apply lt_of_mul_lt_mul_left _ (add_pos hu hw).le
    · nlinarith [mul_pos hw (sub_pos.mpr h)]
    · nlinarith [mul_pos hu (sub_pos.mpr h)]
  · right
    constructor <;> apply lt_of_mul_lt_mul_left _ (add_pos hu hw).le
    · nlinarith [mul_pos hu (sub_pos.mpr h)]
    · nlinarith [mul_pos hw (sub_pos.mpr h)]

lemma Cut.keep {a b q c d : Pt} (e : Cut a b q)
    (h : 0 < det c d a * det c d b) : 0 < det c d a * det c d q := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  have z : (u+w) * det c d q = u * det c d a + w * det c d b := by
    unfold det
    linear_combination (d.1-c.1) * hy - (d.2-c.2) * hx
  rcases mul_pos_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact mul_pos ha (pos_of_mul_pos_right (z.symm ▸
      add_pos (mul_pos hu ha) (mul_pos hw hb)) (add_pos hu hw).le)
  · apply mul_pos_of_neg_of_neg ha
    apply neg_of_mul_neg_right _ (add_pos hu hw).le
    rw [z]
    exact add_neg (mul_neg_of_pos_of_neg hu ha) (mul_neg_of_pos_of_neg hw hb)

lemma Cut.prev {a b q c : Pt} (e : Cut a b q)
    (hab : a.1 ≠ b.1) (_hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) (hqc : q.1 ≠ c.1) :
    ray c a q + ray a q c = ray c a b + ray a b c := by
  have eq : s (det c a q) = s (det c a b) := by rw [rot c a q, rot c a b, e.sign]
  unfold ray
  rw [eq, e.sign, rot c a b, ← mul_add, ← mul_add]
  congr 1
  have := e.between hab
  unfold jump
  split_ifs <;> norm_num <;> omega

lemma Cut.disjoint {a b q c d : Pt} (e : Cut a b q)
    (h : ¬ (det a b c * det a b d ≤ 0 ∧ det c d a * det c d b ≤ 0)) :
    ¬ (det a q c * det a q d ≤ 0 ∧ det c d a * det c d q ≤ 0) := by
  intro ⟨h₁,h₂⟩
  apply h
  refine ⟨?_, le_of_not_gt fun f => (e.keep f).not_ge h₂⟩
  have hc := e.sign c
  have hd := e.sign d
  by_contra! z
  have hs (x y : ℤ) (he : s x = s y) : (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
    unfold s at he
    split_ifs at he <;> omega
  apply (not_lt_of_ge h₁)
  rw [mul_pos_iff, (hs _ _ hc).1,(hs _ _ hd).1,(hs _ _ hc).2,(hs _ _ hd).2]
  exact mul_pos_iff.mp z

lemma Cut.follow {a b q d : Pt} (e : Cut a b q) (h : det b d a ≠ 0) :
    0 < det b d a * det b d q := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  have z : (u+w) * det b d q = u * det b d a := by
    unfold det
    linear_combination (d.1-b.1) * hy - (d.2-b.2) * hx
  apply pos_of_mul_pos_right _ (add_pos hu hw).le
  rw [mul_left_comm, z, mul_left_comm]
  exact mul_pos hu (mul_self_pos.mpr h)

def Turns (v : ZMod n → Pt) : Prop :=
  ∀ i, det (v (i+1)) (v (i+1+1)) (v i) ≠ 0

-- Subdividing an edge at a point in a fresh column preserves the
-- corrected crossing count. Here we telescope just the changed terms.
lemma on_edge (h : Simple v) (ht : Turns v) (i : ZMod n) (q : Pt)
    (hq : ∀ j, q.1 ≠ (v j).1) (e : Cut (v i) (v (i+1)) q) :
    winding v q = count (hits v) i + turn (hits v) i := by
  have inj : ∀ {i j}, i ≠ j → (v i).1 ≠ (v j).1 := fun f g => f (h.unique g)
  let R (j : ZMod n) := ray (v i) q (v j)
  have eq (j : ZMod n) :
      ray (v j) (v (j+1)) q - hits v j i - (R (j+1) - R j) =
        if j = i-1 then turn (hits v) i else 0 := by
    by_cases hj : j = i-1
    · rw [if_pos hj]
      subst j
      have ne : i ≠ i-1 := fun f => next_ne h.size i
        ((congrArg (· + 1) f).trans (sub_add_cancel _ _))
      have hs := e.prev (inj (next_ne h.size i).symm) (inj ne) (inj (next_two h.size i)) (hq _)
      unfold turn hits R
      rw [sub_add_cancel, (ray_self _ _).2, (ray_self _ _).1]
      omega
    rw [if_neg hj]
    by_cases hij : i = j
    · subst j
      have z : s (det (v i) q (v (i+1))) = 0 := by rw [e.sign]; simp [det, mul_comm,s]
      have r : s (det (v i) (v (i+1)) q) = 0 := by
        rw [rot, flip q (v (i+1)), sneg, ← rot (v i) q (v (i+1)), z, neg_zero]
      unfold R hits
      rw [(ray_self _ _).1, (ray_self _ _).1]
      simp [ray,z,r]
    have hs : ¬ (det (v i) q (v j) * det (v i) q (v (j+1)) ≤ 0 ∧
        det (v j) (v (j+1)) (v i) * det (v j) (v (j+1)) q ≤ 0) := by
      by_cases he : i+1 = j
      · subst j
        exact fun w => (e.follow (ht i)).not_ge w.2
      exact e.disjoint (h.separated i j hij he fun f => hj (eq_sub_iff_add_eq.mpr f))
    have g := square (hq i).symm (inj (next_ne h.size j).symm) (inj hij)
      (inj (fun f => hj (eq_sub_iff_add_eq.mpr f.symm))) (hq _) (hq _) hs
    exact sub_eq_zero.mpr g
  have a := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  simp only [sum_sub_distrib, shift R, sum_ite_eq', mem_univ, if_true] at a
  unfold winding count
  omega

lemma on_edge_bound (h : Simple v) (ht : Turns v) (i : ZMod n) (q : Pt)
    (hq : ∀ j, q.1 ≠ (v j).1) (e : Cut (v i) (v (i+1)) q) : |winding v q| ≤ 1 := by
  have a := vertex_bound h
  rw [count_sum h.cross i, abs_mul, abs_of_pos (by have := h.size; omega : 0 < (n:ℤ)-2)] at a
  rw [on_edge h ht i q hq e]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℤ)-2 by have := h.size; omega)
  rwa [mul_one]

lemma Cut.zero {a b q : Pt} (e : Cut a b q) : det a b q = 0 := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  apply mul_left_cancel₀ (add_pos hu hw).ne'
  unfold det
  linear_combination (b.1-a.1) * hy - (b.2-a.2) * hx

lemma Cut.straddle {a b q c d : Pt} (e : Cut a b q) (g : Cut c d q) :
    det c d a * det c d b ≤ 0 := by
  by_contra! f
  have he := e.keep f
  rw [g.zero, mul_zero] at he
  exact lt_irrefl _ he

lemma Cut.no_next {a b q d : Pt} (e : Cut a b q) (f : Cut b d q) (h : det b d a ≠ 0) :
    False := by
  have he := e.follow h
  rw [f.zero, mul_zero] at he
  exact lt_irrefl _ he

omit [NeZero n] in
lemma cut_unique (h : Simple v) (ht : Turns v) {i j : ZMod n} {q : Pt}
    (e : Cut (v i) (v (i+1)) q) (f : Cut (v j) (v (j+1)) q) : i = j := by
  by_contra hij
  by_cases hp : i+1 = j
  · subst j; exact e.no_next f (ht i)
  by_cases hq : j+1 = i
  · subst i; exact f.no_next e (ht j)
  exact h.separated i j hij hp hq ⟨f.straddle e, e.straddle f⟩

lemma ray_at_height {a b : Pt} {X Y : ℤ} (e : Cut a b (X,Y)) (hab : a.1 ≠ b.1)
    (y : ℤ) : ray a b (X,y) = s (y-Y) * jump a b (X,y) := by
  have z : det a b (X,y) = (b.1-a.1)*(y-Y) := by
    have g := e.zero
    unfold det at *
    linear_combination g
  unfold ray
  rw [z]
  rcases e.between hab with ⟨l,r⟩ | ⟨l,r⟩
  · change a.1 < X at l
    change X < b.1 at r
    simp [s_scale (show 0 < b.1-a.1 by omega), jump,l,r.not_gt]
  · change b.1 < X at l
    change X < a.1 at r
    rw [show (b.1-a.1)*(y-Y) = -((a.1-b.1)*(y-Y)) by ring,
      sneg,s_scale (by omega)]
    simp [jump,l,r.not_gt]

def Active (v : ZMod n → Pt) (X : ℤ) (i : ZMod n) :=
  jump (v i) (v (i+1)) (X,0) ≠ 0

-- Compare the query to the highest crossing at or below it. Only
-- that one edge can change its contribution.
lemma fresh_bound (h : Simple v) (ht : Turns v) (X y : ℤ)
    (fresh : ∀ i, X ≠ (v i).1) (Y : ZMod n → ℤ)
    (cross : ∀ i, Active v X i → Cut (v i) (v (i+1)) (X,Y i)) :
    |winding v (X,y)| ≤ 2 := by
  classical
  let J (i : ZMod n) := jump (v i) (v (i+1)) (X,0)
  have f (i : ZMod n) (z : ℤ) : ray (v i) (v (i+1)) (X,z) = s (z-Y i) * J i := by
    by_cases hi : Active v X i
    · exact ray_at_height (cross i hi) (fun g => next_ne h.size i (h.unique g.symm)) _
    · have he : J i = 0 := not_ne_iff.mp hi
      rw [he,mul_zero]
      change s _ * |J i| = 0
      simp [he]
  let B := univ.filter (fun i => Active v X i ∧ Y i ≤ y)
  by_cases hb : B.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_max_image B Y hb
    obtain ⟨hai,hyi⟩ := (mem_filter.mp hi).2
    have w := on_edge_bound h ht i _ fresh (cross i hai)
    have diff (j : ZMod n) :
        ray (v j) (v (j+1)) (X,y) - ray (v j) (v (j+1)) (X,Y i) =
        if j = i then s (y-Y i) * J i else 0 := by
      rw [f, f]
      by_cases hj : j = i
      · subst j; simp [s]
      rw [if_neg hj]
      by_cases ha : Active v X j
      · have he : Y j ≠ Y i := by
          intro g
          have t := cross j ha
          rw [g] at t
          exact hj (cut_unique h ht t (cross i hai))
        by_cases hy : Y j ≤ y
        · have := hm j (mem_filter.mpr ⟨mem_univ _,ha,hy⟩)
          rw [pos_s (by omega : 0 < y-Y j),pos_s (by omega : 0 < Y i-Y j),sub_self]
        · rw [neg_s (by omega : y-Y j < 0),neg_s (by omega : Y i-Y j < 0),sub_self]
      · have he : J j = 0 := not_ne_iff.mp ha
        simp [he]
    have g := sum_congr (s₁ := univ) rfl (fun j _ => diff j)
    simp only [sum_sub_distrib,sum_ite_eq',mem_univ,if_true] at g
    have le : |s (y-Y i) * J i| ≤ 1 := by
      unfold s J jump
      split_ifs <;> norm_num
    unfold winding at *
    rw [abs_le] at w le ⊢
    omega
  · have he (i : ZMod n) : ray (v i) (v (i+1)) (X,y) = -J i := by
      rw [f]
      by_cases ha : Active v X i
      · have hy : ¬ Y i ≤ y := fun e => hb ⟨i,mem_filter.mpr ⟨mem_univ _,ha,e⟩⟩
        rw [neg_s (by omega : y-Y i < 0),neg_one_mul]
      · have hj : J i = 0 := not_ne_iff.mp ha
        simp [hj]
    unfold winding
    simp_rw [he]
    rw [sum_neg_distrib, show ∑ i, J i = 0 from side_sum_zero v (X,0)]
    norm_num

def dil (k : ℤ) (p : Pt) : Pt := (k*p.1,k*p.2)

lemma dil_det (a b c : Pt) (k : ℤ) :
    det (dil k a) (dil k b) (dil k c) = (k*k) * det a b c := by
  unfold det dil
  ring

omit [NeZero n] in
lemma dil_simple (h : Simple v) {k : ℤ} (hk : 0 < k) : Simple (dil k ∘ v) where
  size := h.size
  unique _ _ e := h.unique (mul_left_cancel₀ hk.ne' e)
  separated i j he hp hq := by
    have hv := h.separated i j he hp hq
    have eq (u w : ℤ) : (k*k*u) * (k*k*w) ≤ 0 ↔ u*w ≤ 0 := by
      rw [show k*k*u*(k*k*w) = (k*k*(k*k))*(u*w) by ring]
      have hp : 0 < k*k*(k*k) := by positivity
      exact ⟨fun g => le_of_not_gt (fun f => (mul_pos hp f).not_ge g),
        mul_nonpos_of_nonneg_of_nonpos hp.le⟩
    simpa only [Function.comp_apply, dil_det, eq] using hv

omit [NeZero n] in
lemma dil_turn (h : Turns v) {k : ℤ} (hk : 0 < k) : Turns (dil k ∘ v) := by
  intro i
  simp only [Function.comp_apply, dil_det]
  exact mul_ne_zero (by positivity) (h i)

lemma dil_jump (a b p : Pt) {k : ℤ} (hk : 0 < k) :
    jump (dil k a) (dil k b) (dil k p) = jump a b p := by
  simp only [jump,dil,mul_lt_mul_iff_right₀ hk]

lemma dil_wind (v : ZMod n → Pt) (p : Pt) {k : ℤ} (hk : 0 < k) :
    winding (dil k ∘ v) (dil k p) = winding v p := by
  simp only [winding,Function.comp_apply,ray,dil_det,dil_jump _ _ _ hk,s_scale (mul_pos hk hk)]

lemma cut_scaled {a b : Pt} {k X : ℤ} (l : a.1 < X) (r : X < b.1)
    (hd : b.1 - a.1 ∣ k) : ∃ Y, Cut (dil k a) (dil k b) (k*X,Y) := by
  obtain ⟨d,rfl⟩ := hd
  refine ⟨d*((b.1-X)*a.2+(X-a.1)*b.2),⟨b.1-X,X-a.1,by omega,by omega,?_,?_⟩⟩ <;>
    unfold dil <;> ring

lemma wind_fresh (h : Simple v) (ht : Turns v) (p : Pt) (hp : ∀ i, p.1 ≠ (v i).1) :
    |winding v p| ≤ 2 := by
  let dx (i : ZMod n) := (v (i+1)).1 - (v i).1
  let k := ∏ i, |dx i|
  have hk : 0 < k := by
    apply prod_pos
    intro i _
    exact abs_pos.mpr (sub_ne_zero.mpr (fun e => next_ne h.size i (h.unique e)))
  have hd (i) : dx i ∣ k := by
    have f : |dx i| ∣ k := dvd_prod_of_mem (fun i => |dx i|) (mem_univ i)
    simpa using f
  have a (i) : ∃ Y, Active (dil k ∘ v) (k*p.1) i →
      Cut (dil k (v i)) (dil k (v (i+1))) (k*p.1,Y) := by
    by_cases he : Active (dil k ∘ v) (k*p.1) i
    · have g : jump (v i) (v (i+1)) p ≠ 0 := by rw [← dil_jump _ _ _ hk]; exact he
      have f := hp i
      have f' := hp (i+1)
      by_cases l : (v i).1 < p.1
      · have r : p.1 < (v (i+1)).1 := by unfold jump at g; split_ifs at g <;> omega
        obtain ⟨Y,hY⟩ := cut_scaled l r (hd i)
        exact ⟨Y,fun _ => hY⟩
      · have r : (v (i+1)).1 < p.1 := by unfold jump at g; split_ifs at g <;> omega
        obtain ⟨Y,⟨u,w,hu,hw,hx,hy⟩⟩ := cut_scaled r (by exact lt_of_le_of_ne (le_of_not_gt l) f)
          (show (v i).1 - (v (i+1)).1 ∣ k by rw [← neg_sub,neg_dvd]; exact hd i)
        exact ⟨Y, fun _ => ⟨w,u,hw,hu,by rw [add_comm w, hx, add_comm],by rw [add_comm w,hy,add_comm]⟩⟩
    · exact ⟨0,fun ha => (he ha).elim⟩
  choose Y hY using a
  rw [← dil_wind v p hk]
  exact fresh_bound (dil_simple h hk) (dil_turn ht hk) _ _
    (fun i e => hp i (mul_left_cancel₀ hk.ne' e)) Y hY

-- Scale the grid and move slightly to the left, preserving the half-open
-- convention. Average an upward and a downward perturbation to handle ties.
def probe (k t : ℤ) (p : Pt) : Pt := (k*p.1-1,k*p.2+t)

lemma probe_lt {k : ℤ} (hk : 1 < k) (x y : ℤ) : k*x < k*y-1 ↔ x < y := by
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (by omega : k*x < k*y) (by omega)
  · intro h
    have u := mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) (show 0 ≤ k by omega)
    rw [mul_add,mul_one] at u
    omega

lemma probe_fresh {k : ℤ} (hk : 1 < k) (x y : ℤ) : k*y-1 ≠ k*x := by
  by_cases h : x < y
  · have := (probe_lt hk x y).mpr h
    omega
  · have := mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ k by omega)
    omega

lemma probe_ray {k : ℤ} (hk : 1 < k) (a b p : Pt) (t : ℤ) :
    ray (dil k a) (dil k b) (probe k t p) =
      s (k * det a b p + ((b.1-a.1)*t + (b.2-a.2))) * |jump a b p| := by
  have he : det (dil k a) (dil k b) (probe k t p) =
      k*(k * det a b p + ((b.1-a.1)*t + (b.2-a.2))) := by unfold det dil probe; ring
  unfold ray
  rw [he, s_scale (by omega)]
  simp only [jump, dil, probe, probe_lt hk]

lemma pair_sign {k u w z : ℤ} (hu : |u| < k) (hw : |w| < k) (h : s u = -s w) :
    s (k*z+u) + s (k*z+w) = 2*s z := by
  rw [abs_lt] at hu hw
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have hh : k*z ≤ k*(-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_neg_one] at hh
    rw [neg_s hz, neg_s (by omega : k*z+u < 0),neg_s (by omega : k*z+w < 0)]
    norm_num
  · rw [hz,mul_zero,zero_add,zero_add,h]
    simp [s]
  · have hh : k*1 ≤ k*z := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_one] at hh
    rw [pos_s hz, pos_s (by omega : 0 < k*z+u),pos_s (by omega : 0 < k*z+w)]
    norm_num

lemma offset {N a b : ℤ} (ha : |a| < N) (hb : |b| < N) (hne : a ≠ 0) :
    |a*N+b| < N*N+N ∧ |a*(-N)+b| < N*N+N ∧ s (a*N+b) = -s (a*(-N)+b) := by
  have hn : 0 < N := lt_of_le_of_lt (abs_nonneg _) ha
  have hm : |a*N| < N*N := by simpa only [abs_mul,abs_of_pos hn] using
    (show |a| * N < N*N from mul_lt_mul_of_pos_right ha hn)
  rw [abs_lt] at hm hb
  rw [mul_neg]
  refine ⟨abs_lt.mpr (by omega),abs_lt.mpr (by omega),?_⟩
  rcases lt_or_gt_of_ne hne with e|e
  · have hg := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hn.le
    rw [neg_one_mul] at hg
    rw [neg_s (by omega : a*N+b < 0),pos_s (by omega : 0 < -(a*N)+b)]
  · have hg := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hn.le
    rw [one_mul] at hg
    rw [pos_s (by omega : 0 < a*N+b),neg_s (by omega : -(a*N)+b < 0)]
    norm_num

lemma winding_bound (h : Simple v) (ht : Turns v)
    (hv : ∀ i, (v i).1 ∈ grid n ∧ (v i).2 ∈ grid n) (p : Pt) :
    |winding v p| ≤ 2 := by
  let N : ℤ := n
  let k := N*N+N
  have hn := h.size
  have hk : 1 < k := by unfold k N; nlinarith
  have b (t : ℤ) : |winding (dil k ∘ v) (probe k t p)| ≤ 2 :=
    wind_fresh (dil_simple h (by omega)) (dil_turn ht (by omega)) _ (fun _ => probe_fresh hk _ _)
  have eq : winding (dil k ∘ v) (probe k N p) + winding (dil k ∘ v) (probe k (-N) p) =
      2 * winding v p := by
    unfold winding
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have a := hv i
    have c := hv (i+1)
    simp only [grid,mem_Icc] at a c
    obtain ⟨l,r,e⟩ := offset (N:=N) (a := (v (i+1)).1-(v i).1) (b := (v (i+1)).2-(v i).2)
      (by rw [abs_lt]; unfold N; omega) (by rw [abs_lt]; unfold N; omega)
      (sub_ne_zero.mpr fun g => next_ne h.size i (h.unique g))
    simp only [Function.comp_apply,probe_ray hk]
    rw [← add_mul, pair_sign l r e, mul_assoc]
    rfl
  have b₁ := b N
  have b₂ := b (-N)
  rw [abs_le] at b₁ b₂ ⊢
  omega

lemma polygon_turns (hn : 22 < n) (h : Valid n x y) : Turns (polygon n x y) := by
  intro i
  have g := h.2.2.1 i.val (ZMod.val_lt i) (i+1).val (ZMod.val_lt _)
    (index_ne (next_ne hn i).symm)
  rw [← rot]
  simp only [det,polygon,succ_val]
  simp only [cr,succ_val] at g
  intro e
  apply g
  linear_combination e

def quad (a p : Pt) : ℤ :=
  |(if a.1 < p.1 then (1:ℤ) else 0) - (if a.2 < p.2 then 1 else 0)|

lemma across {a b p : Pt} (ha : a.1 < p.1) (hb : p.1 ≤ b.1)
    (hy : p.2 ≤ a.2) (hz : p.2 ≤ b.2) (hne : b ≠ p) (hh : a.2 ≠ b.2) :
    s (det a b p) = -1 := by
  have t := extreme_y_aux ha hb hne (t:=-1) (by omega) (by omega) (by decide) hh
  exact t.trans (by decide)

lemma across' {a b p : Pt} (ha : a.1 < p.1) (hb : p.1 ≤ b.1)
    (hy : a.2 < p.2) (hz : b.2 < p.2) (hne : b ≠ p) (hh : a.2 ≠ b.2) :
    s (det a b p) = 1 := by
  have t := extreme_y_aux ha hb hne (t:=1) (by omega) (by omega) (by decide) hh
  exact t.trans (by decide)

lemma swap_det (a b p : Pt) : det a.swap b.swap p.swap = -det a b p := by
  unfold det
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

lemma swap_base {a b p : Pt} (hy : a.2 ≠ b.2) (ha : a ≠ p) (hb : b ≠ p)
    (g : a.2 < p.2 ↔ b.2 < p.2) : ray a b p = quad b p - quad a p := by
  have e (c d : Pt) (hn : d ≠ p) (hne : c.2 ≠ d.2)
      (l : c.1 < p.1) (r : ¬ d.1 < p.1)
      (k : c.2 < p.2 ↔ d.2 < p.2) :
      ray c d p = quad d p - quad c p := by
    by_cases g : d.2 < p.2
    · have z := across' l (le_of_not_gt r) (k.mpr g) g hn hne
      norm_num [ray,jump,quad,l,r,g,k.mpr g,z]
    · have f : ¬ c.2 < p.2 := mt k.mp g
      have z := across l (le_of_not_gt r) (le_of_not_gt f) (le_of_not_gt g) hn hne
      norm_num [ray,jump,quad,l,r,g,f,z]
  by_cases l : a.1 < p.1 <;> by_cases r : b.1 < p.1
  · simp [ray,jump,quad,g,l,r]
  · exact e a b hb hy l r g
  · rw [ray_rev, e b a ha hy.symm r l g.symm]; ring
  · simp [ray,jump,quad,g,l,r]

lemma swap_ray {a b p : Pt} (hx : a.1 ≠ b.1) (hy : a.2 ≠ b.2)
    (ha : a ≠ p) (hb : b ≠ p) :
    ray a b p + ray a.swap b.swap p.swap = quad b p - quad a p := by
  by_cases g : a.2 < p.2 ↔ b.2 < p.2
  · rw [swap_base hy ha hb g]
    simp [ray,jump,g]
  by_cases j : a.1 < p.1 ↔ b.1 < p.1
  · have sa : a.swap ≠ p.swap := fun h => ha (Prod.swap_injective h)
    have sb : b.swap ≠ p.swap := fun h => hb (Prod.swap_injective h)
    have q (c : Pt) : quad c.swap p.swap = quad c p := by
      simp only [quad,Prod.fst_swap,Prod.snd_swap]; rw [abs_sub_comm]
    rw [swap_base (a:=a.swap) (b:=b.swap) hx sa sb j,q,q]
    simp [ray,jump,j]
  simp only [ray,jump,quad,swap_det,sneg,Prod.fst_swap]
  split_ifs <;> norm_num <;> tauto

def Separate (v : ZMod n → Pt) := ∀ i, (v i).1 ≠ (v (i+1)).1 ∧ (v i).2 ≠ (v (i+1)).2

lemma swap_wind (p : Pt) (h : Separate v) (hp : ∀ i, v i ≠ p) :
    winding (Prod.swap ∘ v) p.swap = -winding v p := by
  have e (i : ZMod n) := swap_ray (h i).1 (h i).2 (hp i) (hp (i+1))
  have g := sum_congr (s₁ := univ) rfl (fun i _ => e i)
  rw [sum_add_distrib,sum_sub_distrib,shift (fun i => quad (v i) p) 1] at g
  simp only [winding,Function.comp_apply]
  omega

def reflect (n : ℕ) (a : ℤ) := (n:ℤ)+1-a
def up (n : ℕ) (a : Pt) : Pt := (a.1,reflect n a.2)
def mirrorPt (n : ℕ) (a : Pt) : Pt := (reflect n a.1,a.2)
def rev (v : ZMod n → Pt) := up n ∘ v
def tr (v : ZMod n → Pt) := Prod.swap ∘ v
def mir (v : ZMod n → Pt) := mirrorPt n ∘ v

lemma rev_wind (v : ZMod n → Pt) (p : Pt) :
    winding (rev v) (up n p) = -winding v p := by
  have e (a b : Pt) : det (up n a) (up n b) (up n p) = -det a b p := by
    unfold det up reflect
    ring
  simp only [winding,rev,Function.comp_apply,ray,e,sneg,jump,neg_mul,sum_neg_distrib]
  rfl

-- Vertices have already been counted. Each other interior grid point
-- contributes the difference between two and its absolute crossing count.
def fee (v : ZMod n → Pt) (p : Pt) :=
  if p ∈ vertices v then (0:ℤ) else 2-|winding v p|

def bot (v : ZMod n → Pt) :=
  if (1,1) ∈ vertices v then (2:ℤ) else 0

def bill (v : ZMod n → Pt) := bot v + fee v (2,2) + fee v (2,3) + fee v (3,2) + fee v (3,3)

lemma tr_mem (p : Pt) : p.swap ∈ vertices (tr v) ↔ p ∈ vertices v := by
  simp [vertices,tr]

lemma rev_mem (p : Pt) : up n p ∈ vertices (rev v) ↔ p ∈ vertices v := by
  have he : Function.Injective (up n) := by
    intro a b h
    simp only [up,reflect,Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  simp only [vertices,mem_image,rev,Function.comp_apply,he.eq_iff]

lemma rev_fee (p : Pt) : fee (rev v) (up n p) = fee v p := by
  simp only [fee,rev_mem,rev_wind,abs_neg]

lemma tr_fee (h : Separate v) (p : Pt) : fee (tr v) p.swap = fee v p := by
  unfold fee
  simp only [tr_mem]
  split
  · rfl
  next he =>
    have hp (i) : v i ≠ p := fun e => he (mem_image.mpr ⟨i,mem_univ _,e⟩)
    rw [tr,swap_wind p h hp,abs_neg]

lemma mir_fee (h : Separate v) (p : Pt) : fee (mir v) (mirrorPt n p) = fee v p := by
  have hs : Separate (rev (tr v)) := by
    intro i
    have hi := h i
    simp only [rev,tr,Function.comp_apply,up,reflect,Prod.fst_swap,Prod.snd_swap]
    exact ⟨hi.2,by omega⟩
  exact (tr_fee hs (up n p.swap)).trans ((rev_fee p.swap).trans (tr_fee h p))

lemma tr_bill (h : Separate v) : bill (tr v) = bill v := by
  have e (a b : ℤ) : fee (tr v) (a,b) = fee v (b,a) := tr_fee h (b,a)
  have f : bot (tr v) = bot v := by
    unfold bot
    simp only [show (1,1) ∈ vertices (tr v) ↔ (1,1) ∈ vertices v from tr_mem (1,1)]
  unfold bill
  rw [f,e,e,e,e]
  ring

-- Consequences of a putative counterexample in any orientation of
-- the square. The last inequality charges two for each occupied corner.
structure Board (v : ZMod n → Pt) : Prop where
  size : 22 < n
  bounds : ∀ i, 1 ≤ (v i).1 ∧ (v i).1 ≤ n ∧ 1 ≤ (v i).2 ∧ (v i).2 ≤ n
  xi : Function.Injective (fun i => (v i).1)
  yi : Function.Injective (fun i => (v i).2)
  nonneg : ∀ p, 0 ≤ fee v p
  small : ∀ S : Finset Pt, S ⊆ inside n → ∑ p ∈ S, fee v p ≤ 4
  low : bill v + bill (rev v) + bill (mir v) + bill (rev (mir v)) ≤ 4

lemma Board.sep (h : Board v) : Separate v := fun i =>
  ⟨fun e => next_ne h.size i (h.xi e.symm),fun e => next_ne h.size i (h.yi e.symm)⟩

omit [NeZero n] in
lemma rev_rev (v : ZMod n → Pt) : rev (rev v) = v := by
  funext i
  simp [rev,up,reflect]

lemma Board.flipY (h : Board v) : Board (rev v) where
  size := h.size
  bounds i := by
    have := h.bounds i
    simp only [rev,up,Function.comp_apply,reflect]; omega
  xi := h.xi
  yi := by
    intro i j he
    apply h.yi
    simp only [rev,up,Function.comp_apply,reflect] at he
    dsimp
    omega
  nonneg p := by
    have eq : up n (up n p) = p := by simp [up,reflect]
    rw [← eq,rev_fee]
    exact h.nonneg _
  small S hs := by
    have eq (p : Pt) : fee (rev v) p = fee v (up n p) := by
      rw [← rev_fee,rev_rev]
    have he : Function.Injective (up n) := by
      intro a b g
      simp only [up,reflect,Prod.mk.injEq] at g
      exact Prod.ext g.1 (by omega)
    simp_rw [eq]
    rw [← sum_image he.injOn]
    apply h.small
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have t := hs hq
    simp only [inside,mem_product,mem_Ioo,up,reflect] at t ⊢
    omega
  low := by
    change bill (rev v) + bill (rev (rev v)) + bill (rev (mir v)) + bill (rev (rev (mir v))) ≤ 4
    rw [rev_rev,rev_rev]
    linarith only [h.low]

lemma Board.transpose (h : Board v) : Board (tr v) where
  size := h.size
  bounds i := by
    have := h.bounds i
    simp only [tr,Function.comp_apply,Prod.fst_swap,Prod.snd_swap]; omega
  xi := h.yi
  yi := h.xi
  nonneg p := (h.nonneg p.swap).trans_eq (tr_fee h.sep p.swap).symm
  small S hs := by
    have eq (p : Pt) : fee (tr v) p = fee v p.swap := tr_fee h.sep p.swap
    simp_rw [eq]
    rw [← sum_image Prod.swap_injective.injOn]
    apply h.small
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have t := hs hq
    simp only [inside,mem_product,mem_Ioo,Prod.fst_swap,Prod.snd_swap] at t ⊢
    tauto
  low := by
    have sm : Separate (mir v) := by
      intro i
      have hi := h.sep i
      simp only [mir,mirrorPt,Function.comp_apply,reflect]
      exact ⟨by omega,hi.2⟩
    have sr : Separate (rev (mir v)) := by
      intro i
      have hi := h.sep i
      simp only [rev,up,mir,mirrorPt,Function.comp_apply,reflect]
      omega
    change bill (tr v) + bill (tr (mir v)) + bill (tr (rev v)) + bill (tr (rev (mir v))) ≤ 4
    rw [tr_bill h.sep,tr_bill sm,tr_bill h.flipY.sep,tr_bill sr]
    linarith only [h.low]

lemma Board.flipX (h : Board v) : Board (mir v) := h.transpose.flipY.transpose

def Adj (i j : ZMod n) := i+1 = j ∨ j+1 = i

omit [NeZero n] in
lemma Adj.sym {i j : ZMod n} (h : Adj i j) : Adj j i := h.symm

omit [NeZero n] in
lemma Adj.two {i a b c : ZMod n} (ha : Adj i a) (hb : Adj i b) (hc : Adj i c)
    (h : a ≠ b) : c = a ∨ c = b := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> grind

lemma lower (p : Pt) (h : winding v p ≠ 0) :
    ∃ i j, Adj i j ∧ (v i).1 < p.1 ∧ p.1 ≤ (v j).1 ∧ 0 ≤ det (v i) (v j) p := by
  by_contra! g
  apply h
  rw [← neg_zero,← side_sum_zero v p,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases l : (v i).1 < p.1 <;> by_cases r : (v (i+1)).1 < p.1
  · simp [ray,jump,l,r]
  · have e := g i (i+1) (.inl rfl) l (le_of_not_gt r)
    simp [ray,jump,l,r,neg_s e]
  · have e := g (i+1) i (.inr rfl) r (le_of_not_gt l)
    rw [ray_rev]
    simp [ray,jump,l,r,neg_s e]
  · simp [ray,jump,l,r]

lemma live (p : Pt) (h : fee v p < 2) (ne : ∀ i, v i ≠ p) : winding v p ≠ 0 := by
  have g : p ∉ vertices v := by
    intro hp
    obtain ⟨i,_,hi⟩ := mem_image.mp hp
    exact ne i hi
  intro e
  simp [fee,g,e] at h

lemma Board.near (h : Board v) :
    ∃ i j, Adj i j ∧ (v i).1 = 1 ∧ 2 ≤ (v j).1 ∧
      ((v j).1-2)*((v i).2-5) + ((v j).2-5) ≤ 0 := by
  let S := ({(2,2),(2,3),(2,4),(2,5)} : Finset Pt)
  have hn := h.size
  have hs : S ⊆ inside n := by
    intro p hp
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp only [inside,mem_product,mem_Ioo] <;> omega
  have ex : ∃ p ∈ S, winding v p ≠ 0 := by
    by_contra! g
    have u (a : ℤ) (ha : (2,a) ∈ S) :
        fee v (2,a) = 2 - (if (2,a) ∈ vertices v then 2 else 0) := by
      simp [fee,g _ ha]; split <;> norm_num
    have ub := h.small S hs
    have eq : ∑ p ∈ S, fee v p = fee v (2,2)+fee v (2,3)+fee v (2,4)+fee v (2,5) := by
      norm_num [S,add_assoc]
    rw [eq,u 2 (by simp [S]),u 3 (by simp [S]),u 4 (by simp [S]),u 5 (by simp [S])] at ub
    have uni (a b : ℤ) (ea : (2,a) ∈ vertices v) (eb : (2,b) ∈ vertices v) : a = b := by
      obtain ⟨i,_,ei⟩ := mem_image.mp ea
      obtain ⟨j,_,ej⟩ := mem_image.mp eb
      have he := h.xi (show (v i).1 = (v j).1 by rw [ei,ej])
      rw [he,ej] at ei
      exact (congrArg Prod.snd ei).symm
    split_ifs at ub <;> first | omega | grind
  obtain ⟨p,hp,hw⟩ := ex
  obtain ⟨i,j,ha,hl,hr,he⟩ := lower p hw
  have hxy : p.1 = 2 ∧ p.2 ≤ 5 := by
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  have hi := h.bounds i
  have l : (v i).1 = 1 := by omega
  refine ⟨i,j,ha,l,by omega,?_⟩
  unfold det at he
  rw [l,hxy.1] at he
  nlinarith [mul_nonneg (show 0 ≤ (v j).1-1 by omega) (show 0 ≤ 5-p.2 by omega)]

-- The long edge at the left, indexed from its lower end. Reflections
-- and transposition transport this description to all four sides.
def Along (v : ZMod n → Pt) (i j : ZMod n) : Prop :=
  Adj i j ∧ (v i).1 + (v j).1 = 3 ∧ (v i).2 ≤ 9 ∧ (n:ℤ)-8 ≤ (v j).2

lemma Board.along (h : Board v) : ∃ i j, Along v i j := by
  obtain ⟨i,j,e,a,b,c⟩ := h.near
  obtain ⟨i',k,f,d,g,z⟩ := h.flipY.near
  simp only [rev,Function.comp_apply,up,reflect] at d g z
  have he := h.xi (d.trans a.symm)
  subst i'
  have hn := h.size
  have s := h.bounds j
  have t := h.bounds k
  have u := h.bounds i
  have l : (v j).1 = 2 ∧ (v j).2 ≤ 5 ∨ 3 ≤ (v j).1 ∧ (v i).2 ≤ 9 := by
    by_cases p : (v j).1 = 2
    · rw [p] at c
      left; exact ⟨p,by norm_num at c; omega⟩
    · right
      refine ⟨by omega,?_⟩
      by_contra! r
      nlinarith [mul_nonneg (show 0 ≤ (v j).1-3 by omega) (show 0 ≤ (v i).2-5 by omega)]
  have r : (v k).1 = 2 ∧ (n:ℤ)-4 ≤ (v k).2 ∨ 3 ≤ (v k).1 ∧ (n:ℤ)-8 ≤ (v i).2 := by
    by_cases p : (v k).1 = 2
    · rw [p] at z
      left; exact ⟨p,by norm_num at z; omega⟩
    · right
      refine ⟨by omega,?_⟩
      by_contra! q
      nlinarith [mul_nonneg (show 0 ≤ (v k).1-3 by omega) (show 0 ≤ (n:ℤ)-4-(v i).2 by omega)]
  rcases l with l|l <;> rcases r with r|r
  · have hj := h.xi (l.1.trans r.1.symm)
    subst k
    omega
  · exact ⟨j,i,e.sym,by omega,by omega,by omega⟩
  · exact ⟨i,k,f,by omega,by omega,by omega⟩
  · omega

lemma Board.noFar (h : Board v) {i j k : ZMod n} (e : Along v i j)
    (hj : (v j).1 = 1) (hk : (v k).1 = 3) (hl : (v k).2 ≤ 2) (a : Adj j k) : False := by
  obtain ⟨b,c,bc,bx,cx,z⟩ := h.flipY.near
  simp only [rev,Function.comp_apply,up,reflect] at bx cx z
  have hb := h.xi (bx.trans hj.symm)
  subst b
  have hn := h.size
  have bj := h.bounds j
  obtain ⟨ij,s,t,_⟩ := e
  have ne : i ≠ k := by intro g; subst k; omega
  rcases ij.sym.two a bc ne with rfl|rfl
  · rw [show (v c).1 = 2 by omega] at z
    norm_num at z
    omega
  · rw [hk] at z
    norm_num at z
    omega

variable {i j k l : ZMod n}

omit [NeZero n] in
lemma Along.back (a : Along v i j) : Along (rev v) j i := by
  obtain ⟨e,f,g,h⟩ := a
  exact ⟨e.sym,by simp [rev,up]; omega,by simp [rev,up,reflect]; omega,
    by simp [rev,up,reflect]; omega⟩

lemma Board.first (h : Board v) (a : Along v i j) {t : ZMod n} (hx : (v t).1 ≤ 2) :
    t = i ∨ t = j := by
  have m := h.bounds i
  have w := h.bounds j
  have r := h.bounds t
  have e := a.2.1
  by_cases p : (v t).1 = (v i).1
  · exact .inl (h.xi p)
  · exact .inr (h.xi (by dsimp; omega))

lemma Board.inner (h : Board v) (a : Along v i j) (b : Along (tr v) k l) (ne : i ≠ k) :
    3 ≤ (v k).1 := by
  by_contra! e
  rcases h.first a (show (v k).1 ≤ 2 by omega) with f|f
  · exact ne f.symm
  · have u := h.bounds l
    have hn := h.size
    have m := a.2.2.2
    have s : (v k).2 + (v l).2 = 3 := b.2.1
    subst k
    omega

lemma Board.bill_nn (h : Board v) : 0 ≤ bill v := by
  have e : 0 ≤ bot v := by unfold bot; split <;> omega
  unfold bill
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg e (h.nonneg _)) (h.nonneg _))
    (h.nonneg _)) (h.nonneg _)

lemma Board.row (h : Board v) (a : Along v i j) {y : ℤ} (hy : y ≤ 3)
    (big : y < (v i).2 ∨ (v i).1 = 1) (cheap : fee v (2,y) < 2) :
    (v i).1 = 1 ∧ ∃ t, Adj i t ∧ 3 ≤ (v t).1 ∧
      ((v t).1-2)*((v i).2-y) + ((v t).2-y) ≤ 0 := by
  have hn := h.size
  obtain ⟨ha,he,hlo,hhi⟩ := a
  have aa : Along v i j := ⟨ha,he,hlo,hhi⟩
  have hi := h.bounds i
  have hj := h.bounds j
  have w : winding v (2,y) ≠ 0 := by
    apply live _ cheap
    intro t ht
    have xt : (v t).1 = 2 := congrArg Prod.fst ht
    have yt : (v t).2 = y := congrArg Prod.snd ht
    rcases h.first aa (t:=t) xt.le with rfl|rfl <;> omega
  obtain ⟨u,t,e,f,g,r⟩ := lower _ w
  change (v u).1 < 2 at f
  change 2 ≤ (v t).1 at g
  have bu := h.bounds u
  have bt := h.bounds t
  have z : ((v t).1-2)*((v u).2-y) + ((v t).2-y) ≤ 0 := by
    unfold det at r
    rw [show (v u).1 = 1 by omega] at r
    dsimp at r
    linarith only [r]
  have ge : 3 ≤ (v t).1 := by
    by_contra! m
    rw [show (v t).1 = 2 by omega] at z
    norm_num at z
    rcases h.first aa (t:=t) (by omega) with rfl|rfl <;> omega
  rcases h.first aa (t:=u) (by omega) with hu|hu
  · subst u; exact ⟨by omega,t,e,ge,z⟩
  · subst u
    nlinarith [mul_nonneg (show 0 ≤ (v t).1-3 by omega) (show 0 ≤ (v j).2-y by omega)]

lemma Board.corner (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (ne : i ≠ k) (cheap : fee v (2,2) < 2) :
    (v i).1 = 1 ∧ (v i).2 = 3 ∧ (v k).1 = 3 ∧ (v k).2 = 1 ∧ Adj i k := by
  have z : 3 ≤ (v i).2 := h.transpose.inner b a ne.symm
  obtain ⟨hx,t,e,f,r⟩ := h.row a (by decide) (.inl (by omega)) cheap
  have bt := h.bounds t
  have hn := h.size
  have p : (v t).2 = 1 ∧ (v t).1 = 3 ∧ (v i).2 = 3 := by
    have q := mul_nonneg (show 0 ≤ (v t).1-3 by omega) (show 0 ≤ (v i).2-3 by omega)
    refine ⟨?_,?_,?_⟩ <;> nlinarith
  rcases h.transpose.first b (t:=t) (show (v t).2 ≤ 2 by omega) with he|he
  · subst t; exact ⟨hx,p.2.2,p.2.1,p.1,e⟩
  · have big : (n:ℤ)-8 ≤ (v l).1 := b.2.2.2
    subst t; omega

lemma Board.linked (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (ne : i ≠ k) : 1 ≤ fee v (2,2) := by
  by_contra! g
  obtain ⟨hx,hy,fx,fy,e⟩ := h.corner a b ne (by omega)
  have nv : (2,2) ∉ vertices v := by
    intro f
    obtain ⟨t,_,ht⟩ := mem_image.mp f
    have p : (v t).1 = 2 := congrArg Prod.fst ht
    have q : (v t).2 = 2 := congrArg Prod.snd ht
    have := a.2.2.2
    have hn := h.size
    rcases h.first a p.le with rfl|rfl <;> omega
  have z : ray (v i) (v k) (2,2) = 0 := by norm_num [ray,det,hx,hy,fx,fy,s]
  have rh (t : ZMod n) (p : t ≠ i) (q : t+1 ≠ i) : ray (v t) (v (t+1)) (2,2) = 0 := by
    have u (m : ZMod n) (e : m ≠ i) : ¬(v m).1 < 2 := by
      have := h.bounds m
      intro f
      exact e (h.xi (by dsimp; omega))
    simp [ray,jump,u t p,u _ q]
  have r (t : ZMod n) : |ray (v t) (v (t+1)) (2,2)| ≤ 1 := by
    unfold ray s jump
    split_ifs <;> norm_num
  have ub : |winding v (2,2)| ≤ 1 := by
    unfold winding
    rcases e with e|e
    · rw [sum_eq_single (i-1)]
      · exact r _
      · intro m _ hm
        by_cases f : m = i
        · subst m; rw [e,z]
        exact rh m f (fun d => hm (eq_sub_iff_add_eq.mpr d))
      · simp
    · rw [sum_eq_single i]
      · exact r _
      · intro m _ hm
        by_cases f : m+1 = i
        · have hm' : m = k := add_right_cancel (f.trans e.symm)
          subst m; rw [e,ray_rev,z,neg_zero]
        exact rh m hm f
      · simp
  rw [fee,if_neg nv] at g
  omega

lemma Board.zero (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (z : bill v ≤ 0) : i = k ∧ ((v i).1 = 2 ∨ (v k).2 = 2) := by
  have h₀ : 0 ≤ bot v := by unfold bot; split <;> omega
  have e : bot v + fee v (2,2) ≤ 0 := by
    unfold bill at z
    linarith only [z,h.nonneg (2,3),h.nonneg (3,2),h.nonneg (3,3)]
  have hi : i = k := by
    by_contra f
    have := h.linked a b f
    omega
  refine ⟨hi,?_⟩
  by_contra! f
  subst k
  have bi := h.bounds i
  have bj := h.bounds j
  have bl := h.bounds l
  have a' := a.2.1
  have b' : (v i).2 + (v l).2 = 3 := b.2.1
  have hv : (1,1) ∈ vertices v := mem_image.mpr ⟨i,mem_univ _,Prod.ext (by dsimp;omega) (by dsimp;omega)⟩
  rw [bot,if_pos hv] at e
  have := h.nonneg (2,2)
  omega

def Loose (v : ZMod n → Pt) (i : ZMod n) := ∃ t, Adj i t ∧
    3 ≤ (v t).1 ∧ (v t).1 ≤ (n:ℤ)-2 ∧ 3 ≤ (v t).2 ∧ (v t).2 ≤ (n:ℤ)-2

omit [NeZero n] in
lemma Loose.transpose (e : Loose v i) : Loose (tr v) i := by
  obtain ⟨t,g,a,b,c,d⟩ := e
  exact ⟨t,g,c,d,a,b⟩

omit [NeZero n] in
lemma Loose.flipX (e : Loose v i) : Loose (mir v) i := by
  obtain ⟨t,g,a,b,c,d⟩ := e
  exact ⟨t,g,by simp [mir,mirrorPt,reflect];omega,by simp [mir,mirrorPt,reflect];omega,c,d⟩

lemma Board.open_end (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (g : Loose v i) : i ≠ k ∧ ¬ Adj i k ∧ ¬ Adj i l := by
  obtain ⟨t,ht,xt,_,yt,_⟩ := g
  obtain ⟨ak,s,_,r⟩ := b
  change (v k).2 + (v l).2 = 3 at s
  change (n:ℤ)-8 ≤ (v l).1 at r
  have u := h.bounds k
  have w := h.bounds l
  have q := h.bounds i
  have hn := h.size
  obtain ⟨aj,p,z,y⟩ := a
  have jt : j ≠ t := by intro e; subst t; omega
  have jn : 1 ≤ (v j).1 := (h.bounds j).1
  have x : ¬ Adj i l := by
    intro e
    rcases aj.two ht e jt with f|f <;> subst l <;> omega
  refine ⟨fun f => x (f.symm ▸ ak),?_,x⟩
  intro e
  rcases aj.two ht e jt with f|f <;> subst k <;> omega

-- A link into the interior costs two more units beyond the loss at
-- (2,2). If (2,3) is a vertex, inspect the next column at (3,3).
lemma Board.more (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (ne : i ≠ k) (nk : ¬ Adj i k) (nl : ¬ Adj i l) :
    2 ≤ fee v (2,3) ∨ ((v i).1 = 2 ∧ 2 ≤ fee v (3,3)) := by
  have zi : 3 ≤ (v i).2 := h.transpose.inner b a ne.symm
  have hn := h.size
  have hi := h.bounds i
  have hj := h.bounds j
  have f := a.2.1
  have far := a.2.2.2
  have tall (t : ZMod n) (at' : Adj i t) : 3 ≤ (v t).2 := by
    by_contra! g
    rcases h.transpose.first b (t:=t) (show (v t).2 ≤ 2 by omega) with rfl|rfl
    · exact nk at'
    · exact nl at'
  by_cases p : 2 ≤ fee v (2,3)
  · exact Or.inl p
  right
  have q : ¬ (3 < (v i).2 ∨ (v i).1 = 1) := by
    intro g
    obtain ⟨hx,t,e,ht,r⟩ := h.row a (by decide) g (lt_of_not_ge p)
    have yt := tall t e
    have sn : (v i).2 ≠ (v t).2 := by
      intro eq
      have he := h.yi eq
      subst t
      omega
    have sumgt : 6 < (v i).2 + (v t).2 := by omega
    nlinarith [mul_nonneg (show 0 ≤ (v t).1-3 by omega) (show 0 ≤ (v i).2-3 by omega)]
  have ix : (v i).1 = 2 := by omega
  have iy : (v i).2 = 3 := by omega
  have jx : (v j).1 = 1 := by omega
  refine ⟨ix,?_⟩
  by_contra! g
  have nv (t : ZMod n) : v t ≠ (3,3) := by
    intro e
    have te := h.yi ((show (v t).2 = 3 from congrArg Prod.snd e).trans iy.symm)
    subst t
    rw [e] at ix
    norm_num at ix
  obtain ⟨u,t,e,hu,ht,r⟩ := lower _ (live _ g nv)
  change (v u).1 < 3 at hu
  change 3 ≤ (v t).1 at ht
  have bt := h.bounds t
  unfold det at r
  dsimp at r
  rcases h.first a (t:=u) (by omega) with d|d
  · subst u
    have yt := tall t e
    rw [ix,iy] at r
    have eq := h.yi (show (v t).2 = (v i).2 by omega)
    subst t
    omega
  · subst u
    rw [jx] at r
    by_cases z : (v t).1 = 3
    · have yt : (v t).2 ≤ 2 := by
        rw [z] at r
        have neq : (v t).2 ≠ 3 := by
          intro y
          have eq := h.yi (y.trans iy.symm)
          subst t
          omega
        omega
      exact h.noFar a jx z yt e
    · nlinarith [mul_nonneg (show 0 ≤ (v t).1-4 by omega) (show 0 ≤ (v j).2-3 by omega)]

-- A loose end would exhaust the budget of four. At each other corner
-- the two long edges would have to meet at a single noncorner vertex.
lemma Board.closed (h : Board v) (a : Along v i j) : ¬ Loose v i := by
  intro loose
  obtain ⟨k,l,b⟩ := h.transpose.along
  obtain ⟨m,p,c⟩ := h.flipX.along
  obtain ⟨u,t,d⟩ := h.flipY.transpose.along
  obtain ⟨ne,nk,nl⟩ := h.open_end a b loose
  have f : 2 ≤ fee v (2,2) := le_of_not_gt (fun g => nk (h.corner a b ne g).2.2.2.2)
  have g := h.more a b ne nk nl
  have e₁ := h.nonneg (2,3)
  have e₂ := h.nonneg (3,2)
  have e₃ := h.nonneg (3,3)
  have bn : 0 ≤ bot v := by unfold bot; split <;> omega
  have bl : 4 ≤ bill v := by unfold bill; omega
  have upb := h.low
  have b₁ := h.flipX.bill_nn
  have b₂ := h.flipY.bill_nn
  have b₃ := h.flipX.flipY.bill_nn
  have z₁ := h.flipY.zero a.back d (by omega)
  have z₂ := h.flipX.zero c b.back (by omega)
  have z₃ := h.flipX.flipY.zero c.back d.back (by omega)
  have nJ : ¬ Adj k j := by
    intro kj
    have jk := kj.sym
    have ji := a.1.sym
    have jt : Adj j t := z₁.1.symm ▸ d.1
    have ik := h.inner a b ne
    have hn := h.size
    have a₁ := a.2.1
    have a₂ := (h.bounds j).1
    have k₁ : (v k).1 ≤ 9 := b.2.2.1
    have t₁ : (n:ℤ)-8 ≤ (v t).1 := d.2.2.2
    have it : i ≠ t := by intro e; subst t; omega
    rcases ji.two jt jk it with r|r
    · exact ne r.symm
    · subst t; omega
  have g' := h.transpose.more b a ne.symm (fun r => nk r.sym) nJ
  have q (x y : ℤ) : fee (tr v) (x,y) = fee v (y,x) := tr_fee h.sep (y,x)
  rw [q,q] at g'
  change 2 ≤ fee v (3,2) ∨ (v k).2 = 2 ∧ 2 ≤ fee v (3,3) at g'
  have cap : bill v ≤ 4 := by omega
  unfold bill at cap
  have x₂ : (v i).1 = 2 := by omega
  have y₂ : (v k).2 = 2 := by omega
  have eq₁ : (v i).1 + (v j).1 = 3 := a.2.1
  have eq₂ : (v k).2 + (v l).2 = 3 := b.2.1
  have eq₃ := c.2.1
  have eq₄ := d.2.1
  have w₁ := z₁.2
  have w₂ := z₂.2
  have w₃ := z₃.2
  simp only [tr,rev,mir,up,mirrorPt,reflect,Function.comp_apply,Prod.fst_swap]
    at w₁ w₂ w₃ eq₃ eq₄
  omega

omit [NeZero n] in
lemma Loose.flipY (e : Loose v i) : Loose (rev v) i :=
  e.transpose.flipX.transpose

lemma Board.stuck (h : Board v) (e : Loose v i) : 3 ≤ (v i).1 := by
  obtain ⟨j,k,a⟩ := h.along
  by_contra! g
  rcases h.first a (t:=i) (by omega) with rfl|rfl
  · exact h.closed a e
  · exact h.flipY.closed a.back e.flipY

-- The cycle would be confined to the eight outer coordinate levels.
lemma Board.absurd (h : Board v) : False := by
  let inner (i : ZMod n) := 3 ≤ (v i).1 ∧ (v i).1 ≤ (n:ℤ)-2 ∧
      3 ≤ (v i).2 ∧ (v i).2 ≤ (n:ℤ)-2
  have step (i : ZMod n) (hi : inner (i+1)) : inner i := by
    have e : Loose v i := ⟨i+1,.inl rfl,hi⟩
    have a := h.flipX.stuck e.flipX
    have b := h.flipY.transpose.stuck e.flipY.transpose
    simp only [tr,rev,mir,up,mirrorPt,reflect,Function.comp_apply,Prod.fst_swap] at a b
    exact ⟨h.stuck e,by omega,h.transpose.stuck e.transpose,by omega⟩
  obtain ⟨a,b,f⟩ := h.along
  have out (i : ZMod n) : ¬ inner i := by
    have r (k : ℕ) : ¬ inner (a+k) := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero,add_zero]
        intro hh
        have := hh.1
        have := h.bounds b
        have := f.2.1
        omega
      | succ k ih =>
        rw [Nat.cast_succ,← add_assoc]
        exact fun g => ih (step _ g)
    simpa only [ZMod.natCast_zmod_val,show a+(i-a) = i by abel] using r (i-a).val
  obtain ⟨c,d,g⟩ := h.flipX.along
  obtain ⟨s,t,p⟩ := h.transpose.along
  obtain ⟨u,w,q⟩ := h.flipY.transpose.along
  have sub : (univ : Finset (ZMod n)) ⊆ {a,b,c,d,s,t,u,w} := by
    intro i _
    have o := out i
    unfold inner at o
    simp only [mem_insert,mem_singleton]
    by_cases hx : (v i).1 ≤ 2
    · rcases h.first f hx with z|z <;> tauto
    by_cases rx : (mir v i).1 ≤ 2
    · rcases h.flipX.first g rx with z|z <;> tauto
    by_cases hy : (tr v i).1 ≤ 2
    · rcases h.transpose.first p hy with z|z <;> tauto
    have ry : (tr (rev v) i).1 ≤ 2 := by
      simp only [tr,rev,mir,up,mirrorPt,reflect,Function.comp_apply,Prod.fst_swap] at rx hy ⊢
      omega
    rcases h.flipY.transpose.first q ry with z|z <;> tauto
  have le := card_le_card sub
  rw [card_univ,ZMod.card] at le
  have hn := h.size
  have cap : ({a,b,c,d,s,t,u,w} : Finset (ZMod n)).card ≤ 8 := by
    calc
      _ ≤ ({b,c,d,s,t,u,w} : Finset (ZMod n)).card + 1 := card_insert_le _ _
      _ ≤ 8 := by
        have e₁ := card_insert_le b ({c,d,s,t,u,w} : Finset (ZMod n))
        have e₂ := card_insert_le c ({d,s,t,u,w} : Finset (ZMod n))
        have e₃ := card_insert_le d ({s,t,u,w} : Finset (ZMod n))
        have e₄ := card_insert_le s ({t,u,w} : Finset (ZMod n))
        have e₅ := card_insert_le t ({u,w} : Finset (ZMod n))
        have e₆ := card_insert_le u ({w} : Finset (ZMod n))
        rw [card_singleton] at e₆
        omega
  omega

def tips (n : ℕ) := ({1,(n:ℤ)} : Finset ℤ)

def bonus (v : ZMod n → Pt) (p : Pt) : ℤ := if p ∈ vertices v then 2 else 0

-- Count horizontal and vertical extremes separately. An occupied
-- corner is counted in both sets.
lemma tip_bound (hn : 22 < n)
    (bounds : ∀ i, (v i).1 ∈ grid n ∧ (v i).2 ∈ grid n)
    (xi : Function.Injective (fun i => (v i).1)) (yi : Function.Injective (fun i => (v i).2)) :
    2*((outer v).card:ℤ) + (∑ p ∈ tips n ×ˢ tips n, bonus v p) ≤ 8 := by
  let X := (vertices v).filter fun p => p.1 ∈ tips n
  let Y := (vertices v).filter fun p => p.2 ∈ tips n
  have sx : Set.InjOn Prod.fst (X : Set Pt) := by
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    exact congrArg v (xi he)
  have sy : Set.InjOn Prod.snd (Y : Set Pt) := by
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    exact congrArg v (yi he)
  have xsub : X.image Prod.fst ⊆ tips n := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hp).2
  have ysub : Y.image Prod.snd ⊆ tips n := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hp).2
  have ts : (tips n).card = 2 := by
    have hn' : (1:ℤ) ∉ ({(n:ℤ)} : Finset ℤ) := by simp; omega
    rw [tips,card_insert_of_notMem hn',card_singleton]
  have cx := card_le_card xsub
  have cy := card_le_card ysub
  rw [card_image_of_injOn sx,ts] at cx
  rw [card_image_of_injOn sy,ts] at cy
  have sub : outer v ⊆ X ∪ Y := by
    intro p hp
    obtain ⟨hv,ho⟩ := mem_sdiff.mp hp
    obtain ⟨i,_,he⟩ := mem_image.mp hv
    have bg := bounds i
    rw [he] at bg
    simp only [inside,grid,mem_Icc,mem_product,mem_Ioo] at bg ho
    simp only [X,Y,mem_union,mem_filter,hv,true_and,tips,mem_insert,mem_singleton]
    omega
  have e : (tips n ×ˢ tips n).filter (fun p => p ∈ vertices v) = X ∩ Y := by
    ext p; simp [X,Y]; tauto
  have c := card_union_add_card_inter X Y
  have d := card_le_card sub
  unfold bonus
  rw [← sum_filter,e,sum_const,nsmul_eq_mul]
  omega

def nearSet (n : ℕ) := ({2,3,reflect n 2,reflect n 3} : Finset ℤ)

omit [NeZero n] in
lemma sum_near (hn : 22 < n) (f : ℤ → ℤ) :
    ∑ u ∈ nearSet n, f u = f 2 + (f 3 + (f (reflect n 2) + f (reflect n 3))) := by
  have a : (2 : ℤ) ∉ ({3,reflect n 2,reflect n 3} : Finset ℤ) := by simp [reflect];omega
  have b : (3 : ℤ) ∉ ({reflect n 2,reflect n 3} : Finset ℤ) := by simp [reflect];omega
  have c : reflect n 2 ∉ ({reflect n 3} : Finset ℤ) := by simp [reflect]
  rw [nearSet,sum_insert a,sum_insert b,sum_insert c,sum_singleton]

lemma sum_bills (hn : 22 < n) (h : Separate v) :
    bill v + bill (rev v) + bill (mir v) + bill (rev (mir v)) =
      (∑ p ∈ tips n ×ˢ tips n, bonus v p) +
      ∑ p ∈ nearSet n ×ˢ nearSet n, fee v p := by
  have n1 : (1:ℤ) ∉ ({(n:ℤ)} : Finset ℤ) := by simp; omega
  have R (v : ZMod n → Pt) (a b : ℤ) :
      fee (rev v) (a,b) = fee v (a,reflect n b) := by
    have e := rev_fee (v:=v) (a,reflect n b)
    rw [show up n (a,reflect n b) = (a,b) by simp [up,reflect]] at e
    exact e
  have M (a b : ℤ) : fee (mir v) (a,b) = fee v (reflect n a,b) := by
    have e := mir_fee h (reflect n a,b)
    rw [show mirrorPt n (reflect n a,b) = (a,b) by simp [mirrorPt,reflect]] at e
    exact e
  have r (v : ZMod n → Pt) (a : ℤ) :
      bonus (rev v) (a,1) = bonus v (a,n) := by
    have e := rev_mem (v:=v) (a,n)
    rw [show up n (a,n) = (a,1) by simp [up,reflect]] at e
    simp only [bonus,e]
  have m (b : ℤ) : bonus (mir v) (1,b) = bonus v (n,b) := by
    have e : (1,b) ∈ vertices (mir v) ↔ ((n:ℤ),b) ∈ vertices v := by
      have g := (tr_mem (v:=rev (tr v)) (b,1)).trans
        ((show (b,1) ∈ vertices (rev (tr v)) ↔ (b,(n:ℤ)) ∈ vertices (tr v) by
          simpa [up,reflect] using rev_mem (v:=tr v) (b,(n:ℤ))).trans (tr_mem (v:=v) ((n:ℤ),b)))
      exact g
    simp only [bonus,e]
  have bot_eq (w : ZMod n → Pt) : bot w = bonus w (1,1) := rfl
  rw [sum_product,sum_product]
  simp only [bill,bot_eq,r,m,R,M,tips,sum_insert n1,sum_singleton,sum_near hn]
  abel

lemma fee_total (v : ZMod n → Pt) : ∑ p ∈ inside n, fee v p = loss v := by
  rw [← sum_subset (show free v ⊆ inside n from sdiff_subset) (f:=fee v) (by
    intro p hp he
    have hv : p ∈ vertices v := by
      by_contra nv
      exact he (mem_sdiff.mpr ⟨hp,nv⟩)
    simp [fee,hv])]
  exact sum_congr rfl fun p hp => if_neg (mem_sdiff.mp hp).2

lemma corner_loss (hn : 22 < n) (h : Valid n x y) :
    2*((outer (polygon n x y)).card:ℤ)-3 ≤ loss (polygon n x y) := by
  let v := polygon n x y
  have b : ∀ i, (v i).1 ∈ grid n ∧ (v i).2 ∈ grid n := polygon_mem h
  have hx : Function.Injective (fun i => (v i).1) := (polygon_simple hn h).unique
  have hy : Function.Injective (fun i => (v i).2) := by
    intro i j e
    have he : y i.val = y j.val := Nat.cast_injective (R := ℤ) e
    exact of_not_not fun ne => index_ne ne (h.2.1.injOn (ZMod.val_lt i) (ZMod.val_lt j) he)
  have hs : Separate v := fun i => ⟨fun e => next_ne hn i (hx e.symm),fun e => next_ne hn i (hy e.symm)⟩
  have nn (p : Pt) : 0 ≤ fee v p := by
    unfold fee
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (winding_bound (polygon_simple hn h) (polygon_turns hn h) b p)
  have sub (S : Finset Pt) (he : S ⊆ inside n) : ∑ p ∈ S, fee v p ≤ loss v :=
    (sum_le_sum_of_subset_of_nonneg he fun p _ _ => nn p).trans_eq (fee_total v)
  by_contra! bad
  change loss v < 2*((outer v).card:ℤ)-3 at bad
  have z := tip_bound hn b hx hy
  have nb : 0 ≤ ∑ p ∈ tips n ×ˢ tips n, bonus v p := by
    apply sum_nonneg
    intro p _
    unfold bonus
    split <;> omega
  apply Board.absurd (v:=v)
  refine ⟨hn,?_,hx,hy,nn,?_,?_⟩
  · intro i
    simpa only [grid,mem_Icc,and_assoc] using b i
  · intro S he
    have := sub S he
    omega
  · rw [sum_bills hn hs]
    have nears : nearSet n ⊆ Ioo (1:ℤ) n := by
      intro a ha
      simp only [nearSet,mem_insert,mem_singleton,reflect] at ha
      rw [mem_Ioo]
      omega
    have u := sub (nearSet n ×ˢ nearSet n) (product_subset_product nears nears)
    apply le_trans (add_le_add le_rfl u)
    omega

end

end LatinPolygon

open LatinPolygon

theorem LatinPolygon.upper : ∀ n : ℕ, 22 < n → ∀ x y, Valid n x y →
    (area2 n x y : ℤ) ≤ 2 * (n : ℤ)^2 - 9 * ((n : ℤ) - 1) := by
  intro n hn x y hv
  let : NeZero n := ⟨by omega⟩
  have bound := area_loss hn hv
  have deficit := corner_loss hn hv
  omega
end

namespace LP
lemma prepend {n : ℕ} (h : Win n) (f : ∀ t, Win ((n+24)+24*t)) :
    ∀ t, Win (n+24*t) := by
  intro t
  cases t with
  | zero => simpa using h
  | succ t =>
    rw [show n+24*(t+1) = (n+24)+24*t by omega]
    exact f t
theorem row23 : ∀ t, Win (23+24*t) :=
  prepend w23.down (prepend w47.down (prepend w71.down (prepend w95.down (prepend w119.down (prepend w143.down (prepend w167.down (prepend w191.down (prepend w215.down (prepend w239.down (prepend w263.down (prepend w287.down (prepend w311.down (prepend w335.down (prepend w359.down (prepend w383.down (prepend w407.down (tail431)))))))))))))))))
theorem row24 : ∀ t, Win (24+24*t) :=
  prepend w24.down (prepend w48.down (prepend w72.down (prepend w96.down (prepend w120.down (prepend w144.down (prepend w168.down (prepend w192.down (prepend w216.down (prepend w240.down (prepend w264.down (prepend w288.down (prepend w312.down (prepend w336.down (prepend w360.down (prepend w384.down (tail408))))))))))))))))
theorem row25 : ∀ t, Win (25+24*t) :=
  prepend w25.down (prepend w49.down (prepend w73.down (prepend w97.down (prepend w121.down (prepend w145.down (prepend w169.down (prepend w193.down (prepend w217.down (prepend w241.down (prepend w265.down (prepend w289.down (prepend w313.down (prepend w337.down (prepend w361.down (prepend w385.down (prepend w409.down (prepend w433.down (prepend w457.down (prepend w481.down (prepend w505.down (prepend w529.down (prepend w553.down (prepend w577.down (tail601))))))))))))))))))))))))
theorem row26 : ∀ t, Win (26+24*t) :=
  prepend w26.down (prepend w50.down (prepend w74.down (prepend w98.down (prepend w122.down (prepend w146.down (prepend w170.down (prepend w194.down (prepend w218.down (prepend w242.down (prepend w266.down (prepend w290.down (tail314))))))))))))
theorem row27 : ∀ t, Win (27+24*t) :=
  prepend w27.down (prepend w51.down (prepend w75.down (prepend w99.down (prepend w123.down (prepend w147.down (prepend w171.down (prepend w195.down (prepend w219.down (prepend w243.down (prepend w267.down (prepend w291.down (prepend w315.down (prepend w339.down (prepend w363.down (tail387)))))))))))))))
theorem row28 : ∀ t, Win (28+24*t) :=
  prepend w28.down (prepend w52.down (prepend w76.down (prepend w100.down (prepend w124.down (prepend w148.down (prepend w172.down (prepend w196.down (prepend w220.down (prepend w244.down (prepend w268.down (prepend w292.down (prepend w316.down (prepend w340.down (prepend w364.down (prepend w388.down (prepend w412.down (prepend w436.down (prepend w460.down (prepend w484.down (prepend w508.down (prepend w532.down (prepend w556.down (prepend w580.down (prepend w604.down (tail628)))))))))))))))))))))))))
theorem row29 : ∀ t, Win (29+24*t) :=
  prepend w29.down (prepend w53.down (prepend w77.down (prepend w101.down (prepend w125.down (prepend w149.down (prepend w173.down (prepend w197.down (prepend w221.down (prepend w245.down (prepend w269.down (prepend w293.down (prepend w317.down (prepend w341.down (prepend w365.down (prepend w389.down (prepend w413.down (prepend w437.down (prepend w461.down (prepend w485.down (prepend w509.down (prepend w533.down (tail557))))))))))))))))))))))
theorem row30 : ∀ t, Win (30+24*t) :=
  prepend w30.down (prepend w54.down (prepend w78.down (prepend w102.down (prepend w126.down (prepend w150.down (prepend w174.down (prepend w198.down (prepend w222.down (prepend w246.down (tail270))))))))))
theorem row31 : ∀ t, Win (31+24*t) :=
  prepend w31.down (prepend w55.down (prepend w79.down (prepend w103.down (prepend w127.down (prepend w151.down (prepend w175.down (prepend w199.down (prepend w223.down (prepend w247.down (prepend w271.down (prepend w295.down (prepend w319.down (tail343)))))))))))))
theorem row32 : ∀ t, Win (32+24*t) :=
  prepend w32.down (prepend w56.down (prepend w80.down (prepend w104.down (prepend w128.down (prepend w152.down (prepend w176.down (prepend w200.down (prepend w224.down (prepend w248.down (prepend w272.down (prepend w296.down (prepend w320.down (prepend w344.down (prepend w368.down (prepend w392.down (prepend w416.down (prepend w440.down (prepend w464.down (prepend w488.down (prepend w512.down (prepend w536.down (prepend w560.down (tail584)))))))))))))))))))))))
theorem row33 : ∀ t, Win (33+24*t) :=
  prepend w33.down (prepend w57.down (prepend w81.down (prepend w105.down (prepend w129.down (prepend w153.down (prepend w177.down (prepend w201.down (prepend w225.down (prepend w249.down (prepend w273.down (prepend w297.down (prepend w321.down (prepend w345.down (prepend w369.down (prepend w393.down (prepend w417.down (prepend w441.down (prepend w465.down (prepend w489.down (tail513))))))))))))))))))))
theorem row34 : ∀ t, Win (34+24*t) :=
  prepend w34.down (prepend w58.down (prepend w82.down (prepend w106.down (prepend w130.down (prepend w154.down (prepend w178.down (prepend w202.down (tail226))))))))
theorem row35 : ∀ t, Win (35+24*t) :=
  prepend w35.down (prepend w59.down (prepend w83.down (prepend w107.down (prepend w131.down (prepend w155.down (prepend w179.down (prepend w203.down (prepend w227.down (prepend w251.down (prepend w275.down (prepend w299.down (prepend w323.down (prepend w347.down (prepend w371.down (prepend w395.down (prepend w419.down (prepend w443.down (prepend w467.down (prepend w491.down (prepend w515.down (prepend w539.down (tail563))))))))))))))))))))))
theorem row36 : ∀ t, Win (36+24*t) :=
  prepend w36.down (prepend w60.down (prepend w84.down (prepend w108.down (prepend w132.down (prepend w156.down (prepend w180.down (prepend w204.down (prepend w228.down (prepend w252.down (prepend w276.down (prepend w300.down (prepend w324.down (prepend w348.down (prepend w372.down (prepend w396.down (prepend w420.down (prepend w444.down (prepend w468.down (prepend w492.down (prepend w516.down (tail540)))))))))))))))))))))
theorem row37 : ∀ t, Win (37+24*t) :=
  prepend w37.down (prepend w61.down (prepend w85.down (prepend w109.down (prepend w133.down (prepend w157.down (prepend w181.down (prepend w205.down (prepend w229.down (prepend w253.down (prepend w277.down (prepend w301.down (prepend w325.down (prepend w349.down (prepend w373.down (prepend w397.down (prepend w421.down (prepend w445.down (tail469))))))))))))))))))
theorem row38 : ∀ t, Win (38+24*t) :=
  prepend w38.down (prepend w62.down (prepend w86.down (prepend w110.down (prepend w134.down (prepend w158.down (prepend w182.down (prepend w206.down (prepend w230.down (prepend w254.down (prepend w278.down (prepend w302.down (prepend w326.down (prepend w350.down (prepend w374.down (prepend w398.down (prepend w422.down (tail446)))))))))))))))))
theorem row39 : ∀ t, Win (39+24*t) :=
  prepend w39.down (prepend w63.down (prepend w87.down (prepend w111.down (prepend w135.down (prepend w159.down (prepend w183.down (prepend w207.down (prepend w231.down (prepend w255.down (prepend w279.down (prepend w303.down (prepend w327.down (prepend w351.down (prepend w375.down (prepend w399.down (prepend w423.down (prepend w447.down (prepend w471.down (prepend w495.down (tail519))))))))))))))))))))
theorem row40 : ∀ t, Win (40+24*t) :=
  prepend w40.down (prepend w64.down (prepend w88.down (prepend w112.down (prepend w136.down (prepend w160.down (prepend w184.down (prepend w208.down (prepend w232.down (prepend w256.down (prepend w280.down (prepend w304.down (prepend w328.down (prepend w352.down (prepend w376.down (prepend w400.down (prepend w424.down (prepend w448.down (prepend w472.down (tail496)))))))))))))))))))
theorem row41 : ∀ t, Win (41+24*t) :=
  prepend w41.down (prepend w65.down (prepend w89.down (prepend w113.down (prepend w137.down (prepend w161.down (prepend w185.down (prepend w209.down (prepend w233.down (prepend w257.down (prepend w281.down (prepend w305.down (prepend w329.down (prepend w353.down (prepend w377.down (prepend w401.down (tail425))))))))))))))))
theorem row42 : ∀ t, Win (42+24*t) :=
  prepend w42.down (prepend w66.down (prepend w90.down (prepend w114.down (prepend w138.down (prepend w162.down (prepend w186.down (prepend w210.down (prepend w234.down (prepend w258.down (prepend w282.down (prepend w306.down (prepend w330.down (prepend w354.down (prepend w378.down (tail402)))))))))))))))
theorem row43 : ∀ t, Win (43+24*t) :=
  prepend w43.down (prepend w67.down (prepend w91.down (prepend w115.down (prepend w139.down (prepend w163.down (prepend w187.down (prepend w211.down (prepend w235.down (prepend w259.down (prepend w283.down (prepend w307.down (prepend w331.down (prepend w355.down (prepend w379.down (prepend w403.down (prepend w427.down (prepend w451.down (tail475))))))))))))))))))
theorem row44 : ∀ t, Win (44+24*t) :=
  prepend w44.down (prepend w68.down (prepend w92.down (prepend w116.down (prepend w140.down (prepend w164.down (prepend w188.down (prepend w212.down (prepend w236.down (prepend w260.down (prepend w284.down (prepend w308.down (prepend w332.down (prepend w356.down (prepend w380.down (prepend w404.down (prepend w428.down (tail452)))))))))))))))))
theorem row45 : ∀ t, Win (45+24*t) :=
  prepend w45.down (prepend w69.down (prepend w93.down (prepend w117.down (prepend w141.down (prepend w165.down (prepend w189.down (prepend w213.down (prepend w237.down (prepend w261.down (prepend w285.down (prepend w309.down (prepend w333.down (prepend w357.down (prepend w381.down (prepend w405.down (prepend w429.down (prepend w453.down (prepend w477.down (prepend w501.down (prepend w525.down (prepend w549.down (prepend w573.down (prepend w597.down (prepend w621.down (tail645)))))))))))))))))))))))))
theorem row46 : ∀ t, Win (46+24*t) :=
  prepend w46.down (prepend w70.down (prepend w94.down (prepend w118.down (prepend w142.down (prepend w166.down (prepend w190.down (prepend w214.down (prepend w238.down (prepend w262.down (prepend w286.down (prepend w310.down (prepend w334.down (tail358)))))))))))))
theorem complete (n : ℕ) (hn : 22 < n) : Win n := by
  have q := Nat.mod_lt (n-23) (by decide : 0 < 24)
  interval_cases h : (n-23) % 24
  · convert row23 ((n-23)/24) using 1; omega
  · convert row24 ((n-23)/24) using 1; omega
  · convert row25 ((n-23)/24) using 1; omega
  · convert row26 ((n-23)/24) using 1; omega
  · convert row27 ((n-23)/24) using 1; omega
  · convert row28 ((n-23)/24) using 1; omega
  · convert row29 ((n-23)/24) using 1; omega
  · convert row30 ((n-23)/24) using 1; omega
  · convert row31 ((n-23)/24) using 1; omega
  · convert row32 ((n-23)/24) using 1; omega
  · convert row33 ((n-23)/24) using 1; omega
  · convert row34 ((n-23)/24) using 1; omega
  · convert row35 ((n-23)/24) using 1; omega
  · convert row36 ((n-23)/24) using 1; omega
  · convert row37 ((n-23)/24) using 1; omega
  · convert row38 ((n-23)/24) using 1; omega
  · convert row39 ((n-23)/24) using 1; omega
  · convert row40 ((n-23)/24) using 1; omega
  · convert row41 ((n-23)/24) using 1; omega
  · convert row42 ((n-23)/24) using 1; omega
  · convert row43 ((n-23)/24) using 1; omega
  · convert row44 ((n-23)/24) using 1; omega
  · convert row45 ((n-23)/24) using 1; omega
  · convert row46 ((n-23)/24) using 1; omega
end LP
open OMA.S_oeis_a288249
theorem OMA.solution : type_of% @OMA.S_oeis_a288249.main := by
  intro n hn
  obtain ⟨x,y,v,c⟩ := LP.complete n hn
  have best : IsGreatest {w : ℕ | ∃ u z : ℕ → ℕ, Valid n u z ∧ w = area2 n u z} (area2 n x y) := by
    refine ⟨⟨x,y,v,rfl⟩,?_⟩
    rintro w ⟨u,z,d,rfl⟩
    have b := LatinPolygon.upper n hn u z d
    unfold LP.goal at c
    omega
  unfold a
  rw [best.csSup_eq]
  exact c
