import FormalConjectures.GreensOpenProblems.«75»
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0927eadee18245a971a14cd75e56391d770b1744/proofs/Green75.green_75.variants.exists_constant.lean

/-!
# Green 75 的常数版本所需的反例

任给自然数 C，取 k = C + 3。先在对偶平面构造有理直线族，使得每个交点上下两侧的
直线数之差的绝对值至少为 k。平行直线族按斜率分组，保证原平面中的竖直线也满足下界。
由 GoodSweep.to_lattice 清去分母，再把格点嵌入实平面，两个开半平面中的点数保持不变。

The counterexample construction is adapted from Jeck Lim's Lean formalization
of Everywhere unbalanced point sets in the plane, Apache-2.0.
https://github.com/limjeck/unbalanced-lean/tree/449999bd7b6ab6fc441d7f7df8f8296c4f86dd12
Palomar PALOMAR-2026-12-18-000187 v1, Hexagon 2612.02568v1.

Changes for Green 75: combine the construction into one file, omit the
prescribed-cardinality and asymptotic arguments, replace the extensionality
attributes with proofs, adapt names for the target Mathlib, and directly transfer the resulting lattice example
to the real plane. The original license follows at the end.
-/

-- Unbalanced.Basic
namespace Unbalanced

def orient (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

noncomputable def imbalance (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : ℝ :=
  |((S.filter fun r => 0 < orient p q r).card : ℝ) -
    ((S.filter fun r => orient p q r < 0).card : ℝ)|
end Unbalanced

-- Unbalanced.Reduction
namespace Unbalanced
open Finset Real

def IsUnbalanced (S : Finset (ℤ × ℤ)) (k : ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → k ≤ imbalance S p q

def sizeBound (A k : ℕ) : ℕ := 2 ^ (A * k ^ 2 * 2 ^ k)
end Unbalanced

-- Unbalanced.Duality
namespace Unbalanced
open Finset

structure Wire where
  slope : ℚ
  intercept : ℚ
  deriving DecidableEq

theorem Wire.ext {p q : Wire} (h : p.slope = q.slope) (h' : p.intercept = q.intercept) : p = q := by
  cases p
  cases q
  simp_all

def height (x : ℚ) (w : Wire) : ℚ := w.slope * x + w.intercept

def below (S : Finset Wire) (f : Wire → ℚ) (z : ℚ) : ℕ :=
  (S.filter fun w => f w < z).card

def above (S : Finset Wire) (f : Wire → ℚ) (z : ℚ) : ℕ :=
  (S.filter fun w => z < f w).card

def incident (S : Finset Wire) (f : Wire → ℚ) (z : ℚ) : ℕ :=
  (S.filter fun w => f w = z).card

def Gap (k a b : ℕ) : Prop := a + k ≤ b ∨ b + k ≤ a

structure GoodSweep (S : Finset Wire) (k : ℕ) : Prop where
  finite : ∀ x z, 2 ≤ incident S (height x) z →
    Gap k (below S (height x) z) (above S (height x) z)
  parallel : ∀ s, 2 ≤ incident S Wire.slope s →
    Gap k (below S Wire.slope s) (above S Wire.slope s)

theorem incident_ge_two {S : Finset Wire} {f : Wire → ℚ} {z : ℚ} :
    2 ≤ incident S f z ↔ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ f p = z ∧ f q = z := by
  change 1 < (S.filter fun w => f w = z).card ↔ _
  rw [one_lt_card]
  simp only [mem_filter]
  grind

theorem counts_sum (S : Finset Wire) (f : Wire → ℚ) (z : ℚ) :
    below S f z + above S f z + incident S f z = S.card := by
  unfold below above incident
  simp only [card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _w ∈ S, 1 := by
      refine sum_congr rfl fun w _ => ?_
      rcases lt_trichotomy (f w) z with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]
    _ = _ := by simp

private lemma integral_scale (a : ℚ) {d : ℕ} (h : a.den ∣ d) :
    ∃ b : ℤ, (b : ℚ) = d * a := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e * a.num, ?_⟩
  push_cast
  rw [mul_comm (a.den : ℚ), mul_assoc, Rat.den_mul_eq_num]

theorem exists_lattice_map (S : Finset Wire) :
    ∃ (d : ℚ) (F : Wire → ℤ × ℤ), 0 < d ∧ Set.InjOn F S ∧
      ∀ p ∈ S, ((F p).1 : ℚ) = -(d * p.slope) ∧ ((F p).2 : ℚ) = d * p.intercept := by
  let D (p : Wire) := p.slope.den * p.intercept.den
  let d := ∏ p ∈ S, D p
  have hd : 0 < d := prod_pos fun p _ => Nat.mul_pos p.slope.den_pos p.intercept.den_pos
  have H (p : Wire) (hp : p ∈ S) :
      ∃ v : ℤ × ℤ, (v.1 : ℚ) = -((d : ℚ) * p.slope) ∧ (v.2 : ℚ) = d * p.intercept := by
    have hpd : D p ∣ d := dvd_prod_of_mem D hp
    obtain ⟨a, ha⟩ := integral_scale p.slope ((dvd_mul_right _ _).trans hpd)
    obtain ⟨b, hb⟩ := integral_scale p.intercept ((dvd_mul_left _ _).trans hpd)
    exact ⟨(-a, b), by simp [ha], hb⟩
  choose! F hF using H
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  refine ⟨d, F, hd', ?_, hF⟩
  intro p hp q hq he
  have h := hF p hp
  rw [he, (hF q hq).1, (hF q hq).2] at h
  exact Wire.ext (mul_left_cancel₀ hd'.ne' (neg_injective h.1.symm))
    (mul_left_cancel₀ hd'.ne' h.2.symm)

private theorem orient_factor {S : Finset Wire} {k : ℕ} (h : GoodSweep S k)
    {d : ℚ} (hd : 0 < d) {F : Wire → ℤ × ℤ}
    (hF : ∀ p ∈ S, ((F p).1 : ℚ) = -(d * p.slope) ∧ ((F p).2 : ℚ) = d * p.intercept)
    {p q : Wire} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    ∃ (f : Wire → ℚ) (z a : ℚ), a ≠ 0 ∧ Gap k (below S f z) (above S f z) ∧
      ∀ r ∈ S, (orient (F p) (F q) (F r) : ℚ) = a * (f r - z) := by
  have hor (r : Wire) (hr : r ∈ S) :
      (orient (F p) (F q) (F r) : ℚ) = d ^ 2 *
        ((p.slope - q.slope) * (r.intercept - p.intercept) +
          (q.intercept - p.intercept) * (r.slope - p.slope)) := by
    unfold orient
    push_cast
    rw [(hF p hp).1, (hF p hp).2, (hF q hq).1, (hF q hq).2, (hF r hr).1, (hF r hr).2]
    ring
  by_cases hs : p.slope = q.slope
  · have hc : q.intercept ≠ p.intercept := fun he => hne (Wire.ext hs he.symm)
    refine ⟨Wire.slope, p.slope, d ^ 2 * (q.intercept - p.intercept),
      mul_ne_zero (pow_ne_zero _ hd.ne') (sub_ne_zero.mpr hc),
      h.parallel _ (incident_ge_two.mpr ⟨p, hp, q, hq, hne, rfl, hs.symm⟩), ?_⟩
    intro r hr
    rw [hor r hr, hs]
    ring
  · let x := (q.intercept - p.intercept) / (p.slope - q.slope)
    have hmul : (p.slope - q.slope) * x = q.intercept - p.intercept :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr hs)
    have heq : height x q = height x p := by unfold height; linarith
    refine ⟨height x, height x p, d ^ 2 * (p.slope - q.slope),
      mul_ne_zero (pow_ne_zero _ hd.ne') (sub_ne_zero.mpr hs),
      h.finite _ _ (incident_ge_two.mpr ⟨p, hp, q, hq, hne, rfl, heq⟩), ?_⟩
    intro r hr
    rw [hor r hr, ← hmul]
    unfold height
    ring

private lemma Gap.abs_sub {a b k : ℕ} (h : Gap k a b) :
    (k : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rw [le_abs]
  rcases h with h | h
  · right
    have : (a : ℝ) + k ≤ b := by exact_mod_cast h
    linarith
  · left
    have : (b : ℝ) + k ≤ a := by exact_mod_cast h
    linarith

theorem GoodSweep.to_lattice {S : Finset Wire} {k : ℕ} (h : GoodSweep S k) :
    ∃ T : Finset (ℤ × ℤ), T.card = S.card ∧ IsUnbalanced T k := by
  obtain ⟨d, F, hd, hinj, hF⟩ := exists_lattice_map S
  refine ⟨S.image F, card_image_of_injOn hinj, ?_⟩
  intro u hu v hv huv
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
  obtain ⟨f, z, a, ha, hgap, hdet⟩ :=
    orient_factor h hd hF hp hq (fun he => huv (congrArg F he))
  unfold imbalance
  rw [filter_image, filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _)),
    card_image_of_injOn (hinj.mono (filter_subset _ _))]
  have pos (r) (hr : r ∈ S) : 0 < orient (F p) (F q) (F r) ↔ 0 < a * (f r - z) := by
    rw [← hdet r hr, Int.cast_pos]
  have neg (r) (hr : r ∈ S) : orient (F p) (F q) (F r) < 0 ↔ a * (f r - z) < 0 := by
    rw [← hdet r hr, Int.cast_lt_zero]
  rw [filter_congr pos, filter_congr neg]
  rcases ha.lt_or_gt with ha | ha
  · simp only [mul_pos_iff, mul_neg_iff, ha, ha.not_gt, false_and, true_and, false_or,
      sub_neg, sub_pos]
    exact hgap.abs_sub
  · simp only [mul_pos_iff, mul_neg_iff, ha, ha.not_gt, false_and, true_and, or_false,
      sub_neg, sub_pos]
    rw [abs_sub_comm]
    exact hgap.abs_sub
end Unbalanced

-- Unbalanced.Padding
namespace Unbalanced
open Finset Filter

structure Central (S : Finset Wire) (k : ℕ) (s : ℚ) : Prop where
  left : 2 * below S Wire.slope s + k ≤ S.card
  right : 2 * above S Wire.slope s + k ≤ S.card
  gap : Gap k (below S Wire.slope s) (above S Wire.slope s)
variable {S T : Finset Wire} {s : ℚ} {k : ℕ}

theorem exterior_gap {f : Wire → ℚ} {z : ℚ} (hi : 2 ≤ incident S f z)
    (h : S.card + k ≤ 2 * below S f z + 2 ∨ S.card + k ≤ 2 * above S f z + 2) :
    Gap k (below S f z) (above S f z) := by
  have := counts_sum S f z
  unfold Gap
  omega

private lemma card_side {P Q : Wire → Prop} [DecidablePred P] [DecidablePred Q]
    (hst : S ⊆ T) (h : ∀ p ∈ S, ¬ P p → Q p) :
    S.card ≤ (S.filter P).card + (T.filter Q).card := by
  calc
    _ = (S.filter P).card + (S.filter fun p => ¬ P p).card :=
      (card_filter_add_card_filter_not P).symm
    _ ≤ _ := Nat.add_le_add_left (card_le_card fun p hp => by
      obtain ⟨hp, hn⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hst hp, h p hp hn⟩) _

theorem Central.parallel (h : Central S k s) (z : ℚ) (hi : 2 ≤ incident S Wire.slope z) :
    Gap k (below S Wire.slope z) (above S Wire.slope z) := by
  rcases lt_trichotomy z s with hz | rfl | hz
  · have hb : S.card ≤ below S Wire.slope s + above S Wire.slope z :=
      card_side (Subset.refl _) fun _ _ ht => hz.trans_le (le_of_not_gt ht)
    exact exterior_gap hi (.inr (by have := h.left; omega))
  · exact h.gap
  · have ha : S.card ≤ above S Wire.slope s + below S Wire.slope z :=
      card_side (Subset.refl _) fun _ _ ht => lt_of_le_of_lt (le_of_not_gt ht) hz
    exact exterior_gap hi (.inl (by have := h.right; omega))

theorem slope_ne_of_meet {p q : Wire} {x : ℚ} (hne : p ≠ q)
    (he : height x p = height x q) : p.slope ≠ q.slope := by
  intro hs
  unfold height at he
  rw [hs] at he
  exact hne (Wire.ext hs (add_left_cancel he))
end Unbalanced

-- Unbalanced.Rank
namespace Unbalanced
open Finset

def centre (S : Finset Wire) (x z : ℚ) : ℕ :=
  2 * below S (height x) z + incident S (height x) z

structure Band where
  lo : ℚ → ℚ
  hi : ℚ → ℚ

structure Slice (S : Finset Wire) (k b : ℕ) (x l h : ℚ) : Prop where
  ordered : l ≤ h
  low : below S (height x) l ≤ b
  high : b + k ≤ below S (height x) h + incident S (height x) h + 1
  ties : ∀ z, l ≤ z → z ≤ h → 2 ≤ incident S (height x) z →
    centre S x z = 2 * b ∨ centre S x z = 2 * b + 2 * k

structure Junction (S : Finset Wire) (k b c : ℕ) (x z : ℚ) : Prop where
  low : below S (height x) z ≤ b
  high : b + k ≤ below S (height x) z + incident S (height x) z + 1
  tie : centre S x z = b + c ∨ centre S x z = b + c + 2 * k
variable {S : Finset Wire} {k b c d : ℕ} {x l h z : ℚ} {w : Wire}

theorem Junction.slice (j : Junction S k b b x z) : Slice S k b x z z := by
  refine ⟨le_rfl, j.low, j.high, ?_⟩
  intro y h₁ h₂ _
  rw [le_antisymm h₂ h₁, two_mul]
  exact j.tie

theorem Junction.upper {u d : ℕ}
    (hleft : b = below S (height x) z + u)
    (hright : c = below S (height x) z + d)
    (hi : incident S (height x) z = k + k + u + d) : Junction S k b c x z := by
  constructor
  · omega
  · omega
  · unfold centre
    omega

theorem Junction.lower {u d v w : ℕ} (hw : k ≤ w + 1)
    (hleft : b = below S (height x) z + v + u)
    (hright : c = below S (height x) z + w + d)
    (hi : incident S (height x) z = w + v + u + d) : Junction S k b c x z := by
  constructor
  · omega
  · omega
  · unfold centre
    omega

theorem below_add_incident_le {f : Wire → ℚ} {a b : ℚ} (hab : a < b) :
    below S f a + incident S f a ≤ below S f b := by
  have hd : Disjoint (S.filter fun w => f w < a) (S.filter fun w => f w = a) := by
    rw [disjoint_left]
    exact fun _ hp hq => (mem_filter.mp hp).2.ne (mem_filter.mp hq).2
  unfold below incident
  rw [← card_union_of_disjoint hd]
  refine card_le_card fun p hp => ?_
  rcases mem_union.mp hp with hp | hp
  · exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans hab⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans_lt hab⟩

theorem Slice.gap (sl : Slice S k b x l h) (hn : S.card = 2 * b + k)
    (hi : 2 ≤ incident S (height x) z) :
    Gap k (below S (height x) z) (above S (height x) z) := by
  have hs := counts_sum S (height x) z
  by_cases hz : z < l
  · have hl := (below_add_incident_le hz).trans sl.low
    exact exterior_gap hi (.inr (by omega))
  by_cases zh : h < z
  · have hh := sl.high
    have := below_add_incident_le (S := S) (f := height x) zh
    exact exterior_gap hi (.inl (by omega))
  have tie := sl.ties z (le_of_not_gt hz) (le_of_not_gt zh) hi
  unfold centre at tie
  unfold Gap
  omega

def Outside (d : ℕ) (w : Wire) (x l h : ℚ) : Prop :=
  (d = 1 ∧ height x w < l) ∨ (d = 0 ∧ h < height x w)

theorem count_insert {P : Wire → Prop} [DecidablePred P] (hw : w ∉ S) :
    ((insert w S).filter P).card = (S.filter P).card + if P w then 1 else 0 := by
  have hn : w ∉ S.filter P := fun h => hw (mem_filter.mp h).1
  rw [filter_insert]
  split <;> simp [card_insert_of_notMem hn]

theorem Outside.counts (ho : Outside d w x l h) (hw : w ∉ S) (hl : l ≤ z) (hh : z ≤ h) :
    below (insert w S) (height x) z = below S (height x) z + d ∧
    incident (insert w S) (height x) z = incident S (height x) z := by
  unfold below incident
  rw [count_insert hw, count_insert hw]
  rcases ho with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · have ht := ho.trans_le hl
    simp [ht, ht.ne]
  · have ht := hh.trans_lt ho
    simp [ht.not_gt, ht.ne']

theorem Slice.insert_outside (sl : Slice S k b x l h) (hw : w ∉ S) (ho : Outside d w x l h) :
    Slice (insert w S) k (b + d) x l h := by
  refine ⟨sl.ordered, ?_, ?_, ?_⟩
  · rw [(ho.counts hw le_rfl sl.ordered).1]
    exact Nat.add_le_add_right sl.low _
  · obtain ⟨hb, hi⟩ := ho.counts hw sl.ordered le_rfl
    rw [hb, hi]
    have := sl.high
    omega
  · intro y hl hh hi
    obtain ⟨hb, he⟩ := ho.counts hw hl hh
    rw [he] at hi
    have := sl.ties y hl hh hi
    unfold centre at *
    rw [hb, he]
    omega

theorem Junction.insert_outside (j : Junction S k b c x z) (hw : w ∉ S)
    (ho : Outside d w x z z) : Junction (insert w S) k (b + d) (c + d) x z := by
  obtain ⟨hb, hi⟩ := ho.counts hw le_rfl le_rfl
  rcases j with ⟨hl, hh, ht⟩
  unfold centre at ht
  constructor
  · omega
  · omega
  · unfold centre
    omega

theorem Junction.insert_transit {a : ℕ} (j : Junction S k b c x z) (hw : w ∉ S)
    (he : height x w = z) (had : a + d = 1) :
    Junction (insert w S) k (b + a) (c + d) x z := by
  have hb : below (insert w S) (height x) z = below S (height x) z := by
    unfold below
    rw [count_insert hw]
    simp [he]
  have hi : incident (insert w S) (height x) z = incident S (height x) z + 1 := by
    unfold incident
    rw [count_insert hw]
    simp [he]
  rcases j with ⟨hl, hh, ht⟩
  unfold centre at ht
  constructor
  · omega
  · omega
  · unfold centre
    omega
end Unbalanced

-- Unbalanced.Trace
namespace Unbalanced
open Finset Filter

def Band.Pinned (E : Band) (x z : ℚ) : Prop :=
  ∃ M : ℚ, ∀ y, |E.lo y - z| ≤ M * |y - x| ∧ |E.hi y - z| ≤ M * |y - x|

def jump (c d : ℕ) := (c - d) + (d - c)

inductive Trace (S : Finset Wire) (k : ℕ) (E : Band) : Set ℚ → ℕ → ℕ → ℕ → Prop
  | block {D : Set ℚ} {b : ℕ}
      (inside : ∀ x ∈ D, Slice S k b x (E.lo x) (E.hi x)) :
      Trace S k E D b b 0
  | join {D : Set ℚ} {x z : ℚ} {a b c d i j : ℕ}
      (hx : x ∈ D) (pin : E.Pinned x z) (meet : Junction S k b c x z)
      (left : Trace S k E {y ∈ D | y < x} a b i)
      (right : Trace S k E {y ∈ D | x < y} c d j) :
      Trace S k E D a d (i + j + jump b c)
variable {S : Finset Wire} {E : Band} {D : Set ℚ} {x z s : ℚ}
  {a b c d i j k n : ℕ} {w : Wire}

theorem Band.Pinned.eq (pin : E.Pinned x z) : E.lo x = z ∧ E.hi x = z := by
  obtain ⟨M, h⟩ := pin
  simpa [sub_eq_zero] using h x

theorem Trace.constant (tr : Trace S k E D a b n) (hn : n = 0) :
    a = b ∧ ∀ x ∈ D, Slice S k a x (E.lo x) (E.hi x) := by
  induction tr with
  | block inside => exact ⟨rfl, inside⟩
  | @join D x z a b c d i j hx pin meet left right ihl ihr =>
    unfold jump at hn
    obtain ⟨rfl, hl⟩ := ihl (by omega)
    obtain ⟨rfl, hr⟩ := ihr (by omega)
    have he : a = c := by omega
    subst c
    refine ⟨rfl, fun y hy => ?_⟩
    rcases lt_trichotomy y x with h | rfl | h
    · exact hl y ⟨hy, h⟩
    · rw [pin.eq.1, pin.eq.2]
      exact meet.slice
    · exact hr y ⟨hy, h⟩

theorem Trace.insert_outside (tr : Trace S k E D a b n) (hw : w ∉ S)
    (ho : ∀ x ∈ D, Outside d w x (E.lo x) (E.hi x)) :
    Trace (insert w S) k E D (a + d) (b + d) n := by
  induction tr with
  | block inside =>
    exact .block fun x hx => (inside x hx).insert_outside hw (ho x hx)
  | @join D x z a b c e i j hx pin meet left right ihl ihr =>
    have hout := ho x hx
    rw [pin.eq.1, pin.eq.2] at hout
    have hh := Trace.join hx pin (meet.insert_outside hw hout)
      (ihl fun y hy => ho y hy.1) (ihr fun y hy => ho y hy.1)
    rw [show jump (b + d) (c + d) = jump b c by unfold jump; omega] at hh
    exact hh

structure Transit (S : Finset Wire) (E : Band) (s x : ℚ) (w : Wire) (a b : ℕ) : Prop where
  fresh : w ∉ S
  direction : (s < w.slope ∧ a = 1 ∧ b = 0) ∨ (w.slope < s ∧ a = 0 ∧ b = 1)
  left : ∀ y < x, Outside a w y (E.lo y) (E.hi y)
  right : ∀ y > x, Outside b w y (E.lo y) (E.hi y)

theorem Band.Pinned.transit (pin : E.Pinned x z) (S : Finset Wire) (s : ℚ) :
    (∃ w, Transit S E s x w 1 0 ∧ height x w = z) ∧
    (∃ w, Transit S E s x w 0 1 ∧ height x w = z) := by
  obtain ⟨M, hM⟩ := pin
  have ev : ∀ᶠ m : ℚ in atTop, ∀ w ∈ S, |w.slope| < m :=
    (eventually_all_finset S).mpr fun _ _ => eventually_gt_atTop _
  obtain ⟨m, hm, hs, hbig⟩ :=
    (ev.and ((eventually_gt_atTop |s|).and (eventually_gt_atTop M))).exists
  rw [abs_lt] at hs
  let up : Wire := ⟨m, z - m * x⟩
  let down : Wire := ⟨-m, z - -m * x⟩
  have lower (y : ℚ) (hy : y < x) : height y up < E.lo y ∧ E.hi y < height y down := by
    obtain ⟨hl, hh⟩ := hM y
    rw [abs_of_neg (sub_neg.mpr hy), abs_le] at hl hh
    have h := mul_lt_mul_of_pos_right hbig (sub_pos.mpr hy)
    dsimp [up, down, height]
    constructor <;> linarith
  have higher (y : ℚ) (hy : x < y) : E.hi y < height y up ∧ height y down < E.lo y := by
    obtain ⟨hl, hh⟩ := hM y
    rw [abs_of_pos (sub_pos.mpr hy), abs_le] at hl hh
    have h := mul_lt_mul_of_pos_right hbig (sub_pos.mpr hy)
    dsimp [up, down, height]
    constructor <;> linarith
  constructor
  · refine ⟨up, ⟨?_, .inl ⟨hs.2, rfl, rfl⟩,
      fun y hy => .inl ⟨rfl, (lower y hy).1⟩, fun y hy => .inr ⟨rfl, (higher y hy).1⟩⟩,
      by simp [height, up]⟩
    intro hu
    exact (lt_irrefl m) (abs_lt.mp (hm up hu)).2
  · refine ⟨down, ⟨?_, .inr ⟨hs.1, rfl, rfl⟩,
      fun y hy => .inr ⟨rfl, (lower y hy).2⟩, fun y hy => .inl ⟨rfl, (higher y hy).2⟩⟩,
      by simp [height, down]⟩
    intro hd
    exact (lt_irrefl (-m)) (abs_lt.mp (hm down hd)).1

theorem Trace.compensate_one (tr : Trace S k E D a b n) (hn : 0 < n) (s : ℚ) :
    ∃ (x : ℚ) (w : Wire) (r t : ℕ), x ∈ D ∧ Transit S E s x w r t ∧
      Trace (insert w S) k E D (a + r) (b + t) (n - 1) := by
  induction tr with
  | block => omega
  | @join D x z a b c d i j hx pin meet left right ihl ihr =>
    by_cases hi : 0 < i
    · obtain ⟨y, v, r, t, hy, hv, hl⟩ := ihl hi
      have hout := hv.right x hy.2
      rw [pin.eq.1, pin.eq.2] at hout
      have hr := right.insert_outside hv.fresh fun u hu => hv.right u (hy.2.trans hu.2)
      refine ⟨y, v, r, t, hy.1, hv, ?_⟩
      rw [show i + j + jump b c - 1 = i - 1 + j + jump (b + t) (c + t) by unfold jump; omega]
      exact .join hx pin (meet.insert_outside hv.fresh hout) hl hr
    by_cases hj : 0 < j
    · obtain ⟨y, v, r, t, hy, hv, hr⟩ := ihr hj
      have hout := hv.left x hy.2
      rw [pin.eq.1, pin.eq.2] at hout
      have hl := left.insert_outside hv.fresh fun u hu => hv.left u (hu.2.trans hy.2)
      refine ⟨y, v, r, t, hy.1, hv, ?_⟩
      rw [show i + j + jump b c - 1 = i + (j - 1) + jump (b + r) (c + r) by unfold jump; omega]
      exact .join hx pin (meet.insert_outside hv.fresh hout) hl hr
    unfold jump at hn
    by_cases hbc : b < c
    · obtain ⟨v, hv, he⟩ := (pin.transit S s).1
      refine ⟨x, v, 1, 0, hx, hv, ?_⟩
      rw [show i + j + jump b c - 1 = i + j + jump (b + 1) (c + 0) by unfold jump; omega]
      exact .join hx pin (meet.insert_transit hv.fresh he (by decide : 1 + 0 = 1))
        (left.insert_outside hv.fresh fun u hu => hv.left u hu.2)
        (right.insert_outside hv.fresh fun u hu => hv.right u hu.2)
    · obtain ⟨v, hv, he⟩ := (pin.transit S s).2
      refine ⟨x, v, 0, 1, hx, hv, ?_⟩
      rw [show i + j + jump b c - 1 = i + j + jump (b + 0) (c + 1) by unfold jump; omega]
      exact .join hx pin (meet.insert_transit hv.fresh he (by decide : 0 + 1 = 1))
        (left.insert_outside hv.fresh fun u hu => hv.left u hu.2)
        (right.insert_outside hv.fresh fun u hu => hv.right u hu.2)

structure Ends (S : Finset Wire) (k : ℕ) (s : ℚ) (a b : ℕ) : Prop where
  start : a = above S Wire.slope s
  finish : b = below S Wire.slope s + k
  parallel : incident S Wire.slope s = 2 * k

theorem Ends.insert_transit (h : Ends S k s a b) (t : Transit S E s x w c d) :
    Ends (insert w S) k s (a + c) (b + d) := by
  rcases h with ⟨rfl, rfl, hcount⟩
  unfold incident at hcount
  constructor <;> simp only [above, below, incident] <;> rw [count_insert t.fresh] <;>
    rcases t.direction with ⟨hh, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩ <;>
    simp [hh, hh.not_gt, hh.ne, hh.ne', hcount]
  omega

theorem Ends.size_and_central (h : Ends S k s b b) :
    S.card = 2 * b + k ∧ Central S k s := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have := counts_sum S Wire.slope s
  refine ⟨by omega, ⟨by omega, by omega, ?_⟩⟩
  unfold Gap
  omega

theorem Trace.complete (tr : Trace S k E Set.univ a b n) (ends : Ends S k s a b) :
    ∃ T : Finset Wire, T.card = S.card + n ∧ GoodSweep T k ∧ Central T k s := by
  induction n generalizing S a b with
  | zero =>
    obtain ⟨rfl, hall⟩ := tr.constant rfl
    obtain ⟨hcard, hc⟩ := ends.size_and_central
    exact ⟨S, rfl, ⟨fun x _ => (hall x (Set.mem_univ _)).gap hcard, hc.parallel⟩, hc⟩
  | succ n ih =>
    obtain ⟨x, v, r, t, _, hv, tr'⟩ := tr.compensate_one (Nat.succ_pos n) s
    obtain ⟨T, hT, hg, hc⟩ := ih tr' (ends.insert_transit hv)
    rw [card_insert_of_notMem hv.fresh] at hT
    exact ⟨T, by omega, hg, hc⟩
end Unbalanced

-- Unbalanced.Compensation
namespace Unbalanced
open Finset

def meetTime (p q : Wire) : ℚ := (q.intercept - p.intercept) / (p.slope - q.slope)

def HasDrawing (k p : ℕ) : Prop :=
  ∃ (S : Finset Wire) (E : Band) (s : ℚ) (a b n : ℕ), S.card ≤ p ∧
    Trace S k E Set.univ a b n ∧ Ends S k s a b

theorem HasDrawing.mono {k p q : ℕ} (h : HasDrawing k p) (hp : p ≤ q) : HasDrawing k q := by
  obtain ⟨S, E, s, a, b, n, hS, tr, ends⟩ := h
  exact ⟨S, E, s, a, b, n, hS.trans hp, tr, ends⟩
end Unbalanced

-- Unbalanced.Geometry
namespace Unbalanced

structure Point where
  x : ℚ
  z : ℚ
  deriving DecidableEq

theorem Point.ext {p q : Point} (h : p.x = q.x) (h' : p.z = q.z) : p = q := by
  cases p
  cases q
  simp_all

def through (P : Point) (m : ℚ) : Wire := ⟨m, P.z - m * P.x⟩

@[simp] theorem slope_through (P : Point) (m : ℚ) : (through P m).slope = m := rfl

theorem height_through (P : Point) (m t : ℚ) :
    height t (through P m) = P.z + m * (t - P.x) := by
  dsimp [height, through]
  ring

@[simp] theorem height_through_self (P : Point) (m : ℚ) : height P.x (through P m) = P.z := by
  simp [height_through]

theorem through_eq {P : Point} {w : Wire} (h : height P.x w = P.z) :
    through P w.slope = w := by
  refine Wire.ext rfl ?_
  dsimp [through]
  unfold height at h
  linarith

def secant (P Q : Point) := (Q.z - P.z) / (Q.x - P.x)

def chord (P Q : Point) := through P (secant P Q)

@[simp] theorem chord_left (P Q : Point) : height P.x (chord P Q) = P.z :=
  height_through_self _ _

theorem chord_right {P Q : Point} (h : P.x ≠ Q.x) :
    height Q.x (chord P Q) = Q.z := by
  rw [chord, height_through, secant, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]
  ring

theorem secant_eq {P Q : Point} {w : Wire} (h : P.x ≠ Q.x)
    (hp : height P.x w = P.z) (hq : height Q.x w = Q.z) : secant P Q = w.slope := by
  apply (div_eq_iff (sub_ne_zero.mpr h.symm)).mpr
  unfold height at hp hq
  linarith

theorem secant_comm (P Q : Point) : secant P Q = secant Q P := by
  unfold secant
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

inductive Bend where
  | upper
  | lower
  deriving DecidableEq
namespace Bend

def sign : Bend → ℚ → ℚ
  | upper, z => z
  | lower, z => -z

@[simp] theorem sign_upper (z : ℚ) : upper.sign z = z := rfl

@[simp] theorem sign_lower (z : ℚ) : lower.sign z = -z := rfl

@[simp] theorem sign_sign (d : Bend) (z : ℚ) : d.sign (d.sign z) = z := by cases d <;> simp

@[simp] theorem sign_eq_sign {d : Bend} {a b : ℚ} : d.sign a = d.sign b ↔ a = b := by
  cases d <;> simp

theorem sign_neg (d : Bend) (z : ℚ) : d.sign (-z) = -d.sign z := by cases d <;> rfl

theorem sign_height (d : Bend) (x : ℚ) (w : Wire) :
    d.sign (height x w) = d.sign w.slope * x + d.sign w.intercept := by
  cases d <;> simp [height]
  ring
end Bend

inductive Tip where
  | left (s : ℚ)
  | pt (P : Point)
  | right (s : ℚ)
  deriving DecidableEq
namespace Tip

def Before : Tip → ℚ → Prop
  | left _, _ => True
  | pt P, x => P.x < x
  | right _, _ => False

def After : Tip → ℚ → Prop
  | left _, _ => False
  | pt P, x => x < P.x
  | right _, _ => True

def eval : Tip → Wire → ℚ
  | left _, w => -w.slope
  | pt P, w => height P.x w
  | right _, w => w.slope

def level : Tip → ℚ
  | left s => -s
  | pt P => P.z
  | right s => s

@[simp] theorem before_pt {P : Point} {x : ℚ} : (pt P).Before x ↔ P.x < x := Iff.rfl

@[simp] theorem after_pt {P : Point} {x : ℚ} : (pt P).After x ↔ x < P.x := Iff.rfl

@[simp] theorem eval_pt (P : Point) (w : Wire) : (pt P).eval w = height P.x w := rfl

@[simp] theorem level_pt (P : Point) : (pt P).level = P.z := rfl
variable {A B : Tip} {x y : ℚ}

theorem Before.mono (h : A.Before x) (hxy : x ≤ y) : A.Before y := by
  cases A <;> simp [Before] at *
  linarith

theorem After.mono (h : B.After y) (hxy : x ≤ y) : B.After x := by
  cases B <;> simp [After] at *
  linarith
end Tip

def Inside (A B : Tip) (x : ℚ) := A.Before x ∧ B.After x
variable {A B : Tip} {x y : ℚ} {u v : Wire} {d : Bend}

theorem signed_earlier (hxy : x < y) (hs : d.sign u.slope < d.sign v.slope)
    (he : d.sign (height y v) ≤ d.sign (height y u)) :
    d.sign (height x v) < d.sign (height x u) := by
  simp only [Bend.sign_height] at he ⊢
  linarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hs)]

theorem signed_later (hxy : x < y) (hs : d.sign u.slope < d.sign v.slope)
    (he : d.sign (height x u) ≤ d.sign (height x v)) :
    d.sign (height y u) < d.sign (height y v) := by
  simp only [Bend.sign_height] at he ⊢
  linarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hs)]

theorem tip_earlier (ha : A.Before x) (hs : d.sign u.slope < d.sign v.slope)
    (he : d.sign (height x v) ≤ d.sign (height x u)) :
    d.sign (A.eval v) < d.sign (A.eval u) := by
  cases A with
  | left s => simpa [Tip.eval, Bend.sign_neg] using hs
  | pt P => exact signed_earlier ha hs he
  | right => exact ha.elim

theorem tip_later (hb : B.After x) (hs : d.sign u.slope < d.sign v.slope)
    (he : d.sign (height x u) ≤ d.sign (height x v)) :
    d.sign (B.eval u) < d.sign (B.eval v) := by
  cases B with
  | left => exact hb.elim
  | pt P => exact signed_later hb hs he
  | right s => exact hs

theorem endpoint_test (hx : Inside A B x) (hf : ∃ P, A = .pt P ∨ B = .pt P) (hne : u ≠ v)
    (ha : d.sign (A.eval u) ≤ d.sign (A.eval v))
    (hb : d.sign (B.eval u) ≤ d.sign (B.eval v)) :
    d.sign (height x u) < d.sign (height x v) := by
  by_contra! h
  rcases lt_trichotomy (d.sign u.slope) (d.sign v.slope) with hs | hs | hs
  · exact ha.not_gt (tip_earlier hx.1 hs h)
  · have hen : u.slope = v.slope := Bend.sign_eq_sign.mp hs
    have hc : u.intercept ≠ v.intercept := fun he => hne (Wire.ext hen he)
    have hl : d.sign u.intercept ≤ d.sign v.intercept := by
      obtain ⟨P, rfl | rfl⟩ := hf
      · simpa only [Tip.eval_pt, Bend.sign_height, hs, add_le_add_iff_left] using ha
      · simpa only [Tip.eval_pt, Bend.sign_height, hs, add_le_add_iff_left] using hb
    simp only [Bend.sign_height, hs] at h
    exact hc (Bend.sign_eq_sign.mp (le_antisymm hl (by linarith)))
  · exact hb.not_gt (tip_later hx.2 hs h)
end Unbalanced

-- Unbalanced.Counts
namespace Unbalanced

def chords (w : ℕ) := 2 ^ w - 1

def J (k : ℕ) := 2 * chords k

def g (k : ℕ) := chords (k - 1)

theorem chords_succ (k : ℕ) : chords (k + 1) = 2 * chords k + 1 := by
  unfold chords
  rw [pow_succ]
  have := Nat.two_pow_pos k
  omega

theorem J_eq {k : ℕ} (hk : 0 < k) : J k = 4 * g k + 2 := by
  cases k with
  | zero => omega
  | succ k => simp only [J, g, Nat.add_sub_cancel, chords_succ]; omega

theorem le_J (k : ℕ) : k ≤ J k := by
  unfold J chords
  have := Nat.lt_two_pow_self (n := k)
  omega

theorem J_bounds {k : ℕ} (hk : 3 ≤ k) : 14 ≤ J k ∧ J k ≤ 2 ^ (k + 1) := by
  have h : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  unfold J chords
  rw [pow_succ]
  omega

structure Counts where
  m : ℕ
  T : ℕ
  B : ℕ
namespace Counts

def q (j : ℕ) := 16 * j ^ 3

def extra (j : ℕ) := 256 * j ^ 5

theorem q_sq (j : ℕ) : (q j) ^ 2 = j * extra j := by unfold q extra; ring

def initial (k : ℕ) : Counts where
  m := J k ^ 2
  T := g k * J k ^ 2 + 4 * J k + 2 * k
  B := chords k * (g k * J k ^ 2 + (J k - k) + 5)

def narrow (k : ℕ) (c : Counts) : ℕ :=
  (q (J k) ^ 2 * c.m - (J k - k)) / g k

def demand (j : ℕ) (c : Counts) : ℕ := 2 * j * q j * c.T + 4 * j

def next (k : ℕ) (c : Counts) : Counts where
  m := q (J k) ^ 2 * c.m + narrow k c
  T := q (J k) ^ 2 * (c.T + c.m) + 2 * J k * q (J k) * c.T + 5 * J k
  B := q (J k) ^ 2 * c.B + 3 * J k * q (J k) ^ 2

def atDepth (k : ℕ) : ℕ → Counts
  | 0 => initial k
  | i + 1 => next k (atDepth k i)

def depth (k : ℕ) := J k * (4 * k + 12)
variable {j k i : ℕ} {c : Counts}

private lemma q_large (hj : 14 ≤ j) : 2 ≤ q j ^ 2 := by
  have h := Nat.le_self_pow (by decide : 3 ≠ 0) j
  have h' := Nat.le_self_pow (by decide : 2 ≠ 0) (q j)
  unfold q at *
  omega

private lemma extra_large (hm : 1 ≤ c.m) :
    128 * j ≤ extra j * c.m := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ hm)
  have := Nat.le_self_pow (by decide : 5 ≠ 0) j
  unfold extra
  omega

theorem narrow_bounds (hk : 3 ≤ k) (hm : 1 ≤ c.m) :
    extra (J k) * c.m ≤ narrow k c ∧
    J k - k + g k * narrow k c ≤ q (J k) ^ 2 * c.m ∧
    narrow k c ≤ q (J k) ^ 2 * c.m := by
  have hj := (J_bounds hk).1
  have hg := J_eq (by omega : 0 < k)
  have hp : 0 < g k := by omega
  have hx := extra_large hm (j := J k)
  have he : J k - k + extra (J k) * c.m * g k ≤ q (J k) ^ 2 * c.m := by
    rw [q_sq, mul_assoc (J k)]
    have h := Nat.mul_le_mul_right (extra (J k) * c.m) (show g k + 1 ≤ J k by omega)
    rw [add_mul, one_mul, mul_comm (g k)] at h
    omega
  have hl : extra (J k) * c.m ≤ narrow k c := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hr : g k * narrow k c ≤ q (J k) ^ 2 * c.m - (J k - k) := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have := Nat.le_mul_of_pos_left (narrow k c) hp
  exact ⟨hl, by omega, by omega⟩

private lemma array_cost (ht : c.T ≤ 4 * j * c.m) :
    2 * (2 * j * q j * c.T) ≤ extra j * c.m := by
  calc
    _ ≤ 2 * (2 * j * q j * (4 * j * c.m)) := by gcongr
    _ = _ := by unfold q extra; ring

theorem demand_le (hk : 3 ≤ k) (hm : 1 ≤ c.m) (ht : c.T ≤ 4 * J k * c.m) :
    demand (J k) c ≤ narrow k c := by
  have h := array_cost ht
  have hx := extra_large hm (j := J k)
  unfold demand
  exact le_trans (by omega : _ ≤ extra (J k) * c.m) (narrow_bounds hk hm).1

structure Bounds (j i : ℕ) (c : Counts) : Prop where
  lower : j ^ 2 * (q j ^ 2 + extra j) ^ i ≤ c.m
  upper : c.m ≤ j ^ 2 * (2 * q j ^ 2) ^ i
  fixed : c.T ≤ 4 * j * c.m
  deferred : c.B + 6 * j ≤ 2 * j ^ 4 * (q j ^ 2) ^ i

theorem Bounds.pos (h : Bounds j i c) (hj : 14 ≤ j) : 1 ≤ c.m := by
  have hq := q_large hj
  exact le_trans (by positivity : 0 < j ^ 2 * (q j ^ 2 + extra j) ^ i) h.lower

private lemma initial_arith (hj : 14 ≤ j) (hg : 4 * g k + 2 = j)
    (hj' : j = 2 * chords k) (hle : k ≤ j) :
    g k * j ^ 2 + 4 * j + 2 * k ≤ 4 * j * j ^ 2 ∧
    chords k * (g k * j ^ 2 + (j - k) + 5) + 6 * j ≤ 2 * j ^ 4 := by
  have h1 := Nat.mul_le_mul_right j hj
  have h2 := Nat.mul_le_mul_right (j ^ 2) (show g k + 1 ≤ j by omega)
  rw [add_mul, one_mul] at h2
  have h4 := Nat.mul_le_mul_right (j ^ 3) hj
  have ht := Nat.le_self_pow (by decide : 3 ≠ 0) j
  have hsub := Nat.sub_le j k
  have hB : g k * j ^ 2 + (j - k) + 5 ≤ j * j ^ 2 := by nlinarith
  have hb := Nat.mul_le_mul (show chords k ≤ j by omega) hB
  constructor <;> nlinarith

theorem initial_bounds (hk : 3 ≤ k) : Bounds (J k) 0 (initial k) := by
  have h := initial_arith (J_bounds hk).1 (J_eq (by omega : 0 < k)).symm rfl (le_J k)
  constructor <;> simp only [initial, pow_zero, mul_one, le_refl]
  · exact h.1
  · exact h.2

private theorem next_arith (hj : 14 ≤ j) (h : Bounds j i c) {M : ℕ}
    (hl : extra j * c.m ≤ M) (hu : M ≤ q j ^ 2 * c.m) :
    Bounds j (i + 1) ⟨q j ^ 2 * c.m + M,
      q j ^ 2 * (c.T + c.m) + 2 * j * q j * c.T + 5 * j,
      q j ^ 2 * c.B + 3 * j * q j ^ 2⟩ := by
  constructor
  · rw [pow_succ _ i, ← mul_assoc (j ^ 2), mul_comm _ (q j ^ 2 + extra j)]
    apply le_trans (Nat.mul_le_mul_left _ h.lower)
    rw [add_mul]
    exact Nat.add_le_add_left hl _
  · rw [pow_succ _ i, ← mul_assoc (j ^ 2), mul_comm _ (2 * q j ^ 2)]
    apply le_trans _ (Nat.mul_le_mul_left _ h.upper)
    dsimp only
    rw [mul_assoc, two_mul]
    omega
  · have hm := h.pos hj
    have hc := array_cost h.fixed
    have hx := extra_large hm (j := j)
    have hq : q j ^ 2 * c.m = j * (extra j * c.m) := by rw [q_sq, mul_assoc]
    have h1 := Nat.mul_le_mul_left (q j ^ 2) h.fixed
    have h2 := Nat.mul_le_mul_left j hl
    have h3 := Nat.le_mul_of_pos_left (extra j * c.m) (by omega : 0 < j)
    dsimp only
    linarith
  · have hq := q_large hj
    have h1 := Nat.mul_le_mul_left (q j ^ 2) h.deferred
    have h2 := Nat.mul_le_mul_right j hq
    dsimp only
    rw [pow_succ _ i]
    linarith

theorem bounds (k : ℕ) (hk : 3 ≤ k) (i : ℕ) : Bounds (J k) i (atDepth k i) := by
  induction i with
  | zero => exact initial_bounds hk
  | succ i ih =>
    have hj := (J_bounds hk).1
    obtain ⟨hl, _, hu⟩ := narrow_bounds hk (ih.pos hj)
    exact next_arith hj ih hl hu

theorem step_feasible (hk : 3 ≤ k) (i : ℕ) :
    let c := atDepth k i
    demand (J k) c ≤ narrow k c ∧
    J k - k + g k * narrow k c ≤ q (J k) ^ 2 * c.m := by
  have h := bounds k hk i
  have hm := h.pos (J_bounds hk).1
  exact ⟨demand_le hk hm h.fixed, (narrow_bounds hk hm).2.1⟩

private lemma binomial_lower (a n : ℕ) :
    a ^ (n + 1) + n * a ^ n ≤ (a + 1) ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (a + 1) ih
    rw [pow_succ _ (n + 1), pow_succ (a + 1), pow_succ a n] at *
    nlinarith [Nat.zero_le (n * a ^ n)]

theorem double_growth (hj : 14 ≤ j) :
    2 * (q j ^ 2) ^ j ≤ (q j ^ 2 + extra j) ^ j := by
  have h : 2 * j ^ j ≤ (j + 1) ^ j := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j)
    have := binomial_lower j j
    rw [pow_succ] at this
    linarith
  rw [q_sq, ← add_one_mul, mul_pow, mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem growth (hk : 3 ≤ k) :
    256 * J k ^ 4 * (q (J k) ^ 2) ^ depth k ≤
      (q (J k) ^ 2 + extra (J k)) ^ depth k := by
  have h : 256 * J k ^ 4 ≤ 2 ^ (4 * k + 12) := by
    calc
      _ ≤ 2 ^ 8 * (2 ^ (k + 1)) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (J_bounds hk).2 4)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  unfold depth
  rw [pow_mul, pow_mul]
  apply le_trans (Nat.mul_le_mul_right _ h)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (double_growth (J_bounds hk).1) _

theorem final_ratios (hk : 3 ≤ k) :
    let c := atDepth k (depth k)
    64 * J k ^ 2 * c.B ≤ c.m ∧ 128 * J k ^ 6 * (q (J k) ^ 2) ^ depth k ≤ c.m := by
  have h := bounds k hk (depth k)
  have hlo := (Nat.mul_le_mul_left (J k ^ 2) (growth hk)).trans h.lower
  have hb := Nat.mul_le_mul_left (64 * J k ^ 2) h.deferred
  dsimp only
  constructor <;> linarith [Nat.zero_le (J k ^ 3)]

def curved (j : ℕ) (c : Counts) := q j ^ 2 * c.B + 3 * j * q j ^ 2

def finalDemand (j : ℕ) (c : Counts) := j * (2 * q j * c.T + curved j c + j + 4)

def finalSize (k : ℕ) (c : Counts) := q (J k) ^ 2 * c.T + curved (J k) c + J k +
  finalDemand (J k) c + 3 * k + q (J k) ^ 2 * c.m

private lemma closing_cost (hj : 14 ≤ j) (ht : c.T ≤ 4 * j * c.m)
    (hb : 64 * j ^ 2 * c.B ≤ c.m) (hm : 128 * j ^ 6 ≤ c.m) :
    finalDemand j c ≤ extra j * c.m := by
  have ha := array_cost ht
  have h1 := Nat.mul_le_mul_left (extra j) hb
  have h2 := Nat.mul_le_mul_left (extra j) hm
  have hp : 0 < extra j := by unfold extra; positivity
  have hm3 := Nat.pow_le_pow_right (by omega : 0 < j) (by decide : 3 ≤ 6)
  have he := Nat.mul_le_mul_right (extra j) hm3
  have he' := Nat.le_mul_of_pos_right (j ^ 3) hp
  have hh : j * (j + 4) ≤ 2 * j ^ 3 := by nlinarith [Nat.mul_le_mul_right (j ^ 2) hj]
  unfold finalDemand curved
  rw [q_sq]
  linarith [Nat.zero_le (extra j * c.m)]

theorem finish_feasible (hk : 3 ≤ k) :
    let c := atDepth k (depth k)
    finalDemand (J k) c ≤ narrow k c ∧
    J k - k + g k * narrow k c ≤ q (J k) ^ 2 * c.m := by
  have h := bounds k hk (depth k)
  have hj := (J_bounds hk).1
  obtain ⟨hb, hm⟩ := final_ratios hk
  have hm' := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < q (J k) ^ 2 from
    lt_of_lt_of_le (by decide) (q_large hj)) (n := depth k))).trans hm
  obtain ⟨hl, hr, _⟩ := narrow_bounds hk (h.pos hj)
  exact ⟨(closing_cost hj h.fixed hb hm').trans hl, hr⟩

private lemma finalSize_le (hk : 3 ≤ k) (hm : 1 ≤ c.m) (ht : c.T ≤ 4 * J k * c.m)
    (hr : finalDemand (J k) c ≤ narrow k c) :
    finalSize k c ≤ 8 * J k * q (J k) ^ 2 * c.m := by
  have hj := (J_bounds hk).1
  have h1 := Nat.mul_le_mul_left (q (J k) ^ 2) ht
  have h2 := hr.trans (narrow_bounds hk hm).2.2
  have h3 : curved (J k) c + J k ≤ finalDemand (J k) c := by
    unfold finalDemand
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0 < J k))
    omega
  have h4 : 3 * k ≤ q (J k) ^ 2 * c.m := by
    rw [q_sq, mul_assoc]
    have := extra_large hm (j := J k)
    have := Nat.le_mul_of_pos_left (extra (J k) * c.m) (by omega : 0 < J k)
    have := le_J k
    omega
  have h5 := Nat.le_mul_of_pos_left (q (J k) ^ 2 * c.m) (by omega : 0 < J k)
  unfold finalSize
  linarith

private lemma exponent_bounds (hk : 3 ≤ k) :
    8 * J k ^ 3 * q (J k) ^ 2 ≤ 2 ^ (16 * k) ∧
    2 * q (J k) ^ 2 ≤ 2 ^ (11 * k) ∧ depth k ≤ 16 * k * 2 ^ k := by
  have hj := (J_bounds hk).2
  have hq : q (J k) ≤ 2 ^ (3 * k + 7) := calc
    _ ≤ 2 ^ 4 * (2 ^ (k + 1)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 2 ^ 3 * (2 ^ (k + 1)) ^ 3 * (2 ^ (3 * k + 7)) ^ 2 := by gcongr; norm_num
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      _ ≤ 2 ^ 1 * (2 ^ (3 * k + 7)) ^ 2 := by gcongr; norm_num
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold depth
    calc
      _ ≤ 2 ^ (k + 1) * (8 * k) := Nat.mul_le_mul hj (by omega)
      _ = _ := by rw [pow_succ]; ring

theorem size_le (hk : 3 ≤ k) : finalSize k (atDepth k (depth k)) ≤ sizeBound 192 k := by
  have h := bounds k hk (depth k)
  have hm := h.pos (J_bounds hk).1
  obtain ⟨hj, hq, hd⟩ := exponent_bounds hk
  calc
    _ ≤ _ := finalSize_le hk hm h.fixed (finish_feasible hk).1
    _ ≤ 8 * J k * q (J k) ^ 2 * (J k ^ 2 * (2 * q (J k) ^ 2) ^ depth k) :=
      Nat.mul_le_mul_left _ h.upper
    _ = 8 * J k ^ 3 * q (J k) ^ 2 * (2 * q (J k) ^ 2) ^ depth k := by ring
    _ ≤ 2 ^ (16 * k) * (2 ^ (11 * k)) ^ (16 * k * 2 ^ k) :=
      Nat.mul_le_mul hj ((Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by positivity) hd))
    _ ≤ _ := by
      unfold sizeBound
      rw [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.le_mul_of_pos_right (k ^ 2) (Nat.two_pow_pos k)
      linarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]

theorem iterate (hk : 3 ≤ k) (P : Counts → Prop)
    (start : P (initial k))
    (step : ∀ c, P c → demand (J k) c ≤ narrow k c →
      J k - k + g k * narrow k c ≤ q (J k) ^ 2 * c.m → P (next k c))
    (finish : ∀ c, P c → finalDemand (J k) c ≤ narrow k c →
      J k - k + g k * narrow k c ≤ q (J k) ^ 2 * c.m → HasDrawing k (finalSize k c)) :
    HasDrawing k (sizeBound 192 k) := by
  have ready : ∀ i, P (atDepth k i) := by
    intro i
    induction i with
    | zero => exact start
    | succ i ih =>
      have h := step_feasible hk i
      exact step _ ih h.1 h.2
  have hf := finish_feasible hk
  exact (finish _ (ready (depth k)) hf.1 hf.2).mono (size_le hk)
end Counts
end Unbalanced

-- Unbalanced.Dyadic
namespace Unbalanced
open Finset

structure Tree where
  root : Wire
  lines : Finset Wire
  inner : Finset Point
namespace Tree

def leaf (u : Wire) : Tree := ⟨u, {u}, ∅⟩

def fork (C : Point) (u : Wire) (L R : Tree) : Tree :=
  ⟨u, insert u (L.lines ∪ R.lines), insert C (L.inner ∪ R.inner)⟩

def Clears (T : Tree) (d : Bend) (A B : Tip) (w : Wire) : Prop :=
  d.sign A.level ≤ d.sign (A.eval w) ∧ d.sign B.level ≤ d.sign (B.eval w) ∧
  ∀ C ∈ T.inner, d.sign C.z < d.sign (height C.x w)
end Tree

inductive Dyadic (d : Bend) : ℕ → Tip → Tip → Tree → Prop
  | leaf {A B : Tip} {u : Wire}
      (finite : ∃ P, A = .pt P ∨ B = .pt P) (room : ∃ x, Inside A B x)
      (start : A.eval u = A.level) (finish : B.eval u = B.level) :
      Dyadic d 1 A B (.leaf u)
  | fork {n : ℕ} {A B : Tip} {C : Point} {u : Wire} {L R : Tree}
      (finite : ∃ P, A = .pt P ∨ B = .pt P)
      (start : A.eval u = A.level) (finish : B.eval u = B.level)
      (left : Dyadic d n A (.pt C) L) (right : Dyadic d n (.pt C) B R)
      (order : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope) :
      Dyadic d (n + 1) A B (.fork C u L R)
namespace Dyadic
variable {d : Bend} {A B : Tip} {C : Point} {n : ℕ} {T L R : Tree} {u v : Wire}

theorem finite (h : Dyadic d n A B T) : ∃ P, A = .pt P ∨ B = .pt P := by
  cases h <;> assumption

theorem start (h : Dyadic d n A B T) : A.eval T.root = A.level := by
  cases h <;> assumption

theorem finish (h : Dyadic d n A B T) : B.eval T.root = B.level := by
  cases h <;> assumption

theorem root_mem (h : Dyadic d n A B T) : T.root ∈ T.lines := by
  cases h <;> simp [Tree.leaf, Tree.fork]

theorem width_pos (h : Dyadic d n A B T) : 0 < n := by
  cases h <;> omega

theorem room (h : Dyadic d n A B T) : ∃ x, Inside A B x := by
  induction h with
  | leaf _ h => exact h
  | @fork _ _ _ C _ _ _ _ _ _ _ _ _ hl hr =>
    obtain ⟨x, hax, hx⟩ := hl
    obtain ⟨y, hy, hby⟩ := hr
    exact ⟨C.x, hax.mono (le_of_lt (Tip.after_pt.mp hx)), hby.mono (le_of_lt (Tip.before_pt.mp hy))⟩

theorem split_inside (hl : Dyadic d n A (.pt C) L) (hr : Dyadic d n (.pt C) B R) :
    Inside A B C.x := by
  obtain ⟨x, hax, hx⟩ := hl.room
  obtain ⟨y, hy, hby⟩ := hr.room
  exact ⟨hax.mono (le_of_lt (Tip.after_pt.mp hx)), hby.mono (le_of_lt (Tip.before_pt.mp hy))⟩

theorem inner_inside (h : Dyadic d n A B T) : ∀ P ∈ T.inner, Inside A B P.x := by
  induction h with
  | leaf => simp [Tree.leaf]
  | @fork n A B C u L R hf ha hb hl hr ho ihl ihr =>
    have hc := hl.split_inside hr
    intro P hp
    rcases mem_insert.mp hp with rfl | h
    · exact hc
    rcases mem_union.mp h with h | h
    · have hp := ihl P h
      exact ⟨hp.1, hc.2.mono (Tip.after_pt.mp hp.2).le⟩
    · have hp := ihr P h
      exact ⟨hc.1.mono (Tip.before_pt.mp hp.1).le, hp.2⟩

structure AtTip (d : Bend) (n : ℕ) (A : Tip) (T : Tree) : Prop where
  side : ∀ w ∈ T.lines, d.sign A.level ≤ d.sign (A.eval w)
  count : incident T.lines A.eval A.level = n

private lemma tip_count {W U : Finset Wire} (hu : A.eval u = A.level)
    (hu' : u ∉ W) (hw : incident W A.eval A.level = n)
    (hs : ∀ w ∈ U, d.sign A.level < d.sign (A.eval w)) :
    incident (insert u (W ∪ U)) A.eval A.level = n + 1 := by
  have he : (U.filter fun w => A.eval w = A.level) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w h
    obtain ⟨hw, he⟩ := mem_filter.mp h
    exact (hs w hw).ne (by rw [he])
  have hn : u ∉ W.filter (fun w => A.eval w = A.level) := fun h => hu' (mem_filter.mp h).1
  unfold incident at *
  simp only [filter_insert, hu, ↓reduceIte, filter_union, he, union_empty,
    card_insert_of_notMem hn, hw]

theorem root_lt_split (hf : ∃ P, A = .pt P ∨ B = .pt P)
    (ha : A.eval u = A.level) (hb : B.eval u = B.level)
    (hl : Dyadic d n A (.pt C) L) (hr : Dyadic d n (.pt C) B R)
    (ho : d.sign R.root.slope < d.sign L.root.slope) :
    d.sign (height C.x u) < d.sign C.z := by
  have hc := hl.split_inside hr
  have hlc : height C.x L.root = C.z := hl.finish
  have hrc : height C.x R.root = C.z := hr.start
  have hB := tip_later hc.2 ho (by rw [hlc, hrc])
  rw [hr.finish] at hB
  have ne : u ≠ L.root := fun he => hB.ne (by rw [← he, hb])
  rw [← hlc]
  exact endpoint_test hc hf ne (by rw [ha, hl.start]) (by rw [hb]; exact hB.le)

theorem at_tips (h : Dyadic d n A B T) : AtTip d n A T ∧ AtTip d n B T := by
  induction h with
  | @leaf A B u hf room ha hb =>
    constructor <;> constructor <;> simp [Tree.leaf, incident, filter_singleton, ha, hb]
  | @fork n A B C u L R hf ha hb hl hr ho ihl ihr =>
    have hc := hl.split_inside hr
    have hu := root_lt_split hf ha hb hl hr (ho _ hl.root_mem _ hr.root_mem)
    have hL : u ∉ L.lines := fun h => hu.not_ge (ihl.2.side _ h)
    have hR : u ∉ R.lines := fun h => hu.not_ge (ihr.1.side _ h)
    have hA (w) (hw : w ∈ R.lines) : d.sign A.level < d.sign (A.eval w) := by
      rw [← hl.start]
      apply tip_earlier hc.1 (ho _ hl.root_mem _ hw)
      rw [show height C.x L.root = C.z from hl.finish]
      exact ihr.1.side _ hw
    have hB (w) (hw : w ∈ L.lines) : d.sign B.level < d.sign (B.eval w) := by
      rw [← hr.finish]
      apply tip_later hc.2 (ho _ hw _ hr.root_mem)
      rw [show height C.x R.root = C.z from hr.start]
      exact ihl.2.side _ hw
    constructor
    · refine ⟨?_, tip_count ha hL ihl.1.count hA⟩
      intro w hw
      rcases mem_insert.mp hw with rfl | h
      · exact le_of_eq (congrArg d.sign ha.symm)
      rcases mem_union.mp h with h | h
      · exact ihl.1.side _ h
      · exact (hA _ h).le
    · constructor
      · intro w hw
        rcases mem_insert.mp hw with rfl | h
        · exact le_of_eq (congrArg d.sign hb.symm)
        rcases mem_union.mp h with h | h
        · exact (hB _ h).le
        · exact ihr.2.side _ h
      · dsimp [Tree.fork]
        rw [union_comm]
        exact tip_count hb hR ihr.2.count hB

theorem disjoint_fork (hf : ∃ P, A = .pt P ∨ B = .pt P)
    (ha : A.eval u = A.level) (hb : B.eval u = B.level)
    (hl : Dyadic d n A (.pt C) L) (hr : Dyadic d n (.pt C) B R)
    (ho : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope) :
    u ∉ L.lines ∪ R.lines ∧ Disjoint L.lines R.lines := by
  have hu := root_lt_split hf ha hb hl hr (ho _ hl.root_mem _ hr.root_mem)
  constructor
  · intro hm
    rcases mem_union.mp hm with hm | hm
    · exact hu.not_ge (hl.at_tips.2.side _ hm)
    · exact hu.not_ge (hr.at_tips.1.side _ hm)
  · exact disjoint_left.mpr fun w hw hw' => (ho w hw w hw').false

theorem card (h : Dyadic d n A B T) : T.lines.card = chords n := by
  induction h with
  | leaf => rfl
  | fork hf ha hb hl hr ho ihl ihr =>
    obtain ⟨hn, hd⟩ := disjoint_fork hf ha hb hl hr ho
    dsimp [Tree.fork]
    rw [card_insert_of_notMem hn, card_union_of_disjoint hd, ihl, ihr, chords_succ, two_mul]

theorem clear_from_right {e : Bend} (h : Dyadic e n A B T) (hb : d.sign B.level ≤ d.sign (B.eval v))
    (hs : ∀ u ∈ T.lines, d.sign v.slope < d.sign u.slope) :
    T.Clears d A B v ∧ d.sign A.level < d.sign (A.eval v) := by
  induction h with
  | @leaf A B u hf room ha he =>
    obtain ⟨x, hx⟩ := room
    have hu := hs u (mem_singleton_self _)
    have h₁ : d.sign (height x u) ≤ d.sign (height x v) := by
      by_contra! h
      have hh := tip_later hx.2 hu h.le
      rw [he] at hh
      exact hb.not_gt hh
    have h₂ := tip_earlier hx.1 hu h₁
    rw [ha] at h₂
    exact ⟨⟨h₂.le, hb, by simp [Tree.leaf]⟩, h₂⟩
  | @fork n A B C u L R hf ha he hl hr ho ihl ihr =>
    obtain ⟨hR, hC⟩ := ihr hb fun r hr => hs r (mem_insert_of_mem (mem_union_right _ hr))
    obtain ⟨hL, hA⟩ := ihl hC.le fun l hl => hs l (mem_insert_of_mem (mem_union_left _ hl))
    refine ⟨⟨hA.le, hb, ?_⟩, hA⟩
    intro P hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hC
    rcases mem_union.mp hp with hp | hp
    · exact hL.2.2 _ hp
    · exact hR.2.2 _ hp

theorem clear_from_left {e : Bend} (h : Dyadic e n A B T) (ha : d.sign A.level ≤ d.sign (A.eval v))
    (hs : ∀ u ∈ T.lines, d.sign u.slope < d.sign v.slope) :
    T.Clears d A B v ∧ d.sign B.level < d.sign (B.eval v) := by
  induction h with
  | @leaf A B u hf room he hb =>
    obtain ⟨x, hx⟩ := room
    have hu := hs u (mem_singleton_self _)
    have h₁ : d.sign (height x u) ≤ d.sign (height x v) := by
      by_contra! h
      have hh := tip_earlier hx.1 hu h.le
      rw [he] at hh
      exact ha.not_gt hh
    have h₂ := tip_later hx.2 hu h₁
    rw [hb] at h₂
    exact ⟨⟨ha, h₂.le, by simp [Tree.leaf]⟩, h₂⟩
  | @fork n A B C u L R hf he hb hl hr ho ihl ihr =>
    obtain ⟨hL, hC⟩ := ihl ha fun l hl => hs l (mem_insert_of_mem (mem_union_left _ hl))
    obtain ⟨hR, hB⟩ := ihr hC.le fun r hr => hs r (mem_insert_of_mem (mem_union_right _ hr))
    refine ⟨⟨ha, hB.le, ?_⟩, hB⟩
    intro P hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hC
    rcases mem_union.mp hp with hp | hp
    · exact hL.2.2 _ hp
    · exact hR.2.2 _ hp

theorem clear_left_half (hl : Dyadic d n A (.pt C) L) (hr : Dyadic d n (.pt C) B R)
    (ho : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope)
    {r : Wire} (hm : r ∈ R.lines) : L.Clears d A (.pt C) r :=
  (hl.clear_from_right (hr.at_tips.1.side _ hm) (fun l h => ho l h r hm)).1

theorem clear_right_half (hl : Dyadic d n A (.pt C) L) (hr : Dyadic d n (.pt C) B R)
    (ho : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope)
    {l : Wire} (hm : l ∈ L.lines) : R.Clears d (.pt C) B l :=
  (hr.clear_from_left (hl.at_tips.2.side _ hm) (ho l hm)).1
end Dyadic
end Unbalanced

-- Unbalanced.Split
namespace Unbalanced
open Finset

abbrev Aim := ℕ → Point → ℚ

structure Plan (d : Bend) (D : Point → Prop) (f : Aim) (i j : ℕ) : Prop where
  ordered : ∀ P, D P → ∀ a b, i ≤ a → a < b → b < j →
    d.sign (f b P) < d.sign (f a P)
  consistent : ∀ a, i ≤ a → a < j → ∀ P Q, D P → D Q →
    height Q.x (through P (f a P)) = Q.z → f a P = f a Q
  stays : ∀ a, i ≤ a → a < j → ∀ P Q C, D P → D Q → P.x < C.x → C.x < Q.x →
    height C.x (through Q (f a Q)) = C.z → D C
variable {d : Bend} {D : Point → Prop} {f : Aim} {i j n : ℕ} {P Q C : Point}

theorem Plan.restrict (h : Plan d D f i j) {a b : ℕ} (ha : i ≤ a) (hb : b ≤ j) :
    Plan d D f a b where
  ordered P hp l r hl hlr hr := h.ordered P hp l r (ha.trans hl) hlr (hr.trans_le hb)
  consistent t ht ht' := h.consistent t (ha.trans ht) (ht'.trans_le hb)
  stays t ht ht' := h.stays t (ha.trans ht) (ht'.trans_le hb)

theorem Plan.antitone (h : Plan d D f i j) (hp : D P) {a b : ℕ}
    (ha : i ≤ a) (hab : a ≤ b) (hb : b < j) : d.sign (f b P) ≤ d.sign (f a P) := by
  rcases hab.eq_or_lt with rfl | hl
  · exact le_rfl
  · exact (h.ordered P hp a b ha hl hb).le

theorem split_between {l r : ℚ} (ht : P.x < Q.x)
    (hl : d.sign (secant P Q) < d.sign l) (hr : d.sign r < d.sign (secant P Q)) :
    ∃ C : Point, P.x < C.x ∧ C.x < Q.x ∧
      height C.x (through P l) = C.z ∧ height C.x (through Q r) = C.z := by
  have hn : l ≠ r := fun he => (hr.trans hl).ne (by rw [he])
  let t := meetTime (through P l) (through Q r)
  have he : height t (through P l) = height t (through Q r) := by
    have hmul : t * (l - r) = (through Q r).intercept - (through P l).intercept :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
    simp only [height, slope_through]
    linarith
  have e : secant P Q * (Q.x - P.x) = Q.z - P.z :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ht.ne')
  have h₁ : (l - r) * (t - P.x) = (secant P Q - r) * (Q.x - P.x) := by
    rw [height_through, height_through] at he
    linarith
  have h₂ : (l - r) * (Q.x - t) = (l - secant P Q) * (Q.x - P.x) := by linarith
  refine ⟨⟨t, height t (through P l)⟩, ?_, ?_, rfl, he.symm⟩
  · change P.x < t
    cases d <;> simp only [Bend.sign_upper, Bend.sign_lower, neg_lt_neg_iff] at hl hr
    · exact sub_pos.mp (pos_of_mul_pos_right (h₁.symm ▸
        mul_pos (sub_pos.mpr hr) (sub_pos.mpr ht)) (sub_pos.mpr (hr.trans hl)).le)
    · by_contra! h
      linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hl.trans hr).le)
        (sub_nonpos.mpr h), mul_neg_of_neg_of_pos (sub_neg.mpr hr) (sub_pos.mpr ht)]
  · change t < Q.x
    cases d <;> simp only [Bend.sign_upper, Bend.sign_lower, neg_lt_neg_iff] at hl hr
    · by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hr.trans hl)).le
        (sub_nonpos.mpr h), mul_pos (sub_pos.mpr hl) (sub_pos.mpr ht)]
    · by_contra! h
      linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hl.trans hr).le)
        (sub_nonpos.mpr h), mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr ht)]

def mid (i n : ℕ) := i + chords (n - 1)

theorem mid_bounds (i : ℕ) (hn : 0 < n) :
    i ≤ mid i n ∧ mid i n < i + chords n := by
  cases n with
  | zero => omega
  | succ n => simp only [mid, Nat.add_sub_cancel, chords_succ]; omega

def Assigned (D : Point → Prop) (f : Aim) (i j : ℕ) (W : Finset Wire) : Prop :=
  ∃ idx : Wire → ℕ, Set.InjOn idx W ∧ ∀ w ∈ W, i ≤ idx w ∧ idx w < j ∧
    ∃ P, D P ∧ w = through P (f (idx w) P)

theorem Assigned.union {m : ℕ} {U V : Finset Wire} (h : Assigned D f i m U)
    (h' : Assigned D f m j V) (him : i ≤ m) (hmj : m ≤ j) : Assigned D f i j (U ∪ V) := by
  obtain ⟨l, hl, hL⟩ := h
  obtain ⟨r, hr, hR⟩ := h'
  let a := fun w => if w ∈ U then l w else r w
  refine ⟨a, ?_, ?_⟩
  · intro p hp q hq he
    change p ∈ U ∪ V at hp
    change q ∈ U ∪ V at hq
    by_cases h₁ : p ∈ U <;> by_cases h₂ : q ∈ U <;> simp only [a, h₁, h₂, ↓reduceIte] at he
    · exact hl h₁ h₂ he
    · exact ((hL p h₁).2.1.not_ge (he.symm ▸ (hR q ((mem_union.mp hq).resolve_left h₂)).1)).elim
    · exact ((hL q h₂).2.1.not_ge (he ▸ (hR p ((mem_union.mp hp).resolve_left h₁)).1)).elim
    · exact hr ((mem_union.mp hp).resolve_left h₁) ((mem_union.mp hq).resolve_left h₂) he
  · intro w hw
    by_cases h : w ∈ U
    · obtain ⟨hi, hm, hv⟩ := hL _ h
      simpa [a, h] using And.intro hi (And.intro (hm.trans_le hmj) hv)
    · obtain ⟨hm, hj, hv⟩ := hR _ ((mem_union.mp hw).resolve_left h)
      simpa [a, h] using And.intro (him.trans hm) (And.intro hj hv)

theorem Assigned.one (hp : D P) (i : ℕ) :
    Assigned D f i (i + 1) {through P (f i P)} := by
  refine ⟨fun _ => i, ?_, ?_⟩
  · intro p hp q hq _
    exact (mem_singleton.mp hp).trans (mem_singleton.mp hq).symm
  · intro w hw
    exact ⟨le_rfl, Nat.lt_succ_self _, P, hp, mem_singleton.mp hw⟩

structure Built (d : Bend) (D : Point → Prop) (f : Aim) (i n : ℕ) (P Q : Point) (T : Tree) :
    Prop where
  shape : Dyadic d n (.pt P) (.pt Q) T
  inside : ∀ C ∈ T.inner, D C
  tags : Assigned D f i (i + chords n) T.lines
  slopes : ∀ w ∈ T.lines,
    d.sign (f (i + chords n - 1) Q) ≤ d.sign w.slope ∧ d.sign w.slope ≤ d.sign (f i P)

theorem Plan.build (hn : 0 < n) (plan : Plan d D f i (i + chords n))
    (hP : D P) (hQ : D Q) (ht : P.x < Q.x) (root : secant P Q = f (mid i n) P) :
    ∃ T : Tree, Built d D f i n P Q T := by
  induction n generalizing i P Q with
  | zero => omega
  | succ n ih =>
    have hr : height Q.x (through P (f (mid i (n + 1)) P)) = Q.z := by
      rw [← root]
      exact chord_right ht.ne
    have hr' := plan.consistent _ (mid_bounds i hn).1 (mid_bounds i hn).2 P Q hP hQ hr
    cases Nat.eq_zero_or_pos n with
    | inl he =>
      subst n
      have hm : mid i 1 = i := rfl
      have hc : chords 1 = 1 := rfl
      rw [hm] at hr hr'
      refine ⟨Tree.leaf (through P (f i P)), ?_⟩
      refine ⟨.leaf ⟨P, .inl rfl⟩ ?_ (height_through_self _ _) hr, by simp [Tree.leaf],
        Assigned.one hP i, ?_⟩
      · obtain ⟨x, hx, hx'⟩ := exists_between ht
        exact ⟨x, hx, hx'⟩
      · intro w hw
        have he : w = through P (f i P) := mem_singleton.mp hw
        simp [he, hc, hr']
    | inr h =>
      let m := i + chords n
      have he : mid i (n + 1) = m := rfl
      have he' : i + chords (n + 1) = m + 1 + chords n := by
        dsimp [m]; rw [chords_succ]; omega
      rw [he] at root hr hr'
      rw [he'] at plan
      have hl := mid_bounds i h
      have hrs := mid_bounds (m + 1) h
      have hli : i ≤ m := Nat.le_add_right _ _
      have hfi : mid i n < m := hl.2
      have hri : m < mid (m + 1) n := hrs.1
      have hsl := plan.ordered P hP _ _ hl.1 hfi (by omega)
      have hsr := plan.ordered Q hQ _ _ hli hri hrs.2
      obtain ⟨C, hpc, hcq, e₁, e₂⟩ := split_between ht (root ▸ hsl)
        (show d.sign (f (mid (m + 1) n) Q) < d.sign (secant P Q) by rw [root, hr']; exact hsr)
      have hC := plan.stays _ (by omega) hrs.2 P Q C hP hQ hpc hcq e₂
      have sl := secant_eq hpc.ne (height_through_self _ _) e₁
      have sr := secant_eq hcq.ne e₂ (height_through_self _ _)
      rw [slope_through] at sl sr
      rw [plan.consistent _ (by omega) hrs.2 Q C hQ hC e₂] at sr
      obtain ⟨L, hL⟩ := ih h (plan.restrict (a := i) le_rfl (by omega)) hP hC hpc sl
      obtain ⟨R, hR⟩ := ih h (plan.restrict (a := m + 1) (by omega) le_rfl) hC hQ hcq sr
      have hsep := plan.ordered C hC (m - 1) (m + 1) (by omega) (by omega) (by omega)
      have ho (l) (hl : l ∈ L.lines) (r) (hr : r ∈ R.lines) :
          d.sign r.slope < d.sign l.slope :=
        lt_of_le_of_lt (hR.slopes r hr).2 (hsep.trans_le (hL.slopes l hl).1)
      let w := through P (f m P)
      refine ⟨Tree.fork C w L R, .fork ⟨P, .inl rfl⟩ (height_through_self _ _) hr
        hL.shape hR.shape ho, ?_, ?_, ?_⟩
      · intro V hv
        rcases mem_insert.mp hv with rfl | hv
        · exact hC
        exact (mem_union.mp hv).elim (hL.inside V) (hR.inside V)
      · rw [he']
        have htags := (hL.tags.union (Assigned.one (f := f) hP m) hli (by omega)).union
          hR.tags (by omega) (by omega)
        simpa only [Tree.fork, w, union_assoc, singleton_union, union_insert] using htags
      · intro v hv
        rw [he']
        rcases mem_insert.mp hv with rfl | hv
        · change _ ≤ d.sign (f m P) ∧ d.sign (f m P) ≤ _
          constructor
          · rw [hr']
            exact plan.antitone hQ hli (by omega) (by omega)
          · exact plan.antitone hP le_rfl hli (by omega)
        rcases mem_union.mp hv with hv | hv
        · exact ⟨(ho _ hv _ hR.shape.root_mem).le.trans' (hR.slopes _ hR.shape.root_mem).1,
            (hL.slopes v hv).2⟩
        · exact ⟨(hR.slopes v hv).1, (ho _ hL.shape.root_mem _ hv).le.trans
            (hL.slopes _ hL.shape.root_mem).2⟩

theorem Plan.cell (hn : 0 < n) (plan : Plan d D f i (i + J n))
    (hP : D P) (hQ : D Q) (ht : P.x < Q.x)
    (hl : d.sign (secant P Q) < d.sign (f (mid i n) P))
    (hr : d.sign (f (mid (i + chords n) n) Q) < d.sign (secant P Q)) :
    ∃ (C : Point) (L R : Tree), P.x < C.x ∧ C.x < Q.x ∧ D C ∧
      Built d D f i n P C L ∧ Built d D f (i + chords n) n C Q R ∧
      (∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope) ∧
      Assigned D f i (i + J n) (L.lines ∪ R.lines) := by
  obtain ⟨C, h₁, h₂, e₁, e₂⟩ := split_between ht hl hr
  have he : i + J n = i + chords n + chords n := by unfold J; omega
  have hm := mid_bounds (i + chords n) hn
  have hm' := mid_bounds i hn
  have hC := plan.stays _ (by omega) (by rw [he]; exact hm.2) P Q C hP hQ h₁ h₂ e₂
  have sl := secant_eq h₁.ne (height_through_self _ _) e₁
  have sr := secant_eq h₂.ne e₂ (height_through_self _ _)
  rw [slope_through] at sl sr
  rw [plan.consistent _ (by omega) (by omega) Q C hQ hC e₂] at sr
  obtain ⟨L, hL⟩ := (plan.restrict (a := i) le_rfl (by omega)).build hn hP hC h₁ sl
  obtain ⟨R, hR⟩ := (plan.restrict (a := i + chords n) (by omega) he.ge).build hn hC hQ h₂ sr
  have hsep := plan.ordered C hC (i + chords n - 1) (i + chords n) (by omega) (by omega) (by omega)
  refine ⟨C, L, R, h₁, h₂, hC, hL, hR, ?_, ?_⟩
  · intro l hl r hr
    exact lt_of_le_of_lt (hR.slopes r hr).2 (hsep.trans_le (hL.slopes l hl).1)
  · rw [he]
    exact hL.tags.union hR.tags (by omega) (by omega)

theorem Plan.slopes {a : ℕ → ℚ} (ho : ∀ l r, i ≤ l → l < r → r < j →
    d.sign (a r) < d.sign (a l)) : Plan d (fun _ => True) (fun l _ => a l) i j where
  ordered _ _ := ho
  consistent _ _ _ _ _ _ _ _ := rfl
  stays _ _ _ _ _ _ _ _ _ _ _ := trivial
end Unbalanced

-- Unbalanced.Targets
namespace Unbalanced
variable {P Q C U V : Point} {w : Wire} {x : ℚ}

theorem secant_mul (h : P.x ≠ Q.x) :
    secant P Q * (Q.x - P.x) = Q.z - P.z :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)

theorem target_identity (hu : U.x ≠ Q.x) (hv : V.x ≠ Q.x) (h : U.x ≠ V.x) :
    (secant V Q - secant U Q) * (V.x - Q.x) =
      (V.x - U.x) * (secant U V - secant U Q) := by
  linarith [secant_mul hu, secant_mul hv, secant_mul h]

theorem target_order (h : U.x < V.x) (hv : V.x < Q.x) (hs : secant U Q < secant U V) :
    secant V Q < secant U Q := by
  have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr hs)
  rw [← target_identity (h.trans hv).ne hv.ne h.ne] at hp
  exact sub_neg.mp (neg_of_mul_pos_left hp (sub_neg.mpr hv).le)

theorem target_sign (h : U.x < V.x) (hs : w.slope < secant U V) :
    (height U.x w = U.z → height V.x w < V.z) ∧
    (height V.x w = V.z → U.z < height U.x w) := by
  have := mul_lt_mul_of_pos_right hs (sub_pos.mpr h)
  rw [secant_mul h.ne] at this
  unfold height
  constructor <;> intro he <;> linarith

theorem height_between (h₁ : P.x ≤ x) (h₂ : x ≤ Q.x)
    (hp : height P.x w = P.z) (hq : height Q.x w = Q.z) :
    min P.z Q.z ≤ height x w ∧ height x w ≤ max P.z Q.z := by
  unfold height at *
  rcases le_total 0 w.slope with h | h
  · exact ⟨le_trans (min_le_left _ _) (by linarith [mul_le_mul_of_nonneg_left h₁ h]),
      le_trans (by linarith [mul_le_mul_of_nonneg_left h₂ h]) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (by linarith [mul_le_mul_of_nonpos_left h₂ h]),
      le_trans (by linarith [mul_le_mul_of_nonpos_left h₁ h]) (le_max_left _ _)⟩

structure Strip where
  ρ : ℚ
  τ : ℚ
namespace Strip

def Has (s : Strip) (P : Point) := |P.z - s.ρ * P.x| ≤ s.τ

def Region (s : Strip) (P : Point) := 1 / 2 ≤ P.x ∧ s.Has P

def Source (s : Strip) (P : Point) := P.x ≤ 1 / 4 ∧ s.Has P
variable {s : Strip}

theorem Source.left (hu : s.Source U) (hq : s.Region Q) : U.x < Q.x := by
  linarith [hu.1, hq.1]

theorem slope_bound (hu : s.Source U) (hq : s.Region Q) :
    |secant U Q - s.ρ| ≤ 8 * s.τ := by
  have h : 1 / 4 ≤ Q.x - U.x := by linarith [hu.1, hq.1]
  have hmul := mul_le_mul_of_nonneg_left h (abs_nonneg (secant U Q - s.ρ))
  have he : |secant U Q - s.ρ| * (Q.x - U.x) ≤ 2 * s.τ := by
    rw [← abs_of_pos (sub_pos.mpr (hu.left hq)), ← abs_mul, sub_mul, secant_mul (hu.left hq).ne]
    rw [abs_le]
    have h₁ := abs_le.mp hu.2
    have h₂ := abs_le.mp hq.2
    constructor <;> linarith
  linarith

theorem segment (hu : s.Has U) (hq : s.Has Q) (h₁ : U.x ≤ C.x) (h₂ : C.x ≤ Q.x)
    (hp : height U.x w = U.z) (hr : height Q.x w = Q.z) (hc : height C.x w = C.z) :
    s.Has C := by
  let v : Wire := ⟨w.slope - s.ρ, w.intercept⟩
  have he (P : Point) (h : height P.x w = P.z) : height P.x v = P.z - s.ρ * P.x := by
    dsimp [height, v] at *
    linarith
  have hb := height_between (P := ⟨U.x, U.z - s.ρ * U.x⟩)
    (Q := ⟨Q.x, Q.z - s.ρ * Q.x⟩) (x := C.x) (w := v) h₁ h₂ (he U hp) (he Q hr)
  change |C.z - s.ρ * C.x| ≤ s.τ
  rw [← he C hc, abs_le]
  exact ⟨(le_min (abs_le.mp hu).1 (abs_le.mp hq).1).trans hb.1,
    hb.2.trans (max_le (abs_le.mp hu).2 (abs_le.mp hq).2)⟩

theorem ray_source (hu : s.Source U) (hq : s.Region Q) :
    height U.x (through Q (secant U Q)) = U.z := by
  rw [secant_comm]
  exact chord_right (hu.left hq).ne'

theorem ray_stays (hu : s.Source U) (hq : s.Region Q) (h₁ : 1 / 2 ≤ C.x) (h₂ : C.x ≤ Q.x)
    (hc : height C.x (through Q (secant U Q)) = C.z) : s.Region C :=
  ⟨h₁, segment hu.2 hq.2 (by linarith [hu.1]) h₂ (ray_source hu hq) (height_through_self _ _) hc⟩

theorem consistent (hu : s.Source U) (hp : s.Region P) (hq : s.Region Q)
    (hc : height Q.x (through P (secant U P)) = Q.z) : secant U P = secant U Q :=
  (secant_eq (hu.left hq).ne (ray_source hu hp) hc).symm

structure Sources (s : Strip) (a : ℕ → Point) (i j : ℕ) : Prop where
  near : ∀ l, i ≤ l → l < j → s.Source (a l)
  order : ∀ l r, i ≤ l → l < r → r < j →
    (a r).x < (a l).x ∧ s.ρ + 8 * s.τ < secant (a r) (a l)

def aim (a : ℕ → Point) : Aim := fun i P => secant (a i) P

theorem Sources.plan {a : ℕ → Point} {i j : ℕ} (h : s.Sources a i j) :
    Plan .lower s.Region (aim a) i j where
  ordered P hp l r hl hlt hr := by
    obtain ⟨ht, hs⟩ := h.order l r hl hlt hr
    have hu := h.near r (by omega) hr
    have hv := h.near l hl (by omega)
    have hh := (abs_le.mp (slope_bound hu hp)).2
    exact neg_lt_neg (target_order ht (hv.left hp) (by linarith))
  consistent n hn hn' _ _ hp hq he := consistent (h.near n hn hn') hp hq he
  stays n hn hn' _ _ _ hp hq h₁ h₂ he :=
    ray_stays (h.near n hn hn') hq (hp.1.trans h₁.le) h₂.le he

theorem Sources.assigned {a : ℕ → Point} {i j : ℕ} {W : Finset Wire}
    (h : s.Sources a i j) (ha : Assigned s.Region (aim a) i j W) :
    ∃ idx : Wire → ℕ, Set.InjOn idx W ∧ ∀ w ∈ W, i ≤ idx w ∧ idx w < j ∧
      height (a (idx w)).x w = (a (idx w)).z ∧ |w.slope - s.ρ| ≤ 8 * s.τ := by
  obtain ⟨idx, hinj, hidx⟩ := ha
  refine ⟨idx, hinj, ?_⟩
  intro w hw
  obtain ⟨hl, hr, Q, hq, he⟩ := hidx w hw
  have hn := h.near _ hl hr
  refine ⟨hl, hr, ?_, ?_⟩
  · conv_lhs => arg 2; rw [he]
    exact ray_source hn hq
  · rw [he]
    exact slope_bound hn hq
end Strip
end Unbalanced

-- Unbalanced.Backwards
namespace Unbalanced
open Finset

theorem height_meetTime {u v : Wire} (hs : u.slope ≠ v.slope) :
    height (meetTime u v) u = height (meetTime u v) v := by
  have he : meetTime u v * (u.slope - v.slope) = v.intercept - u.intercept :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hs)
  unfold height
  linarith
namespace Strip
variable {s : Strip} {F : Finset Wire} {a : ℚ} {U Q : Point} {w : Wire}

def Pending (s : Strip) (a : ℚ) (Q : Point) (w : Wire) : Prop :=
  (w.slope < s.ρ - 8 * s.τ ∧ s.ρ * a + s.τ < height a w ∧ height Q.x w < Q.z) ∨
  (s.ρ + 8 * s.τ < w.slope ∧ height a w < s.ρ * a - s.τ ∧ Q.z < height Q.x w)

private theorem next_time (hu : s.Source U) (hq : s.Region Q) (ha : 1 / 2 ≤ a)
    (ht : a < Q.x) (hw : s.Pending a Q w) :
    let v := through Q (secant U Q)
    let t := meetTime w v
    a < t ∧ t < Q.x ∧ height t w = height t v ∧
      ∀ y > t, s.Pending a ⟨y, height y v⟩ w := by
  intro v t
  have hs : |v.slope - s.ρ| ≤ 8 * s.τ := slope_bound hu hq
  have hline : height Q.x v = Q.z := height_through_self _ _
  have hstrip := (ray_stays (C := ⟨a, height a v⟩) hu hq ha ht.le rfl).2
  change |height a v - s.ρ * a| ≤ s.τ at hstrip
  rw [abs_le] at hs hstrip
  rcases hw with ⟨h, hl, hr⟩ | ⟨h, hl, hr⟩
  · have hlt : w.slope < v.slope := by linarith
    have he : height t w = height t v := height_meetTime hlt.ne
    refine ⟨?_, ?_, he, fun y hy => .inl ⟨h, hl, ?_⟩⟩
    · by_contra! hta
      rcases hta.eq_or_lt with h' | h'
      · rw [h'] at he
        linarith
      · have : height a w < height a v := signed_later (d := .upper) h' hlt he.le
        linarith
    · by_contra! hqt
      rcases hqt.eq_or_lt with h' | h'
      · rw [← h'] at he
        linarith
      · have : height Q.x v < height Q.x w := signed_earlier (d := .upper) h' hlt he.ge
        linarith
    · exact signed_later (d := .upper) hy hlt he.le
  · have hlt : v.slope < w.slope := by linarith
    have he : height t w = height t v := height_meetTime hlt.ne'
    refine ⟨?_, ?_, he, fun y hy => .inr ⟨h, hl, ?_⟩⟩
    · by_contra! hta
      rcases hta.eq_or_lt with h' | h'
      · rw [h'] at he
        linarith
      · have : height a v < height a w := signed_later (d := .upper) h' hlt he.ge
        linarith
    · by_contra! hqt
      rcases hqt.eq_or_lt with h' | h'
      · rw [← h'] at he
        linarith
      · have : height Q.x w < height Q.x v := signed_earlier (d := .upper) h' hlt he.le
        linarith
    · exact signed_later (d := .upper) hy hlt he.ge

theorem step (hu : s.Source U) (hq : s.Region Q) (ha : 1 / 2 ≤ a)
    (ht : a < Q.x) (hw : ∀ w ∈ F, s.Pending a Q w) :
    ∃ (C : Point) (G : Finset Wire), a < C.x ∧ C.x < Q.x ∧ s.Region C ∧
      secant C Q = secant U C ∧ (F.Nonempty → G.card < F.card) ∧ G ⊆ F ∧
      (∀ w ∈ G, s.Pending a C w) ∧ (∀ w ∈ F, w ∈ G ∨ height C.x w = C.z) := by
  let v := through Q (secant U Q)
  have cut : ∃ t : ℚ, a < t ∧ t < Q.x ∧
      (∀ w ∈ F, meetTime w v ≤ t) ∧ (F.Nonempty → ∃ w ∈ F, meetTime w v = t) := by
    rcases F.eq_empty_or_nonempty with h | h
    · obtain ⟨t, h₁, h₂⟩ := exists_between ht
      exact ⟨t, h₁, h₂, by simp [h], by simp [h]⟩
    · obtain ⟨w, hw', hm⟩ := F.exists_max_image (fun w => meetTime w v) h
      have hh := next_time hu hq ha ht (hw w hw')
      exact ⟨meetTime w v, hh.1, hh.2.1, hm, fun _ => ⟨w, hw', rfl⟩⟩
  obtain ⟨t, hl, hr, hmax, hex⟩ := cut
  let C : Point := ⟨t, height t v⟩
  let G := F.filter fun w => meetTime w v < t
  have hc : s.Region C := ray_stays hu hq (ha.trans hl.le) hr.le rfl
  have hg : G ⊆ F := filter_subset _ _
  refine ⟨C, G, hl, hr, hc, ?_, ?_, hg, ?_, ?_⟩
  · exact (secant_eq (P := C) (Q := Q) (w := v) hr.ne rfl (height_through_self _ _)).trans
      (consistent hu hq hc rfl)
  · intro hn
    obtain ⟨w, hw', he⟩ := hex hn
    exact card_lt_card ⟨hg, fun h => (mem_filter.mp (h hw')).2.ne he⟩
  · intro w hw'
    exact (next_time hu hq ha ht (hw w (hg hw'))).2.2.2 t (mem_filter.mp hw').2
  · intro w hw'
    rcases (hmax _ hw').eq_or_lt with he | h
    · right
      change height t w = height t v
      rw [← he]
      exact (next_time hu hq ha ht (hw w hw')).2.2.1
    · exact .inl (mem_filter.mpr ⟨hw', h⟩)

structure Stops (s : Strip) (a : ℚ) (Q : Point) (U : ℕ → Point)
    (M : ℕ) (p : ℕ → Point) : Prop where
  last : p M = Q
  region : ∀ i ≤ M, s.Region (p i)
  left : ∀ i ≤ M, a < (p i).x
  increasing : ∀ i < M, (p i).x < (p (i + 1)).x
  ray : ∀ i < M, secant (p i) (p (i + 1)) = secant (U i) (p i)

theorem backwards {M : ℕ} {u : ℕ → Point} (hu : ∀ i < M, s.Source (u i))
    (hq : s.Region Q) (ha : 1 / 2 ≤ a) (ht : a < Q.x)
    (hw : ∀ w ∈ F, s.Pending a Q w) (hm : F.card ≤ M) :
    ∃ p, s.Stops a Q u M p ∧ ∀ w ∈ F, ∃ i < M, height (p i).x w = (p i).z := by
  induction M generalizing Q F with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    exact ⟨fun _ => Q, ⟨rfl, fun _ _ => hq, fun _ _ => ht,
      fun i hi => by omega, fun i hi => by omega⟩, by simp [he]⟩
  | succ M ih =>
    obtain ⟨C, G, hl, hr, hc, hs, hdec, hsub, hg, hex⟩ :=
      step (hu M (by omega)) hq ha ht hw
    have hgm : G.card ≤ M := by
      rcases F.eq_empty_or_nonempty with h | h
      · exact le_trans (card_le_card hsub) (by simp [h])
      · have := hdec h
        omega
    obtain ⟨p, hp, hall⟩ := ih (fun i hi => hu i (by omega)) hc hl hg hgm
    let r (i : ℕ) := if i ≤ M then p i else Q
    have he (i) (hi : i ≤ M) : r i = p i := by simp [r, hi]
    have hc' : r M = C := (he M le_rfl).trans hp.last
    have hq' : r (M + 1) = Q := by simp [r]
    refine ⟨r, ⟨hq', ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · rwa [hq']
      · rw [he i (by omega)]; exact hp.region i (by omega)
    · intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · rwa [hq']
      · rw [he i (by omega)]; exact hp.left i (by omega)
    · intro i hi
      by_cases h : i = M
      · rwa [h, hc', hq']
      · rw [he i (by omega), he (i+1) (by omega)]
        exact hp.increasing _ (by omega)
    · intro i hi
      by_cases h : i = M
      · rwa [h, hc', hq']
      · rw [he i (by omega), he (i+1) (by omega)]
        exact hp.ray _ (by omega)
    · intro w hw'
      rcases hex w hw' with h | h
      · obtain ⟨i, hi, hh⟩ := hall w h
        exact ⟨i, by omega, by rwa [he i hi.le]⟩
      · exact ⟨M, by omega, by rwa [hc']⟩
end Strip
end Unbalanced

-- Unbalanced.Order
namespace Unbalanced
open Finset

structure Layer (S : Finset Wire) (f : Wire → ℚ) (n : ℕ) (l h : ℚ) : Prop where
  ordered : l ≤ h
  bottom : ∀ w ∈ S, l ≤ f w
  width : n ≤ below S f h + incident S f h
  tie : ∀ z ≤ h, 2 ≤ incident S f z → z = h ∧ 2 * below S f z + incident S f z = 2 * n
variable {S T : Finset Wire} {n : ℕ} {l h z : ℚ} {w : Wire} {f : Wire → ℚ}

theorem count_union {P : Wire → Prop} [DecidablePred P] (hd : Disjoint S T) :
    ((S ∪ T).filter P).card = (S.filter P).card + (T.filter P).card := by
  rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

theorem below_zero (hb : ∀ w ∈ S, z ≤ f w) : below S f z = 0 := by
  unfold below
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun v hv => (hb v (mem_filter.mp hv).1).not_gt (mem_filter.mp hv).2

theorem incident_zero (hb : ∀ w ∈ S, z < f w) : incident S f z = 0 := by
  unfold incident
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun v hv => (hb v (mem_filter.mp hv).1).ne' (mem_filter.mp hv).2
namespace Layer

theorem single (w : Wire) (f : Wire → ℚ) : Layer {w} f 1 (f w) (f w) := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · simp
  · simp [below, incident, filter_singleton]
  · intro z _ hi
    have := card_filter_le {w} (fun p => f p = z)
    simp only [card_singleton] at this
    unfold incident at hi
    omega

theorem extend (a : Layer S f n l h) (ht : ∀ v ∈ T, h < f v) :
    Layer (S ∪ T) f n l h := by
  have he (P : Wire → Prop) [DecidablePred P] (hp : ∀ v, P v → f v ≤ h) :
      (S ∪ T).filter P = S.filter P := by
    ext v
    simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hv, hvp⟩ => ⟨hv.resolve_right (fun hm => (ht _ hm).not_ge (hp _ hvp)), hvp⟩,
      fun ⟨hv, hvp⟩ => ⟨.inl hv, hvp⟩⟩
  have hb (z) (hz : z ≤ h) : below (S ∪ T) f z = below S f z :=
    congrArg card (he _ fun _ h => le_trans (le_of_lt h) hz)
  have hi (z) (hz : z ≤ h) : incident (S ∪ T) f z = incident S f z :=
    congrArg card (he _ fun _ h => le_trans (le_of_eq h) hz)
  refine ⟨a.ordered, ?_, ?_, ?_⟩
  · intro v hv
    exact (mem_union.mp hv).elim (a.bottom v) fun hm => a.ordered.trans (ht v hm).le
  · rw [hb _ le_rfl, hi _ le_rfl]
    exact a.width
  · intro z hz
    rw [hb z hz, hi z hz]
    exact a.tie z hz

theorem add_root (a : Layer S f n l h) (hw : f w < l) :
    Layer (insert w S) f (n + 1) (f w) h := by
  have hn : w ∉ S := fun hm => hw.not_ge (a.bottom _ hm)
  have hb (z) (hz : f w < z) : below (insert w S) f z = below S f z + 1 := by
    unfold below
    rw [count_insert hn]
    simp [hz]
  have hi (z) (hz : f w < z) : incident (insert w S) f z = incident S f z := by
    unfold incident
    rw [count_insert hn]
    simp [hz.ne]
  have hh := hw.trans_le a.ordered
  refine ⟨hh.le, ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact le_rfl
    · exact (hw.trans_le (a.bottom _ hv)).le
  · rw [hb _ hh, hi _ hh]
    have := a.width
    omega
  · intro z hz htwo
    have hlt : f w < z := by
      by_contra! h
      have he : incident S f z = 0 :=
        incident_zero fun v hv => h.trans_lt (hw.trans_le (a.bottom _ hv))
      unfold incident at he htwo
      rw [count_insert hn, he] at htwo
      split at htwo <;> omega
    rw [hi _ hlt] at htwo
    obtain ⟨he, ht⟩ := a.tie z hz htwo
    rw [hb _ hlt, hi _ hlt]
    exact ⟨he, by omega⟩

theorem at_split (hb : ∀ w ∈ S, z ≤ f w) (hi : incident S f z = 2 * n) :
    Layer S f n z z := by
  have he := below_zero hb
  refine ⟨le_rfl, hb, by omega, ?_⟩
  intro y hy ht
  rcases hy.eq_or_lt with rfl | h
  · exact ⟨rfl, by omega⟩
  · have := incident_zero (S := S) (f := f) fun v hv => h.trans_le (hb v hv)
    omega
end Layer
namespace Dyadic
variable {d : Bend} {A B : Tip} {C : Point} {L R U : Tree} {u : Wire} {x : ℚ}

theorem order (t : Dyadic d n A B U) (hx : Inside A B x) :
    ∃ h : ℚ, Layer U.lines (fun v => d.sign (height x v)) n (d.sign (height x U.root)) h ∧
      ∀ v ∉ U.lines, U.Clears d A B v → h < d.sign (height x v) := by
  induction t with
  | @leaf A B u hf room ha hb =>
    refine ⟨_, Layer.single u _, ?_⟩
    intro v hv hc
    have hn : u ≠ v := fun h => hv (by simp [Tree.leaf, h])
    exact endpoint_test hx hf hn (by rw [ha]; exact hc.1) (by rw [hb]; exact hc.2.1)
  | @fork n A B C u L R hf ha hb hl hr ho ihl ihr =>
    obtain ⟨hn, hd⟩ := disjoint_fork hf ha hb hl hr ho
    have hu := root_lt_split hf ha hb hl hr (ho _ hl.root_mem _ hr.root_mem)
    have hC (v : Wire) (hc : (Tree.fork C u L R).Clears d A B v) :
        d.sign C.z < d.sign (height C.x v) := hc.2.2 _ (mem_insert_self _ _)
    rcases lt_trichotomy x C.x with h | rfl | h
    · have hx' : Inside A (.pt C) x := ⟨hx.1, h⟩
      obtain ⟨z, hL, he⟩ := ihl hx'
      have hR (v) (hv : v ∈ R.lines) : z < d.sign (height x v) :=
        he _ (disjoint_left.mp hd.symm hv) (hl.clear_left_half hr ho hv)
      have hr' : d.sign (height x u) < d.sign (height x L.root) := by
        apply endpoint_test hx' hl.finite
        · exact fun he => hn (he.symm ▸ mem_union_left _ hl.root_mem)
        · rw [ha, hl.start]
        · rw [hl.finish]
          exact hu.le
      refine ⟨z, (hL.extend hR).add_root hr', ?_⟩
      intro v hv hc
      exact he v (fun hm => hv (mem_insert_of_mem (mem_union_left _ hm)))
        ⟨hc.1, (hC v hc).le, fun P hp => hc.2.2 P (mem_insert_of_mem (mem_union_left _ hp))⟩
    · let f := fun v => d.sign (height C.x v)
      have hs (v) (hv : v ∈ L.lines ∪ R.lines) : d.sign C.z ≤ f v :=
        (mem_union.mp hv).elim (hl.at_tips.2.side _) (hr.at_tips.1.side _)
      have hi : incident (L.lines ∪ R.lines) f (d.sign C.z) = 2 * n := by
        have h₁ := hl.at_tips.2.count
        have h₂ := hr.at_tips.1.count
        unfold incident at *
        rw [count_union hd, two_mul]
        have he (v : Wire) : f v = d.sign C.z ↔ (Tip.pt C).eval v = (Tip.pt C).level :=
          Bend.sign_eq_sign
        rw [filter_congr (s := L.lines) (fun v _ => he v),
          filter_congr (s := R.lines) (fun v _ => he v), h₁, h₂]
      exact ⟨_, (Layer.at_split hs hi).add_root hu, fun v _ hc => hC v hc⟩
    · have hx' : Inside (.pt C) B x := ⟨h, hx.2⟩
      obtain ⟨z, hR, he⟩ := ihr hx'
      have hL (v) (hv : v ∈ L.lines) : z < d.sign (height x v) :=
        he _ (disjoint_left.mp hd hv) (hl.clear_right_half hr ho hv)
      have hl' : d.sign (height x u) < d.sign (height x R.root) := by
        apply endpoint_test hx' hr.finite
        · exact fun he => hn (he.symm ▸ mem_union_right _ hr.root_mem)
        · rw [hr.start]
          exact hu.le
        · rw [hb, hr.finish]
      have hU := (hR.extend hL).add_root hl'
      rw [union_comm] at hU
      refine ⟨z, hU, ?_⟩
      intro v hv hc
      exact he v (fun hm => hv (mem_insert_of_mem (mem_union_right _ hm)))
        ⟨(hC v hc).le, hc.2.1, fun P hp => hc.2.2 P (mem_insert_of_mem (mem_union_right _ hp))⟩
end Dyadic
end Unbalanced

-- Unbalanced.Block
namespace Unbalanced
open Finset

structure Block where
  A : Tip
  B : Tip
  d : Bend
  n : ℕ
  T : Tree
  shape : Dyadic d n A B T
namespace Block

def Width (F : Block) (k : ℕ) : Prop :=
  F.n = k ∨ (F.d = .lower ∧ F.n + 1 = k)

structure Protected (F : Block) (S : Finset Wire) : Prop where
  subset : F.T.lines ⊆ S
  side : ∀ w ∈ S, w ∉ F.T.lines →
    F.T.Clears .lower F.A F.B w ∨ F.T.Clears .upper F.A F.B w

def lows (F : Block) (S : Finset Wire) :=
  (S \ F.T.lines).filter fun w => F.A.eval w ≤ F.A.level ∧ F.B.eval w ≤ F.B.level

def rank (F : Block) (S : Finset Wire) :=
  (F.lows S).card + if F.d = .upper then 0 else F.T.lines.card - F.n

structure Covers (F : Block) (x l h : ℚ) : Prop where
  ordered : l ≤ h
  low : ∀ w ∉ F.T.lines, F.T.Clears .lower F.A F.B w → height x w < l
  high : ∀ w ∉ F.T.lines, F.T.Clears .upper F.A F.B w → h < height x w
variable {F : Block} {S : Finset Wire} {w : Wire} {k : ℕ} {x l h z : ℚ}

theorem mem_lows :
    w ∈ F.lows S ↔ w ∈ S ∧ w ∉ F.T.lines ∧
      F.A.eval w ≤ F.A.level ∧ F.B.eval w ≤ F.B.level := by
  simp [lows, and_assoc]

theorem low_or_high (hp : F.Protected S) (hw : w ∈ S) (hn : w ∉ F.T.lines) :
    (w ∈ F.lows S ∧ F.T.Clears .lower F.A F.B w) ∨
    (w ∉ F.lows S ∧ F.T.Clears .upper F.A F.B w) := by
  rcases hp.side w hw hn with hx | hx
  · exact .inl ⟨mem_lows.mpr ⟨hw, hn, neg_le_neg_iff.mp hx.1, neg_le_neg_iff.mp hx.2.1⟩, hx⟩
  refine .inr ⟨?_, hx⟩
  intro hl
  obtain ⟨_, _, ha, hb⟩ := mem_lows.mp hl
  have he : F.A.eval w = F.A.eval F.T.root := by
    rw [F.shape.start]; exact le_antisymm ha hx.1
  have he' : F.B.eval w = F.B.eval F.T.root := by
    rw [F.shape.finish]; exact le_antisymm hb hx.2.1
  obtain ⟨y, hy⟩ := F.shape.room
  have ne : w ≠ F.T.root := fun h => hn (h.symm ▸ F.shape.root_mem)
  have h₁ := endpoint_test (d := .upper) hy F.shape.finite ne (by rw [he]) (by rw [he'])
  exact h₁.not_ge (endpoint_test (d := .upper) hy F.shape.finite ne.symm
    (by rw [he]) (by rw [he'])).le

theorem Covers.counts (cov : F.Covers x l h) (hp : F.Protected S) (hl : l ≤ z) (hh : z ≤ h) :
    below S (height x) z = (F.lows S).card + below F.T.lines (height x) z ∧
    incident S (height x) z = incident F.T.lines (height x) z := by
  have hd : Disjoint (S \ F.T.lines) F.T.lines :=
    disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2
  have split : S \ F.T.lines ∪ F.T.lines = S := sdiff_union_of_subset hp.subset
  have hbelow : (S \ F.T.lines).filter (fun w => height x w < z) = F.lows S := by
    ext v
    rw [mem_filter]
    constructor
    · rintro ⟨hm, ht⟩
      obtain ⟨hv, hn⟩ := mem_sdiff.mp hm
      rcases low_or_high hp hv hn with ho | ho
      · exact ho.1
      · exact (ht.not_ge (hh.trans (cov.high v hn ho.2).le)).elim
    · intro hm
      obtain ⟨hv, hn, _⟩ := mem_lows.mp hm
      rcases low_or_high hp hv hn with ho | ho
      · exact ⟨mem_sdiff.mpr ⟨hv, hn⟩, (cov.low v hn ho.2).trans_le hl⟩
      · exact (ho.1 hm).elim
  have hinc : ((S \ F.T.lines).filter fun w => height x w = z) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hm, he⟩ := mem_filter.mp hv
    obtain ⟨hw, hn⟩ := mem_sdiff.mp hm
    rcases low_or_high hp hw hn with ho | ho
    · exact (cov.low v hn ho.2).not_ge (hl.trans_eq he.symm)
    · exact (cov.high v hn ho.2).not_ge (he.trans_le hh)
  constructor
  · unfold below
    conv_lhs => rw [← split, count_union hd, hbelow]
  · unfold incident
    conv_lhs => rw [← split, filter_union, hinc, empty_union]

private theorem lower_test (hx : Inside F.A F.B x) (hn : w ∉ F.T.lines)
    (hc : F.T.Clears .lower F.A F.B w) : height x w < height x F.T.root := by
  have ne : w ≠ F.T.root := fun h => hn (h.symm ▸ F.shape.root_mem)
  apply endpoint_test (d := .upper) hx F.shape.finite ne
  · rw [F.shape.start]; exact neg_le_neg_iff.mp hc.1
  · rw [F.shape.finish]; exact neg_le_neg_iff.mp hc.2.1

private theorem upper_test (hx : Inside F.A F.B x) (hn : w ∉ F.T.lines)
    (hc : F.T.Clears .upper F.A F.B w) : height x F.T.root < height x w := by
  have ne : F.T.root ≠ w := fun h => hn (h ▸ F.shape.root_mem)
  apply endpoint_test (d := .upper) hx F.shape.finite ne
  · rw [F.shape.start]; exact hc.1
  · rw [F.shape.finish]; exact hc.2.1

private theorem reflected_counts (T : Finset Wire) (f : Wire → ℚ) (z : ℚ) :
    below T (fun w => -f w) (-z) = above T f z ∧
    incident T (fun w => -f w) (-z) = incident T f z := by
  constructor
  · exact congrArg card (filter_congr fun _ _ => neg_lt_neg_iff)
  · exact congrArg card (filter_congr fun _ _ => neg_inj)

theorem slice_upper (hd : F.d = .upper) (hw : F.Width k) (hp : F.Protected S)
    (hx : Inside F.A F.B x) :
    ∃ l h : ℚ, F.Covers x l h ∧ Slice S k (F.rank S) x l h := by
  have hn : F.n = k := hw.resolve_right fun h => by simp [hd] at h
  obtain ⟨h, ha, he⟩ := F.shape.order hx
  rw [hd, hn] at ha
  rw [hd] at he
  change Layer F.T.lines (height x) k (height x F.T.root) h at ha
  let l := height x F.T.root
  have cov : F.Covers x l h := ⟨ha.ordered, fun _ => lower_test hx, he⟩
  refine ⟨l, h, cov, ?_⟩
  simp only [rank, hd, ↓reduceIte, Nat.add_zero]
  refine ⟨cov.ordered, ?_, ?_, ?_⟩
  · rw [(cov.counts hp le_rfl cov.ordered).1, below_zero (z := l) ha.bottom, Nat.add_zero]
  · obtain ⟨hb, hi⟩ := cov.counts hp cov.ordered le_rfl
    have hh := ha.width
    omega
  · intro z hl hh hi
    obtain ⟨hb, heq⟩ := cov.counts hp hl hh
    rw [heq] at hi
    have htie := (ha.tie z hh hi).2
    unfold centre
    omega

theorem slice_lower (hd : F.d = .lower) (hw : F.Width k) (hp : F.Protected S)
    (hx : Inside F.A F.B x) :
    ∃ l h : ℚ, F.Covers x l h ∧ Slice S k (F.rank S) x l h := by
  have hn : k ≤ F.n + 1 := by unfold Width at hw; omega
  obtain ⟨h, ha, he⟩ := F.shape.order hx
  simp only [hd, Bend.sign_lower] at ha he
  let r := height x F.T.root
  have cov : F.Covers x (-h) r := by
    refine ⟨neg_le.mp ha.ordered, ?_, fun _ => upper_test hx⟩
    exact fun w hn hc => lt_neg.mp (he w hn hc)
  refine ⟨-h, r, cov, ?_⟩
  simp only [rank, hd, reduceCtorEq, ↓reduceIte]
  refine ⟨cov.ordered, ?_, ?_, ?_⟩
  · have hb := (cov.counts hp le_rfl cov.ordered).1
    have hh := ha.width
    have hr := reflected_counts F.T.lines (height x) (-h)
    simp only [neg_neg] at hr
    have hs := counts_sum F.T.lines (height x) (-h)
    omega
  · obtain ⟨hb, hi⟩ := cov.counts hp cov.ordered le_rfl
    have hz : above F.T.lines (height x) r = 0 := by
      rw [← (reflected_counts _ _ _).1]
      exact below_zero ha.bottom
    have hs := counts_sum F.T.lines (height x) r
    have hw' := F.shape.width_pos
    have hc := F.shape.at_tips.1.count
    have hsize : F.n ≤ F.T.lines.card := hc ▸ card_filter_le _ _
    omega
  · intro z hl hh hi
    obtain ⟨hb, heq⟩ := cov.counts hp hl hh
    rw [heq] at hi
    obtain ⟨hr, ht⟩ := reflected_counts F.T.lines (height x) z
    have htie := (ha.tie (-z) (neg_le.mpr hl) (ht.ge.trans' hi)).2
    have hs := counts_sum F.T.lines (height x) z
    unfold centre
    omega

theorem slice (hw : F.Width k) (hp : F.Protected S) (hx : Inside F.A F.B x) :
    ∃ l h : ℚ, F.Covers x l h ∧ Slice S k (F.rank S) x l h := by
  cases hd : F.d
  · exact slice_upper hd hw hp hx
  · exact slice_lower hd hw hp hx
end Block
end Unbalanced

-- Unbalanced.Join
namespace Unbalanced.Block
open Finset
variable {F G : Block} {P : Point} {S : Finset Wire} {w : Wire} {k : ℕ}

theorem endpoint_rank (hp : F.Protected S) {A : Tip} (ha : A = F.A ∨ A = F.B) :
    F.rank S = below S A.eval A.level + incident (F.lows S) A.eval A.level := by
  have ht : Dyadic.AtTip F.d F.n A F.T :=
    ha.elim (fun h => h.symm ▸ F.shape.at_tips.1) (fun h => h.symm ▸ F.shape.at_tips.2)
  have hlo : below (S \ F.T.lines) A.eval A.level = below (F.lows S) A.eval A.level := by
    refine congrArg card ?_
    ext v
    simp only [mem_filter, mem_sdiff, mem_lows]
    constructor
    · rintro ⟨⟨hv, hn⟩, hlt⟩
      rcases low_or_high hp hv hn with h | h
      · exact ⟨mem_lows.mp h.1, hlt⟩
      · rcases ha with rfl | rfl
        · exact (hlt.not_ge h.2.1).elim
        · exact (hlt.not_ge h.2.2.1).elim
    · tauto
  have hhi : above (F.lows S) A.eval A.level = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨h, hgt⟩ := mem_filter.mp hv
    obtain ⟨_, _, h₁, h₂⟩ := mem_lows.mp h
    rcases ha with rfl | rfl
    · exact hgt.not_ge h₁
    · exact hgt.not_ge h₂
  have hn : below F.T.lines A.eval A.level =
      if F.d = .upper then 0 else F.T.lines.card - F.n := by
    rcases ht with ⟨hs, hc⟩
    cases hd : F.d
    · rw [hd] at hs
      exact below_zero hs
    · rw [hd] at hs
      have hh : above F.T.lines A.eval A.level = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hm, hv⟩ := mem_filter.mp hv
        exact hv.not_ge (neg_le_neg_iff.mp (hs v hm))
      have := counts_sum F.T.lines A.eval A.level
      simp only [reduceCtorEq, ↓reduceIte]
      omega
  have hd : Disjoint (S \ F.T.lines) F.T.lines :=
    disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2
  have hb : below S A.eval A.level =
      below (S \ F.T.lines) A.eval A.level + below F.T.lines A.eval A.level := by
    unfold below
    conv_lhs => rw [← sdiff_union_of_subset hp.subset, count_union hd]
  have := counts_sum (F.lows S) A.eval A.level
  unfold rank
  omega

theorem lows_at_finish (he : F.B = .pt P) (hw : w ∈ S) (hz : height P.x w = P.z) :
    w ∈ F.lows S ↔ w ∉ F.T.lines ∧ F.T.root.slope < w.slope := by
  have hr := F.shape.finish
  rw [he] at hr
  have heq : height P.x w = height P.x F.T.root := hz.trans hr.symm
  obtain ⟨x, hax, hxb⟩ := F.shape.room
  rw [he, Tip.after_pt] at hxb
  have ha := hax.mono hxb.le
  rw [mem_lows, he, Tip.eval_pt, Tip.level_pt]
  constructor
  · rintro ⟨_, hn, hl, _⟩
    have ne : w ≠ F.T.root := fun h => hn (h.symm ▸ F.shape.root_mem)
    refine ⟨hn, ?_⟩
    rcases (slope_ne_of_meet ne heq).lt_or_gt with h | h
    · have hlt : F.A.eval F.T.root < F.A.eval w := tip_earlier (d := .upper) ha h heq.ge
      rw [F.shape.start] at hlt
      exact (hlt.not_ge hl).elim
    · exact h
  · rintro ⟨hn, hs⟩
    have hlt : F.A.eval w < F.A.eval F.T.root := tip_earlier (d := .upper) ha hs heq.le
    rw [F.shape.start] at hlt
    exact ⟨hw, hn, hlt.le, hz.le⟩

theorem lows_at_start (he : F.A = .pt P) (hw : w ∈ S) (hz : height P.x w = P.z) :
    w ∈ F.lows S ↔ w ∉ F.T.lines ∧ w.slope < F.T.root.slope := by
  have hr := F.shape.start
  rw [he] at hr
  have heq : height P.x w = height P.x F.T.root := hz.trans hr.symm
  obtain ⟨x, hax, hxb⟩ := F.shape.room
  rw [he, Tip.before_pt] at hax
  have hb := hxb.mono hax.le
  rw [mem_lows, he, Tip.eval_pt, Tip.level_pt]
  constructor
  · rintro ⟨_, hn, _, hl⟩
    have ne : w ≠ F.T.root := fun h => hn (h.symm ▸ F.shape.root_mem)
    refine ⟨hn, ?_⟩
    rcases (slope_ne_of_meet ne heq).lt_or_gt with h | h
    · exact h
    · have hlt : F.B.eval F.T.root < F.B.eval w := tip_later (d := .upper) hb h heq.ge
      rw [F.shape.finish] at hlt
      exact (hlt.not_ge hl).elim
  · rintro ⟨hn, hs⟩
    have hlt : F.B.eval w < F.B.eval F.T.root := tip_later (d := .upper) hb hs heq.le
    rw [F.shape.finish] at hlt
    exact ⟨hw, hn, hz.le, hlt.le⟩

structure Join (F G : Block) (S : Finset Wire) (k : ℕ) (P : Point) : Prop where
  finish : F.B = .pt P
  start : G.A = .pt P
  width : F.d = .upper → G.n = k
  order : ∀ l ∈ F.T.lines, height P.x l = P.z →
    ∀ r ∈ G.T.lines, height P.x r = P.z → F.d.sign r.slope < F.d.sign l.slope
  transit : ∀ w ∈ S, height P.x w = P.z → w ∉ F.T.lines → w ∉ G.T.lines →
    (w.slope < F.T.root.slope ∧ w.slope < G.T.root.slope) ∨
    (F.T.root.slope < w.slope ∧ G.T.root.slope < w.slope)

private theorem incident_sum {T : Finset Wire} (ht : T ⊆ S) (P : Point) :
    incident T (height P.x) P.z =
      ∑ w ∈ S, if height P.x w = P.z ∧ w ∈ T then 1 else 0 := by
  rw [← card_filter]
  apply congrArg card
  ext v
  simp only [mem_filter]
  exact ⟨fun ⟨hv, hz⟩ => ⟨ht hv, hz, hv⟩, fun ⟨_, hz, hv⟩ => ⟨hv, hz⟩⟩

theorem Join.junction (j : Join F G S k P) (hw : F.Width k)
    (hf : F.Protected S) (hg : G.Protected S) :
    Junction S k (F.rank S) (G.rank S) P.x P.z := by
  have hl := endpoint_rank hf (.inr j.finish.symm)
  have hr := endpoint_rank hg (.inl j.start.symm)
  have hL := F.shape.at_tips.2.count
  have hR := G.shape.at_tips.1.count
  have hfl := F.shape.finish
  have hgr := G.shape.start
  rw [j.finish] at hL hfl
  rw [j.start] at hR hgr
  have hproj : (Tip.pt P).eval = height P.x := rfl
  simp only [hproj, Tip.level_pt] at hl hr hL hR hfl hgr
  have h₁ : F.lows S ⊆ S := fun _ h => (mem_lows.mp h).1
  have h₂ : G.lows S ⊆ S := fun _ h => (mem_lows.mp h).1
  have hdis : Disjoint F.T.lines (F.lows S) :=
    disjoint_left.mpr fun _ h h' => (mem_lows.mp h').2.1 h
  have hi : F.n + incident (F.lows S) (height P.x) P.z ≤ incident S (height P.x) P.z := by
    rw [← hL]
    unfold incident
    rw [← count_union hdis]
    exact card_le_card (filter_subset_filter _ (union_subset hf.subset h₁))
  have he : incident S (height P.x) P.z =
      incident (F.lows S) (height P.x) P.z + incident (G.lows S) (height P.x) P.z +
      if F.d = .upper then F.n + G.n else 0 := by
    rw [← hL, ← hR, incident_sum h₁ P, incident_sum h₂ P, incident_sum hf.subset P,
      incident_sum hg.subset P, incident_sum (Subset.refl S) P]
    have aux (w : Wire) (hm : w ∈ S) (hz : height P.x w = P.z) :
        (1 : ℕ) = (if w ∈ F.lows S then 1 else 0) + (if w ∈ G.lows S then 1 else 0) +
          if F.d = .upper then (if w ∈ F.T.lines then 1 else 0) +
            (if w ∈ G.T.lines then 1 else 0) else 0 := by
      simp only [lows_at_finish j.finish hm hz, lows_at_start j.start hm hz]
      by_cases hl' : w ∈ F.T.lines
      · have ho := j.order w hl' hz _ G.shape.root_mem hgr
        have hn : w ∉ G.T.lines := fun h => (j.order w hl' hz w h hz).false
        cases hd : F.d <;> simp [hd] at ho <;> simp [hl', hn, ho, ho.not_gt]
      by_cases hr' : w ∈ G.T.lines
      · have ho := j.order _ F.shape.root_mem hfl w hr' hz
        cases hd : F.d <;> simp [hd] at ho <;> simp [hl', hr', ho, ho.not_gt]
      rcases j.transit w hm hz hl' hr' with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        simp [h, h', h.not_gt, h'.not_gt, hl', hr']
    cases hd : F.d <;> simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero, ← sum_add_distrib] <;>
      refine sum_congr rfl fun w hm => ?_ <;>
      by_cases hz : height P.x w = P.z
    all_goals first | simp [hz]; done | simpa [hz, hm, hd] using aux w hm hz
  unfold Width at hw
  constructor
  · omega
  · omega
  · unfold centre
    split at he
    · rename_i hd
      have := j.width hd
      have hf' : F.n = k := hw.resolve_right fun h => by simp [hd] at h
      right; omega
    · left; omega
end Unbalanced.Block

-- Unbalanced.Span
namespace Unbalanced
open Finset

def Near (M : ℚ) (P Q : Point) := |Q.z - P.z| ≤ M * |Q.x - P.x|

def Band.Bounded (E : Band) (M : ℚ) (P : Point) (x : ℚ) :=
  |E.lo x - P.z| ≤ M * |x - P.x| ∧ |E.hi x - P.z| ≤ M * |x - P.x|
variable {S : Finset Wire} {E : Band} {F : Block} {M x : ℚ} {P Q C : Point}
  {a b c d k : ℕ} {A B : Tip}

theorem Near.symm (h : Near M P Q) : Near M Q P := by
  unfold Near at *
  rwa [abs_sub_comm Q.z, abs_sub_comm Q.x] at h

private theorem abs_join {p q z : ℚ} (h : p ≤ q ∧ q ≤ z ∨ z ≤ q ∧ q ≤ p) :
    |z - p| = |z - q| + |q - p| := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.trans h')), abs_of_nonneg (sub_nonneg.mpr h'),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.trans h')), abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h')]
    ring

theorem Near.join (hp : Near M P C) (hq : Near M C Q)
    (ht : P.x ≤ C.x ∧ C.x ≤ Q.x ∨ Q.x ≤ C.x ∧ C.x ≤ P.x) : Near M P Q := by
  unfold Near at *
  rw [abs_join ht, mul_add]
  exact (abs_sub_le Q.z C.z P.z).trans (add_le_add hq hp)

theorem Band.Bounded.extend (hc : E.Bounded M C x) (hp : Near M P C)
    (ht : P.x ≤ C.x ∧ C.x ≤ x ∨ x ≤ C.x ∧ C.x ≤ P.x) : E.Bounded M P x :=
  ⟨hp.join (Q := ⟨x, E.lo x⟩) hc.1 ht, hp.join (Q := ⟨x, E.hi x⟩) hc.2 ht⟩

private theorem bounds_of_sandwich {l h : ℚ} (ord : l ≤ h)
    (low : P.z - M * |x - P.x| < l) (high : h < P.z + M * |x - P.x|) :
    |l - P.z| ≤ M * |x - P.x| ∧ |h - P.z| ≤ M * |x - P.x| := by
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem Block.Covers.from_start {l h : ℚ} (cov : F.Covers x l h)
    (hs : ∀ w ∈ F.T.lines, |w.slope| < M) (ha : F.A = .pt P) (hx : P.x < x) :
    |l - P.z| ≤ M * |x - P.x| ∧ |h - P.z| ≤ M * |x - P.x| := by
  apply bounds_of_sandwich cov.ordered
  · have hh (w) (hw : w ∈ F.T.lines) : Bend.lower.sign w.slope <
        Bend.lower.sign (through P (-M)).slope := neg_lt_neg (abs_lt.mp (hs w hw)).1
    have hc := (F.shape.clear_from_left (v := through P (-M)) (d := .lower)
      (by simp [ha]) hh).1
    have := cov.low _ (fun h => (hh _ h).false) hc
    rw [height_through] at this
    rw [abs_of_pos (sub_pos.mpr hx)]
    linarith
  · have hh (w) (hw : w ∈ F.T.lines) : Bend.upper.sign w.slope <
        Bend.upper.sign (through P M).slope := (abs_lt.mp (hs w hw)).2
    have hc := (F.shape.clear_from_left (v := through P M) (d := .upper)
      (by simp [ha]) hh).1
    have := cov.high _ (fun h => (hh _ h).false) hc
    rwa [height_through, ← abs_of_pos (sub_pos.mpr hx)] at this

theorem Block.Covers.from_finish {l h : ℚ} (cov : F.Covers x l h)
    (hs : ∀ w ∈ F.T.lines, |w.slope| < M) (hb : F.B = .pt P) (hx : x < P.x) :
    |l - P.z| ≤ M * |x - P.x| ∧ |h - P.z| ≤ M * |x - P.x| := by
  apply bounds_of_sandwich cov.ordered
  · have hh (w) (hw : w ∈ F.T.lines) : Bend.lower.sign (through P M).slope <
        Bend.lower.sign w.slope := neg_lt_neg (abs_lt.mp (hs w hw)).2
    have hc := (F.shape.clear_from_right (v := through P M) (d := .lower)
      (by simp [hb]) hh).1
    have := cov.low _ (fun h => (hh _ h).false) hc
    rw [height_through] at this
    rw [abs_of_neg (sub_neg.mpr hx)]
    linarith
  · have hh (w) (hw : w ∈ F.T.lines) : Bend.upper.sign (through P (-M)).slope <
        Bend.upper.sign w.slope := (abs_lt.mp (hs w hw)).1
    have hc := (F.shape.clear_from_right (v := through P (-M)) (d := .upper)
      (by simp [hb]) hh).1
    have := cov.high _ (fun h => (hh _ h).false) hc
    rw [height_through] at this
    rw [abs_of_neg (sub_neg.mpr hx)]
    linarith

structure Span (S : Finset Wire) (k : ℕ) (M : ℚ) (A B : Tip) (a b : ℕ) : Prop where
  room : ∃ t, Inside A B t
  ends : ∀ P Q, A = .pt P → B = .pt Q → Near M P Q
  band : ∃ E : Band,
    (∀ t, Inside A B t → ∀ P, A = .pt P ∨ B = .pt P → E.Bounded M P t) ∧
    ∀ E' : Band,
      (∀ t, Inside A B t → E'.lo t = E.lo t ∧ E'.hi t = E.hi t) →
      (∀ P, A = .pt P ∨ B = .pt P → ∀ t, E'.Bounded M P t) →
      ∃ n, Trace S k E' {t | Inside A B t} a b n

theorem Block.span (hp : F.Protected S) (hw : F.Width k)
    (hs : ∀ w ∈ S, |w.slope| < M) : Span S k M F.A F.B (F.rank S) (F.rank S) := by
  have hm (w) (hw : w ∈ F.T.lines) := hs w (hp.subset hw)
  refine ⟨F.shape.room, ?_, ?_⟩
  · intro P Q ha hb
    have h₁ := F.shape.start
    have h₂ := F.shape.finish
    rw [ha] at h₁
    rw [hb] at h₂
    have he : Q.z - P.z = F.T.root.slope * (Q.x - P.x) := by
      rw [← show height Q.x F.T.root = Q.z from h₂, ← show height P.x F.T.root = P.z from h₁]
      unfold height
      ring
    unfold Near
    rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_right (hm _ F.shape.root_mem).le (abs_nonneg _)
  · choose! l h ht using (fun t (ht : Inside F.A F.B t) => slice hw hp ht)
    refine ⟨⟨l, h⟩, ?_, ?_⟩
    · intro t h' P he
      rcases he with ha | hb
      · have hb := h'.1
        rw [ha] at hb
        exact (ht t h').1.from_start hm ha hb
      · have ha := h'.2
        rw [hb] at ha
        exact (ht t h').1.from_finish hm hb ha
    · intro E' he _
      refine ⟨0, .block ?_⟩
      intro t ht'
      rw [(he t ht').1, (he t ht').2]
      exact (ht t ht').2

private theorem tip_position (hl : ∃ t, Inside A (.pt C) t) (hr : ∃ t, Inside (.pt C) B t) :
    Inside A B C.x := by
  obtain ⟨_, ha, hx⟩ := hl
  obtain ⟨_, hy, hb⟩ := hr
  exact ⟨ha.mono (Tip.after_pt.mp hx).le, hb.mono (Tip.before_pt.mp hy).le⟩

private theorem pin_middle (pos : Inside A B C.x)
    (left : ∀ P, A = .pt P → Near M P C) (right : ∀ Q, B = .pt Q → Near M C Q)
    (ext : ∀ P, A = .pt P ∨ B = .pt P → ∀ t, E.Bounded M P t)
    (mid : ∀ t, Inside A B t → E.Bounded M C t) : ∀ t, E.Bounded M C t := by
  intro t
  by_cases ha : A.Before t
  · by_cases hb : B.After t
    · exact mid t ⟨ha, hb⟩
    cases B with
    | left => exact pos.2.elim
    | pt P =>
      exact (ext P (.inr rfl) t).extend (right P rfl)
        (.inl ⟨(Tip.after_pt.mp pos.2).le, le_of_not_gt hb⟩)
    | right => exact (hb trivial).elim
  · cases A with
    | left => exact (ha trivial).elim
    | pt P =>
      exact (ext P (.inl rfl) t).extend (left P rfl).symm
        (.inr ⟨le_of_not_gt ha, (Tip.before_pt.mp pos.1).le⟩)
    | right => exact pos.1.elim

def Band.splice (L R : Band) (C : Point) : Band where
  lo t := if t < C.x then L.lo t else if C.x < t then R.lo t else C.z
  hi t := if t < C.x then L.hi t else if C.x < t then R.hi t else C.z

theorem Span.join (L : Span S k M A (.pt C) a b) (R : Span S k M (.pt C) B c d)
    (j : Junction S k b c C.x C.z) : Span S k M A B a d := by
  have pos := tip_position L.room R.room
  have left (P) (ha : A = .pt P) := L.ends P C ha rfl
  have right (P) (hb : B = .pt P) := R.ends C P rfl hb
  have le (P) (ha : A = .pt P) : P.x ≤ C.x :=
    (Tip.before_pt.mp (ha ▸ pos.1)).le
  have ge (Q) (hb : B = .pt Q) : C.x ≤ Q.x :=
    (Tip.after_pt.mp (hb ▸ pos.2)).le
  refine ⟨⟨C.x, pos⟩, fun P Q ha hb =>
    (left P ha).join (right Q hb) (.inl ⟨le P ha, ge Q hb⟩), ?_⟩
  obtain ⟨EL, hL, trL⟩ := L.band
  obtain ⟨ER, hR, trR⟩ := R.band
  let E := EL.splice ER C
  have el (t) (ht : t < C.x) : E.lo t = EL.lo t ∧ E.hi t = EL.hi t := by
    simp [E, Band.splice, ht]
  have er (t) (ht : C.x < t) : E.lo t = ER.lo t ∧ E.hi t = ER.hi t := by
    simp [E, Band.splice, ht, ht.not_gt]
  have leftBound (t) (ht : Inside A B t) (h : t < C.x)
      (P) (hp : A = .pt P ∨ Tip.pt C = .pt P) : E.Bounded M P t := by
    unfold Band.Bounded
    rw [(el t h).1, (el t h).2]
    exact hL t ⟨ht.1, h⟩ P hp
  have rightBound (t) (ht : Inside A B t) (h : C.x < t)
      (P) (hp : Tip.pt C = .pt P ∨ B = .pt P) : E.Bounded M P t := by
    unfold Band.Bounded
    rw [(er t h).1, (er t h).2]
    exact hR t ⟨h, ht.2⟩ P hp
  have atC (t) (ht : Inside A B t) : E.Bounded M C t := by
    rcases lt_trichotomy t C.x with h | h | h
    · exact leftBound t ht h C (.inr rfl)
    · simp [E, Band.splice, Band.Bounded, h]
    · exact rightBound t ht h C (.inl rfl)
  refine ⟨E, ?_, ?_⟩
  · intro t ht P hp
    rcases hp with ha | hb
    · rcases lt_or_ge t C.x with h | h
      · exact leftBound t ht h P (.inl ha)
      · exact (atC t ht).extend (left P ha) (.inl ⟨le P ha, h⟩)
    · rcases lt_or_ge C.x t with h | h
      · exact rightBound t ht h P (.inr hb)
      · exact (atC t ht).extend (right P hb).symm (.inr ⟨h, ge P hb⟩)
  · intro E' he ext
    have bound : ∀ t, E'.Bounded M C t := by
      apply pin_middle pos left right ext
      intro t ht
      unfold Band.Bounded
      rw [(he t ht).1, (he t ht).2]
      exact atC t ht
    have hC (P : Point) (heq : Tip.pt C = .pt P) (t : ℚ) : E'.Bounded M P t := by
      have hh := Tip.pt.inj heq
      subst P
      exact bound t
    obtain ⟨i, ti⟩ := trL E' (by
      intro t ht
      have h := Tip.after_pt.mp ht.2
      have he' := he t ⟨ht.1, pos.2.mono h.le⟩
      exact ⟨he'.1.trans (el _ h).1, he'.2.trans (el _ h).2⟩)
      (fun P hp => hp.elim (fun h => ext P (.inl h)) (hC P))
    obtain ⟨j', tj⟩ := trR E' (by
      intro t ht
      have h := Tip.before_pt.mp ht.1
      have he' := he t ⟨pos.1.mono h.le, ht.2⟩
      exact ⟨he'.1.trans (er _ h).1, he'.2.trans (er _ h).2⟩)
      (fun P hp => hp.elim (hC P) (fun h => ext P (.inr h)))
    have e₁ : {y : ℚ | Inside A B y ∧ y < C.x} = {y | Inside A (.pt C) y} := by
      ext t
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, pos.2.mono (Tip.after_pt.mp h.2).le⟩, h.2⟩⟩
    have e₂ : {y : ℚ | Inside A B y ∧ C.x < y} = {y | Inside (.pt C) B y} := by
      ext t
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨pos.1.mono (Tip.before_pt.mp h.1).le, h.2⟩, h.1⟩⟩
    rw [← e₁] at ti
    rw [← e₂] at tj
    exact ⟨_, Trace.join (D := {t | Inside A B t}) pos ⟨M, bound⟩ j ti tj⟩
end Unbalanced

-- Unbalanced.Run
namespace Unbalanced
open Finset Filter

inductive Run (S : Finset Wire) (k : ℕ) : Block → Block → Prop
  | single {F : Block} (w : F.Width k) (p : F.Protected S) : Run S k F F
  | join {F L R G : Block} {P : Point} (left : Run S k F L) (right : Run S k R G)
      (j : L.Join R S k P) : Run S k F G

structure ParallelEnds (S : Finset Wire) (s : ℚ) (F G : Block) : Prop where
  start : F.A = .left s
  finish : G.B = .right s
  first : F.d = .upper
  last : G.d = .upper
  only : ∀ w ∈ S, w.slope = s → w ∈ F.T.lines ∨ w ∈ G.T.lines
  order : ∀ u ∈ F.T.lines, u.slope = s → ∀ v ∈ G.T.lines, v.slope = s →
    u.intercept < v.intercept
variable {F L R G : Block} {S : Finset Wire} {s M : ℚ} {k : ℕ}

theorem Run.first (r : Run S k F G) : F.Width k ∧ F.Protected S := by
  induction r with
  | single h p => exact ⟨h, p⟩
  | join _ _ _ ih _ => exact ih

theorem Run.last (r : Run S k F G) : G.Width k ∧ G.Protected S := by
  induction r with
  | single h p => exact ⟨h, p⟩
  | join _ _ _ _ ih => exact ih

theorem Run.span (r : Run S k F G) (hs : ∀ w ∈ S, |w.slope| < M) :
    Span S k M F.A G.B (F.rank S) (G.rank S) := by
  induction r with
  | single hw hp => exact Block.span hp hw hs
  | join left right j ihl ihr =>
    rw [j.finish] at ihl
    rw [j.start] at ihr
    exact ihl.join ihr (j.junction left.last.1 left.last.2 right.first.2)

private lemma first_rank (e : ParallelEnds S s F G) (p : F.Protected S) :
    F.rank S = above S Wire.slope s := by
  have h := Block.endpoint_rank p (.inl e.start.symm)
  have he : below S (Tip.left s).eval (Tip.left s).level = above S Wire.slope s :=
    congrArg card (filter_congr fun _ _ => neg_lt_neg_iff)
  have hz : incident (F.lows S) (Tip.left s).eval (Tip.left s).level = 0 := by
    obtain ⟨P, hp⟩ := F.shape.finite
    have hb := hp.resolve_left (by simp [e.start])
    have hs := F.shape.start
    have hF := F.shape.finish
    rw [e.start, Tip.eval, Tip.level, neg_inj] at hs
    rw [hb] at hF
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨hl, hw⟩ := mem_filter.mp hw
    obtain ⟨hwS, hn, _, hB⟩ := Block.mem_lows.mp hl
    have hw' : w.slope = s := neg_injective hw
    have hI := e.order _ F.shape.root_mem hs w ((e.only w hwS hw').resolve_left hn) hw'
    rw [hb, ← hF] at hB
    simp only [Tip.eval_pt, height, hs, hw', add_le_add_iff_left] at hB
    exact hI.not_ge hB
  rwa [he, hz, Nat.add_zero] at h

private lemma last_rank (e : ParallelEnds S s F G) (p : G.Protected S) (hF : F.Protected S)
    (hw : F.n = k) : G.rank S = below S Wire.slope s + k := by
  have h := Block.endpoint_rank p (.inr e.finish.symm)
  have hc := F.shape.at_tips.1.count
  rw [e.start, hw] at hc
  suffices he : incident (G.lows S) (Tip.right s).eval (Tip.right s).level =
      incident F.T.lines (Tip.left s).eval (Tip.left s).level by
    rw [he, hc] at h
    exact h
  obtain ⟨P, hp⟩ := G.shape.finite
  have ha := hp.resolve_right (by simp [e.finish])
  have hs : G.T.root.slope = s := by
    have hh := G.shape.finish
    rw [e.finish] at hh
    exact hh
  have hG := G.shape.start
  rw [ha] at hG
  refine congrArg card ?_
  ext w
  rw [mem_filter, mem_filter]
  simp only [Tip.eval, Tip.level, neg_inj]
  constructor
  · rintro ⟨hl, he⟩
    obtain ⟨hm, hn, _⟩ := Block.mem_lows.mp hl
    exact ⟨(e.only _ hm he).resolve_right hn, he⟩
  · rintro ⟨hm, he⟩
    have hI := e.order _ hm he _ G.shape.root_mem hs
    refine ⟨Block.mem_lows.mpr ⟨hF.subset hm,
      fun hn => (e.order _ hm he _ hn he).false, ?_, ?_⟩, he⟩
    · rw [ha, ← hG]
      simp only [Tip.eval_pt, height, hs, he, add_le_add_iff_left]
      exact hI.le
    · rw [e.finish]
      exact he.le

theorem ParallelEnds.ends (e : ParallelEnds S s F G) (r : Run S k F G) :
    Ends S k s (F.rank S) (G.rank S) := by
  obtain ⟨hw, hp⟩ := r.first
  obtain ⟨hw', hp'⟩ := r.last
  have hn := hw.resolve_right fun h => by simp [e.first] at h
  have hn' := hw'.resolve_right fun h => by simp [e.last] at h
  refine ⟨first_rank e hp, last_rank e hp' hp hn, ?_⟩
  let L := F.T.lines.filter (fun w => w.slope = s)
  let R := G.T.lines.filter (fun w => w.slope = s)
  have hl : L.card = k := by
    have hc := F.shape.at_tips.1.count
    rw [e.start, hn] at hc
    exact (congrArg card (filter_congr fun _ _ => neg_inj.symm)).trans hc
  have hr : R.card = k := by
    have hc := G.shape.at_tips.2.count
    rw [e.finish, hn'] at hc
    exact hc
  have hd : Disjoint L R := by
    refine disjoint_left.mpr fun w hl hr => ?_
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hl
    exact (e.order w h₁ h₂ w (mem_filter.mp hr).1 h₂).false
  have he : S.filter (fun w => w.slope = s) = L ∪ R := by
    ext w
    simp only [L, R, mem_filter, mem_union]
    exact ⟨fun ⟨hm, hs⟩ => (e.only w hm hs).imp (fun h => ⟨h, hs⟩) (fun h => ⟨h, hs⟩),
      fun h => h.elim (fun h => ⟨hp.subset h.1, h.2⟩) (fun h => ⟨hp'.subset h.1, h.2⟩)⟩
  unfold incident
  rw [he, card_union_of_disjoint hd, hl, hr, two_mul]

theorem Run.drawing (r : Run S k F G) (e : ParallelEnds S s F G) :
    HasDrawing k S.card := by
  have ev : ∀ᶠ M : ℚ in atTop, ∀ w ∈ S, |w.slope| < M :=
    (eventually_all_finset S).mpr fun _ _ => eventually_gt_atTop _
  obtain ⟨M, hM⟩ := ev.exists
  obtain ⟨E, _, build⟩ := (r.span hM).band
  obtain ⟨n, tr⟩ := build E (fun _ _ => ⟨rfl, rfl⟩) (by simp [e.start, e.finish])
  have he : {t | Inside F.A G.B t} = Set.univ := by
    ext x
    rw [e.start, e.finish]
    exact iff_of_true ⟨trivial, trivial⟩ (Set.mem_univ x)
  rw [he] at tr
  exact ⟨S, E, s, _, _, n, le_rfl, tr, e.ends r⟩
end Unbalanced

-- Unbalanced.Chain
namespace Unbalanced
open Finset

inductive Chain where
  | one (F : Block)
  | cat (L : Chain) (C : Point) (R : Chain)
namespace Chain

def first : Chain → Block
  | one F => F
  | cat L _ _ => L.first

def last : Chain → Block
  | one F => F
  | cat _ _ R => R.last

def start (T : Chain) := T.first.A

def finish (T : Chain) := T.last.B

def lines : Chain → Finset Wire
  | one F => F.T.lines
  | cat L _ R => L.lines ∪ R.lines

def inner : Chain → Finset Point
  | one F => F.T.inner
  | cat L C R => insert C (L.inner ∪ R.inner)

def joints : Chain → Finset Point
  | one _ => ∅
  | cat L C R => insert C (L.joints ∪ R.joints)

def Allowed (L R : Chain) (C : Point) (w : Wire) : Prop :=
  height C.x w = C.z → w ∉ L.last.T.lines → w ∉ R.first.T.lines →
    (w.slope < L.last.T.root.slope ∧ w.slope < R.first.T.root.slope) ∨
    (L.last.T.root.slope < w.slope ∧ R.first.T.root.slope < w.slope)

def Admits : Chain → Wire → Prop
  | one F, w => w ∈ F.T.lines ∨ F.T.Clears .lower F.A F.B w ∨ F.T.Clears .upper F.A F.B w
  | cat L C R, w => L.Admits w ∧ R.Admits w ∧ Allowed L R C w

def Fits : Chain → ℕ → Prop
  | one F, k => F.Width k
  | cat L C R, k => L.Fits k ∧ R.Fits k ∧ L.finish = .pt C ∧ R.start = .pt C ∧
    (L.last.d = .upper → R.first.n = k) ∧
    ∀ l ∈ L.last.T.lines, height C.x l = C.z →
      ∀ r ∈ R.first.T.lines, height C.x r = C.z →
        L.last.d.sign r.slope < L.last.d.sign l.slope

inductive Curved (d : Bend) : Chain → Prop
  | one {F : Block} (bend : F.d = d) : Curved d (.one F)
  | cat {L R : Chain} {C : Point} (left : Curved d L) (right : Curved d R)
      (finish : L.finish = .pt C) (start : R.start = .pt C)
      (order : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope) :
      Curved d (.cat L C R)

def Widths : Chain → ℕ → Prop
  | one F, k => F.Width k
  | cat L _ R, k => L.Widths k ∧ R.Widths k

def Clears (T : Chain) (d : Bend) (w : Wire) : Prop :=
  d.sign T.start.level ≤ d.sign (T.start.eval w) ∧
  d.sign T.finish.level ≤ d.sign (T.finish.eval w) ∧
  ∀ C ∈ T.inner, d.sign C.z < d.sign (height C.x w)
variable {T L R : Chain} {d : Bend} {w : Wire} {P C : Point} {S : Finset Wire} {k : ℕ}

theorem first_subset (T : Chain) : T.first.T.lines ⊆ T.lines := by
  induction T with
  | one => exact Subset.refl _
  | cat _ _ _ hl _ => exact hl.trans subset_union_left

theorem last_subset (T : Chain) : T.last.T.lines ⊆ T.lines := by
  induction T with
  | one => exact Subset.refl _
  | cat _ _ _ _ hr => exact hr.trans subset_union_right

theorem first_root (T : Chain) : T.first.T.root ∈ T.lines := T.first_subset T.first.shape.root_mem

theorem last_root (T : Chain) : T.last.T.root ∈ T.lines := T.last_subset T.last.shape.root_mem

theorem joint_inner (T : Chain) : T.joints ⊆ T.inner := by
  induction T with
  | one => exact empty_subset _
  | cat _ _ _ hl hr => exact insert_subset_insert _ (union_subset_union hl hr)

theorem run (ht : T.Fits k) (hm : T.lines ⊆ S) (ha : ∀ w ∈ S, T.Admits w) :
    Run S k T.first T.last := by
  induction T with
  | one F =>
    exact .single ht ⟨hm, fun w hw hn => Or.resolve_left (ha w hw) hn⟩
  | cat L C R ihl ihr =>
    obtain ⟨hl, hr, h₁, h₂, hw, ho⟩ := ht
    exact .join (ihl hl (subset_union_left.trans hm) fun w hw => (ha w hw).1)
      (ihr hr (subset_union_right.trans hm) fun w hw => (ha w hw).2.1)
      (P := C) ⟨h₁, h₂, hw, ho, fun w hw => (ha w hw).2.2⟩

theorem Curved.first_bend (h : T.Curved d) : T.first.d = d := by
  induction h with
  | one h => exact h
  | cat _ _ _ _ _ hl _ => exact hl

theorem Curved.last_bend (h : T.Curved d) : T.last.d = d := by
  induction h with
  | one h => exact h
  | cat _ _ _ _ _ _ hr => exact hr

theorem Widths.first_width (h : T.Widths k) : T.first.Width k := by
  induction T with
  | one => exact h
  | cat _ _ _ hl _ => exact hl h.1

theorem Curved.fits (h : T.Curved d) (hw : T.Widths k) : T.Fits k := by
  induction h with
  | one => exact hw
  | @cat L R C hl hr he hs ho ihl ihr =>
    refine ⟨ihl hw.1, ihr hw.2, he, hs, ?_, ?_⟩
    · intro hd
      have hh := hr.first_bend.trans (hl.last_bend.symm.trans hd)
      exact (Widths.first_width hw.2).resolve_right (fun h => by simp [hh] at h)
    · intro l h₁ _ r h₂ _
      rw [hl.last_bend]
      exact ho l (L.last_subset h₁) r (R.first_subset h₂)

theorem Fits.room (h : T.Fits k) : ∃ t, Inside T.start T.finish t := by
  induction T with
  | one F => exact F.shape.room
  | cat L C R hl hr =>
    obtain ⟨h₁, h₂, he, hs, _⟩ := h
    obtain ⟨x, ha, hx⟩ := hl h₁
    obtain ⟨y, hy, hb⟩ := hr h₂
    rw [he, Tip.after_pt] at hx
    rw [hs, Tip.before_pt] at hy
    exact ⟨C.x, ha.mono hx.le, hb.mono hy.le⟩

theorem Fits.inner_inside (h : T.Fits k) (hp : P ∈ T.inner) : Inside T.start T.finish P.x := by
  induction T with
  | one F => exact F.shape.inner_inside _ hp
  | cat L C R hl hr =>
    obtain ⟨h₁, h₂, he, hs, _⟩ := h
    obtain ⟨_, ha, hx⟩ := Fits.room h₁
    obtain ⟨_, hy, hb⟩ := Fits.room h₂
    rw [he, Tip.after_pt] at hx
    rw [hs, Tip.before_pt] at hy
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨ha.mono hx.le, hb.mono hy.le⟩
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hA, hB⟩ := hl h₁ hp
      rw [he, Tip.after_pt] at hB
      exact ⟨hA, hb.mono (hB.trans hy).le⟩
    · obtain ⟨hA, hB⟩ := hr h₂ hp
      rw [hs, Tip.before_pt] at hA
      exact ⟨ha.mono (hx.trans hA).le, hB⟩

theorem Clears.admits (h : T.Clears d w) (hf : T.Fits k) : T.Admits w := by
  induction T with
  | one F =>
    cases d
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  | cat L C R hl hr =>
    obtain ⟨h₁, h₂, he, hs, _⟩ := hf
    have hc := h.2.2 C (mem_insert_self _ _)
    refine ⟨hl ⟨h.1, ?_, fun _ hp => h.2.2 _ (mem_insert_of_mem (mem_union_left _ hp))⟩ h₁,
      hr ⟨?_, h.2.1, fun _ hp => h.2.2 _ (mem_insert_of_mem (mem_union_right _ hp))⟩ h₂, ?_⟩
    · rw [he]; exact hc.le
    · rw [hs]; exact hc.le
    · exact fun hz => (hc.ne (congrArg d.sign hz.symm)).elim

theorem Clears.cat
    (hl : L.Clears d w) (hr : R.Clears d w)
    (hc : d.sign C.z < d.sign (height C.x w)) : (cat L C R).Clears d w := by
  refine ⟨hl.1, hr.2.1, ?_⟩
  intro P hp
  rcases mem_insert.mp hp with rfl | hp
  · exact hc
  exact (mem_union.mp hp).elim (hl.2.2 P) (hr.2.2 P)

theorem Fits.clear_from_left (h : T.Fits k)
    (ha : d.sign T.start.level ≤ d.sign (T.start.eval w))
    (hs : ∀ u ∈ T.lines, d.sign u.slope < d.sign w.slope) :
    T.Clears d w ∧ d.sign T.finish.level < d.sign (T.finish.eval w) := by
  induction T with
  | one F => exact F.shape.clear_from_left ha hs
  | cat L C R ihl ihr =>
    obtain ⟨hl, hr, he, hj, _⟩ := h
    obtain ⟨hL, hc⟩ := ihl hl ha fun v hv => hs v (mem_union_left _ hv)
    rw [he] at hc
    obtain ⟨hR, hB⟩ := ihr hr (by rw [hj]; exact hc.le) fun v hv => hs v (mem_union_right _ hv)
    exact ⟨Clears.cat hL hR hc, hB⟩

theorem Fits.clear_from_right (h : T.Fits k)
    (hb : d.sign T.finish.level ≤ d.sign (T.finish.eval w))
    (hs : ∀ u ∈ T.lines, d.sign w.slope < d.sign u.slope) :
    T.Clears d w ∧ d.sign T.start.level < d.sign (T.start.eval w) := by
  induction T with
  | one F => exact F.shape.clear_from_right hb hs
  | cat L C R ihl ihr =>
    obtain ⟨hl, hr, he, hj, _⟩ := h
    obtain ⟨hR, hc⟩ := ihr hr hb fun v hv => hs v (mem_union_right _ hv)
    rw [hj] at hc
    obtain ⟨hL, hA⟩ := ihl hl (by rw [he]; exact hc.le) fun v hv => hs v (mem_union_left _ hv)
    exact ⟨Clears.cat hL hR hc, hA⟩

theorem Curved.tip_signs (h : T.Curved d) (hw : T.Widths k) (hm : w ∈ T.lines) :
    d.sign T.start.level ≤ d.sign (T.start.eval w) ∧
    d.sign T.finish.level ≤ d.sign (T.finish.eval w) := by
  induction h with
  | @one F hd =>
    subst d
    exact ⟨F.shape.at_tips.1.side _ hm, F.shape.at_tips.2.side _ hm⟩
  | @cat L R C hl hr he hs ho ihl ihr =>
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨ha, hc⟩ := ihl hw.1 hm
      rw [he] at hc
      exact ⟨ha, ((hr.fits hw.2).clear_from_left (by rw [hs]; exact hc) (ho w hm)).2.le⟩
    · obtain ⟨hc, hb⟩ := ihr hw.2 hm
      rw [hs] at hc
      exact ⟨((hl.fits hw.1).clear_from_right (by rw [he]; exact hc)
        (fun v hv => ho v hv w hm)).2.le, hb⟩

theorem Curved.extreme (h : T.Curved d) (hw : T.Widths k) (hm : w ∈ T.lines) :
    (T.start.eval w = T.start.level → w ∈ T.first.T.lines) ∧
    (T.finish.eval w = T.finish.level → w ∈ T.last.T.lines) := by
  induction h with
  | one => exact ⟨fun _ => hm, fun _ => hm⟩
  | @cat L R C hl hr he hs ho ihl ihr =>
    rcases mem_union.mp hm with hm | hm
    · have hC := (hl.tip_signs hw.1 hm).2
      rw [he] at hC
      have hh := (hr.fits hw.2).clear_from_left (d := d) (w := w)
        (by rw [hs]; exact hC) (ho w hm)
      exact ⟨(ihl hw.1 hm).1, fun h => (hh.2.ne (congrArg d.sign h.symm)).elim⟩
    · have hC := (hr.tip_signs hw.2 hm).1
      rw [hs] at hC
      have hh := (hl.fits hw.1).clear_from_right (d := d) (w := w)
        (by rw [he]; exact hC) (fun v hv => ho v hv w hm)
      exact ⟨fun h => (hh.2.ne (congrArg d.sign h.symm)).elim, (ihr hw.2 hm).2⟩

theorem Curved.admits (h : T.Curved d) (hw : T.Widths k) (hm : w ∈ T.lines) :
    T.Admits w := by
  induction h with
  | one => exact .inl hm
  | @cat L R C hl hr he hs ho ihl ihr =>
    rcases mem_union.mp hm with hm | hm
    · have hC := (hl.tip_signs hw.1 hm).2
      rw [he] at hC
      have hh := (hr.fits hw.2).clear_from_left (d := d) (w := w)
        (by rw [hs]; exact hC) (ho w hm)
      refine ⟨ihl hw.1 hm, hh.1.admits (hr.fits hw.2), ?_⟩
      intro hz hn _
      exact (hn ((hl.extreme hw.1 hm).2 (by rw [he]; exact hz))).elim
    · have hC := (hr.tip_signs hw.2 hm).1
      rw [hs] at hC
      have hh := (hl.fits hw.1).clear_from_right (d := d) (w := w)
        (by rw [he]; exact hC) (fun v hv => ho v hv w hm)
      refine ⟨hh.1.admits (hl.fits hw.1), ihr hw.2 hm, ?_⟩
      intro hz _ hn
      exact (hn ((hr.extreme hw.2 hm).1 (by rw [hs]; exact hz))).elim

theorem Fits.crossing (h : T.Fits k) (hm : C ∈ T.joints) (hc : height C.x w = C.z)
    (ho : ∀ u ∈ T.lines, d.sign u.slope < d.sign w.slope) :
    T.Admits w ∧ d.sign (T.start.eval w) < d.sign T.start.level ∧
      d.sign T.finish.level < d.sign (T.finish.eval w) := by
  let e := match d with | .upper => Bend.lower | .lower => Bend.upper
  have he (z) : e.sign z = -d.sign z := by cases d <;> simp [e]
  have rev (u) (hu : u ∈ T.lines) : e.sign w.slope < e.sign u.slope := by
    rw [he, he]; exact neg_lt_neg (ho _ hu)
  clear_value e
  induction T with
  | one => exact (notMem_empty _ hm).elim
  | cat L P R ihl ihr =>
    obtain ⟨hl, hr, h₁, h₂, _⟩ := h
    have ha : Allowed L R P w := by
      intro _ _ _
      have hL := ho _ (mem_union_left R.lines L.last_root)
      have hR := ho _ (mem_union_right L.lines R.first_root)
      cases d <;> simp only [Bend.sign_upper, Bend.sign_lower, neg_lt_neg_iff] at hL hR
      · exact .inr ⟨hL, hR⟩
      · exact .inl ⟨hL, hR⟩
    have hL (hm : d.sign (L.finish.eval w) ≤ d.sign L.finish.level) :
        L.Admits w ∧ d.sign (L.start.eval w) < d.sign L.start.level := by
      have hh := hl.clear_from_right (d := e) (w := w)
        (by rw [he, he]; exact neg_le_neg hm) (fun u hu => rev u (mem_union_left _ hu))
      exact ⟨hh.1.admits hl, by simpa only [he, neg_lt_neg_iff] using hh.2⟩
    have hR (hm : d.sign R.start.level ≤ d.sign (R.start.eval w)) :
        R.Admits w ∧ d.sign R.finish.level < d.sign (R.finish.eval w) := by
      have hh := hr.clear_from_left hm (fun u hu => ho u (mem_union_right _ hu))
      exact ⟨hh.1.admits hr, hh.2⟩
    rcases mem_insert.mp hm with rfl | hm
    · obtain ⟨hL, hA⟩ := hL (by simp [h₁, hc])
      obtain ⟨hR, hB⟩ := hR (by simp [h₂, hc])
      exact ⟨⟨hL, hR, ha⟩, hA, hB⟩
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨hL, hA, hP⟩ := ihl hl hm (fun u hu => ho u (mem_union_left _ hu))
        (fun u hu => rev u (mem_union_left _ hu))
      rw [h₁] at hP
      obtain ⟨hR, hB⟩ := hR (by rw [h₂]; exact hP.le)
      exact ⟨⟨hL, hR, ha⟩, hA, hB⟩
    · obtain ⟨hR, hP, hB⟩ := ihr hr hm (fun u hu => ho u (mem_union_right _ hu))
        (fun u hu => rev u (mem_union_right _ hu))
      rw [h₂] at hP
      obtain ⟨hL, hA⟩ := hL (by rw [h₁]; exact hP.le)
      exact ⟨⟨hL, hR, ha⟩, hA, hB⟩

theorem Curved.disjoint {C : Point} (h : Curved d (.cat L C R)) :
    Disjoint L.lines R.lines := by
  cases h with
  | cat _ _ _ _ ho => exact disjoint_left.mpr fun w hw hr => (ho w hw w hr).false
end Chain
end Unbalanced

-- Unbalanced.Narrow
namespace Unbalanced
open Finset

structure Row (d : Bend) (D : Point → Prop) (f : Aim) (i n k M : ℕ)
    (p : ℕ → Point) (T : Chain) : Prop where
  start : T.start = .pt (p 0)
  finish : T.finish = .pt (p M)
  curved : T.Curved d
  widths : T.Widths k
  joints : ∀ r, 0 < r → r < M → p r ∈ T.joints
  inside : ∀ P ∈ T.inner, D P
  tags : Assigned D f i (i + M * chords n) T.lines
  slopes : ∀ w ∈ T.lines,
    d.sign (f (i + M * chords n - 1) (p M)) ≤ d.sign w.slope ∧
    d.sign w.slope ≤ d.sign (f i (p 0))
  card : T.lines.card = M * chords n
variable {d : Bend} {D : Point → Prop} {f : Aim} {i n k M : ℕ} {p : ℕ → Point}

def offset (i n r : ℕ) := i + r * chords n

theorem Plan.row (hn : 0 < n) (hw : n = k ∨ (d = .lower ∧ n + 1 = k)) (hm : 0 < M)
    (plan : Plan d D f i (i + M * chords n)) (hp : ∀ r ≤ M, D (p r))
    (ht : ∀ r < M, (p r).x < (p (r+1)).x)
    (hs : ∀ r < M, secant (p r) (p (r+1)) = f (mid (offset i n r) n) (p r)) :
    ∃ T : Chain, Row d D f i n k M p T := by
  induction M with
  | zero => omega
  | succ M ih =>
    let j := offset i n M
    have hj : i + (M + 1) * chords n = j + chords n := by
      unfold j offset
      ring
    have hjm : j = i + M * chords n := rfl
    have hij : i ≤ j := Nat.le_add_right _ _
    have hq := hp M (by omega)
    have hq' := hp (M + 1) le_rfl
    obtain ⟨R, hR⟩ := (plan.restrict hij hj.ge).build hn hq hq' (ht M (by omega)) (hs M (by omega))
    let B : Block := ⟨.pt (p M), .pt (p (M+1)), d, n, R, hR.shape⟩
    by_cases hz : M = 0
    · subst M
      have hji : j = i := by simp [j, offset]
      refine ⟨.one B, rfl, rfl, .one rfl, hw, fun r h₁ h₂ => by omega, hR.inside, ?_, ?_, ?_⟩
      · rw [hj, ← hji]
        exact hR.tags
      · rw [hj, ← hji]; exact hR.slopes
      · rw [zero_add, one_mul]; exact hR.shape.card
    obtain ⟨L, hL⟩ := ih (by omega) (plan.restrict le_rfl (by omega)) (fun r hr => hp r (by omega))
      (fun r hr => ht r (by omega)) (fun r hr => hs r (by omega))
    have hj' : i < j := by
      have hc : 0 < chords n := by have := mid_bounds 0 hn; omega
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hc)
    have hsep := plan.ordered (p M) hq (j - 1) j (by omega) (by omega)
      (by have := mid_bounds j hn; omega)
    have ho (l) (hl : l ∈ L.lines) (r) (hr : r ∈ R.lines) :
        d.sign r.slope < d.sign l.slope :=
      lt_of_le_of_lt (hR.slopes _ hr).2 (hsep.trans_le (hL.slopes _ hl).1)
    have hcurve : Chain.Curved d (.cat L (p M) (.one B)) :=
      .cat hL.curved (.one rfl) hL.finish rfl ho
    refine ⟨.cat L (p M) (.one B), hL.start, rfl, hcurve, ⟨hL.widths, hw⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr hr'
      rcases (Nat.le_of_lt_succ hr').eq_or_lt with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (hL.joints r hr h))
    · intro P hP
      rcases mem_insert.mp hP with rfl | hP
      · exact hq
      exact (mem_union.mp hP).elim (hL.inside _) (hR.inside _)
    · rw [hj]
      exact hL.tags.union hR.tags hij (by omega)
    · intro v hv
      rw [hj]
      rcases mem_union.mp hv with hv | hv
      · exact ⟨(hR.slopes _ hR.shape.root_mem).1.trans (ho _ hv _ hR.shape.root_mem).le,
          (hL.slopes _ hv).2⟩
      · exact ⟨(hR.slopes _ hv).1, (ho _ L.last_root _ hv).le.trans (hL.slopes _ L.last_root).2⟩
    · rw [Chain.lines, card_union_of_disjoint hcurve.disjoint, hL.card]
      change _ + R.lines.card = _
      rw [hR.shape.card, add_mul, one_mul]
namespace Strip

theorem narrow {s : Strip} {a : ℚ} {K : Point} {u : ℕ → Point} {F : Finset Wire}
    (hk : 3 ≤ k) (hm : 0 < M) (hsrc : s.Sources u i (i + M * g k))
    (hq : s.Region K) (ha : 1 / 2 ≤ a) (ht : a < K.x)
    (hw : ∀ w ∈ F, s.Pending a K w) (hF : F.card ≤ M) :
    ∃ p T, s.Stops a K (fun r => u (mid (offset i (k - 1) r) (k - 1))) M p ∧
      Row .lower s.Region (aim u) i (k - 1) k M p T ∧
      (∀ w ∈ F, ∃ r < M, height (p r).x w = (p r).z) := by
  have hn : 0 < k - 1 := by omega
  let roots (r) := u (mid (offset i (k - 1) r) (k - 1))
  have hs (r) (hr : r < M) : s.Source (roots r) := by
    obtain ⟨h₁, h₂⟩ := mid_bounds (offset i (k - 1) r) hn
    have h₃ := Nat.mul_le_mul_right (g k) (show r + 1 ≤ M from hr)
    rw [add_mul, one_mul] at h₃
    change s.Source (u (mid (i + r * chords (k - 1)) (k - 1)))
    unfold offset at *
    unfold g at *
    exact hsrc.near _ (by omega) (by omega)
  obtain ⟨p, hp, hall⟩ := backwards hs hq ha ht hw hF
  obtain ⟨T, ht⟩ := hsrc.plan.row (k := k) hn (.inr ⟨rfl, by omega⟩) hm hp.region hp.increasing hp.ray
  exact ⟨p, T, hp, ht, hall⟩
end Strip
end Unbalanced

-- Unbalanced.Entries
namespace Unbalanced
open Finset

def nonentries (P : Point) (W : Finset Wire) := W.filter fun w => height P.x w ≠ P.z

theorem nonentries_union (P : Point) (U V : Finset Wire)
    (hv : ∀ w ∈ V, height P.x w ≠ P.z) :
    nonentries P (U ∪ V) = nonentries P U ∪ V := by
  unfold nonentries
  rw [filter_union, filter_eq_self.mpr hv]

def freeCount (n : ℕ) := chords n - n

theorem freeCount_succ (n : ℕ) : freeCount (n + 1) = freeCount n + chords n := by
  have h : n ≤ chords n := by
    unfold chords
    have := Nat.lt_two_pow_self (n := n)
    omega
  unfold freeCount
  rw [chords_succ]
  omega

theorem nonentry_count (k : ℕ) : J k - k = freeCount k + chords k := by
  have h : k ≤ chords k := by
    unfold chords
    have := Nat.lt_two_pow_self (n := k)
    omega
  unfold freeCount J
  omega

structure EntryPlan (d : Bend) (D : Point → Prop) (f : Aim) (e : ℕ → ℚ)
    (P : Point) (k N : ℕ) : Prop where
  plan : Plan d D f 0 N
  order : ∀ i, i + 1 < k → d.sign (e (i + 1)) < d.sign (e i)
  gap : ∀ Q, D Q → ∀ i < k, ∀ j < N, d.sign (f j Q) < d.sign (e i)
  stays : ∀ Q C, D Q → P.x < C.x → C.x < Q.x → ∀ j < N,
    height C.x (through Q (f j Q)) = C.z → D C
variable {d : Bend} {D : Point → Prop} {f : Aim} {e : ℕ → ℚ}
  {P Q C : Point} {k N n : ℕ} {L R : Tree}

structure EntryBlock (d : Bend) (D : Point → Prop) (f : Aim) (e : ℕ → ℚ)
    (P Q : Point) (n N : ℕ) (T : Tree) : Prop where
  shape : Dyadic d n (.pt P) (.pt Q) T
  inside : ∀ C ∈ T.inner, D C
  tags : Assigned D f 0 (freeCount n) (nonentries P T.lines)
  entries : ∀ v ∈ T.lines, height P.x v = P.z → ∃ i < n, v.slope = e i
  after : ∀ v ∈ T.lines, ∀ j, freeCount n ≤ j → j < N → d.sign (f j Q) < d.sign v.slope

private theorem right_not_entry (hl : Dyadic d n (.pt P) (.pt C) L)
    (hr : Dyadic d n (.pt C) (.pt Q) R)
    (ho : ∀ l ∈ L.lines, ∀ r ∈ R.lines, d.sign r.slope < d.sign l.slope) :
    ∀ w ∈ R.lines, height P.x w ≠ P.z := by
  intro w hw he
  have h := (hl.clear_from_right (hr.at_tips.1.side w hw) (fun l h => ho l h w hw)).2
  exact h.ne (congrArg d.sign he.symm)

theorem EntryPlan.block (pl : EntryPlan d D f e P k N) (hn : 0 < n) (hnk : n ≤ k)
    (hN : freeCount n ≤ N) (hq : D Q) (ht : P.x < Q.x) (hroot : secant P Q = e (n - 1)) :
    ∃ T : Tree, EntryBlock d D f e P Q n N T := by
  induction n generalizing Q with
  | zero => omega
  | succ n ih =>
    rw [Nat.add_sub_cancel] at hroot
    let u := through P (e n)
    have hu : height P.x u = P.z := height_through_self _ _
    have hv : height Q.x u = Q.z := by
      unfold u
      rw [← hroot]
      exact chord_right ht.ne
    rcases Nat.eq_zero_or_pos n with hz | hn'
    · subst n
      refine ⟨Tree.leaf u, .leaf ⟨P, .inl rfl⟩ ?_ hu hv, by simp [Tree.leaf], ?_, ?_, ?_⟩
      · obtain ⟨t, h₁, h₂⟩ := exists_between ht
        exact ⟨t, h₁, h₂⟩
      · have he : nonentries P (Tree.leaf u).lines = ∅ := by
          simp [nonentries, Tree.leaf, filter_singleton, hu]
        rw [he]
        exact ⟨fun _ => 0, by simp, by simp⟩
      · intro w hw _
        rw [mem_singleton.mp hw]
        exact ⟨0, by omega, rfl⟩
      · intro w hw j _ hj
        rw [mem_singleton.mp hw]
        exact pl.gap Q hq 0 (by omega) j hj
    rw [freeCount_succ] at hN
    let m := mid (freeCount n) n
    have hmn := mid_bounds (freeCount n) hn'
    have hm : m < N := (mid_bounds _ hn').2.trans_le hN
    have h₁ : d.sign (secant P Q) < d.sign (e (n - 1)) := by
      rw [hroot]
      simpa only [Nat.sub_add_cancel hn'] using pl.order (n - 1) (by omega)
    have h₂ : d.sign (f m Q) < d.sign (secant P Q) := by
      rw [hroot]; exact pl.gap Q hq n (by omega) m hm
    obtain ⟨C, hpc, hcq, ec, eq⟩ := split_between ht h₁ h₂
    have hc := pl.stays Q C hq hpc hcq m hm eq
    have sl := secant_eq hpc.ne (height_through_self _ _) ec
    have sr := secant_eq hcq.ne eq (height_through_self _ _)
    rw [slope_through, pl.plan.consistent m (by omega) hm Q C hq hc eq] at sr
    obtain ⟨L, hl⟩ := ih hn' (by omega) (by omega) hc hpc sl
    obtain ⟨R, hr⟩ := (pl.plan.restrict (Nat.zero_le (freeCount n)) hN).build hn' hc hq hcq sr
    have ho (l) (hl' : l ∈ L.lines) (r) (hr' : r ∈ R.lines) :
        d.sign r.slope < d.sign l.slope :=
      lt_of_le_of_lt (hr.slopes r hr').2 (hl.after l hl' _ le_rfl (by omega))
    have no := right_not_entry hl.shape hr.shape ho
    refine ⟨.fork C u L R, .fork ⟨P, .inl rfl⟩ hu hv hl.shape hr.shape ho, ?_, ?_, ?_, ?_⟩
    · intro V hV
      rcases mem_insert.mp hV with rfl | hV
      · exact hc
      exact (mem_union.mp hV).elim (hl.inside V) (hr.inside V)
    · have hne : nonentries P (insert u (L.lines ∪ R.lines)) = nonentries P (L.lines ∪ R.lines) :=
        by simp [nonentries, filter_insert, hu]
      dsimp only [Tree.fork]
      rw [hne, nonentries_union _ _ _ no, freeCount_succ]
      exact hl.tags.union hr.tags (by omega) (by omega)
    · intro v hvm he
      rcases mem_insert.mp hvm with rfl | hvm
      · exact ⟨n, by omega, rfl⟩
      rcases mem_union.mp hvm with h | h
      · obtain ⟨i, hi, he⟩ := hl.entries v h he
        exact ⟨i, by omega, he⟩
      · exact (no v h he).elim
    · intro v hvm j hle hj
      rw [freeCount_succ] at hle
      have hh (r) (hr' : r ∈ R.lines) : d.sign (f j Q) < d.sign r.slope :=
        lt_of_lt_of_le (pl.plan.ordered Q hq _ j (by omega) (by omega) hj) (hr.slopes r hr').1
      rcases mem_insert.mp hvm with rfl | hvm
      · exact pl.gap Q hq n (by omega) j hj
      rcases mem_union.mp hvm with h | h
      · exact (hh _ hr.shape.root_mem).trans (ho v h _ hr.shape.root_mem)
      · exact hh _ h

structure EntryCell (d : Bend) (D : Point → Prop) (f : Aim) (e : ℕ → ℚ)
    (P Q : Point) (k N : ℕ) (T : Chain) : Prop where
  start : T.start = .pt P
  finish : T.finish = .pt Q
  curved : T.Curved d
  widths : T.Widths k
  inside : ∀ C ∈ T.inner, D C
  tags : Assigned D f 0 (J k - k) (nonentries P T.lines)
  entries : ∀ v ∈ T.lines, height P.x v = P.z → ∃ i < k, v.slope = e i
  after : ∀ v ∈ T.lines, ∀ j, J k - k ≤ j → j < N → d.sign (f j Q) < d.sign v.slope
  first_width : T.first.n = k
  last_width : T.last.n = k
  card : T.lines.card = J k

theorem EntryPlan.cell (pl : EntryPlan d D f e P k N) (hk : 0 < k)
    (hN : J k - k ≤ N) (hq : D Q) (ht : P.x < Q.x)
    (h₁ : d.sign (secant P Q) < d.sign (e (k - 1)))
    (h₂ : d.sign (f (mid (freeCount k) k) Q) < d.sign (secant P Q)) :
    ∃ T : Chain, EntryCell d D f e P Q k N T := by
  rw [nonentry_count] at hN
  let m := mid (freeCount k) k
  have hm' := mid_bounds (freeCount k) hk
  have hm : m < N := hm'.2.trans_le hN
  obtain ⟨C, hpc, hcq, ec, eq⟩ := split_between ht h₁ h₂
  have hc := pl.stays Q C hq hpc hcq m hm eq
  have sl := secant_eq hpc.ne (height_through_self _ _) ec
  have sr := secant_eq hcq.ne eq (height_through_self _ _)
  rw [slope_through, pl.plan.consistent m (by omega) hm Q C hq hc eq] at sr
  obtain ⟨L, hl⟩ := pl.block hk le_rfl (by omega) hc hpc sl
  obtain ⟨R, hr⟩ := (pl.plan.restrict (Nat.zero_le (freeCount k)) hN).build hk hc hq hcq sr
  have ho (l) (hl' : l ∈ L.lines) (r) (hr' : r ∈ R.lines) :
      d.sign r.slope < d.sign l.slope :=
    lt_of_le_of_lt (hr.slopes r hr').2 (hl.after l hl' _ le_rfl (by omega))
  have no := right_not_entry hl.shape hr.shape ho
  let A : Block := ⟨.pt P, .pt C, d, k, L, hl.shape⟩
  let B : Block := ⟨.pt C, .pt Q, d, k, R, hr.shape⟩
  have curve : Chain.Curved d (.cat (.one A) C (.one B)) := .cat (.one rfl) (.one rfl) rfl rfl ho
  refine ⟨.cat (.one A) C (.one B), rfl, rfl, curve, ⟨.inl rfl, .inl rfl⟩,
    ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro V hV
    rcases mem_insert.mp hV with rfl | hV
    · exact hc
    exact (mem_union.mp hV).elim (hl.inside V) (hr.inside V)
  · change Assigned D f 0 _ (nonentries P (L.lines ∪ R.lines))
    rw [nonentries_union _ _ _ no, nonentry_count]
    exact hl.tags.union hr.tags (by omega) (by omega)
  · intro v hvm he
    rcases mem_union.mp hvm with h | h
    · exact hl.entries v h he
    · exact (no v h he).elim
  · intro v hvm j hle hj
    rw [nonentry_count] at hle
    have hh (r) (hr' : r ∈ R.lines) : d.sign (f j Q) < d.sign r.slope :=
      lt_of_lt_of_le (pl.plan.ordered Q hq _ j (by omega) (by omega) hj) (hr.slopes r hr').1
    rcases mem_union.mp hvm with h | h
    · exact (hh _ hr.shape.root_mem).trans (ho v h _ hr.shape.root_mem)
    · exact hh _ h
  · rw [Chain.lines, card_union_of_disjoint curve.disjoint]
    change L.lines.card + R.lines.card = J k
    rw [hl.shape.card, hr.shape.card, J, two_mul]
end Unbalanced

-- Unbalanced.Convex
namespace Unbalanced
open Finset
variable {F : Block} {P Q C : Point} {d : Bend} {A B : Tip} {u v w : Wire} {n k : ℕ}

private theorem under_split (h : Inside A B C.x)
    (hu : height C.x u = C.z) (hv : height C.x v = C.z) (hs : d.sign v.slope < d.sign u.slope)
    (ha : d.sign (A.eval w) ≤ d.sign (A.eval u)) (hb : d.sign (B.eval w) ≤ d.sign (B.eval v)) :
    d.sign (height C.x w) < d.sign C.z := by
  by_contra! hh
  rcases lt_or_ge (d.sign w.slope) (d.sign u.slope) with h₁ | h₁
  · exact ha.not_gt (tip_earlier h.1 h₁ (by rw [hu]; exact hh))
  · exact hb.not_gt (tip_later h.2 (hs.trans_le h₁) (by rw [hv]; exact hh))

theorem Dyadic.under {T : Tree} (h : Dyadic d n A B T)
    (ha : d.sign (A.eval w) ≤ d.sign A.level) (hb : d.sign (B.eval w) ≤ d.sign B.level) :
    ∀ C ∈ T.inner, d.sign (height C.x w) < d.sign C.z := by
  induction h with
  | leaf => simp [Tree.leaf]
  | @fork n A B C r L R hf h₁ h₂ hl hr ho ihl ihr =>
    have hc := under_split (hl.split_inside hr)
      (u := L.root) (v := R.root) (w := w) hl.finish hr.start
      (ho _ hl.root_mem _ hr.root_mem) (by rw [hl.start]; exact ha) (by rw [hr.finish]; exact hb)
    intro P hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hc
    exact (mem_union.mp hp).elim (ihl ha hc.le P) (ihr hc.le hb P)
namespace Chain
variable {T L R : Chain}

theorem Fits.at_join (hl : L.Fits k) (hr : R.Fits k)
    (he : L.finish = .pt C) (hs : R.start = .pt C) : Inside L.start R.finish C.x := by
  obtain ⟨_, ha, hx⟩ := hl.room
  obtain ⟨_, hy, hb⟩ := hr.room
  rw [he, Tip.after_pt] at hx
  rw [hs, Tip.before_pt] at hy
  exact ⟨ha.mono hx.le, hb.mono hy.le⟩

theorem Curved.under (h : T.Curved d) (hw : T.Widths k)
    (ha : d.sign (T.start.eval w) ≤ d.sign T.start.level)
    (hb : d.sign (T.finish.eval w) ≤ d.sign T.finish.level) :
    ∀ C ∈ T.inner, d.sign (height C.x w) < d.sign C.z := by
  induction h with
  | @one F hd =>
    subst d
    exact F.shape.under ha hb
  | @cat L R C hl hr he hs ho ihl ihr =>
    have hu : L.finish.eval L.last.T.root = L.finish.level := L.last.shape.finish
    have hv : R.start.eval R.first.T.root = R.start.level := R.first.shape.start
    rw [he] at hu
    rw [hs] at hv
    have hc := under_split ((hl.fits hw.1).at_join (hr.fits hw.2) he hs)
      (u := L.last.T.root) (v := R.first.T.root) (w := w) hu hv (ho _ L.last_root _ R.first_root)
      (ha.trans (hl.tip_signs hw.1 L.last_root).1) (hb.trans (hr.tip_signs hw.2 R.first_root).2)
    intro P hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hc
    exact (mem_union.mp hp).elim (ihl hw.1 ha (by rw [he]; exact hc.le) P)
      (ihr hw.2 (by rw [hs]; exact hc.le) hb P)

theorem Curved.clear_of_upper (h : T.Curved .upper) (hw : T.Widths k)
    (ha : T.start.eval w ≤ T.start.level) (hb : T.finish.eval w ≤ T.finish.level) :
    T.Clears .lower w :=
  ⟨neg_le_neg ha, neg_le_neg hb, fun P hp => neg_lt_neg (h.under (w := w) hw ha hb P hp)⟩

theorem Curved.clear_of_lower (h : T.Curved .lower) (hw : T.Widths k)
    (ha : T.start.level ≤ T.start.eval w) (hb : T.finish.level ≤ T.finish.eval w) :
    T.Clears .upper w :=
  ⟨ha, hb, fun P hp => neg_lt_neg_iff.mp
    (h.under (w := w) hw (neg_le_neg ha) (neg_le_neg hb) P hp)⟩

theorem Curved.right_not_start (h : Curved d (Chain.cat L C R)) (hw : (Chain.cat L C R).Widths k)
    (hm : w ∈ R.lines) : L.start.eval w ≠ L.start.level := by
  cases h with
  | cat hl hr he hs ho =>
    have hC := (hr.tip_signs hw.2 hm).1
    rw [hs] at hC
    have hh := (hl.fits hw.1).clear_from_right (d := d) (w := w)
      (by rw [he]; exact hC) (fun v hv => ho v hv w hm)
    exact fun h => hh.2.ne (congrArg d.sign h.symm)

theorem Curved.left_not_finish (h : Curved d (Chain.cat L C R)) (hw : (Chain.cat L C R).Widths k)
    (hm : w ∈ L.lines) : R.finish.eval w ≠ R.finish.level := by
  cases h with
  | cat hl hr he hs ho =>
    have hC := (hl.tip_signs hw.1 hm).2
    rw [he] at hC
    have hh := (hr.fits hw.2).clear_from_left (d := d) (w := w)
      (by rw [hs]; exact hC) (ho w hm)
    exact fun h => hh.2.ne (congrArg d.sign h.symm)
end Chain
end Unbalanced

-- Unbalanced.Lower
namespace Unbalanced
open Finset

theorem Strip.Stops.increasing_on {s : Strip} {a : ℚ} {K : Point} {u p : ℕ → Point}
    {M : ℕ} (h : s.Stops a K u M p) {i j : ℕ} (hij : i < j) (hj : j ≤ M) :
    (p i).x < (p j).x := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ hij).eq_or_lt with rfl | h'
    · exact h.increasing _ hj
    · exact (ih h' (by omega)).trans (h.increasing _ hj)

structure LowerData (s : Strip) (k M : ℕ) (u : ℕ → Point) (e : ℕ → ℚ)
    (P K : Point) (a : ℚ) (F : Finset Wire) : Prop where
  width : 3 ≤ k
  blocks : 0 < M
  enough : F.card ≤ M
  start : 1 / 2 ≤ P.x
  before : P.x < a
  finish : s.Region K
  room : a < K.x
  sources : s.Sources u 0 (J k - k + M * g k)
  entries : ∀ i, i + 1 < k → e i < e (i + 1)
  gap : ∀ i < k, e i < s.ρ - 8 * s.τ
  straddle : ∀ C, s.Region C → a < C.x → C.x ≤ K.x →
    e (k - 1) < secant P C ∧ secant P C < s.ρ - 8 * s.τ
  pending : ∀ w ∈ F, s.Pending a K w
  above : ∀ w ∈ F, w.slope < s.ρ - 8 * s.τ → P.z ≤ height P.x w

structure LowerChain (s : Strip) (k M : ℕ) (u : ℕ → Point) (e : ℕ → ℚ)
    (P K : Point) (F : Finset Wire) (T : Chain) : Prop where
  start : T.start = .pt P
  finish : T.finish = .pt K
  curved : T.Curved .lower
  widths : T.Widths k
  first : T.first.n = k
  inside : ∀ C ∈ T.inner, s.Region C
  tags : Assigned s.Region (Strip.aim u) 0 (J k - k + M * g k) (nonentries P T.lines)
  entries : ∀ v ∈ T.lines, height P.x v = P.z → ∃ i < k, v.slope = e i
  card : T.lines.card = J k + M * g k
  sites : ∃ V : Finset Point, V.card = M ∧ V ⊆ T.joints ∧ Set.InjOn Point.x V ∧
    ∀ w ∈ F, ∃ C ∈ V, height C.x w = C.z
  admits : ∀ w ∈ F, T.Admits w
namespace LowerData
variable {s : Strip} {P K : Point} {k M : ℕ} {a : ℚ} {u : ℕ → Point} {e : ℕ → ℚ}
  {F : Finset Wire}

theorem entryPlan (h : LowerData s k M u e P K a F) :
    EntryPlan .lower s.Region (Strip.aim u) e P k (J k - k + M * g k) := by
  refine ⟨h.sources.plan, fun i hi => neg_lt_neg (h.entries i hi), ?_, ?_⟩
  · intro Q hQ i hi j hj
    have hh := (abs_le.mp (Strip.slope_bound (h.sources.near j (Nat.zero_le _) hj) hQ)).1
    have hh' := h.gap i hi
    exact neg_lt_neg (show e i < secant (u j) Q by linarith)
  · intro Q C hq h₁ h₂ j hj he
    exact Strip.ray_stays (h.sources.near j (Nat.zero_le _) hj) hq
      (h.start.trans h₁.le) h₂.le he

private theorem right_part (h : LowerData s k M u e P K a F) :
    ∃ (C : Point) (R : Chain) (V : Finset Point),
      s.Region C ∧ a < C.x ∧ C.x < K.x ∧ R.start = .pt C ∧ R.finish = .pt K ∧
      R.Curved .lower ∧ R.Widths k ∧ (∀ X ∈ R.inner, s.Region X) ∧
      Assigned s.Region (Strip.aim u) (J k - k) (J k - k + M * g k) R.lines ∧
      (∀ w ∈ R.lines, Strip.aim u (J k - k) C ≤ w.slope) ∧
      R.lines.card = M * g k ∧ V.card = M ∧ V ⊆ insert C R.joints ∧ Set.InjOn Point.x V ∧
      (∀ w ∈ F, ∃ X ∈ V, height X.x w = X.z) := by
  have hs : s.Sources u (J k - k) (J k - k + M * g k) :=
    ⟨fun i _ hi => h.sources.near i (by omega) hi,
      fun i j _ hij hj => h.sources.order i j (by omega) hij hj⟩
  obtain ⟨p, R, hp, hr, hall⟩ := Strip.narrow h.width h.blocks hs h.finish
    (h.start.trans h.before.le) h.room h.pending h.enough
  have hlt : (p 0).x < K.x := by
    simpa only [hp.last] using hp.increasing_on h.blocks le_rfl
  have hinj : Set.InjOn (fun i => (p i).x) (range M) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_trichotomy i j with ht | ht | ht
    · exact ((hp.increasing_on ht hj'.le).ne he).elim
    · exact ht
    · exact ((hp.increasing_on ht hi'.le).ne he.symm).elim
  have hinj' : Set.InjOn p (range M) := fun _ hi _ hj he => hinj hi hj (congrArg Point.x he)
  refine ⟨p 0, R, (range M).image p, hp.region _ (by omega), hp.left _ (by omega), hlt,
    hr.start, by rw [hr.finish, hp.last], hr.curved, hr.widths, hr.inside,
    hr.tags, fun w hw => neg_le_neg_iff.mp (hr.slopes w hw).2, hr.card, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinj', card_range]
  · intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hr.joints i hi' (mem_range.mp hi))
  · intro X hX Y hY he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hY
    exact congrArg p (hinj hi hj he)
  · intro w hw
    obtain ⟨i, hi, he⟩ := hall w hw
    exact ⟨p i, mem_image_of_mem p (mem_range.mpr hi), he⟩

private theorem crossing {C : Point} {L R : Chain} (h : LowerData s k M u e P K a F)
    (hL : L.Curved .lower) (hwL : L.Widths k) (hwR : R.Fits k)
    (hP : L.start = .pt P) (hC : L.finish = .pt C) (hC' : R.start = .pt C)
    (hleft : ∀ v ∈ L.lines, v.slope ≤ s.ρ + 8 * s.τ)
    (hlast : s.ρ - 8 * s.τ ≤ L.last.T.root.slope)
    (hright : ∀ v ∈ R.lines, |v.slope - s.ρ| ≤ 8 * s.τ)
    {w : Wire} (hw : w ∈ F) (meet : ∃ X ∈ insert C R.joints, height X.x w = X.z) :
    (Chain.cat L C R).Admits w := by
  obtain ⟨X, hx, he⟩ := meet
  rcases h.pending w hw with ⟨hs, _, _⟩ | ⟨hs, _, _⟩
  · have hh (v) (hv : v ∈ R.lines) : Bend.lower.sign v.slope < Bend.lower.sign w.slope := by
      have := (abs_le.mp (hright v hv)).1
      exact neg_lt_neg (by linarith)
    have hR : R.Admits w ∧ C.z ≤ height C.x w := by
      rcases mem_insert.mp hx with rfl | hx
      · have hc := hwR.clear_from_left (w := w) (by rw [hC']; simp [he]) hh
        exact ⟨hc.1.admits hwR, he.ge⟩
      · obtain ⟨ha, he, _⟩ := hwR.crossing hx he hh
        rw [hC'] at he
        exact ⟨ha, (neg_lt_neg_iff.mp he).le⟩
    have hc := hL.clear_of_lower (w := w) hwL
      (by rw [hP]; exact h.above w hw hs) (by rw [hC]; exact hR.2)
    exact ⟨hc.admits (hL.fits hwL), hR.1, fun _ _ _ =>
      .inl ⟨hs.trans_le hlast, neg_lt_neg_iff.mp (hh _ R.first_root)⟩⟩
  · have hh (v) (hv : v ∈ R.lines) : Bend.upper.sign v.slope < Bend.upper.sign w.slope := by
      have := (abs_le.mp (hright v hv)).2
      change v.slope < w.slope
      linarith
    have hR : R.Admits w ∧ height C.x w ≤ C.z := by
      rcases mem_insert.mp hx with rfl | hx
      · have hc := hwR.clear_from_left (w := w) (by rw [hC']; simp [he]) hh
        exact ⟨hc.1.admits hwR, he.le⟩
      · obtain ⟨ha, he, _⟩ := hwR.crossing hx he hh
        rw [hC'] at he
        exact ⟨ha, he.le⟩
    have hc := (hL.fits hwL).clear_from_right (d := .lower) (w := w)
      (by rw [hC]; exact neg_le_neg hR.2)
      (fun v hv => neg_lt_neg ((hleft v hv).trans_lt hs))
    exact ⟨hc.1.admits (hL.fits hwL), hR.1, fun _ _ _ =>
      .inr ⟨(hleft _ L.last_root).trans_lt hs, hh _ R.first_root⟩⟩

private theorem tag_bound {W : Finset Wire} {i j : ℕ} (h : LowerData s k M u e P K a F)
    (hN : j ≤ J k - k + M * g k) (tags : Assigned s.Region (Strip.aim u) i j W) :
    ∀ v ∈ W, |v.slope - s.ρ| ≤ 8 * s.τ := by
  obtain ⟨idx, _, hidx⟩ := tags
  intro v hv
  obtain ⟨_, hj, Q, hq, he⟩ := hidx _ hv
  have hh := Strip.slope_bound (h.sources.near _ (Nat.zero_le _) (hj.trans_le hN)) hq
  rw [he]
  exact hh

theorem build (h : LowerData s k M u e P K a F) :
    ∃ T : Chain, LowerChain s k M u e P K F T := by
  obtain ⟨C, R, V, hc, h₁, h₂, hsR, heR, curveR, hwR, hiR, tagsR, hsr,
    cardR, hV, hv, hinj, hall⟩ := h.right_part
  obtain ⟨hl, hr⟩ := h.straddle C hc h₁ h₂.le
  have hk : 0 < k := lt_of_lt_of_le (by decide) h.width
  have hj : J k - k < J k - k + M * g k := by
    have hm := h.blocks
    have hj := (J_bounds h.width).1
    have := J_eq hk
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hm (by omega))
  have hm := (mid_bounds (freeCount k) hk).2
  rw [← nonentry_count] at hm
  have hh := (abs_le.mp (Strip.slope_bound
    (h.sources.near _ (Nat.zero_le _) (hm.trans hj)) hc)).1
  obtain ⟨L, hL⟩ := h.entryPlan.cell hk hj.le hc (h.before.trans h₁) (neg_lt_neg hl)
    (neg_lt_neg (show secant P C < secant (u (mid (freeCount k) k)) C by linarith))
  have order (l) (hl : l ∈ L.lines) (r) (hr : r ∈ R.lines) :
      Bend.lower.sign r.slope < Bend.lower.sign l.slope :=
    lt_of_le_of_lt (neg_le_neg (hsr _ hr)) (hL.after l hl _ le_rfl hj)
  have curve : Chain.Curved .lower (.cat L C R) := .cat hL.curved curveR hL.finish hsR order
  have widths : (Chain.cat L C R).Widths k := ⟨hL.widths, hwR⟩
  have no (w) (hw : w ∈ R.lines) : height P.x w ≠ P.z := by
    have hn := curve.right_not_start widths hw
    rw [hL.start] at hn
    exact hn
  have htag := h.tag_bound hj.le hL.tags
  have htag' := h.tag_bound le_rfl tagsR
  have hleft (v) (hv : v ∈ L.lines) : v.slope ≤ s.ρ + 8 * s.τ := by
    have hb := (abs_le.mp (htag' _ R.first_root)).2
    have hs := neg_lt_neg_iff.mp (order v hv _ R.first_root)
    linarith
  have hlast : s.ρ - 8 * s.τ ≤ L.last.T.root.slope := by
    have hn : height P.x L.last.T.root ≠ P.z := by
      intro he
      have ht : L.finish.eval L.last.T.root = L.finish.level := L.last.shape.finish
      rw [hL.finish] at ht
      have hev := secant_eq (h.before.trans h₁).ne he ht
      obtain ⟨i, hi, he'⟩ := hL.entries _ L.last_root he
      have he'' := h.gap i hi
      have hie : e i ≤ e (k - 1) := by
        have hle : i ≤ k - 1 := by omega
        have H (j : ℕ) (hij : i ≤ j) (hj : j < k) : e i ≤ e j := by
          induction j, hij using Nat.le_induction with
          | base => exact le_rfl
          | succ j _ ih => exact (ih (by omega)).trans (h.entries j hj).le
        exact H _ hle (by omega)
      linarith
    have := (abs_le.mp (htag _ (mem_filter.mpr ⟨L.last_root, hn⟩))).1
    linarith
  refine ⟨.cat L C R, hL.start, heR, curve, widths, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hL.first_width
  · intro X hX
    rcases mem_insert.mp hX with rfl | hX
    · exact hc
    exact (mem_union.mp hX).elim (hL.inside X) (hiR X)
  · rw [Chain.lines, nonentries_union _ _ _ no]
    exact hL.tags.union tagsR (by omega) hj.le
  · intro w hw he
    rcases mem_union.mp hw with hh | hh
    · exact hL.entries w hh he
    · exact (no w hh he).elim
  · rw [Chain.lines, card_union_of_disjoint curve.disjoint, hL.card, cardR]
  · refine ⟨V, hV, ?_, hinj, hall⟩
    intro X hX
    rcases mem_insert.mp (hv hX) with rfl | hh
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_right _ hh)
  · intro w hw
    obtain ⟨X, hX, he⟩ := hall w hw
    exact h.crossing hL.curved hL.widths (curveR.fits hwR) hL.start hL.finish hsR
      hleft hlast htag' hw ⟨X, hv hX, he⟩
end LowerData
end Unbalanced

-- Unbalanced.StepGeometry
namespace Unbalanced

def slot (a b : ℚ) (k i : ℕ) := a + (b - a) * (i + 1 : ℚ) / (k + 1 : ℚ)

theorem slot_mem {a b : ℚ} {k i : ℕ} (hab : a < b) (hi : i < k) :
    a < slot a b k i ∧ slot a b k i < b := by
  have hh : (i : ℚ) < k := by exact_mod_cast hi
  unfold slot
  constructor
  · exact lt_add_of_pos_right _ (by have := sub_pos.mpr hab; positivity)
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hab)

theorem slot_strict {a b : ℚ} {k i j : ℕ} (hab : a < b) (hij : i < j) :
    slot a b k i < slot a b k j := by
  unfold slot
  gcongr
namespace Step

def strip (ω : ℚ) : Strip := ⟨-2 * ω / 5, ω / 1000⟩

def K (ω : ℚ) : Point :=
  let t := 2 - ω / 8
  ⟨t, (strip ω).ρ * t⟩

def entries (ω : ℚ) (k : ℕ) := slot (-2 * ω) (-19 * ω / 10) k

def NearW (ω : ℚ) (P : Point) := |P.x - 1| < 1 / 100 ∧ |P.z| < ω / 100

def West (ω : ℚ) (w : Wire) :=
  |w.slope + ω| < ω / 100 ∧ |height 1 w| < ω / 100

def East (ω : ℚ) (w : Wire) :=
  |w.slope - 3| < 1 / 100 ∧ |height 2 w| < ω / 100

def Tiny (ω : ℚ) (P : Point) := |P.x| < ω / 10000 ∧ |P.z| < ω / 10000
variable {ω : ℚ} {P Q C : Point} {w : Wire} {k M : ℕ}

theorem K_region (h : 0 < ω) (h' : ω ≤ 1) :
    (strip ω).Region (K ω) ∧ 15 / 8 ≤ (K ω).x ∧ (K ω).x < 2 := by
  simp only [Strip.Region, Strip.Has, K, strip, sub_self, abs_zero]
  constructor <;> constructor <;> linarith

theorem Tiny.source (h : Tiny ω P) (hω : 0 < ω) (h₁ : ω ≤ 1) : (strip ω).Source P := by
  rcases h with ⟨hx, hz⟩
  have hpx := abs_lt.mp hx
  refine ⟨by linarith, ?_⟩
  apply le_trans (abs_sub _ _)
  have hr : |(strip ω).ρ| ≤ 1 := by rw [abs_le]; dsimp [strip]; constructor <;> linarith
  rw [abs_mul]
  change _ ≤ ω / 1000
  linarith [mul_le_mul_of_nonneg_right hr (abs_nonneg P.x)]

theorem entries_mem (h : 0 < ω) {i : ℕ} (hi : i < k) :
    -2 * ω < entries ω k i ∧ entries ω k i < -19 * ω / 10 :=
  slot_mem (by linarith) hi

theorem West.pending (hw : West ω w) (hω : 0 < ω) (h₁ : ω ≤ 1) :
    (strip ω).Pending (3/2) (K ω) w := by
  left
  obtain ⟨ht, hu⟩ := abs_lt.mp hw.1
  obtain ⟨hv, hx⟩ := abs_lt.mp hw.2
  have hk := (K_region hω h₁).2.1
  have hm := mul_le_mul_of_nonneg_right hu.le (by linarith : 0 ≤ (K ω).x - 1)
  have hn := mul_le_mul_of_nonneg_left hk hω.le
  change _ ∧ _ ∧ height (K ω).x w < -2 * ω / 5 * (K ω).x
  dsimp only [strip, height] at *
  refine ⟨by linarith, by linarith, by linarith⟩

theorem East.pending (hw : East ω w) (hω : 0 < ω) (h₁ : ω ≤ 1) :
    (strip ω).Pending (3/2) (K ω) w := by
  right
  obtain ⟨ht, hu⟩ := abs_lt.mp hw.1
  obtain ⟨hv, hx⟩ := abs_lt.mp hw.2
  have hk := (K_region hω h₁).2.1
  have hm := mul_le_mul_of_nonneg_right hu.le hω.le
  have hn := mul_le_mul_of_nonneg_left hk hω.le
  dsimp only [strip, K, height] at *
  refine ⟨by linarith, by linarith, by linarith⟩

theorem NearW.straddle (hw : NearW ω P) (hω : 0 < ω) (h₁ : ω ≤ 1)
    (hk : 0 < k) (hc : (strip ω).Region C) (ht : 3/2 < C.x) (hu : C.x ≤ (K ω).x) :
    entries ω k (k - 1) < secant P C ∧ secant P C < (strip ω).ρ - 8 * (strip ω).τ := by
  obtain ⟨hpx, hpx'⟩ := abs_lt.mp hw.1
  obtain ⟨hpz, hpz'⟩ := abs_lt.mp hw.2
  obtain ⟨hl, hh⟩ := abs_le.mp hc.2
  have hc' := hu.trans (K_region hω h₁).2.2.le
  have hd : 0 < C.x - P.x := by linarith
  have h₃ := mul_le_mul_of_nonneg_left ht.le hω.le
  have h₄ := mul_le_mul_of_nonneg_left hc' hω.le
  have h₅ := mul_le_mul_of_nonneg_left hpx.le hω.le
  have h₆ := mul_le_mul_of_nonneg_left hpx'.le hω.le
  dsimp only [strip] at *
  constructor
  · apply (entries_mem hω (by omega : k - 1 < k)).2.trans
    rw [secant, lt_div_iff₀ hd]
    linarith
  · rw [secant, div_lt_iff₀ hd]
    linarith

theorem lower (hω : 0 < ω) (h₁ : ω ≤ 1) (hk : 3 ≤ k)
    {F : Finset Wire} (hM : 0 < M) (hF : F.card ≤ M)
    {u : ℕ → Point} (hs : ∀ i < J k - k + M * g k, Tiny ω (u i))
    (ho : ∀ i j, i < j → j < J k - k + M * g k →
      (u j).x < (u i).x ∧ -ω / 100 < secant (u j) (u i))
    (hp : NearW ω P) (hw : ∀ w ∈ F, (West ω w ∧ P.z ≤ height P.x w) ∨ East ω w) :
    ∃ T : Chain, LowerChain (strip ω) k M u (entries ω k) P (K ω) F T := by
  obtain ⟨hreg, hmin, _⟩ := K_region hω h₁
  obtain ⟨hpx, hpx'⟩ := abs_lt.mp hp.1
  apply LowerData.build (a := 3/2)
  refine ⟨hk, hM, hF, by linarith, by linarith, hreg, by linarith, ?_, ?_, ?_,
    fun _ => hp.straddle hω h₁ (by omega), ?_, ?_⟩
  · refine ⟨fun i _ hi => (hs i hi).source hω h₁, ?_⟩
    intro i j _ hij hj
    obtain ⟨hl, hr⟩ := ho i j hij hj
    exact ⟨hl, by dsimp [strip]; linarith⟩
  · intro i _
    exact slot_strict (by linarith) (Nat.lt_succ_self _)
  · intro i hi
    have := (entries_mem hω hi).2
    dsimp [strip]
    linarith
  · intro v hv
    exact (hw v hv).elim (fun h => h.1.pending hω h₁) (fun h => h.pending hω h₁)
  · intro v hv hlt
    rcases hw v hv with h | h
    · exact h.2
    · have := abs_lt.mp h.1
      dsimp [strip] at hlt
      linarith
end Step
end Unbalanced

-- Unbalanced.Upper
namespace Unbalanced
open Finset

structure Arc (k : ℕ) (l h : ℚ) (P Q : Point) (T : Chain) : Prop where
  start : T.start = .pt P
  finish : T.finish = .pt Q
  curved : T.Curved .upper
  widths : T.Widths k
  slopes : ∀ w ∈ T.lines, l < w.slope ∧ w.slope < h
namespace Arc
variable {k : ℕ} {l h m : ℚ} {P Q C : Point} {T L R : Chain}

theorem fits (a : Arc k l h P Q T) : T.Fits k := a.curved.fits a.widths

theorem time (a : Arc k l h P Q T) : P.x < Q.x := by
  obtain ⟨_, h₁, h₂⟩ := a.fits.room
  rw [a.start, Tip.before_pt] at h₁
  rw [a.finish, Tip.after_pt] at h₂
  exact h₁.trans h₂

theorem widen (a : Arc k l h P Q T) {l' h' : ℚ} (hl : l' ≤ l) (hh : h ≤ h') :
    Arc k l' h' P Q T :=
  ⟨a.start, a.finish, a.curved, a.widths, fun w hw =>
    ⟨hl.trans_lt (a.slopes w hw).1, (a.slopes w hw).2.trans_le hh⟩⟩

theorem cat (a : Arc k m h P C L) (b : Arc k l m C Q R) :
    Arc k l h P Q (.cat L C R) := by
  have hm := a.slopes _ L.first_root
  have hm' := b.slopes _ R.first_root
  have hm₁ := hm.1.trans hm.2
  have hm₂ := hm'.1.trans hm'.2
  refine ⟨a.start, b.finish, .cat a.curved b.curved a.finish b.start
    (fun u hu v hv => (b.slopes v hv).2.trans (a.slopes u hu).1), ⟨a.widths, b.widths⟩, ?_⟩
  intro w hw
  exact (mem_union.mp hw).elim ((a.widen hm₂.le le_rfl).slopes w)
    ((b.widen le_rfl hm₁.le).slopes w)

private def prescription (l m h : ℚ) (k i : ℕ) : ℚ :=
  if i < chords k then -slot (-h) (-m) (chords k) i
  else -slot (-m) (-l) (chords k) (i - chords k)

private lemma prescribed (hl : l < m) (hh : m < h) (k : ℕ) :
    (∀ i < chords k, m < prescription l m h k i ∧ prescription l m h k i < h) ∧
    (∀ i, chords k ≤ i → i < J k → l < prescription l m h k i ∧ prescription l m h k i < m) ∧
    (∀ i j, i < j → j < J k → prescription l m h k j < prescription l m h k i) := by
  have h₁ (i) (hi : i < chords k) :
      m < prescription l m h k i ∧ prescription l m h k i < h := by
    have := slot_mem (neg_lt_neg hh) hi
    simp only [prescription, hi, ↓reduceIte]
    constructor <;> linarith
  have h₂ (i) (hi : chords k ≤ i) (hi' : i < J k) :
      l < prescription l m h k i ∧ prescription l m h k i < m := by
    have := slot_mem (neg_lt_neg hl) (show i - chords k < chords k by unfold J at hi'; omega)
    simp only [prescription, not_lt.mpr hi, ↓reduceIte]
    constructor <;> linarith
  refine ⟨h₁, h₂, ?_⟩
  intro i j hij hj
  by_cases hj' : j < chords k
  · simp only [prescription, hj', hij.trans hj', ↓reduceIte, neg_lt_neg_iff]
    exact slot_strict (neg_lt_neg hh) hij
  by_cases hi : i < chords k
  · exact (h₂ _ (by omega) hj).2.trans (h₁ i hi).1
  simp only [prescription, hi, hj', ↓reduceIte, neg_lt_neg_iff]
  exact slot_strict (neg_lt_neg hl) (by omega)

theorem cell (hk : 0 < k) (ht : P.x < Q.x) (hl : l < secant P Q) (hh : secant P Q < h) :
    ∃ T : Chain, Arc k l h P Q T ∧ T.lines.card = J k := by
  let f := prescription l (secant P Q) h k
  obtain ⟨h₁, h₂, h₃⟩ := prescribed hl hh k
  have plan : Plan .upper (fun _ => True) (fun i _ => f i) 0 (0 + J k) :=
    Plan.slopes fun i j _ hij hj => h₃ i j hij (by omega)
  have hml := mid_bounds 0 hk
  have hmr := mid_bounds (0 + chords k) hk
  have he : J k = 2 * chords k := rfl
  obtain ⟨C, L, R, hpc, hcq, _, hL, hR, ho, ha⟩ :=
    plan.cell hk trivial trivial ht (h₁ (mid 0 k) (by omega)).1
      (h₂ (mid (0 + chords k) k) (by omega) (by omega)).2
  let A : Block := ⟨.pt P, .pt C, .upper, k, L, hL.shape⟩
  let B : Block := ⟨.pt C, .pt Q, .upper, k, R, hR.shape⟩
  have hcurve : Chain.Curved .upper (.cat (.one A) C (.one B)) :=
    .cat (.one rfl) (.one rfl) rfl rfl ho
  refine ⟨.cat (.one A) C (.one B), ⟨rfl, rfl, hcurve, ⟨.inl rfl, .inl rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨idx, _, hp⟩ := ha
    intro w hw
    obtain ⟨_, hi, V, _, hev⟩ := hp w hw
    have hwe : w.slope = f (idx w) := congrArg Wire.slope hev
    rw [hwe]
    rcases lt_or_ge (idx w) (chords k) with hc | hc
    · exact ⟨hl.trans (h₁ _ hc).1, (h₁ _ hc).2⟩
    · obtain ⟨h₄, h₅⟩ := h₂ _ hc (by omega)
      exact ⟨h₄, h₅.trans hh⟩
  · rw [Chain.lines, card_union_of_disjoint hcurve.disjoint]
    change L.lines.card + R.lines.card = J k
    rw [hL.shape.card, hR.shape.card, J, two_mul]
end Arc

structure ConcaveSites (l h : ℚ) (V : Finset Point) : Prop where
  times : Set.InjOn Point.x V
  slopes : ∀ P ∈ V, ∀ Q ∈ V, P.x < Q.x → l < secant P Q ∧ secant P Q < h
  bend : ∀ P ∈ V, ∀ Q ∈ V, ∀ R ∈ V, P.x < Q.x → Q.x < R.x → secant Q R < secant P Q
namespace ConcaveSites
variable {l h : ℚ} {V W : Finset Point} {P Q : Point} {k : ℕ}

theorem restrict (hv : ConcaveSites l h V) (hs : W ⊆ V) : ConcaveSites l h W :=
  ⟨hv.times.mono hs, fun _ hp _ hq => hv.slopes _ (hs hp) _ (hs hq),
    fun _ hp _ hq _ hr => hv.bend _ (hs hp) _ (hs hq) _ (hs hr)⟩

private theorem next_slope {C : Point} (hv : ConcaveSites l h V)
    (hp : P ∈ V) (hc : C ∈ V) (ht : P.x < C.x)
    (hw : W ⊆ V) (hn : W.Nonempty) (hx : ∀ X ∈ W, C.x < X.x) :
    ∃ m : ℚ, m < secant P C ∧ ConcaveSites l m (insert C W) := by
  obtain ⟨X, hX, hmax⟩ := W.exists_max_image (secant C) hn
  obtain ⟨m, hm, hm'⟩ := exists_between (hv.bend _ hp _ hc _ (hw hX) ht (hx _ hX))
  have sub : insert C W ⊆ V := insert_subset hc hw
  have hh := hv.restrict sub
  refine ⟨m, hm', hh.times, ?_, hh.bend⟩
  intro A hA B hB hab
  refine ⟨(hh.slopes A hA B hB hab).1, ?_⟩
  have hB' : B ∈ W := by
    rcases mem_insert.mp hB with rfl | hb
    · rcases mem_insert.mp hA with rfl | ha
      · exact hab.false.elim
      · exact (hab.not_gt (hx _ ha)).elim
    · exact hb
  rcases mem_insert.mp hA with rfl | ha
  · exact (hmax _ hB').trans_lt hm
  · exact (hv.bend _ hc _ (hw ha) _ (hw hB') (hx _ ha) hab).trans
      ((hmax _ ha).trans_lt hm)

theorem fill (hk : 0 < k) (ht : P.x < Q.x) (hv : ConcaveSites l h (insert P (insert Q V)))
    (hx : ∀ X ∈ V, P.x < X.x ∧ X.x < Q.x) :
    ∃ T : Chain, Arc k l h P Q T ∧ V ⊆ T.joints ∧ T.lines.card = (V.card + 1) * J k := by
  induction V using Finset.strongInductionOn generalizing P h with
  | _ V ih =>
    have hp : P ∈ insert P (insert Q V) := mem_insert_self _ _
    have hq : Q ∈ insert P (insert Q V) := mem_insert_of_mem (mem_insert_self _ _)
    rcases V.eq_empty_or_nonempty with hem | hn
    · obtain ⟨hl, hh⟩ := hv.slopes _ hp _ hq ht
      obtain ⟨T, ha, hc⟩ := Arc.cell hk ht hl hh
      subst V
      exact ⟨T, ha, empty_subset _, by simpa using hc⟩
    obtain ⟨C, hc, hmin⟩ := V.exists_min_image Point.x hn
    have hc' : C ∈ insert P (insert Q V) := mem_insert_of_mem (mem_insert_of_mem hc)
    have hpc := (hx C hc).1
    have hcq := (hx C hc).2
    have he (X) (hX : X ∈ V.erase C) : C.x < X.x := by
      obtain ⟨hne, hX⟩ := mem_erase.mp hX
      exact (hmin _ hX).lt_of_ne (fun h => hne (hv.times (mem_insert_of_mem
        (mem_insert_of_mem hX)) hc' h.symm))
    have hsub : insert Q (V.erase C) ⊆ insert P (insert Q V) :=
      (insert_subset_insert Q (erase_subset _ _)).trans (subset_insert _ _)
    obtain ⟨m, hm, hsites⟩ := hv.next_slope hp hc' hpc hsub (insert_nonempty _ _)
      (by
        intro X hX
        rcases mem_insert.mp hX with rfl | hX
        · exact hcq
        · exact he _ hX)
    obtain ⟨L, hl, hcard⟩ := Arc.cell hk hpc hm (hv.slopes _ hp _ hc' hpc).2
    obtain ⟨R, hr, hR, hcard'⟩ := ih (V.erase C) (erase_ssubset hc) hcq hsites
      (fun X hX => ⟨he X hX, (hx _ (mem_of_mem_erase hX)).2⟩)
    have hcat := hl.cat hr
    refine ⟨.cat L C R, hcat, ?_, ?_⟩
    · intro X hX
      by_cases h : X = C
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert_of_mem (mem_union_right _ (hR (mem_erase.mpr ⟨h, hX⟩)))
    · rw [Chain.lines, card_union_of_disjoint hcat.curved.disjoint, hcard, hcard',
        card_erase_add_one hc]
      ring
end ConcaveSites
end Unbalanced

-- Unbalanced.Sites
namespace Unbalanced
open Finset Filter
open scoped Topology

def Supported (l h : ℚ) (V : Finset Point) : Prop :=
  ∀ P ∈ V, ∃ m : ℚ, l < m ∧ m < h ∧ ∀ Q ∈ V, Q ≠ P → Q.z < height Q.x (through P m)
variable {P Q : Point} {m l h : ℚ} {V : Finset Point}

theorem secant_lt_iff (ht : P.x < Q.x) :
    secant P Q < m ↔ Q.z < height Q.x (through P m) := by
  rw [secant, div_lt_iff₀ (sub_pos.mpr ht), height_through]
  constructor <;> intro <;> linarith

theorem lt_secant_iff (ht : P.x < Q.x) :
    m < secant P Q ↔ P.z < height P.x (through Q m) := by
  rw [secant, lt_div_iff₀ (sub_pos.mpr ht), height_through]
  constructor <;> intro <;> linarith

theorem Supported.concave (hV : Supported l h V) : ConcaveSites l h V := by
  constructor
  · intro P hp Q hq he
    by_contra hn
    obtain ⟨m, _, _, hm⟩ := hV P hp
    obtain ⟨n, _, _, hn'⟩ := hV Q hq
    have h₁ := hm Q hq (Ne.symm hn)
    have h₂ := hn' P hp hn
    simp only [← he, height_through_self] at h₁
    simp only [he, height_through_self] at h₂
    linarith
  · intro P hp Q hq ht
    obtain ⟨m, _, hm, hP⟩ := hV P hp
    obtain ⟨n, hn, _, hQ⟩ := hV Q hq
    have he : P ≠ Q := fun he => ht.ne (congrArg Point.x he)
    exact ⟨hn.trans ((lt_secant_iff ht).mpr (hQ P hp he)),
      ((secant_lt_iff ht).mpr (hP Q hq he.symm)).trans hm⟩
  · intro P hp Q hq R hr ht hu
    obtain ⟨m, _, _, hm⟩ := hV Q hq
    have hp' : P ≠ Q := fun he => ht.ne (congrArg Point.x he)
    have hr' : R ≠ Q := fun he => hu.ne (congrArg Point.x he.symm)
    exact ((secant_lt_iff hu).mpr (hm R hr hr')).trans ((lt_secant_iff ht).mpr (hm P hp hp'))

theorem finite_gap {A B : Finset ℚ} (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ m : ℚ, (∀ a ∈ A, a < m) ∧ (∀ b ∈ B, m < b) := by
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image id ha
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image id hb
  obtain ⟨m, hl, hr⟩ := exists_between (h a ha b hb)
  exact ⟨m, fun x hx => lt_of_le_of_lt (hmax _ hx) hl,
    fun x hx => lt_of_lt_of_le hr (hmin _ hx)⟩

theorem ConcaveSites.supported (hv : ConcaveSites l h V) (hlh : l < h) : Supported l h V := by
  intro P hp
  let A := insert l ((V.filter fun Q => P.x < Q.x).image (secant P))
  let B := insert h ((V.filter fun Q => Q.x < P.x).image fun Q => secant Q P)
  have hlo : l ∈ A := mem_insert_self _ _
  have hhi : h ∈ B := mem_insert_self _ _
  have sep (a) (ha : a ∈ A) (b) (hb : b ∈ B) : a < b := by
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact hlh
    · obtain ⟨Q, hq, rfl⟩ := mem_image.mp hb
      obtain ⟨hq, ht⟩ := mem_filter.mp hq
      exact (hv.slopes Q hq P hp ht).1
    · obtain ⟨Q, hq, rfl⟩ := mem_image.mp ha
      obtain ⟨hq, ht⟩ := mem_filter.mp hq
      exact (hv.slopes P hp Q hq ht).2
    · obtain ⟨Q, hq, rfl⟩ := mem_image.mp ha
      obtain ⟨R, hr, rfl⟩ := mem_image.mp hb
      obtain ⟨hq, ht⟩ := mem_filter.mp hq
      obtain ⟨hr, hu⟩ := mem_filter.mp hr
      exact hv.bend R hr P hp Q hq hu ht
  obtain ⟨m, ha, hb⟩ := finite_gap ⟨l, hlo⟩ ⟨h, hhi⟩ sep
  refine ⟨m, ha _ hlo, hb _ hhi, ?_⟩
  intro Q hq hn
  rcases lt_trichotomy P.x Q.x with ht | ht | ht
  · exact (secant_lt_iff ht).mp (ha _ (mem_insert_of_mem
      (mem_image_of_mem _ (mem_filter.mpr ⟨hq, ht⟩))))
  · exact (hn (hv.times hq hp ht.symm)).elim
  · exact (lt_secant_iff ht).mp (hb _ (mem_insert_of_mem
      (mem_image_of_mem _ (mem_filter.mpr ⟨hq, ht⟩))))

private theorem old_support {R : Point} (hp : P ∈ V) (hq : Q ∈ V)
    (ht : P.x < R.x) (hu : R.x < Q.x) (he : height R.x (chord P Q) = R.z)
    (X : Point) (hs : ∀ Y ∈ V, Y ≠ X → Y.z < height Y.x (through X m)) :
    R.z < height R.x (through X m) := by
  have hw (Y) (hy : Y ∈ V) : Y.z ≤ height Y.x (through X m) := by
    by_cases h : Y = X
    · simp [h]
    · exact (hs Y hy h).le
  have hn : chord P Q ≠ through X m := by
    intro h
    have ep := chord_left P Q
    have eq := chord_right (ht.trans hu).ne
    rw [h] at ep eq
    by_cases hx : P = X
    · have hq' : Q ≠ X := fun e => (ht.trans hu).ne (congrArg Point.x (hx.trans e.symm))
      exact (hs Q hq hq').ne eq.symm
    · exact (hs P hp hx).ne ep.symm
  rw [← he]
  exact endpoint_test (d := .upper) (A := .pt P) (B := .pt Q) (x := R.x) ⟨ht, hu⟩
    ⟨P, .inl rfl⟩ hn (by rw [Tip.eval_pt, chord_left]; exact hw _ hp)
    (by rw [Tip.eval_pt, chord_right (ht.trans hu).ne]; exact hw _ hq)

theorem ConcaveSites.lift_crossing {w : Wire} {R : Point} (hv : ConcaveSites l h V)
    (hp : P ∈ V) (hq : Q ∈ V) (ht : P.x < R.x) (hu : R.x < Q.x)
    (adj : ∀ X ∈ V, X.x ≤ P.x ∨ Q.x ≤ X.x)
    (he : height R.x (chord P Q) = R.z) (hw : height R.x w = R.z)
    (hne : w.slope ≠ secant P Q) :
    ∃ C : Point, P.x < C.x ∧ C.x < Q.x ∧ height C.x w = C.z ∧
      ConcaveSites l h (insert C V) := by
  let m := secant P Q
  have hm := hv.slopes P hp Q hq (ht.trans hu)
  have old := hv.supported (hm.1.trans hm.2)
  let t (r : ℚ) := R.x + r * (w.slope - m)
  have hlim : Tendsto t (𝓝[>] 0) (𝓝 R.x) := by
    have hc : Continuous t := by unfold t; fun_prop
    simpa [t] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℚ), ∀ X ∈ V, ∃ b : ℚ, l < b ∧ b < h ∧
      (∀ Y ∈ V, Y ≠ X → Y.z < height Y.x (through X b)) ∧
      height (t r) w < height (t r) (through X b) := by
    refine (eventually_all_finset V).mpr fun X hx => ?_
    obtain ⟨b, hb, hb', ho⟩ := old X hx
    have h₁ : height R.x w < height R.x (through X b) := by
      rw [hw]; exact old_support hp hq ht hu he X ho
    have htend (v : Wire) : Tendsto (fun r => height (t r) v) (𝓝[>] 0) (𝓝 (height R.x v)) :=
      (hlim.const_mul v.slope).add_const _
    filter_upwards [(htend w).eventually_lt (htend (through X b)) h₁] with r hr
    exact ⟨b, hb, hb', ho, hr⟩
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℚ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, h₁, h₂, all⟩ := (pos.and ((hlim.eventually_const_lt ht).and
    ((hlim.eventually_lt_const hu).and ev))).exists
  let C : Point := ⟨t r, height (t r) w⟩
  have high : height C.x (chord P Q) < C.z := by
    have hs : 0 < r * (w.slope - m) ^ 2 := mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    change height (t r) (chord P Q) < height (t r) w
    dsimp [t, m, height, chord, through] at *
    linarith
  refine ⟨C, h₁, h₂, rfl, Supported.concave ?_⟩
  intro X hx
  rcases mem_insert.mp hx with rfl | hx
  · refine ⟨m, hm.1, hm.2, ?_⟩
    intro Y hy hn
    have hy' := (mem_insert.mp hy).resolve_left hn
    have below : Y.z ≤ height Y.x (chord P Q) := by
      rcases adj Y hy' with hY | hY
      · rcases hY.eq_or_lt with h' | h'
        · rw [hv.times hy' hp h', chord_left]
        · exact ((lt_secant_iff h').mp (hv.bend Y hy' P hp Q hq h' (ht.trans hu))).le
      · rcases hY.eq_or_lt with h' | h'
        · rw [← hv.times hq hy' h', chord_right (ht.trans hu).ne]
        · have hb := (secant_lt_iff h').mp (hv.bend P hp Q hq Y hy' (ht.trans hu) h')
          have hc : through Q m = chord P Q := through_eq (chord_right (ht.trans hu).ne)
          rw [chord, ← show through Q (secant P Q) = through P (secant P Q) from hc]
          exact hb.le
    apply lt_of_le_of_lt below
    dsimp [height, chord, through, m] at high ⊢
    linarith
  · obtain ⟨b, hb, hb', ho, ht'⟩ := all X hx
    refine ⟨b, hb, hb', ?_⟩
    intro Y hy hn
    rcases mem_insert.mp hy with rfl | hy
    · exact ht'
    · exact ho _ hy hn

theorem ConcaveSites.cross {w : Wire} (hv : ConcaveSites l h V)
    (hp : P ∈ V) (hq : Q ∈ V) (hs : w.slope < l)
    (hP : P.z < height P.x w) (hQ : height Q.x w < Q.z) :
    ∃ C : Point, P.x < C.x ∧ C.x < Q.x ∧ height C.x w = C.z ∧
      ConcaveSites l h (insert C V) := by
  have dec (A) (ha : A ∈ V) (B) (hb : B ∈ V) (ht : A.x < B.x) :
      height B.x w - B.z < height A.x w - A.z := by
    have := mul_lt_mul_of_pos_right (hs.trans (hv.slopes A ha B hb ht).1) (sub_pos.mpr ht)
    rw [secant_mul ht.ne] at this
    unfold height
    linarith
  have ord (A) (ha : A ∈ V) (B) (hb : B ∈ V)
      (h : height B.x w - B.z < height A.x w - A.z) : A.x < B.x := by
    rcases lt_trichotomy A.x B.x with ht | ht | ht
    · exact ht
    · exact (h.ne (by rw [hv.times ha hb ht])).elim
    · exact (dec _ hb _ ha ht).not_gt h |>.elim
  by_cases hex : ∃ C ∈ V, height C.x w = C.z
  · obtain ⟨C, hc, he⟩ := hex
    exact ⟨C, ord P hp C hc (by linarith), ord C hc Q hq (by linarith), he,
      by rwa [insert_eq_of_mem hc]⟩
  let A := V.filter fun X => X.z < height X.x w
  let B := V.filter fun X => height X.x w < X.z
  have hp' : P ∈ A := mem_filter.mpr ⟨hp, hP⟩
  have hq' : Q ∈ B := mem_filter.mpr ⟨hq, hQ⟩
  obtain ⟨U, hu, hU⟩ := A.exists_max_image Point.x ⟨P, hp'⟩
  obtain ⟨W, hw, hW⟩ := B.exists_min_image Point.x ⟨Q, hq'⟩
  obtain ⟨hu', h₁⟩ := mem_filter.mp hu
  obtain ⟨hw', h₂⟩ := mem_filter.mp hw
  have huw := ord U hu' W hw' (by linarith)
  have adj (X) (hx : X ∈ V) : X.x ≤ U.x ∨ W.x ≤ X.x := by
    rcases lt_trichotomy X.z (height X.x w) with h | h | h
    · exact .inl (hU X (mem_filter.mpr ⟨hx, h⟩))
    · exact (hex ⟨X, hx, h.symm⟩).elim
    · exact .inr (hW X (mem_filter.mpr ⟨hx, h⟩))
  let v := chord U W
  let t := meetTime w v
  have hlt : w.slope < v.slope := hs.trans (hv.slopes U hu' W hw' huw).1
  have he : height t w = height t v := height_meetTime hlt.ne
  have hleft : U.x < t := by
    by_contra! h
    have hv : height U.x v = U.z := chord_left U W
    unfold height at h₁ hv he
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr hlt).le]
  have hright : t < W.x := by
    by_contra! h
    have hv : height W.x v = W.z := chord_right huw.ne
    unfold height at h₂ hv he
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr hlt).le]
  obtain ⟨C, h₃, h₄, h₅, h₆⟩ := hv.lift_crossing (R := ⟨t, height t v⟩) hu' hw'
    hleft hright adj rfl he hlt.ne
  exact ⟨C, (hU _ hp').trans_lt h₃, h₄.trans_le (hW _ hq'), h₅, h₆⟩

theorem ConcaveSites.cross_all {F : Finset Wire}
    (hv : ConcaveSites l h (insert P (insert Q V)))
    (hx : ∀ X ∈ V, P.x < X.x ∧ X.x < Q.x)
    (hf : ∀ w ∈ F, w.slope < l ∧ P.z < height P.x w ∧ height Q.x w < Q.z) :
    ∃ W : Finset Point, V ⊆ W ∧ W.card ≤ V.card + F.card ∧
      ConcaveSites l h (insert P (insert Q W)) ∧ (∀ X ∈ W, P.x < X.x ∧ X.x < Q.x) ∧
      ∀ w ∈ F, ∃ X ∈ W, height X.x w = X.z := by
  induction F using Finset.induction_on with
  | empty => exact ⟨V, Subset.refl _, by simp, hv, hx, by simp⟩
  | @insert w F hn ih =>
    obtain ⟨W, hsub, hc, he, ht, hall⟩ := ih fun u hu => hf u (mem_insert_of_mem hu)
    obtain ⟨hs, hp, hq⟩ := hf w (mem_insert_self _ _)
    obtain ⟨C, h₁, h₂, hz, hh⟩ := he.cross (P := P) (Q := Q) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_self _ _)) hs hp hq
    refine ⟨insert C W, hsub.trans (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hn]
      have := card_insert_le C W
      omega
    · rwa [insert_comm Q C, insert_comm P C]
    · intro X hX
      rcases mem_insert.mp hX with rfl | hX
      · exact ⟨h₁, h₂⟩
      · exact ht X hX
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨C, mem_insert_self _ _, hz⟩
      obtain ⟨X, hX, he⟩ := hall v hv
      exact ⟨X, mem_insert_of_mem hX, he⟩

theorem ConcaveSites.arc {k : ℕ} {F : Finset Wire} (hk : 0 < k) (ht : P.x < Q.x)
    (hv : ConcaveSites l h (insert P (insert Q V)))
    (hx : ∀ X ∈ V, P.x < X.x ∧ X.x < Q.x)
    (hf : ∀ w ∈ F, w.slope < l ∧ P.z < height P.x w ∧ height Q.x w < Q.z) :
    ∃ T : Chain, Arc k l h P Q T ∧ V ⊆ T.joints ∧
      T.lines.card ≤ (V.card + F.card + 1) * J k ∧ ∀ w ∈ F, T.Admits w := by
  obtain ⟨W, hsub, hc, hs, htime, hall⟩ := hv.cross_all hx hf
  obtain ⟨T, ha, hW, hcard⟩ := hs.fill hk ht htime
  refine ⟨T, ha, hsub.trans hW, by rw [hcard]; gcongr, ?_⟩
  intro w hw
  obtain ⟨X, hX, he⟩ := hall w hw
  exact (ha.fits.crossing (d := .lower) (hW hX) he fun v hV =>
    neg_lt_neg ((hf _ hw).1.trans (ha.slopes _ hV).1)).1
end Unbalanced

-- Unbalanced.Drawing.Vertices
namespace Unbalanced
open Finset

def closedVerts (P Q : Point) (V : Finset Point) := insert P (insert Q V)

@[simp] theorem mem_closedVerts {P Q X : Point} {V : Finset Point} :
    X ∈ closedVerts P Q V ↔ X = P ∨ X = Q ∨ X ∈ V := by simp [closedVerts]

structure Stretch (a : ℚ) (P Q : Point) (V : Finset Point) : Prop where
  left : P ∈ V
  right : Q ∈ V
  time : P.x < Q.x
  span : ∀ X ∈ V, P.x ≤ X.x ∧ X.x ≤ Q.x
  inj : Set.InjOn Point.x ↑V
  rise : ∀ X ∈ V, ∀ Y ∈ V, X.x < Y.x → a < secant X Y
variable {a b : ℚ} {P Q C X Y : Point} {V W : Finset Point}

theorem secant_gt (ht : X.x < Y.x) : a < secant X Y ↔ a * (Y.x - X.x) < Y.z - X.z :=
  (lt_div_iff₀ (sub_pos.mpr ht))

theorem secant_across (hl : X.x < C.x) (hr : C.x < Y.x)
    (hu : a < secant X C) (hv : a < secant C Y) : a < secant X Y := by
  rw [secant_gt (hl.trans hr)]
  linarith [(secant_gt hl).mp hu, (secant_gt hr).mp hv]
namespace Stretch

theorem mono (h : Stretch a P Q V) (hab : b ≤ a) : Stretch b P Q V :=
  { h with rise := fun _ hx _ hy ht => hab.trans_lt (h.rise _ hx _ hy ht) }

theorem join (hl : Stretch a P C V) (hr : Stretch a C Q W) : Stretch a P Q (V ∪ W) := by
  have he {X Y} (hx : X ∈ V) (hy : Y ∈ W) (h : X.x = Y.x) : X = Y := by
    have hc : X.x = C.x := le_antisymm (hl.span X hx).2 (h.symm ▸ (hr.span Y hy).1)
    exact (hl.inj hx hl.right hc).trans (hr.inj hr.left hy (hc.symm.trans h))
  refine ⟨mem_union_left _ hl.left, mem_union_right _ hr.right, hl.time.trans hr.time, ?_, ?_, ?_⟩
  · intro X hx
    rcases mem_union.mp hx with hx | hx
    · exact ⟨(hl.span X hx).1, (hl.span X hx).2.trans hr.time.le⟩
    · exact ⟨hl.time.le.trans (hr.span X hx).1, (hr.span X hx).2⟩
  · intro X hx Y hy h
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hl.inj hx hy h
    · exact he hx hy h
    · exact (he hy hx h.symm).symm
    · exact hr.inj hx hy h
  · intro X hx Y hy ht
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hl.rise _ hx _ hy ht
    · rcases (hl.span X hx).2.eq_or_lt with he | h₁
      · exact hr.rise _ (hl.inj hx hl.right he ▸ hr.left : X ∈ W) _ hy ht
      rcases (hr.span Y hy).1.eq_or_lt with he | h₂
      · exact hl.rise _ hx _ (hr.inj hr.left hy he ▸ hl.right : Y ∈ V) ht
      exact secant_across h₁ h₂ (hl.rise _ hx _ hl.right h₁) (hr.rise _ hr.left _ hy h₂)
    · exact (ht.not_ge ((hl.span _ hy).2.trans (hr.span _ hx).1)).elim
    · exact hr.rise _ hx _ hy ht

theorem edge (ht : P.x < Q.x) (hs : a < secant P Q) : Stretch a P Q (closedVerts P Q ∅) := by
  refine ⟨by simp, by simp, ht, ?_, ?_, ?_⟩
  · simp [ht.le]
  · intro X hx Y hy he
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | linarith
  · intro X hx Y hy he
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact hs | linarith
end Stretch

theorem closedVerts_union (P C Q : Point) (V W : Finset Point) :
    closedVerts P Q (insert C (V ∪ W)) = closedVerts P C V ∪ closedVerts C Q W := by
  ext
  simp only [mem_closedVerts, mem_insert, mem_union]
  tauto
variable {n k : ℕ} {d : Bend} {T : Tree} {S : Chain} {w : Wire}

theorem Dyadic.stretch {A B : Tip} (h : Dyadic d n A B T)
    (ha : A = .pt P) (hb : B = .pt Q) (hs : ∀ w ∈ T.lines, a < w.slope) :
    Stretch a P Q (closedVerts P Q T.inner) := by
  induction h generalizing P Q with
  | @leaf A B u _ h h₁ h₂ =>
    subst A B
    obtain ⟨t, h₃, h₄⟩ := h
    have ht := (Tip.before_pt.mp h₃).trans (Tip.after_pt.mp h₄)
    apply Stretch.edge ht
    rw [secant_eq ht.ne (w := u) h₁ h₂]
    exact hs u (mem_singleton_self _)
  | @fork _ A B C u L R _ _ _ _ _ _ hl hr =>
    have h₁ := hl ha rfl fun v hv => hs v (mem_insert_of_mem (mem_union_left _ hv))
    have h₂ := hr rfl hb fun v hv => hs v (mem_insert_of_mem (mem_union_right _ hv))
    rw [Tree.fork, closedVerts_union]
    exact h₁.join h₂

theorem Chain.Fits.stretch (h : S.Fits k)
    (ha : S.start = .pt P) (hb : S.finish = .pt Q) (hs : ∀ w ∈ S.lines, a < w.slope) :
    Stretch a P Q (closedVerts P Q S.inner) := by
  induction S generalizing P Q with
  | one F => exact F.shape.stretch ha hb hs
  | cat L C R hl hr =>
    have h₁ := hl h.1 ha h.2.2.1 fun _ hv => hs _ (mem_union_left _ hv)
    have h₂ := hr h.2.1 h.2.2.2.1 hb fun _ hv => hs _ (mem_union_right _ hv)
    rw [inner, closedVerts_union]
    exact h₁.join h₂

theorem Dyadic.contact {A B : Tip} (h : Dyadic d n A B T)
    (ha : A = .pt P) (hb : B = .pt Q) (hw : w ∈ T.lines) :
    ∃ X ∈ closedVerts P Q T.inner, height X.x w = X.z := by
  induction h generalizing P Q with
  | @leaf A B u _ _ h₁ _ =>
    subst A
    obtain rfl : w = u := mem_singleton.mp hw
    exact ⟨P, by simp, h₁⟩
  | @fork _ A B C u L R _ h₁ _ _ _ _ hl hr =>
    subst A B
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨P, by simp, h₁⟩
    simp only [Tree.fork, closedVerts_union]
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨X,hx,he⟩ := hl rfl rfl hw
      exact ⟨X,mem_union_left _ hx,he⟩
    · obtain ⟨X,hx,he⟩ := hr rfl rfl hw
      exact ⟨X,mem_union_right _ hx,he⟩

theorem Chain.Fits.contact (h : S.Fits k)
    (ha : S.start = .pt P) (hb : S.finish = .pt Q) (hw : w ∈ S.lines) :
    ∃ X ∈ closedVerts P Q S.inner, height X.x w = X.z := by
  induction S generalizing P Q with
  | one F => exact F.shape.contact ha hb hw
  | cat L C R hl hr =>
    rw [inner, closedVerts_union]
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨X,hx,he⟩ := hl h.1 ha h.2.2.1 hw
      exact ⟨X,mem_union_left _ hx,he⟩
    · obtain ⟨X,hx,he⟩ := hr h.2.1 h.2.2.2.1 hb hw
      exact ⟨X,mem_union_right _ hx,he⟩
end Unbalanced

-- Unbalanced.Drawing.Motion
namespace Unbalanced
open Finset

structure Motion where
  p : Point → Point
  w : Wire → Wire
namespace Motion

def thenDo (e f : Motion) : Motion := ⟨f.p ∘ e.p, f.w ∘ e.w⟩

structure Keeps (e : Motion) (V : Finset Point) (F : Finset Wire) : Prop where
  time : ∀ P ∈ V, ∀ Q ∈ V, P.x < Q.x → (e.p P).x < (e.p Q).x
  slope : ∀ u ∈ F, ∀ v ∈ F, u.slope < v.slope → (e.w u).slope < (e.w v).slope
  hit : ∀ P ∈ V, ∀ u ∈ F, height P.x u = P.z → height (e.p P).x (e.w u) = (e.p P).z
  side : ∀ P ∈ V, ∀ u ∈ F, ∀ d : Bend, d.sign P.z < d.sign (height P.x u) →
    d.sign (e.p P).z < d.sign (height (e.p P).x (e.w u))
namespace Keeps
variable {V W : Finset Point} {F G : Finset Wire} {e f : Motion}
  {P Q : Point} {u v : Wire} {z : ℚ} {d : Bend}

theorem mono (h : e.Keeps V F) (hv : W ⊆ V) (hf : G ⊆ F) : e.Keeps W G :=
  ⟨fun _ hp _ hq => h.time _ (hv hp) _ (hv hq),
    fun _ hu _ hv => h.slope _ (hf hu) _ (hf hv),
    fun _ hp _ hu => h.hit _ (hv hp) _ (hf hu),
    fun _ hp _ hu => h.side _ (hv hp) _ (hf hu)⟩

theorem comp (h : e.Keeps V F) (g : f.Keeps (V.image e.p) (F.image e.w)) :
    (e.thenDo f).Keeps V F := by
  refine ⟨fun P hp Q hq h' => g.time _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)
    (h.time _ hp _ hq h'), fun u hu v hv h' => g.slope _ (mem_image_of_mem _ hu) _
      (mem_image_of_mem _ hv) (h.slope _ hu _ hv h'), ?_, ?_⟩
  · intro P hp u hu hh
    exact g.hit _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hu) (h.hit _ hp _ hu hh)
  · intro P hp u hu d h'
    exact g.side _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hu) d (h.side _ hp _ hu d h')

theorem signed (h : e.Keeps V F) (hu : u ∈ F) (hv : v ∈ F)
    (hs : d.sign u.slope < d.sign v.slope) :
    d.sign (e.w u).slope < d.sign (e.w v).slope := by
  cases d
  · exact h.slope _ hu _ hv hs
  · exact neg_lt_neg (h.slope _ hv _ hu (neg_lt_neg_iff.mp hs))

theorem iff_hit (h : e.Keeps V F) (hp : P ∈ V) (hu : u ∈ F) :
    height (e.p P).x (e.w u) = (e.p P).z ↔ height P.x u = P.z := by
  refine ⟨fun hh => ?_, h.hit _ hp _ hu⟩
  rcases lt_trichotomy P.z (height P.x u) with hs | hs | hs
  · exact ((h.side _ hp _ hu .upper hs).ne hh.symm).elim
  · exact hs.symm
  · exact ((neg_lt_neg_iff.mp (h.side _ hp _ hu .lower (neg_lt_neg hs))).ne hh).elim

theorem weak (h : e.Keeps V F) (hp : P ∈ V) (hu : u ∈ F)
    (hs : d.sign P.z ≤ d.sign (height P.x u)) :
    d.sign (e.p P).z ≤ d.sign (height (e.p P).x (e.w u)) := by
  rcases hs.eq_or_lt with he | hl
  · rw [h.hit _ hp _ hu (Bend.sign_eq_sign.mp he.symm)]
  · exact (h.side _ hp _ hu d hl).le
end Keeps

def tree (e : Motion) (T : Tree) : Tree := ⟨e.w T.root, T.lines.image e.w, T.inner.image e.p⟩

@[simp] theorem tree_leaf (e : Motion) (u : Wire) : e.tree (.leaf u) = .leaf (e.w u) := by
  simp [tree, Tree.leaf]

@[simp] theorem tree_fork (e : Motion) (C : Point) (u : Wire) (L R : Tree) :
    e.tree (.fork C u L R) = .fork (e.p C) (e.w u) (e.tree L) (e.tree R) := by
  simp [tree, Tree.fork, image_union]
end Motion
variable {n : ℕ} {P Q : Point} {T : Tree} {d : Bend} {A B : Tip}
  {V : Finset Point} {F : Finset Wire} {e : Motion} {w : Wire}

theorem closedVerts_subset (hP : P ∈ V) (hQ : Q ∈ V) (h : T.inner ⊆ V) :
    closedVerts P Q T.inner ⊆ V :=
  insert_subset hP (insert_subset hQ h)

theorem Dyadic.move (h : Dyadic d n A B T) (ha : A = .pt P) (hb : B = .pt Q)
    (he : e.Keeps V F) (hv : closedVerts P Q T.inner ⊆ V) (hw : T.lines ⊆ F) :
    Dyadic d n (.pt (e.p P)) (.pt (e.p Q)) (e.tree T) := by
  induction h generalizing P Q with
  | @leaf A B u _ h h₁ h₂ =>
    subst A B
    obtain ⟨t, h₃, h₄⟩ := h
    have hu := hw (mem_singleton_self _)
    have ht := he.time P (hv (by simp)) Q (hv (by simp))
      ((Tip.before_pt.mp h₃).trans (Tip.after_pt.mp h₄))
    obtain ⟨x,hx,hx'⟩ := exists_between ht
    rw [Motion.tree_leaf]
    exact .leaf ⟨_, .inl rfl⟩ ⟨x,hx,hx'⟩ (he.hit _ (hv (by simp)) _ hu h₁)
      (he.hit _ (hv (by simp)) _ hu h₂)
  | @fork _ A B C u L R _ h₁ h₂ _ _ ho hl hr =>
    subst A B
    have hu := hw (mem_insert_self _ _)
    have hp : P ∈ V := hv (by simp)
    have hq : Q ∈ V := hv (by simp)
    simp only [Tree.fork, closedVerts_union, union_subset_iff] at hv
    have hL : L.lines ⊆ F := fun _ h => hw (mem_insert_of_mem (mem_union_left _ h))
    have hR : R.lines ⊆ F := fun _ h => hw (mem_insert_of_mem (mem_union_right _ h))
    rw [Motion.tree_fork]
    refine .fork ⟨_, .inl rfl⟩ (he.hit _ hp _ hu h₁) (he.hit _ hq _ hu h₂)
      (hl rfl rfl hv.1 hL) (hr rfl rfl hv.2 hR) ?_
    intro l hx r hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact he.signed (hR hw) (hL hv) (ho v hv w hw)

theorem Tree.Clears.move (h : T.Clears d A B w)
    (ha : A = .pt P) (hb : B = .pt Q) (he : e.Keeps V F)
    (hv : closedVerts P Q T.inner ⊆ V) (hw : w ∈ F) :
    (e.tree T).Clears d (.pt (e.p P)) (.pt (e.p Q)) (e.w w) := by
  subst A B
  refine ⟨he.weak (hv (by simp)) hw h.1, he.weak (hv (by simp)) hw h.2.1, ?_⟩
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  exact he.side _ (hv (by simp [hy])) _ hw d (h.2.2 Y hy)
end Unbalanced

-- Unbalanced.Drawing.MoveChain
namespace Unbalanced.Chain
open Finset

structure Moved (k : ℕ) (e : Motion) (F : Finset Wire) (P Q : Point) (T U : Chain) : Prop where
  fits : U.Fits k
  start : U.start = .pt (e.p P)
  finish : U.finish = .pt (e.p Q)
  first_d : U.first.d = T.first.d
  last_d : U.last.d = T.last.d
  first_n : U.first.n = T.first.n
  last_n : U.last.n = T.last.n
  first_T : U.first.T = e.tree T.first.T
  last_T : U.last.T = e.tree T.last.T
  lines : U.lines = T.lines.image e.w
  inner : U.inner = T.inner.image e.p
  joints : U.joints = T.joints.image e.p
  admits : ∀ w ∈ F, T.Admits w → U.Admits (e.w w)
variable {k : ℕ} {P Q C : Point} {T U : Chain} {V : Finset Point}
  {F : Finset Wire} {e : Motion}

theorem Fits.move (h : T.Fits k) (ha : T.start = .pt P) (hb : T.finish = .pt Q)
    (he : e.Keeps V F) (hv : closedVerts P Q T.inner ⊆ V) (hw : T.lines ⊆ F) :
    ∃ U, Moved k e F P Q T U := by
  induction T generalizing P Q with
  | one b =>
    let g : Block := ⟨_,_,_,_,_,b.shape.move ha hb he hv hw⟩
    refine ⟨one g, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp [joints]
    intro w hw h
    rcases h with hw' | h | h
    · exact .inl (mem_image_of_mem _ hw')
    · exact .inr (.inl (h.move ha hb he hv hw))
    · exact .inr (.inr (h.move ha hb he hv hw))
  | cat L C R hl hr =>
    obtain ⟨h₁,h₂,hL,hR,hn,ho⟩ := h
    have hc : C ∈ V := hv (by simp [inner])
    rw [inner, closedVerts_union, union_subset_iff] at hv
    have hwl : L.lines ⊆ F := subset_union_left.trans hw
    have hwr : R.lines ⊆ F := subset_union_right.trans hw
    obtain ⟨A,hA⟩ := hl h₁ ha hL hv.1 hwl
    obtain ⟨B,hB⟩ := hr h₂ hR hb hv.2 hwr
    refine ⟨cat A (e.p C) B, ?_, hA.start, hB.finish, hA.first_d, hB.last_d, hA.first_n,
      hB.last_n, hA.first_T, hB.last_T, ?_, ?_, ?_, ?_⟩
    · refine ⟨hA.fits,hB.fits,hA.finish,hB.start,?_,?_⟩
      · rw [hA.last_d, hB.first_n]; exact hn
      intro l hl' hcl r hr' hcr
      rw [hA.last_T] at hl'
      rw [hB.first_T] at hr'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hl'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hr'
      have hfu := hwl (L.last_subset hu)
      have hfv := hwr (R.first_subset hv)
      rw [hA.last_d]
      exact he.signed hfv hfu (ho _ hu ((he.iff_hit hc hfu).mp hcl)
        _ hv ((he.iff_hit hc hfv).mp hcr))
    · simp only [lines, hA.lines, hB.lines, image_union]
    · simp only [inner, hA.inner, hB.inner, image_insert, image_union]
    · simp only [joints, hA.joints, hB.joints, image_insert, image_union]
    · intro w hw' had
      refine ⟨hA.admits w hw' had.1, hB.admits w hw' had.2.1, ?_⟩
      intro hh hl' hr'
      rw [hA.last_T] at hl' ⊢
      rw [hB.first_T] at hr' ⊢
      have hh' := had.2.2 ((he.iff_hit hc hw').mp hh)
        (fun h => hl' (mem_image_of_mem _ h)) (fun h => hr' (mem_image_of_mem _ h))
      have hu := hwl L.last_root
      have hv := hwr R.first_root
      exact hh'.imp
        (fun hh => ⟨he.slope _ hw' _ hu hh.1, he.slope _ hw' _ hv hh.2⟩)
        (fun hh => ⟨he.slope _ hu _ hw' hh.1, he.slope _ hv _ hw' hh.2⟩)

theorem Moved.verts (h : Moved k e F P Q T U) :
    closedVerts (e.p P) (e.p Q) U.inner = (closedVerts P Q T.inner).image e.p := by
  rw [h.inner]
  simp only [closedVerts, image_insert]
end Unbalanced.Chain

-- Unbalanced.Drawing.Position
namespace Unbalanced
open Finset

def diag (x : ℚ) : Point := ⟨x,x⟩

def OnH (P : Point) : Prop := P.z = P.x
instance (P : Point) : Decidable (OnH P) := inferInstanceAs (Decidable (P.z = P.x))

@[simp] theorem on_diag (x : ℚ) : OnH (diag x) := rfl

def Desc (w : Wire) : Prop := w.slope < 1
instance (w : Wire) : Decidable (Desc w) := inferInstanceAs (Decidable (w.slope < 1))

def Flight (α L : ℚ) (w : Wire) := |w.slope| < α ∨ L < w.slope

structure Range (α L : ℚ) : Prop where
  pos : 0 < α
  small : α < 1/2
  steep : 2 < L
  room : L < 3
variable {α β L M : ℚ} {u w : Wire} {P Q : Point}

theorem Flight.low (h : Flight α L w) (hL : 2 < L) (hd : Desc w) : |w.slope| < α :=
  h.resolve_right fun hl => (lt_trans (by linarith : 1 < L) hl).not_gt hd

theorem Flight.high (h : Flight α L w) (ha : α < 1/2) (hd : ¬Desc w) : L < w.slope :=
  h.resolve_left fun hl => hd (by unfold Desc; linarith [le_abs_self w.slope])

theorem Flight.min (h : Flight α L w) (hr : Range α L) : -α < w.slope :=
  h.elim (fun h => (abs_lt.mp h).1) fun _ => by linarith [hr.pos,hr.steep]

theorem Flight.transverse (h : Flight α L w) (hr : Range α L) : w.slope ≠ 1 := by
  rcases h with h | h <;> intro he
  · rw [he, abs_one] at h; linarith [hr.small]
  · linarith [hr.steep]

def Flanks (P Q : Point) (w : Wire) :=
  if Desc w then P.z < height P.x w ∧ height Q.x w < Q.z
  else height P.x w < P.z ∧ Q.z < height Q.x w

theorem Flanks.free (h : Flanks P Q w) : height P.x w ≠ P.z ∧ height Q.x w ≠ Q.z := by
  unfold Flanks at h
  split at h
  · exact ⟨h.1.ne',h.2.ne⟩
  · exact ⟨h.1.ne,h.2.ne'⟩

structure Picture where
  A : Point
  B : Point
  V : Finset Point
  F : Finset Wire
  src : Finset Point
namespace Picture

def descending (D : Picture) := D.F.filter Desc

def map (D : Picture) (e : Motion) : Picture where
  A := e.p D.A
  B := e.p D.B
  V := D.V.image e.p
  F := D.F.image e.w
  src := D.src.image e.p

structure Position (D : Picture) (α L : ℚ) : Prop where
  range : Range α L
  span : Stretch (-α) D.A D.B D.V
  start : OnH D.A
  finish : OnH D.B
  under : ∀ P ∈ D.V, P.z ≤ P.x
  flight : ∀ w ∈ D.F, Flight α L w
  contact : ∀ w ∈ D.F, ∃ P ∈ D.V, height P.x w = P.z
  anchor : ∀ P ∈ D.V, OnH P → ∀ u ∈ D.F, height P.x u = P.z →
    ∀ w ∈ D.F, height P.x w = P.z → u = w
  flanks : ∀ w ∈ D.F, Flanks D.A D.B w
  sources : D.src ⊆ D.V

structure Change (D : Picture) (e : Motion) : Prop where
  keeps : e.Keeps D.V D.F
  onH : ∀ P ∈ D.V, OnH (e.p P) ↔ OnH P
  type : ∀ w ∈ D.F, Desc (e.w w) ↔ Desc w
variable {D : Picture} {e : Motion}

theorem Position.free (h : D.Position α L) (w) (hw : w ∈ D.F) :
    height D.A.x w ≠ D.A.z ∧ height D.B.x w ≠ D.B.z := (h.flanks _ hw).free

theorem Position.inj (h : D.Position α L) (he : e.Keeps D.V D.F) : Set.InjOn e.p ↑D.V := by
  intro P hp Q hq h'
  have heq := congrArg Point.x h'
  apply h.span.inj hp hq
  rcases lt_trichotomy P.x Q.x with ht | ht | ht
  · exact ((he.time P hp Q hq ht).ne heq).elim
  · exact ht
  · exact ((he.time Q hq P hp ht).ne heq.symm).elim

theorem Position.card_src (h : D.Position α L) (he : e.Keeps D.V D.F) :
    (D.map e).src.card = D.src.card :=
  card_image_of_injOn ((h.inj he).mono (coe_subset.mpr h.sources))

theorem Position.transport (h : D.Position α L) (hr : Range β M) (he : D.Change e)
    (hu : ∀ P ∈ D.V, (e.p P).z ≤ (e.p P).x)
    (hs : ∀ P ∈ D.V, ∀ Q ∈ D.V, P.x < Q.x → -β < secant (e.p P) (e.p Q))
    (hf : ∀ w ∈ D.F, Flight β M (e.w w)) : (D.map e).Position β M := by
  have ht := he.keeps.time
  have weak (P) (hp : P ∈ D.V) (Q) (hq : Q ∈ D.V) (hle : P.x ≤ Q.x) :
      (e.p P).x ≤ (e.p Q).x := by
    rcases hle.eq_or_lt with h' | h'
    · rw [h.span.inj hp hq h']
    · exact (ht P hp Q hq h').le
  have ha := h.span.left
  have hb := h.span.right
  refine ⟨hr, ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, ht _ ha _ hb h.span.time,
    ?_, ?_, ?_⟩, (he.onH _ ha).mpr h.start, (he.onH _ hb).mpr h.finish,
    ?_, ?_, ?_, ?_, ?_, image_subset_image h.sources⟩
  · intro X hx
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
    exact ⟨weak _ ha _ hp (h.span.span _ hp).1, weak _ hp _ hb (h.span.span _ hp).2⟩
  · intro X hx Y hy hh
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hy
    rcases lt_trichotomy P.x Q.x with ht' | ht' | ht'
    · exact ((ht P hp Q hq ht').ne hh).elim
    · rw [h.span.inj hp hq ht']
    · exact ((ht Q hq P hp ht').ne hh.symm).elim
  · intro X hx Y hy hh
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hy
    exact hs P hp Q hq (lt_of_not_ge fun h' => hh.not_ge (weak _ hq _ hp h'))
  · intro X hx
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
    exact hu P hp
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact hf w hw
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨P,hp,h'⟩ := h.contact _ hw
    exact ⟨_,mem_image_of_mem _ hp,he.keeps.hit _ hp _ hw h'⟩
  · intro X hx hd u hu h₁ v hv h₂
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact congrArg e.w (h.anchor _ hp ((he.onH _ hp).mp hd) _ hw
      ((he.keeps.iff_hit hp hw).mp h₁) _ hz ((he.keeps.iff_hit hp hz).mp h₂))
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have h' := h.flanks w hw
    by_cases hd : Desc w <;> simp only [Flanks, he.type _ hw, hd, ↓reduceIte] at h' ⊢
    · exact ⟨he.keeps.side _ ha _ hw .upper h'.1,
        neg_lt_neg_iff.mp (he.keeps.side _ hb _ hw .lower (neg_lt_neg h'.2))⟩
    · exact ⟨neg_lt_neg_iff.mp (he.keeps.side _ ha _ hw .lower (neg_lt_neg h'.1)),
        he.keeps.side _ hb _ hw .upper h'.2⟩
end Picture
end Unbalanced

-- Unbalanced.Grid.Curvature
namespace Unbalanced.Grid
open Filter Finset
open scoped Topology

structure Side where
  T : ℚ
  c : ℚ
  h : ℚ
  σ : ℚ
  positive : 0 < T
  unit : σ * σ = 1
  orientation : σ * (1 - T * c) < 0
namespace Side
variable (s : Side)

def r := -s.σ * s.T / 2

def along := 1 - s.T * s.c

def den (p u : ℚ) := 1 + u * s.T * s.c + p * s.h

def z (p u : ℚ) := (u * s.T - p * s.r) / s.den p u

def val (p u : ℚ) :=
  s.σ * (p ^ 2 / 4) * (s.r + s.h * s.z p u) - u * s.z p u

def tangent (p u : ℚ) :=
  s.σ * (p ^ 2 / 4) * s.h - u -
    s.z p u * s.den p u / (s.T * (1 - s.c * s.z p u))

def gap (p u q v : ℚ) :=
  s.val p u + s.tangent p u * (s.z q v - s.z p u) - s.val q v

def Regular (p u : ℚ) := 0 < s.den p u ∧ 0 < 1 - s.c * s.z p u
variable {s} {p q u v : ℚ}

theorem z_mul (h : s.Regular p u) :
    s.z p u * s.den p u = u * s.T - p * s.r :=
  div_mul_cancel₀ _ h.1.ne'

theorem z_diff (hu : s.Regular p u) (hv : s.Regular p v) :
    (s.z p v - s.z p u) * s.den p u =
      (v - u) * (s.T * (1 - s.c * s.z p v)) := by
  have h₁ := z_mul hu
  have h₂ := z_mul hv
  unfold den at h₁ h₂ ⊢
  linarith

theorem z_inj (hu : s.Regular p u) (hv : s.Regular p v) (hne : v ≠ u) :
    s.z p v ≠ s.z p u := by
  have h := z_diff hu hv
  have hn := mul_ne_zero (sub_ne_zero.mpr hne) (mul_pos s.positive hv.2).ne'
  rw [← h] at hn
  exact sub_ne_zero.mp (left_ne_zero_of_mul hn)

theorem gap_same (hu : s.Regular p u) (hv : s.Regular p v) (hne : v ≠ u) :
    0 < s.gap p u p v := by
  have h₁ := mul_pos s.positive hu.2
  have h₂ := mul_pos s.positive hv.2
  have he : v - u = (s.z p v - s.z p u) * s.den p u / (s.T * (1 - s.c * s.z p v)) :=
    (eq_div_iff h₂.ne').mpr (z_diff hu hv).symm
  have hid : s.gap p u p v =
      (s.z p v - s.z p u) ^ 2 * s.den p u /
        (s.T * (1 - s.c * s.z p u) * (1 - s.c * s.z p v)) := by
    calc
      _ = (v - u) * s.z p v -
          s.z p u * s.den p u / (s.T * (1 - s.c * s.z p u)) * (s.z p v - s.z p u) := by
            unfold gap val tangent
            ring
      _ = _ := by
        rw [he]
        have ht := s.positive.ne'
        have ha := hu.2.ne'
        have hb := hv.2.ne'
        have aux : ∀ a b t d c : ℚ, t ≠ 0 → 1 - c * a ≠ 0 → 1 - c * b ≠ 0 →
            (b-a)*d / (t*(1-c*b)) * b - a*d / (t*(1-c*a)) * (b-a) =
              (b-a)^2*d/(t*(1-c*a)*(1-c*b)) := by
          intro a b t d c h₀ h₁' h₂'
          generalize he₁ : 1 - c * a = A at *
          generalize he₂ : 1 - c * b = B at *
          field_simp
          rw [← he₁, ← he₂]
          ring
        exact aux _ _ _ _ _ ht ha hb
  rw [hid]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (z_inj hu hv hne))) hu.1)
    (mul_pos h₁ hv.2)
variable (s)

def Z (a δ : ℚ) := -a * s.r / (1 + δ * a * s.h)

def V (a δ : ℚ) := s.σ * (a ^ 2 / 4) * (s.r + δ * s.h * s.Z a δ)

def D (a δ : ℚ) := s.σ * δ * (a ^ 2 / 4) * s.h -
  s.Z a δ * (1 + δ * a * s.h) / (s.T * (1 - δ * s.c * s.Z a δ))

def centreGap (a b δ : ℚ) :=
  s.V a δ + s.D a δ * (s.Z b δ - s.Z a δ) - s.V b δ

theorem z_scale (a δ : ℚ) : s.z (δ*a) 0 = δ * s.Z a δ := by
  simp only [z, den, Z, zero_mul, add_zero, zero_sub]
  ring

theorem val_scale (a δ : ℚ) : s.val (δ*a) 0 = δ ^ 2 * s.V a δ := by
  rw [val, z_scale, V]
  ring

theorem tangent_scale (a δ : ℚ) : s.tangent (δ*a) 0 = δ * s.D a δ := by
  rw [tangent, z_scale, D, den]
  simp only [zero_mul, add_zero, sub_zero, show s.c * (δ * s.Z a δ) = δ * s.c * s.Z a δ by ring]
  ring

theorem gap_scale (a b δ : ℚ) :
    s.gap (δ*a) 0 (δ*b) 0 = δ ^ 2 * s.centreGap a b δ := by
  rw [gap, val_scale, val_scale, tangent_scale, z_scale, z_scale, centreGap]
  ring

theorem Z_zero (a : ℚ) : s.Z a 0 = a * s.σ * s.T / 2 := by simp [Z, r]; ring

theorem V_zero (a : ℚ) : s.V a 0 = -a ^ 2 * s.T / 8 := by
  simp only [V, r, zero_mul, add_zero]
  linear_combination -(a ^ 2 * s.T / 8) * s.unit

theorem D_zero (a : ℚ) : s.D a 0 = -a * s.σ / 2 := by
  have h := s.positive.ne'
  simp only [D, zero_mul, mul_zero, add_zero, sub_zero, mul_one, zero_sub, Z_zero]
  field_simp

theorem centreGap_zero (a b : ℚ) : s.centreGap a b 0 = s.T * (a - b) ^ 2 / 8 := by
  rw [centreGap, V_zero, V_zero, D_zero, Z_zero, Z_zero]
  linear_combination (a * (a - b) * s.T / 4) * s.unit
end Side
end Unbalanced.Grid

-- Unbalanced.Small
namespace Unbalanced
open Filter
open scoped Topology

abbrev smallPos : Filter ℚ := 𝓝[>] (0:ℚ)

theorem eventually_pos : ∀ᶠ x in smallPos, 0 < x := self_mem_nhdsWithin

theorem eventually_small {P : ℚ → Prop} (h : ∀ᶠ x in 𝓝 (0:ℚ), P x) :
    ∀ᶠ x in smallPos, P x := h.filter_mono nhdsWithin_le_nhds

theorem eventually_abs {P : ℚ → Prop} (h : ∀ᶠ x in 𝓝 (0:ℚ), P x) :
    ∀ᶠ η in smallPos, ∀ x : ℚ, |x| ≤ η → P x := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [eventually_small (gt_mem_nhds hu),
    eventually_small (gt_mem_nhds (neg_pos.mpr hl))] with η (h₁ : η < u) (h₂ : η < -l) x hx
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  apply hsub
  exact ⟨by linarith, hx₂.trans_lt h₁⟩

theorem eventually_box {P : ℚ → ℚ → Prop}
    (h : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), P t.1 t.2) :
    ∀ᶠ η in smallPos, ∀ x y : ℚ, |x| ≤ η → |y| ≤ η → P x y := by
  rw [nhds_prod_eq] at h
  obtain ⟨A, ha, B, hb, hab⟩ := eventually_prod_iff.mp h
  filter_upwards [eventually_abs ha, eventually_abs hb] with η ha' hb' x y hx hy
  exact hab (ha' x hx) (hb' y hy)

theorem eventually_two {P : ℚ × ℚ → Prop}
    (h : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), P t) :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos, P (r, ε) := by
  rw [nhds_prod_eq] at h
  exact eventually_curry_iff.mp (h.filter_mono
    (curry_le_prod.trans (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)))
end Unbalanced

-- Unbalanced.Grid.Spacing
namespace Unbalanced.Grid
open Filter Finset
open scoped Topology

def tilt (m : ℚ) := m / (1 - m)

@[simp] theorem tilt_zero : tilt 0 = 0 := by simp [tilt]

theorem tilt_inj {m n : ℚ} (hm : m < 1) (hn : n < 1) (hne : m ≠ n) : tilt m ≠ tilt n := by
  intro he
  have := (div_eq_div_iff (sub_pos.mpr hm).ne' (sub_pos.mpr hn).ne').mp he
  exact hne (by linarith)
namespace Side
variable (s : Side)

theorem separated {a b : ℚ} (hab : a ≠ b) :
    ∀ᶠ δ in smallPos, 0 < s.gap (δ*a) 0 (δ*b) 0 := by
  have h : ∀ᶠ δ in 𝓝 (0:ℚ), 0 < s.centreGap a b δ := by
    apply ContinuousAt.eventually_lt
    · fun_prop
    · have ht := s.positive.ne'
      unfold centreGap V D Z
      fun_prop (disch := simp [ht])
    · rw [centreGap_zero]
      exact div_pos (mul_pos s.positive (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))) (by norm_num)
  filter_upwards [eventually_pos, eventually_small h] with δ hδ hh
  rw [gap_scale]
  exact mul_pos (pow_pos hδ _) hh

def Close (τ p u : ℚ) : Prop :=
  s.Regular p u ∧ |s.z p u| < τ ∧ |s.along * s.z p u| < τ
variable {s} {τ p q : ℚ}

theorem close_zero (s : Side) (hτ : 0 < τ) : s.Close τ 0 0 := by
  simp [Close, Regular, z, den, hτ]

theorem eventually_close {α : Type*} [TopologicalSpace α] {a : α} {P U : α → ℚ}
    (hp : ContinuousAt P a) (hu : ContinuousAt U a) (h : s.Close τ (P a) (U a)) :
    ∀ᶠ x in 𝓝 a, s.Close τ (P x) (U x) := by
  have hd : ContinuousAt (fun x => s.den (P x) (U x)) a := by unfold den; fun_prop
  have hz : ContinuousAt (fun x => s.z (P x) (U x)) a := by
    unfold z
    fun_prop (disch := exact h.1.1.ne')
  unfold Close Regular
  simp only [eventually_and]
  exact ⟨⟨ContinuousAt.eventually_lt (by fun_prop) hd h.1.1,
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h.1.2⟩,
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h.2.1,
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h.2.2⟩

theorem gap_continuous {α : Type*} [TopologicalSpace α] {a : α} {U V : α → ℚ}
    (hu : ContinuousAt U a) (hv : ContinuousAt V a)
    (hp : s.Regular p (U a)) (hq : s.Regular q (V a)) :
    ContinuousAt (fun x => s.gap p (U x) q (V x)) a := by
  have ht := s.positive.ne'
  have h₁ : ContinuousAt (fun x => s.z p (U x)) a := by
    unfold z den
    fun_prop (disch := exact hp.1.ne')
  have h₂ : ContinuousAt (fun x => s.z q (V x)) a := by
    unfold z den
    fun_prop (disch := exact hq.1.ne')
  have h₃ : ContinuousAt (fun x => s.den p (U x)) a := by unfold den; fun_prop
  unfold gap val tangent
  fun_prop (disch := exact (mul_pos s.positive hp.2).ne')
variable (s)

def Spaced (G : Finset ℚ) (τ η : ℚ) : Prop :=
  (∀ p ∈ G, ∀ m : ℚ, |m| ≤ η → s.Close τ p (tilt m)) ∧
  ∀ p ∈ G, ∀ q ∈ G, ∀ m n : ℚ, |m| ≤ η → |n| ≤ η →
    p ≠ q ∨ m ≠ n → 0 < s.gap p (tilt m) q (tilt n)

theorem spacing (A : Finset ℚ) (hτ : 0 < τ) :
    ∀ᶠ δ in smallPos, ∀ᶠ η in smallPos, s.Spaced (A.image (δ * ·)) τ η := by
  have hclose : ∀ᶠ δ in smallPos, ∀ a ∈ A, s.Close τ (δ*a) 0 := by
    refine (eventually_all_finset _).mpr fun a _ => eventually_small ?_
    apply eventually_close (U := fun _ => 0) (by fun_prop) (by fun_prop)
    simpa using s.close_zero hτ
  have hsep : ∀ᶠ δ in smallPos, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 0 < s.gap (δ*a) 0 (δ*b) 0 := by
    refine (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun b _ => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact (s.separated h).mono fun _ hh _ => hh
  filter_upwards [hclose, hsep] with δ hc hg
  have hnear : ∀ᶠ η in smallPos, ∀ a ∈ A, ∀ m : ℚ, |m| ≤ η → s.Close τ (δ*a) (tilt m) := by
    refine (eventually_all_finset _).mpr fun a ha => eventually_abs ?_
    apply eventually_close (P := fun _ => δ*a) (by fun_prop) (by unfold tilt; fun_prop (disch := norm_num))
    simpa using hc a ha
  have hfar : ∀ᶠ η in smallPos, ∀ a ∈ A, ∀ b ∈ A, ∀ m n : ℚ, |m| ≤ η → |n| ≤ η →
      a ≠ b → 0 < s.gap (δ*a) (tilt m) (δ*b) (tilt n) := by
    refine (eventually_all_finset _).mpr fun a ha => (eventually_all_finset _).mpr fun b hb =>
      eventually_box ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h' => (h' hab).elim
    have hh : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), 0 < s.gap (δ*a) (tilt t.1) (δ*b) (tilt t.2) := by
      apply ContinuousAt.eventually_lt
      · fun_prop
      · apply gap_continuous
        · unfold tilt; fun_prop (disch := norm_num)
        · unfold tilt; fun_prop (disch := norm_num)
        · simpa using (hc a ha).1
        · simpa using (hc b hb).1
      · simpa using hg a ha b hb hab
    exact hh.mono fun _ h _ => h
  filter_upwards [hnear, hfar, eventually_small (gt_mem_nhds (by norm_num : (0:ℚ) < 1))]
    with η hn hf (hη : η < 1)
  constructor
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact hn a ha
  · intro p hp q hq m n hm hnn hor
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
    by_cases hab : a = b
    · subst b
      exact gap_same (hn a ha m hm).1 (hn a ha n hnn).1
        (tilt_inj ((le_abs_self n).trans hnn |>.trans_lt hη)
          ((le_abs_self m).trans hm |>.trans_lt hη) (hor.resolve_left (by simp)).symm)
    · exact hf a ha b hb m n hm hnn hab
end Side
end Unbalanced.Grid

-- Unbalanced.Grid.Intersection
namespace Unbalanced.Grid

structure Lin2 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
namespace Lin2
variable (M : Lin2)

def det := M.a * M.d - M.b * M.c

def X := (M.e * M.d - M.b * M.f) / M.det

def Y := (M.a * M.f - M.e * M.c) / M.det

theorem solve (h : M.det ≠ 0) :
    M.a * M.X + M.b * M.Y = M.e ∧ M.c * M.X + M.d * M.Y = M.f := by
  unfold X Y
  constructor <;> field_simp <;> unfold det <;> ring
end Lin2
namespace Side
variable (s : Side)

def H (P : Point) := (P.x - P.z) / s.T + s.c * P.z - 1

def I (P : Point) := s.r + s.h * P.z + (1 + s.r) * s.H P

def Meets (p u v ε : ℚ) (P : Point) : Prop :=
  P.z - u * (P.x - P.z) - v + p * (s.I P - s.σ * ε * u * P.z) = 0 ∧
  s.H P + s.σ * ε * u * P.z = ε * (p^2/4) * (s.I P - s.σ * ε * u * P.z)

def sys (p u v ε : ℚ) : Lin2 :=
  ⟨s.den p u - p * s.σ * ε * u, ε * (p * (1 + s.r) - u * s.T),
    s.σ * u - (p^2/4) * (s.h - s.σ * ε * u), 1 - ε * (p^2/4) * (1+s.r),
    u * s.T + v - p * s.r, (p^2/4) * s.r⟩

def point (p u v ε : ℚ) : Point :=
  let M := s.sys p u v ε
  ⟨s.T + s.along * M.X + s.T * ε * M.Y, M.X⟩

def disp (p u v ε : ℚ) : ℚ := s.σ * (s.sys p u v ε).Y
variable {s} {p q u v ε : ℚ}

theorem point_H : s.H (s.point p u v ε) = ε * (s.sys p u v ε).Y := by
  have ht := s.positive.ne'
  dsimp only [point, H, along]
  field_simp
  ring

theorem meets (hd : (s.sys p u v ε).det ≠ 0) :
    s.Meets p u v ε (s.point p u v ε) := by
  obtain ⟨h₁, h₂⟩ := (s.sys p u v ε).solve hd
  rw [Meets, I, point_H]
  simp only [point, along]
  generalize (s.sys p u v ε).X = x, (s.sys p u v ε).Y = y at *
  dsimp only [sys, den] at h₁ h₂
  constructor
  · linear_combination h₁
  · linear_combination ε * h₂

@[simp] theorem det_zero : (s.sys p u v 0).det = s.den p u := by
  simp [sys, Lin2.det]

@[simp] theorem X_zero : (s.sys p u 0 0).X = s.z p u := by
  rw [Lin2.X, det_zero]
  simp [sys, z]

theorem disp_zero (h : s.Regular p u) : s.disp p u 0 0 = s.val p u := by
  have hh : (s.sys p u 0 0).det ≠ 0 := by rw [det_zero]; exact h.1.ne'
  have he := ((s.sys p u 0 0).solve hh).2
  rw [X_zero] at he
  unfold disp val
  generalize (s.sys p u 0 0).Y = y at *
  dsimp only [sys] at he
  linear_combination s.σ * he - u * s.z p u * s.unit

@[simp] theorem point_zero :
    s.point p u 0 0 = ⟨s.T + s.along * s.z p u, s.z p u⟩ := by
  simp [point]

def axis (s : Side) (p u ε : ℚ) := s.along + s.T * ε * s.σ * s.tangent p u

@[simp] theorem axis_zero : s.axis p u 0 = s.along := by simp [axis]

theorem support {w b : ℚ} (hε : 0 < ε) (ha : s.σ * s.axis p u ε < 0)
    (hg : s.disp q w b ε < s.disp p u v ε + s.tangent p u *
      ((s.point q w b ε).z - (s.point p u v ε).z)) :
    (s.point q w b ε).z < height (s.point q w b ε).x
      (through (s.point p u v ε) (1 / s.axis p u ε)) := by
  have hx : s.axis p u ε ≠ 0 := right_ne_zero_of_mul ha.ne
  have hn := mul_neg_of_neg_of_pos ha (mul_pos s.positive hε)
  have he := mul_lt_mul_of_neg_left hg hn
  rw [height_through]
  rw [← sub_lt_iff_lt_add', one_div, inv_mul_eq_div]
  rw [← mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hx)]
  rw [sq, ← mul_assoc (_ / _), div_mul_cancel₀ _ hx]
  have coord (a t c : ℚ) : (s.point a t c ε).x =
      s.T + s.along * (s.point a t c ε).z + s.T * ε * s.σ * s.disp a t c ε := by
    dsimp only [point, disp]
    rw [← mul_assoc, mul_assoc (_ * ε), s.unit, mul_one]
  rw [coord, coord]
  unfold axis at he ⊢
  linear_combination he
end Side
end Unbalanced.Grid

-- Unbalanced.Grid.Affine
namespace Unbalanced.Grid

structure Map where
  P : ℚ
  R : ℚ
  d : ℚ
  c : ℚ
namespace Map
variable (f : Map)

def det := 1 + f.P + f.R + f.P * f.d

def inv (Q : Point) : Point :=
  ⟨(1 + f.P) * Q.x + (f.R - f.d) * Q.z - f.c,
   f.P * Q.x + (1 + f.R) * Q.z - f.c⟩

def mat (r : ℚ) (Q : Point) : Lin2 :=
  ⟨1 + f.P, f.R - f.d, f.P, 1 + f.R, r * Q.x + f.c, r * Q.z + f.c⟩

def pt (r : ℚ) (Q : Point) : Point := ⟨(f.mat r Q).X, (f.mat r Q).Y⟩

def time (m : ℚ) := 1 + f.R - m * (f.R - f.d)

def rise (m : ℚ) := m * (1 + f.P) - f.P

def slope (m : ℚ) := f.rise m / f.time m

def line (r : ℚ) (w : Wire) : Wire :=
  ⟨f.slope w.slope, (r * w.intercept + (1 - w.slope) * f.c) / f.time w.slope⟩

@[simp] theorem slope_line (r : ℚ) (w : Wire) : (f.line r w).slope = f.slope w.slope := rfl

@[simp] theorem mat_det (r : ℚ) (Q : Point) : (f.mat r Q).det = f.det := by
  dsimp only [mat, Lin2.det, det]
  ring
variable {f} {r a b : ℚ} {w : Wire} {Q R : Point}

theorem inv_pt (hf : f.det ≠ 0) (r : ℚ) (Q : Point) :
    f.inv (f.pt r Q) = ⟨r * Q.x, r * Q.z⟩ := by
  obtain ⟨h₁, h₂⟩ := (f.mat r Q).solve (by rw [mat_det]; exact hf)
  apply Point.ext <;> dsimp only [inv, pt]
  · exact sub_eq_of_eq_add h₁
  · exact sub_eq_of_eq_add h₂

theorem residual (ht : f.time w.slope ≠ 0) (r : ℚ) (Q : Point) :
    f.time w.slope * (Q.z - height Q.x (f.line r w)) =
      (f.inv Q).z - w.slope * (f.inv Q).x - r * w.intercept := by
  dsimp only [height, line, slope]
  rw [mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ ht, mul_div_cancel₀ _ ht]
  dsimp only [inv, rise, time]
  ring

theorem residual_pt (hf : f.det ≠ 0) (ht : f.time w.slope ≠ 0) (r : ℚ) (Q : Point) :
    f.time w.slope * ((f.pt r Q).z - height (f.pt r Q).x (f.line r w)) =
      r * (Q.z - height Q.x w) := by
  rw [residual ht, inv_pt hf]
  dsimp only [height]
  ring

theorem incidence (hf : f.det ≠ 0) (ht : f.time w.slope ≠ 0) (r : ℚ)
    (h : height Q.x w = Q.z) :
    height (f.pt r Q).x (f.line r w) = (f.pt r Q).z := by
  have he := residual_pt hf ht r Q
  rw [h, sub_self, mul_zero] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht)).symm

theorem compare (hf : f.det ≠ 0) (ht : 0 < f.time w.slope) (hr : 0 < r)
    (Q : Point) :
    (height (f.pt r Q).x (f.line r w) < (f.pt r Q).z ↔ height Q.x w < Q.z) ∧
    ((f.pt r Q).z < height (f.pt r Q).x (f.line r w) ↔ Q.z < height Q.x w) := by
  have he := residual_pt hf ht.ne' r Q
  constructor <;> conv =>
    lhs
    rw [← mul_lt_mul_iff_right₀ ht]
  all_goals
    conv =>
      rhs
      rw [← mul_lt_mul_iff_right₀ hr]
    constructor <;> intro <;> linarith

theorem slope_lt (hf : 0 < f.det) (ha : 0 < f.time a) (hb : 0 < f.time b) (hab : a < b) :
    f.slope a < f.slope b := by
  apply (div_lt_div_iff₀ ha hb).mpr
  have he := mul_pos (sub_pos.mpr hab) hf
  unfold time rise det at *
  linarith

theorem time_eq (hf : f.det ≠ 0) (r : ℚ) (h : Q.x < R.x) :
    ((f.pt r R).x - (f.pt r Q).x) * f.det =
      r * ((R.x - Q.x) * f.time (secant Q R)) := by
  have he : (R.x - Q.x) * secant Q R = R.z - Q.z := mul_div_cancel₀ _ (sub_pos.mpr h).ne'
  simp only [pt, Lin2.X, mat_det]
  rw [sub_mul, div_mul_cancel₀ _ hf, div_mul_cancel₀ _ hf]
  dsimp only [mat, time]
  linear_combination r * (f.R - f.d) * he

theorem forward (hf : 0 < f.det) (hr : 0 < r) (ht : 0 < f.time (secant Q R))
    (h : Q.x < R.x) : (f.pt r Q).x < (f.pt r R).x := by
  rw [← sub_pos, ← mul_pos_iff_of_pos_right hf, time_eq hf.ne' r h]
  exact mul_pos hr (mul_pos (sub_pos.mpr h) ht)

theorem secant_pt (hf : 0 < f.det) (hr : 0 < r) (ht : 0 < f.time (secant Q R))
    (h : Q.x < R.x) : secant (f.pt r Q) (f.pt r R) = f.slope (secant Q R) := by
  exact secant_eq (forward hf hr ht h).ne (w := f.line r (chord Q R))
    (incidence hf.ne' ht.ne' _ (chord_left Q R))
    (incidence hf.ne' ht.ne' _ (chord_right h.ne))

theorem diagonal (hf : f.det ≠ 0) (hd : f.d = 0) (r : ℚ) (Q : Point) :
    (f.pt r Q).x - (f.pt r Q).z = r * (Q.x - Q.z) := by
  have he := congrArg (fun A : Point => A.x - A.z) (inv_pt hf r Q)
  dsimp only [inv] at he
  rw [hd] at he
  linarith

theorem centre (hd : f.d = 0) (Q : Point) :
    f.pt 0 Q = ⟨f.c / f.det, f.c / f.det⟩ := by
  simp only [pt, Lin2.X, Lin2.Y, mat_det]
  simp only [mat, zero_mul, zero_add, hd]
  apply Point.ext <;> dsimp <;> congr 1 <;> ring

structure Good (L L' : ℚ) (f : Map) : Prop where
  pos : 0 < f.det
  growth : f.R < f.d
  base : 0 < f.time (-1)
  steep : L < f.slope L'
namespace Good
variable {L L' : ℚ} (hg : f.Good L L')
include hg

theorem time_pos (ha : -1 ≤ a) : 0 < f.time a := by
  have h := hg.base
  unfold time at *
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hg.growth.le)]

theorem strict (ha : -1 ≤ a) (hab : a < b) : f.slope a < f.slope b :=
  slope_lt hg.pos (hg.time_pos ha) (hg.time_pos (ha.trans hab.le)) hab

theorem large (hl : -1 ≤ L') (ha : L' < a) : L < f.slope a :=
  hg.steep.trans (hg.strict hl ha)
end Good
end Map
end Unbalanced.Grid

-- Unbalanced.Grid.Concavity
namespace Unbalanced.Grid
open Filter Finset
open scoped Topology

def offset (w : Wire) := w.intercept / (1 - w.slope)
namespace Side
variable (s : Side)

def site (r ε : ℚ) (i : ℚ × Wire) :=
  s.point i.1 (tilt i.2.slope) (r * offset i.2) ε

def sites (G : Finset ℚ) (F : Finset Wire) (r ε : ℚ) :=
  (G ×ˢ F).image (s.site r ε)

def Near (τ : ℚ) (P : Point) := |P.x - s.T| < τ ∧ |P.z| < τ

structure EndData (G : Finset ℚ) (F : Finset Wire) (τ l h r ε : ℚ) : Prop where
  meets : ∀ i ∈ G ×ˢ F, s.Meets i.1 (tilt i.2.slope) (r * offset i.2) ε (s.site r ε i)
  near : ∀ P ∈ s.sites G F r ε, s.Near τ P
  times : Set.InjOn (fun i => (s.site r ε i).x) ↑(G ×ˢ F)
  concave : ConcaveSites l h (s.sites G F r ε)
variable {s} {τ l h η p q u v : ℚ}

theorem continuous_sys (h : s.Regular p u) (b : ℚ) :
    ContinuousAt (fun t : ℚ × ℚ => (s.sys p u (t.1*b) t.2).det) (0,0) ∧
    ContinuousAt (fun t : ℚ × ℚ => (s.point p u (t.1*b) t.2).x) (0,0) ∧
    ContinuousAt (fun t : ℚ × ℚ => (s.point p u (t.1*b) t.2).z) (0,0) ∧
    ContinuousAt (fun t : ℚ × ℚ => s.disp p u (t.1*b) t.2) (0,0) := by
  have hd : ContinuousAt (fun t : ℚ × ℚ => (s.sys p u (t.1*b) t.2).det) (0,0) := by
    dsimp only [sys, Lin2.det]
    fun_prop
  have hn : (s.sys p u (0*b) 0).det ≠ 0 := by rw [det_zero]; exact h.1.ne'
  have hx : ContinuousAt (fun t : ℚ × ℚ => (s.sys p u (t.1*b) t.2).X) (0,0) := by
    unfold Lin2.X
    apply ContinuousAt.div _ hd hn
    dsimp only [sys]
    fun_prop
  have hy : ContinuousAt (fun t : ℚ × ℚ => (s.sys p u (t.1*b) t.2).Y) (0,0) := by
    unfold Lin2.Y
    apply ContinuousAt.div _ hd hn
    dsimp only [sys]
    fun_prop
  exact ⟨hd, by dsimp only [point]; fun_prop, hx, by unfold disp; fun_prop⟩

theorem close_site (hc : s.Close τ p u) (b : ℚ) :
    ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), s.Meets p u (t.1*b) t.2 (s.point p u (t.1*b) t.2) ∧
      s.Near τ (s.point p u (t.1*b) t.2) := by
  obtain ⟨hd, hx, hz, _⟩ := continuous_sys hc.1 b
  have hdet := hd.eventually_ne (y := 0) (by simp [hc.1.1.ne'])
  refine eventually_and.mpr ⟨hdet.mono fun _ h => meets h, ?_⟩
  unfold Near
  rw [eventually_and]
  constructor <;> apply ContinuousAt.eventually_lt <;> try fun_prop
  · simpa using hc.2.2
  · simpa using hc.2.1

theorem between (s : Side) (hl : l < 1 / s.along) (hh : 1 / s.along < h) (p u : ℚ) :
    ∀ᶠ ε in 𝓝 (0:ℚ), s.σ * s.axis p u ε < 0 ∧
      l < 1 / s.axis p u ε ∧ 1 / s.axis p u ε < h := by
  have hn : s.along ≠ 0 := right_ne_zero_of_mul s.orientation.ne
  have ha : ContinuousAt (fun ε => s.axis p u ε) 0 := by unfold axis; fun_prop
  have hd : ContinuousAt (fun ε => 1 / s.axis p u ε) 0 := by fun_prop (disch := simp [hn])
  simp only [eventually_and]
  exact ⟨ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
    (by simpa only [axis_zero, along] using s.orientation),
    ContinuousAt.eventually_lt (by fun_prop) hd (by simpa using hl),
    ContinuousAt.eventually_lt hd (by fun_prop) (by simpa using hh)⟩

theorem strict_gap (hp : s.Regular p u) (hq : s.Regular q v) (hg : 0 < s.gap p u q v)
    (b c : ℚ) :
    ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), s.disp q v (t.1*c) t.2 <
      s.disp p u (t.1*b) t.2 + s.tangent p u *
      ((s.point q v (t.1*c) t.2).z - (s.point p u (t.1*b) t.2).z) := by
  obtain ⟨_, _, hz, hd⟩ := continuous_sys hp b
  obtain ⟨_, _, hz', hd'⟩ := continuous_sys hq c
  apply ContinuousAt.eventually_lt hd'
  · fun_prop
  · simp only [zero_mul, point_zero, disp_zero hp, disp_zero hq]
    exact sub_pos.mp hg
variable {F : Finset Wire} {G : Finset ℚ}

theorem Spaced.endData (hs : s.Spaced G τ η) (hl : l < 1 / s.along) (hh : 1 / s.along < h)
    (hm : ∀ w ∈ F, |w.slope| ≤ η) (hi : Set.InjOn Wire.slope ↑F) :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos, s.EndData G F τ l h r ε := by
  let I := G ×ˢ F
  let U (i : ℚ × Wire) := tilt i.2.slope
  let m (i : ℚ × Wire) (ε : ℚ) := 1 / s.axis i.1 (U i) ε
  have hc (i) (hi : i ∈ I) : s.Close τ i.1 (U i) := by
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    exact hs.1 i.1 ha _ (hm _ hb)
  have he : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), ∀ i ∈ I,
      s.Meets i.1 (U i) (t.1 * offset i.2) t.2 (s.site t.1 t.2 i) ∧ s.Near τ (s.site t.1 t.2 i) :=
    (eventually_all_finset _).mpr fun i hi => close_site (hc i hi) _
  have ha : ∀ᶠ ε in smallPos, ∀ i ∈ I,
      s.σ * s.axis i.1 (U i) ε < 0 ∧ l < m i ε ∧ m i ε < h :=
    (eventually_all_finset _).mpr fun i _ => eventually_small (s.between hl hh _ _)
  have hg : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      s.disp j.1 (U j) (t.1 * offset j.2) t.2 <
        s.disp i.1 (U i) (t.1 * offset i.2) t.2 + s.tangent i.1 (U i) *
        ((s.site t.1 t.2 j).z - (s.site t.1 t.2 i).z) := by
    refine (eventually_all_finset _).mpr fun i hai => (eventually_all_finset _).mpr fun j haj => ?_
    by_cases hne : i = j
    · exact Eventually.of_forall fun _ h' => (h' hne).elim
    obtain ⟨hi₁, hi₂⟩ := mem_product.mp hai
    obtain ⟨hj₁, hj₂⟩ := mem_product.mp haj
    have hor : i.1 ≠ j.1 ∨ i.2.slope ≠ j.2.slope := by
      by_contra! h
      exact hne (Prod.ext h.1 (hi hi₂ hj₂ h.2))
    have hg' := hs.2 _ hi₁ _ hj₁ _ _ (hm _ hi₂) (hm _ hj₂) hor
    exact (strict_gap (hc i hai).1 (hc j haj).1 hg' (offset i.2) (offset j.2)).mono
      fun _ hh _ => hh
  filter_upwards [eventually_two he, eventually_two hg] with r hr hrg
  filter_upwards [hr, hrg, ha, eventually_pos] with ε he' hg' ha' hε
  have hsup (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hne : i ≠ j) :
      (s.site r ε j).z < height (s.site r ε j).x (through (s.site r ε i) (m i ε)) :=
    support hε (ha' i hi).1 (hg' i hi j hj hne)
  have hco : Supported l h (s.sites G F r ε) := by
    intro P hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    refine ⟨m i ε, (ha' i hi).2.1, (ha' i hi).2.2, ?_⟩
    intro Q hQ hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hQ
    exact hsup i hi j hj fun e => hn (congrArg (s.site r ε) e.symm)
  refine ⟨fun i hi => (he' i hi).1, ?_, ?_, hco.concave⟩
  · intro P hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact (he' i hi).2
  · intro i hi j hj hx
    by_contra hne
    have hpt := hco.concave.times (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) hx
    have hlt := hsup i hi j hj hne
    rw [hpt, height_through_self] at hlt
    exact lt_irrefl _ hlt
end Side
end Unbalanced.Grid

-- Unbalanced.Grid.Concurrence
namespace Unbalanced.Grid
variable {ω a b ε r : ℚ} {w : Wire} {Q : Point}

def west (hω : 0 < ω) : Side where
  T := 1
  c := 1 + 1 / ω
  h := 1/3 - (1 + 1/ω)/2
  σ := 1
  positive := by norm_num
  unit := by norm_num
  orientation := by linarith [one_div_pos.mpr hω]

def east (ω : ℚ) : Side where
  T := 2
  c := 1/3
  h := 1 + 1/ω - 2/3
  σ := -1
  positive := by norm_num
  unit := by norm_num
  orientation := by norm_num

@[simp] theorem west_slope (hω : 0 < ω) : 1 / (west hω).along = -ω := by
  dsimp only [Side.along, west]
  rw [one_mul, show 1 - (1 + 1/ω) = -(1/ω) by ring, div_neg, one_div_one_div]

@[simp] theorem east_slope (ω : ℚ) : 1 / (east ω).along = 3 := by
  norm_num [Side.along, east]

theorem west_other (hω : 0 < ω) (Q : Point) : (west hω).I Q = (east ω).H Q := by
  dsimp only [Side.I, Side.r, Side.H, west, east]
  ring

theorem east_other (hω : 0 < ω) (Q : Point) : (east ω).I Q = (west hω).H Q := by
  dsimp only [Side.I, Side.r, Side.H, west, east]
  ring

def grid (a b ε : ℚ) : Lin2 := ⟨1, ε * (a^2/4), ε * (b^2/4), 1, a, b⟩

@[simp] theorem grid_zero (a b : ℚ) : (grid a b 0).det = 1 := by simp [grid, Lin2.det]

def affine (ω a b ε : ℚ) : Map :=
  let X := (grid a b ε).X
  let Y := (grid a b ε).Y
  ⟨X + Y/2, X/ω - Y/6, ε * (X-Y), X+Y⟩

@[simp] theorem affine_zero (ω a b : ℚ) :
    affine ω a b 0 = ⟨a + b/2, a/ω - b/6, 0, a+b⟩ := by
  simp [affine, grid, Lin2.X, Lin2.Y, Lin2.det]

theorem incident_iff (hω : 0 < ω) (hm : w.slope < 1)
    (ht : 0 < (affine ω a b ε).time w.slope) (r : ℚ) (Q : Point) :
    height Q.x ((affine ω a b ε).line r w) = Q.z ↔
      Q.z - tilt w.slope * (Q.x - Q.z) - r * offset w +
      (grid a b ε).X * ((west hω).H Q + ε * tilt w.slope * Q.z) +
      (grid a b ε).Y * ((east ω).H Q - ε * tilt w.slope * Q.z) = 0 := by
  rw [eq_comm, ← sub_eq_zero, ← mul_eq_zero_iff_left ht.ne', Map.residual ht.ne']
  let f := affine ω a b ε
  have he : (f.inv Q).z - w.slope * (f.inv Q).x - r * w.intercept =
      (1 - w.slope) * (Q.z - tilt w.slope * (Q.x - Q.z) - r * offset w +
      (grid a b ε).X * ((west hω).H Q + ε * tilt w.slope * Q.z) +
      (grid a b ε).Y * ((east ω).H Q - ε * tilt w.slope * Q.z)) := by
    have hu : (1 - w.slope) * tilt w.slope = w.slope :=
      mul_div_cancel₀ _ (sub_pos.mpr hm).ne'
    have hv : (1 - w.slope) * offset w = w.intercept :=
      mul_div_cancel₀ _ (sub_pos.mpr hm).ne'
    dsimp only [f, affine, Map.inv, west, east, Side.H]
    generalize (grid a b ε).X = X, (grid a b ε).Y = Y
    linear_combination (Q.x - Q.z - ε * X * Q.z + ε * Y * Q.z) * hu + r * hv
  rw [he, mul_eq_zero_iff_left (sub_pos.mpr hm).ne']

theorem column (hω : 0 < ω) (hm : w.slope < 1) (ht : 0 < (affine ω a b ε).time w.slope)
    (hg : (grid a b ε).det ≠ 0)
    (hp : (west hω).Meets b (tilt w.slope) (r * offset w) ε Q) :
    height Q.x ((affine ω a b ε).line r w) = Q.z := by
  apply (incident_iff hω hm ht r Q).mpr
  obtain ⟨h₁, h₂⟩ := hp
  rw [west_other, show (west hω).σ = 1 from rfl, one_mul] at h₁ h₂
  have hy := ((grid a b ε).solve hg).2
  generalize (grid a b ε).X = X, (grid a b ε).Y = Y at *
  dsimp only [grid] at hy
  linear_combination h₁ + X * h₂ + ((east ω).H Q - ε * tilt w.slope * Q.z) * hy

theorem row (hω : 0 < ω) (hm : w.slope < 1) (ht : 0 < (affine ω a b ε).time w.slope)
    (hg : (grid a b ε).det ≠ 0)
    (hp : (east ω).Meets a (tilt w.slope) (r * offset w) ε Q) :
    height Q.x ((affine ω a b ε).line r w) = Q.z := by
  apply (incident_iff hω hm ht r Q).mpr
  obtain ⟨h₁, h₂⟩ := hp
  rw [east_other hω, show (east ω).σ = -1 from rfl] at h₁ h₂
  have hx := ((grid a b ε).solve hg).1
  generalize (grid a b ε).X = X, (grid a b ε).Y = Y at *
  dsimp only [grid] at hx
  linear_combination h₁ + Y * h₂ + ((west hω).H Q + ε * tilt w.slope * Q.z) * hx
end Unbalanced.Grid

-- Unbalanced.Grid.Parameters
namespace Unbalanced.Grid
open Finset Filter
open scoped Topology

abbrev Index := ℚ × ℚ

def sum (i : Index) := i.1 + i.2

def shear (i : Index) := i.1 + i.2/2

def drift (ω : ℚ) (i : Index) := i.1/ω - i.2/6

def scale (δ : ℚ) (i : Index) : Index := (δ*i.1, δ*i.2)

structure Coords (A B : Finset ℚ) : Prop where
  neg : ∀ a ∈ A, a < 0
  pos : ∀ b ∈ B, 0 < b
  first : Set.InjOn sum ↑(A ×ˢ B)
  second : Set.InjOn shear ↑(A ×ˢ B)

theorem coords (q : ℕ) : ∃ A B, A.card = q ∧ B.card = q ∧ Coords A B := by
  let row : ℕ → ℚ := fun i => -((q : ℚ) + 1) * (i + 1)
  let col : ℕ → ℚ := fun j => j + 1
  let A := (range q).image row
  let B := (range q).image col
  have hrow {i j : ℕ} (h : i < j) : row j + (q : ℚ) + 1 ≤ row i := by
    have hh : (i : ℚ) + 1 ≤ j := by exact_mod_cast h
    unfold row
    linarith [mul_nonneg (sub_nonneg.mpr hh) (by positivity : 0 ≤ (q : ℚ) + 1)]
  have hri : Function.Injective row := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · linarith [hrow h, Nat.cast_nonneg (α := ℚ) q]
    · exact h
    · linarith [hrow h, Nat.cast_nonneg (α := ℚ) q]
  have hci : Function.Injective col := by
    intro i j he
    simpa [col] using he
  have hpos (b) (hb : b ∈ B) : 0 < b ∧ b ≤ q := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    exact ⟨by unfold col; positivity, by unfold col; exact_mod_cast mem_range.mp hj⟩
  have sep (t : ℚ) (ht : 0 < t) (ht' : t ≤ 1) :
      Set.InjOn (fun i : Index => i.1 + i.2*t) ↑(A ×ˢ B) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc
    have bound (z) (hz : z ∈ B) : 0 < z*t ∧ z*t ≤ (q:ℚ) :=
      ⟨mul_pos (hpos _ hz).1 ht,
        (mul_le_of_le_one_right (hpos _ hz).1.le ht').trans (hpos _ hz).2⟩
    dsimp at he
    rcases lt_trichotomy i j with h | h | h
    · linarith [(bound b hb).1, (bound d hd).2, hrow h]
    · subst j
      exact Prod.ext rfl (mul_right_cancel₀ ht.ne' (add_left_cancel he))
    · linarith [(bound d hd).1, (bound b hb).2, hrow h]
  refine ⟨A, B, (card_image_of_injective _ hri).trans (card_range _),
    (card_image_of_injective _ hci).trans (card_range _), ?_, fun b hb => (hpos b hb).1, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    unfold row
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  · simpa [Set.InjOn, sum] using sep 1 (by norm_num) le_rfl
  · simpa [Set.InjOn, shear, div_eq_mul_inv] using sep (1/2) (by norm_num) (by norm_num)
variable {ω δ : ℚ} {A B : Finset ℚ} {i j : Index}

theorem Coords.drift_neg (hc : Coords A B) (hω : 0 < ω) (hi : i ∈ A ×ˢ B) :
    drift ω i < 0 := by
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  exact sub_neg.mpr ((div_neg_of_neg_of_pos (hc.neg _ ha) hω).trans
    (div_pos (hc.pos _ hb) (by norm_num)))

def copy (ω ε : ℚ) (i : Index) := affine ω i.1 i.2 ε

def centre (ω : ℚ) (i : Index) := sum i / (copy ω 0 i).det

theorem copy_zero (ω : ℚ) (i : Index) : copy ω 0 i = ⟨shear i, drift ω i, 0, sum i⟩ := by
  rw [copy, affine_zero]
  rfl

theorem copy_scale (ω δ : ℚ) (i : Index) :
    copy ω 0 (scale δ i) = ⟨δ * shear i, δ * drift ω i, 0, δ * sum i⟩ := by
  rw [copy_zero]
  dsimp only [scale, shear, drift, sum]
  congr 1 <;> ring

theorem centre_scale (ω δ : ℚ) (i : Index) :
    centre ω (scale δ i) = δ * (sum i / (1 + δ * shear i + δ * drift ω i)) := by
  rw [centre, copy_scale, Map.det]
  simp only [scale, sum, mul_zero, add_zero, mul_div_assoc', mul_add]

theorem slope_scale (ω δ : ℚ) (i : Index) :
    (copy ω 0 (scale δ i)).slope 0 = δ * (-shear i / (1 + δ * drift ω i)) := by
  rw [copy_scale, Map.slope, Map.time, Map.rise]
  simp only [zero_mul, zero_sub, sub_zero, mul_div_assoc', mul_neg]

theorem centre_pt (ω : ℚ) (i : Index) (Q : Point) :
    (copy ω 0 i).pt 0 Q = ⟨centre ω i, centre ω i⟩ := by
  rw [Map.centre (by rw [copy_zero]), centre, copy_zero]

theorem product_scaled {δ : ℚ} (A B : Finset ℚ) :
    (A.image (δ * ·)) ×ˢ (B.image (δ * ·)) = (A ×ˢ B).image (scale δ) := by
  ext ⟨a,b⟩
  simp [mem_product, mem_image, scale, Prod.exists]
  grind
end Unbalanced.Grid

-- Unbalanced.Grid.Continuity
namespace Unbalanced
open Filter
open scoped Topology
variable {α : Type*} [TopologicalSpace α] {a : α}

structure Point.Continuous (f : α → Point) (a : α) : Prop where
  x : ContinuousAt (fun t => (f t).x) a
  z : ContinuousAt (fun t => (f t).z) a

structure Wire.Continuous (f : α → Wire) (a : α) : Prop where
  slope : ContinuousAt (fun t => (f t).slope) a
  intercept : ContinuousAt (fun t => (f t).intercept) a

theorem Wire.Continuous.height {f : α → Wire} {x : α → ℚ} (hf : Wire.Continuous f a)
    (hx : ContinuousAt x a) : ContinuousAt (fun t => Unbalanced.height (x t) (f t)) a :=
  (hf.slope.mul hx).add hf.intercept
namespace Grid.Map

structure Varies (f : α → Map) (a : α) : Prop where
  P : ContinuousAt (fun t => (f t).P) a
  R : ContinuousAt (fun t => (f t).R) a
  d : ContinuousAt (fun t => (f t).d) a
  c : ContinuousAt (fun t => (f t).c) a
namespace Varies
variable {f : α → Map} {L L' : ℚ} {m r : α → ℚ} (hf : Varies f a)
include hf

theorem det : ContinuousAt (fun t => (f t).det) a := by
  rcases hf with ⟨_,_,_,_⟩
  unfold Map.det
  fun_prop

theorem time (hm : ContinuousAt m a) : ContinuousAt (fun t => (f t).time (m t)) a := by
  rcases hf with ⟨_,_,_,_⟩
  unfold Map.time
  fun_prop

theorem slope (hm : ContinuousAt m a) (hn : (f a).time (m a) ≠ 0) :
    ContinuousAt (fun t => (f t).slope (m t)) a := by
  apply ContinuousAt.div _ (hf.time hm) hn
  have := hf.P
  unfold rise
  fun_prop

theorem line (hr : ContinuousAt r a) (w : Wire) (hn : (f a).time w.slope ≠ 0) :
    Wire.Continuous (fun t => (f t).line (r t) w) a := by
  refine ⟨hf.slope continuousAt_const hn, ?_⟩
  apply ContinuousAt.div _ (hf.time continuousAt_const) hn
  have := hf.c
  fun_prop

theorem pt (hr : ContinuousAt r a) (Q : Point) (hn : (f a).det ≠ 0) :
    Point.Continuous (fun t => (f t).pt (r t) Q) a := by
  have hd : ContinuousAt (fun t => ((f t).mat (r t) Q).det) a := by
    simpa only [mat_det] using hf.det
  have he : ((f a).mat (r a) Q).det ≠ 0 := by simpa only [mat_det] using hn
  rcases hf with ⟨_,_,_,_⟩
  constructor <;> apply ContinuousAt.div _ hd he <;> dsimp only [mat] <;> fun_prop

theorem good (hl : -1 ≤ L') (h : (f a).Good L L') :
    ∀ᶠ t in 𝓝 a, (f t).Good L L' := by
  filter_upwards [continuousAt_const.eventually_lt hf.det h.pos, hf.R.eventually_lt hf.d h.growth,
    continuousAt_const.eventually_lt (hf.time continuousAt_const) h.base,
    continuousAt_const.eventually_lt (hf.slope continuousAt_const (h.time_pos hl).ne') h.steep]
    with t h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩
end Varies

theorem const (g : Map) : Varies (fun _ : α => g) a :=
  ⟨continuousAt_const, continuousAt_const, continuousAt_const, continuousAt_const⟩
end Grid.Map
namespace Grid

theorem grid_varies (a b : ℚ) :
    ContinuousAt (fun ε => (grid a b ε).det) 0 ∧
    ContinuousAt (fun ε => (grid a b ε).X) 0 ∧
    ContinuousAt (fun ε => (grid a b ε).Y) 0 := by
  have hd : ContinuousAt (fun ε => (grid a b ε).det) 0 := by
    dsimp only [Lin2.det, grid]
    fun_prop
  refine ⟨hd, ?_, ?_⟩ <;> apply ContinuousAt.div _ hd (by simp) <;> dsimp only [grid] <;> fun_prop

theorem copy_varies (ω : ℚ) (i : Index) {e : α → ℚ} (he : ContinuousAt e a) (hz : e a = 0) :
    Map.Varies (fun t => copy ω (e t) i) a := by
  obtain ⟨_, hx, hy⟩ := grid_varies i.1 i.2
  have hx' : ContinuousAt (fun t => (grid i.1 i.2 (e t)).X) a :=
    (show ContinuousAt (fun ε => (grid i.1 i.2 ε).X) (e a) from hz.symm ▸ hx).comp he
  have hy' : ContinuousAt (fun t => (grid i.1 i.2 (e t)).Y) a :=
    (show ContinuousAt (fun ε => (grid i.1 i.2 ε).Y) (e a) from hz.symm ▸ hy).comp he
  constructor <;> dsimp only [copy, affine] <;> fun_prop

theorem scale_varies (ω : ℚ) (i : Index) :
    Map.Varies (fun δ => copy ω 0 (scale δ i)) 0 := by
  constructor <;> simp only [copy_scale] <;> fun_prop
end Grid
end Unbalanced

-- Unbalanced.Drawing.Stability
namespace Unbalanced
open Filter Finset
open scoped Topology
namespace Motion

def id : Motion := ⟨fun P => P, fun w => w⟩

theorem id_keeps (V : Finset Point) (F : Finset Wire) : id.Keeps V F :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩

structure Varies (f : ℚ → Motion) (V : Finset Point) (F : Finset Wire) : Prop where
  pt : ∀ P ∈ V, Point.Continuous (fun t => (f t).p P) 0
  line : ∀ w ∈ F, Wire.Continuous (fun t => (f t).w w) 0

def Incidences (e : Motion) (V : Finset Point) (F : Finset Wire) : Prop :=
  ∀ P ∈ V, ∀ w ∈ F, height P.x w = P.z → height (e.p P).x (e.w w) = (e.p P).z
variable {V : Finset Point} {F : Finset Wire} {f : ℚ → Motion}

theorem Varies.keeps (h : Varies f V F) (h₀ : (f 0).Keeps V F)
    (hi : ∀ᶠ t in smallPos, (f t).Incidences V F) :
    ∀ᶠ t in smallPos, (f t).Keeps V F := by
  have ht : ∀ᶠ t in 𝓝 (0:ℚ), ∀ P ∈ V, ∀ Q ∈ V,
      P.x < Q.x → ((f t).p P).x < ((f t).p Q).x := by
    refine (eventually_all_finset _).mpr fun P hp => (eventually_all_finset _).mpr fun Q hq => ?_
    by_cases he : P.x < Q.x
    · exact ((h.pt P hp).x.eventually_lt (h.pt Q hq).x (h₀.time P hp Q hq he)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  have hs : ∀ᶠ t in 𝓝 (0:ℚ), ∀ u ∈ F, ∀ v ∈ F,
      u.slope < v.slope → ((f t).w u).slope < ((f t).w v).slope := by
    refine (eventually_all_finset _).mpr fun u hu => (eventually_all_finset _).mpr fun v hv => ?_
    by_cases he : u.slope < v.slope
    · exact ((h.line u hu).slope.eventually_lt (h.line v hv).slope
        (h₀.slope u hu v hv he)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  have hd : ∀ᶠ t in 𝓝 (0:ℚ), ∀ P ∈ V, ∀ w ∈ F, ∀ d : Bend,
      d.sign P.z < d.sign (height P.x w) →
      d.sign ((f t).p P).z < d.sign (height ((f t).p P).x ((f t).w w)) := by
    refine (eventually_all_finset _).mpr fun P hp => (eventually_all_finset _).mpr fun w hw => ?_
    have h' (d : Bend) : ∀ᶠ t in 𝓝 (0:ℚ), d.sign P.z < d.sign (height P.x w) →
        d.sign ((f t).p P).z < d.sign (height ((f t).p P).x ((f t).w w)) := by
      by_cases he : d.sign P.z < d.sign (height P.x w)
      · have hz := (h.pt P hp).z
        have hh := (h.line w hw).height (h.pt P hp).x
        have h₁ := h₀.side P hp w hw d he
        cases d
        · exact (hz.eventually_lt hh h₁).mono fun _ h _ => h
        · exact (hz.neg.eventually_lt hh.neg h₁).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (he h).elim
    filter_upwards [h' .upper,h' .lower] with t hu hl d
    cases d
    · exact hu
    · exact hl
  filter_upwards [eventually_small ht, eventually_small hs, hi, eventually_small hd] with t ht hs hi hd
  exact ⟨ht,hs,hi,hd⟩
end Motion
namespace Picture
variable {D : Picture} {α β L M : ℚ} {f : ℚ → Motion}

theorem change_id (D : Picture) : D.Change Motion.id :=
  ⟨Motion.id_keeps _ _, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

@[simp] theorem map_id (D : Picture) : D.map Motion.id = D := by
  simp [map, Motion.id]

theorem Position.stable (h : D.Position α L) (hv : Motion.Varies f D.V D.F)
    (he : D.Change (f 0)) (h₀ : (D.map (f 0)).Position β M)
    (hi : ∀ᶠ t in smallPos, (f t).Incidences D.V D.F)
    (hh : ∀ᶠ t in smallPos, ∀ P ∈ D.V, OnH P → OnH ((f t).p P)) :
    ∀ᶠ t in smallPos, D.Change (f t) ∧ (D.map (f t)).Position β M := by
  have hu : ∀ᶠ t in 𝓝 (0:ℚ), ∀ P ∈ D.V, ¬OnH P → ((f t).p P).z < ((f t).p P).x := by
    refine (eventually_all_finset _).mpr fun P hp => ?_
    by_cases hd : OnH P
    · exact Eventually.of_forall fun _ hn => (hn hd).elim
    have hl := (h₀.under _ (mem_image_of_mem _ hp)).lt_of_ne ((he.onH P hp).not.mpr hd)
    exact ((hv.pt P hp).z.eventually_lt (hv.pt P hp).x hl).mono fun _ h _ => h
  have hs : ∀ᶠ t in 𝓝 (0:ℚ), ∀ P ∈ D.V, ∀ Q ∈ D.V,
      P.x < Q.x → -β < secant ((f t).p P) ((f t).p Q) := by
    refine (eventually_all_finset _).mpr fun P hp => (eventually_all_finset _).mpr fun Q hq => ?_
    by_cases ht : P.x < Q.x
    · have ht' := he.keeps.time P hp Q hq ht
      have hP := hv.pt _ hp
      have hQ := hv.pt _ hq
      have hc : ContinuousAt (fun t => secant ((f t).p P) ((f t).p Q)) 0 :=
        (hQ.z.sub hP.z).div (hQ.x.sub hP.x) (sub_ne_zero.mpr ht'.ne')
      exact (continuousAt_const.eventually_lt hc (h₀.span.rise _ (mem_image_of_mem _ hp)
        _ (mem_image_of_mem _ hq) ht')).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (ht h).elim
  have hf : ∀ᶠ t in 𝓝 (0:ℚ), ∀ w ∈ D.F, (Desc ((f t).w w) ↔ Desc w) ∧
      Flight β M ((f t).w w) := by
    refine (eventually_all_finset _).mpr fun w hw => ?_
    have hl := h₀.flight _ (mem_image_of_mem _ hw)
    have hc := (hv.line w hw).slope
    by_cases hd : Desc w
    · filter_upwards [hc.abs.eventually_lt continuousAt_const
        (hl.low h₀.range.steep ((he.type _ hw).mpr hd))] with t ht
      exact ⟨iff_of_true ((le_abs_self _).trans_lt
        (ht.trans (by linarith [h₀.range.small] : β < 1))) hd, .inl ht⟩
    · filter_upwards [continuousAt_const.eventually_lt hc
        (hl.high h₀.range.small ((he.type _ hw).not.mpr hd))] with t ht
      exact ⟨iff_of_false (not_lt.mpr ((by linarith [h₀.range.steep] : 1 ≤ M).trans ht.le)) hd,
        .inr ht⟩
  filter_upwards [hv.keeps he.keeps hi, hh, eventually_small hu, eventually_small hs,
    eventually_small hf] with t hk hh hu hs hf
  have hd : D.Change (f t) := ⟨hk, fun P hp =>
    ⟨fun hh => by_contra fun hn => (hu P hp hn).ne hh, hh P hp⟩, fun w hw => (hf w hw).1⟩
  refine ⟨hd,h.transport h₀.range hd ?_ hs fun w hw => (hf w hw).2⟩
  intro P hp
  by_cases hn : OnH P
  · exact (hh P hp hn).le
  · exact (hu P hp hn).le
end Picture
end Unbalanced

-- Unbalanced.Drawing.Project
namespace Unbalanced
open Finset Filter
open scoped Topology

def project (ξ : ℚ) : Motion :=
  ⟨fun P => ⟨P.x / (1 + ξ * (P.z-P.x)), P.z / (1 + ξ * (P.z-P.x))⟩,
   fun w => ⟨(w.slope + ξ * w.intercept) / (1 + ξ * w.intercept),
     w.intercept / (1 + ξ * w.intercept)⟩⟩
namespace project
variable {ξ : ℚ} {P : Point} {u w : Wire}

@[simp] theorem zero : project 0 = Motion.id := by
  simp [project, Motion.id]

theorem fixed (h : OnH P) (ξ : ℚ) : (project ξ).p P = P := by
  simp [project, show P.z - P.x = 0 from sub_eq_zero.mpr h]

theorem hit (hp : 1 + ξ * (P.z - P.x) ≠ 0) (hw : 1 + ξ * w.intercept ≠ 0)
    (h : height P.x w = P.z) :
    height ((project ξ).p P).x ((project ξ).w w) = ((project ξ).p P).z := by
  unfold height at h
  dsimp only [project, height]
  generalize ha : 1 + ξ * (P.z - P.x) = A at *
  generalize hb : 1 + ξ * w.intercept = B at *
  field_simp
  rw [← ha, ← hb]
  linarith

theorem parallel (hu : 1 + ξ * u.intercept ≠ 0) (hw : 1 + ξ * w.intercept ≠ 0)
    (hξ : ξ ≠ 0) (hs : u.slope = w.slope) (hn : u.slope ≠ 1)
    (h : ((project ξ).w u).slope = ((project ξ).w w).slope) : u = w := by
  refine Wire.ext hs ?_
  have he := (div_eq_div_iff hu hw).mp h
  rw [← hs] at he
  apply sub_eq_zero.mp
  have hz : ξ * (1 - u.slope) * (u.intercept - w.intercept) = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hξ (sub_ne_zero.mpr hn.symm))

theorem varies (V : Finset Point) (F : Finset Wire) : Motion.Varies project V F := by
  constructor <;> intro X _ <;> constructor <;> dsimp only [project] <;> fun_prop (disch := simp)

theorem regular (V : Finset Point) (F : Finset Wire) :
    ∀ᶠ ξ in smallPos, (∀ P ∈ V, 1 + ξ * (P.z - P.x) ≠ 0) ∧
      (∀ w ∈ F, 1 + ξ * w.intercept ≠ 0) := by
  apply eventually_small
  rw [eventually_and]
  constructor <;> refine (eventually_all_finset _).mpr fun X _ => ?_ <;>
    apply ContinuousAt.eventually_ne <;> first | fun_prop | simp
end project
namespace Picture

theorem Position.separate {D : Picture} {α L : ℚ} (h : D.Position α L) :
    ∃ e, D.Change e ∧ (D.map e).Position α L ∧ Set.InjOn Wire.slope ↑(D.map e).F := by
  have hi : ∀ᶠ ξ in smallPos, (project ξ).Incidences D.V D.F := by
    filter_upwards [project.regular D.V D.F] with ξ hξ P hp w hw
    exact project.hit (hξ.1 P hp) (hξ.2 w hw)
  have he := h.stable (project.varies D.V D.F) (by rw [project.zero]; exact D.change_id)
    (β := α) (M := L) (by simpa) hi (Eventually.of_forall fun ξ P _ hp => by
      rw [project.fixed hp]; exact hp)
  obtain ⟨ξ, ⟨hc, hp⟩, hξ, _, hw⟩ := (he.and (eventually_pos.and (project.regular D.V D.F))).exists
  refine ⟨project ξ,hc,hp,?_⟩
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rcases lt_trichotomy u.slope v.slope with hs | hs | hs
  · exact ((hc.keeps.slope u hu v hv hs).ne he).elim
  · exact congrArg (project ξ).w (project.parallel (hw u hu) (hw v hv) hξ.ne' hs
      ((h.flight _ hu).transverse h.range) he)
  · exact ((hc.keeps.slope v hv u hu hs).ne he.symm).elim
end Picture
end Unbalanced

-- Unbalanced.Grid.Packing
namespace Unbalanced.Grid
open Finset Filter
open scoped Topology
variable {ω τ β L L' η : ℚ} {A B : Finset ℚ} {i j : Index}

structure Separated (ω τ β L L' : ℚ) (I : Finset Index) : Prop where
  good : ∀ i ∈ I, (copy ω 0 i).Good L L'
  close : ∀ i ∈ I, |centre ω i| < τ
  low : ∀ i ∈ I, |(copy ω 0 i).slope 0| < β
  distinct : Set.InjOn (centre ω) ↑I
  slopes : Set.InjOn (fun i => (copy ω 0 i).slope 0) ↑I

theorem scale_good (hL : L < L') (hR : drift ω i < 0) :
    ∀ᶠ δ in smallPos, (copy ω 0 (scale δ i)).Good L L' := by
  have hc := scale_varies ω i
  have hd : 0 < (copy ω 0 (scale 0 i)).det := by simp [copy_scale, Map.det]
  have ht (m) : 0 < (copy ω 0 (scale 0 i)).time m := by simp [copy_scale, Map.time]
  have hh : L < (copy ω 0 (scale 0 i)).slope L' := by
    simpa [copy_scale, Map.slope, Map.time, Map.rise] using hL
  filter_upwards [eventually_pos, eventually_small (hc.det.eventually_const_lt hd),
    eventually_small ((hc.time continuousAt_const).eventually_const_lt (ht (-1))),
    eventually_small ((hc.slope continuousAt_const (ht L').ne').eventually_const_lt hh)]
    with δ hδ h₁ h₂ h₃
  refine ⟨h₁, ?_, h₂, h₃⟩
  rw [copy_scale]
  exact mul_neg_of_pos_of_neg hδ hR

theorem scale_near (ω : ℚ) (hτ : 0 < τ) (hβ : 0 < β) (i : Index) :
    ∀ᶠ δ in smallPos, |centre ω (scale δ i)| < τ ∧ |(copy ω 0 (scale δ i)).slope 0| < β := by
  simp only [centre_scale, slope_scale]
  apply eventually_small
  rw [eventually_and]
  constructor <;> apply ContinuousAt.eventually_lt <;>
    first | fun_prop (disch := simp) | simp [hτ, hβ]

theorem eventually_distinct {α : Type*} [TopologicalSpace α] {a : α} {f g : α → ℚ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) (hne : f a ≠ g a) :
    ∀ᶠ x in 𝓝 a, f x ≠ g x :=
  ((hf.sub hg).eventually_ne (sub_ne_zero.mpr hne)).mono fun _ h => sub_ne_zero.mp h

theorem scale_ne (ω : ℚ) (hs : sum i ≠ sum j) (hh : shear i ≠ shear j) :
    ∀ᶠ δ in smallPos, centre ω (scale δ i) ≠ centre ω (scale δ j) ∧
      (copy ω 0 (scale δ i)).slope 0 ≠ (copy ω 0 (scale δ j)).slope 0 := by
  have h₁ : ∀ᶠ δ in 𝓝 (0:ℚ),
      sum i / (1 + δ * shear i + δ * drift ω i) ≠ sum j / (1 + δ * shear j + δ * drift ω j) := by
    apply eventually_distinct
    all_goals first | fun_prop (disch := simp) | simp [hs]
  have h₂ : ∀ᶠ δ in 𝓝 (0:ℚ),
      -shear i / (1 + δ * drift ω i) ≠ -shear j / (1 + δ * drift ω j) := by
    apply eventually_distinct
    all_goals first | fun_prop (disch := simp) | simp [hh]
  filter_upwards [eventually_pos, eventually_small h₁, eventually_small h₂] with δ hd ha hb
  simp only [centre_scale, slope_scale, ne_eq, mul_right_inj' hd.ne']
  exact ⟨ha,hb⟩

theorem Coords.separated (hc : Coords A B) (hω : 0 < ω) (hτ : 0 < τ)
    (hβ : 0 < β) (hL : L < L') :
    ∀ᶠ δ in smallPos, Separated ω τ β L L' (A.image (δ * ·) ×ˢ B.image (δ * ·)) := by
  let I := A ×ˢ B
  have hg : ∀ᶠ δ in smallPos, ∀ i ∈ I, (copy ω 0 (scale δ i)).Good L L' :=
    (eventually_all_finset _).mpr fun _ hi => scale_good hL (hc.drift_neg hω hi)
  have hn : ∀ᶠ δ in smallPos, ∀ i ∈ I,
      |centre ω (scale δ i)| < τ ∧ |(copy ω 0 (scale δ i)).slope 0| < β :=
    (eventually_all_finset _).mpr fun i _ => scale_near ω hτ hβ i
  have he : ∀ᶠ δ in smallPos, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      centre ω (scale δ i) ≠ centre ω (scale δ j) ∧
      (copy ω 0 (scale δ i)).slope 0 ≠ (copy ω 0 (scale δ j)).slope 0 := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (scale_ne ω (fun e => h (hc.first hi hj e)) (fun e => h (hc.second hi hj e))).mono
      fun _ hh _ => hh
  filter_upwards [hg, hn, he] with δ hg' hn' he'
  rw [product_scaled]
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hg' i hi
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hn' i hi).1
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hn' i hi).2
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg (scale δ) (by_contra fun h => (he' i hi j hj h).1 hxy)
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg (scale δ) (by_contra fun h => (he' i hi j hj h).2 hxy)

structure Bounds (ω β η : ℚ) (I : Finset Index) : Prop where
  low : ∀ i ∈ I, ∀ m : ℚ, |m| ≤ η → |(copy ω 0 i).slope m| < β
  apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ m n : ℚ, |m| ≤ η → |n| ≤ η →
    (copy ω 0 i).slope m ≠ (copy ω 0 j).slope n

theorem Separated.bounds {I : Finset Index} (hs : Separated ω τ β L L' I) :
    ∀ᶠ η in smallPos, Bounds ω β η I := by
  have hz (i) (hi : i ∈ I) : (copy ω 0 i).time 0 ≠ 0 :=
    ((hs.good _ hi).time_pos (by norm_num)).ne'
  have hl : ∀ᶠ η in smallPos, ∀ i ∈ I, ∀ m : ℚ, |m| ≤ η → |(copy ω 0 i).slope m| < β := by
    refine (eventually_all_finset _).mpr fun i hi => eventually_abs ?_
    exact ((Map.const _).slope continuousAt_id (hz i hi)).abs.eventually_lt
      continuousAt_const (hs.low i hi)
  have ha : ∀ᶠ η in smallPos, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ m n : ℚ, |m| ≤ η → |n| ≤ η → (copy ω 0 i).slope m ≠ (copy ω 0 j).slope n := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hh : ∀ᶠ t in 𝓝 ((0,0) : ℚ × ℚ), (copy ω 0 i).slope t.1 ≠ (copy ω 0 j).slope t.2 := by
      apply eventually_distinct
      · exact (Map.const _).slope (by fun_prop) (hz i hi)
      · exact (Map.const _).slope (by fun_prop) (hz j hj)
      · exact fun h => he (hs.slopes hi hj h)
    exact (eventually_box (P := fun m n => (copy ω 0 i).slope m ≠ (copy ω 0 j).slope n) hh).mono
      fun _ h _ => h
  filter_upwards [hl, ha] with η hl' ha'
  exact ⟨hl', ha'⟩

structure Packed (q : ℕ) (hω : 0 < ω) (τ β L L' η : ℚ) (A B : Finset ℚ) : Prop where
  rows : A.card = q
  cols : B.card = q
  pos : 0 < η
  small : η < 1/2
  sep : Separated ω τ β L L' (A ×ˢ B)
  bounds : Bounds ω β η (A ×ˢ B)
  westSp : (west hω).Spaced B τ η
  eastSp : (east ω).Spaced A τ η

theorem pack (q : ℕ) (hω : 0 < ω) (hτ : 0 < τ) (hβ : 0 < β) (hL : L < L') :
    ∃ η A B, Packed q hω τ β L L' η A B := by
  obtain ⟨A,B,ha,hb,hc⟩ := coords q
  obtain ⟨δ,hd,hs,hw,he⟩ := (eventually_pos.and ((hc.separated hω hτ hβ hL).and
    (((west hω).spacing B hτ).and ((east ω).spacing A hτ)))).exists
  obtain ⟨η,hη,hη',hl,hw',he'⟩ := (eventually_pos.and
    ((eventually_small (gt_mem_nhds (by norm_num : (0:ℚ) < 1/2))).and
      (hs.bounds.and (hw.and he)))).exists
  have inj : Function.Injective (δ * ·) := fun _ _ h => mul_left_cancel₀ hd.ne' h
  exact ⟨η, _, _, (card_image_of_injective A inj).trans ha,
    (card_image_of_injective B inj).trans hb, hη, hη', hs, hl, hw', he'⟩
end Unbalanced.Grid

-- Unbalanced.Grid.Array
namespace Unbalanced.Grid
open Finset Filter
open scoped Topology
variable {q : ℕ} {ω τ β η L L' l₁ h₁ l₂ h₂ r ε : ℚ} {hω : 0 < ω}
  {A B : Finset ℚ} {F : Finset Wire}

def imageWire (ω r ε : ℚ) (x : Index × Wire) := (copy ω ε x.1).line r x.2

structure ArrayData (hω : 0 < ω) (τ β η L L' l₁ h₁ l₂ h₂ : ℚ)
    (A B : Finset ℚ) (F : Finset Wire) (r ε : ℚ) : Prop where
  good : ∀ i ∈ A ×ˢ B, (copy ω ε i).Good L L'
  lower : ∀ i ∈ A ×ˢ B, -β < (copy ω ε i).slope (-η)
  low : ∀ i ∈ A ×ˢ B, ∀ w ∈ F, |((copy ω ε i).line r w).slope| < β
  distinct : Set.InjOn (fun x => (imageWire ω r ε x).slope) ↑((A ×ˢ B) ×ˢ F)
  left : (west hω).EndData B F τ l₁ h₁ r ε
  right : (east ω).EndData A F τ l₂ h₂ r ε
  first : ∀ i ∈ A ×ˢ B, ∀ w ∈ F, let Q := (west hω).site r ε (i.2,w)
      height Q.x ((copy ω ε i).line r w) = Q.z
  second : ∀ i ∈ A ×ˢ B, ∀ w ∈ F, let Q := (east ω).site r ε (i.1,w)
      height Q.x ((copy ω ε i).line r w) = Q.z
namespace Packed
variable (hp : Packed q hω τ β L L' η A B)
include hp

theorem time_base {i : Index} (hi : i ∈ A ×ˢ B) {m : ℚ} (hm : |m| ≤ η) :
    0 < (copy ω 0 i).time m :=
  (hp.sep.good _ hi).time_pos (by linarith [(abs_le.mp hm).1, hp.small])

theorem eventually_low {i : Index} (hi : i ∈ A ×ˢ B) {m : ℚ} (hm : |m| ≤ η) :
    ∀ᶠ ε in smallPos, |(copy ω ε i).slope m| < β := by
  have hc := copy_varies ω i (continuousAt_id (x := (0:ℚ))) rfl
  exact eventually_small ((hc.slope continuousAt_const (hp.time_base hi hm).ne').abs.eventually_lt
    continuousAt_const (hp.bounds.low i hi m hm))

theorem distinct_base (hm : ∀ w ∈ F, |w.slope| ≤ η) (hi : Set.InjOn Wire.slope ↑F) :
    Set.InjOn (fun x : Index × Wire => (copy ω 0 x.1).slope x.2.slope) ↑((A ×ˢ B) ×ˢ F) := by
  rintro ⟨i,w⟩ hw ⟨j,v⟩ hv he
  obtain ⟨hi',hw'⟩ := mem_product.mp hw
  obtain ⟨hj',hv'⟩ := mem_product.mp hv
  have h₁ := hm w hw'
  have h₂ := hm v hv'
  have hij : i = j := by
    by_contra hn
    exact hp.bounds.apart i hi' j hj' hn _ _ h₁ h₂ he
  subst j
  refine Prod.ext rfl (hi hw' hv' ?_)
  dsimp at he
  rcases lt_trichotomy w.slope v.slope with h | h | h
  · exact ((Map.slope_lt (hp.sep.good i hi').pos (hp.time_base hi' h₁)
      (hp.time_base hi' h₂) h).ne he).elim
  · exact h
  · exact ((Map.slope_lt (hp.sep.good i hi').pos (hp.time_base hi' h₂)
      (hp.time_base hi' h₁) h).ne he.symm).elim

theorem eventually_distinct_slopes (hm : ∀ w ∈ F, |w.slope| ≤ η)
    (hi : Set.InjOn Wire.slope ↑F) :
    ∀ᶠ ε in smallPos, Set.InjOn (fun x : Index × Wire => (copy ω ε x.1).slope x.2.slope)
      ↑((A ×ˢ B) ×ˢ F) := by
  let G := (A ×ˢ B) ×ˢ F
  have hc (x) (hx : x ∈ G) :
      ContinuousAt (fun ε => (copy ω ε x.1).slope x.2.slope) 0 :=
    (copy_varies ω _ continuousAt_id rfl).slope continuousAt_const
      (hp.time_base (mem_product.mp hx).1 (hm _ (mem_product.mp hx).2)).ne'
  have he : ∀ᶠ ε in 𝓝 (0:ℚ), ∀ x ∈ G, ∀ y ∈ G, x ≠ y →
      (copy ω ε x.1).slope x.2.slope ≠ (copy ω ε y.1).slope y.2.slope := by
    refine (eventually_all_finset _).mpr fun x hx => (eventually_all_finset _).mpr fun y hy => ?_
    by_cases h : x = y
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (eventually_distinct (hc x hx) (hc y hy)
      (fun he => h (hp.distinct_base hm hi hx hy he))).mono fun _ hh _ => hh
  filter_upwards [eventually_small he] with ε hε x hx y hy he
  exact by_contra fun hn => hε _ hx _ hy hn he

theorem array (hL : -1 ≤ L') (hw : l₁ < -ω ∧ -ω < h₁) (he : l₂ < 3 ∧ 3 < h₂)
    (hm : ∀ w ∈ F, |w.slope| ≤ η) (hi : Set.InjOn Wire.slope ↑F) :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos, ArrayData hω τ β η L L' l₁ h₁ l₂ h₂ A B F r ε := by
  have hw' := hp.westSp.endData (l := l₁) (h := h₁)
    (by rw [west_slope]; exact hw.1) (by rw [west_slope]; exact hw.2) hm hi
  have he' := hp.eastSp.endData (l := l₂) (h := h₂)
    (by rw [east_slope]; exact he.1) (by rw [east_slope]; exact he.2) hm hi
  have hg : ∀ᶠ ε in smallPos, ∀ i ∈ A ×ˢ B, (copy ω ε i).Good L L' ∧
      (grid i.1 i.2 ε).det ≠ 0 ∧ |(copy ω ε i).slope (-η)| < β ∧
      ∀ w ∈ F, |(copy ω ε i).slope w.slope| < β := by
    refine (eventually_all_finset _).mpr fun i hi' => ?_
    have h₁ := (copy_varies ω i continuousAt_id rfl).good hL (hp.sep.good i hi')
    have h₂ := (grid_varies i.1 i.2).1.eventually_ne (y := 0) (by simp)
    exact (eventually_small h₁).and ((eventually_small h₂).and
      ((hp.eventually_low hi' (m := -η) (by simp [abs_of_pos hp.pos])).and
        ((eventually_all_finset _).mpr fun w hw => hp.eventually_low hi' (hm w hw))))
  filter_upwards [hw', he'] with r hw'' he''
  filter_upwards [hw'', he'', hg, hp.eventually_distinct_slopes hm hi] with ε hW hD hG hd
  refine ⟨fun i h => (hG i h).1, fun i h => (abs_lt.mp (hG i h).2.2.1).1,
    fun i h => (hG i h).2.2.2, hd, hW, hD, ?_, ?_⟩
  · intro i hi' w hw
    have := abs_le.mp (hm w hw)
    exact column hω (by linarith [hp.small])
      ((hG i hi').1.time_pos (by linarith [hp.small])) (hG i hi').2.1
      (hW.meets _ (mem_product.mpr ⟨(mem_product.mp hi').2, hw⟩))
  · intro i hi' w hw
    have := abs_le.mp (hm w hw)
    exact row hω (by linarith [hp.small])
      ((hG i hi').1.time_pos (by linarith [hp.small])) (hG i hi').2.1
      (hD.meets _ (mem_product.mpr ⟨(mem_product.mp hi').1, hw⟩))
end Packed
namespace ArrayData
variable (h : ArrayData hω τ β η L L' l₁ h₁ l₂ h₂ A B F r ε)
include h

theorem card_west : ((west hω).sites B F r ε).card = B.card * F.card := by
  rw [Side.sites, card_image_of_injOn, card_product]
  exact fun _ hx _ hy he => h.left.times hx hy (congrArg Point.x he)

theorem card_east : ((east ω).sites A F r ε).card = A.card * F.card := by
  rw [Side.sites, card_image_of_injOn, card_product]
  exact fun _ hx _ hy he => h.right.times hx hy (congrArg Point.x he)
end ArrayData
end Unbalanced.Grid

-- Unbalanced.Grid.Room
namespace Unbalanced.Grid
open Finset Filter
open scoped Topology
variable {ω τ β L L' : ℚ} {I : Finset Index} {V : Finset Point}

def Across (P Q : Point) : Prop :=
  P.x < Q.x ∧ 1/2 < secant P Q ∧ secant P Q < 2

structure Room (I : Finset Index) (V : Finset Point) (ω τ : ℚ)
    (p : Index → Point → Point) : Prop where
  near : ∀ i ∈ I, ∀ P ∈ V, |(p i P).x| < τ ∧ |(p i P).z| < τ
  apart : ∀ i ∈ I, ∀ j ∈ I, centre ω i < centre ω j →
    ∀ P ∈ V, ∀ Q ∈ V, Across (p i P) (p j Q)

theorem Room.stable {α : Type*} [TopologicalSpace α] {a : α} {p : α → Index → Point → Point}
    (hc : ∀ i ∈ I, ∀ P ∈ V, Point.Continuous (fun t => p t i P) a)
    (h : Room I V ω τ (p a)) : ∀ᶠ t in 𝓝 a, Room I V ω τ (p t) := by
  have hn : ∀ᶠ t in 𝓝 a, ∀ i ∈ I, ∀ P ∈ V,
      |(p t i P).x| < τ ∧ |(p t i P).z| < τ := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun P hp => ?_
    have hP := hc i hi P hp
    exact (hP.x.abs.eventually_lt continuousAt_const (h.near i hi P hp).1).and
      (hP.z.abs.eventually_lt continuousAt_const (h.near i hi P hp).2)
  have he : ∀ᶠ t in 𝓝 a, ∀ i ∈ I, ∀ j ∈ I, centre ω i < centre ω j →
      ∀ P ∈ V, ∀ Q ∈ V, Across (p t i P) (p t j Q) := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases hij : centre ω i < centre ω j
    · have he' : ∀ᶠ t in 𝓝 a, ∀ P ∈ V, ∀ Q ∈ V, Across (p t i P) (p t j Q) := by
        refine (eventually_all_finset _).mpr fun P hp => (eventually_all_finset _).mpr fun Q hq => ?_
        obtain ⟨ht,hl,hr⟩ := h.apart i hi j hj hij P hp Q hq
        have hP := hc i hi P hp
        have hQ := hc j hj Q hq
        have hs : ContinuousAt (fun t => secant (p t i P) (p t j Q)) a :=
          (hQ.z.sub hP.z).div (hQ.x.sub hP.x) (sub_ne_zero.mpr ht.ne')
        exact (hP.x.eventually_lt hQ.x ht).and
          ((continuousAt_const.eventually_lt hs hl).and (hs.eventually_lt continuousAt_const hr))
      exact he'.mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ h' => (hij h').elim
  filter_upwards [hn,he] with t hn' he'
  exact ⟨hn',he'⟩

theorem Separated.initial (hs : Separated ω τ β L L' I) (V : Finset Point) :
    Room I V ω τ (fun i => (copy ω 0 i).pt 0) := by
  constructor
  · intro i hi P _
    rw [centre_pt]
    exact ⟨hs.close i hi, hs.close i hi⟩
  · intro i _ j _ hij P _ Q _
    rw [centre_pt, centre_pt]
    simp [Across, secant, hij, div_self (sub_ne_zero.mpr hij.ne')]
    norm_num

theorem Separated.shrink (hs : Separated ω τ β L L' I) (V : Finset Point) :
    ∀ᶠ r in smallPos, Room I V ω τ (fun i => (copy ω 0 i).pt r) := by
  apply eventually_small
  apply Room.stable (p := fun r i => (copy ω 0 i).pt r) _ (hs.initial V)
  exact fun i hi P _ => (Map.const _).pt continuousAt_id P (hs.good i hi).pos.ne'

theorem Separated.room (hs : Separated ω τ β L L' I) (V : Finset Point)
    (p : ℚ → ℚ → Index → Point → Point)
    (hc : ∀ r, 0 < r → ∀ i ∈ I, ∀ P ∈ V, Point.Continuous (fun ε => p r ε i P) 0)
    (hz : ∀ r, 0 < r → ∀ i ∈ I, ∀ P ∈ V, p r 0 i P = (copy ω 0 i).pt r P) :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos, Room I V ω τ (p r ε) := by
  filter_upwards [hs.shrink V, eventually_pos] with r hr hpos
  apply eventually_small
  apply Room.stable (hc r hpos)
  constructor
  · intro i hi P hp
    rw [hz r hpos i hi P hp]
    exact hr.near i hi P hp
  · intro i hi j hj hij P hp Q hq
    rw [hz r hpos i hi P hp, hz r hpos j hj Q hq]
    exact hr.apart i hi j hj hij P hp Q hq

theorem Separated.room_pt (hs : Separated ω τ β L L' I) (V : Finset Point) :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos,
      Room I V ω τ (fun i => (copy ω ε i).pt r) := by
  apply hs.room V (fun r ε i => (copy ω ε i).pt r) _ (by intros; rfl)
  exact fun _ _ i hi P _ => (copy_varies ω _ continuousAt_id rfl).pt
    continuousAt_const P (hs.good i hi).pos.ne'
end Unbalanced.Grid

-- Unbalanced.Drawing.Copy
namespace Unbalanced.Grid
open Finset Filter
open scoped Topology
namespace Map

def motion (g : Map) (r : ℚ) : Motion := ⟨g.pt r, g.line r⟩
variable {D : Picture} {g : Map} {β η L L' r : ℚ}

theorem Good.keeps (hg : g.Good L L') (h : D.Position η L') (hr : 0 < r) :
    (g.motion r).Keeps D.V D.F := by
  have hw (w) (hm : w ∈ D.F) : -1 ≤ w.slope := by
    linarith [(h.flight w hm).min h.range, h.range.small]
  constructor
  · intro P hp Q hq ht
    exact forward hg.pos hr (hg.time_pos (by linarith [h.span.rise _ hp _ hq ht, h.range.small])) ht
  · intro u hu v _ hs
    exact hg.strict (hw u hu) hs
  · intro P _ w hm
    exact incidence hg.pos.ne' (hg.time_pos (hw _ hm)).ne' _
  · intro P _ w hm d hd
    have hh := Map.compare hg.pos.ne' (hg.time_pos (hw _ hm)) hr P
    cases d
    · exact hh.2.mpr hd
    · exact neg_lt_neg (hh.1.mpr (neg_lt_neg_iff.mp hd))

theorem Good.base_change (hg : g.Good L L') (h : D.Position η L')
    (hl : Range β L) (hr : 0 < r) (hd : g.d = 0)
    (hlo : ∀ m : ℚ, |m| ≤ η → |g.slope m| < β) :
    D.Change (g.motion r) ∧ (D.map (g.motion r)).Position β L := by
  have htype (w) (hw : w ∈ D.F) :
      (Desc ((g.motion r).w w) ↔ Desc w) ∧ Flight β L ((g.motion r).w w) := by
    by_cases h' : Desc w
    · have h₁ := hlo _ ((h.flight _ hw).low h.range.steep h').le
      exact ⟨iff_of_true ((le_abs_self _).trans_lt (h₁.trans (by linarith [hl.small] : β < 1))) h',
        .inl h₁⟩
    · have h₁ := hg.large (by linarith [h.range.steep]) ((h.flight _ hw).high h.range.small h')
      exact ⟨iff_of_false (not_lt.mpr ((by linarith [hl.steep] : 1 ≤ L).trans h₁.le)) h', .inr h₁⟩
  have he : D.Change (g.motion r) := by
    refine ⟨hg.keeps h hr, ?_, fun _ hw => (htype _ hw).1⟩
    intro P _
    change (g.pt r P).z = (g.pt r P).x ↔ P.z = P.x
    rw [eq_comm, ← sub_eq_zero, diagonal hg.pos.ne' hd, mul_eq_zero_iff_left hr.ne',
      sub_eq_zero, eq_comm]
  refine ⟨he,h.transport hl he ?_ ?_ fun _ hw => (htype _ hw).2⟩
  · intro P hp
    change (g.pt r P).z ≤ (g.pt r P).x
    rw [← sub_nonneg, diagonal hg.pos.ne' hd]
    exact mul_nonneg hr.le (sub_nonneg.mpr (h.under _ hp))
  · intro P hp Q hq ht
    have hs := h.span.rise P hp Q hq ht
    have hη : -1 ≤ -η := by linarith [h.range.small]
    rw [motion, secant_pt hg.pos hr (hg.time_pos (hη.trans hs.le)) ht]
    exact (abs_lt.mp (hlo (-η) (by simp [abs_of_pos h.range.pos]))).1.trans (hg.strict hη hs)
end Map

def foot (w : Wire) := diag (w.intercept / (1 - w.slope))

theorem foot_on {w : Wire} (h : w.slope ≠ 1) :
    height (foot w).x w = (foot w).z := by
  have he : (1 - w.slope) * (w.intercept / (1 - w.slope)) = w.intercept :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr h.symm)
  dsimp only [foot, diag, height]
  linarith

theorem foot_eq {P : Point} {w : Wire} (h : w.slope ≠ 1)
    (hp : OnH P) (hw : height P.x w = P.z) : foot w = P := by
  have he : w.intercept / (1 - w.slope) = P.x := by
    apply (div_eq_iff (sub_ne_zero.mpr h.symm)).mpr
    unfold OnH at hp
    unfold height at hw
    linarith
  exact Point.ext he (he.trans hp.symm)
end Unbalanced.Grid

-- Unbalanced.Drawing.Anchors
namespace Unbalanced
open Finset Filter
open scoped Topology
namespace Picture

def Anchored (D : Picture) (P : Point) := ∃ w ∈ D.F, height P.x w = P.z

noncomputable def anchor (D : Picture) (P : Point) : Wire := by
  classical
  exact if h : D.Anchored P then h.choose else ⟨0,0⟩

theorem anchor_spec {D : Picture} {P : Point} (h : D.Anchored P) :
    D.anchor P ∈ D.F ∧ height P.x (D.anchor P) = P.z := by
  unfold anchor
  rw [dif_pos h]
  exact h.choose_spec

theorem Position.anchor_eq {D : Picture} {P : Point} {w : Wire} {α L : ℚ}
    (h : D.Position α L) (hp : P ∈ D.V) (hd : OnH P) (hw : w ∈ D.F)
    (hh : height P.x w = P.z) : D.anchor P = w := by
  have ha := anchor_spec (D := D) (P := P) ⟨w,hw,hh⟩
  exact h.anchor P hp hd _ ha.1 ha.2 w hw hh

noncomputable def reset (D : Picture) (e : Motion) : Motion := by
  classical
  exact ⟨fun P => if P ∈ D.V ∧ OnH P then
      if D.Anchored P then Grid.foot (e.w (D.anchor P)) else diag (e.p P).x
    else e.p P, e.w⟩

@[simp] theorem reset_wire (D : Picture) (e : Motion) : (D.reset e).w = e.w := rfl
variable {D : Picture} {α β L M : ℚ} {f : ℚ → Motion} {e : Motion}

theorem reset_on (e : Motion) (P : Point) (hp : P ∈ D.V) (hh : OnH P) :
    OnH ((D.reset e).p P) := by
  simp only [reset, hp, hh, and_self, ↓reduceIte]
  split <;> rfl

theorem Position.reset_hits (h : D.Position α L) (hi : e.Incidences D.V D.F)
    (hn : ∀ w ∈ D.F, (e.w w).slope ≠ 1) : (D.reset e).Incidences D.V D.F := by
  intro P hp w hw hh
  by_cases hd : OnH P
  · have ha : D.Anchored P := ⟨w,hw,hh⟩
    simp only [reset, hp, hd, and_self, ha, ↓reduceIte, h.anchor_eq hp hd hw hh]
    exact Grid.foot_on (hn w hw)
  · simpa only [reset, hd, and_false, ↓reduceIte] using hi P hp w hw hh

theorem reset_eq (he : D.Change e) (h : (D.map e).Position β M) : D.reset e = e := by
  suffices hh : (D.reset e).p = e.p by
    exact congrArg (fun p => Motion.mk p e.w) hh
  funext P
  by_cases hc : P ∈ D.V ∧ OnH P
  · have hp := (he.onH _ hc.1).mpr hc.2
    simp only [reset, hc.1, hc.2, and_self, ↓reduceIte]
    split
    next ha =>
      obtain ⟨hw,hh⟩ := anchor_spec ha
      exact Grid.foot_eq ((h.flight _ (mem_image_of_mem _ hw)).transverse h.range) hp
        (he.keeps.hit _ hc.1 _ hw hh)
    next => apply Point.ext; exact rfl; exact hp.symm
  · simp [reset, hc]

theorem reset_varies (hv : Motion.Varies f D.V D.F)
    (h : (D.map (f 0)).Position β M) :
    Motion.Varies (fun t => D.reset (f t)) D.V D.F := by
  refine ⟨?_, hv.line⟩
  intro P hp
  have hP := hv.pt _ hp
  by_cases hd : OnH P
  · by_cases ha : D.Anchored P
    · have hw := (anchor_spec ha).1
      have hh := hv.line _ hw
      have hn := (h.flight _ (mem_image_of_mem _ hw)).transverse h.range
      have ht := hh.intercept.div (continuousAt_const.sub hh.slope) (sub_ne_zero.mpr hn.symm)
      simp only [reset, hp, hd, and_self, ha, ↓reduceIte]
      exact ⟨ht,ht⟩
    · simp only [reset, hp, hd, and_self, ha, ↓reduceIte]
      exact ⟨hP.x,hP.x⟩
  · simp only [reset, hd, and_false, ↓reduceIte]
    exact hP

theorem Position.stable_reset (h : D.Position α L) (hv : Motion.Varies f D.V D.F)
    (he : D.Change (f 0)) (h₀ : (D.map (f 0)).Position β M)
    (hi : ∀ᶠ t in smallPos, (f t).Incidences D.V D.F) :
    ∀ᶠ t in smallPos, D.Change (D.reset (f t)) ∧ (D.map (D.reset (f t))).Position β M := by
  have hn : ∀ᶠ t in smallPos, ∀ w ∈ D.F, ((f t).w w).slope ≠ 1 := by
    refine (eventually_all_finset _).mpr fun w hw => eventually_small ?_
    exact (hv.line w hw).slope.eventually_ne
      ((h₀.flight _ (mem_image_of_mem _ hw)).transverse h₀.range)
  have heq := reset_eq he h₀
  apply h.stable (reset_varies hv h₀) (by rwa [heq]) (β := β) (M := M) (by rwa [heq])
  · filter_upwards [hi,hn] with t hi hn
    exact h.reset_hits hi hn
  · exact Eventually.of_forall fun _ => reset_on _
end Picture
namespace Grid.Packed
variable {q : ℕ} {ω τ β η L L' : ℚ} {hω : 0 < ω} {A B : Finset ℚ}
  {D : Picture} {i : Index} {r : ℚ}

noncomputable def resetCopy (D : Picture) (ω r ε : ℚ) (i : Index) :=
  D.reset ((copy ω ε i).motion r)
variable (hp : Packed q hω τ β L L' η A B) (h : D.Position η L') (hl : Range β L)
include hp h

theorem varies (hi : i ∈ A ×ˢ B) (r : ℚ) :
    Motion.Varies (fun ε => (copy ω ε i).motion r) D.V D.F := by
  have hc := copy_varies ω i continuousAt_id rfl
  have hg := hp.sep.good i hi
  refine ⟨fun P _ => hc.pt continuousAt_const P hg.pos.ne', ?_⟩
  exact fun w hw => hc.line continuousAt_const w
    (hg.time_pos (by linarith [(h.flight w hw).min h.range, h.range.small])).ne'
include hl

theorem base (hi : i ∈ A ×ˢ B) (hr : 0 < r) :
    D.Change ((copy ω 0 i).motion r) ∧ (D.map ((copy ω 0 i).motion r)).Position β L :=
  (hp.sep.good _ hi).base_change h hl hr (by rw [copy_zero]) (hp.bounds.low i hi)

theorem position (hi : i ∈ A ×ˢ B) (hr : 0 < r) :
    ∀ᶠ ε in smallPos, D.Change (resetCopy D ω r ε i) ∧
      (D.map (resetCopy D ω r ε i)).Position β L := by
  obtain ⟨he,h₀⟩ := hp.base h hl hi hr
  apply h.stable_reset (hp.varies h hi r) he h₀
  filter_upwards [eventually_small ((copy_varies ω i continuousAt_id rfl).good
    (by linarith [h.range.steep]) (hp.sep.good _ hi))] with ε hg
  exact (hg.keeps h hr).hit

theorem room :
    ∀ᶠ r in smallPos, ∀ᶠ ε in smallPos,
      Room (A ×ˢ B) D.V ω τ (fun i => (resetCopy D ω r ε i).p) := by
  apply hp.sep.room D.V (fun r ε i => (resetCopy D ω r ε i).p)
  · intro r hr i hi
    exact (Picture.reset_varies (hp.varies h hi r) (hp.base h hl hi hr).2).pt
  · intro r hr i hi P _
    obtain ⟨he,h₀⟩ := hp.base h hl hi hr
    rw [resetCopy, Picture.reset_eq he h₀]
    rfl
end Grid.Packed
end Unbalanced

-- Unbalanced.Drawing.View
namespace Unbalanced
open Finset

def Shallow (w : Wire) := 99/100 < w.slope ∧ w.slope < 101/100 ∧ |w.intercept| < 1/100

def PairH (V : Finset Point) (P Q : Point) :=
  P ∈ V ∧ Q ∈ V ∧ OnH P ∧ OnH Q ∧ P.x < Q.x

def Deferred (V : Finset Point) (e : Motion) (w : Wire) :=
  ∃ P Q, PairH V P Q ∧ w = chord (e.p P) (e.p Q)

structure Bent (V : Finset Point) (e : Motion) : Prop where
  near : ∀ P Q, PairH V P Q → Shallow (chord (e.p P) (e.p Q))
  above : ∀ P Q, PairH V P Q → ∀ X ∈ V, X.x < P.x ∨ Q.x < X.x →
    (e.p X).z < height (e.p X).x (chord (e.p P) (e.p Q))

structure View (V : Finset Point) (F : Finset Wire) (e : Motion) : Prop where
  keeps : e.Keeps V F
  bent : Bent V e
  low : ∀ w ∈ F, Desc w → (e.w w).slope < 1/2
  high : ∀ w ∈ F, ¬Desc w → 2 < (e.w w).slope
variable {V W : Finset Point} {F G : Finset Wire} {P Q X Y : Point} {e f : Motion} {w : Wire}

theorem PairH.mono (h : PairH V P Q) (hv : V ⊆ W) : PairH W P Q :=
  ⟨hv h.1, hv h.2.1, h.2.2⟩

theorem Deferred.mono (h : Deferred V e w) (hv : V ⊆ W) : Deferred W e w := by
  obtain ⟨P,Q,hp,rfl⟩ := h
  exact ⟨P,Q,hp.mono hv,rfl⟩

theorem Deferred.shallow (h : Deferred V e w) (hb : Bent V e) : Shallow w := by
  obtain ⟨P,Q,hp,rfl⟩ := h
  exact hb.near _ _ hp

theorem View.mono (h : View V F e) (hv : W ⊆ V) (hf : G ⊆ F) : View W G e :=
  ⟨h.keeps.mono hv hf, ⟨fun _ _ hp => h.bent.near _ _ (hp.mono hv),
    fun _ _ hp _ hx => h.bent.above _ _ (hp.mono hv) _ (hv hx)⟩,
    fun _ hw => h.low _ (hf hw), fun _ hw => h.high _ (hf hw)⟩

theorem View.before (h : View V F e) (hp : PairH V P Q) :
    (e.p P).x < (e.p Q).x := h.keeps.time _ hp.1 _ hp.2.1 hp.2.2.2.2

theorem View.slope_drop (h : View V F e) (hp : PairH V P Q) (hq : PairH V X Y)
    (ht : Q.x ≤ X.x) (hinj : Set.InjOn Point.x ↑V) :
    secant (e.p X) (e.p Y) < secant (e.p P) (e.p Q) := by
  have hc := h.bent.above _ _ hp _ hq.2.1 (.inr (ht.trans_lt hq.2.2.2.2))
  have hl := h.before hp
  have hr := h.before hq
  rcases ht.eq_or_lt with he | he
  · have h' := hinj hp.2.1 hq.1 he
    subst X
    rw [secant, div_lt_iff₀ (sub_pos.mpr hr)]
    have he := chord_right (P := e.p P) (Q := e.p Q) hl.ne
    unfold chord height at hc he
    rw [slope_through] at hc he
    linarith
  · have hmid := h.keeps.time Q hp.2.1 X hq.1 he
    have hm : PairH V Q X := ⟨hp.2.1,hq.1,hp.2.2.2.1,hq.2.2.1,he⟩
    have hd := h.bent.above _ _ hm _ hp.1 (.inl hp.2.2.2.2)
    have hd' := h.bent.above _ _ hq _ hp.2.1 (.inl he)
    exact ((lt_secant_iff hmid).mpr hd').trans ((lt_secant_iff hl).mpr hd)
namespace Picture
variable {D : Picture}

theorem Change.pair (h : D.Change e) (hp : PairH D.V P Q) :
    PairH (D.map e).V (e.p P) (e.p Q) :=
  ⟨mem_image_of_mem _ hp.1, mem_image_of_mem _ hp.2.1, (h.onH _ hp.1).mpr hp.2.2.1,
    (h.onH _ hp.2.1).mpr hp.2.2.2.1, h.keeps.time _ hp.1 _ hp.2.1 hp.2.2.2.2⟩

theorem Change.view (h : D.Change e) (hf : View (D.map e).V (D.map e).F f) :
    View D.V D.F (e.thenDo f) := by
  refine ⟨h.keeps.comp hf.keeps, ⟨fun _ _ hp => hf.bent.near _ _ (h.pair hp), ?_⟩,
    fun _ hw hd => hf.low _ (mem_image_of_mem _ hw) ((h.type _ hw).mpr hd),
    fun _ hw hd => hf.high _ (mem_image_of_mem _ hw) ((h.type _ hw).not.mpr hd)⟩
  intro P Q hp X hx ht
  exact hf.bent.above _ _ (h.pair hp) _ (mem_image_of_mem _ hx)
    (ht.imp (h.keeps.time _ hx _ hp.1) (h.keeps.time _ hp.2.1 _ hx))

theorem Change.deferred (h : D.Change e) (hw : Deferred D.V (e.thenDo f) w) :
    Deferred (D.map e).V f w := by
  obtain ⟨P,Q,hp,rfl⟩ := hw
  exact ⟨_,_,h.pair hp,rfl⟩
end Picture
end Unbalanced

-- Unbalanced.Drawing.Bending
namespace Unbalanced
open Finset Filter
open scoped Topology
namespace Picture

def fall (P : Point) := (P.x + 1)^2

noncomputable def speed (D : Picture) (P : Point) := fall P / (1 - (D.anchor P).slope)

noncomputable def bend (D : Picture) (ν : ℚ) : Motion :=
  ⟨fun P => if OnH P then
    let x := P.x + ν * D.speed P
    ⟨x, x - ν * fall P⟩
    else P, fun w => w⟩
variable {D : Picture} {P Q X : Point} {α L : ℚ}

@[simp] theorem bend_wire (D : Picture) (ν : ℚ) (w : Wire) : (D.bend ν).w w = w := rfl

@[simp] theorem bend_zero (D : Picture) : D.bend 0 = Motion.id := by
  suffices hh : (D.bend 0).p = Motion.id.p from congrArg (fun p => Motion.mk p Motion.id.w) hh
  funext P
  by_cases hp : OnH P
  · simp only [bend, Motion.id, hp, ↓reduceIte, zero_mul, add_zero, sub_zero]
    apply Point.ext
    · rfl
    · exact hp.symm
  · simp [bend, hp, Motion.id]

theorem bend_off (hn : ¬OnH P) (D : Picture) (ν : ℚ) : (D.bend ν).p P = P := by
  simp [bend, hn]

theorem bend_start (D : Picture) (ν : ℚ) : (D.bend ν).p (diag (-1)) = diag (-1) := by
  simp [bend, speed, fall, diag, OnH]

theorem bend_z (h : OnH P) (D : Picture) (ν : ℚ) :
    ((D.bend ν).p P).z = ((D.bend ν).p P).x - ν * fall P := by simp [bend, h]

theorem bend_hit_of
    (unique : ∀ P ∈ D.V, OnH P → ∀ u ∈ D.F, height P.x u = P.z →
      ∀ w ∈ D.F, height P.x w = P.z → u = w)
    (transverse : ∀ w ∈ D.F, w.slope ≠ 1) (ν : ℚ) :
    (D.bend ν).Incidences D.V D.F := by
  intro P hp w hw he
  by_cases hd : OnH P
  · have hs : (1 - w.slope) * D.speed P = fall P := by
      have ha := anchor_spec (D := D) (P := P) ⟨w,hw,he⟩
      rw [speed, unique _ hp hd _ ha.1 ha.2 _ hw he]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr (transverse _ hw).symm)
    simp only [bend, hd, ↓reduceIte, height]
    unfold height at he
    unfold OnH at hd
    linear_combination he + hd - ν * hs
  · rw [bend_off hd]; exact he

theorem Position.bend_hit (h : D.Position α L) (ν : ℚ) :
    (D.bend ν).Incidences D.V D.F :=
  bend_hit_of h.anchor (fun _ hw => (h.flight _ hw).transverse h.range) ν

theorem bend_varies (D : Picture) : Motion.Varies D.bend D.V D.F := by
  constructor
  · intro P _
    by_cases h : OnH P <;> constructor <;> simp only [bend, h, ↓reduceIte] <;> fun_prop
  · intro w _
    exact ⟨continuousAt_const, continuousAt_const⟩

theorem bend_chord (h : PairH D.V P Q) :
    Wire.Continuous (fun ν => chord ((D.bend ν).p P) ((D.bend ν).p Q)) 0 ∧
    chord ((D.bend 0).p P) ((D.bend 0).p Q) = ⟨1,0⟩ := by
  have hp := D.bend_varies.pt P h.1
  have hq := D.bend_varies.pt Q h.2.1
  have ht := h.2.2.2.2
  have hs : ContinuousAt (fun ν => secant ((D.bend ν).p P) ((D.bend ν).p Q)) 0 :=
    (hq.z.sub hp.z).div (hq.x.sub hp.x) (by simp [Motion.id, sub_ne_zero.mpr ht.ne'])
  constructor
  · exact ⟨hs,hp.z.sub (hs.mul hp.x)⟩
  · have hp' : P.z = P.x := h.2.2.1
    have hq' : Q.z = Q.x := h.2.2.2.1
    simp [Motion.id, chord, through, secant, hp', hq', div_self (sub_ne_zero.mpr ht.ne')]

private theorem exterior_det (h : PairH D.V P Q) (hx : X ∈ D.V)
    (ht : X.x < P.x ∨ Q.x < X.x) :
    ∀ᶠ ν in smallPos, (fall Q - fall P) * (((D.bend ν).p X).x - ((D.bend ν).p P).x) <
      (fall X - fall P) * (((D.bend ν).p Q).x - ((D.bend ν).p P).x) := by
  have hp := (D.bend_varies.pt P h.1).x
  have hq := (D.bend_varies.pt Q h.2.1).x
  have hx' := (D.bend_varies.pt X hx).x
  apply eventually_small
  apply ContinuousAt.eventually_lt
  · fun_prop
  · fun_prop
  · have hl := h.2.2.2.2
    have hpos : 0 < (X.x - P.x) * (X.x - Q.x) := by
      rcases ht with ht | ht
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans hl))
      · exact mul_pos (sub_pos.mpr (hl.trans ht)) (sub_pos.mpr ht)
    simp only [bend_zero, Motion.id, fall]
    linarith [mul_pos (sub_pos.mpr hl) hpos]

private theorem bend_above (h : PairH D.V P Q) (hx : X ∈ D.V) (hd : OnH X)
    (ht : X.x < P.x ∨ Q.x < X.x) :
    ∀ᶠ ν in smallPos, ((D.bend ν).p X).z < height ((D.bend ν).p X).x
      (chord ((D.bend ν).p P) ((D.bend ν).p Q)) := by
  have ht' := (D.bend_varies.pt P h.1).x.eventually_lt (D.bend_varies.pt Q h.2.1).x
    (by simpa only [bend_zero, Motion.id] using h.2.2.2.2)
  filter_upwards [exterior_det h hx ht, eventually_pos, eventually_small ht'] with ν hdet hν hpq
  rw [chord, height_through, secant, div_mul_eq_mul_div, ← sub_lt_iff_lt_add', lt_div_iff₀
    (sub_pos.mpr hpq), bend_z h.2.2.1, bend_z h.2.2.2.1, bend_z hd]
  linear_combination ν * hdet

theorem bent_of (h : ∀ X ∈ D.V, X.z ≤ X.x) : ∀ᶠ ν in smallPos, Bent D.V (D.bend ν) := by
  have he : ∀ᶠ ν in smallPos, ∀ P ∈ D.V, ∀ Q ∈ D.V, PairH D.V P Q →
      Shallow (chord ((D.bend ν).p P) ((D.bend ν).p Q)) ∧ ∀ X ∈ D.V, X.x < P.x ∨ Q.x < X.x →
      ((D.bend ν).p X).z < height ((D.bend ν).p X).x
        (chord ((D.bend ν).p P) ((D.bend ν).p Q)) := by
    refine (eventually_all_finset _).mpr fun P _ => (eventually_all_finset _).mpr fun Q _ => ?_
    by_cases hc : PairH D.V P Q
    · obtain ⟨hcont,hz⟩ := bend_chord hc
      have hn : ∀ᶠ ν in 𝓝 (0:ℚ), Shallow (chord ((D.bend ν).p P) ((D.bend ν).p Q)) := by
        unfold Shallow
        simp only [eventually_and]
        exact ⟨continuousAt_const.eventually_lt hcont.slope (by rw [hz]; norm_num),
          hcont.slope.eventually_lt continuousAt_const (by rw [hz]; norm_num),
          hcont.intercept.abs.eventually_lt continuousAt_const (by rw [hz]; norm_num)⟩
      have ha : ∀ᶠ ν in smallPos, ∀ X ∈ D.V, X.x < P.x ∨ Q.x < X.x →
          ((D.bend ν).p X).z < height ((D.bend ν).p X).x
            (chord ((D.bend ν).p P) ((D.bend ν).p Q)) := by
        refine (eventually_all_finset _).mpr fun X hx => ?_
        by_cases ht : X.x < P.x ∨ Q.x < X.x
        · by_cases hd : OnH X
          · exact (bend_above hc hx hd ht).mono fun _ hh _ => hh
          · have hv := D.bend_varies.pt X hx
            have hh := hv.z.eventually_lt (hcont.height hv.x)
              (by rw [hz, bend_zero]; simpa [Motion.id, height] using (h X hx).lt_of_ne hd)
            exact (eventually_small hh).mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h => (ht h).elim
      exact ((eventually_small hn).and ha).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hc h).elim
  filter_upwards [he] with ν hh
  exact ⟨fun _ _ hp => (hh _ hp.1 _ hp.2.1 hp).1,fun _ _ hp => (hh _ hp.1 _ hp.2.1 hp).2⟩

theorem Position.bent (h : D.Position α L) : ∀ᶠ ν in smallPos, Bent D.V (D.bend ν) :=
  bent_of h.under

theorem Position.view (h : D.Position α L) : ∀ᶠ ν in smallPos, View D.V D.F (D.bend ν) := by
  have hk := D.bend_varies.keeps (by rw [bend_zero]; exact Motion.id_keeps _ _)
    (Eventually.of_forall h.bend_hit)
  filter_upwards [h.bent,hk] with ν hb hk
  exact ⟨hk,hb,fun w hw hd => ((le_abs_self _).trans_lt
    ((h.flight w hw).low h.range.steep hd)).trans h.range.small,
    fun w hw hd => h.range.steep.trans ((h.flight w hw).high h.range.small hd)⟩
end Picture
end Unbalanced

-- Unbalanced.Drawing.Realize
namespace Unbalanced.Picture
open Finset

structure Realized (D : Picture) (k b : ℕ) (e : Motion) (T : Chain) (H : Finset Wire) : Prop where
  fits : T.Fits k
  start : T.start = .pt (e.p D.A)
  finish : T.finish = .pt (e.p D.B)
  first : T.first.d = .upper
  last : T.last.d = .upper
  vertices : T.inner ⊆ D.V.image e.p
  joints : D.src.image e.p ⊆ T.joints
  lines : T.lines ⊆ D.F.image e.w ∪ H
  top : ∀ w ∈ H, Deferred D.V e w
  cost : H.card ≤ b
  fixed : ∀ w ∈ D.F, T.Admits (e.w w)
  extra : ∀ w ∈ H, T.Admits w
  entries : ∀ w ∈ H, height (e.p D.A).x w = (e.p D.A).z → w ∈ T.first.T.lines
  exits : ∀ w ∈ H, height (e.p D.B).x w = (e.p D.B).z → w ∈ T.last.T.lines

def Flexible (D : Picture) (k b : ℕ) :=
  ∀ e : Motion, View D.V D.F e → ∃ T H, D.Realized k b e T H

structure Ready (D : Picture) (k : ℕ) (c : Counts) (α L : ℚ) : Prop where
  pos : D.Position α L
  build : D.Flexible k c.B
  fixed : D.F.card ≤ c.T
  sources : D.src.card = c.m
  off : ∀ P ∈ D.src, ¬OnH P
  distinct : Set.InjOn Wire.slope ↑D.descending
variable {α L : ℚ} {D : Picture} {e f : Motion} {H : Finset Wire} {T : Chain}
  {k b n : ℕ} {w : Wire}

theorem Flexible.mono (h : D.Flexible k b) (hb : b ≤ n) : D.Flexible k n := by
  intro e he
  obtain ⟨T,H,hT⟩ := h e he
  exact ⟨T,H,{ hT with cost := hT.cost.trans hb }⟩

theorem Flexible.change (h : D.Flexible k b) (hc : D.Change e) : (D.map e).Flexible k b := by
  intro f hf
  obtain ⟨T,H,ht⟩ := h _ (hc.view hf)
  refine ⟨T,H,ht.fits,ht.start,ht.finish,ht.first,ht.last,?_,?_,?_,
    fun _ hw => hc.deferred (ht.top _ hw),ht.cost,?_,ht.extra,ht.entries,ht.exits⟩
  · simpa only [map, image_image, Motion.thenDo] using ht.vertices
  · simpa only [map, image_image, Motion.thenDo] using ht.joints
  · simpa only [map, image_image, Motion.thenDo] using ht.lines
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ht.fixed _ hv

theorem ready {c : Counts} (h : D.Position α L) (hb : D.Flexible k c.B)
    (hf : D.F.card ≤ c.T) (hs : D.src.card = c.m) (ho : ∀ P ∈ D.src, ¬OnH P) :
    ∃ D' : Picture, D'.Ready k c α L := by
  obtain ⟨e,he,hp,hi⟩ := h.separate
  refine ⟨D.map e,hp,hb.change he,card_image_le.trans hf,(h.card_src he.keeps).trans hs,?_,
    hi.mono (coe_subset.mpr (filter_subset _ _))⟩
  intro P hP
  obtain ⟨Q,hq,rfl⟩ := mem_image.mp hP
  exact (he.onH Q (h.sources hq)).not.mpr (ho _ hq)
namespace Realized
variable (ht : D.Realized k b e T H)
include ht

theorem first_width : T.first.n = k :=
  (show T.first.Width k from by
    have hh := ht.fits
    clear * - hh
    induction T with
    | one _ => exact hh
    | cat _ _ _ hl _ => exact hl hh.1).resolve_right (fun h => by simp [ht.first] at h)

theorem own (hw : w ∈ T.lines) : T.Admits w := by
  rcases mem_union.mp (ht.lines hw) with hm | hm
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact ht.fixed _ hv
  · exact ht.extra _ hm

theorem from_vertex {X : Point} (hx : X ∈ T.inner) :
    ∃ P ∈ D.V, X = e.p P ∧ (e.p D.A).x < X.x ∧ X.x < (e.p D.B).x := by
  obtain ⟨P,hP,h⟩ := mem_image.mp (ht.vertices hx)
  obtain ⟨h₁,h₂⟩ := ht.fits.inner_inside hx
  rw [ht.start] at h₁
  rw [ht.finish] at h₂
  exact ⟨P,hP,h.symm,h₁,h₂⟩

theorem first_top (h : D.Position α L) (he : View D.V D.F e) (hw : w ∈ T.first.T.lines)
    (ha : height (e.p D.A).x w = (e.p D.A).z) : w ∈ H := by
  rcases mem_union.mp (ht.lines (T.first_subset hw)) with hm | hm
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact ((h.free v hv).1 ((he.keeps.iff_hit h.span.left hv).mp ha)).elim
  · exact hm

theorem last_top (h : D.Position α L) (he : View D.V D.F e) (hw : w ∈ T.last.T.lines)
    (ha : height (e.p D.B).x w = (e.p D.B).z) : w ∈ H := by
  rcases mem_union.mp (ht.lines (T.last_subset hw)) with hm | hm
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact ((h.free v hv).2 ((he.keeps.iff_hit h.span.right hv).mp ha)).elim
  · exact hm

theorem slope_min {m : ℚ} (he : View D.V D.F e) (hm : m ≤ 99/100)
    (hf : ∀ v ∈ D.F, m < (e.w v).slope) (hw : w ∈ T.lines) : m < w.slope := by
  rcases mem_union.mp (ht.lines hw) with hm' | hm'
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm'
    exact hf _ hv
  · exact hm.trans_lt ((ht.top w hm').shallow he.bent).1

theorem clears (h : D.Position α L) {d : Bend}
    (hs : ∀ P ∈ D.V, d.sign (e.p P).z < d.sign (height (e.p P).x w)) :
    T.Clears d w := by
  refine ⟨?_,?_,?_⟩
  · rw [ht.start]; exact (hs D.A h.span.left).le
  · rw [ht.finish]; exact (hs D.B h.span.right).le
  · intro X hx
    obtain ⟨P,hp,rfl⟩ := mem_image.mp (ht.vertices hx)
    exact hs P hp

theorem downward {P : Point} (hp : P ∈ D.src)
    (hh : height (e.p P).x w = (e.p P).z) (hs : ∀ v ∈ T.lines, w.slope < v.slope) :
    T.Admits w ∧ (e.p D.A).z < height (e.p D.A).x w ∧ height (e.p D.B).x w < (e.p D.B).z := by
  have hc := ht.fits.crossing (d := .lower) (ht.joints (mem_image_of_mem _ hp)) hh
    (fun v hv => neg_lt_neg (hs v hv))
  simpa only [ht.start, ht.finish, Tip.eval_pt, Tip.level_pt, Bend.sign_lower, neg_lt_neg_iff]
    using hc
end Realized
end Unbalanced.Picture

-- Unbalanced.Drawing.Blank
namespace Unbalanced
open Finset

structure Blank (n : ℕ) (P Q : Point) (V : Finset Point) : Prop where
  span : Stretch 0 P Q V
  onH : ∀ X ∈ V, OnH X
  lift : ∀ e : Motion, View V ∅ e → ∃ T : Tree, Dyadic .upper n (.pt (e.p P)) (.pt (e.p Q)) T ∧
    T.inner ⊆ V.image e.p ∧ ∀ w ∈ T.lines, Deferred V e w
variable {V W : Finset Point} {P Q C X Y : Point} {e : Motion} {w : Wire} {n : ℕ}

theorem secant_H (hp : OnH P) (hq : OnH Q) (ht : P.x < Q.x) : secant P Q = 1 := by
  unfold secant OnH at *
  rw [hp,hq,div_self (sub_ne_zero.mpr ht.ne')]
namespace Deferred

theorem drop {U : Finset Point} {F : Finset Wire} {v : Wire}
    (hu : View U F e) (hi : Set.InjOn Point.x ↑U) (hv : V ⊆ U) (hw : W ⊆ U)
    (ht : ∀ X ∈ V, ∀ Y ∈ W, X.x ≤ Y.x)
    (hl : Deferred V e v) (hr : Deferred W e w) : w.slope < v.slope := by
  obtain ⟨P,Q,hp,rfl⟩ := hl
  obtain ⟨X,Y,hx,rfl⟩ := hr
  exact hu.slope_drop (hp.mono hv) (hx.mono hw) (ht _ hp.2.1 _ hx.1) hi
end Deferred
namespace Blank

theorem pair (h : Blank n P Q V) : PairH V P Q :=
  ⟨h.span.left,h.span.right,h.onH _ h.span.left,h.onH _ h.span.right,h.span.time⟩

theorem make (hn : 0 < n) (hp : OnH P) (hq : OnH Q) (ht : P.x < Q.x) :
    ∃ V, Blank n P Q V := by
  induction n generalizing P Q with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · let V := closedVerts P Q ∅
      have hs := Stretch.edge (a := 0) ht (by rw [secant_H hp hq ht]; norm_num)
      have hd : ∀ X ∈ V, OnH X := by
        intro X hx
        simp [V] at hx
        rcases hx with rfl | rfl <;> assumption
      refine ⟨V,hs,hd,?_⟩
      intro e he
      have hh : PairH V P Q := ⟨hs.left,hs.right,hp,hq,ht⟩
      have ht' := he.before hh
      obtain ⟨t,h₁,h₂⟩ := exists_between ht'
      refine ⟨.leaf (chord (e.p P) (e.p Q)), .leaf ⟨_, .inl rfl⟩ ⟨t,h₁,h₂⟩
        (chord_left _ _) (chord_right ht'.ne), empty_subset _, ?_⟩
      intro w hw
      exact ⟨P,Q,hh,mem_singleton.mp hw⟩
    obtain ⟨x,hl,hr⟩ := exists_between ht
    let C := diag x
    obtain ⟨L,hL⟩ := ih hn hp (on_diag x) hl
    obtain ⟨R,hR⟩ := ih hn (on_diag x) hq hr
    have hs := hL.span.join hR.span
    refine ⟨L ∪ R,hs,fun X hx => (mem_union.mp hx).elim (hL.onH X) (hR.onH X),?_⟩
    intro e he
    obtain ⟨T,ht',hv,hf⟩ := hL.lift e (he.mono subset_union_left (empty_subset _))
    obtain ⟨U,hu,hv',hf'⟩ := hR.lift e (he.mono subset_union_right (empty_subset _))
    have hh : PairH (L ∪ R) P Q := ⟨hs.left,hs.right,hp,hq,ht⟩
    have htime := he.before hh
    refine ⟨.fork (e.p C) (chord (e.p P) (e.p Q)) T U,
      .fork ⟨_, .inl rfl⟩ (chord_left _ _) (chord_right htime.ne) ht' hu ?_, ?_, ?_⟩
    · intro u hm v hn
      exact Deferred.drop he hs.inj subset_union_left subset_union_right
        (fun _ hx _ hy => (hL.span.span _ hx).2.trans (hR.span.span _ hy).1)
        (hf _ hm) (hf' _ hn)
    · rw [image_union]
      exact insert_subset (mem_union_left _ (mem_image_of_mem _ hL.span.right))
        (union_subset_union hv hv')
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact ⟨P,Q,hh,rfl⟩
      · exact (mem_union.mp hw).elim (fun h => (hf _ h).mono subset_union_left)
          fun h => (hf' _ h).mono subset_union_right

def gap (P Q : Point) (V : Finset Point) : Picture := ⟨P,Q,V,∅,∅⟩

theorem position {α L : ℚ} (h : Blank n P Q V) (hr : Range α L) :
    (gap P Q V).Position α L := by
  refine ⟨hr,h.span.mono (by linarith [hr.pos]),h.pair.2.2.1,h.pair.2.2.2.1,
    fun X hx => (h.onH X hx).le,?_,?_,?_,?_,empty_subset _⟩ <;> simp [gap]

theorem flexible (h : Blank n P Q V) : (gap P Q V).Flexible n (chords n) := by
  intro e he
  obtain ⟨T,ht,hv,hf⟩ := h.lift e he
  let b : Block := ⟨_,_,_,_,_,ht⟩
  refine ⟨.one b,T.lines,.inl rfl,rfl,rfl,rfl,rfl,hv,?_,subset_union_right,hf,?_,?_,?_,
    fun _ hw _ => hw, fun _ hw _ => hw⟩
  · simp [gap]
  · exact ht.card.le
  · simp [gap]
  · exact fun _ hw => .inl hw
end Blank
end Unbalanced

-- Unbalanced.Drawing.Append
namespace Unbalanced
open Finset
variable {V : Finset Point} {P Q X : Point} {w : Wire} {e : Motion}

theorem Bent.weak (h : Bent V e) (hi : Set.InjOn Point.x ↑V) (hp : PairH V P Q)
    (hx : X ∈ V) (ht : X.x ≤ P.x ∨ Q.x ≤ X.x)
    (ht' : (e.p P).x < (e.p Q).x) :
    (e.p X).z ≤ height (e.p X).x (chord (e.p P) (e.p Q)) := by
  rcases ht with ht | ht
  · rcases ht.eq_or_lt with he | hl
    · rw [hi hx hp.1 he, chord_left]
    · exact (h.above P Q hp X hx (.inl hl)).le
  · rcases ht.eq_or_lt with he | hl
    · rw [← hi hp.2.1 hx he, chord_right ht'.ne]
    · exact (h.above P Q hp X hx (.inr hl)).le
namespace Picture

def append (D E : Picture) : Picture :=
  ⟨D.A,E.B,D.V ∪ E.V,D.F ∪ E.F,D.src ∪ E.src⟩

structure Link (D E : Picture) : Prop where
  seam : D.B = E.A
  later : ∀ w ∈ D.F, ∀ P ∈ E.V, Flanks D.A P w
  earlier : ∀ w ∈ E.F, ∀ P ∈ D.V, Flanks P E.B w
variable {D E : Picture} {α L : ℚ} {k b c : ℕ} {T U : Chain} {H G : Finset Wire}

theorem Position.append (hd : D.Position α L) (he : E.Position α L) (hl : D.Link E) :
    (D.append E).Position α L := by
  have hs := hd.span.join (show Stretch (-α) D.B E.B E.V by rw [hl.seam]; exact he.span)
  refine ⟨hd.range,hs,hd.start,he.finish,fun P hp => (mem_union.mp hp).elim
    (hd.under P) (he.under P),fun w hw => (mem_union.mp hw).elim (hd.flight w) (he.flight w),
    ?_,?_,?_,union_subset_union hd.sources he.sources⟩
  · intro w hw
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨P,hp,h⟩ := hd.contact w hw
      exact ⟨P,mem_union_left _ hp,h⟩
    · obtain ⟨P,hp,h⟩ := he.contact w hw
      exact ⟨P,mem_union_right _ hp,h⟩
  · intro P hp hP w hw hh v hv hv'
    rcases mem_union.mp hp with hp | hp
    · have h (u) (hu : u ∈ D.F ∪ E.F) (he' : height P.x u = P.z) : u ∈ D.F :=
        (mem_union.mp hu).resolve_right fun hu => (hl.earlier _ hu _ hp).free.1 he'
      exact hd.anchor _ hp hP w (h _ hw hh) hh v (h _ hv hv') hv'
    · have h (u) (hu : u ∈ D.F ∪ E.F) (he' : height P.x u = P.z) : u ∈ E.F :=
        (mem_union.mp hu).resolve_left fun hu => (hl.later _ hu _ hp).free.2 he'
      exact he.anchor _ hp hP w (h _ hw hh) hh v (h _ hv hv') hv'
  · intro w hw
    exact (mem_union.mp hw).elim (fun h => hl.later _ h _ he.span.right)
      fun h => hl.earlier _ h _ hd.span.left

theorem Realized.outside (ht : D.Realized k b e T H) (hd : D.Position α L)
    {F : Finset Wire} (hv : View V F e) (hi : Set.InjOn Point.x ↑V)
    (hsub : D.V ⊆ V) (hp : PairH V P Q) (ha : D.B.x ≤ P.x ∨ Q.x ≤ D.A.x) :
    T.Admits (chord (e.p P) (e.p Q)) := by
  have he (X) (hx : X ∈ D.V) : X.x ≤ P.x ∨ Q.x ≤ X.x :=
    ha.imp (fun h => (hd.span.span X hx).2.trans h) fun h => h.trans (hd.span.span X hx).1
  have hw (X) (hx : X ∈ D.V) := hv.bent.weak hi hp (hsub hx) (he X hx) (hv.before hp)
  apply Chain.Clears.admits (d := .upper) _ ht.fits
  refine ⟨by rw [ht.start]; exact hw _ hd.span.left,by rw [ht.finish]; exact hw _ hd.span.right,?_⟩
  intro Y hy
  obtain ⟨X,hx,rfl,h₁,h₂⟩ := ht.from_vertex hy
  apply hv.bent.above P Q hp X (hsub hx)
  rcases ha with ha | ha
  · have hh := (hd.span.span X hx).2.lt_of_ne (fun h => h₂.ne
      (congrArg (fun p => (e.p p).x) (hd.span.inj hx hd.span.right h)))
    exact .inl (hh.trans_le ha)
  · have hh := (hd.span.span X hx).1.lt_of_ne (fun h => h₁.ne
      (congrArg (fun p => (e.p p).x) (hd.span.inj hd.span.left hx h)))
    exact .inr (ha.trans_lt hh)

theorem Realized.later (ht : D.Realized k b e T H) (hd : D.Position α L)
    {F : Finset Wire} (hv : View V F e) (hsub : D.V ⊆ V) (hw : w ∈ F)
    (hh : ∀ P ∈ D.V, Flanks X P w) : T.Admits (e.w w) := by
  by_cases hs : Desc w
  · apply Chain.Clears.admits (d := .lower) _ ht.fits
    apply ht.clears hd
    intro P hp
    have hl := hh P hp
    simp only [Flanks, hs, ↓reduceIte] at hl
    exact hv.keeps.side _ (hsub hp) _ hw .lower (neg_lt_neg hl.2)
  · apply Chain.Clears.admits (d := .upper) _ ht.fits
    apply ht.clears hd
    intro P hp
    have hl := hh P hp
    simp only [Flanks, hs, ↓reduceIte] at hl
    exact hv.keeps.side _ (hsub hp) _ hw .upper hl.2

theorem Realized.earlier (ht : D.Realized k b e T H) (hd : D.Position α L)
    {F : Finset Wire} (hv : View V F e) (hsub : D.V ⊆ V) (hw : w ∈ F)
    (hh : ∀ P ∈ D.V, Flanks P X w) : T.Admits (e.w w) := by
  by_cases hs : Desc w
  · apply Chain.Clears.admits (d := .upper) _ ht.fits
    apply ht.clears hd
    intro P hp
    have hl := hh P hp
    simp only [Flanks, hs, ↓reduceIte] at hl
    exact hv.keeps.side _ (hsub hp) _ hw .upper hl.1
  · apply Chain.Clears.admits (d := .lower) _ ht.fits
    apply ht.clears hd
    intro P hp
    have hl := hh P hp
    simp only [Flanks, hs, ↓reduceIte] at hl
    exact hv.keeps.side _ (hsub hp) _ hw .lower (neg_lt_neg hl.1)

theorem Realized.append (ht : D.Realized k b e T H) (hu : E.Realized k c e U G)
    (hd : D.Position α L) (he : E.Position α L) (hl : D.Link E)
    (hv : View (D.append E).V (D.append E).F e) :
    (D.append E).Realized k (b+c) e (.cat T (e.p D.B) U) (H ∪ G) := by
  have hD := hv.mono (show D.V ⊆ (D.append E).V from subset_union_left)
    (show D.F ⊆ (D.append E).F from subset_union_left)
  have hE := hv.mono (show E.V ⊆ (D.append E).V from subset_union_right)
    (show E.F ⊆ (D.append E).F from subset_union_right)
  have hi := (hd.append he hl).span.inj
  have htime (X) (hx : X ∈ D.V) (Y) (hy : Y ∈ E.V) : X.x ≤ Y.x :=
    (hd.span.span X hx).2.trans (by rw [hl.seam]; exact (he.span.span Y hy).1)
  have hw (w) (hm : w ∈ (D.append E).F) :
      height (e.p D.B).x (e.w w) ≠ (e.p D.B).z := by
    rcases mem_union.mp hm with hm | hm
    · exact (hD.keeps.iff_hit hd.span.right hm).not.mpr (hd.free w hm).2
    · rw [hl.seam]
      exact (hE.keeps.iff_hit he.span.left hm).not.mpr (he.free w hm).1
  refine ⟨⟨ht.fits,hu.fits,ht.finish,by rw [hl.seam]; exact hu.start,fun _ => hu.first_width,?_⟩,
    ht.start,hu.finish,ht.first,hu.last,?_,?_,?_,?_,(card_union_le _ _).trans
      (Nat.add_le_add ht.cost hu.cost),?_,?_,?_,?_⟩
  · intro l hl' hcl r hr' hcr
    rw [ht.last]
    rw [hl.seam] at hcr
    exact Deferred.drop hv hi subset_union_left subset_union_right htime
      (ht.top _ (ht.last_top hd hD hl' hcl)) (hu.top _ (hu.first_top he hE hr' hcr))
  · simp only [Picture.append, image_union, Chain.inner]
    exact insert_subset (mem_union_left _ (mem_image_of_mem _ hd.span.right))
      (union_subset_union ht.vertices hu.vertices)
  · simp only [Picture.append, image_union, Chain.joints]
    exact (union_subset_union ht.joints hu.joints).trans (subset_insert _ _)
  · intro w hw'
    simp only [Picture.append, image_union]
    rcases mem_union.mp hw' with hm | hm
    · exact (mem_union.mp (ht.lines hm)).elim
        (fun h => mem_union_left _ (mem_union_left _ h))
        (fun h => mem_union_right _ (mem_union_left _ h))
    · exact (mem_union.mp (hu.lines hm)).elim
        (fun h => mem_union_left _ (mem_union_right _ h))
        (fun h => mem_union_right _ (mem_union_right _ h))
  · intro w hw'
    exact (mem_union.mp hw').elim (fun h => (ht.top _ h).mono subset_union_left)
      fun h => (hu.top _ h).mono subset_union_right
  · intro w hm
    have hh : T.Allowed U (e.p D.B) (e.w w) := fun h => (hw w hm h).elim
    rcases mem_union.mp hm with h | h
    · exact ⟨ht.fixed w h,hu.later he hv subset_union_right hm (hl.later _ h),hh⟩
    · exact ⟨ht.earlier hd hv subset_union_left hm (hl.earlier _ h),hu.fixed w h,hh⟩
  · intro w hw'
    rcases mem_union.mp hw' with h | h
    · obtain ⟨P,Q,hp,rfl⟩ := ht.top _ h
      exact ⟨ht.extra _ h,hu.outside he hv hi subset_union_right (hp.mono subset_union_left)
        (.inr (htime _ hp.2.1 _ he.span.left)),fun hh hn => (hn (ht.exits _ h hh)).elim⟩
    · obtain ⟨P,Q,hp,rfl⟩ := hu.top _ h
      exact ⟨ht.outside hd hv hi subset_union_left (hp.mono subset_union_right)
        (.inl (htime _ hd.span.right _ hp.1)),hu.extra _ h,fun hh _ hn =>
          hn (hu.entries _ h (by rw [← hl.seam]; exact hh)) |>.elim⟩
  · intro w hw' ha
    rcases mem_union.mp hw' with h | h
    · exact ht.entries _ h ha
    · obtain ⟨P,Q,hp,rfl⟩ := hu.top _ h
      exact ((hv.bent.above _ _ (hp.mono subset_union_right) _ (mem_union_left _ hd.span.left)
        (.inl (hd.span.time.trans_le (htime _ hd.span.right _ hp.1)))).ne ha.symm).elim
  · intro w hw' ha
    rcases mem_union.mp hw' with h | h
    · obtain ⟨P,Q,hp,rfl⟩ := ht.top _ h
      exact ((hv.bent.above _ _ (hp.mono subset_union_left) _ (mem_union_right _ he.span.right)
        (.inr ((htime _ hp.2.1 _ he.span.left).trans_lt he.span.time))).ne ha.symm).elim
    · exact hu.exits _ h ha

theorem Flexible.append (ht : D.Flexible k b) (hu : E.Flexible k c)
    (hd : D.Position α L) (he : E.Position α L) (hl : D.Link E) :
    (D.append E).Flexible k (b+c) := by
  intro e hv
  obtain ⟨T,H,hT⟩ := ht e (hv.mono subset_union_left subset_union_left)
  obtain ⟨U,G,hU⟩ := hu e (hv.mono subset_union_right subset_union_right)
  exact ⟨_,_,hT.append hU hd he hl hv⟩
end Picture
end Unbalanced

-- Unbalanced.Drawing.Gap
namespace Unbalanced
open Finset
variable {P Q X Y : Point} {w : Wire} {α L : ℚ}

theorem secant_lt (ht : X.x < Y.x) : secant X Y < α ↔ Y.z - X.z < α * (Y.x - X.x) :=
  div_lt_iff₀ (sub_pos.mpr ht)
namespace Grid.Across

theorem signs (h : Across P Q) (hr : Range α L) (hf : Flight α L w) :
    (Desc w → height Q.x w - height P.x w < Q.z - P.z) ∧
    (¬Desc w → Q.z - P.z < height Q.x w - height P.x w) := by
  constructor
  · intro hd
    have hs := (le_abs_self _).trans_lt ((hf.low hr.steep hd).trans hr.small)
    have := (secant_gt h.1).mp (hs.trans h.2.1)
    unfold height
    linarith
  · intro hd
    have hs := hr.steep.trans (hf.high hr.small hd)
    have := (secant_lt h.1).mp (h.2.2.trans hs)
    unfold height
    linarith

theorem extend_left (h : Across P Q) (hp : OnH P) (hx : OnH X) (ht : X.x ≤ P.x) :
    Across X Q := by
  refine ⟨ht.trans_lt h.1,(secant_gt (ht.trans_lt h.1)).mpr ?_,(secant_lt (ht.trans_lt h.1)).mpr ?_⟩
  · unfold OnH at *
    linarith [(secant_gt h.1).mp h.2.1]
  · unfold OnH at *
    linarith [(secant_lt h.1).mp h.2.2]
end Grid.Across

theorem Flanks.extend_right (h : Flanks P Q w) (hq : OnH Q) (hx : OnH X) (ht : Q.x ≤ X.x) :
    Flanks P X w := by
  unfold Flanks at *
  unfold OnH at hq hx
  by_cases hd : Desc w <;> simp only [hd, ↓reduceIte] at h ⊢
  · have hm := mul_le_mul_of_nonneg_right (show w.slope ≤ 1 from le_of_lt hd) (sub_nonneg.mpr ht)
    unfold height at *
    exact ⟨h.1,by linarith⟩
  · have hm := mul_le_mul_of_nonneg_right (show 1 ≤ w.slope from not_lt.mp hd) (sub_nonneg.mpr ht)
    unfold height at *
    exact ⟨h.1,by linarith⟩

theorem Flanks.extend_left (h : Flanks P Q w) (hp : OnH P) (hx : OnH X) (ht : X.x ≤ P.x) :
    Flanks X Q w := by
  unfold Flanks at *
  unfold OnH at hp hx
  by_cases hd : Desc w <;> simp only [hd, ↓reduceIte] at h ⊢
  · have hm := mul_le_mul_of_nonneg_right (show w.slope ≤ 1 from le_of_lt hd) (sub_nonneg.mpr ht)
    unfold height at *
    exact ⟨by linarith,h.2⟩
  · have hm := mul_le_mul_of_nonneg_right (show 1 ≤ w.slope from not_lt.mp hd) (sub_nonneg.mpr ht)
    unfold height at *
    exact ⟨by linarith,h.2⟩
namespace Picture

def Apart (D E : Picture) := ∀ P ∈ D.V, ∀ Q ∈ E.V, Grid.Across P Q
variable {D E : Picture} {k b c : ℕ} {V : Finset Point}

theorem Apart.later (h : D.Apart E) (hd : D.Position α L)
    (hw : w ∈ D.F) (Q) (hq : Q ∈ E.V) : Flanks D.A Q w := by
  obtain ⟨P,hp,hh⟩ := hd.contact w hw
  have hs := (h P hp Q hq).signs hd.range (hd.flight w hw)
  have he := hd.flanks w hw
  by_cases h : Desc w <;> simp only [Flanks, h, ↓reduceIte] at he ⊢
  · exact ⟨he.1,by linarith [hs.1 h]⟩
  · exact ⟨he.1,by linarith [hs.2 h]⟩

theorem Apart.earlier (h : D.Apart E) (he : E.Position α L)
    (hw : w ∈ E.F) (P) (hp : P ∈ D.V) : Flanks P E.B w := by
  obtain ⟨Q,hq,hh⟩ := he.contact w hw
  have hs := (h P hp Q hq).signs he.range (he.flight w hw)
  have hv := he.flanks w hw
  by_cases h : Desc w <;> simp only [Flanks, h, ↓reduceIte] at hv ⊢
  · exact ⟨by linarith [hs.1 h],hv.2⟩
  · exact ⟨by linarith [hs.2 h],hv.2⟩

def connect (D E : Picture) (V : Finset Point) :=
  (D.append (Blank.gap D.B E.A V)).append E

theorem connect_F (D E : Picture) (V : Finset Point) : (D.connect E V).F = D.F ∪ E.F := by
  simp [connect,append,Blank.gap]

theorem connect_src (D E : Picture) (V : Finset Point) : (D.connect E V).src = D.src ∪ E.src := by
  simp [connect,append,Blank.gap]

theorem link_gap (hd : D.Position α L) (hg : Blank k D.B Q V) :
    D.Link (Blank.gap D.B Q V) := by
  refine ⟨rfl,?_,by simp [Blank.gap]⟩
  exact fun w hw P hp => (hd.flanks w hw).extend_right hd.finish (hg.onH P hp) (hg.span.span P hp).1

theorem gap_link (he : E.Position α L) (hg : Blank k P E.A V) :
    (Blank.gap P E.A V).Link E := by
  refine ⟨rfl,by simp [Blank.gap],?_⟩
  exact fun w hw X hx => (he.flanks w hw).extend_left he.start (hg.onH X hx) (hg.span.span X hx).2

theorem connect_gap (hd : D.Position α L) (he : E.Position α L)
    (hD : D.Flexible k b) (hE : E.Flexible k c) (ha : D.Apart E) (hg : Blank k D.B E.A V) :
    (D.connect E V).Position α L ∧ (D.connect E V).Flexible k (b + chords k + c) := by
  have h₁ := link_gap hd hg
  have h₂ : (D.append (Blank.gap D.B E.A V)).Link E := by
    refine ⟨rfl,?_,?_⟩
    · intro w hw
      have hm : w ∈ D.F := by simpa [append,Blank.gap] using hw
      exact ha.later hd hm
    · intro w hw X hx
      exact (mem_union.mp hx).elim (ha.earlier he hw X) ((gap_link he hg).earlier w hw X)
  have hp := hg.position hd.range
  have hpos := hd.append hp h₁
  exact ⟨hpos.append he h₂, (hD.append hg.flexible hd hp h₁).append hE hpos he h₂⟩

theorem Apart.disjoint (ha : D.Apart E) (hd : D.Position α L) (he : E.Position α L) :
    Disjoint D.src E.src :=
  disjoint_left.mpr fun _ hp hq => (ha _ (hd.sources hp) _ (he.sources hq)).1.false
end Picture
end Unbalanced

-- Unbalanced.Drawing.Collect
namespace Unbalanced.Picture
open Finset
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {f : ι → ℚ} {E : ι → Picture}
  {α L τ : ℚ} {k : ℕ} {c : Counts} {D : Picture}

structure Collected (E : ι → Picture) (I : Finset ι) (D : Picture)
    (k : ℕ) (c : Counts) (α L : ℚ) : Prop where
  pos : D.Position α L
  build : D.Flexible k (I.card * c.B + (I.card - 1) * chords k)
  first : ∃ i ∈ I, D.A = (E i).A
  last : ∃ i ∈ I, D.B = (E i).B
  vertices : ∀ P ∈ D.V, OnH P ∨ ∃ i ∈ I, P ∈ (E i).V
  wires : ∀ w ∈ D.F, ∃ i ∈ I, w ∈ (E i).F
  fixed : D.F.card ≤ I.card * c.T
  sources : D.src.card = I.card * c.m
  off : ∀ P ∈ D.src, ¬OnH P

theorem collect (hk : 0 < k) (hI : I.Nonempty) (hf : Set.InjOn f ↑I)
    (ha : ∀ i ∈ I, ∀ j ∈ I, f i < f j → (E i).Apart (E j))
    (hp : ∀ i ∈ I, (E i).Position α L)
    (hb : ∀ i ∈ I, (E i).Flexible k c.B)
    (ht : ∀ i ∈ I, (E i).F.card ≤ c.T)
    (hs : ∀ i ∈ I, (E i).src.card = c.m)
    (ho : ∀ i ∈ I, ∀ P ∈ (E i).src, ¬OnH P) :
    ∃ D, Collected E I D k c α L := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    obtain ⟨i,hi,hmax⟩ := I.exists_max_image f hI
    let J := I.erase i
    have hcard := card_erase_add_one hi
    have hsub : J ⊆ I := erase_subset _ _
    by_cases hj : J.Nonempty
    · obtain ⟨D,hD⟩ := ih J (erase_ssubset hi) hj (hf.mono (coe_subset.mpr hsub))
        (fun j hj k hk => ha j (hsub hj) k (hsub hk)) (fun j hj => hp j (hsub hj))
        (fun j hj => hb j (hsub hj)) (fun j hj => ht j (hsub hj))
        (fun j hj => hs j (hsub hj)) (fun j hj => ho j (hsub hj))
      have hfar (j) (hj : j ∈ J) : (E j).Apart (E i) := by
        have hji := (mem_erase.mp hj).1
        exact ha j (hsub hj) i hi ((hmax j (hsub hj)).lt_of_ne fun h => hji (hf (hsub hj) hi h))
      obtain ⟨j,hj',heq⟩ := hD.last
      have hap : D.Apart (E i) := by
        intro X hx Y hy
        rcases hD.vertices X hx with hd | ⟨a,ha,hm⟩
        · have hh := hfar j hj' _ (hp _ (hsub hj')).span.right Y hy
          exact hh.extend_left (hp _ (hsub hj')).finish hd (heq ▸ (hD.pos.span.span X hx).2)
        · exact hfar a ha X hm Y hy
      have hpos := hp i hi
      obtain ⟨V,hV⟩ := Blank.make hk hD.pos.finish hpos.start
        (hap _ hD.pos.span.right _ hpos.span.left).1
      obtain ⟨hpos',hb'⟩ := connect_gap hD.pos hpos hD.build (hb i hi) hap hV
      have hc : I.card = J.card + 1 := hcard.symm
      refine ⟨D.connect (E i) V,hpos',hb'.mono ?_,?_,⟨i,hi,rfl⟩,?_,?_,?_,?_,?_⟩
      · rw [hc, Nat.add_sub_cancel, add_mul, one_mul]
        have hj₁ := card_pos.mpr hj
        have he : J.card * chords k = (J.card-1)*chords k + chords k := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj₁]
        rw [he]
        omega
      · obtain ⟨a,ha,he⟩ := hD.first
        exact ⟨a,hsub ha,he⟩
      · intro P hP
        rcases mem_union.mp hP with hP | hP
        · rcases mem_union.mp hP with hP | hP
          · rcases hD.vertices P hP with hh | ⟨a,ha,hm⟩
            · exact .inl hh
            · exact .inr ⟨a,hsub ha,hm⟩
          · exact .inl (hV.onH _ hP)
        · exact .inr ⟨i,hi,hP⟩
      · intro w hw
        rw [connect_F] at hw
        rcases mem_union.mp hw with hw | hw
        · obtain ⟨a,ha,hm⟩ := hD.wires w hw
          exact ⟨a,hsub ha,hm⟩
        · exact ⟨i,hi,hw⟩
      · rw [connect_F,hc,add_mul,one_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add hD.fixed (ht i hi))
      · rw [connect_src,card_union_of_disjoint (hap.disjoint hD.pos hpos),hD.sources,
          hs _ hi,hc,add_mul,one_mul]
      · intro P hP
        rw [connect_src] at hP
        exact (mem_union.mp hP).elim (hD.off P) (ho i hi P)
    · have hJ := not_nonempty_iff_eq_empty.mp hj
      have hcard' : I.card = 1 := by rw [← hcard, show I.erase i = ∅ from hJ, card_empty]
      refine ⟨E i,hp i hi,?_,⟨i,hi,rfl⟩,⟨i,hi,rfl⟩,fun _ hm => .inr ⟨i,hi,hm⟩,
        fun _ hm => ⟨i,hi,hm⟩,?_,?_,ho i hi⟩
      · simpa [hcard'] using hb i hi
      · simpa [hcard'] using ht i hi
      · simpa [hcard'] using hs i hi
omit [DecidableEq ι] in
theorem Collected.near (h : Collected E I D k c α L)
    (hp : ∀ i ∈ I, (E i).Position α L)
    (hn : ∀ i ∈ I, ∀ P ∈ (E i).V, |P.x| < τ ∧ |P.z| < τ) :
    ∀ P ∈ D.V, |P.x| < τ ∧ |P.z| < τ := by
  intro P hm
  rcases h.vertices P hm with hh | ⟨i,hi,hP⟩
  · obtain ⟨i,hi,he⟩ := h.first
    obtain ⟨j,hj,he'⟩ := h.last
    have ha := abs_lt.mp (hn i hi _ (hp i hi).span.left).1
    have hb := abs_lt.mp (hn j hj _ (hp j hj).span.right).1
    have hu := h.pos.span.span _ hm
    rw [he,he'] at hu
    have ht : |P.x| < τ := abs_lt.mpr ⟨ha.1.trans_le hu.1,hu.2.trans_lt hb.2⟩
    exact ⟨ht,by rwa [show P.z = P.x from hh]⟩
  · exact hn i hi P hP
end Unbalanced.Picture

-- Unbalanced.Drawing.ArrayStep
namespace Unbalanced
open Finset Filter

def Constructible (k : ℕ) (c : Counts) : Prop :=
  ∀ α L : ℚ, Range α L → ∃ D : Picture, D.Ready k c α L
namespace Step

structure Parameters (ω L t : ℚ) : Prop where
  pos : 0 < ω
  small : ω ≤ 1
  steep : 2 < L
  tolerance : 0 < t
  narrow : t ≤ ω / 100000
  margin : 100*t ≤ 3 - L
variable {ω L t : ℚ} {q k : ℕ} {c : Counts}

theorem Parameters.range (h : Parameters ω L t) : Range (ω/100) L :=
  ⟨by linarith [h.pos], by linarith [h.small], h.steep, by linarith [h.margin,h.tolerance]⟩

theorem parameters (hω : 0 < ω) (h₁ : ω ≤ 1) (hl : 2 < L) (hu : L < 3) :
    ∃ t, Parameters ω L t := by
  refine ⟨min (ω/100000) ((3-L)/100),hω,h₁,hl,lt_min (by linarith) (by linarith),
    min_le_left _ _, ?_⟩
  linarith [min_le_right (ω/100000) ((3-L)/100)]

structure Sites (x m t : ℚ) (V : Finset Point) : Prop where
  near : ∀ P ∈ V, |P.x - x| < t/100 ∧ |P.z| < t/100
  shape : ConcaveSites (m-t) (m+t) V

structure Input (ω L t : ℚ) (D : Picture) (W E : Finset Point) : Prop where
  pos : D.Position (ω/100) L
  near : ∀ P ∈ D.V, Tiny ω P
  west : Sites 1 (-ω) t W
  east : Sites 2 3 t E
  crosses : ∀ w ∈ D.F, Desc w →
    (∃ P ∈ W, height P.x w = P.z) ∧ (∃ Q ∈ E, height Q.x w = Q.z)

structure Copies (k q : ℕ) (c : Counts) (ω L t : ℚ) (D : Picture) (W E : Finset Point)
    : Prop extends Input ω L t D W E where
  build : D.Flexible k (q^2 * c.B + (q^2 - 1) * chords k)
  fixed : D.F.card ≤ q^2 * c.T
  sources : D.src.card = q^2 * c.m
  off : ∀ P ∈ D.src, ¬OnH P
  first : W.card ≤ q * c.T
  second : E.card ≤ q * c.T
open Grid

theorem copies (hk : 0 < k) (hq : 0 < q) (h : Parameters ω L t)
    (hc : Constructible k c) :
    ∃ D W E, Copies k q c ω L t D W E := by
  let L' := (3+L)/2
  have hl : L < L' := by dsimp [L']; linarith [h.range.room]
  obtain ⟨η,A,B,hp⟩ := pack q h.pos (by linarith [h.tolerance] : 0 < t/100) h.range.pos hl
  have hr : Range η L' :=
    ⟨hp.pos,hp.small,h.steep.trans hl,by dsimp [L']; linarith [h.range.room]⟩
  obtain ⟨D,hD⟩ := hc _ _ hr
  let I := A ×ˢ B
  have hcard : I.card = q^2 := by unfold I; rw [card_product,hp.rows,hp.cols,sq]
  have hne : I.Nonempty := card_pos.mp (hcard ▸ pow_pos hq 2)
  have hm (w) (hw : w ∈ D.descending) : |w.slope| ≤ η := by
    obtain ⟨hw,hd⟩ := mem_filter.mp hw
    exact ((hD.pos.flight _ hw).low hr.steep hd).le
  have hw : -ω - t < -ω ∧ -ω < -ω + t := by constructor <;> linarith [h.tolerance]
  have he : 3 - t < 3 ∧ 3 < 3 + t := by constructor <;> linarith [h.tolerance]
  obtain ⟨r,hr',ha,hn⟩ := (eventually_pos.and
    ((hp.array (by linarith [hr.steep]) hw he hm hD.distinct).and
      (hp.room hD.pos h.range))).exists
  have hpos := (eventually_all_finset I).mpr (fun i hi => hp.position hD.pos h.range hi hr')
  obtain ⟨ε,harr,hroom,hc'⟩ := (ha.and (hn.and hpos)).exists
  let f := Packed.resetCopy D ω r ε
  let S := fun i => D.map (f i)
  have hap (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hij : Grid.centre ω i < Grid.centre ω j) :
      (S i).Apart (S j) := by
    intro P hP Q hQ
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hP
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hQ
    exact hroom.apart i hi j hj hij X hx Y hy
  have hpositions (i) (hi : i ∈ I) : (S i).Position (ω/100) L := (hc' i hi).2
  have hoff (i) (hi : i ∈ I) (P) (hP : P ∈ (S i).src) : ¬OnH P := by
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hP
    exact ((hc' i hi).1.onH X (hD.pos.sources hx)).not.mpr (hD.off X hx)
  obtain ⟨U,hu⟩ := Picture.collect (c := c) hk hne hp.sep.distinct hap hpositions
    (fun i hi => hD.build.change (hc' i hi).1) (fun _ _ => card_image_le.trans hD.fixed)
    (fun i hi => (hD.pos.card_src (hc' i hi).1.keeps).trans hD.sources) hoff
  let W := (west h.pos).sites B D.descending r ε
  let E := (east ω).sites A D.descending r ε
  have hsize : D.descending.card ≤ c.T := (card_filter_le _ _).trans hD.fixed
  refine ⟨U,W,E,⟨hu.pos,?_,⟨harr.left.near,harr.left.concave⟩,
    ⟨harr.right.near,harr.right.concave⟩,?_⟩,?_,?_,?_,hu.off,?_,?_⟩
  · have hs (i) (hi : i ∈ I) (P) (hp : P ∈ (S i).V) : |P.x| < t/100 ∧ |P.z| < t/100 := by
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hp
      exact hroom.near i hi X hx
    intro P hP
    obtain ⟨hx,hz⟩ := hu.near hpositions hs P hP
    constructor <;> linarith [h.narrow,h.pos]
  · intro w hw hd
    obtain ⟨i,hi,hm⟩ := hu.wires w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    have hh : v ∈ D.descending := mem_filter.mpr ⟨hv,((hc' i hi).1.type _ hv).mp hd⟩
    obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
    exact ⟨⟨_,mem_image_of_mem _ (mem_product.mpr ⟨hi₂,hh⟩),harr.first _ hi v hh⟩,
      ⟨_,mem_image_of_mem _ (mem_product.mpr ⟨hi₁,hh⟩),harr.second _ hi v hh⟩⟩
  · rw [← hcard]; exact hu.build
  · rw [← hcard]; exact hu.fixed
  · rw [← hcard]; exact hu.sources
  · unfold W
    rw [harr.card_west, hp.cols]
    exact Nat.mul_le_mul_left q hsize
  · unfold E
    rw [harr.card_east, hp.rows]
    exact Nat.mul_le_mul_left q hsize
end Step
end Unbalanced

-- Unbalanced.Drawing.Seed
namespace Unbalanced
open Finset
namespace Picture
variable {α L : ℚ} {D E : Picture} {P Q : Point} {k b n : ℕ}

def mark (D : Picture) (P : Point) := { D with src := insert P D.src }

theorem Position.mark (h : D.Position α L) (hp : P ∈ D.V) : (D.mark P).Position α L :=
  { h with sources := insert_subset hp h.sources }

theorem Flexible.mark_seam {c : ℕ} (ht : D.Flexible k b) (hu : E.Flexible k c)
    (hd : D.Position α L) (he : E.Position α L) (hl : D.Link E) :
    ((D.append E).mark D.B).Flexible k (b+c) := by
  intro e hv
  obtain ⟨T,H,hT⟩ := ht e (hv.mono subset_union_left subset_union_left)
  obtain ⟨U,G,hU⟩ := hu e (hv.mono subset_union_right subset_union_right)
  have h := hT.append hU hd he hl hv
  refine ⟨_,_,{ h with joints := ?_ }⟩
  rw [mark, image_insert]
  exact insert_subset (mem_insert_self _ _) h.joints

theorem seed (hr : Range α L) (hk : 0 < k) (n : ℕ) (hp : OnH P) (hq : OnH Q)
    (ht : P.x < Q.x) :
    ∃ D : Picture, D.Position α L ∧ D.Flexible k ((n+1) * chords k) ∧ D.F = ∅ ∧
      D.src.card = n ∧ D.A = P ∧ D.B = Q ∧ (∀ X ∈ D.V, OnH X) ∧ ∀ X ∈ D.src, X.x < D.B.x := by
  induction n generalizing Q with
  | zero =>
    obtain ⟨V,hV⟩ := Blank.make hk hp hq ht
    exact ⟨Blank.gap P Q V, hV.position hr,by simpa using hV.flexible,
      rfl,rfl,rfl,rfl,hV.onH,by simp [Blank.gap]⟩
  | succ n ih =>
    obtain ⟨x,hl,hh⟩ := exists_between ht
    obtain ⟨D,hD,hf,hem,hc,ha,hb,hv,hs⟩ := ih (on_diag x) hl
    have ht' : D.B.x < Q.x := by rw [hb]; exact hh
    obtain ⟨V,hV⟩ := Blank.make hk hD.finish hq ht'
    let E := Blank.gap D.B Q V
    have he := hV.position hr
    have hlink := link_gap hD hV
    have hnew := (hD.append he hlink).mark (mem_union_left _ hD.span.right)
    have hbuild := hf.mark_seam hV.flexible hD he hlink
    have hn : D.B ∉ D.src := fun hm => (hs _ hm).false
    refine ⟨(D.append E).mark D.B,hnew,by rw [Nat.succ_mul]; exact hbuild,?_,?_,ha,rfl,?_,?_⟩
    · simp [mark, append, E, Blank.gap, hem]
    · simp [mark, append, E, Blank.gap, card_insert_of_notMem hn, hc]
    · intro X hX
      exact (mem_union.mp hX).elim (hv X) (hV.onH X)
    · intro X hX
      simp only [mark, append, E, Blank.gap,union_empty,mem_insert] at hX
      rcases hX with rfl | hm
      · exact ht'
      · exact (hs _ hm).trans ht'
end Picture
namespace Step
variable {ω L t : ℚ} {k : ℕ}

theorem seed (h : Parameters ω L t) (hk : 0 < k) (n : ℕ) :
    ∃ D, Input ω L t D ∅ ∅ ∧ D.Flexible k ((n+1) * chords k) ∧ D.F = ∅ ∧
      D.src.card = n ∧ ∀ X ∈ D.V, OnH X := by
  let a := ω/20000
  obtain ⟨D,hD,hf,hem,hc,ha,hb,hv,_⟩ := Picture.seed h.range hk n (on_diag (-a)) (on_diag a)
    (show -a < a by dsimp [a]; linarith [h.pos])
  have hs (x m : ℚ) : Sites x m t ∅ :=
    ⟨by simp,by constructor <;> simp [Set.InjOn]⟩
  refine ⟨D,⟨hD,?_,hs _ _,hs _ _,by simp [hem]⟩,hf,hem,hc,hv⟩
  intro P hp
  have hh := hD.span.span _ hp
  rw [ha,hb] at hh
  have hpz : P.z = P.x := hv _ hp
  dsimp only [diag,a] at hh
  rw [Tiny,hpz,abs_lt]
  constructor <;> constructor <;> linarith [h.pos]
end Step
end Unbalanced

-- Unbalanced.Drawing.Descent
namespace Unbalanced.Step
open Finset

theorem select (V : Finset Point) (hi : Set.InjOn Point.x ↑V) (n : ℕ) (hn : n ≤ V.card) :
    ∃ u : ℕ → Point, (∀ i < n, u i ∈ V) ∧ ∀ i j, i < j → j < n → (u j).x < (u i).x := by
  induction n generalizing V with
  | zero => exact ⟨fun _ => diag 0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨P,hp,hm⟩ := V.exists_max_image Point.x (card_pos.mp (by omega))
    have hsub : V.erase P ⊆ V := erase_subset _ _
    obtain ⟨u,hu,ho⟩ := ih (V.erase P) (hi.mono (coe_subset.mpr hsub))
      (by have := card_erase_add_one hp; omega)
    refine ⟨(fun i => Nat.casesOn (motive := fun _ => Point) i P u),?_,?_⟩
    · rintro (_|i) h
      · exact hp
      · exact hsub (hu i (by omega))
    · rintro (_|i) (_|j) hij hj
      · omega
      · have h := mem_erase.mp (hu j (by omega))
        exact (hm _ h.2).lt_of_ne fun e => h.1 (hi h.2 hp e)
      · omega
      · exact ho i j (by omega) (by omega)

structure Descent (ω : ℚ) (k M : ℕ) (D : Picture) (P : Point)
    (F : Finset Wire) (T : Chain) (S : Finset Point) : Prop where
  start : T.start = .pt P
  finish : T.finish = .pt (K ω)
  curved : T.Curved .lower
  widths : T.Widths k
  first : T.first.n = k
  inside : ∀ X ∈ T.inner, (strip ω).Region X
  entries : ∀ w ∈ T.lines, height P.x w = P.z → -2*ω < w.slope ∧ w.slope < -19*ω/10
  other : ∀ w ∈ T.lines, height P.x w ≠ P.z →
    -ω/2 < w.slope ∧ w.slope < -ω/3 ∧ ∃ X ∈ D.src, height X.x w = X.z
  unique : ∀ X ∈ D.V, ∀ u ∈ nonentries P T.lines, height X.x u = X.z →
    ∀ w ∈ nonentries P T.lines, height X.x w = X.z → u = w
  card : T.lines.card = J k + M * g k
  count : S.card = M
  sites : S ⊆ T.joints
  admits : ∀ w ∈ F, T.Admits w
variable {ω L t : ℚ} {D : Picture} {P Q X Y : Point} {W E S : Finset Point}
  {F : Finset Wire} {k M : ℕ} {u w : Wire} {T : Chain}

theorem unique_hit (h : D.Position (ω/100) L) (hx : X ∈ D.V) (hy : Y ∈ D.V)
    (hs : w.slope ≤ -ω/100) (h₁ : height X.x w = X.z) (h₂ : height Y.x w = Y.z) :
    X = Y := by
  rcases lt_trichotomy X.x Y.x with ht | ht | ht
  · have hh := h.span.rise _ hx _ hy ht
    rw [secant_eq ht.ne h₁ h₂] at hh
    linarith
  · exact h.span.inj hx hy ht
  · have hh := h.span.rise _ hy _ hx ht
    rw [secant_eq ht.ne h₂ h₁] at hh
    linarith

theorem lower_of_sources (h : D.Position (ω/100) L) (near : ∀ X ∈ D.src, Tiny ω X)
    (p : Parameters ω L t) (hk : 3 ≤ k)
    (hM : 0 < M) (hF : F.card ≤ M) (hs : J k - k + M*g k ≤ D.src.card)
    (hp : NearW ω P) (hw : ∀ w ∈ F, (West ω w ∧ P.z ≤ height P.x w) ∨ East ω w) :
    ∃ T S, Descent ω k M D P F T S := by
  let N := J k - k + M*g k
  obtain ⟨a,ha,ho⟩ := select D.src (h.span.inj.mono (coe_subset.mpr h.sources)) N hs
  have hva (i) (hi : i < N) := h.sources (ha i hi)
  have hn (i) (hi : i < N) := near _ (ha i hi)
  have horder (i j) (hij : i < j) (hj : j < N) :
      (a j).x < (a i).x ∧ -ω/100 < secant (a j) (a i) := by
    have hl := ho i j hij hj
    exact ⟨hl,by rw [neg_div]; exact h.span.rise _ (hva _ hj) _ (hva _ (hij.trans hj)) hl⟩
  obtain ⟨T,ht⟩ := Step.lower p.pos p.small hk hM hF hn horder hp hw
  obtain ⟨idx,hinj,htag⟩ := ht.tags
  have bound (v) (hv : v ∈ nonentries P T.lines) :
      -ω/2 < v.slope ∧ v.slope < -ω/3 ∧ height (a (idx v)).x v = (a (idx v)).z := by
    obtain ⟨_,hi,Q,hq,he⟩ := htag v hv
    have hu := (hn _ hi).source p.pos p.small
    have hb := abs_le.mp (Strip.slope_bound hu hq)
    dsimp only [strip] at hb
    generalize idx v = i at *
    rw [he, slope_through, Strip.aim, secant_comm (a _) Q]
    refine ⟨?_,?_,chord_right (hu.left hq).ne'⟩ <;> rw [secant_comm] <;> linarith [p.pos]
  obtain ⟨S,hc,hsub,_⟩ := ht.sites
  refine ⟨T,S,ht.start,ht.finish,ht.curved,ht.widths,ht.first,ht.inside,?_,?_,?_,
    ht.card,hc,hsub,ht.admits⟩
  · intro w hw hh
    obtain ⟨i,hi,he⟩ := ht.entries _ hw hh
    rw [he]
    exact entries_mem p.pos hi
  · intro w hw hh
    have hm : w ∈ nonentries P T.lines := mem_filter.mpr ⟨hw,hh⟩
    obtain ⟨hl,hr,he⟩ := bound _ hm
    exact ⟨hl,hr,_,ha _ (htag _ hm).2.1,he⟩
  · intro X hx u hu h₁ w hw h₂
    have eq (v) (hv : v ∈ nonentries P T.lines) (he : height X.x v = X.z) : a (idx v) = X := by
      obtain ⟨_,hr,hh⟩ := bound _ hv
      exact unique_hit h (hva _ (htag _ hv).2.1) hx (by linarith [p.pos]) hh he
    have he := (eq _ hu h₁).trans (eq _ hw h₂).symm
    apply hinj hu hw
    rcases lt_trichotomy (idx u) (idx w) with hl | hl | hl
    · exact ((ho _ _ hl (htag _ hw).2.1).ne (congrArg Point.x he.symm)).elim
    · exact hl
    · exact ((ho _ _ hl (htag _ hu).2.1).ne (congrArg Point.x he)).elim

theorem Descent.fits (h : Descent ω k M D P F T S) : T.Fits k := h.curved.fits h.widths

theorem Descent.slopes (h : Descent ω k M D P F T S) (hw : w ∈ T.lines) :
    -2*ω < w.slope ∧ w.slope < -ω/3 := by
  by_cases hh : height P.x w = P.z
  · obtain ⟨hl,hr⟩ := h.entries _ hw hh
    exact ⟨hl,by linarith⟩
  · obtain ⟨hl,hr,_⟩ := h.other _ hw hh
    exact ⟨by linarith,hr⟩
end Unbalanced.Step

-- Unbalanced.Step.Endpoints
namespace Unbalanced
open Finset
namespace Supported
variable {l h m n : ℚ} {P Q : Point} {V : Finset Point}

theorem left (hv : Supported l h V) (hp : P ∈ V) (hmin : ∀ X ∈ V, P.x ≤ X.x)
    (ht : Q.x < P.x) (hh : h < m) (hm : m < n) (he : height Q.x (through P m) = Q.z) :
    Supported l n (insert Q V) := by
  intro X hx
  rcases mem_insert.mp hx with rfl | hx
  · obtain ⟨s,hs,hn⟩ := exists_between hm
    obtain ⟨v,hv',hv'',hP⟩ := hv _ hp
    refine ⟨s,hv'.trans (hv''.trans (hh.trans hs)),hn,?_⟩
    intro Y hy hne
    have hy' := (mem_insert.mp hy).resolve_left hne
    have h₁ : Y.z ≤ height Y.x (through P v) := by
      by_cases hh : Y = P
      · simp [hh]
      exact (hP Y hy' hh).le
    have h₂ : height P.x (through P v) < height P.x (through X s) := by
      rw [height_through_self, ← height_through_self P m]
      exact signed_later (d := .upper) ht hs (by rw [he,height_through_self])
    apply h₁.trans_lt
    rw [height_through,height_through] at h₂ ⊢
    linarith [mul_nonneg (sub_nonneg.mpr (hv''.trans (hh.trans hs)).le)
      (sub_nonneg.mpr (hmin Y hy'))]
  · obtain ⟨s,hl,hs,hX⟩ := hv _ hx
    refine ⟨s,hl,hs.trans (hh.trans hm),?_⟩
    intro Y hy hn
    rcases mem_insert.mp hy with rfl | hy
    · have h₀ : P.z ≤ height P.x (through X s) := by
        by_cases hp' : P = X
        · simp [hp']
        exact (hX _ hp hp').le
      rw [← he]
      exact signed_earlier (d := .upper) ht (hs.trans hh) (by rw [height_through_self]; exact h₀)
    · exact hX Y hy hn

theorem right (hv : Supported l h V) (hp : P ∈ V) (hmax : ∀ X ∈ V, X.x ≤ P.x)
    (ht : P.x < Q.x) (hl : m < l) (hm : n < m) (he : height Q.x (through P m) = Q.z) :
    Supported n h (insert Q V) := by
  intro X hx
  rcases mem_insert.mp hx with rfl | hx
  · obtain ⟨s,hn,hs⟩ := exists_between hm
    obtain ⟨v,hv',hv'',hP⟩ := hv _ hp
    refine ⟨s,hn,hs.trans (hl.trans (hv'.trans hv'')),?_⟩
    intro Y hy hne
    have hy' := (mem_insert.mp hy).resolve_left hne
    have h₁ : Y.z ≤ height Y.x (through P v) := by
      by_cases hh : Y = P
      · simp [hh]
      exact (hP Y hy' hh).le
    have h₂ : height P.x (through P v) < height P.x (through X s) := by
      rw [height_through_self, ← height_through_self P m]
      exact signed_earlier (d := .upper) ht hs (by rw [he,height_through_self])
    apply h₁.trans_lt
    rw [height_through,height_through] at h₂ ⊢
    linarith [mul_nonneg (sub_nonneg.mpr (hs.trans (hl.trans hv')).le)
      (sub_nonneg.mpr (hmax Y hy'))]
  · obtain ⟨s,hs,hh,hX⟩ := hv _ hx
    refine ⟨s,hm.trans (hl.trans hs),hh,?_⟩
    intro Y hy hn
    rcases mem_insert.mp hy with rfl | hy
    · have h₀ : P.z ≤ height P.x (through X s) := by
        by_cases hp' : P = X
        · simp [hp']
        exact (hX _ hp hp').le
      rw [← he]
      exact signed_later (d := .upper) ht (hl.trans hs) (by rw [height_through_self]; exact h₀)
    · exact hX Y hy hn
end Supported
namespace Step
variable {x m t y : ℚ} {V : Finset Point}

structure EndsAt (x m t y : ℚ) (V : Finset Point) (A B : Point) : Prop where
  start : A.x = x - t/50
  close : |A.z| < t
  finish : B.x = y
  time : A.x < B.x
  shape : ConcaveSites (m-2*t) (m+2*t) (insert A (insert B V))
  inside : ∀ X ∈ V, A.x < X.x ∧ X.x < B.x

theorem Sites.endpoints (h : Sites x m t V) (ht : 0 < t) (ht' : t ≤ 1) (hm : |m| ≤ 3)
    (hy : x + t/50 ≤ y) : ∃ A B, EndsAt x m t y V A B := by
  have left (P) (hp : P ∈ V) : x - t/50 < P.x := by linarith [abs_lt.mp (h.near _ hp).1]
  have right (P) (hp : P ∈ V) : P.x < y := by linarith [abs_lt.mp (h.near _ hp).1]
  rcases V.eq_empty_or_nonempty with hv | hv
  · subst V
    let A : Point := ⟨x - t/50,0⟩
    let B : Point := ⟨y,height y (through A m)⟩
    have hab : A.x < B.x := by change x - t/50 < y; linarith
    refine ⟨A,B,rfl,by simpa [A] using ht,rfl,hab,Supported.concave ?_,by simp⟩
    intro X hx
    simp only [mem_insert, notMem_empty, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨m+t,by linarith,by linarith,?_⟩
      intro Y hy hn
      simp only [mem_insert, notMem_empty, or_false] at hy
      obtain rfl := hy.resolve_left hn
      exact signed_later (d := .upper) (u := through A m) (v := through A (m+t)) hab
        (by simp; linarith) (by simp)
    · refine ⟨m-t,by linarith,by linarith,?_⟩
      intro Y hy hn
      simp only [mem_insert, notMem_empty, or_false] at hy
      obtain rfl := hy.resolve_right hn
      have he : height B.x (through A m) = B.z := rfl
      rw [← height_through_self A m]
      exact signed_earlier (d := .upper) (u := through B (m-t)) (v := through A m) hab (by simp; linarith)
        (by rw [height_through_self, he])
  obtain ⟨P,hp,hmin⟩ := V.exists_min_image Point.x hv
  obtain ⟨Q,hq,hmax⟩ := V.exists_max_image Point.x hv
  let A : Point := ⟨x - t/50,height (x - t/50) (through P (m+3*t/2))⟩
  let B : Point := ⟨y,height y (through Q (m-3*t/2))⟩
  have hs : Supported (m-2*t) (m+t) (insert B V) :=
    (h.shape.supported (by linarith)).right hq hmax (right Q hq) (m := m-3*t/2)
      (by linarith) (by linarith) rfl
  have hs' : Supported (m-2*t) (m+2*t) (insert A (insert B V)) := by
    refine hs.left (P := P) (mem_insert_of_mem hp) ?_ (left P hp) (m := m+3*t/2)
      (by linarith) (by linarith) rfl
    intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (right P hp).le
    · exact hmin X hx
  refine ⟨A,B,rfl,?_,rfl,(left P hp).trans (right P hp),hs'.concave,
    fun X hx => ⟨left X hx,right X hx⟩⟩
  have hd : |x - t/50 - P.x| < t/20 := by
    rw [abs_lt]
    constructor <;> linarith [abs_lt.mp (h.near _ hp).1]
  have hb : |m+3*t/2| ≤ 5 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hm]
  dsimp only [A]
  rw [height_through]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (x - t/50 - P.x)),(h.near _ hp).2]
end Step
end Unbalanced

-- Unbalanced.Step.Arcs
namespace Unbalanced
open Finset
variable {l h : ℚ} {P Q X : Point} {T : Chain} {k : ℕ} {w : Wire}

theorem Arc.span (a : Arc k l h P Q T) : Stretch l P Q (closedVerts P Q T.inner) :=
  a.fits.stretch a.start a.finish (fun _ hw => (a.slopes _ hw).1)

theorem Arc.band (a : Arc k l h P Q T) (hx : X ∈ closedVerts P Q T.inner) :
    P.z + l * (X.x-P.x) ≤ X.z ∧ X.z ≤ P.z + h * (X.x-P.x) := by
  have hh := a.fits.clear_from_left (d := .upper) (w := through P h)
    (by simp [a.start]) (fun _ hw => (a.slopes _ hw).2)
  have hl := a.fits.clear_from_left (d := .lower) (w := through P l)
    (by simp [a.start]) (fun _ hw => neg_lt_neg (a.slopes _ hw).1)
  rcases mem_closedVerts.mp hx with rfl | rfl | hx
  · simp
  · simpa only [a.finish,Tip.level_pt,Tip.eval_pt,Bend.sign_upper,Bend.sign_lower,
      height_through,neg_lt_neg_iff] using And.intro (neg_lt_neg_iff.mp hl.2).le hh.2.le
  · rw [← height_through, ← height_through]
    exact ⟨(neg_lt_neg_iff.mp (hl.1.2.2 X hx)).le, (hh.1.2.2 X hx).le⟩
namespace Step
variable {ω L t x m y : ℚ} {V : Finset Point}

theorem Parameters.tiny (h : Parameters ω L t) : t ≤ 1/100000 := by linarith [h.narrow,h.small]

structure Segment (k : ℕ) (x m t y : ℚ) (V : Finset Point) (P Q : Point) (T : Chain)
    : Prop extends EndsAt x m t y V P Q where
  arc : Arc k (m-2*t) (m+2*t) P Q T
  joints : V ⊆ T.joints

theorem Sites.short (h : Sites x m t V) (hk : 0 < k) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : |m| ≤ 3) : ∃ P Q T, Segment k x m t (x+t/50) V P Q T ∧
      T.lines.card = (V.card + 1) * J k := by
  obtain ⟨P,Q,hh⟩ := h.endpoints ht ht' hm (le_refl _)
  obtain ⟨T,ha,hj,hc⟩ := hh.shape.fill hk hh.time hh.inside
  exact ⟨P,Q,T,⟨hh,ha,hj⟩,hc⟩
namespace Segment

theorem estimate (s : Segment k x m t y V P Q T) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : |m| ≤ 3) (hy : y ≤ x+4) (hw : w ∈ T.lines) : |height x w| < 30*t := by
  obtain ⟨Z,hz,he⟩ := s.arc.fits.contact s.arc.start s.arc.finish hw
  obtain ⟨hl,hu⟩ := s.arc.band hz
  obtain ⟨h₁,h₂⟩ := s.arc.span.span Z hz
  obtain ⟨ha,hb⟩ := s.arc.slopes w hw
  have len : Z.x-P.x ≤ 5 := by linarith [s.start,s.finish]
  have h₃ := mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr h₁)
  have h₄ := mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr h₁)
  have h₅ := mul_le_mul_of_nonneg_left len ht.le
  have h₆ := mul_le_mul_of_nonneg_left (show -5 ≤ w.slope by linarith [abs_le.mp hm]) ht.le
  have h₇ := mul_le_mul_of_nonneg_left (show w.slope ≤ 5 by linarith [abs_le.mp hm]) ht.le
  have he' : w.slope * x = w.slope * P.x + t*w.slope/50 := by rw [s.start]; ring
  unfold height at he ⊢
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp s.close]

theorem short_end (s : Segment k x m t (x+t/50) V P Q T) (ht : 0 < t)
    (ht' : t ≤ 1) (hm : |m| ≤ 3) : |Q.z| < 2*t := by
  have h := s.arc.band s.arc.span.right
  rw [s.start,s.finish] at h
  have h₁ := mul_le_mul_of_nonneg_right (show -5 ≤ m-2*t by linarith [abs_le.mp hm]) ht.le
  have h₂ := mul_le_mul_of_nonneg_right (show m+2*t ≤ 5 by linarith [abs_le.mp hm]) ht.le
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp s.close]

theorem west (s : Segment k 1 (-ω) t (1+t/50) V P Q T) (h : Parameters ω L t)
    (hw : w ∈ T.lines) : West ω w := by
  have hm : |-ω| ≤ 3 := by rw [abs_neg,abs_of_pos h.pos]; linarith [h.small]
  obtain ⟨ha,hb⟩ := s.arc.slopes w hw
  have hh := s.estimate h.tolerance (by linarith [h.tiny]) hm (by linarith [h.tiny]) hw
  rw [West, abs_lt]
  exact ⟨⟨by linarith [h.narrow,h.pos],by linarith [h.narrow,h.pos]⟩,by linarith [h.narrow,h.pos]⟩

theorem east (s : Segment k 2 3 t y V P Q T) (h : Parameters ω L t)
    (hy : y ≤ 5) (hw : w ∈ T.lines) :
    East ω w ∧ |w.slope - 3| < 2*t ∧ |height 2 w| < 30*t := by
  obtain ⟨ha,hb⟩ := s.arc.slopes w hw
  have hh := s.estimate h.tolerance (by linarith [h.tiny]) (by norm_num) (by linarith) hw
  have hm : |w.slope - 3| < 2*t := by rw [abs_lt]; constructor <;> linarith
  exact ⟨⟨by linarith [h.tiny],by linarith [h.narrow,h.pos]⟩,hm,hh⟩

theorem nearW (s : Segment k 1 (-ω) t (1+t/50) V P Q T) (h : Parameters ω L t) :
    NearW ω Q := by
  have hm : |-ω| ≤ 3 := by rw [abs_neg,abs_of_pos h.pos]; linarith [h.small]
  have he := s.short_end h.tolerance (by linarith [h.tiny]) hm
  rw [NearW,abs_lt]
  exact ⟨⟨by linarith [s.finish,h.tiny,h.tolerance],by linarith [s.finish,h.tiny]⟩,
    by linarith [h.narrow,h.pos]⟩
end Segment
end Step
end Unbalanced

-- Unbalanced.Step.Guide
namespace Unbalanced.Step
open Finset

def cone (t : ℚ) (P X : Point) :=
  1 ≤ X.x ∧ X.x ≤ P.x ∧
  height X.x (through P (3+4*t)) ≤ X.z ∧ X.z ≤ height X.x (through P (3+3*t))

def guideSlope (t : ℚ) (n i : ℕ) := -slot (-(3+4*t)) (-(3+3*t)) n i

def steepSlope (k i : ℕ) := -slot (-11) (-10) k i
variable {ω L t : ℚ} {P Q X : Point} {k n i : ℕ} {u w : Wire} {T : Chain}

theorem steep_mem (hi : i < k) : 10 < steepSlope k i ∧ steepSlope k i < 11 := by
  have hh := slot_mem (by norm_num : (-11:ℚ) < -10) hi
  unfold steepSlope
  constructor <;> linarith

theorem guide_mem (ht : 0 < t) (hi : i < n) :
    3+3*t < guideSlope t n i ∧ guideSlope t n i < 3+4*t := by
  have hh := slot_mem (by linarith : -(3+4*t) < -(3+3*t)) hi
  unfold guideSlope
  constructor <;> linarith

theorem cone_step (ht : 0 < t) (hq : cone t P Q) (hx : 1 ≤ X.x)
    (hx' : X.x < Q.x) (hi : i < n) (he : height X.x (through Q (guideSlope t n i)) = X.z) :
    cone t P X := by
  obtain ⟨hl,hr⟩ := guide_mem ht hi
  refine ⟨hx,hx'.le.trans hq.2.1,?_,?_⟩
  · rw [← he]
    exact (signed_earlier (d := .upper) (u := through Q (guideSlope t n i))
      (v := through P (3+4*t)) hx' hr
      (by rw [height_through_self]; exact hq.2.2.1)).le
  · rw [← he]
    exact (signed_earlier (d := .upper) (u := through P (3+3*t))
      (v := through Q (guideSlope t n i)) hx' hl
      (by rw [height_through_self]; exact hq.2.2.2)).le

theorem guide_plan (h : Parameters ω L t) (k n : ℕ) (P : Point) :
    EntryPlan .upper (cone t P) (fun i _ => guideSlope t n i) (steepSlope k) (K ω) k n := by
  have hk := (K_region h.pos h.small).2.1
  refine ⟨⟨?_,fun _ _ _ _ _ _ _ _ => rfl,?_⟩,?_,?_,?_⟩
  · intro _ _ i j _ hij _
    exact neg_lt_neg (slot_strict (by linarith [h.tolerance]) hij)
  · intro i _ hi X Y C hx hy h₁ h₂ he
    exact cone_step h.tolerance hy (hx.1.trans h₁.le) h₂ hi he
  · intro i _
    exact neg_lt_neg (slot_strict (by norm_num) (Nat.lt_succ_self _))
  · intro _ _ i hi j hj
    exact (guide_mem h.tolerance hj).2.trans
      ((by linarith [h.tiny] : 3+4*t < 10).trans (steep_mem hi).1)
  · intro Y X hy h₁ h₂ i hi he
    exact cone_step h.tolerance hy (by linarith) h₂ hi he

theorem guide_height (h : Parameters ω L t) (hp : P.x = 2-t/50) (hz : |P.z| < t)
    (hx : cone t P X) (hi : i < n) : East ω (through X (guideSlope t n i)) := by
  obtain ⟨hl,hr⟩ := guide_mem h.tolerance hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  rw [height_through] at h₃ h₄
  have hb : 0 < 2 - X.x := by linarith [h.tolerance]
  have hc : 0 ≤ P.x - X.x := sub_nonneg.mpr h₂
  have hd : P.x-X.x ≤ 1 := by linarith [h.tolerance]
  have h₅ := mul_le_mul_of_nonneg_left hd h.tolerance.le
  have h₆ := mul_nonneg h.tolerance.le hc
  have h₇ := mul_le_mul_of_nonneg_left (show 2-X.x ≤ 1 by linarith) h.tolerance.le
  have h₈ := mul_le_mul_of_nonneg_right hl.le hb.le
  have h₉ := mul_le_mul_of_nonneg_right hr.le hb.le
  have h₁₀ := mul_nonneg h.tolerance.le hb.le
  rw [East, slope_through, height_through, abs_lt, abs_lt]
  constructor <;> constructor <;>
    linarith [abs_lt.mp hz, h.narrow, h.tolerance, h.pos, h.tiny]

theorem guide_secant (h : Parameters ω L t) (hp : P.x = 2-t/50) (hz : |P.z| < t) :
    (K ω).x < P.x ∧ 5 < secant (K ω) P ∧ secant (K ω) P < 8 := by
  have hk := (K_region h.pos h.small).2
  have hh : (K ω).x = 2 - ω/8 := rfl
  have ht : (K ω).x < P.x := by linarith [h.narrow,h.pos]
  have he : (K ω).z = -2 * ω / 5 * (K ω).x := rfl
  have hl := mul_le_mul_of_nonneg_left hk.1 h.pos.le
  have hu := mul_le_mul_of_nonneg_left hk.2.le h.pos.le
  rw [secant_gt ht, secant_lt ht]
  exact ⟨ht,by linarith [abs_lt.mp hz, h.narrow, h.pos],by linarith [abs_lt.mp hz,h.narrow,h.pos]⟩

structure Guide (ω t : ℚ) (k : ℕ) (P : Point) (T : Chain) : Prop where
  arc : Arc k (3+2*t) 11 (K ω) P T
  entries : ∀ w ∈ T.lines, height (K ω).x w = (K ω).z → 10 < w.slope
  other : ∀ w ∈ nonentries (K ω) T.lines, East ω w
  card : T.lines.card = J k

theorem guide (h : Parameters ω L t) (hk : 0 < k) (hp : P.x = 2-t/50) (hz : |P.z| < t) :
    ∃ T, Guide ω t k P T := by
  let N := J k - k
  have hP : cone t P P := by simp [cone]; linarith [h.tiny]
  obtain ⟨ht,hl,hr⟩ := guide_secant h hp hz
  have hm : mid (freeCount k) k < N := by
    unfold N
    rw [nonentry_count]
    exact (mid_bounds _ hk).2
  obtain ⟨T,ht'⟩ := (guide_plan h k N P).cell hk le_rfl hP ht
    (hr.trans ((by norm_num : (8:ℚ) < 10).trans (steep_mem (by omega : k-1 < k)).1))
    ((guide_mem h.tolerance hm).2.trans ((by linarith [h.tiny] : 3+4*t < 5).trans hl))
  obtain ⟨idx,_,htags⟩ := ht'.tags
  refine ⟨T,⟨ht'.start,ht'.finish,ht'.curved,ht'.widths,?_⟩,?_,?_,ht'.card⟩
  · intro w hw
    by_cases he : height (K ω).x w = (K ω).z
    · obtain ⟨i,hi,hh⟩ := ht'.entries _ hw he
      rw [hh]
      exact ⟨(by linarith [h.tiny] : 3+2*t < 10).trans (steep_mem hi).1,(steep_mem hi).2⟩
    · obtain ⟨_,hi,X,_,hh⟩ := htags _ (mem_filter.mpr ⟨hw,he⟩)
      have hs := guide_mem h.tolerance hi
      have hh' : w.slope = guideSlope t (J k-k) (idx w) := congrArg Wire.slope hh
      rw [hh']
      constructor <;> linarith [h.tolerance,h.tiny]
  · intro w hw hh
    obtain ⟨i,hi,he⟩ := ht'.entries _ hw hh
    exact he.symm ▸ (steep_mem hi).1
  · intro w hw
    obtain ⟨_,hi,X,hx,he⟩ := htags _ hw
    exact he.symm ▸ guide_height h hp hz hx hi
end Unbalanced.Step

-- Unbalanced.Step.Climb
namespace Unbalanced
open Finset
variable {k : ℕ} {l h : ℚ} {P Q : Point} {T : Chain}

theorem Chain.Fits.first_width (hf : T.Fits k) : T.first.Width k := by
  induction T with
  | one => exact hf
  | cat _ _ _ hl _ => exact hl hf.1

theorem Arc.first_width (a : Arc k l h P Q T) : T.first.n = k :=
  a.fits.first_width.resolve_right (fun hs => by simp [a.curved.first_bend] at hs)

theorem Arc.nonentry_card (a : Arc k l h P Q T) :
    (nonentries P T.lines).card + k = T.lines.card := by
  have he : T.lines.filter (fun w => height P.x w = P.z) =
      T.first.T.lines.filter (fun w => height P.x w = P.z) := by
    ext w
    simp only [mem_filter]
    exact ⟨fun h => ⟨(a.curved.extreme a.widths h.1).1 (by rw [a.start]; exact h.2),h.2⟩,
      fun h => ⟨T.first_subset h.1,h.2⟩⟩
  have hi := T.first.shape.at_tips.1.count
  rw [show T.first.A = .pt P from a.start,a.first_width] at hi
  have hc : (T.lines.filter (fun w => height P.x w = P.z)).card = k := by rw [he]; exact hi
  rw [← hc, add_comm,nonentries]
  exact card_filter_add_card_filter_not _
namespace Step
variable {ω L t y : ℚ} {V : Finset Point} {n : ℕ} {W : Finset Wire}

structure Climb (ω t y : ℚ) (k n : ℕ) (Q : Point) (T : Chain) : Prop where
  arc : Arc k (3-2*t) 11 (K ω) Q T
  entries : ∀ w ∈ T.lines, height (K ω).x w = (K ω).z → 10 < w.slope
  other : ∀ w ∈ nonentries (K ω) T.lines, East ω w
  card : T.lines.card ≤ n * J k
  finish : Q.x = y
  height_end : |Q.z - 3*(y-2)| < 40*t

theorem EndsAt.end_height (h : EndsAt 2 3 t y V P Q) (ht : 0 < t) (ht' : t ≤ 1) (hy : y ≤ 5) :
    |Q.z - 3*(y-2)| < 40*t := by
  have h₁ := h.shape.slopes _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_insert_self _ _))
    h.time
  have hl := (secant_gt h.time).mp h₁.1
  have hh := (secant_lt h.time).mp h₁.2
  have hb : Q.x-P.x ≤ 4 := by linarith [h.start,h.finish]
  have hmul := mul_le_mul_of_nonneg_left hb ht.le
  rw [abs_lt]
  constructor <;> linarith [h.start,h.finish,abs_lt.mp h.close]

theorem climb (h : Parameters ω L t) (hk : 0 < k) (hy : y ≤ 5)
    (he : EndsAt 2 3 t y V P Q)
    (hw : ∀ w ∈ W, w.slope < 3-2*t ∧ P.z < height P.x w ∧ height Q.x w < Q.z) :
    ∃ T, Climb ω t y k (V.card+W.card+2) Q T ∧ V ⊆ T.joints ∧
      ∀ w ∈ W, ∃ X ∈ T.joints, height X.x w = X.z := by
  obtain ⟨S,hs,hc,hh,hx,hcross⟩ := he.shape.cross_all he.inside hw
  obtain ⟨R,hr,hj,hcard⟩ := hh.fill hk he.time hx
  obtain ⟨A,ha⟩ := guide h hk he.start he.close
  have ht := ha.arc.cat hr
  have hno (w) (hm : w ∈ R.lines) : height (K ω).x w ≠ (K ω).z := by
    have := ht.curved.right_not_start ht.widths hm
    rw [ha.arc.start] at this
    exact this
  refine ⟨.cat A P R,⟨ht,?_,?_,?_,he.finish,he.end_height h.tolerance
    (by linarith [h.tiny]) hy⟩,fun _ hm => mem_insert_of_mem
      (mem_union_right _ (hj (hs hm))),?_⟩
  · intro w hm he
    exact ha.entries _ ((mem_union.mp hm).resolve_right (fun h => hno _ h he)) he
  · intro w hm
    rw [Chain.lines, nonentries_union (K ω) _ _ hno] at hm
    rcases mem_union.mp hm with hm | hm
    · exact ha.other _ hm
    · have hseg : Segment k 2 3 t y V P Q R := ⟨he,hr,hs.trans hj⟩
      exact (hseg.east h hy hm).1
  · rw [Chain.lines, card_union_of_disjoint ht.curved.disjoint, ha.card, hcard,
      add_comm (J k), ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro w hm
    obtain ⟨X,hX,hh⟩ := hcross _ hm
    exact ⟨X,mem_insert_of_mem (mem_union_right _ (hj hX)),hh⟩

theorem Sites.climb_short (h : Parameters ω L t) (hk : 0 < k) (hv : Sites 2 3 t V) :
    ∃ Q T, Climb ω t (2+t/50) k (V.card+2) Q T ∧ V ⊆ T.joints := by
  obtain ⟨P,Q,he⟩ := hv.endpoints h.tolerance (by linarith [h.tiny]) (by norm_num) (le_refl _)
  obtain ⟨T,ht,hj,_⟩ := climb (W := ∅) h hk (by linarith [h.tiny]) he (by simp)
  exact ⟨Q,T,ht,hj⟩
end Step
end Unbalanced

-- Unbalanced.Bridge.Base
namespace Unbalanced
open Finset

structure Painted (k : ℕ) (P Q : Point) (V : Finset Point) (F : Finset Wire)
    (e : Motion) (T : Tree) : Prop where
  shape : Dyadic .upper k (.pt (e.p P)) (.pt (e.p Q)) T
  inner : T.inner ⊆ V.image e.p
  fixed : F.image e.w ⊆ T.lines
  lines : ∀ w ∈ T.lines, w ∈ F.image e.w ∨ Deferred V e w

structure Panel (k : ℕ) (a : ℚ) (P Q : Point) (V : Finset Point) (F : Finset Wire) : Prop where
  span : Stretch a P Q V
  paint : ∀ e : Motion, View V F e → ∃ T, Painted k P Q V F e T
variable {k : ℕ} {a : ℚ} {P Q C : Point} {V W : Finset Point} {F G : Finset Wire}
  {e : Motion} {w : Wire} {T : Tree}

theorem Blank.panel (h : Blank k P Q V) (ha : a ≤ 0) : Panel k a P Q V ∅ := by
  refine ⟨h.span.mono ha,?_⟩
  intro e hv
  obtain ⟨T,ht,hi,hf⟩ := h.lift e hv
  exact ⟨T,ht,hi,by simp,fun _ hw => .inr (hf _ hw)⟩
namespace Panel

theorem single (ht : P.x < Q.x) (hs : a < w.slope)
    (hp : height P.x w = P.z) (hq : height Q.x w = Q.z) :
    Panel 1 a P Q (closedVerts P Q ∅) {w} := by
  have hh : a < secant P Q := by rw [secant_eq ht.ne hp hq]; exact hs
  have hs' := Stretch.edge ht hh
  refine ⟨hs',?_⟩
  intro e he
  obtain ⟨x,hx,hy⟩ := exists_between (he.keeps.time _ hs'.left _ hs'.right ht)
  refine ⟨.leaf (e.w w), .leaf ⟨_, .inl rfl⟩ ⟨x,hx,hy⟩
    (he.keeps.hit _ hs'.left _ (mem_singleton_self w) hp)
    (he.keeps.hit _ hs'.right _ (mem_singleton_self w) hq), empty_subset _,?_,?_⟩
  · simp [Tree.leaf]
  · intro u hu
    exact .inl (by simpa [Tree.leaf] using hu)

theorem fork (hl : Panel k a P C V F) (hr : Panel k a C Q W G)
    (hu : ∀ u ∈ F, ¬Desc u) (hv : ∀ v ∈ G, Desc v)
    (hp : height P.x w = P.z) (hq : height Q.x w = Q.z) :
    Panel (k+1) a P Q (V ∪ W) (insert w (F ∪ G)) := by
  have hs := hl.span.join hr.span
  refine ⟨hs,?_⟩
  intro e he
  have hF : F ⊆ insert w (F ∪ G) := subset_union_left.trans (subset_insert _ _)
  have hG : G ⊆ insert w (F ∪ G) := subset_union_right.trans (subset_insert _ _)
  obtain ⟨L,hL⟩ := hl.paint e (he.mono subset_union_left hF)
  obtain ⟨R,hR⟩ := hr.paint e (he.mono subset_union_right hG)
  have htime (X) (hx : X ∈ V) (Y) (hy : Y ∈ W) : X.x ≤ Y.x :=
    (hl.span.span X hx).2.trans (hr.span.span Y hy).1
  refine ⟨.fork (e.p C) (e.w w) L R, .fork ⟨_,.inl rfl⟩
    (he.keeps.hit _ hs.left _ (mem_insert_self _ _) hp)
    (he.keeps.hit _ hs.right _ (mem_insert_self _ _) hq) hL.shape hR.shape ?_,?_,?_,?_⟩
  · intro u hm v hn
    change v.slope < u.slope
    rcases hL.lines u hm with hm | hm <;> rcases hR.lines v hn with hn | hn
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
      linarith [he.high _ (hF hx) (hu _ hx),he.low _ (hG hy) (hv _ hy)]
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      have hh := (hn.mono subset_union_right).shallow he.bent
      linarith [he.high _ (hF hx) (hu _ hx),hh.2.1]
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
      have hh := (hm.mono subset_union_left).shallow he.bent
      linarith [he.low _ (hG hy) (hv _ hy),hh.1]
    · exact Deferred.drop he hs.inj subset_union_left subset_union_right htime hm hn
  · rw [image_union]
    exact insert_subset (mem_union_left _ (mem_image_of_mem _ hl.span.right))
      (union_subset_union hL.inner hR.inner)
  · rw [image_insert,image_union]
    exact insert_subset_insert _ (union_subset_union hL.fixed hR.fixed)
  · rw [image_insert,image_union]
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact .inl (mem_insert_self _ _)
    rcases mem_union.mp hx with hx | hx
    · exact (hL.lines x hx).imp (fun h => mem_insert_of_mem (mem_union_left _ h))
        (fun h => h.mono subset_union_left)
    · exact (hR.lines x hx).imp (fun h => mem_insert_of_mem (mem_union_right _ h))
        (fun h => h.mono subset_union_right)
end Panel
namespace Painted

def block (h : Painted k P Q V F e T) : Block :=
  ⟨_,_,_,_,_,h.shape⟩

def extras (T : Tree) (F : Finset Wire) (e : Motion) := T.lines \ F.image e.w

theorem cost (h : Painted k P Q V F e T) : (extras T F e).card ≤ chords k :=
  (card_le_card sdiff_subset).trans h.shape.card.le

theorem top (h : Painted k P Q V F e T) (hw : w ∈ extras T F e) : Deferred V e w :=
  (h.lines _ (mem_sdiff.mp hw).1).resolve_left (mem_sdiff.mp hw).2
end Painted
end Unbalanced

-- Unbalanced.Bridge.Attach
namespace Unbalanced
open Finset

structure Attached (k : ℕ) (a l h : ℚ) (X P Q : Point) (V : Finset Point)
    (F : Finset Wire) : Prop where
  panel : Panel k a P Q V F
  onH : ∀ Y ∈ V, Y ≠ X → OnH Y
  root : ∃ w ∈ F, height P.x w = P.z ∧ height Q.x w = Q.z
  lines : ∀ w ∈ F, height X.x w = X.z ∧ l < w.slope ∧ w.slope < h
  cost : F.card ≤ k
  tips : ∀ u ∈ F, P.z ≤ height P.x u ∧ Q.z ≤ height Q.x u
  hull : ∀ w : Wire, (∀ u ∈ F, ∀ Y ∈ V, Y ≠ X → height Y.x u = Y.z → Y.z < height Y.x w) →
    ∀ Y ∈ V, Y ≠ X → Y.z < height Y.x w
namespace Attached
variable {k : ℕ} {a l h m : ℚ} {P Q X Y : Point} {F : Finset Wire}
  {V : Finset Point} {u w : Wire}

theorem anchor (s : Attached k a l h X P Q V F) (hx : X.z < X.x)
    (hd : OnH Y) (hu : u ∈ F) (h₁ : height Y.x u = Y.z)
    (hw : w ∈ F) (h₂ : height Y.x w = Y.z) : u = w := by
  have hn : X.x ≠ Y.x := by
    intro he
    have := (s.lines u hu).1
    rw [he,h₁] at this
    unfold OnH at hd
    linarith
  have he := (secant_eq hn (s.lines _ hu).1 h₁).symm.trans (secant_eq hn (s.lines _ hw).1 h₂)
  rw [← through_eq h₁, ← through_eq h₂, he]

theorem root_left (s : Attached k a l h X P X V F) :
    OnH P ∧ ∃ w ∈ F, height P.x w = P.z := by
  obtain ⟨w,hw,hp,_⟩ := s.root
  exact ⟨s.onH P s.panel.span.left (fun h => s.panel.span.time.ne (congrArg Point.x h)),w,hw,hp⟩

theorem root_right (s : Attached k a l h X X Q V F) :
    OnH Q ∧ ∃ w ∈ F, height Q.x w = Q.z := by
  obtain ⟨w,hw,_,hq⟩ := s.root
  exact ⟨s.onH Q s.panel.span.right (fun h => s.panel.span.time.ne' (congrArg Point.x h)),w,hw,hq⟩

private theorem between_H {A B : Point} (ha : OnH A) (hb : OnH B) (hy : OnH Y)
    (hl : A.x ≤ Y.x) (hr : Y.x ≤ B.x) (h₁ : A.z < height A.x w)
    (h₂ : B.z < height B.x w) : Y.z < height Y.x w := by
  unfold OnH at ha hb hy
  unfold height at *
  rcases le_total 1 w.slope with h | h
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]

private theorem left_time (hx : X.z < X.x) (hd : OnH P) (hp : height P.x w = P.z)
    (hw : height X.x w = X.z) (hs : w.slope < 1) : P.x < X.x := by
  by_contra! h
  unfold height at hp hw
  unfold OnH at hd
  linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr h)]

private theorem right_time (hx : X.z < X.x) (hd : OnH Q) (hq : height Q.x w = Q.z)
    (hw : height X.x w = X.z) (hs : 1 < w.slope) : X.x < Q.x := by
  by_contra! h
  unfold height at hq hw
  unfold OnH at hd
  linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr h)]

theorem leave (hk : 0 < k) (hx : X.z < X.x) (ha : a ≤ 0) (hal : a < l) (hl : l < h)
    (hh : h ≤ 1) : ∃ P V F, Attached k a l h X P X V F := by
  induction k generalizing h with
  | zero => omega
  | succ k ih =>
    obtain ⟨m,hm,hm'⟩ := exists_between hl
    let w := through X m
    let P := Grid.foot w
    have hw : w.slope < 1 := hm'.trans_le hh
    have hp : height P.x w = P.z := Grid.foot_on hw.ne
    have hd : OnH P := rfl
    have ht := left_time hx hd hp (height_through_self X m) hw
    have hs : a < w.slope := hal.trans hm
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · refine ⟨P,_,_,Panel.single ht hs hp (height_through_self X m),?_,
        ⟨w,mem_singleton_self _,hp,height_through_self X m⟩,?_,by simp,?_,?_⟩
      · intro Y hy hn
        simp [hn] at hy
        exact hy.symm ▸ hd
      · intro u hu
        obtain rfl : u = w := mem_singleton.mp hu
        exact ⟨height_through_self X m,hm,hm'⟩
      · intro v hv
        obtain rfl : v = w := mem_singleton.mp hv
        exact ⟨hp.ge,(height_through_self X m).ge⟩
      · intro v hv Y hy hn
        apply hv w (mem_singleton_self _) Y hy hn
        simp [hn] at hy
        subst Y
        assumption
    obtain ⟨C,V,F,hc⟩ := ih hk' hm hw.le
    obtain ⟨hd',u,hu,hu'⟩ := hc.root_left
    have hlt : P.x < C.x := by
      have hh' : height C.x w < height C.x u :=
        signed_earlier (d := .upper) hc.panel.span.time (hc.lines _ hu).2.2
          (by rw [(hc.lines _ hu).1]; exact (height_through_self X m).le)
      by_contra! h
      unfold height at hp hu' hh'
      unfold OnH at hd hd'
      linarith [mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr h)]
    obtain ⟨W,hW⟩ := Blank.make hk' hd hd' hlt
    have hdesc (u) (hu : u ∈ F) : Desc u := (hc.lines u hu).2.2.trans hw
    refine ⟨P,_,_,(hW.panel ha).fork hc.panel (by simp) hdesc hp (height_through_self X m),
      ?_,⟨w,mem_insert_self _ _,hp,height_through_self X m⟩,?_,?_,?_,?_⟩
    · intro Y hy hn
      exact (mem_union.mp hy).elim (hW.onH Y) (fun h => hc.onH Y h hn)
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨height_through_self X m,hm,hm'⟩
      rw [empty_union] at hv
      obtain ⟨h₁,h₂,h₃⟩ := hc.lines v hv
      exact ⟨h₁,h₂,h₃.trans hm'⟩
    · rw [empty_union]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hc.cost)
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨hp.ge,(height_through_self X m).ge⟩
      rw [empty_union] at hv
      obtain ⟨h₁,h₂⟩ := hc.tips _ hv
      have hs := (hdesc _ hv : v.slope < 1)
      refine ⟨?_,h₂⟩
      unfold height at h₁ ⊢
      unfold OnH at hd hd'
      linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hlt.le)]
    · intro v hv Y hy hn
      have hh := hc.hull v (fun z hz Z hZ hn he => hv z
        (mem_insert_of_mem (mem_union_right _ hz)) Z (mem_union_right _ hZ) hn he)
      rcases mem_union.mp hy with hy | hy
      · exact between_H hd hd' (hW.onH _ hy) (hW.span.span _ hy).1 (hW.span.span _ hy).2
          (hv w (mem_insert_self _ _) P (mem_union_left _ hW.span.left)
            (fun he => ht.ne (congrArg Point.x he)) hp)
          (hh C hc.panel.span.left (fun he => hc.panel.span.time.ne (congrArg Point.x he)))
      · exact hh _ hy hn

theorem returnToH (hk : 0 < k) (hx : X.z < X.x) (ha : a ≤ 0) (hl : 1 ≤ l)
    (hh : l < h) : ∃ Q V F, Attached k a l h X X Q V F := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    obtain ⟨m,hm,hm'⟩ := exists_between hh
    let w := through X m
    let Q := Grid.foot w
    have hw : 1 < w.slope := hl.trans_lt hm
    have hq : height Q.x w = Q.z := Grid.foot_on hw.ne'
    have hd : OnH Q := rfl
    have ht := right_time hx hd hq (height_through_self X m) hw
    have hs : a < w.slope := by linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · refine ⟨Q,_,_,Panel.single ht hs (height_through_self X m) hq,?_,
        ⟨w,mem_singleton_self _,height_through_self X m,hq⟩,?_,by simp,?_,?_⟩
      · intro Y hy hn
        simp [hn] at hy
        exact hy.symm ▸ hd
      · intro u hu
        obtain rfl : u = w := mem_singleton.mp hu
        exact ⟨height_through_self X m,hm,hm'⟩
      · intro v hv
        obtain rfl : v = w := mem_singleton.mp hv
        exact ⟨(height_through_self X m).ge,hq.ge⟩
      · intro v hv Y hy hn
        apply hv w (mem_singleton_self _) Y hy hn
        simp [hn] at hy
        subst Y
        assumption
    obtain ⟨C,V,F,hc⟩ := ih hk' hw.le hm'
    obtain ⟨hd',u,hu,hu'⟩ := hc.root_right
    have hlt : C.x < Q.x := by
      have hh' : height C.x w < height C.x u :=
        signed_later (d := .upper) hc.panel.span.time (hc.lines _ hu).2.1
          (by rw [(hc.lines _ hu).1]; exact (height_through_self X m).le)
      by_contra! h
      unfold height at hq hu' hh'
      unfold OnH at hd hd'
      linarith [mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr h)]
    obtain ⟨W,hW⟩ := Blank.make hk' hd' hd hlt
    have hasc (u) (hu : u ∈ F) : ¬Desc u := not_lt.mpr (hw.trans (hc.lines u hu).2.1).le
    refine ⟨Q,_,_,hc.panel.fork (hW.panel ha) hasc (by simp) (height_through_self X m) hq,
      ?_,⟨w,mem_insert_self _ _,height_through_self X m,hq⟩,?_,?_,?_,?_⟩
    · intro Y hy hn
      exact (mem_union.mp hy).elim (fun h => hc.onH Y h hn) (hW.onH Y)
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨height_through_self X m,hm,hm'⟩
      rw [union_empty] at hv
      obtain ⟨h₁,h₂,h₃⟩ := hc.lines v hv
      exact ⟨h₁,hm.trans h₂,h₃⟩
    · rw [union_empty]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hc.cost)
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨(height_through_self X m).ge,hq.ge⟩
      rw [union_empty] at hv
      obtain ⟨h₁,h₂⟩ := hc.tips _ hv
      have hs : 1 ≤ v.slope := not_lt.mp (hasc _ hv)
      refine ⟨h₁,?_⟩
      unfold height at h₂ ⊢
      unfold OnH at hd hd'
      linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hlt.le)]
    · intro v hv Y hy hn
      have hh := hc.hull v (fun z hz Z hZ hn he => hv z
        (mem_insert_of_mem (mem_union_left _ hz)) Z (mem_union_left _ hZ) hn he)
      rcases mem_union.mp hy with hy | hy
      · exact hh _ hy hn
      · exact between_H hd' hd (hW.onH _ hy) (hW.span.span _ hy).1 (hW.span.span _ hy).2
          (hh C hc.panel.span.right (fun he => hc.panel.span.time.ne' (congrArg Point.x he)))
          (hv w (mem_insert_self _ _) Q (mem_union_right _ hW.span.right)
            (fun he => ht.ne' (congrArg Point.x he)) hq)
end Attached
end Unbalanced

-- Unbalanced.Bridge.Tile
namespace Unbalanced
open Finset

structure Tile (k b : ℕ) (P Q : Point) (V : Finset Point) (F : Finset Wire)
    (e : Motion) (T : Chain) (H : Finset Wire) : Prop where
  fits : T.Fits k
  start : T.start = .pt (e.p P)
  finish : T.finish = .pt (e.p Q)
  first : T.first.d = .upper
  last : T.last.d = .upper
  vertices : T.inner ⊆ V.image e.p
  lines : T.lines ⊆ F.image e.w ∪ H
  top : ∀ w ∈ H, Deferred V e w
  cost : H.card ≤ b
  extra : ∀ w ∈ H, T.Admits w
  entries : ∀ w ∈ H, height (e.p P).x w = (e.p P).z → w ∈ T.first.T.lines
  exits : ∀ w ∈ H, height (e.p Q).x w = (e.p Q).z → w ∈ T.last.T.lines
variable {k b c : ℕ} {a : ℚ} {P Q C X Y : Point} {D : Picture}
  {V W Z : Finset Point} {F G H J : Finset Wire} {e : Motion} {T U : Chain} {w : Wire}

theorem Picture.Realized.tile (h : D.Realized k b e T H) (hf : D.F ⊆ F) :
    Tile k b D.A D.B D.V F e T H :=
  ⟨h.fits,h.start,h.finish,h.first,h.last,h.vertices,
    h.lines.trans (union_subset_union (image_subset_image hf) (Subset.refl _)),
    h.top,h.cost,h.extra,h.entries,h.exits⟩

theorem Painted.tile {B : Tree} (h : Painted k P Q V G e B) (hf : G ⊆ F) :
    Tile k (chords k) P Q V F e (.one h.block) (Painted.extras B G e) := by
  refine ⟨.inl rfl,rfl,rfl,rfl,rfl,h.inner,?_,fun _ hw => h.top hw,h.cost,?_,?_,?_⟩
  · intro w hw
    by_cases hm : w ∈ G.image e.w
    · exact mem_union_left _ (image_subset_image hf hm)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hm⟩)
  · exact fun _ hw => .inl (mem_sdiff.mp hw).1
  · exact fun _ hw _ => (mem_sdiff.mp hw).1
  · exact fun _ hw _ => (mem_sdiff.mp hw).1

theorem Chain.Moved.tile (h : Moved k e F P Q T U) (hf : T.lines ⊆ F)
    (ha : T.first.d = .upper) (hb : T.last.d = .upper) :
    Tile k 0 P Q (closedVerts P Q T.inner) F e U ∅ := by
  refine ⟨h.fits,h.start,h.finish,h.first_d.trans ha,h.last_d.trans hb,?_,?_,
    by simp,by simp,by simp,by simp,by simp⟩
  · rw [h.inner]
    exact image_subset_image fun _ hm => by simp [hm]
  · rw [h.lines, union_empty]
    exact image_subset_image hf
namespace Tile

theorem outside (ht : Tile k b P Q V F e T H) (hv : View Z F e)
    (hi : Set.InjOn Point.x ↑Z) (hsub : V ⊆ Z) (hs : Stretch a P Q V)
    (hp : PairH Z X Y) (ha : Q.x ≤ X.x ∨ Y.x ≤ P.x) :
    T.Admits (chord (e.p X) (e.p Y)) := by
  have he (A) (hm : A ∈ V) : A.x ≤ X.x ∨ Y.x ≤ A.x :=
    ha.imp (fun h => (hs.span A hm).2.trans h) fun h => h.trans (hs.span A hm).1
  have hw (A) (hm : A ∈ V) := hv.bent.weak hi hp (hsub hm) (he A hm) (hv.before hp)
  apply Chain.Clears.admits (d := .upper) _ ht.fits
  refine ⟨by rw [ht.start]; exact hw _ hs.left,by rw [ht.finish]; exact hw _ hs.right,?_⟩
  intro B hB
  obtain ⟨A,hm,rfl⟩ := mem_image.mp (ht.vertices hB)
  obtain ⟨h₁,h₂⟩ := ht.fits.inner_inside hB
  rw [ht.start,Tip.before_pt] at h₁
  rw [ht.finish,Tip.after_pt] at h₂
  apply hv.bent.above X Y hp A (hsub hm)
  rcases ha with ha | ha
  · have hh := (hs.span A hm).2.lt_of_ne (fun h => h₂.ne
      (congrArg (fun p => (e.p p).x) (hs.inj hm hs.right h)))
    exact .inl (hh.trans_le ha)
  · have hh := (hs.span A hm).1.lt_of_ne (fun h => h₁.ne
      (congrArg (fun p => (e.p p).x) (hs.inj hs.left hm h)))
    exact .inr (ha.trans_lt hh)

def Ordered (T U : Chain) (A : Point) :=
  ∀ u ∈ T.last.T.lines, height A.x u = A.z →
  ∀ v ∈ U.first.T.lines, height A.x v = A.z → v.slope < u.slope

theorem join (ht : Tile k b P C V F e T H) (hu : Tile k c C Q W F e U J)
    (hs : Stretch a P C V) (hs' : Stretch a C Q W) (hv : View (V ∪ W) F e)
    (ho : Ordered T U (e.p C)) :
    Tile k (b+c) P Q (V ∪ W) F e (.cat T (e.p C) U) (H ∪ J) := by
  have hi := (hs.join hs').inj
  have htime (X) (hx : X ∈ V) (Y) (hy : Y ∈ W) : X.x ≤ Y.x :=
    (hs.span _ hx).2.trans (hs'.span _ hy).1
  have hn : U.first.n = k :=
    hu.fits.first_width.resolve_right (fun h => by simp [hu.first] at h)
  refine ⟨⟨ht.fits,hu.fits,ht.finish,hu.start,fun _ => hn,by rw [ht.last]; exact ho⟩,
    ht.start,hu.finish,ht.first,hu.last,?_,?_,?_,(card_union_le _ _).trans
      (Nat.add_le_add ht.cost hu.cost),?_,?_,?_⟩
  · rw [image_union]
    exact insert_subset (mem_union_left _ (mem_image_of_mem _ hs.right))
      (union_subset_union ht.vertices hu.vertices)
  · intro w hw
    rcases mem_union.mp hw with hm | hm
    · exact (mem_union.mp (ht.lines hm)).elim (mem_union_left _)
        fun h => mem_union_right _ (mem_union_left _ h)
    · exact (mem_union.mp (hu.lines hm)).elim (mem_union_left _)
        fun h => mem_union_right _ (mem_union_right _ h)
  · intro w hw
    exact (mem_union.mp hw).elim (fun h => (ht.top _ h).mono subset_union_left)
      fun h => (hu.top _ h).mono subset_union_right
  · intro w hw
    rcases mem_union.mp hw with h | h
    · obtain ⟨X,Y,hp,rfl⟩ := ht.top _ h
      exact ⟨ht.extra _ h,hu.outside hv hi subset_union_right hs' (hp.mono subset_union_left)
        (.inr (hs.span _ hp.2.1).2),fun hh hn => (hn (ht.exits _ h hh)).elim⟩
    · obtain ⟨X,Y,hp,rfl⟩ := hu.top _ h
      exact ⟨ht.outside hv hi subset_union_left hs (hp.mono subset_union_right)
        (.inl (hs'.span _ hp.1).1),hu.extra _ h,fun hh _ hn => (hn (hu.entries _ h hh)).elim⟩
  · intro w hw ha
    rcases mem_union.mp hw with h | h
    · exact ht.entries _ h ha
    · obtain ⟨X,Y,hp,rfl⟩ := hu.top _ h
      exact ((hv.bent.above _ _ (hp.mono subset_union_right) _ (mem_union_left _ hs.left)
        (.inl (hs.time.trans_le (hs'.span _ hp.1).1))).ne ha.symm).elim
  · intro w hw ha
    rcases mem_union.mp hw with h | h
    · obtain ⟨X,Y,hp,rfl⟩ := ht.top _ h
      exact ((hv.bent.above _ _ (hp.mono subset_union_left) _ (mem_union_right _ hs'.right)
        (.inr ((hs.span _ hp.2.1).2.trans_lt hs'.time))).ne ha.symm).elim
    · exact hu.exits _ h ha

theorem realize (ht : Tile k b D.A D.B D.V D.F e T H)
    (hj : D.src.image e.p ⊆ T.joints) (hf : ∀ w ∈ D.F, T.Admits (e.w w)) :
    D.Realized k b e T H :=
  ⟨ht.fits,ht.start,ht.finish,ht.first,ht.last,ht.vertices,hj,ht.lines,ht.top,
    ht.cost,hf,ht.extra,ht.entries,ht.exits⟩
end Tile
end Unbalanced

-- Unbalanced.Bridge.Order
namespace Unbalanced
open Finset
variable {k b : ℕ} {a l α : ℚ} {P Q X : Point} {D : Picture}
  {V W Z : Finset Point} {F G H : Finset Wire} {e : Motion} {T : Chain}
  {B : Tree} {w : Wire}
namespace Painted

theorem end_fixed (ht : Painted k P Q V G e B) (hs : Stretch a P Q V)
    (hv : View V G e) (hq : ¬OnH Q) (hw : w ∈ B.lines)
    (hh : height (e.p Q).x w = (e.p Q).z) : w ∈ G.image e.w := by
  apply (ht.lines _ hw).resolve_right
  rintro ⟨A,C,hc,rfl⟩
  have hl := (hs.span C hc.2.1).2.lt_of_ne (fun he =>
    hq (hs.inj hc.2.1 hs.right he ▸ hc.2.2.2.1))
  exact (hv.bent.above _ _ hc _ hs.right (.inr hl)).ne hh.symm

theorem start_fixed (ht : Painted k P Q V G e B) (hs : Stretch a P Q V)
    (hv : View V G e) (hp : ¬OnH P) (hw : w ∈ B.lines)
    (hh : height (e.p P).x w = (e.p P).z) : w ∈ G.image e.w := by
  apply (ht.lines _ hw).resolve_right
  rintro ⟨A,C,hc,rfl⟩
  have hl := (hs.span A hc.1).1.lt_of_ne (fun he =>
    hp (hs.inj hs.left hc.1 he ▸ hc.2.2.1))
  exact (hv.bent.above _ _ hc _ hs.left (.inl hl)).ne hh.symm

theorem after (ht : Painted k D.B Q V G e B) (hs : Stretch a D.B Q V)
    (hl : D.Realized k b e T H) (hd : D.Position α l) (hspan : Stretch a D.A D.B D.V)
    (hv : View (D.V ∪ V) F e) (hf : D.F ⊆ F) (hg : G ⊆ F)
    (low : ∀ w ∈ G, Desc w) : Tile.Ordered T (.one ht.block) (e.p D.B) := by
  intro u hu h₁ v hv' _
  have hud := hl.top _ (hl.last_top hd (hv.mono subset_union_left hf) hu h₁)
  rcases ht.lines v hv' with hm | hm
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
    have hh := (hud.mono subset_union_left).shallow hv.bent
    linarith [hv.low w (hg hw) (low w hw),hh.1]
  · exact Deferred.drop hv (hspan.join hs).inj subset_union_left subset_union_right
      (fun _ hx _ hy => (hspan.span _ hx).2.trans (hs.span _ hy).1) hud hm

theorem before (ht : Painted k P D.A V G e B) (hs : Stretch a P D.A V)
    (hr : D.Realized k b e T H) (hd : D.Position α l) (hspan : Stretch a D.A D.B D.V)
    (hv : View (V ∪ D.V) F e) (hf : D.F ⊆ F) (hg : G ⊆ F)
    (high : ∀ w ∈ G, ¬Desc w) : Tile.Ordered (.one ht.block) T (e.p D.A) := by
  intro u hu _ v hv' h₂
  have hvd := hr.top _ (hr.first_top hd (hv.mono subset_union_right hf) hv' h₂)
  rcases ht.lines u hu with hm | hm
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
    have hh := (hvd.mono subset_union_right).shallow hv.bent
    linarith [hv.high w (hg hw) (high w hw),hh.2.1]
  · exact Deferred.drop hv (hs.join hspan).inj subset_union_left subset_union_right
      (fun _ hx _ hy => (hs.span _ hx).2.trans (hspan.span _ hy).1) hm hvd

theorem clear (ht : Painted k P Q V G e B) (hs : Stretch a P Q V) (hv : View V F e)
    (hw : w ∈ F) {d : Bend}
    (hp : d.sign P.z ≤ d.sign (height P.x w)) (hq : d.sign Q.z ≤ d.sign (height Q.x w))
    (hi : ∀ X ∈ V, X ≠ P → X ≠ Q → d.sign X.z < d.sign (height X.x w)) :
    (Chain.one ht.block).Admits (e.w w) := by
  apply Chain.Clears.admits (T := .one ht.block) (d := d) _ (k := k) (Or.inl rfl)
  refine ⟨hv.keeps.weak hs.left hw hp,hv.keeps.weak hs.right hw hq,?_⟩
  intro Y hy
  obtain ⟨X,hx,rfl⟩ := mem_image.mp (ht.inner hy)
  have he := ht.shape.inner_inside _ hy
  exact hv.keeps.side X hx w hw d (hi _ hx
    (fun h => (Tip.before_pt.mp he.1).ne (congrArg (fun P => (e.p P).x) h.symm))
    (fun h => (Tip.after_pt.mp he.2).ne (congrArg (fun P => (e.p P).x) h)))
end Painted
end Unbalanced

-- Unbalanced.Bridge.Passage
namespace Unbalanced
open Finset

def Passes (d : Bend) (V : Finset Point) (X : Point) (w : Wire) :=
  d.sign X.z ≤ d.sign (height X.x w) ∧
  ∀ Y ∈ V, Y ≠ X → d.sign Y.z < d.sign (height Y.x w)

inductive Passage (D : Picture) (β : ℚ) (w : Wire) : Prop
  | fixed (hw : w ∈ D.F)
  | side (d : Bend) (hs : ∀ X ∈ D.V, d.sign X.z < d.sign (height X.x w))
  | target (hs : w.slope < -β) (hh : ∃ X ∈ D.src, height X.x w = X.z)
variable {D : Picture} {e : Motion} {α β L a l h : ℚ} {k b : ℕ} {P Q X : Point}
  {V W : Finset Point} {F G H : Finset Wire} {w : Wire} {T : Chain} {B : Tree}

theorem Passage.admits (h : Passage D β w) (hd : D.Position β L)
    (ht : D.Realized k b e T H) (hv : View D.V F e) (hf : D.F ⊆ F) (hw : w ∈ F) :
    T.Admits (e.w w) := by
  cases h with
  | fixed hm => exact ht.fixed _ hm
  | side d hs =>
    exact (ht.clears hd (d := d) (fun X hx => hv.keeps.side _ hx _ hw d (hs X hx))).admits ht.fits
  | target hs hh =>
    obtain ⟨X,hx,he⟩ := hh
    have hl := hv.low w hw (show Desc w from by unfold Desc; linarith [hd.range.pos])
    have hm (v) (hm : v ∈ D.F) := hv.keeps.slope w hw v (hf hm)
      (hs.trans ((hd.flight _ hm).min hd.range))
    exact (ht.downward hx (hv.keeps.hit _ (hd.sources hx) _ hw he)
      (fun _ hu => ht.slope_min (hv.mono (Subset.refl _) hf) (by linarith) hm hu)).1

theorem Picture.Realized.pass_tip {d : Bend}
    (ht : D.Realized k b e T H) (hd : D.Position α L)
    (hv : View D.V F e) (hw : w ∈ F) (hside : X = D.A ∨ X = D.B)
    (h : Passes d D.V X w) : T.Admits (e.w w) := by
  have hh (Y) (hy : Y ∈ D.V) : d.sign (e.p Y).z ≤ d.sign (height (e.p Y).x (e.w w)) := by
    by_cases he : Y = X
    · subst Y
      exact hv.keeps.weak hy hw h.1
    · exact (hv.keeps.side _ hy _ hw d (h.2 Y hy he)).le
  apply Chain.Clears.admits (d := d) _ ht.fits
  refine ⟨by rw [ht.start]; exact hh _ hd.span.left,by rw [ht.finish]; exact hh _ hd.span.right,?_⟩
  intro Y hy
  obtain ⟨Z,hz,rfl,h₁,h₂⟩ := ht.from_vertex hy
  apply hv.keeps.side _ hz _ hw d
  apply h.2 Z hz
  intro he
  rcases hside with hx | hx
  · rw [he,hx] at h₁; exact h₁.false
  · rw [he,hx] at h₂; exact h₂.false

theorem before_diagonal (hw : Desc w) (ht : X.x < P.x) (hx : X.z ≤ X.x) (hp : OnH P)
    (hh : P.z ≤ height P.x w) : X.z < height X.x w := by
  unfold Desc at hw
  unfold OnH at hp
  unfold height at *
  linarith [mul_pos (sub_pos.mpr hw) (sub_pos.mpr ht)]

theorem after_diagonal (hw : 1 < w.slope) (ht : P.x < X.x) (hx : X.z ≤ X.x) (hp : OnH P)
    (hh : P.z ≤ height P.x w) : X.z < height X.x w := by
  unfold OnH at hp
  unfold height at *
  linarith [mul_pos (sub_pos.mpr hw) (sub_pos.mpr ht)]
namespace Attached

theorem above_left (h : Attached k a l h X P X V G) (hh : X.z ≤ height X.x w)
    (hs : w.slope ≤ l) : Passes .upper V X w := by
  refine ⟨hh,h.hull w ?_⟩
  intro v hv Y hy hn he
  have ht := (h.panel.span.span _ hy).2.lt_of_ne (fun he =>
    hn (h.panel.span.inj hy h.panel.span.right he))
  rw [← he]
  exact signed_earlier (d := .upper) ht (hs.trans_lt (h.lines _ hv).2.1)
    (by rw [(h.lines _ hv).1]; exact hh)

theorem above_right (s : Attached k a l h X X P V G) (hh : X.z ≤ height X.x w)
    (hs : h ≤ w.slope) : Passes .upper V X w := by
  refine ⟨hh,s.hull w ?_⟩
  intro v hv Y hy hn he
  have ht := (s.panel.span.span _ hy).1.lt_of_ne (fun he =>
    hn (s.panel.span.inj s.panel.span.left hy he).symm)
  rw [← he]
  exact signed_later (d := .upper) ht ((s.lines _ hv).2.2.trans_le hs)
    (by rw [(s.lines _ hv).1]; exact hh)

theorem below_left (s : Attached k a l h X P X V G) (hh : height X.x w < X.z)
    (hs : ¬Desc w) (hx : X.z ≤ X.x) : Passes .lower V X w := by
  refine ⟨neg_le_neg hh.le,?_⟩
  intro Y hy hn
  have ht := (s.panel.span.span _ hy).2
  have hz : Y.z = Y.x := s.onH _ hy hn
  apply neg_lt_neg
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hs)) (sub_nonneg.mpr ht)]

theorem below_right (s : Attached k a l h X X P V G) (hh : height X.x w < X.z)
    (hs : Desc w) (hx : X.z ≤ X.x) : Passes .lower V X w := by
  refine ⟨neg_le_neg hh.le,?_⟩
  intro Y hy hn
  have ht := (s.panel.span.span _ hy).1
  have hz : Y.z = Y.x := s.onH _ hy hn
  apply neg_lt_neg
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) (sub_nonneg.mpr ht)]
end Attached
end Unbalanced

-- Unbalanced.Bridge.Sides
namespace Unbalanced
open Finset

def FrontPass (D : Picture) (β : ℚ) (P : Point) (V : Finset Point)
    (G : Finset Wire) (w : Wire) :=
  w ∈ G ∨ Passage D β w ∧ ∃ d : Bend, Passes d V P w

def BackPass (P : Point) (V : Finset Point) (G : Finset Wire) (w : Wire) :=
  w ∈ G ∨ (Passes .upper V P w ∧ 1 < w.slope) ∨ (Passes .lower V P w ∧ Desc w)
variable {D : Picture} {e : Motion} {β L a l h : ℚ} {k b : ℕ} {P Q X : Point}
  {V W : Finset Point} {F G H : Finset Wire} {w : Wire} {T : Chain} {B : Tree}

theorem FrontPass.admits (hpass : FrontPass D β P V G w) (hD : D.Position β L)
    (ht : D.Realized k b e T H) (h : Attached k a l h P D.B P V G)
    (hb : Painted k D.B P V G e B) (hv : View (D.V ∪ V) F e)
    (hf : D.F ⊆ F) (hw : w ∈ F) (low : ∀ u ∈ G, Desc u) :
    (Chain.cat T (e.p D.B) (.one hb.block)).Admits (e.w w) := by
  have hh := hv.mono (show D.V ⊆ D.V ∪ V from subset_union_left) (Subset.refl _)
  have he := hv.mono (show V ⊆ D.V ∪ V from subset_union_right) (Subset.refl _)
  rcases hpass with hm | ⟨hd,d,hp⟩
  · have hm' := hb.fixed (mem_image_of_mem e.w hm)
    have hu := (h.tips w hm).1
    have hc : Passes .upper D.V D.B w := by
      refine ⟨hu,?_⟩
      intro X hx hn
      have hl := (hD.span.span _ hx).2.lt_of_ne (fun he => hn (hD.span.inj hx hD.span.right he))
      exact before_diagonal (low _ hm) hl (hD.under _ hx) hD.finish hu
    exact ⟨ht.pass_tip hD hh hw (.inr rfl) hc, .inl hm',fun _ _ hn => (hn hm').elim⟩
  · have hl := hp.2 D.B h.panel.span.left (fun h' => h.panel.span.time.ne (congrArg Point.x h'))
    refine ⟨hd.admits hD ht hh hf hw,hb.clear h.panel.span he hw hl.le hp.1
      (fun X hX _ hn => hp.2 X hX hn),?_⟩
    intro hx
    exact (hl.ne (congrArg d.sign ((hh.keeps.iff_hit hD.span.right hw).mp hx).symm)).elim

theorem BackPass.admits (hpass : BackPass P V G w) (hD : D.Position β L)
    (ht : D.Realized k b e T H) (h : Attached k a l h P P D.A V G)
    (hb : Painted k P D.A V G e B) (hv : View (V ∪ D.V) F e)
    (hw : w ∈ F) (high : ∀ u ∈ G, 1 < u.slope) (flat : ∀ X ∈ D.V, OnH X) :
    (Chain.cat (.one hb.block) (e.p D.A) T).Admits (e.w w) := by
  have hh := hv.mono (show D.V ⊆ V ∪ D.V from subset_union_right) (Subset.refl _)
  have he := hv.mono (show V ⊆ V ∪ D.V from subset_union_left) (Subset.refl _)
  have ne : D.A ≠ P := fun e => h.panel.span.time.ne' (congrArg Point.x e)
  have after (X) (hx : X ∈ D.V) (hn : X ≠ D.A) : D.A.x < X.x :=
    (hD.span.span _ hx).1.lt_of_ne (fun h => hn (hD.span.inj hD.span.left hx h).symm)
  rcases hpass with hm | ⟨hp,hs⟩ | ⟨hp,hs⟩
  · have hm' := hb.fixed (mem_image_of_mem e.w hm)
    have hu := (h.tips w hm).2
    have hc : Passes .upper D.V D.A w := ⟨hu,fun X hx hn =>
      after_diagonal (high _ hm) (after X hx hn) (hD.under _ hx) hD.start hu⟩
    exact ⟨.inl hm', ht.pass_tip hD hh hw (.inl rfl) hc,fun _ hn => (hn hm').elim⟩
  · have hl := hp.2 D.A h.panel.span.right ne
    have hc : Passes .upper D.V D.A w := ⟨hl.le,fun X hx hn =>
      after_diagonal hs (after X hx hn) (hD.under _ hx) hD.start hl.le⟩
    refine ⟨hb.clear h.panel.span he hw hp.1 hl.le (fun X hX hn _ => hp.2 X hX hn),
      ht.pass_tip hD hh hw (.inl rfl) hc,?_⟩
    intro hx
    exact (hl.ne ((hh.keeps.iff_hit hD.span.left hw).mp hx).symm).elim
  · have hl := hp.2 D.A h.panel.span.right ne
    have hc : Passes .lower D.V D.A w := by
      refine ⟨hl.le,?_⟩
      intro X hx hn
      have hh := neg_lt_neg_iff.mp hl
      have ha : D.A.z = D.A.x := hD.start
      have hz : X.z = X.x := flat X hx
      apply neg_lt_neg
      unfold height at *
      linarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) (sub_nonneg.mpr (after X hx hn).le)]
    refine ⟨hb.clear h.panel.span he hw hp.1 hl.le (fun X hX hn _ => hp.2 X hX hn),
      ht.pass_tip hD hh hw (.inl rfl) hc,?_⟩
    intro hx
    exact ((neg_lt_neg_iff.mp hl).ne ((hh.keeps.iff_hit hD.span.left hw).mp hx)).elim
end Unbalanced

-- Unbalanced.Bridge.Ports
namespace Unbalanced
open Finset

structure Front (k b : ℕ) (D : Picture) (P : Point) (V : Finset Point)
    (G F : Finset Wire) (e : Motion) (T : Chain) (H : Finset Wire) : Prop where
  tile : Tile k (b + chords k) D.A P (D.V ∪ V) F e T H
  joints : D.src.image e.p ⊆ T.joints
  exits : T.last.T.lines.filter (fun w => height (e.p P).x w = (e.p P).z) = G.image e.w
  fixed : ∀ w ∈ F, T.Admits (e.w w)

structure Rear (k b : ℕ) (D : Picture) (P : Point) (V : Finset Point)
    (G F : Finset Wire) (e : Motion) (T : Chain) (H : Finset Wire) : Prop where
  tile : Tile k (chords k + b) P D.B (V ∪ D.V) F e T H
  entries : T.first.T.lines.filter (fun w => height (e.p P).x w = (e.p P).z) = G.image e.w
  fixed : ∀ w ∈ F, T.Admits (e.w w)
variable {D : Picture} {e : Motion} {β L a l h : ℚ} {k b : ℕ} {P : Point}
  {V : Finset Point} {F G : Finset Wire}

structure FrontPiece (k b : ℕ) (D : Picture) (β : ℚ) (P : Point) (V : Finset Point)
    (G F : Finset Wire) (e : Motion) (T : Chain) (H : Finset Wire) : Prop where
  tile : Tile k (b + chords k) D.A P (D.V ∪ V) F e T H
  joints : D.src.image e.p ⊆ T.joints
  exits : T.last.T.lines.filter (fun w => height (e.p P).x w = (e.p P).z) = G.image e.w
  accepts : ∀ F' : Finset Wire, F ⊆ F' → View (D.V ∪ V) F' e →
    ∀ w ∈ F', FrontPass D β P V G w → T.Admits (e.w w)

theorem front_piece (hd : D.Position β L) (hb : D.Flexible k b) (ha : a ≤ -β)
    (hs : Attached k a l h P D.B P V G) (hp : ¬OnH P)
    (hf : D.F ⊆ F) (hg : G ⊆ F) (hv : View (D.V ∪ V) F e)
    (low : ∀ u ∈ G, Desc u) :
    ∃ T H, FrontPiece k b D β P V G F e T H := by
  obtain ⟨A,H,ht⟩ := hb e (hv.mono subset_union_left hf)
  have he := hv.mono (show V ⊆ D.V ∪ V from subset_union_right) hg
  obtain ⟨B,hB⟩ := hs.panel.paint _ he
  have ht' := hd.span.mono ha
  have ho := hB.after hs.panel.span ht hd ht' hv hf hg low
  refine ⟨_,_,(ht.tile hf).join (hB.tile hg) ht' hs.panel.span hv ho,
    fun _ hx => mem_insert_of_mem (mem_union_left _ (ht.joints hx)),?_,
    fun _ hsub hv' _ hw hp => hp.admits hd ht hs hB hv' (hf.trans hsub) hw low⟩
  ext w
  rw [mem_filter]
  constructor
  · exact fun h => hB.end_fixed hs.panel.span he hp h.1 h.2
  · intro hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact ⟨hB.fixed (mem_image_of_mem _ hu),he.keeps.hit _ hs.panel.span.right _ hu (hs.lines _ hu).1⟩

theorem front (hd : D.Position β L) (hb : D.Flexible k b) (ha : a ≤ -β)
    (hs : Attached k a l h P D.B P V G) (hp : ¬OnH P)
    (hf : D.F ⊆ F) (hg : G ⊆ F) (hv : View (D.V ∪ V) F e)
    (low : ∀ u ∈ G, Desc u) (had : ∀ w ∈ F, FrontPass D β P V G w) :
    ∃ T H, Front k b D P V G F e T H := by
  obtain ⟨T,H,h⟩ := front_piece hd hb ha hs hp hf hg hv low
  exact ⟨T,H,h.tile,h.joints,h.exits,fun w hw => h.accepts F (Subset.refl _) hv w hw (had w hw)⟩

theorem rear (hd : D.Position β L) (hb : D.Flexible k b) (ha : a ≤ -β)
    (hs : Attached k a l h P P D.A V G) (hp : ¬OnH P)
    (hf : D.F ⊆ F) (hg : G ⊆ F) (hv : View (V ∪ D.V) F e)
    (high : ∀ u ∈ G, 1 < u.slope) (flat : ∀ X ∈ D.V, OnH X)
    (had : ∀ w ∈ F, BackPass P V G w) :
    ∃ T H, Rear k b D P V G F e T H := by
  obtain ⟨A,H,ht⟩ := hb e (hv.mono subset_union_right hf)
  have he := hv.mono (show V ⊆ V ∪ D.V from subset_union_left) hg
  obtain ⟨B,hB⟩ := hs.panel.paint _ he
  have ht' := hd.span.mono ha
  have ho := hB.before hs.panel.span ht hd ht' hv hf hg fun u hu => not_lt.mpr (high u hu).le
  refine ⟨_,_,(hB.tile hg).join (ht.tile hf) hs.panel.span ht' hv ho,?_,
    fun w hw => (had w hw).admits hd ht hs hB hv hw high flat⟩
  ext w
  rw [mem_filter]
  constructor
  · exact fun h => hB.start_fixed hs.panel.span he hp h.1 h.2
  · intro hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact ⟨hB.fixed (mem_image_of_mem _ hu),he.keeps.hit _ hs.panel.span.left _ hu (hs.lines _ hu).1⟩
end Unbalanced

-- Unbalanced.Bridge.Middle
namespace Unbalanced
open Finset

structure Middle (k : ℕ) (P Q : Point) (G H F : Finset Wire) (T : Chain) : Prop where
  fits : T.Fits k
  start : T.start = .pt P
  finish : T.finish = .pt Q
  first : T.first.d = .upper
  last : T.last.d = .upper
  lines : T.lines ⊆ F
  incoming : G ⊆ F
  outgoing : H ⊆ F
  orderL : ∀ w ∈ G, ∀ u ∈ T.first.T.lines, u.slope < w.slope
  orderR : ∀ w ∈ H, ∀ u ∈ T.last.T.lines, w.slope < u.slope
  hitL : ∀ w ∈ F, height P.x w = P.z → w ∈ G ∨ w ∈ T.first.T.lines
  hitR : ∀ w ∈ F, height Q.x w = Q.z → w ∈ H ∨ w ∈ T.last.T.lines
  admits : ∀ w ∈ F, T.Admits w

def assembled (D E : Picture) (V W : Finset Point) (P Q : Point) (T : Chain)
    (F : Finset Wire) (old S : Finset Point) : Picture where
  A := D.A
  B := E.B
  V := (D.V ∪ V ∪ closedVerts P Q T.inner) ∪ (W ∪ E.V)
  F := F
  src := old ∪ S
variable {k b c : ℕ} {a : ℚ} {D E : Picture} {e : Motion} {P Q : Point}
  {F G H J K : Finset Wire} {S V W old : Finset Point} {L R T : Chain}

theorem Middle.realize (ht : Middle k P Q G H F T)
    (hl : Front k b D P V G F e L J) (hr : Rear k c E Q W H F e R K)
    (sl : Stretch a D.A P (D.V ∪ V)) (sm : Stretch a P Q (closedVerts P Q T.inner))
    (sr : Stretch a Q E.B (W ∪ E.V))
    (hv : View (assembled D E V W P Q T F old S).V F e)
    (ho : old ⊆ D.src) (hs : S ⊆ T.joints) :
    ∃ U Z, (assembled D E V W P Q T F old S).Realized k
      (b + chords k + 0 + (chords k + c)) e U Z := by
  let Y := closedVerts P Q T.inner
  have hm : Y ⊆ (assembled D E V W P Q T F old S).V :=
    subset_union_right.trans subset_union_left
  obtain ⟨A,hA⟩ := ht.fits.move ht.start ht.finish hv.keeps hm ht.lines
  have hB := hA.tile ht.lines ht.first ht.last
  have h₁ : Tile.Ordered L A (e.p P) := by
    intro w hw hh u hu _
    have hw' : w ∈ G.image e.w := hl.exits ▸ mem_filter.mpr ⟨hw,hh⟩
    rw [hA.first_T] at hu
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hw'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact hv.keeps.slope _ (ht.lines (T.first_subset hx)) _ (ht.incoming hv') (ht.orderL _ hv' _ hx)
  have h₂ : Tile.Ordered A R (e.p Q) := by
    intro w hw _ u hu hh
    have hu' : u ∈ H.image e.w := hr.entries ▸ mem_filter.mpr ⟨hu,hh⟩
    rw [hA.last_T] at hw
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hu'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact hv.keeps.slope _ (ht.outgoing hv') _ (ht.lines (T.last_subset hx)) (ht.orderR _ hv' _ hx)
  have hL := hl.tile.join hB sl sm (hv.mono subset_union_left (Subset.refl _)) h₁
  have hU := hL.join hr.tile (sl.join sm) sr hv h₂
  refine ⟨_,_,Tile.realize hU ?_ ?_⟩
  · intro X hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hx
    apply mem_insert_of_mem
    apply mem_union_left
    apply mem_insert_of_mem
    rcases mem_union.mp hY with hY | hY
    · exact mem_union_left _ (hl.joints (mem_image_of_mem _ (ho hY)))
    · rw [hA.joints]
      exact mem_union_right _ (mem_image_of_mem _ (hs hY))
  · intro w hw
    refine ⟨⟨hl.fixed w hw,hA.admits w hw (ht.admits w hw),?_⟩,hr.fixed w hw,?_⟩
    · intro he hn hn'
      exfalso
      rcases ht.hitL w hw ((hv.keeps.iff_hit (hm sm.left) hw).mp he) with h | h
      · exact hn (mem_filter.mp (hl.exits.symm ▸ mem_image_of_mem e.w h :
          e.w w ∈ L.last.T.lines.filter (fun u => height (e.p P).x u = (e.p P).z))).1
      · apply hn'
        rw [hA.first_T]
        exact mem_image_of_mem _ h
    · intro he hn hn'
      exfalso
      rcases ht.hitR w hw ((hv.keeps.iff_hit (hm sm.right) hw).mp he) with h | h
      · exact hn' (mem_filter.mp (hr.entries.symm ▸ mem_image_of_mem e.w h :
          e.w w ∈ R.first.T.lines.filter (fun u => height (e.p Q).x u = (e.p Q).z))).1
      · apply hn
        change e.w w ∈ A.last.T.lines
        rw [hA.last_T]
        exact mem_image_of_mem _ h
end Unbalanced

-- Unbalanced.Bridge.Assembly
namespace Unbalanced
open Finset

def Starts (P : Point) (w : Wire) :=
  if Desc w then P.z < height P.x w else height P.x w < P.z

def EndsAt (P : Point) (w : Wire) :=
  if Desc w then height P.x w < P.z else P.z < height P.x w

structure Assembly (k : ℕ) (α β L l₁ h₁ l₂ h₂ : ℚ) (D E : Picture)
    (V W : Finset Point) (P Q : Point) (T : Chain) (G H F : Finset Wire) : Prop where
  range : Range α L
  small : β ≤ α
  old : D.Position β L
  blank : E.Position β L
  empty : E.F = ∅
  flat : ∀ X ∈ E.V, OnH X
  left : Attached k (-α) l₁ h₁ P D.B P V G
  right : Attached k (-α) l₂ h₂ Q Q E.A W H
  low : ∀ u ∈ G, Desc u
  high : ∀ u ∈ H, 1 < u.slope
  middle : Middle k P Q G H F T
  below : ∀ X ∈ closedVerts P Q T.inner, X.z < X.x
  prev : D.F ⊆ F
  cover : F ⊆ D.F ∪ G ∪ T.lines ∪ H
  flight : ∀ w ∈ F, Flight α L w
  starts : ∀ w ∈ F, Starts D.A w
  front : ∀ w ∈ F, FrontPass D β P V G w
  rear : ∀ w ∈ F, BackPass Q W H w
  anchors : ∀ X ∈ D.V, OnH X → ∀ u ∈ F, height X.x u = X.z →
    ∀ w ∈ F, height X.x w = X.z → u = w
variable {α β L l₁ h₁ l₂ h₂ : ℚ} {D E : Picture} {e : Motion} {P Q X : Point}
  {F G H : Finset Wire} {S V W old : Finset Point} {T : Chain}
  {w : Wire} {k b c : ℕ}

theorem BackPass.end_test (hr : BackPass Q W H w)
    (hE : E.Position β L) (flat : ∀ P ∈ E.V, OnH P)
    (ht : Attached k (-α) l₂ h₂ Q Q E.A W H) (hi : ∀ u ∈ H, 1 < u.slope)
    (hx : X ∈ E.V) : w ∈ H ∧ X = E.A ∨ EndsAt X w := by
  have hn : E.A ≠ Q := fun he => ht.panel.span.time.ne' (congrArg Point.x he)
  have hz : X.z = X.x := flat X hx
  have ha : E.A.z = E.A.x := hE.start
  have htime := (hE.span.span _ hx).1
  rcases hr with hm | ⟨hp,hs⟩ | ⟨hp,hs⟩
  · rcases htime.eq_or_lt with he | h
    · exact .inl ⟨hm,hE.span.inj hE.span.left hx he |>.symm⟩
    · right
      have hh := hi w hm
      simp only [EndsAt, Desc, not_lt.mpr hh.le, ↓reduceIte]
      exact after_diagonal hh h hz.le ha (ht.tips w hm).2
  · right
    have hh : E.A.z < height E.A.x w := hp.2 _ ht.panel.span.right hn
    simp only [EndsAt, Desc, not_lt.mpr hs.le, ↓reduceIte]
    unfold height at *
    linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr htime)]
  · right
    have hh := neg_lt_neg_iff.mp (hp.2 _ ht.panel.span.right hn)
    simp only [EndsAt, hs, ↓reduceIte]
    unfold height at *
    linarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) (sub_nonneg.mpr htime)]
namespace Assembly
variable (s : Assembly k α β L l₁ h₁ l₂ h₂ D E V W P Q T G H F)
include s

theorem spanL : Stretch (-α) D.A P (D.V ∪ V) :=
  (s.old.span.mono (neg_le_neg s.small)).join s.left.panel.span

theorem spanR : Stretch (-α) Q E.B (W ∪ E.V) :=
  s.right.panel.span.join (s.blank.span.mono (neg_le_neg s.small))

theorem spanM : Stretch (-α) P Q (closedVerts P Q T.inner) :=
  s.middle.fits.stretch s.middle.start s.middle.finish
    fun _ hw => (s.flight _ (s.middle.lines hw)).min s.range

theorem left_below : P.z < P.x := s.below P s.spanM.left

theorem right_below : Q.z < Q.x := s.below Q s.spanM.right

theorem position (ho : old ⊆ D.src) (hs : S ⊆ T.joints) :
    (assembled D E V W P Q T F old S).Position α L := by
  have hleft (X) (hx : X ∈ V) (hd : OnH X) (w) (hw : w ∈ F) (hh : height X.x w = X.z) :
      w ∈ G := by
    rcases s.front w hw with h | ⟨_,d,h⟩
    · exact h
    · have hn : X ≠ P := fun he => s.left_below.ne (he ▸ hd)
      exact ((h.2 X hx hn).ne (congrArg d.sign hh.symm)).elim
  have hright (X) (hx : X ∈ W ∪ E.V) (hd : OnH X) (w) (hw : w ∈ F)
      (hh : height X.x w = X.z) : w ∈ H := by
    have hn : X ≠ Q := fun he => s.right_below.ne (he ▸ hd)
    rcases mem_union.mp hx with hx | hx
    · rcases s.rear w hw with h | ⟨h,_⟩ | ⟨h,_⟩
      · exact h
      · exact ((h.2 X hx hn).ne hh.symm).elim
      · exact ((neg_lt_neg_iff.mp (h.2 X hx hn)).ne hh).elim
    · rcases (s.rear w hw).end_test s.blank s.flat s.right s.high hx with he | he
      · exact he.1
      · unfold EndsAt at he
        split at he
        · exact (he.ne hh).elim
        · exact (he.ne hh.symm).elim
  refine ⟨s.range,(s.spanL.join s.spanM).join s.spanR,s.old.start,s.blank.finish,?_,
    s.flight,?_,?_,?_,?_⟩
  · intro X hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact s.old.under _ hx
        · by_cases he : X = P
          · exact he.symm ▸ s.left_below.le
          · exact (s.left.onH _ hx he).le
      · exact (s.below _ hx).le
    · rcases mem_union.mp hx with hx | hx
      · by_cases he : X = Q
        · exact he.symm ▸ s.right_below.le
        · exact (s.right.onH _ hx he).le
      · exact s.blank.under _ hx
  · intro w hw
    rcases mem_union.mp (s.cover hw) with hw | hw
    · rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · obtain ⟨X,hx,he⟩ := s.old.contact _ hw
          exact ⟨X,mem_union_left _ (mem_union_left _ (mem_union_left _ hx)),he⟩
        · exact ⟨P,mem_union_left _ (mem_union_right _ s.spanM.left),(s.left.lines _ hw).1⟩
      · obtain ⟨X,hx,he⟩ := s.middle.fits.contact s.middle.start s.middle.finish hw
        exact ⟨X,mem_union_left _ (mem_union_right _ hx),he⟩
    · exact ⟨Q,mem_union_left _ (mem_union_right _ s.spanM.right),(s.right.lines _ hw).1⟩
  · intro X hx hd u hu hh v hv hh'
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact s.anchors X hx hd u hu hh v hv hh'
        · exact s.left.anchor s.left_below hd (hleft X hx hd u hu hh) hh
            (hleft X hx hd v hv hh') hh'
      · exact ((s.below X hx).ne hd).elim
    · exact s.right.anchor s.right_below hd (hright X hx hd u hu hh) hh
        (hright X hx hd v hv hh') hh'
  · intro w hw
    have h₁ := s.starts _ hw
    have h₂ := ((s.rear _ hw).end_test s.blank s.flat s.right s.high s.blank.span.right).resolve_left
      (fun hh => s.blank.span.time.ne' (congrArg Point.x hh.2))
    by_cases hd : Desc w <;> simp only [Starts, EndsAt, Flanks, hd, ↓reduceIte] at h₁ h₂ ⊢ <;>
      exact ⟨h₁,h₂⟩
  · intro X hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (s.old.sources (ho hx))))
    · exact mem_union_left _ (mem_union_right _ (by simp [T.joint_inner (hs hx)]))

theorem flexible (hd : D.Flexible k b) (he : E.Flexible k c) (ho : old ⊆ D.src)
    (hs : S ⊆ T.joints) :
    (assembled D E V W P Q T F old S).Flexible k (b + chords k + 0 + (chords k + c)) := by
  intro e hv
  obtain ⟨A,J,hA⟩ := Unbalanced.front s.old hd (neg_le_neg s.small) s.left s.left_below.ne
    s.prev s.middle.incoming (hv.mono (subset_union_left.trans subset_union_left) (Subset.refl _))
    s.low s.front
  obtain ⟨B,K,hB⟩ := Unbalanced.rear s.blank he (neg_le_neg s.small) s.right s.right_below.ne
    (by rw [s.empty]; exact empty_subset _) s.middle.outgoing (hv.mono subset_union_right (Subset.refl _))
    s.high s.flat s.rear
  exact s.middle.realize hA hB s.spanL s.spanM s.spanR hv ho hs
end Assembly
end Unbalanced

-- Unbalanced.Step.Deck
namespace Unbalanced.Step
open Finset

structure Deck (ω L t : ℚ) (D : Picture) (W E : Finset Point) : Prop where
  pos : D.Position (ω/100) L
  near : ∀ X ∈ D.V, Tiny ω X ∨ OnH X
  touch : ∀ w ∈ D.F, ∃ X, Tiny ω X ∧ height X.x w = X.z
  small : ∀ X ∈ D.src, Tiny ω X
  inside : ∀ X ∈ D.src, D.A.x < X.x ∧ X.x < D.B.x
  west : Sites 1 (-ω) t W
  east : Sites 2 3 t E
  crosses : ∀ w ∈ D.F, Desc w →
    (∃ P ∈ W, height P.x w = P.z) ∧ (∃ Q ∈ E, height Q.x w = Q.z)
variable {ω L t : ℚ} {D : Picture} {W E : Finset Point} {P Q X : Point}
  {k b : ℕ} {w : Wire}

theorem source_interior {α : ℚ} (h : D.Position α L) (hb : D.Flexible k b) :
    ∀ X ∈ D.src, D.A.x < X.x ∧ X.x < D.B.x := by
  obtain ⟨ν,hv⟩ := h.view.exists
  obtain ⟨T,_,ht⟩ := hb _ hv
  intro X hx
  have hh := ht.fits.inner_inside (T.joint_inner (ht.joints (mem_image_of_mem _ hx)))
  rw [ht.start,ht.finish] at hh
  have hs := h.span.span X (h.sources hx)
  constructor
  · apply hs.1.lt_of_ne
    intro he
    have := h.span.inj h.span.left (h.sources hx) he
    exact (Tip.before_pt.mp hh.1).ne (congrArg (fun P => ((D.bend ν).p P).x) this)
  · apply hs.2.lt_of_ne
    intro he
    have := h.span.inj (h.sources hx) h.span.right he
    exact (Tip.after_pt.mp hh.2).ne (congrArg (fun P => ((D.bend ν).p P).x) this)

theorem Input.pad (h : Input ω L t D W E) (hk : 0 < k) (hb : D.Flexible k b) (hp : OnH P)
    (ht : D.B.x < P.x) :
    ∃ C, Deck ω L t C W E ∧ C.Flexible k (b + chords k) ∧ C.F = D.F ∧ C.src = D.src ∧
      C.A = D.A ∧ C.B = P := by
  obtain ⟨V,hV⟩ := Blank.make hk h.pos.finish hp ht
  have hl := Picture.link_gap h.pos hV
  let C := D.append (Blank.gap D.B P V)
  have hc : C.Position (ω/100) L := h.pos.append (hV.position h.pos.range) hl
  have hbuild : C.Flexible k (b + chords k) :=
    hb.append hV.flexible h.pos (hV.position h.pos.range) hl
  have hf : C.F = D.F := by simp [C,Picture.append,Blank.gap]
  have hs : C.src = D.src := by simp [C,Picture.append,Blank.gap]
  refine ⟨C,⟨hc,?_,?_,?_,source_interior hc hbuild,h.west,h.east,?_⟩,hbuild,hf,hs,rfl,rfl⟩
  · intro X hx
    exact (mem_union.mp hx).imp (h.near X) (hV.onH X)
  · intro w hw
    obtain ⟨X,hx,he⟩ := h.pos.contact _ (hf ▸ hw)
    exact ⟨X,h.near _ hx,he⟩
  · intro X hx
    exact h.near _ (h.pos.sources (hs ▸ hx))
  · rw [hf]
    exact h.crosses

theorem Deck.prepend (h : Deck ω L t D W E) (hk : 0 < k) (hb : D.Flexible k b)
    (hp : OnH P) (ht : P.x < D.A.x) :
    ∃ C, Deck ω L t C W E ∧ C.Flexible k (chords k + b) ∧ C.F = D.F ∧ C.src = D.src ∧
      C.A = P ∧ C.B = D.B := by
  obtain ⟨V,hV⟩ := Blank.make hk hp h.pos.start ht
  have hl := Picture.gap_link h.pos hV
  let C := (Blank.gap P D.A V).append D
  have hc : C.Position (ω/100) L := (hV.position h.pos.range).append h.pos hl
  have hbuild : C.Flexible k (chords k + b) :=
    hV.flexible.append hb (hV.position h.pos.range) h.pos hl
  have hf : C.F = D.F := by simp [C,Picture.append,Blank.gap]
  have hs : C.src = D.src := by simp [C,Picture.append,Blank.gap]
  refine ⟨C,⟨hc,?_,by rw [hf]; exact h.touch,by rw [hs]; exact h.small,
    source_interior hc hbuild,h.west,h.east,by rw [hf]; exact h.crosses⟩,hbuild,hf,hs,rfl,rfl⟩
  intro X hx
  rcases mem_union.mp hx with hx | hx
  · exact .inr (hV.onH _ hx)
  · exact h.near X hx

theorem Deck.upward (h : Deck ω L t D W E) (p : Parameters ω L t) (hw : w ∈ D.F)
    (hd : ¬Desc w) (hx : 4/5 ≤ X.x) (hz : X.z ≤ 2*X.x-1/4) : X.z < height X.x w := by
  obtain ⟨Y,hy,he⟩ := h.touch w hw
  have ht : 0 < X.x - Y.x := by linarith [abs_lt.mp hy.1,p.small]
  have hs := p.steep.trans ((h.pos.flight _ hw).high h.pos.range.small hd)
  have hm := mul_lt_mul_of_pos_right hs ht
  unfold height at he ⊢
  linarith [abs_lt.mp hy.1,abs_lt.mp hy.2,p.small]

theorem Deck.downward (h : Deck ω L t D W E) (p : Parameters ω L t) (hw : w ∈ D.F)
    (hd : Desc w) : (K ω).z < height (K ω).x w := by
  obtain ⟨Y,hy,he⟩ := h.touch w hw
  have hk := (K_region p.pos p.small).2
  have ht : 0 < (K ω).x - Y.x := by linarith [abs_lt.mp hy.1,p.small]
  have hs := (abs_lt.mp ((h.pos.flight _ hw).low p.steep hd)).1
  have hm := mul_lt_mul_of_pos_right hs ht
  have h₁ := mul_le_mul_of_nonneg_left hk.1 p.pos.le
  have h₂ := mul_le_mul_of_nonneg_left (show (K ω).x-Y.x ≤ 3 by
    linarith [abs_lt.mp hy.1,p.small]) p.pos.le
  have hz : (K ω).z = -2 * ω / 5 * (K ω).x := rfl
  unfold height at he ⊢
  linarith [abs_lt.mp hy.2,p.pos]
end Unbalanced.Step

-- Unbalanced.Step.Attachments
namespace Unbalanced.Step
open Finset

abbrev Departure (ω t : ℚ) (k : ℕ) (a : ℚ) (C P : Point) (V : Finset Point)
    (G : Finset Wire) :=
  Attached k a (-ω+3*t) (-ω+4*t) P C P V G

abbrev Arrival (t : ℚ) (k : ℕ) (a : ℚ) (Q C : Point) (V : Finset Point)
    (G : Finset Wire) :=
  Attached k a (3-4*t) (3-3*t) Q Q C V G

abbrev WestArc (ω t : ℚ) (k : ℕ) (W : Finset Point) (P Q : Point) (T : Chain) :=
  Segment k 1 (-ω) t (1+t/50) W P Q T
variable {ω L t a : ℚ} {k n : ℕ} {W V : Finset Point} {G : Finset Wire}
  {P Q C : Point} {w : Wire} {T : Chain}

theorem WestArc.start_below (h : WestArc ω t k W P Q T) (p : Parameters ω L t) : P.z < P.x := by
  linarith [h.start,abs_lt.mp h.close,p.tiny]

theorem WestArc.departure (h : WestArc ω t k W P Q T) (p : Parameters ω L t)
    (hk : 0 < k) (ha : a ≤ -ω) : ∃ C V G, Departure ω t k a C P V G :=
  Attached.leave hk (h.start_below p) (by linarith [p.pos]) (by linarith [p.tolerance])
    (by linarith [p.tolerance]) (by linarith [p.narrow,p.pos])

theorem WestArc.exit_west (h : WestArc ω t k W P Q T) (p : Parameters ω L t)
    (hd : Departure ω t k a C P V G) (hw : w ∈ G) : West ω w := by
  obtain ⟨he,hl,hr⟩ := hd.lines _ hw
  have hm : |w.slope| ≤ 2 := by rw [abs_le]; constructor <;> linarith [p.small,p.tiny,p.pos,p.tolerance]
  have hx : |1 - P.x| ≤ t := by rw [abs_le]; constructor <;> linarith [h.start,p.tolerance]
  have ht : |w.slope * (1-P.x)| ≤ 2*t := by rw [abs_mul]; exact mul_le_mul hm hx (abs_nonneg _) (by norm_num)
  have he' : height 1 w = P.z + w.slope * (1-P.x) := by unfold height at he ⊢; linarith
  rw [West,abs_lt,he']
  refine ⟨⟨by linarith [p.narrow,p.pos,p.tolerance],by linarith [p.narrow,p.pos]⟩,
    (abs_add_le _ _).trans_lt ?_⟩
  linarith [h.close,p.narrow,p.pos]

theorem WestArc.first_anchor (h : WestArc ω t k W P Q T) (p : Parameters ω L t)
    (hd : Departure ω t k a C P V G) : ω/4 < C.x ∧ C.x < 3/5 := by
  obtain ⟨hC,w,hw,hh⟩ := hd.root_left
  obtain ⟨h₁,h₂⟩ := h.exit_west p hd hw
  have hs := abs_lt.mp h₁
  have hz := abs_lt.mp h₂
  have hm : 0 < 1-C.x := by linarith [hd.panel.span.time,h.start,p.tolerance]
  have h₃ := mul_lt_mul_of_pos_right hs.1 hm
  have h₄ := mul_lt_mul_of_pos_right hs.2 hm
  unfold OnH at hC
  unfold height at hh hz
  have hx : 0 ≤ C.x := by
    by_contra! hn
    linarith [mul_neg_of_pos_of_neg p.pos hn,p.pos]
  have h₅ := mul_le_mul_of_nonneg_right p.small hx
  have h₆ := mul_le_mul_of_nonneg_right p.small hm.le
  constructor <;> linarith [p.pos,p.small]

theorem Departure.desc (p : Parameters ω L t) (hd : Departure ω t k a C P V G)
    (hw : w ∈ G) : Desc w := by
  unfold Desc
  linarith [(hd.lines _ hw).2.2,p.narrow,p.pos]

theorem Climb.short_end (h : Climb ω t (2+t/50) k n Q T) :
    |Q.z| < 41*t := by
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp h.height_end]

theorem Climb.end_below (h : Climb ω t (2+t/50) k n Q T) (p : Parameters ω L t) :
    Q.z < Q.x := by linarith [h.finish,abs_lt.mp (h.short_end),p.tiny,p.tolerance]

theorem Climb.arrival (h : Climb ω t (2+t/50) k n Q T) (p : Parameters ω L t)
    (hk : 0 < k) (ha : a ≤ 0) : ∃ C V G, Arrival t k a Q C V G :=
  Attached.returnToH hk (h.end_below p) ha (by linarith [p.tiny]) (by linarith [p.tolerance])

theorem Arrival.high (h : Arrival t k a Q C V G) (p : Parameters ω L t)
    (hw : w ∈ G) : L < w.slope := by
  linarith [(h.lines _ hw).2.1,p.margin,p.tolerance]

theorem Climb.entry_east (h : Climb ω t (2+t/50) k n Q T) (p : Parameters ω L t)
    (hr : Arrival t k a Q C V G) (hw : w ∈ G) : East ω w := by
  obtain ⟨he,hl,hu⟩ := hr.lines _ hw
  have hm : |w.slope| ≤ 4 := by rw [abs_le]; constructor <;> linarith [p.tiny,p.tolerance]
  have hx : |2 - Q.x| ≤ t := by rw [abs_le]; constructor <;> linarith [h.finish,p.tolerance]
  have ht : |w.slope * (2-Q.x)| ≤ 4*t := by rw [abs_mul]; exact mul_le_mul hm hx (abs_nonneg _) (by norm_num)
  have he' : height 2 w = Q.z + w.slope * (2-Q.x) := by unfold height at he ⊢; linarith
  rw [East,abs_lt,he']
  refine ⟨⟨by linarith [p.tiny],by linarith [p.tolerance]⟩,(abs_add_le _ _).trans_lt ?_⟩
  linarith [h.short_end,p.narrow,p.pos]
end Unbalanced.Step

-- Unbalanced.Step.Route
namespace Unbalanced.Step
open Finset

def demand (ω : ℚ) (A R : Chain) (G H : Finset Wire) :=
  A.lines ∪ G ∪ nonentries (K ω) R.lines ∪ H

structure Route (k M n : ℕ) (ω L t a y : ℚ) (D : Picture)
    (W E V : Finset Point) (G H : Finset Wire) (P X Q : Point)
    (A T R : Chain) (S : Finset Point) : Prop where
  param : Parameters ω L t
  deck : Deck ω L t D W E
  west : WestArc ω t k W P X A
  depart : Departure ω t k a D.B P V G
  climb : Climb ω t y k n Q R
  ends : y ≤ 5
  sites : E ⊆ R.joints
  down : Descent ω k M D X (demand ω A R G H) T S

def traverse (ω : ℚ) (X : Point) (A T R : Chain) :=
  Chain.cat A X (Chain.cat T (K ω) R)
variable {ω L t a y : ℚ} {D : Picture} {W E V S : Finset Point} {G H : Finset Wire}
  {P X Q : Point} {A T R : Chain} {k M n : ℕ} {u w : Wire}

theorem demand_card (ω : ℚ) (A : Chain) (G H : Finset Wire)
    (hr : Climb ω t y k n Q R) :
    (demand ω A R G H).card ≤ A.lines.card + G.card + (R.lines.card-k) + H.card := by
  have he := hr.arc.nonentry_card
  have hb : (nonentries (K ω) R.lines).card = R.lines.card-k := by omega
  rw [← hb]
  exact (card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)

theorem route (p : Parameters ω L t) (hd : Deck ω L t D W E)
    (ha : WestArc ω t k W P X A) (hg : Departure ω t k a D.B P V G)
    (hr : Climb ω t y k n Q R) (hy : y ≤ 5) (he : E ⊆ R.joints)
    (hH : ∀ w ∈ H, East ω w) (hk : 3 ≤ k) (hm : 0 < M)
    (hf : (demand ω A R G H).card ≤ M) (hs : J k-k+M*g k ≤ D.src.card) :
    ∃ T S, Route k M n ω L t a y D W E V G H P X Q A T R S := by
  have hw (w) (hw : w ∈ demand ω A R G H) : (West ω w ∧ X.z ≤ height X.x w) ∨ East ω w := by
    rcases mem_union.mp hw with hw | hw
    · rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · have hh := (ha.arc.curved.tip_signs ha.arc.widths hw).2
          rw [ha.arc.finish] at hh
          exact .inl ⟨ha.west p hw,hh⟩
        · obtain ⟨hh,hl,_⟩ := hg.lines w hw
          have hgt (v) (hv : v ∈ A.lines) : v.slope < w.slope := by
            linarith [(ha.arc.slopes v hv).2,p.tolerance]
          have hx := (ha.arc.fits.clear_from_left (w := w) (d := .upper)
            (by simp [ha.arc.start,hh]) hgt).2
          rw [ha.arc.finish] at hx
          exact .inl ⟨ha.exit_west p hg hw,hx.le⟩
      · exact .inr (hr.other _ hw)
    · exact .inr (hH _ hw)
  obtain ⟨T,S,ht⟩ := lower_of_sources hd.pos hd.small p hk hm hf hs (ha.nearW p) hw
  exact ⟨T,S,p,hd,ha,hg,hr,hy,he,ht⟩
namespace Route
variable (s : Route k M n ω L t a y D W E V G H P X Q A T R S)
include s

theorem start : (traverse ω X A T R).start = .pt P := s.west.arc.start

theorem finish : (traverse ω X A T R).finish = .pt Q := s.climb.arc.finish

theorem first : (traverse ω X A T R).first.d = .upper := s.west.arc.curved.first_bend

theorem last : (traverse ω X A T R).last.d = .upper := s.climb.arc.curved.last_bend

theorem new_sites : S ⊆ (traverse ω X A T R).joints :=
  fun _ hx => mem_insert_of_mem (mem_union_right _
    (mem_insert_of_mem (mem_union_left _ (s.down.sites hx))))

theorem west_slopes (hw : w ∈ A.lines) :
    -11*ω/10 < w.slope ∧ w.slope < -9*ω/10 := by
  obtain ⟨hl,hr⟩ := s.west.arc.slopes w hw
  constructor <;> linarith [s.param.narrow,s.param.pos]

theorem climb_slopes (hw : w ∈ R.lines) : L < w.slope :=
  (show L < 3-2*t by linarith [s.param.margin,s.param.tolerance]).trans (s.climb.arc.slopes w hw).1

theorem right_order (hu : u ∈ T.lines) (hw : w ∈ R.lines) : u.slope < w.slope := by
  linarith [(s.down.slopes hu).2, s.climb_slopes hw,s.param.pos,s.param.steep]

theorem left_order (hu : u ∈ T.lines) (hh : height X.x u = X.z) (hw : w ∈ A.lines) :
    u.slope < w.slope := by
  linarith [(s.down.entries u hu hh).2,(s.west_slopes hw).1,s.param.pos]

theorem target_order (hu : u ∈ T.lines) (hh : height X.x u ≠ X.z) (hw : w ∈ A.lines) :
    w.slope < u.slope := by
  linarith [(s.down.other u hu hh).1,(s.west_slopes hw).2,s.param.pos]

theorem depart_order (hu : u ∈ G) (hw : w ∈ A.lines) : w.slope < u.slope := by
  linarith [(s.depart.lines _ hu).2.1,(s.west.arc.slopes _ hw).2,s.param.tolerance]

theorem fits : (traverse ω X A T R).Fits k := by
  refine ⟨s.west.arc.fits,⟨s.down.fits,s.climb.arc.fits,s.down.finish,s.climb.arc.start,
    fun _ => s.climb.arc.first_width,?_⟩,s.west.arc.finish,s.down.start,fun _ => s.down.first,?_⟩
  · intro l hl _ r hr _
    rw [s.down.curved.last_bend]
    exact neg_lt_neg (s.right_order (T.last_subset hl) (R.first_subset hr))
  · intro l hl _ r hr hh
    rw [s.west.arc.curved.last_bend]
    exact s.left_order (T.first_subset hr) hh (A.last_subset hl)

theorem ends_time : 15/8 < Q.x ∧ Q.x ≤ 5 := by
  have ht := s.climb.arc.time
  have hh := (K_region s.param.pos s.param.small).2.1
  exact ⟨by linarith,s.climb.finish.le.trans s.ends⟩
end Route
end Unbalanced.Step

-- Unbalanced.Step.Central
namespace Unbalanced.Step
open Finset

structure Checked (ω : ℚ) (P X Q : Point) (A T R : Chain) (G H : Finset Wire) (w : Wire) : Prop where
  admits : (traverse ω X A T R).Admits w
  left : height P.x w = P.z → w ∈ G ∨ w ∈ A.first.T.lines
  right : height Q.x w = Q.z → w ∈ H ∨ w ∈ R.last.T.lines
namespace Route
variable {ω L t a y : ℚ} {D : Picture} {W E V S : Finset Point} {G H : Finset Wire}
  {P X Q : Point} {A T R : Chain} {k M n : ℕ} {u w : Wire}
  (s : Route k M n ω L t a y D W E V G H P X Q A T R S)
include s

theorem first_weak (hw : w ∈ A.lines) : P.z ≤ height P.x w ∧ X.z ≤ height X.x w := by
  have hh := s.west.arc.curved.tip_signs s.west.arc.widths hw
  rw [s.west.arc.start,s.west.arc.finish] at hh
  exact hh

theorem last_weak (hw : w ∈ R.lines) : (K ω).z ≤ height (K ω).x w ∧ Q.z ≤ height Q.x w := by
  have hh := s.climb.arc.curved.tip_signs s.climb.arc.widths hw
  rw [s.climb.arc.start,s.climb.arc.finish] at hh
  exact hh

theorem west_K (hw : West ω w) : height (K ω).x w < (K ω).z := by
  rcases hw.pending s.param.pos s.param.small with hh | hh
  · exact hh.2.2
  · have := hh.1
    dsimp only [strip] at this
    linarith [abs_lt.mp hw.1,s.param.pos]

theorem east_X (hw : East ω w) : height X.x w < X.z := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hw.1
  have h₁ := (abs_lt.mp hw.2).2
  have h₂ := (abs_lt.mp (s.west.nearW s.param).2).1
  have hm := mul_lt_mul_of_pos_right hl (show 0 < 2-X.x by linarith [s.west.finish,s.param.tiny])
  unfold height at h₁ ⊢
  linarith [s.west.finish,s.param.tiny,s.param.small]

theorem below_right (hh : height (K ω).x w ≤ (K ω).z)
    (hs : ∀ v ∈ R.lines, w.slope < v.slope) :
    R.Admits w ∧ height Q.x w < Q.z := by
  have h := s.climb.arc.fits.clear_from_left (d := .lower) (w := w)
    (by rw [s.climb.arc.start]; exact neg_le_neg hh) (fun v hv => neg_lt_neg (hs v hv))
  rw [s.climb.arc.finish] at h
  exact ⟨h.1.admits s.climb.arc.fits,neg_lt_neg_iff.mp h.2⟩

theorem below_left (hh : height X.x w ≤ X.z) (hs : ∀ v ∈ A.lines, v.slope < w.slope) :
    A.Admits w ∧ height P.x w < P.z := by
  have h := s.west.arc.fits.clear_from_right (d := .lower) (w := w)
    (by rw [s.west.arc.finish]; exact neg_le_neg hh) (fun v hv => neg_lt_neg (hs v hv))
  rw [s.west.arc.start] at h
  exact ⟨h.1.admits s.west.arc.fits,neg_lt_neg_iff.mp h.2⟩

theorem west_end (hw : w ∈ A.lines ∨ w ∈ G) :
    A.Admits w ∧ (height X.x w = X.z → w ∈ A.last.T.lines) ∧
    (height P.x w = P.z → w ∈ G ∨ w ∈ A.first.T.lines) := by
  rcases hw with hw | hw
  · have he := s.west.arc.curved.extreme s.west.arc.widths hw
    rw [s.west.arc.start,s.west.arc.finish] at he
    exact ⟨s.west.arc.curved.admits s.west.arc.widths hw,he.2,fun hh => .inr (he.1 hh)⟩
  · have he := (s.depart.lines _ hw).1
    have hc := s.west.arc.fits.clear_from_left (d := .upper) (w := w)
      (by simp [s.west.arc.start,he]) fun _ hv => s.depart_order hw hv
    rw [s.west.arc.finish] at hc
    exact ⟨hc.1.admits s.west.arc.fits,fun hh => (hc.2.ne hh.symm).elim,fun _ => .inl hw⟩

theorem check_west (hw : w ∈ A.lines ∨ w ∈ G) :
    Checked ω P X Q A T R G H w ∧ height Q.x w < Q.z := by
  have hwest := hw.elim (fun h => s.west.west s.param h)
    (fun h => s.west.exit_west s.param s.depart h)
  have hk := s.west_K hwest
  have ht := s.down.admits w (mem_union_left _ (mem_union_left _ (mem_union.mpr hw)))
  obtain ⟨hr,hq⟩ := s.below_right hk.le fun v hv =>
    by linarith [abs_lt.mp hwest.1,s.climb_slopes hv,s.param.pos,s.param.steep]
  obtain ⟨ha,hx,hp⟩ := s.west_end hw
  exact ⟨⟨⟨ha,⟨ht,hr,fun hh => (hk.ne hh).elim⟩,fun hh hn => (hn (hx hh)).elim⟩,
    hp,fun hh => (hq.ne hh).elim⟩,hq⟩

theorem down_weak (hw : w ∈ T.lines) : height X.x w ≤ X.z ∧ height (K ω).x w ≤ (K ω).z := by
  have hh := s.down.curved.tip_signs s.down.widths hw
  rw [s.down.start,s.down.finish] at hh
  exact ⟨neg_le_neg_iff.mp hh.1,neg_le_neg_iff.mp hh.2⟩

theorem down_left (hw : w ∈ T.lines) :
    A.Admits w ∧ (height X.x w = X.z → P.z < height P.x w) ∧
      (height X.x w ≠ X.z → height P.x w < P.z) := by
  by_cases hh : height X.x w = X.z
  · have h := s.west.arc.fits.clear_from_right (d := .upper) (w := w)
      (by simp [s.west.arc.finish,hh]) fun _ hv => s.left_order hw hh hv
    rw [s.west.arc.start] at h
    exact ⟨h.1.admits s.west.arc.fits,fun _ => h.2,fun hn => (hn hh).elim⟩
  · have h := s.below_left (s.down_weak hw).1 fun _ hv => s.target_order hw hh hv
    exact ⟨h.1,fun he => (hh he).elim,fun _ => h.2⟩

theorem check_down (hw : w ∈ T.lines) :
    Checked ω P X Q A T R G H w ∧ height Q.x w < Q.z := by
  obtain ⟨ha,hg,hl⟩ := s.down_left hw
  obtain ⟨hr,hq⟩ := s.below_right (s.down_weak hw).2 (fun _ hv => s.right_order hw hv)
  have he := s.down.curved.extreme s.down.widths hw
  rw [s.down.start,s.down.finish] at he
  refine ⟨⟨⟨ha,⟨s.down.curved.admits s.down.widths hw,hr,fun hh hn => (hn (he.2 hh)).elim⟩,
    fun hh _ hn => (hn (he.1 hh)).elim⟩,?_,fun hh => (hq.ne hh).elim⟩,hq⟩
  intro hh
  by_cases hn : height X.x w = X.z
  · exact ((hg hn).ne hh.symm).elim
  · exact ((hl hn).ne hh).elim

theorem east_early (hw : East ω w) : A.Admits w ∧ height P.x w < P.z :=
  s.below_left (s.east_X hw).le fun v hv =>
    by linarith [(s.west_slopes hv).2,abs_lt.mp hw.1,s.param.pos]

theorem check_climb (hw : w ∈ R.lines) :
    Checked ω P X Q A T R G H w ∧ height P.x w < P.z := by
  have hr := s.climb.arc.curved.admits s.climb.arc.widths hw
  have he := s.climb.arc.curved.extreme s.climb.arc.widths hw
  rw [s.climb.arc.start,s.climb.arc.finish] at he
  have h : T.Admits w ∧ height X.x w < X.z := by
    by_cases hh : height (K ω).x w = (K ω).z
    · have ht := s.down.fits.clear_from_right (d := .lower) (w := w)
        (by simp [s.down.finish,hh]) fun _ hu => neg_lt_neg (s.right_order hu hw)
      rw [s.down.start] at ht
      exact ⟨ht.1.admits s.down.fits,neg_lt_neg_iff.mp ht.2⟩
    · have hn : w ∈ nonentries (K ω) R.lines := mem_filter.mpr ⟨hw,hh⟩
      exact ⟨s.down.admits _ (mem_union_left _ (mem_union_right _ hn)),s.east_X (s.climb.other _ hn)⟩
  obtain ⟨ha,hp⟩ := s.below_left h.2.le fun v hv =>
    by linarith [(s.west_slopes hv).2,s.climb_slopes hw,s.param.steep,s.param.pos]
  exact ⟨⟨⟨ha,⟨h.1,hr,fun hh _ hn => (hn (he.1 hh)).elim⟩,fun hh => (h.2.ne hh).elim⟩,
    fun hh => (hp.ne hh).elim,fun hh => .inr (he.2 hh)⟩,hp⟩
end Route
end Unbalanced.Step

-- Unbalanced.Step.Crossings
namespace Unbalanced.Step.Route
open Finset
variable {ω L t a y : ℚ} {D : Picture} {W E V S : Finset Point} {G H : Finset Wire}
  {P X Q : Point} {A T R : Chain} {k M n : ℕ} {u w : Wire}
  (s : Route k M n ω L t a y D W E V G H P X Q A T R S)
include s

theorem first_bounds : 4/5 ≤ P.x ∧ P.z ≤ 2*P.x-1/4 := by
  constructor <;> linarith [s.west.start,abs_lt.mp s.west.close,s.param.tiny]

theorem turn_bounds : 4/5 ≤ X.x ∧ X.z ≤ 2*X.x-1/4 := by
  have hh := s.west.nearW s.param
  constructor <;> linarith [abs_lt.mp hh.1,abs_lt.mp hh.2,s.param.small]

theorem end_bounds : Q.z ≤ 2*Q.x-1/4 := by
  linarith [s.climb.finish,s.ends,abs_lt.mp s.climb.height_end,s.param.tiny]

theorem climb_bounds (Y) (hy : Y ∈ closedVerts (K ω) Q R.inner) :
    4/5 ≤ Y.x ∧ Y.z ≤ 2*Y.x-1/4 := by
  have hs := s.climb.arc.span.span _ hy
  have hh := (K_region s.param.pos s.param.small).2.1
  have h := s.climb.arc.fits.clear_from_right (d := .upper) (w := through Q 2)
    (by simp [s.climb.arc.finish]) fun _ hv => s.param.steep.trans (s.climb_slopes hv)
  have he : Y.z ≤ height Y.x (through Q 2) := by
    rcases mem_closedVerts.mp hy with rfl | rfl | hy
    · rw [s.climb.arc.start] at h; exact h.2.le
    · simp
    · exact (h.1.2.2 _ hy).le
  rw [height_through] at he
  exact ⟨by linarith,by linarith [s.end_bounds]⟩

theorem west_bounds (Y) (hy : Y ∈ closedVerts P X A.inner) :
    4/5 ≤ Y.x ∧ Y.z ≤ 2*Y.x-1/4 := by
  have ht := (s.west.arc.span.span _ hy).1
  have hh := (s.west.arc.band hy).2
  have hs : -ω+2*t < 0 := by linarith [s.param.narrow,s.param.pos]
  have hm := mul_nonpos_of_nonpos_of_nonneg hs.le (sub_nonneg.mpr ht)
  constructor <;> linarith [s.first_bounds.1,s.first_bounds.2]

theorem across_lower (h₁ : X.z < height X.x w) (h₂ : (K ω).z < height (K ω).x w) :
    T.Admits w :=
  (s.down.curved.clear_of_lower s.down.widths (w := w)
    (by rw [s.down.start]; exact h₁.le) (by rw [s.down.finish]; exact h₂.le)).admits s.down.fits

theorem check_desc (hw : w ∈ D.F) (hd : Desc w) :
    Checked ω P X Q A T R G H w ∧ height P.x w < P.z ∧ height Q.x w < Q.z := by
  obtain ⟨⟨Y,hy,h₁⟩,Z,hz,h₂⟩ := s.deck.crosses _ hw hd
  have hm := abs_lt.mp ((s.deck.pos.flight w hw).low s.param.steep hd)
  have ha := s.west.arc.fits.crossing (d := .upper) (s.west.joints hy) h₁
    (fun v hv => show v.slope < w.slope by linarith [(s.west_slopes hv).2,s.param.pos])
  have hr := s.climb.arc.fits.crossing (d := .lower) (s.sites hz) h₂
    (fun v hv => neg_lt_neg (by linarith [s.climb_slopes hv,s.param.steep,s.param.small]))
  rw [s.west.arc.start,s.west.arc.finish] at ha
  rw [s.climb.arc.start,s.climb.arc.finish] at hr
  have hp : height P.x w < P.z := ha.2.1
  have hx : X.z < height X.x w := ha.2.2
  have hk : (K ω).z < height (K ω).x w := neg_lt_neg_iff.mp hr.2.1
  have hq : height Q.x w < Q.z := neg_lt_neg_iff.mp hr.2.2
  exact ⟨⟨⟨ha.1,⟨s.across_lower hx hk,hr.1,fun hh => (hk.ne hh.symm).elim⟩,
    fun hh => (hx.ne hh.symm).elim⟩,fun hh => (hp.ne hh).elim,fun hh => (hq.ne hh).elim⟩,hp,hq⟩

theorem check_asc (hw : w ∈ D.F) (hd : ¬Desc w) :
    Checked ω P X Q A T R G H w ∧ P.z < height P.x w ∧ Q.z < height Q.x w := by
  have hu (Y : Point) (hy : 4/5 ≤ Y.x ∧ Y.z ≤ 2*Y.x-1/4) :=
    s.deck.upward s.param hw hd hy.1 hy.2
  have hp := hu _ s.first_bounds
  have hx := hu _ s.turn_bounds
  have hr (Y) (hy : Y ∈ closedVerts (K ω) Q R.inner) := hu _ (s.climb_bounds Y hy)
  have hk := hr _ s.climb.arc.span.left
  have hq := hr _ s.climb.arc.span.right
  have hA : A.Clears .upper w :=
    ⟨by rw [s.west.arc.start]; exact hp.le,by rw [s.west.arc.finish]; exact hx.le,
      fun Y hy => hu Y (s.west_bounds Y (by simp [hy]))⟩
  have hR : R.Clears .upper w :=
    ⟨by rw [s.climb.arc.start]; exact hk.le,by rw [s.climb.arc.finish]; exact hq.le,
      fun Y hy => hr Y (by simp [hy])⟩
  exact ⟨⟨⟨hA.admits s.west.arc.fits,⟨s.across_lower hx hk,hR.admits s.climb.arc.fits,
    fun hh => (hk.ne hh.symm).elim⟩,fun hh => (hx.ne hh.symm).elim⟩,
    fun hh => (hp.ne hh.symm).elim,fun hh => (hq.ne hh.symm).elim⟩,hp,hq⟩

theorem check_return (hw : w ∈ H) (he : East ω w) (hh : Q.z ≤ height Q.x w)
    (hs : ∀ v ∈ R.lines, w.slope < v.slope) :
    Checked ω P X Q A T R G H w ∧ height P.x w < P.z := by
  have hr := s.climb.arc.fits.clear_from_right (d := .upper) (w := w)
    (by rw [s.climb.arc.finish]; exact hh) hs
  rw [s.climb.arc.start] at hr
  have hk : (K ω).z < height (K ω).x w := hr.2
  have ht := s.down.admits _ (mem_union_right _ hw)
  obtain ⟨ha,hp⟩ := s.east_early he
  exact ⟨⟨⟨ha,⟨ht,hr.1.admits s.climb.arc.fits,fun h => (hk.ne h.symm).elim⟩,
    fun h => ((s.east_X he).ne h).elim⟩,fun h => (hp.ne h).elim,fun _ => .inl hw⟩,hp⟩

theorem check_extra (hs : 9/10 < w.slope) (hs' : w.slope ≤ 3/2)
    (hp : P.z < height P.x w) (hj : ∃ Y ∈ R.joints, height Y.x w = Y.z) :
    (traverse ω X A T R).Admits w ∧ height Q.x w < Q.z := by
  have ha := s.west.arc.fits.clear_from_left (d := .upper) (w := w)
    (by rw [s.west.arc.start]; exact hp.le)
    (fun v hv => show v.slope < w.slope by linarith [(s.west_slopes hv).2,s.param.pos])
  rw [s.west.arc.finish] at ha
  obtain ⟨Y,hy,hh⟩ := hj
  have hr := s.climb.arc.fits.crossing (d := .lower) hy hh
    (fun v hv => neg_lt_neg (by linarith [s.climb_slopes hv,s.param.steep]))
  rw [s.climb.arc.start,s.climb.arc.finish] at hr
  have hx : X.z < height X.x w := ha.2
  have hk : (K ω).z < height (K ω).x w := neg_lt_neg_iff.mp hr.2.1
  exact ⟨⟨ha.1.admits s.west.arc.fits,⟨s.across_lower hx hk,hr.1,fun he =>
    (hk.ne he.symm).elim⟩,fun he => (hx.ne he.symm).elim⟩,neg_lt_neg_iff.mp hr.2.2⟩
end Unbalanced.Step.Route

-- Unbalanced.Step.Before
namespace Unbalanced.Step
open Finset

structure Before (D : Picture) (ω : ℚ) (P X : Point) (V : Finset Point)
    (G : Finset Wire) (T : Chain) (w : Wire) : Prop where
  front : FrontPass D (ω/100) P V G w
  starts : Starts D.A w
  hit : ∀ Y ∈ D.V, height Y.x w = Y.z →
    w ∈ D.F ∨ (w ∈ G ∧ Y = D.B) ∨ w ∈ nonentries X T.lines
namespace Route
variable {ω L t a y : ℚ} {D : Picture} {W E V S : Finset Point} {G H : Finset Wire}
  {P X Q : Point} {A T R : Chain} {k M n : ℕ} {u w : Wire}
  (s : Route k M n ω L t a y D W E V G H P X Q A T R S)
include s

theorem first_h : OnH D.B := s.deck.pos.finish

theorem at_start (hw : w ∈ D.F) : Starts D.A w := by
  have hh := s.deck.pos.flanks _ hw
  by_cases hd : Desc w <;> simp only [Flanks,Starts,hd,↓reduceIte] at hh ⊢ <;> exact hh.1

theorem bridge_below (hd : Desc w) (hp : height P.x w < P.z)
    (hh : height D.B.x w < D.B.z) : Passes .lower V P w := by
  refine ⟨neg_le_neg hp.le,?_⟩
  intro Y hy hn
  have hz : Y.z = Y.x := s.depart.onH Y hy hn
  have he : D.B.z = D.B.x := s.first_h
  have ht := (s.depart.panel.span.span _ hy).1
  apply neg_lt_neg
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hd)) (sub_nonneg.mpr ht)]

theorem before_old (hw : w ∈ D.F) : Before D ω P X V G T w := by
  refine ⟨.inr ⟨.fixed hw,?_⟩,s.at_start hw,fun _ _ _ => .inl hw⟩
  have hh := s.deck.pos.flanks _ hw
  by_cases hd : Desc w
  · simp only [Flanks,hd,↓reduceIte] at hh
    exact ⟨.lower,s.bridge_below hd (s.check_desc hw hd).2.1 hh.2⟩
  · simp only [Flanks,hd,↓reduceIte] at hh
    refine ⟨.upper,(s.check_asc hw hd).2.1.le,?_⟩
    intro Y hy hn
    have hz : Y.z = Y.x := s.depart.onH Y hy hn
    have he : D.B.z = D.B.x := s.first_h
    have ht := (s.depart.panel.span.span _ hy).1
    change Y.z < height Y.x w
    unfold height at *
    linarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hd)) (sub_nonneg.mpr ht)]

theorem before_depart (hw : w ∈ G) : Before D ω P X V G T w := by
  have hd := Departure.desc s.param s.depart hw
  have hp := (s.depart.tips _ hw).1
  have hh (Y) (hy : Y ∈ D.V) (ht : Y.x < D.B.x) :=
    before_diagonal hd ht (s.deck.pos.under _ hy) s.first_h hp
  refine ⟨.inl hw,?_,?_⟩
  · simp only [Starts,hd,↓reduceIte]
    exact hh _ s.deck.pos.span.left s.deck.pos.span.time
  · intro Y hy he
    rcases (s.deck.pos.span.span Y hy).2.eq_or_lt with ht | ht
    · exact .inr (.inl ⟨hw,s.deck.pos.span.inj hy s.deck.pos.span.right ht⟩)
    · exact ((hh _ hy ht).ne he.symm).elim

theorem before_above (hs : w.slope ≤ -ω+3*t) (hp : P.z ≤ height P.x w) :
    Before D ω P X V G T w := by
  have hd : Desc w := by unfold Desc; linarith [s.param.narrow,s.param.pos]
  have hb := s.depart.above_left hp hs
  have ha : D.B.z < height D.B.x w :=
    hb.2 _ s.depart.panel.span.left (fun h => s.depart.panel.span.time.ne (congrArg Point.x h))
  have hh (Y) (hy : Y ∈ D.V) : Y.z < height Y.x w := by
    rcases (s.deck.pos.span.span Y hy).2.eq_or_lt with ht | ht
    · rwa [s.deck.pos.span.inj hy s.deck.pos.span.right ht]
    exact before_diagonal hd ht (s.deck.pos.under _ hy) s.first_h ha.le
  exact ⟨.inr ⟨.side .upper hh, .upper,hb⟩,by simp [Starts,hd,hh _ s.deck.pos.span.left],
    fun _ hy he => ((hh _ hy).ne he.symm).elim⟩

theorem before_west (hw : w ∈ A.lines) : Before D ω P X V G T w :=
  s.before_above (by linarith [(s.west.arc.slopes _ hw).2,s.param.tolerance]) (s.first_weak hw).1

theorem before_below (hs : 2 < w.slope) (hp : height P.x w < P.z) :
    Before D ω P X V G T w := by
  have hd : ¬Desc w := not_lt.mpr (by linarith : 1 ≤ w.slope)
  have hc : P.z < P.x := s.west.start_below s.param
  have hb := s.depart.below_left hp hd hc.le
  have hh (Y) (hy : Y ∈ D.V) : height Y.x w < Y.z := by
    have ht := (s.deck.pos.span.span _ hy).2.trans_lt s.depart.panel.span.time
    have hm := mul_lt_mul_of_pos_right hs (sub_pos.mpr ht)
    unfold height at hp ⊢
    rcases s.deck.near Y hy with h | h
    · linarith [s.first_bounds.1,s.first_bounds.2,abs_lt.mp h.1,abs_lt.mp h.2,s.param.small]
    · unfold OnH at h; linarith
  exact ⟨.inr ⟨.side .lower (fun _ hy => neg_lt_neg (hh _ hy)),.lower,hb⟩,
    by simp [Starts,hd,hh _ s.deck.pos.span.left],fun _ hy he => ((hh _ hy).ne he).elim⟩

theorem before_climb (hw : w ∈ R.lines) : Before D ω P X V G T w :=
  s.before_below (s.param.steep.trans (s.climb_slopes hw)) (s.check_climb hw).2

theorem before_down (hw : w ∈ T.lines) : Before D ω P X V G T w := by
  by_cases he : height X.x w = X.z
  · exact s.before_above (by linarith [(s.down.entries _ hw he).2,s.param.tolerance,s.param.pos])
      ((s.down_left hw).2.1 he).le
  obtain ⟨_,hs,Y,hy,hh⟩ := s.down.other _ hw he
  have hl : w.slope < -(ω/100) := by linarith [s.param.pos]
  have hd : Desc w := by unfold Desc; linarith [s.param.pos]
  have hp := s.deck.pos
  have hr := s.deck.inside Y hy
  have hm := hp.sources hy
  have ha := hp.span.rise _ hp.span.left _ hm hr.1
  have hb := hp.span.rise _ hm _ hp.span.right hr.2
  have h₁ : D.A.z < height D.A.x w := by
    have h := (lt_secant_iff hr.1).mp (hl.trans ha)
    rwa [through_eq hh] at h
  have h₂ : height D.B.x w < D.B.z := by
    have h := (secant_gt hr.2).mp (hl.trans hb)
    unfold height at *
    linarith
  exact ⟨.inr ⟨.target hl ⟨Y,hy,hh⟩,.lower,s.bridge_below hd ((s.down_left hw).2.2 he) h₂⟩,
    by simp [Starts,hd,h₁],fun _ _ _ => .inr (.inr (mem_filter.mpr ⟨hw,he⟩))⟩
end Route
end Unbalanced.Step

-- Unbalanced.Step.Groups
namespace Unbalanced.Step
open Finset

def family (D : Picture) (G H : Finset Wire) (A T R : Chain) :=
  D.F ∪ G ∪ (A.lines ∪ (T.lines ∪ R.lines)) ∪ H
variable {D : Picture} {G H : Finset Wire} {A T R : Chain} {w : Wire}

theorem mem_family :
    w ∈ family D G H A T R ↔ w ∈ D.F ∨ w ∈ G ∨ w ∈ A.lines ∨ w ∈ T.lines ∨ w ∈ R.lines ∨ w ∈ H := by
  simp only [family,mem_union]
  tauto
namespace Route
variable {ω L t a y : ℚ} {D : Picture} {W E V S : Finset Point} {G H : Finset Wire}
  {P X Q : Point} {A T R : Chain} {k M n : ℕ} {u w : Wire}
  (s : Route k M n ω L t a y D W E V G H P X Q A T R S)
include s

theorem check_all (hr : ∀ w ∈ H, East ω w ∧ Q.z ≤ height Q.x w ∧
    ∀ v ∈ R.lines, w.slope < v.slope)
    (hw : w ∈ family D G H A T R) : Checked ω P X Q A T R G H w := by
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · by_cases hd : Desc w
    · exact (s.check_desc hm hd).1
    · exact (s.check_asc hm hd).1
  · exact (s.check_west (.inr hm)).1
  · exact (s.check_west (.inl hm)).1
  · exact (s.check_down hm).1
  · exact (s.check_climb hm).1
  · obtain ⟨he,hq,hl⟩ := hr w hm
    exact (s.check_return hm he hq hl).1

theorem middle (hr : ∀ w ∈ H, East ω w ∧ Q.z ≤ height Q.x w ∧
    ∀ v ∈ R.lines, w.slope < v.slope) :
    Middle k P Q G H (family D G H A T R) (traverse ω X A T R) := by
  refine ⟨s.fits,s.start,s.finish,s.first,s.last,subset_union_right.trans subset_union_left,
    (subset_union_right.trans subset_union_left).trans subset_union_left,subset_union_right,
    ?_,?_,fun _ hw => (s.check_all hr hw).left,fun _ hw => (s.check_all hr hw).right,
    fun _ hw => (s.check_all hr hw).admits⟩
  · exact fun _ hw _ hu => s.depart_order hw (A.first_subset hu)
  · exact fun _ hw _ hu => (hr _ hw).2.2 _ (R.last_subset hu)

theorem before_all (hr : ∀ w ∈ H, East ω w)
    (hw : w ∈ family D G H A T R) : Before D ω P X V G T w := by
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · exact s.before_old hm
  · exact s.before_depart hm
  · exact s.before_west hm
  · exact s.before_down hm
  · exact s.before_climb hm
  · exact s.before_below (by linarith [abs_lt.mp (hr _ hm).1]) (s.east_early (hr _ hm)).2

theorem anchors (hr : ∀ w ∈ H, East ω w) (hoff : D.F = ∅ ∨ ∀ Y ∈ D.src, ¬OnH Y)
    (Y) (hy : Y ∈ D.V) (hd : OnH Y) (u) (hu : u ∈ family D G H A T R) (h₁ : height Y.x u = Y.z)
    (w) (hw : w ∈ family D G H A T R) (h₂ : height Y.x w = Y.z) : u = w := by
  have uniquetarget (v) (hv : v ∈ nonentries X T.lines) (hh : height Y.x v = Y.z) : Y ∈ D.src := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hv
    obtain ⟨_,hs,Z,hz,hz'⟩ := s.down.other _ hm hn
    have he := unique_hit s.deck.pos hy (s.deck.pos.sources hz)
      (by linarith [s.param.pos] : v.slope ≤ -ω/100) hh hz'
    exact he.symm ▸ hz
  have hns : D.B ∉ D.src := fun hm => (s.deck.inside _ hm).2.false
  have hno (v) (hv : v ∈ D.F) (hs : Y ∈ D.src) : False :=
    hoff.elim (fun h => notMem_empty _ (h ▸ hv)) fun h => h _ hs hd
  rcases (s.before_all hr hu).hit _ hy h₁ with ha | ⟨ha,rfl⟩ | ha
  · rcases (s.before_all hr hw).hit _ hy h₂ with hb | ⟨hb,rfl⟩ | hb
    · exact s.deck.pos.anchor Y hy hd u ha h₁ w hb h₂
    · exact ((s.deck.pos.free u ha).2 h₁).elim
    · exact (hno _ ha (uniquetarget _ hb h₂)).elim
  · rcases (s.before_all hr hw).hit _ hy h₂ with hb | ⟨hb,_⟩ | hb
    · exact ((s.deck.pos.free w hb).2 h₂).elim
    · exact s.depart.anchor (s.west.start_below s.param) hd ha h₁ hb h₂
    · exact (hns (uniquetarget _ hb h₂)).elim
  · rcases (s.before_all hr hw).hit _ hy h₂ with hb | ⟨hb,rfl⟩ | hb
    · exact (hno _ hb (uniquetarget _ ha h₁)).elim
    · exact (hns (uniquetarget _ ha h₁)).elim
    · exact s.down.unique Y hy u ha h₁ w hb h₂

theorem flight {α : ℚ} (ha : 3*ω < α) (hr : ∀ w ∈ H, L < w.slope)
    (hw : w ∈ family D G H A T R) : Flight α L w := by
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · exact (s.deck.pos.flight w hm).imp_left fun h => h.trans (by linarith [s.param.pos])
  · left
    obtain ⟨_,hl,hh⟩ := s.depart.lines _ hm
    rw [abs_lt]
    constructor <;> linarith [s.param.pos,s.param.narrow,s.param.tolerance]
  · left
    rw [abs_lt]
    constructor <;> linarith [s.west_slopes hm,s.param.pos]
  · left
    rw [abs_lt]
    constructor <;> linarith [s.down.slopes hm,s.param.pos]
  · exact .inr (s.climb_slopes hm)
  · exact .inr (hr _ hm)
end Route
end Unbalanced.Step

-- Unbalanced.Step.Inside
namespace Unbalanced.Step.Route
open Finset
variable {ω L t α : ℚ} {D B : Picture} {W E V Z S : Finset Point} {G H : Finset Wire}
  {P X Q C : Point} {A T R : Chain} {k M n : ℕ} {w : Wire}
  (s : Route k M n ω L t (-α) (2+t/50) D W E V G H P X Q A T R S)
include s

theorem back_all (hr : Arrival t k (-α) Q C Z H) (hw : w ∈ family D G H A T R) :
    BackPass Q Z H w := by
  have below (hd : Desc w) (hh : height Q.x w < Q.z) : BackPass Q Z H w :=
    .inr (.inr ⟨hr.below_right hh hd (s.climb.end_below s.param).le,hd⟩)
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · by_cases hd : Desc w
    · exact below hd (s.check_desc hm hd).2.2
    · have hL := (s.deck.pos.flight _ hm).high s.deck.pos.range.small hd
      refine .inr (.inl ⟨⟨(s.check_asc hm hd).2.2.le,?_⟩,by linarith [s.param.steep]⟩)
      intro Y hy hn
      have hh := (hr.panel.span.span _ hy).1
      have hz : Y.z = Y.x := hr.onH _ hy hn
      exact s.deck.upward s.param hm hd (by linarith [s.ends_time.1])
        (by linarith [s.ends_time.1])
  · exact below (Departure.desc s.param s.depart hm) (s.check_west (.inr hm)).2
  · exact below (by unfold Desc; linarith [s.west_slopes hm,s.param.pos]) (s.check_west (.inl hm)).2
  · exact below (by unfold Desc; linarith [s.down.slopes hm,s.param.pos]) (s.check_down hm).2
  · refine .inr (.inl ⟨hr.above_right (s.last_weak hm).2 ?_,by linarith [s.climb_slopes hm,s.param.steep]⟩)
    linarith [(s.climb.arc.slopes w hm).1,s.param.tolerance]
  · exact .inl hm

theorem under_west (Y) (hy : Y ∈ closedVerts P X A.inner) : Y.z < Y.x := by
  have ht := (s.west.arc.span.span _ hy).1
  have hh := (s.west.arc.band hy).2
  have hs : -ω+2*t < 0 := by linarith [s.param.narrow,s.param.pos]
  linarith [mul_nonpos_of_nonpos_of_nonneg hs.le (sub_nonneg.mpr ht),s.west.start_below s.param]

theorem under_climb (Y) (hy : Y ∈ closedVerts (K ω) Q R.inner) : Y.z < Y.x := by
  have hh := s.climb.end_below s.param
  have he := s.climb.arc.fits.clear_from_right (d := .upper) (w := through Q 1)
    (by simp [s.climb.arc.finish]) (fun v hw => by
      change 1 < v.slope
      linarith [s.climb_slopes hw,s.param.steep])
  have hm : Y.z ≤ height Y.x (through Q 1) := by
    rcases mem_closedVerts.mp hy with rfl | rfl | hy
    · rw [s.climb.arc.start] at he; exact he.2.le
    · simp
    · exact (he.1.2.2 _ hy).le
  rw [height_through] at hm
  linarith

theorem below (Y) (hy : Y ∈ closedVerts P Q (traverse ω X A T R).inner) : Y.z < Y.x := by
  simp only [traverse,Chain.inner,closedVerts_union,mem_union] at hy
  rcases hy with hy | hy | hy
  · exact s.under_west _ hy
  · rcases mem_closedVerts.mp hy with rfl | rfl | hy
    · exact s.under_west _ s.west.arc.span.right
    · exact s.under_climb _ s.climb.arc.span.left
    obtain ⟨hx,hz⟩ := s.down.inside Y hy
    have hh := (abs_le.mp hz).2
    dsimp only [strip] at hh
    linarith [mul_pos s.param.pos (show 0 < Y.x by linarith),s.param.small]
  · exact s.under_climb _ hy

theorem assembly (r : Range α L) (ha : 3*ω < α) (hr : Arrival t k (-α) Q B.A Z H)
    (hb : B.Position (ω/100) L) (hem : B.F = ∅) (hflat : ∀ Y ∈ B.V, OnH Y)
    (hoff : D.F = ∅ ∨ ∀ Y ∈ D.src, ¬OnH Y) :
    Assembly k α (ω/100) L (-ω+3*t) (-ω+4*t) (3-4*t) (3-3*t)
      D B V Z P Q (traverse ω X A T R) G H (family D G H A T R) := by
  have east (w) (hw : w ∈ H) := s.climb.entry_east s.param hr hw
  have high (w) (hw : w ∈ H) := Arrival.high hr s.param hw
  refine ⟨r,by linarith [s.param.pos],s.deck.pos,hb,hem,hflat,s.depart,hr,
    fun _ hw => Departure.desc s.param s.depart hw,fun _ hw => by linarith [high _ hw,r.steep],
    s.middle ?_,s.below,fun _ hw => mem_family.mpr (.inl hw),Subset.refl _,
    fun _ hw => s.flight ha high hw,fun _ hw => (s.before_all east hw).starts,
    fun _ hw => (s.before_all east hw).front,fun _ hw => s.back_all hr hw,s.anchors east hoff⟩
  intro w hw
  refine ⟨east _ hw,(hr.lines _ hw).1.ge,fun v hv => ?_⟩
  linarith [(hr.lines _ hw).2.2,(s.climb.arc.slopes _ hv).1,s.param.tolerance]
end Unbalanced.Step.Route

-- Unbalanced.Step.Finite
namespace Unbalanced.Step
open Finset
variable {α ω L t a : ℚ} {D : Picture} {W E V Z S old : Finset Point} {G H : Finset Wire}
  {P X Q C : Point} {A T R : Chain} {k M b : ℕ} {c : Counts}

theorem family_card (D : Picture) (G H : Finset Wire) (A T R : Chain) :
    (family D G H A T R).card ≤ D.F.card + G.card + (A.lines.card +
      (T.lines.card + R.lines.card)) + H.card := by
  exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)))) _)

theorem Input.depart (h : Input ω L t D W E) (p : Parameters ω L t)
    (hk : 0 < k) (ha : a ≤ -ω) (hb : D.Flexible k b) :
    ∃ D' P X A V G, Deck ω L t D' W E ∧ D'.Flexible k (b + chords k) ∧
      D'.F = D.F ∧ D'.src = D.src ∧ D'.A = D.A ∧ WestArc ω t k W P X A ∧
      A.lines.card = (W.card+1)*J k ∧ Departure ω t k a D'.B P V G := by
  obtain ⟨P,X,A,hw,hn⟩ := h.west.short hk p.tolerance (by linarith [p.tiny])
    (by rw [abs_neg,abs_of_pos p.pos]; linarith [p.small])
  obtain ⟨C,V,G,hg⟩ := WestArc.departure hw p hk ha
  have ht : D.B.x < C.x := by
    linarith [abs_lt.mp (h.near _ h.pos.span.right).1,(WestArc.first_anchor hw p hg).1,p.pos]
  obtain ⟨D',hd,hb',hf,hs,hh,hc⟩ := h.pad hk hb hg.root_left.1 ht
  exact ⟨D',P,X,A,V,G,hd,hb',hf,hs,hh,hw,hn,by rw [hc]; exact hg⟩

theorem Route.source_disjoint
    (s : Route k M (E.card+2) ω L t (-α) (2+t/50) D W E V G H P X Q A T R S)
    (ho : old ⊆ D.src) : Disjoint old S := by
  refine disjoint_left.mpr fun Y hy hy' => ?_
  have h₁ := (s.down.inside Y (T.joint_inner (s.down.sites hy'))).1
  have h₂ := (abs_lt.mp (s.deck.small Y (ho hy)).1).2
  linarith [s.param.small]

theorem Route.ready
    (s : Route k M (E.card+2) ω L t (-α) (2+t/50) D W E V G H P X Q A T R S)
    (r : Range α L) (ha : 3*ω < α) (hr : Arrival t k (-α) Q C Z H) (hk : 0 < k)
    (hb : D.Flexible k (b + chords k)) (hoff : D.F = ∅ ∨ ∀ Y ∈ D.src, ¬OnH Y)
    (ho : old ⊆ D.src) (hl : ∀ Y ∈ old, ¬OnH Y) (hm : old.card + M = c.m)
    (hw : A.lines.card = (W.card+1)*J k)
    (hT : D.F.card + (W.card+E.card+4)*J k + 2*k + M*g k ≤ c.T)
    (hB : b + 4*chords k ≤ c.B) : ∃ U : Picture, U.Ready k c α L := by
  obtain ⟨U,hu⟩ := Blank.make hk hr.root_right.1 (on_diag (C.x+1)) (show C.x < C.x+1 by linarith)
  have he := s.assembly r ha hr (hu.position s.param.range) rfl hu.onH hoff
  refine Picture.ready (he.position ho s.new_sites)
    ((he.flexible hb hu.flexible ho s.new_sites).mono (by omega)) ?_ ?_ ?_
  · refine (family_card _ _ _ _ _ _).trans ?_
    have := s.depart.cost
    have := hr.cost
    have := s.climb.card
    rw [hw,s.down.card]
    linarith
  · change (old ∪ S).card = _
    rw [card_union_of_disjoint (s.source_disjoint ho),s.down.count,hm]
  · intro Y hy
    rcases mem_union.mp hy with hy | hy
    · exact hl Y hy
    · exact (s.below Y (by simp [(traverse ω X A T R).joint_inner (s.new_sites hy)])).ne

theorem finite_step (p : Parameters ω L t) (r : Range α L) (ha : 3*ω < α)
    (hk : 3 ≤ k) (h : Input ω L t D W E) (hb : D.Flexible k b)
    (hoff : D.F = ∅ ∨ ∀ Y ∈ D.src, ¬OnH Y) (ho : old ⊆ D.src) (hl : ∀ Y ∈ old, ¬OnH Y)
    (hs : J k-k+M*g k ≤ D.src.card) (hd : (W.card+E.card+3)*J k+k ≤ M)
    (hm : old.card + M = c.m)
    (hT : D.F.card + (W.card+E.card+4)*J k + 2*k + M*g k ≤ c.T)
    (hB : b + 4*chords k ≤ c.B) : ∃ U : Picture, U.Ready k c α L := by
  have hk' : 0 < k := by omega
  obtain ⟨D',P,X,A,V,G,hh,hb',hf,hsrc,_,hw,hn,hg⟩ :=
    h.depart p hk' (show -α ≤ -ω by linarith [p.pos]) hb
  obtain ⟨Q,R,hr,he⟩ := h.east.climb_short p hk'
  obtain ⟨C,Z,H,hH⟩ := hr.arrival p hk' (show -α ≤ 0 by linarith [r.pos])
  have hd' : (demand ω A R G H).card ≤ M := by
    refine (demand_card ω A G H hr).trans (le_trans ?_ hd)
    have hc : k ≤ R.lines.card := by have := hr.arc.nonentry_card; omega
    rw [hn]
    have hn' : R.lines.card - k + k = R.lines.card := Nat.sub_add_cancel hc
    linarith [hg.cost,hH.cost,hr.card]
  obtain ⟨T,S,s⟩ := route p hh hw hg hr (by linarith [p.tiny]) he
    (fun _ hw => hr.entry_east p hH hw) hk (by omega : 0 < M) hd' (by rw [hsrc]; exact hs)
  exact s.ready r ha hH hk' hb' (by rw [hf,hsrc]; exact hoff) (by rw [hsrc]; exact ho)
    hl hm hn (by rw [hf]; exact hT) hB
end Unbalanced.Step

-- Unbalanced.Step.Recursion
namespace Unbalanced
open Finset Step
variable {k : ℕ} {c : Counts}

theorem Counts.side_pos (hk : 3 ≤ k) : 0 < q (J k) := by
  have hj := (J_bounds hk).1
  unfold q
  positivity

theorem Counts.connectors (hk : 3 ≤ k) :
    (q (J k)^2 - 1)*chords k + 4*chords k ≤ 3*J k*q (J k)^2 := by
  have hh : q (J k)^2 - 1 + 4 ≤ 6*q (J k)^2 := by
    have := pow_pos (side_pos hk) 2
    omega
  rw [← add_mul]
  exact (Nat.mul_le_mul_right _ hh).trans (by unfold J; exact le_of_eq (by ring))
namespace Constructible

theorem initial (hk : 3 ≤ k) : Constructible k (Counts.initial k) := by
  intro α L r
  obtain ⟨t,p⟩ := parameters (by linarith [r.pos] : 0 < α/4) (by linarith [r.small])
    r.steep r.room
  let M := J k ^ 2
  obtain ⟨D,h,hb,hem,hs,_⟩ := Step.seed p (by omega : 0 < k) (J k-k+M*g k)
  refine finite_step p r (by linarith [r.pos]) hk h hb (.inl hem) (empty_subset _) (by simp)
    (le_of_eq hs.symm) ?_ (by simp [M,Counts.initial]) ?_ ?_
  · simp only [card_empty,zero_add]
    have hj := (J_bounds hk).1
    unfold M
    nlinarith [le_J k]
  · simp only [hem,card_empty,zero_add,Counts.initial,M]
    exact le_of_eq (by ring)
  · simp only [Counts.initial,M]
    exact le_of_eq (by ring)

theorem next (hk : 3 ≤ k) (hc : Constructible k c)
    (hd : Counts.demand (J k) c ≤ Counts.narrow k c)
    (hs : J k-k+g k*Counts.narrow k c ≤ Counts.q (J k)^2*c.m) :
    Constructible k (Counts.next k c) := by
  intro α L r
  obtain ⟨t,p⟩ := parameters (by linarith [r.pos] : 0 < α/4) (by linarith [r.small])
    r.steep r.room
  obtain ⟨D,W,E,h⟩ := copies (by omega : 0 < k) (Counts.side_pos hk) p hc
  have hj := le_J k
  have hw := Nat.mul_le_mul_right (J k) (Nat.add_le_add h.first h.second)
  refine finite_step (M := Counts.narrow k c) p r (by linarith [r.pos]) hk h.toInput h.build
    (.inr h.off) (Subset.refl _) h.off ?_ ?_ ?_ ?_ ?_
  · rw [mul_comm (Counts.narrow k c),h.sources]
    exact hs
  · apply le_trans _ hd
    unfold Counts.demand
    linarith
  · rw [h.sources]
    rfl
  · have hh : 2*k ≤ J k := by
      unfold J chords
      have := Nat.lt_two_pow_self (n := k)
      omega
    have he := Nat.sub_add_cancel hj
    dsimp only [Counts.next]
    linarith [h.fixed]
  · dsimp only [Counts.next]
    rw [add_assoc]
    exact Nat.add_le_add_left (Counts.connectors hk) _
end Constructible
end Unbalanced

-- Unbalanced.Closing.Infinite
namespace Unbalanced
open Finset
variable {n : ℕ} {l h s x : ℚ} {P Q : Point} {T : Tree} {d : Bend} {A B : Tip} {w : Wire}

theorem Dyadic.finite_hit (ht : Dyadic d n A B T) (hw : w ∈ T.lines) :
    ∃ Y, (A = .pt Y ∨ B = .pt Y ∨ Y ∈ T.inner) ∧ height Y.x w = Y.z := by
  induction ht with
  | @leaf A B u hf room ha hb =>
    obtain rfl : w = u := mem_singleton.mp hw
    obtain ⟨Y,hY|hY⟩ := hf
    · exact ⟨Y,.inl hY,by rw [hY] at ha; exact ha⟩
    · exact ⟨Y,.inr (.inl hY),by rw [hY] at hb; exact hb⟩
  | @fork n A B C u L R hf ha hb hl hr ho ihl ihr =>
    simp only [Tree.fork,mem_insert,mem_union] at hw ⊢
    rcases hw with rfl | hw | hw
    · obtain ⟨Y,hY|hY⟩ := hf
      · exact ⟨Y,.inl hY,by rw [hY] at ha; exact ha⟩
      · exact ⟨Y,.inr (.inl hY),by rw [hY] at hb; exact hb⟩
    · obtain ⟨Y,hY,he⟩ := ihl hw
      exact ⟨Y,by rcases hY with h | h | h <;> simp_all only [Tip.pt.injEq] <;> grind,he⟩
    · obtain ⟨Y,hY,he⟩ := ihr hw
      exact ⟨Y,by rcases hY with h | h | h <;> simp_all only [Tip.pt.injEq] <;> grind,he⟩
namespace Closing

theorem prescribed (hn : 0 < n) (hl : l < h) :
    ∃ m : ℚ, ∀ P Q : Point, P.x < Q.x → secant P Q = m →
      ∃ T, Dyadic .upper n (.pt P) (.pt Q) T ∧ ∀ w ∈ T.lines, l < w.slope ∧ w.slope < h := by
  let f (i : ℕ) := -slot (-h) (-l) (chords n) i
  have hp : Plan .upper (fun _ => True) (fun i _ => f i) 0 (0+chords n) :=
    Plan.slopes fun _ _ _ hij _ => neg_lt_neg (slot_strict (neg_lt_neg hl) hij)
  refine ⟨f (mid 0 n),?_⟩
  intro P Q ht he
  obtain ⟨T,ht⟩ := hp.build hn trivial trivial ht he
  obtain ⟨idx,_,hi⟩ := ht.tags
  refine ⟨T,ht.shape,?_⟩
  intro w hw
  obtain ⟨_,hi,Y,_,he⟩ := hi w hw
  have := slot_mem (neg_lt_neg hl) (show idx w < chords n by omega)
  rw [he,slope_through]
  unfold f
  constructor <;> linarith

theorem unbounded_left (hn : 0 < n) (hl : l < h) (hs : h ≤ s) (hx : x < Q.x) :
    ∃ T, Dyadic .upper n (.left s) (.pt Q) T ∧
      (∀ Y ∈ T.inner, x < Y.x) ∧ ∀ w ∈ T.lines, w.slope = s ∨ l < w.slope ∧ w.slope < h := by
  induction n generalizing l Q with
  | zero => omega
  | succ n ih =>
    let u := through Q s
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨Tree.leaf u,.leaf ⟨Q,.inr rfl⟩ ⟨x,trivial,hx⟩ rfl (by simp [u]),by simp [Tree.leaf],?_⟩
      simp [Tree.leaf,u]
    obtain ⟨b,hb,hb'⟩ := exists_between hl
    obtain ⟨m,hm⟩ := prescribed hn hb
    obtain ⟨y,hy,hy'⟩ := exists_between hx
    let C : Point := ⟨y,height y (through Q m)⟩
    have hc : secant C Q = m := secant_eq (show C.x ≠ Q.x from hy'.ne)
      (w := through Q m) rfl (by simp)
    obtain ⟨R,hr,hR⟩ := hm C Q hy' hc
    obtain ⟨L,hl,hxL,hL⟩ := ih hn hb' (show x < C.x from hy)
    have ho (v) (hv : v ∈ L.lines) (w) (hw : w ∈ R.lines) : w.slope < v.slope := by
      rcases hL _ hv with he | he <;> linarith [hR _ hw]
    refine ⟨Tree.fork C u L R,.fork ⟨Q,.inr rfl⟩ rfl (by simp [u]) hl hr ho,?_,?_⟩
    · intro Y hY
      simp only [Tree.fork,mem_insert,mem_union] at hY
      rcases hY with rfl | hY | hY
      · exact hy
      · exact hxL _ hY
      · exact hy.trans (Tip.before_pt.mp (hr.inner_inside _ hY).1)
    · intro w hw
      simp only [Tree.fork,mem_insert,mem_union] at hw
      rcases hw with rfl | hw | hw
      · exact .inl rfl
      · exact (hL _ hw).imp_right fun hh => ⟨hb.trans hh.1,hh.2⟩
      · exact .inr ⟨(hR _ hw).1,(hR _ hw).2.trans hb'⟩

theorem unbounded_right (hn : 0 < n) (hl : l < h) (hs : s ≤ l) (hx : P.x < x) :
    ∃ T, Dyadic .upper n (.pt P) (.right s) T ∧
      (∀ Y ∈ T.inner, Y.x < x) ∧ ∀ w ∈ T.lines, w.slope = s ∨ l < w.slope ∧ w.slope < h := by
  induction n generalizing h P with
  | zero => omega
  | succ n ih =>
    let u := through P s
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨Tree.leaf u,.leaf ⟨P,.inl rfl⟩ ⟨x,hx,trivial⟩ (by simp [u]) rfl,by simp [Tree.leaf],?_⟩
      simp [Tree.leaf,u]
    obtain ⟨b,hb,hb'⟩ := exists_between hl
    obtain ⟨m,hm⟩ := prescribed hn hb'
    obtain ⟨y,hy,hy'⟩ := exists_between hx
    let C : Point := ⟨y,height y (through P m)⟩
    have hc : secant P C = m := secant_eq (show P.x ≠ C.x from hy.ne)
      (w := through P m) (by simp) rfl
    obtain ⟨L,hl,hL⟩ := hm P C hy hc
    obtain ⟨R,hr,hxR,hR⟩ := ih hn hb (show C.x < x from hy')
    have ho (v) (hv : v ∈ L.lines) (w) (hw : w ∈ R.lines) : w.slope < v.slope := by
      rcases hR _ hw with he | he <;> linarith [hL _ hv]
    refine ⟨Tree.fork C u L R,.fork ⟨P,.inl rfl⟩ (by simp [u]) rfl hl hr ho,?_,?_⟩
    · intro Y hY
      simp only [Tree.fork,mem_insert,mem_union] at hY
      rcases hY with rfl | hY | hY
      · exact hy'
      · exact (Tip.after_pt.mp (hl.inner_inside _ hY).2).trans hy'
      · exact hxR _ hY
    · intro w hw
      simp only [Tree.fork,mem_insert,mem_union] at hw
      rcases hw with rfl | hw | hw
      · exact .inl rfl
      · exact .inr ⟨hb.trans (hL _ hw).1,(hL _ hw).2⟩
      · exact (hR _ hw).imp_right fun hh => ⟨hh.1,hh.2.trans hb'⟩
end Closing
end Unbalanced

-- Unbalanced.Closing.Ends
namespace Unbalanced.Closing
open Finset Step

def origin := diag (-1)

def parallel : ℚ := 3/2

structure Left (k : ℕ) (U : Tree) : Prop where
  shape : Dyadic .upper k (.left parallel) (.pt origin) U
  near : ∀ Y ∈ U.inner, -1-1/10000 < Y.x
  slopes : ∀ w ∈ U.lines, 21/20 < w.slope ∧ w.slope ≤ parallel

structure Right (t : ℚ) (k : ℕ) (Q : Point) (B : Tree) : Prop where
  shape : Dyadic .upper k (.pt Q) (.right parallel) B
  near : ∀ Y ∈ B.inner, Y.x < Q.x + 1/10000
  slopes : ∀ w ∈ B.lines, w.slope = parallel ∨ 3-4*t < w.slope ∧ w.slope < 3-3*t
variable {k n : ℕ} {t L : ℚ} {w u : Wire} {Q Y : Point} {U B : Tree} {R : Chain}

theorem left (hk : 0 < k) : ∃ U, Left k U := by
  obtain ⟨U,hu,hx,hs⟩ := unbounded_left hk (by norm_num : (21:ℚ)/20 < 11/10)
    (show 11/10 ≤ parallel by norm_num [parallel])
    (show -1-1/10000 < origin.x by norm_num [origin,diag])
  refine ⟨U,hu,hx,fun w hw => ?_⟩
  rcases hs _ hw with h | h <;> unfold parallel at * <;> constructor <;> linarith

theorem right (p : Parameters 1 L t) (hk : 0 < k) (Q : Point) : ∃ B, Right t k Q B := by
  obtain ⟨B,hb,hx,hs⟩ := unbounded_right hk (show 3-4*t < 3-3*t by linarith [p.tolerance])
    (show parallel ≤ 3-4*t by unfold parallel; linarith [p.tiny])
    (show Q.x < Q.x + 1/10000 by linarith)
  exact ⟨B,hb,hx,hs⟩
namespace Left
variable (a : Left k U)
include a

theorem weak (hw : w ∈ U.lines) : origin.z ≤ height origin.x w :=
  a.shape.at_tips.2.side w hw

theorem under (hy : Y ∈ U.inner) : Y.z < -1 := by
  have h₀ := a.shape.clear_from_right (d := .upper) (v := through origin 0)
    (by simp) (fun v hv => show 0 < v.slope by linarith [(a.slopes _ hv).1])
  have hz : Y.z < height Y.x (through origin 0) := h₀.1.2.2 _ hy
  simpa [height_through,origin,diag] using hz

theorem intercept (hw : w ∈ U.lines) : 0 < w.intercept ∧ w.intercept < 3/5 := by
  obtain ⟨hl,hh⟩ := a.slopes w hw
  have he := a.weak hw
  unfold parallel at hh
  simp only [origin,diag,height] at he
  refine ⟨by linarith,?_⟩
  obtain ⟨Y,hy,he'⟩ := a.shape.finite_hit hw
  simp only [Tip.pt.injEq,reduceCtorEq,false_or] at hy
  rcases hy with rfl | hy
  · simp only [origin,diag,height] at he'
    linarith
  have hz := a.under hy
  have ht : Y.x < -1 := (a.shape.inner_inside _ hy).2
  have hmul := mul_le_mul_of_nonpos_right hh (show Y.x ≤ 0 by linarith)
  unfold height at he'
  linarith [a.near _ hy]
end Left
namespace Right
variable (a : Right t k Q B)
include a

theorem weak (hw : w ∈ B.lines) : Q.z ≤ height Q.x w := a.shape.at_tips.1.side w hw

theorem band (p : Parameters 1 L t) (hw : w ∈ B.lines) :
    parallel ≤ w.slope ∧ w.slope < 3-2*t := by
  rcases a.slopes _ hw with h | h <;> unfold parallel at * <;>
    constructor <;> linarith [p.tiny,p.tolerance]

theorem inner_bounds (p : Parameters 1 L t) (hy : Y ∈ B.inner) :
    Q.x < Y.x ∧ Y.x < Q.x+1/10000 ∧ Y.z < Q.z+4*(Y.x-Q.x) := by
  have h := a.shape.clear_from_left (d := .upper) (v := through Q 4)
    (by simp) (fun v hv => show v.slope < 4 by linarith [(a.band p hv).2,p.tolerance])
  rw [← height_through]
  exact ⟨(a.shape.inner_inside _ hy).1,a.near _ hy,h.1.2.2 _ hy⟩

theorem ordinates (p : Parameters 1 L t) (hw : w ∈ B.lines) : height Q.x w < Q.z+1/1000 := by
  obtain ⟨Y,hy,he⟩ := a.shape.finite_hit hw
  simp only [Tip.pt.injEq,reduceCtorEq,false_or] at hy
  rcases hy with rfl | hy
  · rw [he]; linarith
  obtain ⟨ht,hx,hz⟩ := a.inner_bounds p hy
  have hs : 0 < w.slope := (show 0 < parallel by norm_num [parallel]).trans_le (a.band p hw).1
  unfold height at *
  linarith [mul_pos hs (sub_pos.mpr ht)]

theorem east (p : Parameters 1 L t) (h : Climb 1 t 5 k n Q R)
    (hw : w ∈ B.lines) (hn : w.slope ≠ parallel) : East 1 w := by
  have hm := (a.slopes _ hw).resolve_left hn
  have hq := a.weak hw
  have hq' := a.ordinates p hw
  rw [h.finish] at hq hq'
  unfold height at hq hq'
  simp only [East,abs_lt,height]
  constructor <;> constructor <;> linarith [p.tiny,p.tolerance,abs_lt.mp h.height_end]

theorem intercept (h : Climb 1 t 5 k n Q R) (p : Parameters 1 L t)
    (hw : w ∈ B.lines) (he : w.slope = parallel) : 1 < w.intercept := by
  have hh := a.weak hw
  rw [h.finish,height,he,parallel] at hh
  linarith [abs_lt.mp h.height_end,p.tiny]
end Right
end Unbalanced.Closing

-- Unbalanced.Closing.Exterior
namespace Unbalanced.Closing
open Finset Step
variable {k n : ℕ} {t L : ℚ} {w : Wire} {Q Y : Point} {U B : Tree} {R : Chain}
  {D : Picture} {W E : Finset Point}

def Left.block (a : Left k U) : Block := ⟨.left parallel,.pt origin,.upper,k,U,a.shape⟩

def Right.block (a : Right t k Q B) : Block := ⟨.pt Q,.right parallel,.upper,k,B,a.shape⟩
namespace Left
variable (a : Left k U)
include a

theorem above (hs : w.slope ≤ 21/20) (hh : origin.z ≤ height origin.x w) :
    (Chain.one a.block).Admits w :=
  .inr (.inr (a.shape.clear_from_right (d := .upper) (v := w) hh
    (fun _ hv => hs.trans_lt (a.slopes _ hv).1)).1)

theorem below (hs : parallel ≤ w.slope) (hh : height origin.x w ≤ origin.z) :
    (Chain.one a.block).Admits w :=
  .inr (.inl ⟨neg_le_neg (neg_le_neg hs),neg_le_neg hh,fun _ hy =>
    neg_lt_neg (a.shape.under (w := w) (neg_le_neg hs) hh _ hy)⟩)

theorem parallel_above (hs : w.slope = parallel) (hi : 1 < w.intercept) :
    (Chain.one a.block).Admits w ∧ origin.z < height origin.x w := by
  have hh : origin.z < height origin.x w := by
    simp only [origin,diag,height,hs,parallel]
    linarith
  refine ⟨.inr (.inr ⟨neg_le_neg hs.le,hh.le,?_⟩),hh⟩
  intro Y hy
  change Y.z < height Y.x w
  rw [height,hs,parallel]
  linarith [a.under hy,a.near _ hy]
end Left
namespace Right
variable (a : Right t k Q B)
include a

theorem below (hs : w.slope ≤ parallel) (hh : height Q.x w ≤ Q.z) :
    (Chain.one a.block).Admits w :=
  .inr (.inl ⟨neg_le_neg hh,neg_le_neg hs,fun _ hy =>
    neg_lt_neg (a.shape.under (w := w) hh hs _ hy)⟩)

theorem above (p : Parameters 1 L t) (hs : 3-2*t ≤ w.slope) (hh : Q.z ≤ height Q.x w) :
    (Chain.one a.block).Admits w :=
  .inr (.inr (a.shape.clear_from_left (d := .upper) (v := w) hh
    (fun _ hv => (a.band p hv).2.trans_le hs)).1)

theorem ascending (p : Parameters 1 L t) (h : Climb 1 t 5 k n Q R)
    (hd : Deck 1 L t D W E) (hw : w ∈ D.F) (h₁ : ¬Desc w) (hh : Q.z ≤ height Q.x w) :
    (Chain.one a.block).Admits w := by
  have hs := (hd.pos.flight _ hw).high hd.pos.range.small h₁
  refine .inr (.inr ⟨hh,show parallel ≤ w.slope by unfold parallel; linarith [p.steep],?_⟩)
  intro Y hy
  obtain ⟨hx,hx',hz⟩ := a.inner_bounds p hy
  exact hd.upward p hw h₁ (by linarith [h.finish])
    (by linarith [h.finish,abs_lt.mp h.height_end,p.tiny])
end Right
end Unbalanced.Closing

-- Unbalanced.Closing.Setup
namespace Unbalanced.Closing
open Finset Step

structure Setup (k : ℕ) (L t : ℚ) (D : Picture) (W E V : Finset Point) (G : Finset Wire)
    (P X : Point) (A : Chain) : Prop where
  param : Parameters 1 L t
  deck : Deck 1 L t D W E
  init : D.A = origin
  off : ∀ Y ∈ D.src, ¬OnH Y
  west : WestArc 1 t k W P X A
  depart : Departure 1 t k (-3) D.B P V G

def tests (D : Picture) (t : ℚ) (P : Point) : Finset Wire :=
  insert (through P (-1+3*t)) (insert (through P (5/2)) (D.src.image (fun Y => through Y (-(1/100)))))

def early (D : Picture) (G : Finset Wire) (t : ℚ) (P : Point) := D.F ∪ G ∪ tests D t P
namespace Setup
variable {k : ℕ} {t L : ℚ} {D : Picture} {W E V : Finset Point} {G : Finset Wire}
  {P X Y Z : Point} {A : Chain} {w u : Wire} {e : Motion}
  (s : Setup k L t D W E V G P X A)
include s

theorem span : Stretch (-3) D.A P (D.V ∪ V) :=
  (s.deck.pos.span.mono (by norm_num)).join s.depart.panel.span

theorem under (hy : Y ∈ D.V ∪ V) : Y.z ≤ Y.x := by
  rcases mem_union.mp hy with hy | hy
  · exact s.deck.pos.under _ hy
  by_cases he : Y = P
  · subst Y; exact (s.west.start_below s.param).le
  · exact (s.depart.onH Y hy he).le

theorem time (hy : Y ∈ D.V ∪ V) (hd : OnH Y) : Y.x < P.x :=
  (s.span.span _ hy).2.lt_of_ne fun he =>
    (s.west.start_below s.param).ne (s.span.inj hy s.span.right he ▸ hd)

theorem low_test (hy : Y ∈ D.V ∪ V) (hd : OnH Y) :
    Y.z < height Y.x (through P (-1+3*t)) := by
  have hc := s.depart.above_left (w := through P (-1+3*t)) (by simp) le_rfl
  rcases mem_union.mp hy with hy | hy
  · have hh : D.B.z < height D.B.x (through P (-1+3*t)) :=
      hc.2 _ s.depart.panel.span.left (fun h => s.depart.panel.span.time.ne (congrArg Point.x h))
    rcases (s.deck.pos.span.span Y hy).2.eq_or_lt with he | ht
    · rwa [s.deck.pos.span.inj hy s.deck.pos.span.right he]
    exact before_diagonal (by unfold Desc; rw [slope_through]; linarith [s.param.tiny])
      ht hd.le s.deck.pos.finish hh.le
  · exact hc.2 _ hy fun he => (s.west.start_below s.param).ne (he ▸ hd)

theorem high_test (hy : Y ∈ D.V ∪ V) (hd : OnH Y) :
    height Y.x (through P (5/2)) < Y.z := by
  rw [height_through]
  have hz : Y.z = Y.x := hd
  linarith [s.time hy hd,s.west.start_below s.param]

theorem source_tests (hy : Y ∈ D.V ∪ V) (hd : OnH Y) (hz : Z ∈ D.src) :
    (Y.x < Z.x ∧ Y.z < height Y.x (through Z (-(1/100)))) ∨
    (Z.x < Y.x ∧ height Y.x (through Z (-(1/100))) < Y.z) := by
  have he := s.deck.pos.sources hz
  have ht := (s.deck.inside _ hz).2
  rcases mem_union.mp hy with hy | hy
  · rcases lt_trichotomy Y.x Z.x with h | h | h
    · left
      refine ⟨h,?_⟩
      rw [height_through]
      linarith [(secant_gt h).mp (s.deck.pos.span.rise _ hy _ he h)]
    · exact (s.off _ hz (s.deck.pos.span.inj hy he h ▸ hd)).elim
    · right
      refine ⟨h,?_⟩
      rw [height_through]
      linarith [(secant_gt h).mp (s.deck.pos.span.rise _ he _ hy h)]
  · have hh := (s.depart.panel.span.span _ hy).1
    have hz : Y.z = Y.x := hd
    have hb : D.B.z = D.B.x := s.deck.pos.finish
    right
    refine ⟨ht.trans_le hh,?_⟩
    rw [height_through]
    linarith [(secant_gt ht).mp (s.deck.pos.span.rise _ he _ s.deck.pos.span.right ht)]

theorem no_test_hit (hy : Y ∈ D.V ∪ V) (hd : OnH Y) (hw : w ∈ tests D t P) :
    height Y.x w ≠ Y.z := by
  simp only [tests,mem_insert,mem_image] at hw
  rcases hw with rfl | rfl | ⟨Z,hz,rfl⟩
  · exact (s.low_test hy hd).ne'
  · exact (s.high_test hy hd).ne
  · exact (s.source_tests hy hd hz).elim (fun h => h.2.ne') fun h => h.2.ne

theorem old_hit (hy : Y ∈ D.V ∪ V) (hd : OnH Y) (hw : w ∈ D.F)
    (hh : height Y.x w = Y.z) : Y ∈ D.V ∧ Y.x < D.B.x := by
  rcases lt_or_ge Y.x D.B.x with ht | ht
  · exact ⟨(mem_union.mp hy).resolve_right (fun hm =>
      ht.not_ge (s.depart.panel.span.span _ hm).1),ht⟩
  have hb : D.B.z = D.B.x := s.deck.pos.finish
  have hy' : Y.z = Y.x := hd
  have he := s.deck.pos.flanks _ hw
  by_cases hn : Desc w
  · simp only [Flanks,hn,↓reduceIte] at he
    unfold height at he hh
    linarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hn)) (sub_nonneg.mpr ht)]
  · simp only [Flanks,hn,↓reduceIte] at he
    unfold height at he hh
    linarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hn)) (sub_nonneg.mpr ht)]

theorem no_pair (hy : Y ∈ D.V ∪ V) (hd : OnH Y) (hw : w ∈ D.F)
    (hh : height Y.x w = Y.z) (hu : u ∈ G) : height Y.x u ≠ Y.z := by
  exact (before_diagonal (Departure.desc s.param s.depart hu) (s.old_hit hy hd hw hh).2
    hd.le s.deck.pos.finish (s.depart.tips _ hu).1).ne'

theorem anchors (Y) (hy : Y ∈ D.V ∪ V) (hd : OnH Y)
    (w) (hw : w ∈ early D G t P) (hh : height Y.x w = Y.z)
    (u) (hu : u ∈ early D G t P) (he : height Y.x u = Y.z) : w = u := by
  have hm (v) (hv : v ∈ early D G t P) (hf : height Y.x v = Y.z) : v ∈ D.F ∨ v ∈ G :=
    mem_union.mp ((mem_union.mp hv).resolve_right (fun h => s.no_test_hit hy hd h hf))
  rcases hm w hw hh with hw | hw <;> rcases hm u hu he with hu | hu
  · exact s.deck.pos.anchor Y (s.old_hit hy hd hw hh).1 hd w hw hh u hu he
  · exact (s.no_pair hy hd hw hh hu he).elim
  · exact (s.no_pair hy hd hu he hw hh).elim
  · exact s.depart.anchor (s.west.start_below s.param) hd hw hh hu he

theorem slopes (hw : w ∈ early D G t P) : w.slope < 1/2 ∨ 2 < w.slope := by
  simp only [early,tests,mem_union,mem_insert,mem_image] at hw
  rcases hw with (hm | hm) | rfl | rfl | ⟨Y,hy,rfl⟩
  · rcases s.deck.pos.flight _ hm with hh | hh
    · exact .inl ((le_abs_self _).trans_lt (hh.trans s.deck.pos.range.small))
    · exact .inr (s.param.steep.trans hh)
  · exact .inl (by linarith [(s.depart.lines _ hm).2.2,s.param.tiny])
  · left; rw [slope_through]; linarith [s.param.tiny]
  · right; norm_num
  · left; norm_num
end Setup
end Unbalanced.Closing

-- Unbalanced.Closing.Perturb
namespace Unbalanced.Closing
open Finset Step Filter

structure Bending (t : ℚ) (D : Picture) (V : Finset Point) (G : Finset Wire)
    (P : Point) (e : Motion) : Prop where
  view : View (D.V ∪ V) (early D G t P) e
  start : e.p origin = origin
  off : ∀ X, ¬OnH X → e.p X = X
  fixed : ∀ w, e.w w = w
  under : ∀ X ∈ D.V ∪ V, (e.p X).z ≤ (e.p X).x

def Later (D : Picture) (t : ℚ) (P : Point) (w : Wire) :=
  (w.slope ≤ -1+3*t ∧ P.z ≤ height P.x w) ∨
  (5/2 ≤ w.slope ∧ height P.x w ≤ P.z) ∨
  (w.slope ≤ -(1/100) ∧ ∃ Z ∈ D.src, height Z.x w = Z.z)

def SameSide (Y : Point) (e : Motion) (w : Wire) :=
  (Y.z < height Y.x w ∧ (e.p Y).z < height (e.p Y).x w) ∨
  (height Y.x w < Y.z ∧ height (e.p Y).x w < (e.p Y).z)
variable {a : ℚ} {Y Z : Point} {w : Wire}

private theorem earlier (ht : Y.x < Z.x) (hs : w.slope ≤ a) (hh : Z.z ≤ height Z.x w)
    (hy : Y.z < height Y.x (through Z a)) : Y.z < height Y.x w := by
  rw [height_through] at hy
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.le)]

private theorem earlier_below (ht : Y.x < Z.x) (hs : a ≤ w.slope) (hh : height Z.x w ≤ Z.z)
    (hy : height Y.x (through Z a) < Y.z) : height Y.x w < Y.z := by
  rw [height_through] at hy
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.le)]

private theorem later (ht : Z.x < Y.x) (hs : w.slope ≤ a) (hh : height Z.x w = Z.z)
    (hy : height Y.x (through Z a) < Y.z) : height Y.x w < Y.z := by
  rw [height_through] at hy
  unfold height at *
  linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.le)]
namespace Setup
variable {k : ℕ} {t L : ℚ} {D : Picture} {W E V : Finset Point} {G : Finset Wire}
  {P X Y Z : Point} {A : Chain} {w u : Wire} {e : Motion}
  (s : Setup k L t D W E V G P X A)
include s

theorem bend : ∃ e, Bending t D V G P e := by
  let C : Picture := ⟨D.A,P,D.V ∪ V,early D G t P,D.src⟩
  have hn (w) (hw : w ∈ C.F) : w.slope ≠ 1 := by
    rcases s.slopes hw with h | h <;> linarith
  have hk := C.bend_varies.keeps (by rw [Picture.bend_zero]; exact Motion.id_keeps _ _)
    (Eventually.of_forall (Picture.bend_hit_of s.anchors hn))
  obtain ⟨ν,hν,hk,hb⟩ := (eventually_pos.and
    (hk.and (Picture.bent_of (D := C) (fun _ hx => s.under hx)))).exists
  refine ⟨C.bend ν,⟨hk,hb,?_,?_⟩,C.bend_start ν,fun _ hd => Picture.bend_off hd C ν,
    fun _ => rfl,?_⟩
  · intro w hw hd
    rw [Picture.bend_wire]
    exact (s.slopes hw).resolve_right (fun hs => by unfold Desc at hd; linarith)
  · intro w hw hd
    rw [Picture.bend_wire]
    exact (s.slopes hw).resolve_left (fun hs => hd (by unfold Desc; linarith))
  · intro Y hy
    by_cases hd : OnH Y
    · rw [Picture.bend_z hd]
      exact sub_le_self _ (mul_nonneg hν.le (sq_nonneg _))
    · rw [Picture.bend_off hd]
      exact s.under hy

theorem same_side (b : Bending t D V G P e) (hw : Later D t P w)
    (hy : Y ∈ D.V ∪ V) (hd : OnH Y) : SameSide Y e w := by
  have upper (u) (hu : u ∈ tests D t P) (hh : Y.z < height Y.x u) :
      (e.p Y).z < height (e.p Y).x u := by
    have := b.view.keeps.side Y hy u (mem_union_right _ hu) .upper hh
    rw [b.fixed] at this
    exact this
  have lower (u) (hu : u ∈ tests D t P) (hh : height Y.x u < Y.z) :
      height (e.p Y).x u < (e.p Y).z := by
    have := b.view.keeps.side Y hy u (mem_union_right _ hu) .lower (neg_lt_neg hh)
    rw [b.fixed] at this
    exact neg_lt_neg_iff.mp this
  have ht := s.time hy hd
  have ht' := b.view.keeps.time Y hy P s.span.right ht
  rw [b.off _ (s.west.start_below s.param).ne] at ht'
  rcases hw with ⟨hs,hh⟩ | ⟨hs,hh⟩ | ⟨hs,Z,hz,hh⟩
  · have h := s.low_test hy hd
    exact .inl ⟨earlier ht hs hh h,earlier ht' hs hh (upper _ (by simp [tests]) h)⟩
  · have h := s.high_test hy hd
    exact .inr ⟨earlier_below ht hs hh h,earlier_below ht' hs hh (lower _ (by simp [tests]) h)⟩
  · have hm : Z ∈ D.V ∪ V := mem_union_left _ (s.deck.pos.sources hz)
    have hZ : through Z (-(1/100)) ∈ tests D t P :=
      mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz))
    rcases s.source_tests hy hd hz with ⟨ht,h⟩ | ⟨ht,h⟩
    · have h' := b.view.keeps.time Y hy Z hm ht
      rw [b.off _ (s.off _ hz)] at h'
      exact .inl ⟨earlier ht hs hh.ge h,earlier h' hs hh.ge (upper _ hZ h)⟩
    · have h' := b.view.keeps.time Z hm Y hy ht
      rw [b.off _ (s.off _ hz)] at h'
      exact .inr ⟨later ht hs hh h,later h' hs hh (lower _ hZ h)⟩

theorem extend_view (b : Bending t D V G P e) {F : Finset Wire}
    (hF : ∀ w ∈ F, w ∈ D.F ∪ G ∨ Later D t P w) : View (D.V ∪ V) F e := by
  have hh (w) (hw : w ∈ F) : w.slope < 1/2 ∨ 2 < w.slope := by
    rcases hF w hw with h | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · exact s.slopes (mem_union_left _ h)
    · exact .inl (by linarith [s.param.tiny])
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  refine ⟨⟨b.view.keeps.time,fun u _ v _ h => by rwa [b.fixed,b.fixed],?_,?_⟩,b.view.bent,?_,?_⟩
  · intro Y hy w hw he
    rcases hF w hw with hm | hm
    · exact b.view.keeps.hit _ hy _ (mem_union_left _ hm) he
    by_cases hd : OnH Y
    · rcases s.same_side b hm hy hd with h | h
      · exact (h.1.ne he.symm).elim
      · exact (h.1.ne he).elim
    · rwa [b.off _ hd,b.fixed]
  · intro Y hy w hw d he
    rcases hF w hw with hm | hm
    · exact b.view.keeps.side _ hy _ (mem_union_left _ hm) d he
    by_cases hd : OnH Y
    · rw [b.fixed]
      rcases s.same_side b hm hy hd with h | h <;> cases d <;>
        simp only [Bend.sign_upper,Bend.sign_lower,neg_lt_neg_iff] at he ⊢ <;> linarith
    · rwa [b.off _ hd,b.fixed]
  · intro w hw hd
    rw [b.fixed]
    exact (hh w hw).resolve_right (fun hs => by unfold Desc at hd; linarith)
  · intro w hw hd
    rw [b.fixed]
    exact (hh w hw).resolve_left (fun hs => hd (by unfold Desc; linarith))
end Setup
end Unbalanced.Closing

-- Unbalanced.Closing.Prefix
namespace Unbalanced.Closing
open Finset Step

structure Prefix (k b : ℕ) (t : ℚ) (D : Picture) (G : Finset Wire) (V : Finset Point)
    (P : Point) (N : Chain) (J : Finset Wire) : Prop where
  fits : N.Fits k
  start : N.start = .pt origin
  finish : N.finish = .pt P
  first : N.first.d = .upper
  last : N.last.d = .upper
  lines : N.lines ⊆ D.F ∪ G ∪ J
  under : ∀ Y ∈ N.inner, Y.z ≤ Y.x
  cost : J.card ≤ b + chords k
  initial : ∀ w ∈ N.first.T.lines, height origin.x w = origin.z → w.slope < 21/20
  exits : N.last.T.lines.filter (fun w => height P.x w = P.z) = G
  shallow : ∀ w ∈ J, Shallow w
  above : ∀ w ∈ J, origin.z ≤ height origin.x w
  extra : ∀ w ∈ J, N.Admits w
  entries : ∀ w ∈ J, height origin.x w = origin.z → w ∈ N.first.T.lines
  accepts : ∀ F, D.F ∪ G ⊆ F → (∀ w ∈ F, w ∈ D.F ∪ G ∨ Later D t P w) →
    ∀ w ∈ F, FrontPass D (1/100) P V G w → N.Admits w
variable {k b : ℕ} {t L : ℚ} {D : Picture} {W E V : Finset Point} {G I : Finset Wire}
  {P X Y : Point} {A N : Chain} {w : Wire}

theorem Setup.initialPart (s : Setup k L t D W E V G P X A) (hb : D.Flexible k b) :
    ∃ N I, Prefix k b t D G V P N I := by
  obtain ⟨e,he⟩ := s.bend
  have hv := he.view.mono (Subset.refl _) (show D.F ∪ G ⊆ early D G t P from subset_union_left)
  have hp := s.west.start_below s.param
  obtain ⟨N,I,h⟩ := front_piece s.deck.pos hb (by norm_num) s.depart hp.ne
    subset_union_left subset_union_right hv (fun _ hw => Departure.desc s.param s.depart hw)
  have ha : e.p D.A = origin := by rw [s.init,he.start]
  have hq : e.p P = P := he.off P hp.ne
  have hi (F : Finset Wire) : F.image e.w = F := by
    have hh : e.w = id := funext he.fixed
    rw [hh,image_id]
  have hl := h.tile.lines
  rw [hi] at hl
  have shallow (w) (hw : w ∈ I) := (h.tile.top w hw).shallow hv.bent
  refine ⟨N,I,h.tile.fits,by rw [h.tile.start,ha],by rw [h.tile.finish,hq],
    h.tile.first,h.tile.last,hl,?_,h.tile.cost,?_,by rw [← hq,h.exits,hi],shallow,?_,
    h.tile.extra,?_,?_⟩
  · intro Y hy
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp (h.tile.vertices hy)
    exact he.under _ hz
  · intro w hw hh
    rcases mem_union.mp (hl (N.first_subset hw)) with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · exact ((s.deck.pos.free _ hm).1 (by rwa [s.init])).elim
      · have : w.slope < 1 := Departure.desc s.param s.depart hm
        linarith
    · linarith [(shallow w hm).2.1]
  · intro w hw
    obtain ⟨Y,Z,hYZ,rfl⟩ := h.tile.top w hw
    have hh := hv.bent.weak s.span.inj hYZ s.span.left
      (.inl (s.span.span _ hYZ.1).1) (hv.before hYZ)
    rwa [ha] at hh
  · intro w hw hh
    exact h.tile.entries _ hw (by rwa [ha])
  · intro F hF hs w hw hp
    have hh := h.accepts F hF (s.extend_view he hs) _ hw hp
    rwa [he.fixed] at hh

theorem Prefix.overhead (h : Prefix k b t D G V P N I) (hp : P.z < P.x)
    (hs : 1 < w.slope) (hw : origin.z ≤ height origin.x w) :
    N.Admits w ∧ P.z < height P.x w := by
  obtain ⟨x,hx,hy⟩ := h.fits.room
  rw [h.start] at hx
  rw [h.finish] at hy
  have hh := after_diagonal hs ((Tip.before_pt.mp hx).trans (Tip.after_pt.mp hy))
    hp.le (show OnH origin from rfl) hw
  refine ⟨Chain.Clears.admits (d := .upper) ?_ h.fits,hh⟩
  refine ⟨by rw [h.start]; exact hw,by rw [h.finish]; exact hh.le,?_⟩
  intro Y hy
  have ht := (h.fits.inner_inside hy).1
  rw [h.start] at ht
  exact after_diagonal hs (Tip.before_pt.mp ht) (h.under _ hy) (show OnH origin from rfl) hw
end Unbalanced.Closing

-- Unbalanced.Closing.Final
namespace Unbalanced.Closing
open Finset Step

def returning (B : Tree) := B.lines.filter fun w => w.slope ≠ parallel

def wires (D : Picture) (G I : Finset Wire) (A T R : Chain) (U B : Tree) :=
  family D G B.lines A T R ∪ (I ∪ U.lines)

structure Final (k b M n : ℕ) (L t : ℚ) (D : Picture) (W E V S : Finset Point)
    (G I : Finset Wire) (P X Q : Point) (N A T R : Chain) (U B : Tree) : Prop where
  init : D.A = origin
  front : Prefix k b t D G V P N I
  left : Left k U
  right : Right t k Q B
  route : Route k M n 1 L t (-3) 5 D W E V G (returning B) P X Q A T R S
  crosses : ∀ w ∈ I ∪ U.lines, ∃ Y ∈ R.joints, height Y.x w = Y.z
namespace Final
variable {k b M n : ℕ} {t L : ℚ} {D : Picture} {W E V S : Finset Point}
  {G I : Finset Wire} {P X Q : Point} {N A T R : Chain} {U B : Tree} {w u : Wire}
  (s : Final k b M n L t D W E V S G I P X Q N A T R U B)
include s

theorem order (hu : u ∈ B.lines) (hw : w ∈ R.lines) : u.slope < w.slope :=
  (s.right.band s.route.param hu).2.trans (s.route.climb.arc.slopes _ hw).1

theorem east (hw : w ∈ returning B) : East 1 w :=
  s.right.east s.route.param s.route.climb (mem_filter.mp hw).1 (mem_filter.mp hw).2

theorem middle : Middle k P Q G (returning B) (family D G (returning B) A T R)
    (traverse 1 X A T R) :=
  s.route.middle fun _ hw => ⟨s.east hw,s.right.weak (mem_filter.mp hw).1,
    fun _ hv => s.order (mem_filter.mp hw).1 hv⟩

theorem fits :
    (Chain.cat (.one s.left.block) origin (.cat N P
      (.cat (traverse 1 X A T R) Q (.one s.right.block)))).Fits k := by
  refine ⟨.inl rfl,⟨s.front.fits,⟨s.route.fits,.inl rfl,s.route.finish,rfl,fun _ => rfl,?_⟩,
    s.front.finish,s.route.start,fun _ => s.route.west.arc.first_width,?_⟩,
    rfl,s.front.start,fun _ => s.front.fits.first_width.resolve_right
      (fun he => by simp [s.front.first] at he),?_⟩
  · intro l hl _ r hr _
    rw [s.route.last]
    exact s.order hr (R.last_subset hl)
  · intro l hl hh r hr _
    rw [s.front.last]
    have hm : l ∈ G := s.front.exits ▸ (mem_filter.mpr ⟨hl,hh⟩ :
      l ∈ N.last.T.lines.filter (fun v => height P.x v = P.z))
    exact s.middle.orderL l hm r hr
  · intro l hl _ r hr hh
    exact (s.front.initial _ hr hh).trans (s.left.slopes _ hl).1

theorem control (hw : w ∈ family D G (returning B) A T R) :
    w ∈ D.F ∪ G ∨ Later D t P w := by
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · exact .inl (mem_union_left _ hm)
  · exact .inl (mem_union_right _ hm)
  · exact .inr (.inl ⟨by linarith [(s.route.west.arc.slopes _ hm).2,s.route.param.tolerance],
      (s.route.first_weak hm).1⟩)
  · by_cases hh : height X.x w = X.z
    · exact .inr (.inl ⟨by linarith [(s.route.down.entries _ hm hh).2,s.route.param.tolerance],
        ((s.route.down_left hm).2.1 hh).le⟩)
    obtain ⟨_,hs,hh⟩ := s.route.down.other _ hm hh
    exact .inr (.inr (.inr ⟨by linarith,hh⟩))
  · exact .inr (.inr (.inl ⟨by linarith [(s.route.climb.arc.slopes _ hm).1,s.route.param.tiny],
      (s.route.check_climb hm).2.le⟩))
  · exact .inr (.inr (.inl ⟨by linarith [abs_lt.mp (s.east hm).1],
      (s.route.east_early (s.east hm)).2.le⟩))

theorem first_side (hw : w ∈ family D G (returning B) A T R) :
    (Chain.one s.left.block).Admits w ∧ height origin.x w ≠ origin.z ∧ w.slope ≠ parallel := by
  have hh := (s.route.before_all (fun _ hm => s.east hm) hw).starts
  rw [s.init] at hh
  have h₁ : w.slope < 1 ∨ 2 < w.slope := by
    rcases s.control hw with hm | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · rcases mem_union.mp hm with hm | hm
      · rcases s.route.deck.pos.flight _ hm with h | h
        · exact .inl (by linarith [le_abs_self w.slope])
        · exact .inr (s.route.param.steep.trans h)
      · exact .inl (Departure.desc s.route.param s.route.depart hm)
    · exact .inl (by linarith [s.route.param.tiny])
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  rcases h₁ with hl | hl
  · have hd : Desc w := hl
    simp only [Starts,hd,↓reduceIte] at hh
    exact ⟨s.left.above (by linarith) hh.le,hh.ne',by unfold parallel; linarith⟩
  · have hd : ¬Desc w := not_lt.mpr (by linarith : 1 ≤ w.slope)
    simp only [Starts,hd,↓reduceIte] at hh
    exact ⟨s.left.below (by unfold parallel; linarith) hh.le,hh.ne,by unfold parallel; linarith⟩

theorem last_side (hw : w ∈ family D G (returning B) A T R) :
    (Chain.one s.right.block).Admits w := by
  rcases mem_family.mp hw with hm | hm | hm | hm | hm | hm
  · by_cases hd : Desc w
    · exact s.right.below (by unfold parallel; unfold Desc at hd; linarith)
        (s.route.check_desc hm hd).2.2.le
    · exact s.right.ascending s.route.param s.route.climb s.route.deck hm hd
        (s.route.check_asc hm hd).2.2.le
  · have hd : w.slope < 1 := Departure.desc s.route.param s.route.depart hm
    exact s.right.below (by unfold parallel; linarith) (s.route.check_west (.inr hm)).2.le
  · exact s.right.below (by unfold parallel; linarith [s.route.west_slopes hm])
      (s.route.check_west (.inl hm)).2.le
  · exact s.right.below (by unfold parallel; linarith [s.route.down.slopes hm])
      (s.route.check_down hm).2.le
  · exact s.right.above s.route.param (s.route.climb.arc.slopes _ hm).1.le (s.route.last_weak hm).2
  · exact .inl (mem_filter.mp hm).1
end Final
end Unbalanced.Closing

-- Unbalanced.Closing.Run
namespace Unbalanced.Closing.Final
open Finset Step
variable {k b M n : ℕ} {t L : ℚ} {D : Picture} {W E V S : Finset Point}
  {G I : Finset Wire} {P X Q : Point} {N A T R : Chain} {U B : Tree} {w u : Wire}
  (s : Final k b M n L t D W E V S G I P X Q N A T R U B)
include s

def whole := Chain.cat (.one s.left.block) origin (.cat N P
  (.cat (traverse 1 X A T R) Q (.one s.right.block)))

theorem accept (hl : (Chain.one s.left.block).Admits w) (hf : N.Admits w)
    (ht : (traverse 1 X A T R).Admits w) (hr : (Chain.one s.right.block).Admits w)
    (h₁ : height origin.x w = origin.z → w ∈ U.lines ∨ w ∈ N.first.T.lines)
    (h₂ : height P.x w = P.z → w ∈ G ∨ w ∈ A.first.T.lines)
    (h₃ : height Q.x w = Q.z → w ∈ B.lines ∨ w ∈ R.last.T.lines) :
    s.whole.Admits w := by
  refine ⟨hl,⟨hf,⟨ht,hr,?_⟩,?_⟩,?_⟩
  · intro he hn hm
    exact (hm ((h₃ he).resolve_right hn)).elim
  · intro he hn hm
    have hh := (h₂ he).resolve_right hm
    rw [← s.front.exits] at hh
    exact (hn (mem_filter.mp hh).1).elim
  · intro he hn hm
    exact (hm ((h₁ he).resolve_left hn)).elim

theorem regular (hw : w ∈ family D G (returning B) A T R) :
    s.whole.Admits w ∧ w.slope ≠ parallel := by
  obtain ⟨hl,hh,hn⟩ := s.first_side hw
  have hf := s.front.accepts (family D G (returning B) A T R)
    (subset_union_left.trans subset_union_left) (fun _ hm => s.control hm) w hw
    (s.route.before_all (fun _ hm => s.east hm) hw).front
  exact ⟨s.accept hl hf (s.middle.admits _ hw) (s.last_side hw)
    (fun he => (hh he).elim) (s.middle.hitL _ hw)
    (fun he => (s.middle.hitR _ hw he).imp_left fun hm => (mem_filter.mp hm).1),hn⟩

theorem extra (hw : w ∈ I ∪ U.lines) :
    s.whole.Admits w ∧ (w.slope = parallel → w ∈ U.lines) := by
  have hh : (Chain.one s.left.block).Admits w ∧ N.Admits w ∧
      (height origin.x w = origin.z → w ∈ U.lines ∨ w ∈ N.first.T.lines) ∧
      9/10 < w.slope ∧ w.slope ≤ 3/2 ∧ P.z < height P.x w ∧
      (w.slope = parallel → w ∈ U.lines) := by
    rcases mem_union.mp hw with hm | hm
    · obtain ⟨hl,hr,hi⟩ := s.front.shallow _ hm
      have ht : 4/5 ≤ P.x := s.route.first_bounds.1
      have hmul := mul_lt_mul_of_pos_right hl (show 0 < P.x by linarith)
      refine ⟨s.left.above (by linarith) (s.front.above _ hm),s.front.extra _ hm,
        fun he => .inr (s.front.entries _ hm he),by linarith,by linarith,?_,?_⟩
      · unfold height
        linarith [abs_lt.mp hi,abs_lt.mp s.route.west.close,s.route.param.tiny]
      · intro he
        unfold parallel at he
        linarith
    · obtain ⟨hl,hh⟩ := s.left.slopes _ hm
      obtain ⟨ha,hp⟩ := s.front.overhead (s.route.west.start_below s.route.param)
        (by linarith : 1 < w.slope) (s.left.weak hm)
      exact ⟨.inl hm,ha,fun _ => .inl hm,by linarith,hh,hp,fun _ => hm⟩
  obtain ⟨hl,hf,h₁,h₂,h₃,hp,honly⟩ := hh
  obtain ⟨ht,hq⟩ := s.route.check_extra h₂ h₃ hp (s.crosses w hw)
  exact ⟨s.accept hl hf ht (s.right.below h₃ hq.le) h₁ (fun he => (hp.ne he.symm).elim)
    (fun he => (hq.ne he).elim),honly⟩

theorem exit (hw : w ∈ B.lines) (hs : w.slope = parallel) : s.whole.Admits w := by
  obtain ⟨hl,hh⟩ := s.left.parallel_above hs (s.right.intercept s.route.climb s.route.param hw hs)
  have h₁ : 1 < w.slope := by rw [hs,parallel]; norm_num
  obtain ⟨hf,hp⟩ := s.front.overhead (s.route.west.start_below s.route.param) h₁ hh.le
  have ha := s.route.west.arc.fits.clear_from_left (w := w) (d := .upper)
    (by rw [s.route.west.arc.start]; exact hp.le)
    (fun v hv => show v.slope < w.slope by linarith [s.route.west_slopes hv])
  have hr := s.route.climb.arc.fits.clear_from_right (w := w) (d := .upper)
    (by rw [s.route.climb.arc.finish]; exact s.right.weak hw)
    (fun _ hv => s.order hw hv)
  rw [s.route.west.arc.finish] at ha
  rw [s.route.climb.arc.start] at hr
  have hx : X.z < height X.x w := ha.2
  have hk : (K 1).z < height (K 1).x w := hr.2
  have ht := s.route.across_lower hx hk
  exact s.accept hl hf ⟨ha.1.admits s.route.west.arc.fits,⟨ht,hr.1.admits s.route.climb.arc.fits,
    fun he => (hk.ne he.symm).elim⟩,fun he => (hx.ne he.symm).elim⟩ (.inl hw)
    (fun he => (hh.ne he.symm).elim) (fun he => (hp.ne he.symm).elim) (fun _ => .inl hw)

theorem checked (hw : w ∈ wires D G I A T R U B) :
    s.whole.Admits w ∧ (w.slope = parallel → w ∈ U.lines ∨ w ∈ B.lines) := by
  rcases mem_union.mp hw with hm | hm
  · have hh : w ∈ family D G (returning B) A T R ∨ (w ∈ B.lines ∧ w.slope = parallel) := by
      rw [family,mem_union] at hm ⊢
      rcases hm with hm | hm
      · exact .inl (.inl hm)
      by_cases hs : w.slope = parallel
      · exact .inr ⟨hm,hs⟩
      · exact .inl (.inr (mem_filter.mpr ⟨hm,hs⟩))
    rcases hh with hh | ⟨hw,hs⟩
    · exact ⟨(s.regular hh).1,fun he => ((s.regular hh).2 he).elim⟩
    · exact ⟨s.exit hw hs,fun _ => .inr hw⟩
  · exact ⟨(s.extra hm).1,fun he => .inl ((s.extra hm).2 he)⟩

theorem cover : s.whole.lines ⊆ wires D G I A T R U B := by
  intro w hw
  change w ∈ U.lines ∪ (N.lines ∪ (A.lines ∪ (T.lines ∪ R.lines) ∪ B.lines)) at hw
  have hh : w ∈ N.lines → w ∈ D.F ∪ G ∪ I := fun hm => s.front.lines hm
  simp only [mem_union,wires,family] at hw hh ⊢
  tauto

theorem drawing : HasDrawing k (wires D G I A T R U B).card := by
  have hf : s.whole.Fits k := s.fits
  have hr := Chain.run hf s.cover (fun _ hw => (s.checked hw).1)
  apply hr.drawing (s := parallel)
  refine ⟨rfl,rfl,rfl,rfl,fun _ hw => (s.checked hw).2,?_⟩
  intro u hu _ v hv he
  exact (s.left.intercept hu).2.trans (lt_trans (by norm_num)
    (s.right.intercept s.route.climb s.route.param hv he))
end Unbalanced.Closing.Final

-- Unbalanced.Closing.Ascent
namespace Unbalanced.Closing
open Finset Step Counts
variable {k b n M : ℕ} {t L : ℚ} {D : Picture} {W E V S : Finset Point}
  {G I : Finset Wire} {P X Q : Point} {N A T R : Chain} {U B : Tree} {w : Wire} {c : Counts}

theorem ascent (s : Setup k L t D W E V G P X A) (hk : 0 < k)
    (hp : Prefix k b t D G V P N I) (hl : Left k U) :
    ∃ Q R, Climb 1 t 5 k (E.card + (I ∪ U.lines).card + 2) Q R ∧ E ⊆ R.joints ∧
      ∀ w ∈ I ∪ U.lines, ∃ Y ∈ R.joints, height Y.x w = Y.z := by
  obtain ⟨C,Q,h⟩ := s.deck.east.endpoints s.param.tolerance (by linarith [s.param.tiny])
    (by norm_num) (show 2+t/50 ≤ 5 by linarith [s.param.tiny])
  have hend := h.end_height s.param.tolerance (by linarith [s.param.tiny]) le_rfl
  have he (v) (hv : v ∈ I ∪ U.lines) :
      9/10 < v.slope ∧ v.slope ≤ 3/2 ∧ -(1/100) < v.intercept ∧ v.intercept < 3/5 := by
    rcases mem_union.mp hv with hm | hm
    · obtain ⟨hh,hj,hi⟩ := hp.shallow v hm
      exact ⟨by linarith,by linarith,(abs_lt.mp hi).1,by linarith [abs_lt.mp hi]⟩
    · obtain ⟨hh,hj⟩ := hl.slopes v hm
      exact ⟨by linarith,hj,by linarith [(hl.intercept hm).1],(hl.intercept hm).2⟩
  refine ⟨Q,climb s.param hk le_rfl h ?_⟩
  intro w hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he _ hw
  have ht : 1 < C.x := by linarith [h.start,s.param.tiny]
  rw [h.finish,height,height]
  exact ⟨by linarith [s.param.tiny],
    by linarith [mul_lt_mul_of_pos_right h₁ (show 0 < C.x by linarith),abs_lt.mp h.close,s.param.tiny],
    by linarith [abs_lt.mp hend,s.param.tiny]⟩

theorem crossing_cost (hl : Left k U) (hr : Right t k Q B) (hi : I.card ≤ curved (J k) c)
    (hw : W.card ≤ q (J k)*c.T) (he : E.card ≤ q (J k)*c.T)
    (ha : A.lines.card = (W.card+1)*J k)
    (ht : Climb 1 t 5 k (E.card + (I ∪ U.lines).card + 2) Q R) :
    A.lines.card + R.lines.card + B.lines.card ≤ finalDemand (J k) c := by
  have hj : chords k ≤ J k := by unfold J; omega
  have hu := hl.shape.card.le.trans hj
  have hb := hr.shape.card.le.trans hj
  have hv := (card_union_le I U.lines).trans (Nat.add_le_add hi hu)
  have hc : W.card + 1 + (E.card + (I ∪ U.lines).card + 2) + 1 ≤
      2*q (J k)*c.T + curved (J k) c + J k + 4 := by rw [mul_assoc]; omega
  have := Nat.mul_le_mul_left (J k) hc
  unfold finalDemand
  linarith [ht.card]

theorem lower_cost (hr : Climb 1 t 5 k n Q R)
    (hg : G.card ≤ k) (hc : A.lines.card + R.lines.card + B.lines.card ≤ M) :
    (demand 1 A R G (returning B)).card ≤ M := by
  apply (demand_card 1 A G (returning B) hr).trans
  have := hr.arc.nonentry_card
  have : (returning B).card ≤ B.lines.card := card_filter_le _ _
  omega

theorem Final.size (s : Final k b M n L t D W E V S G I P X Q N A T R U B)
    (hf : D.F.card ≤ q (J k)^2*c.T) (hi : I.card ≤ curved (J k) c)
    (hc : A.lines.card + R.lines.card + B.lines.card ≤ finalDemand (J k) c)
    (hs : J k-k+g k*M ≤ q (J k)^2*c.m) : HasDrawing k (finalSize k c) := by
  apply s.drawing.mono
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (family_card _ _ _ _ _ _) (card_union_le _ _)).trans
  rw [s.route.down.card,s.left.shape.card,mul_comm M]
  have := s.route.depart.cost
  have : chords k ≤ J k := by unfold J; omega
  unfold finalSize
  omega
end Unbalanced.Closing

-- Unbalanced.Closing.Construction
namespace Unbalanced
open Finset Step Counts Closing
variable {k : ℕ} {c : Counts}

theorem Constructible.finish (hk : 3 ≤ k) (hc : Constructible k c)
    (hd : finalDemand (J k) c ≤ narrow k c)
    (hs : J k-k+g k*narrow k c ≤ q (J k)^2*c.m) : HasDrawing k (finalSize k c) := by
  have hk' : 0 < k := by omega
  obtain ⟨t,p⟩ := parameters (by norm_num : (0:ℚ) < 1) le_rfl
    (by norm_num : (2:ℚ) < 5/2) (by norm_num)
  obtain ⟨D₀,W,E,h₀⟩ := copies hk' (side_pos hk) p hc
  obtain ⟨D₁,P,X,A,V,G,h₁,hb₁,hf₁,hs₁,ha₁,hw,hn,hg⟩ :=
    h₀.toInput.depart p hk' (by norm_num : (-3:ℚ) ≤ -1) h₀.build
  have ht : origin.x < D₁.A.x := by
    rw [ha₁]
    change -1 < D₀.A.x
    linarith [abs_lt.mp (h₀.near _ h₀.pos.span.left).1]
  obtain ⟨D,h,hb,hf,hsrc,ha,hend⟩ := h₁.prepend hk' hb₁ (show OnH origin from rfl) ht
  have s : Setup k (5/2) t D W E V G P X A :=
    ⟨p,h,ha,by rw [hsrc,hs₁]; exact h₀.off,hw,by rw [hend]; exact hg⟩
  obtain ⟨N,I,hp⟩ := s.initialPart hb
  have hi : I.card ≤ curved (J k) c := by
    unfold curved
    have := connectors hk
    have := hp.cost
    omega
  obtain ⟨U,hl⟩ := Closing.left hk'
  obtain ⟨Q,R,hr,he,hcross⟩ := ascent s hk' hp hl
  obtain ⟨B,hB⟩ := Closing.right p hk' Q
  have hcost := crossing_cost hl hB hi h₀.first h₀.second hn hr
  have hm : 0 < narrow k c := by
    have hj := (J_bounds hk).1
    apply lt_of_lt_of_le _ hd
    unfold finalDemand
    positivity
  have hsig (w) (hm : w ∈ returning B) := hB.east p hr (mem_filter.mp hm).1 (mem_filter.mp hm).2
  obtain ⟨T,S,ht⟩ := route p h hw s.depart hr le_rfl he hsig hk hm
    (lower_cost hr hg.cost (hcost.trans hd)) (by rw [hsrc,hs₁,h₀.sources,mul_comm (narrow k c)]; exact hs)
  exact (Final.mk ha hp hl hB ht hcross).size (by rw [hf,hf₁]; exact h₀.fixed) hi hcost hs

theorem construction (k : ℕ) (hk : 3 ≤ k) : HasDrawing k (sizeBound 192 k) :=
  Counts.iterate hk (Constructible k) (Constructible.initial hk)
    (fun _ => Constructible.next hk) (fun _ => Constructible.finish hk)
end Unbalanced

namespace Unbalanced

open Finset

/-- 把格点嵌入实平面时保留方向行列式，因而保留两个严格半平面。 -/
noncomputable def intoPlane (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

theorem intoPlane_injective : Function.Injective intoPlane := by
  intro p q h
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst h))
    (Int.cast_injective (congrArg Prod.snd h))

theorem intoPlane_cross (p q r : ℤ × ℤ) :
    Green75.cross (intoPlane p) (intoPlane q) (intoPlane r) = (orient p q r : ℝ) := by
  simp [Green75.cross, intoPlane, orient]

theorem intoPlane_imbalance (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) :
    (Green75.imbalance (S.image intoPlane) (intoPlane p) (intoPlane q) : ℝ) =
      imbalance S p q := by
  unfold Green75.imbalance Green75.leftCount Green75.rightCount imbalance
  rw [filter_image, filter_image, card_image_of_injective _ intoPlane_injective,
    card_image_of_injective _ intoPlane_injective]
  simp only [intoPlane_cross, Int.cast_pos, Int.cast_lt_zero, Int.cast_abs,
    Int.cast_sub, Int.cast_natCast]

/-- 直接完成有理直线配置，无须把点数调整到给定值。 -/
theorem lattice_examples (k : ℕ) (hk : 3 ≤ k) :
    ∃ S : Finset (ℤ × ℤ), 2 ≤ S.card ∧ IsUnbalanced S k := by
  obtain ⟨W, E, s, a, b, n, _, tr, ends⟩ := construction k hk
  obtain ⟨T, _, hT, central⟩ := tr.complete ends
  obtain ⟨S, hS, hu⟩ := hT.to_lattice
  have := central.left
  exact ⟨S, by omega, hu⟩

end Unbalanced

open Finset Unbalanced in
private theorem exists_constant_disproof : ¬ (type_of% @Green75.green_75.variants.exists_constant) := by
  rintro ⟨C, hC⟩
  obtain ⟨S, hS, hu⟩ := lattice_examples (C + 3) (by omega)
  have hsize : 2 ≤ (S.image intoPlane).card := by
    rwa [card_image_of_injective _ intoPlane_injective]
  obtain ⟨u, huS, v, hvS, huv, h⟩ := hC (S.image intoPlane) hsize
  obtain ⟨p, hp, rfl⟩ := mem_image.mp huS
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hvS
  have hlow := hu p hp q hq (fun e => huv (congrArg intoPlane e))
  have hhigh := (Int.cast_le (R := ℝ)).mpr h
  rw [intoPlane_imbalance] at hhigh
  push_cast at hhigh hlow
  linarith

theorem OMA.disproof : ¬ (type_of% @Green75.green_75) :=
  fun h => exists_constant_disproof ⟨100, h⟩

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
