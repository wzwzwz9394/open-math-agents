import OMAStatements.S_mo_430630
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Set.Countable
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.GroupTheory.PushoutI
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Find
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Regular

/-!
A group with separate answers to the two topologizability questions.
The tree estimates use integral distances. The coordinate of a point
on an axis means the index of its nearest point on that axis.
-/

noncomputable section
namespace Bard
open scoped Classical
open Function Set

class Tree (V : Type) where
  d : V → V → ℤ
  nn (x y) : 0 ≤ d x y
  sym (x y) : d x y = d y x
  zero {x y} : d x y = 0 ↔ x = y
  tri (x y z) : d x z ≤ d x y + d y z
  step {x y} : x ≠ y → ∃ u, d x u = 1 ∧ d x y = d u y + 1
  flip {x y} : d x y = 1 → ∀ z, d x z ≠ d y z
  split {x y a b} : d a b = 1 → d x a < d x b → d y b < d y a →
    d x y = d x a + 1 + d y b

open Tree
variable {V : Type} [Tree V] {x y z u v : V}

@[simp] lemma dd (x : V) : d x x = 0 := zero.mpr rfl

lemma uniq (hz : d x z + d z y = d x y) (hu : d x u + d u y = d x y)
    (he : d x z = d x u) : z = u := by
  suffices ∀ n : ℕ, ∀ a : V, d a z = n → d a u = n →
      d a z + d z y = d a y → d a u + d u y = d a y → z = u by
    have hn := nn x z
    exact this (d x z).toNat x (by omega) (by omega) hz hu
  intro n
  induction n with
  | zero =>
    intro a h k _ _
    exact (zero.mp h).symm.trans (zero.mp k)
  | succ n ih =>
    intro a h k l m
    obtain ⟨b, e, f⟩ := step (x := a) (y := y) (by
      intro eq
      have := zero.mpr eq
      have := nn z y
      omega)
    have g (w : V) (p : d a w = (↑(n+1 : ℕ) : ℤ))
        (q : d a w + d w y = d a y) : d b w = n := by
      have := flip e w
      have := tri a b w
      have t := tri b a w
      rw [sym b a] at t
      by_contra hn
      have h1 : d w a < d w b := by rw [sym w a, sym w b]; omega
      have h2 : d y b < d y a := by rw [sym y b, sym y a]; omega
      have hu' := Tree.split e h1 h2
      rw [sym w a, sym y b] at hu'
      omega
    exact ih b (g z h l) (g u k m) (by have := g z h l; omega)
      (by have := g u k m; omega)

structure Axis (V : Type) [Tree V] where
  pt : ℤ → V
  unit (i : ℤ) : d (pt i) (pt (i+1)) = 1
  turn (i : ℤ) : pt i ≠ pt (i+2)

namespace Axis

variable (a b : Axis V)

lemma grow (x : V) {i : ℤ} (hi : d x (a.pt i) < d x (a.pt (i+1))) :
    d x (a.pt (i+1)) < d x (a.pt (i+2)) := by
  have e := a.unit (i+1)
  rw [show i+1+1 = i+2 by omega] at e
  have t := Tree.split (a.unit i) hi (y := a.pt (i+2)) (by
    rw [sym _ (a.pt (i+1)), sym _ (a.pt i), e]
    have := nn (a.pt i) (a.pt (i+2))
    have := mt zero.mp (a.turn i)
    have := flip (a.unit i) (a.pt (i+2))
    omega)
  rw [sym (a.pt (i+2)) (a.pt (i+1)), e] at t
  have := tri x (a.pt i) (a.pt (i+1))
  have := a.unit i
  omega

lemma nearest (x : V) : ∃ i : ℤ, ∀ j, d x (a.pt j) = d x (a.pt i) + |j-i| := by
  have ex : ∃ n : ℕ, ∃ i, (d x (a.pt i)).toNat = n := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec ex
  have small (j : ℤ) : d x (a.pt i) ≤ d x (a.pt j) := by
    have := Nat.find_min' ex (m := (d x (a.pt j)).toNat) ⟨j, rfl⟩
    have := nn x (a.pt j)
    omega
  have dif (j : ℤ) : d x (a.pt j) ≠ d x (a.pt (j+1)) := by
    rw [sym x _, sym x _]
    exact flip (a.unit j) x
  have up (n : ℕ) : d x (a.pt (i+n)) = d x (a.pt i) + n ∧
      d x (a.pt (i+n)) < d x (a.pt (i+n+1)) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero, true_and]
      exact lt_of_le_of_ne (small _) (dif i)
    | succ n ih =>
      push_cast
      rw [← add_assoc i]
      have := tri x (a.pt (i+n)) (a.pt (i+n+1))
      have := a.unit (i+n)
      refine ⟨by omega, ?_⟩
      simpa only [add_assoc, show (1:ℤ)+1=2 from rfl] using a.grow x ih.2
  have down (n : ℕ) : d x (a.pt (i-n)) = d x (a.pt i) + n ∧
      d x (a.pt (i-n)) < d x (a.pt (i-n-1)) := by
    induction n with
    | zero =>
      have := dif (i-1)
      rw [sub_add_cancel] at this
      simp only [Nat.cast_zero, sub_zero, add_zero, true_and]
      exact lt_of_le_of_ne (small _) this.symm
    | succ n ih =>
      push_cast
      rw [← sub_sub]
      have h₁ := a.unit (i-n-1)
      rw [sub_add_cancel, sym] at h₁
      have := tri x (a.pt (i-n)) (a.pt (i-n-1))
      refine ⟨by omega, ?_⟩
      have h₂ := dif (i-n-1-1)
      rw [sub_add_cancel] at h₂
      by_contra hn
      have h₃ := a.grow x (i := i-n-1-1) (by rw [sub_add_cancel]; omega)
      rw [sub_add_cancel, show i-(n : ℤ)-1-1+2=i-n by omega] at h₃
      omega
  refine ⟨i, fun j => ?_⟩
  rcases le_total i j with hj|hj
  · have := (up (j-i).toNat).1
    rw [show i+↑(j-i).toNat=j by omega] at this
    rw [abs_of_nonneg (by omega : 0 ≤ j-i)]
    omega
  · have := (down (i-j).toNat).1
    rw [show i-↑(i-j).toNat=j by omega] at this
    rw [abs_of_nonpos (by omega : j-i ≤ 0)]
    omega

def p (x : V) := (a.nearest x).choose

lemma dist (x : V) (i : ℤ) : d x (a.pt i) = d x (a.pt (a.p x)) + |i-a.p x| :=
  (a.nearest x).choose_spec i

lemma of_min {x : V} {i : ℤ} (h : ∀ j, d x (a.pt i) ≤ d x (a.pt j)) : a.p x = i := by
  have := h (a.p x)
  have := a.dist x i
  simp only [abs_eq_max_neg] at *; omega

@[simp] lemma proj (i : ℤ) : a.p (a.pt i) = i :=
  a.of_min fun j => by rw [dd]; exact nn _ _

@[simp] lemma line (i j : ℤ) : d (a.pt i) (a.pt j) = |j-i| := by
  simpa using a.dist (a.pt i) j

lemma through {x y : V} (h : a.p x < a.p y) {i : ℤ} (l : a.p x ≤ i) (r : i ≤ a.p y) :
    d x (a.pt i) + d (a.pt i) y = d x y := by
  have e := Tree.split (a.unit (a.p x)) (x := x) (y := y)
    (by have := a.dist x (a.p x + 1); simp only [abs_eq_max_neg] at *; omega)
    (by have := a.dist y (a.p x + 1); have := a.dist y (a.p x); simp only [abs_eq_max_neg] at *; omega)
  rw [sym _ y]
  have := a.dist y (a.p x + 1)
  have := a.dist x i
  have := a.dist y i
  simp only [abs_eq_max_neg] at *; omega

lemma gap {x y : V} (h : a.p x ≠ a.p y) :
    d x y = d x (a.pt (a.p x)) + |a.p x - a.p y| + d y (a.pt (a.p y)) := by
  rcases lt_or_gt_of_ne h with h|h
  · have t := a.through h le_rfl h.le
    rw [sym _ y] at t
    have := a.dist y (a.p x)
    omega
  · have t := a.through h le_rfl h.le
    rw [sym y x, sym (a.pt _) x] at t
    have := a.dist x (a.p y)
    rw [abs_sub_comm (a.p x)]
    omega

lemma lip (x y : V) : |a.p x - a.p y| ≤ d x y := by
  by_cases e : a.p x = a.p y
  · simpa [e] using nn x y
  have := a.gap e
  have := nn x (a.pt (a.p x))
  have := nn y (a.pt (a.p y))
  omega

lemma between (h : d x z + d z y = d x y) :
    min (a.p x) (a.p y) ≤ a.p z ∧ a.p z ≤ max (a.p x) (a.p y) := by
  by_cases h₁ : a.p x = a.p z
  · simp [h₁]
  by_cases h₂ : a.p z = a.p y
  · simp [h₂]
  have := a.gap h₁
  have := a.gap h₂
  have := nn z (a.pt (a.p z))
  have := tri x (a.pt (a.p x)) y
  have := a.dist y (a.p x)
  have := sym (a.pt (a.p x)) y
  simp only [abs_eq_max_neg] at *; omega

lemma interchange (x : V) (h : a.p x ≠ a.p (b.pt (b.p x))) :
    b.p x = b.p (a.pt (a.p x)) := by
  have e := a.gap h
  have t := a.dist (b.pt (b.p x)) (a.p x)
  have u := tri x (a.pt (a.p x)) (b.pt (b.p x))
  have f := sym (a.pt (a.p x)) (b.pt (b.p x))
  have := b.between (x := x) (z := a.pt (a.p x)) (y := b.pt (b.p x)) (by omega)
  rw [b.proj] at this
  omega
end Axis

namespace Axis
variable (a b : Axis V)

lemma segment {s t : ℤ} (h : a.p (b.pt s) < a.p (b.pt t)) :
    ∃ j : ℤ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ i : ℤ, a.p (b.pt s) ≤ i → i ≤ a.p (b.pt t) →
        a.pt i = b.pt (j+ε*i) := by
  let r := a.p (b.pt s)
  let m := d (b.pt s) (a.pt r)
  have key (i : ℤ) (l : r ≤ i) (u : i ≤ a.p (b.pt t)) :
      d (b.pt s) (a.pt i) = m + i - r ∧ 0 ≤ m + i - r ∧ m + i - r ≤ |t-s| := by
    have g := a.through h l u
    rw [b.line] at g
    have e := a.dist (b.pt s) i
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at e
    have := nn (b.pt s) (a.pt i)
    have := nn (a.pt i) (b.pt t)
    dsimp [m,r] at *
    omega
  rcases le_total s t with w|w
  · refine ⟨s + m - r, 1, .inl rfl, fun i l u => ?_⟩
    obtain ⟨e, hl, hu⟩ := key i l u
    apply uniq (a.through h l u)
    · rw [b.line, b.line, b.line, one_mul]
      simp only [abs_eq_max_neg] at *
      omega
    · rw [b.line, one_mul]
      simp only [abs_eq_max_neg] at *
      omega
  · refine ⟨s - m + r, -1, .inr rfl, fun i l u => ?_⟩
    obtain ⟨e, hl, hu⟩ := key i l u
    apply uniq (a.through h l u)
    · rw [b.line, b.line, b.line, neg_one_mul]
      simp only [abs_eq_max_neg] at *
      omega
    · rw [b.line, neg_one_mul]
      simp only [abs_eq_max_neg] at *
      omega
end Axis

variable {F : Type} [Group F] [MulAction F V]

class Rigid (F V : Type) [Group F] [Tree V] [MulAction F V] where
  iso (g : F) (x y : V) : d (g • x) (g • y) = d x y

open Rigid
variable [Rigid F V]

def Axis.shift (a : Axis V) (g : F) : Axis V where
  pt i := g • a.pt i
  unit i := (iso g _ _).trans (a.unit i)
  turn i h := a.turn i (MulAction.injective g h)

lemma Axis.shift_p (a : Axis V) (g : F) (x : V) : (a.shift g).p (g • x) = a.p x := by
  apply Axis.of_min
  intro j
  simp only [Axis.shift, iso]
  have := a.dist x j
  have := abs_nonneg (j - a.p x)
  omega

structure Wheel (F V : Type) [Group F] [Tree V] [MulAction F V] where
  a : Axis V
  r : F
  slide (i : ℤ) : r • a.pt i = a.pt (i+512)

namespace Wheel
variable (w : Wheel F V)

def shift (g : F) : Wheel F V where
  a := w.a.shift g
  r := g * w.r * g⁻¹
  slide i := by simp [Axis.shift, mul_smul, w.slide]

omit [Rigid F V] in
lemma slide_pow (i n : ℤ) : w.r ^ n • w.a.pt i = w.a.pt (i+512*n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, mul_smul, ih, w.slide]
    ring_nf
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, mul_smul,
      ih, inv_smul_eq_iff, w.slide]
    ring_nf

lemma proj_pow (x : V) (n : ℤ) : w.a.p (w.r ^ n • x) = w.a.p x + 512*n := by
  apply Axis.of_min
  intro j
  rw [← w.slide_pow, iso, show j = (j-512*n)+512*n by omega, ← w.slide_pow, iso]
  have := w.a.dist x (j-512*n)
  have := abs_nonneg (j - 512*n - w.a.p x)
  omega
end Wheel

/-- A family of relators with a prescribed orientation. -/
structure Mill (F V : Type) [Group F] [Tree V] [MulAction F V] [Rigid F V] where
  L : Set (Wheel F V)
  stable : ∀ {w}, w ∈ L → ∀ g, w.shift g ∈ L
  agree : ∀ {w b}, w ∈ L → b ∈ L → ∀ i j ε : ℤ, (ε = 1 ∨ ε = -1) →
    (∀ k : ℤ, 0 ≤ k → k ≤ 40 → w.a.pt (i+k) = b.a.pt (j+ε*k)) →
    ε = 1 ∧ w.r = b.r

inductive Red (J : Subgroup F) (U : Set (Wheel F V)) : F → F → Prop
  | done {j} : j ∈ J → Red J U 1 j
  | cons {r g} (w : Wheel F V) (n : ℤ) : w ∈ U → n ≠ 0 → w.r ≠ r →
      Red J U r g → Red J U w.r (w.r ^ n * g)

namespace Red
variable {J : Subgroup F} {U : Set (Wheel F V)} {r g : F}

omit [Rigid F V] in
lemma insertPow (out : ∀ w ∈ U, w.r ∉ J) {w : Wheel F V} (hw : w ∈ U)
    (n : ℤ) (h : Red J U r g) : ∃ s, Red J U s (w.r ^ n * g) := by
  by_cases hn : n = 0
  · exact ⟨r, by simpa [hn]⟩
  by_cases e : w.r = r
  · cases h with
    | done => exact (out _ hw (e.symm ▸ J.one_mem)).elim
    | @cons t f b m hb hm hne h =>
      rw [e, ← mul_assoc, ← zpow_add]
      by_cases he : n+m = 0
      · exact ⟨t, by simpa [he]⟩
      exact ⟨_, .cons b _ hb he hne h⟩
  exact ⟨_, .cons w _ hw hn e h⟩

lemma insertJ (stable : ∀ b ∈ U, ∀ j ∈ J, b.shift j ∈ U)
    {j : F} (hj : j ∈ J) (h : Red J U r g) : Red J U (j * r * j⁻¹) (j*g) := by
  induction h with
  | done h => simpa using Red.done (U := U) (J.mul_mem hj h)
  | @cons r g w n hw hn e _ ih =>
    have f : (w.shift j).r ^ n * (j*g) = j * (w.r ^ n * g) := by
      change (j*w.r*j⁻¹) ^ n * (j*g) = _
      rw [conj_zpow]
      group
    rw [← f]
    exact .cons _ _ (stable w hw j hj) hn (by simpa [Wheel.shift] using e) ih

def gen (J : Subgroup F) (U : Set (Wheel F V)) :=
  Subgroup.closure {g : F | g ∈ J ∨ ∃ w ∈ U, w.r = g}

omit [Rigid F V] in
lemma old : J ≤ gen J U := fun _ h => Subgroup.subset_closure (Or.inl h)
omit [Rigid F V] in
lemma new {w : Wheel F V} (h : w ∈ U) : w.r ∈ gen J U :=
  Subgroup.subset_closure (Or.inr ⟨w,h,rfl⟩)

lemma form (out : ∀ w ∈ U, w.r ∉ J)
    (stable : ∀ b ∈ U, ∀ j ∈ J, b.shift j ∈ U)
    (h : g ∈ gen J U) : ∃ r, Red J U r g := by
  unfold gen at h
  induction h using Subgroup.closure_induction_left with
  | one => exact ⟨_, .done J.one_mem⟩
  | mul_left x hx y _ ih =>
    obtain ⟨_, h⟩ := ih
    rcases hx with h' | ⟨w, hw, rfl⟩
    · exact ⟨_, insertJ stable h' h⟩
    simpa using insertPow out hw 1 h
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨_, h⟩ := ih
    rcases hx with h' | ⟨w, hw, rfl⟩
    · exact ⟨_, insertJ stable (J.inv_mem h') h⟩
    simpa using insertPow out hw (-1) h
end Red

namespace Mill
variable (m : Mill F V) {a b c : Wheel F V} {S : Set V} {J : Subgroup F}

def N := Red.gen ⊥ m.L

lemma nconj {g : F} (h : g ∈ m.N) (s : F) : s*g*s⁻¹ ∈ m.N := by
  unfold N Red.gen at h
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with h' | ⟨w, hw, rfl⟩
    · rw [Subgroup.mem_bot.mp h']
      simp
    exact Red.new (m.stable hw s)
  | one => simp
  | mul x y _ _ h k => simpa [mul_assoc] using m.N.mul_mem h k
  | inv x _ h => simpa [mul_assoc] using m.N.inv_mem h

lemma overlap (ha : a ∈ m.L) (hb : b ∈ m.L) (e : a.r ≠ b.r) (i j : ℤ) :
    |a.a.p (b.a.pt i) - a.a.p (b.a.pt j)| ≤ 40 := by
  have aux (s t : ℤ) (h : a.a.p (b.a.pt s) + 40 < a.a.p (b.a.pt t)) : False := by
    obtain ⟨l, ε, he, hf⟩ := a.a.segment b.a (s := s) (t := t) (by omega)
    refine e (m.agree ha hb (a.a.p (b.a.pt s)) (l+ε*a.a.p (b.a.pt s)) ε he ?_).2
    intro k hk hl
    rw [hf _ (by omega) (by omega), mul_add, add_assoc]
  have h₁ := not_lt.mp (aux i j)
  have h₂ := not_lt.mp (aux j i)
  rw [abs_le]
  omega

/-- The projection of a remote point onto a transverse line lies among
the projections of the first line itself. -/
lemma remote (ha : a ∈ m.L) (hb : b ∈ m.L) (e : a.r ≠ b.r) (x : V) (i j : ℤ)
    (h : 40 < |a.a.p x - a.a.p (b.a.pt i)|) :
    |b.a.p x - b.a.p (a.a.pt j)| ≤ 40 := by
  have f : a.a.p x ≠ a.a.p (b.a.pt (b.a.p x)) := by
    intro he
    rw [he] at h
    exact (not_lt_of_ge (m.overlap ha hb e _ _)) h
  rw [a.a.interchange b.a x f]
  exact m.overlap hb ha e.symm _ _

def Expanded (m : Mill F V) (J : Subgroup F) (S : Set V) : Set V :=
  {x | ∀ a ∈ m.L, a.r ∉ J → ∃ y ∈ S, ∃ z ∈ S,
      a.a.p y - 1 ≤ a.a.p x ∧ a.a.p x ≤ a.a.p z + 1}

def Hit (a : Wheel F V) (S : Set V) : Prop := ∃ i, a.a.pt i ∈ S

lemma outside (hc : ¬ Hit c (m.Expanded J S)) {x y : V}
    (hx : x ∈ m.Expanded J S) (hy : y ∈ m.Expanded J S) : c.a.p x = c.a.p y := by
  have f (u v : V) (hu : u ∈ m.Expanded J S) (hv : v ∈ m.Expanded J S)
      (h : c.a.p u < c.a.p v) : False := by
    refine hc ⟨c.a.p u, ?_⟩
    intro a ha he
    obtain ⟨i, hi, j, hj, l, r⟩ := hu a ha he
    obtain ⟨k, hk, t, ht, p, q⟩ := hv a ha he
    have := a.a.between (c.a.through h le_rfl h.le)
    rcases le_total (a.a.p u) (a.a.p v) with e|e
    · exact ⟨i, hi, t, ht, by omega, by omega⟩
    exact ⟨k, hk, j, hj, by omega, by omega⟩
  exact le_antisymm (not_lt.mp (f _ _ hy hx)) (not_lt.mp (f _ _ hx hy))

def selected (m : Mill F V) (J : Subgroup F) (T : Set V) :=
  {w | w ∈ m.L ∧ w.r ∉ J ∧ Hit w T}

def Far (m : Mill F V) (J : Subgroup F) (T : Set V) (x : V) (r : F) :=
  ∃ a ∈ m.selected J T, a.r = r ∧ ∀ y ∈ T, 350 ≤ |a.a.p x - a.a.p y|

lemma slide_far {T : Set V} (bound : ∀ b ∈ m.selected J T, ∀ x ∈ T, ∀ y ∈ T,
      |b.a.p x - b.a.p y| ≤ 82)
    (ha : a ∈ m.selected J T) {n : ℤ} (hn : n ≠ 0) {r : F} (e : a.r ≠ r)
    (h : x ∈ T ∨ m.Far J T x r) : m.Far J T (a.r ^ n • x) a.r := by
  refine ⟨a,ha,rfl,fun y hy => ?_⟩
  rw [a.proj_pow]
  have f : |a.a.p x - a.a.p y| ≤ 162 := by
    rcases h with hx | ⟨b,hb,rfl,hb'⟩
    · exact (bound a ha x hx y hy).trans (by decide)
    obtain ⟨i, hi⟩ := ha.2.2
    obtain ⟨j, hj⟩ := hb.2.2
    have g := m.remote hb.1 ha.1 e.symm x i j (by have := hb' _ hi; omega)
    have := bound a ha _ hj y hy
    simp only [abs_eq_max_neg] at *
    omega
  rw [abs_le] at f
  rw [abs_eq_max_neg]
  omega

omit [Rigid F V] in
lemma meet_aux {i j : ℤ} (h : c.a.p (a.a.pt i) < c.a.p (a.a.pt j)) :
    ∃ l t, c.a.pt l = a.a.pt t := by
  obtain ⟨l, ε, _, h'⟩ := c.a.segment a.a h
  exact ⟨_, _, h' _ le_rfl h.le⟩

lemma short_tail {T : Set V} (ha : a ∈ m.selected J T) (hc : c ∈ m.L)
    (hc' : c.r ∉ Red.gen J (m.selected J T)) (h : ∀ y ∈ T, c.a.p y = c.a.p z)
    {r : F} (e : a.r ≠ r) (hf : x ∈ T ∨ m.Far J T x r)
    (cross : ∃ l t, c.a.pt l = a.a.pt t) : |c.a.p x - c.a.p z| ≤ 40 := by
  rcases hf with hx | ⟨b,hb,rfl,f⟩
  · simp [h _ hx]
  obtain ⟨l,t,q⟩ := cross
  obtain ⟨i, hi⟩ := ha.2.2
  obtain ⟨j, hj⟩ := hb.2.2
  have e' : b.r ≠ c.r := fun eq => hc' (eq ▸ Red.new hb)
  rw [← h _ hj]
  refine m.remote hb.1 hc e' x l j ?_
  rw [q]
  have := f _ hi
  have := m.overlap hb.1 ha.1 e.symm t i
  simp only [abs_eq_max_neg] at *
  omega

def Fixed (J : Subgroup F) (T : Set V) :=
  ∀ j ∈ J, ∀ x ∈ T, j • x ∈ T

def Small (m : Mill F V) (J : Subgroup F) (S : Set V) (k : ℤ) :=
  ∀ a ∈ m.L, a.r ∉ J → ∀ x ∈ S, ∀ y ∈ S, |a.a.p x - a.a.p y| ≤ k

lemma red_estimate {r g : F} (h : Red J (m.selected J (m.Expanded J S)) r g)
    (fix : Fixed J (m.Expanded J S)) (bd : m.Small J (m.Expanded J S) 82)
    (hy : y ∈ m.Expanded J S) :
    ((g ∈ J ∧ g • y ∈ m.Expanded J S) ∨ m.Far J (m.Expanded J S) (g • y) r) ∧
    ∀ c ∈ m.L, c.r ∉ Red.gen J (m.selected J (m.Expanded J S)) →
      |c.a.p (g • y) - c.a.p y| ≤ 80 := by
  let T := m.Expanded J S
  let U := m.selected J T
  let K := Red.gen J U
  have constant (w : Wheel F V) (hw : w ∈ m.L) (hn : w.r ∉ K) (x : V) (hx : x ∈ T) :
      w.a.p x = w.a.p y :=
    m.outside (fun hit => hn (Red.new (show w ∈ U from
      ⟨hw, fun h' => hn (Red.old h'), hit⟩))) hx hy
  induction h with
  | done hj =>
    refine ⟨.inl ⟨hj, fix _ hj _ hy⟩, fun c hc hn => ?_⟩
    simp [constant c hc hn _ (fix _ hj _ hy)]
  | @cons r g a n ha hn e _ ih =>
    have h' := ih.1.imp_left And.right
    rw [mul_smul]
    refine ⟨.inr (m.slide_far (fun b hb => bd b hb.1 hb.2.1) ha hn e h'), ?_⟩
    intro c hc hk
    let f := a.r ^ n
    let b := c.shift f⁻¹
    have hf : f ∈ K := K.zpow_mem (Red.new ha) _
    have hb : b ∈ m.L := m.stable hc _
    have nb : b.r ∉ K := by
      intro he
      have := K.mul_mem (K.mul_mem hf he) (K.inv_mem hf)
      exact hk (by simpa [b, Wheel.shift, mul_assoc] using this)
    have eq (x : V) : b.a.p x = c.a.p (f • x) := by
      have := c.a.shift_p f⁻¹ (f • x)
      rwa [inv_smul_smul] at this
    change |c.a.p (f • (g • y)) - _| ≤ 80
    rw [← eq]
    by_cases same : b.a.p y = c.a.p y
    · rw [← same]
      exact ih.2 b hb nb
    obtain ⟨i, hi⟩ := ha.2.2
    have q : b.a.p (a.a.pt (i-512*n)) = c.a.p y := by
      rw [eq]
      dsimp [f]
      rw [a.slide_pow, sub_add_cancel]
      exact constant c hc hk _ hi
    have p := constant b hb nb _ hi
    have q' : b.a.p (a.a.pt i) ≠ b.a.p (a.a.pt (i-512*n)) := by
      rwa [p,q]
    have cross : ∃ l t, b.a.pt l = a.a.pt t :=
      (lt_or_gt_of_ne q').elim (fun t => meet_aux t) (fun t => meet_aux t)
    have h₁ := m.short_tail ha hb nb (constant b hb nb) e h' cross
    have ne : b.r ≠ a.r := fun t => nb (t.symm ▸ Red.new ha)
    have h₂ := m.overlap hb ha.1 ne i (i-512*n)
    rw [p,q] at h₂
    simp only [abs_eq_max_neg] at h₁ h₂ ⊢
    omega

lemma expand {v : V} (hfix : Fixed J S) (hsmall : m.Small J S 80) (hv : v ∈ S)
    (gre : ∀ g ∈ J, g ≠ 1 → ∃ w ∈ m.L, 350 ≤ |w.a.p (g • v) - w.a.p v|) :
    ∃ K : Subgroup F, ∃ S' : Set V, Fixed K S' ∧ m.Small K S' 80 ∧
    (∀ g ∈ K, g ≠ 1 → ∃ w ∈ m.L, 350 ≤ |w.a.p (g • v) - w.a.p v|) ∧
    (∀ x ∈ S, ∀ y, d x y ≤ 1 → y ∈ S') ∧ J ≤ K ∧
    ∀ a ∈ m.L, Hit a S → a.r ∈ K := by
  let T := m.Expanded J S
  let U := m.selected J T
  let K := Red.gen J U
  have sub (x : V) (hx : x ∈ S) (y : V) (hy : d x y ≤ 1) : y ∈ T := by
    intro a _ _
    have := abs_le.mp ((a.a.lip x y).trans hy)
    exact ⟨x,hx,x,hx,by omega,by omega⟩
  have incl : S ⊆ T := fun x hx => sub x hx x (by simp)
  have bd : m.Small J T 82 := by
    intro a ha he x hx y hy
    obtain ⟨i, hi, j, hj, u, w⟩ := hx a ha he
    obtain ⟨k, hk, t, ht, p, q⟩ := hy a ha he
    have := abs_le.mp (hsmall a ha he i hi t ht)
    have := abs_le.mp (hsmall a ha he k hk j hj)
    rw [abs_le]
    omega
  have fix : Fixed J T := by
    intro j hj x hx a ha hn
    have e : (a.shift j⁻¹).r ∉ J := by
      intro f
      have := J.mul_mem (J.mul_mem hj f) (J.inv_mem hj)
      exact hn (by simpa [Wheel.shift, mul_assoc] using this)
    obtain ⟨i, hi, k, hk, p, q⟩ := hx _ (m.stable ha _) e
    have eq (x : V) : (a.shift j⁻¹).a.p x = a.a.p (j • x) := by
      have := a.a.shift_p j⁻¹ (j • x)
      rwa [inv_smul_smul] at this
    simp only [eq] at p q
    exact ⟨_,hfix j hj _ hi,_,hfix j hj _ hk,p,q⟩
  have st : ∀ w ∈ U, ∀ j ∈ J, w.shift j ∈ U := by
    intro w hw j hj
    refine ⟨m.stable hw.1 j, fun h => hw.2.1 ?_, ?_⟩
    · have := J.mul_mem (J.mul_mem (J.inv_mem hj) h) hj
      simpa [Wheel.shift, mul_assoc] using this
    obtain ⟨i, hi⟩ := hw.2.2
    exact ⟨i,fix _ hj _ hi⟩
  have red {g : F} (hg : g ∈ K) := Red.form (fun w hw => hw.2.1) st hg
  refine ⟨K, {x | ∃ g ∈ K, ∃ y ∈ T, g • y = x}, ?_, ?_, ?_, ?_, Red.old, ?_⟩
  · rintro g hg _ ⟨h,hh,y,hy,rfl⟩
    exact ⟨_,K.mul_mem hg hh,_,hy,mul_smul _ _ _⟩
  · rintro c hc hn _ ⟨g,hg,x,hx,rfl⟩ _ ⟨k,hk,y,hy,rfl⟩
    have e : (c.shift k⁻¹).r ∉ K := by
      intro f
      have := K.mul_mem (K.mul_mem hk f) (K.inv_mem hk)
      exact hn (by simpa [Wheel.shift, mul_assoc] using this)
    have hc' := m.stable hc k⁻¹
    obtain ⟨r,hr⟩ := red (K.mul_mem (K.inv_mem hk) hg)
    have h := (m.red_estimate hr fix bd hx).2 _ hc' e
    have eq := m.outside (c := c.shift k⁻¹) (J := J) (S := S)
      (fun hit => e (Red.new (show c.shift k⁻¹ ∈ U from
        ⟨hc',fun w => e (Red.old w),hit⟩))) hx hy
    rw [eq, mul_smul] at h
    have f := c.a.shift_p k⁻¹ (k • y)
    rw [inv_smul_smul] at f
    change |(c.a.shift k⁻¹).p _ - (c.a.shift k⁻¹).p _| ≤ 80 at h
    rwa [Axis.shift_p, f] at h
  · intro g hg e
    obtain ⟨_,hr⟩ := red hg
    rcases (m.red_estimate hr fix bd (incl hv)).1 with h|⟨a,ha,_,f⟩
    · exact gre g h.1 e
    exact ⟨a,ha.1,f _ (incl hv)⟩
  · exact fun x hx y hy => ⟨1,K.one_mem,y,sub _ hx _ hy,one_smul _ _⟩
  · rintro a ha ⟨i,hi⟩
    by_cases h : a.r ∈ J
    · exact Red.old h
    exact Red.new (show a ∈ U from ⟨ha,h,i,incl hi⟩)

lemma kernel {g : F} (hg : g ∈ m.N) (e : g ≠ 1) (v : V) :
    ∃ w ∈ m.L, 350 ≤ |w.a.p (g • v) - w.a.p v| := by
  let Good := fun (J : Subgroup F) => ∀ g ∈ J, g ≠ 1 →
    ∃ w ∈ m.L, 350 ≤ |w.a.p (g • v) - w.a.p v|
  let Covers := fun (n : ℕ) (J : Subgroup F) =>
    ∀ a ∈ m.L, d (a.a.pt 0) v < n → a.r ∈ J
  have b (n : ℕ) : ∃ J S, Fixed J S ∧ m.Small J S 80 ∧ Good J ∧
      (∀ x, d x v ≤ n → x ∈ S) ∧ Covers n J := by
    induction n with
    | zero =>
      refine ⟨⊥, {v}, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj x hx
        simpa [Subgroup.mem_bot.mp hj]
      · intro a _ _ x hx y hy
        rw [Set.mem_singleton_iff.mp hx,Set.mem_singleton_iff.mp hy]
        simp
      · exact fun g hg h => (h (Subgroup.mem_bot.mp hg)).elim
      · intro x hx
        exact zero.mp (le_antisymm hx (nn _ _))
      · intro a _ h
        have := nn (a.a.pt 0) v
        omega
    | succ n ih =>
      obtain ⟨J,S,hf,hs,gg,ball,_⟩ := ih
      obtain ⟨K,T,f,s,r,l,_,q⟩ := m.expand hf hs (ball v (by simp)) gg
      refine ⟨K,T,f,s,r,?_,fun a ha h => q a ha ⟨0,ball _ (by omega)⟩⟩
      intro x hx
      by_cases u : x = v
      · exact l x (ball x (by simp [u])) x (by simp)
      obtain ⟨y,hy,p⟩ := step u
      exact l y (ball _ (by omega)) x (by rw [sym, hy])
  have z : ∃ n, ∀ J : Subgroup F, Covers n J → g ∈ J := by
    clear e
    unfold N Red.gen at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with h|⟨a,ha,rfl⟩
      · exact ⟨0,fun J _ => (show (⊥ : Subgroup F) ≤ J from bot_le) h⟩
      exact ⟨(d (a.a.pt 0) v).toNat+1,fun J h => h a ha (by omega)⟩
    | one => exact ⟨0,fun J _ => J.one_mem⟩
    | inv _ _ ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n,fun J hj => J.inv_mem (h J hj)⟩
    | mul _ _ _ _ ih ik =>
      obtain ⟨n,h⟩ := ih
      obtain ⟨k,t⟩ := ik
      exact ⟨n+k,fun J u => J.mul_mem (h J fun a ha d' => u a ha (by omega))
        (t J fun a ha d' => u a ha (by omega))⟩
  obtain ⟨n,h⟩ := z
  obtain ⟨J,_,_,_,gg,_,cov⟩ := b n
  exact gg g (h J cov) e

lemma short {g : F} {x : V} (h : d x (g • x) < 350) (hg : g ∈ m.N) : g = 1 := by
  by_contra hn
  obtain ⟨w,_,f⟩ := m.kernel hg hn x
  have := w.a.lip (g • x) x
  rw [sym] at this
  omega

lemma no_turn (ha : a ∈ m.L) {s : F} (hz : s • z = z) (hy : s • x = y)
    (l : a.a.p x + 40 ≤ a.a.p z) (r : a.a.p z + 40 ≤ a.a.p y) : False := by
  let i := a.a.p z
  have h := m.agree ha (m.stable ha s) i i (-1) (.inr rfl) (by
    intro k hk hl
    rw [neg_one_mul, ← sub_eq_add_neg]
    change a.a.pt (i+k) = s • a.a.pt (i-k)
    apply uniq (a.a.through (x := z) (y := y) (by omega) (by dsimp [i]; omega)
      (by dsimp [i]; omega))
    · have f := a.a.through (x := x) (y := z) (i := i-k)
        (by omega) (by dsimp [i]; omega) (by dsimp [i]; omega)
      rw [← hy, ← hz, iso, iso, iso, sym z _, sym _ x, sym z x, add_comm]
      exact f
    · have h₁ := a.a.dist z (i-k)
      have h₂ := a.a.dist z (i+k)
      have h₃ := iso s z (a.a.pt (i-k))
      rw [hz] at h₃
      dsimp [i] at *
      simp only [abs_eq_max_neg] at h₁ h₂
      omega)
  exact absurd h.1 (by decide)

lemma no_fold {s : F} (hz : s • z = z) (hy : s • x = y) (ha : a ∈ m.L)
    (far : 350 ≤ |a.a.p y - a.a.p x|) (l : |a.a.p x - a.a.p z| ≤ 256)
    (r : |a.a.p y - a.a.p z| ≤ 256) : False := by
  simp only [abs_eq_max_neg] at far l r
  rcases le_total (a.a.p x) (a.a.p y) with e|e
  · exact m.no_turn ha hz hy (by omega) (by omega)
  exact m.no_turn ha (inv_smul_eq_iff.mpr hz.symm)
    (inv_smul_eq_iff.mpr hy.symm) (by omega) (by omega)

lemma minimum {x y : V} (h : ∀ g ∈ m.N, d x y ≤ d x (g • y)) (ha : a ∈ m.L) :
    |a.a.p x - a.a.p y| ≤ 256 := by
  by_contra hn
  have hxy := a.a.gap (x := x) (y := y) (by intro e; simp [e] at hn)
  have f (n : ℤ) : |a.a.p x - a.a.p y| ≤ |a.a.p y + 512*n - a.a.p x| := by
    have g := h (a.r ^ n) (m.N.zpow_mem (Red.new ha) _)
    have t := tri x (a.a.pt (a.a.p x)) (a.r ^ n • y)
    have u := tri (a.a.pt (a.a.p x)) (a.r ^ n • a.a.pt (a.a.p y)) (a.r ^ n • y)
    rw [iso, a.slide_pow, Axis.line, sym _ y] at u
    omega
  have := f 1
  have := f (-1)
  simp only [abs_eq_max_neg] at *
  omega

lemma stable_min {x y : V} (h : ∀ g ∈ m.N, d x y ≤ d x (g • y)) (s : F) (ha : a ∈ m.L) :
    |a.a.p (s • x) - a.a.p (s • y)| ≤ 256 := by
  apply m.minimum _ ha
  intro g hg
  have := h _ (m.nconj hg s⁻¹)
  rw [iso, ← iso s⁻¹ (s • x), inv_smul_smul]
  simpa [mul_smul] using this

lemma folded {g u w : F} (h : ∀ k ∈ m.N, d x (g • x) ≤ d x (k • g • x))
    (hu : u • x = x) (hw : w • x = x) (he : u*g*w⁻¹*g⁻¹ ∈ m.N) :
    u*g*w⁻¹*g⁻¹ = 1 := by
  let k := u*g*w⁻¹*g⁻¹
  have e : k • g • x = u • g • x := by simp [k, mul_smul, inv_smul_eq_iff.mpr hw.symm]
  by_contra hn
  obtain ⟨a,ha,far⟩ := m.kernel he hn x
  have l := m.stable_min h u ha
  rw [hu, ← e] at l
  exact m.no_fold (s := k*u⁻¹) (z := k • g • x) (x := x) (y := k • x)
    (by rw [mul_smul, e, inv_smul_smul, e])
    (by rw [mul_smul, inv_smul_eq_iff.mpr hu.symm]) ha far l (m.stable_min h k ha)

end Mill

section Graph
open SimpleGraph
variable {W : Type} {G : SimpleGraph W}

def Cut (G : SimpleGraph W) (x y : W) :=
  ∃ p : W → Prop, p x ∧ ¬p y ∧ ∀ u v, G.Adj u v → p u → ¬p v → u = x ∧ v = y

lemma crossing (conn : G.Connected) {a b : W} {p : W → Prop}
    (e : G.Adj a b) (h : ∀ u v, G.Adj u v → p u → ¬p v → u = a ∧ v = b)
    {x y : W} (hx : p x) (hy : ¬p y) :
    G.dist x y = G.dist x a + 1 + G.dist b y := by
  have le : ∀ {u v : W} (w : G.Walk u v), p u → ¬p v →
      G.dist u a + 1 + G.dist b v ≤ w.length := by
    intro u v w
    induction w with
    | nil => exact fun f g => (g f).elim
    | @cons u v z f w ih =>
      intro l r
      rw [Walk.length_cons]
      by_cases q : p v
      · have := ih q r
        have g : G.dist u a ≤ G.dist u v + G.dist v a := conn.dist_triangle
        rw [dist_eq_one_iff_adj.mpr f] at g
        omega
      obtain ⟨rfl,rfl⟩ := h u v f l q
      have := dist_le w
      rw [dist_self]
      omega
  obtain ⟨w,hw⟩ := conn.exists_walk_length_eq_dist x y
  have := le w hx hy
  have t : G.dist x y ≤ G.dist x a + G.dist a y := conn.dist_triangle
  have q : G.dist a y ≤ G.dist a b + G.dist b y := conn.dist_triangle
  rw [dist_eq_one_iff_adj.mpr e] at q
  omega

abbrev treeOf (conn : G.Connected) (cut : ∀ x y, G.Adj x y → Cut G x y) : Tree W where
  d x y := G.dist x y
  nn x y := by simp
  zero := by intros; simp [conn _ _]
  sym x y := by rw [dist_comm]
  tri x y z := by exact_mod_cast (conn.dist_triangle (u := x) (v := y) (w := z))
  step {x y} h := by
    obtain ⟨w,hw⟩ := conn.exists_walk_length_eq_dist x y
    cases w with
    | nil => exact (h rfl).elim
    | @cons _ u _ e w =>
      rw [Walk.length_cons] at hw
      have := dist_le w
      have t : G.dist x y ≤ G.dist x u + G.dist u y := conn.dist_triangle
      rw [dist_eq_one_iff_adj.mpr e] at t
      exact ⟨u,by exact_mod_cast dist_eq_one_iff_adj.mpr e, by omega⟩
  flip {x y} h z := by
    have e : G.Adj x y := dist_eq_one_iff_adj.mp (by exact_mod_cast h)
    obtain ⟨p,hx,hy,f⟩ := cut _ _ e
    by_cases hz : p z
    · have t := crossing conn e f hz hy
      rw [dist_comm (v := x), dist_comm (v := y), dist_self] at t
      omega
    have t := crossing conn e f hx hz
    rw [dist_self] at t
    omega
  split {x y a b} h l r := by
    have e : G.Adj a b := dist_eq_one_iff_adj.mp (by exact_mod_cast h)
    obtain ⟨p,ha,hb,f⟩ := cut _ _ e
    have hx : p x := by
      by_contra hn
      have t := crossing conn e f ha hn
      rw [dist_comm (v := x), dist_comm (v := x)] at t
      omega
    have hy : ¬p y := by
      intro hn
      have := crossing conn e f hn hb
      omega
    rw [crossing conn e f hx hy, dist_comm (u := b) (v := y)]
    simp

lemma dist_map (conn : G.Connected) (f : W → W) (h : ∀ x y, G.Adj x y → G.Adj (f x) (f y))
    (x y : W) : G.dist (f x) (f y) ≤ G.dist x y := by
  obtain ⟨w,hw⟩ := conn.exists_walk_length_eq_dist x y
  let g : G →g G := ⟨f,fun e => h _ _ e⟩
  rw [← hw, ← Walk.length_map g]
  exact dist_le (w.map g)
end Graph

/-- Relative malnormality, also allowing equality. -/
def Mal (E A : Subgroup F) := ∀ s ∈ E, s ≠ 1 → ∀ g ∈ A, g*s*g⁻¹ ∈ E → g ∈ E

class Frame (F : Type) [Group F] where
  A : Bool → Subgroup F
  E : Subgroup F
  base (i) : E ≤ A i
  common {g} {i : Bool} : g ∈ A i → g ∈ A (!i) → g ∈ E
  mal (i) : Mal E (A i)
  gen (P : F → Prop) : P 1 → (∀ g, P g → ∀ i, ∀ u ∈ A i, P (g*u)) → ∀ g, P g
  color : ∃ p : F → Bool → Bool, (∀ g i, ∀ u ∈ A i, p (g*u) i = p g i) ∧
    ∀ g i, (p g i ≠ p g (!i) ↔ g ∈ E)

namespace Frame
variable [Frame F]

abbrev Vert (F : Type) [Group F] [Frame F] := Σ i, F ⧸ A i

def atV (g : F) (i : Bool) : Vert F := ⟨i, g⟩

lemma at_eq {g h : F} {i : Bool} : atV g i = atV h i ↔ g⁻¹*h ∈ A i := by
  simp only [atV, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  exact QuotientGroup.eq

lemma repV (x : Vert F) : ∃ g i, x = atV g i := by
  obtain ⟨i,t⟩ := x
  induction t using QuotientGroup.induction_on with
  | _ g => exact ⟨g,i,rfl⟩

@[simp] lemma act (g h : F) (i : Bool) : g • atV h i = atV (g*h) i := rfl

lemma typ {g h : F} {i j} (e : atV g i = atV h j) : i = j :=
  congrArg (fun x : Vert F => x.1) e

def graph (F : Type) [Group F] [Frame F] : SimpleGraph (Vert F) where
  Adj x y := ∃ g i, x = atV g i ∧ y = atV g (!i)
  symm := by constructor; rintro x y ⟨g,i,rfl,rfl⟩; exact ⟨g,!i,rfl,by simp⟩
  loopless := ⟨by
    rintro x ⟨g,i,rfl,h⟩
    have := typ h
    cases i <;> contradiction⟩

lemma adj (g : F) (i) : (graph F).Adj (atV g i) (atV g (!i)) := ⟨g,i,rfl,rfl⟩

lemma conn : (graph F).Connected := by
  have h : ∀ g : F, ∀ i, (graph F).Reachable (atV 1 false) (atV g i) := by
    apply gen
    · intro i
      cases i
      · exact .rfl
      exact (adj 1 false).reachable
    intro g hg j u hu i
    have e : atV g j = atV (g*u) j := at_eq.mpr (by simpa)
    have f := hg j
    rw [e] at f
    rcases show i = j ∨ i = !j by cases i <;> cases j <;> decide with rfl|rfl
    · exact f
    exact f.trans (adj _ _).reachable
  let _ : Nonempty (Vert F) := ⟨atV 1 false⟩
  constructor
  intro x y
  obtain ⟨g,i,rfl⟩ := repV x
  obtain ⟨k,j,rfl⟩ := repV y
  exact (h g i).symm.trans (h k j)

lemma cut : ∀ x y, (graph F).Adj x y → Cut (graph F) x y := by
  obtain ⟨p,s,t⟩ := color (F := F)
  rintro x y ⟨g,i,rfl,rfl⟩
  let b (x : Vert F) := ∃ h j, x = atV h j ∧ p (g⁻¹*h) j = p 1 i
  have f (h : F) (j) : b (atV h j) ↔ p (g⁻¹*h) j = p 1 i := by
    refine ⟨?_,fun e => ⟨h,j,rfl,e⟩⟩
    rintro ⟨k,l,e,q⟩
    obtain rfl := typ e
    have z := s (g⁻¹*h) j _ (at_eq.mp e)
    rw [mul_assoc,mul_inv_cancel_left] at z
    exact z.symm.trans q
  have e : p 1 i ≠ p 1 (!i) := (t _ i).mpr (Subgroup.one_mem _)
  refine ⟨b,(f _ _).mpr (by simp),fun h => e (by simpa using ((f _ _).mp h).symm),?_⟩
  rintro u v ⟨h,j,rfl,rfl⟩ h₁ h₂
  rw [f] at h₁ h₂
  have l := (t (g⁻¹*h) j).mp (fun eq => h₂ (eq.symm.trans h₁))
  have a (k) : atV h k = atV g k := (at_eq.mpr (base k l)).symm
  have z := s 1 j _ (base j l)
  rw [one_mul] at z
  have ji : j = i := by
    by_contra n
    have : j = !i := by cases i <;> cases j <;> simp_all
    rw [this] at z h₁
    exact e (h₁.symm.trans z)
  rw [ji]
  exact ⟨a _,a _⟩

instance : Tree (Vert F) := treeOf conn cut

lemma one_iff {x y : Vert F} : d x y = 1 ↔ (graph F).Adj x y := by
  change ((graph F).dist x y : ℤ) = 1 ↔ _
  rw [← SimpleGraph.dist_eq_one_iff_adj]
  omega

instance : Rigid F (Vert F) where
  iso g x y := by
    have aux (k : F) (u v : Vert F) : d (k • u) (k • v) ≤ d u v := by
      change ((graph F).dist _ _ : ℤ) ≤ ((graph F).dist _ _ : ℤ)
      exact_mod_cast dist_map conn (k • ·) (by
        rintro _ _ ⟨t,i,rfl,rfl⟩
        exact adj (k*t) i) u v
    apply le_antisymm (aux _ _ _)
    simpa using aux g⁻¹ (g • x) (g • y)

def vtx (F : Type) [Group F] [Frame F] (i : Bool) : Vert F := atV 1 i

@[simp] lemma actV (g : F) (i) : g • vtx F i = atV g i := by simp [vtx]

lemma fixes {g : F} {i} : g • vtx F i = vtx F i ↔ g ∈ A i := by
  rw [eq_comm,actV]
  simpa [vtx] using (at_eq (g := (1:F)) (h := g) (i := i))

lemma vertex_eq {g h : F} {i} (hg : atV g i = atV h i)
    (hh : atV g (!i) = atV h (!i)) : g⁻¹*h ∈ E :=
  common (at_eq.mp hg) (at_eq.mp hh)

lemma edge_rep {x : Vert F} {g : F} {i}
    (h : d (atV g i) x = 1) : ∃ k : F, atV k i = atV g i ∧ x = atV k (!i) := by
  obtain ⟨k,j,f,t⟩ := one_iff.mp h
  obtain rfl := typ f
  exact ⟨k,f.symm,t⟩

lemma fixed_segment {x y z : Vert F} {u : F} (hx : u • x = x)
    (hy : u • y = y) (h : d x z + d z y = d x y) : u • z = z := by
  have e := iso u x z
  have f := iso u z y
  rw [hx] at e
  rw [hy] at f
  exact uniq (by rw [e,f]; exact h) h e

lemma free_turn {u : F} {x y z : Vert F} (hx : u • x = x) (hy : u • y = y)
    (hz : u • z = z) (e : d y x = 1) (f : d y z = 1) (h : x ≠ z) : u = 1 := by
  obtain ⟨g,i,rfl,rfl⟩ := one_iff.mp e
  obtain ⟨k,hk,rfl⟩ := edge_rep f
  have g1 : g⁻¹*u*g ∈ E := by
    rw [mul_assoc]
    exact vertex_eq hy.symm hx.symm
  have k1 : k⁻¹*u*k ∈ E := by
    rw [mul_assoc]
    rw [← hk] at hy
    exact vertex_eq hy.symm hz.symm
  by_contra hu
  have l : g⁻¹*k ∈ E := mal i _ k1 (by
    intro eq
    have := congrArg (fun b => k*b*k⁻¹) eq
    exact hu (by simpa [mul_assoc] using this)) _ (at_eq.mp hk.symm)
    (by simpa [mul_assoc] using g1)
  exact h (at_eq.mpr (base _ l))

lemma fixed_pair {u g : F} {i} (hu : u ∈ A i) (hg : g ∉ A i)
    (hk : u • g • vtx F i = g • vtx F i) : u = 1 := by
  let x := vtx F i
  have ne : x ≠ g • x := fun e => hg (fixes.mp e.symm)
  obtain ⟨y,e,l⟩ := step ne
  have ny : y ≠ g • x := by
    intro h
    rw [h] at e
    obtain ⟨k,j,f,t⟩ := one_iff.mp e
    rw [actV] at t
    have a := typ f
    have b := typ t
    cases i <;> cases j <;> contradiction
  obtain ⟨z,f,t⟩ := step ny
  have hy := fixed_segment (fixes.mpr hu) hk (z := y) (by rw [e,add_comm]; exact l.symm)
  have hz := fixed_segment hy hk (z := z) (by rw [f,add_comm]; exact t.symm)
  exact free_turn (fixes.mpr hu) hy hz (by rw [sym]; exact e) f (by
    intro h
    change x = z at h
    rw [← h] at t
    rw [t] at l
    exact (show d x (g • x) < d x (g • x) + 1 + 1 by omega).ne l)

end Frame

namespace Amalgam
open Monoid.PushoutI Monoid

def toggle (D : Subgroup F) (i : Bool) (x : F) (b : Bool) :=
  if i = true ∧ x ∈ D then !b else b

@[simp] lemma twice (D : Subgroup F) (i) (x : F) (b) :
    toggle D i x (toggle D i x b) = b := by unfold toggle; split <;> simp

def run (D : Subgroup F) (i : Bool) (g : F) (p : F × Bool) :=
  (g*p.1, toggle D i (g*p.1) (toggle D i p.1 p.2))

def trans (D : Subgroup F) (i : Bool) : F →* Equiv.Perm (F × Bool) where
  toFun g :=
    { toFun := run D i g
      invFun := run D i g⁻¹
      left_inv := by rintro ⟨x,b⟩; simp [run]
      right_inv := by rintro ⟨x,b⟩; simp [run] }
  map_one' := by ext x <;> simp [Equiv.Perm.one_apply, run]
  map_mul' g h := by ext x <;> simp [Equiv.Perm.mul_apply, run, mul_assoc]

variable {H : Type} [Group H] {B : Bool → Type} [∀ i, Group (B i)]
variable (φ : ∀ i, H →* B i)

def liftPerm : PushoutI φ →* Equiv.Perm (PushoutI φ × Bool) :=
  lift (fun i => (trans (base φ).range i).comp (of i))
    ((trans (base φ).range false).comp (base φ)) (by
      intro i
      apply MonoidHom.ext
      intro g
      rw [MonoidHom.comp_apply,MonoidHom.comp_apply,of_apply_eq_base,MonoidHom.comp_apply]
      apply Equiv.ext
      rintro ⟨x,b⟩
      change run _ _ _ _ = run _ _ _ _
      have h : base φ g ∈ (base φ).range := ⟨_,rfl⟩
      have e := (base φ).range.mul_mem_cancel_left h (y := x)
      cases i <;> simp [run, toggle, e]
      split <;> simp_all)

lemma fst (g : PushoutI φ) (p : PushoutI φ × Bool) :
    ((liftPerm φ g) p).1 = g*p.1 := by
  induction g using PushoutI.induction_on generalizing p with
  | of i u => rw [liftPerm,lift_of]; rfl
  | base u => rw [liftPerm,lift_base]; rfl
  | mul x y f h => rw [map_mul,Equiv.Perm.mul_apply,f,h,mul_assoc]

def hue (g : PushoutI φ) (i : Bool) :=
  toggle (base φ).range i g⁻¹ ((liftPerm φ g⁻¹) (1,false)).2

lemma hue_mul (g : PushoutI φ) (i) (u : B i) :
    hue φ (g * of i u) i = hue φ g i := by
  unfold hue
  rw [mul_inv_rev, ← map_inv, map_mul, Equiv.Perm.mul_apply]
  have l (b : B i) : liftPerm φ (of i b) = trans (base φ).range i (of i b) := by
    rw [liftPerm,lift_of]; rfl
  rw [l]
  let p := liftPerm φ g⁻¹ (1,false)
  have hp : p.1 = g⁻¹ := by simp only [p, fst, mul_one]
  change toggle _ i _ (run _ i (of i u⁻¹) p).2 = _
  simp only [run,hp,twice,p]

lemma make (inj : ∀ i, Injective (φ i)) (mal : ∀ i, Mal (φ i).range ⊤) :
    ∃ t : Frame (PushoutI φ), t.E = (base φ).range ∧ ∀ i, t.A i = (of (φ := φ) i).range := by
  have b (i) : (base φ).range ≤ (of (φ := φ) i).range := by
    rintro _ ⟨h,rfl⟩
    exact ⟨φ i h,of_apply_eq_base _ _ _⟩
  have orig (i) (x : B i) : of (φ := φ) i x ∈ (base φ).range ↔ x ∈ (φ i).range := by
    constructor
    · rintro ⟨y,h⟩
      exact ⟨y,of_injective inj i ((of_apply_eq_base φ i y).trans h)⟩
    rintro ⟨y,rfl⟩
    exact ⟨y,(of_apply_eq_base φ i y).symm⟩
  refine ⟨⟨fun i => (of i).range, (base φ).range, b, ?_, ?_, ?_, ?_⟩,rfl,fun _ => rfl⟩
  · intro g i h f
    rw [← inf_of_range_eq_base_range inj (show i ≠ !i by cases i <;> decide)]
    exact ⟨h,f⟩
  · rintro i s hs hn _ ⟨x,rfl⟩ hk
    obtain ⟨y,rfl⟩ := b i hs
    apply (orig _ _).mpr
    refine mal i y ((orig _ _).mp hs) (fun e => hn (by rw [e,map_one])) x trivial ?_
    apply (orig _ _).mp
    simpa only [map_mul,map_inv]
  · intro P h l g
    suffices ∀ k, P k → P (k*g) by simpa using this 1 h
    induction g using PushoutI.induction_on with
    | of i x => exact fun k hk => l k hk i _ ⟨x,rfl⟩
    | base x => exact fun k hk => l k hk true _ (b true ⟨x,rfl⟩)
    | mul x y f t => exact fun k hk => by rw [← mul_assoc]; exact t _ (f _ hk)
  · refine ⟨hue φ,?_,?_⟩
    · rintro g i _ ⟨x,rfl⟩
      exact hue_mul φ g i x
    intro g i
    by_cases h : g ∈ (base φ).range <;> cases i <;> simp [hue,toggle,h]
end Amalgam

-- Checkpoint

open Frame

namespace QuotFacts
variable {F : Type} [Group F] [Frame F]
variable (m : Mill F (Frame.Vert F))

instance normalN : m.N.Normal where
  conj_mem n hn g := m.nconj hn g

def Q (m : Mill F (Frame.Vert F)) [h : m.N.Normal] := F ⧸ m.N
instance qGroup (m : Mill F (Frame.Vert F)) [_h : m.N.Normal] : Group (Q m) :=
  QuotientGroup.Quotient.group m.N

def qmk (m : Mill F (Frame.Vert F)) [_h : m.N.Normal] : F →* Q m := QuotientGroup.mk' m.N
def qA (m : Mill F (Frame.Vert F)) [_h : m.N.Normal] (i : Bool) : Subgroup (Q m) := (Frame.A i).map (qmk m)
def qE (m : Mill F (Frame.Vert F)) [_h : m.N.Normal] : Subgroup (Q m) := Frame.E.map (qmk m)

lemma memN_iff {x : F} : x ∈ m.N ↔ qmk m x = 1 := by
  rw [← QuotientGroup.ker_mk' m.N]
  rfl

lemma equal_memN {x y : F} (h : qmk m x = qmk m y) : x*y⁻¹ ∈ m.N := by
  apply (memN_iff (m := m)).mpr
  rw [map_mul,map_inv,h,mul_inv_cancel]

lemma short_fix {x : F} (hx : x ∈ m.N) (i : Bool) (hfix : x • vtx F i = vtx F i) :
    x = 1 := by
  apply m.short (x := vtx F i) (g := x) (by rw [hfix]; simp) hx

lemma mapA_inj (i : Bool) : Function.Injective ((qmk m).comp (Frame.A i).subtype) := by
  intro x y h
  have hn := equal_memN (m := m) h
  have hx : (x:F) • vtx F i = vtx F i := fixes.mpr x.property
  have hy : (y:F) • vtx F i = vtx F i := fixes.mpr y.property
  have hz : ((x:F)*(y:F)⁻¹) • vtx F i = vtx F i := by
    rw [mul_smul, inv_smul_eq_iff.mpr hy.symm, hx]
  have := short_fix m hn i hz
  apply Subtype.ext
  exact mul_inv_eq_one.mp this

lemma mapE_inj : Function.Injective ((qmk m).comp Frame.E.subtype) := by
  intro x y h
  have hn := equal_memN (m := m) h
  have hx : (x:F) • vtx F false = vtx F false := fixes.mpr (Frame.base false x.property)
  have hy : (y:F) • vtx F false = vtx F false := fixes.mpr (Frame.base false y.property)
  have hz : ((x:F)*(y:F)⁻¹) • vtx F false = vtx F false := by
    rw [mul_smul, inv_smul_eq_iff.mpr hy.symm, hx]
  have := short_fix m hn false hz
  apply Subtype.ext
  exact mul_inv_eq_one.mp this

lemma inter : qA m false ⊓ qA m true = qE m := by
  apply le_antisymm
  · rintro q ⟨⟨x,hx,rfl⟩,⟨y,hy,hq⟩⟩
    have hn := equal_memN (m := m) hq.symm
    have hx0 : (x:F) • vtx F false = vtx F false := fixes.mpr hx
    have hy1 : (y:F) • vtx F true = vtx F true := fixes.mpr hy
    have hnear : d (vtx F true) (((x:F)*(y:F)⁻¹) • vtx F true) ≤ 2 := by
      rw [mul_smul, inv_smul_eq_iff.mpr (fixes.mpr hy).symm]
      have e : d (vtx F false) (vtx F true) = 1 := by
        exact_mod_cast (one_iff.mpr (Frame.adj (F := F) (1:F) false))
      have ex : d (vtx F false) ((x:F) • vtx F true) = 1 := by
        rw [← hx0]
        exact (iso (x:F) _ _).trans e
      have t := tri (vtx F true) (vtx F false) ((x:F) • vtx F true)
      rw [sym (vtx F true) (vtx F false), e, ex] at t
      omega
    have hn1 : (x:F)*(y:F)⁻¹ = 1 := m.short (x := vtx F true) (g := (x:F)*(y:F)⁻¹) (by omega) hn
    have hxy : (x:F) = y := by exact mul_inv_eq_one.mp hn1
    have qx : qmk m (x:F) ∈ qA m false := ⟨(x:F), hx, rfl⟩
    have xe : (x:F) ∈ Frame.E := Frame.common hx (hxy ▸ hy)
    have qe : qmk m (x:F) ∈ qE m := ⟨(x:F), xe, rfl⟩
    exact qe
  · intro q h
    rcases h with ⟨z,hz,rfl⟩
    exact ⟨⟨z, (Frame.base false hz), rfl⟩, ⟨z, (Frame.base true hz), rfl⟩⟩

lemma mal (i : Bool) : Mal (qE m) (qA m i) := by
  intro s hs hs1 g hg hcon
  rcases hs with ⟨e,he,rfl⟩
  rcases hg with ⟨a,ha,rfl⟩
  rcases hcon with ⟨f,hf,hq⟩
  have hne : (e:F) ≠ 1 := by
    intro he1
    apply hs1
    simp [he1]
  have hn := equal_memN (m := m) hq
  have hz : (a*e*a⁻¹ : F) • vtx F i = vtx F i := by
    rw [mul_smul, inv_smul_eq_iff.mpr (fixes.mpr ha).symm,
      mul_smul, fixes.mpr (Frame.base i he), fixes.mpr ha]
  have hfix : (f*(a*e*a⁻¹)⁻¹ : F) • vtx F i = vtx F i := by
    rw [mul_smul, inv_smul_eq_iff.mpr hz.symm, fixes.mpr (Frame.base i hf)]
  have hn1 := m.short (x := vtx F i) (g := f*(a*e*a⁻¹)⁻¹) (by rw [hfix]; simp) hn
  have eq : a*e*a⁻¹ = f := (mul_inv_eq_one.mp hn1).symm
  have ae : (a:F) ∈ Frame.E := Frame.mal i e he hne a ha (by simpa [eq] using hf)
  exact ⟨a, ae, by simpa [eq]⟩

lemma generated :
    qA m false ⊔ qA m true = ⊤ := by
  apply le_antisymm le_top
  intro q _
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective m.N q
  let P : F → Prop := fun z => qmk m z ∈ qA m false ⊔ qA m true
  have hp : ∀ z, P z → ∀ i, ∀ u ∈ Frame.A i, P (z*u) := by
    intro z hz i u hu
    change qmk m z * qmk m u ∈ qA m false ⊔ qA m true
    apply (qA m false ⊔ qA m true).mul_mem (show qmk m z ∈ qA m false ⊔ qA m true from hz)
    cases i with
    | false => exact (le_sup_left : qA m false ≤ _) ⟨u,hu,rfl⟩
    | true => exact (le_sup_right : qA m true ≤ _) ⟨u,hu,rfl⟩
  have := Frame.gen (F := F) P (by simp [P]) hp x
  change P x
  exact this

end QuotFacts



namespace Markers

abbrev C := DihedralGroup 19
open DihedralGroup
open scoped BigOperators
abbrev rot : C := r 1
abbrev refl : C := sr 0
abbrev refl2 : C := rot * refl

lemma card_C : Fintype.card C = 38 := by
  simpa using (DihedralGroup.card (n := 19))

def marker (i : Int) : C :=
  let z := i % 512
  let q := z / 32
  let j := (z % 32) / 4
  if j = 0 then refl else if j = 1 then refl2 else
  if j = 3 then rot ^ (q.toNat + 1) else 1

def input (x y : C) (i : Nat) : C :=
  match i % 4 with
  | 0 => x
  | 1 => y
  | 2 => Inv.inv x
  | _ => y

def orderedProd (f : Nat -> C) : Nat -> C
  | 0 => 1
  | n+1 => orderedProd f n * f n

def markerBlock (q j : Nat) : C :=
  if j = 0 then refl else if j = 1 then refl2 else
  if j = 3 then rot ^ (q+1) else 1

def word (x y : C) : C :=
  orderedProd (fun q => orderedProd (fun j =>
    orderedProd (fun ss => input x y (32*q + 4*j + ss) * markerBlock q j) 4) 8) 16

lemma word_one : word 1 1 = rot ^ 12 := by decide

lemma rot_ne_one : Not (rot ^ 12 = 1) := by
  intro h
  have h' := congrArg DihedralGroup.equivSum h
  rw [DihedralGroup.one_def] at h'
  simp only [rot, DihedralGroup.r_pow, DihedralGroup.equivSum] at h'
  change Sum.inl (12 : ZMod 19) = Sum.inl (0 : ZMod 19) at h'
  have hz : Not ((12 : ZMod 19) = 0) := by decide
  exact hz (Sum.inl.inj h')

lemma centralizer_markers :
    forall c : C, c * refl = refl * c -> c * refl2 = refl2 * c -> c = 1 := by
  decide

def supportBit (i : Nat) : Bool :=
  (i / 4 == 0) || (i / 4 == 1) || (i / 4 == 3)

def supportCode (k : Nat) : List Bool :=
  (List.range 32).map (fun i => supportBit ((i+k) % 32))

def reverseCode (k : Nat) : List Bool :=
  (List.range 32).map (fun i => supportBit ((k+31-i) % 32))

def SupportShift (k : Fin 32) : Bool := supportCode k.val == supportCode 0

def SupportReverse (k : Fin 32) : Bool := reverseCode k.val == supportCode 0

lemma support_shift_one : supportCode 1 != supportCode 0 := by decide
lemma support_reverse_zero : reverseCode 0 != supportCode 0 := by decide

end Markers

namespace Positive

structure Retraction (F : Type) [Group F] where
  H : Subgroup F
  P : Submonoid F
  H_le_P : forall x : F, H.carrier x -> P.carrier x
  rho : MonoidHom P H
  section_map : forall h : H,
    rho (Subtype.mk (h : F) (H_le_P (h : F) h.property)) = h
  intersection : forall x : F, P.carrier x -> P.carrier (Inv.inv x) -> H.carrier x

def inverseMem (R : Retraction F) : Set F := {x | R.P.carrier (Inv.inv x)}
def intersectionSet (R : Retraction F) : Set F := Set.inter (R.P : Set F) (inverseMem R)

lemma intersection_eq (R : Retraction F) :
    intersectionSet R = (R.H : Set F) := by
  ext x
  change (R.P.carrier x /\ R.P.carrier (Inv.inv x)) <-> R.H.carrier x
  constructor
  exact fun hx => R.intersection x hx.1 hx.2
  exact fun hx => And.intro (R.H_le_P x hx)
    (R.H_le_P (Inv.inv x) (R.H.inv_mem hx))

lemma section_value (R : Retraction F) (h : R.H) :
    R.rho (Subtype.mk (h : F) (R.H_le_P (h : F) h.property)) = h := R.section_map h

structure Tower (F : Type) [Group F] where
  K : Nat -> Subgroup F
  mono : forall n, K n <= K (n+1)
  exhaustive : forall x : F, Exists (fun n => K n |>.carrier x)
  H : Subgroup F
  inner : forall n, H <= K n
  mal : forall n, Mal H (K n)

def stageMember (T : Tower F) (x : F) : Prop := Exists (fun n => T.K n |>.carrier x)

lemma stage_mono (T : Tower F) (n : Nat) : T.K n <= T.K (n+1) := T.mono n
lemma stage_H (T : Tower F) (n : Nat) : T.H <= T.K n := T.inner n

def baseRetraction (H : Subgroup F) : Retraction F where
  H := H
  P := H.toSubmonoid
  H_le_P := by intro x hx; exact hx
  rho := MonoidHom.mk' (fun x => Subtype.mk (x : F) x.property) (by intro x y; rfl)
  section_map := by intro h; rfl
  intersection := by intro x hx hxi; exact hx

lemma base_intersection (H : Subgroup F) :
    intersectionSet (baseRetraction H) = (H : Set F) := by
  simpa [baseRetraction] using intersection_eq (baseRetraction H)

lemma rho_one (R : Retraction F) : R.rho 1 = 1 := by exact map_one R.rho
lemma rho_mul (R : Retraction F) (x y : R.P) :
    R.rho (x*y) = R.rho x * R.rho y := by exact map_mul R.rho x y
lemma rho_mem (R : Retraction F) (x : R.P) : R.H.carrier (R.rho x) := (R.rho x).property

structure CompatibleRetraction (F : Type) [Group F] extends Retraction F where
  rho_coe : forall x : toRetraction.P, (toRetraction.rho x : F) = x

lemma CompatibleRetraction.injective_on_P
    (R : CompatibleRetraction F) : Function.Injective R.toRetraction.rho := by
  intro x y h
  apply Subtype.ext
  have hx := congrArg (fun z : R.toRetraction.H => (z : F)) h
  rw [R.rho_coe x, R.rho_coe y] at hx
  exact hx

lemma CompatibleRetraction.unit_mem (R : CompatibleRetraction F) (x : F)
    (hx : R.toRetraction.P.carrier x)
    (hxi : R.toRetraction.P.carrier (Inv.inv x)) :
    R.toRetraction.H.carrier x := R.toRetraction.intersection x hx hxi

lemma CompatibleRetraction.section_eq (R : CompatibleRetraction F) (h : R.toRetraction.H) :
    R.toRetraction.rho (Subtype.mk (h : F)
      (R.toRetraction.H_le_P (h : F) h.property)) = h := R.toRetraction.section_map h

end Positive


namespace Markers

lemma support_shift_unique : forall k : Fin 32, SupportShift k = true <-> k.val = 0 := by
  decide

lemma support_shift_nonzero : forall k : Fin 32, k.val != 0 -> SupportShift k = false := by
  decide

lemma support_reverse_none : forall k : Fin 32, SupportReverse k = false := by
  decide

lemma marker_block_zero (q : Nat) : markerBlock q 2 = 1 := by
  simp [markerBlock]

lemma marker_block_refl (q : Nat) : markerBlock q 0 = refl := by
  simp [markerBlock]

lemma marker_block_refl2 (q : Nat) : markerBlock q 1 = refl2 := by
  simp [markerBlock]

lemma marker_block_rot (q : Nat) : markerBlock q 3 = rot ^ (q+1) := by
  simp [markerBlock]

lemma marker_block_rot_ne_one {q : Fin 16} : Not (markerBlock q.val 3 = 1) := by
  fin_cases q <;> decide

lemma marker_block_rot_injective :
    Function.Injective (fun q : Fin 16 => markerBlock q.val 3) := by
  decide

lemma marker_block_tag_injective :
    forall q r : Fin 16, forall j k : Fin 8,
      markerBlock q.val j.val = markerBlock r.val k.val ->
      ((j.val = 0 /\ k.val = 0) \/ (j.val = 1 /\ k.val = 1) \/
       (j.val = 3 /\ k.val = 3 /\ q = r) \/
       ((j.val = 2 \/ j.val = 4 \/ j.val = 5 \/ j.val = 6 \/ j.val = 7) /\
        (k.val = 2 \/ k.val = 4 \/ k.val = 5 \/ k.val = 6 \/ k.val = 7))) := by
  decide

lemma marker_block_rows_distinct (q : Fin 16) :
    Not (markerBlock q.val 0 = markerBlock q.val 1) /\
    Not (markerBlock q.val 1 = markerBlock q.val 3) /\
    Not (markerBlock q.val 0 = markerBlock q.val 3) := by
  simp [markerBlock]
  decide

lemma marker_block_all_rows (q : Fin 16) :
    markerBlock q.val 0 = refl /\ markerBlock q.val 1 = refl2 /\
    markerBlock q.val 2 = 1 /\ markerBlock q.val 3 = rot ^ (q.val+1) /\
    markerBlock q.val 4 = 1 /\ markerBlock q.val 5 = 1 /\
    markerBlock q.val 6 = 1 /\ markerBlock q.val 7 = 1 := by
  simp [markerBlock]

lemma marker_frame_change (k : Fin 32) :
    SupportShift k = true \/ SupportReverse k = true -> k.val = 0 := by
  fin_cases k <;> decide

lemma marker_rotation_distinct (q r : Fin 16) (h : q != r) :
    Not (markerBlock q.val 3 = markerBlock r.val 3) := by
  have hqr : Not (q = r) := by
    intro e
    subst r
    simp at h
  intro e
  exact hqr (marker_block_rot_injective e)

lemma marker_periodic_rows (q : Fin 16) :
    (List.range 8).map (markerBlock q.val) =
      [refl, refl2, 1, rot ^ (q.val+1), 1, 1, 1, 1] := by
  fin_cases q <;> decide

end Markers

namespace Positive

inductive Path {V : Type} [Tree V] : V -> V -> Nat -> Prop
  | zero (x : V) : Path x x 0
  | succ {x y z : V} {n : Nat} : d x y <= 1 -> Path y z n -> Path x z (n+1)

lemma Path.dist_le {x y : V} {n : Nat} (h : Path x y n) : d x y <= n := by
  induction h with
  | zero => simp
  | @succ x y z n hxy hp ih =>
    have ht := tri x y z
    omega

lemma Path.dist_le_of_le_four {x y : V} {n : Nat}
    (h : Path x y n) (hn : n <= 4) : d x y <= 4 := by
  have hd := h.dist_le
  omega

lemma Path.dist_lt_M {x y : V} {n : Nat}
    (h : Path x y n) (hn : n <= 4) : d x y < 350 := by
  have hd := h.dist_le
  omega

lemma Path.zero_right (x : V) : Path x x 0 := Path.zero x

lemma Path.append {x y z : V} {m n : Nat} :
    Path x y m -> Path y z n -> Path x z (m+n) := by
  intro h
  induction h with
  | zero => intro hz; simpa using hz
  | @succ x y z n hxy hp ih =>
    intro hz
    simpa [Nat.succ_add] using Path.succ hxy (ih hz)

lemma Path.refl_dist (x y : V) (h : d x y = 0) : Path x y 0 := by
  have e : x = y := Tree.zero.mp h
  subst y
  exact Path.zero x

lemma path_four_bound {x y : V} (h : Path x y 4) : d x y <= 4 := h.dist_le

lemma path_four_lt_M {x y : V} (h : Path x y 4) : d x y < 350 := by
  exact h.dist_lt_M (by omega)

lemma path_bound_M {x y : V} {n : Nat} (h : Path x y n)
    (hn : n <= 349) : d x y < 350 := by
  have hd := h.dist_le
  omega


end Positive



namespace Concrete

variable {F V : Type} [Group F] [Tree V] [MulAction F V] [Rigid F V]

def relatorWords (m : Mill F V) : Set F :=
  {x | Exists (fun w => m.L w /\ w.r = x)}

lemma relator_memN (m : Mill F V) {w : Wheel F V} (hw : m.L w) :
    w.r ∈ m.N := by
  exact Red.new hw

lemma normalN (m : Mill F V) : m.N.Normal := by
  exact { conj_mem := fun n hn g => m.nconj hn g }

lemma normalClosure_eq_N (m : Mill F V) :
    Subgroup.normalClosure (relatorWords m) = m.N := by
  letI : m.N.Normal := normalN m
  refine le_antisymm
    (by
      apply Subgroup.normalClosure_le_normal
      intro x hx
      change Exists (fun w => m.L w /\ w.r = x) at hx
      apply Exists.elim hx
      intro w hw
      have hn := relator_memN m hw.1
      simpa [hw.2] using hn)
    (by
      unfold Mill.N Red.gen
      apply (Subgroup.closure_le _).2
      intro x hx
      change (⊥ : Subgroup F).carrier x \/
        Exists (fun w => m.L w /\ w.r = x) at hx
      cases hx with
      | inl hx =>
        have ex : x = 1 := Subgroup.mem_bot.mp hx
        simpa [ex] using m.N.one_mem
      | inr hx =>
        apply Exists.elim hx
        intro w hw
        exact Subgroup.subset_normalClosure (show x ∈ relatorWords m from
          Exists.intro w (And.intro hw.1 hw.2)))

lemma normalClosure_word (m : Mill F V) {w : Wheel F V} (hw : m.L w) :
    (Subgroup.normalClosure (relatorWords m)).carrier w.r := by
  rw [normalClosure_eq_N m]
  exact relator_memN m hw

lemma relator_conj (m : Mill F V) {w : Wheel F V} (hw : m.L w)
    (g : F) : m.N.carrier (g * w.r * Inv.inv g) := by
  exact m.nconj (relator_memN m hw) g

lemma normalClosure_is_normal (m : Mill F V) :
    (Subgroup.normalClosure (relatorWords m)).Normal := by
  exact Subgroup.normalClosure_normal

lemma normalClosure_mul (m : Mill F V) {x y : F}
    (hx : (Subgroup.normalClosure (relatorWords m)).carrier x)
    (hy : (Subgroup.normalClosure (relatorWords m)).carrier y) :
    (Subgroup.normalClosure (relatorWords m)).carrier (x * y) := by
  exact (Subgroup.normalClosure (relatorWords m)).mul_mem hx hy

lemma normalClosure_inv (m : Mill F V) {x : F}
    (hx : (Subgroup.normalClosure (relatorWords m)).carrier x) :
    (Subgroup.normalClosure (relatorWords m)).carrier (Inv.inv x) := by
  exact (Subgroup.normalClosure (relatorWords m)).inv_mem hx

lemma shift_shift (w : Wheel F V) (g h : F) :
    (w.shift g).shift h = w.shift (h*g) := by
  cases w with
  | mk a r hs =>
    simp [Wheel.shift, Axis.shift, mul_smul, mul_assoc]

def orbit (w : Wheel F V) : Set (Wheel F V) :=
  {u | Exists (fun g => u = w.shift g)}

lemma orbit_mem (w : Wheel F V) : orbit w w := by
  cases w with
  | mk a r hs =>
    apply Exists.intro 1
    simp [Wheel.shift, Axis.shift]

lemma orbit_stable (w : Wheel F V) :
    forall {u}, orbit w u -> forall g, orbit w (u.shift g) := by
  intro u hu g
  apply Exists.elim hu
  intro h hu
  subst u
  exact Exists.intro (g*h) (by rw [shift_shift])

def orbitAgree (w : Wheel F V) : Prop :=
  forall g h : F, forall i j e : Int,
    (e = 1 \/ e = -1) ->
    (forall k : Int, 0 <= k -> k <= 40 ->
      (w.shift g).a.pt (i+k) = (w.shift h).a.pt (j+e*k)) ->
    e = 1 /\ (w.shift g).r = (w.shift h).r

def orbitMill (w : Wheel F V) (ha : orbitAgree w) : Mill F V where
  L := orbit w
  stable := by
    intro u hu g
    exact orbit_stable w hu g
  agree := by
    intro u v hu hv i j e he hseg
    apply Exists.elim hu
    intro g hu
    apply Exists.elim hv
    intro h hv
    subst u
    subst v
    exact ha g h i j e he hseg

lemma orbitMill_mem (w : Wheel F V) (ha : orbitAgree w) :
    (orbitMill w ha).L w := by
  exact orbit_mem w

lemma orbitMill_relator (w : Wheel F V) (ha : orbitAgree w) :
    (orbitMill w ha).N.carrier w.r := by
  exact relator_memN (orbitMill w ha) (orbitMill_mem w ha)

structure Overlap30 (m : Mill F V) where
  bound : forall a b, m.L a -> m.L b -> Not (a.r = b.r) -> forall i j : Int,
    |a.a.p (b.a.pt i) - a.a.p (b.a.pt j)| <= 30

lemma overlap30_le40 (m : Mill F V) (D : Overlap30 m) {a b : Wheel F V}
    (ha : m.L a) (hb : m.L b) (hne : Not (a.r = b.r)) (i j : Int) :
    |a.a.p (b.a.pt i) - a.a.p (b.a.pt j)| <= 40 := by
  exact (D.bound a b ha hb hne i j).trans (by omega)

lemma overlap30_agrees_with_mill (m : Mill F V) (D : Overlap30 m) :
    forall a b, m.L a -> m.L b -> Not (a.r = b.r) -> forall i j : Int,
    |a.a.p (b.a.pt i) - a.a.p (b.a.pt j)| <= 40 := by
  intro a b ha hb hne i j
  exact overlap30_le40 m D ha hb hne i j

structure FrameCore (F : Type) [Group F] [Frame F] where
  C : Subgroup F
  C_le_E : C <= Frame.E
  malC : Mal Frame.E C

lemma FrameCore.conj_mem (F : Type) [Group F] [Frame F]
    (D : FrameCore F) {s g : F}
    (hs : Frame.E.carrier s) (hs1 : Not (s = 1))
    (hsg : Frame.E.carrier (g*s*Inv.inv g)) (hg : D.C.carrier g) :
    Frame.E.carrier g := by
  exact D.malC s hs hs1 g hg hsg

lemma FrameCore.C_in_A (F : Type) [Group F] [Frame F]
    (D : FrameCore F) (i : Bool) : D.C <= Frame.A i :=
  D.C_le_E.trans (Frame.base i)

lemma FrameCore.common (F : Type) [Group F] [Frame F]
    (D : FrameCore F) {x : F} {i : Bool}
    (hx : D.C.carrier x) : (Frame.A i).carrier x := by
  exact D.C_in_A F i hx

end Concrete


namespace Positive

lemma CompatibleRetraction.mem_H_iff (R : CompatibleRetraction F) {x : F}
    (hx : R.toRetraction.P.carrier x) :
    R.toRetraction.H.carrier x <->
      R.toRetraction.P.carrier (Inv.inv x) := by
  constructor
  exact fun h => R.toRetraction.H_le_P (Inv.inv x) (R.toRetraction.H.inv_mem h)
  exact fun h => R.toRetraction.intersection x hx h

lemma CompatibleRetraction.rho_coe_mul (R : CompatibleRetraction F)
    (x y : R.toRetraction.P) :
    ((R.toRetraction.rho (x*y) : R.toRetraction.H) : F) = (x*y : F) := by
  simp [map_mul, R.rho_coe x, R.rho_coe y]

lemma CompatibleRetraction.rho_coe_one (R : CompatibleRetraction F) :
    ((R.toRetraction.rho 1 : R.toRetraction.H) : F) = 1 := by
  simpa [R.rho_coe]

lemma Path.chain4 {x0 x1 x2 x3 x4 : V}
    (h01 : d x0 x1 <= 1) (h12 : d x1 x2 <= 1)
    (h23 : d x2 x3 <= 1) (h34 : d x3 x4 <= 1) :
    Path x0 x4 4 := by
  exact Path.succ h01 (Path.succ h12 (Path.succ h23 (Path.succ h34 (Path.zero x4))))

lemma Path.chain4_bound {x0 x1 x2 x3 x4 : V}
    (h01 : d x0 x1 <= 1) (h12 : d x1 x2 <= 1)
    (h23 : d x2 x3 <= 1) (h34 : d x3 x4 <= 1) :
    d x0 x4 < 350 := by
  exact (Path.chain4 h01 h12 h23 h34).dist_lt_M (by omega)

lemma Path.chain4_le {x0 x1 x2 x3 x4 : V}
    (h01 : d x0 x1 <= 1) (h12 : d x1 x2 <= 1)
    (h23 : d x2 x3 <= 1) (h34 : d x3 x4 <= 1) :
    d x0 x4 <= 4 := by
  exact (Path.chain4 h01 h12 h23 h34).dist_le

lemma Tower.mono_le (T : Tower F) {m n : Nat} (h : m <= n) : T.K m <= T.K n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact ih.trans (T.mono n)

lemma Tower.stageMember_one (T : Tower F) : stageMember T 1 := by
  exact Exists.intro 0 (T.K 0).one_mem

lemma Tower.stageMember_mul (T : Tower F) {x y : F}
    (hx : stageMember T x) (hy : stageMember T y) : stageMember T (x*y) := by
  apply Exists.elim hx
  intro m hm
  apply Exists.elim hy
  intro n hn
  apply Exists.intro (max m n)
  exact (T.K (max m n)).mul_mem
    ((T.mono_le (Nat.le_max_left m n)) hm)
    ((T.mono_le (Nat.le_max_right m n)) hn)

lemma Tower.stageMember_inv (T : Tower F) {x : F}
    (hx : stageMember T x) : stageMember T (Inv.inv x) := by
  apply Exists.elim hx
  intro n hn
  exact Exists.intro n ((T.K n).inv_mem hn)

def Tower.union (T : Tower F) : Subgroup F where
  carrier := {x | stageMember T x}
  one_mem' := T.stageMember_one
  mul_mem' := by
    intro x y hx hy
    exact T.stageMember_mul hx hy
  inv_mem' := by
    intro x hx
    exact T.stageMember_inv hx

lemma Tower.union_eq_top (T : Tower F) : T.union = (⊤ : Subgroup F) := by
  apply le_antisymm le_top
  intro x _
  exact T.exhaustive x

lemma Tower.union_mal (T : Tower F) : Mal T.H T.union := by
  intro s hs hne g hg hcon
  apply Exists.elim (T.exhaustive g)
  intro n hn
  exact T.mal n s hs hne g hn hcon

lemma Tower.union_mal_top (T : Tower F) : Mal T.H (⊤ : Subgroup F) := by
  rw [← T.union_eq_top]
  exact T.union_mal

end Positive

namespace QuotPositive

variable {F : Type} [Group F] [Frame F]
variable (m : Mill F (Frame.Vert F))

 def imageP (P : Submonoid F) [_h : m.N.Normal] : Submonoid (QuotFacts.Q m) :=
  P.map (QuotFacts.qmk m)

lemma imageP_mem (P : Submonoid F) [_h : m.N.Normal] {x : F}
    (hx : P.carrier x) : (imageP m P).carrier ((QuotFacts.qmk m x)) := by
  exact ⟨x, hx, rfl⟩

structure Descent (P : Submonoid F) [_h : m.N.Normal] where
  injective : forall x y : F, P.carrier x -> P.carrier y ->
    x * Inv.inv y ∈ m.N -> x = y

lemma descent_injective (P : Submonoid F) [_h : m.N.Normal]
    (D : Descent m P) :
    Function.Injective ((QuotFacts.qmk m).comp P.subtype) := by
  intro x y h
  apply Subtype.ext
  apply D.injective (x : F) (y : F) x.property y.property
  exact QuotFacts.equal_memN (m := m) h

lemma descent_mem_iff (P : Submonoid F) [_h : m.N.Normal]
    (D : Descent m P) (x : F) (hx : P.carrier x) :
    (QuotFacts.qmk m x ∈ imageP m P) <-> P.carrier x := by
  exact Iff.intro (fun _ => hx) (fun _ => imageP_mem m P hx)

lemma imageP_one (P : Submonoid F) [_h : m.N.Normal] :
    (imageP m P).carrier 1 := by
  exact ⟨1, P.one_mem, by simp⟩

lemma imageP_mul (P : Submonoid F) [_h : m.N.Normal] {x y : F}
    (hx : (imageP m P).carrier ((QuotFacts.qmk m x)))
    (hy : (imageP m P).carrier ((QuotFacts.qmk m y))) :
    (imageP m P).carrier ((QuotFacts.qmk m (x*y))) := by
  rcases hx with ⟨a, ha, hax⟩
  rcases hy with ⟨b, hb, hby⟩
  refine ⟨a*b, P.mul_mem ha hb, ?_⟩
  simp [hax, hby, map_mul]

lemma imageP_closed (P : Submonoid F) [_h : m.N.Normal] :
    forall x y, (imageP m P).carrier (x) -> (imageP m P).carrier (y) -> (imageP m P).carrier ((x*y)) := by
  intro x y hx hy
  exact (imageP m P).mul_mem hx hy

lemma quotient_positive_injective (P : Submonoid F) [_h : m.N.Normal]
    (D : Descent m P) {x y : F} (hx : P.carrier x) (hy : P.carrier y)
    (h : QuotFacts.qmk m x = QuotFacts.qmk m y) : x = y := by
  exact D.injective x y hx hy (QuotFacts.equal_memN (m := m) h)

end QuotPositive


namespace Markers

lemma support_shift_exact (k : Fin 32) :
    SupportShift k = true <-> k.val = 0 := support_shift_unique k

lemma support_reverse_excluded (k : Fin 32) :
    SupportReverse k = false := support_reverse_none k

lemma support_frame_unique (k : Fin 32)
    (h : SupportShift k = true \/ SupportReverse k = true) : k.val = 0 := by
  exact marker_frame_change k h

lemma rotation_tag_pairwise (q r : Fin 16) :
    q = r <-> markerBlock q.val 3 = markerBlock r.val 3 := by
  exact Iff.intro (fun h => by simpa [h]) (fun h => by
    by_contra hn
    have hb : q != r := by simp [hn]
    exact marker_rotation_distinct q r hb h)

lemma marker_block_support_rows (q : Fin 16) :
    markerBlock q.val 0 = refl /\ markerBlock q.val 1 = refl2 /\
    markerBlock q.val 2 = 1 /\ Not (markerBlock q.val 3 = 1) := by
  have h := marker_block_all_rows q
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
    (marker_block_rot_ne_one)))

end Markers

namespace Concrete

structure RelatorPair where
  x : Markers.C
  y : Markers.C

def unitPair : RelatorPair := { x := 1, y := 1 }
def pairWord (p : RelatorPair) : Markers.C := Markers.word p.x p.y

def pairWords (S : Set RelatorPair) : Set Markers.C :=
  {z | Exists (fun p => S p /\ pairWord p = z)}

lemma unitPair_word : pairWord unitPair = Markers.rot ^ 12 := by
  decide

lemma unitPair_nontrivial : Not (pairWord unitPair = 1) := by
  rw [unitPair_word]
  exact Markers.rot_ne_one

lemma pairWords_mem (S : Set RelatorPair) {p : RelatorPair} (hp : S p) :
    pairWords S (pairWord p) := by
  exact Exists.intro p (And.intro hp rfl)

lemma pairWords_unit (S : Set RelatorPair) (hS : S unitPair) :
    pairWords S (Markers.rot ^ 12) := by
  rw [← unitPair_word]
  exact pairWords_mem S hS

lemma pairWords_nonempty (S : Set RelatorPair) (hS : S unitPair) :
    Exists (fun z => pairWords S z /\ Not (z = 1)) := by
  exact Exists.intro (pairWord unitPair)
    (And.intro (pairWords_mem S hS) unitPair_nontrivial)

lemma pairWord_rotation (p : RelatorPair) :
    pairWord p = Markers.word p.x p.y := rfl

structure PairFamily where
  support : Set RelatorPair
  contains_unit : support unitPair

lemma PairFamily.nontrivial_word (S : PairFamily) :
    Exists (fun z => pairWords S.support z /\ Not (z = 1)) := by
  exact pairWords_nonempty S.support S.contains_unit

lemma PairFamily.word_mem (S : PairFamily) {p : RelatorPair}
    (hp : S.support p) : pairWords S.support (pairWord p) :=
  pairWords_mem S.support hp

lemma PairFamily.unit_tag (S : PairFamily) :
    pairWords S.support (Markers.rot ^ 12) :=
  pairWords_unit S.support S.contains_unit

end Concrete

namespace QuotPositive

variable {F : Type} [Group F] [Frame F]
variable (m : Mill F (Frame.Vert F))

lemma quotient_positive_unit (P : Submonoid F) [_h : m.N.Normal]
    (D : Descent m P) {x : F} (hx : P.carrier x)
    (h : QuotFacts.qmk m x = 1) : x = 1 := by
  apply D.injective x 1 hx P.one_mem
  have hn := QuotFacts.equal_memN (m := m) h
  simpa using hn

lemma quotient_positive_eq_of_equal (P : Submonoid F) [_h : m.N.Normal]
    (D : Descent m P) {x y : F} (hx : P.carrier x) (hy : P.carrier y)
    (h : QuotFacts.qmk m x = QuotFacts.qmk m y) : x = y := by
  exact D.injective x y hx hy (QuotFacts.equal_memN (m := m) h)

lemma imageP_contains_mul (P : Submonoid F) [_h : m.N.Normal]
    {x y : F} (hx : (imageP m P).carrier (QuotFacts.qmk m x))
    (hy : (imageP m P).carrier (QuotFacts.qmk m y)) :
    (imageP m P).carrier (QuotFacts.qmk m (x*y)) := by
  exact imageP_mul m P hx hy

lemma imageP_contains_one (P : Submonoid F) [_h : m.N.Normal] :
    (imageP m P).carrier 1 := imageP_one m P

end QuotPositive

namespace Positive

lemma Tower.stageMember_of_stage (T : Tower F) {n : Nat} {x : F}
    (hx : (T.K n).carrier x) : stageMember T x :=
  Exists.intro n hx

lemma Tower.stage_mem_union (T : Tower F) {n : Nat} {x : F}
    (hx : (T.K n).carrier x) : T.union.carrier x := by
  change stageMember T x
  exact Exists.intro n hx

lemma Tower.union_contains_stage (T : Tower F) (n : Nat) : T.K n <= T.union := by
  intro x hx
  exact Tower.stage_mem_union T hx

lemma Tower.exhaustive_union (T : Tower F) :
    forall x : F, T.union.carrier x := by
  intro x
  exact T.exhaustive x

lemma Tower.mal_stage (T : Tower F) (n : Nat) : Mal T.H (T.K n) :=
  T.mal n

lemma Tower.mal_union_top (T : Tower F) : Mal T.H (⊤ : Subgroup F) :=
  T.union_mal_top

end Positive


namespace ConcreteK0
open Monoid
open Monoid.PushoutI

def trivialHom (G : Type) [Monoid G] : MonoidHom PUnit G where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := by simp

def constOneHom (G H : Type) [Monoid G] [Monoid H] : MonoidHom G H where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := by simp

abbrev C19 := Markers.C
abbrev ZGroup := Multiplicative ℤ 
def k0Factors : Bool -> Type
  | false => C19
  | true => ZGroup

abbrev K0C := k0Factors false
abbrev K0T := k0Factors true

instance k0FactorGroup (i : Bool) : Group (k0Factors i) := by
  cases i
  case false => exact (inferInstance : Group C19)
  case true => exact (inferInstance : Group ZGroup)

def k0Maps : (i : Bool) -> MonoidHom PUnit.{1} (k0Factors i) := fun i =>
  match i with
  | false => trivialHom K0C
  | true => trivialHom K0T

abbrev K0 := Monoid.PushoutI k0Maps

def cGen : MonoidHom K0C K0 := Monoid.PushoutI.of (φ := k0Maps) false

def tGen : MonoidHom K0T K0 := Monoid.PushoutI.of (φ := k0Maps) true

def k0Erase : MonoidHom K0 K0C :=
  Monoid.PushoutI.lift
    (fun i => match i with
      | false => MonoidHom.id K0C
      | true => constOneHom K0T K0C)
    (trivialHom K0C) (by
      intro i
      cases i <;> ext x <;> cases x <;> rfl)

@[simp] lemma erase_c (x : K0C) : k0Erase (cGen x) = x := by
  unfold cGen k0Erase
  rw [Monoid.PushoutI.lift_of]
  rfl

@[simp] lemma erase_t (x : K0T) : k0Erase (tGen x) = 1 := by
  unfold tGen k0Erase
  rw [Monoid.PushoutI.lift_of]
  rfl

lemma cGen_injective : Function.Injective cGen := by
  change Function.Injective (Monoid.PushoutI.of (φ := k0Maps) false)
  exact Monoid.PushoutI.of_injective (fun i x y h => by cases x; cases y; rfl) false

lemma tGen_injective : Function.Injective tGen := by
  change Function.Injective (Monoid.PushoutI.of (φ := k0Maps) true)
  exact Monoid.PushoutI.of_injective (fun i x y h => by cases x; cases y; rfl) true

def tStep (n : Nat) : K0T := Multiplicative.ofAdd (n : ℤ)

def positive : Submonoid K0 :=
  Submonoid.closure
    (Set.union (Set.range cGen)
      {x | Exists (fun n : Nat => x = tGen (tStep n))})

def positiveRetraction : MonoidHom positive K0C :=
  k0Erase.comp positive.subtype

@[simp] lemma positiveRetraction_c (x : K0C) (hx : positive.carrier (cGen x)) :
    positiveRetraction (Subtype.mk (cGen x) hx) = x := by
  simp [positiveRetraction]

@[simp] lemma positiveRetraction_t (n : Nat)
    (hx : positive.carrier (tGen (tStep n))) :
    positiveRetraction (Subtype.mk (tGen (tStep n)) hx) = 1 := by
  simp [positiveRetraction]

lemma positive_one : positive.carrier (1 : K0) := positive.one_mem

lemma positive_mul {x y : K0} (hx : positive.carrier x) (hy : positive.carrier y) :
    positive.carrier (x * y) := positive.mul_mem hx hy

end ConcreteK0


namespace OmegaOneTower
open ConcreteK0
open Monoid.PushoutI

abbrev Rank : Type := Ordinal.ToType (Ordinal.omega 1)
abbrev Earlier (i : Rank) := Set.Iio i
abbrev StageIndex (i : Rank) := Option (Earlier i)

def factor (i : Rank) : StageIndex i -> Type
  | none => K0C
  | some _ => ZGroup

instance factorGroup (i : Rank) (k : StageIndex i) : Group (factor i k) := by
  cases k with
  | none => exact (inferInstance : Group K0C)
  | some q => exact (inferInstance : Group ZGroup)

def maps (i : Rank) : (k : StageIndex i) -> MonoidHom (PUnit.{1}) (factor i k)
  | none => by
      change MonoidHom (PUnit.{1}) K0C
      exact trivialHom K0C
  | some q => by
      change MonoidHom (PUnit.{1}) ZGroup
      exact trivialHom ZGroup

abbrev stage (i : Rank) := Monoid.PushoutI (maps i)

instance rankNonempty : Nonempty Rank :=
  Ordinal.nonempty_toType_iff.mpr (ne_of_gt (Ordinal.omega_pos 1))

abbrev cGen (i : Rank) : MonoidHom K0C (stage i) :=
  Monoid.PushoutI.of (φ := maps i) none
abbrev zGen (i : Rank) (j : Earlier i) : MonoidHom ZGroup (stage i) :=
  Monoid.PushoutI.of (φ := maps i) (some j)

lemma stage_factor_injective (i : Rank) (k : StageIndex i) :
    Function.Injective (Monoid.PushoutI.of (φ := maps i) k) := by
  exact Monoid.PushoutI.of_injective (fun k x y h => by
    cases x
    cases y
    rfl) k

def indexMap {i j : Rank} (h : i <= j) : StageIndex i -> StageIndex j
  | none => none
  | some q =>
      some (Subtype.mk q.1 (show q.1 ∈ Earlier j from by
        change q.1 < j
        exact (show q.1 < i from q.2).trans_le h))

def factorMap {i j : Rank} (h : i <= j) (k : StageIndex i) :
    MonoidHom (factor i k) (factor j (indexMap h k)) := by
  cases k with
  | none => exact MonoidHom.id K0C
  | some q => exact MonoidHom.id ZGroup

lemma factorMap_unit {i j : Rank} (h : i <= j) (k : StageIndex i) :
    factorMap h k ((maps i k) PUnit.unit) =
      (maps j (indexMap h k)) PUnit.unit := by
  cases k <;> rfl

def transition {i j : Rank} (h : i <= j) : MonoidHom (stage i) (stage j) :=
  Monoid.PushoutI.lift
    (fun k => (Monoid.PushoutI.of (φ := maps j) (indexMap h k)).comp (factorMap h k))
    (Monoid.PushoutI.base (maps j)) (by
      intro k
      cases k with
      | none =>
          ext x
          cases x
          change Monoid.PushoutI.of (φ := maps j) (indexMap h none)
              (factorMap h none ((maps i none) PUnit.unit)) =
            (Monoid.PushoutI.base (maps j)) PUnit.unit
          rw [factorMap_unit]
          exact Monoid.PushoutI.of_apply_eq_base (maps j)
            (indexMap h none) PUnit.unit
      | some q =>
          ext x
          cases x
          change Monoid.PushoutI.of (φ := maps j) (indexMap h (some q))
              (factorMap h (some q) ((maps i (some q)) PUnit.unit)) =
            (Monoid.PushoutI.base (maps j)) PUnit.unit
          rw [factorMap_unit]
          exact Monoid.PushoutI.of_apply_eq_base (maps j)
            (indexMap h (some q)) PUnit.unit)

@[simp] lemma transition_of {i j : Rank} (h : i <= j) (k : StageIndex i)
    (x : factor i k) :
    transition h (Monoid.PushoutI.of (φ := maps i) k x) =
      Monoid.PushoutI.of (φ := maps j) (indexMap h k) (factorMap h k x) := by
  simp [transition]


lemma transition_self_apply (i : Rank) (x : stage i) :
    transition (le_refl i) x = x := by
  induction x using Monoid.PushoutI.induction_on with
  | of k x =>
      rw [transition_of]
      cases k <;> rfl
  | base x => simp [transition]
  | mul x y hx hy => simp [map_mul, hx, hy]

lemma transition_comp_apply {i j k : Rank} (hij : i <= j) (hjk : j <= k)
    (x : stage i) :
    transition hjk (transition hij x) = transition (hij.trans hjk) x := by
  induction x using Monoid.PushoutI.induction_on with
  | of q x =>
      rw [transition_of, transition_of, transition_of]
      cases q <;> rfl
  | base x => simp [transition]
  | mul x y hx hy => simp [map_mul, hx, hy]

def systemHom : ∀ ⦃i j : Rank⦄, i ≤ j → stage i →* stage j :=
  fun {_ _} h => transition h

def systemMap : ∀ ⦃i j : Rank⦄, i ≤ j → stage i →* stage j :=
  fun {_ _} h => transition h

instance transitionDirectedSystem :
    DirectedSystem stage (fun i j h => systemHom h) where
  map_self := by
    intro i x
    exact transition_self_apply i x
  map_map := by
    intro i j k hij hjk x
    exact transition_comp_apply hij hjk x

abbrev G := DirectLimit stage (fun i j h => systemHom h)

def ι (i : Rank) : stage i →* G where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def i x y).symm

lemma ι_compat {i j : Rank} (h : i <= j) (x : stage i) :
    ι j (transition h x) = ι i x := by
  exact DirectLimit.mk_apply _ _ x h

lemma G_exists_stage (x : G) : ∃ i : Rank, ∃ y : stage i, x = ι i y := by
  exact DirectLimit.exists_eq_mk (f := fun i j h => systemHom h) x

lemma G_countable_subset (S : Set G) (hS : S.Countable) :
    ∃ i : Rank, S ⊆ Set.range (ι i) := by
  classical
  by_cases hne : S.Nonempty
  · let e : ℕ → G := Set.enumerateCountable hS (Classical.choose hne)
    have he : ∀ n, e n ∈ S := by
      intro n
      exact Set.enumerateCountable_mem hS (Classical.choose_spec hne) n
    choose r y hr using fun n => G_exists_stage (e n)
    have hb : ∀ n, (r n : Ordinal) < Ordinal.omega 1 := by
      intro n
      exact (r n).toOrd.property
    have hs : iSup (fun n => (r n : Ordinal)) < Ordinal.omega 1 :=
      Ordinal.iSup_lt_omega_one hb
    let i : Rank := Ordinal.ToType.mk ⟨iSup (fun n => (r n : Ordinal)), hs⟩
    refine ⟨i, ?_⟩
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_range.1
      (Set.subset_range_enumerate hS (Classical.choose hne) hx)
    have hri : r n ≤ i := by
      have hrn : (r n).toOrd ≤
          (⟨iSup (fun m => (r m : Ordinal)), hs⟩ : Set.Iio (Ordinal.omega 1)) :=
        Ordinal.le_iSup (fun m => (r m : Ordinal)) n
      simpa [i] using (Ordinal.ToType.mk.le_iff_le).2 hrn
    refine ⟨transition hri (y n), ?_⟩
    change ι i (transition hri (y n)) = x
    rw [ι_compat]
    exact (hr n).symm.trans hn
  · refine ⟨Classical.choice rankNonempty, ?_⟩
    intro x hx
    exact False.elim (hne ⟨x, hx⟩)

def retractFactor {i j : Rank} (h : i <= j) (k : StageIndex j) :
    MonoidHom (factor j k) (stage i) :=
  match k with
  | none => cGen i
  | some q =>
      if hq : q.1 ∈ Earlier i then zGen i ⟨q.1, hq⟩
      else constOneHom ZGroup (stage i)

def retract {i j : Rank} (h : i <= j) : stage j →* stage i :=
  Monoid.PushoutI.lift
    (fun k => retractFactor h k) (Monoid.PushoutI.base (maps i)) (by
      intro k
      cases k with
      | none =>
          ext x
          cases x
          rw [MonoidHom.comp_apply]
          change (cGen i) ((maps j none) PUnit.unit) =
            (Monoid.PushoutI.base (maps i)) PUnit.unit
          calc
            cGen i ((maps j none) PUnit.unit) = cGen i 1 := by rfl
            _ = 1 := map_one _
            _ = (Monoid.PushoutI.base (maps i)) PUnit.unit :=
              (map_one _).symm
      | some q =>
          ext x
          cases x
          rw [MonoidHom.comp_apply]
          change retractFactor h (some q) ((maps j (some q)) PUnit.unit) =
            (Monoid.PushoutI.base (maps i)) PUnit.unit
          calc
            retractFactor h (some q) ((maps j (some q)) PUnit.unit) =
                retractFactor h (some q) 1 := by rfl
            _ = 1 := map_one _
            _ = (Monoid.PushoutI.base (maps i)) PUnit.unit :=
              (map_one _).symm)

@[simp] lemma retract_of {i j : Rank} (h : i <= j) (k : StageIndex j)
    (x : factor j k) :
    retract h (Monoid.PushoutI.of (φ := maps j) k x) = retractFactor h k x := by
  simp [retract]

lemma retract_transition_apply {i j : Rank} (h : i <= j) (x : stage i) :
    retract h (transition h x) = x := by
  induction x using Monoid.PushoutI.induction_on with
  | of k x =>
      rw [transition_of, retract_of]
      cases k with
      | none =>
          change (cGen i) x = Monoid.PushoutI.of (φ := maps i) none x
          rfl
      | some q =>
          have hq : q.1 ∈ Earlier i := q.2
          have hrf : retractFactor h (indexMap h (some q)) = zGen i q := by
            simp [retractFactor, indexMap, hq]
            rfl
          rw [hrf]
          change (zGen i q) x = Monoid.PushoutI.of (φ := maps i) (some q) x
          rfl
  | base x => simp [transition, retract]
  | mul x y hx hy => simp [map_mul, hx, hy]

lemma transition_injective {i j : Rank} (h : i <= j) :
    Function.Injective (transition h) := by
  intro x y he
  have := congrArg (retract h) he
  simpa [retract_transition_apply] using this

lemma ι_injective (i : Rank) : Function.Injective (ι i) := by
  intro x y h
  exact DirectLimit.mk_injective (fun i j h => systemHom h)
    (fun i j hij => by simpa [systemHom] using transition_injective hij) i h


end OmegaOneTower

/-!
## Stage 2I: abstract positive-cone and topology interface

The concrete small-cancellation construction supplies these data.  The definitions
below isolate the exact algebraic obligations needed by the two topology arguments,
so that the final logical disproof does not depend on informal coercions between
neighbourhood bases and topology witnesses.
-/
namespace Stage2I

open Set

variable {X : Type*} [Group X]

def TS_topologizable (X : Type*) [Group X] : Prop :=
  ∃ t : TopologicalSpace X,
    @T2Space X t ∧ @ContinuousMul X t (inferInstance : Mul X) ∧
      ¬ @DiscreteTopology X t

def TG_topologizable (X : Type*) [Group X] : Prop :=
  ∃ t : TopologicalSpace X,
    @T2Space X t ∧ @IsTopologicalGroup X t (inferInstance : Group X) ∧
      ¬ @DiscreteTopology X t

def BardylaStatement : Prop :=
  ∀ (X : Type) [Group X], TS_topologizable X → TG_topologizable X

def leftCoset (g : X) (P : Submonoid X) : Set X :=
  {z | ∃ p, p ∈ P ∧ z = g * p}

lemma mem_leftCoset_iff (g z : X) (P : Submonoid X) :
    z ∈ leftCoset g P ↔ ∃ p, p ∈ P ∧ z = g * p := Iff.rfl

lemma leftCoset_self (g : X) (P : Submonoid X) : g ∈ leftCoset g P := by
  exact ⟨1, P.one_mem, by simp⟩

structure PositiveConeData (X : Type*) [Group X] where
  index : Type
  P : index → Submonoid X
  directed : ∀ i j, ∃ k, P k ≤ P i ∧ P k ≤ P j
  conjugation : ∀ i (g : X) {p : X}, p ∈ P i → g⁻¹ * p * g ∈ P i
  nontrivial : ∀ i, ∃ p, p ∈ P i ∧ p ≠ 1

lemma PositiveConeData.coset_mul_mem (D : PositiveConeData X)
    {i : D.index} {a b x y : X} (hx : x ∈ leftCoset a (D.P i))
    (hy : y ∈ leftCoset b (D.P i)) :
    x * y ∈ leftCoset (a * b) (D.P i) := by
  rcases hx with ⟨p, hp, rfl⟩
  rcases hy with ⟨q, hq, rfl⟩
  refine ⟨b⁻¹ * p * b * q, D.P i |>.mul_mem (D.conjugation i b hp) hq, ?_⟩
  group

lemma PositiveConeData.refine_cosets (D : PositiveConeData X) (a : X)
    {i j : D.index} :
    ∃ k, leftCoset a (D.P k) ⊆ leftCoset a (D.P i) ∩ leftCoset a (D.P j) := by
  obtain ⟨k, hki, hkj⟩ := D.directed i j
  refine ⟨k, ?_⟩
  intro z hz
  rcases hz with ⟨p, hp, rfl⟩
  constructor
  · exact ⟨p, hki hp, rfl⟩
  · exact ⟨p, hkj hp, rfl⟩

structure ConeTopologyData (X : Type*) [Group X] extends PositiveConeData X where
  topology : TopologicalSpace X
  hausdorff : @T2Space X topology
  continuous_mul : @ContinuousMul X topology (inferInstance : Mul X)
  coset_open : ∀ (i : index) (g : X), @IsOpen X topology (leftCoset g (P i))
  coset_basis : ∀ (g : X) (s : Set X), s ∈ @nhds X topology g →
    ∃ i : index, leftCoset g (P i) ⊆ s

lemma ConeTopologyData.not_discrete (D : ConeTopologyData X) :
    ¬ @DiscreteTopology X D.topology := by
  intro hdisc
  letI : TopologicalSpace X := D.topology
  letI : DiscreteTopology X := hdisc
  have hopen : IsOpen ({1} : Set X) := isOpen_discrete _
  have hnhds := @IsOpen.mem_nhds X D.topology 1 ({1} : Set X) hopen (by simp)
  obtain ⟨i, hi⟩ := D.coset_basis 1 {1} hnhds
  obtain ⟨p, hp, hne⟩ := D.nontrivial i
  have hpin : p ∈ leftCoset (1 : X) (D.P i) := by
    exact ⟨p, hp, by simp⟩
  have : p ∈ ({1} : Set X) := hi hpin
  exact hne (by simpa using this)

lemma ConeTopologyData.to_TS (D : ConeTopologyData X) : TS_topologizable X := by
  exact ⟨D.topology, D.hausdorff, D.continuous_mul, D.not_discrete⟩

lemma ConeTopologyData.left_translate_basis (D : ConeTopologyData X)
    (g : X) (s : Set X) (hs : s ∈ @nhds X D.topology g) :
    ∃ i : D.index, leftCoset g (D.P i) ⊆ s := D.coset_basis g s hs

/-- Every Hausdorff topological-group structure in this family is discrete. -/
def UniversalTGDiscrete (X : Type*) [Group X] : Prop :=
  ∀ t : TopologicalSpace X, @T2Space X t →
    @IsTopologicalGroup X t (inferInstance : Group X) →
      @DiscreteTopology X t

lemma disproof_of_cone_and_universal
    {X : Type} [Group X] (D : ConeTopologyData X) (hdisc : UniversalTGDiscrete X) :
    ¬ BardylaStatement := by
  intro hmain
  obtain ⟨t, ht2, htg, hnd⟩ := hmain X D.to_TS
  exact hnd (hdisc t ht2 htg)

/-- The exact conclusion required by the target statement, expressed without
`type_of%` syntax so it can be reused in ordinary Lean files. -/
theorem bardyla_disproof
    {X : Type} [Group X] (D : ConeTopologyData X) (hdisc : UniversalTGDiscrete X) :
    ¬ (∀ (Y : Type) [Group Y],
      (∃ t : TopologicalSpace Y,
        @T2Space Y t ∧ @ContinuousMul Y t (inferInstance : Mul Y) ∧
          ¬ @DiscreteTopology Y t) →
      ∃ t : TopologicalSpace Y,
        @T2Space Y t ∧ @IsTopologicalGroup Y t (inferInstance : Group Y) ∧
          ¬ @DiscreteTopology Y t) := by
  exact disproof_of_cone_and_universal D hdisc

end Stage2I

namespace Stage2J

open Set
open OmegaOneTower
open ConcreteK0

def stageCone (i : Rank) : Submonoid (stage i) :=
  Submonoid.closure
    (Set.union (Set.range (cGen i))
      (setOf fun x => Exists fun j : Earlier i => Exists fun n : Nat =>
        x = zGen i j (Multiplicative.ofAdd (n : Int))))

lemma stageCone_one (i : Rank) : (1 : stage i) ∈ stageCone i := by
  exact (stageCone i).one_mem

lemma stageCone_c_mem (i : Rank) (x : K0C) : cGen i x ∈ stageCone i := by
  exact Submonoid.subset_closure (Or.inl ⟨x, rfl⟩)

lemma stageCone_nontrivial (i : Rank) :
    Exists fun p : stage i => And (p ∈ stageCone i) (Not (p = 1)) := by
  refine Exists.intro (cGen i Markers.rot)
    (And.intro (stageCone_c_mem i Markers.rot) ?_)
  intro h
  have hinj : Function.Injective (cGen i) := by
    exact stage_factor_injective i none
  have hc : cGen i Markers.rot = cGen i 1 := by
    calc
      cGen i Markers.rot = 1 := h
      _ = cGen i 1 := (map_one _).symm
  have hrot : Markers.rot = 1 := hinj hc
  have hrot_ne : Not (Markers.rot = 1) := by decide
  exact hrot_ne hrot

def globalCone (i : Rank) : Submonoid G :=
  (stageCone i).map (ι i)

lemma globalCone_mem_of_stage (i : Rank) {x : stage i}
    (hx : x ∈ stageCone i) : ι i x ∈ globalCone i := by
  exact Exists.intro x (And.intro hx rfl)

lemma transition_stageCone {i j : Rank} (h : i <= j) :
    (stageCone i).map (transition h) <= stageCone j := by
  apply Submonoid.map_le_iff_le_comap.2
  apply Submonoid.closure_le.2
  intro x hx
  change transition h x ∈ stageCone j
  cases hx with
  | inl hx =>
    rcases hx with ⟨y, rfl⟩
    change transition h
        (Monoid.PushoutI.of (φ := maps i) none y) ∈ stageCone j
    rw [transition_of (i := i) (j := j) h none y]
    exact stageCone_c_mem j ((MonoidHom.id K0C) y)
  | inr hx =>
    change Exists fun q : Earlier i => Exists fun n : Nat =>
      x = zGen i q (tStep n) at hx
    rcases hx with ⟨q, n, rfl⟩
    let q' : Earlier j := Subtype.mk q.1 (q.2.trans_le h)
    have hm : transition h (zGen i q (tStep n)) =
        zGen j q' (tStep n) := by
      change transition h
          (Monoid.PushoutI.of (φ := maps i) (some q) (tStep n)) =
        zGen j q' (tStep n)
      rw [transition_of (i := i) (j := j) h (some q) (tStep n)]
      rfl
    rw [hm]
    exact Submonoid.subset_closure (Or.inr (⟨q', n, rfl⟩))

lemma globalCone_mono {i j : Rank} (h : i <= j) :
    globalCone i <= globalCone j := by
  intro x hx
  rcases hx with ⟨y, hy, hxy⟩
  subst x
  have hty : transition h y ∈ (stageCone i).map (@transition i j h) :=
    ⟨y, hy, rfl⟩
  have hz : ι j (transition h y) ∈ globalCone j :=
    globalCone_mem_of_stage j (transition_stageCone h hty)
  rw [ι_compat h y] at hz
  exact hz

lemma globalCone_directed :
    forall i j : Rank, Exists fun k =>
      And (globalCone k <= globalCone i) (globalCone k <= globalCone j) := by
  intro i j
  cases le_total i j with
  | inl h =>
    exact Exists.intro i (And.intro le_rfl (globalCone_mono h))
  | inr h =>
    exact Exists.intro j (And.intro (globalCone_mono h) le_rfl)

lemma globalCone_nontrivial (i : Rank) :
    Exists fun p : G => And (p ∈ globalCone i) (Not (p = 1)) := by
  cases stageCone_nontrivial i with
  | intro p hpne =>
    cases hpne with
    | intro hp hne =>
      refine Exists.intro (ι i p)
        (And.intro (globalCone_mem_of_stage i hp) ?_)
      intro h
      apply hne
      apply ι_injective i
      simpa using h

structure ConcreteConePackage where
  cone : Rank -> Submonoid G
  directed : forall i j, Exists fun k =>
    And (cone k <= cone i) (cone k <= cone j)
  nontrivial : forall i, Exists fun p =>
    And (p ∈ cone i) (Not (p = 1))
  stage_mem : forall i {x : stage i},
    x ∈ stageCone i -> ι i x ∈ cone i

noncomputable def concreteConePackage : ConcreteConePackage where
  cone := globalCone
  directed := globalCone_directed
  nontrivial := globalCone_nontrivial
  stage_mem := by
    intro i x hx
    exact globalCone_mem_of_stage i hx

lemma concreteConePackage_stage_mem (i : Rank) {x : stage i}
    (hx : x ∈ stageCone i) :
    ι i x ∈ concreteConePackage.cone i :=
  concreteConePackage.stage_mem i hx

end Stage2J

namespace RealTower
open QuotFacts Markers

variable {G : Type} [Group G]

lemma factorMal [Frame G] (m : Mill G (Vert G)) (i : Bool) :
    Mal (qA m i) ⊤ := by
  rintro _ ⟨w,hw,rfl⟩ hn q _ ⟨u,hu,hq⟩
  let v := vtx G i
  have ex : ∃ n : ℕ, ∃ g, qmk m g = q ∧ d v (g • v) = n := by
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective m.N q
    have := nn v (g • v)
    exact ⟨(d v (g • v)).toNat,g,hg,by omega⟩
  obtain ⟨g,hg,he⟩ := Nat.find_spec ex
  have hmin (k : G) (hk : k ∈ m.N) : d v (g • v) ≤ d v (k • g • v) := by
    rw [← mul_smul]
    have := nn v ((k*g) • v)
    have l := Nat.find_min' ex (m := (d v ((k*g) • v)).toNat)
      ⟨k*g,by rw [map_mul,(memN_iff m).mp hk,one_mul,hg],by omega⟩
    omega
  have h := m.folded hmin (fixes.mpr hu) (fixes.mpr hw) (by
    apply (memN_iff m).mpr
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,hg,hq]
    group)
  refine ⟨g,?_,hg⟩
  by_contra hn'
  have e : u*g = g*w := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)
  have hu1 := fixed_pair hu hn' (by
    rw [← mul_smul,e,mul_smul,fixes.mpr hw])
  have hw1 : w = 1 := mul_left_cancel (a := g) (by rw [← e,hu1,one_mul,mul_one])
  exact hn (by rw [hw1,map_one])

def letter (x y : G) (i : ℤ) :=
  if i%4 = 0 then x else if i%4 = 2 then x⁻¹ else y

def acc (f : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => acc f n * f n

def walk (f : ℤ → G) : ℤ → G
  | .ofNat n => acc (fun i => f i) n
  | .negSucc n => acc (fun i => (f (Int.negSucc i))⁻¹) (n+1)

lemma walk_add (f : ℤ → G) (i : ℤ) :
    walk f (i+1) = walk f i * f i := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact (inv_mul_cancel_right _ _).symm
    | succ n => exact (inv_mul_cancel_right _ _).symm

def slot (c : C →* G) (x y : G) (i : ℤ) :=
  letter x y i * c (marker i)

def W (c : C →* G) (x y : G) := walk (slot c x y) 512

lemma W_map {H : Type} [Group H] (f : G →* H) (c : C →* G) (x y : G) :
    f (W c x y) = W (f.comp c) (f x) (f y) := by
  suffices ∀ n : ℕ, f (acc (fun i => slot c x y i) n) =
      acc (fun i => slot (f.comp c) (f x) (f y) i) n from this 512
  intro n
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    rw [acc,acc,map_mul,ih]
    simp [slot,letter,apply_ite f]


lemma letter_eq (x y : G) {i j : ℤ} (h : i%4 = j%4) :
    letter x y i = letter x y j := by simp [letter,h]

lemma slot_eq (c : C →* G) (x y : G) {i j : ℤ}
    (h : i%512 = j%512) : slot c x y i = slot c x y j := by
  rw [slot,slot,letter_eq x y (i := i) (j := j) (by omega)]
  simp [marker,h]

lemma walk_shift (c : C →* G) (x y : G) (i : ℤ) :
    W c x y * walk (slot c x y) i = walk (slot c x y) (i+512) := by
  induction i using Int.induction_on with
  | zero => rw [zero_add,show walk (slot c x y) 0 = (1:G) from rfl,mul_one]; rfl
  | succ n ih =>
    rw [walk_add,← mul_assoc,ih,show (n:ℤ)+1+512=n+512+1 by omega,walk_add,
      slot_eq c x y (i := (n:ℤ)+512) (j := n) (by omega)]
  | pred n ih =>
    refine mul_right_cancel (b := slot c x y (-(n:ℤ)-1)) ?_
    rw [mul_assoc,← walk_add,sub_add_cancel,ih,
      slot_eq c x y (i := -(n:ℤ)-1) (j := -(n:ℤ)-1+512) (by omega),
      ← walk_add,show -(n:ℤ)-1+512+1= -n+512 by omega]

def side (i : ℤ) := decide (i%2 = 1)

lemma flip_side (i : ℤ) : side (i+1) = !(side i) := by
  by_cases h : i%2 = 1
  · simp [side,h,show (i+1)%2 ≠ 1 by omega]
  simp [side,h,show (i+1)%2 = 1 by omega]

variable [Frame G]
structure Seal (G : Type) [Group G] [Frame G] where
  c : C →* G
  inj : Injective c
  mem : ∀ z, c z ∈ E
  mal : Mal c.range E

structure Pair (G : Type) [Group G] [Frame G] where
  x : G
  y : G
  hx : x ∈ A false
  hy : y ∈ A true
  nx : x ∉ E
  ny : y ∉ E

variable (s : Seal G) (p : Pair G)

lemma turnMem (i : ℤ) :
    letter p.x p.y i ∈ A (side i) ∧ letter p.x p.y i ∉ E := by
  unfold letter side
  split
  · rw [decide_eq_false (by omega)]
    exact ⟨p.hx,p.nx⟩
  split
  · rw [decide_eq_false (by omega)]
    exact ⟨(A false).inv_mem p.hx,fun e => p.nx (by simpa using E.inv_mem e)⟩
  rw [decide_eq_true (by omega)]
  exact ⟨p.hy,p.ny⟩

def edge (g : G) (i : ℤ) := g * walk (slot s.c p.x p.y) i

lemma next (g : G) (i : ℤ) :
    edge s p g (i+1) = edge s p g i * letter p.x p.y i * s.c (marker i) := by
  simp only [edge,walk_add,slot,mul_assoc]

def node (g : G) (i : ℤ) := atV (edge s p g i) (!side i)

lemma endV (g : G) (i : ℤ) :
    node s p g (i+1) = atV (edge s p g i) (side i) := by
  rw [node,flip_side,Bool.not_not,eq_comm,at_eq,next,mul_assoc,inv_mul_cancel_left]
  exact (A _).mul_mem (turnMem p i).1 (base _ (s.mem _))

def wheel (g : G) : Wheel G (Vert G) where
  a := {
    pt := node s p g
    unit := by
      intro i
      rw [endV,node,one_iff]
      exact ⟨_,_,rfl,by rw [Bool.not_not]⟩
    turn := by
      intro i h
      rw [show i+2=i+1+1 by omega,endV,flip_side,node] at h
      have hh : (edge s p g i)⁻¹ * edge s p g (i+1) ∈ E :=
        by
        have e := endV s p g i
        rw [node,flip_side,Bool.not_not] at e
        exact common (at_eq.mp e.symm) (at_eq.mp h)
      rw [next,mul_assoc,inv_mul_cancel_left] at hh
      exact (turnMem p i).2 (by simpa using E.mul_mem hh (E.inv_mem (s.mem (marker i)))) }
  r := g * W s.c p.x p.y * g⁻¹
  slide i := by
    have e : side (i+512) = side i := by
      unfold side; rw [show (i+512)%2=i%2 by omega]
    simp [node,edge,e,mul_assoc,walk_shift]


omit [Frame G] in
lemma acc_split (f : ℕ → G) (n k : ℕ) :
    acc f (n+k) = acc f n * acc (fun a => f (n+a)) k := by
  induction k with
  | zero => simp [acc]
  | succ k ih => rw [← Nat.add_assoc,acc,ih,acc,mul_assoc]

omit [Frame G] in
lemma acc_block (f : ℕ → G) (n k : ℕ) :
    acc f (k*n) = acc (fun a => acc (fun b => f (k*a+b)) k) n := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [Nat.mul_succ,acc_split,ih,acc]

lemma W_origin : W (MonoidHom.id C) 1 1 = rot ^ 12 := by
  change acc (fun i : ℕ => slot (MonoidHom.id C) 1 1 i) (32*16) = _
  rw [acc_block]
  decide

def off (i : ℤ) := 8 ≤ i%32 ∧ (i%32 < 12 ∨ 16 ≤ i%32)

lemma markOff (i : ℤ) : marker i = 1 ↔ off i := by
  have hn := marker_block_rot_ne_one (q := ⟨(i%512/32).toNat,by omega⟩)
  rw [marker_block_rot] at hn
  unfold off marker
  dsimp only
  split
  · exact iff_of_false (by decide) (by omega)
  split
  · exact iff_of_false (by decide) (by omega)
  split
  · exact iff_of_false hn (by omega)
  exact iff_of_true rfl (by omega)

lemma together (i j ε k : ℤ) (he : ε = 1 ∨ ε = -1) :
    ∃ l : ℤ, 0 ≤ l ∧ l < 32 ∧ l%4 = k%4 ∧ off (i+l) ∧ off (j+ε*l) := by
  let a := (i+k)%4
  have h : off (j+ε*((16+a-i)%32)) ∨ off (j+ε*((20+a-i)%32)) ∨
      off (j+ε*((24+a-i)%32)) := by
    have H (z : ℤ) : off z ∨ off (z+4) ∨ off (z+8) := by unfold off; omega
    rcases he with rfl|rfl
    · simp only [one_mul]
      have := H (j+16+a-i)
      unfold off at *
      omega
    simp only [neg_one_mul]
    have := H (j-(24+a-i))
    unfold off at *
    omega
  rcases h with h|h|h
  · exact ⟨(16+a-i)%32,by omega,by omega,by dsimp [a]; omega,by unfold off; omega,h⟩
  · exact ⟨(20+a-i)%32,by omega,by omega,by dsimp [a]; omega,by unfold off; omega,h⟩
  exact ⟨(24+a-i)%32,by omega,by omega,by dsimp [a]; omega,by unfold off; omega,h⟩

lemma align {i j ε : ℤ} (he : ε = 1 ∨ ε = -1)
    (h : ∀ k : ℤ, 0 ≤ k → k < 32 → (off (i+k) ↔ off (j+ε*k))) :
    ε = 1 ∧ j%32 = i%32 := by
  have key (r : ℤ) (hr : ¬ off r) : ¬ off (j+ε*((r-i)%32)) := by
    rw [← h ((r-i)%32) (by omega) (by omega)]
    unfold off at *
    omega
  have a := key 0 (by unfold off; omega)
  have b := key 7 (by unfold off; omega)
  have d := key 12 (by unfold off; omega)
  have e := key 15 (by unfold off; omega)
  rcases he with rfl|rfl <;> simp only [off,one_mul,neg_one_mul] at a b d e <;> omega


lemma central {d : G} (hd : d ∈ E)
    (h : s.c refl * d = d * s.c refl)
    (h' : s.c refl2 * d = d * s.c refl2) : d = 1 := by
  have hn : s.c refl ≠ 1 := fun e => (show refl ≠ 1 by decide)
    (s.inj (e.trans (map_one _).symm))
  obtain ⟨c,rfl⟩ := s.mal _ ⟨refl,rfl⟩ hn d hd
    (by rw [← h,mul_inv_cancel_right]; exact ⟨refl,rfl⟩)
  have hc := centralizer_markers c
    (s.inj (by rw [map_mul,map_mul,h])) (s.inj (by rw [map_mul _ c refl2,map_mul _ refl2 c,h']))
  rw [hc,map_one]

def mark (i ε : ℤ) := if ε = 1 then marker i else (marker i)⁻¹

lemma uniqueTurn {x y r t a b : G} {j : Bool} (hx : x ∈ A j) (ho : x ∉ E)
    (ha : a ∈ E) (hb : b ∈ E) (hr : r ∈ E) (ht : t ∈ E)
    (e : x*r = a*y) (f : x*t = b*y) : a = b ∧ r = t := by
  have eq : x*(r*t⁻¹)*x⁻¹ = a*b⁻¹ := by
    calc
      _ = x*r*(x*t)⁻¹ := by group
      _ = _ := by rw [e,f]; group
  have z : r*t⁻¹ = 1 := by
    by_contra hn
    exact ho (Frame.mal j _ (E.mul_mem hr (E.inv_mem ht)) hn _ hx
      (by rw [eq]; exact E.mul_mem ha (E.inv_mem hb)))
  rw [mul_inv_eq_one.mp z,f] at e
  exact ⟨(mul_right_cancel e).symm,mul_inv_eq_one.mp z⟩

lemma markAt {i : ℤ} (h : i%32 < 4) : marker i = refl := by
  simp [marker,show (i%32)/4=0 by omega]

lemma markAt' {i : ℤ} (h : 4 ≤ i%32) (l : i%32 < 8) : marker i = refl2 := by
  simp [marker,show (i%32)/4=1 by omega]

lemma tag {i j : ℤ} (h : i%32 = 12) (l : j%32 = 12) (e : marker i = marker j) :
    i%512 = j%512 := by
  have q : (⟨(i%512/32).toNat,by omega⟩ : Fin 16) =
      ⟨(j%512/32).toNat,by omega⟩ := by
    apply marker_block_rot_injective
    simpa [marker,markerBlock,show (i%32)/4=3 by omega,
      show (j%32)/4=3 by omega] using e
  have := congrArg Fin.val q
  dsimp at this
  omega

set_option maxHeartbeats 1800000 in
lemma compareTurns {i j ε : ℤ} (he : ε = 1 ∨ ε = -1)
    (d u : ℤ → G) (hd : ∀ k : ℤ, 0 ≤ k → k < 40 → d k ∈ E)
    (hu : ∀ k l : ℤ, k%4 = l%4 → u k = u l)
    (step : ∀ k : ℤ, 0 ≤ k → k < 39 →
      letter p.x p.y (i+k) * s.c (marker (i+k)) * d (k+1) =
      d k * u k * s.c (mark (j+ε*k) ε)) :
    ε = 1 ∧ i%512 = j%512 ∧ ∀ k : ℤ, 0 ≤ k → k < 38 → d (k+1) = 1 := by
  let r k := s.c (marker (i+k)) * d (k+1) * (s.c (mark (j+ε*k) ε))⁻¹
  have rr (k : ℤ) (a : 0 ≤ k) (b : k < 39) :
      r k ∈ E ∧ letter p.x p.y (i+k) * r k = d k * u k := by
    refine ⟨E.mul_mem (E.mul_mem (s.mem _) (hd _ (by omega) (by omega)))
      (E.inv_mem (s.mem _)),?_⟩
    dsimp [r]
    rw [← mul_assoc,← mul_assoc,step k a b,mul_inv_cancel_right]
  have per (k l : ℤ) (a : 0 ≤ k) (b : k < 39) (c : 0 ≤ l) (f : l < 39)
      (e : k%4 = l%4) : d k = d l ∧ r k = r l := by
    apply uniqueTurn (turnMem p (i+k)).1 (turnMem p (i+k)).2
      (hd _ a (by omega)) (hd _ c (by omega)) (rr k a b).1 (rr l c f).1 (rr k a b).2
    rw [letter_eq _ _ (i := i+k) (j := i+l) (by omega),hu k l e]
    exact (rr l c f).2

  have eq (k : ℤ) (a : 0 ≤ k) (b : k < 32) :
      s.c (marker (i+k)) * d (k+1) = d (k+1) * s.c (mark (j+ε*k) ε) := by
    obtain ⟨l,c,f,t,m,n⟩ := together i j ε k he
    have e := (per k l a (by omega) c (by omega) t.symm).2
    have u := (per (k+1) (l+1) (by omega) (by omega) (by omega) (by omega)
      (by omega)).1
    have v : mark (j+ε*l) ε = 1 := by simp [mark,(markOff _).mpr n]
    apply mul_inv_eq_iff_eq_mul.mp
    change r k = _
    rw [e]
    simp [r,(markOff _).mpr m,v,u]
  obtain ⟨rfl,h⟩ := align (i := i) (j := j) he (by
    intro k a b
    have e := eq k a b
    rw [← markOff,← markOff]
    have q : mark (j+ε*k) ε = 1 ↔ marker (j+ε*k) = 1 := by
      unfold mark; split <;> simp
    rw [← q]
    constructor
    · intro f
      rw [f,map_one,one_mul] at e
      exact s.inj (by rw [map_one]; exact mul_left_cancel (e.symm.trans (mul_one _).symm))
    intro f
    rw [f,map_one,mul_one] at e
    exact s.inj (by rw [map_one]; exact mul_right_cancel (e.trans (one_mul _).symm)))
  simp only [mark,if_true,one_mul] at eq
  have z (k : ℤ) (a : 0 ≤ k) (b : k < 38) : d (k+1) = 1 := by
    let l := ((i+k)%4-i)%32
    have c : 0 ≤ l := by dsimp [l]; omega
    have f : l < 32 := by
      dsimp [l]
      omega
    apply central s (hd _ (by omega) (by omega))
    · have e := eq l c (by omega)
      rw [markAt (i := i+l) (by dsimp [l]; omega),markAt (i := j+l) (by dsimp [l]; omega),
        (per (l+1) (k+1) (by omega) (by omega) (by omega) (by omega)
          (by dsimp [l]; omega)).1] at e
      exact e
    have e := eq ((l+4)%32) (by omega) (by omega)
    rw [markAt' (i := i+(l+4)%32) (by dsimp [l]; omega) (by dsimp [l]; omega),
      markAt' (i := j+(l+4)%32) (by dsimp [l]; omega) (by dsimp [l]; omega),
      (per ((l+4)%32+1) (k+1) (by omega) (by omega) (by omega) (by omega)
        (by dsimp [l]; omega)).1] at e
    exact e
  refine ⟨rfl,?_,z⟩
  have e := eq ((12-i)%32) (by omega) (by omega)
  rw [z ((12-i)%32) (by omega) (by omega),mul_one,one_mul] at e
  have := tag (by omega) (by omega) (s.inj e)
  omega


lemma comparePaths (g : G) {i j ε : ℤ} (he : ε = 1 ∨ ε = -1)
    (b u : ℤ → G)
    (hb : ∀ k : ℤ, 0 ≤ k → k < 40 → (edge s p g (i+k))⁻¹ * b k ∈ E)
    (hu : ∀ k l : ℤ, k%4 = l%4 → u k = u l)
    (t : ∀ k : ℤ, b (k+1) = b k * u k * s.c (mark (j+ε*k) ε)) :
    ε = 1 ∧ i%512 = j%512 ∧ ∀ k : ℤ, 1 ≤ k → k ≤ 38 →
      edge s p g (i+k) = b k := by
  obtain ⟨e,h,z⟩ := compareTurns s p (i := i) (j := j) he
    (fun k => (edge s p g (i+k))⁻¹ * b k) u hb hu (by
      intro k _ _
      rw [← add_assoc,next,t]
      group)
  refine ⟨e,h,fun k hk hl => ?_⟩
  have := z (k-1) (by omega) (by omega)
  rw [sub_add_cancel] at this
  exact inv_mul_eq_one.mp this

lemma neighbors (q : Pair G) (g h : G) {i j : ℤ}
    (e : node s p g i = node s q h j)
    (f : node s p g (i+1) = node s q h (j+1)) :
    (edge s p g i)⁻¹ * edge s q h j ∈ E := by
  rw [endV,endV] at f
  have ht := typ f
  rw [node,node,ht] at e
  rw [ht] at f
  exact vertex_eq f e

lemma reversed (q : Pair G) (g h : G) {i j : ℤ}
    (e : node s p g i = node s q h (j+1))
    (f : node s p g (i+1) = node s q h j) :
    (edge s p g i)⁻¹ * edge s q h j ∈ E := by
  rw [endV,node] at e f
  have ht := typ f
  rw [ht] at e f
  rw [Bool.not_not] at e
  exact vertex_eq e f

lemma edgeSlide (g : G) (i : ℤ) :
    (wheel s p g).r * edge s p g i = edge s p g (i+512) := by
  simp [wheel,edge,mul_assoc,walk_shift]

lemma forward (q : Pair G) (g h : G) (i j : ℤ)
    (e : ∀ k : ℤ, 0 ≤ k → k ≤ 40 → node s p g (i+k) = node s q h (j+k)) :
    (wheel s p g).r = (wheel s q h).r := by
  obtain ⟨_,u,z⟩ := comparePaths s p g (i := i) (j := j) (ε := 1) (.inl rfl)
    (fun k => edge s q h (j+k)) (fun k => letter q.x q.y (j+k))
    (fun k a b => neighbors s p q g h (e _ a b.le) (by
      rw [add_assoc,add_assoc]; exact e (k+1) (by omega) (by omega)))
    (fun k l hk => letter_eq _ _ (by omega))
    (fun k => by simp only [← add_assoc,next,mark,if_true,one_mul])
  have eq (k : ℤ) : slot s.c p.x p.y (i+k) = slot s.c q.x q.y (j+k) := by
    let l := (k-1)%4+1
    have a : 1 ≤ l := by dsimp [l]; omega
    have b : l ≤ 4 := by dsimp [l]; omega
    have hh := z (l+1) (by omega) (by omega)
    rw [← add_assoc i l 1,← add_assoc j l 1,next s p g (i+l),next s q h (j+l),z l a (by omega),mul_assoc,mul_assoc] at hh
    have v := mul_left_cancel hh
    have m : marker (i+l) = marker (j+l) := by
      unfold marker; rw [show (i+l)%512=(j+l)%512 by omega]
    rw [m] at v
    rw [slot,slot,letter_eq _ _ (i := i+k) (j := i+l) (by dsimp [l]; omega),
      letter_eq _ _ (i := j+k) (j := j+l) (by dsimp [l]; omega), mul_right_cancel v]
    unfold marker
    rw [show (i+k)%512=(j+k)%512 by omega]

  have zz (n : ℕ) : edge s p g (i+1+n) = edge s q h (j+1+n) := by
    induction n with
    | zero => simpa using z 1 le_rfl (by omega)
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,← add_assoc,next,next,ih,mul_assoc,mul_assoc]
      exact congrArg (edge s q h (j+1+n) * ·) (by simpa only [slot,← add_assoc] using eq (1+n))
  refine mul_right_cancel (b := edge s p g (i+1)) ?_
  rw [edgeSlide,z 1 le_rfl (by omega),edgeSlide]
  exact zz 512


lemma backward (q : Pair G) (g h : G) (i j : ℤ)
    (e : ∀ k : ℤ, 0 ≤ k → k ≤ 40 → node s p g (i+k) = node s q h (j+ -1*k)) :
    False := by
  have l := comparePaths s p g (i := i) (j := j-3) (ε := -1) (.inr rfl)
    (fun k => edge s q h (j-k-1) * (s.c (marker (j-k-2)))⁻¹)
    (fun k => (letter q.x q.y (j-k-2))⁻¹) (by
      intro k a b
      rw [← mul_assoc]
      refine E.mul_mem (reversed s p q g h ?_ ?_) (E.inv_mem (s.mem _))
      · rw [show j-k-1+1 = j+ -1*k by omega]
        exact e k a b.le
      rw [add_assoc,show j-k-1 = j+ -1*(k+1) by omega]
      exact e (k+1) (by omega) (by omega))
    (fun k l f => congrArg Inv.inv (letter_eq _ _ (by omega))) (by
      intro k
      rw [show j-k-1 = j-k-2+1 by omega,next,
        show j-(k+1)-1=j-k-2 by omega,show j-(k+1)-2=j-3+ -1*k by omega]
      simp [mark])
  exact absurd l.1 (by decide)

lemma wheel_ext {a b : Wheel G (Vert G)} (e : ∀ i, a.a.pt i = b.a.pt i)
    (h : a.r = b.r) : a = b := by
  rcases a with ⟨⟨a,_,_⟩,x,_⟩
  rcases b with ⟨⟨b,_,_⟩,y,_⟩
  change ∀ i, a i = b i at e
  change x = y at h
  cases funext e
  cases h
  rfl

def mill : Mill G (Vert G) where
  L w := ∃ q g, w = wheel s q g
  stable := by
    rintro _ ⟨q,h,rfl⟩ g
    refine ⟨q,g*h,?_⟩
    apply wheel_ext
    · intro i
      change g • node s q h i = node s q (g*h) i
      simp [node,edge,mul_assoc]
    simp [Wheel.shift,wheel,mul_assoc]
  agree := by
    rintro _ _ ⟨p,g,rfl⟩ ⟨q,h,rfl⟩ i j ε (rfl|rfl) e
    · simp only [one_mul] at e
      exact ⟨rfl,forward s p q g h i j e⟩
    exact (backward s p q g h i j e).elim


def words : Set G := {w | ∃ p : Pair G, W s.c p.x p.y = w}

lemma normal : (mill s).N = Subgroup.normalClosure (words s) := by
  let n := Subgroup.normalClosure (words s)
  have mem (p : Pair G) : W s.c p.x p.y ∈ n :=
    Subgroup.subset_normalClosure (show W s.c p.x p.y ∈ words s from ⟨p,rfl⟩)
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨p,rfl⟩
    have h : wheel s p 1 ∈ (mill s).L := ⟨p,1,rfl⟩
    simpa [wheel] using Concrete.relator_memN (mill s) (w := wheel s p 1) h))
  rw [← Concrete.normalClosure_eq_N]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨_,⟨p,g,rfl⟩,rfl⟩
  exact (inferInstance : n.Normal).conj_mem _ (mem p) g

lemma rel : W ((qmk (mill s)).comp s.c) (qmk (mill s) p.x) (qmk (mill s) p.y) = 1 := by
  rw [← W_map,← memN_iff,normal]
  exact Subgroup.subset_normalClosure (show W s.c p.x p.y ∈ words s from ⟨p,rfl⟩)

lemma long {g : G} (hg : g ∈ Subgroup.normalClosure (words s)) (hne : g ≠ 1)
    (v : Vert G) : ∃ p h, 350 ≤ |(wheel s p h).a.p (g • v) - (wheel s p h).a.p v| := by
  rw [← normal] at hg
  obtain ⟨_,⟨p,h,rfl⟩,e⟩ := (mill s).kernel hg hne v
  exact ⟨p,h,e⟩

namespace Pos

abbrev B (G : Type) [Group G] [Frame G] := (A true : Subgroup G)
abbrev va (G : Type) [Group G] [Frame G] := vtx G false
abbrev vb (G : Type) [Group G] [Frame G] := vtx G true

def Away (x : G) := d (va G) (x • vb G) = d (vb G) (x • vb G) + 1

lemma ab : d (va G) (vb G) = 1 := one_iff.mpr (adj 1 false)

lemma rise {x y z w : Vert G} (e : d y x = 1) (f : d y z = 1) (l : x ≠ z)
    (h : d y w = d z w + 1) : d x w = d y w + 1 := by
  have := flip e w
  have := tri y x w
  have t := tri x y w
  rw [sym x y] at t
  by_contra hn
  exact l (uniq (x := y) (y := w) (by omega) (by omega) (by omega))

structure Erase (G : Type) [Group G] [Frame G] where
  R : G → G → Prop
  sub : ∀ {a r}, R a r → a ∈ A false
  val : ∀ {a r}, R a r → r ∈ E
  fix : ∀ {a}, a ∈ E → R a a
  mul : ∀ {a r b t}, R a r → R b t → R (a*b) (r*t)
  det : ∀ {a r t}, R a r → R a t → r = t
  unit : ∀ {a r t}, R a r → R a⁻¹ t → a ∈ E

variable {P : Erase G} {a b x r z : G}

inductive Tr (P : Erase G) : G → G → Prop
  | stop {b : G} : b ∈ B G → Tr P b b
  | add {b a r x z : G} : b ∈ B G → P.R a r → a ∉ E → Tr P x z →
      Away x → Tr P (b*a*x) (b*r*z)

lemma anchored {g : G} {i : Bool} (hg : g ∈ A i) (y : Vert G) :
    d (vtx G i) (g • y) = d (vtx G i) y := by
  simpa only [fixes.mpr hg] using iso g (vtx G i) y

lemma len (hb : b ∈ B G) (ha : a ∈ A false) (hn : a ∉ E) (h : Away x) :
    d (vb G) ((b*a*x) • vb G) = d (vb G) (x • vb G) + 2 := by
  have t := rise (w := a • x • vb G) (x := vb G) (z := a • vb G)
    ab (by rw [anchored ha]; exact ab)
    (fun e => hn (common ha (fixes.mp e.symm))) (by
      rw [anchored ha,iso]
      exact h)
  rw [mul_assoc,mul_smul,anchored hb,mul_smul,t,anchored ha]
  unfold Away at h
  simp only [va,vb] at h ⊢
  omega

lemma away_mul (hb : b ∈ B G) (ha : a ∈ A false) (hn : a ∉ E)
    (h : Away x) (out : b ∉ E) : Away (b*a*x) := by
  unfold Away
  apply rise (z := b • va G) (by rw [sym]; exact ab)
    (by rw [anchored hb,sym]; exact ab)
    (fun e => out (common hb (fixes.mp e.symm)))
  rw [len hb ha hn h,mul_assoc,mul_smul,iso,mul_smul,anchored ha]
  unfold Away at h
  simp only [va,vb] at h ⊢
  omega


lemma outside (hb : b ∈ B G) (ha : a ∈ A false) (hn : a ∉ E) (h : Away x) :
    b*a*x ∉ B G := by
  intro f
  have e := len hb ha hn h
  rw [fixes.mpr f,dd] at e
  have := nn (vb G) (x • vb G)
  omega

lemma Tr.left (h : Tr P x z) (hb : b ∈ B G) : Tr P (b*x) (b*z) := by
  cases h with
  | stop ht => exact .stop ((B G).mul_mem hb ht)
  | add ht h f g l =>
    simp only [← mul_assoc]
    exact .add ((B G).mul_mem hb ht) h f g l

lemma Tr.pre (h : Tr P x z) (ha : P.R a r) :
    Tr P (a*x) (r*z) ∧ (a*x ∈ B G → x ∈ B G) := by
  by_cases f : a ∈ E
  · rw [P.det ha (P.fix f)]
    refine ⟨h.left (base _ f),fun t => ?_⟩
    simpa using (B G).mul_mem ((B G).inv_mem (base _ f)) t
  have aux (y u : G) (hh : Tr P y u) (l : Away y) :
      Tr P (a*y) (r*u) ∧ (a*y ∈ B G → y ∈ B G) := by
    have e := Tr.add (B G).one_mem ha f hh l
    have o := outside (B G).one_mem (P.sub ha) f l
    rw [one_mul,one_mul] at e
    rw [one_mul] at o
    exact ⟨e,fun k => (o k).elim⟩
  cases h with
  | stop hb =>
    apply aux _ _ (.stop hb)
    unfold Away
    rw [fixes.mpr hb,dd,zero_add]
    exact ab
  | @add b c t y u hb hc fn hh l =>
    by_cases g : b ∈ E
    · have e := P.mul (P.mul ha (P.fix g)) hc
      have n : a*b*c ∉ E := by
        intro o
        have v : P.R c⁻¹ ((a*b*c)⁻¹*(r*b)) := by
          have hv := P.mul (P.fix (E.inv_mem o)) (P.mul ha (P.fix g))
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel,mul_one] at hv
          simpa only [mul_inv_rev] using hv
        exact fn (P.unit hc v)
      have k := Tr.add (B G).one_mem e n hh l
      have v := outside (B G).one_mem (P.sub e) n l
      simp only [one_mul] at k v
      simp only [← mul_assoc]
      exact ⟨k,fun w => (v w).elim⟩
    exact aux _ _ (.add hb hc fn hh l) (away_mul hb (P.sub hc) fn l g)

lemma Tr.mul {y t : G} (h : Tr P x z) (k : Tr P y t) :
    Tr P (x*y) (z*t) ∧ (x*y ∈ B G → y ∈ B G) := by
  induction h with
  | stop hb =>
    refine ⟨k.left hb,fun u => ?_⟩
    simpa using (B G).mul_mem ((B G).inv_mem hb) u
  | add hb ha _ _ _ ih =>
    have v := ih.1.pre ha
    simp only [mul_assoc]
    refine ⟨v.1.left hb,fun j => ih.2 (v.2 ?_)⟩
    simpa using (B G).mul_mem ((B G).inv_mem hb) j


lemma cuts (hb : b ∈ B G) (ha : a ∈ A false) (hn : a ∉ E) (h : Away x) :
    d (vb G) (b • va G) = 1 ∧
    d (b • va G) ((b*a) • vb G) = 1 ∧
    d ((b*a) • vb G) ((b*a*x) • vb G) = d (vb G) ((b*a*x) • vb G) - 2 := by
  refine ⟨by rw [anchored hb,sym]; exact ab,
    by rw [mul_smul,iso,anchored ha]; exact ab,?_⟩
  rw [len hb ha hn h,mul_smul (b*a) x,iso]
  omega

lemma firstTwo {x y z u v w : Vert G}
    (e : d x y = 1) (f : d y z = 1) (l : d z w = d x w - 2)
    (e' : d x u = 1) (f' : d u v = 1) (l' : d v w = d x w - 2) :
    y = u ∧ z = v := by
  have := tri x y w
  have := tri y z w
  have := tri x u w
  have := tri u v w
  have := tri x z w
  have := tri x y z
  have := tri x v w
  have := tri x u v
  exact ⟨uniq (x := x) (y := w) (by omega) (by omega) (by omega),
    uniq (x := x) (y := w) (by omega) (by omega) (by omega)⟩

lemma Tr.det {y t : G} (h : Tr P x z) (k : Tr P y t) (eq : x = y) : z = t := by
  induction h generalizing y t with
  | stop hb =>
    cases k with
    | stop => exact eq
    | add hc ha hn _ l => exact (outside hc (P.sub ha) hn l (eq ▸ hb)).elim
  | @add b a r x z hb ha hn _ l ih =>
    cases k with
    | stop hc => exact (outside hb (P.sub ha) hn l (eq.symm ▸ hc)).elim
    | @add c u v y t hc hu fn ht m =>
      obtain ⟨e,f,g⟩ := cuts hb (P.sub ha) hn l
      obtain ⟨e',f',g'⟩ := cuts hc (P.sub hu) fn m
      rw [eq] at g
      obtain ⟨i,j⟩ := firstTwo e f g e' f' g'
      have d : b⁻¹*c ∈ E := common (i := true) ((B G).mul_mem ((B G).inv_mem hb) hc)
        (at_eq.mp (by change atV b false = atV c false; simpa only [va,actV] using i))
      have q : (b*a)⁻¹*(c*u) ∈ E := by
        apply common (i := true) (at_eq.mp (by simpa only [vb,actV] using j))
        rw [mul_inv_rev,← mul_assoc,mul_assoc a⁻¹]
        exact (A false).mul_mem ((A false).mul_mem ((A false).inv_mem (P.sub ha))
          (base _ d)) (P.sub hu)
      have ke : x = (b*a)⁻¹*(c*u)*y := by rw [mul_assoc,← eq,inv_mul_cancel_left]
      have h1 := ih (ht.left (base _ q)) ke
      have h2 := P.mul ha (P.fix q)
      have h3 : a*((b*a)⁻¹*(c*u)) = b⁻¹*c*u := by group
      rw [h3] at h2
      have h4 := P.det h2 (P.mul (P.fix d) hu)
      rw [h1,← mul_assoc, mul_assoc b r,h4]
      group

lemma peel {x y z u v w t : Vert G}
    (e : d x y = 1) (f : d y z = 1) (l : d z w = d x w - 2)
    (a : d u v = 1) (b : d v t = 1)
    (k : d x u + 2 + d t w = d x w) (n : d x u ≠ 1) :
    (x = u ∧ y = v ∧ z = t) ∨ d z u + 2 + d t w = d z w := by
  by_cases q : d x u = 0
  · have h := zero.mp q
    subst u
    exact .inl ⟨rfl,firstTwo e f l a b (by omega)⟩
  right
  have := tri x y w
  have := tri y z w
  have := tri x y z
  have := tri x z w
  have := tri x u w
  have := tri u v w
  have := tri v t w
  have := nn x u
  have r : d x z = 2 := by omega
  have o := tri z u w
  suffices d z u ≤ d x u - 2 by omega
  obtain ⟨v',h',t'⟩ := Tree.step (show x ≠ u from fun h => q (zero.mpr h))
  have := tri v' u w
  have := tri x v' w
  have h : y = v' := uniq (x := x) (y := w) (by omega) (by omega) (by omega)
  subst v'
  obtain ⟨z',h',t'⟩ := Tree.step (show y ≠ u by intro h; rw [h] at e; omega)
  have := tri z' u w
  have := tri y z' w
  have h : z = z' := uniq (x := y) (y := w) (by omega) (by omega) (by omega)
  subst z'
  omega


lemma nAdj (k g : G) : d (atV k true) (atV g true) ≠ 1 := by
  intro h
  obtain ⟨a,i,e,f⟩ := one_iff.mp h
  have := typ e
  have := typ f
  cases i <;> contradiction

lemma Tr.turn (t : Tr P x z) (k g h : G)
    (e : atV g false = atV h false)
    (a : d (atV k true) (atV g true) + 2 + d (atV h true) (atV (k*x) true) =
      d (atV k true) (atV (k*x) true)) :
    ∃ r, P.R (g⁻¹*h) r := by
  induction t generalizing k with
  | @stop b hb =>
    have i : atV k true = atV (k*b) true := at_eq.mpr (by rw [inv_mul_cancel_left]; exact hb)
    rw [← i,dd] at a
    have := nn (atV k true) (atV g true)
    have := nn (atV h true) (atV k true)
    omega
  | @add b a' r x z hb ha hn _ l ih =>
    obtain ⟨i,j,o⟩ := cuts hb (P.sub ha) hn l
    have p : d (atV k true) (atV (k*b) false) = 1 := by
      simpa only [va,vb,actV,act] using (iso k (vb G) (b • va G)).trans i
    have q : d (atV (k*b) false) (atV (k*(b*a')) true) = 1 := by
      simpa only [va,vb,actV,act] using (iso k (b • va G) ((b*a') • vb G)).trans j
    have u : d (atV (k*(b*a')) true) (atV (k*(b*a'*x)) true) =
        d (atV k true) (atV (k*(b*a'*x)) true) - 2 := by
      rw [← iso k ((b*a') • vb G) ((b*a'*x) • vb G),
        ← iso k (vb G) ((b*a'*x) • vb G)] at o
      simpa only [vb,actV,act] using o
    rcases peel p q u (one_iff.mpr (adj g true))
      (show d (atV g false) (atV h true) = 1 by rw [e]; exact one_iff.mpr (adj h false))
      a (nAdj _ _) with ⟨f,t,v⟩|v
    · have y : atV (k*b) true = atV g true :=
        (at_eq.mpr (by rw [inv_mul_cancel_left]; exact hb)).symm.trans f
      have w : atV (k*(b*a')) false = atV h false := by
        rw [← mul_assoc]
        exact (at_eq.mpr (by rw [inv_mul_cancel_left]; exact P.sub ha)).symm.trans (t.trans e)
      have r1 := vertex_eq y.symm t.symm
      have r2 := vertex_eq v w
      have m := P.mul (P.mul (P.fix r1) ha) (P.fix r2)
      rw [show g⁻¹*(k*b)*a'*((k*(b*a'))⁻¹*h)=g⁻¹*h by group] at m
      exact ⟨_,m⟩
    apply ih (k*(b*a'))
    rwa [mul_assoc (k : G) (b*a') x]

lemma path_eq (u : Axis V) {v w : V} {i : ℤ}
    (a : u.p v ≤ i) (b : i+2 ≤ u.p w) :
    d v (u.pt i) + 2 + d (u.pt (i+2)) w = d v w := by
  rw [sym _ w,u.gap (by omega : u.p v ≠ u.p w)]
  have := u.dist v i
  have := u.dist w (i+2)
  simp only [abs_eq_max_neg] at *
  omega

lemma Tr.fwd (t : Tr P x z) (k h : G) (i : ℤ) (hi : side i = false)
    (a : (wheel s p h).a.p (atV k true) ≤ i)
    (b : i+2 ≤ (wheel s p h).a.p (atV (k*x) true)) :
    ∃ r, P.R (letter p.x p.y i) r := by
  have e := path_eq _ a b
  change d (atV k true) (node s p h i) + 2 + d (node s p h (i+2)) (atV (k*x) true) = _ at e
  rw [node,hi,show i+2=i+1+1 by omega,endV,flip_side,hi] at e
  have c := endV s p h i
  rw [node,flip_side,hi] at c
  obtain ⟨r,f⟩ := t.turn k (edge s p h i) (edge s p h (i+1)) c.symm e
  have l := P.mul f (P.fix (E.inv_mem (s.mem (marker i))))
  rw [next,mul_assoc,mul_inv_cancel_right,inv_mul_cancel_left] at l
  exact ⟨_,l⟩

lemma Tr.rev (t : Tr P x z) (k h : G) (i : ℤ) (hi : side i = false)
    (a : (wheel s p h).a.p (atV (k*x) true) ≤ i)
    (b : i+2 ≤ (wheel s p h).a.p (atV k true)) :
    ∃ r, P.R (letter p.x p.y i)⁻¹ r := by
  have e := path_eq _ a b
  change d (atV (k*x) true) (node s p h i) + 2 +
    d (node s p h (i+2)) (atV k true) = _ at e
  rw [node,hi,show i+2=i+1+1 by omega,endV,flip_side,hi] at e
  have c := endV s p h i
  rw [node,flip_side,hi] at c
  obtain ⟨r,f⟩ := t.turn k (edge s p h (i+1)) (edge s p h i) c (by
    rw [sym (atV k true) _,sym _ (atV (k*x) true),sym (atV k true) (atV (k*x) true)]
    simp only [Bool.not_false] at e
    omega)
  have l := P.mul (P.fix (s.mem (marker i))) f
  rw [next,show s.c (marker i) * ((edge s p h i * letter p.x p.y i *
    s.c (marker i))⁻¹ * edge s p h i) = (letter p.x p.y i)⁻¹ by group] at l
  exact ⟨_,l⟩


lemma Tr.bound (t : Tr P x z) (h : G) :
    |(wheel s p h).a.p (atV x true) - (wheel s p h).a.p (vb G)| ≤ 4 := by
  let u := (wheel s p h).a.p (vb G)
  let v := (wheel s p h).a.p (atV x true)
  change |v-u| ≤ 4
  let i := min u v + min u v % 2
  have a : min u v ≤ i := by dsimp [i]; omega
  have b : i ≤ min u v + 1 := by dsimp [i]; omega
  have e : side i = false := decide_eq_false (by dsimp [i]; omega : ¬ i%2 = 1)
  have f : side (i+2) = false := decide_eq_false (by dsimp [i]; omega : ¬ (i+2)%2 = 1)
  have alt : letter p.x p.y (i+2) = (letter p.x p.y i)⁻¹ := by
    have : i%2 = 0 := by dsimp [i]; omega
    unfold letter
    split_ifs <;> first | omega | simp
  by_contra hn
  have bad (r t : G) (ha : P.R (letter p.x p.y i) r)
      (hb : P.R (letter p.x p.y i)⁻¹ t) := (turnMem p i).2 (P.unit ha hb)
  simp only [abs_eq_max_neg] at hn
  rcases le_total u v with l|l
  · have get (j : ℤ) (g : side j = false) (c : u ≤ j) (d : j+2 ≤ v) :=
      Tr.fwd s p t 1 h j g c (by rw [one_mul]; exact d)
    obtain ⟨r,hr⟩ := get i e (by omega) (by omega)
    obtain ⟨t',ht⟩ := get (i+2) f (by omega) (by omega)
    rw [alt] at ht
    exact bad r t' hr ht
  have get (j : ℤ) (g : side j = false) (c : v ≤ j) (d : j+2 ≤ u) :=
    Tr.rev s p t 1 h j g (by rw [one_mul]; exact c) d
  obtain ⟨r,hr⟩ := get i e (by omega) (by omega)
  obtain ⟨t',ht⟩ := get (i+2) f (by omega) (by omega)
  rw [alt,inv_inv] at ht
  exact bad t' r ht hr

lemma safe {y t : G} (f : Tr P x z) (g : Tr P y t)
    (e : qmk (mill s) x = qmk (mill s) y) : x = y := by
  by_contra hn
  have k := equal_memN (mill s) e
  rw [normal] at k
  obtain ⟨p,h,l⟩ := long s k (mt mul_inv_eq_one.mp hn) (atV y true)
  rw [act,inv_mul_cancel_right] at l
  have := Tr.bound s p f h
  have := Tr.bound s p g h
  simp only [abs_eq_max_neg] at *
  omega

end Pos

end RealTower
namespace RealTower
open QuotFacts Markers Pos
variable {G : Type} [Group G]
section
inductive Exp (D : Subgroup G) (t : G) : G → G → Prop
  | old {b : G} : b ∈ D → Exp D t b b
  | new : Exp D t t 1
  | mul {a b u v : G} : Exp D t a u → Exp D t b v → Exp D t (a*b) (u*v)

structure Good (D : Subgroup G) (t : G) : Prop where
  det : ∀ {x r z}, Exp D t x r → Exp D t x z → r = z
  unit : ∀ {x r z}, Exp D t x r → Exp D t x⁻¹ z → x ∈ D

variable {D : Subgroup G} {t x u : G}
lemma Exp.val (e : Exp D t x u) : u ∈ D := by
  induction e with
  | old h => exact h
  | new => exact D.one_mem
  | mul _ _ a b => exact D.mul_mem a b

lemma Exp.map {H : Type} [Group H] {K : Subgroup H} (e : Exp D t x u)
    (f : G →* H) (h : ∀ y ∈ D, f y ∈ K) : Exp K (f t) (f x) (f u) := by
  induction e with
  | old a => exact .old (h _ a)
  | new => rw [map_one]; exact .new
  | mul _ _ a b => rw [map_mul,map_mul]; exact .mul a b
end


section
variable {H : Type} [Group H] {D : Subgroup G} {t : G}
lemma Exp.pull (f : G →* H) {x u : H} (e : Exp (D.map f) (f t) x u) :
    ∃ a r, Exp D t a r ∧ f a = x ∧ f r = u := by
  induction e with
  | old h =>
    obtain ⟨a,ha,rfl⟩ := h
    exact ⟨a,a,.old ha,rfl,rfl⟩
  | new => exact ⟨t,1,.new,rfl,map_one f⟩
  | mul _ _ a b =>
    obtain ⟨p,q,h,rfl,rfl⟩ := a
    obtain ⟨r,s,k,rfl,rfl⟩ := b
    exact ⟨_,_,.mul h k,map_mul _ _ _,map_mul _ _ _⟩

lemma Good.map (h : Good D t) {f : G →* H} (inj : Injective f) :
    Good (D.map f) (f t) := by
  constructor
  · intro x r u a b
    obtain ⟨p,q,e,rfl,rfl⟩ := a.pull f
    obtain ⟨y,z,l,i,rfl⟩ := b.pull f
    rw [inj i] at l
    rw [h.det e l]
  intro x r u a b
  obtain ⟨p,q,e,rfl,rfl⟩ := a.pull f
  obtain ⟨y,z,l,i,rfl⟩ := b.pull f
  rw [← map_inv] at i
  rw [inj i] at l
  exact ⟨p,h.unit e l,rfl⟩
end

section
variable [Frame G] (s : Seal G) {t : G} (ht : t ∈ A false) (hd : Good E t)

def erase (ht : t ∈ A false) (hd : Good E t) : Erase G where
  R := Exp E t
  val := Exp.val
  fix := Exp.old
  mul := Exp.mul
  det := hd.det
  unit := hd.unit
  sub := by
    intro a r h
    induction h with
    | old f => exact base _ f
    | new => exact ht
    | mul _ _ i j => exact (A _).mul_mem i j

lemma descend (ht : t ∈ A false) (hd : Good E t) {x z : Q (mill s)}
    (h : Exp (qA (mill s) true) (qmk (mill s) t) x z) :
    ∃ y r, Tr (erase ht hd) y r ∧ qmk (mill s) y = x ∧ qmk (mill s) r = z := by
  induction h with
  | old h =>
    obtain ⟨b,hb,rfl⟩ := h
    exact ⟨b,b,.stop hb,rfl,rfl⟩
  | new =>
    have k := (Tr.pre (P := erase ht hd) (a := t) (r := 1)
      (Tr.stop (B G).one_mem) Exp.new).1
    rw [mul_one,mul_one] at k
    exact ⟨_,_,k,rfl,map_one _⟩
  | mul _ _ a b =>
    obtain ⟨p,q,h,rfl,rfl⟩ := a
    obtain ⟨r,s,k,rfl,rfl⟩ := b
    exact ⟨_,_,(h.mul k).1,map_mul _ _ _,map_mul _ _ _⟩

lemma preserve (ht : t ∈ A false) (hd : Good E t) :
    Good (qA (mill s) true) (qmk (mill s) t) := by
  constructor
  · intro x r u a b
    obtain ⟨p,q,e,rfl,rfl⟩ := descend s ht hd a
    obtain ⟨y,z,l,i,rfl⟩ := descend s ht hd b
    rw [l.det e (safe s l e i)]
  intro x r u a b
  obtain ⟨p,q,e,rfl,rfl⟩ := descend s ht hd a
  obtain ⟨y,z,l,i,rfl⟩ := descend s ht hd b
  have k := l.mul e
  have v := safe s k.1 (.stop (B G).one_mem) (by rw [map_mul,i,map_one,inv_mul_cancel])
  exact ⟨p,k.2 (v.symm ▸ (B G).one_mem),rfl⟩
end

section
variable {X Y D : Type} [Group X] [Group Y] [Group D]

lemma compRange (f : X →* Y) (i : D →* X) :
    (f.comp i).range = i.range.map f := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,⟨y,rfl⟩,rfl⟩
  rintro ⟨_,⟨y,rfl⟩,rfl⟩
  exact ⟨y,rfl⟩

lemma malMap (f : X →* Y) (hf : Injective f) {K : Subgroup X}
    (hm : Mal K ⊤) : Mal (K.map f) f.range := by
  rintro _ ⟨s,hs,rfl⟩ hn _ ⟨g,rfl⟩ ⟨z,hz,h⟩
  rw [← map_inv,← map_mul,← map_mul] at h
  rw [hf h] at hz
  exact ⟨_,hm s hs (fun e => hn (by rw [e,map_one])) g trivial hz,rfl⟩

structure Step (i : D →* X) (j : D →* Y) (c : C →* D) where
  K : Type
  [grp : Group K]
  f : X →* K
  g : Y →* K
  fi : Injective f
  gi : Injective g
  fm : Mal f.range ⊤
  gm : Mal g.range ⊤
  comm : ∀ z, f (i z) = g (j z)
  cap : ∀ x, f x ∈ g.range → x ∈ i.range
  gen : f.range ⊔ g.range = ⊤
  rel : ∀ x, x ∉ i.range → ∀ y, y ∉ j.range →
    W (f.comp (i.comp c)) (f x) (g y) = 1
  pos : ∀ t, Good i.range t → Good g.range (f t)

instance {i : D →* X} {j : D →* Y} {c : C →* D} (T : Step i j c) : Group T.K := T.grp


lemma onFactor [Frame G] (s : Seal G) (i : Bool) {f : X →* G}
    (hi : Injective f) (hr : f.range = A i) :
    Injective ((qmk (mill s)).comp f) := by
  intro x y e
  apply hi
  have h (x : X) : f x ∈ A i := hr ▸ (show f x ∈ f.range from ⟨x,rfl⟩)
  have w : (⟨f x,h x⟩ : A i) = ⟨f y,h y⟩ := mapA_inj (mill s) i e
  exact congrArg Subtype.val w

lemma package [Frame G] {i : D →* X} {j : D →* Y} {c : C →* D}
    (a : X →* G) (b : Y →* G) (d : D →* G)
    (fi : Injective a) (gi : Injective b) (di : Injective d)
    (fa : a.range = A false) (gb : b.range = A true) (de : d.range = E)
    (f : ∀ z, a (i z) = d z) (g : ∀ z, b (j z) = d z)
    (ci : Injective c) (cm : Mal c.range ⊤) : Nonempty (Step i j c) := by
  let s : Seal G := ⟨d.comp c,di.comp ci,fun z => by
    rw [← de]; exact ⟨c z,rfl⟩,by rw [compRange,← de]; exact malMap d di cm⟩
  let q := qmk (mill s)
  have h := onFactor s false fi fa
  have l := onFactor s true gi gb
  have r : (q.comp a).range = qA (mill s) false := by rw [compRange,fa]; rfl
  have t : (q.comp b).range = qA (mill s) true := by rw [compRange,gb]; rfl
  have ar : a.comp i = d := MonoidHom.ext f
  refine ⟨⟨Q (mill s),q.comp a,q.comp b,h,l,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [r]; exact factorMal _ _
  · rw [t]; exact factorMal _ _
  · intro z; simp only [MonoidHom.comp_apply,f,g]
  · intro x hx
    have hz : q (a x) ∈ qA (mill s) false ⊓ qA (mill s) true := by
      rw [← r,← t]
      exact ⟨⟨x,rfl⟩,hx⟩
    rw [inter] at hz
    obtain ⟨z,hz,e⟩ := hz
    rw [← de] at hz
    obtain ⟨u,rfl⟩ := hz
    exact ⟨u,h (by rw [MonoidHom.comp_apply,f]; exact e)⟩
  · rw [r,t]; exact generated _
  · intro x hx y hy
    have na : a x ∉ E := by
      rw [← de]
      rintro ⟨z,e⟩
      exact hx ⟨z,fi ((f z).trans e)⟩
    have nb : b y ∉ E := by
      rw [← de]
      rintro ⟨z,e⟩
      exact hy ⟨z,gi ((g z).trans e)⟩
    have e : (q.comp a).comp (i.comp c) = q.comp s.c := by
      ext z
      change q (a (i (c z))) = q (d (c z))
      rw [f]
    rw [e]
    exact rel s ⟨a x,b y,by rw [← fa]; exact ⟨x,rfl⟩,
      by rw [← gb]; exact ⟨y,rfl⟩,na,nb⟩
  intro z hg
  rw [t]
  have k := hg.map fi
  rw [← compRange,ar,de] at k
  exact preserve s (by rw [← fa]; exact ⟨z,rfl⟩) k

def factors (X Y : Type) : Bool → Type
  | false => X
  | true => Y

instance (b : Bool) : Group (factors X Y b) := by
  cases b
  · exact (inferInstance : Group X)
  exact (inferInstance : Group Y)

def glue (i : D →* X) (j : D →* Y) : (b : Bool) → D →* factors X Y b
  | false => i
  | true => j

lemma step {i : D →* X} {j : D →* Y} {c : C →* D}
    (fi : Injective i) (gi : Injective j) (ci : Injective c)
    (fm : Mal i.range ⊤) (gm : Mal j.range ⊤) (cm : Mal c.range ⊤) :
    Nonempty (Step i j c) := by
  have inj (b) : Injective (glue i j b) := by cases b; exact fi; exact gi
  have ma (b) : Mal (glue i j b).range ⊤ := by cases b; exact fm; exact gm
  obtain ⟨fr,ed,h⟩ := Amalgam.make (glue i j) inj ma
  letI := fr
  exact package (i := i) (j := j)
    (Monoid.PushoutI.of (φ := glue i j) false)
    (Monoid.PushoutI.of (φ := glue i j) true)
    (Monoid.PushoutI.base (glue i j))
    (Monoid.PushoutI.of_injective inj false) (Monoid.PushoutI.of_injective inj true)
    (Monoid.PushoutI.base_injective inj) (h false).symm (h true).symm ed.symm
    (Monoid.PushoutI.of_apply_eq_base _ false)
    (Monoid.PushoutI.of_apply_eq_base _ true) ci cm
end


namespace Start
open ConcreteK0
abbrev c : C →* K0 := cGen
abbrev t := tGen (tStep 1)

lemma mal : Mal c.range ⊤ := by
  have inj (i) : Injective (k0Maps i) := fun x y _ => Subsingleton.elim _ _
  have m (i) : Mal (k0Maps i).range ⊤ := by
    rintro _ ⟨x,rfl⟩ h
    exact (h (by cases x; exact map_one (k0Maps i))).elim
  obtain ⟨fr,_,e⟩ := Amalgam.make k0Maps inj m
  letI := fr
  change Mal (Monoid.PushoutI.of (φ := k0Maps) false).range ⊤
  rw [← e]
  intro u hu h g _ hg
  by_contra hn
  apply h
  apply fixed_pair hu (g := g⁻¹) (fun t => hn (by simpa using (A false).inv_mem t))
  rw [eq_inv_smul_iff,← mul_smul,← mul_smul]
  exact fixes.mpr hg

def degree : K0 →* K0T :=
  Monoid.PushoutI.lift
    (fun i => match i with
      | false => constOneHom K0C K0T
      | true => MonoidHom.id K0T)
    (trivialHom K0T) (by
      intro i
      cases i <;> ext x <;> cases x <;> rfl)

def deg (x : K0) : ℤ := (degree x : ZGroup).toAdd
lemma degt : deg t = 1 := by
  unfold deg degree t tGen
  rw [Monoid.PushoutI.lift_of]
  rfl

lemma degc {x : K0} (hx : x ∈ c.range) : deg x = 0 := by
  obtain ⟨a,rfl⟩ := hx
  suffices ∀ z : K0C, deg (cGen z) = 0 from this a
  intro z
  unfold deg degree cGen
  rw [Monoid.PushoutI.lift_of]
  rfl

lemma props {x r : K0} (h : Exp c.range t x r) :
    cGen (k0Erase x) = r ∧ 0 ≤ deg x ∧ (deg x = 0 → x ∈ c.range) := by
  induction h with
  | old h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨congrArg _ (erase_c a),(degc ⟨a,rfl⟩).ge,fun _ => ⟨a,rfl⟩⟩
  | new =>
    rw [erase_t,map_one,degt]
    exact ⟨rfl,by omega,by omega⟩
  | @mul a b u v _ _ h k =>
    have m : deg (a*b) = deg a + deg b := by unfold deg; rw [map_mul]; rfl
    rw [map_mul,map_mul,h.1,k.1,m]
    obtain ⟨_,ha,fa⟩ := h
    obtain ⟨_,hb,fb⟩ := k
    exact ⟨rfl,by omega,fun _ => c.range.mul_mem (fa (by omega)) (fb (by omega))⟩

lemma good : Good c.range t := by
  refine ⟨fun a b => (props a).1.symm.trans (props b).1,?_⟩
  intro x r z a b
  have m : deg x⁻¹ = -deg x := by unfold deg; rw [map_inv]; rfl
  have := (props a).2.1
  have := (props b).2.1
  exact (props a).2.2 (by omega)

lemma non : t ∉ c.range := by
  intro e
  have := degc e
  rw [degt] at this
  omega

lemma neq : W c t 1 ≠ 1 := by
  intro e
  have u : k0Erase.comp c = MonoidHom.id C := MonoidHom.ext erase_c
  have h := congrArg k0Erase e
  rw [W_map,u,erase_t,map_one] at h
  exact rot_ne_one (W_origin.symm.trans h)

lemma gen (P : Subgroup K0) (h : c.range ≤ P) (z : t ∈ P) : P = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using Monoid.PushoutI.induction_on with
  | base x => cases x; rw [show (PUnit.unit : PUnit) = 1 by rfl,map_one]; exact P.one_mem
  | mul _ _ a b => exact P.mul_mem a b
  | of i y =>
    cases i
    · exact h ⟨y,rfl⟩
    let n : ℤ := Multiplicative.toAdd (show ZGroup from y)
    have v := P.zpow_mem z n
    unfold t at v
    rw [← map_zpow] at v
    have l : (tStep 1) ^ n = y := by
      change (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd n
      rw [← ofAdd_zsmul,zsmul_eq_mul,mul_one,Int.cast_id]
    rw [l] at v
    exact v
end Start


structure Chain (G : Type) [Group G] where
  c : C →* G
  ci : Injective c
  H : ℕ → Subgroup G
  base : H 0 = c.range
  mono : Monotone H
  cov : ∀ y, ∃ n, y ∈ H n
  mal : ∀ n, Mal (H n) ⊤

namespace Chain
variable (L : Chain G)

def j (n : ℕ) : L.H n →* L.H (n+1) := Subgroup.inclusion (L.mono (Nat.le_succ n))

def d (n : ℕ) : C →* L.H n :=
  L.c.codRestrict _ (fun z => L.mono (Nat.zero_le n) (by rw [L.base]; exact ⟨z,rfl⟩))

lemma di (n : ℕ) : Injective (L.d n) :=
  fun _ _ e => L.ci (congrArg Subtype.val e)

lemma jd (n : ℕ) : (L.j n).comp (L.d n) = L.d (n+1) := rfl

lemma pullMal {X : Type} [Group X] {f : X →* G} (i : Injective f)
    {D : Subgroup X} {n : ℕ} (h : ∀ x, x ∈ D ↔ f x ∈ L.H n) : Mal D ⊤ := by
  intro x hx hn g _ hg
  exact (h _).mpr (L.mal n _ ((h x).mp hx)
    (fun e => hn (i (e.trans (map_one f).symm))) _ trivial
    (by rw [← map_inv,← map_mul,← map_mul]; exact (h _).mp hg))

lemma dm (n : ℕ) : Mal (L.d n).range ⊤ := by
  apply L.pullMal (L.H n).subtype_injective (n := 0)
  intro x
  rw [L.base]
  constructor
  · rintro ⟨z,rfl⟩; exact ⟨z,rfl⟩
  rintro ⟨z,e⟩; exact ⟨z,Subtype.ext e⟩

lemma jm (n : ℕ) : Mal (L.j n).range ⊤ := by
  apply L.pullMal (L.H (n+1)).subtype_injective (n := n)
  intro x
  constructor
  · rintro ⟨z,rfl⟩; exact z.property
  intro a; exact ⟨⟨x,a⟩,rfl⟩


structure Level (n : ℕ) where
  K : Type
  [grp : Group K]
  i : L.H n →* K
  t : K
  inj : Injective i
  mal : Mal i.range ⊤
  good : Good i.range t
  out : t ∉ i.range
  nz : W (i.comp (L.d n)) t 1 ≠ 1
  gen : ∀ P : Subgroup K, i.range ≤ P → t ∈ P → P = ⊤

instance {L : Chain G} {n} (S : L.Level n) : Group S.K := S.grp

lemma initial : Nonempty (L.Level 0) := by
  have sur : Surjective (L.d 0) := by
    intro x
    have e : (x:G) ∈ L.c.range := (le_of_eq L.base) x.property
    obtain ⟨z,h⟩ := e
    exact ⟨z,Subtype.ext h⟩
  let u := MulEquiv.ofBijective (L.d 0) ⟨L.di 0,sur⟩
  let f := Start.c.comp u.symm.toMonoidHom
  have e : f.range = Start.c.range := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨u.symm z,rfl⟩
    rintro ⟨z,rfl⟩
    exact ⟨u z,congrArg Start.c (u.symm_apply_apply z)⟩
  have eq : f.comp (L.d 0) = Start.c :=
    MonoidHom.ext (fun z => congrArg Start.c (u.symm_apply_apply z))
  refine ⟨⟨ConcreteK0.K0,f,Start.t,ConcreteK0.cGen_injective.comp u.symm.injective,
    e.symm ▸ Start.mal,?_,?_,?_,?_⟩⟩
  · rw [e]; exact Start.good
  · rw [e]; exact Start.non
  · rw [eq]; exact Start.neq
  rw [e]; exact Start.gen

structure Link {n : ℕ} (S : L.Level n) (T : L.Level (n+1)) where
  f : S.K →* T.K
  inj : Injective f
  mal : Mal f.range ⊤
  comm : ∀ y, f (S.i y) = T.i (L.j n y)
  cap : ∀ x, f x ∈ T.i.range → x ∈ S.i.range
  new : f S.t = T.t
  rel : ∀ x, x ∉ S.i.range → ∀ y, y ∉ (L.j n).range →
    W (T.i.comp (L.d (n+1))) (f x) (T.i y) = 1

lemma extend {n : ℕ} (S : L.Level n) :
    ∃ T : L.Level (n+1), Nonempty (L.Link S T) := by
  obtain ⟨R⟩ := step (j := L.j n) S.inj (Subgroup.inclusion_injective (L.mono (Nat.le_succ n)))
    (L.di n) S.mal (L.jm n) (L.dm n)
  have eq : R.f.comp (S.i.comp (L.d n)) = R.g.comp (L.d (n+1)) :=
    MonoidHom.ext (fun z => R.comm (L.d n z))
  have nz : W (R.g.comp (L.d (n+1))) (R.f S.t) 1 ≠ 1 := by
    intro h
    apply S.nz
    apply R.fi
    rw [W_map,eq,map_one,h]
  have gen (P : Subgroup R.K) (h : R.g.range ≤ P) (z : R.f S.t ∈ P) : P = ⊤ := by
    have u := S.gen (P.comap R.f) (by
      rintro _ ⟨a,rfl⟩
      exact h ⟨L.j n a,(R.comm a).symm⟩) z
    apply top_unique
    rw [← R.gen]
    refine sup_le ?_ h
    rintro _ ⟨a,rfl⟩
    exact (show a ∈ P.comap R.f by rw [u]; trivial)
  refine ⟨⟨R.K,R.g,R.f S.t,R.gi,R.gm,R.pos _ S.good,
    fun h => S.out (R.cap _ h),nz,gen⟩,⟨⟨R.f,R.fi,R.fm,R.comm,R.cap,rfl,?_⟩⟩⟩
  intro x hx y hy
  exact eq ▸ R.rel x hx y hy


def Lvl (n : ℕ) : L.Level n :=
  Nat.rec L.initial.some (fun _ S => (L.extend S).choose) n

def link (n : ℕ) : L.Link (L.Lvl n) (L.Lvl (n+1)) :=
  (L.extend (L.Lvl n)).choose_spec.some

abbrev K (n : ℕ) := (L.Lvl n).K
abbrev I (n : ℕ) := (L.Lvl n).i
abbrev T (n : ℕ) := (L.Lvl n).t
abbrev liftK (n : ℕ) := (L.link n).f

def up {n m : ℕ} (h : n ≤ m) : L.K n →* L.K m :=
  Nat.leRecOn (C := fun k => L.K n →* L.K k) h
    (@fun k f => (L.liftK k).comp f) (MonoidHom.id _)

lemma uid (n : ℕ) (x : L.K n) : L.up le_rfl x = x := by
  rw [up,Nat.leRecOn_self]; rfl

lemma usuc {n m : ℕ} (h : n ≤ m) (x : L.K n) :
    L.up (Nat.le.step h) x = L.liftK m (L.up h x) := by
  rw [up,Nat.leRecOn_succ h]; rfl

lemma uinj {n m : ℕ} (h : n ≤ m) : Injective (L.up h) := by
  induction h with
  | refl => intro x y e; rwa [uid,uid] at e
  | @step m h ih =>
    intro x y e
    rw [usuc _ h,usuc _ h] at e
    exact ih ((L.link m).inj e)

instance sys : DirectedSystem L.K (fun _ _ h => L.up h) where
  map_self := L.uid
  map_map := by
    intro i j k a b x
    induction b with
    | refl => rw [uid]
    | step h ih =>
      rw [usuc _ h,usuc _ (a.trans h),ih]

abbrev U := DirectLimit L.K (fun _ _ h => L.up h)

def into (n : ℕ) : L.K n →* L.U where
  toFun x := ⟦⟨n,x⟩⟧
  map_one' := (DirectLimit.one_def n).symm
  map_mul' x y := (DirectLimit.mul_def n x y).symm

lemma inj (n : ℕ) : Injective (L.into n) :=
  DirectLimit.mk_injective (fun _ _ h => L.up h) (fun _ _ h => L.uinj h) n

lemma onto (x : L.U) : ∃ n, ∃ y, x = L.into n y :=
  DirectLimit.exists_eq_mk (f := fun _ _ h => L.up h) x

lemma comp (n : ℕ) (x : L.K n) : L.into (n+1) (L.liftK n x) = L.into n x := by
  have h : L.into (n+1) (L.up (Nat.le_succ n) x) = L.into n x :=
    DirectLimit.mk_apply _ _ x (Nat.le_succ n)
  rwa [usuc _ (le_refl n),uid] at h

def R (n : ℕ) := (L.into n).range
def O (n : ℕ) := (L.into n).comp (L.I n)
def D (n : ℕ) := (L.O n).range
def t := L.into 0 (L.T 0)

lemma rn (n : ℕ) : L.R n = (L.liftK n).range.map (L.into (n+1)) := by
  have e : L.into n = (L.into (n+1)).comp (L.liftK n) :=
    MonoidHom.ext (fun x => (L.comp n x).symm)
  rw [R,e,compRange]

lemma rm : Monotone L.R := monotone_nat_of_le_succ (by
  rintro n _ ⟨x,rfl⟩
  exact ⟨L.liftK n x,L.comp n x⟩)

lemma os (n : ℕ) (x : L.H n) : L.O (n+1) (L.j n x) = L.O n x := by
  change L.into (n+1) ((L.Lvl (n+1)).i _) = _
  rw [← (L.link n).comm]
  exact L.comp _ _

lemma oi (n : ℕ) : Injective (L.O n) := (L.inj n).comp (L.Lvl n).inj

lemma monoD : Monotone L.D := monotone_nat_of_le_succ (by
  rintro n _ ⟨x,rfl⟩
  exact ⟨L.j n x,L.os _ _⟩)

lemma tval (n : ℕ) : L.into n (L.T n) = L.t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold T
    rw [← (L.link n).new]
    exact (L.comp n _).trans ih


lemma ov {m n : ℕ} (le : m ≤ n) (x : L.H m) :
    L.O m x = L.O n ⟨x,L.mono le x.property⟩ := by
  induction le with
  | refl => rfl
  | @step n h ih => exact ih.trans (L.os n _).symm

def pick (x : G) := (L.cov x).choose
def img (x : G) := L.O (L.pick x) ⟨x,(L.cov x).choose_spec⟩

lemma atImg (n : ℕ) (x : L.H n) : L.img x = L.O n x := by
  unfold img
  rw [L.ov (le_max_left _ n),L.ov (le_max_right (L.pick x) n) x]

def old : G →* L.U where
  toFun := L.img
  map_one' := (L.atImg 0 1).trans (map_one _)
  map_mul' x y := by
    obtain ⟨i,a⟩ := L.cov x
    obtain ⟨j,b⟩ := L.cov y
    let u : L.H (max i j) := ⟨x,L.mono (le_max_left _ _) a⟩
    let v : L.H (max i j) := ⟨y,L.mono (le_max_right _ _) b⟩
    exact (L.atImg _ (u*v)).trans ((map_mul _ u v).trans
      (congrArg₂ (· * ·) (L.atImg _ u).symm (L.atImg _ v).symm))

lemma oldInj : Injective L.old := by
  intro x y h
  obtain ⟨i,a⟩ := L.cov x
  obtain ⟨j,b⟩ := L.cov y
  let u : L.H (max i j) := ⟨x,L.mono (le_max_left _ _) a⟩
  let v : L.H (max i j) := ⟨y,L.mono (le_max_right _ _) b⟩
  exact congrArg Subtype.val (L.oi _ (((L.atImg _ u).symm.trans h).trans (L.atImg _ v)))

lemma dmapped (n : ℕ) : L.D n = (L.H n).map L.old := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,L.atImg _ _⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨⟨x,h⟩,(L.atImg _ _).symm⟩

lemma bot (n : ℕ) : L.D n ≤ L.R n := by
  rintro _ ⟨x,rfl⟩
  exact ⟨L.I _ x,rfl⟩

lemma down {x : L.U} (n : ℕ) (hx : x ∈ L.R n) (h : x ∈ L.D (n+1)) :
    x ∈ L.D n := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,e⟩ := h
  obtain ⟨z,rfl⟩ := (L.link n).cap u ⟨v,L.inj _ (e.trans (L.comp _ _).symm)⟩
  exact ⟨z,rfl⟩

lemma cap {x : L.U} {n : ℕ} (a : x ∈ L.R n) (b : x ∈ L.old.range) :
    x ∈ L.D n := by
  obtain ⟨y,rfl⟩ := b
  obtain ⟨m,h⟩ := L.cov y
  suffices ∀ k, n ≤ k → L.old y ∈ L.D k → L.old y ∈ L.D n by
    apply this (max n m) (le_max_left _ _)
    rw [dmapped]
    exact ⟨_,L.mono (le_max_right _ _) h,rfl⟩
  intro k hk
  induction hk with
  | refl => exact id
  | @step k e ih => exact fun h => ih (L.down k (L.rm e a) h)

lemma malTrans {X Y Z : Subgroup G} (le : X ≤ Y) (a : Mal X Y) (b : Mal Y Z) :
    Mal X Z := by
  intro x hx hn g hg h
  exact a x hx hn g (b x (le hx) hn g hg (le h)) h

lemma malR (n : ℕ) : Mal (L.R n) ⊤ := by
  have k (m : ℕ) (h : n ≤ m) : Mal (L.R n) (L.R m) := by
    induction h with
    | refl => exact fun _ _ _ _ h _ => h
    | @step m e ih =>
      apply malTrans (L.rm e) ih
      rw [L.rn m]
      exact malMap _ (L.inj _) (L.link m).mal
  intro x hx hn g _ h
  obtain ⟨m,y,rfl⟩ := L.onto g
  exact k (max n m) (le_max_left _ _) _ hx hn _
    (L.rm (le_max_right _ _) ⟨y,rfl⟩) h

lemma malD (n : ℕ) : Mal (L.D n) (L.R n) := by
  rw [D,O,compRange]
  exact malMap _ (L.inj _) (L.Lvl n).mal

lemma oldMal : Mal L.old.range ⊤ := by
  intro x hx hn g _ h
  obtain ⟨n,u,rfl⟩ := L.onto x
  obtain ⟨m,y,rfl⟩ := L.onto g
  let k := max n m
  have a : L.into n u ∈ L.R k := L.rm (le_max_left _ _) ⟨_,rfl⟩
  have b : L.into m y ∈ L.R k := L.rm (le_max_right _ _) ⟨_,rfl⟩
  have q := L.malD k _ (L.cap a hx) hn _ b
    (L.cap ((L.R k).mul_mem ((L.R k).mul_mem b a) ((L.R k).inv_mem b)) h)
  rw [dmapped] at q
  obtain ⟨z,_,e⟩ := q
  exact ⟨z,e⟩


lemma goodD (n : ℕ) : Good (L.D n) L.t := by
  have h := (L.Lvl n).good.map (L.inj n)
  rw [D,O,compRange,← L.tval n]
  exact h

lemma outD (n : ℕ) : L.t ∉ L.D n := by
  rintro ⟨y,e⟩
  exact (L.Lvl n).out ⟨y,L.inj n (e.trans (L.tval n).symm)⟩

lemma oldOut : L.t ∉ L.old.range :=
  fun h => L.outD 0 (L.cap (n := 0) ⟨_,L.tval 0⟩ h)

lemma grow {X : Type} [Group X] {A B : Subgroup X} {x y t : X}
    (le : A ≤ B) (h : Exp A t x y) : Exp B t x y := by
  induction h with
  | old h => exact .old (le h)
  | new => exact .new
  | mul _ _ i j => exact .mul i j

lemma finiteExp {x y : L.U} (h : Exp L.old.range L.t x y) :
    ∃ n, Exp (L.D n) L.t x y := by
  induction h with
  | old h =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨n,a⟩ := L.cov x
    exact ⟨n,.old (by rw [dmapped]; exact ⟨x,a,rfl⟩)⟩
  | new => exact ⟨0,.new⟩
  | mul _ _ i j =>
    obtain ⟨n,a⟩ := i
    obtain ⟨m,b⟩ := j
    exact ⟨max n m,.mul (grow (L.monoD (le_max_left _ _)) a)
      (grow (L.monoD (le_max_right _ _)) b)⟩

lemma oldGood : Good L.old.range L.t := by
  constructor
  · intro x r u a b
    obtain ⟨n,h⟩ := L.finiteExp a
    obtain ⟨m,k⟩ := L.finiteExp b
    exact (L.goodD (max n m)).det (grow (L.monoD (le_max_left _ _)) h)
      (grow (L.monoD (le_max_right _ _)) k)
  intro x r u a b
  obtain ⟨n,h⟩ := L.finiteExp a
  obtain ⟨m,k⟩ := L.finiteExp b
  have l := (L.goodD (max n m)).unit (grow (L.monoD (le_max_left _ _)) h)
    (grow (L.monoD (le_max_right _ _)) k)
  rw [dmapped] at l
  obtain ⟨y,_,e⟩ := l
  exact ⟨y,e⟩

lemma coeff (n : ℕ) :
    (L.into n).comp ((L.I n).comp (L.d n)) = L.old.comp L.c :=
  MonoidHom.ext (fun z => (L.atImg n (L.d n z)).symm)

lemma nonword : W (L.old.comp L.c) L.t 1 ≠ 1 := by
  intro e
  apply (L.Lvl 0).nz
  apply L.inj 0
  rw [W_map,L.coeff,map_one,L.tval,e]

lemma hit {n : ℕ} {x : L.U} (hx : x ∈ L.R n) (h : x ∉ L.D n)
    {y : G} (hy : y ∉ L.H n) (e : y ∈ L.H (n+1)) :
    W (L.old.comp L.c) x (L.old y) = 1 := by
  obtain ⟨a,rfl⟩ := hx
  let b : L.H (n+1) := ⟨y,e⟩
  have hb : b ∉ (L.j n).range := by
    rintro ⟨u,h⟩
    have hu : (u:G) = y := congrArg Subtype.val h
    exact hy (hu ▸ u.property)
  have ha : a ∉ (L.I n).range := by
    rintro ⟨v,rfl⟩; exact h ⟨v,rfl⟩
  have v := congrArg (L.into (n+1)) ((L.link n).rel a ha b hb)
  rw [W_map,map_one,L.coeff,L.comp] at v
  have f : L.old y = L.into (n+1) (L.I _ b) := L.atImg _ b
  rw [f]
  exact v

lemma wordLater {n : ℕ} {x : L.U} (hx : x ∈ L.R n) (h : x ∉ L.old.range)
    {y : G} (hy : y ∉ L.H n) : W (L.old.comp L.c) x (L.old y) = 1 := by
  obtain ⟨m,e⟩ := L.cov y
  have hm : n ≤ m := le_of_not_gt (fun a => hy (L.mono a.le e))
  induction hm with
  | refl => exact (hy e).elim
  | @step k l ih =>
    by_cases a : y ∈ L.H k
    · exact ih a
    apply L.hit (L.rm l hx) _ a e
    rw [dmapped]
    rintro ⟨z,_,rfl⟩
    exact h ⟨z,rfl⟩

lemma wordOld {y : G} (h : y ∉ L.c.range) :
    W (L.old.comp L.c) L.t (L.old y) = 1 :=
  L.wordLater (n := 0) ⟨_,L.tval _⟩ L.oldOut (by rwa [L.base])


lemma generated (n : ℕ) (P : Subgroup L.U)
    (le : L.D n ≤ P) (t : L.t ∈ P) : L.R n ≤ P := by
  have a := (L.Lvl n).gen (P.comap (L.into n)) (by
    rintro _ ⟨x,rfl⟩
    exact le ⟨x,rfl⟩) (by
      change L.into n (L.T n) ∈ P
      rwa [L.tval])
  rintro _ ⟨x,rfl⟩
  exact (show x ∈ P.comap (L.into n) by rw [a]; trivial)

open scoped Pointwise in
lemma smallClosure {S : Set G} (h : S.Countable) :
    (Subgroup.closure S : Set G).Countable := by
  have q : (S⁻¹ : Set G).Countable := by
    apply (h.image Inv.inv).mono
    intro x hx
    exact ⟨x⁻¹,hx,inv_inv _⟩
  letI : Countable ↥(S ∪ S⁻¹) := (h.union q).to_subtype
  change ((Subgroup.closure S).toSubmonoid : Set G).Countable
  rw [Subgroup.closure_toSubmonoid,Submonoid.closure_eq_image_prod,← Set.range_list_map_coe]
  exact (Set.countable_range _).image _

lemma count [Countable G] : Countable L.U := by
  let P := Subgroup.closure (insert L.t (Set.range L.old))
  have h : P = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨n,y,rfl⟩ := L.onto x
    apply L.generated n _ _ (Subgroup.subset_closure (mem_insert _ _)) ⟨y,rfl⟩
    rw [dmapped]
    rintro _ ⟨z,_,rfl⟩
    exact Subgroup.subset_closure (.inr ⟨z,rfl⟩)
  have k : (P : Set L.U).Countable := smallClosure ((Set.countable_range _).insert _)
  rw [h,Subgroup.coe_top] at k
  exact Set.countable_univ_iff.mp k
end Chain


namespace Outer
abbrev R : Type := (Cardinal.aleph 1).ord.ToType

lemma early (i : R) : Countable (Iio i) :=
  ((Cardinal.countable_iff_lt_aleph_one _).mpr (Cardinal.mk_Iio_toType_ord_lt i)).to_subtype

def InPart {X : Type} [Group X] (c : C →* X) (e : R → ℕ → X)
    (J : Set R) (x : X) := x ∈ c.range ∨ ∃ i ∈ J, ∃ n, e i n = x

def Pocket {X : Type} [Group X] (c : C →* X) (e : R → ℕ → X) (J : Set R)
    (T : Set X) := T.Finite ∧ c.range ≤ Subgroup.closure T ∧
  Mal (Subgroup.closure T) ⊤ ∧
    ∃ F : Set R, F.Finite ∧ F ⊆ J ∧ ∀ x ∈ Subgroup.closure T, InPart c e F x

structure World (J : Set R) where
  X : Type
  [grp : Group X]
  c : C →* X
  ci : Injective c
  cm : Mal c.range ⊤
  e : R → ℕ → X
  cover : ∀ x, InPart c e J x
  localFG : ∀ S : Set X, S.Finite → ∃ T, Pocket c e J T ∧ S ⊆ Subgroup.closure T

instance {J : Set R} (A : World J) : Group A.X := A.grp

variable {J M N : Set R} (A : World J) (B : World M)
lemma World.count [Countable J] : Countable A.X := by
  have k : (Set.range A.c ∪ Set.range (fun z : J × ℕ => A.e z.1 z.2)).Countable :=
    (countable_range _).union (countable_range _)
  apply countable_univ_iff.mp
  apply k.mono
  intro x _
  rcases A.cover x with h|⟨i,a,n,rfl⟩
  · exact .inl h
  exact .inr ⟨(⟨i,a⟩,n),rfl⟩

structure Emb where
  f : A.X →* B.X
  inj : Injective f
  mal : Mal f.range ⊤
  c : ∀ z, f (A.c z) = B.c z
  e : ∀ i ∈ J, ∀ n, f (A.e i n) = B.e i n

namespace Emb
variable {A B}
lemma uniq (u v : Emb A B) (x : A.X) : u.f x = v.f x := by
  rcases A.cover x with ⟨z,rfl⟩|⟨i,h,n,rfl⟩
  · rw [u.c,v.c]
  rw [u.e _ h,v.e _ h]

def id (A : World J) : Emb A A where
  f := MonoidHom.id _
  inj := fun _ _ h => h
  mal := fun _ _ _ g _ _ => ⟨g,rfl⟩
  c _ := rfl
  e _ _ _ := rfl

def trans {D : World N} (u : Emb A B) (v : Emb B D) (h : J ⊆ M) : Emb A D where
  f := v.f.comp u.f
  inj := v.inj.comp u.inj
  mal := by
    rw [compRange]
    exact Chain.malTrans (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
      (malMap _ v.inj u.mal) v.mal
  c z := by simp only [MonoidHom.comp_apply,u.c,v.c]
  e i a n := by simp only [MonoidHom.comp_apply,u.e i a,v.e i (h a)]

lemma range (u : Emb A B) (x : B.X) : x ∈ u.f.range ↔ InPart B.c B.e J x := by
  constructor
  · rintro ⟨y,rfl⟩
    rcases A.cover y with ⟨z,rfl⟩|⟨i,h,n,rfl⟩
    · exact .inl ⟨z,(u.c z).symm⟩
    exact .inr ⟨i,h,n,(u.e i h n).symm⟩
  rintro (⟨z,rfl⟩|⟨i,h,n,rfl⟩)
  · exact ⟨_,u.c z⟩
  exact ⟨_,u.e i h n⟩
end Emb


lemma World.run [Countable J] :
    ∃ L : Chain A.X, L.c = A.c ∧ ∀ n, ∃ T, L.H n = Subgroup.closure T ∧
      Pocket A.c A.e J T := by
  letI := A.count
  obtain ⟨f,hf⟩ := exists_surjective_nat A.X
  let P := {s : Set A.X // Pocket A.c A.e J s}
  have e : Subgroup.closure (A.c.range : Set A.X) = A.c.range :=
    Subgroup.closure_eq _
  let init : P := ⟨A.c.range,Set.finite_range A.c,e.ge,e.symm ▸ A.cm,
    ∅,finite_empty,empty_subset _,fun x hx => .inl (e.le hx)⟩
  have grow (n : ℕ) (T : P) := A.localFG (insert (f n) T.val) (T.property.1.insert _)
  let nxt (n : ℕ) (T : P) : P := ⟨_,(grow n T).choose_spec.1⟩
  let Z : ℕ → P := Nat.rec init nxt
  let H n := Subgroup.closure (Z n).val
  have incl (n : ℕ) : insert (f n) (Z n).val ⊆ H (n+1) :=
    (grow n (Z n)).choose_spec.2
  have mono : Monotone H := monotone_nat_of_le_succ (fun n =>
    (Subgroup.closure_le _).mpr (fun _ h => incl n (.inr h)))
  exact ⟨⟨A.c,A.ci,H,e,mono,fun y =>
    (hf y).elim fun n h => ⟨n+1,h ▸ incl n (.inl rfl)⟩,
    fun n => (Z n).property.2.2.1⟩,rfl,fun n => ⟨_,rfl,(Z n).property⟩⟩

lemma finitely {X : Type} {I : Type} [LinearOrder I] [Nonempty I]
    (f : I → Set X) (m : Monotone f) (cover : ∀ x, ∃ i, x ∈ f i)
    {S : Set X} (h : S.Finite) : ∃ i, S ⊆ f i := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact ⟨Classical.arbitrary _,empty_subset _⟩
  | @insert x S _ _ ih =>
    obtain ⟨i,a⟩ := ih
    obtain ⟨j,b⟩ := cover x
    exact ⟨max i j,insert_subset (m (le_max_right _ _) b) (a.trans (m (le_max_left _ _)))⟩

structure Grow (i : R) (A : World (Iio i)) where
  L : Chain A.X
  eq : L.c = A.c
  spec : ∀ n, ∃ T, L.H n = Subgroup.closure T ∧ Pocket A.c A.e (Iio i) T
  u : ℕ → L.U
  out : ∀ n, u n ∉ L.old.range
  all : ∀ x, x ∉ L.old.range → ∃ n, u n = x

lemma growExists {i : R} (A : World (Iio i)) : Nonempty (Grow i A) := by
  letI := early i
  obtain ⟨L,e,h⟩ := A.run
  letI := A.count
  letI := L.count
  let S := {x : L.U // x ∉ L.old.range}
  letI : Nonempty S := ⟨⟨L.t,L.oldOut⟩⟩
  obtain ⟨f,k⟩ := exists_surjective_nat S
  refine ⟨⟨L,e,h,fun n => (f n).val,fun n => (f n).property,?_⟩⟩
  intro x hx
  obtain ⟨n,hn⟩ := k ⟨x,hx⟩
  exact ⟨n,congrArg Subtype.val hn⟩

namespace Grow
variable {i : R} {A : World (Iio i)} (P : Grow i A)

def label (r : R) (n : ℕ) := if r = i then P.u n else P.L.old (A.e r n)
def co := P.L.old.comp A.c

lemma fromOld {F : Set R} (h : F ⊆ Iio i) {x : A.X} (a : InPart A.c A.e F x) :
    InPart P.co P.label (insert i F) (P.L.old x) := by
  rcases a with ⟨z,rfl⟩|⟨r,k,n,rfl⟩
  · exact .inl ⟨z,rfl⟩
  exact .inr ⟨r,.inr k,n,if_neg (ne_of_lt (h k))⟩

lemma inside {F : Set R} (h : F ⊆ Iio i) {x : P.L.U}
    (a : ∀ y, P.L.old y = x → InPart A.c A.e F y) :
    InPart P.co P.label (insert i F) x := by
  by_cases k : x ∈ P.L.old.range
  · obtain ⟨y,rfl⟩ := k
    exact P.fromOld h (a y rfl)
  obtain ⟨n,rfl⟩ := P.all x k
  exact .inr ⟨i,.inl rfl,n,if_pos rfl⟩

lemma small (n : ℕ) :
    ∃ T, Pocket P.co P.label (Iic i) T ∧ P.L.R n = Subgroup.closure T := by
  obtain ⟨S,e,h,a,_,F,b,k,l⟩ := P.spec n
  let T := insert P.L.t (P.L.old '' S)
  have d : P.L.D n = Subgroup.closure (P.L.old '' S) := by
    rw [Chain.dmapped,e,MonoidHom.map_closure]
  have j : P.L.D n ≤ Subgroup.closure T := by
    rw [d]; exact Subgroup.closure_mono (subset_insert _ _)
  have q : P.L.R n = Subgroup.closure T := by
    refine le_antisymm (P.L.generated n _ j (Subgroup.subset_closure (.inl rfl)))
      ((Subgroup.closure_le _).mpr (insert_subset ⟨_,P.L.tval _⟩ ?_))
    intro x hx
    exact P.L.bot n (d.ge (Subgroup.subset_closure hx))
  refine ⟨T,⟨(h.image _).insert _,?_,q ▸ P.L.malR n,
    insert i F,b.insert _,?_,?_⟩,q⟩
  · rintro _ ⟨z,rfl⟩
    apply j
    rw [Chain.dmapped,e]
    exact ⟨_,a ⟨z,rfl⟩,rfl⟩
  · rintro r (rfl|hr)
    · exact le_refl r
    exact (show r < i from k hr).le
  intro x hx
  apply P.inside k
  rintro y rfl
  have u := P.L.cap (q.ge hx) ⟨y,rfl⟩
  rw [Chain.dmapped,e] at u
  obtain ⟨z,hz,eq⟩ := u
  exact l _ (P.L.oldInj eq ▸ hz)

def after : World (Iic i) where
  X := P.L.U
  c := P.co
  ci := P.L.oldInj.comp A.ci
  cm := by
    rw [co,compRange]
    exact Chain.malTrans (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
      (malMap _ P.L.oldInj A.cm) P.L.oldMal
  e := P.label
  cover x := by
    rw [← Iio_insert]
    exact P.inside (Subset.refl _) (fun y _ => A.cover y)
  localFG S h := by
    obtain ⟨n,a⟩ := finitely (fun n => (P.L.R n : Set P.L.U)) (fun _ _ he => P.L.rm he)
      (by intro x; obtain ⟨n,y,rfl⟩ := P.L.onto x; exact ⟨n,y,rfl⟩) h
    obtain ⟨T,b,e⟩ := P.small n
    exact ⟨T,b,a.trans e.le⟩

def inc : Emb A P.after where
  f := P.L.old
  inj := P.L.oldInj
  mal := P.L.oldMal
  c _ := rfl
  e j h _ := (if_neg (ne_of_lt h)).symm
end Grow


structure Ladder (J : Set R) where
  low : ∀ i ∈ J, Iic i ⊆ J
  W : ∀ i : J, World (Iic i.val)
  up : ∀ i j : J, i ≤ j → Emb (W i) (W j)

namespace Ladder
variable (D : Ladder J)
abbrev X (i : J) := (D.W i).X
abbrev f (i j : J) (h : i ≤ j) := (D.up i j h).f

instance sys : DirectedSystem D.X (fun i j h => D.f i j h) where
  map_self i x := (D.up i i le_rfl).uniq (Emb.id _) x
  map_map k j i a b x :=
    ((D.up i j a).trans (D.up j k b) (Iic_subset_Iic.mpr a)).uniq
      (D.up i k (a.trans b)) x

variable [Nonempty J]
abbrev U := DirectLimit D.X (fun i j h => D.f i j h)

def into (i : J) : D.X i →* D.U where
  toFun x := ⟦⟨i,x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def i x y).symm

lemma inj (i : J) : Injective (D.into i) :=
  DirectLimit.mk_injective (fun i j h => D.f i j h) (fun i j h => (D.up i j h).inj) i

lemma onto (x : D.U) : ∃ i y, x = D.into i y :=
  DirectLimit.exists_eq_mk (f := fun i j h => D.f i j h) x

lemma comp {i j : J} (h : i ≤ j) : D.into i = (D.into j).comp (D.f i j h) :=
  MonoidHom.ext (fun x => (DirectLimit.mk_apply _ _ x h).symm)

lemma mono {i j : J} (h : i ≤ j) : (D.into i).range ≤ (D.into j).range := by
  rw [D.comp h,compRange]
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

lemma mal (i : J) : Mal (D.into i).range ⊤ := by
  intro x hx hn g _ h
  obtain ⟨j,y,rfl⟩ := D.onto g
  have v : Mal (D.into i).range (D.into (max i j)).range := by
    rw [D.comp (le_max_left _ _),compRange]
    exact malMap _ (D.inj _) (D.up _ _ _).mal
  exact v _ hx hn _ (D.mono (le_max_right _ _) ⟨y,rfl⟩) h

def c := (D.into (Classical.arbitrary J)).comp (D.W (Classical.arbitrary J)).c
def e (i : R) (n : ℕ) := if h : i ∈ J then
    D.into ⟨i,h⟩ ((D.W ⟨i,h⟩).e i n) else 1

lemma cf (i : J) (z : C) : D.into i ((D.W i).c z) = D.c z := by
  let j := Classical.arbitrary J
  change _ = D.into j ((D.W j).c z)
  rw [D.comp (le_max_left i j),D.comp (le_max_right i j)]
  simp only [MonoidHom.comp_apply,f,Emb.c]

lemma ef (i : J) (r : R) (h : r ∈ Iic i.val) (n : ℕ) :
    D.into i ((D.W i).e r n) = D.e r n := by
  have a := D.low _ i.property h
  let j : J := ⟨r,a⟩
  rw [e,dif_pos a,D.comp (show j ≤ i from h)]
  exact congrArg (D.into i) ((D.up j i h).e r (le_refl r) n).symm

lemma part (i : J) {F : Set R} (k : F ⊆ Iic i.val) {x : D.X i}
    (h : InPart (D.W i).c (D.W i).e F x) :
    InPart D.c D.e F (D.into i x) := by
  rcases h with ⟨z,rfl⟩|⟨r,a,n,rfl⟩
  · exact .inl ⟨z,(D.cf i z).symm⟩
  exact .inr ⟨r,a,n,(D.ef i r (k a) n).symm⟩

lemma pocket (i : J) {T : Set (D.X i)}
    (h : Pocket (D.W i).c (D.W i).e (Iic i.val) T) :
    Pocket D.c D.e J (D.into i '' T) := by
  obtain ⟨a,b,m,F,d,k,l⟩ := h
  unfold Pocket
  rw [← MonoidHom.map_closure]
  refine ⟨a.image _,?_,Chain.malTrans ?_ (malMap _ (D.inj i) m) (D.mal i),
    F,d,k.trans (D.low _ i.property),?_⟩
  · rintro _ ⟨z,rfl⟩; exact ⟨_,b ⟨z,rfl⟩,D.cf i z⟩
  · rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩
  rintro _ ⟨x,hx,rfl⟩; exact D.part i k (l x hx)

def world : World J where
  X := D.U
  c := D.c
  ci := (D.inj (Classical.arbitrary J)).comp (D.W (Classical.arbitrary J)).ci
  cm := by
    rw [c,compRange]
    exact Chain.malTrans (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
      (malMap _ (D.inj _) (D.W _).cm) (D.mal _)
  e := D.e
  cover x := by
    obtain ⟨i,y,rfl⟩ := D.onto x
    rcases D.part i (Subset.refl _) ((D.W i).cover y) with a|⟨r,k,h⟩
    · exact .inl a
    exact .inr ⟨r,D.low _ i.property k,h⟩
  localFG S h := by
    obtain ⟨i,a⟩ := finitely (fun i => ((D.into i).range : Set D.U))
      (fun _ _ k => D.mono k) (by
        intro x
        obtain ⟨i,y,rfl⟩ := D.onto x
        exact ⟨i,y,rfl⟩) h
    obtain ⟨T,b,k⟩ := (D.W i).localFG (D.into i ⁻¹' S)
      (h.preimage (D.inj i).injOn)
    refine ⟨_,D.pocket i b,?_⟩
    rw [← MonoidHom.map_closure]
    intro x hx
    obtain ⟨y,rfl⟩ := a hx
    exact ⟨y,k hx,rfl⟩

def embed (i : J) : Emb (D.W i) D.world :=
  ⟨D.into i,D.inj i,D.mal i,D.cf i,D.ef i⟩
end Ladder


def seed (J : Set R) : World J where
  X := C
  c := MonoidHom.id C
  ci := Function.injective_id
  cm := fun _ _ _ g _ _ => ⟨g,rfl⟩
  e _ _ := 1
  cover x := .inl ⟨x,rfl⟩
  localFG S _ := by
    have a (x : C) : x ∈ Subgroup.closure (univ : Set C) := Subgroup.subset_closure trivial
    exact ⟨univ,⟨finite_univ,fun x _ => a x,fun _ _ _ g _ _ => a g,
      ∅,finite_empty,empty_subset _,fun x _ => .inl ⟨x,rfl⟩⟩,fun x _ => a x⟩

def plus {i : R} (A : World (Iio i)) := (growExists A).some

def Adds (i : R) (s : ∀ j, j < i → World (Iio j)) (B : World (Iio i)) :=
  ∀ j (a : j < i), Nonempty (Emb (plus (s j a)).after B)

def advance (i : R) (s : ∀ j, j < i → World (Iio j)) : World (Iio i) :=
  if h : ∃ B, Adds i s B then h.choose else seed _

def baseAt : ∀ i : R, World (Iio i) :=
  (wellFounded_lt : WellFounded ((· < ·) : R → R → Prop)).fix advance

def P (i : R) := plus (baseAt i)
def stage (i : R) := (P i).after

lemma tower (i : R) : ∀ j, j < i → Nonempty (Emb (stage j) (baseAt i)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let s := fun (j : R) (_ : j < i) => baseAt j
    have h : ∃ B, Adds i s B := by
      by_cases nh : Nonempty (Iio i)
      · letI := nh
        have u (a b : Iio i) (e : a ≤ b) : Nonempty (Emb (stage a) (stage b)) := by
          rcases e.eq_or_lt with rfl|l
          · exact ⟨Emb.id _⟩
          exact ⟨(ih b b.property a l).some.trans (P b).inc (Iic_subset_Iio.mpr l)⟩
        let D : Ladder (Iio i) :=
          ⟨fun _ h => Iic_subset_Iio.mpr h,fun j => stage j,fun a b e => (u a b e).some⟩
        exact ⟨D.world,fun j a => ⟨D.embed ⟨j,a⟩⟩⟩
      exact ⟨seed _,fun j a => (nh ⟨⟨j,a⟩⟩).elim⟩
    have e : baseAt i = advance i s := WellFounded.fix_eq _ _ _
    intro j a
    rw [e,advance,dif_pos h]
    exact h.choose_spec j a

lemma full (i j : R) (h : i ≤ j) : Nonempty (Emb (stage i) (stage j)) := by
  rcases h.eq_or_lt with rfl|l
  · exact ⟨Emb.id _⟩
  exact ⟨(tower j i l).some.trans (P j).inc (Iic_subset_Iio.mpr l)⟩

instance rankInhabited : Nonempty R :=
  ⟨Ordinal.ToType.mk ⟨0,by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos _⟩⟩

def levels : Ladder univ where
  low _ _ := subset_univ _
  W j := stage j
  up a b h := (full a b h).some

abbrev finalWorld := levels.world
abbrev X := finalWorld.X
def embed (i : R) : Emb (stage i) finalWorld := levels.embed ⟨i,trivial⟩
def prev (i : R) : Emb (baseAt i) finalWorld :=
  (P i).inc.trans (embed i) Iio_subset_Iic_self


abbrev c := finalWorld.c
abbrev tag (i : R) := finalWorld.e i
def H (i : R) := (prev i).f.range
def K (i : R) := (embed i).f.range
def t (i : R) := (embed i).f (P i).L.t

lemma hmem (i : R) (x : X) : x ∈ H i ↔ InPart c tag (Iio i) x := (prev i).range x
lemma kmem (i : R) (x : X) : x ∈ K i ↔ InPart c tag (Iic i) x := (embed i).range x

lemma csub (i : R) : c.range ≤ H i := fun x h => (hmem i x).mpr (.inl h)
lemma hsub (i : R) : H i ≤ K i := by
  rintro _ ⟨x,rfl⟩
  exact ⟨(P i).L.old x,rfl⟩

lemma before {i j : R} (h : i < j) : K i ≤ H j := by
  intro x hx
  apply (hmem j x).mpr
  rcases (kmem i x).mp hx with a|⟨r,b,t⟩
  · exact .inl a
  exact .inr ⟨r,(Iic_subset_Iio.mpr h) b,t⟩

lemma mono : Monotone H := by
  intro i j h
  rcases h.eq_or_lt with rfl|l
  · exact le_rfl
  exact (hsub i).trans (before l)

lemma tagged (i : R) (n : ℕ) : tag i n ∈ K i ∧ tag i n ∉ H i := by
  have e : (embed i).f ((P i).u n) = tag i n := by
    have h := (embed i).e i (le_refl i) n
    change (embed i).f ((P i).label i n) = _ at h
    simpa only [Grow.label,if_true] using h
  refine ⟨⟨_,e⟩,?_⟩
  rintro ⟨y,a⟩
  exact (P i).out n ⟨y,(embed i).inj (a.trans e.symm)⟩

lemma tmem (i : R) : t i ∈ K i ∧ t i ∉ H i := by
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro ⟨y,a⟩
  exact (P i).L.oldOut ⟨y,(embed i).inj a⟩

def incl (i : R) : (P i).L.U →* X := (embed i).f
lemma inclInj (i : R) : Injective (incl i) := (embed i).inj

lemma coeff (i : R) :
    (incl i).comp ((P i).L.old.comp (P i).L.c) = c := by
  rw [(P i).eq]
  exact MonoidHom.ext (embed i).c

lemma six (i : R) : W c (t i) 1 ≠ 1 ∧ ∀ y ∈ H i, y ∉ c.range → W c (t i) y = 1 := by
  constructor
  · intro h
    apply (P i).L.nonword
    apply inclInj i
    rw [W_map,coeff,map_one (incl i)]
    exact h
  rintro _ ⟨y,rfl⟩ hn
  have out : y ∉ (P i).L.c.range := by
    rw [(P i).eq]
    rintro ⟨z,rfl⟩
    exact hn ⟨z,((prev i).c z).symm⟩
  have e := congrArg (incl i) ((P i).L.wordOld out)
  rw [W_map,coeff,map_one (incl i)] at e
  exact e

lemma good (i : R) : Good (H i) (t i) := by
  have h := (P i).L.oldGood.map (inclInj i)
  rw [← compRange] at h
  exact h


lemma tagEq {i j : R} {m n : ℕ} (e : tag i m = tag j n) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((tagged j n).2 (e ▸ before h (tagged i m).1)).elim
  · exact h
  exact ((tagged i m).2 (e.symm ▸ before h (tagged j n).1)).elim

lemma almost (i : R) (n : ℕ) : ∃ F : Set R, F.Finite ∧
    ∀ j, j < i → j ∉ F → ∀ m, W c (tag i n) (tag j m) = 1 := by
  let L := (P i).L
  obtain ⟨k,x,h⟩ := L.onto ((P i).u n)
  obtain ⟨S,e,_,_,_,F,b,fin,f⟩ := (P i).spec k
  refine ⟨F,b,?_⟩
  intro j l a m
  let y := (baseAt i).e j m
  have o : y ∉ L.H k := by
    intro t
    rcases f y (e.le t) with ⟨z,hz⟩|⟨r,d,p,w⟩
    · apply (tagged j m).2
      apply csub
      refine ⟨z,?_⟩
      rw [← (prev i).c,hz]
      exact (prev i).e j l m
    have rj : tag r p = tag j m := by
      have ri : r < i := fin d
      exact ((prev i).e r ri p).symm.trans ((congrArg (prev i).f w).trans ((prev i).e j l m))
    exact a (tagEq rj ▸ d)
  have v := congrArg (incl i) (L.wordLater (n := k)
    (show (P i).u n ∈ L.R k from ⟨x,h.symm⟩) ((P i).out n) o)
  have q : incl i ((P i).u n) = tag i n := by
    have a' := (embed i).e i (le_refl i) n
    change (embed i).f ((P i).label i n) = _ at a'
    simp only [Grow.label,if_true] at a'
    exact a'
  have t' : incl i (L.old y) = tag j m := (prev i).e _ l _
  rw [W_map,coeff,map_one (incl i),q,t'] at v
  exact v

lemma unct : ¬ Countable R := by
  intro h
  have x := (Cardinal.countable_iff_lt_aleph_one (univ : Set R)).mp countable_univ
  rw [Cardinal.mk_univ,Cardinal.mk_ord_toType] at x
  exact (lt_irrefl _ x)

lemma bounded {S : Set R} (h : S.Countable) : ∃ i : R, ∀ j ∈ S, j < i := by
  have small (j : R) : (Iic j).Countable := by
    rw [← Iio_insert]
    exact (show (Iio j).Countable from early j).insert j
  by_contra! hn
  apply unct
  apply countable_univ_iff.mp
  apply (h.biUnion (fun i _ => small i)).mono
  intro i _
  obtain ⟨j,hj,e⟩ := hn i
  exact mem_iUnion₂.mpr ⟨j,hj,e⟩

lemma seven (U : Set X) (h : ¬ U.Countable) :
    ∃ x ∈ U, ∃ y ∈ U, W c x y = 1 := by
  let S := {i : R | ∃ n, tag i n ∈ U}
  have big : ¬ S.Countable := by
    intro k
    apply h
    apply ((countable_range c).union (k.biUnion (fun i _ => countable_range (tag i)))).mono
    intro x hx
    rcases finalWorld.cover x with a|⟨i,_,n,rfl⟩
    · exact .inl a
    exact .inr (mem_iUnion₂.mpr ⟨i,⟨n,hx⟩,⟨n,rfl⟩⟩)
  have sinf : S.Infinite := fun a => big a.countable
  obtain ⟨V,sub,k,f⟩ := sinf.exists_subset_countable_infinite
  obtain ⟨b,z⟩ := bounded k
  obtain ⟨i,hi,l⟩ := Set.not_subset.mp (show ¬ S ⊆ Iio b from
    fun r => big ((show (Iio b).Countable from early b).mono r))
  obtain ⟨n,hn⟩ := hi
  obtain ⟨F,hf,u⟩ := almost i n
  obtain ⟨j,hj,o⟩ := f.exists_notMem_finite hf
  obtain ⟨m,hm⟩ := sub hj
  exact ⟨_,hn,_,hm,u j ((z _ hj).trans_le (not_lt.mp l)) o m⟩

lemma coverH (S : Set X) (hs : S.Countable) : ∃ i, S ⊆ H i := by
  have cov (x : X) : ∃ i, x ∈ H i := by
    rcases finalWorld.cover x with a|⟨i,_,n,rfl⟩
    · exact ⟨Classical.arbitrary _,csub _ a⟩
    obtain ⟨j,h⟩ := bounded (Set.countable_singleton i)
    exact ⟨j,before (h i rfl) (tagged i n).1⟩
  choose f hf using cov
  obtain ⟨i,h⟩ := bounded (hs.image f)
  exact ⟨i,fun x hx => mono (h _ ⟨x,hx,rfl⟩).le (hf x)⟩


lemma Wone : W c 1 1 ≠ 1 := by
  intro e
  have u := W_map c (MonoidHom.id C) 1 1
  rw [W_origin,map_one c] at u
  exact rot_ne_one (finalWorld.ci (u.trans (e.trans (map_one c).symm)))

lemma cont {Y : Type} [TopologicalSpace Y] [TopologicalSpace X] [IsTopologicalGroup X]
    {f g : Y → X} (a : Continuous f) (b : Continuous g) :
    Continuous (fun y => W c (f y) (g y)) := by
  suffices ∀ n : ℕ, Continuous (fun y => acc (fun k => slot c (f y) (g y) k) n)
    from this 512
  intro n
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    apply ih.mul
    unfold slot
    apply Continuous.mul _ continuous_const
    unfold letter
    by_cases h : (n : ℤ)%4 = 0
    · simpa only [if_pos h] using a
    by_cases k : (n : ℤ)%4 = 2
    · simp only [if_neg h,if_pos k]; exact a.inv
    simpa only [if_neg h,if_neg k] using b

open scoped Topology
lemma discrete : Stage2I.UniversalTGDiscrete X := by
  intro τ hT hG
  have a : Continuous (fun z : X × X => W c z.1 z.2) := cont continuous_fst continuous_snd
  have s : {z : X × X | W c z.1 z.2 ≠ 1} ∈ 𝓝 ((1:X),1) :=
    (isClosed_singleton.isOpen_compl.preimage a).mem_nhds Wone
  obtain ⟨U,u,V,v,h⟩ := mem_nhds_prod_iff.mp s
  have k : (U ∩ V).Countable := by
    by_contra hn
    obtain ⟨x,hx,y,hy,e⟩ := seven _ hn
    exact h (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩) e
  obtain ⟨i,hi⟩ := coverH _ k
  have l : {z : X | W c (t i) z ≠ 1} ∈ 𝓝 (1:X) :=
    (isClosed_singleton.isOpen_compl.preimage
      (cont (continuous_const (y := t i)) continuous_id)).mem_nhds (six i).1
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  apply isOpen_singleton_of_finite_mem_nhds _ (Filter.inter_mem (Filter.inter_mem u v) l)
  apply (Set.finite_range c).subset
  intro y hy
  by_contra hn
  exact hy.2 ((six i).2 y (hi hy.1) hn)


def generators (i : R) (S : Set R) : Set X :=
  {x | ∃ j ∈ S, i ≤ j ∧ ∃ g ∈ H j, g⁻¹ * t j * g = x}
def cone (i : R) (S : Set R) := Submonoid.closure (generators i S)
abbrev tailM (i : R) := cone i univ

lemma shift {i j : R} {S T : Set R} (a : i ≤ j) (b : S ⊆ T) :
    cone j S ≤ cone i T := by
  apply Submonoid.closure_mono
  rintro _ ⟨k,c,d,e⟩
  exact ⟨k,b c,a.trans d,e⟩

lemma boundedProd {i : R} {S : Set R} {x : X} (h : x ∈ cone i S) :
    x = 1 ∨ ∃ j ∈ S, i ≤ j ∧ x ∈ cone i (Iic j) := by
  induction h using Submonoid.closure_induction with
  | one => exact .inl rfl
  | mem x h =>
    obtain ⟨j,k,a,b⟩ := h
    exact .inr ⟨j,k,a,Submonoid.subset_closure ⟨j,le_refl j,a,b⟩⟩
  | mul x y _ _ a b =>
    rcases a with rfl|⟨j,h,r,u⟩
    · rwa [one_mul]
    rcases b with rfl|⟨k,l,s,v⟩
    · rw [mul_one]; exact .inr ⟨j,h,r,u⟩
    apply Or.inr
    refine ⟨max j k,?_,r.trans (le_max_left _ _),(cone i _).mul_mem
      (shift le_rfl (Iic_subset_Iic.mpr (le_max_left _ _)) u)
      (shift le_rfl (Iic_subset_Iic.mpr (le_max_right _ _)) v)⟩
    rcases max_choice j k with e|e
    · rwa [e]
    rwa [e]

lemma eraseAt {i j : R} {x : X} (h : x ∈ cone i (Iic j)) :
    ∃ y ∈ cone i (Iio j), Exp (H j) (t j) x y := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨1,Submonoid.one_mem _,.old (H j).one_mem⟩
  | mem x h =>
    obtain ⟨k,b,a,g,e,rfl⟩ := h
    rcases (show k ≤ j from b).eq_or_lt with rfl|l
    · have p : Exp (H k) (t k) (g⁻¹*t k*g) (g⁻¹*1*g) :=
        .mul (.mul (.old ((H k).inv_mem e)) .new) (.old e)
      rw [mul_one,inv_mul_cancel] at p
      exact ⟨1,Submonoid.one_mem _,p⟩
    exact ⟨_,Submonoid.subset_closure ⟨k,l,a,g,e,rfl⟩,
      .old ((H j).mul_mem ((H j).mul_mem ((H j).inv_mem (mono l.le e))
        (before l (tmem k).1)) (mono l.le e))⟩
  | mul x y _ _ a b =>
    obtain ⟨p,hp,e⟩ := a
    obtain ⟨q,hq,f⟩ := b
    exact ⟨_,(cone i _).mul_mem hp hq,.mul e f⟩

lemma pairBound {i : R} {S : Set R} {p q : X} (a : p ∈ cone i S) (b : q ∈ cone i S) :
    p = 1 ∧ q = 1 ∨ ∃ j ∈ S, i ≤ j ∧ p ∈ cone i (Iic j) ∧ q ∈ cone i (Iic j) := by
  rcases boundedProd a with rfl|⟨j,h,r,u⟩
  · rcases boundedProd b with rfl|⟨k,l,s,v⟩
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨k,l,s,Submonoid.one_mem _,v⟩
  rcases boundedProd b with rfl|⟨k,l,s,v⟩
  · exact .inr ⟨j,h,r,u,Submonoid.one_mem _⟩
  rcases le_total j k with f|f
  · exact .inr ⟨k,l,s,shift le_rfl (Iic_subset_Iic.mpr f) u,v⟩
  exact .inr ⟨j,h,r,u,shift le_rfl (Iic_subset_Iic.mpr f) v⟩

lemma eight {i : R} {g p q : X} (hg : g ∈ H i)
    (hp : p ∈ tailM i) (hq : q ∈ tailM i) (e : g*q = p) : g = 1 := by
  suffices ∀ j, i ≤ j → ∀ p q : X, p ∈ cone i (Iic j) → q ∈ cone i (Iic j) →
      g*q = p → g = 1 by
    rcases pairBound hp hq with ⟨rfl,rfl⟩|⟨j,_,l,a,b⟩
    · rwa [mul_one] at e
    exact this j l p q a b e
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro l x y a b h
    obtain ⟨u,hu,f⟩ := eraseAt a
    obtain ⟨v,hv,k⟩ := eraseAt b
    rw [← h] at f
    have z := (good j).det (.mul (.old (mono l hg)) k) f
    rcases pairBound hu hv with ⟨rfl,rfl⟩|⟨w,d,l',a',b'⟩
    · rwa [mul_one] at z
    exact ih w d l' _ _ a' b' z


lemma conj {i : R} {g x : X} (hg : g ∈ H i) (hx : x ∈ tailM i) :
    g⁻¹*x*g ∈ tailM i := by
  induction hx using Submonoid.closure_induction with
  | one => simp
  | mem x h =>
    obtain ⟨j,_,l,b,a,rfl⟩ := h
    exact Submonoid.subset_closure ⟨j,trivial,l,b*g,(H j).mul_mem a (mono l hg),by group⟩
  | mul x y _ _ a b =>
    rw [show g⁻¹*(x*y)*g = g⁻¹*x*g*(g⁻¹*y*g) by group]
    exact (tailM i).mul_mem a b

def ball (x : X) (i : R) : Set X := {z | ∃ p ∈ tailM i, x*p = z}

lemma center (x : X) (i : R) : x ∈ ball x i := ⟨1,Submonoid.one_mem _,mul_one x⟩

lemma shrink {x : X} {i j : R} (h : i ≤ j) : ball x j ⊆ ball x i := by
  rintro _ ⟨p,a,rfl⟩
  exact ⟨p,shift h (Subset.refl _) a,rfl⟩

def top : TopologicalSpace X where
  IsOpen S := ∀ x ∈ S, ∃ i, ball x i ⊆ S
  isOpen_univ _ _ := ⟨Classical.arbitrary _,subset_univ _⟩
  isOpen_inter S T a b x h := by
    obtain ⟨i,u⟩ := a x h.1
    obtain ⟨j,v⟩ := b x h.2
    exact ⟨max i j,subset_inter ((shrink (le_max_left _ _)).trans u)
      ((shrink (le_max_right _ _)).trans v)⟩
  isOpen_sUnion s h x hx := by
    obtain ⟨t,k,a⟩ := mem_sUnion.mp hx
    obtain ⟨i,v⟩ := h t k x a
    exact ⟨i,v.trans (subset_sUnion_of_mem k)⟩

section
local instance space : TopologicalSpace X := top

lemma opened (x : X) (i : R) : IsOpen (ball x i) := by
  change ∀ y ∈ ball x i, ∃ j, ball y j ⊆ ball x i
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨i,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨_,(tailM i).mul_mem hp hq,(mul_assoc _ _ _).symm⟩

lemma haus : T2Space X := by
  constructor
  intro x y ne
  obtain ⟨i,hi⟩ := coverH _ (countable_singleton (x⁻¹*y))
  refine ⟨ball x i,ball y i,opened _ _,opened _ _,center _ _,center _ _,?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,e⟩
  exact ne (inv_mul_eq_one.mp (eight (hi (mem_singleton _)) hp hq
    (by rw [mul_assoc,e,inv_mul_cancel_left])))

lemma cmul : ContinuousMul X := by
  constructor
  apply continuous_def.mpr
  intro S h
  apply isOpen_prod_iff.mpr
  intro x y e
  obtain ⟨i,a⟩ := (show ∀ z ∈ S, ∃ i, ball z i ⊆ S from h) (x*y) e
  obtain ⟨j,b⟩ := coverH _ (countable_singleton y)
  let k := max i j
  refine ⟨ball x k,ball y k,opened _ _,opened _ _,center _ _,center _ _,?_⟩
  rintro ⟨_,_⟩ ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
  apply a
  have m : y ∈ H k := mono (le_max_right _ _) (b (mem_singleton _))
  exact ⟨_,shift (le_max_left i j) (Subset.refl _)
    ((tailM k).mul_mem (conj m hp) hq),show x*y*(y⁻¹*p*y*q) = x*p*(y*q) by group⟩

lemma nd : ¬ DiscreteTopology X := by
  intro h
  have a : ∀ z ∈ ({1} : Set X), ∃ i, ball z i ⊆ {1} := isOpen_discrete ({1} : Set X)
  obtain ⟨i,k⟩ := a _ (mem_singleton _)
  have v : t i ∈ tailM i := Submonoid.subset_closure
    ⟨i,trivial,le_rfl,1,(H i).one_mem,by simp⟩
  have e : t i = 1 := k ⟨t i,v,one_mul _⟩
  exact (tmem i).2 (e.symm ▸ (H i).one_mem)
end

theorem counter : ¬ Stage2I.BardylaStatement := by
  intro h
  obtain ⟨τ,a,b,d⟩ := h X ⟨top,haus,cmul,nd⟩
  exact d (discrete τ a b)

end Outer
end RealTower
end Bard


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430630.main) := Bard.RealTower.Outer.counter
