import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# Four disjoint lines with 7, 7, 6 and 6 nodes

Call the two seven-node traces a and b, with equations F = 0 and G = 0.
For a target on either six-node trace, its seven factors cannot include a
or b. Indeed, using one forces the other, then forces the opposite six,
leaving only four factors for five nodes. Thus every factor pairs a node
of a with one of b and the seven factors give a perfect matching.

Choose a third affine form H vanishing at one node on each seven.
Use s = H/G on a and t = H/F on b as coordinates of a 7 by 7 grid.
Each of the 22 remaining nodes y gives a graph

    t = u(y) s + v(y),   u = -G/F,   v = H/F.

A grid point lies on this graph exactly when its two nodes and y are
collinear. For each of the twelve targets on the sixes there is a
permutation of the grid meeting all 21 other graphs and avoiding that
target. The graphs from either six are parallel or pass through a common
finite point off the grid rows and columns. This gives three cases up to
interchanging the sixes.

For either group of six graphs there is a fixed seventh graph.
Every permutation meeting all six has six entries on them and its
remaining entry on this seventh graph. For a parallel group the sum
of the intercepts is fixed. For a pencil with finite centre the product
of the slopes is fixed. These constraints apply to all six matchings
whose omitted target belongs to the opposite group.

The original statement is by @thatoneguy006. For the degree-six analogue
of the carrier exclusion, see Qiyue Tang, The Gasca–Maeztu conjecture in
degree six, Lemma 7.2 (https://aixiv.online/pdf/2611.01237#page=33).
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- The six prescribed directions through a finite centre determine
the seventh direction of every permutation that meets them all. -/
theorem seventh {a b d : Finset (ℝ × ℝ)} {s t u v f : (ℝ × ℝ) → ℝ}
    (ha : a.card = 7) (hb : b.card = 7) (hd : d.card = 6)
    (inj : Set.InjOn (fun y => (u y,v y)) ↑d)
    (nz : ∀ y ∈ d, u y ≠ 0)
    {r w : ℝ} (pencil : ∀ y ∈ d, w = u y * r + v y)
    (avoid : ∀ p ∈ a, s p ≠ r)
    (perm : a.image f = b.image t) (bi : Set.InjOn t ↑b)
    (hits : ∀ y ∈ d, ∃ p ∈ a, f p = u y * s p + v y) :
    ∃ e ∈ a, f e - w = ((∏ q ∈ b, (t q - w)) /
      ((∏ p ∈ a, (s p - r)) * ∏ y ∈ d, u y)) * (s e - r) ∧
      ∀ p ∈ a, p ≠ e → ∃ y ∈ d, f p = u y * s p + v y := by
  let g (p : (ℝ × ℝ)) := (f p - w) / (s p - r)
  have ui : Set.InjOn u ↑d := by
    intro x hx y hy h
    apply inj hx hy
    exact Prod.ext h (by have := pencil x hx; have := pencil y hy; rw [h] at *; linarith)
  choose! i hi using hits
  have gi : ∀ y ∈ d, g (i y) = u y := by
    intro y hy
    apply (div_eq_iff (sub_ne_zero.mpr (avoid _ (hi y hy).1))).mpr
    rw [(hi y hy).2,pencil y hy]
    ring
  have ii : Set.InjOn i ↑d := by
    intro x hx y hy h
    apply ui hx hy
    rw [← gi x hx,← gi y hy,h]
  have sub : d.image i ⊆ a := image_subset_iff.mpr fun y hy => (hi y hy).1
  have one : (a \ d.image i).card = 1 := by
    rw [card_sdiff_of_subset sub,card_image_iff.mpr ii,ha,hd]
  obtain ⟨e,he⟩ := card_eq_one.mp one
  obtain ⟨ea,ne⟩ := mem_sdiff.mp (show e ∈ a \ d.image i by rw [he]; simp)
  have rest : a.erase e = d.image i := by
    ext p
    simp only [mem_erase]
    constructor
    · rintro ⟨pe,pa⟩
      by_contra h
      exact pe (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨pa,h⟩))
    · intro hp
      exact ⟨fun h => ne (h ▸ hp),sub hp⟩
  have fi : Set.InjOn f ↑a := by
    apply card_image_iff.mp
    rw [perm,card_image_iff.mpr bi,hb,ha]
  have top : (∏ p ∈ a, (f p - w)) = ∏ q ∈ b, (t q - w) := by
    calc
      _ = ∏ x ∈ a.image f, (x - w) := (prod_image fi).symm
      _ = _ := by rw [perm,prod_image bi]
  have rem : (∏ p ∈ a.erase e, g p) = ∏ y ∈ d, u y := by
    rw [rest,prod_image ii]
    exact prod_congr rfl gi
  have eq := mul_prod_erase a g ea
  rw [rem] at eq
  have prod : (∏ p ∈ a, g p) =
      (∏ q ∈ b, (t q - w)) / (∏ p ∈ a, (s p - r)) := by
    unfold g
    rw [prod_div_distrib,top]
  rw [prod] at eq
  refine ⟨e,ea,?_,?_⟩
  · have ue := prod_ne_zero_iff.mpr nz
    have rhs := (eq_div_iff ue).mpr eq
    apply (div_eq_iff (sub_ne_zero.mpr (avoid _ ea))).mp
    change g e = _
    rw [rhs]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro p pa pe
    have hp : p ∈ d.image i := rest ▸ mem_erase.mpr ⟨pe,pa⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact ⟨y,hy,(hi y hy).2⟩

/-- The six prescribed intercepts at one fixed slope determine
the seventh intercept of every permutation that meets them all. -/
theorem seventh_parallel {a b d : Finset (ℝ × ℝ)} {s t u v f : (ℝ × ℝ) → ℝ}
    (ha : a.card = 7) (hb : b.card = 7) (hd : d.card = 6)
    (inj : Set.InjOn (fun y => (u y,v y)) ↑d)
    {r : ℝ} (parallel : ∀ y ∈ d, u y = r)
    (perm : a.image f = b.image t) (bi : Set.InjOn t ↑b)
    (hits : ∀ y ∈ d, ∃ p ∈ a, f p = u y * s p + v y) :
    ∃ e ∈ a, f e - r * s e = ((∑ q ∈ b, t q) - r * (∑ p ∈ a, s p)) - (∑ y ∈ d, v y) ∧
      ∀ p ∈ a, p ≠ e → ∃ y ∈ d, f p = u y * s p + v y := by
  let g (p : (ℝ × ℝ)) := f p - r * s p
  have ui : Set.InjOn v ↑d := by
    intro x hx y hy h
    apply inj hx hy
    exact Prod.ext ((parallel x hx).trans (parallel y hy).symm) h
  choose! i hi using hits
  have gi : ∀ y ∈ d, g (i y) = v y := by
    intro y hy
    unfold g
    rw [(hi y hy).2,parallel y hy]
    ring
  have ii : Set.InjOn i ↑d := by
    intro x hx y hy h
    apply ui hx hy
    rw [← gi x hx,← gi y hy,h]
  have sub : d.image i ⊆ a := image_subset_iff.mpr fun y hy => (hi y hy).1
  have one : (a \ d.image i).card = 1 := by
    rw [card_sdiff_of_subset sub,card_image_iff.mpr ii,ha,hd]
  obtain ⟨e,he⟩ := card_eq_one.mp one
  obtain ⟨ea,ne⟩ := mem_sdiff.mp (show e ∈ a \ d.image i by rw [he]; simp)
  have rest : a.erase e = d.image i := by
    ext p
    simp only [mem_erase]
    constructor
    · rintro ⟨pe,pa⟩
      by_contra h
      exact pe (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨pa,h⟩))
    · intro hp
      exact ⟨fun h => ne (h ▸ hp),sub hp⟩
  have fi : Set.InjOn f ↑a := by
    apply card_image_iff.mp
    rw [perm,card_image_iff.mpr bi,hb,ha]
  have top : (∑ p ∈ a, f p) = ∑ q ∈ b, t q := by
    calc
      _ = ∑ x ∈ a.image f, x := (sum_image fi).symm
      _ = _ := by rw [perm,sum_image bi]
  have rem : (∑ p ∈ a.erase e, g p) = ∑ y ∈ d, v y := by
    rw [rest,sum_image ii]
    exact sum_congr rfl gi
  have eq := add_sum_erase a g ea
  rw [rem] at eq
  unfold g at eq
  rw [sum_sub_distrib,top,← mul_sum] at eq
  refine ⟨e,ea,eq_sub_iff_add_eq.mpr eq,?_⟩
  · intro p pa pe
    have hp : p ∈ d.image i := rest ▸ mem_erase.mpr ⟨pe,pa⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact ⟨y,hy,(hi y hy).2⟩

/-- Every permutation meeting all six graphs is supported on their
union with a single extra graph independent of the permutation. -/
theorem completion {a b d : Finset (ℝ × ℝ)} {s t u v : (ℝ × ℝ) → ℝ}
    (ha : a.card = 7) (hb : b.card = 7) (hd : d.card = 6)
    (inj : Set.InjOn (fun y => (u y,v y)) ↑d)
    (nz : ∀ y ∈ d, u y ≠ 0) (bi : Set.InjOn t ↑b)
    (kind : (∃ r : ℝ, ∀ y ∈ d, u y = r) ∨
      ∃ r w : ℝ, (∀ p ∈ a, s p ≠ r) ∧ ∀ y ∈ d, w = u y * r + v y) :
    ∃ k m : ℝ, ∀ f : (ℝ × ℝ) → (ℝ × ℝ), a.image f = b →
      (∀ y ∈ d, ∃ p ∈ a, t (f p) = u y * s p + v y) →
      ∃ e ∈ a, t (f e) = k * s e + m ∧
        ∀ p ∈ a, p ≠ e → ∃ y ∈ d, t (f p) = u y * s p + v y := by
  rcases kind with ⟨r,h⟩ | ⟨r,w,av,h⟩
  · refine ⟨r,((∑ q ∈ b, t q) - r * (∑ p ∈ a, s p)) - ∑ y ∈ d, v y,?_⟩
    intro f hf hits
    have perm : a.image (fun p => t (f p)) = b.image t := by rw [← hf,image_image]; rfl
    obtain ⟨e,he,eq,rest⟩ := seventh_parallel ha hb hd inj h perm bi hits
    exact ⟨e,he,by linarith,rest⟩
  · let k := (∏ q ∈ b, (t q - w)) / ((∏ p ∈ a, (s p - r)) * ∏ y ∈ d, u y)
    refine ⟨k,w - k*r,?_⟩
    intro f hf hits
    have perm : a.image (fun p => t (f p)) = b.image t := by rw [← hf,image_image]; rfl
    obtain ⟨e,he,eq,rest⟩ := seventh ha hb hd inj nz h av perm bi hits
    change t (f e) - w = k * (s e - r) at eq
    exact ⟨e,he,by linarith,rest⟩

/-- Both groups of six graphs consist of parallel lines. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) → (X.filter fun p => α*p.1 + β*p.2 + γ = 0).card ≤ 7) →
    let line := fun l : Finset (ℝ × ℝ) => ∃ z : ℝ × ℝ × ℝ,
      (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧ l = X.filter (fun p => z.1*p.1 + z.2.1*p.2 + z.2.2 = 0)
    (∀ l m n, line l → line m → line n → l.card = 7 → m.card = 7 → n.card = 7 →
      Disjoint l m → Disjoint l n → m = n) →
    ∀ a b c d, line a → line b → line c → line d →
      a.card = 7 → b.card = 7 → c.card = 6 → d.card = 6 →
      Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d →
      let U := X \ (a ∪ b)
      ∀ s t u v : ℝ × ℝ → ℝ, Set.InjOn s ↑a → Set.InjOn t ↑b →
        Set.InjOn (fun y => (u y,v y)) ↑U → (∀ y ∈ U, u y ≠ 0) →
        (∀ p ∈ a, ∀ q ∈ b, let W := U.filter fun y => t q = u y * s p + v y
          W.card ≤ 5 ∧ line (insert p (insert q W))) →
        (∃ k m : ℝ, ∀ f : ℝ × ℝ → ℝ × ℝ, a.image f = b →
          (∀ y ∈ c, ∃ p ∈ a, t (f p) = u y * s p + v y) →
          ∃ e ∈ a, t (f e) = k * s e + m ∧
            ∀ p ∈ a, p ≠ e → ∃ y ∈ c, t (f p) = u y * s p + v y) →
        (∃ k m : ℝ, ∀ f : ℝ × ℝ → ℝ × ℝ, a.image f = b →
          (∀ y ∈ d, ∃ p ∈ a, t (f p) = u y * s p + v y) →
          ∃ e ∈ a, t (f e) = k * s e + m ∧
            ∀ p ∈ a, p ≠ e → ∃ y ∈ d, t (f p) = u y * s p + v y) →
        (∀ x ∈ c ∪ d, ∃ f : ℝ × ℝ → ℝ × ℝ, a.image f = b ∧
          ∀ y ∈ U, (∃ p ∈ a, t (f p) = u y*s p + v y) ↔ y ≠ x) →
        (∃ r : ℝ, ∀ y ∈ U, y ∈ c ↔ u y = r) →
        (∃ r : ℝ, ∀ y ∈ U, y ∈ d ↔ u y = r) → False

/-- One group is parallel and the other passes through a finite point. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) → (X.filter fun p => α*p.1 + β*p.2 + γ = 0).card ≤ 7) →
    let line := fun l : Finset (ℝ × ℝ) => ∃ z : ℝ × ℝ × ℝ,
      (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧ l = X.filter (fun p => z.1*p.1 + z.2.1*p.2 + z.2.2 = 0)
    (∀ l m n, line l → line m → line n → l.card = 7 → m.card = 7 → n.card = 7 →
      Disjoint l m → Disjoint l n → m = n) →
    ∀ a b c d, line a → line b → line c → line d →
      a.card = 7 → b.card = 7 → c.card = 6 → d.card = 6 →
      Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d →
      let U := X \ (a ∪ b)
      ∀ s t u v : ℝ × ℝ → ℝ, Set.InjOn s ↑a → Set.InjOn t ↑b →
        Set.InjOn (fun y => (u y,v y)) ↑U → (∀ y ∈ U, u y ≠ 0) →
        (∀ p ∈ a, ∀ q ∈ b, let W := U.filter fun y => t q = u y * s p + v y
          W.card ≤ 5 ∧ line (insert p (insert q W))) →
        (∃ k m : ℝ, ∀ f : ℝ × ℝ → ℝ × ℝ, a.image f = b →
          (∀ y ∈ c, ∃ p ∈ a, t (f p) = u y * s p + v y) →
          ∃ e ∈ a, t (f e) = k * s e + m ∧
            ∀ p ∈ a, p ≠ e → ∃ y ∈ c, t (f p) = u y * s p + v y) →
        (∃ k m : ℝ, ∀ f : ℝ × ℝ → ℝ × ℝ, a.image f = b →
          (∀ y ∈ d, ∃ p ∈ a, t (f p) = u y * s p + v y) →
          ∃ e ∈ a, t (f e) = k * s e + m ∧
            ∀ p ∈ a, p ≠ e → ∃ y ∈ d, t (f p) = u y * s p + v y) →
        (∀ x ∈ c ∪ d, ∃ f : ℝ × ℝ → ℝ × ℝ, a.image f = b ∧
          ∀ y ∈ U, (∃ p ∈ a, t (f p) = u y*s p + v y) ↔ y ≠ x) →
        (∃ r : ℝ, ∀ y ∈ U, y ∈ c ↔ u y = r) →
        (∃ r w : ℝ, (∀ p ∈ a, s p ≠ r) ∧ (∀ q ∈ b, t q ≠ w) ∧
          ∀ y ∈ U, y ∈ d ↔ w = u y*r + v y) → False

/-- Both groups pass through finite points. -/
def H3 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) → (X.filter fun p => α*p.1 + β*p.2 + γ = 0).card ≤ 7) →
    let line := fun l : Finset (ℝ × ℝ) => ∃ z : ℝ × ℝ × ℝ,
      (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧ l = X.filter (fun p => z.1*p.1 + z.2.1*p.2 + z.2.2 = 0)
    (∀ l m n, line l → line m → line n → l.card = 7 → m.card = 7 → n.card = 7 →
      Disjoint l m → Disjoint l n → m = n) →
    ∀ a b c d, line a → line b → line c → line d →
      a.card = 7 → b.card = 7 → c.card = 6 → d.card = 6 →
      Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d →
      let U := X \ (a ∪ b)
      ∀ s t u v : ℝ × ℝ → ℝ, Set.InjOn s ↑a → Set.InjOn t ↑b →
        Set.InjOn (fun y => (u y,v y)) ↑U → (∀ y ∈ U, u y ≠ 0) →
        (∀ p ∈ a, ∀ q ∈ b, let W := U.filter fun y => t q = u y * s p + v y
          W.card ≤ 5 ∧ line (insert p (insert q W))) →
        (∃ k m : ℝ, ∀ f : ℝ × ℝ → ℝ × ℝ, a.image f = b →
          (∀ y ∈ c, ∃ p ∈ a, t (f p) = u y * s p + v y) →
          ∃ e ∈ a, t (f e) = k * s e + m ∧
            ∀ p ∈ a, p ≠ e → ∃ y ∈ c, t (f p) = u y * s p + v y) →
        (∃ k m : ℝ, ∀ f : ℝ × ℝ → ℝ × ℝ, a.image f = b →
          (∀ y ∈ d, ∃ p ∈ a, t (f p) = u y * s p + v y) →
          ∃ e ∈ a, t (f e) = k * s e + m ∧
            ∀ p ∈ a, p ≠ e → ∃ y ∈ d, t (f p) = u y * s p + v y) →
        (∀ x ∈ c ∪ d, ∃ f : ℝ × ℝ → ℝ × ℝ, a.image f = b ∧
          ∀ y ∈ U, (∃ p ∈ a, t (f p) = u y*s p + v y) ↔ y ≠ x) →
        (∃ r w : ℝ, (∀ p ∈ a, s p ≠ r) ∧ (∀ q ∈ b, t q ≠ w) ∧
          ∀ y ∈ U, y ∈ c ↔ w = u y*r + v y) →
        (∃ r w : ℝ, (∀ p ∈ a, s p ≠ r) ∧ (∀ q ∈ b, t q ≠ w) ∧
          ∀ y ∈ U, y ∈ d ↔ w = u y*r + v y) → False


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1.H2 := by
  let ev (u : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) := u.1*p.1 + u.2.1*p.2 + u.2.2
  let Proper (u : (ℝ × ℝ × ℝ)) := u.1 ≠ 0 ∨ u.2.1 ≠ 0
  let Trace (X l : Finset (ℝ × ℝ)) := ∃ u : (ℝ × ℝ × ℝ), Proper u ∧ l = X.filter fun p => ev u p = 0

  have traceSub {X l : Finset (ℝ × ℝ)} (hl : Trace X l) : l ⊆ X := by
    obtain ⟨u,_,rfl⟩ := hl
    exact filter_subset _ _

  have traceShare {X l m : Finset (ℝ × ℝ)} (hl : Trace X l) (hm : Trace X m)
      {p q : (ℝ × ℝ)} (hp : p ∈ l) (hq : q ∈ l) (hp' : p ∈ m) (hq' : q ∈ m) (hne : p ≠ q) :
      l = m := by
    obtain ⟨u,hu,rfl⟩ := hl
    obtain ⟨v,hv,rfl⟩ := hm
    ext z
    simp only [mem_filter] at *
    exact and_congr_right fun _ => ⟨
      OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (z := z) hu hne hp.2 hq.2 hp'.2 hq'.2,
      OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (z := z) hv hne hp'.2 hq'.2 hp.2 hq.2⟩

  /- An absent trace needs distinct factors for all of its nodes except the target. -/
  have slots {X : Finset (ℝ × ℝ)} {x : (ℝ × ℝ)} {S : Finset (Finset (ℝ × ℝ))}
      (ls : ∀ l ∈ S, Trace X l) (cover : S.biUnion id = X.erase x)
      {a : Finset (ℝ × ℝ)} (ha : Trace X a) (out : a ∉ S) :
      ∃ g : (ℝ × ℝ) → Finset (ℝ × ℝ), (∀ p ∈ a.erase x, g p ∈ S ∧ p ∈ g p) ∧
        Set.InjOn g ↑(a.erase x) := by
    have pick : ∀ p ∈ a.erase x, ∃ l ∈ S, p ∈ l := by
      intro p hp
      have h : p ∈ S.biUnion id := by
        rw [cover]
        exact erase_subset_erase x (traceSub ha) hp
      exact mem_biUnion.mp h
    choose! g h using pick
    refine ⟨g,h,?_⟩
    intro p hp q hq e
    by_contra ne
    have mp := h p hp
    have mq := h q hq
    exact out ((traceShare ha (ls _ mp.1) (mem_of_mem_erase hp) (mem_of_mem_erase hq) mp.2
      (e.symm ▸ mq.2) ne).symm ▸ mp.1)

  have quota {X : Finset (ℝ × ℝ)} {x : (ℝ × ℝ)} {S : Finset (Finset (ℝ × ℝ))}
      (ls : ∀ l ∈ S, Trace X l) (cover : S.biUnion id = X.erase x)
      {a : Finset (ℝ × ℝ)} (ha : Trace X a) (out : a ∉ S)
      (T : Finset (Finset (ℝ × ℝ))) (sub : T ⊆ S) (avoid : ∀ l ∈ T, Disjoint a l) :
      (a.erase x).card + T.card ≤ S.card := by
    obtain ⟨g,h,inj⟩ := slots ls cover ha out
    have sub' : (a.erase x).image g ⊆ S \ T := by
      intro l hl
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
      exact mem_sdiff.mpr ⟨(h p hp).1,fun m =>
        disjoint_left.mp (avoid _ m) (mem_of_mem_erase hp) (h p hp).2⟩
    have le := card_le_card sub'
    rw [card_image_iff.mpr inj,card_sdiff_of_subset sub] at le
    have := card_le_card sub
    omega

  have row {X : Finset (ℝ × ℝ)} {x : (ℝ × ℝ)} {S : Finset (Finset (ℝ × ℝ))}
      (ls : ∀ l ∈ S, Trace X l) (cover : S.biUnion id = X.erase x) (n : S.card ≤ 7)
      {a : Finset (ℝ × ℝ)} (ha : Trace X a) (na : a.card = 7) (xout : x ∉ a) (out : a ∉ S) :
      ∃ g : (ℝ × ℝ) → Finset (ℝ × ℝ), a.image g = S ∧ ∀ p ∈ a, p ∈ g p := by
    obtain ⟨g,h,inj⟩ := slots ls cover ha out
    rw [erase_eq_of_notMem xout] at h inj
    refine ⟨g,eq_of_subset_of_card_le ?_ ?_,fun p hp => (h p hp).2⟩
    · exact image_subset_iff.mpr fun p hp => (h p hp).1
    · rw [card_image_iff.mpr inj,na]
      exact n

  /- A target on a six forces both seven-node carriers out of its cover. -/
  have free {X a b c d : Finset (ℝ × ℝ)} {x : (ℝ × ℝ)} {S : Finset (Finset (ℝ × ℝ))}
      (ls : ∀ l ∈ S, Trace X l) (cover : S.biUnion id = X.erase x) (n : S.card ≤ 7)
      (_ha : Trace X a) (hb : Trace X b) (hc : Trace X c) (hd : Trace X d)
      (na : a.card = 7) (nb : b.card = 7) (nc : c.card = 6) (nd : d.card = 6)
      (ab : Disjoint a b) (both : Disjoint (a ∪ b) (c ∪ d)) (cd : Disjoint c d)
      (hx : x ∈ c) : a ∉ S := by
    intro ma
    obtain ⟨ac,ad⟩ := disjoint_union_right.mp (disjoint_union_left.mp both).1
    obtain ⟨bc,bd⟩ := disjoint_union_right.mp (disjoint_union_left.mp both).2
    have ne : a ≠ b := by
      intro e
      rw [e] at ab
      have := disjoint_self.mp ab
      simp [this] at nb
    have mb : b ∈ S := by
      by_contra out
      have h := quota ls cover hb out {a} (by simpa using ma) (by simpa using ab.symm)
      rw [erase_eq_of_notMem (disjoint_right.mp bc hx),card_singleton] at h
      omega
    have md : d ∈ S := by
      by_contra out
      have h := quota ls cover hd out {a,b} (by simp [insert_subset_iff,ma,mb]) (by simp [ad.symm,bd.symm])
      rw [erase_eq_of_notMem (disjoint_left.mp cd hx),card_pair ne] at h
      omega
    have out : c ∉ S := by
      intro mc
      have hx' : x ∈ S.biUnion id := mem_biUnion.mpr ⟨c,mc,hx⟩
      rw [cover] at hx'
      exact notMem_erase x X hx'
    have h := quota ls cover hc out {a,b,d} (by simp [insert_subset_iff,ma,mb,md]) (by simp [ac.symm,bc.symm,cd])
    have nad : a ≠ d := by intro e; rw [e] at na; omega
    have nbd : b ≠ d := by intro e; rw [e] at nb; omega
    rw [card_erase_of_mem hx,card_insert_of_notMem (by simp [ne,nad]),card_pair nbd] at h
    omega

  /- Index the seven covering traces by their unique nodes on the first seven. -/
  have matching {X a b c d : Finset (ℝ × ℝ)} (gc : IsGC 7 X)
      (ha : Trace X a) (hb : Trace X b) (hc : Trace X c) (hd : Trace X d)
      (na : a.card = 7) (nb : b.card = 7) (nc : c.card = 6) (nd : d.card = 6)
      (ab : Disjoint a b) (both : Disjoint (a ∪ b) (c ∪ d)) (cd : Disjoint c d)
      (x : (ℝ × ℝ)) (hx : x ∈ c ∪ d) :
      ∃ (f : (ℝ × ℝ) → (ℝ × ℝ)) (g : (ℝ × ℝ) → Finset (ℝ × ℝ)), a.image f = b ∧
        (∀ p ∈ a, Trace X (g p) ∧ p ∈ g p ∧ f p ∈ g p) ∧ a.biUnion g = X.erase x := by
    have mx : x ∈ X := union_subset (traceSub hc) (traceSub hd) hx
    obtain ⟨L,good,cov⟩ := gc.2 x mx
    let l := fun i => X.filter fun p => ev (L i) p = 0
    let S := univ.image l
    have ls : ∀ t ∈ S, Trace X t := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact ⟨L i,good i,rfl⟩
    have n : S.card ≤ 7 := card_image_le.trans (by simp)
    have cover : S.biUnion id = X.erase x := by
      unfold S
      rw [image_biUnion]
      ext p
      simp only [mem_biUnion,mem_univ,true_and,l,id_eq,mem_filter,mem_erase]
      constructor
      · rintro ⟨i,hp,hi⟩
        exact ⟨(cov p hp).mp ⟨i,hi⟩,hp⟩
      · rintro ⟨ne,hp⟩
        obtain ⟨i,hi⟩ := (cov p hp).mpr ne
        exact ⟨i,hp,hi⟩
    have out : a ∉ S ∧ b ∉ S := by
      rcases mem_union.mp hx with m | m
      · exact ⟨free ls cover n ha hb hc hd na nb nc nd ab both cd m,
          free ls cover n hb ha hc hd nb na nc nd ab.symm (by rwa [union_comm b]) cd m⟩
      · exact ⟨free ls cover n ha hb hd hc na nb nd nc ab (by rwa [union_comm d]) cd.symm m,
          free ls cover n hb ha hd hc nb na nd nc ab.symm (by rwa [union_comm b,union_comm d]) cd.symm m⟩
    have o := disjoint_right.mp both hx
    obtain ⟨g,eg,mg⟩ := row ls cover n ha na (fun h => o (mem_union_left _ h)) out.1
    obtain ⟨j,ej,mj⟩ := row ls cover n hb nb (fun h => o (mem_union_right _ h)) out.2
    have gs : ∀ p ∈ a, g p ∈ S := fun p hp => eg ▸ mem_image_of_mem g hp
    have pick : ∀ p ∈ a, ∃ q ∈ b, j q = g p := by
      intro p hp
      apply mem_image.mp
      rw [ej]
      exact gs p hp
    choose! f hf using pick
    have inj : Set.InjOn g ↑a := by
      apply card_image_iff.mp
      rw [eg]
      by_contra diff
      have low := quota ls cover ha out.1 ∅ (empty_subset _) (by simp)
      rw [erase_eq_of_notMem (fun h => o (mem_union_left _ h))] at low
      omega
    refine ⟨f,g,?_,?_,?_⟩
    · apply eq_of_subset_of_card_le (image_subset_iff.mpr fun p hp => (hf p hp).1)
      have fi : Set.InjOn f ↑a := by
        intro p hp q hq e
        apply inj hp hq
        rw [← (hf p hp).2,e,(hf q hq).2]
      rw [card_image_iff.mpr fi,na,nb]
    · intro p hp
      refine ⟨ls _ (gs p hp),mg p hp,?_⟩
      rw [← (hf p hp).2]
      exact mj _ (hf p hp).1
    · rw [← eg,image_biUnion] at cover
      exact cover

  have carry {u v : (ℝ × ℝ × ℝ)} {x y z : (ℝ × ℝ)} (h : Proper u) (ne : x ≠ y)
      (ux : ev u x = 0) (uy : ev u y = 0) (vx : ev v x = 0) (vy : ev v y = 0)
      (uz : ev u z = 0) : ev v z = 0 :=
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer h ne ux uy vx vy uz

  have proper_of_zero_nonzero {u : (ℝ × ℝ × ℝ)} {p q : (ℝ × ℝ)} (hp : ev u p = 0)
      (hq : ev u q ≠ 0) : Proper u := by
    by_contra h
    simp only [Proper,not_or,ne_eq,not_not] at h
    simp [ev,h.1,h.2] at hp hq
    exact hq hp

  let combine (H F G : (ℝ × ℝ × ℝ)) (s t : ℝ) : (ℝ × ℝ × ℝ) :=
    (H.1 - s*F.1 - t*G.1, H.2.1 - s*F.2.1 - t*G.2.1, H.2.2 - s*F.2.2 - t*G.2.2)

  have ev_combine (H F G : (ℝ × ℝ × ℝ)) (s t : ℝ) (p : (ℝ × ℝ)) :
      ev (combine H F G s t) p = ev H p - s*ev F p - t*ev G p := by
    unfold ev combine
    dsimp
    ring

  let ratio (H G : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) := ev H p / ev G p

  let Foot (a : Finset (ℝ × ℝ)) (F G H : (ℝ × ℝ × ℝ)) : Prop :=
    Proper F ∧ (∀ p ∈ a, ev F p = 0) ∧ (∀ p ∈ a, ev G p ≠ 0) ∧
      (∃ p ∈ a, ev H p = 0) ∧ (∃ p ∈ a, ev H p ≠ 0)

  have ratio_eq (H G : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) : ratio H G p = ev H p / ev G p := rfl
  have footInj {a : Finset (ℝ × ℝ)} {F G H : (ℝ × ℝ × ℝ)} (fr : Foot a F G H) :
      Set.InjOn (ratio H G) ↑a := by
    intro p hp q hq e
    by_contra ne
    let K := combine H G F (ratio H G p) 0
    have pk : ev K p = 0 := by
      unfold K
      rw [ev_combine,ratio_eq,div_mul_cancel₀ _ (fr.2.2.1 p hp)]
      ring
    have qk : ev K q = 0 := by
      unfold K
      rw [e,ev_combine,ratio_eq,div_mul_cancel₀ _ (fr.2.2.1 q hq)]
      ring
    have all : ∀ z ∈ a, ev K z = 0 :=
      fun z hz => carry fr.1 ne (fr.2.1 p hp) (fr.2.1 q hq) pk qk (fr.2.1 z hz)
    obtain ⟨r,hr,er⟩ := fr.2.2.2.1
    obtain ⟨s,hs,es⟩ := fr.2.2.2.2
    have atR := all r hr
    have atS := all s hs
    simp [K,ev_combine,er,fr.2.2.1 r hr] at atR
    simp [K,ev_combine,atR,es] at atS

  have foot {a b : Finset (ℝ × ℝ)} {F G H : (ℝ × ℝ × ℝ)} (pf : Proper F)
      (ef : ∀ p ∈ a, ev F p = 0) (ag : ∀ p ∈ a, ev G p ≠ 0)
      (bf : ∀ p ∈ b, ev F p ≠ 0)
      (ph : Proper H) {p q : (ℝ × ℝ)} (hp : p ∈ a) (hq : q ∈ b)
      (ep : ev H p = 0) (eq : ev H q = 0) (na : a.card = 7) :
      Foot a F G H := by
    refine ⟨pf,ef,ag,⟨p,hp,ep⟩,?_⟩
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (a.erase p).card by rw [card_erase_of_mem hp,na]; decide)
    obtain ⟨ne,ra⟩ := mem_erase.mp hr
    exact ⟨r,ra,fun er => bf q hq (carry ph ne er ep (ef r ra) (ef p hp) eq)⟩

  have makeFrame {a b : Finset (ℝ × ℝ)} {F G : (ℝ × ℝ × ℝ)} (pf : Proper F) (pg : Proper G)
      (ef : ∀ p ∈ a, ev F p = 0) (eg : ∀ p ∈ b, ev G p = 0)
      (ag : ∀ p ∈ a, ev G p ≠ 0) (bf : ∀ p ∈ b, ev F p ≠ 0)
      (na : a.card = 7) (nb : b.card = 7) :
      ∃ H : (ℝ × ℝ × ℝ), Foot a F G H ∧ Foot b G F H := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < a.card by omega)
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < b.card by omega)
    have ne : p ≠ q := fun e => bf q hq (e ▸ ef p hp)
    let H : (ℝ × ℝ × ℝ) := (q.2-p.2,p.1-q.1,q.1*p.2-q.2*p.1)
    have ph : Proper H := by
      unfold Proper H
      dsimp
      by_contra! h
      exact ne (Prod.ext (sub_eq_zero.mp h.2) (sub_eq_zero.mp h.1).symm)
    have ep : ev H p = 0 := by unfold ev H; dsimp; ring
    have eq : ev H q = 0 := by unfold ev H; dsimp; ring
    exact ⟨H,foot pf ef ag bf ph hp hq ep eq na, foot pg eg bf ag ph hq hp eq ep nb⟩

  let slope (F G : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) := -(ev G p / ev F p)

  have slope_eq (F G : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) : slope F G p = -(ev G p / ev F p) := rfl
  have onGrid {F G H : (ℝ × ℝ × ℝ)} {x : (ℝ × ℝ)} (nx : ev F x ≠ 0) (s t : ℝ) :
      ev (combine H G F s t) x = 0 ↔ t = slope F G x * s + ratio H F x := by
    rw [ev_combine,slope_eq,ratio_eq]
    constructor
    · intro h
      field_simp
      linarith
    · intro h
      field_simp at h
      linarith

  have graph_inj {a U : Finset (ℝ × ℝ)} {F G H : (ℝ × ℝ × ℝ)} (fr : Foot a F G H)
      (away : ∀ x ∈ U, ev F x ≠ 0) :
      Set.InjOn (fun x => (slope F G x,ratio H F x)) ↑U := by
    intro x hx y hy e
    obtain ⟨r,hr,er⟩ := fr.2.2.2.1
    obtain ⟨s,hs,es⟩ := fr.2.2.2.2
    let L := combine H G F 0 (ratio H F x)
    let M := combine G F F (-slope F G x) 0
    have zl : ev L r = 0 := by simp [L,ev_combine,er,fr.2.1 r hr]
    have pl : Proper L := proper_of_zero_nonzero (q := s) zl (by simp [L,ev_combine,fr.2.1 s hs,es])
    have el : ∀ z ∈ U, ratio H F z = ratio H F x → ev L z = 0 := by
      intro z hz eq
      exact (onGrid (away z hz) _ _).mpr (by simp [eq])
    have em : ∀ z ∈ U, slope F G z = slope F G x → ev M z = 0 := by
      intro z hz eq
      unfold M
      rw [← eq,ev_combine,slope_eq,neg_neg,div_mul_cancel₀ _ (away z hz)]
      ring
    by_contra ne
    have h := carry pl ne (el x hx rfl) (el y hy (congrArg Prod.snd e).symm)
      (em x hx rfl) (em y hy (congrArg Prod.fst e).symm) zl
    simp [M,ev_combine,fr.2.1 r hr,fr.2.2.1 r hr] at h

  have coordinateL {a : Finset (ℝ × ℝ)} {F G H : (ℝ × ℝ × ℝ)} (fr : Foot a F G H)
      {p : (ℝ × ℝ)} (hp : p ∈ a) (s t : ℝ) :
      ev (combine H G F s t) p = 0 ↔ ratio H G p = s := by
    rw [ev_combine,fr.2.1 p hp,mul_zero,sub_zero,sub_eq_zero,ratio_eq,div_eq_iff (fr.2.2.1 p hp)]

  have coordinateR {b : Finset (ℝ × ℝ)} {F G H : (ℝ × ℝ × ℝ)} (fr : Foot b G F H)
      {p : (ℝ × ℝ)} (hp : p ∈ b) (s t : ℝ) :
      ev (combine H G F s t) p = 0 ↔ ratio H F p = t := by
    rw [ev_combine,fr.2.1 p hp,mul_zero,sub_zero,sub_eq_zero,ratio_eq,div_eq_iff (fr.2.2.1 p hp)]

  have edgeGood {a : Finset (ℝ × ℝ)} {F G H : (ℝ × ℝ × ℝ)} (fr : Foot a F G H) {s t : ℝ}
      {x : (ℝ × ℝ)} (zero : ev (combine H G F s t) x = 0) : Proper (combine H G F s t) := by
    obtain ⟨p,hp,ep⟩ := fr.2.2.2.1
    obtain ⟨q,hq,eq⟩ := fr.2.2.2.2
    by_cases h : ratio H G p = s
    · refine proper_of_zero_nonzero zero (q := q) ?_
      intro bad
      have e := (coordinateL fr hq s t).mp bad
      exact eq (by rw [(footInj fr) hq hp (e.trans h.symm)]; exact ep)
    · exact proper_of_zero_nonzero zero (q := p) ((coordinateL fr hp s t).not.mpr h)

  have sameTrace {X l : Finset (ℝ × ℝ)} {K : (ℝ × ℝ × ℝ)} {p q : (ℝ × ℝ)} (tr : Trace X l)
      (pL : p ∈ l) (qL : q ∈ l) (ne : p ≠ q) (pk : Proper K)
      (ep : ev K p = 0) (eq : ev K q = 0) (x : (ℝ × ℝ)) (hx : x ∈ X) :
      x ∈ l ↔ ev K x = 0 := by
    obtain ⟨u,hu,rfl⟩ := tr
    rw [mem_filter,and_iff_right hx]
    exact ⟨carry hu ne (mem_filter.mp pL).2 (mem_filter.mp qL).2 ep eq,
      carry pk ne ep eq (mem_filter.mp pL).2 (mem_filter.mp qL).2⟩

  have board {X a b U : Finset (ℝ × ℝ)} {F G H : (ℝ × ℝ × ℝ)}
      (fr : Foot a F G H) (gr : Foot b G F H)
      (sub : U ⊆ X) (away : ∀ x ∈ U, ev F x ≠ 0)
      {x : (ℝ × ℝ)} {f : (ℝ × ℝ) → (ℝ × ℝ)} {g : (ℝ × ℝ) → Finset (ℝ × ℝ)} (fB : a.image f = b)
      (pg : ∀ p ∈ a, Trace X (g p) ∧ p ∈ g p ∧ f p ∈ g p)
      (cv : a.biUnion g = X.erase x) (y : (ℝ × ℝ)) (hy : y ∈ U) :
      (∃ p ∈ a, ratio H F (f p) = slope F G y * ratio H G p + ratio H F y) ↔ y ≠ x := by
    have hit : ∀ p ∈ a, y ∈ g p ↔ ratio H F (f p) = slope F G y * ratio H G p + ratio H F y := by
      intro p hp
      have hq : f p ∈ b := fB ▸ mem_image_of_mem f hp
      obtain ⟨tr,pL,qL⟩ := pg p hp
      have ne : p ≠ f p := by
        intro e
        exact gr.2.2.1 (f p) hq (e ▸ fr.2.1 p hp)
      have z := (coordinateL fr hp (ratio H G p) (ratio H F (f p))).mpr rfl
      have w := (coordinateR gr hq (ratio H G p) (ratio H F (f p))).mpr rfl
      exact (sameTrace tr pL qL ne (edgeGood fr z) z w y (sub hy)).trans (onGrid (away y hy) _ _)
    have h : y ∈ a.biUnion g ↔ y ≠ x := by rw [cv,mem_erase,and_iff_left (sub hy)]
    rw [← h,mem_biUnion]
    exact exists_congr fun p => and_congr_right fun hp => (hit p hp).symm

  let Parallel (U c : Finset (ℝ × ℝ)) (u : (ℝ × ℝ) → ℝ) : Prop :=
    ∃ r : ℝ, ∀ y ∈ U, y ∈ c ↔ u y = r

  let Pencil (a b U c : Finset (ℝ × ℝ)) (s t u v : (ℝ × ℝ) → ℝ) : Prop :=
    ∃ r w : ℝ, (∀ p ∈ a, s p ≠ r) ∧ (∀ q ∈ b, t q ≠ w) ∧
      ∀ y ∈ U, y ∈ c ↔ w = u y*r + v y

  /- Two graphs of a six either have the same slope or determine the pencil centre. -/
  have pencil {X a b U c : Finset (ℝ × ℝ)} {F G H : (ℝ × ℝ × ℝ)}
      (fr : Foot a F G H) (gr : Foot b G F H)
      (sa : a ⊆ X) (sb : b ⊆ X) (sub : U ⊆ X) (away : ∀ x ∈ U, ev F x ≠ 0)
      (away' : ∀ x ∈ U, ev G x ≠ 0)
      (tr : Trace X c) (sc : c ⊆ U) (nc : c.card = 6) :
      Parallel U c (slope F G) ∨ Pencil a b U c (ratio H G) (ratio H F) (slope F G) (ratio H F) := by
    obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < c.card by omega)
    by_cases e : slope F G p = slope F G q
    · left
      let r := slope F G p
      let K := combine G F F (-r) 0
      have iffK : ∀ y ∈ U, ev K y = 0 ↔ slope F G y = r := by
        intro y hy
        rw [show K = combine G F F (-r) 0 from rfl,ev_combine,zero_mul,sub_zero,sub_eq_zero,
          slope_eq,neg_eq_iff_eq_neg,div_eq_iff (away y hy)]
      have ep := (iffK p (sc hp)).mpr rfl
      have eq := (iffK q (sc hq)).mpr e.symm
      obtain ⟨z,hz,_⟩ := fr.2.2.2.1
      have pk : Proper K := proper_of_zero_nonzero ep (q := z)
        (by simp [K,ev_combine,fr.2.1 z hz,fr.2.2.1 z hz])
      exact ⟨r,fun y hy => (sameTrace tr hp hq ne pk ep eq y (sub hy)).trans (iffK y hy)⟩
    · right
      let r := (ratio H F q - ratio H F p) / (slope F G p - slope F G q)
      let w := slope F G p * r + ratio H F p
      have matchq : w = slope F G q * r + ratio H F q := by
        have mul : r * (slope F G p - slope F G q) = ratio H F q - ratio H F p :=
          div_mul_cancel₀ _ (sub_ne_zero.mpr e)
        unfold w
        linarith
      have zp := (onGrid (H := H) (G := G) (away p (sc hp)) r w).mpr rfl
      have zq := (onGrid (H := H) (G := G) (away q (sc hq)) r w).mpr matchq
      have iffK := sameTrace tr hp hq ne (edgeGood fr zp) zp zq
      refine ⟨r,w,?_,?_,fun y hy => (iffK y (sub hy)).trans (onGrid (away y hy) r w)⟩
      · intro z hz h
        have mc := (iffK z (sa hz)).mpr ((coordinateL fr hz r w).mpr h)
        exact away z (sc mc) (fr.2.1 z hz)
      · intro z hz h
        have mc := (iffK z (sb hz)).mpr ((coordinateR gr hz r w).mpr h)
        exact away' z (sc mc) (gr.2.1 z hz)


  /- Six graphs of one type force a common seventh graph for all
  permutations meeting all six. The extra edge may repeat a direction. -/
  have fixed_graph {a b U d : Finset (ℝ × ℝ)} {s t u v : (ℝ × ℝ) → ℝ}
      (ha : a.card = 7) (hb : b.card = 7) (hd : d.card = 6) (sub : d ⊆ U)
      (inj : Set.InjOn (fun y => (u y,v y)) ↑U) (nz : ∀ y ∈ U, u y ≠ 0)
      (bi : Set.InjOn t ↑b) (kind : Parallel U d u ∨ Pencil a b U d s t u v) :
      ∃ k m : ℝ, ∀ f : (ℝ × ℝ) → (ℝ × ℝ), a.image f = b →
        (∀ y ∈ d, ∃ p ∈ a, t (f p) = u y * s p + v y) →
        ∃ e ∈ a, t (f e) = k * s e + m ∧
          ∀ p ∈ a, p ≠ e → ∃ y ∈ d, t (f p) = u y * s p + v y := by
    apply completion (s := s) ha hb hd (inj.mono (show (↑d : Set (ℝ × ℝ)) ⊆ ↑U from sub))
      (fun y hy => nz y (sub hy)) bi
    rcases kind with ⟨r,hr⟩ | ⟨r,w,av,_,hw⟩
    · exact Or.inl ⟨r,fun y hy => (hr y (sub hy)).mp hy⟩
    · exact Or.inr ⟨r,w,av,fun y hy => (hw y (sub hy)).mp hy⟩

  intro pp pf ff X gc cap _ _line unique a b c d ha hb hc hd na nb nc nd ab both cd
  have ta : Trace X a := ha
  have tb : Trace X b := hb
  have tc : Trace X c := hc
  have td : Trace X d := hd
  obtain ⟨F,hF,eF⟩ := (show Trace X a from ha)
  obtain ⟨G,hG,eG⟩ := (show Trace X b from hb)
  have ef : ∀ p ∈ a, ev F p = 0 := by rw [eF]; exact fun p hp => (mem_filter.mp hp).2
  have eg : ∀ p ∈ b, ev G p = 0 := by rw [eG]; exact fun p hp => (mem_filter.mp hp).2
  have ag : ∀ p ∈ a, ev G p ≠ 0 := by
    intro p hp e
    apply disjoint_left.mp ab hp
    rw [eG]
    exact mem_filter.mpr ⟨(traceSub ta) hp,e⟩
  have bf : ∀ p ∈ b, ev F p ≠ 0 := by
    intro p hp e
    apply disjoint_right.mp ab hp
    rw [eF]
    exact mem_filter.mpr ⟨(traceSub tb) hp,e⟩
  obtain ⟨H,fr,gr⟩ := makeFrame hF hG ef eg ag bf na nb
  let U := X \ (a ∪ b)
  have sub : U ⊆ X := sdiff_subset
  have sub' : c ∪ d ⊆ U := fun p hp =>
    mem_sdiff.mpr ⟨union_subset (traceSub tc) (traceSub td) hp,disjoint_right.mp both hp⟩
  have away : ∀ x ∈ U, ev F x ≠ 0 := by
    intro x hx e
    apply (mem_sdiff.mp hx).2
    apply mem_union_left
    rw [eF]
    exact mem_filter.mpr ⟨sub hx,e⟩
  have away' : ∀ x ∈ U, ev G x ≠ 0 := by
    intro x hx e
    apply (mem_sdiff.mp hx).2
    apply mem_union_right
    rw [eG]
    exact mem_filter.mpr ⟨sub hx,e⟩
  let s := ratio H G
  let t := ratio H F
  let u := slope F G
  let v := ratio H F
  have inj : Set.InjOn (fun x => (u x,v x)) ↑U := graph_inj fr away
  have nz : ∀ y ∈ U, u y ≠ 0 := fun y hy => neg_ne_zero.mpr (div_ne_zero (away' y hy) (away y hy))
  have cells : ∀ p ∈ a, ∀ q ∈ b,
      let W := U.filter fun y => t q = u y * s p + v y
      W.card ≤ 5 ∧ Trace X (insert p (insert q W)) := by
    intro p hp q hq W
    let K := combine H G F (s p) (t q)
    have zp : ev K p = 0 := (coordinateL fr hp _ _).mpr rfl
    have zq : ev K q = 0 := (coordinateR gr hq _ _).mpr rfl
    have pk : Proper K := edgeGood fr zp
    have eq : insert p (insert q W) = X.filter fun y => ev K y = 0 := by
      ext y
      simp only [mem_insert,mem_filter]
      constructor
      · rintro (rfl | rfl | hw)
        · exact ⟨(traceSub ta) hp,zp⟩
        · exact ⟨(traceSub tb) hq,zq⟩
        obtain ⟨hy,h⟩ := mem_filter.mp hw
        exact ⟨sub hy,(onGrid (away y hy) _ _).mpr h⟩
      · rintro ⟨hy,zero⟩
        by_cases ya : y ∈ a
        · exact .inl (footInj fr ya hp ((coordinateL fr ya _ _).mp zero))
        by_cases yb : y ∈ b
        · exact .inr (.inl (footInj gr yb hq ((coordinateR gr yb _ _).mp zero)))
        have yu : y ∈ U := mem_sdiff.mpr ⟨hy,by simp [ya,yb]⟩
        exact .inr (.inr (mem_filter.mpr ⟨yu,(onGrid (away y yu) _ _).mp zero⟩))
    refine ⟨?_,K,pk,eq⟩
    have small : (insert p (insert q W)).card ≤ 7 := by rw [eq]; exact cap _ _ _ pk
    have np : p ∉ W := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_union_left _ hp)
    have nq : q ∉ W := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_union_right _ hq)
    have pq : p ≠ q := fun e => disjoint_left.mp ab hp (e.symm ▸ hq)
    rw [card_insert_of_notMem (by simp [np,pq]),card_insert_of_notMem nq] at small
    omega
  have matchings : ∀ x ∈ c ∪ d, ∃ f : (ℝ × ℝ) → (ℝ × ℝ), a.image f = b ∧
      ∀ y ∈ U, (∃ p ∈ a, t (f p) = u y*s p + v y) ↔ y ≠ x := by
    intro x hx
    obtain ⟨f,g,fb,pg,cv⟩ := matching gc ta tb tc td na nb nc nd ab both cd x hx
    exact ⟨f,fb,board fr gr sub away fb pg cv⟩
  have pc := pencil fr gr (traceSub ta) (traceSub tb) sub away away' tc (subset_union_left.trans sub') nc
  have pd := pencil fr gr (traceSub ta) (traceSub tb) sub away away' td (subset_union_right.trans sub') nd
  have fc := fixed_graph na nb nc (subset_union_left.trans sub') inj nz (footInj gr) pc
  have fd := fixed_graph na nb nd (subset_union_right.trans sub') inj nz (footInj gr) pd
  rcases pc with ca | ca <;> rcases pd with da | da
  · exact pp X gc cap unique a b c d ha hb hc hd na nb nc nd ab both cd s t u v
      (footInj fr) (footInj gr) inj nz cells fc fd matchings ca da
  · exact pf X gc cap unique a b c d ha hb hc hd na nb nc nd ab both cd s t u v
      (footInj fr) (footInj gr) inj nz cells fc fd matchings ca da
  · rw [union_comm c d] at both matchings
    exact pf X gc cap unique a b d c ha hb hd hc na nb nd nc ab both cd.symm s t u v
      (footInj fr) (footInj gr) inj nz cells fd fc matchings da ca
  · exact ff X gc cap unique a b c d ha hb hc hd na nb nc nd ab both cd s t u v
      (footInj fr) (footInj gr) inj nz cells fc fd matchings ca da

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1
